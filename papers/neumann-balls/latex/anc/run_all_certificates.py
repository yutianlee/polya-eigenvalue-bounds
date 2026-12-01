"""Deterministic runner for the exact verification suite.

Run from the repository root with

    python verification/run_all_certificates.py

Each checker is executed in a fresh Python process.  Eight audit checkers
reconstruct displayed exact or hand-checkable analytic arguments.  The
uniform unweighted bridge checker is theorem-critical: it discharges the
finite exact Taylor-model inequalities used by the active d >= 7 proof.
In the arXiv package the same command is

    python anc/run_all_certificates.py

Complete stdout is written to the adjacent ``generated`` directory and
hashed together with the checker source.  The JSON and SHA-256 manifests are
deterministic: they contain no timestamps or machine-specific absolute paths.
"""

from __future__ import annotations

import hashlib
import json
import platform
import subprocess
import sys
from pathlib import Path


VERIFICATION = Path(__file__).resolve().parent
ROOT = VERIFICATION.parent
GENERATED = VERIFICATION / "generated"
VERIFICATION_PREFIX = VERIFICATION.relative_to(ROOT).as_posix()

CERTIFICATES = (
    {
        "id": "disk_ritz",
        "script": "verify_disk_ritz_displayed.py",
        "logical_status": "displayed_exact_verification_audit",
        "claims": [
            "S.2 displayed exact disk Rayleigh--Ritz determinant inequalities",
        ],
    },
    {
        "id": "d3_layers",
        "script": "verify_d3_layer_certificate.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "three-dimensional rational-calculus finite-layer proof on 5 <= x <= 14",
        ],
    },
    {
        "id": "d4_reduced",
        "script": "verify_d4_reduced_certificate.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "four-dimensional power-trial staircase, rational-calculus phase, analytic beta, and handoff proof",
        ],
    },
    {
        "id": "power_trial_staircase",
        "script": "verify_power_trial_staircase.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "active power-trial proof of the d >= 5 low-frequency variational estimate",
            "monotonicity of the continuous threshold ratio and uniform/seed endpoint factors",
            "strict threshold ownership and handoff obligations",
        ],
    },
    {
        "id": "retained_tail_d56",
        "script": "verify_retained_tail_d56.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "active correlated retained-tail bridge in dimensions d = 5,6",
            "six rational curvature intervals, eight independent endpoints, inherited joins, and the exceptional d=5 left endpoint",
        ],
    },
    {
        "id": "uniform_unweighted_bridge",
        "script": "verify_uniform_unweighted_bridge.py",
        "logical_status": "theorem_critical_certificate",
        "claims": [
            "active uniform unweighted three-band bridge for every integer d >= 7",
            "exact bivariate Taylor-model bounds for limiting profiles, finite-d remainders, activation, and endpoint families",
        ],
    },
    {
        "id": "beta_polynomial",
        "script": "verify_beta_V_complete_square.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "analytic complete-square convexity proof for the fixed beta polynomial",
        ],
    },
    {
        "id": "beta_psi_monotonicity",
        "script": "verify_beta_psi_monotonicity.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "analytic beta-curvature monotonicity and seven rational point substitutions",
        ],
    },
    {
        "id": "beta_tables",
        "script": "verify_beta_tables.py",
        "logical_status": "independent_analytic_audit",
        "claims": [
            "displayed analytic beta endpoint substitutions for 5 <= d <= 9",
        ],
    },
)

WOLFRAM_REPLAYS = (
    ("independent_wolfram_audit.wls", "independent_wolfram_audit.txt"),
    (
        "independent_power_trial_staircase_replay.wls",
        "independent_power_trial_staircase_replay.txt",
    ),
    (
        "independent_retained_tail_d56_replay.wls",
        "independent_retained_tail_d56_replay.txt",
    ),
    (
        "independent_uniform_unweighted_bridge_replay.wls",
        "independent_uniform_unweighted_bridge_replay.txt",
    ),
)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> None:
    GENERATED.mkdir(exist_ok=True)

    try:
        import sympy

        sympy_version = sympy.__version__
    except ImportError as exc:  # pragma: no cover - explicit environment error
        raise SystemExit(
            "SymPy is required by several exact audit checkers. "
            f"Install the pinned version from {VERIFICATION_PREFIX}/requirements.txt."
        ) from exc

    records: list[dict[str, object]] = []
    hash_lines: list[str] = []

    for certificate in CERTIFICATES:
        script = VERIFICATION / str(certificate["script"])
        output = GENERATED / f"{certificate['id']}.txt"
        completed = subprocess.run(
            [sys.executable, str(script)],
            cwd=ROOT,
            check=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        transcript = completed.stdout
        if completed.stderr:
            transcript += "\n[stderr]\n" + completed.stderr
        output.write_text(transcript, encoding="utf-8", newline="\n")

        if completed.returncode != 0:
            raise SystemExit(
                f"{script.name} failed with exit code {completed.returncode}; "
                f"see {output.relative_to(ROOT)}"
            )

        script_hash = sha256(script)
        output_hash = sha256(output)
        records.append(
            {
                "id": certificate["id"],
                "command": f"python {VERIFICATION_PREFIX}/{script.name}",
                "script": f"{VERIFICATION_PREFIX}/{script.name}",
                "script_sha256": script_hash,
                "output": f"{VERIFICATION_PREFIX}/generated/{output.name}",
                "output_sha256": output_hash,
                "logical_status": certificate["logical_status"],
                "claims": certificate["claims"],
            }
        )
        hash_lines.extend(
            (
                f"{script_hash}  {VERIFICATION_PREFIX}/{script.name}",
                f"{output_hash}  {VERIFICATION_PREFIX}/generated/{output.name}",
            )
        )

    certificate_scripts = {
        VERIFICATION / str(item["script"]) for item in CERTIFICATES
    }
    certificate_outputs = {
        GENERATED / f"{item['id']}.txt" for item in CERTIFICATES
    }
    wolfram_artifacts = tuple(
        path
        for source, transcript in WOLFRAM_REPLAYS
        for path in (VERIFICATION / source, GENERATED / transcript)
    )
    expected_python = certificate_scripts | {
        VERIFICATION / "run_all_certificates.py",
        VERIFICATION / "run_independent_wolfram_audits.py",
    }
    expected_outputs = certificate_outputs | {
        GENERATED / transcript for _, transcript in WOLFRAM_REPLAYS
    }
    unexpected_python = tuple(
        sorted(set(VERIFICATION.glob("*.py")) - expected_python)
    )
    unexpected_outputs = tuple(
        sorted(set(GENERATED.glob("*.txt")) - expected_outputs)
    )
    if unexpected_python or unexpected_outputs:
        unexpected = (*unexpected_python, *unexpected_outputs)
        names = ", ".join(path.relative_to(ROOT).as_posix() for path in unexpected)
        raise SystemExit(f"Unexpected verification artifacts: {names}")
    source_root = ROOT / "arxiv_submission"
    if not (source_root / "polya_neumann_balls_arxiv.tex").is_file():
        source_root = ROOT
    active_sources = (
        source_root / "polya_neumann_balls_arxiv.tex",
        source_root / "low_frequency_power_trial.tex",
        source_root / "retained_tail_bridge_d56.tex",
        source_root / "uniform_unweighted_bridge_dge7.tex",
    )
    artifact_paths = (
        *active_sources,
        VERIFICATION / "run_all_certificates.py",
        VERIFICATION / "requirements.txt",
        VERIFICATION / "README.md",
        VERIFICATION / "run_independent_wolfram_audits.py",
        *wolfram_artifacts,
    )
    artifacts = []
    seen_artifacts: set[Path] = set()
    for artifact in artifact_paths:
        if artifact in seen_artifacts:
            continue
        seen_artifacts.add(artifact)
        if not artifact.exists():
            raise SystemExit(f"Required manifest artifact is missing: {artifact}")
        relative = artifact.relative_to(ROOT).as_posix()
        artifact_hash = sha256(artifact)
        artifacts.append({"path": relative, "sha256": artifact_hash})
        hash_lines.append(f"{artifact_hash}  {relative}")

    theorem_critical_count = sum(
        item["logical_status"] == "theorem_critical_certificate"
        for item in CERTIFICATES
    )
    analytic_audit_count = sum(
        item["logical_status"] == "independent_analytic_audit"
        for item in CERTIFICATES
    )
    displayed_exact_audit_count = sum(
        item["logical_status"] == "displayed_exact_verification_audit"
        for item in CERTIFICATES
    )
    independent_wolfram_replay_count = len(WOLFRAM_REPLAYS)

    manifest = {
        "schema": 1,
        "python_requirement": ">=3.11",
        "python_runtime": platform.python_version(),
        "sympy_requirement": "==1.14.0",
        "sympy_runtime": sympy_version,
        "theorem_critical_certificate_count": theorem_critical_count,
        "independent_analytic_audit_count": analytic_audit_count,
        "displayed_exact_verification_audit_count": (
            displayed_exact_audit_count
        ),
        "independent_wolfram_replay_count": independent_wolfram_replay_count,
        "arithmetic_policy": (
            "Every acceptance decision uses integer, Fraction, or SymPy exact "
            "arithmetic. Printed decimals are diagnostics only."
        ),
        "artifacts": artifacts,
        "certificates": records,
    }
    manifest_path = VERIFICATION / "certificate_manifest.json"
    manifest_path.write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )
    hash_lines.append(
        f"{sha256(manifest_path)}  "
        f"{VERIFICATION_PREFIX}/certificate_manifest.json"
    )
    (VERIFICATION / "CERTIFICATE_MANIFEST.sha256").write_text(
        "\n".join(sorted(set(hash_lines))) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    print(
        f"PASS: {theorem_critical_count} theorem-critical certificate checkers, "
        f"{analytic_audit_count} independent analytic audits, and "
        f"{displayed_exact_audit_count} displayed exact verification audits; "
        f"wrote {VERIFICATION_PREFIX}/certificate_manifest.json and "
        f"{VERIFICATION_PREFIX}/CERTIFICATE_MANIFEST.sha256"
    )


if __name__ == "__main__":
    main()
