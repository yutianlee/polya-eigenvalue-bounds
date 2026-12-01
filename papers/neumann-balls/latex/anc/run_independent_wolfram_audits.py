#!/usr/bin/env python3
"""Run the four active independent Wolfram Language replays deterministically.

These replays are redundant implementations, not additional theorem
premises.  They are kept outside ``run_all_certificates.py`` so the primary
Python verification suite remains usable on machines without Mathematica.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path


VERIFICATION = Path(__file__).resolve().parent
ROOT = VERIFICATION.parent
GENERATED = VERIFICATION / "generated"
WOLFRAM_REPLAYS = (
    "independent_wolfram_audit.wls",
    "independent_power_trial_staircase_replay.wls",
    "independent_retained_tail_d56_replay.wls",
    "independent_uniform_unweighted_bridge_replay.wls",
)


def find_wolframscript() -> Path:
    located = shutil.which("wolframscript")
    candidates = [
        Path(located) if located else None,
        Path(
            r"C:\Program Files\Wolfram Research\WolframScript"
            r"\wolframscript.exe"
        ),
        Path("/usr/local/bin/wolframscript"),
        Path("/usr/bin/wolframscript"),
    ]
    for candidate in candidates:
        if candidate is not None and candidate.is_file():
            return candidate
    raise SystemExit(
        "wolframscript was not found on PATH or in a standard install "
        "location; install a compatible Wolfram Language runtime."
    )


def main() -> None:
    executable = find_wolframscript()
    scripts = tuple(VERIFICATION / name for name in WOLFRAM_REPLAYS)
    missing = tuple(script.name for script in scripts if not script.is_file())
    if missing:
        raise SystemExit(
            "Required Wolfram replay files are missing: " + ", ".join(missing)
        )

    GENERATED.mkdir(exist_ok=True)
    for script in scripts:
        completed = subprocess.run(
            [str(executable), "-file", str(script)],
            cwd=ROOT,
            check=False,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="strict",
        )
        transcript = completed.stdout
        if completed.stderr:
            transcript += "\n[stderr]\n" + completed.stderr
        output = GENERATED / f"{script.stem}.txt"
        output.write_text(transcript, encoding="utf-8", newline="\n")
        if completed.returncode != 0:
            raise SystemExit(
                f"{script.name} failed with exit code "
                f"{completed.returncode}; see {output.relative_to(ROOT)}"
            )
        print(f"PASS: {script.name}")

    print(f"PASS: {len(scripts)} independent Wolfram Language replays.")


if __name__ == "__main__":
    main()
