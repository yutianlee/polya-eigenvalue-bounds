# Exact-arithmetic verification

The article is compiled from the following four files at the root of the
arXiv source archive:

- `polya_neumann_balls_arxiv.tex`;
- `low_frequency_power_trial.tex`;
- `retained_tail_bridge_d56.tex`;
- `uniform_unweighted_bridge_dge7.tex`.

The present directory contains the programs and archived output used to
check the finite calculations in the paper. In the repository checkout this
directory is named `verification/`; in the arXiv archive its contents are
placed under `anc/`, as required for ancillary material.

The proof is analytic. Eight scripts reproduce exact calculations displayed
in the paper. The script `verify_uniform_unweighted_bridge.py` additionally
checks the finite Taylor bounds invoked in the proof for every integer
dimension `d >= 7`.

## Python checks

Python 3.11 or later and SymPy 1.14 are required. From the repository root,
run

```text
python -m pip install -r verification/requirements.txt
python verification/run_all_certificates.py
```

From the root of the arXiv source archive, run

```text
python -m pip install -r anc/requirements.txt
python anc/run_all_certificates.py
```

The runner executes the following nine scripts in separate processes:

- `verify_disk_ritz_displayed.py` checks the displayed disk Rayleigh--Ritz
  matrices and determinant inequalities;
- `verify_d3_layer_certificate.py` checks the rational finite-level argument
  for `5 <= x <= 14` in dimension three;
- `verify_d4_reduced_certificate.py` checks the finite calculations used in
  dimension four;
- `verify_power_trial_staircase.py` checks the low-frequency power-trial
  estimates and their endpoint inequalities;
- `verify_retained_tail_d56.py` checks the retained-tail estimates in
  dimensions five and six;
- `verify_uniform_unweighted_bridge.py` checks the Taylor bounds used for
  every `d >= 7`;
- `verify_beta_V_complete_square.py` checks the complete-square calculation
  for the beta polynomial;
- `verify_beta_psi_monotonicity.py` checks the beta-curvature inequalities;
- `verify_beta_tables.py` checks the displayed beta-integral endpoint values
  for dimensions five through nine.

All decisions are made with integers, `fractions.Fraction`, or exact SymPy
expressions. Decimal values printed in the transcripts are not used in any
inequality. The generated text files and the two manifests record the output
and SHA-256 hashes of the sources used for this version.

## Independent Wolfram Language calculations

Four separate Wolfram Language files reproduce the principal finite
calculations without importing the Python programs:

- `independent_wolfram_audit.wls`;
- `independent_power_trial_staircase_replay.wls`;
- `independent_retained_tail_d56_replay.wls`;
- `independent_uniform_unweighted_bridge_replay.wls`.

With Mathematica installed, run them from the repository root with

```text
python verification/run_independent_wolfram_audits.py
```

or from the root of the arXiv source archive with

```text
python anc/run_independent_wolfram_audits.py
```

The archived Wolfram transcripts are included so that Mathematica is not
needed to run the Python suite.

## Compiling the article

From the root of the arXiv source archive, run

```text
latexmk -pdf -interaction=nonstopmode -halt-on-error polya_neumann_balls_arxiv.tex
```

If `latexmk` is unavailable, run PDFLaTeX twice on the same top-level file.
All three included TeX files must remain beside the main source.
