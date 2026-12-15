# Changelog

All notable changes to `erdos-142-all-order-lasserre` are documented in this file.

## [1.0.0] - 2026-12-15
- Initial public release of the zero-Mathlib Lean 4.35.0 formalization (`leanprover/lean4:v4.35.0`).
- Passed 6/6 independent Lean 4.35.0 kernels (`lean -DwarningAsError=true`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`) plus 2/2 live negative tamper tests.
- Independent zero-float exact-rational Python verifier (`verify_all_order_lasserre.py`) verified fresh.
- Publication-grade AMS-LaTeX preprint (`paper/AllOrderLasserre_Erdos142.pdf`, 0 Tectonic warnings) and clean isolated-build-tested arXiv tarball (`paper/arxiv_AllOrderLasserre_Erdos142.tar.gz`).
- Full Build Standard for LLMs v1.2.0 and Palomar `formalization.yaml` v0.4 metadata.
