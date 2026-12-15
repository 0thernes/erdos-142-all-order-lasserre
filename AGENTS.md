# AGENTS.md — Unconditional All-Order Lasserre / Sum-of-Squares Linear Barrier for Erdos Problem #142 and Cap Sets

Canonical instructions for AI coding agents working in `01_Unconditional_AllOrder_Lasserre_Lean4`.

## Non-Negotiable Rules
1. **Zero Mathlib, Lean 4.35.0 only** (`lean-toolchain`: `leanprover/lean4:v4.35.0`).
2. **Zero forbidden constructs**: never introduce `sorry`, `admit`, custom `axiom`,
   `native_decide`, `decide +native`, `bv_decide`, `partial`, `unsafe`,
   `implemented_by`, or `extern`.
3. **Six-kernel verification mandatory** after any `.lean` edit:
   ```powershell
   python ..\run_six_kernels_titan.py .
   ```
   All 6 independent kernels (`lean -DwarningAsError=true`, `leanchecker`,
   `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`,
   `nanoda_bin`) plus both live negative tamper tests must pass.
4. **Independent exact-rational oracle** must pass with zero floats:
   ```powershell
   python verify_all_order_lasserre.py
   ```
5. **Author metadata**: always attribute strictly to `Alexander Stephen Donahue`,
   `Independent Researcher, Spokane, Washington, USA`, ORCID `0009-0006-8168-9648`, email `0_0@0thernes.art`.
6. **Epistemic honesty**: always state explicitly that Erdős Problem #142 remains
   OPEN and preprints are not peer reviewed. Never fabricate DOIs or external links.
