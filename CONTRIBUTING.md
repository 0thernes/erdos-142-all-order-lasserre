# Contributing

This is an independent open-science repository maintained by Alexander Stephen Donahue (`0_0@0thernes.art`, ORCID `0009-0006-8168-9648`).

- Report mathematical errors, verification discrepancies, or replication results via GitHub Issues.
- All Lean 4 contributions must remain zero-Mathlib on the pinned `lean-toolchain` (`leanprover/lean4:v4.35.0`), contain zero `sorry` / `admit` / custom axioms / `native_decide`, and pass `VerifyAxioms.lean` (`lean -DwarningAsError=true`) plus the independent exact-rational Python verifier (`verify_all_order_lasserre.py`).
