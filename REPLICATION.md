# REPLICATION.md — Deterministic Verification Instructions

## Prerequisites
- Lean 4 toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.35.0` (with `leanchecker`, `leanchecker-paranoid`, `leanexport`, `con-leche`, `con-ron`, `nanoda_bin`).
- Python 3.12+ (standard library only — zero third-party pip packages required).
- Tectonic LaTeX engine (for PDF rebuild).

## Step-by-Step Verification
1. **Build zero-Mathlib Lean 4 formalization:**
   ```powershell
   lake build
   ```
2. **Run full 6-kernel audit + 2 live negative tamper tests:**
   ```powershell
   python ..\run_six_kernels_titan.py .
   ```
   Expected: `overall_status = ALL_KERNELS_AND_NEGATIVE_TAMPERS_PASSED`.
3. **Run independent zero-float exact-rational Python oracle:**
   ```powershell
   python verify_all_order_lasserre.py
   ```
   Expected: `ALL EXACT-RATIONAL ORACLE CHECKS PASSED!`
4. **Rebuild white paper PDF:**
   ```powershell
   tectonic paper\AllOrderLasserre_Erdos142.tex
   ```
5. **Verify SHA-256 manifest:**
   Check every hash in `CHECKSUMS.sha256` against local files.
