# Unconditional All-Order Lasserre / Sum-of-Squares Linear Barrier for Erdos Problem #142 and Cap Sets

**Status:** Preprint / formal artifact (not peer reviewed). **Erdős Problem #142 remains OPEN.**  
**Author:** Alexander Stephen Donahue · Independent Researcher, Spokane, Washington, USA · ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) · `0_0@0thernes.art` · [`github.com/0thernes`](https://github.com/0thernes)

## Headline Results
1. **Unconditional All-Order Group Barrier (`solve_1_group_all_order`)**: For every hierarchy order $r \ge 1$, odd prime $q \ge 3$, dimension $n$, and injective $V \subseteq \mathbb{F}_q^n$, constructs an exact nonnegative rational order-$r$ Lasserre feasible witness $(D,\mu)$ with objective $D \cdot c_{\mathrm{sharp}}(r) \cdot |V|$.
2. **Literal Erdős #142 Interval & Cap-Set Barriers (`solve_2_interval_all_order`, `solve_3_capset_all_order`)**: Proves $\mathrm{Las}_r(H_k(N)) \ge c_{\mathrm{sharp}}(r) N$ for all $r \ge 1, k \ge 3, N$ and $\mathrm{Las}_r(\mathbb{F}_3^n) \ge c_{\mathrm{sharp}}(r) 3^n$ for all $r \ge 1, n$.
3. **Localizing Edge-Constraint Barrier (`solve_4_localizing_all_order`)**: Persists even under every order-$r$ localizing 3-AP edge PSD inequality $L((2 - X_a - X_b - X_c)g^2) \ge 0$ with certified density $c_{\mathrm{sharp}}(r+2) > 0$.
4. **Projected-Subspace Sharpening (`solve_5_sharpened_constants`)**: Achieves $c_{\mathrm{sharp}}(1) = 9/64$ ($>10^{21}\times$ over baseline), $c_{\mathrm{sharp}}(2) > 10^{-26}$ ($>10^{36}\times$ over baseline), and $c_{\mathrm{sharp}}(3) > 10^{-48}$ ($>10^{61}\times$ over baseline).

## Verification Summary
- **Lean 4.35.0 (Zero Mathlib)**: 15 modules, 0 warnings, 0 `sorry`, 0 custom axioms (`[propext, Classical.choice, Quot.sound]` only).
- **6/6 Independent Kernels PASS**: `lean -DwarningAsError=true` (16 decls), `leanchecker`, `leanchecker-paranoid`, `con-leche --verified` (7,324 decls), `con-ron --verified` (7,324 decls), `nanoda_bin` (7,738 decls, 0 errors).
- **2/2 Live Negative Tamper Tests REJECTED**: false theorem (`lean`, exit 1) + custom axiom (`nanoda_bin`, exit 1).
- **Independent Exact-Rational Python Oracle**: `verify_all_order_lasserre.py` PASS (zero floats, rank 46/46 exact $LDL^\top$ on $\mathbb{F}_3^2$).
- **AMS-LaTeX White Paper**: [`paper/AllOrderLasserre_Erdos142.pdf`](./paper/AllOrderLasserre_Erdos142.pdf) (7 pages, 0 Tectonic warnings) + tested clean arXiv bundle [`paper/arxiv_AllOrderLasserre_Erdos142.tar.gz`](./paper/arxiv_AllOrderLasserre_Erdos142.tar.gz).


## Persistent Identifiers & Live CI
- **Zenodo DOI (`v1.0.0`):** [`10.5281/zenodo.25226665`](https://doi.org/10.5281/zenodo.25226665) (Concept DOI: [`10.5281/zenodo.25226664`](https://doi.org/10.5281/zenodo.25226664))
- **ORCID Synced:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648) (auto-synced via DataCite)
- **GitHub Release (`v1.0.0`):** [`releases/tag/v1.0.0`](https://github.com/0thernes/erdos-142-all-order-lasserre/releases/tag/v1.0.0)
- **Live Ubuntu CI Run:** [`actions/runs/49482664734`](https://github.com/0thernes/erdos-142-all-order-lasserre/actions/runs/49482664734) (PASS)
- **Software Heritage:** `swh:1:snp:251b2d986422d89f25126d527b4ad0b50df733e4`

## Quickstart
```powershell
lake build
python ..\run_six_kernels_titan.py .
python verify_all_order_lasserre.py
```
