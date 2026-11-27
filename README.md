# Bi-Symmetric ($C_{2v}$) Spatial 5-Body Central Configurations (Version 2)

Machine-checked **Lean `v4.36.0` (`Mathlib4`)** formalization, **certified complete 2D outward-rounded interval + Krawczyk** Rust enumerator, **`pandsysroots v0.34.0`** polynomial-system cross-check, and independent **220-digit** arbitrary-precision verification for Smale's 6th Problem in 3D ($N = 5$ bi-symmetric $C_{2v}$ configurations).

> This repository is **Version 2**, strengthening every analytical, topological, computational, and formal aspect of Version 1 ([`spatial5-c2v-central-configurations`](https://github.com/ivan-fr/spatial5-c2v-central-configurations)). In particular, Version 2 adds:
> 1. **Certified complete real enumeration** on all of $\mathcal{D}^+ \cup \mathcal{D}^-$ via an outward-rounded IEEE-754 interval branch-and-bound + 2D Krawczyk certifier (`src/complete2d.rs`) coupled with Lean-proved analytic boundary collars (`complete = true` on all 10 benchmarks, reporting `pandsysroots`'s `complete` flag honestly as an independent cross-check).
> 2. **Purely analytical Brouwer degree proof** ($\deg(F, \mathcal{D}^+, 0) = +1$, $\deg(F, \mathcal{D}^-, 0) = -1$) via explicit straight-line boundary homotopies to $G^+$ and $G^-$ — zero dependence on numerical root enumeration — with boundary non-vanishing and model-map uniqueness formalized in Lean 4 (`Spatial5C2v/DegreeHomotopy.lean`).
> 3. **Automatic strict 3D Euclidean realizability** (`automatic_strict_3D_realizability` in `Spatial5C2v/DziobekReduction.lean`): every real zero of $(F_1, F_2) = (0, 0)$ in $\mathcal{D}^+ \cup \mathcal{D}^-$ automatically satisfies $4c^2 > a^2$ and $4d^2 > b^2$ for all positive masses.
> 4. **Global topological compactness** (`real_zeros_compact_Dplus`, `real_zeros_compact_Dminus`) and **exhaustive 31-subset finite complex collision-ray elimination** formalized in Lean 4 (`Spatial5C2v/CompactnessAndRays.lean`), plus exact symbolic resultant elimination for the real cube-root branch of homogeneous infinity rays (`scripts/verify_infinity_rays.py`).
> 5. **Lean 4 certification of 6 genuinely non-isometric spatial configurations** at asymmetric masses $(20, 20, 19, 19, 1)$ (`Spatial5C2v/AsymmetricSixRoots.lean`), complementing the 6 labeled $C_{2v}$ configurations (4 unlabeled $O(3)$-shapes) at $(5, 5, 5, 5, 1)$ (`Spatial5C2v/SixRootsCertified.lean`), and Lean 4 certification of the exact degree-6 minimal polynomial $P(m_p^*) = 0$ (`Spatial5C2v/DualPitchfork.lean`).

## Verification Architecture & Scope

| Component | Exact Scope & Guarantee | Artifact |
|---|---|---|
| **Lean 4.36.0 (`Mathlib4`)** | Dziobek $\to$ Newton reconstruction, `no_zero_height`, **automatic strict 3D realizability** ($4c^2>a^2, 4d^2>b^2$), **global `IsCompact` real zero sets** on $\mathcal{D}^\pm$ for all $m_1, m_2, m_5 > 0$, **global straight-line boundary homotopies** $H_t^\pm \neq 0$ + unique zeros & exact Jacobian signs of $G^\pm$, all symmetry classes of all **31 finite complex collision subsets**, both exact pitchfork thresholds $m_c, m_p^*$ + degree-6 minimal polynomial $P(m_p^*) = 0$, **6 labeled** configs at $(5,5,5,5,1)$ (4 $O(3)$-shapes), **6 genuinely non-isometric** configs at $(20,20,19,19,1)$. Zero `sorry`, zero `native_decide`, axioms `[propext, Classical.choice, Quot.sound]` only. | `lean/Spatial5C2v/*.lean` |
| **Classical Topology Bridge** | Brouwer degree homotopy invariance in $\mathbb{R}^2$ applied to the Lean-verified boundary homotopies $H_t^\pm$ yields $\deg(F, \mathcal{D}^+, 0) = +1$, $\deg(F, \mathcal{D}^-, 0) = -1$, hence $\ge 2$ strictly spatial $C_{2v}$ central configurations for every $(m_1, m_2, m_5) \in \mathbb{R}_{>0}^3$. | Paper Theorem 3.2 |
| **Rust 2D Outward-Rounded Interval + Krawczyk** | **Certified complete real enumeration** (`complete = true`) of all strictly spatial $C_{2v}$ configurations on $\mathcal{D}^+ \cup \mathcal{D}^-$ across all 10 benchmark mass triples, proving exact counts $(6, 6, 4, 4, 2, 2, 2, 4, 4, 4)$, exact $(\mathcal{D}^+, \mathcal{D}^-)$ splits, and exact Brouwer degree sums $(+1, -1)$. | `src/complete2d.rs` |
| **Rust `pandsysroots v0.34.0`** | Independent 7-variable Cartesian polynomial-system root certification cross-checking every benchmark (reports `sol.complete` transparently; degenerate $z_1=z_2=0$ components prevent polynomial-system completeness on the 7-var formulation). | `src/main.rs` |
| **Python 220-Digit Verifier** | Independent 220-digit Cartesian 15-equation verification of all 38 configurations across all 10 benchmarks ($< 10^{-190}$ residual), $m_c$, $m_p^*$, $|P(m_p^*)| < 10^{-190}$, and $\mu_{\mathrm{crit}}^+$. | `verify_200digits.py` |
| **SymPy Resultant Checker** | Irreducibility of $P(m)$ over $\mathbb{Q}$ and exact $\mathbb{Z}[\mu]$ resultant elimination of the real cube-root branch of homogeneous infinity rays. | `scripts/verify_infinity_rays.py` |

## Reproduce All Verifications

```bash
# 1. Lean 4.36.0 formal proofs (all 6 modules) + axiom audit
cd lean && lake exe cache get && lake build Spatial5C2v

# 2. Rust certified complete 2D interval/Krawczyk + pandsysroots v0.34.0 cross-check
cargo run --release
# (Or run only the 0.05s certified complete 2D enumerator:)
cargo run --release -- --2d-only

# 3. Independent 220-digit Cartesian 15-equation verification (all 10 benchmarks)
python3 verify_200digits.py

# 4. Symbolic resultant & irreducibility checks (requires sympy)
python3 scripts/verify_infinity_rays.py
```

## Paper

- PDF: [`paper/Spatial5_C2v_Central_Configurations_v2.pdf`](paper/Spatial5_C2v_Central_Configurations_v2.pdf)
- Pure 7-bit ASCII AMS LaTeX source: [`paper/Spatial5_C2v_Central_Configurations_v2.tex`](paper/Spatial5_C2v_Central_Configurations_v2.tex)

## Author

Ivan Besevic (`ivan.besevic@edu.esiee-it.fr`), ESIEE-IT, France.
