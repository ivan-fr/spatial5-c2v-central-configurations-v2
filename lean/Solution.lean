module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Compactness.Compact
import Spatial5C2v

public section

/-!
# Proved Solution Module (`Spatial5C2v.Spec`)

This module supplies the complete, sorry-free proofs for all ten headline theorems stated in
`Challenge.lean` by delegating to the full formalization in `Spatial5C2v`. Every definition
below matches `Challenge.lean` verbatim so that `lake comparator` verifies exact syntactic and
definitional agreement using only `[propext, Quot.sound, Classical.choice]`.
-/

namespace Spatial5C2v.Spec

/-! ## Section 1: Raw 3D Newtonian 5-Body Definitions -/

/-- Raw Euclidean distance `‖p - q‖` in `ℝ³`. -/
@[expose] noncomputable def dist3D (p q : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ c : Fin 3, (p c - q c) ^ 2)

/-- Total mass `M = ∑_{i : Fin 5} m_i`. -/
@[expose] def totalMass (m : Fin 5 → ℝ) : ℝ :=
  ∑ i : Fin 5, m i

/-- Raw 3D center of mass `r_cm = (∑_i m_i r_i) / M`. -/
@[expose] noncomputable def centerOfMass3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) (c : Fin 3) : ℝ :=
  (∑ i : Fin 5, m i * r i c) / totalMass m

/-- Raw 3D Newtonian gravitational acceleration on body `i`, component `c`:
    `F_i(r)_c = ∑_{j ≠ i} m_j (r_j - r_i)_c / ‖r_j - r_i‖³`. -/
@[expose] noncomputable def newtonAccel3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ)
    (i : Fin 5) (c : Fin 3) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, m j * (r j c - r i c) / dist3D (r j) (r i) ^ 3

/-- Raw 15-component 3D Newtonian 5-body central-configuration predicate:
    collision-free (`‖r_i - r_j‖ > 0` for all `i ≠ j`) and all 15 Cartesian force-balance
    equations `F_i(r)_c + λ (r_i - r_cm)_c = 0` hold for all `i : Fin 5`, `c : Fin 3`. -/
@[expose] def IsCentralConfig3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) (lam : ℝ) : Prop :=
  (∀ i j : Fin 5, i ≠ j → 0 < dist3D (r i) (r j)) ∧
  (∀ (i : Fin 5) (c : Fin 3),
    newtonAccel3D m r i c + lam * (r i c - centerOfMass3D m r c) = 0)

/-- Strict 3D non-coplanarity: no affine plane `n · p = d` (`n ≠ 0`) contains all 5 bodies. -/
@[expose] def IsNonCoplanar3D (r : Fin 5 → Fin 3 → ℝ) : Prop :=
  ¬ ∃ (nx ny nz d : ℝ), (nx ≠ 0 ∨ ny ≠ 0 ∨ nz ≠ 0) ∧
    ∀ i : Fin 5, nx * r i 0 + ny * r i 1 + nz * r i 2 = d

/-- Moment of inertia `I(r) = ∑_i m_i ‖r_i - r_cm‖²`. -/
@[expose] noncomputable def momentOfInertia3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 5, m i * ∑ c : Fin 3, (r i c - centerOfMass3D m r c) ^ 2

/-- Newtonian gravitational potential `U(r) = (1/2) ∑_i ∑_{j ≠ i} m_i m_j / ‖r_i - r_j‖`. -/
@[expose] noncomputable def potential3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j ∈ Finset.univ.erase i, m i * m j / dist3D (r i) (r j)

/-- The 5-body mass vector `(m1, m1, m2, m2, m5)` as `Fin 5 → ℝ`. -/
@[expose] def c2vMasses (m1 m2 m5 : ℝ) : Fin 5 → ℝ :=
  ![m1, m1, m2, m2, m5]

/-! ## Section 2: Reduced Two-Variable Dziobek Definitions -/

/-- Auxiliary real power `phi(t) = t^(-2/3)` for `t > 0`. -/
@[expose] noncomputable def phi (t : ℝ) : ℝ := t ^ (-(2 : ℝ) / 3)

/-- First reduced Dziobek equation `F1(m1, m2, m5, u, v)` for arbitrary positive masses. -/
@[expose] noncomputable def F1 (m1 m2 m5 u v : ℝ) : ℝ :=
  let a2 := phi (1 - u ^ 2)
  let e2 := phi (1 - u * v)
  let c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  let d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  m1 * u * (4 * c2 - a2) + 2 * m2 * v * (c2 + d2 - e2)

/-- Second reduced Dziobek equation `F2(m1, m2, m5, u, v)` for arbitrary positive masses. -/
@[expose] noncomputable def F2 (m1 m2 m5 u v : ℝ) : ℝ :=
  let b2 := phi (1 - v ^ 2)
  let e2 := phi (1 - u * v)
  let c2 := phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5)
  let d2 := phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5)
  m2 * v * (4 * d2 - b2) + 2 * m1 * u * (c2 + d2 - e2)

/-- Open domain `D⁺ = (0, 1) × (0, 1)` (convex-interior `(4,1)` type: `z1 * z2 < 0`). -/
@[expose] def Dplus : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1}

/-- Open domain `D⁻ = {(u, v) ∈ (0, 1) × (-1, 0) : t_c > 0, t_d > 0}`
    (pyramidal/bipyramidal `(3,2)` type: `z1 * z2 > 0`). -/
@[expose] def Dminus (m1 m2 m5 : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ -1 < p.2 ∧ p.2 < 0 ∧
       0 < m5 + 2 * m1 * p.1 ^ 2 + 2 * m2 * p.1 * p.2 ∧
       0 < m5 + 2 * m1 * p.1 * p.2 + 2 * m2 * p.2 ^ 2}

/-! ## Section 3: Exact Dual Pitchfork Threshold Definitions -/

/-- Exact regular-tetrahedron-plus-center pitchfork threshold `m_c = 81 / (512 - 84√6)`. -/
@[expose] noncomputable def m_c : ℝ := 81 / (512 - 84 * Real.sqrt 6)

/-- Constant `R = 16√6 / 9` governing the regular-tetrahedron-plus-center branch. -/
@[expose] noncomputable def regTetR : ℝ := 16 * Real.sqrt 6 / 9

/-- Squared Dziobek coordinate `u(m5)^2 = (R - 1) / (R + 4 / m5)` along the regular
    tetrahedron + center branch for `(1, 1, 1, 1, m5)`. -/
@[expose] noncomputable def regTetU2 (m5 : ℝ) : ℝ :=
  (regTetR - 1) / (regTetR + 4 / m5)

/-- Normalized antisymmetric pitchfork eigenvalue `λ_tet(m5)` of the regular tetrahedron + center. -/
@[expose] noncomputable def regTetEig (m5 : ℝ) : ℝ :=
  let u2 := regTetU2 m5
  let tc := 1 + 4 * u2 / m5
  1 - 4 * u2 / (m5 * tc) - 4 * u2 / (3 * (1 - u2))

/-- Antisymmetric perturbation mode `ε ↦ F1(1,1,m5, u+ε, u-ε) - F2(1,1,m5, u+ε, u-ε)`
    along the regular tetrahedron + center branch. -/
@[expose] noncomputable def regTetAntisymMode (m5 ε : ℝ) : ℝ :=
  let u := Real.sqrt (regTetU2 m5)
  F1 1 1 m5 (u + ε) (u - ε) - F2 1 1 m5 (u + ε) (u - ε)

/-- Exact unnormalized antisymmetric eigenvalue `g'_tet(m5, 0) = 2 φ(1 - u^2) λ_tet(m5)`. -/
@[expose] noncomputable def regTetUnnormEig (m5 : ℝ) : ℝ :=
  2 * phi (1 - regTetU2 m5) * regTetEig m5

/-- Exact squared Dziobek coordinate `u_*^2 = (9 - 4√2) / 7` of the square pyramid. -/
@[expose] noncomputable def u_sq_sq : ℝ := (9 - 4 * Real.sqrt 2) / 7

/-- Exact degree-6 integer polynomial satisfied by `m_p*`. -/
@[expose] def squarePyramidMinPoly (m : ℝ) : ℝ :=
  27854687 * m ^ 6 - 303125760 * m ^ 5 + 1280885760 * m ^ 4 -
  2621960192 * m ^ 3 + 2640052224 * m ^ 2 - 1189085184 * m + 205520896

/-- Exact square-pyramid edge length squared `e_*^2 = φ(1 + u_*^2)`. -/
@[expose] noncomputable def e_sq_sq : ℝ := phi (1 + u_sq_sq)

/-- Exact closed-form square-pyramid pitchfork critical mass `m_p*`. -/
@[expose] noncomputable def m_p_star : ℝ := 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e_sq_sq)

/-- Square-pyramid pitchfork eigenvalue function `λ_pyr(m5)`. -/
@[expose] noncomputable def sqPyrEig (m5 : ℝ) : ℝ :=
  16 - 8 * e_sq_sq - (8 / 3) * (u_sq_sq / (1 - u_sq_sq)) * (2 * e_sq_sq) - 64 * u_sq_sq / (3 * m5)

/-- Symmetry-breaking perturbation mode `ε ↦ F1(1,1,m5, u_*+ε, -u_*+ε) + F2(1,1,m5, u_*+ε, -u_*+ε)`
    along the square-pyramid branch in `D⁻`. -/
@[expose] noncomputable def sqPyrAntisymMode (m5 ε : ℝ) : ℝ :=
  let u := Real.sqrt u_sq_sq
  F1 1 1 m5 (u + ε) (-u + ε) + F2 1 1 m5 (u + ε) (-u + ε)

/-! ## Section 4: Headline Theorems (Proved via `Spatial5C2v`) -/

theorem lagrange_inertia_identity (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ)
    (hM : totalMass m ≠ 0) :
    2 * totalMass m * momentOfInertia3D m r =
      ∑ i : Fin 5, ∑ j : Fin 5, m i * m j * dist3D (r i) (r j) ^ 2 :=
  Spatial5C2v.lagrange_inertia_identity m r hM

theorem virial_identity_3D (m : Fin 5 → ℝ) (r : Fin 5 → Fin 3 → ℝ) (lam : ℝ)
    (hcc : IsCentralConfig3D m r lam) :
    lam * momentOfInertia3D m r = potential3D m r :=
  Spatial5C2v.virial_identity_3D m r lam hcc

theorem six_asymmetric_raw_15D_central_configurations :
    ∃ rs : Fin 6 → (Fin 5 → Fin 3 → ℝ),
      (∀ k : Fin 6, IsCentralConfig3D (c2vMasses 20 19 1) (rs k) 79) ∧
      (∀ k : Fin 6, IsNonCoplanar3D (rs k)) ∧
      (∀ k1 k2 : Fin 6, k1 ≠ k2 →
        ¬ ∃ (s : ℝ) (σ : Equiv.Perm (Fin 5)),
          0 < s ∧
          (∀ i : Fin 5, c2vMasses 20 19 1 (σ i) = c2vMasses 20 19 1 i) ∧
          (∀ i j : Fin 5, dist3D (rs k1 (σ i)) (rs k1 (σ j)) = s * dist3D (rs k2 i) (rs k2 j))) :=
  Spatial5C2v.six_asymmetric_raw_15D_central_configurations

theorem six_symmetric_raw_15D_central_configurations :
    ∃ rs : Fin 6 → (Fin 5 → Fin 3 → ℝ),
      (∀ k : Fin 6, IsCentralConfig3D (c2vMasses 5 5 1) (rs k) 21) ∧
      (∀ k : Fin 6, IsNonCoplanar3D (rs k)) ∧
      (∀ k1 k2 : Fin 6, k1 ≠ k2 → dist3D (rs k1 0) (rs k1 1) ≠ dist3D (rs k2 0) (rs k2 1)) :=
  Spatial5C2v.six_symmetric_raw_15D_central_configurations

theorem automatic_strict_3D_realizability {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hF1 : F1 m1 m2 m5 u v = 0) (hF2 : F2 m1 m2 m5 u v = 0) :
    phi (1 - u ^ 2) < 4 * phi (1 + (2 * m1 * u ^ 2 + 2 * m2 * u * v) / m5) ∧
    phi (1 - v ^ 2) < 4 * phi (1 + (2 * m1 * u * v + 2 * m2 * v ^ 2) / m5) :=
  Spatial5C2v.automatic_strict_3D_realizability hm1 hm2 hm5 hdom hF1 hF2

theorem dziobek_zero_to_raw_15D {m1 m2 m5 u v : ℝ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5)
    (hdom : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus m1 m2 m5)
    (hF1 : F1 m1 m2 m5 u v = 0) (hF2 : F2 m1 m2 m5 u v = 0) :
    ∃ r : Fin 5 → Fin 3 → ℝ,
      IsCentralConfig3D (c2vMasses m1 m2 m5) r (2 * m1 + 2 * m2 + m5) ∧
      IsNonCoplanar3D r :=
  Spatial5C2v.dziobek_zero_to_raw_15D hm1 hm2 hm5 hdom hF1 hF2

theorem real_zeros_compact_Dplus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    IsCompact {p ∈ Dplus | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} :=
  Spatial5C2v.real_zeros_compact_Dplus hm1 hm2 hm5

theorem real_zeros_compact_Dminus {m1 m2 m5 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) (hm5 : 0 < m5) :
    IsCompact {p ∈ Dminus m1 m2 m5 | F1 m1 m2 m5 p.1 p.2 = 0 ∧ F2 m1 m2 m5 p.1 p.2 = 0} :=
  Spatial5C2v.real_zeros_compact_Dminus hm1 hm2 hm5

theorem regTet_pitchfork_transverse :
    (∀ m5 : ℝ, 0 < m5 →
      HasDerivAt (regTetAntisymMode m5) (regTetUnnormEig m5) 0 ∧
      HasDerivAt regTetEig (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m5 + 4) ^ 2)) m5 ∧
      -(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m5 + 4) ^ 2) < 0 ∧
      (regTetUnnormEig m5 = 0 ↔ m5 = m_c) ∧
      (0 < regTetUnnormEig m5 ↔ m5 < m_c) ∧
      (regTetUnnormEig m5 < 0 ↔ m_c < m5)) ∧
    HasDerivAt regTetUnnormEig
      (2 * phi (1 - regTetU2 m_c) *
        (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m_c + 4) ^ 2))) m_c :=
  Spatial5C2v.regTet_pitchfork_transverse

theorem sqPyr_pitchfork_transverse :
    (1.677 < m_p_star ∧ m_p_star < 1.678) ∧
    squarePyramidMinPoly m_p_star = 0 ∧
    (∀ m5 : ℝ, 0 < m5 →
      HasDerivAt (sqPyrAntisymMode m5) (sqPyrEig m5) 0 ∧
      HasDerivAt sqPyrEig (64 * u_sq_sq / (3 * m5 ^ 2)) m5 ∧
      0 < 64 * u_sq_sq / (3 * m5 ^ 2) ∧
      (sqPyrEig m5 = 0 ↔ m5 = m_p_star) ∧
      (sqPyrEig m5 < 0 ↔ m5 < m_p_star) ∧
      (0 < sqPyrEig m5 ↔ m_p_star < m5)) :=
  Spatial5C2v.sqPyr_pitchfork_transverse

end Spatial5C2v.Spec
