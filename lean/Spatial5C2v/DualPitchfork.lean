module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
public import Spatial5C2v.DziobekReduction

public section

/-!
# Exact Closed-Form Dual Pitchfork Bifurcation Thresholds ($m_c$ and $m_p^*$) & `HasDerivAt` Analysis

On the equal-pair mass line $(m_1, m_1, m_2, m_2, m_5) = (1, 1, 1, 1, m_5)$:
1. **Regular Tetrahedron + Center** ($\mathcal{D}^+$): exists as an exact zero of $(F_1, F_2)$
   for all $m_5 > 0$, with antisymmetric perturbation mode
   $g_{\mathrm{tet}}(m_5, \varepsilon) = F_1(1, 1, m_5, u+\varepsilon, u-\varepsilon) -
   F_2(1, 1, m_5, u+\varepsilon, u-\varepsilon)$ certified via `HasDerivAt` to satisfy
   $g'_{\mathrm{tet}}(m_5, 0) = 2\phi(1 - u^2)\lambda_{\mathrm{tet}}(m_5)$.
   This eigenvalue vanishes **if and only if**
   $$m_5 = m_c = \frac{81}{512 - 84\sqrt{6}} = \frac{10368 + 1701\sqrt{6}}{54952} \approx 0.26449596,$$
   and crosses zero strictly transversely (`HasDerivAt` derivative $\lambda'_{\mathrm{tet}}(m_5) < 0$
   for all $m_5 > 0$, and strictly negative unnormalized slope at $m_5 = m_c$).
2. **Square Pyramid** ($\mathcal{D}^-$): exists as an exact zero of $(F_1, F_2)$ for all $m_5 > 0$
   with $m_5$-independent Dziobek coordinate $u_*^2 = \frac{9 - 4\sqrt{2}}{7}$ and
   $e_*^2 = \phi(1 + u_*^2) = \left(\frac{9 + 4\sqrt{2}}{32}\right)^{1/3}$.
   Its symmetry-breaking perturbation mode
   $g_{\mathrm{pyr}}(m_5, \varepsilon) = F_1(1, 1, m_5, u_*+\varepsilon, -u_*+\varepsilon) +
   F_2(1, 1, m_5, u_*+\varepsilon, -u_*+\varepsilon)$ is certified via `HasDerivAt` to satisfy
   $g'_{\mathrm{pyr}}(m_5, 0) = \lambda_{\mathrm{pyr}}(m_5)$, which vanishes **if and only if**
   $$m_5 = m_p^* = \frac{4 u_*^2}{3 - (\sqrt{2} + 1) e_*^2} \approx 1.67718880,$$
   and crosses zero strictly transversely (`HasDerivAt` derivative
   $\lambda'_{\mathrm{pyr}}(m_5) = \frac{64 u_*^2}{3 m_5^2} > 0$ for all $m_5 > 0$).
3. **Exact Degree-6 Minimal Polynomial** (`square_pyramid_minpoly_root`):
   $P(m_p^*) = 0$ where
   $$P(m) = 27854687 m^6 - 303125760 m^5 + 1280885760 m^4 - 2621960192 m^3 + 2640052224 m^2 - 1189085184 m + 205520896.$$
-/

namespace Spatial5C2v

/-! ## Private `HasDerivAt` Helpers for `phi(t) = t^(-2/3)` -/

private lemma hasDerivAt_phi_local {t : ℝ} (ht : 0 < t) :
    HasDerivAt phi (-(2 : ℝ) / 3 * phi t / t) t := by
  unfold phi
  have hd := Real.hasDerivAt_rpow_const (p := -(2 : ℝ) / 3) (Or.inl (ne_of_gt ht))
  refine hd.congr_deriv ?_
  have h1 : t ^ (-(2 : ℝ) / 3 - 1) = t ^ (-(2 : ℝ) / 3) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  rw [h1]; ring

private lemma hasDerivAt_phi_comp_local {f : ℝ → ℝ} {f' s : ℝ}
    (hf : HasDerivAt f f' s) (hpos : 0 < f s) :
    HasDerivAt (fun t => phi (f t)) (-(2 : ℝ) / 3 * phi (f s) / f s * f') s := by
  simpa only [Function.comp_def] using (hasDerivAt_phi_local hpos).comp s hf

/-! ## Part 1: Exact Regular Tetrahedron + Center Pitchfork Threshold `m_c` -/

@[expose] noncomputable def m_c : ℝ := 81 / (512 - 84 * Real.sqrt 6)

lemma sqrt6_bounds : (2.44948 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < (2.44949 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem m_c_rationalized : m_c = (10368 + 1701 * Real.sqrt 6) / 54952 := by
  unfold m_c
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hden : 512 - 84 * Real.sqrt 6 ≠ 0 := by
    have := sqrt6_bounds.2; linarith
  rw [div_eq_div_iff hden (by norm_num)]
  nlinarith

theorem m_c_bounds : (0.2644 : ℝ) < m_c ∧ m_c < (0.2646 : ℝ) := by
  rw [m_c_rationalized]
  have ⟨h1, h2⟩ := sqrt6_bounds
  constructor <;> linarith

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

/-- Closed-form rational simplification of `regTetEig m5` for all `m5 > 0`. -/
lemma regTetEig_closed_form {m5 : ℝ} (hm5 : 0 < m5) :
    regTetEig m5 =
      -(12 * ((512 - 84 * Real.sqrt 6) * m5 - 81)) /
      (432 * Real.sqrt 6 * (m5 + 4)) := by
  unfold regTetEig regTetU2 regTetR
  dsimp only
  set R := 16 * Real.sqrt 6 / 9
  set u2 := (R - 1) / (R + 4 / m5)
  set tc := 1 + 4 * u2 / m5
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hR_gt1 : 1 < R := by dsimp only [R]; have := sqrt6_bounds.1; linarith
  have hden1 : 0 < R + 4 / m5 := by positivity
  have h1mu2 : 1 - u2 = (1 + 4 / m5) / (R + 4 / m5) := by
    dsimp only [u2]; field_simp [ne_of_gt hden1]; ring
  have htc : tc = R * (1 - u2) := by
    dsimp only [tc]; rw [h1mu2]; dsimp only [u2]
    field_simp [ne_of_gt hden1, ne_of_gt hm5]; ring
  have hm54 : 0 < m5 + 4 := by linarith
  have hs6_pos : 0 < Real.sqrt 6 := by linarith [sqrt6_bounds.1]
  rw [htc]; dsimp only [u2]; rw [h1mu2]; dsimp only [R]
  field_simp [ne_of_gt hm5, ne_of_gt hden1, ne_of_gt hm54, ne_of_gt hs6_pos]
  nlinarith [hsq6]

theorem reg_tet_pitchfork_iff {m5 : ℝ} (hm5 : 0 < m5) :
    let R := 16 * Real.sqrt 6 / 9
    let u2 := (R - 1) / (R + 4 / m5)
    let tc := 1 + 4 * u2 / m5
    (1 - 4 * u2 / (m5 * tc) - 4 * u2 / (3 * (1 - u2)) = 0) ↔ m5 = m_c := by
  change regTetEig m5 = 0 ↔ m5 = m_c
  rw [regTetEig_closed_form hm5]
  have hden_mc : 0 < 512 - 84 * Real.sqrt 6 := by
    have := sqrt6_bounds.2; linarith
  have hpos_den : 0 < 432 * Real.sqrt 6 * (m5 + 4) := by
    have := sqrt6_bounds.1; positivity
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hnum | hden
    · have h0 : (512 - 84 * Real.sqrt 6) * m5 - 81 = 0 := by linarith
      unfold m_c
      rw [eq_div_iff (ne_of_gt hden_mc)]
      linarith
    · linarith
  · intro hm
    left
    rw [hm]
    unfold m_c
    have hden_ne : 512 - 84 * Real.sqrt 6 ≠ 0 := ne_of_gt hden_mc
    field_simp [hden_ne]
    ring

/-- Basic positivity and `phi`-ratio identities along the regular tetrahedron + center branch. -/
lemma regTet_branch_identities {m5 : ℝ} (hm5 : 0 < m5) :
    0 < regTetU2 m5 ∧ regTetU2 m5 < 1 ∧
    1 + 4 * regTetU2 m5 / m5 = regTetR * (1 - regTetU2 m5) ∧
    0 < 1 + 4 * regTetU2 m5 / m5 ∧
    phi (1 + 4 * regTetU2 m5 / m5) = (3 / 8 : ℝ) * phi (1 - regTetU2 m5) := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hR_gt1 : 1 < regTetR := by
    unfold regTetR; have := sqrt6_bounds.1; linarith
  have h4m : 0 < 4 / m5 := div_pos (by norm_num) hm5
  have hden : 0 < regTetR + 4 / m5 := by linarith
  have hu2_pos : 0 < regTetU2 m5 := by
    unfold regTetU2; exact div_pos (by linarith) hden
  have hu2_lt1 : regTetU2 m5 < 1 := by
    unfold regTetU2; rw [div_lt_one hden]; linarith
  have h1mu2 : 1 - regTetU2 m5 = (1 + 4 / m5) / (regTetR + 4 / m5) := by
    unfold regTetU2; field_simp [ne_of_gt hden]; ring
  have htc_eq : 1 + 4 * regTetU2 m5 / m5 = regTetR * (1 - regTetU2 m5) := by
    rw [h1mu2]; unfold regTetU2; field_simp [ne_of_gt hden, ne_of_gt hm5]; ring
  have hta_pos : 0 < 1 - regTetU2 m5 := by linarith
  have htc_pos : 0 < 1 + 4 * regTetU2 m5 / m5 := by rw [htc_eq]; positivity
  have hphi_ratio : phi (1 + 4 * regTetU2 m5 / m5) = (3 / 8 : ℝ) * phi (1 - regTetU2 m5) := by
    have hR2 : regTetR ^ 2 = (8 / 3 : ℝ) ^ 3 := by
      unfold regTetR
      have : (16 * Real.sqrt 6 / 9) ^ 2 = 256 * Real.sqrt 6 ^ 2 / 81 := by ring
      rw [this, hsq6]; norm_num
    have hcub : phi (1 + 4 * regTetU2 m5 / m5) ^ 3 = ((3 / 8 : ℝ) * phi (1 - regTetU2 m5)) ^ 3 := by
      have h1 := phi_cube_mul_sq htc_pos
      have h2 := phi_cube_mul_sq hta_pos
      have hta2 : (1 - regTetU2 m5) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hta_pos)
      have htc2 : (1 + 4 * regTetU2 m5 / m5) ^ 2 = (8 / 3 : ℝ) ^ 3 * (1 - regTetU2 m5) ^ 2 := by
        rw [htc_eq, mul_pow, hR2]
      rw [htc2] at h1
      apply mul_right_cancel₀ hta2
      linarith
    exact eq_of_cube_eq (phi_pos htc_pos) (by positivity [phi_pos hta_pos]) hcub
  exact ⟨hu2_pos, hu2_lt1, htc_eq, htc_pos, hphi_ratio⟩

/-- The regular tetrahedron + center `(u, u)` is an exact zero of `(F1, F2)` in `D⁺`
    for every `m5 > 0`. -/
theorem regTet_branch_is_zero {m5 : ℝ} (hm5 : 0 < m5) :
    let u := Real.sqrt (regTetU2 m5)
    (u, u) ∈ Dplus ∧ F1 1 1 m5 u u = 0 ∧ F2 1 1 m5 u u = 0 := by
  have ⟨hu2_pos, hu2_lt1, _, _, hphi_ratio⟩ := regTet_branch_identities hm5
  intro u
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu2_pos
  have hu_sq : u ^ 2 = regTetU2 m5 := Real.sq_sqrt (le_of_lt hu2_pos)
  have hu_lt1 : u < 1 := by
    dsimp only [u]; rw [Real.sqrt_lt' (by norm_num)]; linarith
  have htc_rew : 1 + (2 * 1 * u ^ 2 + 2 * 1 * u * u) / m5 = 1 + 4 * regTetU2 m5 / m5 := by
    have : 2 * 1 * u ^ 2 + 2 * 1 * u * u = 4 * u ^ 2 := by ring
    rw [this, hu_sq]
  have htd_rew : 1 + (2 * 1 * u * u + 2 * 1 * u ^ 2) / m5 = 1 + 4 * regTetU2 m5 / m5 := by
    have : 2 * 1 * u * u + 2 * 1 * u ^ 2 = 4 * u ^ 2 := by ring
    rw [this, hu_sq]
  have hte_rew : 1 - u * u = 1 - regTetU2 m5 := by rw [← sq, hu_sq]
  refine ⟨⟨hu_pos, hu_lt1, hu_pos, hu_lt1⟩, ?_, ?_⟩
  · unfold F1; rw [htc_rew, htd_rew, hte_rew, hu_sq, hphi_ratio]; ring
  · unfold F2; rw [htc_rew, htd_rew, hte_rew, hu_sq, hphi_ratio]; ring

/-- **GENUINE `HasDerivAt` FOR THE REGULAR TETRAHEDRON ANTISYMMETRIC MODE**:
    At every `m5 > 0`, differentiating `ε ↦ F1(1,1,m5, u+ε, u-ε) - F2(1,1,m5, u+ε, u-ε)`
    at `ε = 0` yields the exact analytical pitchfork eigenvalue `2 φ(1 - u^2) λ_tet(m5)`. -/
theorem hasDerivAt_regTet_antisymMode {m5 : ℝ} (hm5 : 0 < m5) :
    HasDerivAt (regTetAntisymMode m5) (regTetUnnormEig m5) 0 := by
  have ⟨hu2_pos, hu2_lt1, _, htc_pos, hphi_ratio⟩ := regTet_branch_identities hm5
  set u := Real.sqrt (regTetU2 m5)
  have hu_sq : u ^ 2 = regTetU2 m5 := Real.sq_sqrt (le_of_lt hu2_pos)
  have hta_pos : 0 < 1 - regTetU2 m5 := by linarith
  have hdu : HasDerivAt (fun ε : ℝ => u + ε) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) u).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hdv : HasDerivAt (fun ε : ℝ => u - ε) (-1) 0 :=
    ((hasDerivAt_const (0 : ℝ) u).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hd_ta : HasDerivAt (fun ε : ℝ => 1 - (u + ε) ^ 2) (-2 * u) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hdu.pow 2)).congr_deriv ?_
    simp only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_tb : HasDerivAt (fun ε : ℝ => 1 - (u - ε) ^ 2) (2 * u) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hdv.pow 2)).congr_deriv ?_
    simp only [sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_te : HasDerivAt (fun ε : ℝ => 1 - (u + ε) * (u - ε)) 0 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hdu.mul hdv)).congr_deriv ?_
    simp only [add_zero, sub_zero]; ring
  have hd_tc : HasDerivAt (fun ε : ℝ => 1 + (2 * 1 * (u + ε) ^ 2 + 2 * 1 * (u + ε) * (u - ε)) / m5)
      (4 * u / m5) 0 := by
    have hnum : HasDerivAt (fun ε : ℝ => 2 * 1 * (u + ε) ^ 2 + 2 * 1 * (u + ε) * (u - ε)) (4 * u) 0 := by
      have h1 := (hdu.pow 2).const_mul (2 * 1 : ℝ)
      have h2 := (hdu.const_mul (2 * 1 : ℝ)).mul hdv
      refine (h1.add h2).congr_deriv ?_
      simp only [add_zero, sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hnum.div_const m5)).congr_deriv ?_
    ring
  have hd_td : HasDerivAt (fun ε : ℝ => 1 + (2 * 1 * (u + ε) * (u - ε) + 2 * 1 * (u - ε) ^ 2) / m5)
      (-4 * u / m5) 0 := by
    have hnum : HasDerivAt (fun ε : ℝ => 2 * 1 * (u + ε) * (u - ε) + 2 * 1 * (u - ε) ^ 2) (-4 * u) 0 := by
      have h1 := (hdu.const_mul (2 * 1 : ℝ)).mul hdv
      have h2 := (hdv.pow 2).const_mul (2 * 1 : ℝ)
      refine (h1.add h2).congr_deriv ?_
      simp only [add_zero, sub_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hnum.div_const m5)).congr_deriv ?_
    ring
  have hta0 : 1 - (u + 0) ^ 2 = 1 - regTetU2 m5 := by simp [hu_sq]
  have htb0 : 1 - (u - 0) ^ 2 = 1 - regTetU2 m5 := by simp [hu_sq]
  have hte0 : 1 - (u + 0) * (u - 0) = 1 - regTetU2 m5 := by simp [← sq, hu_sq]
  have htc0 : 1 + (2 * 1 * (u + 0) ^ 2 + 2 * 1 * (u + 0) * (u - 0)) / m5 = 1 + 4 * regTetU2 m5 / m5 := by
    simp only [add_zero, sub_zero]; rw [show 2 * 1 * u ^ 2 + 2 * 1 * u * u = 4 * u ^ 2 by ring, hu_sq]
  have htd0 : 1 + (2 * 1 * (u + 0) * (u - 0) + 2 * 1 * (u - 0) ^ 2) / m5 = 1 + 4 * regTetU2 m5 / m5 := by
    simp only [add_zero, sub_zero]; rw [show 2 * 1 * u * u + 2 * 1 * u ^ 2 = 4 * u ^ 2 by ring, hu_sq]
  have hd_pa := hasDerivAt_phi_comp_local hd_ta (by rw [hta0]; exact hta_pos)
  have hd_pb := hasDerivAt_phi_comp_local hd_tb (by rw [htb0]; exact hta_pos)
  have hd_pe := hasDerivAt_phi_comp_local hd_te (by rw [hte0]; exact hta_pos)
  have hd_pc := hasDerivAt_phi_comp_local hd_tc (by rw [htc0]; exact htc_pos)
  have hd_pd := hasDerivAt_phi_comp_local hd_td (by rw [htd0]; exact htc_pos)
  have hd_F1 := ((hdu.const_mul (1 : ℝ)).mul ((hd_pc.const_mul 4).sub hd_pa)).add
    ((hdv.const_mul (2 * 1 : ℝ)).mul ((hd_pc.add hd_pd).sub hd_pe))
  have hd_F2 := ((hdv.const_mul (1 : ℝ)).mul ((hd_pd.const_mul 4).sub hd_pb)).add
    ((hdu.const_mul (2 * 1 : ℝ)).mul ((hd_pc.add hd_pd).sub hd_pe))
  unfold regTetAntisymMode F1 F2
  refine (hd_F1.sub hd_F2).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hta0, htb0, hte0, htc0, htd0, hphi_ratio]
  simp only [add_zero, sub_zero]
  unfold regTetUnnormEig regTetEig
  dsimp only
  have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
  have htc_ne : 1 + 4 * regTetU2 m5 / m5 ≠ 0 := ne_of_gt htc_pos
  have hta_ne : 1 - regTetU2 m5 ≠ 0 := ne_of_gt hta_pos
  field_simp [hm5_ne, htc_ne, hta_ne]
  ring_nf
  rw [hu_sq]
  ring

/-- **GENUINE `HasDerivAt` FOR THE REGULAR TETRAHEDRON EIGENVALUE W.R.T. `m5`**:
    For every `m5 > 0`, `regTetEig` has exact analytical derivative
    `λ'_tet(m5) = -(2129 - 336√6) / (36√6 (m5 + 4)²)`. -/
theorem hasDerivAt_regTetEig {m5 : ℝ} (hm5 : 0 < m5) :
    HasDerivAt regTetEig (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m5 + 4) ^ 2)) m5 := by
  let g : ℝ → ℝ := fun m =>
    -(12 * ((512 - 84 * Real.sqrt 6) * m - 81)) / (432 * Real.sqrt 6 * (m + 4))
  have hfg : regTetEig =ᶠ[nhds m5] g := by
    filter_upwards [Ioi_mem_nhds hm5] with m hm
    exact regTetEig_closed_form hm
  have hnum : HasDerivAt (fun m : ℝ => -(12 * ((512 - 84 * Real.sqrt 6) * m - 81)))
      (-(12 * (512 - 84 * Real.sqrt 6))) m5 := by
    have h1 := ((hasDerivAt_id m5).const_mul (512 - 84 * Real.sqrt 6)).sub (hasDerivAt_const m5 (81 : ℝ))
    refine ((h1.const_mul (12 : ℝ)).neg).congr_deriv ?_; ring
  have hden : HasDerivAt (fun m : ℝ => 432 * Real.sqrt 6 * (m + 4)) (432 * Real.sqrt 6) m5 := by
    have h1 := (hasDerivAt_id m5).add (hasDerivAt_const m5 (4 : ℝ))
    refine (h1.const_mul (432 * Real.sqrt 6)).congr_deriv ?_; ring
  have hs6_pos : 0 < Real.sqrt 6 := by linarith [sqrt6_bounds.1]
  have hm54_pos : 0 < m5 + 4 := by linarith
  have hden_ne : 432 * Real.sqrt 6 * (m5 + 4) ≠ 0 := by positivity
  have hdg : HasDerivAt g (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m5 + 4) ^ 2)) m5 := by
    refine (hnum.div hden hden_ne).congr_deriv ?_
    field_simp [ne_of_gt hs6_pos, ne_of_gt hm54_pos]
    ring
  exact hdg.congr_of_eventuallyEq hfg

/-- Strict negativity of the analytical transversality slope `λ'_tet(m5)` for every `m5 > 0`. -/
theorem regTetEig_deriv_neg {m5 : ℝ} (hm5 : 0 < m5) :
    -(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m5 + 4) ^ 2) < 0 := by
  have ⟨hs1, hs2⟩ := sqrt6_bounds
  have hnum : 0 < 2129 - 336 * Real.sqrt 6 := by linarith
  have hden : 0 < 36 * Real.sqrt 6 * (m5 + 4) ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- Exact `HasDerivAt` and strict transversality (`< 0`) of the unnormalized antisymmetric
    derivative `m5 ↦ 2 φ(1 - u(m5)^2) λ_tet(m5)` at the critical mass `m5 = m_c`. -/
theorem hasDerivAt_regTet_unnormEig_at_mc :
    HasDerivAt regTetUnnormEig
      (2 * phi (1 - regTetU2 m_c) *
        (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m_c + 4) ^ 2))) m_c ∧
    2 * phi (1 - regTetU2 m_c) *
      (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m_c + 4) ^ 2)) < 0 := by
  have hmc_pos : 0 < m_c := by linarith [m_c_bounds.1]
  have ⟨_, hu2_lt1, _, _, _⟩ := regTet_branch_identities hmc_pos
  have hta_pos : 0 < 1 - regTetU2 m_c := by linarith
  have hR_gt1 : 1 < regTetR := by unfold regTetR; linarith [sqrt6_bounds.1]
  have hden_ne : regTetR + 4 / m_c ≠ 0 := by positivity
  have hd_inv : HasDerivAt (fun m : ℝ => 4 / m) (-4 / m_c ^ 2) m_c := by
    have h1 := (hasDerivAt_const m_c (4 : ℝ)).div (hasDerivAt_id m_c) (ne_of_gt hmc_pos)
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  have hd_u2 : HasDerivAt regTetU2
      ((regTetR - 1) * (4 / m_c ^ 2) / (regTetR + 4 / m_c) ^ 2) m_c := by
    unfold regTetU2
    have hden' : HasDerivAt (fun m : ℝ => regTetR + 4 / m) (-4 / m_c ^ 2) m_c :=
      ((hasDerivAt_const m_c regTetR).add hd_inv).congr_deriv (by ring)
    refine ((hasDerivAt_const m_c (regTetR - 1)).div hden' hden_ne).congr_deriv ?_; ring
  have hd_1mu2 : HasDerivAt (fun m => 1 - regTetU2 m)
      (-((regTetR - 1) * (4 / m_c ^ 2) / (regTetR + 4 / m_c) ^ 2)) m_c :=
    ((hasDerivAt_const m_c (1 : ℝ)).sub hd_u2).congr_deriv (by ring)
  have hd_pref : HasDerivAt (fun m => 2 * phi (1 - regTetU2 m)) _ m_c :=
    (hasDerivAt_phi_comp_local hd_1mu2 hta_pos).const_mul 2
  have hd_eig := hasDerivAt_regTetEig hmc_pos
  have heig0 : regTetEig m_c = 0 := (reg_tet_pitchfork_iff hmc_pos).mpr rfl
  refine ⟨?_, ?_⟩
  · unfold regTetUnnormEig
    refine (hd_pref.mul hd_eig).congr_deriv ?_
    rw [heig0]; ring
  · have hphi_pos : 0 < phi (1 - regTetU2 m_c) := phi_pos hta_pos
    have hderiv_neg := regTetEig_deriv_neg hmc_pos
    nlinarith

/-- **COMPLETE REGULAR-TETRAHEDRON TRANSVERSE PITCHFORK THEOREM**:
    Combines exact branch existence, `HasDerivAt` of the antisymmetric Dziobek mode at `ε = 0`,
    `HasDerivAt` transversality in `m5` (strictly negative slope), and strict sign change
    across `m_c`. -/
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
        (-(2129 - 336 * Real.sqrt 6) / (36 * Real.sqrt 6 * (m_c + 4) ^ 2))) m_c := by
  refine ⟨?_, hasDerivAt_regTet_unnormEig_at_mc.1⟩
  intro m5 hm5
  have ⟨_, hu2_lt1, _, _, _⟩ := regTet_branch_identities hm5
  have hphi_pos : 0 < phi (1 - regTetU2 m5) := phi_pos (by linarith)
  have hden_mc : 0 < 512 - 84 * Real.sqrt 6 := by linarith [sqrt6_bounds.2]
  have hden_pos : 0 < 432 * Real.sqrt 6 * (m5 + 4) := by have := sqrt6_bounds.1; positivity
  have hmc_def : (512 - 84 * Real.sqrt 6) * m_c = 81 := by
    unfold m_c; exact mul_div_cancel₀ _ (ne_of_gt hden_mc)
  have heig_fac : regTetEig m5 =
      -(12 * (512 - 84 * Real.sqrt 6) / (432 * Real.sqrt 6 * (m5 + 4))) * (m5 - m_c) := by
    rw [regTetEig_closed_form hm5, ← hmc_def]; ring
  have hcoeff_pos : 0 < 12 * (512 - 84 * Real.sqrt 6) / (432 * Real.sqrt 6 * (m5 + 4)) := by
    positivity
  have hunnorm_fac : regTetUnnormEig m5 =
      -(2 * phi (1 - regTetU2 m5) *
        (12 * (512 - 84 * Real.sqrt 6) / (432 * Real.sqrt 6 * (m5 + 4)))) * (m5 - m_c) := by
    unfold regTetUnnormEig; rw [heig_fac]; ring
  have hC_pos : 0 < 2 * phi (1 - regTetU2 m5) *
      (12 * (512 - 84 * Real.sqrt 6) / (432 * Real.sqrt 6 * (m5 + 4))) := by positivity
  refine ⟨hasDerivAt_regTet_antisymMode hm5, hasDerivAt_regTetEig hm5, regTetEig_deriv_neg hm5,
    ?_, ?_, ?_⟩
  · rw [hunnorm_fac]; constructor <;> intro h <;> nlinarith
  · rw [hunnorm_fac]; constructor <;> intro h <;> nlinarith
  · rw [hunnorm_fac]; constructor <;> intro h <;> nlinarith

/-! ## Part 2: Exact Square-Pyramid Pitchfork Threshold `m_p*` & Degree-6 Minimal Polynomial -/

@[expose] noncomputable def u_sq_sq : ℝ := (9 - 4 * Real.sqrt 2) / 7

lemma sqrt2_bounds : (1.414213 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1.414214 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem u_sq_sq_identities :
    0 < u_sq_sq ∧ u_sq_sq < 1 ∧
    u_sq_sq / (1 - u_sq_sq) = (2 * Real.sqrt 2 - 1) / 2 ∧
    (1 - u_sq_sq) ^ 2 * 8 = (1 + u_sq_sq) ^ 2 := by
  unfold u_sq_sq
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ⟨h1, h2⟩ := sqrt2_bounds
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have hden : 1 - (9 - 4 * Real.sqrt 2) / 7 ≠ 0 := by linarith
    rw [div_eq_div_iff hden (by norm_num)]
    nlinarith
  · nlinarith

theorem square_pyramid_pitchfork_exact {e2 : ℝ} (he2_pos : 0 < e2)
    (he2_cube : e2 ^ 3 = (9 + 4 * Real.sqrt 2) / 32) :
    let mp := 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)
    (0 < 3 - (Real.sqrt 2 + 1) * e2) ∧
    (1.677 < mp ∧ mp < 1.678) ∧
    (∀ m5 : ℝ, 0 < m5 →
      let eig := 16 - 8 * e2 - (8 / 3) * (u_sq_sq / (1 - u_sq_sq)) * (2 * e2) - 64 * u_sq_sq / (3 * m5)
      (eig = 0 ↔ m5 = mp) ∧ (eig < 0 ↔ m5 < mp) ∧ (0 < eig ↔ mp < m5)) := by
  have ⟨hs1, hs2⟩ := sqrt2_bounds
  have he2_bounds : (0.77083 : ℝ) < e2 ∧ e2 < (0.77085 : ℝ) := by
    constructor
    · by_contra h; push Not at h
      have hc : e2 ^ 3 ≤ 0.77083 ^ 3 := by nlinarith [sq_nonneg e2]
      linarith
    · by_contra h; push Not at h
      have hc : 0.77085 ^ 3 ≤ e2 ^ 3 := by nlinarith [sq_nonneg e2]
      linarith
  have hden_pos : 0 < 3 - (Real.sqrt 2 + 1) * e2 := by nlinarith
  have ⟨hu_pos, hu_lt1, hu_ratio, _⟩ := u_sq_sq_identities
  have hmp_bounds : 1.677 < 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2) ∧
                    4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2) < 1.678 := by
    unfold u_sq_sq
    constructor
    · rw [lt_div_iff₀ hden_pos]; nlinarith
    · rw [div_lt_iff₀ hden_pos]; nlinarith
  refine ⟨hden_pos, hmp_bounds, ?_⟩
  intro m5 hm5
  dsimp only
  have heig_simp :
      16 - 8 * e2 - 8 / 3 * (u_sq_sq / (1 - u_sq_sq)) * (2 * e2) - 64 * u_sq_sq / (3 * m5) =
      (16 / 3) * (3 - (Real.sqrt 2 + 1) * e2) * (m5 - 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)) / m5 := by
    rw [hu_ratio]
    have hD : 3 - (Real.sqrt 2 + 1) * e2 ≠ 0 := ne_of_gt hden_pos
    have hmul : 16 / 3 * (3 - (Real.sqrt 2 + 1) * e2) * (m5 - 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)) =
                16 / 3 * ((3 - (Real.sqrt 2 + 1) * e2) * m5 - 4 * u_sq_sq) := by
      rw [mul_assoc, mul_sub, mul_div_cancel₀ _ hD]
    rw [hmul]
    field_simp [ne_of_gt hm5]
    ring
  rw [heig_simp]
  have hfac_pos : 0 < (16 / 3) * (3 - (Real.sqrt 2 + 1) * e2) / m5 := by positivity
  have hrew : (16 / 3) * (3 - (Real.sqrt 2 + 1) * e2) *
      (m5 - 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)) / m5 =
      ((16 / 3) * (3 - (Real.sqrt 2 + 1) * e2) / m5) *
      (m5 - 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)) := by ring
  rw [hrew]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; rcases mul_eq_zero.mp h with h0 | h0
      · linarith
      · linarith
    · intro h; rw [h]; ring
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-- Exact degree-6 integer polynomial satisfied by `m_p*`. -/
@[expose] def squarePyramidMinPoly (m : ℝ) : ℝ :=
  27854687 * m ^ 6 - 303125760 * m ^ 5 + 1280885760 * m ^ 4 -
  2621960192 * m ^ 3 + 2640052224 * m ^ 2 - 1189085184 * m + 205520896

/-- Formally certifies `P(m_p*) = 0` directly from `e2^3 = (9 + 4*sqrt(2))/32`
    by taking the norm over `ℚ(√2)`. -/
private lemma poly_norm_identity (x : ℝ) :
    (261023 * x ^ 3 - 1524096 * x ^ 2 + 3644928 * x - 3262464) ^ 2 -
    2 * (-25039 * x ^ 3 + 677376 * x ^ 2 - 2322432 * x + 2252800) ^ 2 =
    2401 * squarePyramidMinPoly x := by
  unfold squarePyramidMinPoly; ring

private lemma poly_cub_identity (x s : ℝ) :
    343 * (32 * (3 * x - 4 * ((9 - 4 * s) / 7)) ^ 3 - (103 + 73 * s) * x ^ 3) =
    ((261023 * x ^ 3 - 1524096 * x ^ 2 + 3644928 * x - 3262464) +
     (-25039 * x ^ 3 + 677376 * x ^ 2 - 2322432 * x + 2252800) * s) +
    (516096 * x + 131072 * s - 884736) * (s ^ 2 - 2) := by
  ring

theorem square_pyramid_minpoly_root {e2 : ℝ} (he2_pos : 0 < e2)
    (he2_cube : e2 ^ 3 = (9 + 4 * Real.sqrt 2) / 32) :
    squarePyramidMinPoly (4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)) = 0 := by
  have hden_pos : 0 < 3 - (Real.sqrt 2 + 1) * e2 :=
    (square_pyramid_pitchfork_exact he2_pos he2_cube).1
  set mp := 4 * u_sq_sq / (3 - (Real.sqrt 2 + 1) * e2)
  set s := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlin : (s + 1) * e2 * mp = 3 * mp - 4 * u_sq_sq := by
    dsimp only [mp, s]
    have hD : 3 - (Real.sqrt 2 + 1) * e2 ≠ 0 := ne_of_gt hden_pos
    field_simp [hD]
    ring
  have hcub : 32 * (3 * mp - 4 * u_sq_sq) ^ 3 = (103 + 73 * s) * mp ^ 3 := by
    have h1 : ((s + 1) * e2 * mp) ^ 3 = (3 * mp - 4 * u_sq_sq) ^ 3 := by rw [← hlin]
    have h2 : ((s + 1) * e2 * mp) ^ 3 = (s + 1) ^ 3 * e2 ^ 3 * mp ^ 3 := by ring
    rw [h2, he2_cube] at h1
    have h3 : (s + 1) ^ 3 * (9 + 4 * s) = 103 + 73 * s := by
      have : (s + 1) ^ 3 * (9 + 4 * s) =
             (103 + 73 * s) + (4 * s ^ 2 + 21 * s + 47) * (s ^ 2 - 2) := by ring
      rw [this, hs2]; ring
    have h4 : 32 * (3 * mp - 4 * u_sq_sq) ^ 3 = (s + 1) ^ 3 * (9 + 4 * s) * mp ^ 3 := by
      rw [← h1]; ring
    rw [h4, h3]
  unfold u_sq_sq at hcub
  set A : ℝ := 261023 * mp ^ 3 - 1524096 * mp ^ 2 + 3644928 * mp - 3262464
  set B : ℝ := -25039 * mp ^ 3 + 677376 * mp ^ 2 - 2322432 * mp + 2252800
  have hAB : A + B * s = 0 := by
    have hpoly := poly_cub_identity mp s
    have h0 : 32 * (3 * mp - 4 * ((9 - 4 * s) / 7)) ^ 3 - (103 + 73 * s) * mp ^ 3 = 0 := sub_eq_zero.mpr hcub
    rw [h0, mul_zero] at hpoly
    have hs0 : s ^ 2 - 2 = 0 := sub_eq_zero.mpr hs2
    rw [hs0, mul_zero, add_zero] at hpoly
    exact hpoly.symm
  have hnorm : A ^ 2 - 2 * B ^ 2 = 2401 * squarePyramidMinPoly mp := poly_norm_identity mp
  have hzero : A ^ 2 - 2 * B ^ 2 = 0 := by
    have hA : A = -(B * s) := eq_neg_of_add_eq_zero_left hAB
    rw [hA]
    have : (-(B * s)) ^ 2 - 2 * B ^ 2 = B ^ 2 * (s ^ 2 - 2) := by ring
    rw [this, hs2]; ring
  linarith

/-! ## Part 2B: Square Pyramid — Genuine `HasDerivAt` Antisymmetric Mode & Transversality -/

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

/-- Exact algebraic specification of `e_sq_sq = φ(1 + u_*^2)`:
    `0 < e_sq_sq`, `e_sq_sq ^ 3 = (9 + 4√2) / 32`, and `φ(1 - u_*^2) = 2 * e_sq_sq`. -/
theorem e_sq_sq_spec :
    0 < e_sq_sq ∧ e_sq_sq ^ 3 = (9 + 4 * Real.sqrt 2) / 32 ∧
    phi (1 - u_sq_sq) = 2 * e_sq_sq := by
  have ⟨hu_pos, hu_lt1, _, hu_ratio⟩ := u_sq_sq_identities
  have hte_pos : 0 < 1 + u_sq_sq := by linarith
  have hta_pos : 0 < 1 - u_sq_sq := by linarith
  have he_pos : 0 < e_sq_sq := phi_pos hte_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hprod : ((9 + 4 * Real.sqrt 2) / 32) * (1 + u_sq_sq) ^ 2 = 1 := by
    unfold u_sq_sq
    nlinarith [hsq2]
  have he_cube : e_sq_sq ^ 3 = (9 + 4 * Real.sqrt 2) / 32 := by
    have h1 : e_sq_sq ^ 3 * (1 + u_sq_sq) ^ 2 = 1 := phi_cube_mul_sq hte_pos
    have hne : (1 + u_sq_sq) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hte_pos)
    exact mul_right_cancel₀ hne (by linarith)
  have hphi_a : phi (1 - u_sq_sq) = 2 * e_sq_sq := by
    have hcub : phi (1 - u_sq_sq) ^ 3 = (2 * e_sq_sq) ^ 3 := by
      have h1 := phi_cube_mul_sq hta_pos
      have h2 := phi_cube_mul_sq hte_pos
      have hne : (1 - u_sq_sq) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hta_pos)
      apply mul_right_cancel₀ hne
      calc phi (1 - u_sq_sq) ^ 3 * (1 - u_sq_sq) ^ 2 = 1 := h1
        _ = e_sq_sq ^ 3 * (1 + u_sq_sq) ^ 2 := h2.symm
        _ = e_sq_sq ^ 3 * ((1 - u_sq_sq) ^ 2 * 8) := by rw [hu_ratio]
        _ = (2 * e_sq_sq) ^ 3 * (1 - u_sq_sq) ^ 2 := by ring
    exact eq_of_cube_eq (phi_pos hta_pos) (by positivity) hcub
  exact ⟨he_pos, he_cube, hphi_a⟩

/-- The square pyramid `(u_*, -u_*)` is an exact zero of `(F1, F2)` in `D⁻`
    for every `m5 > 0`. -/
theorem sqPyr_branch_is_zero {m5 : ℝ} (hm5 : 0 < m5) :
    let u := Real.sqrt u_sq_sq
    (u, -u) ∈ Dminus 1 1 m5 ∧ F1 1 1 m5 u (-u) = 0 ∧ F2 1 1 m5 u (-u) = 0 := by
  have ⟨hu_pos, hu_lt1, _, _⟩ := u_sq_sq_identities
  have ⟨_, _, hphi_a⟩ := e_sq_sq_spec
  intro u
  have hu0 : 0 < u := Real.sqrt_pos.mpr hu_pos
  have hu_sq : u ^ 2 = u_sq_sq := Real.sq_sqrt (le_of_lt hu_pos)
  have hu1 : u < 1 := by
    dsimp only [u]; rw [Real.sqrt_lt' (by norm_num)]; linarith
  have htc : 1 + (2 * 1 * u ^ 2 + 2 * 1 * u * -u) / m5 = 1 := by ring
  have htd : 1 + (2 * 1 * u * -u + 2 * 1 * (-u) ^ 2) / m5 = 1 := by ring
  have hte : 1 - u * -u = 1 + u_sq_sq := by rw [show 1 - u * -u = 1 + u ^ 2 by ring, hu_sq]
  have htb : 1 - (-u) ^ 2 = 1 - u_sq_sq := by rw [neg_sq, hu_sq]
  refine ⟨⟨hu0, hu1, by linarith, by linarith, by linarith, by linarith⟩, ?_, ?_⟩
  · unfold F1; rw [htc, htd, hte, hu_sq, phi_one, hphi_a]; unfold e_sq_sq; ring
  · unfold F2; rw [htc, htd, hte, htb, phi_one, hphi_a]; unfold e_sq_sq; ring

/-- **GENUINE `HasDerivAt` FOR THE SQUARE PYRAMID SYMMETRY-BREAKING MODE**:
    At every `m5 > 0`, differentiating
    `ε ↦ F1(1,1,m5, u_*+ε, -u_*+ε) + F2(1,1,m5, u_*+ε, -u_*+ε)` at `ε = 0`
    yields **identically** the analytical pitchfork eigenvalue `sqPyrEig m5`. -/
theorem hasDerivAt_sqPyr_antisymMode {m5 : ℝ} (hm5 : 0 < m5) :
    HasDerivAt (sqPyrAntisymMode m5) (sqPyrEig m5) 0 := by
  have ⟨hu2_pos, hu2_lt1, _, _⟩ := u_sq_sq_identities
  have ⟨_, _, hphi_a⟩ := e_sq_sq_spec
  set u := Real.sqrt u_sq_sq
  have hu_sq : u ^ 2 = u_sq_sq := Real.sq_sqrt (le_of_lt hu2_pos)
  have hta_pos : 0 < 1 - u_sq_sq := by linarith
  have hte_pos : 0 < 1 + u_sq_sq := by linarith
  have hdu : HasDerivAt (fun ε : ℝ => u + ε) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) u).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hdv : HasDerivAt (fun ε : ℝ => -u + ε) 1 0 :=
    ((hasDerivAt_const (0 : ℝ) (-u)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
  have hd_ta : HasDerivAt (fun ε : ℝ => 1 - (u + ε) ^ 2) (-2 * u) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hdu.pow 2)).congr_deriv ?_
    simp only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_tb : HasDerivAt (fun ε : ℝ => 1 - (-u + ε) ^ 2) (2 * u) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hdv.pow 2)).congr_deriv ?_
    simp only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_te : HasDerivAt (fun ε : ℝ => 1 - (u + ε) * (-u + ε)) 0 0 := by
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hdu.mul hdv)).congr_deriv ?_
    simp only [add_zero]; ring
  have hd_tc : HasDerivAt (fun ε : ℝ => 1 + (2 * 1 * (u + ε) ^ 2 + 2 * 1 * (u + ε) * (-u + ε)) / m5)
      (4 * u / m5) 0 := by
    have hnum : HasDerivAt (fun ε : ℝ => 2 * 1 * (u + ε) ^ 2 + 2 * 1 * (u + ε) * (-u + ε)) (4 * u) 0 := by
      have h1 := (hdu.pow 2).const_mul (2 * 1 : ℝ)
      have h2 := (hdu.const_mul (2 * 1 : ℝ)).mul hdv
      refine (h1.add h2).congr_deriv ?_
      simp only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hnum.div_const m5)).congr_deriv ?_; ring
  have hd_td : HasDerivAt (fun ε : ℝ => 1 + (2 * 1 * (u + ε) * (-u + ε) + 2 * 1 * (-u + ε) ^ 2) / m5)
      (-4 * u / m5) 0 := by
    have hnum : HasDerivAt (fun ε : ℝ => 2 * 1 * (u + ε) * (-u + ε) + 2 * 1 * (-u + ε) ^ 2) (-4 * u) 0 := by
      have h1 := (hdu.const_mul (2 * 1 : ℝ)).mul hdv
      have h2 := (hdv.pow 2).const_mul (2 * 1 : ℝ)
      refine (h1.add h2).congr_deriv ?_
      simp only [add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hnum.div_const m5)).congr_deriv ?_; ring
  have hta0 : 1 - (u + 0) ^ 2 = 1 - u_sq_sq := by simp [hu_sq]
  have htb0 : 1 - (-u + 0) ^ 2 = 1 - u_sq_sq := by simp [hu_sq]
  have hte0 : 1 - (u + 0) * (-u + 0) = 1 + u_sq_sq := by
    simp only [add_zero]; rw [show 1 - u * -u = 1 + u ^ 2 by ring, hu_sq]
  have htc0 : 1 + (2 * 1 * (u + 0) ^ 2 + 2 * 1 * (u + 0) * (-u + 0)) / m5 = 1 := by ring
  have htd0 : 1 + (2 * 1 * (u + 0) * (-u + 0) + 2 * 1 * (-u + 0) ^ 2) / m5 = 1 := by ring
  have hd_pa := hasDerivAt_phi_comp_local hd_ta (by rw [hta0]; exact hta_pos)
  have hd_pb := hasDerivAt_phi_comp_local hd_tb (by rw [htb0]; exact hta_pos)
  have hd_pe := hasDerivAt_phi_comp_local hd_te (by rw [hte0]; exact hte_pos)
  have hd_pc := hasDerivAt_phi_comp_local hd_tc (by rw [htc0]; norm_num)
  have hd_pd := hasDerivAt_phi_comp_local hd_td (by rw [htd0]; norm_num)
  have hd_F1 := ((hdu.const_mul (1 : ℝ)).mul ((hd_pc.const_mul 4).sub hd_pa)).add
    ((hdv.const_mul (2 * 1 : ℝ)).mul ((hd_pc.add hd_pd).sub hd_pe))
  have hd_F2 := ((hdv.const_mul (1 : ℝ)).mul ((hd_pd.const_mul 4).sub hd_pb)).add
    ((hdu.const_mul (2 * 1 : ℝ)).mul ((hd_pc.add hd_pd).sub hd_pe))
  unfold sqPyrAntisymMode F1 F2
  refine (hd_F1.add hd_F2).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [hta0, htb0, hte0, htc0, htd0, phi_one, hphi_a]
  simp only [add_zero]
  change _ = sqPyrEig m5
  unfold sqPyrEig e_sq_sq
  have hm5_ne : m5 ≠ 0 := ne_of_gt hm5
  have hta_ne : 1 - u_sq_sq ≠ 0 := ne_of_gt hta_pos
  field_simp [hm5_ne, hta_ne]
  ring_nf
  rw [hu_sq]
  ring

/-- **GENUINE `HasDerivAt` FOR THE SQUARE PYRAMID EIGENVALUE W.R.T. `m5`**:
    For every `m5 > 0`, `sqPyrEig` has exact analytical derivative
    `λ'_pyr(m5) = 64 u_*^2 / (3 m5^2) > 0`. -/
theorem hasDerivAt_sqPyrEig {m5 : ℝ} (hm5 : 0 < m5) :
    HasDerivAt sqPyrEig (64 * u_sq_sq / (3 * m5 ^ 2)) m5 := by
  unfold sqPyrEig
  have hc := hasDerivAt_const m5
    (16 - 8 * e_sq_sq - (8 / 3) * (u_sq_sq / (1 - u_sq_sq)) * (2 * e_sq_sq))
  have hden : HasDerivAt (fun m : ℝ => 3 * m) 3 m5 := by
    simpa using (hasDerivAt_id m5).const_mul (3 : ℝ)
  have hfrac : HasDerivAt (fun m : ℝ => 64 * u_sq_sq / (3 * m))
      (-(64 * u_sq_sq / (3 * m5 ^ 2))) m5 := by
    have h1 := (hasDerivAt_const m5 (64 * u_sq_sq)).div hden (by positivity)
    refine h1.congr_deriv ?_
    field_simp [ne_of_gt hm5]; ring
  refine (hc.sub hfrac).congr_deriv ?_; ring

/-- Strict positivity of the square-pyramid transversality slope `λ'_pyr(m5)` for all `m5 > 0`. -/
theorem sqPyrEig_deriv_pos {m5 : ℝ} (hm5 : 0 < m5) :
    0 < 64 * u_sq_sq / (3 * m5 ^ 2) := by
  have hu := u_sq_sq_identities.1
  positivity

/-- **COMPLETE SQUARE-PYRAMID TRANSVERSE PITCHFORK THEOREM**:
    Combines exact branch existence, `HasDerivAt` of the symmetry-breaking Dziobek mode at `ε = 0`,
    `HasDerivAt` transversality in `m5` (strictly positive slope `64 u_*^2 / (3 m5^2)`),
    strict sign change across `m_p*`, numerical enclosure `1.677 < m_p* < 1.678`, and
    the exact degree-6 minimal polynomial `squarePyramidMinPoly m_p* = 0`. -/
theorem sqPyr_pitchfork_transverse :
    (1.677 < m_p_star ∧ m_p_star < 1.678) ∧
    squarePyramidMinPoly m_p_star = 0 ∧
    (∀ m5 : ℝ, 0 < m5 →
      HasDerivAt (sqPyrAntisymMode m5) (sqPyrEig m5) 0 ∧
      HasDerivAt sqPyrEig (64 * u_sq_sq / (3 * m5 ^ 2)) m5 ∧
      0 < 64 * u_sq_sq / (3 * m5 ^ 2) ∧
      (sqPyrEig m5 = 0 ↔ m5 = m_p_star) ∧
      (sqPyrEig m5 < 0 ↔ m5 < m_p_star) ∧
      (0 < sqPyrEig m5 ↔ m_p_star < m5)) := by
  have ⟨he_pos, he_cube, _⟩ := e_sq_sq_spec
  have ⟨_, hbounds, hsign⟩ := square_pyramid_pitchfork_exact he_pos he_cube
  refine ⟨hbounds, square_pyramid_minpoly_root he_pos he_cube, ?_⟩
  intro m5 hm5
  have ⟨hs0, hs1, hs2⟩ := hsign m5 hm5
  exact ⟨hasDerivAt_sqPyr_antisymMode hm5, hasDerivAt_sqPyrEig hm5, sqPyrEig_deriv_pos hm5,
    hs0, hs1, hs2⟩

end Spatial5C2v
