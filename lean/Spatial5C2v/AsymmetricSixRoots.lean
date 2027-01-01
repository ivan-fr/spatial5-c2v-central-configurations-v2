module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import Spatial5C2v.DziobekReduction
public import Spatial5C2v.SixRootsCertified

public section

/-!
# Machine-Checked Certification of Six Genuinely Non-Isometric Strictly 3D $C_{2v}$ CCs at `(20, 20, 19, 19, 1)`

Resolves Reservation 5 formally in Lean 4:
At asymmetric masses `(m1, m1, m2, m2, m5) = (20, 20, 19, 19, 1)`, the two equal-mass pairs
have **distinct** masses (`20 ≠ 19 ≠ 1`), so the pair `{q1, q2}` of mass-20 bodies is
canonically distinguished by mass alone. Any `O(3)` isometry combined with any mass-preserving
permutation of bodies must preserve the normalized mutual distance `a = r₁₂` between the two
mass-20 bodies.

We unconditionally prove (zero `sorry`, zero `native_decide`, standard axioms only) the
existence of **6 strictly 3D Newtonian 5-body central configurations** (`3` in `D⁺` and
`3` in `D⁻`) at `(20, 20, 19, 19, 1)` whose mutual distances `a = r₁₂` are **strictly pairwise
distinct** — hence all 6 are genuinely non-isometric even modulo `O(3)` and all mass-preserving
permutations!
-/

set_option maxHeartbeats 2000000

namespace Spatial5C2v

/-- Reduced Dziobek functions `F1_20_19, F2_20_19` for masses `(20, 20, 19, 19, 1)`. -/
noncomputable def F1_20_19 (u v : ℝ) : ℝ :=
  20 * u * (4 * phi (1 + 40 * u ^ 2 + 38 * u * v) - phi (1 - u ^ 2)) +
  38 * v * (phi (1 + 40 * u ^ 2 + 38 * u * v) + phi (1 + 40 * u * v + 38 * v ^ 2) - phi (1 - u * v))

noncomputable def F2_20_19 (u v : ℝ) : ℝ :=
  19 * v * (4 * phi (1 + 40 * u * v + 38 * v ^ 2) - phi (1 - v ^ 2)) +
  40 * u * (phi (1 + 40 * u ^ 2 + 38 * u * v) + phi (1 + 40 * u * v + 38 * v ^ 2) - phi (1 - u * v))

noncomputable def J11_20_19 (u v : ℝ) : ℝ :=
  let ta := 1 - u ^ 2; let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let da_u := dphi ta * (-2 * u)
  let de_u := dphi te * (-v)
  let dc_u := dphi tc * (80 * u + 38 * v)
  let dd_u := dphi td * (40 * v)
  20 * (4 * phi tc - phi ta) + 20 * u * (4 * dc_u - da_u) + 38 * v * (dc_u + dd_u - de_u)

noncomputable def J12_20_19 (u v : ℝ) : ℝ :=
  let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let de_v := dphi te * (-u)
  let dc_v := dphi tc * (38 * u)
  let dd_v := dphi td * (40 * u + 76 * v)
  20 * u * (4 * dc_v) + 38 * (phi tc + phi td - phi te) + 38 * v * (dc_v + dd_v - de_v)

noncomputable def J21_20_19 (u v : ℝ) : ℝ :=
  let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let de_u := dphi te * (-v)
  let dc_u := dphi tc * (80 * u + 38 * v)
  let dd_u := dphi td * (40 * v)
  19 * v * (4 * dd_u) + 40 * (phi tc + phi td - phi te) + 40 * u * (dc_u + dd_u - de_u)

noncomputable def J22_20_19 (u v : ℝ) : ℝ :=
  let tb := 1 - v ^ 2; let te := 1 - u * v
  let tc := 1 + 40 * u ^ 2 + 38 * u * v; let td := 1 + 40 * u * v + 38 * v ^ 2
  let db_v := dphi tb * (-2 * v)
  let de_v := dphi te * (-u)
  let dc_v := dphi tc * (38 * u)
  let dd_v := dphi td * (40 * u + 76 * v)
  19 * (4 * phi td - phi tb) + 19 * v * (4 * dd_v - db_v) + 40 * u * (dc_v + dd_v - de_v)

lemma hasDerivAt_F1_20_19_seg (u1 v1 u2 v2 s : ℝ)
    (hta : 0 < 1 - ((1 - s) * u1 + s * u2) ^ 2)
    (hte : 0 < 1 - ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htc : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) ^ 2 + 38 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htd : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2) + 38 * ((1 - s) * v1 + s * v2) ^ 2) :
    HasDerivAt (fun t => F1_20_19 ((1 - t) * u1 + t * u2) ((1 - t) * v1 + t * v2))
      (J11_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (u2 - u1) +
       J12_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (v2 - v1)) s := by
  have hdu := hasDerivAt_seg u1 u2 s
  have hdv := hasDerivAt_seg v1 v2 s
  have hd_ta : HasDerivAt (fun t => 1 - ((1 - t) * u1 + t * u2) ^ 2)
      (-2 * ((1 - s) * u1 + s * u2) * (u2 - u1)) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdu.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_te : HasDerivAt (fun t => 1 - ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      (-(((1 - s) * v1 + s * v2) * (u2 - u1) + ((1 - s) * u1 + s * u2) * (v2 - v1))) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdu.mul hdv)).congr_deriv ?_; ring
  have hd_tc : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) ^ 2 + 38 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      ((80 * ((1 - s) * u1 + s * u2) + 38 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (38 * ((1 - s) * u1 + s * u2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.pow 2).const_mul 40)).add ((hdu.const_mul 38).mul hdv)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_td : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2) + 38 * ((1 - t) * v1 + t * v2) ^ 2)
      ((40 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (40 * ((1 - s) * u1 + s * u2) + 76 * ((1 - s) * v1 + s * v2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.const_mul 40).mul hdv)).add ((hdv.pow 2).const_mul 38)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_pa := hasDerivAt_phi_comp hd_ta hta
  have hd_pe := hasDerivAt_phi_comp hd_te hte
  have hd_pc := hasDerivAt_phi_comp hd_tc htc
  have hd_pd := hasDerivAt_phi_comp hd_td htd
  have h_term1 := (hdu.const_mul 20).mul ((hd_pc.const_mul 4).sub hd_pa)
  have h_term2 := (hdv.const_mul 38).mul ((hd_pc.add hd_pd).sub hd_pe)
  refine (h_term1.add h_term2).congr_deriv ?_
  unfold J11_20_19 J12_20_19
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  set us := (1 - s) * u1 + s * u2
  set vs := (1 - s) * v1 + s * v2
  ring

lemma hasDerivAt_F2_20_19_seg (u1 v1 u2 v2 s : ℝ)
    (htb : 0 < 1 - ((1 - s) * v1 + s * v2) ^ 2)
    (hte : 0 < 1 - ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htc : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) ^ 2 + 38 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2))
    (htd : 0 < 1 + 40 * ((1 - s) * u1 + s * u2) * ((1 - s) * v1 + s * v2) + 38 * ((1 - s) * v1 + s * v2) ^ 2) :
    HasDerivAt (fun t => F2_20_19 ((1 - t) * u1 + t * u2) ((1 - t) * v1 + t * v2))
      (J21_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (u2 - u1) +
       J22_20_19 ((1 - s) * u1 + s * u2) ((1 - s) * v1 + s * v2) * (v2 - v1)) s := by
  have hdu := hasDerivAt_seg u1 u2 s
  have hdv := hasDerivAt_seg v1 v2 s
  have hd_tb : HasDerivAt (fun t => 1 - ((1 - t) * v1 + t * v2) ^ 2)
      (-2 * ((1 - s) * v1 + s * v2) * (v2 - v1)) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdv.pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_te : HasDerivAt (fun t => 1 - ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      (-(((1 - s) * v1 + s * v2) * (u2 - u1) + ((1 - s) * u1 + s * u2) * (v2 - v1))) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).sub (hdu.mul hdv)).congr_deriv ?_; ring
  have hd_tc : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) ^ 2 + 38 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2))
      ((80 * ((1 - s) * u1 + s * u2) + 38 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (38 * ((1 - s) * u1 + s * u2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.pow 2).const_mul 40)).add ((hdu.const_mul 38).mul hdv)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_td : HasDerivAt (fun t => 1 + 40 * ((1 - t) * u1 + t * u2) * ((1 - t) * v1 + t * v2) + 38 * ((1 - t) * v1 + t * v2) ^ 2)
      ((40 * ((1 - s) * v1 + s * v2)) * (u2 - u1) +
       (40 * ((1 - s) * u1 + s * u2) + 76 * ((1 - s) * v1 + s * v2)) * (v2 - v1)) s := by
    refine (((hasDerivAt_const s (1 : ℝ)).add ((hdu.const_mul 40).mul hdv)).add ((hdv.pow 2).const_mul 38)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
  have hd_pb := hasDerivAt_phi_comp hd_tb htb
  have hd_pe := hasDerivAt_phi_comp hd_te hte
  have hd_pc := hasDerivAt_phi_comp hd_tc htc
  have hd_pd := hasDerivAt_phi_comp hd_td htd
  have h_term1 := (hdv.const_mul 19).mul ((hd_pd.const_mul 4).sub hd_pb)
  have h_term2 := (hdu.const_mul 40).mul ((hd_pc.add hd_pd).sub hd_pe)
  refine (h_term1.add h_term2).congr_deriv ?_
  unfold J21_20_19 J22_20_19
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  set us := (1 - s) * u1 + s * u2
  set vs := (1 - s) * v1 + s * v2
  ring

/-- 2D Newton-Banach Existence Theorem on a closed box `B(u0, v0, r)` for `(20, 20, 19, 19, 1)`. -/
theorem banach_box_root_20_19 {u0 v0 r a11 a12 a21 a22 : ℝ} (hr : 0 < r)
    (hdet : a11 * a22 - a12 * a21 ≠ 0)
    (hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2)
    (hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2)
    (hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2) :
    ∃ p ∈ Box u0 v0 r, F1_20_19 p.1 p.2 = 0 ∧ F2_20_19 p.1 p.2 = 0 := by
  let T : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 - (a11 * F1_20_19 p.1 p.2 + a12 * F2_20_19 p.1 p.2),
     p.2 - (a21 * F1_20_19 p.1 p.2 + a22 * F2_20_19 p.1 p.2))
  have hseg : ∀ p q : ℝ × ℝ, p ∈ Box u0 v0 r → q ∈ Box u0 v0 r →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2) ∈ Box u0 v0 r := by
    intro p q ⟨⟨hp1l, hp1u⟩, ⟨hp2l, hp2u⟩⟩ ⟨⟨hq1l, hq1u⟩, ⟨hq2l, hq2u⟩⟩ s ⟨hs0, hs1⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hlip : ∀ p ∈ Box u0 v0 r, ∀ q ∈ Box u0 v0 r, dist (T p) (T q) ≤ (1 / 2 : ℝ) * dist p q := by
    intro p hp q hq
    rw [Prod.dist_eq, max_le_iff]
    have hdist_u : |q.1 - p.1| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm]; exact le_max_left _ _
    have hdist_v : |q.2 - p.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, abs_sub_comm]; exact le_max_right _ _
    have h_c1 : dist (T p).1 (T q).1 ≤ (1 / 2 : ℝ) * dist p q := by
      let g : ℝ → ℝ := fun s => (T ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)).1
      let g' : ℝ → ℝ := fun s =>
        let us := (1 - s) * p.1 + s * q.1
        let vs := (1 - s) * p.2 + s * q.2
        (1 - (a11 * J11_20_19 us vs + a12 * J21_20_19 us vs)) * (q.1 - p.1) +
        (-(a11 * J12_20_19 us vs + a12 * J22_20_19 us vs)) * (q.2 - p.2)
      have hdg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
        intro s hs
        have ⟨hta, htb, hte, htc, htd⟩ := hdom _ (hseg p q hp hq s hs)
        have hd1 := hasDerivAt_F1_20_19_seg p.1 p.2 q.1 q.2 s hta hte htc htd
        have hd2 := hasDerivAt_F2_20_19_seg p.1 p.2 q.1 q.2 s htb hte htc htd
        have hdu := hasDerivAt_seg p.1 q.1 s
        refine (hdu.sub (((hasDerivAt_const s a11).mul hd1).add ((hasDerivAt_const s a12).mul hd2))).congr_deriv ?_
        dsimp only [g']; ring
      have hcont : ContinuousOn g (Set.Icc 0 1) := fun s hs => (hdg s hs).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs => hdg s (Set.Ioo_subset_Icc_self hs)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont hdiff
      have hg0 : g 0 = (T p).1 := by simp [g, T]
      have hg1 : g 1 = (T q).1 := by simp [g, T]
      rw [hg0, hg1, sub_zero, div_one] at hc_eq
      rw [Real.dist_eq, abs_sub_comm, ← hc_eq]
      have hcontr_c := (hcontr _ (hseg p q hp hq c (Set.Ioo_subset_Icc_self hc_mem))).1
      dsimp only [g']
      set M1 := 1 - (a11 * J11_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                     a12 * J21_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      set M2 := -(a11 * J12_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                  a12 * J22_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      calc |M1 * (q.1 - p.1) + M2 * (q.2 - p.2)|
          ≤ |M1 * (q.1 - p.1)| + |M2 * (q.2 - p.2)| := abs_add_le _ _
        _ = |M1| * |q.1 - p.1| + |M2| * |q.2 - p.2| := by rw [abs_mul, abs_mul]
        _ ≤ (|M1| + |M2|) * dist p q := by nlinarith [abs_nonneg M1, abs_nonneg M2]
        _ ≤ (1 / 2 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hcontr_c dist_nonneg
    have h_c2 : dist (T p).2 (T q).2 ≤ (1 / 2 : ℝ) * dist p q := by
      let g : ℝ → ℝ := fun s => (T ((1 - s) * p.1 + s * q.1, (1 - s) * p.2 + s * q.2)).2
      let g' : ℝ → ℝ := fun s =>
        let us := (1 - s) * p.1 + s * q.1
        let vs := (1 - s) * p.2 + s * q.2
        (-(a21 * J11_20_19 us vs + a22 * J21_20_19 us vs)) * (q.1 - p.1) +
        (1 - (a21 * J12_20_19 us vs + a22 * J22_20_19 us vs)) * (q.2 - p.2)
      have hdg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := by
        intro s hs
        have ⟨hta, htb, hte, htc, htd⟩ := hdom _ (hseg p q hp hq s hs)
        have hd1 := hasDerivAt_F1_20_19_seg p.1 p.2 q.1 q.2 s hta hte htc htd
        have hd2 := hasDerivAt_F2_20_19_seg p.1 p.2 q.1 q.2 s htb hte htc htd
        have hdv := hasDerivAt_seg p.2 q.2 s
        refine (hdv.sub (((hasDerivAt_const s a21).mul hd1).add ((hasDerivAt_const s a22).mul hd2))).congr_deriv ?_
        dsimp only [g']; ring
      have hcont : ContinuousOn g (Set.Icc 0 1) := fun s hs => (hdg s hs).continuousAt.continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs => hdg s (Set.Ioo_subset_Icc_self hs)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hcont hdiff
      have hg0 : g 0 = (T p).2 := by simp [g, T]
      have hg1 : g 1 = (T q).2 := by simp [g, T]
      rw [hg0, hg1, sub_zero, div_one] at hc_eq
      rw [Real.dist_eq, abs_sub_comm, ← hc_eq]
      have hcontr_c := (hcontr _ (hseg p q hp hq c (Set.Ioo_subset_Icc_self hc_mem))).2
      dsimp only [g']
      set M1 := -(a21 * J11_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                  a22 * J21_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      set M2 := 1 - (a21 * J12_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2) +
                     a22 * J22_20_19 ((1 - c) * p.1 + c * q.1) ((1 - c) * p.2 + c * q.2))
      calc |M1 * (q.1 - p.1) + M2 * (q.2 - p.2)|
          ≤ |M1 * (q.1 - p.1)| + |M2 * (q.2 - p.2)| := abs_add_le _ _
        _ = |M1| * |q.1 - p.1| + |M2| * |q.2 - p.2| := by rw [abs_mul, abs_mul]
        _ ≤ (|M1| + |M2|) * dist p q := by nlinarith [abs_nonneg M1, abs_nonneg M2]
        _ ≤ (1 / 2 : ℝ) * dist p q := mul_le_mul_of_nonneg_right hcontr_c dist_nonneg
    exact ⟨h_c1, h_c2⟩
  have hp0_mem : (u0, v0) ∈ Box u0 v0 r := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmaps : ∀ p ∈ Box u0 v0 r, T p ∈ Box u0 v0 r := by
    intro p hp
    have hdp : dist p (u0, v0) ≤ r := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      rcases hp with ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hdt0 : dist (T (u0, v0)) (u0, v0) ≤ r / 2 := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      dsimp only [T]
      constructor
      · rw [show u0 - (a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0) - u0 =
               -(a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0) by ring, abs_neg]; exact hcenter.1
      · rw [show v0 - (a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0) - v0 =
               -(a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0) by ring, abs_neg]; exact hcenter.2
    have htri : dist (T p) (u0, v0) ≤ r := by
      calc dist (T p) (u0, v0) ≤ dist (T p) (T (u0, v0)) + dist (T (u0, v0)) (u0, v0) := dist_triangle _ _ _
        _ ≤ (1 / 2 : ℝ) * dist p (u0, v0) + r / 2 := add_le_add (hlip p hp (u0, v0) hp0_mem) hdt0
        _ ≤ (1 / 2 : ℝ) * r + r / 2 := by linarith
        _ = r := by ring
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at htri
    rcases htri with ⟨h1, h2⟩; rw [abs_le] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let TB : Box u0 v0 r → Box u0 v0 r := fun x => ⟨T x.1, hmaps x.1 x.2⟩
  have : CompleteSpace (Box u0 v0 r) := (box_isClosed u0 v0 r).completeSpace_coe
  have hTB_contr : ContractingWith (1 / 2 : NNReal) TB := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]; intro x y
    simpa [TB, Subtype.dist_eq] using hlip x.1 x.2 y.1 y.2
  obtain ⟨x, hx_fix, _⟩ := hTB_contr.exists_fixedPoint ⟨(u0, v0), hp0_mem⟩ (by simp [edist_dist])
  have hTx : T x.1 = x.1 := congr_arg Subtype.val hx_fix
  have hAF1 : a11 * F1_20_19 x.1.1 x.1.2 + a12 * F2_20_19 x.1.1 x.1.2 = 0 := by
    have := congr_arg Prod.fst hTx; dsimp only [T] at this; linarith
  have hAF2 : a21 * F1_20_19 x.1.1 x.1.2 + a22 * F2_20_19 x.1.1 x.1.2 = 0 := by
    have := congr_arg Prod.snd hTx; dsimp only [T] at this; linarith
  refine ⟨x.1, x.2, ?_, ?_⟩
  · have h1 : (a11 * a22 - a12 * a21) * F1_20_19 x.1.1 x.1.2 = 0 := by linear_combination a22 * hAF1 - a12 * hAF2
    exact (mul_eq_zero.mp h1).resolve_left hdet
  · have h2 : (a11 * a22 - a12 * a21) * F2_20_19 x.1.1 x.1.2 = 0 := by linear_combination -a21 * hAF1 + a11 * hAF2
    exact (mul_eq_zero.mp h2).resolve_left hdet


/-- Certified asymmetric root 1 (`D+`): `u ∈ [0.089542, 0.089642]`, `v ∈ [+0.327617, +0.327717]`. -/
theorem exists_asym_root1_Dp :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ((44771 / 500000) : ℝ) ≤ u ∧ u ≤ (44821 / 500000) ∧
        ((327617 / 1000000) : ℝ) ≤ v ∧ v ≤ (327717 / 1000000) ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := (11199 / 125000)
  let v0 : ℝ := (327667 / 1000000)
  let r : ℝ := (1 / 20000)
  let a11 : ℝ := (-797 / 10000)
  let a12 : ℝ := (787 / 10000)
  let a21 : ℝ := (829 / 10000)
  let a22 : ℝ := (-291 / 2500)
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ((628367 / 625000) : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ (100538721 / 100000000) :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ((4314637 / 4000000) : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ (53932963 / 50000000) :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ((16321 / 16000) : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ (102006251 / 100000000) :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ((1380647 / 2500000) : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ (55225881 / 100000000) :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ((1841201 / 6250000) : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ (29459217 / 100000000) :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ((44771 / 500000) : ℝ) ≤ u ∧ u ≤ (44821 / 500000) := ⟨by linarith, by linarith⟩
    have hv_b : ((327617 / 1000000) : ℝ) ≤ v ∧ v ≤ (327717 / 1000000) := ⟨by linarith, by linarith⟩
    have hta_b : ((24799 / 25000) : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ (99199 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ((4463 / 5000) : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ (89267 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ((48531 / 50000) : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ (97067 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ((48709 / 20000) : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ (243777 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ((312603 / 50000) : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ (625623 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ((100537 / 100000) : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ (5027 / 5000) :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ((107863 / 100000) : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ (107869 / 100000) :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ((25501 / 25000) : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ (12751 / 12500) :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ((6901 / 12500) : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ (13811 / 25000) :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ((7363 / 25000) : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ (14733 / 50000) :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ (-44821 / 250000) (-44771 / 250000) (1209 / 10000) (303 / 2500)
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ (-327717 / 500000) (-327617 / 500000) (2639 / 5000) (5281 / 10000)
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ (-327717 / 1000000) (-327617 / 1000000) (459 / 2000) (2297 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ (-44821 / 500000) (-44771 / 500000) (627 / 10000) (629 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ (9806403 / 500000) (9812303 / 500000) (-29677 / 10000) (-29611 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ (850649 / 250000) (851599 / 250000) (-322 / 625) (-5137 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ (327617 / 25000) (327717 / 25000) (-4119 / 10000) (-257 / 625)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ (7120143 / 250000) (7123043 / 250000) (-8953 / 10000) (-4469 / 5000)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ((-4239 / 100) : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ (-42179 / 1000) := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        (44771 / 25000) (44821 / 25000) (-1499 / 125) (-119653 / 10000) (-43 / 2) (-21427 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (6224723 / 500000) (6226623 / 500000) (-36093 / 10000) (-18009 / 5000) (-11237 / 250) (-1121 / 25)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ((-28637 / 1000) : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ (-28553 / 1000) := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        (44771 / 25000) (44821 / 25000) (-1288 / 625) (-5137 / 2500) (-739 / 200) (-3679 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (6224723 / 500000) (6226623 / 500000) (-7367 / 5000) (-7351 / 5000) (-18349 / 1000) (-18303 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ((-30141 / 1000) : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ (-6011 / 200) := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        (6224723 / 1000000) (6226623 / 1000000) (-4119 / 2500) (-1028 / 625) (-10259 / 1000) (-5119 / 500)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (44771 / 12500) (44821 / 12500) (-36093 / 10000) (-18009 / 5000) (-6471 / 500) (-129 / 10)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ((-3623 / 125) : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ (-3613 / 125) := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        (6224723 / 1000000) (6226623 / 1000000) (-41093 / 10000) (-4103 / 1000) (-6397 / 250) (-1277 / 50)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (44771 / 12500) (44821 / 12500) (-7367 / 5000) (-7351 / 5000) (-1321 / 250) (-1053 / 200)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ((-797 / 10000) * J11_20_19 u v + (787 / 10000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-((-797 / 10000) * J12_20_19 u v + (787 / 10000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-((829 / 10000) * J11_20_19 u v + (-291 / 2500) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ((829 / 10000) * J12_20_19 u v + (-291 / 2500) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := Or.inl ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2]⟩
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    simp only [cfg, dziobek_zero_to_newtonian_a]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩


/-- Certified asymmetric root 2 (`D-`): `u ∈ [0.107572, 0.107672]`, `v ∈ [-0.254482, -0.254382]`. -/
theorem exists_asym_root2_Dm :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ((26893 / 250000) : ℝ) ≤ u ∧ u ≤ (13459 / 125000) ∧
        ((-127241 / 500000) : ℝ) ≤ v ∧ v ≤ (-127191 / 500000) ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := (53811 / 500000)
  let v0 : ℝ := (-7951 / 31250)
  let r : ℝ := (1 / 20000)
  let a11 : ℝ := (77 / 10000)
  let a12 : ℝ := (1 / 200)
  let a21 : ℝ := (13 / 2500)
  let a22 : ℝ := (-61 / 5000)
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ((6298731 / 6250000) : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ (100779697 / 100000000) :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ((104562769 / 100000000) : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ (10456277 / 10000000) :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ((98215167 / 100000000) : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ (383653 / 390625) :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ((88764019 / 50000000) : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ (177528039 / 100000000) :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ((56340597 / 100000000) : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ (28170299 / 50000000) :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ((26893 / 250000) : ℝ) ≤ u ∧ u ≤ (13459 / 125000) := ⟨by linarith, by linarith⟩
    have hv_b : ((-127241 / 500000) : ℝ) ≤ v ∧ v ≤ (-127191 / 500000) := ⟨by linarith, by linarith⟩
    have hta_b : ((2471 / 2500) : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ (98843 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ((93523 / 100000) : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ (93529 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ((6421 / 6250) : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ (102741 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ((42207 / 100000) : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ (21173 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ((236339 / 100000) : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ (14787 / 6250) := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ((50389 / 50000) : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ (100781 / 100000) :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ((1307 / 1250) : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ (52283 / 50000) :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ((98213 / 100000) : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ (98217 / 100000) :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ((177333 / 100000) : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ (44431 / 25000) :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ((352 / 625) : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ (56361 / 100000) :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ (-13459 / 62500) (-26893 / 125000) (731 / 5000) (183 / 1250)
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ (127191 / 250000) (127241 / 250000) (-1897 / 5000) (-3791 / 10000)
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ (127191 / 500000) (127241 / 500000) (-811 / 5000) (-1621 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ (-13459 / 125000) (-26893 / 250000) (137 / 2000) (687 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ (-266139 / 250000) (-263189 / 250000) (2939 / 1000) (5977 / 2000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ (510967 / 125000) (255721 / 62500) (-114857 / 10000) (-114121 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ (-127241 / 12500) (-127191 / 12500) (16147 / 10000) (2023 / 1250)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ (-1879719 / 125000) (-1878269 / 125000) (11923 / 5000) (5977 / 2500)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ((12571 / 125) : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ (101867 / 1000) := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        (26893 / 12500) (13459 / 6250) (7256 / 625) (59039 / 5000) (24977 / 1000) (6357 / 250)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (-2417579 / 250000) (-2416629 / 250000) (23579 / 5000) (47691 / 10000) (-46119 / 1000) (-9117 / 200)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ((8079 / 200) : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ (21049 / 500) := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        (26893 / 12500) (13459 / 6250) (-114857 / 2500) (-114121 / 2500) (-12367 / 125) (-98209 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (-2417579 / 250000) (-2416629 / 250000) (-45849 / 5000) (-45449 / 5000) (43933 / 500) (3547 / 40)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ((10791 / 250) : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ (5459 / 125) := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        (-2417579 / 500000) (-2416629 / 500000) (16147 / 2500) (4046 / 625) (-31301 / 1000) (-31217 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (26893 / 6250) (13459 / 3125) (23579 / 5000) (47691 / 10000) (20291 / 1000) (1027 / 50)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ((-32317 / 500) : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ (-64077 / 1000) := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        (-2417579 / 500000) (-2416629 / 500000) (3967 / 400) (49713 / 5000) (-1923 / 40) (-47933 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (26893 / 6250) (13459 / 3125) (-45849 / 5000) (-45449 / 5000) (-19747 / 500) (-4889 / 125)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ((77 / 10000) * J11_20_19 u v + (1 / 200) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-((77 / 10000) * J12_20_19 u v + (1 / 200) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-((13 / 2500) * J11_20_19 u v + (-61 / 5000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ((13 / 2500) * J12_20_19 u v + (-61 / 5000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := Or.inr ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], by linarith only [htc], by linarith only [htd]⟩
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    simp only [cfg, dziobek_zero_to_newtonian_a]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩


/-- Certified asymmetric root 3 (`D+`): `u ∈ [0.173340, 0.173440]`, `v ∈ [+0.231756, +0.231856]`. -/
theorem exists_asym_root3_Dp :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ((8667 / 50000) : ℝ) ≤ u ∧ u ≤ (542 / 3125) ∧
        ((57939 / 250000) : ℝ) ≤ v ∧ v ≤ (14491 / 62500) ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := (17339 / 100000)
  let v0 : ℝ := (115903 / 500000)
  let r : ℝ := (1 / 20000)
  let a11 : ℝ := (173 / 1250)
  let a12 : ℝ := (-39 / 250)
  let a21 : ℝ := (-1643 / 10000)
  let a22 : ℝ := (151 / 1000)
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ((51027933 / 50000000) : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ (102055867 / 100000000) :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ((20750147 / 20000000) : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ (6484421 / 6250000) :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ((513863 / 500000) : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ (102772601 / 100000000) :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ((8315707 / 20000000) : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ (5197317 / 12500000) :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ((3589681 / 10000000) : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ (35896811 / 100000000) :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ((8667 / 50000) : ℝ) ≤ u ∧ u ≤ (542 / 3125) := ⟨by linarith, by linarith⟩
    have hv_b : ((57939 / 250000) : ℝ) ≤ v ∧ v ≤ (14491 / 62500) := ⟨by linarith, by linarith⟩
    have hta_b : ((96991 / 100000) : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ (24249 / 25000) := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ((2957 / 3125) : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ (94629 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ((47989 / 50000) : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ (95983 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ((186421 / 50000) : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ (23321 / 6250) := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ((464791 / 100000) : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ (46513 / 10000) := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ((51027 / 50000) : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ (51029 / 50000) :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ((25937 / 25000) : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ (103753 / 100000) :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ((10277 / 10000) : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ (4111 / 4000) :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ((41567 / 100000) : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ (4159 / 10000) :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ((2243 / 6250) : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ (17953 / 50000) :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ (-1084 / 3125) (-8667 / 25000) (2431 / 10000) (1217 / 5000)
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ (-14491 / 31250) (-57939 / 125000) (3387 / 10000) (339 / 1000)
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ (-14491 / 62500) (-57939 / 250000) (827 / 5000) (207 / 1250)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ (-542 / 3125) (-8667 / 50000) (1237 / 10000) (1239 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ (2834241 / 125000) (708929 / 31250) (-16871 / 10000) (-16839 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ (164673 / 25000) (20596 / 3125) (-2451 / 5000) (-4891 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ (57939 / 6250) (28982 / 3125) (-4777 / 10000) (-298 / 625)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ (1534191 / 62500) (383729 / 15625) (-12649 / 10000) (-6313 / 5000)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ((-6389 / 200) : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ (-3977 / 125) := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        (8667 / 2500) (2168 / 625) (-34959 / 5000) (-69787 / 10000) (-12127 / 500) (-24193 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (1100841 / 125000) (275329 / 31250) (-2913 / 1250) (-23261 / 10000) (-20533 / 1000) (-4097 / 200)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ((-32979 / 1000) : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ (-16451 / 500) := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        (8667 / 2500) (2168 / 625) (-2451 / 1250) (-4891 / 2500) (-3401 / 500) (-3391 / 500)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (1100841 / 125000) (275329 / 31250) (-1879 / 1000) (-9377 / 5000) (-3311 / 200) (-4129 / 250)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ((-17357 / 500) : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ (-6927 / 200) := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        (1100841 / 250000) (275329 / 62500) (-4777 / 2500) (-1192 / 625) (-4209 / 500) (-4199 / 500)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (8667 / 1250) (4336 / 625) (-2913 / 1250) (-23261 / 10000) (-2021 / 125) (-2016 / 125)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ((-14629 / 500) : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ (-7289 / 250) := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        (1100841 / 250000) (275329 / 62500) (-26993 / 5000) (-53891 / 10000) (-23783 / 1000) (-2373 / 100)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (8667 / 1250) (4336 / 625) (-1879 / 1000) (-9377 / 5000) (-3259 / 250) (-13003 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ((173 / 1250) * J11_20_19 u v + (-39 / 250) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-((173 / 1250) * J12_20_19 u v + (-39 / 250) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-((-1643 / 10000) * J11_20_19 u v + (151 / 1000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ((-1643 / 10000) * J12_20_19 u v + (151 / 1000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := Or.inl ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2]⟩
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    simp only [cfg, dziobek_zero_to_newtonian_a]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩


/-- Certified asymmetric root 4 (`D-`): `u ∈ [0.238623, 0.238723]`, `v ∈ [-0.113929, -0.113829]`. -/
theorem exists_asym_root4_Dm :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ((238623 / 1000000) : ℝ) ≤ u ∧ u ≤ (238723 / 1000000) ∧
        ((-113929 / 1000000) : ℝ) ≤ v ∧ v ≤ (-113829 / 1000000) ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := (238673 / 1000000)
  let v0 : ℝ := (-113879 / 1000000)
  let r : ℝ := (1 / 20000)
  let a11 : ℝ := (-27 / 2500)
  let a12 : ℝ := (47 / 10000)
  let a21 : ℝ := (49 / 10000)
  let a22 : ℝ := (79 / 10000)
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ((51993781 / 50000000) : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ (103987563 / 100000000) :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ((50437007 / 50000000) : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ (20174803 / 20000000) :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ((24557021 / 25000000) : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ (19645617 / 20000000) :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ((14578003 / 25000000) : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ (58312013 / 100000000) :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ((91250109 / 50000000) : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ (182500219 / 100000000) :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ((238623 / 1000000) : ℝ) ≤ u ∧ u ≤ (238723 / 1000000) := ⟨by linarith, by linarith⟩
    have hv_b : ((-113929 / 1000000) : ℝ) ≤ v ∧ v ≤ (-113829 / 1000000) := ⟨by linarith, by linarith⟩
    have hta_b : ((94301 / 100000) : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ (47153 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ((49351 / 50000) : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ (19741 / 20000) := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ((25679 / 25000) : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ (642 / 625) := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ((28057 / 12500) : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ (28087 / 12500) := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ((4049 / 10000) : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ (5079 / 12500) := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ((20797 / 20000) : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ (10399 / 10000) :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ((12609 / 12500) : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ (807 / 800) :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ((49113 / 50000) : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ (9823 / 10000) :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ((58291 / 100000) : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ (58333 / 100000) :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ((91143 / 50000) : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ (182713 / 100000) :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ (-238723 / 500000) (-238623 / 500000) (877 / 2500) (3511 / 10000)
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ (113829 / 500000) (113929 / 500000) (-1553 / 10000) (-1551 / 10000)
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ (113829 / 1000000) (113929 / 1000000) (-727 / 10000) (-29 / 400)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ (-238723 / 1000000) (-238623 / 1000000) (1521 / 10000) (761 / 5000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ (7380269 / 500000) (7386169 / 500000) (-5119 / 2000) (-3191 / 1250)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ (4533837 / 500000) (4535737 / 500000) (-7859 / 5000) (-7841 / 5000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ (-113929 / 25000) (-113829 / 25000) (136177 / 10000) (17137 / 1250)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ (221579 / 250000) (224479 / 250000) (-27013 / 10000) (-6627 / 2500)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ((-3667 / 50) : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ (-72681 / 1000) := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        (238623 / 50000) (238723 / 50000) (-105891 / 10000) (-5281 / 500) (-25279 / 500) (-25203 / 500)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (-2164651 / 500000) (-2162751 / 500000) (111307 / 10000) (22459 / 2000) (-6077 / 125) (-9629 / 200)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ((2149 / 50) : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ (8699 / 200) := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        (238623 / 50000) (238723 / 50000) (-7859 / 1250) (-7841 / 1250) (-15009 / 500) (-3742 / 125)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (-2164651 / 500000) (-2162751 / 500000) (-44253 / 10000) (-43711 / 10000) (18907 / 1000) (19159 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ((44473 / 1000) : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ (5819 / 125) := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        (-2164651 / 1000000) (-2162751 / 1000000) (136177 / 2500) (34274 / 625) (-59353 / 500) (-58903 / 500)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (238623 / 25000) (238723 / 25000) (111307 / 10000) (22459 / 2000) (106241 / 1000) (10723 / 100)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ((9971 / 100) : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ (10103 / 100) := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        (-2164651 / 1000000) (-2162751 / 1000000) (-106501 / 10000) (-104479 / 10000) (5649 / 250) (11527 / 500)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (238623 / 25000) (238723 / 25000) (-44253 / 10000) (-43711 / 10000) (-42257 / 1000) (-41721 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ((-27 / 2500) * J11_20_19 u v + (47 / 10000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-((-27 / 2500) * J12_20_19 u v + (47 / 10000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-((49 / 10000) * J11_20_19 u v + (79 / 10000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ((49 / 10000) * J12_20_19 u v + (79 / 10000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := Or.inr ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], by linarith only [htc], by linarith only [htd]⟩
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    simp only [cfg, dziobek_zero_to_newtonian_a]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩


/-- Certified asymmetric root 5 (`D+`): `u ∈ [0.339441, 0.339541]`, `v ∈ [+0.073089, +0.073189]`. -/
theorem exists_asym_root5_Dp :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ((339441 / 1000000) : ℝ) ≤ u ∧ u ≤ (339541 / 1000000) ∧
        ((73089 / 1000000) : ℝ) ≤ v ∧ v ≤ (73189 / 1000000) ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := (339491 / 1000000)
  let v0 : ℝ := (73139 / 1000000)
  let r : ℝ := (1 / 20000)
  let a11 : ℝ := (-681 / 10000)
  let a12 : ℝ := (377 / 10000)
  let a21 : ℝ := (99 / 2500)
  let a22 : ℝ := (-213 / 5000)
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ((54253069 / 50000000) : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ (108506139 / 100000000) :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ((50179109 / 50000000) : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ (100358219 / 100000000) :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ((2542259 / 2500000) : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ (101690361 / 100000000) :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ((571091 / 2000000) : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ (28554551 / 100000000) :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ((29590511 / 50000000) : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ (59181023 / 100000000) :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ((339441 / 1000000) : ℝ) ≤ u ∧ u ≤ (339541 / 1000000) := ⟨by linarith, by linarith⟩
    have hv_b : ((73089 / 1000000) : ℝ) ≤ v ∧ v ≤ (73189 / 1000000) := ⟨by linarith, by linarith⟩
    have hta_b : ((88471 / 100000) : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ (44239 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ((12433 / 12500) : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ (49733 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ((48757 / 50000) : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ (1219 / 1250) := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ((163789 / 25000) : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ (131117 / 20000) := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ((219537 / 100000) : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ (109879 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ((108503 / 100000) : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ (10851 / 10000) :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ((100357 / 100000) : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ (100359 / 100000) :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ((12711 / 12500) : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ (101693 / 100000) :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ((7137 / 25000) : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ (28561 / 100000) :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ((59161 / 100000) : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ (59201 / 100000) :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ (-339541 / 500000) (-339441 / 500000) (111 / 200) (5553 / 10000)
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ (-73189 / 500000) (-73089 / 500000) (983 / 10000) (197 / 2000)
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ (-73189 / 1000000) (-73089 / 1000000) (127 / 2500) (509 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ (-339541 / 1000000) (-339441 / 1000000) (2359 / 10000) (2361 / 10000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ (14966331 / 500000) (14972231 / 500000) (-8703 / 10000) (-8689 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ (6449379 / 500000) (6451279 / 500000) (-3 / 8) (-234 / 625)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ (73089 / 25000) (73189 / 25000) (-329 / 625) (-5247 / 10000)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ (4783101 / 250000) (4786001 / 250000) (-34417 / 10000) (-34337 / 10000)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ((-30303 / 1000) : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ (-1209 / 40) := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        (339441 / 50000) (339541 / 50000) (-8073 / 2000) (-20153 / 5000) (-6853 / 250) (-27363 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (1388691 / 500000) (1390591 / 500000) (-3619 / 2500) (-3611 / 2500) (-4027 / 1000) (-4011 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ((-26773 / 1000) : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ (-3336 / 125) := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        (339441 / 50000) (339541 / 50000) (-3 / 2) (-936 / 625) (-10187 / 1000) (-5083 / 500)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (1388691 / 500000) (1390591 / 500000) (-2533 / 625) (-1011 / 250) (-1409 / 125) (-11231 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ((-3523 / 125) : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ (-5619 / 200) := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        (1388691 / 1000000) (1390591 / 1000000) (-1316 / 625) (-5247 / 2500) (-2929 / 1000) (-1457 / 500)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (339441 / 25000) (339541 / 25000) (-3619 / 2500) (-3611 / 2500) (-19661 / 1000) (-19611 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ((-48431 / 1000) : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ (-48191 / 1000) := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        (1388691 / 1000000) (1390591 / 1000000) (-138653 / 10000) (-138331 / 10000) (-19281 / 1000) (-19209 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (339441 / 25000) (339541 / 25000) (-2533 / 625) (-1011 / 250) (-13761 / 250) (-54907 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ((-681 / 10000) * J11_20_19 u v + (377 / 10000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-((-681 / 10000) * J12_20_19 u v + (377 / 10000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-((99 / 2500) * J11_20_19 u v + (-213 / 5000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ((99 / 2500) * J12_20_19 u v + (-213 / 5000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := Or.inl ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2]⟩
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    simp only [cfg, dziobek_zero_to_newtonian_a]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩


/-- Certified asymmetric root 6 (`D-`): `u ∈ [0.673101, 0.673151]`, `v ∈ [-0.707871, -0.707821]`. -/
theorem exists_asym_root6_Dm :
    ∃ s : C2vCentralConfig 20 19 1,
      ∃ u v : ℝ,
        ((673101 / 1000000) : ℝ) ≤ u ∧ u ≤ (673151 / 1000000) ∧
        ((-707871 / 1000000) : ℝ) ≤ v ∧ v ≤ (-707821 / 1000000) ∧
        s.a ^ 3 * (1 - u ^ 2) = 1 := by
  let u0 : ℝ := (336563 / 500000)
  let v0 : ℝ := (-353923 / 500000)
  let r : ℝ := (1 / 40000)
  let a11 : ℝ := (-101 / 10000)
  let a12 : ℝ := (19 / 2000)
  let a21 : ℝ := (1 / 100)
  let a22 : ℝ := (-21 / 2000)
  have hdom : ∀ p ∈ Box u0 v0 r,
      0 < 1 - p.1 ^ 2 ∧ 0 < 1 - p.2 ^ 2 ∧ 0 < 1 - p.1 * p.2 ∧
      0 < 1 + 40 * p.1 ^ 2 + 38 * p.1 * p.2 ∧ 0 < 1 + 40 * p.1 * p.2 + 38 * p.2 ^ 2 := by
    intro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hcenter :
      |a11 * F1_20_19 u0 v0 + a12 * F2_20_19 u0 v0| ≤ r / 2 ∧
      |a21 * F1_20_19 u0 v0 + a22 * F2_20_19 u0 v0| ≤ r / 2 := by
    have hta : 0 < 1 - u0 ^ 2 := by dsimp only [u0]; norm_num
    have htb : 0 < 1 - v0 ^ 2 := by dsimp only [v0]; norm_num
    have hte : 0 < 1 - u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htc : 0 < 1 + 40 * u0 ^ 2 + 38 * u0 * v0 := by dsimp only [u0, v0]; norm_num
    have htd : 0 < 1 + 40 * u0 * v0 + 38 * v0 ^ 2 := by dsimp only [u0, v0]; norm_num
    have ha_l : ((149529649 / 100000000) : ℝ) ≤ phi (1 - u0 ^ 2) :=
      phi_lower hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have ha_u : phi (1 - u0 ^ 2) ≤ (2990593 / 2000000) :=
      phi_upper hta hta le_rfl (by norm_num) (by dsimp only [u0]; norm_num)
    have hb_l : ((9935117 / 6250000) : ℝ) ≤ phi (1 - v0 ^ 2) :=
      phi_lower htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have hb_u : phi (1 - v0 ^ 2) ≤ (158961873 / 100000000) :=
      phi_upper htb htb le_rfl (by norm_num) (by dsimp only [v0]; norm_num)
    have he_l : ((19280739 / 25000000) : ℝ) ≤ phi (1 - u0 * v0) :=
      phi_lower hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have he_u : phi (1 - u0 * v0) ≤ (77122957 / 100000000) :=
      phi_upper hte hte le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_l : ((19762227 / 20000000) : ℝ) ≤ phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) :=
      phi_lower htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hc_u : phi (1 + 40 * u0 ^ 2 + 38 * u0 * v0) ≤ (385981 / 390625) :=
      phi_upper htc htc le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_l : ((101289503 / 100000000) : ℝ) ≤ phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) :=
      phi_lower htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    have hd_u : phi (1 + 40 * u0 * v0 + 38 * v0 ^ 2) ≤ (3165297 / 3125000) :=
      phi_upper htd htd le_rfl (by norm_num) (by dsimp only [u0, v0]; norm_num)
    unfold F1_20_19 F2_20_19
    dsimp only [u0, v0, r, a11, a12, a21, a22] at ha_l ha_u hb_l hb_u he_l he_u hc_l hc_u hd_l hd_u ⊢
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have hcontr : ∀ p ∈ Box u0 v0 r,
      |1 - (a11 * J11_20_19 p.1 p.2 + a12 * J21_20_19 p.1 p.2)| +
      |-(a11 * J12_20_19 p.1 p.2 + a12 * J22_20_19 p.1 p.2)| ≤ 1 / 2 ∧
      |-(a21 * J11_20_19 p.1 p.2 + a22 * J21_20_19 p.1 p.2)| +
      |1 - (a21 * J12_20_19 p.1 p.2 + a22 * J22_20_19 p.1 p.2)| ≤ 1 / 2 := by
    intro ⟨u, v⟩ hp
    have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp
    rcases hp with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
    have hu_b : ((673101 / 1000000) : ℝ) ≤ u ∧ u ≤ (673151 / 1000000) := ⟨by linarith, by linarith⟩
    have hv_b : ((-707871 / 1000000) : ℝ) ≤ v ∧ v ≤ (-707821 / 1000000) := ⟨by linarith, by linarith⟩
    have hta_b : ((27343 / 50000) : ℝ) ≤ 1 - u ^ 2 ∧ 1 - u ^ 2 ≤ (27347 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have htb_b : ((49891 / 100000) : ℝ) ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ (49899 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have hte_b : ((147643 / 100000) : ℝ) ≤ 1 - u * v ∧ 1 - u * v ≤ (147651 / 100000) := ⟨by nlinarith, by nlinarith⟩
    have htc_b : ((50839 / 50000) : ℝ) ≤ 1 + 40 * u ^ 2 + 38 * u * v ∧ 1 + 40 * u ^ 2 + 38 * u * v ≤ (50971 / 50000) := ⟨by nlinarith, by nlinarith⟩
    have htd_b : ((48979 / 50000) : ℝ) ≤ 1 + 40 * u * v + 38 * v ^ 2 ∧ 1 + 40 * u * v + 38 * v ^ 2 ≤ (19647 / 20000) := ⟨by nlinarith, by nlinarith⟩
    have ha_b : ((74761 / 50000) : ℝ) ≤ phi (1 - u ^ 2) ∧ phi (1 - u ^ 2) ≤ (74769 / 50000) :=
      ⟨phi_lower hta hta_b.2 (by norm_num) (by norm_num), phi_upper hta (by norm_num) hta_b.1 (by norm_num) (by norm_num)⟩
    have hb_b : ((79477 / 50000) : ℝ) ≤ phi (1 - v ^ 2) ∧ phi (1 - v ^ 2) ≤ (39743 / 25000) :=
      ⟨phi_lower htb htb_b.2 (by norm_num) (by norm_num), phi_upper htb (by norm_num) htb_b.1 (by norm_num) (by norm_num)⟩
    have he_b : ((77121 / 100000) : ℝ) ≤ phi (1 - u * v) ∧ phi (1 - u * v) ≤ (617 / 800) :=
      ⟨phi_lower hte hte_b.2 (by norm_num) (by norm_num), phi_upper hte (by norm_num) hte_b.1 (by norm_num) (by norm_num)⟩
    have hc_b : ((3949 / 4000) : ℝ) ≤ phi (1 + 40 * u ^ 2 + 38 * u * v) ∧ phi (1 + 40 * u ^ 2 + 38 * u * v) ≤ (98897 / 100000) :=
      ⟨phi_lower htc htc_b.2 (by norm_num) (by norm_num), phi_upper htc (by norm_num) htc_b.1 (by norm_num) (by norm_num)⟩
    have hd_b : ((50597 / 50000) : ℝ) ≤ phi (1 + 40 * u * v + 38 * v ^ 2) ∧ phi (1 + 40 * u * v + 38 * v ^ 2) ≤ (20277 / 20000) :=
      ⟨phi_lower htd htd_b.2 (by norm_num) (by norm_num), phi_upper htd (by norm_num) htd_b.1 (by norm_num) (by norm_num)⟩
    have hda := dphi_mem_Icc (by norm_num) hta_b (by norm_num) ha_b
    have hdb := dphi_mem_Icc (by norm_num) htb_b (by norm_num) hb_b
    have hde := dphi_mem_Icc (by norm_num) hte_b (by norm_num) he_b
    have hdc := dphi_mem_Icc (by norm_num) htc_b (by norm_num) hc_b
    have hdd := dphi_mem_Icc (by norm_num) htd_b (by norm_num) hd_b
    have hdau := mul_mem_Icc_of_corners (dphi (1 - u ^ 2)) (-2 * u) _ _ (-673151 / 500000) (-673101 / 500000) (12267 / 5000) (24543 / 10000)
      hda ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdbv := mul_mem_Icc_of_corners (dphi (1 - v ^ 2)) (-2 * v) _ _ (707821 / 500000) (707871 / 500000) (-1203 / 400) (-30063 / 10000)
      hdb ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdeu := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-v) _ _ (707821 / 1000000) (707871 / 1000000) (-1233 / 5000) (-154 / 625)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdev := mul_mem_Icc_of_corners (dphi (1 - u * v)) (-u) _ _ (-673151 / 1000000) (-673101 / 1000000) (2343 / 10000) (469 / 2000)
      hde ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcu := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (80 * u + 38 * v) _ _ (13474491 / 500000) (13477441 / 500000) (-34957 / 2000) (-17399 / 1000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hdcv := mul_mem_Icc_of_corners (dphi (1 + 40 * u ^ 2 + 38 * u * v)) (38 * u) _ _ (12788919 / 500000) (12789869 / 500000) (-41467 / 2500) (-165137 / 10000)
      hdc ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddu := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * v) _ _ (-707871 / 25000) (-707821 / 25000) (194437 / 10000) (19537 / 1000)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hddv := mul_mem_Icc_of_corners (dphi (1 + 40 * u * v + 38 * v ^ 2)) (40 * u + 76 * v) _ _ (-6718539 / 250000) (-6717089 / 250000) (184517 / 10000) (185429 / 10000)
      hdd ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hJ11 : ((-123671 / 125) : ℝ) ≤ J11_20_19 u v ∧ J11_20_19 u v ≤ (-980201 / 1000) := by
      unfold J11_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v)) - dphi (1 - u ^ 2) * (-2 * u))
        (673101 / 50000) (673151 / 50000) (-723683 / 10000) (-360247 / 5000) (-121787 / 125) (-96993 / 100)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hdau], by linarith only [hdcu, hdau]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (-13449549 / 500000) (-13448599 / 500000) (5529 / 2500) (11923 / 5000) (-8018 / 125) (-11897 / 200)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, ha_b, ht1, ht2], by linarith only [hc_b, ha_b, ht1, ht2]⟩
    have hJ12 : ((-178971 / 200) : ℝ) ≤ J12_20_19 u v ∧ J12_20_19 u v ≤ (-443141 / 500) := by
      unfold J12_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (20 * u) (4 * (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u)))
        (673101 / 50000) (673151 / 50000) (-41467 / 625) (-165137 / 2500) (-446617 / 500) (-889231 / 1000)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv], by linarith only [hdcv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (38 * v) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (-13449549 / 500000) (-13448599 / 500000) (1019 / 625) (17949 / 10000) (-24141 / 500) (-43853 / 1000)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ21 : ((-471197 / 500) : ℝ) ≤ J21_20_19 u v ∧ J21_20_19 u v ≤ (-932489 / 1000) := by
      unfold J21_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v)))
        (-13449549 / 1000000) (-13448599 / 1000000) (194437 / 2500) (19537 / 250) (-131382 / 125) (-522981 / 500)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddu], by linarith only [hddu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (80 * u + 38 * v) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * v) - dphi (1 - u * v) * (-v))
        (673101 / 25000) (673151 / 25000) (5529 / 2500) (11923 / 5000) (11909 / 200) (8026 / 125)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcu, hddu, hdeu], by linarith only [hdcu, hddu, hdeu]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hc_b, hd_b, he_b, ht1, ht2], by linarith only [hc_b, hd_b, he_b, ht1, ht2]⟩
    have hJ22 : ((-947427 / 1000) : ℝ) ≤ J22_20_19 u v ∧ J22_20_19 u v ≤ (-468923 / 500) := by
      unfold J22_20_19; dsimp only
      have ht1 := mul_mem_Icc_of_corners (19 * v) (4 * (dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v)) - dphi (1 - v ^ 2) * (-2 * v))
        (-13449549 / 1000000) (-13448599 / 1000000) (768131 / 10000) (771791 / 10000) (-41521 / 40) (-258257 / 250)
        ⟨by linarith only [hv_b], by linarith only [hv_b]⟩
        ⟨by linarith only [hddv, hdbv], by linarith only [hddv, hdbv]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have ht2 := mul_mem_Icc_of_corners (40 * u) (dphi (1 + 40 * u ^ 2 + 38 * u * v) * (38 * u) + dphi (1 + 40 * u * v + 38 * v ^ 2) * (40 * u + 76 * v) - dphi (1 - u * v) * (-u))
        (673101 / 25000) (673151 / 25000) (1019 / 625) (17949 / 10000) (5487 / 125) (4833 / 100)
        ⟨by linarith only [hu_b], by linarith only [hu_b]⟩
        ⟨by linarith only [hdcv, hddv, hdev], by linarith only [hdcv, hddv, hdev]⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      exact ⟨by linarith only [hd_b, hb_b, ht1, ht2], by linarith only [hd_b, hb_b, ht1, ht2]⟩
    dsimp only [a11, a12, a21, a22]
    have hm11 : |1 - ((-101 / 10000) * J11_20_19 u v + (19 / 2000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm12 : |-((-101 / 10000) * J12_20_19 u v + (19 / 2000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    have hm21 : |-((1 / 100) * J11_20_19 u v + (-21 / 2000) * J21_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ11, hJ21], by linarith only [hJ11, hJ21]⟩
    have hm22 : |1 - ((1 / 100) * J12_20_19 u v + (-21 / 2000) * J22_20_19 u v)| ≤ 1 / 4 := by
      rw [abs_le]; exact ⟨by linarith only [hJ12, hJ22], by linarith only [hJ12, hJ22]⟩
    exact ⟨by linarith only [hm11, hm12], by linarith only [hm21, hm22]⟩
  obtain ⟨⟨u, v⟩, hp_mem, hF1, hF2⟩ := banach_box_root_20_19 (by dsimp only [r]; norm_num)
    (by dsimp only [a11, a12, a21, a22]; norm_num) hdom hcontr hcenter
  have ⟨hta, htb, hte, htc, htd⟩ := hdom (u, v) hp_mem
  rcases hp_mem with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  dsimp only [u0, v0, r] at hu1 hu2 hv1 hv2
  have hdom_uv : (u, v) ∈ Dplus ∨ (u, v) ∈ Dminus 20 19 1 := Or.inr ⟨by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], by linarith only [htc], by linarith only [htd]⟩
  have hF1' : F1 20 19 1 u v = 0 := by
    unfold F1; unfold F1_20_19 at hF1
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  have hF2' : F2 20 19 1 u v = 0 := by
    unfold F2; unfold F2_20_19 at hF2
    have hc_eq : 1 + (2 * (20 : ℝ) * u ^ 2 + 2 * 19 * u * v) / 1 = 1 + 40 * u ^ 2 + 38 * u * v := by ring
    have hd_eq : 1 + (2 * (20 : ℝ) * u * v + 2 * 19 * v ^ 2) / 1 = 1 + 40 * u * v + 38 * v ^ 2 := by ring
    rw [hc_eq, hd_eq]; linarith
  let cfg := dziobek_zero_to_newtonian (by norm_num) (by norm_num) (by norm_num) hdom_uv hF1' hF2'
  have ha3 : cfg.a ^ 3 * (1 - u ^ 2) = 1 := by
    simp only [cfg, dziobek_zero_to_newtonian_a]
    have ha2 : Real.sqrt (phi (1 - u ^ 2)) ^ 2 = phi (1 - u ^ 2) := Real.sq_sqrt (le_of_lt (phi_pos hta))
    have ha_pos : 0 < Real.sqrt (phi (1 - u ^ 2)) := Real.sqrt_pos.mpr (phi_pos hta)
    have h6 : (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2 = 1 := by
      calc (Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2)) ^ 2
          = (Real.sqrt (phi (1 - u ^ 2)) ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by ring
        _ = phi (1 - u ^ 2) ^ 3 * (1 - u ^ 2) ^ 2 := by rw [ha2]
        _ = 1 := phi_cube_mul_sq hta
    have hpos : 0 < Real.sqrt (phi (1 - u ^ 2)) ^ 3 * (1 - u ^ 2) := by positivity
    nlinarith
  exact ⟨cfg, u, v, by linarith only [hu1], by linarith only [hu2], by linarith only [hv1], by linarith only [hv2], ha3⟩


/-- **MASTER ASYMMETRIC 6-ROOT THEOREM (Resolves Reservation 5)**:
    For asymmetric positive masses `(20, 20, 19, 19, 1)`, there exist **6 strictly 3D
    Newtonian $C_{2v}$ 5-body central configurations** (`3` in `D⁺` and `3` in `D⁻`)
    whose mutual distance `a = r₁₂` between the unique mass-20 pair `{q1, q2}` is
    **strictly pairwise distinct** across all 6 configurations.
    Consequently, all 6 configurations are pairwise non-isometric even modulo all of
    `O(3)` and all mass-preserving body permutations! -/
theorem six_asymmetric_nonisometric_3D_C2v_central_configurations :
    ∃ cfgs : Fin 6 → C2vCentralConfig 20 19 1,
      ∀ i j : Fin 6, i ≠ j → (cfgs i).a ≠ (cfgs j).a := by
  obtain ⟨c1, u1, v1, hu1l, hu1u, _, _, ha1⟩ := exists_asym_root1_Dp
  obtain ⟨c2, u2, v2, hu2l, hu2u, _, _, ha2⟩ := exists_asym_root2_Dm
  obtain ⟨c3, u3, v3, hu3l, hu3u, _, _, ha3⟩ := exists_asym_root3_Dp
  obtain ⟨c4, u4, v4, hu4l, hu4u, _, _, ha4⟩ := exists_asym_root4_Dm
  obtain ⟨c5, u5, v5, hu5l, hu5u, _, _, ha5⟩ := exists_asym_root5_Dp
  obtain ⟨c6, u6, v6, hu6l, hu6u, _, _, ha6⟩ := exists_asym_root6_Dm
  let cfgs : Fin 6 → C2vCentralConfig 20 19 1 := fun i =>
    match i with
    | ⟨0, _⟩ => c1
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c3
    | ⟨3, _⟩ => c4
    | ⟨4, _⟩ => c5
    | ⟨5, _⟩ => c6
  let us : Fin 6 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => u1
    | ⟨1, _⟩ => u2
    | ⟨2, _⟩ => u3
    | ⟨3, _⟩ => u4
    | ⟨4, _⟩ => u5
    | ⟨5, _⟩ => u6
  have ha_eq_u : ∀ i : Fin 6, (cfgs i).a ^ 3 * (1 - (us i) ^ 2) = 1 ∧ 0 < us i := by
    intro i; fin_cases i
    · exact ⟨ha1, by linarith⟩
    · exact ⟨ha2, by linarith⟩
    · exact ⟨ha3, by linarith⟩
    · exact ⟨ha4, by linarith⟩
    · exact ⟨ha5, by linarith⟩
    · exact ⟨ha6, by linarith⟩
  have ha_ne_of_u_ne : ∀ i j : Fin 6, us i ≠ us j → (cfgs i).a ≠ (cfgs j).a := by
    intro i j hne haeq
    have ⟨h1, hu_i⟩ := ha_eq_u i
    have ⟨h2, hu_j⟩ := ha_eq_u j
    rw [haeq] at h1
    have ha3_ne : (cfgs j).a ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt (cfgs j).ha)
    have hu2_eq : 1 - (us i) ^ 2 = 1 - (us j) ^ 2 := mul_left_cancel₀ ha3_ne (by linarith)
    have : (us i - us j) * (us i + us j) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact hne (sub_eq_zero.mp h0)
    · linarith
  refine ⟨cfgs, ?_⟩
  intro i j hij
  apply ha_ne_of_u_ne i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (dsimp only [us]; linarith)

end Spatial5C2v
