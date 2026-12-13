/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.Analytic.CoulombIncrementExponential
public import DOZZ.Correlations.Residue.ComplementMass
public import DOZZ.ShiftEquations.Quotient.RemovablePeriodic
public import DOZZ.ShiftEquations.Rbar.Representation
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Connected.LocallyConnected

public section

namespace DOZZ.Proofs

/-! # The extended charge domain and the finite DOZZ denominator -/

/-- The extended moment bounds imply the three strict triangle inequalities. -/
theorem roots_extended_triangle {γ a b c : ℝ} (hγ : 0 < γ)
    (h : ExtendedSeiberg3 γ a b c) : a < b + c ∧ b < a + c ∧ c < a + b := by
  have h1 := lt_of_lt_of_le h.2.2.2 ((min_le_right _ _).trans (min_le_left _ _))
  have h2 := lt_of_lt_of_le h.2.2.2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := lt_of_lt_of_le h.2.2.2 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he : -sExp γ a b c = (2 * Q γ - (a + b + c)) / γ := by unfold sExp; ring
  rw [he] at h1 h2 h3
  have e (x : ℝ) : 2 / γ * (Q γ - x) = (2 * (Q γ - x)) / γ := by ring
  rw [e] at h1 h2 h3
  have h1' := (div_lt_div_iff_of_pos_right hγ).mp h1
  have h2' := (div_lt_div_iff_of_pos_right hγ).mp h2
  have h3' := (div_lt_div_iff_of_pos_right hγ).mp h3
  exact ⟨by linarith, by linarith, by linarith⟩
end DOZZ.Proofs

namespace DOZZ.Proofs

open Complex _root_.Set

/-! # Meromorphic DOZZ expressions along analytic charge lines -/

/-- The normalized formula is meromorphic along every entire analytic charge curve. -/
theorem roots_formula_line_meromorphic {γ μ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hU : IsUpsilon γ U)
    (A : Fin 3 → ℂ → ℂ) (hA : ∀ i, Differentiable ℂ (A i)) :
    MeromorphicOn (fun z =>
      (μ ^ ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ) /
        Complex.Gamma ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ)) *
          dozzFormula γ μ U (A 0 z) (A 1 z) (A 2 z)) univ := by
  intro z _
  have ha : ∀ i, AnalyticAt ℂ (A i) z := fun i => (hA i).analyticAt z
  have hS : AnalyticAt ℂ (fun w => (A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ) z :=
    (((ha 0).add (ha 1)).add (ha 2)).sub analyticAt_const |>.div_const
  have hμslit : (μ : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.mpr hμ
  have hnorm :=
    (analyticAt_const.cpow hS hμslit).meromorphicAt.fun_div
      ((meromorphicAt_complexGamma _).comp_analyticAt hS)
  have hUa : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ (fun w => U (f w)) z :=
    fun f => (hU.1.analyticAt (f z)).comp
  have hpow : AnalyticAt ℂ (fun w =>
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^
        ((2 * Q γ - (A 0 w + A 1 w + A 2 w)) / γ)) z :=
    analyticAt_const.cpow (analyticAt_const.sub (((ha 0).add (ha 1)).add (ha 2))).div_const (Complex.ofReal_mem_slitPlane.mpr (dozzFormula_base_pos hγ hγ2 hμ))
  have hhalf : AnalyticAt ℂ (fun w => (A 0 w + A 1 w + A 2 w) / 2) z :=
    (((ha 0).add (ha 1)).add (ha 2)).div_const
  have hden : AnalyticAt ℂ (fun w =>
      U ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / 2) *
        U ((A 0 w + A 1 w + A 2 w) / 2 - A 0 w) *
        U ((A 0 w + A 1 w + A 2 w) / 2 - A 1 w) *
        U ((A 0 w + A 1 w + A 2 w) / 2 - A 2 w)) z :=
    (((hUa _ ((((ha 0).add (ha 1)).add (ha 2)).sub analyticAt_const |>.div_const)).mul
      (hUa _ (hhalf.sub (ha 0)))).mul (hUa _ (hhalf.sub (ha 1)))).mul (hUa _ (hhalf.sub (ha 2)))
  exact hnorm.fun_mul ((hpow.mul (((analyticAt_const.mul (hUa _ (ha 0))).mul (hUa _ (ha 1))).mul (hUa _ (ha 2)))).meromorphicAt.fun_div hden.meromorphicAt)

/-! # Regularity at pole-free extended charges -/

/-- Every denominator factor of the DOZZ expression is nonzero at finite extended charges. -/
theorem roots_dozz_denominator_ne_zero {γ a b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {U : ℂ → ℂ} (hU : IsUpsilon γ U) (h : ExtendedSeiberg3 γ a b c)
    (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    U ((a + b + c - 2 * Q γ) / 2) * U ((a + b + c) / 2 - a) *
      U ((a + b + c) / 2 - b) * U ((a + b + c) / 2 - c) ≠ 0 := by
  /- All three charges in the extended three-point domain are positive. -/
  have roots_extended_positive : 0 < a ∧ 0 < b ∧ 0 < c := by
    obtain ⟨h1, h2, h3⟩ := roots_extended_triangle hγ h
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨ht1, ht2, ht3⟩ := roots_extended_triangle hγ h
  obtain ⟨ha, hb, hc⟩ := roots_extended_positive
  have hu (x : ℝ) (hx : 0 < x) (hxQ : x < Q γ) := hU.2 (x : ℂ) hx hxQ ▸ Complex.exp_ne_zero _
  /- The zero-mode Upsilon factor is nonzero at every pole-free extended triple. -/
  have h0 : U ((a + b + c - 2 * Q γ) / 2 : ℝ) ≠ 0 := by
    let w := (a + b + c - 2 * Q γ) / 2
    have hwlo : -(2 / γ) < w := by
      have hb := lt_of_lt_of_le h.2.2.2 (min_le_left _ _)
      have he : -sExp γ a b c = (2 * Q γ - (a + b + c)) / γ := by unfold sExp; ring
      rw [he] at hb
      have hb' := (div_lt_iff₀ hγ).mp hb
      conv at hb' => rhs; equals 4 / γ => field_simp
      rw [show 4 / γ = 2 * (2 / γ) by ring] at hb'
      dsimp only [w]
      linarith only [hb']
    have hwQ : w < Q γ := by
      have hQ : 0 < Q γ := by unfold Q; positivity
      dsimp only [w]
      linarith only [h.1, h.2.1, h.2.2.1, hQ]
    intro hz
    obtain ⟨m, n, hn | hn⟩ := (IsUpsilon.eq_zero_iff hγ hγ2 hU w).mp hz
    · have he : w = -(m * (γ / 2) + n * (2 / γ)) :=
        Complex.ofReal_inj.mp (by simpa using hn)
      have hn0 : n = 0 := by
        by_contra hne
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        have hm0 : 0 ≤ m * (γ / 2) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hn1 (show 0 ≤ 2 / γ by positivity)
        linarith only [hwlo, he, hm0, hmul]
      subst n
      simp only [Nat.cast_zero, zero_mul, add_zero] at he
      apply hs m
      unfold sExp
      grind
    · have he := Complex.ofReal_inj.mp hn
      have hm0 : 0 ≤ m * (γ / 2) := by positivity
      have hn0 : 0 ≤ n * (2 / γ) := by positivity
      linarith
  have h1 := hu ((a + b + c) / 2 - a) (by linarith) (by linarith only [h.2.1, h.2.2.1, ha])
  have h2 := hu ((a + b + c) / 2 - b) (by linarith) (by linarith only [h.1, h.2.2.1, hb])
  have h3 := hu ((a + b + c) / 2 - c) (by linarith) (by linarith only [h.1, h.2.1, hc])
  norm_cast at h0 h1 h2 h3 ⊢
  grind
/-- The normalized DOZZ expression is analytic along a charge curve at each finite extended triple. -/
theorem roots_formula_line_analyticAt {γ μ : ℝ} {U : ℂ → ℂ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hU : IsUpsilon γ U)
    (A : Fin 3 → ℂ → ℂ) (z : ℂ) (hA : ∀ i, AnalyticAt ℂ (A i) z)
    (a b c : ℝ) (h0 : A 0 z = a) (h1 : A 1 z = b) (h2 : A 2 z = c)
    (hα : ExtendedSeiberg3 γ a b c) (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    AnalyticAt ℂ (fun w => (μ ^ ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ) /
      Complex.Gamma ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ)) *
        dozzFormula γ μ U (A 0 w) (A 1 w) (A 2 w)) z := by
  have hS : AnalyticAt ℂ (fun w => (A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ) z :=
    (((hA 0).add (hA 1)).add (hA 2)).sub analyticAt_const |>.div_const
  have hGamma : AnalyticAt ℂ (fun w => (Complex.Gamma ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ))⁻¹) z :=
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp hS
  have hUa : ∀ f : ℂ → ℂ, AnalyticAt ℂ f z → AnalyticAt ℂ (fun w => U (f w)) z :=
    fun f => (hU.1.analyticAt (f z)).comp
  have hpow : AnalyticAt ℂ (fun w =>
      ((dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) : ℝ) : ℂ) ^
        ((2 * Q γ - (A 0 w + A 1 w + A 2 w)) / γ)) z :=
    analyticAt_const.cpow (analyticAt_const.sub (((hA 0).add (hA 1)).add (hA 2))).div_const
      (Complex.ofReal_mem_slitPlane.mpr (dozzFormula_base_pos hγ hγ2 hμ))
  have hhalf : AnalyticAt ℂ (fun w => (A 0 w + A 1 w + A 2 w) / 2) z :=
    (((hA 0).add (hA 1)).add (hA 2)).div_const
  have hden : AnalyticAt ℂ (fun w => U ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / 2) *
      U ((A 0 w + A 1 w + A 2 w) / 2 - A 0 w) *
      U ((A 0 w + A 1 w + A 2 w) / 2 - A 1 w) *
      U ((A 0 w + A 1 w + A 2 w) / 2 - A 2 w)) z :=
    (((hUa _ ((((hA 0).add (hA 1)).add (hA 2)).sub analyticAt_const |>.div_const)).mul
      (hUa _ (hhalf.sub (hA 0)))).mul (hUa _ (hhalf.sub (hA 1)))).mul (hUa _ (hhalf.sub (hA 2)))
  exact ((analyticAt_const.cpow hS (Complex.ofReal_mem_slitPlane.mpr hμ)).fun_mul hGamma).mul ((hpow.mul (((analyticAt_const.mul (hUa _ (hA 0))).mul (hUa _ (hA 1))).mul (hUa _ (hA 2)))).div hden (by rw [h0, h1, h2]; exact roots_dozz_denominator_ne_zero hγ hγ2 hU hα hs))

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-! # Convex charge segments for continuation -/

/-- The extended bounds become affine inequalities at fixed positive gamma. -/
theorem roots_extended_linear_bounds {γ a b c : ℝ} (hγ : 0 < γ)
    (h : ExtendedSeiberg3 γ a b c) :
    2 * Q γ - (a + b + c) < 4 / γ ∧
      2 * Q γ - (a + b + c) < 2 * (Q γ - a) ∧
      2 * Q γ - (a + b + c) < 2 * (Q γ - b) ∧
      2 * Q γ - (a + b + c) < 2 * (Q γ - c) := by
  obtain ⟨h1, h2, h3⟩ := roots_extended_triangle hγ h
  have hb := lt_of_lt_of_le h.2.2.2 (min_le_left _ _)
  conv at hb => lhs; equals (2 * Q γ - (a + b + c)) / γ => unfold sExp; ring
  have hb' := (div_lt_iff₀ hγ).mp hb
  conv at hb' => rhs; equals 4 / γ => field_simp
  exact ⟨hb', by linarith, by linarith, by linarith⟩
/-- Every real segment joining extended triples remains in the strict extended domain. -/
theorem roots_extendedSeiberg3_segment {γ a b c d e f : ℝ} (hγ : 0 < γ)
    (ha : ExtendedSeiberg3 γ a b c) (hb : ExtendedSeiberg3 γ d e f)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    ExtendedSeiberg3 γ (t * a + (1 - t) * d) (t * b + (1 - t) * e) (t * c + (1 - t) * f) := by
  have hmix (x y L : ℝ) (hx : x < L) (hy : y < L) : t * x + (1 - t) * y < L := by
    exact (convex_Iio L) hx hy ht.1 (sub_nonneg.mpr ht.2) (by ring)
  obtain ⟨ha0, ha1, ha2, ha3⟩ := roots_extended_linear_bounds hγ ha
  obtain ⟨hb0, hb1, hb2, hb3⟩ := roots_extended_linear_bounds hγ hb
  apply extendedSeiberg3_of_lt hγ (hmix _ _ _ ha.1 hb.1) (hmix _ _ _ ha.2.1 hb.2.1)
    (hmix _ _ _ ha.2.2.1 hb.2.2.1)
  · grind
  · obtain ⟨h1, _, _⟩ := roots_extended_triangle hγ ha
    obtain ⟨h2, _, _⟩ := roots_extended_triangle hγ hb
    have h := hmix (a - b - c) (d - e - f) 0 (by linarith) (by linarith)
    linarith
  · obtain ⟨_, h1, _⟩ := roots_extended_triangle hγ ha
    obtain ⟨_, h2, _⟩ := roots_extended_triangle hγ hb
    have h := hmix (b - a - c) (e - d - f) 0 (by linarith) (by linarith)
    linarith
  · obtain ⟨_, _, h1⟩ := roots_extended_triangle hγ ha
    obtain ⟨_, _, h2⟩ := roots_extended_triangle hγ hb
    have h := hmix (c - a - b) (f - d - e) 0 (by linarith) (by linarith)
    linarith
/-- A strict near-Q cube with 3 eta below Q lies in the ordinary Seiberg domain. -/
theorem roots_extended_cube {γ η a b c : ℝ} (hγ : 0 < γ) (hη : 3 * η < Q γ)
    (ha : Q γ - η < a) (haQ : a < Q γ) (hb : Q γ - η < b) (hbQ : b < Q γ)
    (hc : Q γ - η < c) (hcQ : c < Q γ) : ExtendedSeiberg3 γ a b c := by
  have hs : 2 * Q γ < a + b + c := by linarith
  have h4 : 0 < 4 / γ := by positivity
  exact extendedSeiberg3_of_lt hγ haQ hbQ hcQ (by linarith)
    (by linarith) (by linarith) (by linarith)

/-! # Pole-free normalization of the two DOZZ roots -/

/-- On the pole-free locus the complex normalization removes the real Gamma factor exactly. -/
theorem roots_unitVolume_normalization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ a b c : ℝ) (hμ : 0 < μ)
    (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    ((μ : ℂ) ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)) *
      (structureConstant P M γ μ a b c : ℂ) =
        (unitVolumeStructureConstant P M γ a b c : ℂ) := by
  have hGamma := Complex.Gamma_ne_zero (fun n hn =>
    hs n (Complex.ofReal_inj.mp (by simpa using hn)))
  rw [residue_structureConstant_eq_unitVolume, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.Gamma_ofReal, ← Complex.ofReal_cpow hμ.le]
  have hGammaR := hGamma
  simp [Complex.Gamma_ofReal] at hGammaR
  field_simp [hGammaR]
  conv_lhs => lhs; equals 1 =>
    exact_mod_cast by
      rw [← Real.rpow_add hμ, add_neg_cancel, Real.rpow_zero]
  rw [one_mul]
/-- A normalized value equality determines the full structure constant on the pole-free locus. -/
theorem roots_structureConstant_of_unitVolume_value {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ a b c : ℝ) (hμ : 0 < μ)
    (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) (D : ℂ)
    (hD : (unitVolumeStructureConstant P M γ a b c : ℂ) =
      ((μ : ℂ) ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)) * D) :
    (structureConstant P M γ μ a b c : ℂ) = D := by
  apply mul_left_cancel₀ (div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hμ.ne'))) (Complex.Gamma_ne_zero (fun n hn =>
    hs n (Complex.ofReal_inj.mp (by simpa using hn)))))
  exact (roots_unitVolume_normalization P M γ μ a b c hμ hs).trans hD

/-! # Continuing the calibrated cube identity to the finite extended domain -/

/-- A calibrated near-Q cube determines the unit-volume moment at every pole-free extended triple. -/
theorem roots_unitVolume_of_cube {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ) (hη : 0 < η) (hηQ : 3 * η < Q γ)
    (U : ℂ → ℂ) (hU : IsUpsilon γ U) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hcube : ∀ a b c : ℝ, Q γ - η < a → a < Q γ → Q γ - η < b → b < Q γ →
      Q γ - η < c → c < Q γ → (unitVolumeStructureConstant P M γ a b c : ℂ) =
        ((μ : ℂ) ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)) * dozzFormula γ μ U a b c)
    (a b c : ℝ) (hα : ExtendedSeiberg3 γ a b c) (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    (unitVolumeStructureConstant P M γ a b c : ℂ) =
      ((μ : ℂ) ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)) * dozzFormula γ μ U a b c := by
  let q := Q γ - η / 2
  let α := ![a, b, c]
  let A : ℂ → Fin 3 → ℂ := fun z i => q + z * (α i - q : ℝ)
  let G := fun z => (μ ^ ((A z 0 + A z 1 + A z 2 - 2 * Q γ) / γ) /
    Complex.Gamma ((A z 0 + A z 1 + A z 2 - 2 * Q γ) / γ)) * dozzFormula γ μ U (A z 0) (A z 1) (A z 2)
  have hqlo : Q γ - η < q := by dsimp only [q]; linarith only [hη]
  have hqhi : q < Q γ := by dsimp only [q]; linarith only [hη]
  have hqα := roots_extended_cube hγ hηQ hqlo hqhi hqlo hqhi hqlo hqhi
  have hqs : 0 < sExp γ q q q := by
    apply div_pos _ hγ
    dsimp only [q]
    linarith only [hηQ, hη]
  have hA : Differentiable ℂ A := by
    apply differentiable_pi.mpr
    intro i
    exact (differentiable_const _).add (differentiable_id.mul_const _)
  have hAr (t : ℝ) : A t = complexifyNCharges (fun i => q + t * (α i - q)) := by
    ext i
    simp only [A, complexifyNCharges]
    push_cast
    ring
  obtain ⟨V, hVo, hVα, f, hfd, hfv⟩ := unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  let W := A ⁻¹' V
  have hWo := hVo.preimage hA.continuous
  have hWpath : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) ∈ W := by
    intro t ht
    change _ ∈ V
    rw [hAr]
    apply hVα
    convert roots_extendedSeiberg3_segment hγ hα hqα t ht using 1 <;> simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hW0 := hWpath 0 ⟨le_rfl, zero_le_one⟩
  let T := connectedComponentIn W 0
  have hT1 : 1 ∈ T := by
    exact ((show IsPreconnected (Icc (0 : ℝ) 1) from isPreconnected_Icc).image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn (mem_image_of_mem Complex.ofReal ⟨le_rfl, zero_le_one⟩) (by rintro _ ⟨t, ht, rfl⟩; exact hWpath t ht) (mem_image_of_mem Complex.ofReal ⟨zero_le_one, le_rfl⟩)
  have hFdiff :=
    hfd.comp hA.differentiableOn (fun _ hz => hz)
  have hG0 := roots_formula_line_analyticAt hγ hγ2 hμ hU (fun i z => A z i) 0
    (fun i => ((differentiable_const _).add (differentiable_id.mul_const _)).analyticAt 0)
    q q q (by ring) (by ring)
    (by ring) hqα (fun n hn =>
      (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) (hn ▸ hqs))
  have hreal : ∀ᶠ t : ℝ in nhds 0, f (A t) = G t := by
    have hlo : ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin 3, Q γ - η < q + t * (α i - q) := by
      rw [eventually_all]
      intro i
      have hc : ContinuousAt (q + · * (α i - q)) 0 := by fun_prop
      exact continuousAt_const.eventually_lt hc (by linarith)
    have hhi : ∀ᶠ t : ℝ in nhds 0, ∀ i : Fin 3, q + t * (α i - q) < Q γ := by
      rw [eventually_all]
      intro i
      have hc : ContinuousAt (q + · * (α i - q)) 0 := by fun_prop
      exact hc.tendsto.eventually_lt_const (by linarith)
    filter_upwards [hlo, hhi] with t htlo hthi
    let β := fun i => q + t * (α i - q)
    rw [hAr, hfv β (roots_extended_cube hγ hηQ (htlo 0) (hthi 0) (htlo 1) (hthi 1) (htlo 2) (hthi 2)), hcube (β 0) (β 1) (β 2) (htlo 0) (hthi 0) (htlo 1) (hthi 1) (htlo 2) (hthi 2)]
    simp only [G, hAr]
    simp only [complexifyNCharges, sExp, β]
    push_cast
    rfl
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hreal
  have hG1 := roots_formula_line_analyticAt hγ hγ2 hμ hU (fun i z => A z i) 1
    (fun i => ((differentiable_const _).add (differentiable_id.mul_const _)).analyticAt 1)
    a b c (by simp [A, α, Matrix.cons_val_zero, one_mul])
    (by simp [A, α, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul])
    (by simp [A, α, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul]) hα hs
  have he := roots_eq_of_meromorphic_continuation T isPreconnected_connectedComponentIn
    (fun z => f (A z)) G (by
      intro z hz
      exact (hFdiff.analyticAt (hWo.mem_nhds (connectedComponentIn_subset W 0 hz))).meromorphicAt) ((roots_formula_line_meromorphic hγ hγ2 hμ hU (fun i z => A z i)
      (fun i => (differentiable_const _).add (differentiable_id.mul_const _))).mono_set (subset_univ T)) 0 1 (mem_connectedComponentIn hW0) hT1 (((hFdiff.analyticAt (hWo.mem_nhds hW0)).frequently_eq_iff_eventually_eq hG0).mp (frequently_eq_of_real_interval 0 R hR (fun z => f (A z)) G
        (fun t ht => hball (by assumption))))
    (hFdiff.analyticAt (hWo.mem_nhds (hWpath 1 ⟨zero_le_one, le_rfl⟩))).continuousAt hG1.continuousAt
  have hA1 : A 1 = complexifyNCharges α := by ext i; simp only [A, complexifyNCharges, one_mul]; push_cast; ring
  rw [hA1, hfv α hα] at he
  simpa only [G, hA1, complexifyNCharges, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    sExp, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using he

/-! # Irrational-gamma root assembly from the calibrated residual identity -/

/-- The source's sufficiently small cube can always be chosen in the first-case regime. -/
theorem roots_small_cube (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ η : ℝ, 0 < η ∧ η ≤ γ / 4 ∧ Q γ - 2 * η > γ ∧ 3 * η < Q γ := by
  have hQ : γ < Q γ := by
    have hq : γ / 2 < 2 / γ := by
      apply (lt_div_iff₀ hγ).mpr
      nlinarith only [hγ, hγ2]
    unfold Q
    linarith only [hq]
  let η := min ((Q γ - γ) / 8) (γ / 4)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  have hη1 : η ≤ (Q γ - γ) / 8 := min_le_left _ _
  exact ⟨η, hη, min_le_right _ _, by linarith, by linarith⟩
/-! # Strict parameter neighborhoods for the root continuity argument -/

/-- The three-coordinate finite-insertion bounds recover the canonical extended triple. -/
theorem roots_extendedSeiberg3_of_N {γ a b c : ℝ}
    (h : ExtendedSeibergN γ ![a, b, c]) : ExtendedSeiberg3 γ a b c := by
  have he : nPointSExp γ ![a, b, c] = sExp γ a b c := by
    simp only [nPointSExp, sExp, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨h.1 0, h.1 1, h.1 2, ?_⟩
  exact lt_min (by simpa [he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h.2.1)
    (lt_min (by simpa [he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h.2.2 0)
      (lt_min (by simpa [he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h.2.2 1) (by simpa [he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h.2.2 2)))
/-- Strict extended charges persist when gamma varies near an admissible value. -/
theorem roots_extended_parameters_nhds {γ a b c : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hα : ExtendedSeiberg3 γ a b c) :
    ∀ᶠ g : ℝ in nhds γ, 0 < g ∧ g < 2 ∧ ExtendedSeiberg3 g a b c := by
  filter_upwards [(continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds).eventually (extendedSeibergN_mem_nhds _ hγ hγ2
    (extendedSeibergN_of_extendedSeiberg3 hα))] with g hg
  exact ⟨hg.1, hg.2.1, roots_extendedSeiberg3_of_N hg.2.2⟩
/-! # Irrational-square density and pole-free gamma neighborhoods -/

/-- Irrational squared parameters occur in every neighborhood of a positive gamma. -/
theorem roots_frequently_irrational_sq (γ : ℝ) (hγ : 0 < γ) :
    ∃ᶠ g : ℝ in nhds γ, Irrational (g ^ 2) := by
  rw [Filter.frequently_iff]
  intro V hV
  have ht : Tendsto Real.sqrt (nhds (γ ^ 2)) (nhds γ) := by
    have ht := Real.continuous_sqrt.tendsto (γ ^ 2)
    rw [Real.sqrt_sq hγ.le] at ht
    exact ht
  have hq : ∀ᶠ q : ℝ in nhds (γ ^ 2), Real.sqrt q ∈ V ∧ 0 ≤ q := by
    filter_upwards [ht.eventually hV, ((continuousAt_const.eventually_lt (show ContinuousAt (fun q : ℝ => q) (γ ^ 2) from continuousAt_id) (by positivity)))] with q hq hpos
    exact ⟨hq, hpos.le⟩
  obtain ⟨q, hqi, hqV, hqpos⟩ := ((mem_closure_iff_frequently.mp (dense_irrational (γ ^ 2))).and_eventually hq).exists
  grind
/-- The zero-mode exponent is continuous as gamma varies away from zero. -/
theorem roots_sExp_gamma_continuousAt (γ a b c : ℝ) (hγ : γ ≠ 0) :
    ContinuousAt (sExp · a b c) γ := by
  exact (continuousAt_const.sub (continuousAt_const.mul (continuousAt_Q hγ))).div continuousAt_id hγ
/-- Avoidance of all Gamma poles persists locally at a pole-free triple. -/
theorem roots_poleFree_gamma_nhds (γ a b c : ℝ) (hγ : γ ≠ 0)
    (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    ∀ᶠ g : ℝ in nhds γ, ∀ n : ℕ, sExp g a b c ≠ -n := by
  have hc := Complex.differentiable_one_div_Gamma.continuous.continuousAt.comp (Complex.continuous_ofReal.continuousAt.comp (roots_sExp_gamma_continuousAt γ a b c hγ))
  have hΓ := inv_ne_zero
    (Complex.Gamma_ne_zero (fun n hn => hs n (Complex.ofReal_inj.mp
      (by simpa using hn))))
  have he : ∀ᶠ g : ℝ in nhds γ, (Complex.Gamma (sExp g a b c))⁻¹ ≠ 0 :=
    hc.eventually_ne hΓ
  filter_upwards [he] with g hg n hn
  apply hg
  rw [hn, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.Gamma_neg_nat_eq_zero, inv_zero]
/-- The full structure constant is continuous in gamma at every finite extended triple. -/
theorem roots_structureConstant_gamma_continuousAt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ) (hX : IsEquatorGFF P X)
    (hM : ∀ g, 0 < g → g < 2 → IsGMCOf P X g (M g))
    (γ μ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : ExtendedSeiberg3 γ a b c) (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    ContinuousAt (fun g => structureConstant P (M g) g μ a b c) γ := by
  /- Joint continuity on compact admissible sets gives continuity of the canonical moment in gamma. -/
  have roots_unitVolume_gamma_continuousAt :
      ContinuousAt (fun g => unitVolumeStructureConstant P (M g) g a b c) γ := by
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (roots_extended_parameters_nhds hγ hγ2 hα)
    let J := Icc (γ - R / 2) (γ + R / 2)
    let A := fun g : ℝ => (g, (![a, b, c]))
    have hAc : Continuous A := continuous_id.prodMk continuous_const
    have hJdom : ∀ g ∈ J, 0 < g ∧ g < 2 ∧ ExtendedSeiberg3 g a b c := by
      intro g hg
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by grind, by grind⟩
    have hc := continuousOn_unitVolumeStructureConstant P X M hX hM (A '' J) (isCompact_Icc.image hAc) (by
      rintro q ⟨g, hg, rfl⟩
      exact hJdom g hg)
    exact (hc.comp hAc.continuousOn (fun g => mem_image_of_mem A)).continuousAt (Icc_mem_nhds (by linarith)
      (by linarith))
  have hS := roots_sExp_gamma_continuousAt γ a b c hγ.ne'
  simpa [Function.comp_def, Pi.mul_def, Pi.neg_def, residue_structureConstant_eq_unitVolume] using (((Real.continuous_const_rpow hμ.ne').continuousAt.comp hS.neg).mul ((Real.differentiableAt_Gamma hs).continuousAt.comp (f := (sExp · a b c)) hS)).mul (roots_unitVolume_gamma_continuousAt)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Complex Filter _root_.Set Topology

/-! # Gamma continuity of the explicit finite DOZZ expression -/

/-- The positive real prefactor in the DOZZ expression varies continuously in gamma. -/
theorem roots_continuousAt_dozzBase (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) :
    ContinuousAt (dozzBase · μ) γ := by
  have hr : 0 < γ ^ 2 / 4 ∧ γ ^ 2 / 4 < 1 := ⟨by positivity, by nlinarith⟩
  have hx : ((γ : ℂ) ^ 2 / 4).re = γ ^ 2 / 4 := by
    conv_lhs => arg 1; equals ((γ ^ 2 / 4 : ℝ) : ℂ) => push_cast; rfl
    rw [Complex.ofReal_re]
  have h2 : 0 < (1 - (γ : ℂ) ^ 2 / 4).re := by rw [Complex.sub_re, Complex.one_re, hx]; linarith only [hr.2]
  have hm : ContinuousAt (fun g : ℝ => (g : ℂ) ^ 2 / 4) γ := by fun_prop
  exact (continuousAt_const.mul continuousAt_const).mul (Complex.continuous_re.continuousAt.comp (by
    simpa only [Function.comp_def] using
      (continuousAt_lFun (ne_neg_nat_of_re_pos (hx ▸ hr.1)) (ne_neg_nat_of_re_pos h2)).comp (f := fun g : ℝ => (g : ℂ) ^ 2 / 4) hm))
/-- The finite DOZZ formula is continuous in gamma for every characterized Upsilon family. -/
theorem roots_dozzFormula_gamma_continuousAt (U : ℝ → ℂ → ℂ)
    (hU : ∀ g ∈ Ioo 0 2, IsUpsilon g (U g))
    (γ μ a b c : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα : ExtendedSeiberg3 γ a b c) (hs : ∀ n : ℕ, sExp γ a b c ≠ -n) :
    ContinuousAt (fun g => dozzFormula g μ (U g) a b c) γ := by
  have hUg := hU γ ⟨hγ, hγ2⟩
  have hUc (w : ℝ → ℂ) (hw : ContinuousAt w γ) : ContinuousAt (fun g => U g (w g)) γ := by
    /- The entire characterized Upsilon family is continuous at every subcritical parameter and argument. -/
    have roots_upsilon_family_continuousAt (z : ℂ) : ContinuousAt (Function.uncurry U) (γ, z) := (IsUpsilon.continuousOn_uncurry hU).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hγ, hγ2⟩, mem_univ z⟩)
    have hm : ContinuousAt (fun g => (g, w g)) γ := continuousAt_id.prodMk hw
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (roots_upsilon_family_continuousAt _).comp (f := fun g => (g, w g)) hm
  have hder : ContinuousAt (fun g => deriv (U g) 0) γ := by
    apply (hUc (fun g => (g / 2 : ℝ)) (by fun_prop)).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.mem_nhds ⟨hγ, hγ2⟩)] with g hg
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using IsUpsilon.deriv_zero hg.1 hg.2 (hU g hg)
  have hQ := continuousAt_Q hγ.ne'
  have hQc := Complex.continuous_ofReal.continuousAt.comp hQ
  have hExp : ContinuousAt (fun g => (2 * Q g - ((a : ℂ) + b + c)) / g) γ :=
    (continuousAt_const.mul hQc |>.sub continuousAt_const).div
      Complex.continuous_ofReal.continuousAt (Complex.ofReal_ne_zero.mpr hγ.ne')
  have hrealpow : ContinuousAt (fun g => (g / 2) ^ (2 - g ^ 2 / 2)) γ :=
    (continuousAt_id.div_const 2).rpow (by fun_prop) (Or.inl (by positivity))
  exact (((Complex.continuous_ofReal.continuousAt.comp ((roots_continuousAt_dozzBase γ μ hγ hγ2).mul hrealpow)).cpow hExp (Complex.ofReal_mem_slitPlane.mpr (dozzFormula_base_pos hγ hγ2 hμ))).mul (((hder.mul (hUc _ continuousAt_const)).mul (hUc _ continuousAt_const)).mul (hUc _ continuousAt_const))).div ((((hUc _ ((continuousAt_const.sub (continuousAt_const.mul hQc)).div_const _)).mul
    (hUc _ continuousAt_const)).mul (hUc _ continuousAt_const)).mul (hUc _ continuousAt_const)) (roots_dozz_denominator_ne_zero hγ hγ2 hUg hα hs)

end DOZZ.Proofs

