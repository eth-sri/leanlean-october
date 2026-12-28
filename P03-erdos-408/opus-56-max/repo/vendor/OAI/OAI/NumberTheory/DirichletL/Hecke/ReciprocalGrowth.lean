module

public import OAI.NumberTheory.DirichletL.Hecke.LogarithmicActual

@[expose] public noncomputable section

namespace OAI

open scoped Classical

namespace SevenEighths.HeckeReciprocalGrowth

open HeckeFamily HeckeLogarithmic HeckeDeletionBounds

def presentationComplexity (χ) (t)  :=
  (radical χ.modulus).absNorm *complexity χ t

theorem reciprocal_subpower (e ε : ℝ)
    (he : 0<e) (he' : e<1/1000) (hε : 0<ε) :
    ∃ D : ℝ, 0<D ∧ ∀ (χ : Character) (s : ℂ),
      HeckeZeroSupremum.beta+8*e ≤ s.re →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ D* presentationComplexity χ s.im ^ε := by
  obtain ⟨Dp,hDp,hpbound⟩ := show ∃ D : ℝ, 0<D ∧ ∀ (η : Character), FiniteFourier.IsPrimitiveOnIdeals η.residue → ∀ s : ℂ, HeckeZeroSupremum.beta+8*e ≤ s.re → ‖HeckeReciprocal.reciprocal η s‖ ≤ D* complexity η s.im ^ε by
      obtain ⟨D,B,hD,_,hb⟩ := OAI.SevenEighths.HeckeLogarithmicActual.disk_control e ε he he' hε
      have hEuler : 0 ≤ HeckeReciprocalBound.bound 2 := tsum_nonneg (fun _ => norm_nonneg _)
      refine ⟨D+HeckeReciprocalBound.bound 2, by linarith, ?_⟩
      intro η hp s hs
      have hcomp : 1 ≤ complexity η s.im ^ε := Real.one_le_rpow
        ((Real.one_le_exp (by norm_num)).trans (complexity_ge_exp η s.im)) hε.le
      by_cases hs2 : s.re ≤ 2
      · have hz := ((hb η hp HeckeZeroSupremum.beta s.im HeckeZeroSupremum.half_le_beta
                HeckeZeroSupremum.beta_le_one (fun z hz => by
                    apply OAI.SevenEighths.HeckeLogarithmicInput.regular_ne_zero η
                    have hn : ‖z-((2 : ℂ)+s.im*Complex.I)‖ < 2-HeckeZeroSupremum.beta-2*e := by
                      simpa only [Metric.mem_ball, dist_eq_norm] using hz
                    have hr := Complex.abs_re_le_norm (z-(2+s.im*Complex.I))
                    have hrl := neg_abs_le (z-(2+s.im*Complex.I)).re
                    norm_num [Complex.sub_re, Complex.add_re, Complex.mul_re] at hr hrl
                    linarith)).1) s (by
            have h := show (s.re : ℂ) + (s.im : ℂ) * Complex.I ∈ Metric.closedBall (2 + (s.im : ℂ) * Complex.I) (2 - HeckeZeroSupremum.beta - 8 * e) by
                rw [Metric.mem_closedBall, dist_eq_norm, show s.re + s.im * Complex.I - (2 + s.im * Complex.I) = (s.re - 2 : ℝ) by
                    push_cast
                    ring, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
                linarith
            rw [Complex.re_add_im] at h
            exact Metric.closedBall_subset_closedBall (by linarith) h)
        have hr := show ‖HeckeReciprocal.reciprocal η s‖ ≤ ‖(OAI.SevenEighths.HeckeLogarithmicInput.regular η s)⁻¹‖ by
            have hs0 : 0 < s.re := by linarith [HeckeZeroSupremum.half_le_beta]
            have h0 : s ≠ 0 := by intro h; simp [h] at hs0
            by_cases hη : η.residue = 1
            · by_cases h1 : s = 1
              · subst s
                rw [HeckeReciprocal.reciprocal_principal_one η hη, norm_zero]
                exact norm_nonneg _
              have hp : s+1 ≠ 0 := by
                intro h
                have he := congrArg Complex.re h
                simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
                linarith
              have hL := HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt η (by linarith) (Or.inl h1)
              have he : HeckeReciprocal.reciprocal η s =
                  (s-1)/(s+1) *(OAI.SevenEighths.HeckeLogarithmicInput.regular η s)⁻¹ := by
                rw [HeckeReciprocal.reciprocal_eq_inv η h0 h1]
                simp only [OAI.SevenEighths.HeckeLogarithmicInput.regular, ite_eq_left hη, HeckePrincipalStrip.sourceNormalized,
                  HeckeOrigin.poleRemoved_eq η h0 h1]
                field_simp
              rw [he, norm_mul]
              apply mul_le_of_le_one_left (norm_nonneg _)
              rw [norm_div]
              exact (div_le_one (norm_pos_iff.mpr hp)).mpr (OAI.SevenEighths.HeckeLogarithmicInput.principal_regular_factor_bound hs0.le)
            · simp only [HeckeReciprocal.reciprocal, OAI.SevenEighths.HeckeLogarithmicInput.regular, ite_eq_right hη, le_refl]
        nlinarith [norm_nonneg (OAI.SevenEighths.HeckeLogarithmicInput.regular η s)]
      · nlinarith [HeckeReciprocalBound.reciprocal_norm_le η (by norm_num) (le_of_not_ge hs2)]
  obtain ⟨Cd,hCd,hreduce⟩ := HeckeDeletionReciprocal.exists_primitive_reciprocal_reduction
    (HeckeZeroSupremum.beta+8*e) ε (by linarith [HeckeZeroSupremum.half_le_beta]) hε
  refine ⟨Cd*Dp, mul_pos hCd hDp, ?_⟩
  intro χ s hs
  obtain ⟨ψ,hp,hn,_,hr⟩ := hreduce χ
  have hc : complexity ψ s.im ≤ complexity χ s.im := by
    unfold complexity
    gcongr
  have hc0 := (Real.exp_pos 1).le.trans (complexity_ge_exp ψ s.im)
  have hr0 : 0 ≤ ((radical χ.modulus).absNorm : ℝ) := by positivity
  apply (hr s hs).trans
  calc
    _ ≤ Cd*((radical χ.modulus).absNorm : ℝ)^ε * (Dp* complexity ψ s.im ^ε) :=
      mul_le_mul_of_nonneg_left (hpbound ψ hp s hs) (by positivity)
    _ = Cd*Dp *(((radical χ.modulus).absNorm : ℝ)*complexity ψ s.im)^ε := by
      rw [Real.mul_rpow hr0 hc0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hr0 hc0) (mul_le_mul_of_nonneg_left hc hr0) hε.le)
      (mul_pos hCd hDp).le

theorem polynomial_reciprocal_bound (χ) (a)
    (hβ : HeckeZeroSupremum.beta < a) :
    ∃ C, 0 ≤ C ∧ ∀ s, a ≤ s.re →
      ‖HeckeReciprocal.reciprocal χ s‖ ≤ C*(1+|s.im|^2) := by
  let e : ℝ := min (1/2000) ((a-HeckeZeroSupremum.beta)/16)
  have he' : e<1/1000 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hmargin : HeckeZeroSupremum.beta+8*e ≤ a := by
    grind
  obtain ⟨C,hC,hbound⟩ := reciprocal_subpower e 1 (by positivity) he' (by norm_num)
  let K : ℝ := C* (radical χ.modulus).absNorm *(2*χ.modulus.absNorm)
  refine ⟨18*K, by positivity, ?_⟩
  intro s hs
  have h := hbound χ s (hmargin.trans hs)
  rw [Real.rpow_one] at h
  calc
    _ ≤ K*(3+|s.im|)^2 := by
      convert h using 1 ; unfold K presentationComplexity complexity ; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (show (3+|s.im|)^2 ≤ 18*(1+|s.im|^2) by nlinarith) (by positivity)
    _ = _ := by ring
