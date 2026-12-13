module

public import RequestProject.ReconFourierBasic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier solution for a source annihilating plane waves

The compact source `T(φ) = ∫ G Δφ + ∑ᵢ G'ᵢ ∂ᵢφ` is assumed to vanish on the
plane waves of energy `E`. We solve `(Δ + E)(G+w) = T` with `w ∈ H¹(ℝ²)`.
-/

@[expose] public section

open MeasureTheory Set Filter FourierTransform Metric
open scoped ComplexConjugate Real FourierTransform

noncomputable section
namespace PolyaNeumann

private def D (E : ℝ) (ξ : ℂ) : ℂ := ((E - 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)

/-- Near the circle, division loses at most the Lipschitz constant. At
infinity, the quadratic divisor absorbs two orders of growth. -/
private lemma division {E : ℝ} (hE : 0 < E) {S : ℂ → ℂ} (hd : ContDiff ℝ 1 S)
    (hz : ∀ ξ, 4 * π ^ 2 * ‖ξ‖ ^ 2 = E → S ξ = 0)
    {T : ℂ → ℝ} (ht : MemLp T 2 volume) (hp : ∀ ξ, 0 ≤ T ξ)
    (hb : ∀ ξ, ‖S ξ‖ ≤ (1 + ‖ξ‖) * T ξ) :
    MemLp (fun ξ => (1 + ‖ξ‖) * ‖S ξ / D E ξ‖) 2 volume := by
  let k := Real.sqrt E / (2 * π)
  let R := 1 + 2*k
  have hk : 0 < k := by unfold k; positivity
  have he : 4 * π ^ 2 * k ^ 2 = E := by
    unfold k; field_simp; rw [Real.sq_sqrt hE.le]; ring
  obtain ⟨K,hK⟩ := hd.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0:ℂ) R)
  let C := (1+R)*K / k
  have hm := memLp_indicator_const (μ := volume) 2 (measurableSet_closedBall (x := (0:ℂ)) (ε := R)) C
    (.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  have hd' : Continuous (D E) := by unfold D; fun_prop
  refine (hm.add ht).of_le ((measurable_const.add measurable_norm).mul
    (hd.continuous.measurable.div hd'.measurable).norm).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  have hn : ‖D E ξ‖ = 4 * π^2 * (‖ξ‖ + k) * |‖ξ‖ - k| := by
    rw [D,Complex.norm_real,Real.norm_eq_abs,← he,← abs_neg,
      show -(4 * π^2 * k^2 - 4 * π^2 * ‖ξ‖^2) = 4 * π^2 * (‖ξ‖+k) * (‖ξ‖-k) by ring,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4 * π^2 * (‖ξ‖+k))]
  rw [Real.norm_of_nonneg (by positivity),norm_div,← mul_div_assoc,Pi.add_apply]
  refine le_trans ?_ (Real.le_norm_self _)
  have ht0 := hp ξ
  have hπ : 1 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  by_cases h : ξ ∈ closedBall (0:ℂ) R
  · rw [indicator_of_mem h]
    let η := (k:ℂ) * Complex.exp (ξ.arg * Complex.I)
    have hnη : ‖η‖ = k := by simp [η,Complex.norm_exp_ofReal_mul_I,abs_of_pos hk]
    have heη : ‖ξ - η‖ = |‖ξ‖ - k| := by
      unfold η
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I ξ]
      rw [← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs]
    have hbnd := hK.dist_le_mul ξ h η (by simp [mem_closedBall,hnη,R]; linarith)
    rw [hz η (hnη ▸ he), dist_zero_right, dist_eq_norm,heη] at hbnd
    have hr : ‖ξ‖ ≤ R := by simpa [mem_closedBall] using h
    refine le_add_of_le_of_nonneg (div_le_of_le_mul₀ (norm_nonneg _) (by unfold C; positivity) ?_) ht0
    calc
      _ ≤ (1 + R) * (K * |‖ξ‖ - k|) := by gcongr
      _ = C * (k * |‖ξ‖ - k|) := by unfold C; field_simp
      _ ≤ _ := by
        rw [hn]; have : 0 ≤ C := by unfold C; positivity
        gcongr
        exact (le_add_of_nonneg_left (norm_nonneg ξ)).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · rw [indicator_of_notMem h,zero_add]
    simp only [mem_closedBall,dist_zero_right,not_le,R] at h
    apply div_le_of_le_mul₀ (norm_nonneg _) ht0
    rw [hn,abs_of_pos (by linarith : 0 < ‖ξ‖ - k)]
    calc
      _ ≤ (1 + ‖ξ‖) * ((1 + ‖ξ‖) * T ξ) := by gcongr; exact hb ξ
      _ = T ξ * (4 * 1 * ((1 + ‖ξ‖)/2) * ((1 + ‖ξ‖)/2)) := by ring
      _ ≤ _ := by gcongr <;> linarith

private lemma diff_symbol (v) : ContDiff ℝ 1 (symbol v) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)))

private lemma norm_symbol (i) (ξ : ℂ) : ‖symbol (coordDir i) ξ‖ ≤ 2 * π * ‖ξ‖ := by
  simp only [symbol,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_ofNat]
  gcongr
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,Complex.norm_conj,norm_coordDir,one_mul])

private lemma fourier_integrable {φ : ℂ → ℂ} (hφ : TestFunction univ φ) : MemLp (𝓕⁻ φ) 2 volume := by
  change MemLp (𝓕⁻ (⇑hφ.schwartz)) 2 volume
  rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ hφ.schwartz).memLp 2 volume

/-- Existence of the `L²` solution of `(Δ + E) u = T` when `T̂` vanishes on the energy circle. -/
theorem exists_helmholtz_solution {E : ℝ} (hE : 0 < E) {G : ℂ → ℂ} {G' : Fin 2 → ℂ → ℂ}
    (hG : MemLp G 2 volume) (hGc : HasCompactSupport G) (hG' : ∀ i, MemLp (G' i) 2 volume)
    (hG'c : ∀ i, HasCompactSupport (G' i))
    (hvan : ∀ ξ : ℂ, 4 * π ^ 2 * ‖ξ‖ ^ 2 = E →
      ∫ z, (G z * lap (ePlane ξ) z + ∑ i : Fin 2, G' i z * dirD (ePlane ξ) (coordDir i) z) = 0) :
    ∃ (w : ℂ → ℂ) (gw : Fin 2 → ℂ → ℂ), MemLp w 2 volume ∧ (∀ i, MemLp (gw i) 2 volume) ∧
      IsWeakGradOn univ w gw ∧
      ∀ φ : ℂ → ℂ, TestFunction univ φ →
        ∫ z, (G z + w z) * (lap φ z + E * φ z) =
          ∫ z, (G z * lap φ z + ∑ i : Fin 2, G' i z * dirD φ (coordDir i) z) := by
  obtain ⟨hi,hd,hf⟩ := fourier_data hG hGc
  have h' i := fourier_data (hG' i) (hG'c i)
  let s i := symbol (coordDir i)
  let F i := 𝓕 (G' i)
  let S := fun ξ => -(E:ℂ) * 𝓕 G ξ + ∑ i, s i ξ * F i ξ
  have hS : ContDiff ℝ 1 S := by
    simp only [S,Fin.sum_univ_two]
    exact (contDiff_const.mul hd).add (((diff_symbol _).mul (h' 0).2.1).add
      ((diff_symbol _).mul (h' 1).2.1))
  have hz (ξ) (hξ : 4 * π^2 * ‖ξ‖^2 = E) : S ξ = 0 := by
    have h (f : ℂ → ℂ) (hf : Integrable f) : Integrable fun z => ePlane ξ z * f z := by
      refine hf.bdd_mul (c := 1) (contDiff_ePlane ξ).continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      simp [ePlane,Complex.norm_exp]
    refine Eq.trans ?_ (hvan ξ hξ)
    simp only [S,F,fourier_eq_ePlane, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (h _ (h' i).1).const_mul _),
      ← integral_add ((h G hi).const_mul _) (integrable_finsetSum _ (fun i _ => (h _ (h' i).1).const_mul _))]
    congr 1; funext z
    simp only [lap_ePlane,dirD_ePlane,s,Fin.sum_univ_two,← hξ]; push_cast; ring
  let W ξ := S ξ / D E ξ
  have hw ξ : W ξ * D E ξ = S ξ := by
    apply div_mul_cancel_of_imp
    simp only [D,Complex.ofReal_eq_zero,sub_eq_zero]
    exact fun h => hz ξ h.symm
  let T ξ := E * ‖𝓕 G ξ‖ + 2*π*(‖F 0 ξ‖ + ‖F 1 ξ‖)
  have ht : MemLp T 2 volume := (hf.norm.const_mul E).add
    (((h' 0).2.2.norm.add (h' 1).2.2.norm).const_mul (2*π))
  have hb ξ : ‖S ξ‖ ≤ (1+‖ξ‖) * T ξ := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
    simp only [Fin.sum_univ_two,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hE]
    calc
      _ ≤ E*‖𝓕 G ξ‖ + (2*π*‖ξ‖*‖F 0 ξ‖ + 2*π*‖ξ‖*‖F 1 ξ‖) := by gcongr <;> apply norm_symbol
      _ ≤ _ := by
        unfold T
        linarith only [show 0 ≤ E*‖𝓕 G ξ‖*‖ξ‖ + 2*π*(‖F 0 ξ‖+‖F 1 ξ‖) by positivity]
  have hB := division hE hS hz ht (fun ξ => by unfold T; positivity) hb
  have hm : Measurable W := hS.continuous.measurable.div (by unfold D; fun_prop)
  have hW : MemLp W 2 volume := hB.of_le hm.aestronglyMeasurable (Eventually.of_forall fun ξ =>
    (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg ξ))).trans
      (Real.le_norm_self _))
  let g i ξ := -(s i ξ) * W ξ
  have hg (i) : MemLp (g i) 2 volume := by
    refine (hB.const_mul (2*π)).of_le (((diff_symbol _).continuous.measurable.neg.mul hm).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => le_trans ?_ (Real.le_norm_self _))
    rw [norm_mul,norm_neg,← mul_assoc]
    gcongr
    exact (norm_symbol _ _).trans (by gcongr; linarith)
  let w : Lp ℂ 2 (volume : Measure ℂ) := 𝓕⁻ (hW.toLp W)
  refine ⟨w,fun i => (𝓕⁻ ((hg i).toLp (g i)) : Lp ℂ 2 (volume : Measure ℂ)),
    Lp.memLp _,fun i => Lp.memLp _,?_,?_⟩
  · intro φ hφ i
    refine (pair_inv hW (hφ.dirD _)).trans ?_
    rw [pair_inv (hg i) hφ,← integral_neg]
    simp_rw [fourierInv_dirD hφ]; congr 1; funext x; unfold g s; ring
  intro φ hφ
  have hH := hφ.helm E
  have hl := hφ.lap
  have ht i := hφ.dirD (coordDir i)
  have hd i := integrable_mul_test (hG' i) (ht i)
  have hd' i := (h' i).2.2.integrable_mul (fourier_integrable (ht i))
  simp_rw [add_mul]
  rw [integral_add (integrable_mul_test hG hH) (integrable_mul_test (Lp.memLp w) hH),
    integral_add (integrable_mul_test hG hl) (integrable_finsetSum _ (fun i _ => hd i)),
    integral_finsetSum _ (fun i _ => hd i), ← integral_fourier_mul_fourierInv hi hH,
    ← integral_fourier_mul_fourierInv hi hl]
  simp_rw [← integral_fourier_mul_fourierInv (h' _).1 (ht _)]
  unfold w
  erw [pair_inv hW hH, ← integral_finsetSum _ (fun i _ => hd' i),
    ← integral_add (hf.integrable_mul (fourier_integrable hl)) (integrable_finsetSum _ (fun i _ => hd' i)),
    ← integral_add (hf.integrable_mul (fourier_integrable hH)) (hW.integrable_mul (fourier_integrable hH))]
  congr 1; funext ξ
  simp only [Pi.mul_apply,fourierInv_add hl hφ, fourierInv_lap hφ,fourierInv_dirD hφ,Fin.sum_univ_two]
  have H := hw ξ
  simp only [D,S,F,s,Fin.sum_univ_two] at H
  push_cast at H ⊢
  linear_combination 𝓕⁻ φ ξ * H

end PolyaNeumann
