module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFourierSeparation

public section

namespace OAI.SevenEighths.HeckeDetectorFourier

open MeasureTheory

open scoped FourierTransform

noncomputable section

lemma frequency_interval_compl (R) :
    (Set.Icc (-R) R)ᶜ = {t : ℝ | R < ‖t‖} := by
  ext t
  simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, Real.norm_eq_abs,
    ← abs_le, not_le]

private theorem integral_sub_interval_norm_le (f w : ℝ → ℂ) (E R)
    (hf : Integrable f) (hw : Integrable w)
    (hbound : ∀ u, ‖f u‖ ≤ E * ‖w u‖) :
    ‖(∫ u : ℝ, f u) - (∫ u : ℝ in Set.Icc (-R) R, f u)‖ ≤
      E * ∫ u : ℝ in {u | R < ‖u‖}, ‖w u‖ := by
  rw [show (∫ u : ℝ, f u) - ∫ u : ℝ in Set.Icc (-R) R, f u = ∫ u : ℝ in {u | R < ‖u‖}, f u by
      rw [← integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc hf, frequency_interval_compl]
      abel]
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ _ :=
      setIntegral_mono_on hf.norm.integrableOn (hw.norm.const_mul E).integrableOn (measurableSet_lt measurable_const continuous_norm.measurable)
        (fun u _ => hbound u)
    _ = _ := integral_const_mul _ _

variable {α β : Type*} (S : Finset α) (T : Finset β) (a : α → ℂ) (b : β → ℂ) (x : α → ℝ) (y : β → ℝ)

private theorem separated_pair_tail_of_bound
    (w) (R M) (N)
    (hi : Integrable (fun u => w u * phasePolynomial S a x u * phasePolynomial T b y u))
    (hw : Integrable w) (hbound : ∫ u : ℝ in {u | R < ‖u‖}, ‖w u‖ ≤ M / R^N) :
    ‖(∫ u : ℝ, w u * phasePolynomial S a x u * phasePolynomial T b y u) -
      (∫ u : ℝ in Set.Icc (-R) R,
        w u * phasePolynomial S a x u * phasePolynomial T b y u)‖ ≤
      (∑ i ∈ S, ‖a i‖) * (∑ j ∈ T, ‖b j‖) / R^N * M := by
  let E := (∑ i ∈ S, ‖a i‖) * ∑ j ∈ T, ‖b j‖
  have htail := integral_sub_interval_norm_le
    _
    w E R hi hw (fun u => by
        rw [mul_assoc, norm_mul, norm_mul, mul_comm ‖(w u)‖]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg (w u))
        exact mul_le_mul (phasePolynomial_norm S a x u) (phasePolynomial_norm T b y u)
          (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  calc
    _ ≤ _ := htail
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

theorem exists_bounded_frequency
    (g : SchwartzMap ℝ ℂ) (R) (hR : 0 < R) (N) :
    ∃ t : ℝ, ‖t‖ ≤ R ∧
      ‖∑ i ∈ S, ∑ j ∈ T, a i*b j*g (x i+y j)‖ ≤
      (∑ i ∈ S, ‖a i‖)*(∑ j ∈ T, ‖b j‖) /R^N *
        (∫ u : ℝ, (1+‖u‖)^N*‖(𝓕 g) u‖) +
      (∫ u : ℝ, ‖(𝓕 g) u‖)*
        ‖phasePolynomial S a x t*phasePolynomial T b y t‖ := by
  obtain ⟨t,ht,hb⟩ := show ∃ t : ℝ, ‖t‖ ≤ R ∧ ‖∫ u : ℝ in Set.Icc (-R) R, (𝓕 g) u*phasePolynomial S a x u*phasePolynomial T b y u‖ ≤ (∫ u : ℝ, ‖(𝓕 g) u‖)* ‖phasePolynomial S a x t*phasePolynomial T b y t‖ by
      have hf : Continuous (fun u => phasePolynomial S a x u * phasePolynomial T b y u) :=
        (phasePolynomial_continuous S a x).mul (phasePolynomial_continuous T b y)
      have hi : Integrable (fun u => (𝓕 g) u *
          (phasePolynomial S a x u * phasePolynomial T b y u)) := by
        simpa only [mul_assoc] using separated_pair_integrable S T a b x y g
      obtain ⟨t, ht, hb⟩ := show ∃ t : ℝ, ‖t‖ ≤ R ∧ ‖∫ u : ℝ in Set.Icc (-R) R, (fun u => (𝓕 g) u) u * (fun u => phasePolynomial S a x u * phasePolynomial T b y u) u‖ ≤ (∫ u : ℝ, ‖(fun u => (𝓕 g) u) u‖) * ‖(fun u => phasePolynomial S a x u * phasePolynomial T b y u) t‖ by
          obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
            (show (Set.Icc (-R) R).Nonempty from ⟨0, by grind⟩)
            hf.norm.continuousOn
          refine ⟨t, by simpa only [Real.norm_eq_abs, abs_le, Set.mem_Icc] using ht, ?_⟩
          have hb : Integrable (fun u => ‖(fun u => (𝓕 g) u) u‖ * ‖(fun u => phasePolynomial S a x u * phasePolynomial T b y u) t‖) := ((𝓕 g).integrable).norm.mul_const _
          calc
            _ ≤ _ := norm_integral_le_integral_norm _
            _ ≤ _ := by
              apply setIntegral_mono_on hi.norm.integrableOn hb.integrableOn measurableSet_Icc
              intro u hu
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hmax hu) (norm_nonneg _)
            _ ≤ _ :=
              setIntegral_le_integral hb (Filter.Eventually.of_forall (by intro u; positivity))
            _ = _ := integral_mul_const _ _
      exact ⟨t, ht, by simpa only [mul_assoc] using hb⟩
  refine ⟨t,ht,?_⟩
  rw [finite_pair_separation]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (separated_pair_tail_of_bound S T a b x y _
      R _ N
      (separated_pair_integrable S T a b x y g) (𝓕 g).integrable
      (by
          apply (le_div_iff₀ (pow_pos hR N)).mpr
          simpa only [pow_zero, one_mul, Nat.zero_add, mul_comm] using
            schwartz_weighted_tail g 0 N R hR)) hb)
