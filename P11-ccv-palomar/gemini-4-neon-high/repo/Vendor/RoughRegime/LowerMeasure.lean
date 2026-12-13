module

public import RoughRegime.Applications

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace RoughRegime.Lower

theorem square_root_difference_bound {f g c : ℝ} (hc : 0 < c)
    (hf : c ≤ f) (hg : c ≤ g) :
    (Real.sqrt f - Real.sqrt g) ^ 2 ≤ (f - g) ^ 2 / (4 * c) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 := Real.sq_sqrt hc.le
  have h2 := Real.sq_sqrt (hc.le.trans hf)
  have h3 := Real.sq_sqrt (hc.le.trans hg)
  have h4 := Real.sqrt_le_sqrt hf
  have h5 := Real.sqrt_le_sqrt hg
  have h6 : c ≤ Real.sqrt f * Real.sqrt g := by nlinarith [Real.sqrt_nonneg c, Real.sqrt_nonneg f]
  have hid : (f - g) ^ 2 = (Real.sqrt f - Real.sqrt g) ^ 2 * (Real.sqrt f + Real.sqrt g) ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg (Real.sqrt f - Real.sqrt g)]

theorem sqrt_finite_product {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : Real.sqrt (∏ i, f i) = ∏ i, Real.sqrt (f i) :=
  Real.sqrt_prod _ fun i _ => hf i

end RoughRegime.Lower

namespace RoughRegime.GeneralTesting

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure DensityLaw (μ : Measure Ω) where
  density : Ω → ℝ
  measurable : Measurable density
  integrable : Integrable density μ
  nonneg : 0 ≤ᵐ[μ] density
  integral_one : (∫ x, density x ∂μ) = 1

namespace DensityLaw

def measure (L : DensityLaw μ) : Measure Ω :=
  μ.withDensity fun x => ENNReal.ofReal (L.density x)

instance isProbabilityMeasure (L : DensityLaw μ) : IsProbabilityMeasure L.measure :=
  ⟨by rw [measure, withDensity_apply _ .univ, restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal L.integrable L.nonneg, L.integral_one, ENNReal.ofReal_one]⟩

theorem measureReal_eq_setIntegral (L : DensityLaw μ) (A : Set Ω) (hA : MeasurableSet A) :
    L.measure.real A = ∫ x in A, L.density x ∂μ := by
  rw [measureReal_def, measure, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae L.nonneg)
    L.integrable.integrableOn.aestronglyMeasurable).symm

theorem measureReal_eq_integral_indicator (L : DensityLaw μ) (A : Set Ω) (hA : MeasurableSet A) :
    L.measure.real A = ∫ x, A.indicator L.density x ∂μ := by
  rw [integral_indicator hA, measureReal_eq_setIntegral L A hA]

end DensityLaw

def hellingerSquared (L R : DensityLaw μ) : ℝ :=
  ∫ x, (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2 ∂μ

theorem hellinger_integrable (L R : DensityLaw μ) :
    Integrable (fun x => (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2) μ := by
  refine (L.integrable.fun_add R.integrable).mono'
    ((L.measurable.sqrt.sub R.measurable.sqrt).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [L.nonneg, R.nonneg] with x hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg (L.density x)) (Real.sqrt_nonneg (R.density x))]

theorem test_loss_lower (L R : DensityLaw μ) (A : Set Ω) (hA : MeasurableSet A) :
    3 / 4 - hellingerSquared L R ≤ L.measure.real Aᶜ + R.measure.real A := by
  have hH := hellinger_integrable L R
  have hL := L.integrable.indicator hA.compl
  have hR := R.integrable.indicator hA
  have hI : Integrable (fun x => (3 / 8 : ℝ) * (L.density x + R.density x)) μ :=
    (L.integrable.fun_add R.integrable).const_mul _
  have hi := integral_mono_ae (hI.sub hH) (hL.fun_add hR) (by
    filter_upwards [L.nonneg, R.nonneg] with x hx hy
    have hsq1 := Real.sq_sqrt hx
    have hsq2 := Real.sq_sqrt hy
    by_cases h : x ∈ A <;> simp [indicator, h] <;>
      nlinarith [sq_nonneg (8 * Real.sqrt (L.density x) - 5 * Real.sqrt (R.density x)),
        sq_nonneg (5 * Real.sqrt (L.density x) - 8 * Real.sqrt (R.density x))])
  change (∫ x, (3 / 8 : ℝ) * (L.density x + R.density x) -
    (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2 ∂μ) ≤ _ at hi
  rw [integral_sub hI hH, integral_const_mul, integral_add L.integrable R.integrable,
    L.integral_one, R.integral_one, integral_add hL hR,
    ← L.measureReal_eq_integral_indicator Aᶜ hA.compl,
    ← R.measureReal_eq_integral_indicator A hA] at hi
  unfold hellingerSquared; linarith

theorem two_point_absolute_large_error (L R : DensityLaw μ) (g : Ω → ℝ) (hg : Measurable g)
    (a b : ℝ) (hH : hellingerSquared L R ≤ 1 / 4) :
    (1 / 4 : ℝ) ≤ L.measure.real {x | |b - a| / 2 ≤ |g x - a|} ∨
      (1 / 4 : ℝ) ≤ R.measure.real {x | |b - a| / 2 ≤ |g x - b|} := by
  let A : Set Ω := {x | |g x - a| < |b - a| / 2}
  have htest := test_loss_lower L R A (measurableSet_lt (hg.sub measurable_const).abs measurable_const)
  have he : Aᶜ = {x | |b - a| / 2 ≤ |g x - a|} := by ext x; simp [A]
  have hm := measureReal_mono (μ := R.measure) (show A ⊆ {x | |b - a| / 2 ≤ |g x - b|} from fun x hx => by
    have htri : |b - a| ≤ |g x - a| + |g x - b| := by
      simpa [abs_sub_comm, add_comm] using abs_sub_le b (g x) a
    change |b - a| / 2 ≤ |g x - b|; linarith [show |g x - a| < |b - a| / 2 from hx])
  rw [he] at htest; by_contra h; push Not at h; linarith

theorem tailReal_to_eLpNorm (ν : Measure Ω) (g : Ω → ℝ) (hg : Measurable g) (target δ : ℝ)
    (hδ : 0 ≤ δ) (htail : (1 / 4 : ℝ) ≤ ν.real {x | δ / 2 ≤ |g x - target|}) :
    ENNReal.ofReal (δ / 4) ≤ eLpNorm (fun x => g x - target) 2 ν := by
  have hm : ENNReal.ofReal ((δ / 4) ^ 2) ≤ ∫⁻ x, ENNReal.ofReal ((g x - target) ^ 2) ∂ν := by
    calc ENNReal.ofReal ((δ / 4) ^ 2)
      _ = ENNReal.ofReal ((δ / 2) ^ 2) * ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
      _ ≤ ENNReal.ofReal ((δ / 2) ^ 2) * ν {x | δ / 2 ≤ |g x - target|} := by
          gcongr; exact ENNReal.ofReal_le_of_le_toReal htail
      _ ≤ _ := Applications.square_tail_lower ν _ (hg.sub measurable_const) (δ / 2) (by positivity)
  rw [Applications.eLpNorm_two_eq_squaredIntegral ν (fun x => g x - target) (hg.sub measurable_const),
    one_div, ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2), ENNReal.rpow_two,
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ δ / 4) 2]
  exact hm

theorem two_point_rmse_lower (L R : DensityLaw μ) (g : Ω → ℝ) (hg : Measurable g) (a b : ℝ)
    (hH : hellingerSquared L R ≤ 1 / 4) :
    ENNReal.ofReal (|b - a| / 4) ≤ eLpNorm (fun x => g x - a) 2 L.measure ∨
      ENNReal.ofReal (|b - a| / 4) ≤ eLpNorm (fun x => g x - b) 2 R.measure :=
  (two_point_absolute_large_error L R g hg a b hH).imp
    (tailReal_to_eLpNorm L.measure g hg a |b - a| (abs_nonneg _))
    (tailReal_to_eLpNorm R.measure g hg b |b - a| (abs_nonneg _))

end RoughRegime.GeneralTesting

namespace RoughRegime.LowerMeasure

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def densityAffinity (L R : GeneralTesting.DensityLaw μ) : ℝ :=
  ∫ x, Real.sqrt (L.density x) * Real.sqrt (R.density x) ∂μ

theorem densityAffinity_integrable (L R : GeneralTesting.DensityLaw μ) :
    Integrable (fun x => Real.sqrt (L.density x) * Real.sqrt (R.density x)) μ := by
  refine ((L.integrable.fun_add R.integrable).div_const 2).mono'
    (L.integrable.aemeasurable.sqrt.mul R.integrable.aemeasurable.sqrt).aestronglyMeasurable ?_
  filter_upwards [L.nonneg, R.nonneg] with x hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    sq_nonneg (Real.sqrt (L.density x) - Real.sqrt (R.density x))]

theorem hellinger_integral_eq (L R : GeneralTesting.DensityLaw μ) :
    GeneralTesting.hellingerSquared L R = 2 - 2 * densityAffinity L R := by
  have hi := densityAffinity_integrable L R
  have he : (fun x => (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2) =ᵐ[μ]
      fun x => L.density x + R.density x - 2 * (Real.sqrt (L.density x) * Real.sqrt (R.density x)) := by
    filter_upwards [L.nonneg, R.nonneg] with x hx hy
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  unfold GeneralTesting.hellingerSquared densityAffinity
  rw [integral_congr_ae he, integral_sub (L.integrable.fun_add R.integrable) (hi.const_mul 2),
    integral_add L.integrable R.integrable, integral_const_mul, L.integral_one, R.integral_one]
  ring

def iidDensityLaw [SigmaFinite μ] (L : GeneralTesting.DensityLaw μ) (n : ℕ) :
    GeneralTesting.DensityLaw (Measure.pi fun _ : Fin n => μ) where
  density xs := ∏ i, L.density (xs i)
  measurable := Finset.measurable_prod _ fun i _ => L.measurable.comp (measurable_pi_apply i)
  integrable := Integrable.fintype_prod fun _ => L.integrable
  nonneg := by filter_upwards [ae_le_pi fun _ : Fin n => L.nonneg] with xs hx; exact Finset.prod_nonneg fun i _ => hx i
  integral_one := by rw [integral_fin_nat_prod_eq_prod]; simp [L.integral_one]

theorem iidDensityLaw_measure [SigmaFinite μ] (L : GeneralTesting.DensityLaw μ) (n : ℕ) :
    (iidDensityLaw L n).measure = Measure.pi fun _ : Fin n => L.measure := by
  refine (Measure.pi_eq (μ := fun _ : Fin n => L.measure) fun s hs => ?_).symm
  have hrhs : (∏ i : Fin n, L.measure (s i)) ≠ ∞ := by
    rw [← Measure.pi_pi fun _ : Fin n => L.measure]; exact measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hrhs).mp
  rw [ENNReal.toReal_prod]
  change (iidDensityLaw L n).measure.real (Set.univ.pi s) = ∏ i, L.measure.real (s i)
  rw [(iidDensityLaw L n).measureReal_eq_setIntegral _ (MeasurableSet.univ_pi hs)]
  simp_rw [L.measureReal_eq_setIntegral _ (hs _)]
  rw [Measure.restrict_pi_pi]
  exact integral_fin_nat_prod_eq_prod fun _ : Fin n => L.density

theorem densityAffinity_iid [SigmaFinite μ] (L R : GeneralTesting.DensityLaw μ) (n : ℕ) :
    densityAffinity (iidDensityLaw L n) (iidDensityLaw R n) = densityAffinity L R ^ n := by
  have he : (fun xs : Fin n → Ω =>
      Real.sqrt ((iidDensityLaw L n).density xs) * Real.sqrt ((iidDensityLaw R n).density xs)) =ᵐ[
        Measure.pi fun _ : Fin n => μ]
      fun xs => ∏ i, Real.sqrt (L.density (xs i)) * Real.sqrt (R.density (xs i)) := by
    filter_upwards [ae_le_pi fun _ : Fin n => L.nonneg, ae_le_pi fun _ : Fin n => R.nonneg] with xs hp hq
    change Real.sqrt (∏ i, L.density (xs i)) * Real.sqrt (∏ i, R.density (xs i)) = _
    rw [Real.sqrt_prod _ fun i _ => hp i, Real.sqrt_prod _ fun i _ => hq i, Finset.prod_mul_distrib]
  unfold densityAffinity
  rw [integral_congr_ae he, integral_fin_nat_prod_eq_prod fun _ : Fin n =>
    fun x : Ω => Real.sqrt (L.density x) * Real.sqrt (R.density x)]
  simp

theorem hellinger_iid_le [SigmaFinite μ] (L R : GeneralTesting.DensityLaw μ) (n : ℕ) :
    GeneralTesting.hellingerSquared (iidDensityLaw L n) (iidDensityLaw R n) ≤
      n * GeneralTesting.hellingerSquared L R := by
  rw [hellinger_integral_eq, densityAffinity_iid, hellinger_integral_eq]
  have h0 : 0 ≤ densityAffinity L R :=
    integral_nonneg fun x => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h := one_add_mul_sub_le_pow (by linarith : -1 ≤ densityAffinity L R) n
  nlinarith

theorem affine_hellinger_bound [IsProbabilityMeasure μ]
    (L R : GeneralTesting.DensityLaw μ) (f₀ f₁ : Ω → ℝ)
    (t s cf Cf : ℝ) (hcf : 0 < cf) (hCf : 0 ≤ Cf)
    (hL : L.density =ᵐ[μ] fun x => f₀ x + t * f₁ x)
    (hR : R.density =ᵐ[μ] fun x => f₀ x + s * f₁ x)
    (ht : ∀ᵐ x ∂μ, cf ≤ f₀ x + t * f₁ x)
    (hs : ∀ᵐ x ∂μ, cf ≤ f₀ x + s * f₁ x)
    (hf₁ : ∀ᵐ x ∂μ, |f₁ x| ≤ Cf) :
    GeneralTesting.hellingerSquared L R ≤ Cf ^ 2 * (t - s) ^ 2 / (4 * cf) := by
  have hi := integral_mono_ae (GeneralTesting.hellinger_integrable L R)
    (integrable_const (Cf ^ 2 * (t - s) ^ 2 / (4 * cf))) (by
      filter_upwards [hL, hR, ht, hs, hf₁] with x hxL hxR hxt hxs hxf
      rw [hxL, hxR]
      refine (Lower.square_root_difference_bound hcf hxt hxs).trans ?_
      rw [show (f₀ x + t * f₁ x - (f₀ x + s * f₁ x)) ^ 2 = f₁ x ^ 2 * (t - s) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_abs (f₁ x), abs_nonneg (f₁ x)]) (sq_nonneg _)) (by positivity))
  simpa [GeneralTesting.hellingerSquared] using hi

def densityLawWithSeed {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite μ] [IsProbabilityMeasure ν] (L : GeneralTesting.DensityLaw μ) :
    GeneralTesting.DensityLaw (μ.prod ν) where
  density x := L.density x.1
  measurable := L.measurable.comp measurable_fst
  integrable := by simpa using L.integrable.mul_prod (integrable_const (1 : ℝ) (μ := ν))
  nonneg := quasiMeasurePreserving_fst.tendsto_ae.eventually L.nonneg
  integral_one := by rw [integral_fun_fst]; simp [L.integral_one]

theorem densityLawWithSeed_measure {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite μ] [IsProbabilityMeasure ν] (L : GeneralTesting.DensityLaw μ) :
    (densityLawWithSeed ν L).measure = L.measure.prod ν :=
  (prod_withDensity_left (ENNReal.measurable_ofReal.comp L.measurable)).symm

theorem hellinger_with_seed {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [SigmaFinite μ] [IsProbabilityMeasure ν] (L R : GeneralTesting.DensityLaw μ) :
    GeneralTesting.hellingerSquared (densityLawWithSeed ν L) (densityLawWithSeed ν R) =
      GeneralTesting.hellingerSquared L R := by
  change (∫ x : Ω × S, (Real.sqrt (L.density x.1) - Real.sqrt (R.density x.1)) ^ 2 ∂μ.prod ν) = _
  rw [integral_fun_fst (fun x => (Real.sqrt (L.density x) - Real.sqrt (R.density x)) ^ 2)]
  simp [GeneralTesting.hellingerSquared]

end RoughRegime.LowerMeasure
