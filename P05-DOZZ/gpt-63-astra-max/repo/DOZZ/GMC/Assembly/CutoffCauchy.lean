/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.Assembly.KernelLimit

@[expose] public noncomputable section

section

/-! A uniform integrable majorant of the growing-barrier two-root kernels and their uniform `L¹` Cauchy property on compact charts. -/

/-! ### Integrable majorant

One integrable majorant `B₁ ‖x - y‖ ^ (-κ) + B₂` for every growing-barrier two-root kernel at
sufficiently fine cutoffs, uniformly for charges in a compact interval.

Near the diagonal the coarse barrier at the floor-log scale of `max ‖x - y‖ ε δ` gives the
power bound; away from it the Wick pair expectation is bounded by the covariance bound. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The Wick pair expectation of one admissible regularization is the exponential of the
covariance of its two roots. -/
theorem admissible_wick_pair_lintegral
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε δ : ℝ)
    (hε : 0 < ε) (hεcut : ε ≤ ε₀) (hδ : 0 < δ) (hδcut : δ ≤ ε₀) (x y : ℂ) :
    ∫⁻ ω, admissibleLogWickWeight P Y g ε x ω * admissibleLogWickWeight P Y g δ y ω ∂P =
      ENNReal.ofReal (Real.exp (g ^ 2 *
        gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y))) := by
  let q : Fin 2 → ℝ × ℂ := fun i => if i = 0 then (ε, x) else (δ, y)
  let V : Ω → Fin 2 → ℝ := fun ω i => Y ω (q i).1 (q i).2
  have hV : IsCenteredJointlyGaussian P V := by
    apply hY.gaussian 2 q
    intro i
    fin_cases i
    · exact ⟨hε, hεcut⟩
    · exact ⟨hδ, hδcut⟩
  have h := finite_gaussian_wick_pair_tilt P V hV 0 1 g (fun _ => (1 : ℝ≥0∞)) measurable_const
  have hP := hV.1
  simp only [mul_one, lintegral_const, measure_univ] at h
  have hV0 : (V · 0) = (Y · ε x) := by funext ω; simp [V, q]
  have hV1 : (V · 1) = (Y · δ y) := by funext ω; simp [V, q]
  rw [hV0, hV1] at h
  conv at h => rhs; rhs; rhs; rhs; rhs; equals gaussianCovariance P (fun ω => Y ω ε x) (fun ω => Y ω δ y) =>
    unfold gaussianCovariance
    congr 1
    funext ω
    ring
  conv at h => rhs; rhs; rhs; ring
  rw [← h]
  rfl

/-- The growing-barrier kernel is at most the barrier-free Wick pair expectation. -/
theorem growingPairKernel_le_wick_pair
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g a : ℝ) (k₀ : ℕ) (r s : ℝ)
    (hr : Real.exp (-r) ≤ ε₀) (hs : Real.exp (-s) ≤ ε₀) (p : ℂ × ℂ) :
    growingPairKernel P Y g a k₀ r s p ≤
      ENNReal.ofReal (Real.exp (g ^ 2 * gaussianCovariance P
        (fun ω => Y ω (Real.exp (-r)) p.1) (fun ω => Y ω (Real.exp (-s)) p.2))) := by
  rw [← admissible_wick_pair_lintegral P U dens ε₀ Y hY g _ _ (Real.exp_pos _) hr
    (Real.exp_pos _) hs p.1 p.2]
  apply lintegral_mono
  intro ω
  simp only [ite_self]
  calc _ ≤ admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
        admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω * 1 * 1 := by
        gcongr <;> exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = _ := by ring

/-- A coarse scale present in both growing barriers dominates the kernel by the one-scale
barrier expectation at the first root. -/
theorem growingPairKernel_le_one_scale
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g a : ℝ) (k₀ k : ℕ) (r s : ℝ)
    (hk₀ : k₀ ≤ k) (hkr : k ≤ r) (p : ℂ × ℂ) :
    growingPairKernel P Y g a k₀ r s p ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp
          (g * Y ω (Real.exp (-r)) p.1 - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Y ω (Real.exp (-r)) p.1))) *
        ENNReal.ofReal (Real.exp
          (g * Y ω (Real.exp (-s)) p.2 - g ^ 2 / 2 * gaussianVariance P
            (fun ω => Y ω (Real.exp (-s)) p.2))) *
        Set.indicator {ω | Y ω (Real.exp (-k)) p.1 ≤ a * k}
          (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
  apply lintegral_mono
  intro ω
  simp only [ite_self]
  have hbar : Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)
      (fun _ => (1 : ℝ≥0∞)) (ω, p.1) ≤
      Set.indicator {ω | Y ω (Real.exp (-k)) p.1 ≤ a * k}
        (fun _ => 1) ω := by
    by_cases hmem : (ω, p.1) ∈ admissibleGrowingBarrierSet Y a k₀ r
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show ω ∈
        {ω | Y ω (Real.exp (-k)) p.1 ≤ a * k} from (hmem k hk₀ hkr))]
    · rw [Set.indicator_of_notMem hmem]
      exact zero_le
  have hone : Set.indicator (admissibleGrowingBarrierSet Y a k₀ s)
      (fun _ => (1 : ℝ≥0∞)) (ω, p.2) ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  calc _ ≤ admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
        admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
        Set.indicator {ω | Y ω (Real.exp (-(k : ℝ))) p.1 ≤ a * (k : ℝ)}
          (fun _ => (1 : ℝ≥0∞)) ω * 1 := by gcongr
    _ = _ := by rw [mul_one]; rfl

/-- The exponential prefactor of the near-diagonal power bound is uniform on a charge interval. -/
theorem near_power_prefactor_le (g gHi a η C : ℝ) (hg : 0 < g) (hgHi : g ≤ gHi)
    (ha : 0 ≤ a) (hag : 0 < 2 * g - a) (hη : 0 < η) (hη1 : η < 1) (hC : 0 ≤ C) :
    g ^ 2 * C + ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤
      gHi ^ 2 * C + 2 * gHi ^ 2 := by
  have hg2 := pow_le_pow_left₀ hg.le hgHi 2
  have h1 := mul_le_mul_of_nonneg_right hg2 hC
  have hsq : (2 * g - a) ^ 2 ≤ (2 * gHi) ^ 2 := by
    apply pow_le_pow_left₀ hag.le
    linarith
  have hη' : (1 - η) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hnum : (1 - η) ^ 2 * (2 * g - a) ^ 2 ≤ (2 * gHi) ^ 2 := by
    nlinarith
  have hden : 2 ≤ 2 * (1 + η) := by linarith
  have h2 : (1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)) ≤ (2 * gHi) ^ 2 / 2 := by
    gcongr
  have h3 : (2 * gHi) ^ 2 / 2 = 2 * gHi ^ 2 := by ring
  linarith

/-- Uniform integrable majorant of the growing-barrier two-root kernels. -/
theorem growingPairKernel_majorant
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (ha : 0 ≤ a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 ≤ κ)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (k₀ : ℕ) :
    ∃ R₀ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ r s : ℝ, R₀ ≤ r → R₀ ≤ s →
      ∀ g ∈ Icc gLo gHi, ∀ p ∈ K ×ˢ K, 0 < ‖p.1 - p.2‖ →
        growingPairKernel P Y g a k₀ r s p ≤
          ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂) := by
  have hYY := isCompatibleAdmissibleRegularizations_self P U dens ε₀ Y hY
  obtain ⟨C, hC, hnear⟩ := compatible_two_root_wick_pair_good_barrier_power_bound_BarrierCauchyLocalEstimates
    P U dens ε₀ ε₀ Y Y hY hY hYY true true K hK hKU
  obtain ⟨Cc, hCc, hcov⟩ := hY.covarianceBound K hK hKU
  obtain ⟨K₁', hK₁cut, hK₁C, hK₁η, hK₁off⟩ := exists_natural_scale_after_covariance_errors
    C gHi η (2 * gLo - a) ε₀ hC (lt_of_lt_of_le hgLo hgLoHi) hη (by linarith)
    hY.cutoffPositive
  let K₁ : ℕ := max K₁' k₀
  have hK₁ge' : (K₁' : ℝ) ≤ K₁ := by exact_mod_cast le_max_left K₁' k₀
  -- every scale `k ≥ K₁` satisfies all threshold conditions
  have hthr (k : ℕ) (hk : K₁ ≤ k) :
      Real.exp (-k) ≤ ε₀ ∧ k₀ ≤ k ∧ C < k ∧ C ≤ η * k ∧
        ∀ g ∈ Icc gLo gHi, 2 * g * C + 1 ≤ η * (2 * g - a) * k := by
    have hkK : (K₁' : ℝ) ≤ k := hK₁ge'.trans (by exact_mod_cast hk)
    refine ⟨le_trans (Real.exp_le_exp.mpr (by linarith)) hK₁cut,
      le_trans (le_max_right _ _) hk, lt_of_lt_of_le hK₁C hkK, ?_, ?_⟩
    · exact hK₁η.trans (mul_le_mul_of_nonneg_left hkK hη.le)
    · intro g hg
      have hb : 0 < 2 * gLo - a := by linarith
      trans 2 * gHi * C + 1
      · linarith only [mul_le_mul_of_nonneg_right hg.2 hC]
      refine le_trans hK₁off ?_
      refine le_trans (mul_le_mul_of_nonneg_left hkK (by positivity)) ?_
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have : η * (2 * gLo - a) ≤ η * (2 * g - a) :=
        mul_le_mul_of_nonneg_left (by linarith [hg.1]) hη.le
      gcongr
  let ρ₀ : ℝ := Real.exp (-(K₁ + 1))
  have hρ₀ : 0 < ρ₀ := Real.exp_pos _
  have hρ₀1 : ρ₀ ≤ 1 := Real.exp_le_one_iff.mpr (by
    linarith)
  let B₁ : ℝ := Real.exp (gHi ^ 2 * C + 2 * gHi ^ 2)
  let B₂ : ℝ := Real.exp (gHi ^ 2 * max (Real.log (1 / ρ₀) + Cc) 0)
  refine ⟨K₁ + 1, B₁, B₂, (Real.exp_pos _).le, (Real.exp_pos _).le, ?_⟩
  intro r s hr hs g hg p hp hpos
  have hgpos : 0 < g := lt_of_lt_of_le hgLo hg.1
  have hr₀ : Real.exp (-r) ≤ ρ₀ := Real.exp_le_exp.mpr (by linarith)
  have hs₀ : Real.exp (-s) ≤ ρ₀ := Real.exp_le_exp.mpr (by linarith)
  have hrcut : Real.exp (-r) ≤ ε₀ := by
    have h := (hthr K₁ le_rfl).1
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) h
  have hscut : Real.exp (-s) ≤ ε₀ := by
    have h := (hthr K₁ le_rfl).1
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) h
  have hpow_nonneg : 0 ≤ B₁ * ‖p.1 - p.2‖ ^ (-κ) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  set ρ : ℝ := max ‖p.1 - p.2‖ (max (Real.exp (-r)) (Real.exp (-s))) with hρdef
  have hρpos : 0 < ρ := lt_of_lt_of_le hpos (le_max_left _ _)
  by_cases hnearρ : ρ ≤ ρ₀
  · -- near the diagonal: barrier at the floor-log scale
    have hρ1 : ρ ≤ 1 := hnearρ.trans hρ₀1
    have hlog0 : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by
      bound)
    set k : ℕ := ⌊Real.log (1 / ρ)⌋₊ with hkdef
    have hkle : k ≤ Real.log (1 / ρ) := Nat.floor_le hlog0
    have hklt : Real.log (1 / ρ) < k + 1 := Nat.lt_floor_add_one _
    have hexpk : ρ ≤ Real.exp (-k) := by
      have h1 : Real.exp (-Real.log (1 / ρ)) = ρ := by
        rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hρpos)]; field_simp
      exact le_of_eq_of_le h1.symm (Real.exp_le_exp.mpr (by linarith))
    have hlogρ₀ : K₁ + 1 ≤ Real.log (1 / ρ) := by
      have h1 : Real.log (1 / ρ₀) = K₁ + 1 := by
        simp [ρ₀, Real.log_exp]
      have h2 : Real.log (1 / ρ₀) ≤ Real.log (1 / ρ) :=
        Real.log_le_log (one_div_pos.mpr hρ₀) (one_div_le_one_div_of_le hρpos hnearρ)
      linarith
    have hkK₁ : K₁ ≤ k := by
      have : (K₁ : ℝ) < k + 1 := by linarith
      have : K₁ < k + 1 := by exact_mod_cast this
      omega
    obtain ⟨hkcut, hk₀k, hkC, hkη, hkoff⟩ := hthr k hkK₁
    have hxy : ‖p.1 - p.2‖ ≤ Real.exp (-k) := (le_max_left _ _).trans hexpk
    have hεk : Real.exp (-r) ≤ Real.exp (-k) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hexpk
    have hδk : Real.exp (-s) ≤ Real.exp (-k) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hexpk
    have hkr : k ≤ r := by
      have := Real.exp_le_exp.mp hεk
      linarith
    have hfloor : Real.log (1 / ρ) - 1 < k := by linarith
    have hag : 0 < 2 * g - a := by linarith [hg.1]
    have hbound := hnear k (by simpa using hkcut) _ _
      (Real.exp_pos _) (by simpa using hrcut) hεk (Real.exp_pos _)
      (by simpa using hscut) hδk κ _ _ hp.1 hp.2 hxy hpos ρ hρdef hfloor
      η g a hη hη1 hgpos (by linarith) hkC hkη (hkoff g hg) hκ (hκexp g hg)
    simp only [ite_self] at hbound
    refine (growingPairKernel_le_one_scale P Y g a k₀ k r s hk₀k hkr p).trans
      (hbound.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hpre := near_power_prefactor_le g gHi a η C hgpos hg.2 ha hag hη hη1 hC
    have hexp_le : Real.exp (g ^ 2 * C +
        ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η)))) ≤ B₁ :=
      Real.exp_le_exp.mpr hpre
    have hpw : 0 ≤ ‖p.1 - p.2‖ ^ (-κ) := Real.rpow_nonneg (norm_nonneg _) _
    have := mul_le_mul_of_nonneg_right hexp_le hpw
    linarith [(Real.exp_pos _).le.trans (le_refl B₂), show 0 ≤ B₂ from
      (Real.exp_pos _).le]
  · -- away from the diagonal: the barrier-free Wick pair bound
    have hρgt : ρ₀ < ρ := lt_of_not_ge hnearρ
    refine (growingPairKernel_le_wick_pair P U dens ε₀ Y hY g a k₀ r s hrcut hscut p).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hc := (abs_le.mp (hcov _ _ (Real.exp_pos _) hrcut
      (Real.exp_pos _) hscut _ hp.1 _ hp.2)).2
    have hlogle : Real.log (1 / ρ) ≤ Real.log (1 / ρ₀) :=
      Real.log_le_log (one_div_pos.mpr hρpos) (one_div_le_one_div_of_le hρ₀ hρgt.le)
    have hg2 : g ^ 2 ≤ gHi ^ 2 := pow_le_pow_left₀ hgpos.le hg.2 2
    have hexp_le : Real.exp (g ^ 2 * gaussianCovariance P (fun ω => Y ω (Real.exp (-r)) p.1)
        (fun ω => Y ω (Real.exp (-s)) p.2)) ≤ B₂ := by
      apply Real.exp_le_exp.mpr
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg g)) (mul_le_mul_of_nonneg_right hg2 (le_max_right _ _))
      have : gaussianCovariance P (fun ω => Y ω (Real.exp (-r)) p.1)
          (fun ω => Y ω (Real.exp (-s)) p.2) ≤ Real.log (1 / ρ₀) + Cc := by
        rw [← hρdef] at hc
        linarith
      exact this.trans (le_max_left _ _)
    linarith

end DOZZ.Assembly

/-! ### Kernel `L¹` Cauchy property

The growing-barrier two-root kernels are Cauchy in `L¹` of the product reference measure on a
compact chart, uniformly for charges in a compact interval.

The integrable majorant controls a thin neighbourhood of the diagonal, and the off-diagonal
uniform Cauchy property controls the rest. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The product of the reference measure restricted to a compact chart with itself. -/
abbrev chartPairMeasure (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) :
    Measure (ℂ × ℂ) :=
  ((logRegularizationReference U dens).restrict K).prod
    ((logRegularizationReference U dens).restrict K)

/-- Symmetric truncated difference of two extended reals. -/
abbrev ennDist (x y : ℝ≥0∞) : ℝ≥0∞ := (x - y) + (y - x)

theorem ennDist_le_add (x y : ℝ≥0∞) : ennDist x y ≤ x + y := by
  bound

theorem ennDist_eq_ofReal_abs {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    ennDist x y = ENNReal.ofReal |x.toReal - y.toReal| := by
  unfold ennDist
  rcases le_total x y with h | h
  · have hle := ENNReal.toReal_mono hy h
    rw [tsub_eq_zero_of_le h, zero_add, abs_of_nonpos (by linarith), neg_sub,
      ← ENNReal.toReal_sub_of_le h hy, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hy tsub_le_self)]
  · have hle := ENNReal.toReal_mono hx h
    rw [tsub_eq_zero_of_le h, add_zero, abs_of_nonneg (by linarith),
      ← ENNReal.toReal_sub_of_le h hx, ENNReal.ofReal_toReal (ne_top_of_le_ne_top hx tsub_le_self)]

/-- The reference measure is s-finite. -/
instance instSFiniteLogRegularizationReference (U : Set ℂ) (dens : ℂ → ℝ) :
    SFinite (logRegularizationReference U dens) := by
  unfold logRegularizationReference
  infer_instance

/-- The reference measure has no atoms. -/
theorem logRegularizationReference_singleton (U : Set ℂ) (dens : ℂ → ℝ) (x : ℂ) :
    logRegularizationReference U dens {x} = 0 := by
  unfold logRegularizationReference
  simp

/-- The chart pair measure is carried by `K × K` off the diagonal. -/
theorem chartPairMeasure_ae_offDiagonal (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ)
    (hK : MeasurableSet K) :
    ∀ᵐ p ∂chartPairMeasure U dens K, p ∈ K ×ˢ K ∧ p.1 ≠ p.2 := by
  have hdiag : ∀ᵐ p ∂chartPairMeasure U dens K, p.1 ≠ p.2 := by
    rw [ae_iff]
    have hset : {p : ℂ × ℂ | ¬ p.1 ≠ p.2} = Set.diagonal ℂ := by
      ext p
      simp [Set.mem_diagonal_iff]
    rw [hset, chartPairMeasure, Measure.prod_apply measurableSet_diagonal]
    have hzero (x : ℂ) : ((logRegularizationReference U dens).restrict K)
        (Prod.mk x ⁻¹' Set.diagonal ℂ) = 0 := by
      have hset : Prod.mk x ⁻¹' Set.diagonal ℂ = {x} := by
        ext y
        simp [Set.mem_diagonal_iff, eq_comm]
      exact hset ▸ le_antisymm ((Measure.restrict_le_self _).trans
        (logRegularizationReference_singleton U dens x).le) zero_le
    simp [hzero]
  filter_upwards [(by
    rw [chartPairMeasure, Measure.prod_restrict]
    exact ae_restrict_mem (hK.prod hK)), hdiag] with p h1 h2 using ⟨h1, h2⟩

/-- The chart pair measure is finite. -/
theorem chartPairMeasure_univ_ne_top
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    chartPairMeasure U dens K univ ≠ ⊤ := by
  have hσK := admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU
  rw [chartPairMeasure, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  finiteness

/-- The growing-barrier kernels are measurable in the two roots. -/
theorem growingPairKernel_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g a : ℝ) (k₀ : ℕ) (r s : ℝ) :
    Measurable (growingPairKernel P Y g a k₀ r s) :=
  compatibleAdmissibleSelectedMixedGrowingBarrierPairKernel_measurable P U dens ε₀ ε₀ Y Y hY hY
    g a k₀ r s true true

/-- The growing-barrier kernels at sufficiently fine cutoffs share one majorant integrable for
the chart pair measure. -/
theorem growingPairKernel_ae_le_integrable_majorant
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (k₀ : ℕ) :
    ∃ R₀ : ℝ, ∃ Maj : ℂ × ℂ → ℝ≥0∞, Measurable Maj ∧
      ∫⁻ p, Maj p ∂chartPairMeasure U dens K ≠ ⊤ ∧
      ∀ r s : ℝ, R₀ ≤ r → R₀ ≤ s → ∀ g ∈ Icc gLo gHi,
        ∀ᵐ p ∂chartPairMeasure U dens K, growingPairKernel P Y g a k₀ r s p ≤ Maj p := by
  obtain ⟨R₀, B₁, B₂, hB₁, hB₂, hmaj⟩ := growingPairKernel_majorant P U dens ε₀ Y hY K hK hKU
    gLo gHi a η κ hgLo hgLoHi (le_trans hgLo.le (hgLoHi.trans hga.le)) ha2 hη hη1 hκ.le hκexp k₀
  let Maj : ℂ × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂)
  have hMajInt : ∫⁻ p, Maj p ∂chartPairMeasure U dens K ≠ ⊤ := by
    have hle : ∀ p, Maj p ≤ ENNReal.ofReal B₁ * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) +
        ENNReal.ofReal B₂ := by
      intro p
      rw [← ENNReal.ofReal_mul hB₁, ← ENNReal.ofReal_add (mul_nonneg hB₁
        (Real.rpow_nonneg (norm_nonneg _) _)) hB₂]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
      have h : Measurable (fun p : ℂ × ℂ => ‖p.1 - p.2‖) := by fun_prop
      exact ENNReal.measurable_ofReal.comp (h.pow_const _)),
      lintegral_const]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_pair_kernel_lintegrable P U dens ε₀ Y hY
      K hK hKU κ hκ hκ2),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (chartPairMeasure_univ_ne_top P U dens ε₀ Y hY K hK hKU)⟩
  refine ⟨R₀, Maj, (by
    refine ENNReal.measurable_ofReal.comp
      (((Measurable.pow_const ?_ (-κ)).const_mul B₁).add_const B₂)
    fun_prop), hMajInt, fun r s hr hs g hg => ?_⟩
  filter_upwards [(chartPairMeasure_ae_offDiagonal U dens K hK.measurableSet)] with p hp
  exact hmaj r s hr hs g hg p hp.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hp.2))

/-- Growing-barrier kernels are Cauchy in `L¹` of the chart pair measure, uniformly for charges
in a compact interval below the barrier slope with subcritical two-root exponent. -/
theorem growingPairKernel_L1_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (k₀ : ℕ) (hk₀cut : Real.exp (-k₀) ≤ ε₀)
    (hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s r' s' : ℝ, R ≤ r → R ≤ s → R ≤ r' → R ≤ s' → ∀ g ∈ Icc gLo gHi,
      ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ r s p)
          (growingPairKernel P Y g a k₀ r' s' p) ∂chartPairMeasure U dens K <
        ENNReal.ofReal ε := by
  classical
  set μ := chartPairMeasure U dens K with hμdef
  have hμfin : μ univ ≠ ⊤ := chartPairMeasure_univ_ne_top P U dens ε₀ Y hY K hK hKU
  have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hμfin⟩
  have hcarry := chartPairMeasure_ae_offDiagonal U dens K hK.measurableSet
  have hapos : 0 ≤ a := le_trans hgLo.le (hgLoHi.trans hga.le)
  obtain ⟨R₀, B₁, B₂, hB₁, hB₂, hmaj⟩ := growingPairKernel_majorant P U dens ε₀ Y hY K hK hKU
    gLo gHi a η κ hgLo hgLoHi hapos ha2 hη hη1 hκ.le hκexp k₀
  let Maj : ℂ × ℂ → ℝ≥0∞ := fun p => ENNReal.ofReal (B₁ * ‖p.1 - p.2‖ ^ (-κ) + B₂)
  have hMajInt : ∫⁻ p, Maj p ∂μ ≠ ⊤ := by
    have hle : ∀ p, Maj p ≤ ENNReal.ofReal B₁ * ENNReal.ofReal (‖p.1 - p.2‖ ^ (-κ)) +
        ENNReal.ofReal B₂ := by
      intro p
      rw [← ENNReal.ofReal_mul hB₁, ← ENNReal.ofReal_add (mul_nonneg hB₁
        (Real.rpow_nonneg (norm_nonneg _) _)) hB₂]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by
      refine ENNReal.measurable_ofReal.comp (Measurable.pow_const ?_ _)
      fun_prop),
      lintegral_const]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissible_logRegularization_reference_pair_kernel_lintegrable P U dens ε₀ Y hY
      K hK hKU κ hκ hκ2),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμfin⟩
  -- the thin diagonal neighbourhoods
  let N : ℕ → Set (ℂ × ℂ) := fun n => {p | ‖p.1 - p.2‖ < 1 / (n + 1)}
  have hNmeas (n : ℕ) : MeasurableSet (N n) :=
    measurableSet_lt (by fun_prop) measurable_const
  have hNanti : Antitone N := by
    intro n m hnm p hp
    simp only [N, Set.mem_ofPred_eq] at hp ⊢
    exact lt_of_lt_of_le hp (one_div_le_one_div_of_le (by positivity) (by gcongr))
  let ν : Measure (ℂ × ℂ) := μ.withDensity (2 * Maj ·)
  have hνN (n : ℕ) : ν (N n) = ∫⁻ p in N n, 2 * Maj p ∂μ := withDensity_apply _ (hNmeas n)
  have hlim := tendsto_measure_iInter_atTop (fun n => (hNmeas n).nullMeasurableSet)
    hNanti ⟨0, (by
      rw [hνN]
      refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
      refine lintegral_const_mul _ ?_ ▸ ENNReal.mul_ne_top (by norm_num) hMajInt
      have h : Measurable (fun p : ℂ × ℂ => ‖p.1 - p.2‖) := by fun_prop
      exact ENNReal.measurable_ofReal.comp
        (((h.pow_const (-κ)).const_mul B₁).add_const B₂))⟩
  conv at hlim => arg 3; rhs; equals 0 =>
    have hsub : (⋂ n, N n) ⊆ {p : ℂ × ℂ | ¬ (p ∈ K ×ˢ K ∧ p.1 ≠ p.2)} := by
      intro p hp
      simp only [Set.mem_iInter] at hp
      simp only [Set.mem_ofPred_eq, not_and, not_not]
      intro _
      by_contra hne
      have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact absurd (hp n) (not_lt.mpr hn.le)
    exact withDensity_absolutelyContinuous μ _ (measure_mono_null hsub (ae_iff.mp hcarry))
  have hε2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε2)).exists
  -- the off-diagonal part
  set s₀ : ℝ := 1 / (n + 1) with hs₀def
  set T : ℝ := (μ univ).toReal with hTdef
  set η₀ : ℝ := ε / (2 * (T + 1)) with hη₀def
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨R₁, hR₁⟩ := growingPairKernel_offDiagonal_uniform_cauchy P U dens ε₀ Y hY K hK hKU
    gLo gHi a hgLo hgLoHi hga k₀ hk₀cut hvar s₀ (by positivity) η₀ hη₀
  refine ⟨max R₀ R₁, ?_⟩
  intro r s r' s' hr hs hr' hs' g hg
  have hr₁ := le_trans (le_max_right _ _) hr
  have hs₁ := le_trans (le_max_right _ _) hs
  have hr₁' := le_trans (le_max_right _ _) hr'
  have hs₁' := le_trans (le_max_right _ _) hs'
  rw [← lintegral_add_compl (μ := μ) (fun p => ennDist
    (growingPairKernel P Y g a k₀ r s p) (growingPairKernel P Y g a k₀ r' s' p)) (hNmeas n)]
  have hnearBound : ∫⁻ p in N n, ennDist (growingPairKernel P Y g a k₀ r s p)
      (growingPairKernel P Y g a k₀ r' s' p) ∂μ ≤ ∫⁻ p in N n, 2 * Maj p ∂μ := by
    apply setLIntegral_mono_ae' (hNmeas n)
    filter_upwards [hcarry] with p hp _
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hp.2)
    have h1 := hmaj r s (le_trans (le_max_left _ _) hr) (le_trans (le_max_left _ _) hs) g hg p hp.1 hpos
    have h2 := hmaj r' s' (le_trans (le_max_left _ _) hr') (le_trans (le_max_left _ _) hs') g hg p hp.1 hpos
    refine le_trans (ennDist_le_add _ _) ?_
    refine le_of_le_of_eq (add_le_add h1 h2) ?_
    ring
  have hfarBound : ∫⁻ p in (N n)ᶜ, ennDist (growingPairKernel P Y g a k₀ r s p)
      (growingPairKernel P Y g a k₀ r' s' p) ∂μ ≤ ENNReal.ofReal η₀ * μ univ := by
    trans ENNReal.ofReal η₀ * μ (N n)ᶜ
    · rw [← setLIntegral_const _ _]
      apply setLIntegral_mono_ae' (hNmeas n).compl
      filter_upwards [hcarry] with p hp hpN
      have hsep : p ∈ separatedPairs K s₀ := by
        refine ⟨hp.1, ?_⟩
        simp only [N, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hpN
        exact hpN
      obtain ⟨htop, hclose⟩ := hR₁ r s r' s' hr₁ hs₁ hr₁' hs₁' g hg p hsep
      obtain ⟨htop', -⟩ := hR₁ r' s' r s hr₁' hs₁' hr₁ hs₁ g hg p hsep
      rw [ennDist_eq_ofReal_abs htop htop']
      gcongr
    gcongr; exact Set.subset_univ _
  refine lt_of_le_of_lt (add_le_add hnearBound hfarBound) ?_
  refine lt_of_lt_of_eq (b := ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) ?_ ?_
  · exact ENNReal.add_lt_add (by rw [← hνN]; exact hn) (by
      rw [← ENNReal.ofReal_toReal hμfin, ← ENNReal.ofReal_mul hη₀.le, ← hTdef]
      apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
      rw [hη₀def, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hε])
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

end DOZZ.Assembly

end

section

/-! Good and bad cutoff masses of bounded nonnegative Borel tests and the cutoff `L¹` Cauchy estimate on a charge interval. -/

/-! ### Good masses

Barrier-good cutoff masses of bounded nonnegative Borel tests are uniformly Cauchy in `L¹`.

The mixed second moment of two good masses is the spatial integral of the growing-barrier
two-root kernel. The kernel `L¹` Cauchy property bounds the mean-square difference, uniformly
over tests bounded by `L` and charges in a compact interval. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The Wick weight is jointly measurable in the sample and the point. -/
theorem admissibleLogWickWeight_measurable_joint
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g ε : ℝ) :
    Measurable (fun q : Ω × ℂ => admissibleLogWickWeight P Y g ε q.2 q.1) := by
  have hv0 := admissibleLogRegularization_variance_measurable P U dens ε₀ Y hY ε
  have hvar : Measurable (fun q : Ω × ℂ => gaussianVariance P (fun ω => Y ω ε q.2)) :=
    hv0.comp measurable_snd
  have hfield := hY.measurableAtScale ε
  unfold admissibleLogWickWeight
  fun_prop

/-- Cutoff Wick mass of a nonnegative test restricted to an event in sample and point. -/
def wickEventMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℂ) (Y : Ω → ℝ → ℂ → ℝ) (g r : ℝ) (E : Set (Ω × ℂ))
    (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
    Set.indicator E (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂μ

theorem wickEventMass_integrand_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (g r : ℝ) (E : Set (Ω × ℂ))
    (hE : MeasurableSet E) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (fun q : Ω × ℂ => ENNReal.ofReal (f q.2) *
      admissibleLogWickWeight P Y g (Real.exp (-r)) q.2 q.1 *
      Set.indicator E (fun _ => (1 : ℝ≥0∞)) q) :=
  ((ENNReal.measurable_ofReal.comp (hf.comp measurable_snd)).mul
    (admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY g _)).mul
    (measurable_const.indicator hE)

theorem wickEventMass_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (μ : Measure ℂ) [SFinite μ]
    (g r : ℝ) (E : Set (Ω × ℂ)) (hE : MeasurableSet E) (f : ℂ → ℝ) (hf : Measurable f) :
    Measurable (wickEventMass P μ Y g r E f) :=
  (wickEventMass_integrand_measurable P U dens ε₀ Y hY g r E hE f hf).lintegral_prod_right'

/-- Tonelli: the mixed second moment of two event masses is the spatial integral of the
two-root event kernel. -/
theorem lintegral_wickEventMass_mul
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (μ : Measure ℂ) [SFinite μ]
    (g r s : ℝ) (E₁ E₂ : Set (Ω × ℂ)) (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (f : ℂ → ℝ) (hf : Measurable f) :
    ∫⁻ ω, wickEventMass P μ Y g r E₁ f ω * wickEventMass P μ Y g s E₂ f ω ∂P =
      ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        ∫⁻ ω, admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
          admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
          Set.indicator E₁ (fun _ => (1 : ℝ≥0∞)) (ω, p.1) *
          Set.indicator E₂ (fun _ => (1 : ℝ≥0∞)) (ω, p.2) ∂P ∂μ.prod μ := by
  let F : Ω → ℂ → ℝ≥0∞ := fun ω x => ENNReal.ofReal (f x) *
    admissibleLogWickWeight P Y g (Real.exp (-r)) x ω * Set.indicator E₁ (fun _ => 1) (ω, x)
  let G : Ω → ℂ → ℝ≥0∞ := fun ω x => ENNReal.ofReal (f x) *
    admissibleLogWickWeight P Y g (Real.exp (-s)) x ω * Set.indicator E₂ (fun _ => 1) (ω, x)
  have hF :=
    wickEventMass_integrand_measurable P U dens ε₀ Y hY g r E₁ hE₁ f hf
  have hG :=
    wickEventMass_integrand_measurable P U dens ε₀ Y hY g s E₂ hE₂ f hf
  have hFω (ω : Ω) : Measurable (F ω) :=
    hF.comp (f := fun x => (ω, x)) (measurable_const.prodMk measurable_id)
  have hGω (ω : Ω) : Measurable (G ω) :=
    hG.comp (f := fun x => (ω, x)) (measurable_const.prodMk measurable_id)
  have hH : Measurable (fun q : Ω × (ℂ × ℂ) => F q.1 q.2.1 * G q.1 q.2.2) :=
    (hF.comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hG.comp (f := fun q : Ω × (ℂ × ℂ) => (q.1, q.2.2))
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  trans ∫⁻ ω, ∫⁻ p, F ω p.1 * G ω p.2 ∂μ.prod μ ∂P
  · apply lintegral_congr
    intro ω
    rw [lintegral_prod_mul (hFω ω).aemeasurable (hGω ω).aemeasurable]
    rfl
  rw [lintegral_lintegral_swap hH.aemeasurable]
  apply lintegral_congr
  intro p
  have hmeasW : Measurable (fun ω => admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
      admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
      Set.indicator E₁ (fun _ => (1 : ℝ≥0∞)) (ω, p.1) *
      Set.indicator E₂ (fun _ => (1 : ℝ≥0∞)) (ω, p.2)) := by
    exact ((((admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY g
      (Real.exp (-r))).comp (measurable_id.prodMk (measurable_const (a := p.1)))).mul ((admissibleLogWickWeight_measurable_joint P U dens ε₀ Y hY g
      (Real.exp (-s))).comp (measurable_id.prodMk (measurable_const (a := p.2))))).mul ((measurable_const.indicator hE₁).comp (measurable_id.prodMk measurable_const))).mul ((measurable_const.indicator hE₂).comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_const_mul _ hmeasW]
  grind

/-- The growing-barrier kernel is the two-root event kernel of the growing barrier events. -/
theorem growingPairKernel_eq_event_kernel
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ → ℂ → ℝ) (g a : ℝ) (k₀ : ℕ) (r s : ℝ) (p : ℂ × ℂ) :
    growingPairKernel P Y g a k₀ r s p =
      ∫⁻ ω, admissibleLogWickWeight P Y g (Real.exp (-r)) p.1 ω *
        admissibleLogWickWeight P Y g (Real.exp (-s)) p.2 ω *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, p.1) *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ s) (fun _ => (1 : ℝ≥0∞))
          (ω, p.2) ∂P := by
  rfl

/-- The squared symmetric difference plus twice the product is at most the sum of squares. -/
theorem ennDist_sq_add_two_mul_le (a b : ℝ≥0∞) :
    ennDist a b ^ 2 + 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ⊤
  · subst ha; simp
  by_cases hb : b = ⊤
  · subst hb; simp
  rcases le_total a b with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, (add_tsub_cancel_of_le h).symm⟩
    unfold ennDist
    rw [tsub_eq_zero_of_le le_self_add, zero_add, ENNReal.add_sub_cancel_left ha]
    exact le_of_eq (by ring)
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, (add_tsub_cancel_of_le h).symm⟩
    unfold ennDist
    rw [tsub_eq_zero_of_le le_self_add, add_zero, ENNReal.add_sub_cancel_left hb]
    exact le_of_eq (by ring)

/-- Abstract mean-square bound from comparison of the diagonal and mixed second moments. -/
theorem lintegral_ennDist_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A B : Ω → ℝ≥0∞)
    (hA : Measurable A) (hB : Measurable B)
    (hAB : ∫⁻ ω, A ω * B ω ∂P ≠ ⊤) (D₁ D₂ : ℝ≥0∞)
    (h₁ : ∫⁻ ω, A ω * A ω ∂P ≤ ∫⁻ ω, A ω * B ω ∂P + D₁)
    (h₂ : ∫⁻ ω, B ω * B ω ∂P ≤ ∫⁻ ω, A ω * B ω ∂P + D₂) :
    ∫⁻ ω, ennDist (A ω) (B ω) ^ 2 ∂P ≤ D₁ + D₂ := by
  have hpt : ∀ ω, ennDist (A ω) (B ω) ^ 2 + 2 * (A ω * B ω) ≤ A ω * A ω + B ω * B ω := by
    intro ω
    simpa [pow_two] using ennDist_sq_add_two_mul_le _ (B ω)
  have hint := lintegral_mono (μ := P) hpt
  have hABm : Measurable (fun ω => A ω * B ω) := hA.mul hB
  have h2ABm : Measurable (fun ω => 2 * (A ω * B ω)) := hABm.const_mul 2
  have hAAm : Measurable (fun ω => A ω * A ω) := hA.mul hA
  rw [lintegral_add_right _ h2ABm, lintegral_add_left hAAm, lintegral_const_mul 2 hABm] at hint
  have hsum : ∫⁻ ω, ennDist (A ω) (B ω) ^ 2 ∂P + 2 * ∫⁻ ω, A ω * B ω ∂P ≤
      (D₁ + D₂) + 2 * ∫⁻ ω, A ω * B ω ∂P := by
    refine le_trans hint ?_
    refine le_of_le_of_eq (add_le_add h₁ h₂) ?_
    ring
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (by norm_num) hAB)).mp hsum

/-- Cauchy–Schwarz for a nonnegative random variable on a probability space. -/
theorem lintegral_le_rpow_lintegral_sq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable X P) :
    ∫⁻ ω, X ω ∂P ≤ (∫⁻ ω, X ω ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hX
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
    ENNReal.one_rpow] at h
  have hsq : ∀ ω, X ω ^ (2 : ℝ) = X ω ^ 2 := fun ω => ENNReal.rpow_two _
  grind

/-- The barrier-good cutoff mass of a test on the compact chart `K`. -/
abbrev goodMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g a : ℝ) (k₀ : ℕ) (r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r
    (admissibleGrowingBarrierSet Y a k₀ r) f ω

theorem ennDist_measurable {α : Type*} [MeasurableSpace α] {F G : α → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) : Measurable (fun x => ennDist (F x) (G x)) :=
  (hF.sub hG).add (hG.sub hF)

theorem le_add_ennDist (x y : ℝ≥0∞) : x ≤ y + ennDist x y := by
  unfold ennDist
  trans y + (x - y)
  · exact le_add_tsub
  gcongr; exact le_self_add

/-- Barrier-good cutoff masses of tests with values in `[0, L]` are Cauchy in `L¹(P)` as both
cutoffs vanish, uniformly over such tests and charges in a compact interval. -/
theorem goodMass_L1_uniform_cauchy
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (k₀ : ℕ) (hk₀cut : Real.exp (-k₀) ≤ ε₀)
    (hvar : ∀ k : ℕ, k₀ ≤ k → ∀ x ∈ K,
      1 ≤ gaussianVariance P (fun ω => Y ω (Real.exp (-(k : ℝ))) x))
    (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ g ∈ Icc gLo gHi, ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (goodMass P U dens K Y g a k₀ r f ω)
        (goodMass P U dens K Y g a k₀ s f ω) ∂P < ENNReal.ofReal ε := by
  set μ := chartPairMeasure U dens K with hμdef
  set ε' : ℝ := ε ^ 2 / (2 * (L ^ 2 + 1)) with hε'def
  obtain ⟨R₁, hR₁⟩ := growingPairKernel_L1_uniform_cauchy P U dens ε₀ Y hY K hK hKU gLo gHi a
    η κ hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hκexp k₀ hk₀cut hvar ε' (by positivity)
  obtain ⟨R₀, Maj, hMajm, hMajInt, hle⟩ := growingPairKernel_ae_le_integrable_majorant P U dens
    ε₀ Y hY K hK hKU gLo gHi a η κ hgLo hgLoHi hga ha2 hη hη1 hκ hκ2 hκexp k₀
  refine ⟨max R₀ R₁, ?_⟩
  intro r s hr hs g hg f hf hf0 hfL
  have hbarr (t : ℝ) :=
    admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ t
  have hmeasJ (t : ℝ) : Measurable (goodMass P U dens K Y g a k₀ t f) :=
    wickEventMass_measurable P U dens ε₀ Y hY _ g t _ (hbarr t) f hf
  have hKer (t t' : ℝ) :=
    growingPairKernel_measurable P U dens ε₀ Y hY g a k₀ t t'
  have hff :=
    (ENNReal.measurable_ofReal.comp (hf.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (hf.comp measurable_snd))
  have hffL (p : ℂ × ℂ) : ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) ≤
      ENNReal.ofReal L ^ 2 := by
    rw [pow_two]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hfL _)) (ENNReal.ofReal_le_ofReal (hfL _))
  have hmom (t t' : ℝ) : ∫⁻ ω, goodMass P U dens K Y g a k₀ t f ω *
      goodMass P U dens K Y g a k₀ t' f ω ∂P =
      ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        growingPairKernel P Y g a k₀ t t' p ∂μ := by
    rw [lintegral_wickEventMass_mul P U dens ε₀ Y hY _ g t t' _ _ (hbarr t) (hbarr t') f hf]
    apply lintegral_congr
    intro p
    rw [growingPairKernel_eq_event_kernel]
  have hcompare (t₁ t₂ t₃ t₄ : ℝ) :
      ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
          growingPairKernel P Y g a k₀ t₁ t₂ p ∂μ ≤
        ∫⁻ p, ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
          growingPairKernel P Y g a k₀ t₃ t₄ p ∂μ +
        ENNReal.ofReal L ^ 2 * ∫⁻ p, ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p)
          (growingPairKernel P Y g a k₀ t₃ t₄ p) ∂μ := by
    have hm34 : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
        growingPairKernel P Y g a k₀ t₃ t₄ p) := hff.mul (hKer t₃ t₄)
    rw [← lintegral_const_mul _ (ennDist_measurable (hKer t₁ t₂) (hKer t₃ t₄)),
      ← lintegral_add_left hm34]
    apply lintegral_mono
    intro p
    calc ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * growingPairKernel P Y g a k₀ t₁ t₂ p
        ≤ ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
            (growingPairKernel P Y g a k₀ t₃ t₄ p + ennDist (growingPairKernel P Y g a k₀ t₁ t₂ p)
              (growingPairKernel P Y g a k₀ t₃ t₄ p)) := by gcongr; exact le_add_ennDist _ _
      _ = ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * growingPairKernel P Y g a k₀ t₃ t₄ p +
            ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) * ennDist
              (growingPairKernel P Y g a k₀ t₁ t₂ p) (growingPairKernel P Y g a k₀ t₃ t₄ p) := by
            ring
    beta_reduce; gcongr; exact hffL p
  have hR₁r := le_trans (le_max_right _ _) hr
  have hR₁s := le_trans (le_max_right _ _) hs
  have hABfin : ∫⁻ ω, goodMass P U dens K Y g a k₀ r f ω *
      goodMass P U dens K Y g a k₀ s f ω ∂P ≠ ⊤ := by
    rw [hmom r s]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal L ^ 2 * ∫⁻ p, Maj p ∂μ)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hMajInt) ?_
    rw [← lintegral_const_mul _ hMajm]
    apply lintegral_mono_ae
    filter_upwards [(hle r s (le_trans (le_max_left _ _) hr) (le_trans (le_max_left _ _) hs) g hg)] with p hp
    exact mul_le_mul' (hffL p) hp
  have h₁ := hcompare r r r s
  have h₂ := hcompare s s r s
  rw [← hmom, ← hmom] at h₁
  rw [← hmom, ← hmom] at h₂
  refine lt_of_le_of_lt (lintegral_le_rpow_lintegral_sq P (fun ω => ennDist
    (goodMass P U dens K Y g a k₀ r f ω) (goodMass P U dens K Y g a k₀ s f ω))
    (ennDist_measurable (hmeasJ r) (hmeasJ s)).aemeasurable) ?_
  rw [← Real.sqrt_sq hε.le, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.rpow_lt_rpow (lt_of_le_of_lt (lintegral_ennDist_sq_le P _ _ (hmeasJ r) (hmeasJ s) hABfin _ _ h₁ h₂) ?_) (by norm_num)
  calc _ ≤ ENNReal.ofReal L ^ 2 * ENNReal.ofReal ε' + ENNReal.ofReal L ^ 2 * ENNReal.ofReal ε' :=
        add_le_add (mul_le_mul_right (hR₁ r r r s hR₁r hR₁r hR₁r hR₁s g hg).le _) (mul_le_mul_right (hR₁ s s r s hR₁s hR₁s hR₁r hR₁s g hg).le _)
    _ = ENNReal.ofReal (L ^ 2 * (2 * ε')) := by
        rw [← ENNReal.ofReal_pow hL, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ < ENNReal.ofReal (ε ^ 2) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), hε'def]
        conv_lhs => equals ε ^ 2 * (L ^ 2 / (L ^ 2 + 1)) => field_simp
        exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left (by rw [div_lt_one (by positivity)]; linarith) (by positivity)) (mul_one _)

end DOZZ.Assembly

/-! ### Full cutoff masses on a charge interval

Full cutoff masses of bounded nonnegative Borel tests are uniformly Cauchy in `L¹`.

The full cutoff mass is the barrier-good mass plus the barrier-bad mass. The bad mass is small in
expectation by the one-root tilted barrier tail, uniformly once the barrier starts at a large
scale; the good mass is Cauchy for each fixed start. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Assembly

open DOZZ.Proofs

/-- The full cutoff mass of a test on the compact chart `K`. -/
abbrev chartMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r Set.univ f ω

/-- The barrier-bad cutoff mass of a test on the compact chart `K`. -/
abbrev badMass {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (K : Set ℂ) (Y : Ω → ℝ → ℂ → ℝ)
    (g a : ℝ) (k₀ : ℕ) (r : ℝ) (f : ℂ → ℝ) (ω : Ω) : ℝ≥0∞ :=
  wickEventMass P ((logRegularizationReference U dens).restrict K) Y g r
    (admissibleGrowingBarrierSet Y a k₀ r)ᶜ f ω

/-- The full cutoff mass splits into its barrier-good and barrier-bad parts. -/
theorem chartMass_eq_good_add_bad
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y) (K : Set ℂ)
    (g a : ℝ) (k₀ : ℕ) (r : ℝ) (f : ℂ → ℝ) (hf : Measurable f) (ω : Ω) :
    chartMass P U dens K Y g r f ω =
      goodMass P U dens K Y g a k₀ r f ω + badMass P U dens K Y g a k₀ r f ω := by
  have hA := admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ r
  have hmeas : Measurable (fun x : ℂ => ENNReal.ofReal (f x) *
      admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ r) (fun _ => (1 : ℝ≥0∞)) (ω, x)) :=
    (wickEventMass_integrand_measurable P U dens ε₀ Y hY g r _ hA f hf).comp
      (measurable_const.prodMk measurable_id : Measurable (fun x : ℂ => (ω, x)))
  unfold chartMass goodMass badMass wickEventMass
  rw [← lintegral_add_left hmeas]
  apply lintegral_congr
  intro x
  by_cases hx : (ω, x) ∈ admissibleGrowingBarrierSet Y a k₀ r
  · rw [Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_mem hx,
      Set.indicator_of_notMem (show (ω, x) ∉ (admissibleGrowingBarrierSet Y a k₀ r)ᶜ from
        fun h => h hx)]
    ring
  · rw [Set.indicator_of_mem (Set.mem_univ _), Set.indicator_of_notMem hx,
      Set.indicator_of_mem (show (ω, x) ∈ (admissibleGrowingBarrierSet Y a k₀ r)ᶜ from hx)]
    ring

/-- The symmetric difference is subadditive under addition. -/
theorem ennDist_add_add_le (a b c d : ℝ≥0∞) :
    ennDist (a + b) (c + d) ≤ ennDist a c + ennDist b d := by
  unfold ennDist
  refine le_of_le_of_eq (add_le_add add_tsub_add_le_tsub_add_tsub add_tsub_add_le_tsub_add_tsub) ?_
  ring

/-- Reindex a tail sum supported at or above `k₀`. -/
theorem tsum_indicator_ge_le_tsum_nat_add (k₀ : ℕ) (T f : ℕ → ℝ≥0∞) (S : Set ℕ)
    (hS : S ⊆ {k | k₀ ≤ k}) (hT : ∀ k ∈ S, T k ≤ f k) :
    ∑' k : ℕ, Set.indicator S T k ≤ ∑' j : ℕ, f (j + k₀) := by
  classical
  have hle : ∀ k, Set.indicator S T k ≤ Set.indicator {k | k₀ ≤ k} f k := by
    intro k
    by_cases hk : k ∈ S
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem (hS hk)]
      exact hT k hk
    · rw [Set.indicator_of_notMem hk]
      exact zero_le
  refine (ENNReal.tsum_le_tsum hle).trans (le_of_eq ?_)
  have hinj : Function.Injective (· + k₀) := fun i j h => by simpa using h
  rw [← hinj.tsum_eq (by
    intro k hk
    have hkm : k₀ ≤ k := by
      by_contra h
      exact hk (Set.indicator_of_notMem h f)
    exact ⟨k - k₀, by grind⟩)]
  apply tsum_congr
  simp

/-- One root violates its growing barrier with exponentially small tilted weight, uniformly for
charges in `[gLo, gHi]` once the barrier starts at a large scale. -/
theorem wick_root_barrier_violation_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (gLo gHi a : ℝ), 0 < gLo → gHi < a → ∀ k₀ : ℕ,
      Real.exp (-k₀) ≤ ε₀ → C < k₀ → gHi * C ≤ (a - gHi) * k₀ / 2 →
      ∀ g ∈ Icc gLo gHi, ∀ r : ℝ, ∀ x ∈ K,
        ∫⁻ ω, admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
          Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P ≤
          ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + k₀ : ℕ) : ℝ) / 16))) := by
  /- The same-center coarse variance and mixed covariance bounds in an admissible logarithmic
regularization give a uniform one-root barrier tail under a fine-scale Wick tilt. -/
  have admissible_coarse_barrier_tail_rate :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, Real.exp (-k) ≤ ε₀ → C < k →
        ∀ x ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-k) →
        ∀ g a : ℝ, 0 < g → g < a → g * C ≤ (a - g) * k / 2 →
        ∫⁻ ω, ENNReal.ofReal (Real.exp
            (g * Y ω ε x - g ^ 2 / 2 * gaussianVariance P (fun ω => Y ω ε x))) *
          (Set.indicator {ω | a * (k : ℝ) < Y ω (Real.exp (-(k : ℝ))) x}
            (fun _ => (1 : ℝ≥0∞)) ω) ∂P ≤
          ENNReal.ofReal (Real.exp (-((a - g) ^ 2 * k / 16))) := by
    obtain ⟨Cv, hCv, hvar⟩ := hY.coarseVarianceBound K hK hKU
    obtain ⟨Cm, hCm, hmix⟩ := hY.coarseMixedBound K hK hKU
    let C := max Cv Cm
    have hCnonneg := le_trans hCv (le_max_left Cv Cm)
    refine ⟨C, hCnonneg, ?_⟩
    intro k hkcut hCk x hx ε hε hεk g a hg hga hgap
    let p : Fin 2 → ℝ × ℂ := fun i =>
      if i = 0 then (Real.exp (-k), x) else (ε, x)
    let Z : Ω → Fin 2 → ℝ := fun ω i => Y ω (p i).1 (p i).2
    have hbound := finite_gaussian_tilt_coarse_barrier_tail_rate P Z (by
      apply hY.gaussian 2 p
      intro i
      fin_cases i
      · simp [p, Real.exp_pos, hkcut]
      · simp [p, hε, le_trans hεk hkcut])
      1 0 (k : ℝ) g a C hg hga (lt_of_le_of_lt hCnonneg hCk)
      hCk (by
        have h := hvar k hkcut x hx
        have h' : |gaussianVariance P (fun ω => Z ω 0) - (k : ℝ)| ≤ max Cv Cm := by
          bound
        simpa [C] using h') (by
        have h := hmix k hkcut ε hε hεk x hx
        have h' : |gaussianCovariance P (fun ω => Z ω 0)
            (fun ω => Z ω 1) - (k : ℝ)| ≤ max Cv Cm := by
          bound
        simpa [C] using h') hgap
    assumption
  obtain ⟨C, hC, htail⟩ := admissible_coarse_barrier_tail_rate
  refine ⟨C, hC, ?_⟩
  intro gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r x hx
  have hgpos := lt_of_lt_of_le hgLo hg.1
  have hga' := lt_of_le_of_lt hg.2 hga
  let w : Ω → ℝ≥0∞ := fun ω => admissibleLogWickWeight P Y g (Real.exp (-r)) x ω
  let bad : ℕ → Ω → Prop := fun k ω =>
    k₀ ≤ k ∧ k ≤ r ∧ a * k < Y ω (Real.exp (-k)) x
  have hunion := lintegral_mul_indicator_exists_le_tsum P w bad
    (fun k => ((admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x).mul (measurable_const.indicator (by
      by_cases hk : k₀ ≤ k ∧ k ≤ r
      · have hEq : {ω | bad k ω} = {ω | a * k < Y ω (Real.exp (-k)) x} := by
          ext ω; simp [bad, hk]
        exact hEq ▸ measurableSet_lt measurable_const
          (admissible_field_measurable_sample P U dens ε₀ Y hY _ x)
      · have hEq : {ω | bad k ω} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
        exact hEq ▸ MeasurableSet.empty))).aemeasurable)
  have hevent (ω : Ω) : Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)ᶜ
      (fun _ => (1 : ℝ≥0∞)) (ω, x) = Set.indicator {ω | ∃ k, bad k ω}
      (fun _ => 1) ω := by
    have hiff : (ω, x) ∈ (admissibleGrowingBarrierSet Y a k₀ r)ᶜ ↔ ω ∈ {ω | ∃ k, bad k ω} := by
      simp only [Set.mem_compl_iff, admissibleGrowingBarrierSet, Set.mem_ofPred_eq, not_forall,
        not_le, bad]
      constructor
      · grind
      · grind
    by_cases h : (ω, x) ∈ (admissibleGrowingBarrierSet Y a k₀ r)ᶜ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]
  refine le_of_eq_of_le (b := ∫⁻ ω, w ω * Set.indicator {ω | ∃ k, bad k ω} (fun _ => 1) ω ∂P) ?_ ?_
  · apply lintegral_congr; grind
  trans ∑' k, Set.indicator {k : ℕ | k₀ ≤ k ∧ k ≤ r} (fun k => ∫⁻ ω, w ω *
    Set.indicator {ω | a * k < Y ω (Real.exp (-k)) x}
      (fun _ => 1) ω ∂P) k
  · refine le_of_le_of_eq hunion ?_
    apply tsum_congr
    intro k
    by_cases hk : k₀ ≤ k ∧ k ≤ r
    · have hEq : {ω | bad k ω} = {ω | a * k < Y ω (Real.exp (-k)) x} := by
        ext ω; simp [bad, hk]
      simp_all
    · have hEq : {ω | bad k ω} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω h => hk ⟨h.1, h.2.1⟩
      simp_all
  apply tsum_indicator_ge_le_tsum_nat_add k₀ _
    (fun k => ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * k / 16))))
    _ (fun k hk => hk.1)
  intro k hk
  have hk₀k : (k₀ : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkcut : Real.exp (-k) ≤ ε₀ :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut
  refine (htail k hkcut (lt_of_lt_of_le hk₀C hk₀k) x hx (Real.exp (-r)) (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith [hk.2])) g a hgpos hga'
    ?_).trans ?_
  · have h1 : g * C ≤ gHi * C := mul_le_mul_of_nonneg_right hg.2 hC
    have h2 : (a - gHi) * k₀ ≤ (a - g) * k := by
      apply mul_le_mul (by linarith [hg.2]) hk₀k (Nat.cast_nonneg _) (by linarith)
    linarith
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h2 : a - gHi ≤ a - g := by linarith [hg.2]
  have hsq := pow_le_pow_left₀ (sub_pos.mpr hga).le h2 2
  have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hsq hn
  linarith

/-- The expected bad mass on the chart is at most the test bound times the chart reference mass
times the omitted-barrier tail, uniformly for charges in `[gLo, gHi]`. -/
theorem lintegral_badMass_le
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (gLo gHi a : ℝ), 0 < gLo → gHi < a → ∀ k₀ : ℕ,
      Real.exp (-k₀) ≤ ε₀ → C < k₀ → gHi * C ≤ (a - gHi) * k₀ / 2 →
      ∀ g ∈ Icc gLo gHi, ∀ r : ℝ, ∀ (L : ℝ) (f : ℂ → ℝ), Measurable f → (∀ x, f x ≤ L) →
        ∫⁻ ω, badMass P U dens K Y g a k₀ r f ω ∂P ≤
          ENNReal.ofReal L * logRegularizationReference U dens K *
            ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * ((j + k₀ : ℕ) : ℝ) / 16))) := by
  obtain ⟨C, hC, hviol⟩ := wick_root_barrier_violation_le P U dens ε₀ Y hY K hK hKU
  refine ⟨C, hC, ?_⟩
  intro gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r L f hf hfL
  set τ := ∑' j : ℕ, ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + k₀ : ℕ) / 16)))
  have hAc :=
    (admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ r).compl
  have hF := wickEventMass_integrand_measurable P U dens ε₀ Y hY g r _ hAc f hf
  have hswap := lintegral_lintegral_swap (μ := P)
    (ν := (logRegularizationReference U dens).restrict K)
    (f := fun ω x => ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
      Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x))
    hF.aemeasurable
  unfold badMass wickEventMass
  rw [hswap]
  calc ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (f x) * admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
        Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x) ∂P
        ∂(logRegularizationReference U dens).restrict K
      ≤ ∫⁻ _, ENNReal.ofReal L * τ ∂(logRegularizationReference U dens).restrict K := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hmeasω : Measurable (fun ω => admissibleLogWickWeight P Y g (Real.exp (-r)) x ω *
            Set.indicator (admissibleGrowingBarrierSet Y a k₀ r)ᶜ (fun _ => (1 : ℝ≥0∞)) (ω, x)) :=
          (admissibleLogWickWeight_measurable_sample P U dens ε₀ Y hY g _ x).mul
            ((measurable_const.indicator hAc).comp (measurable_id.prodMk measurable_const))
        refine le_of_eq_of_le ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (hfL x))
          (hviol gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r x hx))
        rw [← lintegral_const_mul _ hmeasω]
        ring
    _ = ENNReal.ofReal L * logRegularizationReference U dens K * τ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        ring

/-- Full cutoff masses of tests with values in `[0, L]` are Cauchy in `L¹(P)` as both cutoffs
vanish, uniformly over such tests and charges in a compact interval admitting barrier
parameters. -/
theorem chartMass_L1_uniform_cauchy_interval
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set ℂ) (dens : ℂ → ℝ) (ε₀ : ℝ)
    (Y : Ω → ℝ → ℂ → ℝ)
    (hY : IsAdmissibleLogRegularization P U dens ε₀ Y)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U)
    (gLo gHi a η κ : ℝ) (hgLo : 0 < gLo) (hgLoHi : gLo ≤ gHi) (hga : gHi < a)
    (ha2 : a < 2 * gLo) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ) (hκ2 : κ < 2)
    (hκexp : ∀ g ∈ Icc gLo gHi, g ^ 2 - ((1 - η) ^ 2 * (2 * g - a) ^ 2 / (2 * (1 + η))) ≤ κ)
    (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r s : ℝ, R ≤ r → R ≤ s → ∀ g ∈ Icc gLo gHi, ∀ f : ℂ → ℝ, Measurable f →
      (∀ x, 0 ≤ f x) → (∀ x, f x ≤ L) →
      ∫⁻ ω, ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ∂P <
        ENNReal.ofReal ε := by
  obtain ⟨Cb, hCb, hbad⟩ := lintegral_badMass_le P U dens ε₀ Y hY K hK hKU
  obtain ⟨Cv, hCv, hvarB⟩ := hY.coarseVarianceBound K hK hKU
  have hσK := admissible_logRegularization_reference_measure_ne_top P U dens ε₀ Y hY K hK hKU
  set τ : ℕ → ℝ≥0∞ := fun N => ∑' j : ℕ,
    ENNReal.ofReal (Real.exp (-((a - gHi) ^ 2 * (j + N : ℕ) / 16))) with hτdef
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_compatible_mixed_double_root_barrier_tail_sum gHi a hga
  have hcoef : ENNReal.ofReal L * logRegularizationReference U dens K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hσK
  have hbadlim : Tendsto (ENNReal.ofReal L * logRegularizationReference U dens K * τ ·)
      atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hτ (Or.inr hcoef)
    rwa [mul_zero] at h
  have hε3 : 0 < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.mpr (by linarith)
  have hev : ∀ᶠ k₀ : ℕ in atTop, Real.exp (-k₀) ≤ ε₀ ∧ Cb < k₀ ∧
      gHi * Cb ≤ (a - gHi) * k₀ / 2 ∧ Cv + 1 ≤ k₀ ∧
      ENNReal.ofReal L * logRegularizationReference U dens K * τ k₀ < ENNReal.ofReal (ε / 3) := by
    obtain ⟨N, hN⟩ := exists_natural_scale_after_covariance_errors (max Cb Cv + 1) 1 1 1 ε₀
      (by positivity) one_pos one_pos one_pos hY.cutoffPositive
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (gHi * Cb) / (a - gHi))
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop N₂,
      hbadlim.eventually (gt_mem_nhds hε3)] with k₀ hk₀N hk₀N₂ hk₀bad
    have hNk : (N : ℝ) ≤ k₀ := by exact_mod_cast hk₀N
    have hN₂k : (N₂ : ℝ) ≤ k₀ := by exact_mod_cast hk₀N₂
    refine ⟨le_trans (Real.exp_le_exp.mpr (by linarith)) hN.1, ?_, ?_, ?_, hk₀bad⟩
    · have := hN.2.1
      have : Cb ≤ max Cb Cv := le_max_left _ _
      linarith
    · have h := (div_lt_iff₀ (sub_pos.mpr hga)).mp (lt_of_lt_of_le hN₂ hN₂k)
      linarith
    · have := hN.2.1
      have : Cv ≤ max Cb Cv := le_max_right _ _
      linarith
  obtain ⟨k₀, hk₀cut, hk₀C, hk₀gap, hk₀var, hk₀bad⟩ := hev.exists
  obtain ⟨R, hR⟩ := goodMass_L1_uniform_cauchy P U dens ε₀ Y hY K hK hKU gLo gHi a η κ hgLo
    hgLoHi hga ha2 hη hη1 hκ hκ2 hκexp k₀ hk₀cut (by
      intro k hk x hx
      have hkk : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      have h := (abs_le.mp (hvarB k (le_trans (Real.exp_le_exp.mpr (by linarith)) hk₀cut) x hx)).1
      linarith) L hL (ε / 3) (by linarith)
  refine ⟨R, ?_⟩
  intro r s hr hs g hg f hf hf0 hfL
  have hA (t : ℝ) := admissibleGrowingBarrierSet_measurable P U dens ε₀ Y hY a k₀ t
  have hJm (t : ℝ) : Measurable (goodMass P U dens K Y g a k₀ t f) :=
    wickEventMass_measurable P U dens ε₀ Y hY _ g t _ (hA t) f hf
  have hBm (t : ℝ) : Measurable (badMass P U dens K Y g a k₀ t f) :=
    wickEventMass_measurable P U dens ε₀ Y hY _ g t _ (hA t).compl f hf
  have hpt (ω : Ω) : ennDist (chartMass P U dens K Y g r f ω) (chartMass P U dens K Y g s f ω) ≤
      ennDist (goodMass P U dens K Y g a k₀ r f ω) (goodMass P U dens K Y g a k₀ s f ω) +
        (badMass P U dens K Y g a k₀ r f ω + badMass P U dens K Y g a k₀ s f ω) := by
    rw [chartMass_eq_good_add_bad P U dens ε₀ Y hY K g a k₀ r f hf ω,
      chartMass_eq_good_add_bad P U dens ε₀ Y hY K g a k₀ s f hf ω]
    exact (ennDist_add_add_le _ _ _ _).trans (add_le_add le_rfl (ennDist_le_add _ _))
  have hbadr := hbad gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg r L f hf hfL
  have hbads := hbad gLo gHi a hgLo hga k₀ hk₀cut hk₀C hk₀gap g hg s L f hf hfL
  refine lt_of_le_of_lt (lintegral_mono hpt) ?_
  rw [lintegral_add_left (ennDist_measurable (hJm r) (hJm s)), lintegral_add_left (hBm r)]
  refine lt_of_lt_of_eq (b := ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3))) ?_ ?_
  · have hle :=
      add_le_add (hbadr.trans hk₀bad.le) (hbads.trans hk₀bad.le)
    exact ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hle) (hR r s hr hs g hg f hf hf0 hfL) hle
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring

end DOZZ.Assembly

end
