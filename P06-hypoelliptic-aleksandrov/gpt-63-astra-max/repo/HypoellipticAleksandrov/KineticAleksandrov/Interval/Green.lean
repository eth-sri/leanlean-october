module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.Slab
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Integrating killed slab bounds over all positive times -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Interval

open Set MeasureTheory
open HypoellipticAleksandrov.KineticAleksandrov.Green
open scoped ENNReal

/-- The inverse-time weight combines with the killed slab power exactly. -/
theorem lintegral_inv_killed_power (δ k : ℝ) A :
    (∫⁻ T in Ioi 0, ENNReal.ofReal T⁻¹ *
      (A * ENNReal.ofReal (T ^ δ * Real.exp (-k * T)))) =
    A * ∫⁻ T in Ioi 0, ENNReal.ofReal
      (T ^ (δ - 1) * Real.exp (-k * T)) := by
  have hm : Measurable (fun T => ENNReal.ofReal
      (T ^ (δ - 1) * Real.exp (-k * T))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const _).mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id)))
  rw [← lintegral_const_mul A hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have ht : T ^ (δ - 1) = T⁻¹ * T ^ δ := by
    rw [Real.rpow_sub hT, Real.rpow_one]
    field_simp
  rw [ht, ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hT.le)
    (Real.rpow_nonneg hT.le _)), ENNReal.ofReal_mul (inv_nonneg.mpr hT.le),
    ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
  ring

/-- Logarithmic averaging over all positive times, obtained by increasing finite horizons. -/
theorem log_mul_measure_univ_le {X} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] {h} (hh : Measurable h)
    (hpos : ∀ x, 0 < h x) :
    ENNReal.ofReal (Real.log 2) * ν univ ≤
      ∫⁻ T in Ioi 0, ENNReal.ofReal T⁻¹ * ν {x | T < h x ∧ h x < 2 * T} := by
  have hm : Monotone ({x | h x < ·}) := by
    intro S R hSR x hx
    exact hx.trans_le hSR
  have hu : (⋃ S : ℝ, {x | h x < S}) = univ := by
    ext x
    simp
    exact ⟨h x + 1, by linarith⟩
  rw [← hu, hm.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun S => (log_mul_measure_le ν hh hpos S).trans ?_
  exact lintegral_mono_set (fun T hT => hT.1)

/-! # Uniform infinite-horizon norm from killed slab estimates -/

/-- The uniform constant obtained by logarithmic averaging of the killed moment. -/
def killedGreenConstant (A δ k q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal A * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
    (T ^ (δ - 1) * Real.exp (-k * T))) *
      (ENNReal.ofReal (Real.log 2))⁻¹) ^ (1 / q)

/-- Killed local bounds imply the global norm, with no finite horizon factor. -/
theorem killed_green_norm_bound {d} G
    (hGm : Measurable G) A δ k q M (hq : 0 < q)
    (hslab : ∀ T, 0 < T →
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
        ENNReal.ofReal A * M ^ q *
          ENNReal.ofReal (T ^ δ * Real.exp (-k * T))) :
    eLpNorm G (ENNReal.ofReal q) (greenLebesgue d) ≤
      killedGreenConstant A δ k q * M := by
  let ν := (greenLebesgue d).withDensity (G · ^ q)
  have hν : ∀ T, 0 < T → ν (slabSet T) ≤
      ENNReal.ofReal A * M ^ q *
        ENNReal.ofReal (T ^ δ * Real.exp (-k * T)) := by
    intro T hT
    dsimp only [ν]
    rw [withDensity_apply _ (measurableSet_slabSet T)]
    exact hslab T hT
  have hint : ENNReal.ofReal (Real.log 2) * ν univ ≤
      ENNReal.ofReal A * M ^ q * (∫⁻ T in Ioi 0, ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T))) := by
    refine (log_mul_measure_univ_le ν
      (measurable_subtype_coe.comp measurable_fst) (fun p => p.1.2.1)).trans ?_
    rw [← lintegral_inv_killed_power]
    refine setLIntegral_mono' measurableSet_Ioi fun T hT => ?_
    bound
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
    hGm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]
  have hmass : (∫⁻ p, G p ^ q ∂greenLebesgue d) = ν univ := by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hmass]
  refine (ENNReal.rpow_le_rpow
    ((ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne' ENNReal.ofReal_ne_top).mp hint) (by positivity : 0 ≤ 1 / q)).trans (le_of_eq ?_)
  unfold killedGreenConstant
  rw [show (ENNReal.ofReal (Real.log 2))⁻¹ *
      (ENNReal.ofReal A * M ^ q * (∫⁻ T in Ioi 0, ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T)))) =
      ENNReal.ofReal A * (∫⁻ T in Ioi 0, ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T))) *
        (ENNReal.ofReal (Real.log 2))⁻¹ * M ^ q by ring]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

open HypoellipticAleksandrov
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay
open scoped NNReal

/-! # The interval infinite-horizon Green theorem

Killed slab densities are glued and logarithmically averaged over all positive times.
Constants depend only on the structural parameters, interval length and exponent.
-/

/-! # Finite mass of the infinite-horizon interval Green measure

The proved killing estimate is integrated in elapsed Lebesgue time. The resulting
constant is uniform in the initial time, coefficient derivatives and interval position.
-/

/-- Infinite-horizon interval Green mass is uniformly finite. -/
theorem interval_green_finite_mass
    lam Lam m Lb length (hlam : 0 < lam) (hlength : 0 < length) :
    ∃ C, 0 < C ∧
      ∀ a c (_hac : a < c) B b,
      SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
      ∀ hJ
      S
      K,
      RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
        (zIndependentCoefficient B) b S K →
      c - a = length → ∀ σ
      μ
      [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)),
      IsGreenMeasure K σ ⊤ μ Γ → Γ univ ≤ ENNReal.ofReal C * μ univ ∧ Γ univ < ⊤ := by
  obtain ⟨C, k, hC, hk, hmass⟩ :=
    interval_mass_decay lam Lam m Lb length hlam hlength
  refine ⟨C * k⁻¹, mul_pos hC (inv_pos.mpr hk), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ
  have hpoint : ∀ p
      (t : ElapsedTime ⊤), K.master (elapsedQuery σ p t) univ ≤
      ENNReal.ofReal (C * Real.exp (-k * t.1)) := by
    intro p t
    have hm := hmass a c hac B b hs hJ S K hr hlen σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) ⟨p.1.1, by
        simpa using p.2.1⟩
    unfold Measure.real at hm
    rw [interval_parabolic_mass_eq_master hJ K B ((interval_evolution_clauses hac B b hs hJ S K hr).2.1) σ (σ + t.1)
      (le_add_of_nonneg_right t.2.1.le) p.1.1 p.1.2 p.2.1] at hm
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (K.mass_le_one _))]
    apply ENNReal.ofReal_le_ofReal
    simpa [movingQuery, elapsedQuery] using hm
  have hbound : Γ univ ≤ ENNReal.ofReal (C * k⁻¹) * μ univ := by
    rw [← lintegral_one, hΓ _ measurable_const]
    simp only [lintegral_one]
    calc
      _ ≤ ∫⁻ _p, ∫⁻ t : ElapsedTime ⊤,
          ENNReal.ofReal (C * Real.exp (-k * t.1)) ∂elapsedVolume ⊤ ∂μ :=
        lintegral_mono fun p => lintegral_mono (hpoint p)
      _ = _ := by
        simp_rw [ENNReal.ofReal_mul hC.le]
        rw [lintegral_const_mul _ (by fun_prop), show (∫⁻ t : ElapsedTime ⊤, ENNReal.ofReal (Real.exp (-k * t.1)) ∂elapsedVolume ⊤) = ENNReal.ofReal k⁻¹ from by
            rw [lintegral_elapsed_top (fun t => ENNReal.ofReal (Real.exp (-k * t)))]
            rw [← ofReal_integral_eq_lintegral_ofReal
              (integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0)
              (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)]
            congr 1
            rw [integral_exp_mul_Ioi (neg_neg_of_pos hk) 0]
            simp,
          lintegral_const]
  exact ⟨hbound, hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))⟩

/-! # The interval infinite-horizon Green theorem

Killed slab densities are glued and logarithmically averaged over all positive times.
Constants depend only on the structural parameters, interval length and exponent.
-/

/-- The interval Green theorem: uniform density norm and finite infinite-horizon mass. -/
theorem interval_green_density
    lam Lam m Lb length (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) (hlength : 0 < length)
    q (hq : 1 < q) (hq2 : q < 3 / 2) :
    ∃ C, 0 < C ∧
    ∀ a c (_hac : a < c) B b,
    SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b →
    ∀ hJ
      S
      K,
    RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ
      (zIndependentCoefficient B) b S K →
    c - a = length → ∀ σ,
    ∀ μ
    [IsFiniteMeasure μ] (Γ : Measure (GreenCarrier 1)), IsGreenMeasure K σ ⊤ μ Γ →
    ∃ G, Measurable G ∧
      Γ = (greenLebesgue 1).withDensity G ∧
      eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C * μ univ ∧
      Γ univ < ⊤ := by
  obtain ⟨A, k, _hA, _hk, hslab⟩ := interval_slab_density
    lam Lam m Lb length hlam hlamLam hm hmLb hlength q hq (by linarith)
  let N := killedGreenConstant A (3 - 2 * q) k q
  have hN : N ≠ ⊤ := by
    let δ := 3 - 2 * q
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (show (∫⁻ T in Ioi 0, ENNReal.ofReal (T ^ (δ - 1) * Real.exp (-k * T))) < ⊤ from by
          have hi : IntegrableOn (fun T => T ^ (δ - 1) * Real.exp (-k * T)) (Ioi 0) := by
            simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
              (p := 1) (s := δ - 1) (by linarith) (by norm_num) _hk
          rw [← ofReal_integral_eq_lintegral_ofReal hi]
          · exact ENNReal.ofReal_lt_top
          · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with T hT
            exact mul_nonneg (Real.rpow_nonneg hT.le _) (Real.exp_pos _).le).ne
    · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
        (Real.log_pos one_lt_two)).ne'
  let C := N.toReal + 1
  have hnorm : ∀ a c (_hac : a < c) B b, SourceSetting lam Lam m Lb (PDE.oneDimensionalAxisBox a c) B b → ∀ hJ S K, RealizesTerminalEvolution (PDE.oneDimensionalAxisBox a c) stationary hJ (zIndependentCoefficient B) b S K → c - a = length → ∀ σ, ∀ μ [IsFiniteMeasure μ] Γ, IsGreenMeasure K σ ⊤ μ Γ → ∃ G, Measurable G ∧ Γ = (greenLebesgue 1).withDensity G ∧ eLpNorm G (ENNReal.ofReal q) (greenLebesgue 1) ≤ ENNReal.ofReal C * μ univ := by
    intro a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ
    have hloc : ∀ T, ∃ G, 0 < T →
        Measurable G ∧
        Γ.restrict (slabSet T) = ((greenLebesgue 1).restrict (slabSet T)).withDensity G ∧
        ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤
          ENNReal.ofReal A * μ univ ^ q *
            ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-k * T)) := by
      grind
    choose Gl hGl using hloc
    obtain ⟨G, hGm, hGE, hGae⟩ := exists_global_density K σ μ Γ hΓ Gl
      (fun T hT => (hGl T hT).1) (fun T hT => (hGl T hT).2.1)
    refine ⟨G, hGm, hGE, ?_⟩
    have hbd := killed_green_norm_bound G hGm A (3 - 2 * q) k q (μ univ) (by linarith) (by
      intro T hT
      calc ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1
          = ∫⁻ p in slabSet T, Gl T p ^ q ∂greenLebesgue 1 := by
            refine lintegral_congr_ae ?_
            filter_upwards [hGae T hT] with p hp
            rw [hp]
        _ ≤ _ := (hGl T hT).2.2)
    apply hbd.trans
    apply mul_le_mul' ?_ le_rfl
    calc N = ENNReal.ofReal N.toReal := (ENNReal.ofReal_toReal hN).symm
      _ ≤ ENNReal.ofReal (N.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨_Cm, _hCm, hmass⟩ := interval_green_finite_mass
    lam Lam m Lb length hlam hlength
  refine ⟨C, (by positivity), ?_⟩
  intro a c hac B b hs hJ S K hr hlen σ μ _ Γ hΓ
  obtain ⟨G, hGm, hGE, hGn⟩ := hnorm a c hac B b hs hJ S K hr hlen σ μ Γ hΓ
  exact ⟨G, hGm, hGE, hGn, (hmass a c hac B b hs hJ S K hr hlen σ μ Γ hΓ).2⟩

end HypoellipticAleksandrov.KineticAleksandrov.Interval
