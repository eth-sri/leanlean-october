module

public import HypoellipticAleksandrov.KineticAleksandrov.Interval.KillingCalculus
public import HypoellipticAleksandrov.KineticAleksandrov.Green.Horizon

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Interval
open PDE
open HypoellipticAleksandrov HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped NNReal
open HypoellipticAleksandrov.KineticAleksandrov.Green MeasureTheory Set
open scoped ENNReal

/-- The uniform constant obtained by logarithmic averaging of the killed moment. -/
def killedGreenConstant (A δ k q : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal A * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
    (T ^ (δ - 1) * Real.exp (-k * T))) *
      (ENNReal.ofReal (Real.log 2))⁻¹) ^ (1 / q)

/-- The averaging constant is finite. -/
theorem killedGreenConstant_ne_top {A δ k q : ℝ}
    (hδ : 0 < δ) (hk : 0 < k) (hq : 0 < q) :
    killedGreenConstant A δ k q ≠ ⊤ := by
  unfold killedGreenConstant
  apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (killed_power_moment_finite hδ hk).ne
  · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (Real.log_pos one_lt_two)).ne'

/-- Killed local bounds imply the global norm, with no finite horizon factor. -/
theorem killed_green_norm_bound {d : ℕ} (G : GreenCarrier d → ℝ≥0∞)
    (hGm : Measurable G) (A δ k q : ℝ) (M : ℝ≥0∞) (hq : 0 < q)
    (hslab : ∀ T : ℝ, 0 < T →
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue d ≤
        ENNReal.ofReal A * M ^ q *
          ENNReal.ofReal (T ^ δ * Real.exp (-k * T))) :
    eLpNorm G (ENNReal.ofReal q) (greenLebesgue d) ≤
      killedGreenConstant A δ k q * M := by
  let ν := (greenLebesgue d).withDensity (fun p => G p ^ q)
  have hlog := log_mul_measure_univ_le ν
    (measurable_subtype_coe.comp measurable_fst) (fun p => p.1.2.1)
  have hν : ∀ T : ℝ, 0 < T → ν (slabSet T) ≤
      ENNReal.ofReal A * M ^ q *
        ENNReal.ofReal (T ^ δ * Real.exp (-k * T)) := by
    intro T hT
    dsimp only [ν]
    rw [withDensity_apply _ (measurableSet_slabSet T)]
    exact hslab T hT
  have hint : ENNReal.ofReal (Real.log 2) * ν univ ≤
      (ENNReal.ofReal A * M ^ q) * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T))) := by
    refine hlog.trans ?_
    rw [← lintegral_inv_killed_power]
    refine setLIntegral_mono' measurableSet_Ioi fun T hT => ?_
    exact mul_le_mul_right (hν T hT) _
  have hL0 :=
    (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
  have hbound := (ENNReal.mul_le_iff_le_inv hL0 ENNReal.ofReal_ne_top).mp hint
  have hp0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
    hGm.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  simp only [enorm_eq_self]
  have hmass : (∫⁻ p, G p ^ q ∂greenLebesgue d) = ν univ := by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hmass]
  refine (ENNReal.rpow_le_rpow hbound (by positivity : 0 ≤ 1 / q)).trans (le_of_eq ?_)
  unfold killedGreenConstant
  rw [show (ENNReal.ofReal (Real.log 2))⁻¹ *
      ((ENNReal.ofReal A * M ^ q) * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T)))) =
      (ENNReal.ofReal A * (∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal
        (T ^ (δ - 1) * Real.exp (-k * T))) *
        (ENNReal.ofReal (Real.log 2))⁻¹) * M ^ q by ring]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Reconstruction arithmetic retains the killing factor raised to `q-1`. -/
theorem killed_slab_arith (a b : ℝ≥0) (M : ℝ≥0∞) {T k q : ℝ}
    (hT : 0 < T) (hq : 1 < q) (hq2 : q < 2) :
    ((a : ℝ≥0∞) * M * ENNReal.ofReal
        (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2) * Real.exp (-k * T))) ^ (q - 1) *
      ((b : ℝ≥0∞) * M * ENNReal.ofReal (T ^ slabBeta 1 (slabQ1 1 q))) =
    ((a ^ (q - 1) * b : ℝ≥0) : ℝ≥0∞) * M ^ q *
      ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-(k * (q - 1)) * T)) := by
  have hqd : q < 1 + 1 / ((1 : ℕ) : ℝ) := by norm_num; exact hq2
  have he := slab_exponent (d := 1) hq hqd
  norm_num only [Nat.cast_one, mul_one] at he
  have he' : (q - 1) * (slabBeta 1 (slabGamma 1 q) - 3 / 2) +
      slabBeta 1 (slabQ1 1 q) = 3 - 2 * q := by linarith
  have hq0 : 0 ≤ q - 1 := by linarith
  let X := (a : ℝ≥0∞) * M *
    ENNReal.ofReal (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2))
  let Y := (b : ℝ≥0∞) * M * ENNReal.ofReal (T ^ slabBeta 1 (slabQ1 1 q))
  let E := ENNReal.ofReal (Real.exp (-k * T))
  calc
    _ = (X * E) ^ (q - 1) * Y := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      congr 2
      ring
    _ = (X ^ (q - 1) * Y) * E ^ (q - 1) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
      ring
    _ = _ := by
      rw [slab_arith a b M hT hq he', ENNReal.ofReal_rpow_of_nonneg
        (Real.exp_pos _).le hq0, ← Real.exp_mul,
        ENNReal.ofReal_mul (Real.rpow_nonneg hT.le _)]
      rw [show -k * T * (q - 1) = -(k * (q - 1)) * T by ring]
      ring

/-- The shared reconstruction proof with the interval killing height estimate. -/
theorem killed_slab_reconstruction {Ω : Set (Vec 1)} {γ : ℝ → Vec 1}
    (C : ℝ → ℝ≥0) (k : ℝ) (K : MovingFiberKernel Ω γ) (σ : ℝ)
    (μ : Measure (EvolutionState Ω γ σ)) [IsFiniteMeasure μ]
    (Γ : Measure (GreenCarrier 1)) (hΓ : IsGreenMeasure K σ ⊤ μ Γ)
    {q T : ℝ} (hq : 1 < q) (hq2 : q < 2) (hT : 0 < T)
    (g : SlabBase 1 → ℝ≥0∞) (hgm : Measurable g)
    (hgmarg : (slabMeasure 1 T Γ).fst = (slabBase 1 T).withDensity g)
    (hgnorm : ∀ r : ℝ, 1 ≤ r → r ≤ slabGamma0 1 →
      eLpNorm g (ENNReal.ofReal r) (slabBase 1 T) ≤
      (C r : ℝ≥0∞) * μ univ * ENNReal.ofReal (T ^ slabBeta 1 r))
    (f : Vec 1 → SlabBase 1 → ℂ)
    (hf : ∀ ξ, Integrable (f ξ) (slabBase 1 T) ∧
      ∀ E : Set (SlabBase 1), MeasurableSet E → ∫ y in E, f ξ y ∂slabBase 1 T =
        ∫ p in {p : GreenCarrier 1 | (p.1, p.2.1) ∈ E ∧ T < p.1.1 ∧ p.1.1 < 2 * T},
          Complex.exp (-((vecDot ξ p.2.2 : ℝ) * Complex.I)) ∂Γ)
    (hheight : ENNReal.ofReal ((2 * Real.pi)⁻¹) *
      ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal (slabGamma 1 q)) (slabBase 1 T) ≤
      (C (slabGamma 1 q) : ℝ≥0∞) * μ univ * ENNReal.ofReal
        (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2) * Real.exp (-k * T))) :
    ∃ G : GreenCarrier 1 → ℝ≥0∞, Measurable G ∧
      Γ.restrict (slabSet T) = ((greenLebesgue 1).restrict (slabSet T)).withDensity G ∧
      ∫⁻ p in slabSet T, G p ^ q ∂greenLebesgue 1 ≤
        (slabConstant 1 q C : ℝ≥0∞) * μ univ ^ q *
          ENNReal.ofReal (T ^ (3 - 2 * q) * Real.exp (-(k * (q - 1)) * T)) := by
  have hqd : q < 1 + 1 / ((1 : ℕ) : ℝ) := by norm_num; exact hq2
  have hq0 : 0 ≤ q - 1 := by linarith
  obtain ⟨hqγ, hγ0⟩ := slab_q_lt_gamma (d := 1) hq hqd
  obtain ⟨hq1a, hq1b⟩ := slab_q1_bounds (d := 1) hq hqd
  have hγ1 := (slab_gamma_one_lt (d := 1) hq hqd).le
  have hMfin : μ univ < ⊤ := measure_lt_top μ _
  have : IsFiniteMeasure (slabMeasure 1 T Γ) := ⟨by
    rw [slabMeasure_univ]
    exact (green_slab_le K σ μ Γ hΓ hT).trans_lt
      (ENNReal.mul_lt_top hMfin ENNReal.ofReal_lt_top)⟩
  have hgn := hgnorm (slabQ1 1 q) hq1a hq1b
  have hgL :=
    hgn.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
      ENNReal.ofReal_lt_top)
  have hH : ENNReal.ofReal (((2 * Real.pi) ^ 1)⁻¹) *
      ∫⁻ ξ, eLpNorm (f ξ) (ENNReal.ofReal (slabGamma 1 q)) (slabBase 1 T) < ⊤ := by
    simpa only [pow_one] using hheight.trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hMfin)
        ENNReal.ofReal_lt_top)
  obtain ⟨G', hG'm, hΓG', hbd, -⟩ := Reconstruction.reconstruction (m := slabBase 1 T)
    (slabMeasure 1 T Γ) hgm.aemeasurable hgmarg hq hqγ (slab_hq₁ (d := 1) hq hqd) hgL f
    (fun ξ => ⟨(hf ξ).1, slabMeasure_fourier T Γ ξ (f ξ) (hf ξ).2⟩) hH
  refine ⟨fun p => G' (slabRegroup 1 p), hG'm.comp (slabRegroup 1).measurable,
    eq_withDensity_of_map_eq (slabRegroup 1) (measurePreserving_slabRegroup 1 T) hΓG', ?_⟩
  calc ∫⁻ p in slabSet T, G' (slabRegroup 1 p) ^ q ∂greenLebesgue 1
      = ∫⁻ y, G' y ^ q ∂((slabBase 1 T).prod volume) :=
        (measurePreserving_slabRegroup 1 T).lintegral_comp_emb
          (slabRegroup 1).measurableEmbedding (fun y => G' y ^ q)
    _ ≤ _ := hbd
    _ ≤ ((C (slabGamma 1 q) : ℝ≥0∞) * μ univ * ENNReal.ofReal
          (T ^ (slabBeta 1 (slabGamma 1 q) - 3 / 2) * Real.exp (-k * T))) ^ (q - 1) *
        ((C (slabQ1 1 q) : ℝ≥0∞) * μ univ *
          ENNReal.ofReal (T ^ slabBeta 1 (slabQ1 1 q))) := by
        apply mul_le_mul' (ENNReal.rpow_le_rpow _ hq0) hgn
        simpa only [pow_one] using hheight
    _ = _ := killed_slab_arith _ _ _ hT hq hq2

end HypoellipticAleksandrov.KineticAleksandrov.Interval
