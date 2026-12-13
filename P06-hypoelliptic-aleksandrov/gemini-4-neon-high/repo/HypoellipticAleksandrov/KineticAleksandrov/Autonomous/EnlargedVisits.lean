module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PoleDensityGeometry
public import HypoellipticAleksandrov.KineticAleksandrov.TheoremA.SmoothEstimateDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Real
open MeasureTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)

section
open HypoellipticAleksandrov SectionTwo TheoremA Evolution Green
open scoped ENNReal NNReal
/-- Extend a native Green density to the actual physical clock space by zero at nonpositive
  times. -/
def poleDensityExtend (G : GreenCarrier 1 → ℝ≥0∞) : Point → ℝ≥0∞ :=
  Function.extend (elapsedPhysicalPoint 0) G (fun _ => 0)

/-- Zero extension through the actual elapsed embedding is Borel. -/
theorem poleDensityExtend_measurable {G : GreenCarrier 1 → ℝ≥0∞} (hG : Measurable G) :
    Measurable (poleDensityExtend G) :=
  poleDensityElapsed_measurableEmbedding.measurable_extend hG measurable_const

section
variable (G : GreenCarrier 1 → ℝ≥0∞)

/-- The extension equals the native density at every genuine elapsed point. -/
theorem poleDensityExtend_apply (q : GreenCarrier 1) :
    poleDensityExtend G (elapsedPhysicalPoint 0 q) = G q :=
  poleDensityElapsed_measurableEmbedding.injective.extend_apply _ _ _

/-- The physical zero extension has support only at strictly positive physical clock times. -/
theorem poleDensityExtend_support :
    Function.support (poleDensityExtend G) ⊆ {p : Point | 0 < p.time} := by
  intro p hp
  by_contra ht
  apply hp
  exact Function.extend_apply' _ _ _ (fun h => ht (poleDensityElapsed_range ▸ h))

end

section
variable {G : GreenCarrier 1 → ℝ≥0∞} (hG : Measurable G)
include hG

/-- Exact zero extension preserves the full ambient physical Lebesgue norm. -/
theorem poleDensityExtend_eLpNorm
    (q : ℝ≥0∞) :
    eLpNorm (poleDensityExtend G) q (volume : Measure Point) =
      eLpNorm G q (greenLebesgue 1) := by
  have hr := eLpNorm_restrict_eq_of_support_subset (μ := (volume : Measure Point)) (p := q)
    (poleDensityExtend_measurable hG).aestronglyMeasurable (poleDensityExtend_support G)
  have hm := poleDensityElapsed_measurableEmbedding.eLpNorm_map_measure
    (μ := greenLebesgue 1) (g := poleDensityExtend G) (p := q)
  have heq :=
    funext (poleDensityExtend_apply G)
  exact hr.symm.trans ((congrArg (fun μ : Measure Point =>
    eLpNorm (poleDensityExtend G) q μ) poleDensityElapsed_map_volume).symm.trans
      (hm.trans (congrArg (fun f : GreenCarrier 1 → ℝ≥0∞ =>
        eLpNorm f q (greenLebesgue 1)) heq)))

/-- Mapping a native density through the actual elapsed embedding yields its physical extension. -/
theorem poleDensityExtend_map_withDensity :
    ((greenLebesgue 1).withDensity G).map (elapsedPhysicalPoint 0) =
      (volume : Measure Point).withDensity (poleDensityExtend G) := by
  have hmap : ((greenLebesgue 1).withDensity G).map (elapsedPhysicalPoint 0) =
      ((greenLebesgue 1).map (elapsedPhysicalPoint 0)).withDensity (poleDensityExtend G) := by
    apply Measure.ext
    intro S hS
    rw [poleDensityElapsed_measurableEmbedding.map_apply,
      withDensity_apply _ (poleDensityElapsed_measurableEmbedding.measurable hS),
      withDensity_apply _ hS,
      setLIntegral_map hS (poleDensityExtend_measurable hG)
        poleDensityElapsed_measurableEmbedding.measurable]
    apply lintegral_congr
    intro q
    exact (poleDensityExtend_apply G q).symm
  have hres : ((volume : Measure Point).restrict {p | 0 < p.time}).withDensity
      (poleDensityExtend G) = volume.withDensity (poleDensityExtend G) := by
    apply Measure.ext
    intro S hS
    rw [withDensity_apply _ hS, withDensity_apply _ hS,
      Measure.restrict_restrict hS]
    rw [← lintegral_indicator hS, ← lintegral_indicator
      (hS.inter (isOpen_lt continuous_const continuous_time).measurableSet)]
    have hi : (S ∩ {p : Point | 0 < p.time}).indicator (poleDensityExtend G) =
        S.indicator (poleDensityExtend G) := by
      funext p
      by_cases hp : p ∈ S
      · by_cases ht : 0 < p.time
        · rw [indicator_of_mem (show p ∈ S ∩ {p : Point | 0 < p.time}
            from ⟨hp, ht⟩), indicator_of_mem hp]
        · have hz : poleDensityExtend G p = 0 := by
            by_contra hn
            exact ht (poleDensityExtend_support G hn)
          simp [hp, ht, hz]
      · simp [hp]
    exact congrArg (fun f : Point → ℝ≥0∞ => ∫⁻ p, f p ∂volume) hi

  exact hmap.trans ((congrArg (fun μ : Measure Point => μ.withDensity (poleDensityExtend G))
    poleDensityElapsed_map_volume).trans hres)

end

/-- The actual normalized physical Green has a uniformly bounded measurable real density.
Only ellipticity and the exponent enter the constant; the three classical inputs are explicit. -/
theorem clockGreen_real_density
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active), ∃ F : Point → ℝ,
      Measurable F ∧ (∀ p, 0 ≤ F p) ∧
      clockGreen hH hLE hlam hLam A c e he = volume.withDensity (fun p => ENNReal.ofReal (F p)) ∧
      eLpNorm F (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hc⟩ := clockNativeGreen_density hH hLE hlam hLam q hq hq2
  refine ⟨C, hC, ?_⟩
  intro A c e he
  obtain ⟨G, hm, hd, hn, -⟩ := hc A c e he
  have hphysical :=
    (congrArg (fun μ : Measure (GreenCarrier 1) => μ.map (elapsedPhysicalPoint 0)) hd).trans
      (poleDensityExtend_map_withDensity hm)
  have hnorm := (poleDensityExtend_eLpNorm hm _).le.trans hn
  obtain ⟨F, hFm, hFn, hFd, hFN, hFLp⟩ := real_density_of_eLpNorm_bound volume
    (clockGreen hH hLE hlam hLam A c e he) (poleDensityExtend G)
    (poleDensityExtend_measurable hm) hphysical q C (by linarith) hC.le hnorm
  refine ⟨F, hFm, hFn, hFd, ?_⟩
  exact (ENNReal.ofReal_toReal hFLp.eLpNorm_ne_top).symm.le.trans
    (ENNReal.ofReal_le_ofReal hFN)
end

section
open HypoellipticAleksandrov
open scoped ENNReal NNReal
/-- The inverse clock pulls a physical Lebesgue density back using the literal Jacobian map. -/
theorem poleDensity_clock_map_withDensity (c : Clock) (e : Point) (F : Point → ℝ)
    (hF : Measurable F) :
    ((volume : Measure Point).withDensity (fun p => ENNReal.ofReal (F p))).map (c.inverse e) =
      ((volume : Measure Point).map (c.inverse e)).withDensity
        (fun p => ENNReal.ofReal (F (c.map e p))) := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (c.continuous_inverse e).measurable hS,
    withDensity_apply _ ((c.continuous_inverse e).measurable hS), withDensity_apply _ hS]
  have hm := setLIntegral_map (μ := (volume : Measure Point))
    (f := fun p => ENNReal.ofReal (F (c.map e p))) hS
    (hF.comp (c.continuous_map e).measurable).ennreal_ofReal
    (c.continuous_inverse e).measurable
  refine (lintegral_congr (fun p => ?_)).trans hm.symm
  exact congrArg (fun q : Point => ENNReal.ofReal (F q)) (c.map_inverse e p).symm

section
variable (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active)

/-- Inverse mapping the actual pushforward recovers the original weighted physical Green. -/
theorem clock_weightedGreen_inverse :
    (stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|) =
      ENNReal.ofReal (|c.vbar| * c.r ^ 2) •
        (clockGreen hH hLE hlam hLam A c e he).map (c.inverse e) := by
  have h := congrArg (fun μ : Measure Point => μ.map (c.inverse e))
    (clock_green_pushforward hH hLE hlam hLam A c e he)
  have hi (μ : Measure Point) : (μ.map (c.map e)).map (c.inverse e) = μ := by
    rw [Measure.map_map (c.continuous_inverse e).measurable (c.continuous_map e).measurable]
    have heq : c.inverse e ∘ c.map e = id := funext (c.inverse_map e)
    rw [heq, Measure.map_id]
  exact (hi _).symm.trans (h.trans (Measure.map_smul _ (c.continuous_inverse
    e).measurable.aemeasurable))

/-- A proved real normalized density yields the exact weighted physical density with the clock
Jacobian factor; no density bridge is assumed. -/
theorem clock_weightedGreen_density
    (F : Point → ℝ) (hF : Measurable F) (_hFn : ∀ p, 0 ≤ F p)
    (hFd : clockGreen hH hLE hlam hLam A c e he =
      volume.withDensity (fun p => ENNReal.ofReal (F p))) :
    (stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      ⟨e, WithTop.coe_lt_top _, he⟩).withDensity (fun p => ENNReal.ofReal |p.velocity 0|) =
      volume.withDensity (fun p => ENNReal.ofReal
        ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) := by
  have hD : 0 ≤ |c.vbar| * c.r ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hr : 0 ≤ (c.r ^ 6)⁻¹ := inv_nonneg.mpr (pow_nonneg c.positive.le _)
  have hmap := poleDensity_clock_map_withDensity c e F hF
  have hm := c.map_inverse_volume e
  have hfull := clock_weightedGreen_inverse hH hLE hlam hLam A c e he
  have heq := congrArg (fun μ : Measure Point =>
    ENNReal.ofReal (|c.vbar| * c.r ^ 2) • μ.map (c.inverse e)) hFd
  refine hfull.trans (heq.trans ?_)
  rw [hmap, hm, withDensity_smul_measure, smul_smul]
  have hx := withDensity_smul' (μ := (volume : Measure Point))
    (ENNReal.ofReal (|c.vbar| * c.r ^ 2) * ENNReal.ofReal ((c.r ^ 6)⁻¹))
    (fun p => ENNReal.ofReal (F (c.map e p)))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  refine hx.symm.trans ?_
  apply congrArg (fun g : Point → ℝ≥0∞ => volume.withDensity g)
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ((ENNReal.ofReal_mul (mul_nonneg hD hr)).trans
    (congrArg (fun x : ℝ≥0∞ => x * ENNReal.ofReal (F (c.map e p)))
      (ENNReal.ofReal_mul hD))).symm

end

section
variable (c : Clock)
include c

/-- The inverse velocity weight is masked to the actual physical active interval. -/
def poleInverseVelocity (p : Point) : ℝ :=
  by
    classical
    exact if p.velocity 0 ∈ c.active then 1 / |p.velocity 0| else 0

/-- The masked inverse velocity weight is Borel. -/
theorem poleInverseVelocity_measurable : Measurable (poleInverseVelocity c) := by
  classical
  unfold poleInverseVelocity
  exact Measurable.ite (isOpen_Ioo.preimage ((continuous_apply 0).comp
    continuous_velocity)).measurableSet
    (measurable_const.div (((continuous_apply 0).comp continuous_velocity).abs.measurable))
    measurable_const

/-- The masked inverse weight is everywhere nonnegative. -/
theorem poleInverseVelocity_nonneg (p : Point) : 0 ≤ poleInverseVelocity c p := by
  unfold poleInverseVelocity
  split
  · exact div_nonneg zero_le_one (abs_nonneg _)
  · exact le_rfl

/-- The active strip bounds the inverse velocity uniformly by twice the inverse centre speed. -/
theorem poleInverseVelocity_le (p : Point) :
    poleInverseVelocity c p ≤ 2 / |c.vbar| := by
  have hc := abs_pos.mpr c.nonzero
  unfold poleInverseVelocity
  split
  next hp =>
    have hb := (c.active_abs_bounds hp).1
    have hv : 0 < |p.velocity 0| := lt_of_lt_of_le (by linarith) hb
    apply (div_le_div_iff₀ hv hc).mpr
    nlinarith
  next => exact div_nonneg (by norm_num) hc.le

/-- The literal physical pole density obtained by removing the velocity weight. -/
def polePhysicalDensity (e : Point) (F : Point → ℝ) (p : Point) : ℝ :=
  ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p)) * poleInverseVelocity c p

/-- The physical density formula is Borel. -/
theorem polePhysicalDensity_measurable (e : Point) (F : Point → ℝ)
    (hF : Measurable F) : Measurable (polePhysicalDensity c e F) :=
  (measurable_const.mul (hF.comp (c.continuous_map e).measurable)).mul
    (poleInverseVelocity_measurable c)

/-- The physical density formula is nonnegative when the normalized density is nonnegative. -/
theorem polePhysicalDensity_nonneg (e : Point) (F : Point → ℝ)
    (hF : ∀ p, 0 ≤ F p) (p : Point) : 0 ≤ polePhysicalDensity c e F p := by
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg c.positive.le _)))
    (hF _)) (poleInverseVelocity_nonneg c p)

end

/-- The actual physical Green has exactly the density computed from the actual normalized one. -/
theorem clock_physical_green_density
    (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active)
    (F : Point → ℝ) (hF : Measurable F) (hFn : ∀ p, 0 ≤ F p)
    (hFd : clockGreen hH hLE hlam hLam A c e he =
      volume.withDensity (fun p => ENNReal.ofReal (F p))) :
    stripGreen hH hLE hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩ =
      volume.withDensity (fun p => ENNReal.ofReal (polePhysicalDensity c e F p)) := by
  let μ := stripGreen hH hLE hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩
  have hi : (μ.withDensity (fun p => ENNReal.ofReal |p.velocity 0|)).withDensity
      (fun p => ENNReal.ofReal (poleInverseVelocity c p)) = μ := by
    rw [← withDensity_mul μ clock_velocity_weight_measurable
      (poleInverseVelocity_measurable c).ennreal_ofReal]
    have hh : ((fun p => ENNReal.ofReal |p.velocity 0|) *
        fun p => ENNReal.ofReal (poleInverseVelocity c p)) =ᵐ[μ] 1 := by
      filter_upwards [stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
        ⟨e, WithTop.coe_lt_top _, he⟩] with p hp
      have hc := abs_pos.mpr c.nonzero
      have hv : 0 < |p.velocity 0| := lt_of_lt_of_le (by linarith) (c.active_abs_bounds hp.2).1
      have hpactive : p.velocity 0 ∈ c.active := hp.2
      change ENNReal.ofReal |p.velocity 0| * ENNReal.ofReal (poleInverseVelocity c p) = 1
      rw [poleInverseVelocity, ite_eq_left hpactive, ← ENNReal.ofReal_mul (abs_nonneg _),
        mul_one_div_cancel hv.ne', ENNReal.ofReal_one]
    exact (withDensity_congr_ae hh).trans withDensity_one
  have hw := clock_weightedGreen_density hH hLE hlam hLam A c e he F hF hFn hFd
  have hm : Measurable (fun p => ENNReal.ofReal
      ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) := (measurable_const.mul (hF.comp
        (c.continuous_map e).measurable)).ennreal_ofReal
  have hp := withDensity_mul (volume : Measure Point) hm
    (poleInverseVelocity_measurable c).ennreal_ofReal
  have hg : ((fun p => ENNReal.ofReal
      ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ * F (c.map e p))) *
      fun p => ENNReal.ofReal (poleInverseVelocity c p)) =
      fun p => ENNReal.ofReal (polePhysicalDensity c e F p) := by
    funext p
    exact (ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
      (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (inv_nonneg.mpr (pow_nonneg c.positive.le _)))
      (hFn _))).symm
  exact hi.symm.trans ((congrArg (fun ν : Measure Point => ν.withDensity
    (fun p => ENNReal.ofReal (poleInverseVelocity c p))) hw).trans
      (hp.symm.trans (congrArg (fun g : Point → ℝ≥0∞ => volume.withDensity g) hg)))

section
variable (c : Clock) (e : Point) (F : Point → ℝ)

/-- The clock pullback changes a full physical Lebesgue norm by the exact volume factor. -/
theorem poleDensity_clock_eLpNorm
    (hF : Measurable F) (q : ℝ) (hq : 0 < q) :
    eLpNorm (F ∘ c.map e) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (c.r ^ (6 / q : ℝ)) * eLpNorm F (ENNReal.ofReal q) volume := by
  have hm := eLpNorm_map_measure (μ := (volume : Measure Point))
    (p := ENNReal.ofReal q) hF.aestronglyMeasurable (c.continuous_map e).measurable.aemeasurable
  have hc := congrArg (fun μ : Measure Point => eLpNorm F (ENNReal.ofReal q) μ) (c.map_volume e)
  have hs := eLpNorm_smul_measure_of_ne_zero_of_ne_top (μ := (volume : Measure Point))
    (f := F) (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal (c.r ^ 6))
  refine hm.symm.trans (hc.trans (hs.trans ?_))
  rw [smul_eq_mul]
  congr 1
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
    ENNReal.ofReal_rpow_of_pos (pow_pos c.positive 6)]
  apply congrArg ENNReal.ofReal
  rw [← rpow_natCast c.r 6, ← rpow_mul c.positive.le]
  simp only [Nat.cast_ofNat, div_eq_mul_inv]

/-- Removing the velocity weight costs at most `2/r⁴` pointwise, independently of the clock
  centre. -/
theorem polePhysicalDensity_pointwise_bound
    (hFn : ∀ p, 0 ≤ F p) (p : Point) :
    |polePhysicalDensity c e F p| ≤ |(2 / c.r ^ 4) * F (c.map e p)| := by
  have hK : 0 ≤ (|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹ :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (inv_nonneg.mpr (pow_nonneg c.positive.le _))
  have hb : ((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹) * poleInverseVelocity c p ≤
      2 / c.r ^ 4 := by
    apply (mul_le_mul_of_nonneg_left (poleInverseVelocity_le c p) hK).trans_eq
    field_simp [c.nonzero, ne_of_gt c.positive]
  rw [abs_of_nonneg (polePhysicalDensity_nonneg c e F hFn p),
    abs_of_nonneg (mul_nonneg (div_nonneg (by norm_num) (pow_nonneg c.positive.le _)) (hFn _))]
  exact (show polePhysicalDensity c e F p =
    (((|c.vbar| * c.r ^ 2) * (c.r ^ 6)⁻¹) * poleInverseVelocity c p) * F (c.map e p)
      from by unfold polePhysicalDensity; ring).le.trans
    (mul_le_mul_of_nonneg_right hb (hFn _))

/-- The exact pole density formula has the source norm bound with exponent `6/q - 4`. -/
theorem polePhysicalDensity_eLpNorm_bound
    (hF : Measurable F) (hFn : ∀ p, 0 ≤ F p) (q C : ℝ) (hq : 0 < q) (_hC : 0 ≤ C)
    (hn : eLpNorm F (ENNReal.ofReal q) volume ≤ ENNReal.ofReal C) :
    eLpNorm (polePhysicalDensity c e F) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal (2 * C * c.r ^ (6 / q - 4 : ℝ)) := by
  have hb := eLpNorm_mono_ae (μ := (volume : Measure Point)) (p := ENNReal.ofReal q)
    (g := fun p => (2 / c.r ^ 4) * F (c.map e p))
    (polePhysicalDensity_measurable c e F hF).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => by
      simpa only [norm_eq_abs] using polePhysicalDensity_pointwise_bound c e F hFn p))
  have hnorm : eLpNorm (fun p => (2 / c.r ^ 4) * F (c.map e p)) (ENNReal.ofReal q) volume =
      ENNReal.ofReal (2 / c.r ^ 4) * ENNReal.ofReal (c.r ^ (6 / q : ℝ)) *
        eLpNorm F (ENNReal.ofReal q) volume := by
    have hs := eLpNorm_const_smul (2 / c.r ^ 4) (F ∘ c.map e) (ENNReal.ofReal q)
      (volume : Measure Point)
    exact hs.trans (by rw [enorm_of_nonneg (by positivity),
      poleDensity_clock_eLpNorm c e F hF q hq, mul_assoc])
  apply hb.trans (hnorm.le.trans ((mul_le_mul_of_nonneg_left hn zero_le).trans_eq ?_))
  have hk : 0 ≤ 2 / c.r ^ 4 := div_nonneg (by norm_num) (pow_nonneg c.positive.le _)
  rw [← ENNReal.ofReal_mul hk,
    ← ENNReal.ofReal_mul (mul_nonneg hk (rpow_nonneg c.positive.le _))]
  apply congrArg ENNReal.ofReal
  rw [rpow_sub c.positive, show c.r ^ (4 : ℝ) = c.r ^ (4 : ℕ) from rpow_natCast c.r 4]
  field_simp [ne_of_gt c.positive]

end

/-- The actual one-sign infinite physical Green measure has a nonnegative Lebesgue density
with the exact `r^(6/q-4)` norm bound. The constant is uniform in coefficient derivatives,
clock centres, radii and starting points. The analytic classical inputs remain explicit. -/
theorem one_sign_pole_density
    (q : ℝ) (hq : 1 < q) (hq2 : q < (3 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active), ∃ g : Point → ℝ,
      Measurable g ∧ (∀ p, 0 ≤ g p) ∧
      stripGreen hH hLE hlam hLam A c.activeInterval ⊤ ⟨e, WithTop.coe_lt_top _, he⟩ =
        volume.withDensity (fun p => ENNReal.ofReal (g p)) ∧
      eLpNorm g (ENNReal.ofReal q) volume ≤ ENNReal.ofReal (C * c.r ^ (6 / q - 4 : ℝ)) ∧
      (∀ᵐ p ∂stripGreen hH hLE hlam hLam A c.activeInterval ⊤
        ⟨e, WithTop.coe_lt_top _, he⟩, e.time < p.time ∧ p.velocity 0 ∈ c.active) := by
  obtain ⟨C, hC, hc⟩ := clockGreen_real_density hH hLE hlam hLam q hq hq2
  refine ⟨2 * C, by positivity, ?_⟩
  intro A c e he
  obtain ⟨F, hFm, hFn, hFd, hFN⟩ := hc A c e he
  exact ⟨polePhysicalDensity c e F, polePhysicalDensity_measurable c e F hFm,
    polePhysicalDensity_nonneg c e F hFn,
    clock_physical_green_density hH hLE hlam hLam A c e he F hFm hFn hFd,
    polePhysicalDensity_eLpNorm_bound c e F hFm hFn q C (by linarith) hC.le hFN,
    stripGreen_infinite_ae_future_carrier hH hLE hlam hLam A c.activeInterval
      ⟨e, WithTop.coe_lt_top _, he⟩⟩
end

/-- The physical initial pole in the all-time active strip. -/
def densityClockPole (c : Clock) (e : Point) (he : e.velocity 0 ∈ c.active) :
    StripPole c.activeInterval ⊤ := ⟨e, WithTop.coe_lt_top _, he⟩

/-- The physical all-time strip on which the clock density is estimated. -/
def densityClockStrip (c : Clock) (e : Point) : Set Point :=
  {z | e.time < z.time ∧ z.velocity 0 ∈ c.active}

/-- The complete source clock-pushforward proposition, currently a conditional premise. -/
def PushforwardStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam),
    (∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
      (he : e.velocity 0 ∈ c.active),
      let Γ := stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he)
      Γ {z | ¬0 < sign c.vbar * (z.position 0 - e.position 0)} = 0 ∧
        (Γ.withDensity (fun z => ENNReal.ofReal |z.velocity 0|)).map (c.map e) =
          ENNReal.ofReal (|c.vbar| * c.r ^ 2) • clockGreen hH hLE hlam hLam A c e he) ∧
    (∀ (q : ℝ), (1 < q ∧ q < 3 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock) (e : Point)
        (he : e.velocity 0 ∈ c.active),
        ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
          stripGreen hH hLE hlam hLam A c.activeInterval ⊤ (densityClockPole c e he) =
            (volume.restrict (densityClockStrip c e)).withDensity
              (fun z => ENNReal.ofReal (G z)) ∧
          MemLp G (ENNReal.ofReal q) (volume.restrict (densityClockStrip c e)) ∧
          (eLpNorm G (ENNReal.ofReal q)
            (volume.restrict (densityClockStrip c e))).toReal ≤ C * c.r ^ (6 / q - 4))

section
open ProbabilityTheory HypoellipticAleksandrov
open scoped Classical
section
variable (H : FiniteIntervalUnion) (T : ℝ)
include H T

/-- Valid physical poles before a finite horizon, including the initial time. -/
def enlargedVisitPoleSet : Set Point :=
  {p | p.time < T ∧ p.velocity 0 ∈ H.carrier}

/-- The enlarged visit pole carrier is measurable. -/
theorem measurableSet_enlargedVisitPoleSet :
    MeasurableSet (enlargedVisitPoleSet H T) :=
  (isOpen_lt continuous_time continuous_const).measurableSet.inter
    (H.isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- Physical poles enter the canonical finite-union pole carrier. -/
def enlargedVisitPole
    (p : enlargedVisitPoleSet H T) : FiniteUnionPole H (T : WithTop ℝ) :=
  ⟨p.1, WithTop.coe_lt_coe.mpr p.2.1, p.2.2⟩

/-- The physical pole inclusion is measurable. -/
theorem measurable_enlargedVisitPole :
    Measurable (enlargedVisitPole H T) := measurable_subtype_coe.subtype_mk

end

/-- Canonical exit kernel extended by zero only outside its valid pole carrier. -/
def enlargedVisitExitKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) :
    Kernel Point Point :=
  visitExtendKernel (enlargedVisitPoleSet H T) (measurableSet_enlargedVisitPoleSet H T)
    (fun p => finiteUnionExit hH hLE hlam hLam A H T (enlargedVisitPole H T p))
    ((finiteUnionExit_measurable hH hLE hlam hLam A H T).comp
      (measurable_enlargedVisitPole H T))

/-- Every enlarged exit kernel has mass at most one. -/
instance enlargedVisitExitKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (T : ℝ) :
    IsFiniteKernel (enlargedVisitExitKernel hH hLE hlam hLam A H T) := by
  refine ⟨1, by simp only [ENNReal.one_lt_top], ?_⟩
  intro p
  change (if hp : p ∈ enlargedVisitPoleSet H T then
    finiteUnionExit hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, hp⟩)
    else 0) univ ≤ 1
  split
  · simp only [measure_univ, le_refl]
  · exact zero_le

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point)
include hH hLE hlam hLam A c J s T P

/-- Entrance number `n+1` in the literal enlarged-strip alternating recursion. -/
def enlargedVisitEntrance (n : ℕ) : Measure Point :=
  visitGamma P (visitEntranceInterval c)
    (visitBoundary s T (visitEntranceInterval c) J)
    (visitBoundary s T (visitActiveInterval c) J)
    (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T)
    (enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T) n

/-- The enlarged-strip counting measure, including the initial atom exactly once. -/
def enlargedVisitStarts : Measure Point :=
  Measure.sum (enlargedVisitEntrance hH hLE hlam hLam A c J s T P)

end

/-- Each individual entrance is finite; finiteness of the full sum is a separate estimate. -/
instance enlargedVisitEntrance_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (n : ℕ) :
    IsFiniteMeasure (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n) := by
  unfold enlargedVisitEntrance
  infer_instance

section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock)
include hH hLE hlam hLam A c

/-- A canonical all-time Green kernel on the active interval. -/
def enlargedActiveGreenKernel : Kernel Point Point :=
  visitExtendKernel {p | p.velocity 0 ∈ c.active}
    (isOpen_Ioo.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
    (fun p => stripGreen hH hLE hlam hLam A c.activeInterval ⊤
      (densityClockPole c p.1 p.2))
    ((Measure.measurable_measure.mpr
      (stripGreen_measurable_apply hH hLE hlam hLam A c.activeInterval ⊤)).comp
      (show Measurable (fun p : {p : Point | p.velocity 0 ∈ c.active} =>
        densityClockPole c p.1 p.2) from measurable_subtype_coe.subtype_mk))

/-- Integrate the actual all-time active Green family against physical starting points. -/
def enlargedActiveGreen (nu : Measure Point) : Measure Point :=
  enlargedActiveGreenKernel hH hLE hlam hLam A c ∘ₘ nu
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
