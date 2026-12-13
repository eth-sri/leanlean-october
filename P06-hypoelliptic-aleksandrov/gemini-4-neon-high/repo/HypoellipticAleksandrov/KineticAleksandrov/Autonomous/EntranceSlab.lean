module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.PositionDensitySumReal
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDensityArithmetic
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.MixtureDensity
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EntranceSlabHorizon
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassSummation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
/-- Convert a finite positive density norm bound to its real measurable representative. -/
theorem belowFour_real_density_of_positive_bound {X : Type*} [MeasurableSpace X]
    (m mu : Measure X) [IsFiniteMeasure mu] (F : X → ℝ≥0∞) (hF : Measurable F)
    (hd : m.withDensity F = mu) (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (hn : positionPositiveNorm m q F ≤ ENNReal.ofReal K) :
    ∃ G : X → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      mu = m.withDensity (fun x => ENNReal.ofReal (G x)) ∧
      MemLp G (ENNReal.ofReal q) m ∧ (eLpNorm G (ENNReal.ofReal q) m).toReal ≤ K := by
  obtain ⟨hG, hG0, hGd, hGi⟩ := position_density_real m mu F hF hd q
  have he : eLpNorm (fun x => (F x).toReal) (ENNReal.ofReal q) m =
      positionPositiveNorm m q F := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hq)) ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le, hGi]
    rfl
  refine ⟨fun x => (F x).toReal, hG, hG0, hGd, ?_, ?_⟩
  · change eLpNorm _ _ _ < ⊤
    rw [he]
    exact hn.trans_lt ENNReal.ofReal_lt_top
  · rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
      (ENNReal.toReal_ofReal hK)

/-- Actual kernel mixtures preserve a uniform real Lq density bound under mass at most one. -/
theorem belowFour_density_subprobability_mixture {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated X Point]
    (nu : Measure X) [IsFiniteMeasure nu] (k : Kernel X Point) [IsFiniteKernel k]
    (q K : ℝ) (hq : 1 < q) (hK : 0 ≤ K) (hnu : nu univ ≤ 1)
    (hbound : ∀ᵐ x ∂nu, ∃ G : Point → ℝ,
      Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      k x = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K) :
    ∃ G : Point → ℝ, Measurable G ∧ (∀ z, 0 ≤ G z) ∧
      k ∘ₘ nu = volume.withDensity (fun z => ENNReal.ofReal (G z)) ∧
      MemLp G (ENNReal.ofReal q) volume ∧ (eLpNorm G (ENNReal.ofReal q) volume).toReal ≤ K := by
  have : SigmaFinite (volume : Measure Point) := density_volume_sigmaFinite
  let F := positionKernelDensity k (volume : Measure Point)
  have hF := measurable_positionKernelDensity k (volume : Measure Point)
  have hd : ∀ᵐ x ∂nu, volume.withDensity (F x) = k x := by
    filter_upwards [hbound] with x hx
    obtain ⟨G, _, _, hGd, _, _⟩ := hx
    apply withDensity_positionKernelDensity
    rw [hGd]
    exact withDensity_absolutelyContinuous _ _
  have hp : ∀ᵐ x ∂nu, positionPositiveNorm volume q (F x) ≤ ENNReal.ofReal K := by
    filter_upwards [hbound, hd] with x hx hdx
    obtain ⟨G, hG, hG0, hGd, hGp, hGn⟩ := hx
    have h := positionPositiveNorm_of_density_le volume (F x)
      (hF.comp (measurable_const.prodMk measurable_id)) univ univ MeasurableSet.univ
      G hG hG0 (by simpa only [Measure.restrict_univ] using hdx.trans hGd)
      q K (by linarith) hK (by simpa only [Measure.restrict_univ] using hGp)
      (by simpa only [Measure.restrict_univ] using hGn)
    simpa using h
  let M := fun z => ∫⁻ x, F x z ∂nu
  have hM : Measurable M := hF.lintegral_prod_left'
  have hm : volume.withDensity M = k ∘ₘ nu := by
    ext B hB
    rw [withDensity_apply _ hB, Measure.bind_apply hB k.aemeasurable]
    rw [← lintegral_lintegral_swap (μ := nu) (ν := volume.restrict B)
      (f := F) hF.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hd] with x hx
    rw [← withDensity_apply _ hB, hx]
  have hn := positionPositiveNorm_mixture_le nu volume F hF q hq (ENNReal.ofReal K) hp
  have hn' :=
    hn.trans ((mul_le_mul_left hnu _).trans_eq (one_mul _))
  exact belowFour_real_density_of_positive_bound volume (k ∘ₘ nu) M hM hm q K
    (by linarith) hK hn'
end

section
open Set MeasureTheory
/-- The source admissible range of the barrier degree `alpha`. -/
def enlargedAdmissibleAlpha (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (alpha : ℝ) : Prop :=
  bellmanAdjointExponent (Lam / lam) ((le_div_iff₀ hlam).2
    (by simpa only [one_mul] using hLam)) - 2 < alpha ∧ alpha < 1

/-- The canonical count with time measured from its starting pole. -/
def visitsFromZero
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T : ℝ)
    (P : Point) : Measure Point :=
  enlargedVisitStarts hH hLE hlam hLam A c J P.time (P.time + T) P

/-- Position visits: the q-independent counts and the q-dependent power-sum estimate. -/
def PositionVisitsStatement : Prop :=
  ∀ (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    (lam Lam : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (alpha : ℝ),
    enlargedAdmissibleAlpha lam Lam hlam hLam alpha →
    (∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
      (J : Interval) (T : ℝ) (P : Point),
      |c.vbar| = 2 * c.r → closure c.active ⊆ J.carrier → 0 < T →
      P.velocity 0 ∈ closure c.entrance →
      ∀ j : ℕ,
        enlargedTimeVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time j ≤
          C * (1 + (j : ℝ)) ^ (-1 / 2 : ℝ) ∧
        ∀ k : ℤ,
          enlargedPositionVisitMass (visitsFromZero hH hLE hlam hLam A c J T P) c P.time 0 j k ≤
            C * (1 + (j : ℝ)) ^ (-(2 - alpha) / 2)) ∧
    (∀ q : ℝ, (1 < q ∧ q < 3 / 2) →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : SmoothAutonomous lam Lam) (c : Clock)
        (J : Interval) (R T : ℝ) (P : Point),
        0 < R → 0 < T → T ≤ R ^ 2 → |c.vbar| = 2 * c.r →
        closure c.active ⊆ J.carrier →
        P.velocity 0 ∈ closure c.entrance →
        (∑' j : ℕ, ∑' k : ℤ, ENNReal.ofReal
          (enlargedPositionVisitMass (visitsFromZero hH hLE hlam hLam A c J T P)
            c P.time 0 j k ^ q)) ≤
          ENNReal.ofReal (C * (1 + R / c.r) ^ (1 - (2 - alpha) * (q - 1))))
end

/-- The source band exponent is exactly the homogeneity minus the visit-sum exponent. -/
theorem coreStartBand_exponent (alpha q : ℝ) :
    (6 - 4 * q) - (1 - (2 - alpha) * (q - 1)) =
      4 - 3 * q + (1 - alpha) * (q - 1) := by ring

/-- The visit-sum factor converts to the exact relative-radius power, uniformly up to `6R`. -/
theorem coreStartBand_scaling (r R a eta : ℝ) (hr : 0 < r) (hR : 0 < R)
    (heta : 0 ≤ eta) (hscale : r ≤ 6 * R) :
    r ^ a * (1 + R / r) ^ eta ≤
      7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
  have hu := div_pos hr hR
  have hbase : 1 + R / r ≤ 7 * (R / r) := by
    have h : 1 ≤ 6 * (R / r) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hr).2 (by simpa only [one_mul] using hscale)
    linarith
  have hpower := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + R / r) hbase heta
  have heq : r ^ a * (7 * (R / r)) ^ eta =
      7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
    have hrrep : r = R * (r / R) := by field_simp
    have hinv : R / r = (r / R)⁻¹ := by field_simp
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) (by positivity), hinv,
      Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
    nth_rw 1 [hrrep]
    rw [Real.mul_rpow hR.le hu.le]
    calc
      _ = 7 ^ eta * R ^ a * ((r / R) ^ a * (r / R) ^ (-eta)) := by ring
      _ = 7 ^ eta * R ^ a * (r / R) ^ (a - eta) := by
        rw [← Real.rpow_add hu]
        simp only [sub_eq_add_neg]

  exact (mul_le_mul_of_nonneg_left hpower (Real.rpow_nonneg hr.le a)).trans_eq heq

section
open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
/-- The source slab estimate charges actual terminal and occupation mass, with no additive term. -/
theorem entranceSlab_mass_le
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (T a b : ℝ)
    (hT : 0 < T) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (hJ : closure c.active ⊆ J.carrier) (P : Point) (hv : P.velocity 0 ∈ J.carrier) :
    visitsFromZero hH hLE hlam hLam A c J T P
      {p | p.time ∈ Ioc (P.time + a) (P.time + b)} ≤
      ENNReal.ofReal (entranceSlabConstant Lam *
        (S hH hLE hlam hLam A b (activeVelocityDatum c) (P.position 0, P.velocity 0) +
          c.r ^ (-2 : ℤ) * ∫ t in Ioc a b,
            S hH hLE hlam hLam A t (activeVelocityDatum c) (P.position 0, P.velocity 0))) := by
  let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J P.time (P.time + T) P
  let D : Set Point := {p | p.time ∈ Ioc (P.time + a) (P.time + b)}
  let mu := fun n => (gamma n).restrict D
  let f := fun t => S hH hLE hlam hLam A t (activeVelocityDatum c)
    (P.position 0, P.velocity 0)
  have hp : 0 ≤ f b := by
    dsimp only [f]
    rw [activeVelocityDatum_action_eq hH hLE hlam hLam A c b (ha.trans hab)]
    exact ENNReal.toReal_nonneg
  have hg : 0 ≤ ∫ t in Ioc a b, f t := by
    rw [← entranceSlab_fullSpaceOccupation_active_real hH hLE hlam hLam A c P T a b ha hbT]
    exact ENNReal.toReal_nonneg
  have hbound (N : ℕ) : (∑ n ∈ Finset.range N, mu n) univ ≤
      ENNReal.ofReal (entranceSlabConstant Lam *
        (f b + c.r ^ (-2 : ℤ) * ∫ t in Ioc a b, f t)) := by
    have hq := entranceSlabQuadratic_partial_mass_bound hH hLE hlam hLam A c J
      P.time (P.time + T) P le_rfl (by linarith) hJ (P.time + a) (P.time + b) N
    have ht := entranceSlab_partial_terminal_mass_le hH hLE hlam hLam A c J T a b
      hT (ha.trans hab) hbT hJ P N
    have ho := entranceSlab_partial_occupation_mass_le hH hLE hlam hLam A c J T a b
      hT ha hbT hJ P hv N
    have hL := (hlam.trans_le hLam).le
    have hq' : 5 * c.r ^ 2 / 16 * (∑ n ∈ Finset.range N, (mu n univ).toReal) ≤
        9 * c.r ^ 2 / 16 * f b + 2 * Lam * ∫ t in Ioc a b, f t :=
      hq.trans (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left ho (by positivity)))
    have hr := entranceSlab_mass_arithmetic c.positive hL hp hg hq'
    rw [← visit_partial_real_mass mu N univ MeasurableSet.univ] at hr
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ univ) (by
      exact mul_nonneg (entranceSlabConstant_pos hlam hLam).le
        (add_nonneg hp (mul_nonneg (by positivity) hg)))).mpr hr
  have hm := visit_sum_mass_le_of_partial_mass_le mu _ hbound
  have hD : MeasurableSet D := measurableSet_Ioc.preimage continuous_time.measurable
  have he :=
    (Measure.restrict_sum gamma hD).symm
  rw [he, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hm
  exact hm
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
