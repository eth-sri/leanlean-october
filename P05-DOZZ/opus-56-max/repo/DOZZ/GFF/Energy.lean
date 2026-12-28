module

public import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.GFF.Potential
public import DOZZ.GFF.LogPairing
public import DOZZ.GFFStructure.CirclePotential

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology

namespace DOZZ.Proofs

/-- Frullani's integral for the exponential function, with its absolute version. -/
theorem frullani_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t => t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t))) (Ioi 0) ∧
      (∫ t in Ioi 0, t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t)) = -Real.log a) ∧
      ∫ t in Ioi 0, |t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t))| = |Real.log a| := by
  have key {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      IntegrableOn (fun t => t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-(b * t)))) (Ioi 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-(b * t))) := by
    have h0 t (ht : t ∈ Ioi (0 : ℝ)) : 0 ≤ t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-(b * t))) :=
      mul_nonneg (inv_nonneg.2 (le_of_lt ht)) (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 ht])))
    refine ⟨((exp_neg_integrableOn_Ioi 0 ha).const_mul (b - a)).mono' (by fun_prop) ?_, h0⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (h0 t ht), inv_mul_le_iff₀ (mem_Ioi.1 ht)]
    have h := Real.add_one_le_exp (-((b - a) * t))
    have h2 : Real.exp (-(b * t)) = Real.exp (-a * t) * Real.exp (-((b - a) * t)) := by
      rw [← Real.exp_add]; ring_nf
    have h3 := mul_le_mul_of_nonneg_left h (Real.exp_pos (-a * t)).le
    rw [show -(a * t) = -a * t by ring, h2]
    nlinarith
  have hF : IntegrableOn (fun t => t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t))) (Ioi 0) ∧
      ((∀ t ∈ Ioi (0 : ℝ), 0 ≤ t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t))) ∨
        ∀ t ∈ Ioi (0 : ℝ), 0 ≤ -(t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t)))) := by
    rcases le_total a 1 with h | h
    · simpa using (key ha h).imp_right fun h => Or.inl h
    · have := key one_pos h
      simp only [one_mul] at this
      exact ⟨this.1.neg.congr (ae_of_all _ fun t => by simp; ring), Or.inr fun t ht => (this.2 t ht).trans_eq (by ring)⟩
  have hI : ∫ t in Ioi 0, t⁻¹ * (Real.exp (-(a * t)) - Real.exp (-t)) = -Real.log a := by
    have := Frullani.integral_Ioi_eq (f := fun t : ℝ => Real.exp (-t)) (L := 1) (R := 0)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).locallyIntegrable.locallyIntegrableOn _) ha one_pos
      (((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds)
      (Real.tendsto_exp_neg_atTop_nhds_zero) (by simpa using hF.1)
    simpa using this
  refine ⟨hF.1, hI, ?_⟩
  rcases hF.2 with h | h
  · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonneg (h t ht), hI, ← abs_neg, ← hI,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi h)]
  · rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonpos (neg_nonneg.1 (h t ht)), integral_neg, hI, neg_neg]
    have := setIntegral_nonneg (μ := volume) measurableSet_Ioi h
    rw [integral_neg, hI, neg_neg] at this
    exact (abs_of_nonneg this).symm

variable {S : Type*} [MeasurableSpace S] {m : Measure S} [IsFiniteMeasure m] {π : S → ℂ}
  (hπ : Measurable π) {F G : S → ℝ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
  (hFC : ∀ s, |F s| ≤ C) (hGC : ∀ s, |G s| ≤ C)

/-- Heat smoothing of the signed measure `F m`, placed in the plane by `π`. -/
def heatMap (m : Measure S) (π : S → ℂ) (F : S → ℝ) (q : ℝ × ℂ) : ℝ :=
  ∫ s, Real.exp (-(2 * |q.1| * ‖π s - q.2‖ ^ 2)) * F s ∂m

include hπ hF

theorem measurable_heatMap : Measurable (heatMap m π F) :=
  (StronglyMeasurable.integral_prod_right (f := fun (q : ℝ × ℂ) s => Real.exp (-(2 * |q.1| * ‖π s - q.2‖ ^ 2)) * F s)
    (by unfold Function.uncurry; fun_prop : Measurable _).stronglyMeasurable).measurable

include hG hFC hGC

/-- At a fixed scale, the pairing of two smoothed measures is a Gaussian energy. -/
theorem integral_heatMap_mul {t : ℝ} (ht : 0 < t) :
    Integrable (fun w => heatMap m π F (t, w) * heatMap m π G (t, w)) ∧
      ∫ w, heatMap m π F (t, w) * heatMap m π G (t, w) = Real.pi / (4 * t) *
        ∫ p, Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) * (F p.1 * G p.2) ∂m.prod m := by
  have h4 : 0 < 4 * t := by positivity
  let J (q : ℂ × (S × S)) := Real.exp (-(4 * t) * ‖q.1 - (π q.2.1 + π q.2.2) / 2‖ ^ 2) *
    (Real.exp (-(t * ‖π q.2.1 - π q.2.2‖ ^ 2)) * (F q.2.1 * G q.2.2))
  have hJ w : heatMap m π F (t, w) * heatMap m π G (t, w) = ∫ p, J (w, p) ∂m.prod m := by
    simp only [heatMap, abs_of_pos ht]
    rw [← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h := parallelogram_law_with_norm ℝ (π p.1 - w) (π p.2 - w)
    have h1 : ‖π p.1 - w + (π p.2 - w)‖ = 2 * ‖w - (π p.1 + π p.2) / 2‖ := by
      rw [← Complex.norm_two, ← norm_mul, ← norm_neg]; congr 1; ring
    have h2 : π p.1 - w - (π p.2 - w) = π p.1 - π p.2 := by ring
    rw [h1, h2] at h
    have he : Real.exp (-(2 * t * ‖π p.1 - w‖ ^ 2)) * Real.exp (-(2 * t * ‖π p.2 - w‖ ^ 2)) =
        Real.exp (-(4 * t) * ‖w - (π p.1 + π p.2) / 2‖ ^ 2) * Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linear_combination t * h
    simp only [J]
    linear_combination (F p.1 * G p.2) * he
  have hg (c : ℂ) : ∫ w : ℂ, Real.exp (-(4 * t) * ‖w - c‖ ^ 2) = Real.pi / (4 * t) := by
    rw [integral_sub_right_eq_self fun w : ℂ => Real.exp (-(4 * t) * ‖w‖ ^ 2), GaussianFourier.integral_rexp_neg_mul_sq_norm h4, Complex.finrank_real_complex]
    norm_num
  have hgi (c : ℂ) : Integrable fun w : ℂ => Real.exp (-(4 * t) * ‖w - c‖ ^ 2) :=
    .of_integral_ne_zero (by rw [hg]; positivity)
  have hJm : Measurable J := by
    have h1 : Measurable fun q : ℂ × (S × S) => π q.2.1 := hπ.comp measurable_snd.fst
    have h2 : Measurable fun q : ℂ × (S × S) => π q.2.2 := hπ.comp measurable_snd.snd
    exact (((((measurable_fst.sub ((h1.add h2).div_const 2)).norm.pow_const 2).const_mul _).exp).mul
      ((((h1.sub h2).norm.pow_const 2).const_mul t).neg.exp.mul ((hF.comp measurable_snd.fst).mul (hG.comp measurable_snd.snd))))
  have hJi : Integrable J (volume.prod (m.prod m)) := by
    refine (integrable_prod_iff' hJm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun p => ((hgi ((π p.1 + π p.2) / 2)).mul_const (Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) * (F p.1 * G p.2)) :), ?_⟩
    simp only [J, norm_mul, Real.norm_eq_abs, Real.abs_exp, integral_mul_const, hg]
    refine (Integrable.of_bound (C := 1 * (C * C)) (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun p => ?_)).const_mul _
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_abs]
    exact mul_le_mul (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (mul_le_mul (hFC _) (hGC _) (abs_nonneg _)
      ((abs_nonneg _).trans (hFC p.1))) (by positivity) zero_le_one
  constructor
  · exact hJi.integral_prod_left.congr (ae_of_all _ fun w => (hJ w).symm)
  · simp_rw [hJ]
    rw [integral_integral_swap hJi, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact (integral_mul_const (Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) * (F p.1 * G p.2)) _).trans
      (congrArg (· * _) (hg ((π p.1 + π p.2) / 2)))

omit hG hGC

/-- The scale-space measure on which the logarithmic energy is an `L²` pairing. -/
def scaleMeasure : Measure (ℝ × ℂ) := (volume.restrict (Ioi 0)).prod volume

/-- The logarithmic energy of neutral bounded densities is an `L²` pairing of their smoothings. -/
theorem heatMap_energy (hlog : Integrable (fun p : S × S => Real.log ‖π p.1 - π p.2‖) (m.prod m))
    (hne : ∀ᵐ p ∂m.prod m, π p.1 ≠ π p.2) (hF0 : ∫ s, F s ∂m = 0) :
    MemLp (heatMap m π F) 2 scaleMeasure ∧ ∀ G : S → ℝ, Measurable G → (∀ s, |G s| ≤ C) →
      MemLp (heatMap m π G) 2 scaleMeasure →
      ∫ q, heatMap m π F q * heatMap m π G q ∂scaleMeasure =
        -(Real.pi / 2) * ∫ p, Real.log ‖π p.1 - π p.2‖ * (F p.1 * G p.2) ∂m.prod m := by
  have key {G : S → ℝ} (hG : Measurable G) (hGC : ∀ s, |G s| ≤ C) :
      let B (q : ℝ × (S × S)) := q.1⁻¹ * (Real.exp (-(‖π q.2.1 - π q.2.2‖ ^ 2 * q.1)) - Real.exp (-q.1)) * (F q.2.1 * G q.2.2)
      Integrable B ((volume.restrict (Ioi 0)).prod (m.prod m)) ∧ (∀ t ∈ Ioi (0 : ℝ),
        ∫ w, heatMap m π F (t, w) * heatMap m π G (t, w) = Real.pi / 4 * ∫ p, B (t, p) ∂m.prod m) ∧
      ∀ᵐ p ∂m.prod m, ∫ t in Ioi 0, B (t, p) = -2 * (Real.log ‖π p.1 - π p.2‖ * (F p.1 * G p.2)) := by
    intro B
    have hf : ∀ᵐ p ∂m.prod m, 0 < ‖π p.1 - π p.2‖ ^ 2 := hne.mono fun p hp => by
      have := norm_pos_iff.2 (sub_ne_zero.2 hp); positivity
    have hBm : Measurable B := by
      have h1 : Measurable fun q : ℝ × (S × S) => π q.2.1 := hπ.comp measurable_snd.fst
      have h2 : Measurable fun q : ℝ × (S × S) => π q.2.2 := hπ.comp measurable_snd.snd
      exact (measurable_fst.inv.mul ((((h1.sub h2).norm.pow_const 2).mul measurable_fst).neg.exp.sub measurable_fst.neg.exp)).mul
        ((hF.comp measurable_snd.fst).mul (hG.comp measurable_snd.snd))
    refine ⟨(integrable_prod_iff' hBm.aestronglyMeasurable).2 ⟨hf.mono fun p hp => ((frullani_exp hp).1.mul_const (F p.1 * G p.2) :), ?_⟩,
      fun t ht => ?_, hf.mono fun p hp => ?_⟩
    · refine ((hlog.norm.const_mul (2 * (C * C))).mono' ?_ ?_)
      · exact (hBm.norm.stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi 0))).aestronglyMeasurable
      · filter_upwards [hf] with p hp
        have h : ∫ t in Ioi 0, ‖B (t, p)‖ = 2 * |Real.log ‖π p.1 - π p.2‖| * (|F p.1| * |G p.2|) := by
          simp only [B, Real.norm_eq_abs, abs_mul (_ * _) (F p.1 * G p.2), integral_mul_const, (frullani_exp hp).2.2, Real.log_pow]
          rw [abs_mul, abs_mul]
          norm_num
        rw [h, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        have := mul_le_mul (hFC p.1) (hGC p.2) (abs_nonneg _) ((abs_nonneg _).trans (hFC p.1))
        nlinarith [abs_nonneg (Real.log ‖π p.1 - π p.2‖)]
    · have ht0 : 0 < t := ht
      have hb (p : S × S) : |F p.1 * G p.2| ≤ C * C :=
        (abs_mul ..).trans_le (mul_le_mul (hFC _) (hGC _) (abs_nonneg _) ((abs_nonneg _).trans (hFC p.1)))
      have h1 : Measurable fun p : S × S => F p.1 * G p.2 := (hF.comp measurable_fst).mul (hG.comp measurable_snd)
      have h2 : Measurable fun p : S × S => Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) :=
        ((((hπ.comp measurable_fst).sub (hπ.comp measurable_snd)).norm.pow_const 2).const_mul t).neg.exp
      have hi1 : Integrable (fun p : S × S => F p.1 * G p.2) (m.prod m) :=
        .of_bound h1.aestronglyMeasurable (C * C) (ae_of_all _ hb)
      have hi2 : Integrable (fun p : S × S => Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) * (F p.1 * G p.2)) (m.prod m) :=
        hi1.bdd_mul h2.aestronglyMeasurable (c := 1) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      have h0 : ∫ p, F p.1 * G p.2 ∂m.prod m = 0 := by rw [integral_prod_mul, hF0, zero_mul]
      rw [(integral_heatMap_mul hπ hF hG hFC hGC ht0).2, show (fun p => B (t, p)) = fun p : S × S => t⁻¹ *
          (Real.exp (-(t * ‖π p.1 - π p.2‖ ^ 2)) * (F p.1 * G p.2) - Real.exp (-t) * (F p.1 * G p.2)) by
          ext p; simp only [B, mul_comm t (‖π p.1 - π p.2‖ ^ 2)]; ring,
        integral_const_mul, integral_sub hi2 (hi1.const_mul _), integral_const_mul (Real.exp (-t)), h0]
      field_simp
      ring
    · simp only [B, integral_mul_const, (frullani_exp hp).2.1, Real.log_pow]
      push_cast
      ring
  have hF2 : MemLp (heatMap m π F) 2 scaleMeasure := by
    obtain ⟨h1, h2, -⟩ := key hF hFC
    refine (memLp_two_iff_integrable_sq (measurable_heatMap hπ hF).aestronglyMeasurable).2 ?_
    refine (integrable_prod_iff ((measurable_heatMap hπ hF).pow_const 2).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [sq] using (integral_heatMap_mul hπ hF hF hFC hFC ht).1
    · refine (h1.integral_prod_left.const_mul (Real.pi / 4)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      refine (h2 t ht).symm.trans (integral_congr_ae (ae_of_all _ fun w => ?_))
      exact ((Real.norm_of_nonneg (sq_nonneg _)).trans (pow_two _)).symm
  refine ⟨hF2, fun G hG hGC hG2 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := key hG hGC
  rw [scaleMeasure, integral_prod (fun q => heatMap m π F q * heatMap m π G q) (hF2.integrable_mul hG2), setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_integral_swap h1, integral_congr_ae h3, integral_const_mul]
  ring

omit hπ hF hFC

/-- Planar measure on the ball of radius `R` together with the unit circle measure. -/
def pinnedMeasure (R : ℝ) : Measure (ℂ ⊕ ℂ) :=
  (volume.restrict (Metric.closedBall 0 R)).map Sum.inl + (circleMeasure 0 0).map Sum.inr

instance (R : ℝ) : IsFiniteMeasure (pinnedMeasure R) := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall 0 R)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_ne_top
  unfold pinnedMeasure
  infer_instance

variable {R : ℝ}

theorem integrable_pinnedMeasure {φ : ℂ ⊕ ℂ → ℝ} (hφ : Measurable φ) :
    Integrable φ (pinnedMeasure R) ↔ IntegrableOn (φ ∘ Sum.inl) (Metric.closedBall 0 R) ∧
      Integrable (φ ∘ Sum.inr) (circleMeasure 0 0) := by
  rw [pinnedMeasure, integrable_add_measure, integrable_map_measure hφ.aestronglyMeasurable measurable_inl.aemeasurable,
    integrable_map_measure hφ.aestronglyMeasurable measurable_inr.aemeasurable]
  rfl

theorem integral_pinnedMeasure {φ : ℂ ⊕ ℂ → ℝ} (hφ : Measurable φ) (h : Integrable φ (pinnedMeasure R)) :
    ∫ s, φ s ∂pinnedMeasure R = (∫ x in Metric.closedBall 0 R, φ (Sum.inl x)) + ∫ u, φ (Sum.inr u) ∂circleMeasure 0 0 := by
  rw [pinnedMeasure, integrable_add_measure] at h
  rw [pinnedMeasure, integral_add_measure h.1 h.2, integral_map measurable_inl.aemeasurable hφ.aestronglyMeasurable,
    integral_map measurable_inr.aemeasurable hφ.aestronglyMeasurable]

/-- The position of a point of the pinned space. -/
def pinnedPos : ℂ ⊕ ℂ → ℂ := Sum.elim id id

theorem measurable_pinnedPos : Measurable pinnedPos := measurable_id.sumElim measurable_id

/-- Uniform bound for the logarithmic potential of the pinned measure. -/
theorem exists_log_potential_bound (hR : 1 ≤ R) : ∃ C, 0 ≤ C ∧ ∀ z, ‖z‖ ≤ R →
    Integrable (fun s => Real.log ‖z - pinnedPos s‖) (pinnedMeasure R) ∧
      ∫ s, |Real.log ‖z - pinnedPos s‖| ∂pinnedMeasure R ≤ C := by
  have hB : IntegrableOn (fun z : ℂ => Real.log ‖z‖) (Metric.closedBall 0 (2 * R)) := by
    have : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall 0 (2 * R))) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_ne_top
    exact ((memLp_two_iff_integrable_sq (by fun_prop : Measurable _).aestronglyMeasurable).2 ((integrable_log_norm_sq_on_ball (3 * R)).mono_set
      (Metric.closedBall_subset_ball (by linarith : 2 * R < 3 * R)))).integrable one_le_two
  have hL : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  refine ⟨(∫ y : ℂ in Metric.closedBall 0 (2 * R), |Real.log ‖y‖|) + 2 * Real.log (2 * R),
    add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity), fun z hz => ?_⟩
  have he := (MeasurableEquiv.subLeft z).measurableEmbedding
  have hp := Measure.measurePreserving_sub_left (volume : Measure ℂ) z
  have h1 : IntegrableOn (fun y => Real.log ‖z - y‖) ((fun y => z - y) ⁻¹' Metric.closedBall 0 (2 * R)) :=
    (hp.integrableOn_comp_preimage he).2 hB
  have hs : Metric.closedBall 0 R ⊆ (fun y => z - y) ⁻¹' Metric.closedBall 0 (2 * R) := fun y hy => by
    simp only [mem_preimage, mem_closedBall_zero_iff] at hy ⊢
    linarith [norm_sub_le z y]
  obtain ⟨h2, h3⟩ := DOZZ.integral_log_norm_sub_circleMeasure z
  have hm : Measurable fun s => Real.log ‖z - pinnedPos s‖ := by have := measurable_pinnedPos; fun_prop
  have hi : Integrable (fun s => Real.log ‖z - pinnedPos s‖) (pinnedMeasure R) :=
    (integrable_pinnedMeasure hm).2 ⟨h1.mono_set hs, h2⟩
  refine ⟨hi, ?_⟩
  rw [integral_pinnedMeasure (φ := fun s => |Real.log ‖z - pinnedPos s‖|) (continuous_abs.measurable.comp hm) hi.abs]
  refine add_le_add ((setIntegral_mono_set h1.abs (ae_of_all _ fun _ => abs_nonneg _) hs.eventuallyLE).trans_eq
    (hp.setIntegral_preimage_emb he (fun y => |Real.log ‖y‖|) _)) ?_
  refine (integral_mono_ae h2.abs ((integrable_const (2 * Real.log (2 * R))).sub h2) ?_).trans ?_
  · filter_upwards [ae_mem_sphere_circleMeasure 0 0] with u hu
    have hu : ‖u‖ = 1 := by simpa using hu
    have h : Real.log ‖z - u‖ ≤ Real.log (2 * R) := by
      rcases eq_or_ne (z - u) 0 with h | h
      · simpa [h] using hL
      · exact Real.log_le_log (norm_pos_iff.2 h) (by linarith [norm_sub_le z u])
    change |Real.log ‖z - u‖| ≤ 2 * Real.log (2 * R) - Real.log ‖z - u‖
    exact abs_le.2 (by constructor <;> linarith)
  · rw [integral_sub' (integrable_const _) h2, h3]
    have : 0 ≤ Real.log (normPlus z) := Real.log_nonneg (le_max_left _ _)
    simp
    linarith

/-- Bounded measurable densities supported in the closed ball of radius `R`. -/
def IsBoundedDensity (R C : ℝ) (f : ℂ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, |f x| ≤ C) ∧ ∀ x, R < ‖x‖ → f x = 0

/-- The neutral density obtained by balancing `f` on the unit circle. -/
def pinnedDensity (f : ℂ → ℝ) : ℂ ⊕ ℂ → ℝ := Sum.elim f fun _ => -∫ x, f x

variable {f g : ℂ → ℝ} (hR : 1 ≤ R) (hf : IsBoundedDensity R C f) (hg : IsBoundedDensity R C g)

include hf

theorem IsBoundedDensity.integrable : Integrable f := by
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall 0 R)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_ne_top
  refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun x hx => ?_).1
    (Integrable.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hf.2.1))
  by_contra h
  exact hx (hf.2.2 x (by simpa using h))

theorem setIntegral_mul_density (φ : ℂ → ℝ) : ∫ x in Metric.closedBall 0 R, φ x * f x = ∫ x, φ x * f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hf.2.2 x (by simpa using hx), mul_zero]

theorem measurable_pinnedDensity : Measurable (pinnedDensity f) := hf.1.sumElim measurable_const

theorem pinnedDensity_bound : ∃ C', ∀ s, |pinnedDensity f s| ≤ C' :=
  ⟨max C |∫ x, f x|, Sum.rec (fun x => (hf.2.1 x).trans (le_max_left _ _)) fun _ => (abs_neg _).trans_le (le_max_right _ _)⟩

/-- Integration of a bounded function against the balanced density. -/
theorem integral_mul_pinnedDensity {φ : ℂ → ℝ} (hφ : Measurable φ) (h1 : Integrable fun x => φ x * f x)
    (h2 : Integrable φ (circleMeasure 0 0)) : ∫ s, φ (pinnedPos s) * pinnedDensity f s ∂pinnedMeasure R =
      (∫ x, φ x * f x) - (∫ x, f x) * ∫ u, φ u ∂circleMeasure 0 0 := by
  have hm : Measurable fun s => φ (pinnedPos s) * pinnedDensity f s :=
    (hφ.comp measurable_pinnedPos).mul (measurable_pinnedDensity hf)
  rw [integral_pinnedMeasure hm ((integrable_pinnedMeasure hm).2 ⟨h1.integrableOn, h2.mul_const _⟩)]
  change (∫ x in _, φ x * f x) + ∫ u, φ u * -_ ∂_ = _
  rw [setIntegral_mul_density hf, integral_mul_const]
  ring

theorem integral_pinnedDensity : ∫ s, pinnedDensity f s ∂pinnedMeasure R = 0 := by
  simpa using integral_mul_pinnedDensity hf (φ := fun _ => 1) measurable_const (by simpa using hf.integrable) (integrable_const _)

/-- The smoothing of a density pinned on the unit circle. -/
def equatorHeat (f : ℂ → ℝ) (q : ℝ × ℂ) : ℝ :=
  (∫ x, Real.exp (-(2 * |q.1| * ‖x - q.2‖ ^ 2)) * f x) -
    (∫ x, f x) * ∫ u, Real.exp (-(2 * |q.1| * ‖u - q.2‖ ^ 2)) ∂circleMeasure 0 0

include hR

omit hf in
theorem ae_norm_pinnedPos_le : ∀ᵐ s ∂pinnedMeasure R, ‖pinnedPos s‖ ≤ R := by
  have hm : MeasurableSet {s | ‖pinnedPos s‖ ≤ R} := measurableSet_le measurable_pinnedPos.norm measurable_const
  rw [pinnedMeasure, ae_add_measure_iff, ae_map_iff measurable_inl.aemeasurable hm, ae_map_iff measurable_inr.aemeasurable hm]
  exact ⟨(ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun x hx => by simpa [pinnedPos] using hx,
    (ae_mem_sphere_circleMeasure 0 0).mono fun u hu => (show ‖u‖ = 1 by simpa using hu).trans_le hR⟩

omit hf hR in
theorem ae_pinnedPos_ne (z : ℂ) : ∀ᵐ s ∂pinnedMeasure R, z ≠ pinnedPos s := by
  have hm : MeasurableSet {s | z ≠ pinnedPos s} := (measurableSet_eq_fun measurable_const measurable_pinnedPos).compl
  have := circleMeasure_noAtoms (r := 0) (0 : ℂ)
  rw [pinnedMeasure, ae_add_measure_iff, ae_map_iff measurable_inl.aemeasurable hm, ae_map_iff measurable_inr.aemeasurable hm]
  constructor
  · exact ae_restrict_of_ae (by simp [ae_iff, pinnedPos])
  · simp [ae_iff, pinnedPos]

omit hf in
theorem integrable_pinned_kernels {S : Type} [MeasurableSpace S] {n : Measure S} [IsFiniteMeasure n] {ρ : S → ℂ}
    (hρ : Measurable ρ) (h : ∀ᵐ s ∂n, ‖ρ s‖ ≤ R) :
    Integrable (fun p : S × (ℂ ⊕ ℂ) => Real.log ‖ρ p.1 - pinnedPos p.2‖) (n.prod (pinnedMeasure R)) ∧
      Integrable (fun p : S × (ℂ ⊕ ℂ) => gffKernel (ρ p.1) (pinnedPos p.2)) (n.prod (pinnedMeasure R)) ∧
      Integrable (fun s => Real.log (normPlus (ρ s))) n := by
  obtain ⟨C, hC, hb⟩ := exists_log_potential_bound hR
  have hm : Measurable fun p : S × (ℂ ⊕ ℂ) => Real.log ‖ρ p.1 - pinnedPos p.2‖ :=
    ((hρ.comp measurable_fst).sub (measurable_pinnedPos.comp measurable_snd)).norm.log
  have h1 := (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨h.mono fun s hs => (hb _ hs).1,
    .of_bound (hm.norm.stronglyMeasurable.integral_prod_right' (ν := pinnedMeasure R)).aestronglyMeasurable C
      (h.mono fun s hs => (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le (hb _ hs).2)⟩
  have h2 {S : Type} [MeasurableSpace S] {n : Measure S} [IsFiniteMeasure n] {ρ : S → ℂ} (hρ : Measurable ρ)
      (h : ∀ᵐ s ∂n, ‖ρ s‖ ≤ R) : Integrable (fun s => Real.log (normPlus (ρ s))) n :=
    .of_bound (continuous_log_normPlus.measurable.comp hρ).aestronglyMeasurable (Real.log R) (h.mono fun s hs => by
      have : 0 ≤ Real.log (normPlus (ρ s)) := Real.log_nonneg (le_max_left _ _)
      rw [Real.norm_of_nonneg this]
      exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hR hs))
  exact ⟨h1, (h1.neg.add ((h2 hρ h).comp_fst _)).add ((h2 measurable_pinnedPos (ae_norm_pinnedPos_le hR)).comp_snd _), h2 hρ h⟩

omit hR in
theorem heatMap_pinnedDensity :
    heatMap (pinnedMeasure R) pinnedPos (pinnedDensity f) = equatorHeat f := by
  ext q
  have hb x : ‖Real.exp (-(2 * |q.1| * ‖x - q.2‖ ^ 2))‖ ≤ 1 := by
    rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact integral_mul_pinnedDensity hf (φ := fun x => Real.exp (-(2 * |q.1| * ‖x - q.2‖ ^ 2))) (by fun_prop)
    (hf.integrable.bdd_mul (by fun_prop) (ae_of_all _ hb))
    (.of_bound (by fun_prop) 1 (ae_of_all _ hb))


/-- The potential of a pinned density. -/
def pinnedPotential (R : ℝ) (g : ℂ → ℝ) (z : ℂ) : ℝ := ∫ s, gffKernel z (pinnedPos s) * pinnedDensity g s ∂pinnedMeasure R

theorem pinnedPotential_spec : Measurable (pinnedPotential R f) ∧
    (∀ {n : Measure ℂ} [IsFiniteMeasure n], (∀ᵐ s ∂n, ‖s‖ ≤ R) → Integrable (pinnedPotential R f) n) ∧
    ∀ x, ‖x‖ ≤ R → pinnedPotential R f x = ∫ y, gffKernel x y * f y := by
  have hK : Measurable fun p : ℂ × ℂ => gffKernel p.1 p.2 := by unfold gffKernel normPlus; fun_prop
  obtain ⟨b, hb⟩ := pinnedDensity_bound hf
  have hGm := measurable_pinnedDensity hf
  have hP := (integrable_pinned_kernels hR measurable_pinnedPos (ae_norm_pinnedPos_le hR)).2.2
  refine ⟨(((hK.comp (measurable_fst.prodMk (measurable_pinnedPos.comp measurable_snd))).mul
    (hGm.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := pinnedMeasure R)).measurable, fun hn =>
    ((integrable_pinned_kernels hR measurable_id hn).2.1.mul_bdd (c := b) (hGm.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => hb p.2)).integral_prod_left, fun x hx => ?_⟩
  obtain ⟨_, _, h⟩ := exists_log_potential_bound hR
  have hKx : Measurable (gffKernel x) := hK.comp measurable_prodMk_left
  have h1 : IntegrableOn (gffKernel x) (Metric.closedBall 0 R) := ((integrable_pinnedMeasure (R := R)
    (hKx.comp measurable_pinnedPos)).1 (((h x hx).1.neg.add (integrable_const _)).add hP)).1
  have h2 : Integrable fun y => gffKernel x y * f y := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun y hy => ?_).1
      (h1.mul_bdd (c := C) hf.1.aestronglyMeasurable (ae_of_all _ hf.2.1))
    by_contra h
    exact hy (by simp [hf.2.2 y (by simpa using h)])
  simpa [pinnedPotential, DOZZ.integral_gffKernel_circleMeasure] using integral_mul_pinnedDensity hf hKx h2 (integrable_gffKernel_circleMeasure 0 0 x)

/-- The energy pairing of pinned densities. -/
theorem equatorHeat_pairing : MemLp (equatorHeat f) 2 scaleMeasure ∧ ∀ g, IsBoundedDensity R C g →
    2 / Real.pi * ∫ q, equatorHeat f q * equatorHeat g q ∂scaleMeasure = ∫ x, ∫ y, f x * gffKernel x y * g y := by
  have hne : ∀ᵐ p ∂(pinnedMeasure R).prod (pinnedMeasure R), pinnedPos p.1 ≠ pinnedPos p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (measurable_pinnedPos.comp measurable_fst)
      (measurable_pinnedPos.comp measurable_snd)).compl).2 (ae_of_all _ fun s => (ae_pinnedPos_ne (pinnedPos s)).mono fun _ h => h)
  have hker := integrable_pinned_kernels hR measurable_pinnedPos (ae_norm_pinnedPos_le hR)
  have hL {f : ℂ → ℝ} (hf : IsBoundedDensity R C f) : MemLp (equatorHeat f) 2 scaleMeasure := by
    obtain ⟨a, ha⟩ := pinnedDensity_bound hf
    exact heatMap_pinnedDensity hf ▸ (heatMap_energy measurable_pinnedPos (measurable_pinnedDensity hf) ha hker.1 hne (integral_pinnedDensity hf)).1
  refine ⟨hL hf, fun g hg => ?_⟩
  obtain ⟨a', ha⟩ := pinnedDensity_bound hf
  obtain ⟨b, hb⟩ := pinnedDensity_bound hg
  have h := (heatMap_energy measurable_pinnedPos (measurable_pinnedDensity hf) (fun s => (ha s).trans (le_max_left a' b)) hker.1 hne
    (integral_pinnedDensity hf)).2 _ (measurable_pinnedDensity hg) (fun s => (hb s).trans (le_max_right a' b))
    (heatMap_pinnedDensity hg ▸ hL hg)
  rw [heatMap_pinnedDensity hf, heatMap_pinnedDensity hg] at h
  rw [h]
  let F := pinnedDensity f
  let G := pinnedDensity g
  have hFm := measurable_pinnedDensity hf
  have hGm := measurable_pinnedDensity hg
  have hmul {S : Type} [MeasurableSpace S] {n : Measure S} [IsFiniteMeasure n] {φ : S × (ℂ ⊕ ℂ) → ℝ}
      (hφ : Integrable φ (n.prod (pinnedMeasure R))) : Integrable (fun p => φ p * G p.2) (n.prod (pinnedMeasure R)) :=
    hφ.mul_bdd (c := b) (hGm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hb p.2)
  let a := pinnedPotential R g
  obtain ⟨ham, ha1, haE⟩ := pinnedPotential_spec hR hg
  have hσ : ∀ᵐ u ∂circleMeasure 0 0, ‖u‖ ≤ R := (ae_mem_sphere_circleMeasure 0 0).mono fun u hu =>
    (show ‖u‖ = 1 by simpa using hu).trans_le hR
  have ha0 : ∫ u, a u ∂circleMeasure 0 0 = 0 := by
    simp only [a, pinnedPotential]
    rw [integral_integral_swap (hmul (integrable_pinned_kernels hR measurable_id hσ).2.1)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
    simp only [integral_mul_const, show ∀ u, gffKernel u (pinnedPos s) = gffKernel (pinnedPos s) u from fun u => by
      unfold gffKernel; rw [norm_sub_rev]; ring, DOZZ.integral_gffKernel_circleMeasure, zero_mul, Pi.zero_apply]
  have hFG {φ : (ℂ ⊕ ℂ) × (ℂ ⊕ ℂ) → ℝ} (hφ : Integrable φ ((pinnedMeasure R).prod (pinnedMeasure R))) :
      Integrable (fun p => φ p * (F p.1 * G p.2)) ((pinnedMeasure R).prod (pinnedMeasure R)) :=
    ((hmul hφ).mul_bdd (c := a') (hFm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => ha p.1)).congr
      (ae_of_all _ fun p => by simp only [F, Function.comp]; ring)
  have hball : IsFiniteMeasure ((volume : Measure ℂ).restrict (Metric.closedBall 0 R)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_ne_top
  have haf : Integrable fun x => a x * f x := by
    refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 R) fun x hx => ?_).1
      ((ha1 (n := volume.restrict (Metric.closedBall 0 R)) ((ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono
        fun x hx => by simpa using hx)).mul_bdd (c := C) hf.1.aestronglyMeasurable (ae_of_all _ hf.2.1))
    by_contra h
    exact hx (by simp [hf.2.2 x (by simpa using h)])
  have hS1 : ∫ p, gffKernel (pinnedPos p.1) (pinnedPos p.2) * (F p.1 * G p.2) ∂(pinnedMeasure R).prod (pinnedMeasure R) =
      ∫ x, a x * f x := by
    rw [integral_prod _ (hFG hker.2.1)]
    have := integral_mul_pinnedDensity hf ham haf (ha1 hσ)
    rw [ha0, mul_zero, sub_zero] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [pinnedPotential, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun s' => by ring)
  have hS2 : ∫ p, gffKernel (pinnedPos p.1) (pinnedPos p.2) * (F p.1 * G p.2) ∂(pinnedMeasure R).prod (pinnedMeasure R) =
      -∫ p, Real.log ‖pinnedPos p.1 - pinnedPos p.2‖ * (F p.1 * G p.2) ∂(pinnedMeasure R).prod (pinnedMeasure R) := by
    have hFi : Integrable F (pinnedMeasure R) := .of_bound hFm.aestronglyMeasurable a' (ae_of_all _ ha)
    have hGi : Integrable G (pinnedMeasure R) := .of_bound hGm.aestronglyMeasurable b (ae_of_all _ hb)
    rw [eq_neg_iff_add_eq_zero, ← integral_add (hFG hker.2.1) (hFG hker.1), integral_congr_ae (ae_of_all _ fun p => show _ =
      Real.log (normPlus (pinnedPos p.1)) * F p.1 * G p.2 + F p.1 * (Real.log (normPlus (pinnedPos p.2)) * G p.2) by
        simp only [gffKernel]; ring),
      integral_add ((hker.2.2.mul_bdd (c := a') hFm.aestronglyMeasurable (ae_of_all _ ha)).mul_prod hGi)
        (hFi.mul_prod (hker.2.2.mul_bdd (c := b) hGm.aestronglyMeasurable (ae_of_all _ hb))),
      integral_prod_mul (fun s => Real.log (normPlus (pinnedPos s)) * F s), integral_prod_mul F fun s => Real.log (normPlus (pinnedPos s)) * pinnedDensity g s,
      show ∫ s, F s ∂_ = 0 from integral_pinnedDensity hf, show ∫ s, G s ∂_ = 0 from integral_pinnedDensity hg, mul_zero, zero_mul, add_zero]
  have hS3 x : a x * f x = ∫ y, f x * gffKernel x y * g y := by
    by_cases hx : ‖x‖ ≤ R
    · rw [show a x = _ from haE x hx, mul_comm, ← integral_const_mul]
      simp only [mul_assoc]
    · simp [hf.2.2 x (not_le.1 hx)]
  simp only [← hS3]
  rw [← hS1, hS2]
  change 2 / Real.pi * (-(Real.pi / 2) * ∫ p : (ℂ ⊕ ℂ) × (ℂ ⊕ ℂ), _ * (F p.1 * G p.2) ∂_) = _
  have := Real.pi_pos
  field_simp

omit hf in
/-- The energy is controlled by the `L¹` norm on densities with a common bound and support. -/
theorem exists_energy_bound (C : ℝ) : ∃ K, ∀ f, IsBoundedDensity R C f →
    |∫ x, ∫ y, f x * gffKernel x y * f y| ≤ K * ∫ x, |f x| := by
  obtain ⟨A, hA, h⟩ := exists_log_potential_bound hR
  have hP := (integrable_pinned_kernels hR measurable_pinnedPos (ae_norm_pinnedPos_le hR)).2.2
  have hl {z : ℂ} (hz : ‖z‖ ≤ R) : 0 ≤ Real.log (normPlus z) ∧ Real.log (normPlus z) ≤ Real.log R :=
    ⟨Real.log_nonneg (le_max_left _ _), Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hR hz)⟩
  refine ⟨C * (A + 2 * Real.log R * (pinnedMeasure R).real univ), fun f hf => ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf.2.1 0)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hf.integrable.abs.const_mul _) (ae_of_all _ fun x => ?_)).trans_eq (integral_const_mul _ _)
  by_cases hx : ‖x‖ ≤ R
  · have hKx : Measurable (gffKernel x) := by unfold gffKernel normPlus; fun_prop
    have hm : Measurable fun s => |gffKernel x (pinnedPos s)| := continuous_abs.measurable.comp (hKx.comp measurable_pinnedPos)
    have hi : Integrable (fun s => gffKernel x (pinnedPos s)) (pinnedMeasure R) :=
      ((h x hx).1.neg.add (integrable_const _)).add hP
    have h1 : ∫ y in Metric.closedBall 0 R, |gffKernel x y| ≤ A + 2 * Real.log R * (pinnedMeasure R).real univ := by
      have h2 := integral_pinnedMeasure hm hi.abs
      have h3 : 0 ≤ ∫ u, |gffKernel x (pinnedPos (Sum.inr u))| ∂circleMeasure 0 0 := integral_nonneg fun _ => abs_nonneg _
      have h4 := integral_mono_ae hi.abs ((h x hx).1.abs.add (integrable_const (2 * Real.log R)))
        ((ae_norm_pinnedPos_le hR).mono fun s hs => by
          have h5 := hl hx
          have h6 := hl hs
          simp only [Pi.add_apply, gffKernel]
          have := abs_le.1 (le_refl |Real.log ‖x - pinnedPos s‖|)
          exact abs_le.2 (by constructor <;> linarith))
      rw [integral_add' (h x hx).1.abs (integrable_const _), integral_const, smul_eq_mul] at h4
      have h5 := (h x hx).2
      change _ = (∫ y in _, |gffKernel x y|) + _ at h2
      linarith
    have h2 := norm_integral_le_of_norm_le (f := fun y => f x * gffKernel x y * f y) (μ := volume.restrict (Metric.closedBall 0 R))
      (((integrable_pinnedMeasure hm).1 hi.abs).1.const_mul (|f x| * C)) (ae_of_all _ fun y => by
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf.2.1 y) (abs_nonneg _)) (abs_nonneg _))
    rw [setIntegral_mul_density hf fun y => f x * gffKernel x y] at h2
    refine h2.trans ((integral_const_mul _ _).trans_le ?_)
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (f x)) hC)
    simp only [Function.comp, pinnedPos, Sum.elim_inl, id]
    linarith
  · simp [hf.2.2 x (not_le.1 hx)]

/-- The Hilbert space vector of a planar density; its pairings are the covariances of the pinned field. -/
def equatorVec (f : ℂ → ℝ) : Lp ℝ 2 scaleMeasure := by
  classical exact if h : MemLp (equatorHeat f) 2 scaleMeasure then √(2 / Real.pi) • h.toLp else 0

theorem inner_equatorVec {C' : ℝ} (hg : IsBoundedDensity R C' g) :
    inner ℝ (equatorVec f) (equatorVec g) = ∫ x, ∫ y, f x * gffKernel x y * g y := by
  have hf' : IsBoundedDensity R (max C C') f := ⟨hf.1, fun x => (hf.2.1 x).trans (le_max_left _ _), hf.2.2⟩
  have hg' : IsBoundedDensity R (max C C') g := ⟨hg.1, fun x => (hg.2.1 x).trans (le_max_right _ _), hg.2.2⟩
  obtain ⟨h1, h2⟩ := equatorHeat_pairing hR hf'
  obtain ⟨h3, -⟩ := equatorHeat_pairing hR hg'
  rw [equatorVec, equatorVec, dite_eq_left h1, dite_eq_left h3, inner_smul_left, inner_smul_right, L2.inner_def, ← h2 g hg', ← mul_assoc]
  congr 1
  · exact Real.mul_self_sqrt (by positivity)
  · refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, h3.coeFn_toLp] with q h4 h5
    simp [h4, h5, mul_comm]

omit hR in
theorem equatorHeat_add_mul {C' : ℝ} (hg : IsBoundedDensity R C' g) (c : ℝ) :
    equatorHeat (fun x => f x + c * g x) = equatorHeat f + c • equatorHeat g := by
  ext q
  have h {C : ℝ} {f : ℂ → ℝ} (hf : IsBoundedDensity R C f) : Integrable fun x => Real.exp (-(2 * |q.1| * ‖x - q.2‖ ^ 2)) * f x :=
    hf.integrable.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  simp only [equatorHeat, mul_add, mul_left_comm _ c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add (h hf) ((h hg).const_mul c), integral_add hf.integrable (hg.integrable.const_mul c), integral_const_mul, integral_const_mul]
  ring

theorem equatorVec_add_mul {C' : ℝ} (hg : IsBoundedDensity R C' g) (c : ℝ) :
    equatorVec (fun x => f x + c * g x) = equatorVec f + c • equatorVec g := by
  have h1 := (equatorHeat_pairing hR hf).1
  have h2 := (equatorHeat_pairing hR hg).1
  have h3 : MemLp (equatorHeat fun x => f x + c * g x) 2 scaleMeasure :=
    equatorHeat_add_mul hf hg c ▸ h1.add (h2.const_smul c)
  rw [equatorVec, equatorVec, equatorVec, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, smul_comm c, ← smul_add]
  congr 1
  exact (MemLp.toLp_congr _ (h1.add (h2.const_smul c)) (.of_eq (equatorHeat_add_mul hf hg c))).trans
    (by rw [MemLp.toLp_add h1 (h2.const_smul c), MemLp.toLp_const_smul])

omit hR in
theorem IsBoundedDensity.mono {R' C' : ℝ} (hR : R ≤ R') (hC : C ≤ C') : IsBoundedDensity R' C' f :=
  ⟨hf.1, fun x => (hf.2.1 x).trans hC, fun x hx => hf.2.2 x (hR.trans_lt hx)⟩

omit hf hR in
theorem exists_isBoundedDensity (f : TestFn) : ∃ R, 1 ≤ R ∧ ∀ R', R ≤ R' → ∃ C, IsBoundedDensity R' C f := by
  obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.contDiff.continuous
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 1, le_max_right _ _, fun R' hR => ⟨C, f.contDiff.continuous.measurable, hC, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩⟩
  exact absurd (mem_closedBall_zero_iff.1 (hr h)) (not_le.2 ((le_max_left _ _).trans_lt (hR.trans_lt hx)))

end DOZZ.Proofs

namespace DOZZ

open Proofs

/-- The test functions embedded in the Hilbert space of the pinned field. -/
def equatorKernelLimitMap : TestFn →ₗ[ℝ] Lp ℝ 2 scaleMeasure where
  toFun f := equatorVec f
  map_add' f g := by
    obtain ⟨R, hR, hf⟩ := exists_isBoundedDensity f
    obtain ⟨R', -, hg⟩ := exists_isBoundedDensity g
    obtain ⟨_, hf⟩ := hf _ (le_max_left R R')
    obtain ⟨_, hg⟩ := hg _ (le_max_right R R')
    have h := equatorVec_add_mul (hR.trans (le_max_left _ _)) hf hg 1
    simp only [one_mul, one_smul] at h
    exact h
  map_smul' c f := by
    obtain ⟨R, hR, hf⟩ := exists_isBoundedDensity f
    obtain ⟨_, hf⟩ := hf _ le_rfl
    have h0 : IsBoundedDensity R 0 (fun _ : ℂ => (0 : ℝ)) := ⟨measurable_const, by simp, by simp⟩
    have h := equatorVec_add_mul hR h0 h0 1
    have h2 := equatorVec_add_mul hR h0 hf c
    simp only [mul_zero, add_zero, one_smul, left_eq_add] at h
    simp only [h, zero_add] at h2
    exact h2

theorem inner_equatorKernelLimitMap_eq_gffCov (f g : TestFn) :
    inner ℝ (equatorKernelLimitMap f) (equatorKernelLimitMap g) = gffCov f g := by
  obtain ⟨R, hR, hf⟩ := exists_isBoundedDensity f
  obtain ⟨R', -, hg⟩ := exists_isBoundedDensity g
  obtain ⟨_, hf⟩ := hf _ (le_max_left R R')
  obtain ⟨_, hg⟩ := hg _ (le_max_right R R')
  exact inner_equatorVec (hR.trans (le_max_left _ _)) hf hg

theorem gffCov_self_nonneg (f : TestFn) : 0 ≤ gffCov f f :=
  inner_equatorKernelLimitMap_eq_gffCov f f ▸ real_inner_self_nonneg

end DOZZ
