module

public import HypoellipticAleksandrov.Parabolic.DensityNearOneGeometry
public import HypoellipticAleksandrov.Parabolic.ParabolicMollifierJetCauchy
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Positivity

/-!
# Measure bookkeeping for the near-one density argument

This module proves the finite-support parabolic norm bound and the exact
strict-sublevel complement identity used by the near-one density-to-point
argument.  It has no coefficient, ABP, or density-to-point conclusion.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem parabolicExponent_ne_zero d : parabolicExponent d ≠ 0 := by
  simp [parabolicExponent]

/-- The local open ABP cylinder is measurable. -/
theorem measurableSet_localABPInterior {d} (v0 : PDE.Vec d) :
    MeasurableSet (localABPInterior v0) := (parabolicAffine_measurableEmbedding (d := d)
    (by norm_num : 0 < (1 / 2 : Real))).measurableSet_image'
      (measurableSet_parabolicInterior 1 0)

/-- The normalized open coordinate box has volume `2^d`. -/
theorem volume_parabolicBox_one_toReal d :
    (volume (parabolicBox 1 1 0 (0 : PDE.Vec d))).toReal = 2 ^ d := by
  simpa using volume_parabolicBox_toReal (d := d) (vartheta := 1) (r := 1)
    (t₀ := 0) (v₀ := 0) (by norm_num) (by norm_num)

/-- The normalized open coordinate box has finite volume. -/
theorem volume_parabolicBox_one_ne_top d :
    volume (parabolicBox 1 1 0 (0 : PDE.Vec d)) ≠ ∞ := by
  intro htop
  have hpos : 0 < (volume (parabolicBox 1 1 0 (0 : PDE.Vec d))).toReal := by
    rw [volume_parabolicBox_one_toReal]
    positivity
  rw [htop, ENNReal.toReal_top] at hpos
  linarith

/-- Real-valued corollary of the finite-support parabolic norm estimate. -/
theorem parabolicLpNormOn_le_of_norm_le_indicator
    (d : ℕ) (f : TimeVelocity d → Real) (s E : Set (TimeVelocity d)) (M : Real) (hf : AEStronglyMeasurable f (volume.restrict s)) (hs : MeasurableSet s) (hE : MeasurableSet E) (hM : 0 ≤ M)
    (hfinite : volume (s ∩ E) ≠ ∞)
    (hbound : ∀ z ∈ s, ‖f z‖ ≤ E.indicator (fun _ ↦ M) z) :
    parabolicLpNormOn d f s ≤
      M * Real.rpow (volume (s ∩ E)).toReal (1 / (d + 1)) := by
  have hraw := by
    have hmono : eLpNorm f (parabolicExponent d) (volume.restrict s) ≤
        eLpNorm (E.indicator fun _ ↦ M)
          (parabolicExponent d) (volume.restrict s) :=
      eLpNorm_mono_ae hf (ae_restrict_of_forall_mem hs (by
        intro z hz
        by_cases hzE : z ∈ E
        · simpa [Set.indicator_of_mem hzE, Real.norm_eq_abs, abs_of_nonneg hM]
            using hbound z hz
        · simpa [Set.indicator_of_notMem hzE, norm_zero] using hbound z hz))
    calc
      parabolicELpNormOn d f s = eLpNorm f (parabolicExponent d) (volume.restrict s) := rfl
      _ ≤ eLpNorm (E.indicator fun _ ↦ M)
          (parabolicExponent d) (volume.restrict s) := hmono
      _ = ‖M‖ₑ * volume.restrict s E ^ (1 / (parabolicExponent d).toReal) :=
        eLpNorm_indicator_const hE.nullMeasurableSet (parabolicExponent_ne_zero d)
          (HypoellipticAleksandrov.Parabolic.ParabolicW12Function.parabolicExponent_ne_top d)
      _ = ENNReal.ofReal M * volume (s ∩ E) ^ (1 / ((d : Real) + 1)) := by
        rw [Measure.restrict_apply hE, inter_comm, parabolicExponent_toReal]
        rw [Real.enorm_of_nonneg hM]
  have hright : ENNReal.ofReal M * volume (s ∩ E) ^ (1 / ((d : Real) + 1)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinite)
  have hreal := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hright hraw) hright).mpr hraw
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
    ← ENNReal.toReal_rpow] at hreal
  exact hreal

/-- The strict sublevel set is measurable relative to the unit box under the
local `C²` regularity supplied to `DensityToPoint`. -/
theorem measurableSet_parabolicBox_inter_lt_one_of_contDiffOn
    d U (u : TimeVelocity d → Real)
    (hQU : parabolicBox 1 1 0 0 ⊆ U)
    (hu : ContDiffOn Real 2 u U) :
    MeasurableSet (parabolicBox 1 1 0 0 ∩ {z | u z < 1}) :=
      ((hu.continuousOn.mono hQU).isOpen_inter_preimage
        (isOpen_parabolicBox 1 1 0 0) isOpen_Iio).measurableSet

section
variable (d : ℕ) (rho : Real) (hrho : 0 ≤ rho) (U : Set (TimeVelocity d))
  (u : TimeVelocity d → Real) (hQU : parabolicBox 1 1 0 (0 : PDE.Vec d) ⊆ U)
  (hu : ContDiffOn Real 2 u U)
  (hu_nonneg : IsNonnegativeOn u (parabolicBox 1 1 0 (0 : PDE.Vec d))) (v0 : PDE.Vec d)
  (hv0 : v0 ∈ velocityClosedCube 0 (1 / 2 : Real))
include hrho hQU hu hu_nonneg hv0

/-- The local weighted positive source is controlled by the strict low-set
volume, with no coefficient or ABP premise. -/
theorem parabolicLpNormOn_localABP_weighted_one_sub_le :
    parabolicLpNormOn d
        (fun z ↦ Real.exp (rho * (z.1 - 3 / 4)) * (rho * max (1 - u z) 0))
        (localABPInterior v0) ≤
      rho * Real.exp (rho / 4) *
        Real.rpow (volume (parabolicBox 1 1 0 0 ∩ {z | u z < 1})).toReal
          (1 / (d + 1)) := by
  let Q : Set (TimeVelocity d) := parabolicBox 1 1 0 0
  let E := Q ∩ {z | u z < 1}
  let f := fun z ↦
    Real.exp (rho * (z.1 - 3 / 4)) * (rho * max (1 - u z) 0)
  have hM : 0 ≤ rho * Real.exp (rho / 4) := mul_nonneg hrho (Real.exp_pos _).le
  have hbound : ∀ z ∈ localABPInterior v0, ‖f z‖ ≤
      E.indicator (fun _ ↦ rho * Real.exp (rho / 4)) z := by
    rintro z ⟨w, hw, rfl⟩
    have hzQ :=
      localABPInterior_subset_parabolicBox_one hv0 ⟨w, hw, rfl⟩
    by_cases hlow : u (localABPAffine v0 w) < 1
    · have hzE : localABPAffine v0 w ∈ E := ⟨hzQ, hlow⟩
      rw [Set.indicator_of_mem hzE]
      rw [Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ Real.exp (rho * ((localABPAffine v0 w).1 - 3 / 4)) * (rho * max (1 - u (localABPAffine v0 w)) 0) from by
            positivity)]
      have hmax : max (1 - u (localABPAffine v0 w)) 0 ≤ 1 := by
        apply max_le
        · linarith [hu_nonneg (localABPAffine v0 w) hzQ]
        · norm_num
      rcases mem_parabolicInterior_iff.mp hw with ⟨hw0, hw1, hwv⟩
      have htime : rho * ((localABPAffine v0 w).1 - 3 / 4) ≤ rho / 4 := by
        dsimp [localABPAffine, parabolicAffine]
        nlinarith [mul_le_mul_of_nonneg_left hw1.le hrho]
      calc
        Real.exp (rho * ((localABPAffine v0 w).1 - 3 / 4)) *
            (rho * max (1 - u (localABPAffine v0 w)) 0) ≤
            Real.exp (rho * ((localABPAffine v0 w).1 - 3 / 4)) * (rho * 1) := by
          gcongr
        _ ≤ Real.exp (rho / 4) * (rho * 1) := by
          gcongr
        _ = rho * Real.exp (rho / 4) := by ring
    · rw [Set.indicator_of_notMem]
      · have hfzero : f (localABPAffine v0 w) = 0 := by
          grind
        rw [hfzero, norm_zero]
      · rintro ⟨_, hzlow⟩
        exact hlow hzlow
  have hnorm := parabolicLpNormOn_le_of_norm_le_indicator d f
    (localABPInterior v0) E (rho * Real.exp (rho / 4))
    (show AEStronglyMeasurable f (volume.restrict (localABPInterior v0)) from
      (show ContinuousOn f (localABPInterior v0) from
        (by fun_prop : Continuous (fun z =>
          Real.exp (rho * (z.1 - 3 / 4)))).continuousOn.mul
          (continuousOn_const.mul
            ((continuousOn_const.sub (hu.continuousOn.mono
              ((localABPInterior_subset_parabolicBox_one hv0).trans hQU))).sup
                continuousOn_const))).aestronglyMeasurable
                  (measurableSet_localABPInterior v0))
    (measurableSet_localABPInterior v0)
      (measurableSet_parabolicBox_inter_lt_one_of_contDiffOn d U u hQU hu) hM (by
      apply measure_ne_top_of_subset (show localABPInterior v0 ∩ E ⊆ Q by
        intro z hz
        exact hz.2.1)
      exact volume_parabolicBox_one_ne_top d) hbound
  calc
    parabolicLpNormOn d f (localABPInterior v0) ≤
        rho * Real.exp (rho / 4) *
          Real.rpow (volume (localABPInterior v0 ∩ E)).toReal
            (1 / ((d : Real) + 1)) := hnorm
    _ ≤ rho * Real.exp (rho / 4) *
          Real.rpow (volume E).toReal (1 / ((d : Real) + 1)) := by
      apply mul_le_mul_of_nonneg_left
      · apply Real.rpow_le_rpow ENNReal.toReal_nonneg
        · refine ENNReal.toReal_mono ?_
            (measure_mono inter_subset_right)
          apply measure_ne_top_of_subset (show E ⊆ Q by
            intro z hz
            exact hz.1)
          exact volume_parabolicBox_one_ne_top d
        · positivity
      · exact hM
    _ = _ := rfl

/-- The exponential factor in the local ABP conclusion cancels exactly with
the weighted-source estimate. -/
theorem exp_neg_quarter_mul_parabolicLpNormOn_localABP_weighted_one_sub_le :
    Real.exp (-rho / 4) *
        parabolicLpNormOn d
          (fun z ↦ Real.exp (rho * (z.1 - 3 / 4)) * (rho * max (1 - u z) 0))
          (localABPInterior v0) ≤
      rho * Real.rpow (volume (parabolicBox 1 1 0 0 ∩ {z | u z < 1})).toReal
        (1 / (d + 1)) := by
  have h := parabolicLpNormOn_localABP_weighted_one_sub_le d rho hrho U u hQU hu
    hu_nonneg v0 hv0
  have hcancel : Real.exp (-rho / 4) * Real.exp (rho / 4) = 1 := by
    calc
      Real.exp (-rho / 4) * Real.exp (rho / 4) =
          Real.exp (-rho / 4 + rho / 4) := (Real.exp_add _ _).symm
      _ = Real.exp 0 := by
        congr 1
        ring
      _ = 1 := Real.exp_zero
  calc
    Real.exp (-rho / 4) * parabolicLpNormOn d
        (fun z ↦ Real.exp (rho * (z.1 - 3 / 4)) * (rho * max (1 - u z) 0))
        (localABPInterior v0) ≤
        Real.exp (-rho / 4) *
          (rho * Real.exp (rho / 4) *
            Real.rpow (volume (parabolicBox 1 1 0 0 ∩ {z | u z < 1})).toReal
              (1 / ((d : Real) + 1))) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = rho * Real.rpow
        (volume (parabolicBox 1 1 0 0 ∩ {z | u z < 1})).toReal
          (1 / ((d : Real) + 1)) := by
      grind

end

end HypoellipticAleksandrov.Parabolic

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-!
# Source bookkeeping for the near-one density argument

This module combines the supplied source and the near-one deficit in the
literal local parabolic norm.  It contains no PDE, ABP, or density argument.
-/

private theorem memLp_restrict_of_continuousOn_unit_collar
    {d} {U}
    {f : TimeVelocity d → Real} {s}
    (hclosed :
      parabolicClosedBox 1 1 0 0 ⊆ U)
    (hf : ContinuousOn f U)
    (hs :
      s ⊆ parabolicClosedBox 1 1 0 0) :
    MemLp f (parabolicExponent d) (volume.restrict s) := by
  let K :=
    parabolicClosedBox 1 1 0 (0 : PDE.Vec d)
  have hKcompact :=
    isCompact_parabolicClosedBox 1 1 0 (0 : PDE.Vec d)
  have hKmeas := hKcompact.measurableSet
  have hfK := hf.mono hclosed
  letI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hKcompact.measure_lt_top⟩
  obtain ⟨M, hM⟩ := hKcompact.exists_bound_of_continuousOn hfK
  have hfKmem :
      MemLp f (parabolicExponent d) (volume.restrict K) := by
    refine MemLp.of_bound (hfK.aestronglyMeasurable hKmeas) M ?_
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    exact hM z hz
  exact hfKmem.mono_measure (Measure.restrict_mono_set volume hs)

/-- The exponentially weighted local norm of the supplied source plus the
near-one deficit forcing is bounded by the literal unit-box source norm and
the strict-low-set error. -/
theorem
    exp_neg_quarter_mul_parabolicLpNormOn_localABP_weighted_source_add_one_sub_le
    d (hd : 0 < d) rho (hrho : 0 ≤ rho)
    U Fsrc u
    (hclosed :
      parabolicClosedBox 1 1 0 0 ⊆ U)
    (hu : ContDiffOn Real 2 u U)
    (hFsrc : ContinuousOn Fsrc U)
    (hu_nonneg :
      IsNonnegativeOn u (parabolicBox 1 1 0 0))
    (hFsrc_nonneg :
      IsNonnegativeOn Fsrc (parabolicBox 1 1 0 0))
    v0
    (hv0 :
      v0 ∈ velocityClosedCube 0 (1 / 2)) :
    Real.exp (-rho / 4) *
        parabolicLpNormOn d
          (fun z ↦ Real.exp (rho * (z.1 - 3 / 4)) *
            (Fsrc z + rho * max (1 - u z) 0))
          (localABPInterior v0) ≤
      parabolicLpNormOn d Fsrc
          (parabolicBox 1 1 0 0) +
        rho * Real.rpow
          (volume
            (parabolicBox 1 1 0 0 ∩
              {z | u z < 1})).toReal
          (1 / (d + 1)) := by
  let Q :=
    parabolicBox 1 1 0 (0 : PDE.Vec d)
  let K :=
    parabolicClosedBox 1 1 0 (0 : PDE.Vec d)
  let L := localABPInterior v0
  let E := Q ∩ {z | u z < 1}
  let W : TimeVelocity d → Real :=
    fun z ↦ Real.exp (rho * (z.1 - 3 / 4))
  let S := fun z ↦ W z * Fsrc z
  let D := fun z ↦ W z * (rho * max (1 - u z) 0)
  let T :=
    fun z ↦ W z * (Fsrc z + rho * max (1 - u z) 0)
  have hQK : Q ⊆ K := by
    rintro ⟨t, v⟩ ⟨⟨ht0, ht1⟩, hv⟩
    exact ⟨⟨ht0.le, ht1.le⟩, fun i ↦ (hv i).le⟩
  have hLQ := localABPInterior_subset_parabolicBox_one hv0
  have hLK := hLQ.trans hQK
  have hLmeas := measurableSet_localABPInterior v0
  have hW : Continuous W := by
    fun_prop
  have hFQmem :=
    memLp_restrict_of_continuousOn_unit_collar hclosed hFsrc hQK
  have hSmem :=
    memLp_restrict_of_continuousOn_unit_collar hclosed (hW.continuousOn.mul hFsrc) hLK
  have hDmem : MemLp D (parabolicExponent d) (volume.restrict L) :=
    memLp_restrict_of_continuousOn_unit_collar hclosed (by
      exact hW.continuousOn.mul (continuousOn_const.mul
        ((continuousOn_const.sub hu.continuousOn).sup continuousOn_const))) hLK
  have hStop := hSmem.eLpNorm_ne_top
  have hDtop := hDmem.eLpNorm_ne_top
  have hdENN : (1 : ENNReal) ≤ d := by
    exact_mod_cast hd
  have hT : T = S + D := by
    funext z
    dsimp
    ring
  have htriENN :
      parabolicELpNormOn d T L ≤
        parabolicELpNormOn d S L + parabolicELpNormOn d D L := by
    rw [hT]
    refine eLpNorm_add_le ?_
    calc
      (1 : ENNReal) ≤ d := hdENN
      _ ≤ (d : ENNReal) + 1 := le_add_of_nonneg_right bot_le
      _ = parabolicExponent d := rfl
  have htriRealRaw := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hStop, hDtop⟩) htriENN
  have htriReal :
      parabolicLpNormOn d T L ≤
        parabolicLpNormOn d S L + parabolicLpNormOn d D L := by
    rw [ENNReal.toReal_add hStop hDtop] at htriRealRaw
    exact htriRealRaw
  have hsourcePointwise :
      ∀ z ∈ L, ‖S z‖ ≤ ‖Real.exp (rho / 4) * Fsrc z‖ := by
    intro z hz
    have hzQ := hLQ hz
    have hweight :
        Real.exp (rho * (z.1 - 3 / 4)) ≤ Real.exp (rho / 4) :=
      Real.exp_le_exp.mpr (by
        have hbase : z.1 - 3 / 4 ≤ 1 / 4 := by
          linarith [hzQ.1.2]
        have hmul := mul_le_mul_of_nonneg_left hbase hrho
        nlinarith)
    have hFz := hFsrc_nonneg z hzQ
    calc
      ‖Real.exp (rho * (z.1 - 3 / 4)) * Fsrc z‖ =
          Real.exp (rho * (z.1 - 3 / 4)) * Fsrc z := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hFz)]
      _ ≤ Real.exp (rho / 4) * Fsrc z :=
        mul_le_mul_of_nonneg_right hweight hFz
      _ = ‖Real.exp (rho / 4) * Fsrc z‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hFz)]
  have hSmono :
      parabolicELpNormOn d S L ≤
        eLpNorm (Real.exp (rho / 4) * Fsrc ·)
          (parabolicExponent d) (volume.restrict L) := eLpNorm_mono_ae hSmem.aestronglyMeasurable
      (ae_restrict_of_forall_mem hLmeas hsourcePointwise)
  have hFLQ :
      parabolicELpNormOn d Fsrc L ≤ parabolicELpNormOn d Fsrc Q := eLpNorm_mono_measure Fsrc (Measure.restrict_mono_set volume hLQ)
  have hsourceRealRaw := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFQmem.eLpNorm_ne_top) (by
    calc
      parabolicELpNormOn d S L ≤
          eLpNorm (Real.exp (rho / 4) * Fsrc ·)
            (parabolicExponent d) (volume.restrict L) := hSmono
      _ = ENNReal.ofReal (Real.exp (rho / 4)) *
          parabolicELpNormOn d Fsrc L := by
        change eLpNorm (Real.exp (rho / 4) • Fsrc)
          (parabolicExponent d) (volume.restrict L) =
          ENNReal.ofReal (Real.exp (rho / 4)) *
            eLpNorm Fsrc (parabolicExponent d) (volume.restrict L)
        rw [eLpNorm_const_smul,
          Real.enorm_of_nonneg (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (rho / 4)) *
          parabolicELpNormOn d Fsrc Q :=
        mul_le_mul_right hFLQ _)
  have hsourceReal :
      parabolicLpNormOn d S L ≤
        Real.exp (rho / 4) * parabolicLpNormOn d Fsrc Q := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      at hsourceRealRaw
    exact hsourceRealRaw
  have hcancel : Real.exp (-rho / 4) * Real.exp (rho / 4) = 1 := by
    calc
      Real.exp (-rho / 4) * Real.exp (rho / 4) =
          Real.exp (-rho / 4 + rho / 4) := (Real.exp_add _ _).symm
      _ = Real.exp 0 := by
        congr 1
        ring
      _ = 1 := Real.exp_zero
  have hsourceCancelled :
      Real.exp (-rho / 4) * parabolicLpNormOn d S L ≤
        parabolicLpNormOn d Fsrc Q := by
    calc
      Real.exp (-rho / 4) * parabolicLpNormOn d S L ≤
          Real.exp (-rho / 4) *
            (Real.exp (rho / 4) * parabolicLpNormOn d Fsrc Q) :=
        mul_le_mul_of_nonneg_left hsourceReal (Real.exp_pos _).le
      _ = parabolicLpNormOn d Fsrc Q := by
        rw [← mul_assoc, hcancel, one_mul]
  have hdeficit :=
    exp_neg_quarter_mul_parabolicLpNormOn_localABP_weighted_one_sub_le
      d rho hrho U u (hQK.trans hclosed) hu hu_nonneg v0 hv0
  have hdeficit' := hdeficit
  calc
    Real.exp (-rho / 4) * parabolicLpNormOn d T L ≤
        Real.exp (-rho / 4) *
          (parabolicLpNormOn d S L + parabolicLpNormOn d D L) :=
      mul_le_mul_of_nonneg_left htriReal (Real.exp_pos _).le
    _ = Real.exp (-rho / 4) * parabolicLpNormOn d S L +
        Real.exp (-rho / 4) * parabolicLpNormOn d D L := by ring
    _ ≤ parabolicLpNormOn d Fsrc Q +
        rho * Real.rpow (volume E).toReal (1 / ((d : Real) + 1)) :=
      add_le_add hsourceCancelled hdeficit'
    _ = _ := rfl

end HypoellipticAleksandrov.Parabolic
