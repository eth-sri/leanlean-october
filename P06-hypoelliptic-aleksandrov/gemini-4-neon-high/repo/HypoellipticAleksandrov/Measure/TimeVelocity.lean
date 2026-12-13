module

public import HypoellipticAleksandrov.Measure.IntervalUnion
public import HypoellipticAleksandrov.Parabolic.Geometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.Parabolic
open Filter
open MeasureTheory Set
open scoped ENNReal

/-- Contraction of a real coordinate about its prescribed centre. -/
def centeredCoordinateContraction (c zeta : Real) : Real -> Real :=
  fun x => c + zeta * (x - c)

/-- An open interval of the reference coordinate interval which contains the
prescribed contraction centre. -/
def IsClippedCoordinateInterval (c : Real) (I : Set Real) : Prop :=
  IsOpenSubinterval (Ioo (-1 : Real) 1) I /\ c ∈ I

private theorem isOpen_ordConnected_eq_Ioo_csInf_csSup (I : Set Real)
    (hIopen : IsOpen I) (hIord : I.OrdConnected) (hInonempty : I.Nonempty)
    (hIbelow : BddBelow I) (hIabove : BddAbove I) :
    I = Ioo (sInf I) (sSup I) := by
  apply Subset.antisymm
  · intro x hx
    have hinf := csInf_le hIbelow hx
    have hsup := le_csSup hIabove hx
    constructor
    · by_contra hnot
      have hxeq := le_antisymm (le_of_not_gt hnot) hinf
      rcases Metric.mem_nhds_iff.1 (hIopen.mem_nhds hx) with ⟨eps, heps, hball⟩
      have hleft := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |(x - eps / 2) - x| = eps / 2 := by
          rw [show (x - eps / 2) - x = -(eps / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
        rw [habs]
        linarith)
      have hle := csInf_le hIbelow hleft
      rw [← hxeq] at hle
      linarith
    · by_contra hnot
      have hxeq := le_antisymm (le_of_not_gt hnot) hsup
      rcases Metric.mem_nhds_iff.1 (hIopen.mem_nhds hx) with ⟨eps, heps, hball⟩
      have hright := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |(x + eps / 2) - x| = eps / 2 := by
          rw [show (x + eps / 2) - x = eps / 2 by ring,
            abs_of_pos (by linarith)]
        rw [habs]
        linarith)
      have hle := le_csSup hIabove hright
      rw [hxeq] at hle
      linarith
  · exact IsConnected.Ioo_csInf_csSup_subset
      ⟨hInonempty, hIord.isPreconnected⟩ hIbelow hIabove

private theorem clipped_coordinate_interval_data {c : Real} {I : Set Real}
    (hI : IsClippedCoordinateInterval c I) :
    BddBelow I ∧ BddAbove I ∧ I = Ioo (sInf I) (sSup I) ∧
      sInf I < c ∧ c < sSup I ∧ (-1 : Real) ≤ sInf I ∧ sSup I ≤ 1 := by
  have hIbelow : BddBelow I :=
    ⟨-1, fun x hx => (hI.1.2.2.2 hx).1.le⟩
  have hIabove : BddAbove I :=
    ⟨1, fun x hx => (hI.1.2.2.2 hx).2.le⟩
  have hIeq :=
    isOpen_ordConnected_eq_Ioo_csInf_csSup I hI.1.2.1 hI.1.2.2.1 hI.1.1
      hIbelow hIabove
  have hc : sInf I < c ∧ c < sSup I := by
    have hc' := hI.2
    rw [hIeq] at hc'
    exact hc'
  have hlow : (-1 : Real) ≤ sInf I := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    obtain ⟨x, hx, hxc⟩ := exists_between hlt
    have hxI : x ∈ I := by
      rw [hIeq]
      have hminus := (hI.1.2.2.2 hI.2).1
      exact ⟨hx, (hxc.trans hminus).trans hc.2⟩
    exact (not_lt_of_ge ((hI.1.2.2.2 hxI).1.le)) hxc
  have hupp : sSup I ≤ 1 := by
    by_contra hnot
    have hlt := lt_of_not_ge hnot
    obtain ⟨x, hcx, hx⟩ := exists_between hlt
    have hxI : x ∈ I := by
      rw [hIeq]
      exact ⟨hc.1.trans ((hI.1.2.2.2 hI.2).2.trans hcx), hx⟩
    exact (not_lt_of_ge ((hI.1.2.2.2 hxI).2.le)) hcx
  exact ⟨hIbelow, hIabove, hIeq, hc.1, hc.2, hlow, hupp⟩

/-- Centered coordinate contraction preserves clipped coordinate intervals. -/
theorem isClippedCoordinateInterval_centeredCoordinateContraction_image
    (c zeta : Real) (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    {I : Set Real} (hI : IsClippedCoordinateInterval c I) :
    IsClippedCoordinateInterval c
      (centeredCoordinateContraction c zeta '' I) := by
  rcases clipped_coordinate_interval_data hI with
    ⟨_, _, hIeq, hcinf, hcsup, hinf, hsup⟩
  rw [hIeq]
  unfold centeredCoordinateContraction
  have hone := sub_pos.mpr hzeta1
  have hleft : zeta * sInf I + (1 - zeta) * c < c := by
    nlinarith [mul_pos hzeta0 (sub_pos.mpr hcinf)]
  have hright : c < zeta * sSup I + (1 - zeta) * c := by
    nlinarith [mul_pos hzeta0 (sub_pos.mpr hcsup)]
  have hlow : -1 < zeta * sInf I + (1 - zeta) * c := by
    nlinarith [mul_nonneg hzeta0.le (sub_nonneg.mpr hinf),
      mul_pos hone (sub_pos.mpr ((hI.1.2.2.2 hI.2).1))]
  have hupp : zeta * sSup I + (1 - zeta) * c < 1 := by
    nlinarith [mul_nonneg hzeta0.le (sub_nonneg.mpr hsup),
      mul_pos hone (sub_pos.mpr ((hI.1.2.2.2 hI.2).2))]
  rw [show (fun x : Real => c + zeta * (x - c)) =
      fun x => zeta * x + (1 - zeta) * c by
        funext x
        ring, image_affine_Ioo hzeta0]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, isOpen_Ioo, ordConnected_Ioo, ?_⟩
    · exact nonempty_Ioo.mpr (hleft.trans hright)
    · exact Ioo_subset_Ioo hlow.le hupp.le
  · exact ⟨hleft, hright⟩

section
variable {n : Nat} (i : Fin (n + 1)) (S : Set (Fin (n + 1) -> Real))

/-- The section obtained by varying `i`; remaining coordinates use
`i.succAbove` order. -/
def coordinateSection (w : Fin n -> Real) : Set Real :=
  {x | (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => Real) i).symm (x, w) ∈ S}

private theorem coordinateSection_eq_preimage_image (w : Fin n -> Real) :
    (fun x : Real => (x, w)) ⁻¹'
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Real) i '' S) =
      coordinateSection i S w := by
  ext x
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Real) i
  change (x : Real) ∈ (fun x : Real => (x, w)) ⁻¹' (e '' S) ↔
    e.symm (x, w) ∈ S
  constructor
  · rintro ⟨y, hy, hey⟩
    have hyeq : y = e.symm (x, w) := by
      apply e.injective
      simpa using hey
    rwa [← hyeq]
  · intro hx
    exact ⟨e.symm (x, w), hx, e.apply_symm_apply (x, w)⟩

private theorem volume_eq_lintegral_coordinateSection
    (hS : MeasurableSet S) :
    volume S = ∫⁻ w, volume (coordinateSection i S w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Real) i
  have he :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Real) i
  have himage : volume (e '' S) = volume S := by
    rw [← he.map_eq, Measure.map_apply e.measurable (e.measurableSet_image.2 hS),
      e.preimage_image]
  calc
    volume S = volume (e '' S) := himage.symm
    _ = ∫⁻ w, volume (coordinateSection i S w) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm
        (e.measurableSet_image.2 hS)]
      exact lintegral_congr fun w =>
        congr_arg volume (coordinateSection_eq_preimage_image i S w)

end

/-- Fubini lift of pointwise one-coordinate section inequalities. -/
theorem volume_le_of_forall_volume_coordinateSection_le
    {n : Nat} (i : Fin (n + 1)) (S T : Set (Fin (n + 1) -> Real))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (kappa : Real)
    (hsection : ∀ w : Fin n -> Real,
      volume (coordinateSection i S w) ≤
        ENNReal.ofReal kappa * volume (coordinateSection i T w)) :
    volume S ≤ ENNReal.ofReal kappa * volume T := by
  rw [volume_eq_lintegral_coordinateSection i S hS,
    volume_eq_lintegral_coordinateSection i T hT]
  calc
    (∫⁻ w, volume (coordinateSection i S w)) ≤
        ∫⁻ w, ENNReal.ofReal kappa * volume (coordinateSection i T w) :=
      lintegral_mono hsection
    _ = ENNReal.ofReal kappa *
        ∫⁻ w, volume (coordinateSection i T w) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Time is coordinate zero and velocity coordinate `j` is `Fin.succ j`. -/
def timeVelocityCoordinateEquiv (d : Nat) :
    TimeVelocity d ≃ᵐ (Fin (d + 1) -> Real) :=
  (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (d + 1) => Real) 0).symm

/-- Coordinate section of a time--velocity set after the fixed coordinate
identification. -/
def timeVelocityCoordinateSection (d : Nat) (i : Fin (d + 1))
    (S : Set (TimeVelocity d)) (w : Fin d -> Real) : Set Real :=
  coordinateSection i (timeVelocityCoordinateEquiv d '' S) w

private theorem volume_timeVelocityCoordinateEquiv_image {d : Nat}
    (S : Set (TimeVelocity d)) (hS : MeasurableSet S) :
    volume (timeVelocityCoordinateEquiv d '' S) = volume S := by
  let e := timeVelocityCoordinateEquiv d
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => Real) 0).symm
  rw [← he.map_eq, Measure.map_apply e.measurable (e.measurableSet_image.2 hS),
    e.preimage_image]

/-- Fubini lift of coordinate-section bounds to time--velocity volume. -/
theorem volume_timeVelocity_le_of_forall_volume_coordinateSection_le
    {d : Nat} (i : Fin (d + 1)) (S T : Set (TimeVelocity d))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (kappa : Real)
    (hsection : ∀ w : Fin d -> Real,
      volume (timeVelocityCoordinateSection d i S w) ≤
        ENNReal.ofReal kappa * volume (timeVelocityCoordinateSection d i T w)) :
    volume S ≤ ENNReal.ofReal kappa * volume T := by
  calc
    volume S = volume (timeVelocityCoordinateEquiv d '' S) :=
      (volume_timeVelocityCoordinateEquiv_image S hS).symm
    _ ≤ ENNReal.ofReal kappa * volume (timeVelocityCoordinateEquiv d '' T) :=
      volume_le_of_forall_volume_coordinateSection_le i
        (timeVelocityCoordinateEquiv d '' S) (timeVelocityCoordinateEquiv d '' T)
        ((timeVelocityCoordinateEquiv d).measurableSet_image.2 hS)
        ((timeVelocityCoordinateEquiv d).measurableSet_image.2 hT) kappa
        (by simpa only [timeVelocityCoordinateSection] using hsection)
    _ = ENNReal.ofReal kappa * volume T := by
      rw [volume_timeVelocityCoordinateEquiv_image T hT]

/-- Product Lebesgue volume is an additive Haar measure on time--velocity space. -/
instance timeVelocityVolumeIsAddHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (TimeVelocity d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

section
variable (d : ℕ)

/-- Product Lebesgue volume on time--velocity space has its exact factorization. -/
theorem volume_timeVelocity_eq_prod :
    (volume : Measure (TimeVelocity d)) =
      (volume : Measure ℝ).prod (volume : Measure (PDE.Vec d)) :=
  Measure.volume_eq_prod ℝ (PDE.Vec d)

/-- The finite exponent `d + 1` in the parabolic ABP estimate. -/
def parabolicExponent : ℝ≥0∞ := d + 1

/-- The extended-real `L^(d + 1)` norm on all time--velocity space. -/
def parabolicELpNorm (f : TimeVelocity d → ℝ) : ℝ≥0∞ :=
  eLpNorm f (parabolicExponent d) volume

/-- The `ENNReal.toReal` encoding of the extended-real `L^(d + 1)` norm on all
time--velocity space. It agrees with the usual finite real `L^(d + 1)` norm whenever
`parabolicELpNorm d f ≠ ∞`, in particular under `MemLp f (parabolicExponent d) volume`. -/
def parabolicLpNorm (f : TimeVelocity d → ℝ) : ℝ :=
  (parabolicELpNorm d f).toReal

/-- The extended-real `L^(d + 1)` norm restricted to a time--velocity set. -/
def parabolicELpNormOn (f : TimeVelocity d → ℝ)
    (s : Set (TimeVelocity d)) : ℝ≥0∞ :=
  eLpNorm f (parabolicExponent d) (volume.restrict s)

/-- The `ENNReal.toReal` encoding of the extended-real `L^(d + 1)` norm restricted to a
time--velocity set. It agrees with the usual finite real `L^(d + 1)` norm whenever
`parabolicELpNormOn d f s ≠ ∞`, in particular under
`MemLp f (parabolicExponent d) (volume.restrict s)`. -/
def parabolicLpNormOn (f : TimeVelocity d → ℝ)
    (s : Set (TimeVelocity d)) : ℝ :=
  (parabolicELpNormOn d f s).toReal


end

end HypoellipticAleksandrov.Parabolic
