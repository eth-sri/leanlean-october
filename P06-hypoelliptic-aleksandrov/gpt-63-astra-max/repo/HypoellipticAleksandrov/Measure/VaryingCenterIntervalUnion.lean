module

public import HypoellipticAleksandrov.Parabolic.Geometry
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Measures and norms on time--velocity space

This module records the product Lebesgue normalization on time--velocity
space, identifies cylinders differing only by their terminal time slice, and
defines the exact `L^(d + 1)` norms used by the parabolic ABP estimate.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Filter MeasureTheory Set
open scoped ENNReal

/-- Product Lebesgue volume is an additive Haar measure on time--velocity space. -/
instance timeVelocityVolumeIsAddHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (TimeVelocity d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Product Lebesgue volume on time--velocity space has its exact factorization. -/
theorem volume_timeVelocity_eq_prod d :
    (volume : Measure (TimeVelocity d)) =
      volume.prod volume :=
  Measure.volume_eq_prod ℝ (PDE.Vec d)

/-- The finite exponent `d + 1` in the parabolic ABP estimate. -/
def parabolicExponent (d : ℕ) : ℝ≥0∞ := d + 1

section
variable (d : ℕ)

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

open Function
open scoped Topology

/-!
# Monotone enlargements of families of real intervals

This file formalizes the one-dimensional measure lemma used in the
Krylov--Safonov crawling-of-ink-spots argument.  The family of intervals may
be uncountable: countability is obtained from the disjoint open connected
components of its union.
-/

/-- A nonempty open order-connected subinterval of an ambient interval. -/
def IsOpenSubinterval (J I : Set ℝ) : Prop :=
  I.Nonempty ∧ IsOpen I ∧ I.OrdConnected ∧ I ⊆ J

private theorem connectedComponentIn_eq_ordConnectedComponent_of_mem
    (U : Set ℝ) {x} (hx : x ∈ U) :
    connectedComponentIn U x = ordConnectedComponent U x := by
  apply Subset.antisymm
  · letI : OrdConnected (connectedComponentIn U x) :=
      isPreconnected_connectedComponentIn.ordConnected
    exact Set.subset_ordConnectedComponent (mem_connectedComponentIn hx)
      (connectedComponentIn_subset U x)
  · exact IsPreconnected.subset_connectedComponentIn (Set.OrdConnected.isPreconnected
      (show OrdConnected (ordConnectedComponent U x) from inferInstance))
      (self_mem_ordConnectedComponent.mpr hx) ordConnectedComponent_subset

/-- Non-strict local-measure companion to
`volume_sUnion_monotone_interval_enlargement`. -/
theorem volume_sUnion_monotone_interval_enlargement_of_le
    kappa (hkappa : 1 < kappa)
    J (hJopen : IsOpen J) (hJord : J.OrdConnected)
    B g
    (hB : ∀ I ∈ B, IsOpenSubinterval J I)
    (hUbounded : Bornology.IsBounded (⋃₀ B))
    (hg : ∀ I, IsOpenSubinterval J I → IsOpenSubinterval J (g I))
    (hmeasure : ∀ I, IsOpenSubinterval J I → Bornology.IsBounded I →
      volume (g I) ≤ ENNReal.ofReal kappa * volume I)
    (hmono : ∀ I₁ I₂, IsOpenSubinterval J I₁ → IsOpenSubinterval J I₂ →
      I₁ ⊆ I₂ → g I₁ ⊆ g I₂) :
    volume (⋃₀ (g '' B)) ≤ ENNReal.ofReal kappa * volume (⋃₀ B) := by
  let U : Set ℝ := ⋃₀ B
  have hUopen := by
    exact isOpen_sUnion fun I hI => (hB I hI).2.1
  let R : Set ℝ := ordConnectedSection U
  have hRsub : R ⊆ U := ordConnectedSection_subset (s := U)
  let C := fun x => connectedComponentIn U x
  have hCeligible : ∀ r ∈ R, IsOpenSubinterval J (C r) := by
    intro r hr
    constructor
    · exact connectedComponentIn_nonempty_iff.mpr (hRsub hr)
    constructor
    · exact hUopen.connectedComponentIn
    constructor
    · exact isPreconnected_connectedComponentIn.ordConnected
    · exact (connectedComponentIn_subset U r).trans (sUnion_subset fun I hI => (hB I hI).2.2.2)
  have hCbounded : ∀ r ∈ R, Bornology.IsBounded (C r) := by
    intro r hr
    exact hUbounded.subset (connectedComponentIn_subset U r)
  have hRdisjoint : R.PairwiseDisjoint C := by
    intro r hr s hs hrs
    refine disjoint_left.2 fun z hzr hzs => ?_
    have hCeq : C r = C s :=
      (connectedComponentIn_eq hzr).trans (connectedComponentIn_eq hzs).symm
    have hsCs : s ∈ C s := mem_connectedComponentIn (hRsub hs)
    have hsCr : s ∈ C r := by
      rw [hCeq]
      exact hsCs
    exact hrs (eq_of_mem_ordConnectedSection_of_uIcc_subset hr hs
      ((isPreconnected_connectedComponentIn.ordConnected.uIcc_subset
        (mem_connectedComponentIn (hRsub hr)) hsCr).trans
        (connectedComponentIn_subset U r)))
  have hRcountable : R.Countable :=
    hRdisjoint.countable_of_isOpen
      (fun r hr => hUopen.connectedComponentIn)
      (fun r hr => connectedComponentIn_nonempty_iff.mpr (hRsub hr))
  have hUeq : U = ⋃ r : R, C r := by
    apply Subset.antisymm
    · intro x hx
      let r : ℝ := ordConnectedProj U ⟨x, hx⟩
      have hrR : r ∈ R := by
        exact ⟨⟨x, hx⟩, rfl⟩
      refine mem_iUnion.2 ⟨⟨r, hrR⟩, ?_⟩
      change x ∈ connectedComponentIn U r
      rw [connectedComponentIn_eq_ordConnectedComponent_of_mem U (hRsub hrR)]
      exact mem_ordConnectedComponent_ordConnectedProj U ⟨x, hx⟩
    · exact iUnion_subset fun r => connectedComponentIn_subset U r
  have htarget_subset : (⋃₀ (g '' B)) ⊆ ⋃ r : R, g (C r) := by
    refine sUnion_subset fun T hT => ?_
    rcases hT with ⟨I, hIB, rfl⟩
    have hI : IsOpenSubinterval J I := hB I hIB
    obtain ⟨x, hxI⟩ := hI.1
    have hxU := subset_sUnion_of_mem hIB hxI
    let r : ℝ := ordConnectedProj U ⟨x, hxU⟩
    have hrR : r ∈ R := by
      exact ⟨⟨x, hxU⟩, rfl⟩
    have hCrCx : C r = C x := connectedComponentIn_eq (by
      rw [connectedComponentIn_eq_ordConnectedComponent_of_mem U (hRsub hrR)]
      exact mem_ordConnectedComponent_ordConnectedProj U ⟨x, hxU⟩)
    have hIinCx :=
      hI.2.2.1.isPreconnected.subset_connectedComponentIn hxI
        (subset_sUnion_of_mem hIB)
    have hIinCr : I ⊆ C r := by
      simpa [hCrCx] using hIinCx
    exact (hmono I (C r) hI (hCeligible r hrR) hIinCr).trans
      (subset_iUnion (fun r : R => g (C r)) ⟨r, hrR⟩)
  letI : Countable R := hRcountable.to_subtype
  have hmeasureU : volume U = ∑' r : R, volume (C r) := by
    rw [hUeq]
    refine measure_iUnion ?_ fun r => (hCeligible r r.property).2.1.measurableSet
    intro r s hrs
    exact hRdisjoint r.property s.property (Subtype.coe_ne_coe.mpr hrs)
  calc
    volume (⋃₀ (g '' B)) ≤ volume (⋃ r : R, g (C r)) := measure_mono htarget_subset
    _ ≤ ∑' r : R, volume (g (C r)) := measure_iUnion_le _
    _ ≤ ∑' r : R, ENNReal.ofReal kappa * volume (C r) :=
      ENNReal.tsum_le_tsum fun r =>
        hmeasure (C r) (hCeligible r r.property) (hCbounded r r.property)
    _ = ENNReal.ofReal kappa * ∑' r : R, volume (C r) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal kappa * volume U := by rw [hmeasureU]

/-- Finite-ambient non-strict local-measure companion to
`volume_sUnion_monotone_interval_enlargement_Ioo`. -/
theorem volume_sUnion_monotone_interval_enlargement_Ioo_of_le
    kappa (hkappa : 1 < kappa) t1 t2 (ht : t1 < t2)
    B g
    (hB : ∀ I ∈ B, IsOpenSubinterval (Ioo t1 t2) I)
    (hg : ∀ I, IsOpenSubinterval (Ioo t1 t2) I →
      IsOpenSubinterval (Ioo t1 t2) (g I))
    (hmeasure : ∀ I, IsOpenSubinterval (Ioo t1 t2) I →
      volume (g I) ≤ ENNReal.ofReal kappa * volume I)
    (hmono : ∀ I₁ I₂, IsOpenSubinterval (Ioo t1 t2) I₁ →
      IsOpenSubinterval (Ioo t1 t2) I₂ → I₁ ⊆ I₂ → g I₁ ⊆ g I₂) :
    volume (⋃₀ (g '' B)) ≤ ENNReal.ofReal kappa * volume (⋃₀ B) := by
  have hIoo : IsOpenSubinterval (Ioo t1 t2) (Ioo t1 t2) :=
    ⟨nonempty_Ioo.mpr ht, isOpen_Ioo, ordConnected_Ioo, subset_rfl⟩
  apply volume_sUnion_monotone_interval_enlargement_of_le kappa hkappa (Ioo t1 t2)
    hIoo.2.1 hIoo.2.2.1 B g hB
  · exact (Metric.isBounded_Ioo t1 t2).subset
      (sUnion_subset fun I hI => (hB I hI).2.2.2)
  · exact hg
  · intro I hI _
    exact hmeasure I hI
  · exact hmono

/-!
# Clipped centred coordinate enlargements

This file formalizes the two-sided, clipped interval enlargement used for a
single coordinate in the crawling-of-ink-spots argument.  It also provides a
Fubini lifting theorem from coordinate sections to product volume.

## Main definitions

- `centeredCoordinateContraction` contracts a real coordinate about a centre.
- `clippedCoordinateExpansion` expands a centred interval inside `(-1, 1)`.
- `coordinateSection` records a section with the remaining coordinates ordered
  by `Fin.succAbove`.

## Main results

- `volume_sUnion_clippedCoordinateExpansion` controls arbitrary, including
  uncountable, families of centred intervals.
- `volume_le_of_forall_volume_coordinateSection_le` is the one-coordinate
  Fubini lift.
-/

/-- Contraction of a real coordinate about its prescribed centre. -/
def centeredCoordinateContraction (c zeta : Real) : Real -> Real :=
  fun x => c + zeta * (x - c)

/-- An open interval of the reference coordinate interval which contains the
prescribed contraction centre. -/
def IsClippedCoordinateInterval (c : Real) (I : Set Real) : Prop :=
  IsOpenSubinterval (Ioo (-1 : Real) 1) I /\ c ∈ I

theorem isOpen_ordConnected_eq_Ioo_csInf_csSup (I : Set Real)
    (hIopen : IsOpen I) (hIord : I.OrdConnected) (hInonempty : I.Nonempty)
    (hIbelow : BddBelow I) (hIabove : BddAbove I) :
    I = Ioo (sInf I) (sSup I) := by
  apply Subset.antisymm
  · intro x hx
    constructor
    · by_contra hnot
      rcases Metric.mem_nhds_iff.1 (hIopen.mem_nhds hx) with ⟨eps, heps, hball⟩
      have hle := csInf_le hIbelow (hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |x - eps / 2 - x| = eps / 2 := by
          rw [show x - eps / 2 - x = -(eps / 2) by ring, abs_neg,
            abs_of_pos (by linarith)]
        linarith))
      linarith
    · by_contra hnot
      rcases Metric.mem_nhds_iff.1 (hIopen.mem_nhds hx) with ⟨eps, heps, hball⟩
      have hle := le_csSup hIabove (hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        have habs : |x + eps / 2 - x| = eps / 2 := by
          rw [show x + eps / 2 - x = eps / 2 by ring,
            abs_of_pos (by linarith)]
        linarith))
      linarith
  · exact IsConnected.Ioo_csInf_csSup_subset
      ⟨hInonempty, hIord.isPreconnected⟩ hIbelow hIabove

private theorem clipped_coordinate_interval_data {c} {I}
    (hI : IsClippedCoordinateInterval c I) :
    BddBelow I ∧ BddAbove I ∧ I = Ioo (sInf I) (sSup I) ∧
      sInf I < c ∧ c < sSup I ∧ (-1) ≤ sInf I ∧ sSup I ≤ 1 := by
  have hIbelow : BddBelow I :=
    ⟨-1, fun x hx => (hI.1.2.2.2 hx).1.le⟩
  have hIabove : BddAbove I :=
    ⟨1, fun x hx => (hI.1.2.2.2 hx).2.le⟩
  have hIeq :=
    isOpen_ordConnected_eq_Ioo_csInf_csSup I hI.1.2.1 hI.1.2.2.1 hI.1.1
      hIbelow hIabove
  have hc := by
    have hc' := hI.2
    rw [hIeq] at hc'
    exact hc'
  refine ⟨hIbelow, hIabove, hIeq, hc.1, hc.2, ?_, (by
    by_contra hnot
    obtain ⟨x, hcx, hx⟩ := exists_between (lt_of_not_ge hnot)
    refine (not_lt_of_ge (hI.1.2.2.2 ?_).2.le) hcx
    rw [hIeq]
    exact ⟨hc.1.trans ((hI.1.2.2.2 hI.2).2.trans hcx), hx⟩)⟩
  by_contra hnot
  obtain ⟨x, hx, hxc⟩ := exists_between (lt_of_not_ge hnot)
  refine (not_lt_of_ge (hI.1.2.2.2 ?_).1.le) hxc
  rw [hIeq]
  exact ⟨hx, (hxc.trans (hI.1.2.2.2 hI.2).1).trans hc.2⟩

/-- Centered coordinate contraction preserves clipped coordinate intervals. -/
theorem isClippedCoordinateInterval_centeredCoordinateContraction_image
    c zeta (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    {I} (hI : IsClippedCoordinateInterval c I) :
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
      mul_pos hone (sub_pos.mpr (hI.1.2.2.2 hI.2).1)]
  have hupp : zeta * sSup I + (1 - zeta) * c < 1 := by
    nlinarith [mul_nonneg hzeta0.le (sub_nonneg.mpr hsup),
      mul_pos hone (sub_pos.mpr (hI.1.2.2.2 hI.2).2)]
  rw [show (fun x => c + zeta * (x - c)) =
      fun x => zeta * x + (1 - zeta) * c by
        funext x
        ring, image_affine_Ioo hzeta0]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, isOpen_Ioo, ordConnected_Ioo, ?_⟩
    · exact nonempty_Ioo.mpr (hleft.trans hright)
    · exact Ioo_subset_Ioo hlow.le hupp.le
  · exact ⟨hleft, hright⟩

section
variable {n : ℕ}

/-- The section obtained by varying `i`; remaining coordinates use
`i.succAbove` order. -/
def coordinateSection (i : Fin (n + 1))
    (S : Set (Fin (n + 1) -> Real)) (w : Fin n -> Real) : Set Real :=
  {x | (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n + 1) => Real) i).symm (x, w) ∈ S}

private theorem volume_eq_lintegral_coordinateSection
    (i : Fin (n + 1)) S
    (hS : MeasurableSet S) :
    volume S = ∫⁻ w, volume (coordinateSection i S w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => Real) i
  have himage : volume (e '' S) = volume S := by
    rw [← (volume_preserving_piFinSuccAbove (fun _ => Real) i).map_eq, Measure.map_apply e.measurable (e.measurableSet_image.2 hS),
      e.preimage_image]
  calc
    volume S = volume (e '' S) := himage.symm
    _ = ∫⁻ w, volume (coordinateSection i S w) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm
        (e.measurableSet_image.2 hS)]
      exact lintegral_congr fun w =>
        congr_arg volume (by
            ext x
            let e := MeasurableEquiv.piFinSuccAbove (fun _ => Real) i
            change x ∈ (fun x => (x, w)) ⁻¹' (e '' S) ↔
              e.symm (x, w) ∈ S
            constructor
            · rintro ⟨y, hy, hey⟩
              have hyeq : y = e.symm (x, w) := by
                apply e.injective
                simpa using hey
              rw [← hyeq]
              exact hy
            · intro hx
              exact ⟨e.symm (x, w), hx, e.apply_symm_apply (x, w)⟩)

end

section
variable (d : ℕ)

/-- Time is coordinate zero and velocity coordinate `j` is `Fin.succ j`. -/
def timeVelocityCoordinateEquiv :
    TimeVelocity d ≃ᵐ (Fin (d + 1) -> Real) :=
  (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (d + 1) => Real) 0).symm

/-- Coordinate section of a time--velocity set after the fixed coordinate
identification. -/
def timeVelocityCoordinateSection (i : Fin (d + 1))
    (S : Set (TimeVelocity d)) (w : Fin d -> Real) : Set Real :=
  coordinateSection i (timeVelocityCoordinateEquiv d '' S) w

end

private theorem volume_timeVelocityCoordinateEquiv_image {d}
    S (hS : MeasurableSet S) :
    volume (timeVelocityCoordinateEquiv d '' S) = volume S := by
  let e := timeVelocityCoordinateEquiv d
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => Real) 0).symm
  rw [← he.map_eq, Measure.map_apply e.measurable (e.measurableSet_image.2 hS),
    e.preimage_image]

/-- Fubini lift of coordinate-section bounds to time--velocity volume. -/
theorem volume_timeVelocity_le_of_forall_volume_coordinateSection_le
    {d} i S T
    (hS : MeasurableSet S) (hT : MeasurableSet T) kappa
    (hsection : ∀ w,
      volume (timeVelocityCoordinateSection d i S w) ≤
        ENNReal.ofReal kappa * volume (timeVelocityCoordinateSection d i T w)) :
    volume S ≤ ENNReal.ofReal kappa * volume T := by
  calc
    volume S = volume (timeVelocityCoordinateEquiv d '' S) :=
      (volume_timeVelocityCoordinateEquiv_image S hS).symm
    _ ≤ ENNReal.ofReal kappa * volume (timeVelocityCoordinateEquiv d '' T) :=
      by
        let S₀ := timeVelocityCoordinateEquiv d '' S
        let T₀ := timeVelocityCoordinateEquiv d '' T
        rw [volume_eq_lintegral_coordinateSection i S₀ ((timeVelocityCoordinateEquiv d).measurableSet_image.2 hS),
          volume_eq_lintegral_coordinateSection i T₀ ((timeVelocityCoordinateEquiv d).measurableSet_image.2 hT)]
        calc
          (∫⁻ w, volume (coordinateSection i S₀ w)) ≤
              ∫⁻ w, ENNReal.ofReal kappa * volume (coordinateSection i T₀ w) :=
            lintegral_mono hsection
          _ = ENNReal.ofReal kappa *
              ∫⁻ w, volume (coordinateSection i T₀ w) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal kappa * volume T := by
      rw [volume_timeVelocityCoordinateEquiv_image T hT]

/-!
# Boundary-shifted midpoint enlargements

This file implements the one-dimensional enlargement used when the centres of
the intervals vary.  Each interval is expanded about its own endpoint
midpoint, and an expansion meeting the boundary of `(-1, 1)` is translated
flush to that boundary before being clipped.
-/

/-- Endpoint length of a real interval; used only with an eligible open
subinterval in the public lemmas below. -/
def intervalEndpointLength (J : Set Real) : Real := sSup J - sInf J

/-- Midpoint determined by interval endpoints. -/
def intervalEndpointMidpoint (J : Set Real) : Real := (sInf J + sSup J) / 2

/-- Krylov--Safonov, Lemma 2.4 expansion: expand about `J`'s own midpoint, shift a
crossing expansion flush to the appropriate boundary, then clip to `(-1,1)`. -/
def boundaryShiftedMidpointExpansion (kappa : Real) (J : Set Real) : Set Real :=
  Ioo
    (max (-1 : Real)
      (min (1 - kappa * intervalEndpointLength J)
        (intervalEndpointMidpoint J - kappa * intervalEndpointLength J / 2)))
    (min 1
      (max (-1 + kappa * intervalEndpointLength J)
        (intervalEndpointMidpoint J + kappa * intervalEndpointLength J / 2)))

private theorem open_subinterval_endpoint_data {J}
    (hJ : IsOpenSubinterval (Ioo (-1) 1) J) :
    BddBelow J ∧ BddAbove J ∧ J = Ioo (sInf J) (sSup J) ∧
      (-1) ≤ sInf J ∧ sInf J < sSup J ∧ sSup J ≤ 1 := by
  have hbelow : BddBelow J :=
    ⟨-1, fun x hx => (hJ.2.2.2 hx).1.le⟩
  have habove : BddAbove J :=
    ⟨1, fun x hx => (hJ.2.2.2 hx).2.le⟩
  have heq :=
    isOpen_ordConnected_eq_Ioo_csInf_csSup J hJ.2.1 hJ.2.2.1 hJ.1 hbelow habove
  refine ⟨hbelow, habove, heq, ?_, (by
    obtain ⟨x, hx⟩ := hJ.1
    rw [heq] at hx
    exact hx.1.trans hx.2), (by
    apply csSup_le hJ.1
    intro x hx
    exact (hJ.2.2.2 hx).2.le)⟩
  apply le_csInf hJ.1
  intro x hx
  exact (hJ.2.2.2 hx).1.le

section
variable {kappa a b : Real}

variable (hkappa : 1 < kappa)
include hkappa

variable (hab : a < b)
include hab

private theorem midpoint_left_lt_left :
    (a + b) / 2 - kappa * (b - a) / 2 < a := by nlinarith

private theorem right_lt_midpoint_right :
    b < (a + b) / 2 + kappa * (b - a) / 2 := by nlinarith

end

private theorem midpoint_expansion_mono_of_endpoints {kappa a₁ b₁ a₂ b₂}
    (hkappa : 1 < kappa) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    max (-1)
        (min (1 - kappa * (b₂ - a₂)) ((a₂ + b₂) / 2 - kappa * (b₂ - a₂) / 2)) ≤
      max (-1 : Real)
        (min (1 - kappa * (b₁ - a₁)) ((a₁ + b₁) / 2 - kappa * (b₁ - a₁) / 2)) ∧
    min 1
        (max (-1 + kappa * (b₁ - a₁)) ((a₁ + b₁) / 2 + kappa * (b₁ - a₁) / 2)) ≤
      min 1
        (max (-1 + kappa * (b₂ - a₂)) ((a₂ + b₂) / 2 + kappa * (b₂ - a₂) / 2)) := by
  constructor
  · apply max_le_max_left
    apply min_le_min
    · gcongr
    · nlinarith
  · apply min_le_min_left
    apply max_le_max
    · gcongr
    · nlinarith

section
variable (kappa : Real) (hkappa : 1 < kappa)
include hkappa

/-- The boundary-shifted expansion has at most the sharp local `kappa`
volume factor. -/
theorem volume_boundaryShiftedMidpointExpansion_le {J}
    (hJ : IsOpenSubinterval (Ioo (-1) 1) J) :
    volume (boundaryShiftedMidpointExpansion kappa J) ≤
      ENNReal.ofReal kappa * volume J := by
  rcases open_subinterval_endpoint_data hJ with ⟨_, _, heq, hlow, hlt, hupp⟩
  rw [boundaryShiftedMidpointExpansion, intervalEndpointLength,
    intervalEndpointMidpoint, heq, csInf_Ioo hlt, csSup_Ioo hlt,
    Real.volume_Ioo, Real.volume_Ioo]
  rw [← ENNReal.ofReal_mul (le_trans zero_le_one hkappa.le)]
  apply ENNReal.ofReal_le_ofReal
  let a := sInf J
  let b := sSup J
  let L := (a + b) / 2 - kappa * (b - a) / 2
  by_cases hL : L ≤ 1 - kappa * (b - a)
  · grind
  · grind

/-- Sharp uncountable-family estimate for varying-centre expansions. -/
theorem volume_sUnion_boundaryShiftedMidpointExpansion B
    (hB : ∀ J ∈ B, IsOpenSubinterval (Ioo (-1) 1) J) :
    volume (⋃₀ (boundaryShiftedMidpointExpansion kappa '' B)) ≤
      ENNReal.ofReal kappa * volume (⋃₀ B) := by
  apply volume_sUnion_monotone_interval_enlargement_Ioo_of_le kappa hkappa (-1) 1
    (by norm_num) B (boundaryShiftedMidpointExpansion kappa)
  · exact hB
  · intro J hJ
    rcases open_subinterval_endpoint_data hJ with ⟨_, _, heq, hlow, hlt, hupp⟩
    refine ⟨?_, isOpen_Ioo, ordConnected_Ioo, Ioo_subset_Ioo ?_ ?_⟩
    · exact nonempty_Ioo.mpr (by
          refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hlt (by
            apply le_min
            · exact hupp
            · exact (right_lt_midpoint_right hkappa hlt).le.trans (le_max_right _ _)))
          apply max_le
          · exact hlow
          · exact (min_le_right _ _).trans (midpoint_left_lt_left hkappa hlt).le)
    · exact le_max_left _ _
    · exact min_le_left _ _
  · intro J hJ
    exact volume_boundaryShiftedMidpointExpansion_le kappa hkappa hJ
  · intro J₁ J₂ hJ₁ hJ₂ hsubset
    rcases (show sInf J₂ ≤ sInf J₁ ∧ sSup J₁ ≤ sSup J₂ from by
        rcases open_subinterval_endpoint_data hJ₁ with ⟨_, hJ₁above, _, _, _, _⟩
        rcases open_subinterval_endpoint_data hJ₂ with ⟨hJ₂below, hJ₂above, _, _, _, _⟩
        constructor
        · apply le_csInf hJ₁.1
          intro x hx
          exact csInf_le hJ₂below (hsubset hx)
        · apply (csSup_le_iff hJ₁above hJ₁.1).2
          intro x hx
          exact le_csSup hJ₂above (hsubset hx)) with ⟨hinf, hsup⟩
    rcases open_subinterval_endpoint_data hJ₁ with ⟨_, _, heq₁, _, hlt₁, _⟩
    rcases open_subinterval_endpoint_data hJ₂ with ⟨_, _, heq₂, _, hlt₂, _⟩
    unfold boundaryShiftedMidpointExpansion intervalEndpointLength intervalEndpointMidpoint
    exact Ioo_subset_Ioo (midpoint_expansion_mono_of_endpoints hkappa hinf hsup).1
      (midpoint_expansion_mono_of_endpoints hkappa hinf hsup).2

end

private theorem interval_inter_reference_eq {a b} :
    Ioo a b ∩ Ioo (-1) 1 = Ioo (max (-1 : Real) a) (min 1 b) := by
  grind

private theorem boundary_shifted_affine_image_formula
    c zeta l u (hzeta0 : 0 < zeta) (_hl : -1 ≤ l) (_hu : u ≤ 1)
    (hlu : l < u) :
    boundaryShiftedMidpointExpansion zeta⁻¹
        ((fun x => c + zeta * (x - c)) '' Ioo l u) =
      Ioo
        (max (-1)
          (min (1 - (u - l))
            (c + zeta * ((l + u) / 2 - c) - (u - l) / 2)))
        (min 1
          (max (-1 + (u - l))
            (c + zeta * ((l + u) / 2 - c) + (u - l) / 2))) := by
  have hcontracted : zeta * l + (1 - zeta) * c < zeta * u + (1 - zeta) * c := by nlinarith
  unfold boundaryShiftedMidpointExpansion intervalEndpointLength intervalEndpointMidpoint
  rw [show (fun x => c + zeta * (x - c)) =
      fun x => zeta * x + (1 - zeta) * c by
        funext x
        ring,
    image_affine_Ioo hzeta0, csInf_Ioo hcontracted, csSup_Ioo hcontracted]
  have hmid :
      (zeta * l + (1 - zeta) * c + (zeta * u + (1 - zeta) * c)) / 2 =
        c + zeta * ((l + u) / 2 - c) := by
    ring
  grind

/-- Exact source recovery for the contraction of a clipped centred interval.
The four possible clipping cases are split explicitly; after clipping, the
midpoint expansion recovers the same endpoint interval in each case. -/
theorem boundaryShiftedMidpointExpansion_image_centeredInterval_inter
    c r zeta (hzeta0 : 0 < zeta) (hzeta1 : zeta < 1)
    (hc : c ∈ Ioo (-1) 1) (hr : 0 < r) :
    boundaryShiftedMidpointExpansion zeta⁻¹
        ((fun x => c + zeta * (x - c)) ''
          (Ioo (c - r) (c + r) ∩ Ioo (-1) 1)) =
      Ioo (c - r) (c + r) ∩ Ioo (-1) 1 := by
  have hab : c - r < c + r := by linarith
  rw [interval_inter_reference_eq]
  by_cases hleft : c - r < -1
  · by_cases hright : 1 < c + r
    · rw [max_eq_left hleft.le, min_eq_left hright.le]
      rw [boundary_shifted_affine_image_formula c zeta (-1) 1 hzeta0 le_rfl le_rfl
        (by norm_num)]
      have hmin : (1 : Real) - (1 - (-1)) = -1 := by norm_num
      grind
    · rw [max_eq_left hleft.le, min_eq_right (le_of_not_gt hright)]
      rw [boundary_shifted_affine_image_formula c zeta (-1) (c + r) hzeta0 le_rfl
        (le_of_not_gt hright) (by linarith [hc.1, hr])]
      have hL : c + zeta * ((-1 + (c + r)) / 2 - c) -
          (c + r - (-1)) / 2 ≤ -1 := by nlinarith
      have hmin : c + zeta * ((-1 + (c + r)) / 2 - c) -
          (c + r - (-1)) / 2 ≤ 1 - (c + r - (-1)) := by nlinarith
      have hR : c + zeta * ((-1 + (c + r)) / 2 - c) +
          (c + r - (-1)) / 2 ≤ c + r := by nlinarith
      grind
  · by_cases hright : 1 < c + r
    · rw [max_eq_right (le_of_not_gt hleft), min_eq_left hright.le]
      rw [boundary_shifted_affine_image_formula c zeta (c - r) 1 hzeta0
        (le_of_not_gt hleft) le_rfl (by linarith [hc.2, hr])]
      have hL : c - r ≤ c + zeta * ((c - r + 1) / 2 - c) -
          (1 - (c - r)) / 2 := by nlinarith
      have hR : 1 ≤ c + zeta * ((c - r + 1) / 2 - c) +
          (1 - (c - r)) / 2 := by nlinarith
      have hK : 1 - (1 - (c - r)) = c - r := by ring
      have hfixed : -1 + (1 - (c - r)) ≤ 1 := by linarith
      grind
    · rw [max_eq_right (le_of_not_gt hleft), min_eq_right (le_of_not_gt hright)]
      rw [boundary_shifted_affine_image_formula c zeta (c - r) (c + r) hzeta0
        (le_of_not_gt hleft) (le_of_not_gt hright) hab]
      have hmid : c + zeta * ((c - r + (c + r)) / 2 - c) = c := by ring
      rw [hmid]
      have hrawL : c - (c + r - (c - r)) / 2 = c - r := by ring
      have hrawR : c + (c + r - (c - r)) / 2 = c + r := by ring
      rw [hrawL, hrawR]
      have hleft' : c - r ≤ 1 - (c + r - (c - r)) := by linarith
      have hright' : -1 + (c + r - (c - r)) ≤ c + r := by linarith
      rw [min_eq_right hleft', max_eq_right (le_of_not_gt hleft),
        max_eq_right hright', min_eq_right (le_of_not_gt hright)]

end HypoellipticAleksandrov.Parabolic
