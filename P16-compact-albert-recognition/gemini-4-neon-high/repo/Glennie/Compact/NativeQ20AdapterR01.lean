module
public import Glennie.Compact.NativeQFamilyLedger
public import Glennie.Compact.LocalOrbitQuotientR01
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace Glennie.Compact.NativeQ20AdapterR01
noncomputable section
open Glennie Glennie.Compact.Affine20 Glennie.Compact.NativeQFamilyLedger
  Glennie.Compact.NearbyOrbits Glennie.Compact.Sections Glennie.Compact.LocalOrbitQuotientR01
set_option autoImplicit false

def q20 (T : Triple) : Fin 20 → ℝ := fun i => q26 T ⟨i.val + 6, by omega⟩

theorem q20_eq_iff_ledger54_eq (T S : Triple)
    (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a)) :
    q20 T = q20 S ↔ ledger54 T = ledger54 S := by
  rw [← q26_eq_iff_ledger54_eq T S hT hS]
  refine ⟨fun h => funext fun ⟨k, hk⟩ => ?_, fun h => funext fun i => congrFun h _⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [q26, qSingle_frame T hT, qSingle_frame S hS]
  | k + 6 => exact congrFun h ⟨k, by omega⟩

def branchSection (d : LocalData) (b : d.V) (s : Bool) : Triple :=
  if s then d.pos b.1 else d.neg b.1

private theorem mem_section_orbit (d : LocalData) (T : Admitted d) :
    T.1 ∈ Glennie.Compact.FlatOrbit.autOrbit (branchSection d (chart d T) (sheet d T)) := by
  cases hs : sheet d T
  · simpa [branchSection, hs] using mem_neg_of_phi_neg d T ((sheet_false_iff d T).1 hs)
  · simpa [branchSection, hs] using mem_pos_of_phi_pos d T ((sheet_true_iff d T).1 hs)

theorem compact_feasible_recovery (d : LocalData) (K : Set d.V) (hK : IsCompact K)
    (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ η > 0, ∀ T : Admitted d, chart d T ∈ K → ∀ b : d.V, b ∈ K →
      dist (chart d T) b < η → ∃ g : CompactAutomorphism,
        ‖T.1 - mapAtoms g (branchSection d b (sheet d T))‖ < ζ := by
  obtain ⟨ηp, hηp, hp⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous d.contPos.domRestrict.continuousOn) ζ hζ
  obtain ⟨ηn, hηn, hn⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous d.contNeg.domRestrict.continuousOn) ζ hζ
  refine ⟨min ηp ηn, lt_min hηp hηn, fun T hT b hb hd => ?_⟩
  obtain ⟨g, hg⟩ := mem_section_orbit d T
  refine ⟨g, ?_⟩
  have hnorm (x : Albert) : ‖g.equiv x‖₊ = ‖x‖₊ := NNReal.eq <| by
    change ‖g.equiv x‖ = ‖x‖
    nlinarith [norm_nonneg (g.equiv x), norm_nonneg x, native_norm_sq (g.equiv x),
      native_norm_sq x, g.inner_map x x]
  have hmap (A B : Triple) : ‖mapAtoms g A - mapAtoms g B‖ = ‖A - B‖ := by
    simp only [Pi.norm_def, Pi.nnnorm_def, mapAtoms, Pi.sub_apply, ← map_sub, hnorm]
  rw [← hg, hmap]
  cases hs : sheet d T
  · simpa [branchSection, dist_eq_norm] using hn _ hT _ hb (lt_of_lt_of_le hd (min_le_right _ _))
  · simpa [branchSection, dist_eq_norm] using hp _ hT _ hb (lt_of_lt_of_le hd (min_le_left _ _))

theorem compact_response_margin (d : LocalData) (K : Set d.V) (hK : IsCompact K) :
    ∃ m > 0, ∀ T : Admitted d, chart d T ∈ K → m ≤ |phiOf T.1| := by
  let fP : d.V → ℝ := fun b => |(phiOf ∘ d.V.domRestrict d.pos) b|
  let fN : d.V → ℝ := fun b => |(phiOf ∘ d.V.domRestrict d.neg) b|
  obtain ⟨mp, hmp, hp⟩ := hK.exists_forall_le'
    (continuous_phiOf.comp d.contPos.domRestrict).abs.continuousOn
    fun b _ => by simpa only [fP, Function.comp_apply, Set.domRestrict_apply] using abs_pos.mpr (ne_of_gt (d.phiPos b.1 b.2))
  obtain ⟨mn, hmn, hn⟩ := hK.exists_forall_le'
    (continuous_phiOf.comp d.contNeg.domRestrict).abs.continuousOn
    fun b _ => by simpa only [fN, Function.comp_apply, Set.domRestrict_apply] using abs_pos.mpr (ne_of_lt (d.phiNeg b.1 b.2))
  refine ⟨min mp mn, lt_min hmp hmn, fun T hT => ?_⟩
  rw [phiOf_eq_of_mem_autOrbit (mem_section_orbit d T)]
  cases hs : sheet d T
  · exact (min_le_right mp mn).trans (by simpa [branchSection, fN] using hn _ hT)
  · exact (min_le_left mp mn).trans (by simpa [branchSection, fP] using hp _ hT)

end
end Glennie.Compact.NativeQ20AdapterR01
