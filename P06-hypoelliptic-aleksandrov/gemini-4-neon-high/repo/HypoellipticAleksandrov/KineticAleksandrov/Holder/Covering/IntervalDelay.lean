module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.T5
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
open MeasureTheory Set

/-- A bounded nonempty open order-connected real set is its open endpoint interval. -/
theorem open_ordConnected_eq_Ioo {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty)
    (hbelow : BddBelow s) (habove : BddAbove s) (hc : s.OrdConnected) :
    s = Ioo (sInf s) (sSup s) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, b, hax, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds hx)
    rcases hax with ⟨hax, hxb⟩
    have ha : (a+x)/2 ∈ s := hsub ⟨by linarith only [hax], by linarith only [hax, hxb]⟩
    have hb : (x+b)/2 ∈ s := hsub ⟨by linarith only [hax, hxb], by linarith only [hxb]⟩
    exact ⟨lt_of_le_of_lt (csInf_le hbelow ha) (by linarith only [hax, hxb]),
      lt_of_lt_of_le (by linarith only [hxb]) (le_csSup habove hb)⟩
  · intro hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hn hx.1
    obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hn hx.2
    exact hc.out ha hb ⟨hax.le, hxb.le⟩

section
variable {U : Set ℝ} (hU : IsOpen U)
include hU

/-- The order component of a point in an open real set is open. -/
theorem isOpen_ordConnectedComponent (x : ℝ) :
    IsOpen (ordConnectedComponent U x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [ordConnectedComponent_eq hy]
  exact ordConnectedComponent_mem_nhds.mpr (hU.mem_nhds (ordConnectedComponent_subset hy))

/-- A bounded open real set is a countable disjoint union of nonempty open intervals.
Every nonempty open interval in the set is contained in one of these components. -/
theorem bounded_open_interval_components
    (hbelow : BddBelow U) (habove : BddAbove U) :
    ∃ C : Set (Set ℝ), C.Countable ∧ C.PairwiseDisjoint id ∧
      (∀ s ∈ C, s.Nonempty ∧ s = Ioo (sInf s) (sSup s)) ∧
      (⋃ s ∈ C, s) = U ∧
      (∀ a b : ℝ, a < b → Ioo a b ⊆ U → ∃ s ∈ C, Ioo a b ⊆ s) := by
  let C : Set (Set ℝ) := {s | ∃ x ∈ U, s = ordConnectedComponent U x}
  have hnonempty : ∀ s ∈ C, s.Nonempty := by
    rintro s ⟨x, hx, rfl⟩
    exact nonempty_ordConnectedComponent.mpr hx
  have hopen : ∀ s ∈ C, IsOpen s := by
    rintro s ⟨x, _, rfl⟩
    exact isOpen_ordConnectedComponent hU x
  have hdisj : C.PairwiseDisjoint id := by
    rintro s ⟨x, _, rfl⟩ t ⟨y, _, rfl⟩ hne
    change Disjoint (ordConnectedComponent U x) (ordConnectedComponent U y)
    rw [disjoint_left]
    intro z hxz hyz
    exact hne ((ordConnectedComponent_eq hxz).trans (ordConnectedComponent_eq hyz).symm)
  have hcount : C.Countable := hdisj.countable_of_nonempty_interior fun s hs => by
    change (interior s).Nonempty
    rw [(hopen s hs).interior_eq]
    exact hnonempty s hs
  refine ⟨C, hcount, hdisj, ?_, ?_, ?_⟩
  · rintro s hs
    rcases hs with ⟨x, hx, rfl⟩
    refine ⟨nonempty_ordConnectedComponent.mpr hx, ?_⟩
    exact open_ordConnected_eq_Ioo (isOpen_ordConnectedComponent hU x)
      (nonempty_ordConnectedComponent.mpr hx)
      (hbelow.mono ordConnectedComponent_subset) (habove.mono ordConnectedComponent_subset)
      inferInstance
  · ext x
    constructor
    · intro hx
      obtain ⟨s, ⟨y, _, rfl⟩, hx⟩ := mem_iUnion₂.mp hx
      exact ordConnectedComponent_subset hx
    · intro hx
      exact mem_iUnion₂.mpr ⟨ordConnectedComponent U x, ⟨x, hx, rfl⟩,
        self_mem_ordConnectedComponent.mpr hx⟩
  · intro a b hab hsub
    let x := (a+b)/2
    have hx : x ∈ Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
    refine ⟨ordConnectedComponent U x, ⟨x, hsub hx, rfl⟩, ?_⟩
    exact subset_ordConnectedComponent hx hsub

end

/-- The backward interval lies in the left extension of any interval containing its delay. -/
theorem backwardInterval_subset_component_extension {a h m l b : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hsub : Ioo a (a+m*h) ⊆ Ioo l b) :
    Ioo (a-h) a ⊆ Ioo (l-(b-l)/m) b := by
  have hab : a < a+m*h := by nlinarith only [hh, hm]
  obtain ⟨hla, hright⟩ := (Ioo_subset_Ioo_iff hab).mp hsub
  have hlen : h ≤ (b-l)/m := (le_div_iff₀ hm).mpr (by nlinarith only [hla, hright])
  intro x hx
  exact ⟨by linarith only [hx.1, hla, hlen],
    lt_of_lt_of_le hx.2 (le_trans hab.le hright)⟩

/-- The left extension has precisely the delayed-union length multiplier. -/
theorem volume_component_extension {l b m : ℝ} (hm : 0 < m) :
    volume (Ioo (l-(b-l)/m) b) =
      ENNReal.ofReal ((m+1)/m) * volume (Ioo l b) := by
  rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- A bounded forward union controls the preceding union by the sharp delay factor. -/
theorem interval_delay_of_bounded_union {ι : Type*} (a h : ι → ℝ) (I : Set ι)
    {m : ℝ} (hm : 0 < m) (hh : ∀ i ∈ I, 0 < h i)
    (hbelow : BddBelow (⋃ i ∈ I, Ioo (a i) (a i + m*h i)))
    (habove : BddAbove (⋃ i ∈ I, Ioo (a i) (a i + m*h i))) :
    volume (⋃ i ∈ I, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i ∈ I, Ioo (a i) (a i+m*h i)) := by
  let U := ⋃ i ∈ I, Ioo (a i) (a i+m*h i)
  obtain ⟨C, hcount, hdisj, hcomp, hcover, hcontains⟩ :=
    bounded_open_interval_components (isOpen_biUnion fun _ _ => isOpen_Ioo) hbelow habove
  let ext : Set ℝ → Set ℝ := fun s => Ioo (sInf s-(sSup s-sInf s)/m) (sSup s)
  have hback : (⋃ i ∈ I, Ioo (a i-h i) (a i)) ⊆ ⋃ s ∈ C, ext s := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    have hai : a i < a i+m*h i := by nlinarith only [hm, hh i hi]
    obtain ⟨s, hs, hIs⟩ := hcontains (a i) (a i+m*h i) hai
      (subset_iUnion₂_of_subset i hi Subset.rfl)
    have hI := backwardInterval_subset_component_extension (hh i hi) hm
      (hIs.trans (subset_of_eq (hcomp s hs).2))
    exact mem_iUnion₂.mpr ⟨s, hs, hI hxi⟩
  have hvol : ∀ s ∈ C, volume (ext s) = ENNReal.ofReal ((m+1)/m) * volume s := by
    intro s hs
    change volume (Ioo (sInf s-(sSup s-sInf s)/m) (sSup s)) = _
    rw [volume_component_extension hm, ← (hcomp s hs).2]
  have hmeas : ∀ s ∈ C, MeasurableSet s := by
    intro s hs
    rw [(hcomp s hs).2]
    exact measurableSet_Ioo
  calc
    volume (⋃ i ∈ I, Ioo (a i-h i) (a i)) ≤ volume (⋃ s ∈ C, ext s) :=
      measure_mono hback
    _ ≤ ∑' s : C, volume (ext s) := measure_biUnion_le volume hcount ext
    _ = ∑' s : C, ENNReal.ofReal ((m+1)/m) * volume (s : Set ℝ) :=
      tsum_congr fun s => hvol s s.2
    _ = ENNReal.ofReal ((m+1)/m) * ∑' s : C, volume (s : Set ℝ) :=
      ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((m+1)/m) * volume U := by
      have hsum := measure_biUnion (μ := volume) hcount hdisj hmeas
      simp only [id_eq] at hsum
      rw [hcover] at hsum
      rw [← hsum]

/-- The sharp delayed-union inequality for a finite interval family. -/
theorem interval_delay_finset {ι : Type*} (a h : ι → ℝ) (s : Finset ι)
    {m : ℝ} (hm : 0 < m) (hh : ∀ i ∈ s, 0 < h i) :
    volume (⋃ i ∈ s, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i ∈ s, Ioo (a i) (a i+m*h i)) := by
  apply interval_delay_of_bounded_union a h (s : Set ι) hm hh
  · obtain ⟨l, hl⟩ := (s.finite_toSet.image a).bddBelow
    refine ⟨l, ?_⟩
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact (hl (mem_image_of_mem a hi)).trans hxi.1.le
  · obtain ⟨b, hb⟩ := (s.finite_toSet.image (fun i => a i+m*h i)).bddAbove
    refine ⟨b, ?_⟩
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact hxi.2.le.trans (hb (mem_image_of_mem (fun i => a i+m*h i) hi))

/-- Countable delayed interval families satisfy the same sharp factor. -/
theorem interval_delay_countable {ι : Type*} [Countable ι] (a h : ι → ℝ)
    {m : ℝ} (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    volume (⋃ i, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i, Ioo (a i) (a i+m*h i)) := by
  classical
  let B : Finset ι → Set ℝ := fun s => ⋃ i ∈ s, Ioo (a i-h i) (a i)
  have hB : Monotone B := by
    intro s t hst x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hst hi, hxi⟩
  have heq : (⋃ s, B s) = ⋃ i, Ioo (a i-h i) (a i) := by
    ext x
    simp only [B, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, i, _, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨{i}, i, Finset.mem_singleton_self i, hx⟩
  rw [← heq, hB.measure_iUnion]
  apply iSup_le
  intro s
  calc
    volume (B s) ≤ ENNReal.ofReal ((m+1)/m) *
        volume (⋃ i ∈ s, Ioo (a i) (a i+m*h i)) :=
      interval_delay_finset a h s hm (fun i _ => hh i)
    _ ≤ ENNReal.ofReal ((m+1)/m) * volume (⋃ i, Ioo (a i) (a i+m*h i)) := by
      apply mul_le_mul_right
      apply measure_mono
      intro x hx
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩

end HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering
