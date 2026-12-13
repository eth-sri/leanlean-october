module

public import PottsDiscontinuity.PottsThm.ProductErgodicity
public import PottsDiscontinuity.RCInfinite.GraphModification

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.PottsThm

open MeasureTheory Filter Set Topology FK RCInfinite
open scoped ENNReal Classical

abbrev LatticeVertex := ℤ × ℤ

def latticeShiftEquiv (a : LatticeVertex) : LatticeVertex ≃ LatticeVertex where
  toFun x := x + a
  invFun x := x - a
  left_inv x := by simp
  right_inv x := by simp

theorem eventually_latticeShift_disjoint (F G : Finset LatticeVertex) :
    ∀ᶠ a : LatticeVertex in cofinite,
      Disjoint F (G.map (latticeShiftEquiv a).symm.toEmbedding) := by
  let bad := (G ×ˢ F).image fun p => p.1 - p.2
  filter_upwards [bad.eventually_cofinite_notMem] with a ha
  apply Finset.disjoint_left.mpr
  intro x hxF hxshift
  obtain ⟨y, hyG, hyx⟩ := Finset.mem_map.mp hxshift
  have hbad : a ∈ bad := by
    apply Finset.mem_image.mpr
    refine ⟨(y, x), Finset.mem_product.mpr ⟨hyG, hxF⟩, ?_⟩
    apply Prod.ext
    · have hcoord := congrArg Prod.fst hyx
      change y.1 - a.1 = x.1 at hcoord
      change y.1 - x.1 = a.1
      omega
    · have hcoord := congrArg Prod.snd hyx
      change y.2 - a.2 = x.2 at hcoord
      change y.2 - x.2 = a.2
      omega
  contradiction

abbrev Vertex := ℤ × ℤ

def vertexLex : Vertex → ℤ ×ₗ ℤ := toLex

private theorem vertexLex_translate_le_iff (a x y : Vertex) :
    vertexLex (latticeTranslate a x) ≤ vertexLex (latticeTranslate a y) ↔
      vertexLex x ≤ vertexLex y := by
  simp only [vertexLex, Prod.Lex.toLex_le_toLex, latticeTranslate]
  omega

/-- The distinguished representative records absence explicitly on infinite
clusters. Finite nonempty clusters are represented by their lexicographic
minimum. -/
def clusterRepresentative (ω : LatticeConfiguration) (x : Vertex) : Option Vertex := by
  exact if h : (cluster ω x).Finite then
    some (Classical.choose (Set.exists_min_image (cluster ω x) vertexLex h ⟨x, 
      SimpleGraph.Reachable.refl x⟩))
  else
    none

theorem clusterRepresentative_spec (ω : LatticeConfiguration) (x y : Vertex) :
    clusterRepresentative ω x = some y ↔
      (cluster ω x).Finite ∧ y ∈ cluster ω x ∧
        ∀ z ∈ cluster ω x, vertexLex y ≤ vertexLex z := by
  unfold clusterRepresentative
  split_ifs with h
  · constructor
    · grind
    · rintro ⟨_, hy, hmin⟩
      have hspec := Classical.choose_spec
        (Set.exists_min_image (cluster ω x) vertexLex h ⟨x, SimpleGraph.Reachable.refl x⟩)
      exact congrArg some (by
        apply toLex_inj.mp
        apply le_antisymm
        · apply hspec.2 <;> assumption
        · exact hmin _ hspec.1)
  · grind

private theorem cluster_eq_of_reachable (ω : LatticeConfiguration) {x y : Vertex}
    (hxy : (rcInfiniteOpenGraph ω).Reachable x y) : cluster ω x = cluster ω y := by
  ext z
  constructor
  · solve_by_elim [hxy.symm.trans]
  · solve_by_elim [hxy.trans]

/-- Canonical finite-cluster representatives agree exactly on connected
vertices. -/
theorem clusterRepresentative_eq_iff_reachable (ω : LatticeConfiguration)
    (x y : Vertex) (hfiniteX : (cluster ω x).Finite)
    (hfiniteY : (cluster ω y).Finite) :
    clusterRepresentative ω x = clusterRepresentative ω y ↔
      (rcInfiniteOpenGraph ω).Reachable x y := by
  constructor
  · intro heq
    have hne : clusterRepresentative ω x ≠ none := by
      simp [clusterRepresentative, hfiniteX]
    have hsome : ∃ z, clusterRepresentative ω x = some z := by
      cases h : clusterRepresentative ω x with
      | none =>
        grind
      | some z => simp
    obtain ⟨z, hz⟩ := hsome
    have hzy : clusterRepresentative ω y = some z := by simp_all
    have hyz := (clusterRepresentative_spec ω y z).mp hzy |>.2.1
    exact (clusterRepresentative_spec ω x z).mp hz |>.2.1.trans hyz.symm
  · intro hxy
    have hclusters := cluster_eq_of_reachable ω hxy
    obtain ⟨a, ha, hminA⟩ := Set.exists_min_image (cluster ω x) vertexLex hfiniteX
      ⟨x, SimpleGraph.Reachable.refl x⟩
    obtain ⟨b, hb, hminB⟩ := Set.exists_min_image (cluster ω y) vertexLex hfiniteY
      ⟨y, SimpleGraph.Reachable.refl y⟩
    have hab' := toLex_inj.mp (le_antisymm (hminA b (by grind)) (hminB a (by grind)))
    have hrepA := (clusterRepresentative_spec ω x a).2 ⟨hfiniteX, ha, hminA⟩
    have hrepB := (clusterRepresentative_spec ω y b).2 ⟨hfiniteY, hb, hminB⟩
    simp_all

theorem clusterRepresentative_covariant (a : Vertex) (ω : LatticeConfiguration) (x : Vertex) :
    clusterRepresentative (edgeTranslate a ω) (latticeTranslate a x) =
      Option.map (latticeTranslate a) (clusterRepresentative ω x) := by
  by_cases hfin : (cluster ω x).Finite
  · obtain ⟨y, hy, hmin⟩ := Set.exists_min_image (cluster ω x) vertexLex hfin
      ⟨x, SimpleGraph.Reachable.refl x⟩
    have hminspec : ∀ z ∈ cluster (edgeTranslate a ω) (latticeTranslate a x),
        vertexLex (latticeTranslate a y) ≤ vertexLex z := by
      intro z hz
      rw [cluster_translation] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (vertexLex_translate_le_iff a y w).2 (hmin w hw)
    simp [(clusterRepresentative_spec ω x y).2 ⟨hfin, hy, hmin⟩, (clusterRepresentative_spec (edgeTranslate a ω)
      (latticeTranslate a x) (latticeTranslate a y)).2 ⟨by
        simp [cluster_translation, hfin.image], by
        rw [cluster_translation]
        solve_by_elim, hminspec⟩]
  · have hnewInf : (cluster (edgeTranslate a ω) (latticeTranslate a x)).Infinite := by
      rw [cluster_translation]
      exact (Set.infinite_image_iff
        ((latticeTranslationIso a).injective.injOn)).2 hfin
    have hleft : clusterRepresentative (edgeTranslate a ω) (latticeTranslate a x) = none := by
      simp [clusterRepresentative, hnewInf]
    have hright : Option.map (latticeTranslate a) (clusterRepresentative ω x) = none := by
      simp [clusterRepresentative, hfin]
    exact hleft.trans hright.symm

theorem clusterRepresentative_none_iff (ω : LatticeConfiguration) (x : Vertex) :
    clusterRepresentative ω x = none ↔ (cluster ω x).Infinite := by
  by_cases h : (cluster ω x).Finite
  · simp [clusterRepresentative]
  · constructor
    · simp_all
    · simp [clusterRepresentative, h]

/-- Colour finite clusters from the iid coordinate of their canonical
representative and pin infinite clusters to `c₀`. -/
def clusterColoring {C : Type*} (c₀ : C)
    (z : LatticeConfiguration × (Vertex → C)) : Vertex → C :=
  fun x => (clusterRepresentative z.1 x).elim c₀ z.2

theorem measurableSet_clusterRepresentative (x y : Vertex) :
    MeasurableSet {ω : LatticeConfiguration | clusterRepresentative ω x = some y} := by
  have hfinite : MeasurableSet {ω : LatticeConfiguration | (cluster ω x).Finite} := by
    have heq : {ω : LatticeConfiguration | (cluster ω x).Finite} = (infiniteAt x)ᶜ := by
      ext ω
      change _ ↔ ¬¬(cluster ω x).Finite
      tauto
    rw [heq]
    exact (measurableSet_infiniteAt x).compl
  have hmin : MeasurableSet {ω : LatticeConfiguration |
      ∀ z, z ∈ cluster ω x → vertexLex y ≤ vertexLex z} := by
    have heq : {ω : LatticeConfiguration |
        ∀ z, z ∈ cluster ω x → vertexLex y ≤ vertexLex z} =
        ⋂ z : Vertex, {ω : LatticeConfiguration |
          z ∈ cluster ω x → vertexLex y ≤ vertexLex z} := by
      ext ω
      simp
    rw [heq]
    apply MeasurableSet.iInter
    intro z
    by_cases hle : vertexLex y ≤ vertexLex z
    · simp [hle]
    · rw [show {ω : LatticeConfiguration | z ∈ cluster ω x →
          vertexLex y ≤ vertexLex z} =
          {ω : LatticeConfiguration | z ∉ cluster ω x} by
            simp [hle]]
      exact (measurableSet_open_reachable x z).compl
  rw [show {ω : LatticeConfiguration | clusterRepresentative ω x = some y} =
      {ω | (cluster ω x).Finite ∧ y ∈ cluster ω x ∧
        ∀ z ∈ cluster ω x, vertexLex y ≤ vertexLex z} by
        simp [clusterRepresentative_spec]]
  exact hfinite.inter ((measurableSet_open_reachable x y).inter hmin)

theorem measurable_clusterColoring {C : Type*} [MeasurableSpace C]
    [MeasurableSingletonClass C] [Fintype C] (c₀ : C) :
    Measurable (clusterColoring c₀) := by
  apply measurable_pi_iff.mpr
  intro x s hs
  have hdecomp : s = ⋃ c : {c : C // c ∈ s}, ({c.1}) := by
    ext c
    simp
  rw [hdecomp, Set.preimage_iUnion]
  apply MeasurableSet.iUnion
  intro c
  have hpre : {z : LatticeConfiguration × (Vertex → C) |
      clusterColoring c₀ z x = c.1} =
      (infiniteAt x ×ˢ {u : Vertex → C | c₀ = c.1}) ∪
        ⋃ y : Vertex,
          ({ω : LatticeConfiguration | clusterRepresentative ω x = some y} ×ˢ
            {u : Vertex → C | u y = c.1}) := by
    ext z
    rcases z with ⟨ω, u⟩
    rw [Set.mem_union, Set.mem_prod, Set.mem_iUnion]
    constructor
    · intro hz
      cases hr : clusterRepresentative ω x with
      | none =>
        exact Or.inl ⟨(clusterRepresentative_none_iff ω x).mp hr, by simpa [clusterColoring, hr] using hz⟩
      | some y =>
        apply Or.inr
        exact ⟨y, ⟨hr, by simpa [clusterColoring, hr] using hz⟩⟩
    · rintro (⟨hinf, hc⟩ | ⟨y, hr, hc⟩)
      · simpa [clusterColoring, (clusterRepresentative_none_iff ω x).2 hinf] using hc
      · change _ = some y at hr
        simpa [clusterColoring, hr] using hc
  change MeasurableSet {z : LatticeConfiguration × (Vertex → C) |
    clusterColoring c₀ z x = c.1}
  rw [hpre]
  apply MeasurableSet.union
  · apply (measurableSet_infiniteAt x).prod
    simp
  · exact MeasurableSet.iUnion fun y =>
      (measurableSet_clusterRepresentative x y).prod <| by
        have heval : Measurable (fun u : Vertex → C => u y) := measurable_pi_apply y
        exact heval (measurableSet_singleton c.1)

theorem clusterColoring_equivariant {C : Type*} (c₀ : C) (a : Vertex)
    (z : LatticeConfiguration × (Vertex → C)) (x : Vertex) :
    clusterColoring c₀
        (productShift (fun a => edgeTranslate a)
          (fun a => iidFieldShift (latticeShiftEquiv a)) a z) x =
      clusterColoring c₀ z (x - a) := by
  rcases z with ⟨ω, u⟩
  have hrep := clusterRepresentative_covariant a ω (latticeTranslate (-a) x)
  have hcancel : latticeTranslate a (latticeTranslate (-a) x) = x := by
    simpa using latticeTranslate_neg_cancel (-a) x
  rw [hcancel] at hrep
  have hcoord : latticeTranslate (-a) x = x - a := rfl
  cases hr : clusterRepresentative ω (x - a) with
  | none =>
    rw [← hcoord] at hr
    have hnone' : clusterRepresentative ω (x - a) = none := hr
    simp [clusterColoring, productShift, latticeShiftEquiv, hrep, hr,
      hnone']
  | some y =>
    rw [← hcoord] at hr
    have hsome' : clusterRepresentative ω (x - a) = some y := hr
    have harg : latticeTranslate a y - a = y := by
      ext <;> dsimp [latticeTranslate] <;> omega
    simp [clusterColoring, productShift, hrep, hr, hsome', Option.map_some,
      Option.elim_some]
    exact by
      change u (latticeTranslate a y - a) = u y; rw [harg]

/-- A measurable equivariant factor of the product of two mixing lattice
actions is translation ergodic. -/
theorem mixingProduct_factor_translationErgodic {C : Type*} [MeasurableSpace C]
    {μ : Measure LatticeConfiguration} {ν : Measure (Vertex → C)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : Vertex → LatticeConfiguration → LatticeConfiguration)
    (S : Vertex → (Vertex → C) → (Vertex → C))
    (hTpres : ∀ a, MeasurePreserving (T a) μ μ)
    (hSpres : ∀ a, MeasurePreserving (S a) ν ν)
    (hTmix : ∀ A B : Set LatticeConfiguration, MeasurableSet A → MeasurableSet B →
      Tendsto (fun a => μ.real (A ∩ T a ⁻¹' B)) cofinite
        (𝓝 (μ.real A * μ.real B)))
    (hSmix : ∀ A B : Set (Vertex → C), MeasurableSet A → MeasurableSet B →
      Tendsto (fun a => ν.real (A ∩ S a ⁻¹' B)) cofinite
        (𝓝 (ν.real A * ν.real B)))
    (F : LatticeConfiguration × (Vertex → C) → Vertex → C)
    (hF : Measurable F)
    (hFshift : ∀ a z x, F (productShift T S a z) x = F z (x - a)) :
    PottsDiscontinuity.IsTranslationErgodic
      ((μ.prod ν).map F) := by
  have hQmeas (a : Vertex) : Measurable ((productShift T S) a) := ((hTpres a).measurable.comp measurable_fst).prodMk ((hSpres a).measurable.comp measurable_snd)
  have hQpres (a : Vertex) : MeasurePreserving ((productShift T S) a) (μ.prod ν) (μ.prod ν) := 
    (hTpres a).prod (hSpres a)
  have hτmeas (a : Vertex) : Measurable (fun σ : Vertex → C => fun x => σ (x + a)) :=
    measurable_pi_iff.mpr fun x => measurable_pi_apply (x + a)
  constructor
  · intro a
    rw [Measure.map_map (hτmeas a) hF]
    have hcomp : (fun σ : Vertex → C => fun x => σ (x + a)) ∘ F = F ∘ (productShift T S) (-a) := by
      funext z x
      simpa using (hFshift (-a) z x).symm
    rw [hcomp, ← Measure.map_map hF (hQmeas (-a)), (hQpres (-a)).map_eq]
  · intro A hA hAinv
    let E := F ⁻¹' A
    have hEinv : ∀ a, (productShift T S) a ⁻¹' E = E := by
      intro a
      ext z
      change F ((productShift T S) a z) ∈ A ↔ _
      rw [funext (hFshift a z)]
      have hinv := Set.ext_iff.mp (hAinv (-a)) (F z)
      assumption
    rcases mixingProduct_invariant_event μ ν T S hTpres hSpres hTmix hSmix (hF hA) hEinv with h | h
    · left
      rw [Measure.map_apply hF hA]
      exact h
    · simp [*, Measure.map_apply, E, Set.preimage_compl]

/-- The canonical iid cluster-colouring factor of an RC infinite-volume limit
is translation ergodic. -/
theorem clusterColoring_map_ergodic_of_RCmixing {C : Type*} [MeasurableSpace C]
    [MeasurableSingletonClass C] [Fintype C] [Nonempty C]
    (θ : FK.Parameters) (i : Fin 2) (φ : Measure LatticeConfiguration)
    (hφ : IsRCInfiniteVolumeLimit θ.toP θ.toQ i φ) (c₀ : C) :
    IsTranslationErgodic
      ((φ.prod (iidFieldMeasure (ProbabilityTheory.uniformOn Set.univ))).map
        (clusterColoring c₀)) := by
  let ν := ProbabilityTheory.uniformOn (Set.univ : Set C)
  have : IsProbabilityMeasure (iidFieldMeasure (I := Vertex) ν) := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : Vertex => ν))
    infer_instance
  have hcolorPres (a : Vertex) :=
    iidFieldShift_measurePreserving ν (latticeShiftEquiv a)
  have hcolorMix (A B : Set (Vertex → C)) (hA : MeasurableSet A) (hB : MeasurableSet B) :=
    iidField_mixing_of_finite_separation ν c₀ latticeShiftEquiv
      eventually_latticeShift_disjoint hA hB
  have hRCmix := isRCInfiniteVolumeLimit_interior_edge_mixing θ i φ hφ
  let := hφ.1
  exact mixingProduct_factor_translationErgodic
    (fun a ω => edgeTranslate a ω)
    (fun a => iidFieldShift (latticeShiftEquiv a))
    (fun a => ⟨edgeTranslate_measurable a, hRCmix.1 a⟩) hcolorPres
    hRCmix.2 hcolorMix
    (clusterColoring c₀) (measurable_clusterColoring c₀)
    (clusterColoring_equivariant c₀)

end PottsDiscontinuity.PottsThm
