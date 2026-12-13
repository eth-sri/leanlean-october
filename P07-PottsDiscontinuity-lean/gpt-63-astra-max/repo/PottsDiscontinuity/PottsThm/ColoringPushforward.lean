module

public import PottsDiscontinuity.Potts.FreeSpinFormula
public import PottsDiscontinuity.PottsThm.ColoringFactor

@[expose] public section

noncomputable section

namespace PottsDiscontinuity.PottsThm

open MeasureTheory FK Potts RCInfinite Duality
open scoped ENNReal Classical

/-- An iid field assigns independent coordinate values at any finite family
of distinct sites. -/
theorem iidFieldMeasure_injective_cylinder {A C : Type*} [Fintype A]
    [DecidableEq A] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Finite C] [DecidableEq Vertex] (ν : Measure C) [IsProbabilityMeasure ν]
    (v : A → Vertex) (hv : Function.Injective v) (ξ : A → C) :
    iidFieldMeasure ν {u : Vertex → C | ∀ a, u (v a) = ξ a} =
      ∏ a : A, ν {ξ a} := by
  let S := Finset.univ.image v
  let rep (y : ↥S) := Classical.choose (Finset.mem_image.mp y.2)
  let t := fun y => if hy : y ∈ S then {ξ (rep ⟨y, hy⟩)} else Set.univ
  have hevent : {u : Vertex → C | ∀ a, u (v a) = ξ a} = Set.pi S t := by
    grind
  rw [hevent]
  change Measure.infinitePi (fun _ : Vertex => ν) (Set.pi S t) = _
  have hpi : Measure.infinitePi (fun _ : Vertex => ν) (Set.pi S t) =
      ∏ y ∈ S, ν (t y) := by
    apply Measure.infinitePi_pi
    intro y hy
    simp [t, hy]
  rw [hpi, Finset.prod_image hv.injOn]
  grind

/-- Distinct iid coordinates attached to the classes of a finite observed
partition have the ordinary product law. -/
theorem iidFieldMeasure_quotient_cylinder {A C : Type*} [Fintype A]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    [DecidableEq Vertex] (ν : Measure C) [IsProbabilityMeasure ν]
    (R : Setoid A) [Fintype (Quotient R)]
    (v : Quotient R → Vertex) (hv : Function.Injective v)
    (ξ : Quotient R → C) :
    iidFieldMeasure ν
        {u : Vertex → C | ∀ a, u (v (Quotient.mk R a)) = ξ (Quotient.mk R a)} =
      ∏ c : Quotient R, ν {ξ c} := by
  have hset : {u : Vertex → C |
      ∀ a, u (v (Quotient.mk R a)) = ξ (Quotient.mk R a)} =
      {u : Vertex → C | ∀ c : Quotient R, u (v c) = ξ c} := by
    ext u
    constructor
    · intro h c
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c
      exact h a
    · grind
  rw [hset]
  apply iidFieldMeasure_injective_cylinder <;> assumption

/-- Conditional cylinder probability for coordinates indexed by the classes of
a finite observed relation, represented by distinct lattice sites. -/
theorem iidFieldMeasure_observedColoring_of_compatible {A C : Type*} [Fintype A]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    [DecidableEq Vertex] (ν : Measure C) [IsProbabilityMeasure ν]
    (R : Setoid A) [Fintype (Quotient R)] (rep : A → Vertex)
    (hrep : ∀ a b, R a b ↔ rep a = rep b) (ξ : A → C)
    (hξ : R ≤ Setoid.ker ξ) :
    iidFieldMeasure ν {u : Vertex → C | ∀ a, u (rep a) = ξ a} =
      ∏ c : Quotient R, ν {ξ (Classical.choose (Quotient.exists_rep c))} := by
  let repQ := Quotient.lift rep (fun a b => (hrep a b).mp)
  have hrepQ (a : A) : repQ (Quotient.mk R a) = rep a := rfl
  have hinj : Function.Injective repQ := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    aesop (add safe apply Quotient.sound)
  let ξQ := Quotient.lift ξ (fun a b hab => hξ hab)
  have hξQ (a : A) : ξQ (Quotient.mk R a) = ξ a := rfl
  have hset : {u : Vertex → C | ∀ a, u (rep a) = ξ a} =
      {u : Vertex → C | ∀ c : Quotient R, u (repQ c) = ξQ c} := by
    ext u
    constructor
    · intro h c
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c
      simp_all
    · intro h a
      exact h (Quotient.mk R a)
  have hquotset : {u : Vertex → C |
      ∀ a, u (repQ (Quotient.mk R a)) = ξQ (Quotient.mk R a)} =
      {u : Vertex → C | ∀ c : Quotient R, u (repQ c) = ξQ c} := by
    assumption
  rw [hset, ← hquotset]
  have hprob := iidFieldMeasure_quotient_cylinder ν R repQ hinj ξQ
  grind

/-- An incompatible observed pattern has zero iid coloring probability. -/
theorem iidFieldMeasure_observedColoring_of_incompatible {A C : Type*} [Fintype A]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    [DecidableEq Vertex] (ν : Measure C) [IsProbabilityMeasure ν]
    (R : Setoid A) (rep : A → Vertex)
    (hrep : ∀ a b, R a b ↔ rep a = rep b) (ξ : A → C)
    (hξ : ¬ R ≤ Setoid.ker ξ) :
    iidFieldMeasure ν {u : Vertex → C | ∀ a, u (rep a) = ξ a} = 0 := by
  obtain ⟨a, b, hab, hcolors⟩ : ∃ a b, R a b ∧ ξ a ≠ ξ b := by
    by_contra h
    apply hξ
    intro a b hab
    by_contra hne
    exact h ⟨a, b, hab, hne⟩
  have hempty : {u : Vertex → C | ∀ a, u (rep a) = ξ a} = ∅ := by
    grind
  rw [hempty]
  simp

theorem pottsUniformColor_singleton (q : ℕ)
    (c : Set.Icc 1 q) :
    ProbabilityTheory.uniformOn Set.univ {c} =
      (q : ℝ≥0∞)⁻¹ := by
  have h := ProbabilityTheory.uniformOn_apply_finset
    (s := Finset.univ) (t := {c})
  have hcard : (Finset.univ : Finset (Set.Icc 1 q)).card = q := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      PottsDiscontinuity.Potts.card_pottsColors]
  rw [hcard] at h
  simpa using h

/-- For a fixed free bond configuration with finite clusters, the iid
representative coloring has the free Edwards--Sokal cylinder kernel. -/
theorem freeClusterColoring_fiber_cylinder_uniform (q : ℕ) (hq : 0 < q)
    (ω : LatticeConfiguration) (A : Finset Vertex) (ξ : SpinSpace q)
    [Fintype (Quotient (infiniteFreePartition (fun a : ↥A => a.val) ω))]
    (hfinite : ∀ x, (RCInfinite.cluster ω x).Finite) :
    iidFieldMeasure (ProbabilityTheory.uniformOn Set.univ)
      {u : Vertex → Set.Icc 1 q | ∀ a : ↥A,
        clusterColoring ⟨1, le_rfl, by omega⟩ (ω, u) a.val = ξ a.val} =
      ENNReal.ofReal (clusterCylinderProbability
        (infiniteFreePartition (fun a : ↥A => a.val) ω) id
        (fun a : ↥A => ξ a.val)) := by
  let R := infiniteFreePartition (fun a : ↥A => a.val) ω
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  have hrepExists (a : ↥A) : ∃ y, clusterRepresentative ω a.val = some y := by
    have hne : clusterRepresentative ω a.val ≠ none := by
      simp [clusterRepresentative, hfinite]
    cases h : clusterRepresentative ω a.val with
    | none => grind
    | some y => simp
  let repA (a : ↥A) := Classical.choose (hrepExists a)
  have hrepA (a : ↥A) : clusterRepresentative ω a.val = some (repA a) :=
    Classical.choose_spec (hrepExists a)
  have hrep (a b : ↥A) : R a b ↔ repA a = repA b := (clusterRepresentative_eq_iff_reachable ω a.val b.val (hfinite a.val) (hfinite b.val)).symm.trans (by simp [hrepA])
  have hset : {u : Vertex → Set.Icc 1 q | ∀ a : ↥A,
      clusterColoring ⟨1, le_rfl, by omega⟩ (ω, u) a.val = ξ a.val} =
      {u : Vertex → Set.Icc 1 q | ∀ a : ↥A, u (repA a) = ξ a.val} := by
    ext u
    simp [clusterColoring, hrepA]
  rw [hset]
  by_cases hcompat : R ≤ Setoid.ker (fun a : ↥A => ξ a.val)
  · rw [iidFieldMeasure_observedColoring_of_compatible
      (ProbabilityTheory.uniformOn Set.univ) R repA hrep
      (fun a : ↥A => ξ a.val) hcompat]
    have hatom (c : Set.Icc 1 q) := pottsUniformColor_singleton q c
    simp_rw [hatom]
    rw [Finset.prod_const]
    have hcount : observedClassCount R id = Nat.card (Quotient R) := rfl
    have hcompatId : R.comap id ≤ Setoid.ker (fun a : ↥A => ξ a.val) := hcompat
    unfold PottsDiscontinuity.Potts.clusterCylinderProbability
    rw [ite_eq_left hcompatId, hcount,
      PottsDiscontinuity.Potts.card_pottsColors, Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hqreal _),
      ENNReal.ofReal_pow hqreal.le, ENNReal.ofReal_natCast]
    exact ENNReal.inv_pow.symm
  · rw [iidFieldMeasure_observedColoring_of_incompatible
      (ProbabilityTheory.uniformOn Set.univ) R repA hrep
      (fun a : ↥A => ξ a.val) hcompat]
    simp [PottsDiscontinuity.Potts.clusterCylinderProbability,
      Setoid.comap_id, R, hcompat]

/-- A pinned quotient coloring has independent iid colors on every observed
class except the distinguished class represented by `none`. -/
theorem iidFieldMeasure_pinnedObservedColoring_of_compatible
    {A C : Type*} [Fintype A] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Finite C] [DecidableEq Vertex] (ν : Measure C) [IsProbabilityMeasure ν]
    (R : Setoid (Option A)) [Fintype (Quotient R)]
    [Fintype {c : Quotient R // c ≠ Quotient.mk R none}]
    (rep : Option A → Option Vertex)
    (hrep : ∀ a b, R a b ↔ rep a = rep b)
    (hrepGhost : rep none = none) (c₀ : C) (ξ : Option A → C)
    (hξGhost : ξ none = c₀) (hcompat : R ≤ Setoid.ker ξ) :
    iidFieldMeasure ν {u : Vertex → C | ∀ a : Option A,
      (rep a).elim c₀ u = ξ a} =
      ∏ c : {c : Quotient R // c ≠ Quotient.mk R none},
        ν {ξ (Classical.choose (Quotient.exists_rep c.val))} := by
  let Q := Quotient R
  let ghost := Quotient.mk R none
  let repQ := Quotient.lift rep
    (fun a b => (hrep a b).mp)
  have hrepQGhost : repQ ghost = none := by assumption
  have hinj : Function.Injective repQ := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    aesop (add safe apply Quotient.sound)
  let ξQ := Quotient.lift ξ (fun a b hab => hcompat hab)
  have hξQ (a : Option A) : ξQ (Quotient.mk R a) = ξ a := rfl
  have hξQGhost : ξQ ghost = c₀ := by assumption
  let Qnz := {c : Q // c ≠ ghost}
  have hrepExists (c : Qnz) : ∃ v, repQ c.val = some v := by
    cases h : repQ c.val with
    | none =>
      grind
    | some v => simp
  let repNz (c : Qnz) := Classical.choose (hrepExists c)
  have hrepNz (c : Qnz) : repQ c.val = some (repNz c) :=
    Classical.choose_spec (hrepExists c)
  have heventQ : {u : Vertex → C | ∀ a : Option A,
      (rep a).elim c₀ u = ξ a} =
      {u : Vertex → C | ∀ c : Q, (repQ c).elim c₀ u = ξQ c} := by
    ext u
    constructor
    · intro hu c
      obtain ⟨a, rfl⟩ := Quotient.exists_rep c
      exact hu a
    · intro hu a
      exact hu (Quotient.mk R a)
  have heventNz : {u : Vertex → C | ∀ c : Q,
      (repQ c).elim c₀ u = ξQ c} =
      {u : Vertex → C | ∀ c : Qnz, u (repNz c) = ξQ c.val} := by
    ext u
    constructor
    · intro hu c
      simpa [hrepNz] using hu c.val
    · intro hu c
      by_cases hc : c = ghost
      · simp [*]
      · simpa [hrepNz ⟨c, hc⟩] using hu ⟨c, hc⟩
  rw [heventQ, heventNz,
    iidFieldMeasure_injective_cylinder ν repNz (by
    intro c d hcd
    apply Subtype.ext
    apply hinj
    simp [*])
    (fun c : Qnz => ξQ c.val)]
  grind

/-- The representative of an observed wired class is the ghost point for the
distinguished class and the lexicographic representative otherwise. -/
def wiredObservedRepresentative {A : Type*} (ω : LatticeConfiguration)
    (v : A → Vertex) (a : Option A) : Option Vertex :=
  a.elim none (fun x => clusterRepresentative ω (v x))

private theorem rcCluster_eq_of_reachable (ω : LatticeConfiguration) {x y : Vertex}
    (hxy : (rcInfiniteOpenGraph ω).Reachable x y) :
    RCInfinite.cluster ω x = RCInfinite.cluster ω y := by
  ext z
  constructor
  · solve_by_elim [hxy.symm.trans]
  · solve_by_elim [hxy.trans]

theorem wiredObservedRepresentative_eq_iff {A : Type*} [Fintype A]
    (ω : LatticeConfiguration) (v : A → Vertex) (a b : Option A) :
    infiniteWiredPartition (Option.map v) ω a b ↔
      wiredObservedRepresentative ω v a = wiredObservedRepresentative ω v b := by
  let H := rcInfiniteOpenGraph ω
  cases a with
  | none =>
    cases b with
    | none => simp
    | some b =>
      constructor
      · intro hab
        have hba := (infiniteMergedSetoid H).symm hab
        have hinf := (infiniteMergedSetoid_some_none H (v b)).mp hba
        have hnone : clusterRepresentative ω (v b) = none :=
          (clusterRepresentative_none_iff ω (v b)).2 hinf
        simp [wiredObservedRepresentative, hnone]
      · intro hrep
        have hnone : clusterRepresentative ω (v b) = none := hrep.symm
        have hinf : clusterIsInfinite H (v b) := (clusterRepresentative_none_iff ω (v b)).1 hnone
        exact (infiniteMergedSetoid H).symm
          ((infiniteMergedSetoid_some_none H (v b)).mpr hinf)
  | some a =>
    cases b with
    | none =>
      change infiniteMergedSetoid H (some (v a)) none ↔ _
      constructor
      · intro hab
        have hinf := (infiniteMergedSetoid_some_none H (v a)).mp hab
        have hnone : clusterRepresentative ω (v a) = none :=
          (clusterRepresentative_none_iff ω (v a)).2 hinf
        assumption
      · intro hrep
        have hnone : clusterRepresentative ω (v a) = none := hrep
        have hinf : clusterIsInfinite H (v a) := (clusterRepresentative_none_iff ω (v a)).1 hnone
        simpa
    | some b =>
      change infiniteMergedSetoid H (some (v a)) (some (v b)) ↔ _
      have hia : clusterIsInfinite H (v a) ↔ (RCInfinite.cluster ω (v a)).Infinite := by
        simp [clusterIsInfinite, H, RCInfinite.cluster]
      have hib : clusterIsInfinite H (v b) ↔ (RCInfinite.cluster ω (v b)).Infinite := by
        simp [clusterIsInfinite, H, RCInfinite.cluster]
      by_cases hfa : (RCInfinite.cluster ω (v a)).Finite
      · by_cases hfb : (RCInfinite.cluster ω (v b)).Finite
        · rw [infiniteMergedSetoid_some_some]
          have hrep := clusterRepresentative_eq_iff_reachable ω (v a) (v b) hfa hfb
          simpa [wiredObservedRepresentative, hia, hib, hfa, hfb] using hrep.symm
        · rw [infiniteMergedSetoid_some_some]
          have hnotReach : ¬ H.Reachable (v a) (v b) := by
            intro hxy
            have heq := rcCluster_eq_of_reachable ω hxy
            simp_all
          have hxrep : clusterRepresentative ω (v a) ≠ none := by
            simp [clusterRepresentative, hfa]
          have hyrep : clusterRepresentative ω (v b) = none :=
            (clusterRepresentative_none_iff ω (v b)).2 hfb
          have hrepNe : clusterRepresentative ω (v a) ≠ clusterRepresentative ω (v b) := by
            simp_all
          tauto
      · by_cases hfb : (RCInfinite.cluster ω (v b)).Finite
        · rw [infiniteMergedSetoid_some_some]
          have hnotReach : ¬ H.Reachable (v a) (v b) := by
            intro hxy
            have heq := rcCluster_eq_of_reachable ω hxy
            simp_all
          have hxrep : clusterRepresentative ω (v a) = none :=
            (clusterRepresentative_none_iff ω (v a)).2 hfa
          have hyrep : clusterRepresentative ω (v b) ≠ none := by
            simp [clusterRepresentative, hfb]
          have hrepNe : clusterRepresentative ω (v a) ≠ clusterRepresentative ω (v b) := by
            grind
          tauto
        · rw [infiniteMergedSetoid_some_some]
          have hxrep : clusterRepresentative ω (v a) = none :=
            (clusterRepresentative_none_iff ω (v a)).2 hfa
          have hyrep : clusterRepresentative ω (v b) = none :=
            (clusterRepresentative_none_iff ω (v b)).2 hfb
          have hinfa : clusterIsInfinite H (v a) := hfa
          have hinfb : clusterIsInfinite H (v b) := hfb
          constructor
          · intro _
            exact hxrep.trans hyrep.symm
          · grind

/-- For a fixed wired configuration, canonical coloring by iid colors on
finite clusters and the boundary color on all infinite clusters has the
pinned Edwards--Sokal cylinder probability. -/
theorem wiredClusterColoring_fiber_cylinder_uniform (q : ℕ) (hq : 0 < q)
    (ω : LatticeConfiguration) (A : Finset Vertex) (ξ : SpinSpace q)
    (i : Fin (q + 1)) (hi : 1 ≤ (i : ℕ)) :
    iidFieldMeasure (ProbabilityTheory.uniformOn Set.univ)
      {u : Vertex → Set.Icc 1 q | ∀ a : ↥A,
        clusterColoring (boundaryColor q i hi) (ω, u) a.val = ξ a.val} =
      ENNReal.ofReal (pinnedClusterCylinderProbability
        (infiniteWiredPartition (Option.map (fun a : ↥A => a.val)) ω)
        some (fun a : ↥A => ξ a.val) none (boundaryColor q i hi)) := by
  let ν :=
    ProbabilityTheory.uniformOn (Set.univ : Set (Set.Icc 1 q))
  let c₀ := boundaryColor q i hi
  let v : ↥A → Vertex := fun a => a.val
  let R := infiniteWiredPartition (Option.map v) ω
  let rep := wiredObservedRepresentative ω v
  let ξ' := markedMap (fun a : ↥A => ξ a.val) c₀
  let Q := Quotient R
  let ghost := Quotient.mk R none
  let Qnz := {c : Q // c ≠ ghost}
  let : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  have hrep := wiredObservedRepresentative_eq_iff ω v
  have hcomap (a b : Option ↥A) :
      R.comap (markedMap some none) a b ↔ R a b := by
    cases a <;> cases b <;> rfl
  have hcompKernel :
      R.comap (markedMap some none) ≤ Setoid.ker (markedMap (fun a : ↥A => ξ a.val) c₀) ↔
        R ≤ Setoid.ker ξ' := by
    constructor
    · intro h a b hab
      have hh := h ((hcomap a b).2 hab)
      assumption
    · intro h a b hab
      have hh := h ((hcomap a b).1 hab)
      assumption
  let E :=
    {u | ∀ a : Option ↥A, (rep a).elim c₀ u = ξ' a}
  have hE : E = {u : Vertex → Set.Icc 1 q | ∀ a : ↥A,
      clusterColoring c₀ (ω, u) a.val = ξ a.val} := by
    ext u
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · intro hu a
      exact hu (some a)
    · intro hu a
      cases a with
      | none => rfl
      | some a =>
        exact hu a
  rw [← hE]
  by_cases hcompat : R ≤ Setoid.ker ξ'
  · rw [iidFieldMeasure_pinnedObservedColoring_of_compatible ν R rep hrep
      rfl c₀ ξ' rfl hcompat]
    have hatom (c : Set.Icc 1 q) : ν {c} = (q : ℝ≥0∞)⁻¹ := pottsUniformColor_singleton ..
    simp_rw [hatom]
    rw [Finset.prod_const]
    have hcardNz : Nat.card Qnz = Nat.card Q - 1 := by
      calc
        Nat.card Qnz = Fintype.card Qnz := Nat.card_eq_fintype_card
        _ = Fintype.card Q - Fintype.card {c : Q // c = ghost} :=
          Fintype.card_subtype_compl _
        _ = _ := by simp
    have hcount : observedClassCount R (markedMap some none) = Nat.card Q := by
      rw [observedClassCount_eq_range]
      have hrange : Set.range (Quotient.mk R ∘ markedMap some none) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro c
        obtain ⟨a, rfl⟩ := Quotient.exists_rep c
        exact ⟨a, by
          cases a <;> rfl⟩
      rw [hrange]
      simp [Q]
    unfold pinnedClusterCylinderProbability
    rw [ite_eq_left (hcompKernel.2 hcompat), hcount, PottsDiscontinuity.Potts.card_pottsColors,
      Finset.card_univ, Nat.card_eq_fintype_card.symm.trans hcardNz]
    have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
    rw [ENNReal.ofReal_inv_of_pos (pow_pos hqreal _), ENNReal.ofReal_pow hqreal.le,
      ENNReal.ofReal_natCast]
    exact ENNReal.inv_pow.symm
  · have hEmpty : E = ∅ := by
      ext u
      simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hu
      apply hcompat
      intro a b hab
      calc
        ξ' a = (rep a).elim c₀ u := (hu a).symm
        _ = (rep b).elim c₀ u := congrArg (fun x : Option Vertex => x.elim c₀ u)
          ((hrep a b).mp hab)
        _ = ξ' b := hu b
    rw [hEmpty, MeasureTheory.measure_empty]
    unfold pinnedClusterCylinderProbability; rw [ite_eq_right (fun hk => hcompat (hcompKernel.1 hk))]; simp

/-- Integrating a finite partition kernel over the first factor gives its
finite weighted sum. -/
theorem lintegral_finitePartitionKernel {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype (Setoid A)] (μ : Measure Ω)
    (r : Ω → Setoid A) (K : Setoid A → ℝ≥0∞)
    (hr : ∀ R, MeasurableSet {ω | r ω = R}) :
    ∫⁻ ω, K (r ω) ∂μ =
      ∑ R : Setoid A, K R * μ {ω | r ω = R} := by
  let f := fun R =>
    {ω | r ω = R}.indicator (fun _ => K R)
  have hf : (fun ω => K (r ω)) = fun ω => ∑ R : Setoid A, f R ω := by
    funext ω
    dsimp [f]
    rw [Finset.sum_eq_single (r ω)]
    · simp
    · intro R _ hR
      simp [hR.symm]
    · simp
  rw [hf, lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro R hR
    rw [lintegral_indicator_const (hr R)]
  · intro R hR
    exact measurable_const.indicator (hr R)

theorem toReal_lintegral_finitePartitionKernel {Ω A : Type*} [MeasurableSpace Ω]
    [Finite A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → Setoid A) (K : Setoid A → ℝ)
    (hK : ∀ R, 0 ≤ K R)
    (hr : ∀ R, MeasurableSet {ω | r ω = R}) :
    (∫⁻ ω, ENNReal.ofReal (K (r ω)) ∂μ).toReal =
      PottsDiscontinuity.Potts.partitionExpectation μ r K := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Setoid A)
  rw [lintegral_finitePartitionKernel μ r (fun R => ENNReal.ofReal (K R)) hr]
  unfold PottsDiscontinuity.Potts.partitionExpectation
  rw [ENNReal.toReal_sum (fun R hR =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))]
  apply Finset.sum_congr rfl
  intro R hR
  calc
    _ =
        K R * (μ {ω | r ω = R}).toReal := by simp [hK]
    _ = _ := mul_comm _ _

/-- The canonical free cluster coloring has the Edwards--Sokal cylinder law
whenever the bond measure almost surely has only finite clusters. -/
theorem freeColoringMap_isFreeESC (q : ℕ) (hq : 4 < q)
    (φ : ProbabilityMeasure LatticeConfiguration)
    (hno : φ.toMeasure Duality.existsInfiniteCluster = 0) :
    IsFreeEdwardsSokalColouring q φ.toMeasure
      ((φ.toMeasure.prod (iidFieldMeasure
        (ProbabilityTheory.uniformOn Set.univ))).map
          (clusterColoring ⟨1, le_rfl, by omega⟩)) := by
  let ν :=
    ProbabilityTheory.uniformOn (Set.univ : Set (Set.Icc 1 q))
  let c₀ : Set.Icc 1 q := ⟨1, le_rfl, by omega⟩
  have : Nonempty (Set.Icc 1 q) := ⟨c₀⟩
  have : IsProbabilityMeasure (iidFieldMeasure (I := Vertex) ν) := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : Vertex => ν))
    infer_instance
  let F := clusterColoring c₀
  have hF := measurable_clusterColoring c₀
  refine ⟨inferInstance, ?_⟩
  intro A ξ
  let E :=
    {z | ∀ a : ↥A, clusterColoring c₀ z a.val = ξ a.val}
  have hEq : E = F ⁻¹' spinCylinder q A ξ := by
    ext z
    simp [E, F, spinCylinder]
  have hCyl := (spinCylinder_isClopen q A ξ).isOpen.measurableSet
  have hfinite_ae : ∀ᵐ ω ∂φ.toMeasure, ∀ x, (RCInfinite.cluster ω x).Finite := by
    have hnot : ∀ᵐ ω ∂φ.toMeasure, ω ∉ Duality.existsInfiniteCluster := ae_iff.mpr (by simpa using hno)
    filter_upwards [hnot] with ω hω x
    simp [Duality.existsInfiniteCluster, Set.mem_ofPred_eq, not_exists] at hω
    by_contra hfinite
    tauto
  let r :=
    infiniteFreePartition (fun a : ↥A => a.val)
  let K :=
    fun R => clusterCylinderProbability R id (fun a : ↥A => ξ a.val)
  have hRmeas (R : Setoid (↥A)) : MeasurableSet {ω | r ω = R} := infiniteFreePartition_measurableSet ..
  have hKnonneg (R : Setoid (↥A)) : 0 ≤ K R := by
    dsimp [K, clusterCylinderProbability]
    split_ifs <;> positivity
  calc
    _ =
        (∫⁻ ω, ENNReal.ofReal (K (r ω)) ∂φ.toMeasure).toReal := by
      rw [Measure.real_def, Measure.map_apply hF hCyl, ← hEq, Measure.prod_apply (by
        rw [hEq]
        exact hF hCyl),
        lintegral_congr_ae (by
        filter_upwards [hfinite_ae] with ω hfinite
        exact freeClusterColoring_fiber_cylinder_uniform q (by omega) ω A ξ hfinite)]
    _ = _ := by
      rw [toReal_lintegral_finitePartitionKernel φ.toMeasure r K hKnonneg hRmeas]
      rfl

/-- The canonical wired cluster coloring has the wired Edwards--Sokal cylinder
law for every bond measure. Infinite clusters are assigned the fixed boundary
color. -/
theorem wiredColoringMap_isWiredESC (q : ℕ) (hq : 4 < q)
    (φ : ProbabilityMeasure LatticeConfiguration) (i : Fin (q + 1))
    (hi : 1 ≤ (i : ℕ)) :
    IsWiredEdwardsSokalColouring q φ.toMeasure i hi
      ((φ.toMeasure.prod (iidFieldMeasure
        (ProbabilityTheory.uniformOn Set.univ))).map
          (clusterColoring (boundaryColor q i hi))) := by
  let ν :=
    ProbabilityTheory.uniformOn (Set.univ : Set (Set.Icc 1 q))
  let c₀ := boundaryColor q i hi
  have : Nonempty (Set.Icc 1 q) := ⟨⟨1, le_rfl, by omega⟩⟩
  have : IsProbabilityMeasure (iidFieldMeasure (I := Vertex) ν) := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : Vertex => ν))
    infer_instance
  let F := clusterColoring c₀
  have hF := measurable_clusterColoring c₀
  refine ⟨inferInstance, ?_⟩
  intro A ξ
  let E :=
    {z | ∀ a : ↥A, clusterColoring c₀ z a.val = ξ a.val}
  have hEq : E = F ⁻¹' spinCylinder q A ξ := by
    ext z
    simp [E, F, spinCylinder]
  have hCyl := (spinCylinder_isClopen q A ξ).isOpen.measurableSet
  let r :=
    infiniteWiredPartition (Option.map (fun a : ↥A => a.val))
  let K := fun R =>
    pinnedClusterCylinderProbability R some (fun a : ↥A => ξ a.val) none c₀
  have hRmeas (R : Setoid (Option ↥A)) : MeasurableSet {ω | r ω = R} := infiniteWiredPartition_measurableSet ..
  have hKnonneg (R : Setoid (Option ↥A)) : 0 ≤ K R := by
    dsimp [K, pinnedClusterCylinderProbability]
    split_ifs <;> positivity
  have hfiber (ω : LatticeConfiguration) :
      iidFieldMeasure ν (Prod.mk ω ⁻¹' E) = ENNReal.ofReal (K (r ω)) := wiredClusterColoring_fiber_cylinder_uniform q (by omega) ω A ξ i hi
  calc
    _ =
        (∫⁻ ω, ENNReal.ofReal (K (r ω)) ∂φ.toMeasure).toReal := by
      rw [Measure.real_def, Measure.map_apply hF hCyl, ← hEq, Measure.prod_apply (by
        rw [hEq]
        exact hF hCyl), lintegral_congr_ae (Filter.Eventually.of_forall hfiber)]
    _ = _ := by
      rw [toReal_lintegral_finitePartitionKernel φ.toMeasure r K hKnonneg hRmeas]
      rfl

end PottsDiscontinuity.PottsThm
