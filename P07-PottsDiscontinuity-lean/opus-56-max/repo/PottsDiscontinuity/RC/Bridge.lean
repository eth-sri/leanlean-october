module

public import PottsDiscontinuity.RC.Limit
public import PottsDiscontinuity.Infra.CylinderUniqueness

/-! # The frozen definitions

The box measures of the statement are finite volume laws, and the only infinite volume limits are the two states. -/

@[expose] public section

open Finset Function MeasureTheory Filter Topology
open scoped Classical

namespace PottsDiscontinuity.RC

abbrev Bond := squareLattice.edgeSet

abbrev lat : Bond → Sym2 (ℤ × ℤ) := Subtype.val

/-- The embedding of the edges of a box. -/
abbrev boxEdge (V : Finset (ℤ × ℤ)) : (squareLattice.induce (V : Set (ℤ × ℤ))).edgeSet ↪ Bond :=
  (SimpleGraph.Embedding.induce (V : Set (ℤ × ℤ))).mapEdgeSet

theorem mem_range_boxEdge {V : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} {h : s(x, y) ∈ squareLattice.edgeSet} :
    (⟨s(x, y), h⟩ : Bond) ∈ Set.range (boxEdge V) ↔ x ∈ V ∧ y ∈ V := by
  constructor
  · rintro ⟨⟨e, he⟩, h'⟩
    have h' := Subtype.ext_iff.1 h'
    induction e with | _ a b =>
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨a.2, b.2⟩, ⟨b.2, a.2⟩]
  · exact fun ⟨hx, hy⟩ => ⟨⟨s(⟨x, hx⟩, ⟨y, hy⟩), h⟩, rfl⟩

/-- Sites outside a box are in infinite clusters of configurations which are open outside the box. -/
theorem infinite_cluster_of_notMem {n : ℕ} {x : ℤ × ℤ} (hx : x ∉ box n) {ω : Bond → Bool} (hω : ∀ e, (∀ x ∈ lat e, x ∉ box n) → ω e = true) :
    (cluster lat ω x).Infinite := by
  obtain ⟨d, hd, h⟩ : ∃ d : ℤ × ℤ, |d.1| + |d.2| = 1 ∧ ∀ k : ℕ, x + k • d ∉ box n := by
    simp only [box, mem_product, mem_Icc, not_and_or, not_le] at hx ⊢
    rcases hx with (h | h) | (h | h)
    exacts [⟨(-1, 0), by simp, fun k => by simp; omega⟩, ⟨(1, 0), by simp, fun k => by simp; omega⟩,
      ⟨(0, -1), by simp, fun k => by simp; omega⟩, ⟨(0, 1), by simp, fun k => by simp; omega⟩]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => x + k • d) (fun k l hkl => ?_) fun k => ?_
  · have hd' : d ≠ 0 := by rintro rfl; simp at hd
    exact_mod_cast smul_left_injective ℤ hd' (by simpa using hkl : (k : ℤ) • d = (l : ℤ) • d)
  · induction k with
    | zero => simp [cluster]
    | succ k ih =>
      have ha : s(x + k • d, x + (k + 1) • d) ∈ squareLattice.edgeSet := by
        change |(x + k • d).1 - (x + (k + 1) • d).1| + |(x + k • d).2 - (x + (k + 1) • d).2| = 1
        rw [← hd, ← abs_neg d.1, ← abs_neg d.2]
        congr 2 <;> simp <;> ring
      refine SimpleGraph.Reachable.trans ih (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨⟨_, ha⟩, hω _ ?_, rfl⟩, SimpleGraph.Adj.ne (G := squareLattice) ha⟩))
      exact fun y hy => (Sym2.mem_iff.1 hy).elim (fun e => e ▸ h k) fun e => e ▸ h (k + 1)

variable {n : ℕ} {b : Bool} (σ : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet → Bool)

/-- Connected in the box to its boundary, which is wired. -/
def Wired (b : Bool) (x : (box n : Set (ℤ × ℤ))) : Prop :=
  b = true ∧ ∃ y : (box n : Set (ℤ × ℤ)), (rcOpenGraph _ σ).Reachable x y ∧ y.1 ∈ vertexBoundary (box n)

variable {σ}

theorem reachable_box {x y : (box n : Set (ℤ × ℤ))} (h : (rcOpenGraph _ σ).Reachable x y) :
    (graph lat (extend (boxEdge _) σ fun _ => b)).Reachable x.1 y.1 := by
  refine h.map (⟨Subtype.val, fun {x y} h => ?_⟩ : rcOpenGraph _ σ →g _)
  obtain ⟨⟨h, h'⟩, hxy⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
  exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨boxEdge _ ⟨_, h⟩, ((boxEdge _).injective.extend_apply ..).trans h', rfl⟩, Subtype.coe_injective.ne hxy⟩

theorem reachable_of_not_wired {x : (box n : Set (ℤ × ℤ))} (hx : ¬ Wired σ b x) {y : ℤ × ℤ}
    (h : (graph lat (extend (boxEdge _) σ fun _ => b)).Reachable x.1 y) : ∃ hy, (rcOpenGraph _ σ).Reachable x ⟨y, hy⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨x.2, .rfl⟩
  | @tail y z _ h ih =>
    obtain ⟨hy, ih⟩ := ih
    obtain ⟨⟨⟨_, he⟩, h, rfl⟩, hyz⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
    by_cases hz : z ∈ box n
    · refine ⟨hz, ih.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨he, ?_⟩, fun h => hyz (Subtype.ext_iff.1 h)⟩))⟩
      exact ((boxEdge _).injective.extend_apply ..).symm.trans h
    · rw [extend_apply' _ _ _ fun h => hz (mem_range_boxEdge.1 h).2] at h
      exact (hx ⟨h, _, ih, hy, z, he, hz⟩).elim

theorem label_eq_none_iff {x : (box n : Set (ℤ × ℤ))} :
    label lat (extend (boxEdge _) σ fun _ => b) x.1 = none ↔ Wired σ b x := by
  rw [label_eq_none]
  constructor
  · refine fun h => by_contra fun hx => h ((box n).finite_toSet.subset fun y hy => (reachable_of_not_wired hx hy).1)
  · rintro ⟨rfl, y, h, hy, z, ha, hz⟩
    have hω e (he : e ∉ Set.range (boxEdge (box n))) : extend (boxEdge _) σ (fun _ => true) e = true := extend_apply' _ _ _ he
    rw [cluster_congr ((reachable_box h).trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2
      ⟨⟨⟨s(y.1, z), ha⟩, hω _ fun h => hz (mem_range_boxEdge.1 h).2, rfl⟩, SimpleGraph.Adj.ne (G := squareLattice) ha⟩)))]
    refine infinite_cluster_of_notMem hz fun ⟨e, he⟩ h => hω _ fun h' => ?_
    induction e with | _ a b =>
    exact h a (Sym2.mem_mk_left a b) (mem_range_boxEdge.1 h').1

theorem label_eq_iff_reachable {x y : (box n : Set (ℤ × ℤ))} (hx : ¬ Wired σ b x) :
    label lat (extend (boxEdge _) σ fun _ => b) x.1 = label lat (extend (boxEdge _) σ fun _ => b) y.1 ↔
      (rcOpenGraph _ σ).Reachable x y := by
  rw [label_eq_iff, or_iff_left fun h => hx (label_eq_none_iff.1 (label_eq_none.2 h.1))]
  exact ⟨fun h => (reachable_of_not_wired hx h).2, reachable_box⟩

theorem count_box (σ : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet → Bool) (i : Fin 2) :
    count lat (box n) (extend (boxEdge _) σ fun _ => decide (i = 1)) =
      if i = 0 then rcFreeClusterCount (box n) σ else rcWiredClusterCount (box n) σ := by
  let b := decide (i = 1)
  let l (x : (box n : Set (ℤ × ℤ))) := label lat (extend (boxEdge _) σ fun _ => b) x.1
  have hW x y (h : (rcOpenGraph _ σ).Reachable x y) (hy : Wired σ b y) : Wired σ b x := ⟨hy.1, hy.2.imp fun _ h' => ⟨h.trans h'.1, h'.2⟩⟩
  have h₁ : count lat (box n) (extend (boxEdge _) σ fun _ => b) =
      ((univ.filter fun x => ¬ Wired σ b x).image l).card + if ∃ x, Wired σ b x then 1 else 0 := by
    have h₂ : (box n).image (label lat (extend (boxEdge _) σ fun _ => b)) =
        (univ.filter fun x => ¬ Wired σ b x).image l ∪ if ∃ x, Wired σ b x then {none} else ∅ := by
      ext z
      simp only [mem_image, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases h : Wired σ b ⟨x, hx⟩
        · exact .inr (by rw [ite_eq_left ⟨_, h⟩]; exact mem_singleton.2 (label_eq_none_iff.2 h))
        · exact .inl ⟨⟨x, hx⟩, h, rfl⟩
      · rintro (⟨x, -, rfl⟩ | h)
        · exact ⟨x, x.2, rfl⟩
        · split_ifs at h with h'
          · obtain ⟨x, hx⟩ := h'
            exact ⟨x, x.2, (label_eq_none_iff.2 hx).trans (mem_singleton.1 h).symm⟩
          · simp at h
    rw [count, h₂, card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs with h
      · simp only [disjoint_singleton_right, mem_image, mem_filter, mem_univ, true_and, not_exists, not_and]
        exact fun x hx h => hx (label_eq_none_iff.1 h)
      · exact disjoint_empty_right _
  have h₂ : ((univ.filter fun x => ¬ Wired σ b x).image l).card =
      Nat.card {c : (rcOpenGraph _ σ).ConnectedComponent // ∀ x, (rcOpenGraph _ σ).connectedComponentMk x = c → ¬ Wired σ b x} := by
    rw [card_image_congr (g := (rcOpenGraph _ σ).connectedComponentMk), Nat.card_eq_fintype_card, Fintype.card_subtype]
    · congr 1
      ext c
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ y hy h
        exact hx (hW _ _ (SimpleGraph.ConnectedComponent.exact hy).symm h)
      · exact c.ind fun x h => ⟨x, h x rfl, rfl⟩
    · intro x hx y _
      exact (label_eq_iff_reachable (mem_filter.1 hx).2).trans SimpleGraph.ConnectedComponent.eq.symm
  refine (h₁.trans (congrArg (· + _) h₂)).trans ?_
  fin_cases i
  · simp [Wired, b, rcFreeClusterCount]
  · refine congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight fun c => ⟨fun h x hx hb => h x hx ⟨rfl, x, .rfl, hb⟩,
      fun h x hx ⟨_, y, hxy, hy⟩ => h y ((SimpleGraph.ConnectedComponent.sound hxy).symm.trans hx) hy⟩)) (if_congr ⟨fun ⟨x, _, y, _, hy⟩ => ⟨_, y, rfl, hy⟩,
      fun ⟨_, x, _, hx⟩ => ⟨x, rfl, x, .rfl, hx⟩⟩ rfl rfl)

def Param.toP (P : Param) : Set.Icc (0 : ℝ) 1 := ⟨P.p, P.pos.le, P.lt.le⟩

def Param.toQ (P : Param) : Set.Ioi (0 : ℝ) := ⟨P.q, zero_lt_one.trans_le P.one_le⟩

variable {P : Param}

theorem weight_box (σ : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet → Bool) (i : Fin 2) :
    rcWeight (box n) P.toP P.toQ i σ = weight P lat (boxEdge (box n)) (box n) (extend (boxEdge _) σ fun _ => decide (i = 1)) := by
  have h : (univ.filter fun e => ¬ σ e = true).card = Nat.card {e // σ e = false} := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [weight, count_box, rcWeight, ← h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [(boxEdge _).injective.extend_apply, prod_ite, prod_const]
  rfl

theorem ends_boxEdge : ends lat (boxEdge (box n)) ⊆ box n := fun x hx => by
  obtain ⟨e, hx⟩ := mem_ends_iff.1 hx
  obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx
  exact y.2

theorem mem_box_cylinder {A : Finset Bond} {ξ η : Bond → Bool} (hA : ∀ e ∈ A, e ∈ Set.range (boxEdge (box n)))
    (σ : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet → Bool) :
    (∀ e ∈ A, ∃ f : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet, Sym2.map Subtype.val f.1 = e.1 ∧ σ f = ξ e) ↔
      extend (boxEdge (box n)) σ η ∈ {ω | ∀ e ∈ A, ω e = ξ e} := forall₂_congr fun e he => by
  obtain ⟨f, rfl⟩ := hA e he
  rw [(boxEdge _).injective.extend_apply]
  exact ⟨fun ⟨f', h, h'⟩ => (boxEdge _).injective (Subtype.ext h) ▸ h', fun h => ⟨f, rfl, h⟩⟩

theorem box_sum (i : Fin 2) {A : Finset Bond} {ξ : Bond → Bool} (hA : ∀ e ∈ A, e ∈ Set.range (boxEdge (box n))) :
    ∑ ω, (if ∀ e ∈ A, ∃ f : (squareLattice.induce (box n : Set (ℤ × ℤ))).edgeSet, Sym2.map Subtype.val f.1 = e.1 ∧ ω f = ξ e
      then rcProb (box n) P.toP P.toQ i ω else 0) = prob P lat (boxEdge (box n)) (fun _ => decide (i = 1)) {ω | ∀ e ∈ A, ω e = ξ e} := by
  have hZ : ∑ ω, rcWeight (box n) P.toP P.toQ i ω = mass P lat (boxEdge (box n)) (box n) (fun _ => decide (i = 1)) Set.univ := by
    simp only [mass, weight_box, Set.indicator_univ]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [prob_eq (boxEdge _).injective ends_boxEdge, ← hZ, mass, sum_div]
  refine sum_congr (by ext; simp) fun σ _ => ?_
  rw [Set.indicator_apply, ite_div, zero_div, ← weight_box]
  exact if_congr (mem_box_cylinder hA σ) rfl rfl

theorem eventually_mem_box (x : ℤ × ℤ) : ∀ᶠ n in atTop, x ∈ box n := by
  filter_upwards [eventually_ge_atTop (x.1.natAbs + x.2.natAbs)] with n hn
  simp only [box, mem_product, mem_Icc]
  omega

theorem tendsto_boxEdge : Tendsto (fun n => univ.map (boxEdge (box n))) atTop atTop := by
  refine tendsto_atTop.2 fun G => ((eventually_all_finset G).2 fun ⟨e, he⟩ _ => ?_).mono fun n (hn : ∀ e ∈ G, e ∈ Set.range (boxEdge (box n))) e he => by simpa using hn e he
  induction e with | _ x y =>
  filter_upwards [eventually_mem_box x, eventually_mem_box y] with n hx hy
  exact mem_range_boxEdge.2 ⟨hx, hy⟩

theorem vol_box {A : Set (Bond → Bool)} (hA : MeasurableSet A) :
    (vol P lat (fun _ => b) (univ.map (boxEdge (box n)))).toMeasure.real A = prob P lat (boxEdge (box n)) (fun _ => b) A :=
  (law_real hA).trans (prob_range (boxEdge _).injective Subtype.val_injective (by ext; simp [-Subtype.exists]) _).symm

/-- The infinite volume limits of the statement are the free and the wired state. -/
theorem isRCInfiniteVolumeLimit_iff {i : Fin 2} {μ : Measure (Bond → Bool)} :
    IsRCInfiniteVolumeLimit P.toP P.toQ i μ ↔ μ = (state P lat (decide (i = 1))).toMeasure := by
  have h : IsRCInfiniteVolumeLimit P.toP P.toQ i (state P lat (decide (i = 1))).toMeasure := by
    refine ⟨inferInstance, fun A ξ => ?_⟩
    have hA := isClopen_agree A ξ
    refine ((tendsto_clopen hA).comp tendsto_boxEdge).congr' ?_
    filter_upwards [tendsto_boxEdge.eventually (eventually_ge_atTop A)] with n hn
    rw [box_sum i fun e he => by simpa using hn he, comp_apply, vol_box hA.isOpen.measurableSet]
  exact ⟨fun h' => rc_limit_unique _ _ _ _ _ h' h, fun h' => h' ▸ h⟩

end PottsDiscontinuity.RC
