module

public import Chazelle.Auto
public import Chazelle.Core.ClusterBfs

/-!
# WP-I, part 4: component labelling, the invariants

The labelling driver runs one breadth-first search (`ClusterBfsRam.lean`) from every unblocked,
unlabelled vertex `v`, with label `v`.  With a *symmetric* rotation system (`Env.Sym`: `opp` is an
involution and the dart flags are symmetric) reachability is an equivalence on the unblocked
vertices (`Env.reach_symm`, `Env.reach_trans`), and the invariant `Env.LInv` (labelled vertices
are reached from their label, labels are constant on components, the vertices before `v` are
labelled) is kept by each step (`LInv.skip`, `LInv.bfs`).  At the end (`LInv.final`) two unblocked
vertices have the same label iff they are connected.
-/

namespace Chazelle.Core.Cluster

@[expose] public section

namespace Env

variable {u w v t : ℕ} {lab lab' lev par q : ℕ → ℕ}

variable (G : Env)

/-- A symmetric rotation system: `opp` is an involution and the dart flags are symmetric. -/
def Sym : Prop := ∀ d, d < G.N → G.opp (G.opp d) = d ∧ G.db (G.opp d) = G.db d

variable {G}

section
variable (hok : G.OK) (hs : G.Sym)
include hok hs

/-- Steps are symmetric. -/
theorem step_symm (h : G.Step u w) : G.Step w u := by
  obtain ⟨d, hd, hdb, hv, hh, hu, hw⟩ := h
  obtain ⟨h1⟩ := hs d hd
  refine ⟨G.opp d, hok.opp_lt d hd, by omega, hh, ?_, hw, hu⟩
  grind [head]

/-- Reachability is symmetric. -/
theorem reach_symm (h : G.Reach u w) : G.Reach w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (auto step_symm) ih

end

/-- Reachability is transitive. -/
theorem reach_trans (h1 : G.Reach u v) (h2 : G.Reach v w) : G.Reach u w :=
  Relation.ReflTransGen.trans h1 h2

/-- A vertex reachable from a vertex is a vertex. -/
theorem reach_lt (hok : G.OK) (h : G.Reach u w) (hu : u < G.nv) : w < G.nv := by
  induction h with
  | refl => omega
  | tail _ hst _ =>
    obtain ⟨d, hd, -, -, rfl, -⟩ := hst
    exact hok.vert_lt _ (hok.opp_lt d hd)

variable (G)

/-- **The labelling invariant** after the vertices `0, …, v - 1`: every labelled vertex (label
`≠ nv`) is unblocked and reached from its label `< nv`; labels are constant on components; the
unblocked vertices before `v` are labelled. -/
structure LInv (lab : ℕ → ℕ) (v : ℕ) : Prop where
  lbl : ∀ x, x < G.nv → lab x ≠ G.nv → lab x < G.nv ∧ G.vb x ≠ 1 ∧ G.Reach (lab x) x
  comp : ∀ x y, x < G.nv → lab x ≠ G.nv → G.Reach x y → lab y = lab x
  cover : ∀ x, x < v → x < G.nv → G.vb x ≠ 1 → lab x ≠ G.nv

variable {G}

/-- The start: all vertices carry the sentinel. -/
theorem LInv.init (h : ∀ x, x < G.nv → lab x = G.nv) : G.LInv lab 0 :=
  ⟨by grind, by grind,
    by omega⟩

/-- Skip a blocked or already labelled vertex. -/
theorem LInv.skip {lab : ℕ → ℕ} {v : ℕ} (hI : G.LInv lab v)
    (hcase : G.vb v = 1 ∨ lab v ≠ G.nv) : G.LInv lab (v + 1) := by
  refine ⟨hI.lbl, hI.comp, fun x hx hxn hvb => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
  all_goals grind [cover]

section
variable (hok : G.OK) (hs : G.Sym) (hI : G.LInv lab v)
include hok hs hI

/-- The precondition of the search from an unblocked, unlabelled vertex: every vertex reachable
from it is unlabelled. -/
theorem LInv.fresh
    (_hv : v < G.nv) (hlv : lab v = G.nv) :
    ∀ w, w < G.nv → G.Reach v w → lab w = G.nv := by
  grind [reach_symm, comp]

/-- **The search step**: after a search from the unblocked, unlabelled vertex `v` with label `v`
(queue `q` of length `t`, final invariant `Inv … t t`), the invariant holds at `v + 1`. -/
theorem LInv.bfs
    (hv : v < G.nv)
    (hB : G.Inv v v lab lab' lev par q t t) : G.LInv lab' (v + 1) := by
  have hQ := hB.reach_iff
  have hin : ∀ w, G.Reach v w → lab' w = v := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := (hQ w).mp hw
    exact hB.lab_in i hi
  have hout : ∀ w, w < G.nv → ¬ G.Reach v w → lab' w = lab w := by
    intro w hw hnot
    exact auto hB.lab_out w
  have hvn : v ≠ G.nv := by omega
  refine ⟨fun x hx hne => ?_, fun x y hx hne hxy => ?_, fun x hx hxn hvb => ?_⟩
  · by_cases hr : G.Reach v x
    · obtain ⟨i, hi, rfl⟩ := (hQ x).mp hr
      rw [hin _ hr]
      exact ⟨hv, (hB.reach i hi).2, hr⟩
    grind [lbl]
  · grind [reach_lt, reach_trans, reach_symm, comp]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx' | rfl
    all_goals grind [Reach, cover]

/-- **Accounting of a search step**: the unlabelled vertices after the search are those before
it minus the queue (of length `t`); hence their number and degree sum drop by `t` and by the
degree sum of the queue. -/
theorem LInv.unlab_split
    (hv : v < G.nv) (hlv : lab v = G.nv)
    (hB : G.Inv v v lab lab' lev par q t t) :
    ((Finset.range G.nv).filter fun x => lab' x = G.nv).card + t =
      ((Finset.range G.nv).filter fun x => lab x = G.nv).card ∧
    ∑ x ∈ (Finset.range G.nv).filter fun x => lab' x = G.nv, G.deg x +
      ∑ i ∈ Finset.range t, G.deg (q i) =
      ∑ x ∈ (Finset.range G.nv).filter fun x => lab x = G.nv, G.deg x := by
  classical
  have hQ := hB.reach_iff
  have hfresh := hI.fresh hok hs hv hlv
  set U := (Finset.range G.nv).filter fun x => lab x = G.nv
  set U' := (Finset.range G.nv).filter fun x => lab' x = G.nv
  set Q := (Finset.range t).image q
  have hU : U = U' ∪ Q := by
    ext x
    simp only [U, U', Q, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨hx, hl⟩
      by_cases hq : ∃ i, i < t ∧ q i = x
      · grind
      · push Not at hq
        exact Or.inl ⟨hx, by rw [hB.lab_out x hx hq]; omega⟩
    · rintro (⟨hx, hl⟩ | ⟨i, hi, rfl⟩)
      · refine ⟨hx, ?_⟩
        by_cases hq : ∃ i, i < t ∧ q i = x
        · grind
        · push Not at hq
          rw [← hB.lab_out x hx hq]; omega
      · exact ⟨hB.qlt i hi, auto hfresh _ (hB.qlt i hi)⟩
  have hdisj : Disjoint U' Q := by
    rw [Finset.disjoint_left]
    intro x hx hxq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxq
    rw [Finset.mem_range] at hi
    have := (Finset.mem_filter.mp hx).2
    rw [hB.lab_in i hi] at this
    omega
  have hinj : Set.InjOn q (Finset.range t) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hB.qinj i hi j hj hij
  refine ⟨?_, ?_⟩
  · rw [hU, Finset.card_union_of_disjoint hdisj, show Q.card = t by grind]
  · rw [hU, Finset.sum_union hdisj, Finset.sum_image hinj]

end

/-- **The end of the labelling**: every unblocked vertex is labelled, and two unblocked vertices
have the same label iff they are connected. -/
theorem LInv.final (hok : G.OK) (hs : G.Sym) (hI : G.LInv lab G.nv) :
    (∀ x, x < G.nv → G.vb x ≠ 1 → lab x < G.nv) ∧
    ∀ x y, x < G.nv → y < G.nv → G.vb x ≠ 1 → G.vb y ≠ 1 → (lab x = lab y ↔ G.Reach x y) := by
  grind [reach_trans, reach_symm, lbl, comp, cover]
