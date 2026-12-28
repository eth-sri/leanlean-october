module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsArcs
public import Chazelle.Chain.Granular
public import Chazelle.Merge.Conformal
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# WP-B: Lemma 2.3 (region count) for the good models

`lemma23 : Lemma23Spec`: for every good model, finite admissible family `F` with regions of
degree `≤ D` and γ-granular, `|F| (γ + 1) ≤ 140 (D + 2) (size + 1)`.

## Proof

* **Weights by walk vertices.**  For a region `U` let `A U` be the set of walk vertices (integer
  keys) strictly inside the arcs of `U`; distinct regions have disjoint sets (a key inside an arc
  determines the region faced just after it), so `∑ |A U| ≤ n` (`n` = number of walk edges).  An
  arc meets at most one more walk edge than the walk vertices inside it (`arcWt_le`).
* **Contraction.**  Removing an exit chord `c` between `U` and `V` merges them into the region
  `W` of `F \ {c}`; a walk vertex inside an arc of `W` is an attachment of `c` or lies inside an
  arc of `U` or of `V` (`merged_vertices`), so the weight of `W` is at most
  `|A U| + |A V| + |E c| + 1`, where `E c` are the walk vertices at which `c` is attached.
* **Counting.**  With the node weight `ω U = |A U| + |Z U|` (`Z U`: walk vertices at which an exit
  chord of `U` is attached; `∑ |Z U| ≤ 4 n`, since at most two chords of `F` are attached at a
  walk vertex and each touches two regions), granularity condition (ii) gives `γ ≤ ω U + ω V` for
  every dual edge at a node of degree `< 3`, and the counting core of Lemma 2.3 for trees of
  degree `≤ D` (`card_mul_le_of_granular_deg`) gives `|F| γ ≤ 2 (D + 2) ∑ ω ≤ 10 (D + 2) n`.
* **γ = 0**: a nonempty family has a region whose arc meets a counted walk edge, so it is not
  `0`-semigranular (`eq_empty_of_granular_zero`).
* `n ≤ 7 (size + 1)` for both models (`walk_n_le`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric Finset
open Chazelle.Chain (sideInArc ChordSystem freeIn regionsIn TouchesIn sideKey_inj)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext)

/-! ## The counting core for trees of bounded degree -/

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Counting core of Lemma 2.3, degree `≤ Δ`.**  In a finite tree of maximum degree `≤ Δ`
with node weights `w` such that every edge at a node of degree `< 3` has total weight `≥ γ`,
`(N - 1) γ ≤ 2 (Δ + 2) ∑ w`. -/
theorem card_mul_le_of_granular_deg (hG : G.IsTree) (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (w : V → ℕ) (γ : ℕ)
    (hgran : ∀ u v, G.Adj u v → (G.degree u < 3 ∨ G.degree v < 3) → γ ≤ w u + w v) :
    (Fintype.card V - 1) * γ ≤ 2 * (Δ + 2) * ∑ v, w v := by
  classical
  set L := univ.filter (fun v => G.degree v ≤ 2) with hL
  set DL := (univ : Finset G.Dart).filter (fun d => d.fst ∈ L) with hDL
  have h2 : #DL * γ ≤ ∑ d ∈ DL, (w d.fst + w d.snd) := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    apply sum_le_sum
    intro d hd
    have hdL : G.degree d.fst ≤ 2 := by grind
    exact auto hgran d.fst d.snd d.adj
  have h3 : ∑ d ∈ DL, w d.fst ≤ 2 * ∑ v, w v := by
    rw [hDL, Chazelle.Chain.sum_dart_fst_filter G L w, mul_sum]
    calc ∑ v ∈ L, G.degree v * w v ≤ ∑ v ∈ L, 2 * w v :=
          sum_le_sum fun v hv => auto Nat.mul_le_mul_right
      _ ≤ ∑ v, 2 * w v := sum_le_sum_of_subset (subset_univ _)
  have h4 : ∑ d ∈ DL, w d.snd ≤ Δ * ∑ v, w v := by
    calc ∑ d ∈ DL, w d.snd ≤ ∑ d : G.Dart, w d.snd := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ v, G.degree v * w v := by
          rw [Chazelle.Chain.sum_dart_snd G, Chazelle.Chain.sum_dart_fst G]
      _ ≤ ∑ v, Δ * w v := sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hdeg v)
      _ = Δ * ∑ v, w v := by rw [mul_sum]
  have h5 : ∑ d ∈ DL, (w d.fst + w d.snd) = ∑ d ∈ DL, w d.fst + ∑ d ∈ DL, w d.snd :=
    sum_add_distrib
  calc (Fintype.card V - 1) * γ ≤ 2 * #DL * γ := Nat.mul_le_mul_right _ (by
      rw [hDL, Chazelle.Chain.card_dart_fst_filter G L]
      exact Chazelle.Chain.card_sub_one_le_two_mul_sum_low G hG)
    _ = 2 * (#DL * γ) := by ring
    _ ≤ 2 * (2 * ∑ v, w v + Δ * ∑ v, w v) := by omega
    _ = 2 * (Δ + 2) * ∑ v, w v := by ring

end Counting

/-! ## Cyclic order facts -/

/-- Two keys in an interval `(l, r)` free of `A` and `B` are on the same side of `A, B`. -/
theorem cyc_same {l r y z A B : ℝ} (hy : sideInArc l r y) (hz : sideInArc l r z)
    (hA : ¬ sideInArc l r A) (hB : ¬ sideInArc l r B) (hAB : A ≠ B) :
    sideInArc A B y ↔ sideInArc A B z := by
  grind [sideInArc]

/-- If a position `p + t` is inside an interval and `p` is not, the interval starts in
`[p, p + t)`. -/
theorem cyc_floor {a b p t : ℝ} (h : sideInArc a b (p + t)) (hp : ¬ sideInArc a b p)
    (ht : 0 < t) : p ≤ a ∧ a < p + t := by
  unfold sideInArc at *
  grind

/-- An open interval contains the keys just after each of its keys. -/
theorem cyc_open {a b x : ℝ} (h : sideInArc a b x) :
    ∀ᶠ ε in 𝓝[>] 0, sideInArc a b (x + ε) := by
  unfold sideInArc at *
  split_ifs at * with hab
  · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < b - x by linarith [h.2])]
      with ε hε hε'
    grind
  · rcases h with h | h
    · filter_upwards_self_mem_nhdsWithin_2
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < b - x by linarith)] with ε hε
      grind

/-- **A gap around a point.**  For a finite set `K` of at least two reals and `x ∉ K`, there are
`l ≠ r` in `K` with `x` strictly between them and no point of `K` strictly between them. -/
theorem exists_gap {K : Set ℝ} (hK : K.Finite) {k₁ k₂ : ℝ} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K)
    (hk : k₁ ≠ k₂) {x : ℝ} (hx : x ∉ K) :
    ∃ l ∈ K, ∃ r ∈ K, l ≠ r ∧ sideInArc l r x ∧ ∀ k ∈ K, ¬ sideInArc l r k := by
  obtain ⟨m₀, hm₀⟩ := Set.exists_min_image K id hK ⟨k₁, hk₁⟩
  obtain ⟨M₀, hM₀⟩ := Set.exists_max_image K id hK ⟨k₁, hk₁⟩
  obtain ⟨r, hr, hrx⟩ : ∃ r ∈ K, (x < r ∨ (∀ k ∈ K, k < x) ∧ r = m₀) ∧
      ∀ k ∈ K, x < k → (x < r ∧ r ≤ k) := by
    by_cases hA : ∃ k ∈ K, x < k
    · obtain ⟨r, ⟨hr, hxr⟩, hrm⟩ := Set.exists_min_image {k | k ∈ K ∧ x < k} id
        (auto hK.subset) (by obtain ⟨k, hk, hxk⟩ := hA; exact ⟨k, hk, hxk⟩)
      exact ⟨r, hr, Or.inl hxr, fun k hk hxk => ⟨hxr, auto hrm k⟩⟩
    grind
  -- the predecessor of `x`
  obtain ⟨l, hl, hlx⟩ : ∃ l ∈ K, (l < x ∨ (∀ k ∈ K, x < k) ∧ l = M₀) ∧
      ∀ k ∈ K, k < x → (l < x ∧ k ≤ l) := by
    by_cases hB : ∃ k ∈ K, k < x
    · obtain ⟨l, ⟨hl, hlx⟩, hlm⟩ := Set.exists_max_image {k | k ∈ K ∧ k < x} id
        (auto hK.subset) (by obtain ⟨k, hk, hkx⟩ := hB; exact ⟨k, hk, hkx⟩)
      exact ⟨l, hl, Or.inl hlx, fun k hk hkx => ⟨hlx, auto hlm k⟩⟩
    grind
  refine ⟨l, hl, r, hr, ?_, ?_, fun k hk => ?_⟩
  all_goals grind [sideInArc]

namespace WalkAx

variable {M : Model}

/-! ## Cut keys -/

/-- A cut key lies in `[0, n)`. -/
theorem cut_bounds {F : Set (Set Point)} {k : ℝ} (h : M.IsCut F k) : 0 ≤ k ∧ k < M.W.n := by
  obtain ⟨c, -, p, t, hA, rfl⟩ := h
  have hp : (p : ℝ) + 1 ≤ M.W.n := by exact_mod_cast hA.1
  exact_1_3

/-- A nonempty admissible family has two distinct cut keys. -/
theorem two_cuts (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hne : F.Nonempty) :
    ∃ k₁ k₂, M.IsCut F k₁ ∧ M.IsCut F k₂ ∧ k₁ ≠ k₂ := by
  obtain ⟨c, hc⟩ := hne
  obtain_a
  exact ⟨pa + ta, pb + tb, ⟨c, hc, pa, ta, hA, rfl⟩, ⟨c, hc, pb, tb, hB, rfl⟩,
    key_ne_of_pt_ne hA hB (by grind)⟩

/-- Positions just after a key `p + t` of `[0, n)` are inside the walk edge `p`. -/
theorem exists_pos_after {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ∀ᶠ ε in 𝓝[>] 0, t + ε ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < 1 - t by linarith)]
    with ε hε hε'
  grind

/-- The keys just after the start of an interval are inside it. -/
theorem eventually_after_start {l r : ℝ} (_hlr : l ≠ r) :
    ∀ᶠ ε in 𝓝[>] 0, sideInArc l r (l + ε) := by
  unfold sideInArc
  split_ifs with h
  · filter_upwards_self_mem_nhdsWithin_3
  · filter_upwards_self_mem_nhdsWithin_2

/-- **The arc of a gap**: an interval `(l, r)` between two distinct cuts containing no cut is an
arc of the region faced by all its positions. -/
theorem arc_of_gap (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {l r : ℝ} (hl : M.IsCut F l) (hr : M.IsCut F r) (hlr : l ≠ r)
    (hfree : ∀ k, sideInArc l r k → ¬ M.IsCut F k) :
    ∃ X ∈ M.regions F, M.IsArc F X l r := by
  obtain ⟨c₁, hc₁, p₁, t₁, hA₁, hl₁⟩ := hl
  -- a position just after `l`
  obtain ⟨ε, hε1, hε2⟩ := ((exists_pos_after hA₁.2.1 hA₁.2.2.1).and
    (eventually_after_start hlr)).exists
  have hy : sideInArc l r (p₁ + (t₁ + ε)) := by grind
  obtain ⟨X, hX, hfX⟩ := hM.exists_faces_of_not_cut hF hfin hA₁.1 hε1 (hfree _ hy)
  refine ⟨X, hX, (cut_bounds ⟨c₁, hc₁, p₁, t₁, hA₁, hl₁⟩).1,
    (cut_bounds ⟨c₁, hc₁, p₁, t₁, hA₁, hl₁⟩).2, (cut_bounds hr).1, (cut_bounds hr).2,
    Or.inl ⟨⟨c₁, hc₁, p₁, t₁, hA₁, hl₁⟩, hr, hlr⟩, hfree, ?_⟩
  intro p t hp ht0 ht1 hin
  obtain ⟨U, hU, hfU⟩ := auto hM.exists_faces_of_not_cut hF hfin hp _ (hfree _ hin)
  have heq : X = U := by
    refine (auto hM.eq_iff_not_separates hF hfin hX hU hA₁.1 hp hε1 _ (hfree _ hy)
      (hfree _ hin)).2 ?_
    rintro c hc ⟨pa, pb, ta, tb, hA, hB, hAB, hiff⟩
    have hsame := cyc_same hy hin (hfree _ · ⟨c, hc, pa, ta, hA, rfl⟩)
      (hfree _ · ⟨c, hc, pb, tb, hB, rfl⟩) (key_ne_of_pt_ne hA hB hAB)
    grind
  grind

/-- **The arc around a non-cut key**: a non-cut key of `[0, n)` of a nonempty family lies inside
an arc of some region. -/
theorem arc_around (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    (hne : F.Nonempty) {x : ℝ} (hx : ¬ M.IsCut F x) :
    ∃ X ∈ M.regions F, ∃ l r, M.IsArc F X l r ∧ sideInArc l r x := by
  obtain ⟨k₁, k₂, h₁, h₂, hk⟩ := hM.two_cuts hF hne
  obtain ⟨l, hl, r, hr, hlr, hxin⟩ := exists_gap (hM.finite_cuts hF hfin) h₁ h₂ hk hx
  obtain ⟨X⟩ := auto hM.arc_of_gap hF hfin hl hr hlr
  grind

/-! ## Weights by walk vertices -/

/-- The walk vertices (integer keys) strictly inside the arcs of `U`. -/
def arcVerts (M : Model) (F : Set (Set Point)) (U : Set Point) : Set ℕ :=
  {p | p < M.W.n ∧ ∃ a b, M.IsArc F U a b ∧ sideInArc a b p}

/-- The walk vertices strictly inside the interval `(a, b)`. -/
def vertsIn (M : Model) (a b : ℝ) : Set ℕ := {p | p < M.W.n ∧ sideInArc a b p}

/-- **An interval meets at most one more walk edge than walk vertices inside it.** -/
theorem arcWt_le (a b : ℝ) : M.arcWt a b ≤ (vertsIn M a b).ncard + 1 := by
  calc M.arcWt a b ≤ (vertsIn M a b ∪ {⌊a⌋₊}).ncard :=
        ncard_le_ncard (by
      rintro p ⟨hp, -, t, ht0, ht1, hin⟩
      by_cases hpin : sideInArc a b p
      · grind [vertsIn]
      · right
        obtain ⟨h1⟩ := auto cyc_floor
        rw [mem_singleton_iff, eq_comm, auto Nat.floor_eq_iff]
        grind) (((finite_Iio M.W.n).subset fun p hp => hp.1).union (finite_singleton _))
    _ ≤ (vertsIn M a b).ncard + ({⌊a⌋₊} : Set ℕ).ncard := ncard_union_le _ _
    _ = (vertsIn M a b).ncard + 1 := by rw [ncard_singleton]

/-- **Distinct regions have disjoint arc vertices.** -/
theorem arcVerts_disjoint {F : Set (Set Point)} {U U' : Set Point}
    (hU : U ∈ M.regions F) (hU' : U' ∈ M.regions F) {p : ℕ} (hp : p ∈ arcVerts M F U)
    (hp' : p ∈ arcVerts M F U') : U = U' := by
  obtain ⟨hpn, a, b, harc, hin⟩ := hp
  obtain ⟨-, a', b', harc', hin'⟩ := hp'
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((cyc_open hin).and (cyc_open hin')).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact faces_unique hU hU' (harc.2.2.2.2.2.2 p ε hpn h3.1 h3.2 h1)
    (harc'.2.2.2.2.2.2 p ε hpn h3.1 h3.2 h2)

/-! ## Contraction -/

/-- **The regions inside a merged region.**  If `c ∈ F` separates the regions `U ≠ V` of `F`
and `W` is the region of `F \ {c}` containing `U`, the regions of `F` inside `W` are `U` and
`V`. -/
theorem merged_regions {F : Set (Set Point)} (hsys : ChordSystem M.D F) {c : Set Point}
    (hc : c ∈ F) {U V : Set Point} (hU : U ∈ M.regions F) (hV : V ∈ M.regions F) (hUV : U ≠ V)
    (hcU : TouchesIn M.D c U) (hcV : TouchesIn M.D c V) {W : Set Point}
    (hW : W ∈ M.regions (F \ {c})) (hUW : U ⊆ W) {X : Set Point} (hX : X ∈ M.regions F)
    (hXW : X ⊆ W) : X = U ∨ X = V := by
  have hS : F \ {c} ⊆ F := by grind
  obtain ⟨R, hR, hcR, R₁, R₂, hne, hunion, hR₁, hR₂, heq⟩ := auto hsys.regionsIn_insert
  have htouch := hsys.touches_iff_of_split hS hc (by grind) hR hcR hunion hR₁ hR₂ heq
  rw [show insert c (F \ {c}) = F by grind] at htouch heq
  have hU12 := (htouch U hU).1 hcU
  have hV12 := (htouch V hV).1 hcV
  have_hR₁R
  have hX' : X ∈ regionsIn M.D F := hX
  rw [heq] at hX'
  rcases hX' with ⟨hXS, hXR⟩ | hX12
  · exfalso
    obtain ⟨x⟩ := Chazelle.Chain.regionsIn_nonempty hXS
    have hXeqW : X = W := by
      rcases Chazelle.Chain.regionsIn_eq_or_disjoint hXS hW with h | h
      all_goals grind
    obtain ⟨u⟩ := Chazelle.Chain.regionsIn_nonempty hU
    rcases Chazelle.Chain.regionsIn_eq_or_disjoint hXS hR with h | h
    all_goals grind
  grind

/-- The walk vertices at which a chord is attached. -/
def chordVerts (M : Model) (c : Set Point) : Set ℕ := {p | p < M.W.n ∧ M.W.SideAttach c p 0}

/-- **The walk vertices inside an arc of a merged region** are attachments of the removed chord or
arc vertices of one of the two merged regions. -/
theorem merged_vertices (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {c : Set Point} (hc : c ∈ F) {U V : Set Point} (hU : U ∈ M.regions F)
    (hV : V ∈ M.regions F) (hUV : U ≠ V) (hcU : TouchesIn M.D c U) (hcV : TouchesIn M.D c V)
    {W : Set Point} (hW : W ∈ M.regions (F \ {c})) (hUW : U ⊆ W) {a b : ℝ}
    (harc : M.IsArc (F \ {c}) W a b) :
    vertsIn M a b ⊆ chordVerts M c ∪ arcVerts M F U ∪ arcVerts M F V := by
  have hsys := hM.sys F hF hfin
  rintro p ⟨hpn, hpin⟩
  by_cases hcut : M.IsCut F p
  · -- an attachment of `c`
    obtain ⟨d, hd, q, t, hA, hpq⟩ := hcut
    have hq : q = p ∧ t = 0 := by
      have := sideKey_inj hA.2.1 hA.2.2.1 le_rfl one_pos (show q + t = p + 0 by
        rw [add_zero]; exact hpq.symm)
      omega
    grind [Model.IsArc, chordVerts, Model.IsCut]
  · obtain ⟨X, hX, l, r, harcX, hinX⟩ := hM.arc_around hF hfin ⟨c, hc⟩ hcut
    have hpX : p ∈ arcVerts M F X := ⟨hpn, l, r, harcX, hinX⟩
    -- `X` lies in `W`
    obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := (((cyc_open hinX).and (cyc_open hpin)).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    obtain ⟨δ, hδX, hδW⟩ := ((harcX.2.2.2.2.2.2 p ε hpn h3.1 h3.2 h1).and (harc.2.2.2.2.2.2 p ε hpn h3.1 h3.2 h2)).exists
    have hXW : X ⊆ W := by
      rw [Chazelle.Chain.regionsIn_eq_component hW hδW]
      exact (Chazelle.Chain.regionsIn_isPreconnected hX).subset_connectedComponentIn hδX ((Chazelle.Chain.regionsIn_subset hX).trans
            (auto Chazelle.Chain.freeIn_anti M.D))
    grind [merged_regions]

/-- **The weight of a merged region** is at most the arc vertices of the two merged regions plus
the attachments of the removed chord, plus one. -/
theorem weight_merged_le (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) {c : Set Point} (hc : c ∈ F) {U V : Set Point} (hU : U ∈ M.regions F)
    (hV : V ∈ M.regions F) (hUV : U ≠ V) (hcU : TouchesIn M.D c U) (hcV : TouchesIn M.D c V)
    {W : Set Point} (hW : W ∈ M.regions (F \ {c})) (hUW : U ⊆ W) :
    M.weight (F \ {c}) W ≤ (chordVerts M c).ncard + (arcVerts M F U).ncard +
      (arcVerts M F V).ncard + 1 := by
  have hfn : ∀ S : Set ℕ, S ⊆ Set.Iio M.W.n → S.Finite := fun S h => (Set.finite_Iio _).subset h
  apply csSup_le'
  rintro _ ⟨⟨a, b⟩, harc, rfl⟩
  refine (arcWt_le a b).trans (Nat.add_le_add_right ?_ 1)
  calc (vertsIn M a b).ncard ≤ (chordVerts M c ∪ arcVerts M F U ∪ arcVerts M F V).ncard :=
        ncard_le_ncard (auto hM.merged_vertices)
          (by grind [arcVerts, chordVerts])
    _ ≤ (chordVerts M c ∪ arcVerts M F U).ncard + (arcVerts M F V).ncard := ncard_union_le _ _
    _ ≤ (chordVerts M c).ncard + (arcVerts M F U).ncard + (arcVerts M F V).ncard := by
        have := ncard_union_le (chordVerts M c) (arcVerts M F U); omega

/-! ## Chords at a walk vertex -/

/-- An attached admissible chord is the segment from its attachment point to its other endpoint,
which is off the domain, at the same height. -/
theorem chord_from (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm) {p : ℕ} {t : ℝ}
    (hA : M.W.SideAttach c p t) :
    ∃ e', c = Chazelle.segment (M.W.sidePt p t) e' ∧ e' ≠ M.W.sidePt p t ∧
      e'.2 = (M.W.sidePt p t).2 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, lerp (M.W.sidePt p t) e' s ∈ M.D) ∧ e' ∉ M.D := by
  obtain ⟨a, b, hab, hcab, hy, hopen, ⟨⟨pa, ta, hAa, hAa'⟩, -⟩, ⟨⟨pb, tb, hBb, hBb'⟩, -⟩⟩ :=
    hM.ends c hc
  have hbD := hBb' ▸ hM.trace pb hBb.1 tb hBb.2.1 hBb.2.2.1.le
  have hA' := hA
  rw [hcab] at hA'
  rcases hM.attach_endpoint hopen hA' with h | h
  · grind
  · rw [h]
    exact ⟨a, hcab.trans (Geometry.segment_comm _ _), hab, hy, open_rev hopen, hAa' ▸ hM.trace pa hAa.1 ta hAa.2.1 hAa.2.2.1.le⟩

/-- **At most two chords of `F` are attached at a walk vertex** (one to the east, one to the
west). -/
theorem ncard_chords_at_le (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (p : ℕ) : {c | c ∈ F ∧ M.W.SideAttach c p 0}.ncard ≤ 2 := by
  classical
  let dir : Set Point → Bool := fun c => decide (∃ x ∈ c, (M.W.sidePt p 0).1 < x.1)
  have hdir : ∀ c : Set Point, ∀ e', c = Chazelle.segment (M.W.sidePt p 0) e' →
      (dir c = true ↔ (M.W.sidePt p 0).1 < e'.1) := by
    intro c e' hce
    simp only [dir, decide_eq_true_eq]
    constructor
    · rintro ⟨x, hx, hlt⟩
      rw [hce] at hx
      obtain_s_3
      simp only [lerp_fst] at hlt
      by_contra hle; nlinarith
    · intro hlt
      exact ⟨e', by rw [hce]; exact Geometry.right_mem_segment _ _, hlt⟩
  -- the far endpoint of one chord is not strictly inside another
  have key : ∀ {f f' : Point},
      (∀ s ∈ Ioo (0 : ℝ) 1, lerp (M.W.sidePt p 0) f s ∈ M.D) → f' ∉ M.D →
      f.2 = (M.W.sidePt p 0).2 → f'.2 = (M.W.sidePt p 0).2 →
      ((M.W.sidePt p 0).1 < f'.1 ∧ f'.1 < f.1 ∨ f.1 < f'.1 ∧ f'.1 < (M.W.sidePt p 0).1) →
      False := by
    intro f f' hop hD hf hf' hbtw
    apply hD
    rw [show f' = lerp (M.W.sidePt p 0) f ((f'.1 - (M.W.sidePt p 0).1) /
        (f.1 - (M.W.sidePt p 0).1)) by
        grind]
    apply hop
    rcases_hbtw
    · exact_div_pos
    · exact_div_pos_of_neg_of_neg
  calc {c | c ∈ F ∧ M.W.SideAttach c p 0}.ncard ≤ Set.univ.ncard :=
        auto ncard_le_ncard_of_injOn dir _ (by
      intro c hc c' hc' hdd
      obtain ⟨e₁⟩ := hM.chord_from (hF hc.1) hc.2
      obtain ⟨e₂⟩ := hM.chord_from (hF hc'.1) hc'.2
      grind)
    _ = 2 := by rw [ncard_univ, Nat.card_eq_fintype_card]; rfl

/-! ## The node weights and their sums -/

/-- The walk vertices at which an exit chord of `U` is attached. -/
def exitVerts (M : Model) (F : Set (Set Point)) (U : Set Point) : Set ℕ :=
  {p | p < M.W.n ∧ ∃ c ∈ F, TouchesIn M.D c U ∧ M.W.SideAttach c p 0}

theorem chordVerts_subset_exitVerts {F : Set (Set Point)} {c : Set Point} (hc : c ∈ F)
    {U : Set Point} (hcU : TouchesIn M.D c U) : chordVerts M c ⊆ exitVerts M F U :=
  fun _p hp => ⟨hp.1, c, hc, hcU, hp.2⟩

/-- **The arc vertices of distinct regions add up to at most `n`.** -/
theorem sum_arcVerts_le {F : Set (Set Point)} (R : Finset (Set Point))
    (hR : ∀ U ∈ R, U ∈ M.regions F) : ∑ U ∈ R, (arcVerts M F U).ncard ≤ M.W.n := by
  classical
  let A : Set Point → Finset ℕ := fun U => (Finset.range M.W.n).filter (· ∈ arcVerts M F U)
  have hA : ∀ U, (arcVerts M F U).ncard = (A U).card := by
    intro U
    rw [← Set.ncard_coe_finset]
    congr 1
    grind [arcVerts]
  calc ∑ U ∈ R, (arcVerts M F U).ncard = ∑ U ∈ R, (A U).card := by grind
    _ = (R.biUnion A).card := (card_biUnion (by
      intro U hU U' hU' hne
      rw [Function.onFun, Finset.disjoint_left]
      grind [arcVerts_disjoint])).symm
    _ ≤ (Finset.range M.W.n).card := auto card_le_card
    _ = M.W.n := card_range _

/-- **The exit vertices of the regions add up to at most `4 n`.** -/
theorem sum_exitVerts_le (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (R : Finset (Set Point)) (hR : ∀ U ∈ R, U ∈ M.regions F) :
    ∑ U ∈ R, (exitVerts M F U).ncard ≤ 4 * M.W.n := by
  classical
  have hZ : ∀ U, (exitVerts M F U).ncard =
      ∑ p ∈ Finset.range M.W.n, if p ∈ exitVerts M F U then 1 else 0 := by
    intro U
    rw [Finset.sum_boole, Nat.cast_id, ← Set.ncard_coe_finset]
    congr 1
    grind [exitVerts]
  -- the regions with an exit chord attached at `p`
  calc ∑ U ∈ R, (exitVerts M F U).ncard
      = ∑ U ∈ R, ∑ p ∈ Finset.range M.W.n, if p ∈ exitVerts M F U then 1 else 0 := by
        grind
    _ = ∑ p ∈ Finset.range M.W.n, ∑ U ∈ R, if p ∈ exitVerts M F U then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ p ∈ Finset.range M.W.n, (R.filter fun U => p ∈ exitVerts M F U).card := by
        simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ p ∈ Finset.range M.W.n, 4 := sum_le_sum fun p _ => (show ∀ p, (R.filter fun U => p ∈ exitVerts M F U).card ≤ 4 by
      intro p
      set Cp := {c | c ∈ F ∧ M.W.SideAttach c p 0} with hCp
      have hCpf : Cp.Finite := auto hfin.subset
      -- the two regions touched by each chord
      have htwo : ∀ c ∈ F, ∃ R₁ R₂ : Set Point,
          ∀ W ∈ regionsIn M.D F, TouchesIn M.D c W → W = R₁ ∨ W = R₂ := by
        intro c hc
        obtain ⟨R₁, R₂, -, h⟩ := (hM.sys F hF hfin).touches_iff subset_rfl hc
        exact ⟨R₁, R₂, by grind⟩
      choose! r₁ r₂ hr using htwo
      let g : Set Point × Bool → Set Point := fun cb => if cb.2 then r₁ cb.1 else r₂ cb.1
      calc (R.filter fun U => p ∈ exitVerts M F U).card
          = ((R.filter fun U => p ∈ exitVerts M F U : Finset (Set Point)) : Set (Set Point)).ncard :=
            (Set.ncard_coe_finset _).symm
        _ ≤ (g '' (Cp ×ˢ Set.univ)).ncard :=
            ncard_le_ncard (by
          intro U hU
          simp only [coe_filter, Set.mem_ofPred_eq] at hU
          obtain ⟨hUR, -, c, hc, hcU, hA⟩ := hU
          rcases hr c hc U (hR U hUR) hcU with h | h
          · exact ⟨(c, true), by grind⟩
          · exact ⟨(c, false), by grind⟩) ((hCpf.prod Set.finite_univ).image _)
        _ ≤ (Cp ×ˢ Set.univ).ncard := ncard_image_le (hCpf.prod Set.finite_univ)
        _ = Cp.ncard * Set.univ.ncard := ncard_prod
        _ ≤ 2 * 2 := Nat.mul_le_mul (hM.ncard_chords_at_le hF p) (by rw [ncard_univ, Nat.card_eq_fintype_card]; rfl)
        _ = 4 := rfl) p
    _ = 4 * M.W.n := by rw [sum_const, card_range, smul_eq_mul, mul_comm]

/-! ## γ = 0 -/

/-- **A nonempty family is not `0`-semigranular** when the walk has a counted edge: the arc
through a non-cut position of that edge meets it. -/
theorem not_semigranular_zero (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm)
    (hfin : F.Finite) (hne : F.Nonempty) {p₀ : ℕ} (hp₀ : p₀ < M.W.n) (hc₀ : M.counted p₀) :
    ¬ M.Semigranular F 0 := by
  intro hsg
  have hT : {t : ℝ | M.IsCut F (p₀ + t)}.Finite :=
    Set.Finite.preimage (f := fun t : ℝ => (p₀ : ℝ) + t)
      (fun t _ t' _ h => by grind) (hM.finite_cuts hF hfin)
  obtain ⟨t, ht, htc⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff hT).nonempty
  obtain ⟨X, hX, l, r, harc, hin⟩ := auto hM.arc_around
  have hwt : 1 ≤ M.arcWt l r := by
    apply Nat.one_le_iff_ne_zero.2
    intro h0
    rw [Model.arcWt, Set.ncard_eq_zero (auto (Set.finite_Iio M.W.n).subset)] at h0
    have : p₀ ∈ ({p : ℕ | p < M.W.n ∧ M.counted p ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ sideInArc l r (p + t)} : Set ℕ) :=
      by grind
    grind
  have hle : M.arcWt l r ≤ M.weight F X := le_csSup (((auto hM.arcs_bound).1.image _).bddAbove) ⟨(l, r), harc, rfl⟩
  have := hsg X hX
  omega

/-! ## Lemma 2.3 -/

/-- **Lemma 2.3 for a model with the walk axioms**: `|F| γ ≤ 10 (D + 2) n`. -/
theorem lemma23_walk (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {γ D : ℕ} (hdeg : M.DegLe F D) (hgran : M.Granular F γ) :
    F.ncard * γ ≤ 2 * (D + 2) * (5 * M.W.n) := by
  classical
  have hsys := hM.sys F hF hfin
  have hD := hM.preconn
  have hDne := hM.nonempty
  have hRfin := hsys.regionsIn_finite hD hDne subset_rfl
  let _ := hRfin.fintype
  set G := Chazelle.Chain.dualTreeIn M.D F with hG
  have hdegG : ∀ U : regionsIn M.D F, G.degree U = M.deg F U := by
    intro U
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq, Merge.ncard_neighborSet_eq_exits hsys hD hDne subset_rfl U]
    rfl
  let w : regionsIn M.D F → ℕ := fun U => (arcVerts M F U).ncard + (exitVerts M F U).ncard
  have hcore := card_mul_le_of_granular_deg G (hsys.dual_isTree hD hDne subset_rfl) D
    (fun U => (hdegG U).trans_le (hdeg U U.2)) w γ (by
      intro u v hadj hlow
      have hadj' : Chazelle.Chain.DualAdjIn M.D F u v := hadj
      obtain ⟨hu, hv, hne', c, hc, hcu, hcv⟩ := hadj'
      obtain ⟨x₀, hx₀⟩ := Chazelle.Chain.regionsIn_nonempty hu
      have hufree : (u : Set Point) ⊆ freeIn M.D (F \ {c}) :=
        (Chazelle.Chain.regionsIn_subset hu).trans
          (Chazelle.Chain.freeIn_anti M.D (by grind))
      set W' := connectedComponentIn (freeIn M.D (F \ {c})) x₀ with hW'
      have hW'r : W' ∈ M.regions (F \ {c}) := ⟨x₀, hufree hx₀, rfl⟩
      have hγ := hgran.2 c hc u hu v hv hne' hcu hcv (by grind) W' hW'r ((Chazelle.Chain.regionsIn_isPreconnected hu).subset_connectedComponentIn hx₀ hufree)
      have hwt := hM.weight_merged_le hF hfin hc hu hv hne' hcu hcv hW'r ((Chazelle.Chain.regionsIn_isPreconnected hu).subset_connectedComponentIn hx₀ hufree)
      have hE :=
        ncard_le_ncard (chordVerts_subset_exitVerts hc hcu) ((fun S h => (Set.finite_Iio _).subset h) _ fun p hp => hp.1)
      grind)
  have hsum : ∑ U, w U ≤ 5 * M.W.n := by
    rw [Finset.sum_set_coe (f := fun U => (arcVerts M F U).ncard + (exitVerts M F U).ncard)
          (regionsIn M.D F), Finset.sum_add_distrib]
    have hR : ∀ U ∈ (regionsIn M.D F).toFinset, U ∈ M.regions F := fun U hU =>
      (Set.mem_toFinset (s := regionsIn M.D F)).1 hU
    have h1 := sum_arcVerts_le _ hR
    have h2 := hM.sum_exitVerts_le hF hfin _ hR
    omega
  rw [show Fintype.card (regionsIn M.D F) = F.ncard + 1 by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsys.ncard_regionsIn hD hDne subset_rfl], Nat.add_sub_cancel] at hcore
  exact hcore.trans (Nat.mul_le_mul_left _ hsum)

end WalkAx

/-! ## The good models -/

/-- The walk of a good model has at most `7 (size + 1)` edges, and a counted edge. -/
theorem goodModel_walk (M : Model) (h : M.GoodModel) :
    M.W.n ≤ 7 * (M.size + 1) ∧ ∃ p < M.W.n, M.counted p := by
  rcases h with ⟨C, hC, rfl⟩ | ⟨Q, hQ, rfl⟩
  · have hm := C.one_le
    have_hn_2
    have hsize : C.model.size = 2 * C.m := by
      unfold Model.size
      rw [show {p : ℕ | p < C.model.W.n ∧ C.model.counted p} = Set.Ico 6 (2 * C.m + 6) by
          ext p
          simp only [Set.mem_ofPred_eq, Set.mem_Ico, hn]
          grind [Chain.model], Set.ncard_eq_toFinset_card', Set.toFinset_Ico, Nat.card_Ico]
      omega
    refine ⟨by omega, 6, by omega, ?_⟩
    grind [Chain.model]
  · have hn3 := Chazelle.Jordan.simple_three_le ((FactsInterior.interiorWalk_spec hQ).1)
    have hsize : Q.interiorModel.size = Q.interiorModel.W.n := by
      unfold Model.size
      rw [show {p : ℕ | p < Q.interiorModel.W.n ∧ Q.interiorModel.counted p} =
          Set.Iio Q.interiorModel.W.n by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_Iio]; grind [Polygon.interiorModel], Set.ncard_eq_toFinset_card', Set.toFinset_Iio, Nat.card_Iio]
    refine ⟨by omega, 0, by grind [Polygon.interiorModel], trivial⟩

/-- **WP-B: Lemma 2.3** (region count) for every good model, admissible family, degree cap `D`:
`|F| (γ + 1) ≤ 140 (D + 2) (size + 1)`. -/
theorem lemma23 : Lemma23Spec := by
  refine ⟨fun D => 140 * (D + 2), ?_⟩
  intro M Q F γ D hM hF hdeg hgran
  have_hW_3
  obtain ⟨hn, p₀, hp₀, hc₀⟩ := goodModel_walk M hM
  rcases Nat.eq_zero_or_pos γ with rfl | hγ
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact_absurd
  · calc_ncard
