module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FactsAttach
public import Chazelle.Core.ShearInv

/-!
# WP-B: degree `≤ 4` of the full augmented map of the interior (distinct heights)

For a simple polygon `Q` with pairwise distinct vertex heights, every region of the interior
visibility map augmented by any finite family of horizontal interior chords has at most four
exit chords (`FullDegInt.deg_le_four`, `fullDeg_interior`): this is the second conjunct of
`FullDegSpec`.

Proof.  A region `U` lies in a trapezoid `T` of the (vertex-chord) visibility map
(`Visibility.exists_isTrap`, `IsTrap.region_eq`).  A chord touching `U` is at the top height of
`T`, at its bottom height, or crosses `T` (then it contains the whole slice of `T` at its height,
so `U` is entirely above or below it).  At most one crossing chord lies above `U`, and if there is
one no chord at the top height touches `U`; at the top height at most two chords touch `U`,
because two of them on the same side of the unique vertex at that height would be separated by a
boundary point of the open top side, which must be a vertex (a non-vertex boundary point of an
edge crossing the top height would put points of the edge inside `T`).  Symmetrically below.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (IsHChordIn freeIn regionsIn TouchesIn)
open Chazelle.Jordan (exists_openEdge_of_mem_boundary simple_three_le succIdx_ne)
open Chazelle.Visibility (hseg closedTrap IsTrap chords chordUnion)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext lerp_mem_segment)

namespace FullDegInt

variable {c c' T U : Set Point} {y a b s τ y₀ xl xr : ℝ} {z w z' w₀ : Point} {m k k₀ : ℕ}

variable {Q : Polygon}

/-- A horizontal chord of the interior of `Q`. -/
def HC (Q : Polygon) (c : Set Point) : Prop :=
  ∃ y a b, IsHChordIn (Q.filled \ Q.boundary) y a b ∧ c = hseg y a b

theorem hc_full (hQ : Q.Simple) (hc : c ∈ chords Q) : HC Q c := by
  obtain ⟨i, σ, -, -, -, rfl, h⟩ := Visibility.chords_spec hQ hc
  exact ⟨_, _, _, ⟨h.lt, fun hm => hm.2 h.left_mem, fun hm => hm.2 h.right_mem, h.open_int⟩,
    Visibility.chordSet_eq_hseg _ _ _⟩

/-- A point of a chord in the domain is strictly inside it. -/
theorem open_of_mem (h : IsHChordIn (Q.filled \ Q.boundary) y a b)
    (hz : z ∈ hseg y a b) (hzD : z ∈ Q.filled \ Q.boundary) : a < z.1 ∧ z.1 < b := by
  obtain_hzy

/-- Two chords sharing a point of the domain are equal. -/
theorem eq_of_common (hc : HC Q c) (hc' : HC Q c') (hz : z ∈ c)
    (hz' : z ∈ c') (hzD : z ∈ Q.filled \ Q.boundary) : c = c' := by
  obtain_y_2
  · rfl
  · exact absurd (h1 ▸ hzD) h.left_not
  · exact absurd (h1 ▸ hzD) h.right_not

section
variable (h : IsHChordIn (Q.filled \ Q.boundary) y a b) (hz : z ∈ hseg y a b)
  (hzD : z ∈ Q.filled \ Q.boundary)
include h hz hzD

/-- **A chord contains every point of its line joined to it inside the domain.** -/
theorem mem_of_joined
    (hw : w.2 = y)
    (hj : ∀ s, min z.1 w.1 ≤ s → s ≤ max z.1 w.1 → ((s, y)) ∈ Q.filled \ Q.boundary) :
    w ∈ hseg y a b := by
  obtain ⟨hza⟩ := auto open_of_mem
  refine ⟨hw, ?_, ?_⟩
  · by_contra hwa
    push Not at hwa
    exact auto h.left_not
  · by_contra hwb
    push Not at hwb
    exact auto h.right_not

/-- The points of a chord between two of its domain points are in the domain. -/
theorem between_mem
    (hz' : z' ∈ hseg y a b)
    (hz'D : z' ∈ Q.filled \ Q.boundary) (h1 : z.1 ≤ s) (h2 : s ≤ z'.1) :
    ((s, y)) ∈ Q.filled \ Q.boundary :=
  h.open_mem s (by linarith [(open_of_mem h hz hzD).1]) (by linarith [(auto open_of_mem).2])

end

/-- **A boundary point near which the points on one side (`τ = ±1`) are in the domain is a
vertex**, for a polygon with distinct heights. -/
theorem vertex_of_side (hQ : Q.Simple) (hDH : Q.DistinctHeights)
    (hw : w ∈ Q.boundary) (hτ : τ = 1 ∨ τ = -1)
    (hnear : ∀ᶠ p' in 𝓝 w, 0 < τ * (p'.2 - w.2) → p' ∈ Q.filled \ Q.boundary) :
    ∃ m < Q.n, w = Q.vtx m := by
  by_contra hno
  push Not at hno
  obtain ⟨e, he, t, ht, rfl⟩ := auto exists_openEdge_of_mem_boundary Q
  set u := Q.vtx e
  set v := Q.vtx ((e + 1) % Q.n)
  have hn := simple_three_le hQ
  have huv : u.2 ≠ v.2 := hDH e _ he (auto Nat.mod_lt) (by grind)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set L := dist u v + 1 with hL
  have hL0 : 0 < L := by positivity
  set δ := min (min t (1 - t)) (ε / L) / 2 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]; have := lt_min (lt_min ht.1 (sub_pos.2 ht.2)) (div_pos hε hL0); linarith
  have hδt : δ < t := by grind
  have hδt' : δ < 1 - t := by grind
  have hδε : δ * L < ε := by
    have := (show δ < min (min t (1 - t)) (ε / L) by
        grind).trans_le (min_le_right _ _); rwa [lt_div_iff₀ hL0] at this
  -- the direction along the edge that moves to the side `τ`
  set σ : ℝ := if 0 < τ * (v.2 - u.2) then 1 else -1 with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by grind
  have hσpos : 0 < τ * (σ * (v.2 - u.2)) := by
    rw [hσ]
    have hτd : τ * (v.2 - u.2) ≠ 0 := by grind
    split_ifs with h
    all_goals grind
  set s := t + σ * δ with hs
  have hpt : lerp u v s ∈ Q.boundary := ⟨e, he, lerp_mem_segment _ _ (by rcases hσ1 with h | h <;> rw [hs, h] <;> linarith) (by rcases hσ1 with h | h <;> rw [hs, h] <;> linarith)⟩
  apply (hball ?_ ?_).2 hpt
  · rw [dist_eq_norm, show lerp u v s - lerp u v t = (σ * δ) • (v - u) by
        apply point_ext <;> simp [lerp, hs] <;> ring, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0, ← dist_eq_norm, dist_comm]
    rw [show |σ| = 1 by rcases hσ1 with h | h <;> grind <;> norm_num, one_mul]
    grind
  · simp only [lerp_snd, hs]
    nlinarith

/-- A vertex at a given height is unique. -/
theorem vtx_eq_of_height (hDH : Q.DistinctHeights) (hm : m < Q.n) (hk : k < Q.n)
    (h : (Q.vtx m).2 = (Q.vtx k).2) : m = k := by
  by_contra hne; exact auto hDH m k

/-- **Two chords touching a region from one horizontal side of a trapezoid, on the same side of
the vertex at that height, are equal.** -/
theorem side_chords_eq (hQ : Q.Simple) (hDH : Q.DistinctHeights)
    (hT : T ⊆ Q.filled \ Q.boundary) (hτ : τ = 1 ∨ τ = -1)
    (hcl : ∀ x, xl < x → x < xr → ((x, y₀)) ∈ Q.filled)
    (hnear : ∀ x, xl < x → x < xr →
      ∀ᶠ p' in 𝓝 ((x, y₀)), 0 < τ * (p'.2 - y₀) → p' ∈ T)
 (hk₀ : k₀ < Q.n) (hk₀y : (Q.vtx k₀).2 = y₀)
 (hc : HC Q c) (hc' : HC Q c') (hz : z ∈ c) (hz' : z' ∈ c')
    (hzD : z ∈ Q.filled \ Q.boundary) (hz'D : z' ∈ Q.filled \ Q.boundary)
    (hzy : z.2 = y₀) (hz'y : z'.2 = y₀) (hzx : xl ≤ z.1 ∧ z.1 ≤ xr) (hz'x : xl ≤ z'.1 ∧ z'.1 ≤ xr)
    (hside : z.1 < (Q.vtx k₀).1 ↔ z'.1 < (Q.vtx k₀).1) : c = c' := by
  -- ordered version
  have key : ∀ {c c' : Set Point} {z z' : Point}, HC Q c → HC Q c' → z ∈ c → z' ∈ c' →
      z ∈ Q.filled \ Q.boundary → z' ∈ Q.filled \ Q.boundary → z.2 = y₀ → z'.2 = y₀ →
      xl ≤ z.1 → z'.1 ≤ xr → z.1 ≤ z'.1 →
      (z.1 < (Q.vtx k₀).1 ↔ z'.1 < (Q.vtx k₀).1) → c = c' := by
    intro c c' z z' hc hc' hz hz' hzD hz'D hzy hz'y hzl hz'r hle hside
    obtain ⟨y, a, b, h, rfl⟩ := hc
    have hy : y = y₀ := by rw [← hzy, hz.1]
    by_cases hall : ∀ s : ℝ, z.1 ≤ s → s ≤ z'.1 → ((s, y₀) : Point) ∈ Q.filled \ Q.boundary
    · exact eq_of_common ⟨y, a, b, h, rfl⟩ hc' (auto mem_of_joined) hz' hz'D
    · exfalso
      push Not at hall
      obtain ⟨s, hs1⟩ := hall
      obtain ⟨m⟩ := auto vertex_of_side hQ hDH _ hτ
        (auto (auto hnear s).mono)
      grind [vtx_eq_of_height]
  grind

/-- The side of a chord point relative to a vertex, read off from the chord. -/
theorem side_iff (hc : HC Q c)
    (hw₀ : w₀ ∉ Q.filled \ Q.boundary) (hw₀y : w₀.2 = y₀) (hz : z ∈ c)
    (hzD : z ∈ Q.filled \ Q.boundary) (hzy : z.2 = y₀) :
    (∃ z' ∈ c, z' ∈ Q.filled \ Q.boundary ∧ z'.2 = y₀ ∧ z'.1 < w₀.1) ↔ z.1 < w₀.1 := by
  grind [hseg, HC, between_mem]

set_option hygiene false

local macro "have_h1_6" : tactic => `(tactic| (
    have h1 := auto side_iff (hG c hc.1)
    have h2 := auto side_iff (hG c' hc'.1)
    obtain ⟨-, -, hzl, hzr⟩ := hcl hzU
    obtain ⟨-, -, hz'l⟩ := hcl hz'U
    rw [hzy] at hzl hzr))

local macro "exact_absurd_3" : tactic => `(tactic| (
    exact absurd e.2 (not_lt.2 (hA c ⟨hcG, z, hz, hzD, hzU, Or.inr e⟩ z hz hzD hzU e.1))))

/-- **Degree `≤ 4`** in the interior visibility map augmented by finitely many horizontal chords,
for a simple polygon with distinct vertex heights. -/
theorem deg_le_four (hQ : Q.Simple) (hDH : Q.DistinctHeights) {G : Set (Set Point)}
    (hG : ∀ c ∈ G, HC Q c) (hGfin : G.Finite) (hfull : chords Q ⊆ G)
    (hU : U ∈ regionsIn (Q.filled \ Q.boundary) G) :
    {c | c ∈ G ∧ TouchesIn (Q.filled \ Q.boundary) c U}.ncard ≤ 4 := by
  classical
  set D := Q.filled \ Q.boundary with hD
  obtain ⟨q, hqf, rfl⟩ := hU
  have hfreeR : freeIn D G ⊆ Q.freeRegion := fun p hp =>
    ⟨hp.1, fun ⟨c, hc, hpc⟩ => auto hp.2⟩
  have hqR := hfreeR hqf
  obtain ⟨i, j, y₁, y₂, h⟩ := Visibility.exists_isTrap hQ hqR
  set T := Q.trapSet i j y₁ y₂ with hTdef
  set U := connectedComponentIn (freeIn D G) q with hUdef
  have hUT : U ⊆ T := by
    rw [hTdef, ← h.region_eq hQ hqR]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hqf) ((connectedComponentIn_subset _ _).trans hfreeR)
  have hTD : T ⊆ D := h.trapSet_subset_interior hQ hqR
  have hqT := hUT (mem_connectedComponentIn hqf)
  have hcl : closure U ⊆ closedTrap Q i j y₁ y₂ :=
    (closure_mono hUT).trans (Visibility.closure_trapSet_subset _ _ _ _ _)
  have hmid : ∀ z ∈ D, z ∈ closedTrap Q i j y₁ y₂ → y₁ < z.2 → z.2 < y₂ → z ∈ T := by
    intro_z
    exact ⟨hz1, hz2, lt_of_le_of_ne h3 fun e => hzD.2 ⟨i, h.hi, h.mem_edgeL h1 h2 e.symm⟩,
      lt_of_le_of_ne h4 fun e => hzD.2 ⟨j, h.hj, auto h.mem_edgeR⟩⟩
  -- a chord meeting `T` contains its whole slice
  have hslice : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → ∀ w ∈ T, w.2 = z.2 → w ∈ c := by
    intro c hc z hz hzT w hwT hwz
    obtain ⟨y, a, b, hh, rfl⟩ := hG c hc
    refine mem_of_joined hh hz (hTD hzT) (hwz.trans hz.1) fun s h1 h2 => hTD ?_
    apply (Geometry.segment_subset_of_convex (Visibility.convex_trapSet _ _ _ _ _) hzT hwT)
    rw [Visibility.segment_horizontal_eq_hseg hwz.symm]
    exact ⟨hz.1.symm, h1, h2⟩
  -- `U` is on one side of a chord crossing `T`
  have hno : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → ∀ p ∈ U, p.2 ≠ z.2 := fun c hc z hz hzT p hp he =>
    auto ((connectedComponentIn_subset _ _) hp).2
  have hUc := (isPreconnected_connectedComponentIn : IsPreconnected U)
  have hbelow : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → q.2 < z.2 → ∀ p ∈ U, p.2 < z.2 := by
    intro c hc z hz hzT hqz
    have := auto hUc.subset_left_of_subset_union
      (v := {p : Point | z.2 < p.2}) (isOpen_lt continuous_snd continuous_const)
      (isOpen_lt continuous_const continuous_snd)
      _
      _
      ⟨q, mem_connectedComponentIn hqf, hqz⟩
    grind
  have habove : ∀ c ∈ G, ∀ z ∈ c, z ∈ T → z.2 < q.2 → ∀ p ∈ U, z.2 < p.2 := by
    intro c hc z hz hzT hqz
    have := auto hUc.subset_left_of_subset_union (isOpen_lt continuous_const continuous_snd)
      (isOpen_lt continuous_snd continuous_const)
      _
      (fun p hp => (lt_or_gt_of_ne (hno c hc z hz hzT p hp)).elim Or.inr Or.inl)
      ⟨q, mem_connectedComponentIn hqf, hqz⟩
    exact fun p hp => this hp
  have_hclle
  have hBool : (Set.univ : Set Bool).ncard = 2 := by
    rw [ncard_univ, Nat.card_eq_fintype_card]; rfl
  -- at most two chords above
  have hE₁ : E₁.ncard ≤ 2 := by
    by_cases_hA
    · obtain_c₀_2
      calc E₁.ncard ≤ ({c₀} : Set (Set Point)).ncard := ncard_le_ncard hsub1 (finite_singleton _)
        _ ≤ 2 := by norm_num
    · push Not at hA
      obtain ⟨k₀, hk₀, hk₀y, -⟩ := h.top_vertex
      set w₀ := Q.vtx k₀ with hw₀
      have hw₀D : w₀ ∉ D := fun hm => hm.2 (Existence.vtx_mem_boundary Q hk₀)
      have htop : ∀ c ∈ E₁, ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ z.2 = y₂ := by
        rintro c hc
        obtain ⟨hcG, z, hz, hzD, hzU, hzc⟩ := hc
        rcases hzc with e | e
        · grind
        · exact_absurd_3
      let f : Set Point → Bool := fun c => decide (∃ z ∈ c, z ∈ D ∧ z.2 = y₂ ∧ z.1 < w₀.1)
      have hinj : InjOn f E₁ := by
        intro c hc c' hc' hff
        obtain ⟨z, hz, hzD, hzU, hzy⟩ := htop c hc
        obtain ⟨z', hz', hz'D, hz'U, hz'y⟩ := htop c' hc'
        have_h1_6
        exact auto side_chords_eq hQ hDH hTD (Or.inr rfl)
          (fun x hx1 hx2 => h.closure_subset_filled hQ hqR (h.top_mem_closure hx1 hx2))
          (fun x hx1 hx2 => h.near_top hx1 hx2) hk₀ hk₀y (hG c hc.1) (hG c' hc'.1)
      calc E₁.ncard ≤ Set.univ.ncard :=
            auto ncard_le_ncard_of_injOn f
        _ = 2 := hBool
  -- at most two chords below
  have hE₂ : E₂.ncard ≤ 2 := by
    by_cases_hA_2
    · obtain_c₀
      calc E₂.ncard ≤ ({c₀} : Set (Set Point)).ncard := ncard_le_ncard hsub1 (finite_singleton _)
        _ ≤ 2 := by norm_num
    · push Not at hA
      obtain ⟨k₀, hk₀, hk₀y, -⟩ := h.bot_vertex
      set w₀ := Q.vtx k₀ with hw₀
      have hw₀D : w₀ ∉ D := fun hm => hm.2 (Existence.vtx_mem_boundary Q hk₀)
      have hbot : ∀ c ∈ E₂, ∃ z ∈ c, z ∈ D ∧ z ∈ closure U ∧ z.2 = y₁ := by
        rintro c hc
        obtain ⟨hcG, z, hz, hzD, hzU, hzc⟩ := hc
        rcases hzc with e | e
        · grind
        · exact_absurd_3
      let f : Set Point → Bool := fun c => decide (∃ z ∈ c, z ∈ D ∧ z.2 = y₁ ∧ z.1 < w₀.1)
      have hinj : InjOn f E₂ := by
        intro c hc c' hc' hff
        obtain ⟨z, hz, hzD, hzU, hzy⟩ := hbot c hc
        obtain ⟨z', hz', hz'D, hz'U, hz'y⟩ := hbot c' hc'
        have_h1_6
        exact auto side_chords_eq hQ hDH hTD (Or.inl rfl)
          (fun x hx1 hx2 => h.closure_subset_filled hQ hqR (h.bot_mem_closure hx1 hx2))
          (fun x hx1 hx2 => h.near_bot hx1 hx2) hk₀ hk₀y (hG c hc.1) (hG c' hc'.1)
      calc E₂.ncard ≤ Set.univ.ncard :=
            auto ncard_le_ncard_of_injOn f
        _ = 2 := hBool
  calc {c | c ∈ G ∧ TouchesIn D c U}.ncard ≤ (E₁ ∪ E₂).ncard := ncard_le_ncard (by
      rintro_c_4
      · rcases h1.lt_or_eq with h1 | h1
        · grind [freeIn]
        · exact_inr
      · exact Or.inl ⟨hc, z, hz, hzD, hzU, Or.inl h2⟩) ((hGfin.subset (by grind)).union (auto hGfin.subset))
    _ ≤ E₁.ncard + E₂.ncard := ncard_union_le _ _
    _ ≤ 4 := by omega

end FullDegInt

/-- **The interior half of `FullDegSpec`**: for a simple polygon with distinct vertex heights,
the full augmented map of the interior model has degree at most `4`. -/
theorem fullDegLe_interior {Q : Polygon} (hQ : Q.Simple) (hDH : Q.DistinctHeights) :
    Q.interiorModel.FullDegLe Q 4 := by
  intro F hF U hU
  refine FullDegInt.deg_le_four hQ hDH ?_
    ((Visibility.chords_finite Q).union hF.1) subset_union_left hU
  rintro c (hc | hc)
  · exact FullDegInt.hc_full hQ hc
  · exact hF.2.1 hc

end

end Chazelle.Core

namespace Chazelle.Core

@[expose] public section

/-- **WP-B: the interior conjunct of `FullDegSpec`**: for a simple input polygon with a good
shear, the full augmented map of the interior model of the geometry polygon `Qof P` has degree at
most `4`. -/
theorem fullDeg_interior (P : Polygon) (hP : P.Simple) (hε : ∃ ε, GoodShear P ε) :
    P.sheared.interiorModel.FullDegLe P.sheared 4 :=
  fullDegLe_interior ((shearInvariance P.epsOf P).1 hP) (goodShear_epsOf hε).2.1
