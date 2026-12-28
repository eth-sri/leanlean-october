module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseHostGap
public import Chazelle.Core.WalkEmbed
public import Mathlib.Data.List.GetD

/-!
# WP-M (H1, part 4): the host polygon of a region of an interior submap is simple

For a simple polygon `Q`, a nonempty chord family `F` of the interior model `I = interiorModel Q`
and a region `U` of `F`, the **host polygon** `regionHost Q F U` lists the walk points of the
host keys of `U` (`DownHost.hostKeys`) in increasing key order.  It is the boundary `R*` of `U`
(arcs of `U` and its exit chords).  **`regionHost_simple`: it is a simple polygon** (obligation
H1 of `docs/design-downphase.md`).  No distinct-heights hypothesis is needed.

Proof: `DownHost.KeyHost.simple` (part 1) with the edges classified by `DownHost.gap` (part 3):
an edge whose key interval lies in an arc of `U` contains no walk vertex strictly inside, so it
is a piece of one walk edge (`arcEdge_of_noVertex`); otherwise it is a chord of `F`.  Two chord
edges are distinct chords (their key pairs differ, `N ≥ 3`), hence disjoint in the interior.  At
least three host keys exist (`three_le`): an arc of `U` has two, and the exit chord at its end
has a third end unless the arc lies in one walk edge, which the chord would then overlap.
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft SideClean SideSectorIn ChordSystem freeIn regionsIn sideLeft_edge TouchesIn)
open Chazelle.Jordan (offset nrm sqLen sqLen_pos det_offset eventually_offset_mem convex_det_pos)
open Chazelle.Geometry (lerp lerp_fst lerp_snd point_ext lerp_mem_segment)

variable {p i N j pa pb pc : ℕ} {t a b x ta tb tc : ℝ}

variable {M : Model}

/-- **Every region is faced at a non-cut position inside a walk edge** (`WalkAx.exists_faces`
with the non-cut property: the position is at a height that is no chord height). -/
theorem exists_faces_nc (hM : WalkAx M) {F : Set (Set Point)} (hF : F ⊆ M.Adm) (hfin : F.Finite)
    {U : Set Point} (hU : U ∈ M.regions F) :
    ∃ p t, p < M.W.n ∧ 0 < t ∧ t < 1 ∧ ¬ M.IsCut F (p + t) ∧ M.Faces p t U := by
  have_hsys
  obtain ⟨y, hyI, hyB⟩ := ((Ioo_infinite (lt_add_of_pos_right z₀.2 hr)).sdiff (show B.Finite by
      refine Set.Finite.union ?_ (WalkAx.finite_chord_heights hsys)
      have : {y | ∃ i < M.W.n, (M.W.vtx i).2 = y} = (fun i => (M.W.vtx i).2) '' Iio M.W.n := by
        grind
      exact (finite_Iio _).image _)).nonempty
  set_z
  obtain_s
  obtain_r₂
  have_hne
  have hq0 : det u v q = 0 := by
    grind [Polygon.sidePt]
  set ε := min (min r₁ r₂) s / 2 with hε
  have_hε0
  refine ⟨p, t, hp, ht.1, ht.2, ?_, ?_⟩
  · rintro ⟨c, hc, p', t', hA', heq⟩
    obtain ⟨rfl, rfl⟩ := key_inj ht.1.le ht.2 hA'.2.1 hA'.2.2.1 heq
    exact hyB (Or.inr ⟨c, hc, _, hA'.2.2.2.1, by grind⟩)
  filter_upwards [hM.eventually_offset_left hp ht (lt_min hr₁ hr₂)] with δ hδ
  apply (show H ⊆ U by
      rw [Chazelle.Chain.regionsIn_eq_component hU ((show L ⊆ U by
          rw [Chazelle.Chain.regionsIn_eq_component hU hzU]
          exact (isPreconnected_Ico.image _ (by fun_prop : Continuous fun s' : ℝ => ((z.1 + s', z.2) : Point)).continuousOn).subset_connectedComponentIn ⟨0, by grind, by grind⟩ (by
              rintro _ ⟨s', hs', rfl⟩
              exact ⟨hseg s' hs', hzc _ rfl⟩)) hwL)]
      exact (((convex_ball _ _).inter (convex_det_pos _ _ 1)).isPreconnected).subset_connectedComponentIn (by
          refine ⟨?_, ?_⟩
          · rw_mem_ball
            simp only [hqdef, sub_self, abs_zero]
            rw [max_lt_iff, show z.1 + (s - ε) - (z.1 + s) = -ε by ring, abs_neg, abs_of_pos hε0]
            grind
          · simp only [mem_ofPred_eq, one_mul]
            have_e_4
            nlinarith) (by
          rintro x ⟨hx1, hx2⟩
          refine ⟨?_, hb₁ (ball_subset_ball (min_le_left _ _) hx1)⟩
          by_contra hxD
          refine hcl x ?_ hxD ?_
          · rw [hq]; exact ball_subset_ball (min_le_right _ _) hx1
          · rw [sideLeft_edge hne ht]; grind))
  refine ⟨by grind, ?_⟩
  simp only [mem_ofPred_eq, one_mul]
  rw [← sideLeft_edge hne ht]
  grind

/-! ## Walk points of keys -/

theorem lerp_lerp (u v : Point) (t t' s : ℝ) :
    lerp (lerp u v t) (lerp u v t') s = lerp u v (t + s * (t' - t)) := by
  grind

/-- The walk point of a key `x ∈ [0, n)`: position `(⌊x⌋, x - ⌊x⌋)`. -/
noncomputable def hostPt (W : Polygon) (x : ℝ) : Point := W.sidePt ⌊x⌋₊ (x - ⌊x⌋₊)

theorem floor_add (ht : 0 ≤ t) (ht1 : t < 1) : ⌊p + t⌋₊ = p := by
  rw [Nat.floor_eq_iff (by positivity)]
  grind

section
variable (W : Polygon)

theorem hostPt_eq (ht : 0 ≤ t) (ht1 : t < 1) :
    hostPt W (p + t) = W.sidePt p t := by
  grind [floor_add, hostPt]

theorem sidePt_one (p : ℕ) : W.sidePt p 1 = W.vtx ((p + 1) % W.n) := by
  grind [Polygon.sidePt]

/-- **An arc edge**: two keys `a ≠ b` with no walk vertex key strictly between them (cyclically)
span a piece of one walk edge, all of whose points are walk points with keys in the closed
interval from `a` to `b`. -/
theorem arcEdge_of_noVertex (ha0 : 0 ≤ a) (han : a < W.n) (hb0 : 0 ≤ b)
    (hbn : b < W.n) (hnv : ∀ k, k < W.n → ¬ sideInArc a b k) :
    ∀ z ∈ Chazelle.segment (hostPt W a) (hostPt W b), ∃ p, p < W.n ∧ ∃ t, 0 ≤ t ∧ t < 1 ∧
      z = W.sidePt p t ∧ (if a < b then a ≤ p + t ∧ p + t ≤ b else a ≤ p + t ∨ p + t ≤ b) := by
  set_p
  obtain ⟨t'', ht''a, ht''1, hB, hkey⟩ : ∃ t'' : ℝ, a - p < t'' ∧ t'' ≤ 1 ∧
      hostPt W b = W.sidePt p t'' ∧
      (if a < b then b = p + t'' else b = 0 ∧ p + 1 = W.n ∧ t'' = 1) := by
    by_cases hlt : a < b
    · have_hbp
      refine ⟨b - p, by linarith, by linarith, ?_, by grind⟩
      rcases hbp.lt_or_eq with hbp | hbp
      · have := hostPt_eq W (p := p) (t := b - p) (by linarith) (by linarith)
        grind
      · rw_b
    · have hb0' : b = 0 := by
        by_contra h
        apply hnv 0 (by omega)
        grind [sideInArc]
      have hpn1 : p + 1 = W.n := by
        by_contra h
        have hk : p + 1 < W.n := by omega
        grind [sideInArc]
      refine ⟨1, by linarith, le_rfl, ?_, by grind⟩
      rw [hb0', show 0 = ((0 : ℕ) : ℝ) + 0 by simp, hostPt_eq W le_rfl one_pos,
        Chazelle.Chain.sidePt_zero, sidePt_one, hpn1, Nat.mod_self]
  -- the points of the segment
  intro z hz
  rw [show hostPt W a = W.sidePt p (a - p) from rfl, hB] at hz
  obtain ⟨s, hs0, hs1, rfl⟩ := Chazelle.Geometry.mem_segment_iff_lerp.1 hz
  rw [show lerp (W.sidePt p (a - p)) (W.sidePt p t'') s =
      W.sidePt p (a - p + s * (t'' - (a - p))) from lerp_lerp _ _ _ _ _]
  set u := a - p + s * (t'' - (a - p)) with hu
  have hu0 : a - p ≤ u := by nlinarith
  have hu1 : u ≤ t'' := by nlinarith
  rcases (hu1.trans ht''1).lt_or_eq with hlt1 | heq1
  · grind
  · refine ⟨(p + 1) % W.n, auto Nat.mod_lt, 0, le_rfl, one_pos, ?_, ?_⟩
    · grind [Polygon.sidePt]
    · split_ifs at hkey ⊢ with hab'
      · rw [Nat.mod_eq_of_lt (by
            have : ((p + 1 : ℕ) : ℝ) < W.n := by grind
            exact_mod_cast this), hkey, show t'' = 1 by grind]; grind
      · rw [hkey.2.1, Nat.mod_self, hkey.1]; grind

end

/-! ## Sorted keys -/

/-- The host keys of `U` in increasing order. -/
noncomputable def hostKeyList (M : Model) (F : Set (Set Point)) (U : Set Point) : List ℝ := by
  classical
  exact if h : (hostKeys M F U).Finite then h.toFinset.sort (· ≤ ·) else []

/-- **The host polygon of the region `U`**: the walk points of its host keys, in increasing
key order. -/
noncomputable def hostPts (M : Model) (F : Set (Set Point)) (U : Set Point) : List Point :=
  (hostKeyList M F U).map (hostPt M.W)

theorem hostKeyList_eq {F : Set (Set Point)} {U : Set Point} (h : (hostKeys M F U).Finite) :
    hostKeyList M F U = h.toFinset.sort (· ≤ ·) := by
  grind [hostKeyList]

/-- A strictly sorted list: no element lies strictly (cyclically) between two consecutive
entries. -/
theorem sorted_gap {L : List ℝ} (hmono : ∀ i j, i < j → j < L.length → L.getD i 0 < L.getD j 0)
 (hi : i < L.length) (hx : x ∈ L) :
    ¬ sideInArc (L.getD i 0) (L.getD ((i + 1) % L.length) 0) x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [show L[j] = L.getD j 0 by grind]
  have hle : ∀ a b, a < L.length → b < L.length → L.getD a 0 < L.getD b 0 → a < b := by
    intro a b ha hb h
    by_contra h'
    rcases (not_lt.1 h').lt_or_eq with h'' | rfl
    all_goals grind
  unfold sideInArc
  by_cases hi1 : i + 1 < L.length
  · rw [Nat.mod_eq_of_lt hi1, auto ite_eq_left]
    grind
  · have e : (i + 1) % L.length = 0 := by rw [show i + 1 = L.length by omega, Nat.mod_self]
    grind

/-- Index arithmetic: with at least three entries, two distinct consecutive pairs of a cyclic
list are distinct as sets. -/
theorem pair_ne (hN : 3 ≤ N) (hi : i < N) (hj : j < N) (hij : i ≠ j)
    (h1 : j = i ∨ j = (i + 1) % N) (h2 : (j + 1) % N = i ∨ (j + 1) % N = (i + 1) % N) : False := by
  have hs : ∀ k, k < N → (k + 1 < N ∧ (k + 1) % N = k + 1) ∨ (k + 1 = N ∧ (k + 1) % N = 0) := by
    intro k hk
    rcases Nat.lt_or_ge (k + 1) N with h | h
    · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
    · exact Or.inr ⟨by omega, by rw [show k + 1 = N by omega, Nat.mod_self]⟩
  grind

/-! ## The host polygon of a region of the interior model -/

variable {Q : Polygon} {F : Set (Set Point)} {U : Set Point}

/-- Attachment keys of a chord are the keys of its two attachments. -/
theorem attach_key_cases (hM : WalkAx M) {c : Set Point} (hc : c ∈ M.Adm)
 (hA : M.W.SideAttach c pa ta) (hB : M.W.SideAttach c pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) (hC : M.W.SideAttach c pc tc) :
    pc + tc = pa + ta ∨ pc + tc = pb + tb := by
  obtain ⟨e, -, -, -, -, -, hother⟩ := hM.attach_other_end hc hA
  by_cases h : M.W.sidePt pc tc = M.W.sidePt pa ta
  · obtain ⟨rfl, rfl⟩ := hM.attach_unique hc hC hA h
    grind
  · obtain ⟨rfl, rfl⟩ := hM.attach_unique hc hC hB ((hother pc tc hC h).trans (hother pb tb hB fun h' => hAB h'.symm).symm)
    grind

section
variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q F) (hne : F.Nonempty)
  (hU : U ∈ Q.interiorModel.regions F)
include hQ hFam hne hU

/-- **At least three host keys.** -/
theorem three_le :
    ∃ x ∈ hostKeys Q.interiorModel F U, ∃ y ∈ hostKeys Q.interiorModel F U,
      ∃ z ∈ hostKeys Q.interiorModel F U, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  set M := Q.interiorModel with hMdef
  have_hM
  have hF := hFam.2.1
  obtain ⟨p, t, hp, ht0, ht1, hcut, hfac⟩ := exists_faces_nc hM hF hFam.1 hU
  obtain ⟨X, hX, l, r, harc, hin⟩ :=
    WalkEmbed.exists_arc_around (auto Or.inr) hFam (by positivity) hcut
  have hXU := WalkAx.faces_unique hX hU (auto harc.2.2.2.2.2.2 p t) hfac
  subst hXU
  have hl : l ∈ hostKeys M F X := by
    obtain ⟨c, ⟨hc, ht⟩, p', t', hA, h⟩ := auto hM.exists_exit_at_start hF hFam.1
    exact Or.inl ⟨c, hc, ht, p', t', hA, h⟩
  obtain ⟨c, ⟨hc, htc⟩, p₂, t₂, hA₂, hr⟩ := auto hM.exists_exit_at_end hF hFam.1
  have hrk : r ∈ hostKeys M F X := Or.inl ⟨c, hc, htc, p₂, t₂, hA₂, hr⟩
  have hlr := (WalkAx.arc_cuts hne harc).2.2
  by_cases hmid : ∃ x ∈ hostKeys M F X, sideInArc l r x
  · grind [sideInArc]
  push Not at hmid
  obtain ⟨pb, tb, hB, hBne⟩ := hM.other_attach (hF hc) hA₂
  have hf : pb + tb ∈ hostKeys M F X := Or.inl ⟨c, hc, htc, pb, tb, hB, rfl⟩
  have hfr : pb + tb ≠ r := by
    rw [hr]; exact WalkAx.key_ne_of_pt_ne hB hA₂ hBne
  by_cases hfl : pb + tb = l
  · exfalso
    -- the arc lies in one walk edge, and the chord `c` would overlap it
    have hb : 0 ≤ l ∧ l < M.W.n ∧ 0 ≤ r ∧ r < M.W.n :=
      ⟨harc.1, harc.2.1, harc.2.2.1, harc.2.2.2.1⟩
    obtain ⟨-, -, hopen, -⟩ := auto hM.attach_seg (hF hc) hA₂ hB
    have hmidD := hopen (1 / 2) ⟨by norm_num, by norm_num⟩
    have hPl : M.W.sidePt pb tb = hostPt M.W l := by rw [← hfl, hostPt_eq M.W hB.2.1 hB.2.2.1]
    rw [show M.W.sidePt p₂ t₂ = hostPt M.W r by rw [hr, hostPt_eq M.W hA₂.2.1 hA₂.2.2.1], hPl] at hmidD
    obtain ⟨q, hq, τ, hτ0, hτ1, hzq, -⟩ := (arcEdge_of_noVertex M.W hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 fun k hk hkin =>
          hmid k (Or.inr ⟨k, hk, rfl, l, r, harc, hkin⟩) hkin) _ (show lerp (hostPt M.W r) (hostPt M.W l) (1 / 2) ∈
        Chazelle.segment (hostPt M.W l) (hostPt M.W r) by
        rw [Chazelle.Geometry.segment_comm]
        exact auto lerp_mem_segment)
    have hbd : lerp (hostPt M.W r) (hostPt M.W l) (1 / 2) ∈ M.W.boundary := by
      rw [hzq]; exact sidePt_mem_boundary hq hτ0 hτ1.le
    rw [show M.W.boundary = Q.boundary from (FactsInterior.interiorWalk_spec hQ).2.1] at hbd
    exact hmidD.2 hbd
  grind

/-- **H1: the host polygon of a region of an interior submap is simple.**  For a simple polygon
`Q`, a nonempty chord family `F` of the interior model and a region `U` of `F`, the walk points
of the host keys of `U`, in increasing key order, form a simple polygon (the boundary `R*` of
`U`). -/
theorem hostPts_simple :
    (⟨hostPts Q.interiorModel F U⟩ : Polygon).Simple := by
  set M := Q.interiorModel with hMdef
  have_hM
  have hF := hFam.2.1
  have hWspec := FactsInterior.interiorWalk_spec hQ
  have hS := hostKeys_finite (U := U) hM hF hFam.1
  set L := hostKeyList M F U with hLdef
  have hL : L = hS.toFinset.sort (· ≤ ·) := hostKeyList_eq hS
  have hmemL : ∀ x, x ∈ L ↔ x ∈ hostKeys M F U := by
    intro x; rw [hL, Finset.mem_sort, Set.Finite.mem_toFinset]
  have hnodup : L.Nodup := by rw [hL]; exact Finset.sort_nodup _ _
  set N := L.length with hN
  have hmono : ∀ i j, i < j → j < N → L.getD i 0 < L.getD j 0 := by
    intro i j hij hj
    rwd [List.getD_eq_getElem, auto List.getD_eq_getElem]
    refine lt_of_le_of_ne (auto List.pairwise_iff_getElem.1 (by rw [hL]; exact Finset.pairwise_sort _ _) i j) ?_
    grind
  have hN3 : 3 ≤ N := by
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := auto three_le
    rw [hN, hL, Finset.length_sort]
    exact_2_3
  set κ : ℕ → ℝ := fun i => L.getD i 0 with hκ
  have hinj : ∀ i j, i < N → j < N → κ i = κ j → i = j := by
    grind
  have hκmem : ∀ i, i < N → κ i ∈ hostKeys M F U := by
    grind
  have hsucc : ∀ i, i < N → (i + 1) % N < N := fun i _ => Nat.mod_lt _ (by omega)
  have hVlen : (hostPts M F U).length = N := by grind [hostPts]
  have hVget : ∀ i, i < N → (hostPts M F U).getD i (0, 0) = hostPt M.W (κ i) := by
    grind [hostPts]
  have hbd : ∀ z ∈ M.D, z ∉ M.W.boundary := by
    intro z hz hzb; rw [show M.W.boundary = Q.boundary from hWspec.2.1] at hzb; exact hz.2 hzb
  -- the classification of the edges
  have hcases : ∀ i, i < N →
      (∀ z ∈ Chazelle.segment (hostPt M.W (κ i)) (hostPt M.W (κ ((i + 1) % N))),
        ∃ p, p < M.W.n ∧ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ z = M.W.sidePt p t ∧
          InKeyIv κ N i (p + t)) ∨
      (∃ c ∈ F, c = Chazelle.segment (hostPt M.W (κ i)) (hostPt M.W (κ ((i + 1) % N))) ∧
        (∀ s ∈ Ioo 0 1,
          lerp (hostPt M.W (κ i)) (hostPt M.W (κ ((i + 1) % N))) s ∈ M.D) ∧
        (∃ p t, M.W.SideAttach c p t ∧ p + t = κ i) ∧
        (∃ p t, M.W.SideAttach c p t ∧ p + t = κ ((i + 1) % N)) ∧
        ∀ p t, M.W.SideAttach c p t →
          p + t = κ i ∨ p + t = κ ((i + 1) % N)) := by
    intro i hi
    have hsi := hsucc i hi
    have hab : κ i ≠ κ ((i + 1) % N) := fun h => by
      have := hinj _ _ hi hsi h
      by_cases h1 : i + 1 < N
      · rw_mod_eq_of_lt
      · rw [show i + 1 = N by omega, Nat.mod_self] at this; omega
    have hgapS : ∀ x ∈ hostKeys M F U, ¬ sideInArc (κ i) (κ ((i + 1) % N)) x :=
      fun x hx => sorted_gap hmono hi (by grind)
    rcases gap hM hF hFam.1 hne hU (hκmem i hi) (hκmem _ hsi) hab hgapS with
      ⟨a', b', harc', hsub⟩ | ⟨c, hc, p, p', t, t', hA, hB, ha, hb, hAB⟩
    · left
      have hb1 := hostKeys_bounds (hκmem i hi)
      have hb2 := hostKeys_bounds (hκmem _ hsi)
      intro z hz
      obtain ⟨p, hp, t, ht0, ht1, hzp, hkey⟩ :=
        arcEdge_of_noVertex M.W hb1.1 hb1.2 hb2.1 hb2.2 (fun k hk hkin => hgapS k (Or.inr ⟨k, hk, rfl, a', b', harc', hsub k hkin⟩) hkin) z hz
      refine ⟨p, hp, t, ht0, ht1, hzp, ?_⟩
      unfold InKeyIv
      by_cases h1 : i + 1 < N
      · rw [ite_eq_left h1]
        rw [Nat.mod_eq_of_lt h1] at hkey
        grind
      · rw [ite_eq_right h1]
        rw [show i + 1 = N by omega, Nat.mod_self] at hkey
        grind
    · right
      obtain_hcab
      rw [show hostPt M.W (κ i) = M.W.sidePt p t by rw [ha, hostPt_eq M.W hA.2.1 hA.2.2.1], show hostPt M.W (κ ((i + 1) % N)) = M.W.sidePt p' t' by
          rw [hb, hostPt_eq M.W hB.2.1 hB.2.2.1]]
      refine ⟨c, hc, hcab, hopen, by grind, by grind, ?_⟩
      intro pc tc hC
      rw [ha, hb]
      exact auto attach_key_cases hM (hF hc)
  -- an edge of the chord kind is not an arc edge
  have hnotarc : ∀ i, i < N →
      (∀ s : ℝ, 0 < s → s < 1 →
        lerp (hostPt M.W (κ i)) (hostPt M.W (κ ((i + 1) % N))) s ∈ M.D) →
      ¬ (∀ z ∈ Chazelle.segment (hostPt M.W (κ i)) (hostPt M.W (κ ((i + 1) % N))),
        ∃ p, p < M.W.n ∧ ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ z = M.W.sidePt p t ∧
          InKeyIv κ N i (p + t)) := by
    intro i hi hD harc
    obtain ⟨p, hp, t, ht0, ht1, hzp, -⟩ := harc _ (auto lerp_mem_segment _ _ (show 0 ≤ 1 / 2 by
      norm_num))
    exact hbd _ (auto hD (1 / 2))
      (hzp ▸ sidePt_mem_boundary hp ht0 ht1.le)
  refine KeyHost.simple (W := M.W) (pp := fun i => ⌊κ i⌋₊)
    (tt := fun i => κ i - ⌊κ i⌋₊) ⟨?_, hWspec.1, ?_, ?_, ?_, ?_, ?_, hbd, ?_, ?_⟩
  · omega
  · intro i hi
    rw [hVlen] at hi
    have hb := hostKeys_bounds (hκmem i hi)
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hb.1) hb.2)
  · intro i hi
    rw [hVlen] at hi
    linarith [Nat.floor_le (hostKeys_bounds (hκmem i hi)).1]
  · intro i _
    linarith [Nat.lt_floor_add_one (κ i)]
  · grind [hostPt]
  · grind [keyOf]
  · intro i hi
    rw [hVlen] at hi
    unfold ArcEdge ChordEdge keyOf
    simp only [add_sub_cancel]
    rw [hVlen, hVget i hi, hVget _ (hsucc i hi)]
    rcases hcases i hi with h | ⟨c, -, -, hopen, -⟩
    all_goals grind
  · intro i j hi hj hij hci hcj s s' hs0 hs1 hs0' hs1'
    rw [hVlen] at hi hj
    unfold ChordEdge at hci hcj
    rw [hVlen] at hci hcj ⊢
    rw [hVget i hi, hVget _ (hsucc i hi)] at hci ⊢
    rw [hVget j hj, hVget _ (hsucc j hj)] at hcj ⊢
    rcases hcases i hi with h | ⟨ci, hci', hcieq, -, ⟨pi₁, ti₁, hAi₁, hki₁⟩, ⟨pi₂, ti₂, hAi₂, hki₂⟩,
      hallI⟩
    · exact absurd h (hnotarc i hi hci)
    rcases hcases j hj with h | ⟨cj, hcj', hcjeq, -, ⟨pj₁, tj₁, hAj₁, hkj₁⟩, ⟨pj₂⟩,
      hallJ⟩
    · exact absurd h (hnotarc j hj hcj)
    intro heq
    by_cases hcc : ci = cj
    · grind [pair_ne]
    · have hz1 : lerp (hostPt M.W (κ i)) (hostPt M.W (κ ((i + 1) % N))) s ∈ ci := by
        rw [hcieq]; exact lerp_mem_segment _ _ hs0.le hs1.le
      have hz2 : lerp (hostPt M.W (κ j)) (hostPt M.W (κ ((j + 1) % N))) s' ∈ cj := by
        rw [hcjeq]; exact lerp_mem_segment _ _ hs0'.le hs1'.le
      rw [heq] at hz1
      exact chord_disj hM hF hFam.1 hci' hcj' hcc hz1 hz2 (hcj s' hs0' hs1')
