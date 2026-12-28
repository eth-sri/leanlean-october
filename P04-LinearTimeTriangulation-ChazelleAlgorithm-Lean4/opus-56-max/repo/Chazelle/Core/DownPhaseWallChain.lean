module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDropDeg
public import Chazelle.Core.DownPhaseBoxFilter

/-!
# WP-M (B3′, part 11): the wall-to-wall chords of a chain model

For a valid chord list `L` of a chain `C` (model `chainModel C`):

* a horizontal line not meeting the chain lies below it when it is not above the top
  (`chain_above`);
* the cuts of an augmented chord lie on the side walls (with the parameter fixed by the
  height), or on the double boundary or the upward slit, at heights above any level below the
  chain (`cut_cases`);
* a wall-to-wall record is the full-width chord `hseg y (-R) R` (`wall_shape`), which lies below
  the chain;
* **dropping the wall-to-wall chords** keeps the degree bound and at most doubles the weights
  (`drop_ok`, design finding M6).
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set List Chazelle.Chain Chazelle.Visibility

/-! ## The chain above a line -/

variable {z : Point} {y t u v y' a b : ℝ} {p d γ : ℕ} {x : ℕ × ℕ × ℕ} {M : Model} {C' : Chain}
  {N : NF}

theorem mem_set_lerp (C : Chain) (hz : z ∈ C.set) :
    ∃ k, k < C.m ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧
      z.2 = (C.vertex k).2 + t * ((C.vertex (k + 1)).2 - (C.vertex k).2) := by
  obtain ⟨k, hk, hzk⟩ := hz
  rw [C.chainEdge_eq] at hzk
  grind [segment]

/-- Every chain point is at least as high as some vertex. -/
theorem vertex_below (C : Chain) (hz : z ∈ C.set) :
    ∃ k, k ≤ C.m ∧ (C.vertex k).2 ≤ z.2 := by
  obtain ⟨k, hk, t, ht0, ht1, e⟩ := mem_set_lerp C hz
  rcases le_total (C.vertex k).2 (C.vertex (k + 1)).2 with h | h
  · exact ⟨k, hk.le, by nlinarith⟩
  · exact ⟨k + 1, hk, by nlinarith⟩

/-- **A line missing the chain, not above the top, lies below the chain.** -/
theorem chain_above (C : Chain) (hno : ∀ z ∈ C.set, z.2 ≠ y) (htop : y < C.top.2) :
    ∀ z ∈ C.set, y < z.2 := by
  have step : ∀ k, k < C.m → (y < (C.vertex k).2 ↔ y < (C.vertex (k + 1)).2) := by
    intro k hk
    have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (((C.vertex k).1 + t * ((C.vertex (k + 1)).1 - (C.vertex k).1),
          (C.vertex k).2 + t * ((C.vertex (k + 1)).2 - (C.vertex k).2)) : Point) ∈ C.set :=
      fun t h0 h1 => ⟨k, hk, by rw [C.chainEdge_eq]; exact ⟨t, h0, h1, rfl⟩⟩
    have ha := hno _ (C.vertex_mem_set hk.le)
    have hb : (C.vertex (k + 1)).2 ≠ y := hno _ (C.vertex_mem_set hk)
    set a := (C.vertex k).2
    set b := (C.vertex (k + 1)).2
    by_contra hne
    have hcross : (y < a ∧ b < y) ∨ (a < y ∧ y < b) := by
      grind
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : 0 < a - b := by linarith
      refine hno _ (hseg ((a - y) / (a - b)) (div_nonneg (by linarith) hpos.le)
        ((div_le_one hpos).2 (by linarith))) ?_
      grind
    · have hpos : 0 < b - a := by linarith
      refine hno _ (hseg ((y - a) / (b - a)) (div_nonneg (by linarith) hpos.le)
        ((div_le_one hpos).2 (by linarith))) ?_
      grind
  have hall : ∀ k, k ≤ C.m → (y < (C.vertex k).2 ↔ y < (C.vertex 0).2) := by
    intro k hk
    induction k with
    | zero => grind
    | succ k ih => grind
  have h0 := (hall _ C.topIdx_le).1 htop
  intro z hz
  obtain ⟨k, hk, t, ht0, ht1, e⟩ := mem_set_lerp C hz
  rw [e]
  rcases le_total (C.vertex k).2 (C.vertex (k + 1)).2 with h | h
  · have := mul_nonneg ht0 (sub_nonneg.2 h); grind
  · have := mul_le_mul_of_nonpos_right ht1 (sub_nonpos.2 h); grind

/-! ## Cuts of augmented chords -/

theorem sidePt_small (C : Chain) (hp : p < 6) (t : ℝ) :
    (C.sideWalk C.sideBeta).sidePt p t =
      Geometry.lerp ((C.sideWalk C.sideBeta).vtx p) ((C.sideWalk C.sideBeta).vtx (p + 1)) t := by
  unfold Polygon.sidePt
  rwd [C.sideWalk_n, Nat.mod_eq_of_lt]

/-- **The cuts of an augmented chord.** -/
theorem cut_cases (C : Chain) {e : Set Point} (hey : ∀ z ∈ e, z.2 = y)
    (hyR : |y| < C.radius) (hyt : y ≤ C.top.2)
    (hA : (C.sideWalk C.sideBeta).SideAttach e p t) :
    (p = 1 ∧ y = C.radius - 2 * C.radius * t) ∨ (p = 3 ∧ y = -C.radius + 2 * C.radius * t) ∨
      (6 ≤ p ∧ ∀ y', (∀ z ∈ C.set, y' < z.2) → y' < y) := by
  obtain ⟨hp, ht0, ht1, hmem, -⟩ := hA
  have hpy := hey _ hmem
  have_hn_7
  have htR := C.top_snd_lt_radius
  have hR := abs_lt.1 hyR
  rcases Nat.lt_or_ge p 6 with h6 | h6
  · rw [sidePt_small C h6, Geometry.lerp_snd] at hpy
    interval_cases p
    · rw [C.sideWalk_vtx_zero, C.sideWalk_vtx_one] at hpy
      simp only [Chain.slitTop] at hpy; linarith
    · rw [C.sideWalk_vtx_one, C.sideWalk_vtx_two] at hpy
      grind
    · rw [C.sideWalk_vtx_two, C.sideWalk_vtx_three] at hpy
      grind
    · rw [C.sideWalk_vtx_three, C.sideWalk_vtx_four] at hpy
      grind
    · rw [C.sideWalk_vtx_four, C.sideWalk_vtx_five] at hpy
      simp only [Chain.slitTop] at hpy; linarith
    · rw [C.sideWalk_vtx_five, C.sideWalk_vtx_six] at hpy
      simp only [Chain.slitTop] at hpy; nlinarith
  · right; right
    refine ⟨h6, fun y' hy' => ?_⟩
    unfold Polygon.sidePt at hpy
    rw [Geometry.lerp_snd] at hpy
    rcases Nat.lt_or_ge p (2 * C.m + 6) with h' | h'
    · rwd [hn, Nat.mod_eq_of_lt] at hpy
      have hu := hy' _ (auto tour_mem C)
      have hv := hy' _ (auto tour_mem C (by omega : 6 ≤ p + 1))
      nlinarith
    · have_hp_2
      rw [C.sideWalk_vtx_wrap, walk_last] at hpy
      simp only [Chain.slitTop] at hpy
      have := hy' _ C.top_mem_set
      rw [← hpy]; nlinarith

/-! ## Records -/

variable {C : Chain} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)}

/-- The equality of horizontal segments. -/
theorem hseg_eq (he : hseg y u v = hseg y' a b) (hab : a < b) :
    y = y' ∧ u = a ∧ v = b := by
  have ha : ((a, y') : Point) ∈ hseg y u v := by grind [hseg]
  have hb : ((b, y') : Point) ∈ hseg y u v := by grind [hseg]
  have hyy : y' = y := ha.1
  subst hyy
  exact ⟨rfl, le_antisymm ha.2.1 (show ((u, y') : Point) ∈ hseg y' a b by
      grind [hseg]).2.1, le_antisymm (show ((v, y') : Point) ∈ hseg y' a b by
      grind [hseg]).2.2 hb.2.2⟩

/-- The height facts of a chord of a valid list. -/
theorem rec_facts (hL : C.model.ChordTriplesOK Q L) (hx : x ∈ L) :
    (∀ z ∈ (recOf x).toSet C.model Q, z.2 = (Q.vtx x.1).2) ∧
      |(Q.vtx x.1).2| < C.radius ∧ (Q.vtx x.1).2 ≤ C.top.2 ∧
      ∃ a b, IsHChordIn C.dom (Q.vtx x.1).2 a b ∧
        (recOf x).toSet C.model Q = hseg (Q.vtx x.1).2 a b := by
  obtain ⟨y', a, b, hh, hyt, e⟩ := hL.1.2.1 ⟨x, hx, rfl⟩
  have hmem := (hL.2.2.1 x hx).1.2.2.2.1
  rw [← show (Q.vtx x.1).2 = y' from hmem.1.symm.trans (e ▸ hmem).1] at hh hyt e
  have hR : |(Q.vtx x.1).2| < C.radius := by
    exact (C.dom_subset_box (hh.open_mem ((a + b) / 2) (by linarith [hh.lt]) (by linarith [hh.lt]))).2
  grind [hseg]

theorem wall_x (hp : p = 1 ∨ p = 3) (t : ℝ) :
    ((C.sideWalk C.sideBeta).sidePt p t).1 = -C.radius ∨
      ((C.sideWalk C.sideBeta).sidePt p t).1 = C.radius := by
  rcases hp with rfl | rfl
  · left
    rwd [sidePt_small, Geometry.lerp_fst, C.sideWalk_vtx_one, C.sideWalk_vtx_two]
    ring
  · right
    rwd [sidePt_small, Geometry.lerp_fst, C.sideWalk_vtx_three,
      C.sideWalk_vtx_four]
    ring

/-- **A wall-to-wall record is the full-width chord.** -/
theorem wall_shape (hL : C.model.ChordTriplesOK Q L) (hx : x ∈ L)
    (hw : WallRec x) :
    (recOf x).toSet C.model Q = hseg (Q.vtx x.1).2 (-C.radius) C.radius ∧
      IsHChordIn C.dom (Q.vtx x.1).2 (-C.radius) C.radius := by
  obtain ⟨-, -, -, a, b, hh, e⟩ := rec_facts hL hx
  obtain ⟨-, hu⟩ := hseg_eq e hh.lt
  have hR := C.radius_pos
  have h1 := wall_x (C := C) hw.1 (C.model.param Q (recOf x).lpos)
  have h2 := wall_x (C := C) hw.2 (C.model.param Q (recOf x).rpos)
  have hlt := hh.lt
  have hpl : C.model.pos Q (recOf x).lpos =
      (C.sideWalk C.sideBeta).sidePt x.2.1 (C.model.param Q (recOf x).lpos) := rfl
  have hpr : C.model.pos Q (recOf x).rpos =
      (C.sideWalk C.sideBeta).sidePt x.2.2 (C.model.param Q (recOf x).rpos) := rfl
  grind

/-- A full-width chord lies below the chain. -/
theorem wall_below (hh : IsHChordIn C.dom y (-C.radius) C.radius) (hyt : y ≤ C.top.2) :
    ∀ z ∈ C.set, y < z.2 := by
  have hno : ∀ z ∈ C.set, z.2 ≠ y := by
    intro z hz hzy
    have hb := C.set_subset_box hz
    rw [mem_box_iff, abs_lt, abs_lt] at hb
    have hm := hh.open_mem z.1 hb.1.1 hb.1.2
    rw [← hzy] at hm
    exact C.not_mem_set_of_mem_dom hm hz
  exact chain_above C hno (lt_of_le_of_ne hyt (Ne.symm (hno _ C.top_mem_set)))

theorem famOf_mono {L₁ L₂ : List (ℕ × ℕ × ℕ)} (h : ∀ x ∈ L₁, x ∈ L₂) :
    M.famOf Q L₁ ⊆ M.famOf Q L₂ := by
  grind [Core.Model.famOf]

/-- **Dropping the wall-to-wall chords** (design finding M6): the chord family without its
wall-to-wall chords keeps the degree bound and is `2γ`-semigranular. -/
theorem drop_ok (hP : C.P.Simple) (hL : C.model.ChordTriplesOK Q L)
    (hd : C.model.DegLe (C.model.famOf Q L) d)
    (hγ : C.model.Semigranular (C.model.famOf Q L) γ) :
    C.model.DegLe (C.model.famOf Q (dropWalls L)) d ∧
      C.model.Semigranular (C.model.famOf Q (dropWalls L)) (2 * γ) := by
  set M := C.model
  set F := M.famOf Q L
  set F' := M.famOf Q (dropWalls L)
  have hM : WalkAx M := walkAx_of_goodModel (auto Or.inl)
  have hFA : F ⊆ M.Adm := hL.1.2.1
  have hfin : F.Finite := hL.1.1
  have hsub : F' ⊆ F := famOf_mono fun x hx => (mem_dropWalls.1 hx).1
  have hR := C.radius_pos
  by_cases hwall : ∃ x ∈ L, WallRec x
  swap
  · grind [Core.Model.famOf, Model.Semigranular, dropWalls]
  -- the highest wall-to-wall chord
  obtain ⟨xs, ⟨hxsL, hxsw⟩, hxsmax⟩ := Set.exists_max_image {x | x ∈ L ∧ WallRec x}
    (fun x => (Q.vtx x.1).2) (auto (List.finite_toSet L).subset)
    (by obtain ⟨x, hx, hw⟩ := hwall; exact ⟨x, hx, hw⟩)
  set ys := (Q.vtx xs.1).2 with hysdef
  obtain ⟨-, hysR, hyst, -⟩ := rec_facts hL hxsL
  have hbelow : ∀ z ∈ C.set, ys < z.2 := wall_below (auto wall_shape).2 hyst
  -- heights of the kept chords
  have hkept : ∀ x ∈ dropWalls L, ys < (Q.vtx x.1).2 := by
    intro x hx
    obtain ⟨hxL, hxw⟩ := mem_dropWalls.1 hx
    obtain ⟨hey, hyR, hyt, -⟩ := rec_facts hL hxL
    obtain ⟨hl, hr⟩ := hL.2.2.1 x hxL
    have hthird : ∀ {p : ℕ} {t : ℝ}, (C.sideWalk C.sideBeta).SideAttach
        ((recOf x).toSet M Q) p t → p ≠ 1 → p ≠ 3 → ys < (Q.vtx x.1).2 := by
      intro p t hA h1 h3
      rcases auto cut_cases C with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
      all_goals grind
    unfold WallRec at hxw
    by_cases hlw : x.2.1 = 1 ∨ x.2.1 = 3
    · have hrw : ¬ (x.2.2 = 1 ∨ x.2.2 = 3) := by omega
      rw [not_or] at hrw
      exact hthird hr hrw.1 hrw.2
    · rw [not_or] at hlw
      exact hthird hl hlw.1 hlw.2
  -- the level `yp`
  set Hs := (Finset.range (C.m + 1)).image (fun k => (C.vertex k).2) ∪
    ((dropWalls L).map fun x => (Q.vtx x.1).2).toFinset with hHs
  have hHne : Hs.Nonempty := ⟨(C.vertex 0).2, by grind⟩
  set yp := Hs.min' hHne with hyp
  have hyp_v : ∀ k, k ≤ C.m → yp ≤ (C.vertex k).2 := fun k hk =>
    auto Hs.min'_le
  have hyp_k : ∀ x ∈ dropWalls L, yp ≤ (Q.vtx x.1).2 := fun x hx =>
    Hs.min'_le _ (Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map_of_mem hx)))
  have hlt : ys < yp := by
    obtain ⟨h, hmem, e⟩ : ∃ h ∈ Hs, h = yp := ⟨yp, Hs.min'_mem hHne, rfl⟩
    rw [← e]
    rcases Finset.mem_union.1 hmem with h1 | h1
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h1
      exact hbelow _ (auto C.vertex_mem_set)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
      grind
  have hypt : yp ≤ C.top.2 := hyp_v _ C.topIdx_le
  have htR := C.top_snd_lt_radius
  have hysR' := abs_lt.1 hysR
  refine ⟨?_, ?_⟩
  · -- degrees
    refine degLe_drop (hM.sys F hFA hfin) hfin hsub hR hysR'.1.le hlt
      (fun z hz => C.dom_subset_box hz) ?_ ?_ ?_ hd
    · intro z h1 h2 h3 h4
      refine (C.mem_dom_iff).2 ⟨⟨by grind, by grind⟩, fun hz => ?_, fun hz => ?_⟩
      · grind [vertex_below]
      · have := (C.mem_slit_iff.1 hz).2.1
        linarith
    · rintro c ⟨x, hx, rfl⟩ z hz
      grind [recOf, hseg, CRec.toSet]
    · rintro c ⟨x, hx, rfl⟩ hc' z hz
      rw [(rec_facts hL hx).1 z hz]
      by_cases hw : WallRec x
      · grind
      · exact absurd ⟨x, auto mem_dropWalls.2, rfl⟩ hc'
  · -- weights
    set R := C.radius
    have h2R : 0 < 2 * R := by linarith
    refine semigranular_drop hM hFA hfin hsub (lo := 1 + (R - ys) / (2 * R))
      (hi := 3 + (ys + R) / (2 * R)) ?_ ?_ ?_ hγ
    · rintro k ⟨c, ⟨x, hx, rfl⟩, p, t, hA, rfl⟩
      by_cases hw : WallRec x
      · right
        obtain ⟨hey, hyR, hyt, -⟩ := rec_facts hL hx
        have ht1 := hA.2.2.1
        rcases auto cut_cases C with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨-, h⟩
        · have : (R - ys) / (2 * R) ≤ t := by rw [div_le_iff₀ h2R]; grind
          grind
        · have : t ≤ (ys + R) / (2 * R) := by rw [le_div_iff₀ h2R]; grind
          have := hA.2.1
          grind
        grind
      · left
        exact ⟨_, ⟨x, auto mem_dropWalls.2, rfl⟩, p, t, hA, rfl⟩
    · rintro k ⟨c, ⟨x, hx, rfl⟩, p, t, hA, rfl⟩
      obtain ⟨hey, hyR, hyt, -⟩ := rec_facts hL (mem_dropWalls.1 hx).1
      have hkR : (ys + R) / (2 * R) < 1 := by rw [div_lt_one h2R]; linarith
      have ht0 := hA.2.1
      rcases auto cut_cases C with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h6, -⟩
      · left
        have : t < (R - ys) / (2 * R) := by rw [lt_div_iff₀ h2R]; grind
        grind
      · right
        have : (ys + R) / (2 * R) < t := by rw [div_lt_iff₀ h2R]; grind
        grind
      · right
        have : (6 : ℝ) ≤ p := by exact_mod_cast h6
        linarith
    · intro p hp
      have h6 : (6 : ℝ) ≤ p := by exact_mod_cast hp.1
      have hkR : (ys + R) / (2 * R) < 1 := by rw [div_lt_one h2R]; linarith
      linarith

/-! ## Box transport (B3′) -/

/-- **Box transport of a chain chord list** (B3′ with the filter of finding M6).  For twin chains
of simple hosts and a valid chord list of `C` whose family has degree `≤ d` and is
`γ`-semigranular, the list without its wall-to-wall chords is valid for `C'`, and its family in
the model of `C'` has degree `≤ d` and is `2γ`-semigranular. -/
theorem boxTransport (h : Twin C C') (hP : C.P.Simple) (hP' : C'.P.Simple)
    (hL : C.model.ChordTriplesOK Q L)
    (hd : C.model.DegLe (C.model.famOf Q L) d)
    (hγ : C.model.Semigranular (C.model.famOf Q L) γ) :
    C'.model.ChordTriplesOK Q (dropWalls L) ∧
      C'.model.DegLe (C'.model.famOf Q (dropWalls L)) d ∧
      C'.model.Semigranular (C'.model.famOf Q (dropWalls L)) (2 * γ) := by
  obtain ⟨hd', hγ'⟩ := drop_ok hP hL hd hγ
  exact transport h hP hP' (h.inBand_dropWalls hL) (chordTriplesOK_dropWalls hL) hd' hγ'

/-- The chord triples of a valid normal form are a valid chord list. -/
theorem chordTriplesOK_of_isNF (hN : M.IsNF Q N) :
    M.ChordTriplesOK Q (N.chords.map fun r => (r.h, r.lp, r.rp)) := by
  obtain ⟨hfam, hinj, hatt, reg, -, -, -, -, -, hh, -⟩ := hN
  have hF := F_eq_famOf (M := M) (Q := Q) (L := N.chords.map fun r => (r.h, r.lp, r.rp))
    rfl
  have hget : ∀ i hi, N.chord i = N.chords[i] := fun i hi => by
    grind [NF.chord]
  refine ⟨by grind [Core.Model.famOf], ?_, ?_, ?_⟩
  · rw [map_map, List.nodup_iff_injective_get]
    intro i j e
    simp only [List.get_eq_getElem, getElem_map, Function.comp_apply] at e
    have hi := i.2; have hj := j.2
    simp only [length_map] at hi hj
    have := hinj i j hi hj (by rwa [hget i hi, hget j hj])
    omega
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_map.1 hx
    obtain_i_3
    have := hatt i hi
    rw [hget i hi] at this
    exact this
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_map.1 hx
    obtain_i_3
    have := hh i hi
    grind

/-- **Box transport of a normal form** (B3′, record form): the chord triples of a valid normal
form of `C` of degree `≤ d` that is `γ`-semigranular, without the wall-to-wall chords, are a
valid chord list of the twin chain `C'`, whose family has degree `≤ d` and is
`2γ`-semigranular. -/
theorem boxTransport_nf (h : Twin C C') (hP : C.P.Simple) (hP' : C'.P.Simple)
 (hN : C.model.IsNF Q N)
    (hd : C.model.DegLe (N.F C.model Q) d)
    (hγ : C.model.Semigranular (N.F C.model Q) γ) :
    C'.model.ChordTriplesOK Q (dropWalls (N.chords.map fun r => (r.h, r.lp, r.rp))) ∧
      C'.model.DegLe
        (C'.model.famOf Q (dropWalls (N.chords.map fun r => (r.h, r.lp, r.rp)))) d ∧
      C'.model.Semigranular
        (C'.model.famOf Q (dropWalls (N.chords.map fun r => (r.h, r.lp, r.rp)))) (2 * γ) := by
  have hF := F_eq_famOf (M := C.model) (Q := Q)
    (L := N.chords.map fun r => (r.h, r.lp, r.rp)) rfl
  grind [boxTransport, chordTriplesOK_of_isNF]
