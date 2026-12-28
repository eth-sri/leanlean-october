module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvXCtx

/-!
# Down phase, extraction (D6): the buckets of the kept ends

The splice bucket `DrvR.keyBkt Q N x` of a position `x` on the closure of arc `j` of
`N = buildNF I Q L E` (`OnArcKey`) is computed from three comparisons with the ends of arc `j`
(`keyBkt_eq`, formula `bktF`):

* at the start of arc `j`: `2 j + 1`;
* at its end (the start of arc `j + 1 mod A`): `2 ((j + 1) mod A) + 1`;
* strictly inside, after the start: `2 j + 2`; strictly inside, before the start (the last arc,
  wrapping): `0`.

This uses that the arcs of `buildNF` are the gaps of the sorted event list in order (S-M1): their
start keys increase strictly (`key_s_strict`), each ends where the next one starts (`key_e_next`),
and no arc start lies inside an arc (arcs are cut-free).  The comparisons of keys of interior walk
positions are those of their edges and of the heights of their vertices (`key_lt_iff`,
`key_eq_iff`: `PosLt`, `PosEq`).
-/

namespace Chazelle.Core.DrvX

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open BuildNF (wposOf buildNF evs evOf)
open DrvR (keyBkt OnArcKey ivB)

variable {m i i' j j' a b A c : ℕ} {x y : WPos}

variable {M : Model} {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

/-! ## The gaps of the event list -/

/-- The key of the event at index `i`. -/
noncomputable def kE (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (i : ℕ) : ℝ :=
  M.key Q (wposOf L (E.getD i 0))

theorem kap_evs' (hm : m < E.length) :
    BuildSort.kap (evs M Q L E) m = kE M Q L E m := by
  have_hm_3
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  split_ifs <;> rfl

theorem kE_mono' (hsort : E.Pairwise (M.codeLe Q L)) (hii : i ≤ i')
    (hi' : i' < E.length) : kE M Q L E i ≤ kE M Q L E i' := by
  rcases Nat.eq_or_lt_of_le hii with rfl | hlt
  · grind
  · have h := auto List.pairwise_iff_getElem.1 hsort i i'
    grind [kE, Core.Model.codeLe]

/-- The start index of gap `j`. -/
noncomputable def gsX (M : Model) (Q : Polygon) (L : List (ℕ × ℕ × ℕ)) (E : List ℕ) (j : ℕ) : ℕ :=
  (M.gapStarts Q L E).getD j 0

theorem mem_gapStarts' : m ∈ M.gapStarts Q L E ↔ m < E.length ∧
    (m + 1 = E.length ∨ BuildSort.kap (evs M Q L E) m < BuildSort.kap (evs M Q L E) (m + 1)) := by
  unfold Core.Model.gapStarts; simp

section
variable (hj : j < (M.gapStarts Q L E).length)
include hj

theorem gsX_eq :
    gsX M Q L E j = (M.gapStarts Q L E)[j] := by
  grind [gsX]

theorem gsX_mem :
    gsX M Q L E j ∈ M.gapStarts Q L E := by
  grind [gsX]

theorem gsX_lt_len : gsX M Q L E j < E.length :=
  (mem_gapStarts'.1 (gsX_mem hj)).1

end

theorem gsX_lt (hjj : j < j') (hj' : j' < (M.gapStarts Q L E).length) :
    gsX M Q L E j < gsX M Q L E j' := by
  have hj : j < (M.gapStarts Q L E).length := by omega
  rw [gsX_eq hj, gsX_eq hj']
  exact auto List.pairwise_iff_getElem.1 (List.Pairwise.filter _ List.pairwise_lt_range) j j'

/-- Every gap start is some `gsX k`. -/
theorem gsX_of_mem (hm : m ∈ M.gapStarts Q L E) :
    ∃ k, k < (M.gapStarts Q L E).length ∧ gsX M Q L E k = m := by
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 hm
  exact ⟨k, hk, by grind [gsX]⟩

/-- **The keys are constant between consecutive gap starts.** -/
theorem kE_const (hsort : E.Pairwise (M.codeLe Q L)) (hab : a ≤ b) (hb : b < E.length)
    (hno : ∀ m, a ≤ m → m < b → m ∉ M.gapStarts Q L E) : kE M Q L E a = kE M Q L E b := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [auto ih]
    have hnm := hno b hab (by omega)
    rw [mem_gapStarts'] at hnm
    push Not at hnm
    obtain ⟨-, hk⟩ := auto hnm
    rw [kap_evs' hb, auto kap_evs'] at hk
    exact le_antisymm (auto kE_mono') hk

theorem gsX_last (hE : 0 < E.length) :
    0 < (M.gapStarts Q L E).length ∧
      gsX M Q L E ((M.gapStarts Q L E).length - 1) = E.length - 1 := by
  have hmem : E.length - 1 ∈ M.gapStarts Q L E := auto mem_gapStarts'.2
  obtain ⟨j₀, hj₀⟩ := gsX_of_mem hmem
  refine ⟨by omega, ?_⟩
  by_contra hne
  have h1 := auto gsX_lt (M := M) (Q := Q) (L := L) (E := E) (show j₀ < (M.gapStarts Q L E).length - 1 by
      grind)
  have h2 := auto gsX_lt_len (M := M) (Q := Q) (L := L) (E := E)
    (j := (M.gapStarts Q L E).length - 1)
  omega

/-! ## The arcs of `buildNF` -/

section arcs

variable (hK : 0 < L.length) (hsort : E.Pairwise (M.codeLe Q L))
  (hE : E.length = 2 * L.length)
include hK hsort hE

omit hK hsort hE in
theorem arcsLen (hK : 0 < L.length) (_hsort : E.Pairwise (M.codeLe Q L))
    (_hE : E.length = 2 * L.length) : (buildNF M Q L E).arcs.length = (M.gapStarts Q L E).length := by
  rw [DownDrv.buildNF_arcs hK, List.length_map]

omit hK hsort hE in
theorem keyS (hK : 0 < L.length) (_hsort : E.Pairwise (M.codeLe Q L))
    (_hE : E.length = 2 * L.length) (hj : j < (M.gapStarts Q L E).length) :
    M.key Q ((buildNF M Q L E).arc j).s = kE M Q L E (gsX M Q L E j) := by
  unfold NF.arc; rw [DownDrv.buildNF_arc hK hj]; rfl

omit hK hsort hE in
theorem keyE (hK : 0 < L.length) (_hsort : E.Pairwise (M.codeLe Q L))
    (_hE : E.length = 2 * L.length) (hj : j < (M.gapStarts Q L E).length) :
    M.key Q ((buildNF M Q L E).arc j).e = kE M Q L E ((gsX M Q L E j + 1) % E.length) := by
  unfold NF.arc; rw [DownDrv.buildNF_arc hK hj]; rfl

/-- **The start keys of the arcs increase strictly.** -/
theorem key_s_strict (hjj : j < j') (hj' : j' < (buildNF M Q L E).arcs.length) :
    M.key Q ((buildNF M Q L E).arc j).s < M.key Q ((buildNF M Q L E).arc j').s := by
  rw [auto arcsLen] at hj'
  rwd [keyS, auto keyS]
  have hlt := gsX_lt hjj hj'
  have hj'len := gsX_lt_len hj'
  rcases (mem_gapStarts'.1 (gsX_mem
    (show j < (M.gapStarts Q L E).length by omega))).2 with h | h
  · omega
  · rwd [kap_evs', kap_evs'] at h
    exact lt_of_lt_of_le h (auto kE_mono')

/-- **Each arc ends where the next one starts.** -/
theorem key_e_next (hj : j < (buildNF M Q L E).arcs.length) :
    M.key Q ((buildNF M Q L E).arc j).e =
      M.key Q ((buildNF M Q L E).arc ((j + 1) % (buildNF M Q L E).arcs.length)).s := by
  rw [auto arcsLen] at hj ⊢
  have hE0 : 0 < E.length := by omega
  obtain ⟨hA, hlast⟩ := gsX_last (M := M) (Q := Q) (L := L) hE0
  rw [auto keyE, keyS hK hsort hE (Nat.mod_lt _ hA)]
  by_cases hj1 : j + 1 < (M.gapStarts Q L E).length
  · rw [Nat.mod_eq_of_lt hj1]
    have h1 := gsX_lt (show j < j + 1 by omega) hj1
    have h2 := gsX_lt_len hj1
    rwd [Nat.mod_eq_of_lt]
    refine kE_const hsort (by omega) h2 fun m hm1 hm2 hmem => ?_
    obtain ⟨k, hk, hke⟩ := gsX_of_mem hmem
    rcases Nat.lt_or_ge k (j + 1) with hk' | hk'
    · rcases Nat.lt_or_ge k j with hk'' | hk''
      · have := gsX_lt hk'' hj; omega
      grind
    · rcases Nat.lt_or_ge (j + 1) k with hk'' | hk''
      · have := gsX_lt hk'' hk; omega
      grind
  · have hjl : j = (M.gapStarts Q L E).length - 1 := by omega
    rw [show j + 1 = (M.gapStarts Q L E).length by omega, Nat.mod_self, hjl, hlast,
      Nat.sub_add_cancel hE0, Nat.mod_self]
    have h0 := gsX_lt_len hA
    refine kE_const hsort (Nat.zero_le _) h0 fun m hm1 hm2 hmem => ?_
    obtain ⟨k, hk, hke⟩ := gsX_of_mem hmem
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · omega
    · have := gsX_lt hk0 hk; omega

end arcs

/-! ## Counting the arc starts below a key -/

theorem filter_range_length {p : ℕ → Bool} (hc : c ≤ A)
    (hp : ∀ j, j < A → (p j = true ↔ j < c)) : ((List.range A).filter p).length = c := by
  induction A generalizing c with
  | zero => grind
  | succ A ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.lt_or_ge A c with h | h
    · have h1 := ih le_rfl (by grind)
      grind
    grind

open Classical in
/-- **The bucket of a position on the closure of an arc** of `N`. -/
theorem keyBkt_eq {N : NF} (hA : N.arcs.length = A)
    (hinc : ∀ j j', j < j' → j' < A →
      Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q (N.arc j').s)
    (hnext : ∀ j, j < A →
      Q.interiorModel.key Q (N.arc j).e = Q.interiorModel.key Q (N.arc ((j + 1) % A)).s)
    (hfree : ∀ j j', j < A → j' < A → ¬ sideInArc (Q.interiorModel.key Q (N.arc j).s)
      (Q.interiorModel.key Q (N.arc j).e) (Q.interiorModel.key Q (N.arc j').s))
 (hj : j < A) (hon : OnArcKey Q N j x) :
    keyBkt Q N x = bktF A j
      (Q.interiorModel.key Q x = Q.interiorModel.key Q (N.arc j).s)
      (Q.interiorModel.key Q x = Q.interiorModel.key Q (N.arc j).e)
      (Q.interiorModel.key Q (N.arc j).s < Q.interiorModel.key Q x) := by
  set ks : ℕ → ℝ := fun j => Q.interiorModel.key Q (N.arc j).s with hks
  set ke : ℕ → ℝ := fun j => Q.interiorModel.key Q (N.arc j).e with hke
  set kx := Q.interiorModel.key Q x with hkx
  have hcount : ∀ c, c ≤ A → (∀ j', j' < A → (ks j' < kx ↔ j' < c)) →
      ((List.range N.arcs.length).filter fun j' =>
        decide (Q.interiorModel.key Q (N.arc j').s < kx)).length = c := by
    intro c hc h
    rw [hA]
    exact filter_range_length hc fun j' hj' => by simp only [decide_eq_true_eq]; exact h j' hj'
  have hbelow : ∀ c, c < A → ∀ j', j' < A → (ks j' < ks c ↔ j' < c) := by
    intro c hc j' hj'
    constructor
    · intro h; by_contra h'
      rcases (Nat.le_of_not_lt h').lt_or_eq with h'' | rfl
      all_goals grind
    grind
  unfold keyBkt bktF
  by_cases hS : kx = ks j
  · rw [ite_eq_left hS, hcount j hj.le fun j' hj' => by rw [hS]; exact hbelow j hj j' hj',
      auto ite_eq_left]
  · rw [ite_eq_right hS]
    by_cases hE : kx = ke j
    · have hj2 : (j + 1) % A < A := auto Nat.mod_lt
      rw [ite_eq_left hE, hcount _ hj2.le fun j' hj' => by rw [show kx = ks ((j + 1) % A) by grind]; exact hbelow _ hj2 j' hj',
        auto ite_eq_left]
    · rw [ite_eq_right hE]
      have hin : sideInArc (ks j) (ke j) kx := by
        grind [OnArcKey]
      rw [auto ite_eq_right]
      by_cases hG : ks j < kx
      · rw [ite_eq_left hG, hcount (j + 1) (by omega) fun j' hj' => ?_]
        · ring
        · constructor
          all_goals grind [sideInArc]
      · have hlt : kx < ks j := by grind
        rw [ite_eq_right hG, hcount 0 (Nat.zero_le _) fun j' hj' => ?_]
        grind [sideInArc]

/-! ## Comparing keys of interior positions -/

section keys

variable {li : Bool} (hli : li = true ↔ Q.LeftInside) (hdh : Q.DistinctHeights)
  (hn : 2 ≤ Q.n)
include hli hdh hn

section
variable (hx1 : 1 ≤ x.hgt)
include hx1

/-- The parameter of an interior position at a vertex height. -/
theorem param_eq (hq : x.edge < Q.n) :
    Q.interiorModel.param Q x = ((Q.vtx (x.hgt - 1)).2 - (Q.vtx (ivB li Q.n x.edge)).2) /
      ((Q.vtx (ivB li Q.n ((x.edge + 1) % Q.n))).2 - (Q.vtx (ivB li Q.n x.edge)).2) := by
  have hq1 : (x.edge + 1) % Q.n < Q.n := auto Nat.mod_lt
  grind [Model.wa, Polygon.n, Polygon.interiorModel, Model.wb, ivB, Polygon.vtx, Model.param, Polygon.interiorWalk]

/-- On one walk edge, the parameter order is the height order (reversed on a descending edge). -/
theorem param_lt_iff (hy1 : 1 ≤ y.hgt) (hxy : x.edge = y.edge)
    (hq : x.edge < Q.n) (ha : x.hgt - 1 < Q.n) (hb : y.hgt - 1 < Q.n) (hab : x.hgt ≠ y.hgt) :
    Q.interiorModel.param Q x < Q.interiorModel.param Q y ↔
      (EdgeUp Q li x.edge ↔ (Q.vtx (x.hgt - 1)).2 < (Q.vtx (y.hgt - 1)).2) := by
  have hq1 : (x.edge + 1) % Q.n < Q.n := Nat.mod_lt _ (by omega)
  rw [param_eq hli hdh hn hx1 hq, param_eq hli hdh hn hy1 (hxy ▸ hq), ← hxy]
  have hd : (Q.vtx (ivB li Q.n x.edge)).2 ≠ (Q.vtx (ivB li Q.n ((x.edge + 1) % Q.n))).2 := by
    refine hdh _ _ (DownMath.ivB_lt li hq) (DownMath.ivB_lt li hq1) fun h' => ?_
    have := DownMath.ivB_inj li hq hq1 h'
    by_cases h1 : x.edge + 1 < Q.n
    · rw_mod_eq_of_lt
    · rw [show x.edge + 1 = Q.n by omega, Nat.mod_self] at this; omega
  have hab' := hdh _ _ ha hb (by omega)
  unfold EdgeUp
  rcases lt_or_gt_of_ne hd with hup | hdown
  · rw [div_lt_div_iff_of_pos_right (by linarith)]
    grind
  · rw [div_lt_div_right_of_neg (by linarith)]
    grind

end

set_option hygiene false

local macro "have_hxn" : tactic => `(tactic| (
    have hxn : x.hgt - 1 < Q.n := by have := hx.2.2; omega
    have hyn : y.hgt - 1 < Q.n := by have := hy.2.2; omega))

section
variable (hx : Q.interiorModel.ProperPos Q Q.n x) (hy : Q.interiorModel.ProperPos Q Q.n y)
  (hx1 : 1 ≤ x.hgt) (hy1 : 1 ≤ y.hgt) (hxe : x.edge < Q.n)
include hx hy hx1 hy1 hxe

/-- **Key order of interior positions** by edges and heights. -/
theorem key_lt_iff :
    Q.interiorModel.key Q x < Q.interiorModel.key Q y ↔ PosLt Q li x y := by
  have_hxn
  have hpx := hx.1
  have hpx1 := hx.2.1
  have hpy := hy.1
  have hpy1 := hy.2.1
  rw [show Q.interiorModel.key Q x = x.edge + Q.interiorModel.param Q x from rfl, show Q.interiorModel.key Q y = y.edge + Q.interiorModel.param Q y from rfl]
  unfold PosLt
  constructor
  · intro h
    rcases Nat.lt_or_ge x.edge y.edge with h1 | h1
    · omega
    · rcases h1.lt_or_eq with h2 | h2
      · exfalso
        have : (y.edge : ℝ) + 1 ≤ x.edge := by exact_mod_cast h2
        linarith
      · right
        have he := h2.symm
        have hne : x.hgt ≠ y.hgt := by
          grind [Model.param]
        refine ⟨he, hne, ?_⟩
        rw [he] at h
        exact (param_lt_iff hli hdh hn hx1 hy1 he hxe hxn hyn hne).1 (by linarith)
  · rintro (h | ⟨h1, h2, h3⟩)
    · have_x
      linarith
    · have := (param_lt_iff hli hdh hn hx1 hy1 h1 hxe hxn hyn h2).2 h3
      grind

/-- **Key equality of interior positions**: equal edges and heights. -/
theorem key_eq_iff
    (hye : y.edge < Q.n) :
    Q.interiorModel.key Q x = Q.interiorModel.key Q y ↔ PosEq x y := by
  constructor
  · intro h
    have h1 : ¬ PosLt Q li x y := fun h' =>
      absurd h ((key_lt_iff hli hdh hn hx hy hx1 hy1 hxe).2 h').ne
    have h2 : ¬ PosLt Q li y x := fun h' =>
      absurd h.symm ((key_lt_iff hli hdh hn hy hx hy1 hx1 hye).2 h').ne
    unfold PosLt at h1 h2
    have he : x.edge = y.edge := by
      omega
    refine ⟨he, ?_⟩
    by_contra hh
    have_hxn
    have hd := hdh _ _ hxn hyn (by omega)
    grind
  · rintro ⟨he⟩
    have : x = y := by cases x; cases y; simp_all
    grind
