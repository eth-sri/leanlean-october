module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseBaseSpec
public import Chazelle.Core.ShearInv

/-!
# Down phase, A1: `dropAug : DropAugSpec`

The assembly of `dropStmt`: setup, the bit, the chord pass (`Inv1`), the event pass (`Inv2`),
then the post: the kept list and the renumbered events in memory, and the math of
`DownPhaseBaseList` (`family_keepL`, `chordTriplesOK_keepL`, `dropE_perm`, `dropE_pairwise`).
-/

namespace Chazelle.Core.DownBase

open SortL

@[expose] public section

variable {m₀ m₁ : ℕ → ℕ} {li : Bool} {n B' X i a SE' t : ℕ} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ}

theorem tw_eq (L' : List (ℕ × ℕ × ℕ)) (i q : ℕ) (hq : q < 3) :
    tw L' (3 * i + q) = if q = 0 then (L'.getD i (0, 0, 0)).1
      else if q = 1 then (L'.getD i (0, 0, 0)).2.1 else (L'.getD i (0, 0, 0)).2.2 := by
  grind [tw]

theorem mem1_zero (m₀ : ℕ → ℕ) (li : Bool) (n : ℕ) (L : List (ℕ × ℕ × ℕ)) (B' X a : ℕ) :
    mem1 m₀ li n L B' X 0 a = m₀ a := by
  grind [mem1, rankF]

theorem mem1_low
    (h1 : a < B') (h2 : a < X) : mem1 m₀ li n L B' X i a = m₀ a := by
  grind [mem1]

theorem mem1_list
    (h1 : B' ≤ a) (h2 : a < B' + 3 * rankF (keepX li n) L i) :
    mem1 m₀ li n L B' X i a = tw (keepL li n L) (a - B') := by
  grind [mem1]

theorem mem2_low
    (h : a < SE') : mem2 m₁ li n L E SE' t a = m₁ a := by
  grind [mem2]

theorem mem2_in
    (h1 : SE' ≤ a) (h2 : a < SE' + (dropE li n L (E.take t)).length) :
    mem2 m₁ li n L E SE' t a = (dropE li n L (E.take t)).getD (a - SE') 0 := by
  grind [mem2]

set_option maxHeartbeats 16000000 in
/-- **A1: `DropAugSpec`.** -/
theorem dropAug : DropAugSpec := by
  refine ⟨dropStmt, 80, ?_⟩
  intro P W c hw hpre hcost
  obtain ⟨hG, hWn, hDA, hli, L, hlen, hBL, hCL, hok, hSEL, hperm, hsort⟩ := hpre
  simp only [rd, bandReg, bDown, Nat.reduceMul, Nat.reduceAdd] at hDA hli hlen hBL hCL hSEL hperm hsort hcost ⊢
  set K := L.length with hK
  set D := c.nreg 200000 with hD
  set B := c.nreg 200001 with hB
  set SE := c.nreg 200003 with hSE
  set A₀ := c.nreg ALLOC with hA₀
  have_hA_6
  set li := liBit c.nmem D with hlidef
  set E := seg c.nmem SE (2 * K) with hEdef
  have hEl : E.length = 2 * K := seg_length
  set X := A₀ + 3 * K with hX
  set SE' := A₀ + 5 * K with hSE'
  have_hQn
  -- setup
  obtain ⟨c₁, k₁, e₁, hk₁, s100, s101, s105, s104, s106, s103, s136, s004, s121, s122, s9999,
      s006, s110, s111, s117, s118, s119, sfr, sin, sm, srr, srm, so⟩ :=
    auto dSetup_exec (P := P) c hw rfl rfl
  -- the bit
  obtain ⟨c₂, k₂, e₂, hk₂, b103, bfr, bm, brr, brm, bo⟩ :=
    auto dBit_exec (P := P) c₁ e₁.wb_right
  have hI₁ : Inv1 c.nmem li P.n L B A₀ X c₂ c₂ :=
    { i_le := by grind
      rK := by grind
      r111 := by grind
      r117 := by grind
      r118 := by
        grind [rankF]
      r119 := by
        grind [rankF]
      r100 := by grind
      r101 := by grind
      r103 := by grind
      r104 := by grind
      fr := by omega
      rr := rfl
      rm := rfl
      out := rfl
      mem := (by grind [mem1_zero]) }
  obtain ⟨c₃, k₃, e₃, hw₃, hI₃, h3i, hk₃⟩ := auto dLoop1_exec (P := P) hCL _ rfl
    _ e₂.wb_right
  -- between the passes
  obtain ⟨c₄, k₄, e₄, hk₄, m005, m130, m131, m134, mfr, mm, mrr, mrm, mo⟩ :=
    dMid_exec (P := P) c₃ hw₃
  -- registers of `c₃` outside the chord-pass scratch
  have g3 : agreesOn r c₃ c₁, (r < 200110 ∨ 200120 < r) → r ≠ 200103 :=
    fun r hr h103 => by rw [hI₃.fr r hr, bfr r h103]
  set m₁ := mem1 c.nmem li P.n L A₀ X K with hm₁
  have hI₂ : Inv2 m₁ li P.n L E SE X SE' c₄ c₄ :=
    { t_le := by omega
      r136 := by
        grind
      r131 := by
        grind
      r134 := by
        grind [dropE]
      r121 := by
        grind
      r100 := by grind
      r101 := by grind
      fr := by omega
      rr := rfl
      rm := rfl
      out := rfl
      mem := fun a => by
        rw [mm, hI₃.mem, h3i, m130]
        unfold mem2
        grind [dropE] }
  have hrk : rankF (keepX li P.n) L K ≤ K := rankF_le _ _ _
  obtain ⟨c₅, k₅, e₅, hw₅, hI₅, h5t, hk₅⟩ := auto dLoop2_exec (P := P) (m₁ := m₁)
    (fun t ht => by
      rw [hm₁]; unfold mem1
      rwd [ite_eq_right, ite_eq_right]
      exact auto BuildRam.seg_getD rfl)
    _
    (fun c' hc' => by
      rw [hm₁]; unfold mem1
      rwd [ite_eq_right, ite_eq_left, Nat.add_sub_cancel_left])
    _ hEl hperm _ e₄.wb_right hI₂ m130
  -- the final configuration
  have g5 := hI₅.fr
  have g51 : agreesOn r c₅ c₁, (r < 200110 ∨ 200135 < r) → r ≠ 200005 → r ≠ 200103 := by grind
  have f004 : c₅.nreg 200004 = A₀ := by
    grind
  have f006 : c₅.nreg 200006 = SE' := by
    grind
  set L' := keepL li P.n L with hL'
  have hL'len : L'.length = rankF (keepX li P.n) L K := (rankF_length _ _).symm
  have hmem5 : ∀ a, c₅.nmem a = mem2 m₁ li P.n L E SE' E.length a := fun a => by
    rw [hI₅.mem, h5t]
  have hdlen : (dropE li P.n L E).length = 2 * L'.length := by
    have := (dropE_perm (li := li) (n := P.n) hperm).length_eq
    grind
  have hCL' : ChordListAt c₅.nmem A₀ L' := by
    intro i hi
    have hm : ∀ q, q < 3 → c₅.nmem (A₀ + 3 * i + q) = tw L' (3 * i + q) := fun q hq => by
      rwd [hmem5, mem2_low, hm₁, mem1_list,
        show A₀ + 3 * i + q - A₀ = 3 * i + q by omega]
    refine_script
    · have := auto hm 0
      rw [Nat.add_zero, Nat.add_zero] at this
      rwd [this, show 3 * i = 3 * i + 0 from rfl, tw_eq]
      rfl
    · rwd [hm, tw_eq]
      rfl
    · rwd [hm, tw_eq]
      rfl
  have hseg : seg c₅.nmem SE' (2 * L'.length) = dropE li P.n L E := by
    apply List.ext_getElem
    · grind [seg]
    · intro u h1 h2
      simp only [seg, List.getElem_map, List.getElem_range]
      rw [hmem5, auto mem2_in, List.take_length, List.getD_eq_getElem?_getD,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem h2, Option.getD_some]
  -- the math
  have_hQ
  have hfam := family_keepL hQ ((goodShear_epsOf hG.2).2.1) (show li = true ↔ P.sheared.LeftInside by
      grind) hok
  rw [hQn] at hfam
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, ?_, fun L₂ hlen₂ hL₂ => ?_, ?_⟩
  · omega
  · obtain rfl := BuildNF.chordListAt_unique hCL hL₂ (hlen.symm.trans hlen₂)
    rw [hQn]
    refine ⟨by grind, ?_, by grind, by
        rwd [g5, m005, hI₃.r118, h3i, hL'len], ?_, ?_, by grind,
      hfam, chordTriplesOK_keepL hok, dropE_perm hperm, auto dropE_pairwise⟩
    all_goals grind
  · refine_r_2
    · grind
    · rw [hI₅.rr, mrr, hI₃.rr, brr, srr]
    · rw [hmem5, auto mem2_low, hm₁, auto mem1_low]
    · rw [hI₅.rm, mrm, hI₃.rm, brm, srm]
    · rw [hI₅.out, mo, hI₃.out, bo, so]
    all_goals grind
