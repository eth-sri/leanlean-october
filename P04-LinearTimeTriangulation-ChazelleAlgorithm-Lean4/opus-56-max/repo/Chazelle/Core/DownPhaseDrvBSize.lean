module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBArc
public import Chazelle.Core.FactsArcs
public import Chazelle.Core.DownPhaseDrvCount

/-!
# Down-phase base (D9): sizes of the regions

The base case costs a constant per region when the regions are small (`λ < 16`, or `n < n₀`):
a region of an interior family of degree `≤ D` and weight `≤ γ` has

* at most `D + 1` arcs (`arcs_length_le`, `ArcsPerRegionSpec`);
* a host of at most `(D + 1) γ + 2 D` points (`regPts_length_le`: `nk ≤ #inner vertices + 2 deg`,
  `DownDrv.nk_le`, and an arc has at most its weight of inner vertices, `vertsIn_le_arcWt`);
* at most `γ + 2` walk edges per arc (`arcCnt_le`).

For `K = 0` the whole walk is one arc of weight `n`, so `n ≤ γ` (`n_le_of_empty`).
-/

namespace Chazelle.Core.DrvB

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc)
open BuildNF (wposOf)
open DrvR (regHost walkItems)

/-! ## Inner vertices and weights -/

variable {r m γ j : ℕ}

/-- **An interval has at most its weight of inner walk vertices** (interior model: every edge is
counted). -/
theorem vertsIn_le_arcWt (Q : Polygon) (a b : ℝ) :
    (WalkAx.vertsIn Q.interiorModel a b).ncard ≤ Q.interiorModel.arcWt a b := by
  refine Set.ncard_le_ncard ?_ ((Set.finite_lt_nat _).subset fun p hp => hp.1)
  rintro p ⟨hp, hin⟩
  refine ⟨hp, trivial, ?_⟩
  obtain ⟨t⟩ := ((cyc_open hin).and
    (Ioo_mem_nhdsGT (show 0 < 1 by norm_num))).exists
  grind

/-- **An arc weighs at most the weight of its region.** -/
theorem arcWt_le_weight {Q : Polygon} (hQ : Q.Simple) {S : Set (Set Point)}
    (hFam : Q.interiorModel.ChordFamily Q S) {R : Set Point}
    (hR : R ∈ Q.interiorModel.regions S) {a b : ℝ} (harc : Q.interiorModel.IsArc S R a b) :
    Q.interiorModel.arcWt a b ≤ Q.interiorModel.weight S R := by
  apply le_csSup ((((arcsPerRegion Q.interiorModel Q S (auto Or.inr) hFam R hR).1).image _).bddAbove)
  exact ⟨(a, b), harc, rfl⟩

/-! ## The arcs of a region of `buildNF` -/

variable {Q : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point} {li : Bool}

theorem region_arcs_nodup (r : ℕ) :
    ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs.Nodup := by
  unfold NF.region
  by_cases hr : r < L.length + 1
  · rw [List.getD_eq_getElem?_getD]
    simp only [BuildNF.buildNF, List.getElem?_map, List.getElem?_range hr, Option.map_some,
      Option.getD_some]
    exact List.nodup_range.filter _
  grind [BuildNF.buildNF]

set_option hygiene false

local macro "obtain_hjA" : tactic => `(tactic| (
    obtain ⟨hjA, hjr⟩ := (B.hregs.2.2.1.2.2.2 r hr j).1 hj))

/-- **A region has at most `deg + 1` arcs.** -/
theorem arcs_length_le (B : BaseCtx Q L E reg li)
    (hr : r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions) :
    ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs.length ≤
      Q.interiorModel.deg ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q)
        (reg r) + 1 := by
  set N := BuildNF.buildNF Q.interiorModel Q L E with hN
  set S := N.F Q.interiorModel Q with hS
  obtain ⟨hfin, hcard⟩ := arcsPerRegion Q.interiorModel Q S (Or.inr ⟨Q, B.hQ, rfl⟩) B.fam _ (B.hregs.1.1 r hr)
  set f : ℕ → ℝ × ℝ := fun j => (Q.interiorModel.key Q (N.arc j).s,
    Q.interiorModel.key Q (N.arc j).e) with hf
  have hmem : ∀ j ∈ (N.region r).arcs, f j ∈ {ab : ℝ × ℝ | Q.interiorModel.IsArc S (reg r) ab.1 ab.2} := by
    intro j hj
    obtain_hjA
    have := (B.hregs.2.2.1.1 j hjA).2
    grind
  have h3 := Set.ncard_le_ncard (show (((N.region r).arcs.toFinset.image f : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆
      {ab : ℝ × ℝ | Q.interiorModel.IsArc S (reg r) ab.1 ab.2} by
      intro ab hab
      simp only [Finset.coe_image, List.coe_toFinset, Set.mem_image, mem_ofPred_eq] at hab
      grind) hfin
  rw [Set.ncard_coe_finset, show ((N.region r).arcs.toFinset.image f).card = (N.region r).arcs.length by
      rw [Finset.card_image_of_injOn fun j hj j' hj' h => (show Set.InjOn f {j | j ∈ (N.region r).arcs} by
          intro j hj j' hj' he
          obtain_hjA
          obtain ⟨hjA', hjr'⟩ := (B.hregs.2.2.1.2.2.2 r hr j').1 hj'
          exact auto B.hregs.2.2.1.2.1 j j' hjA hjA' (hjr.trans hjr'.symm)) (by simpa using hj)
        (by simpa using hj') h, List.toFinset_card_of_nodup (region_arcs_nodup r)]] at h3
  omega

/-- A union of a finite family of sets of bounded size. -/
theorem ncard_biUnion_le_mul {α β : Type*} {T : Set α} (hT : T.Finite) (f : α → Set β)
    (hf : ∀ x ∈ T, (f x).ncard ≤ m) (hfin : ∀ x ∈ T, (f x).Finite) :
    (⋃ x ∈ T, f x).ncard ≤ m * T.ncard := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert c T hcT hT ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem hcT hT]
    refine (Set.ncard_union_le _ _).trans ?_
    grind

section
variable (B : BaseCtx Q L E reg li) (hr : r < (BuildNF.buildNF Q.interiorModel Q L E).nRegions)
  (hwt : Q.interiorModel.Semigranular ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) γ)
include B hr hwt

/-- **A region has at most `(deg + 1) γ + 2 deg` host points.** -/
theorem regPts_length_le :
    (regPts li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r).length ≤
      (Q.interiorModel.deg ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q)
          (reg r) + 1) * γ +
        2 * Q.interiorModel.deg ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q)
          (reg r) := by
  have hR := B.hregs.1.1 r hr
  obtain ⟨-, -, -, hlen, -⟩ := DownMath.walk_rep (B.rc hr) B.hli
  rw [show (regPts li Q.n (BuildNF.buildNF Q.interiorModel Q L E) r).length =
      DownHost.nk Q.interiorModel
        ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) by
      unfold regPts
      rw [wlist_length, DownMath.regHost_pts]
      grind]
  have hnk := DownDrv.nk_le (walkAx_interiorModel B.hQ) B.fam.2.1 B.fam.1 (reg r)
  obtain ⟨hfin, hcard⟩ := arcsPerRegion Q.interiorModel Q _ (Or.inr ⟨Q, B.hQ, rfl⟩) B.fam _ hR
  have hv := (Set.ncard_le_ncard (show DownDrv.vtxIdx Q.interiorModel
      ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) ⊆
      ⋃ ab ∈ {ab : ℝ × ℝ | Q.interiorModel.IsArc
          ((BuildNF.buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) ab.1 ab.2},
        WalkAx.vertsIn Q.interiorModel ab.1 ab.2 by
      rintro k ⟨hk, a, b, harc, hin⟩
      exact Set.mem_iUnion₂.2 ⟨(a, b), harc, hk, hin⟩) (Set.Finite.biUnion hfin fun _ _ =>
      (Set.finite_lt_nat _).subset fun p hp => hp.1)).trans
    (ncard_biUnion_le_mul hfin _
      (fun ab hab => (vertsIn_le_arcWt Q _ _).trans ((arcWt_le_weight B.hQ B.fam hR hab).trans
        (hwt _ hR)))
      fun _ _ => (Set.finite_lt_nat _).subset fun p hp => hp.1)
  have hmul := Nat.mul_le_mul_left γ hcard
  grind

/-- **An arc of a region has at most its weight plus two walk edges.** -/
theorem arcCnt_le
    (hj : j ∈ ((BuildNF.buildNF Q.interiorModel Q L E).region r).arcs) :
    arcCnt Q.n ((BuildNF.buildNF Q.interiorModel Q L E).arc j) ≤ γ + 2 := by
  have hR := B.hregs.1.1 r hr
  obtain_hjA
  have harc := (B.hregs.2.2.1.1 j hjA).2
  rw [hjr] at harc
  have hbound := (vertsIn_le_arcWt Q _ _).trans ((arcWt_le_weight B.hQ B.fam hR harc).trans
    (hwt _ hR))
  have_hE
  have_hA_5
  obtain ⟨sn, s0, s1⟩ := evPos_ok B (DrvD.gs_lt_len hjA')
  obtain ⟨en, e0, e1⟩ := evPos_ok B (Nat.mod_lt (DrvD.gs Q.interiorModel Q L E j + 1) hE)
  rw [← DrvD.arc_s B.hK hjA'] at sn s0 s1
  rw [← DrvD.arc_e B.hK hjA'] at en e0 e1
  generalize hsg : ((BuildNF.buildNF Q.interiorModel Q L E).arc j).s = s at *
  generalize heg : ((BuildNF.buildNF Q.interiorModel Q L E).arc j).e = e at *
  have ka : Q.interiorModel.key Q s = s.edge + Q.interiorModel.param Q s := rfl
  have kb : Q.interiorModel.key Q e = e.edge + Q.interiorModel.param Q e := rfl
  have hn : Q.interiorModel.W.n = Q.n := DownMath.walk_n Q
  unfold arcCnt
  rw [hsg, heg]
  by_cases hlt : j + 1 < (Q.interiorModel.gapStarts Q L E).length
  · have hk := DrvD.key_s_lt_e B.hK hE hlt
    rw [hsg, heg] at hk
    have hse : s.edge ≤ e.edge := by
      have : (s.edge : ℝ) < e.edge + 1 := by linarith
      have : s.edge < e.edge + 1 := by exact_mod_cast this
      omega
    rwd [show e.edge + Q.n - s.edge = (e.edge - s.edge) + Q.n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt]
    have := Set.ncard_le_ncard (show ((Finset.Ioo s.edge e.edge : Finset ℕ) : Set ℕ) ⊆
        WalkAx.vertsIn Q.interiorModel (Q.interiorModel.key Q s)
          (Q.interiorModel.key Q e) by
        intro v hv
        simp only [Finset.coe_Ioo, Set.mem_Ioo] at hv
        refine ⟨by omega, ?_⟩
        unfold sideInArc; rw [ite_eq_left hk]
        have h1 : (s.edge : ℝ) + 1 ≤ v := by exact_mod_cast hv.1
        have h2 : (v : ℝ) + 1 ≤ e.edge := by exact_mod_cast hv.2
        grind) ((Set.finite_lt_nat _).subset fun p hp => hp.1)
    rw [Set.ncard_coe_finset, Nat.card_Ioo] at this
    omega
  · have hjl : j = (Q.interiorModel.gapStarts Q L E).length - 1 := by omega
    have hks := DrvD.key_s_last (M := Q.interiorModel) (Q := Q) B.hK hE
    have hke := DrvD.key_e_last (M := Q.interiorModel) (Q := Q) B.hK hE
    rw [← hjl, hsg] at hks
    rw [← hjl, heg] at hke
    have hge : Q.interiorModel.key Q e ≤ Q.interiorModel.key Q s := by
      rw [hks, hke]; exact auto DrvD.kE_mono B.hsort (Nat.zero_le _)
    have hne := last_arc_edges B
    rw [hA, ← hjl, hsg, heg] at hne
    have_hse
    rwd [Nat.mod_eq_of_lt]
    have := Set.ncard_le_ncard (show ((Finset.Ioo s.edge Q.n ∪ Finset.Ico 0 e.edge : Finset ℕ) : Set ℕ) ⊆
        WalkAx.vertsIn Q.interiorModel (Q.interiorModel.key Q s)
          (Q.interiorModel.key Q e) by
        intro v hv
        simp only [Finset.coe_union, Finset.coe_Ioo, Finset.coe_Ico, Set.mem_union, Set.mem_Ioo,
          Set.mem_Ico] at hv
        refine ⟨by omega, ?_⟩
        unfold sideInArc; rw [ite_eq_right (not_lt.2 hge)]
        rcases hv with hv | hv
        · left
          have h1 : (s.edge : ℝ) + 1 ≤ v := by exact_mod_cast hv.1
          linarith
        · right
          have h2 : (v : ℝ) + 1 ≤ e.edge := by exact_mod_cast hv.2
          linarith) ((Set.finite_lt_nat _).subset fun p hp => hp.1)
    rw [Set.ncard_coe_finset] at this
    rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]
        grind), Nat.card_Ioo, Nat.card_Ico] at this
    omega

end

/-! ## The empty family -/

/-- The whole walk weighs `n`. -/
theorem arcWt_zero (Q : Polygon) : Q.interiorModel.arcWt 0 0 = Q.n := by
  unfold Model.arcWt
  rw [show {p : ℕ | p < Q.interiorModel.W.n ∧ Q.interiorModel.counted p ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ sideInArc 0 0 (p + t)} = {p | p < Q.n} by
      ext p
      simp only [mem_ofPred_eq, show Q.interiorModel.W.n = Q.n from DownMath.walk_n Q]
      constructor
      · omega
      · intro h
        refine ⟨h, trivial, 1 / 2, by norm_num, by norm_num, ?_⟩
        grind [sideInArc], show {p : ℕ | p < Q.n} = ((Finset.range Q.n : Finset ℕ)) by ext; simp,
    Set.ncard_coe_finset, Finset.card_range]

/-- **With no chords, the walk is one arc**: `n` is at most the weight bound. -/
theorem n_le_of_empty {Q : Polygon} (hQ : Q.Simple) {E : List ℕ} (hE : E = [])
    (hwt : Q.interiorModel.Semigranular
      ((BuildNF.buildNF Q.interiorModel Q [] E).F Q.interiorModel Q) γ) : Q.n ≤ γ := by
  subst hE
  set I := Q.interiorModel with hI
  set N := BuildNF.buildNF I Q [] [] with hN
  have hNF : I.IsNF Q N := DownMath.isNF_build hQ ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, by simp⟩ (by simp) (by simp)
  obtain ⟨-, -, -, reg, hRC, -, hAO, -⟩ := id hNF
  have hA : N.arcs = [⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩] := by
    show BuildNF.arcList I Q [] [] = _
    grind [BuildNF.arcList]
  obtain ⟨hreg, harc⟩ := auto hAO.1 0
  rw [show N.arc 0 = ⟨0, ⟨0, 0⟩, ⟨0, 0⟩⟩ by grind [NF.arc]] at hreg harc
  rw [show I.key Q ⟨0, 0⟩ = 0 by
      simp] at harc
  have hR := hRC.1 _ hreg
  have := (arcWt_le_weight hQ hNF.1 hR harc).trans (hwt _ hR)
  grind [arcWt_zero]
