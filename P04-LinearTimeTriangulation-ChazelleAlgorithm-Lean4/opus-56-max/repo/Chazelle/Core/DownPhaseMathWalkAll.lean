module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseMathGroup3

/-!
# Down phase, math (H-R1): the whole walk-order point list of the driver's host

`walk_rep`: for region `r` of `N = buildNF I Q L E` (`RegCtx`), the walk-order points of
`DrvR.walkItems li n N r` represent the host keys of `reg r` cyclically from some index `i0`, they
are exactly `nk` many, and the host key before `i0` is a chord gap (the edge the chain leaves out).

* `flatMap_rot`: rotating a cyclic concatenation of groups `A t ++ B t` by `|A 0|`;
* `exists_arc`: every region has an arc;
* `walkItems_wpts`: the walk-order points of the walk items, arc by arc.
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost
open BuildNF (buildNF)
open DrvR (ivB qE atVtx ptI runCnt runItems arcItems walkItems regHost)

variable {k r : ℕ} {Q : Polygon}

/-- **Rotating a cyclic concatenation.** -/
theorem flatMap_rot {α : Type*} (A B : ℕ → List α) (hk : 0 < k) :
    (List.range k).flatMap (fun t => B t ++ A ((t + 1) % k)) =
      ((List.range k).flatMap fun t => A t ++ B t).rotate (A 0).length := by
  set f : ℕ → List α := fun t => A (t % k) with hf
  have e := (show ∀ m, (List.range m).flatMap (fun t => f t ++ B t) ++ f m =
      f 0 ++ (List.range m).flatMap (fun t => B t ++ f (t + 1)) by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
          List.flatMap_singleton, List.append_assoc, List.append_assoc, ← List.append_assoc (f m),
          ← List.append_assoc _ (f m ++ B m)]
        grind) k
  rw [show (List.range k).flatMap (fun t => f t ++ B t) =
      (List.range k).flatMap (fun t => A t ++ B t) by
      apply List.flatMap_congr
      intro t ht
      rw [List.mem_range] at ht
      simp only [hf, Nat.mod_eq_of_lt ht], show (List.range k).flatMap (fun t => B t ++ f (t + 1)) =
      (List.range k).flatMap (fun t => B t ++ A ((t + 1) % k)) from rfl, show f k = A 0 by simp [hf], show f 0 = A 0 by grind] at e
  -- the concatenation starts with `A 0`
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨W', hW'⟩ : ∃ W', (List.range (k' + 1)).flatMap (fun t => A t ++ B t) = A 0 ++ W' := by
    rw [List.range_succ_eq_map, List.flatMap_cons]
    grind
  rw [hW'] at e ⊢
  rw [List.append_assoc] at e
  rw [← (List.append_cancel_left e), List.rotate_append_length_eq]

/-- **Every region has an arc.** -/
theorem exists_arc {S : Set (Set Point)} {R : Set Point} (hQ : Q.Simple)
    (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
    (hR : R ∈ Q.interiorModel.regions S) : ∃ a b, Q.interiorModel.IsArc S R a b := by
  have hM := walkAx_interiorModel hQ
  obtain ⟨p, t, hp, ht0, ht1, hnc, hfac⟩ := DownHost.exists_faces_nc hM hFam.2.1 hFam.1 hR
  obtain ⟨X, hX, l, r', harc, hin⟩ := hM.arc_around hFam.2.1 hFam.1 hne hnc
  have hXR : X = R := by
    obtain ⟨δ⟩ := ((auto harc.2.2.2.2.2.2 p t).and hfac).exists
    rcases_regionsIn_eq_or_disjoint
  grind

/-- The walk-order points of one arc's items. -/
theorem arcItems_wpts (li : Bool) (n : ℕ) (N : NF) (r jp j : ℕ) :
    (arcItems li n N r jp j).flatMap (wpts li n) =
      (if N.partner r (N.arc jp).e = (N.arc j).s then []
        else [ptSym li n (N.partner r (N.arc jp).e) false]) ++
      ([ptSym li n (N.arc j).s false] ++
        (runItems li n (N.arc j).s (N.arc j).e).flatMap (wpts li n) ++
        [ptSym li n (N.arc j).e true]) := by
  unfold arcItems
  simp only [List.flatMap_append, ptI_eq, List.flatMap_singleton, wpts_pt, List.append_assoc]
  congr 1
  split_ifs <;> simp [wpts_pt]

/-- **The walk-order points of the driver's host** represent the host keys of the region
cyclically, `nk` of them, starting right after a chord gap; and the host is well formed. -/
theorem walk_rep {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {reg : ℕ → Set Point}
 (X : RegCtx Q L E reg r) {li : Bool} (hli : li = true ↔ Q.LeftInside) :
    ∃ i0 g : ℕ,
      RepFrom li Q ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r)
        ((walkItems li Q.n (buildNF Q.interiorModel Q L E) r).flatMap (wpts li Q.n)) i0 ∧
      ((walkItems li Q.n (buildNF Q.interiorModel Q L E) r).flatMap (wpts li Q.n)).length =
        nk Q.interiorModel ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) ∧
      g < nk Q.interiorModel ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) ∧
      ChordGap Q.interiorModel ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r) g ∧
      (g + 1) % nk Q.interiorModel ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r)
        = i0 % nk Q.interiorModel ((buildNF Q.interiorModel Q L E).F Q.interiorModel Q) (reg r)
      ∧ HostWF Q.n (walkItems li Q.n (buildNF Q.interiorModel Q L E) r) := by
  set N := buildNF Q.interiorModel Q L E with hNdef
  set I := Q.interiorModel with hI
  set S := N.F I Q with hS
  set R := reg r with hRdef
  set K := nk I S R with hK
  have hQ := X.hQ
  have hN : I.IsNF Q N := isNF_build X.hQ X.hL X.hperm X.hsort
  have hFam : I.ChordFamily Q S := hN.1
  have hne : S.Nonempty :=
    ⟨_, (chordPos_attach hN (show 0 < N.nChords by rw [nChords_build X.hQ X.hL X.hperm X.hsort]; exact X.hK) (Or.inl rfl)).1⟩
  have hR : R ∈ I.regions S := X.hregs.1.1 r X.hr
  have h3 : 3 ≤ K := auto three_le_nk
  have hn3 := Chazelle.Jordan.simple_three_le hQ
  obtain ⟨hAarc, hAsort, hAcomp⟩ := regArcs_facts X.hQ X.hL X.hperm X.hsort X.hK
    X.hregs X.hr
  set as := (N.region r).arcs with has
  set k := as.length with hkdef
  set xs : ℕ → WPos := fun t => (N.arc (as.getD t 0)).s with hxs
  set xe : ℕ → WPos := fun t => (N.arc (as.getD t 0)).e with hxe
  have hk1 : 0 < k := by
    obtain ⟨a⟩ := auto exists_arc
    grind
  obtain ⟨i, d, J, hD, hJ0, hJ1, hoff, htot⟩ := auto arcs_cycle hQ hFam hne hR X.hdh hk1
    (fun t => I.key Q (xs t)) fun t => I.key Q (xe t)
  have hpos : ∀ t, t < k → ChordPos N (xs t) ∧ ChordPos N (xe t) := fun t ht =>
    auto arc_pos X.hQ X.hL X.hperm X.hsort X.hK
  have hil : ∀ t, t < k → i t < K := fun t ht => (hD t ht).hil
  -- the next start
  have hgrp : ∀ t, t < k →
      RepFrom li Q S R (grpPts li Q.n N r (xs t) (xe t) (xs ((t + 1) % k))) (i t) ∧
      (grpPts li Q.n N r (xs t) (xe t) (xs ((t + 1) % k))).length = d t + 1 + J t ∧
      ((runItems li Q.n (xs t) (xe t)).flatMap (wpts li Q.n)).length = d t - 1 ∧
      ChordGap I S R ((i t + d t) % K) ∧ ChordPos N (N.partner r (xe t)) := fun t ht =>
    auto group_rep hQ X.hdh hN hne hR ((X.hregs.2.2.2 r X.hr).1) hli _ _
      (hpos _ (Nat.mod_lt _ hk1)).1 _ (hD t ht) (hJ1 t ht) ((show ∀ t, t < k → I.key Q (xs ((t + 1) % k)) = hk I S R ((i t + d t + 1 + J t) % K) by
      intro t ht
      have hst : i t + d t + 1 + J t = i 0 + grpOff d J (t + 1) := by
        rw [grpOff_succ, hoff t ht]; unfold grpLen; ring
      by_cases ht1 : t + 1 < k
      · rw [Nat.mod_eq_of_lt ht1, hst, ← hoff (t + 1) ht1, auto Nat.mod_eq_of_lt]
        exact (hD (t + 1) ht1).hl.symm
      · have hkt : t + 1 = k := by omega
        rw [hkt, Nat.mod_self, hst, hkt, htot, Nat.add_mod_right, Nat.mod_eq_of_lt (hil 0 hk1)]
        exact (hD 0 hk1).hl.symm) t ht)
  -- the cyclic list from the first arc
  set A : ℕ → List SymPt := fun t => [ptSym li Q.n (xs t) false] ++
    (runItems li Q.n (xs t) (xe t)).flatMap (wpts li Q.n) ++ [ptSym li Q.n (xe t) true] with hA
  set B : ℕ → List SymPt := fun t => if N.partner r (xe t) = xs ((t + 1) % k) then []
    else [ptSym li Q.n (N.partner r (xe t)) false] with hB
  have hGAB : ∀ t, grpPts li Q.n N r (xs t) (xe t) (xs ((t + 1) % k)) = A t ++ B t :=
    fun t => rfl
  obtain ⟨hWrep, hWlen⟩ := repFrom_flatMap (li := li) (Q := Q) (S := S) (R := R)
    (fun t => A t ++ B t) d J (i 0) k (by grind [grpLen])
  rw [htot] at hWlen
  -- the driver's list is a rotation
  have hWP : (walkItems li Q.n N r).flatMap (wpts li Q.n) =
      ((List.range k).flatMap fun t => A t ++ B t).rotate (A 0).length := by
    rw [← flatMap_rot A B hk1]
    unfold walkItems
    rw [List.flatMap_assoc]
    apply List.flatMap_congr
    intro t ht
    rw [arcItems_wpts]
  refine ⟨i 0 + (A 0).length, (i 0 + d 0) % K, ?_, ?_, auto Nat.mod_lt,
    by grind, ?_, ?_⟩
  · rw [hWP]; exact repFrom_rotate hWlen hWrep _
  · rw [hWP, List.length_rotate, hWlen]
  · rw [Nat.mod_add_mod, show (A 0).length = d 0 + 1 by
        obtain ⟨-, -, h3', -⟩ := hgrp 0 hk1
        simp only [hA, List.length_append, List.length_singleton, h3']
        have := (hD 0 hk1).hd0
        omega, Nat.add_assoc]
  · -- well formed
    intro it hit
    unfold walkItems at hit
    rw [← has, ← hkdef] at hit
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.1 hit
    rw [List.mem_range] at ht
    have hp1 := hpos _ (Nat.mod_lt (t + 1) hk1)
    have hptI : ∀ x b, ChordPos N x →
        (match ptI li Q.n x b with
          | .run a ℓ => a < Q.n ∧ ℓ < Q.n
          | .pt x => x.Lt Q.n) := by
      intro x b hx
      obtain ⟨c, hc, hxc⟩ := hx
      obtain ⟨-, hAx, -, eh, hh, -⟩ := auto chordPos_attach
      have hxn := walk_n Q ▸ hAx.1
      refine ⟨qE_lt li ?_, by omega⟩
      split_ifs
      · exact auto Nat.mod_lt
      omega
    unfold arcItems at hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((hj | rfl) | hrun) | rfl
    · split_ifs at hj with hpe
      · grind
      · rw [List.mem_singleton] at hj
        subst hj
        exact hptI _ _ ((hgrp t ht).2.2.2.2)
    · exact auto hptI
    · unfold runItems at hrun
      have hcn : runCnt li Q.n (N.arc (as.getD ((t + 1) % k) 0)).s
          (N.arc (as.getD ((t + 1) % k) 0)).e < Q.n := auto Nat.mod_lt
      split_ifs at hrun with h0 h1
      · grind
      · rw [List.mem_singleton] at hrun; subst hrun
        exact ⟨auto Nat.mod_lt, by omega⟩
      · rw [List.mem_singleton] at hrun; subst hrun
        omega
    · exact auto hptI
