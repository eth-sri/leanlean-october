module

public import ThreeSumApsp.Lang.Tactics
public import ThreeSumApsp.Programs.Sec4.Theorem30.Contracts
public import Mathlib.Data.List.Iterate

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

namespace Query
abbrev EncA : ℕ := 0
abbrev EncB : ℕ := 1
abbrev Tries : ℕ := 2
abbrev Root : ℕ := 3
abbrev Digits : ℕ := 4
abbrev Str : ℕ := 5
abbrev Box : ℕ := 6
abbrev Levels : ℕ := 7
abbrev Inner : ℕ := 8
abbrev Switch : ℕ := 9
abbrev Sum : ℕ := 10
abbrev More : ℕ := 11
abbrev Code : ℕ := 12
abbrev Value : ℕ := 13
abbrev Nines : ℕ := 14
end Query

def queryLowRound : Stmt :=
  .call Proc.scatter [v 4, v 5, v 6, v 7, k 0] 12 ;; .call Proc.horner [v 6, v 7] 12 ;;
  .set 10 (v 10 +' M (v 0 +' v 12) *' M (v 1 +' v 12)) ;; .call Proc.nineNext [v 5, v 8, v 14 +' k 1, v 8] 11

def queryBoxRound : Stmt :=
  .call Proc.scatter [v 4, v 5, v 6, v 7, k 1] 12 ;; .call Proc.lookup [v 2, v 3, v 6, v 7] 13 ;;
  .set 10 (v 10 +' v 13) ;; .call Proc.nineNext [v 5, v 8, v 14, v 14] 11

def queryLow : Stmt :=
  .call Proc.nineFirst [v 5, v 8, v 14 +' k 1] 11 ;; .set 11 (k 1) ;; .while (v 11 =' k 1) queryLowRound

def queryBoxes : Stmt :=
  .call Proc.nineFirst [v 5, v 8, v 14] 11 ;; .set 11 (k 1) ;; .while (v 11 =' k 1) queryBoxRound

def queryCoreBody : Stmt :=
  .set 14 (v 8 -' v 9) ;; .ite (v 9 =' k 0) .skip queryLow ;; queryBoxes ;; .set 0 (v 10)

namespace Query
variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : QueryCoreArgs} {i : ℕ}

abbrev lowCount (x : QueryCoreArgs) : ℕ := (nineStrs x.m (x.m - x.t + 1) x.m).length
abbrev boxCount (x : QueryCoreArgs) : ℕ := (nineStrs x.m (x.m - x.t) (x.m - x.t)).length
theorem length_digits (x : QueryCoreArgs) : (digitsO x.η).length = x.L := length_digitsO x.η
def leafAt (x : QueryCoreArgs) (i : ℕ) : List ℕ := scatter (digitsO x.η) (nineStr x.m (x.m - x.t + 1) x.m i)
def boxAt (x : QueryCoreArgs) (i : ℕ) : List ℕ := scatter (digitsO x.η) (starRunIf true (nineStr x.m (x.m - x.t) (x.m - x.t) i))

theorem box_term (hi : i < boxCount x) :
    boxAt x i ∈ boxesOf x.m x.t (digitsO x.η) ∧
      (x.terms.take (lowCount x + (i + 1))).sum = (x.terms.take (lowCount x + i)).sum + trieLookup x.T x.root (boxAt x i) := by
  refine ⟨List.mem_map.2 ⟨_, nineStr_mem hi, rfl⟩, ?_⟩
  have hlows : ((lowList x.m x.t (digitsO x.η)).map (leafProduct (arrT x.encA) (arrT x.encB))).length = lowCount x := by simp [lowList]
  have hlen : i < (boxesOf x.m x.t (digitsO x.η)).length := by simpa [boxesOf] using hi
  have hmember : (boxesOf x.m x.t (digitsO x.η))[i] = boxAt x i :=
    Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans (by rw [boxesOf, List.getElem?_map, List.getElem?_eq_getElem hi, getElem_nineStrs hi]; rfl))
  rw [← Nat.add_assoc, List.sum_take_succ_getD, QueryCoreArgs.terms, queryTerms, ← hlows,
    List.getD_append_add, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hmember]

section Same
variable {μ₁ μ₂ : ℕ → ℤ} {ss m box L a : ℕ} {l : List ℤ}
theorem same_of_ss (h : SameOutside2 μ μ₁ ss m box L) (h' : SameOutside μ₁ μ₂ ss m) : SameOutside2 μ μ₂ ss m box L := h.then h' fun _ hb => ⟨hb, hb.1⟩
theorem same_of_box (h : SameOutside2 μ μ₁ ss m box L) (h' : SameOutside μ₁ μ₂ box L) : SameOutside2 μ μ₂ ss m box L := h.then h' fun _ hb => ⟨hb, hb.2⟩
theorem seg_of_same (h : SameOutside2 μ μ₁ ss m box L) (hl : Seg μ a l) (h1 : Apart ss m a l.length) (h2 : Apart box L a l.length) : Seg μ₁ a l :=
  hl.of_sameOn h fun i hi => ⟨by omega, by omega⟩
end Same

structure Callees (lim : Limits) (P : Program) : Prop where
  nineFirst : NineFirstSpec lim P
  nineNext : NineNextSpec lim P
  scatter : ScatterSpec lim P
  horner : HornerSpec lim P
  lookup : LookupSpec lim P

def Inv (μ : ℕ → ℤ) (x : QueryCoreArgs) (lo hi base i : ℕ) (σ : State) : Prop :=
  ∃ (code value : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t,
      (x.terms.take (base + i)).sum, if i < (nineStrs x.m lo hi).length then 1 else 0, code, value, (x.m - x.t : ℕ)], μ'⟩ ∧
    SegN μ' x.ss (nineStr x.m lo hi i) ∧ SameOutside2 μ μ' x.ss x.m x.box x.L

def Mid (μ : ℕ → ℤ) (x : QueryCoreArgs) (n : ℕ) (σ : State) : Prop :=
  ∃ (more code value : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t, (x.terms.take n).sum,
      more, code, value, (x.m - x.t : ℕ)], μ'⟩ ∧ SameOutside2 μ μ' x.ss x.m x.box x.L

theorem Inv.mid {σ : State} {lo hi base : ℕ} (h : Inv μ x lo hi base i σ) : Mid μ x (base + i) σ := by
  obtain ⟨c, v, μ', rfl, -, s⟩ := h; exact ⟨_, c, v, μ', rfl, s⟩

end Query
end Light.Sec4
