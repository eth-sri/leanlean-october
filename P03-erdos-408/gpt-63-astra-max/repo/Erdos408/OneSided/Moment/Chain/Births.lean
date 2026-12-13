module

public import Erdos408.OneSided.Moment.Chain

/-!
# The lifespan values of one prime

The per-prime bookkeeping behind S3 (`blueprint/one_sided_type_ii.md` §12, PD §4
`mem:orphan-identity`–`mem:rho-cancellation`). Fix a prime `p`, visits `j = 0, …, N` with
lines `L_j`, defects `η'_j`, the set `A ⊆ {0, …, N}` of active visits, and the birth
constant `c = ((p + 1) b'_p)⁻¹`. The factor of `p` at the line `ℓ` and the visit `j` is
`λ_j(ℓ) = [ℓ = L_j]` if `j ∈ A` and `1 - η'_j [ℓ = L_j]` otherwise, and
`Λ_t(ℓ) = ∏_{t ≤ j ≤ N} λ_j(ℓ)` is its tail from `t`. Let `a_t = [A ∩ [t, N] = ∅]`.

Before the ghost at visit `t`, the prime is in one of four states (`Status`). The total
weight of its future in the memory chain is its *lifespan value* (`lifeValue`):

* active: `Λ_t(L_t)`;
* pending with anchor `ℓ`: `Λ_t(ℓ) - a_t`. It must eventually be promoted (the term `Λ_t`)
  or deleted (the suffix expansion of `Λ_t`, without its leading `1`);
* dead: `a_t`, since a dead prime cannot become active again;
* unborn: `c (∑_ℓ Λ_t(ℓ) - a_t ∑_{j < t} η'_j)`.

`postValue` is the same after the ghost at `t`. The one-step identities say that these
values are reproduced by the ghost and edge transitions of the chain:

* the ghost (`lifeValue_active`, `lifeValue_dead`, `lifeValue_pending_*`, `lifeValue_unborn`):
  a pending hit survives with `q_t = 1 - η'_t` or is deleted with `-η'_t`; an unborn prime
  may be created with `-η'_t c`;
* the edge (`postValue_*`): a leaving prime is stored or dropped; a staying prime keeps
  its line; an entering prime is promoted from its anchor (weight `1`) or is fresh (weight
  `c`); every other prime is unchanged.

At `t = 0` the unborn and active values are `c ∑_ℓ Λ_0(ℓ)` and `∑_ℓ Λ_0(ℓ)`, the line
averages of PD `mem:prime-factor`; after the last ghost, a pending prime has value `0` and
every other prime value `1`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset

/-- The state of one prime before a ghost: active, pending with an anchor, dead, or
unborn. -/
inductive Status
  | active
  | pending (ℓ : ℕ)
  | dead
  | unborn
  deriving DecidableEq

section Lifespan
variable (p N : ℕ) (L : ℕ → ℕ) (η' : ℕ → ℝ) (A : Finset ℕ) (c : ℝ)

/-- The factor `λ_j(ℓ)`: `[ℓ = L_j]` at an active visit and `1 - η'_j [ℓ = L_j]` otherwise. -/
def lifeStep (j ℓ : ℕ) : ℝ :=
  if j ∈ A then (if ℓ = L j then 1 else 0) else 1 - η' j * if ℓ = L j then 1 else 0

/-- The tail `Λ_t(ℓ) = ∏_{t ≤ j ≤ N} λ_j(ℓ)`. -/
def lifeTail (t ℓ : ℕ) : ℝ := ∏ j ∈ Ico t <| N + 1, lifeStep L η' A j ℓ

section
variable (t : ℕ)

/-- `a_t = [A ∩ [t, N] = ∅]`: the prime is never active from the visit `t` on. -/
def lifeQuiet : ℝ := if ∀ j ∈ A, j < t then 1 else 0

/-- The lifespan value of the prime at the visit `t`, before the ghost. -/
def lifeValue : Status → ℝ
  | .active => lifeTail N L η' A t (L t)
  | .pending ℓ => lifeTail N L η' A t ℓ - lifeQuiet A t
  | .dead => lifeQuiet A t
  | .unborn => c * (∑ ℓ ∈ range <| p + 1, lifeTail N L η' A t ℓ -
      lifeQuiet A t * ∑ j ∈ range t, η' j)

/-- The lifespan value of the prime at the visit `t`, after the ghost. -/
def postValue : Status → ℝ
  | .active => lifeTail N L η' A (t + 1) (L t)
  | .pending ℓ => lifeTail N L η' A (t + 1) ℓ - lifeQuiet A (t + 1)
  | .dead => lifeQuiet A (t + 1)
  | .unborn => if t + 1 ∈ A then c * lifeTail N L η' A (t + 1) (L <| t + 1)
      else lifeValue p N L η' A c (t + 1) .unborn

end
variable {p N L η' A c} {t : ℕ}

/-- The tail from a visit `t ≤ N` is its first factor times the tail from `t + 1`. -/
theorem lifeTail_eq_mul (ht : t ≤ N) (ℓ : ℕ) :
    lifeTail N L η' A t ℓ = lifeStep L η' A t ℓ * lifeTail N L η' A (t + 1) ℓ := by
  rw [lifeTail, lifeTail, prod_eq_prod_Ico_succ_bot <| by omega]

/-- The tail past the last visit is `1`. -/
theorem lifeTail_of_lt (ht : N < t) (ℓ : ℕ) : lifeTail N L η' A t ℓ = 1 := by
  rw [lifeTail, Ico_eq_empty <| by omega, prod_empty]

/-- At an inactive visit, `a_t = a_{t+1}`. -/
theorem lifeQuiet_succ (ht : t ∉ A) : lifeQuiet A t = lifeQuiet A (t + 1) := by
  unfold lifeQuiet
  refine if_congr ⟨fun h j hj => h j hj |>.trans <| Nat.lt_succ_self t, fun h j hj => ?_⟩ rfl rfl
  grind

/-- At an active visit, `a_t = 0`. -/
theorem lifeQuiet_of_mem (ht : t ∈ A) : lifeQuiet A t = 0 :=
  ite_eq_right fun h => absurd (h t ht) <| lt_irrefl t

/-- Past the last visit, `a_t = 1`. -/
theorem lifeQuiet_of_lt (hA : A ⊆ range (N + 1)) (ht : N < t) : lifeQuiet A t = 1 :=
  ite_eq_left fun _ hj => mem_range.1 (hA hj) |>.trans_le ht

/-- At an active visit, the line sum of the tail is the tail at the active line. -/
theorem sum_lifeTail_of_mem (hL : ∀ j ≤ N, L j ≤ p) (ht : t ∈ A) (htN : t ≤ N) :
    ∑ ℓ ∈ range <| p + 1, lifeTail N L η' A t ℓ = lifeTail N L η' A t (L t) := by
  simp only [lifeTail_eq_mul htN, lifeStep, ht, ite_true, ite_mul, one_mul, zero_mul]
  simp [*]

/-! ### The ghost -/

/-- The ghost keeps an active prime. -/
theorem lifeValue_active (ht : t ∈ A) (htN : t ≤ N) :
    lifeValue p N L η' A c t .active = postValue p N L η' A c t .active := by
  simp only [lifeValue, postValue, lifeTail_eq_mul htN, lifeStep, ht, ite_true, one_mul]

/-- The ghost keeps a dead prime. -/
theorem lifeValue_dead (ht : t ∉ A) :
    lifeValue p N L η' A c t .dead = postValue p N L η' A c t .dead :=
  lifeQuiet_succ ht

section
variable {ℓ : ℕ} (ht : t ∉ A) (htN : t ≤ N)
include ht htN

/-- A pending prime hitting its line survives with `q_t = 1 - η'_t` or is deleted with
`-η'_t` (PD `mem:rho-cancellation`). -/
theorem lifeValue_pending_hit :
    lifeValue p N L η' A c t (.pending <| L t) =
      (1 - η' t) * postValue p N L η' A c t (.pending <| L t) +
        -η' t * postValue p N L η' A c t .dead := by
  simp only [lifeValue, postValue, lifeTail_eq_mul htN, lifeStep, ht, ite_false, ite_true,
    mul_one, lifeQuiet_succ ht]
  ring

/-- A pending prime missing its line is unchanged by the ghost. -/
theorem lifeValue_pending_miss (hℓ : ℓ ≠ L t) :
    lifeValue p N L η' A c t (.pending ℓ) = postValue p N L η' A c t (.pending ℓ) := by
  simp only [lifeValue, postValue, lifeTail_eq_mul htN, lifeStep, ht, hℓ, ite_false, mul_zero,
    sub_zero, one_mul, lifeQuiet_succ ht]

end

/-- An unborn prime stays unborn or is created at its current line with `-η'_t c`
(PD `mem:orphan-identity` and `mem:prefix`, one visit at a time). -/
theorem lifeValue_unborn (hL : ∀ j ≤ N, L j ≤ p) (hA : A ⊆ range (N + 1)) (ht : t ∉ A)
    (htN : t ≤ N) :
    lifeValue p N L η' A c t .unborn =
      postValue p N L η' A c t .unborn +
        -η' t * c * postValue p N L η' A c t (.pending <| L t) := by
  -- the line sum loses `η'_t Λ_{t+1}(L_t)` at the visit `t`
  have hsum : ∑ ℓ ∈ range <| p + 1, lifeTail N L η' A t ℓ =
      ∑ ℓ ∈ range <| p + 1, lifeTail N L η' A (t + 1) ℓ -
        η' t * lifeTail N L η' A (t + 1) (L t) := by
    simp only [lifeTail_eq_mul htN, lifeStep, ht, ite_false, sub_mul, one_mul, sum_sub_distrib]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_ite_eq', ite_eq_left <| mem_range.2 <| Nat.lt_succ_of_le <| hL t htN]
  simp only [lifeValue, postValue, hsum, lifeQuiet_succ ht]
  by_cases h₁ : t + 1 ∈ A
  · -- the prime enters at `t + 1`: the lifeQuiet value vanishes
    rw [ite_eq_left h₁, lifeQuiet_of_mem h₁, sum_lifeTail_of_mem hL h₁ <| Nat.lt_succ_iff.1 <| mem_range.1 <| hA h₁]
    ring
  · rw [ite_eq_right h₁]
    simp only [sum_range_succ]
    ring

/-! ### The edge -/

/-- A prime leaving activity is stored at its line or dropped. -/
theorem postValue_leave :
    postValue p N L η' A c t .active =
      lifeValue p N L η' A c (t + 1) (.pending <| L t) + lifeValue p N L η' A c (t + 1) .dead := by
  simp only [postValue, lifeValue]
  ring

/-- A prime staying active keeps its line. -/
theorem postValue_stay (hline : L (t + 1) = L t) :
    postValue p N L η' A c t .active = lifeValue p N L η' A c (t + 1) .active := by
  simp only [postValue, lifeValue, hline]

section
variable (h₁ : t + 1 ∈ A)
include h₁

/-- An unborn prime entering activity is fresh, with weight `c`. -/
theorem postValue_enter_unborn :
    postValue p N L η' A c t .unborn = c * lifeValue p N L η' A c (t + 1) .active := by
  simp only [postValue, lifeValue, h₁, ite_true]

/-- A pending prime entering activity is promoted, if its anchor is the new line. -/
theorem postValue_enter_pending (hN : t + 1 ≤ N) (ℓ : ℕ) :
    postValue p N L η' A c t (.pending ℓ) =
      (if ℓ = L (t + 1) then 1 else 0) * lifeValue p N L η' A c (t + 1) .active := by
  simp only [postValue, lifeValue, lifeQuiet_of_mem h₁, sub_zero]
  rw [lifeTail_eq_mul hN, lifeTail_eq_mul hN]
  simp only [lifeStep, h₁, ite_true]
  split_ifs with h <;> simp [h]

/-- A dead prime cannot enter activity. -/
theorem postValue_enter_dead : postValue p N L η' A c t .dead = 0 :=
  lifeQuiet_of_mem h₁

end

/-- An inactive prime that does not enter is unchanged by the edge. -/
theorem postValue_idle (h₁ : t + 1 ∉ A) (st : Status) (hst : st ≠ .active) :
    postValue p N L η' A c t st = lifeValue p N L η' A c (t + 1) st := by
  cases st with
  | active => exact absurd rfl hst
  | pending ℓ => rfl
  | dead => rfl
  | unborn => simp only [postValue, h₁, ite_false]

/-! ### The ends -/

/-- After the last ghost, a pending prime has value `0` and any other prime value `1`, when
`c ((p + 1) - ∑_{j ≤ N} η'_j) = 1`. -/
theorem postValue_last (hA : A ⊆ range (N + 1))
    (hc : c * ((p : ℝ) + 1 - ∑ j ∈ range <| N + 1, η' j) = 1) (st : Status) :
    postValue p N L η' A c N st = match st with
      | .pending _ => 0
      | _ => 1 := by
  have hN : N + 1 ∉ A := fun h => by simpa using hA h
  have hq := lifeQuiet_of_lt hA <| Nat.lt_succ_self N
  cases st with
  | active => exact lifeTail_of_lt (Nat.lt_succ_self N) _
  | pending ℓ => simp only [postValue, lifeTail_of_lt <| Nat.lt_succ_self N, hq, sub_self]
  | dead => exact hq
  | unborn =>
    simp only [postValue, hN, ite_false, lifeValue, lifeTail_of_lt <| Nat.lt_succ_self N, hq,
      sum_const, card_range, nsmul_eq_mul, mul_one, one_mul]
    rw [← hc]
    push_cast
    ring

/-- At the first visit, the unborn value is `c ∑_ℓ Λ_0(ℓ)`. -/
theorem lifeValue_zero_unborn :
    lifeValue p N L η' A c 0 .unborn = c * ∑ ℓ ∈ range <| p + 1, lifeTail N L η' A 0 ℓ := by
  simp only [lifeValue, range_zero, sum_empty, mul_zero, sub_zero]

/-- At the first visit, the active value is `∑_ℓ Λ_0(ℓ)`. -/
theorem lifeValue_zero_active (hL : ∀ j ≤ N, L j ≤ p) (h₀ : 0 ∈ A) :
    lifeValue p N L η' A c 0 .active = ∑ ℓ ∈ range <| p + 1, lifeTail N L η' A 0 ℓ :=
  sum_lifeTail_of_mem hL h₀ (Nat.zero_le N) |>.symm

end Lifespan

end

/-!
# Distinct births as a running condition

S3 restricts the history sum to histories with pairwise distinct births (`distinctSum`,
`BirthsDistinct`). This file turns that global condition into a running one, so that the
history sum can be peeled one visit at a time.

* The performed births of a history form a multiset: the initial labels (`initBirths`), the
  primes of each ghost batch (`batchBirths`) and the fresh labels of each edge (`freshBirths`).
  When every batch fits into its `B` addresses, which holds on every history of nonzero
  weight, `BirthsDistinct` says exactly that this multiset has no duplicates
  (`birthsDistinct_iff_nodup`).
* `distinctFold n t s Bn` is the history sum of `𝒢_t ℰ 𝒢_{t+1} ⋯ ℰ 𝒢_{t+n}` from `s`, ending in
  `𝐛`, restricted to histories whose births are distinct and avoid the multiset `Bn` of
  primes born before. It satisfies the obvious one-step recursion by definition, and equals
  the restricted history sum (`distinctFold_eq_sum`). Hence
  `distinctSum = ∑_s μ(s) 𝐛(s) distinctFold N 0 s (initial labels of s)`
  (`distinctSum_eq_sum_distinctFold`).
-/

open Finset
variable {K : ℕ}

section Births
variable (q A₀ x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) (B : ℕ)

/-- The multiset of an optional birth. -/
def optBirth : Option ℕ → Multiset ℕ
  | none => 0
  | some p => {p}

/-- Births are distinct exactly when the multiset of performed births has no duplicates. -/
theorem birthsDistinct_iff_nodup {α : Type*} [Fintype α] (β : α → Option ℕ) :
    BirthsDistinct β ↔ (∑ a, optBirth (β a)).Nodup := by
  classical
  -- the multiplicity of `p` counts the addresses with birth `p`
  have hcount : ∀ p, Multiset.count p (∑ a, optBirth (β a)) = #{a | β a = some p} := by
    intro p
    rw [Multiset.count_sum', card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    cases h : β a with
    | none => rfl
    | some p' =>
      by_cases hp : p' = p
      · simp [optBirth, hp]
      · simp [optBirth, hp, Ne.symm hp]
  rw [Multiset.nodup_iff_count_le_one]
  simp only [hcount, card_le_one, mem_filter, mem_univ, true_and, BirthsDistinct]
  grind

variable {x d}

/-- The primes of a ghost batch, with multiplicity. -/
def batchBirths (n : Particle x d → ℕ) : Multiset ℕ :=
  ∑ xp : Particle x d, Multiset.replicate (n xp) xp.1.1

variable {Y d₀ u v r}

/-- The fresh labels of an edge choice. -/
def freshBirths (c : EdgeChoice x d Y d₀ u v r) : Multiset ℕ :=
  ∑ i, if c.2.2.2.1 i |>.2 then 0 else {(c.2.2.2.1 i).1}

/-- The initial labels. -/
def initBirths {J : ℕ} (act : Lists K J) : Multiset ℕ := ∑ i, ∑ k, {act i k}

/-- The births of a history after its start: its ghost batches and its fresh labels. -/
def newBirths {N : ℕ} (h : History x d Y d₀ u v r N) : Multiset ℕ :=
  ∑ j, batchBirths (h.1 j).2 + ∑ j, freshBirths (h.2 j)

section
variable (n : Particle x d → ℕ)

/-- The sorted batch lists the primes of the batch. -/
theorem coe_batchPrimes : (batchPrimes x d n : Multiset ℕ) = batchBirths n :=
  Multiset.sort_eq _ _

/-- The length of a batch is its total multiplicity. -/
theorem length_batchPrimes :
    (batchPrimes x d n).length = ∑ xp, n xp := by
  rw [← Multiset.coe_card, coe_batchPrimes, batchBirths, Multiset.card_sum]
  simp

end

/-- The first `B` entries of a list of length at most `B`, as optional births, give back the
list. -/
theorem sum_optBirth_getElem? (l : List ℕ) (hl : l.length ≤ B) :
    ∑ k : Fin B, optBirth l[k.1]? = (l : Multiset ℕ) := by
  induction l generalizing B with
  | nil => simp [optBirth]
  | cons a l ih =>
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by simp at hl; omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ]
    rw [ih B <| by simpa using hl]
    rfl

/-- With every batch within its `B` addresses, `BirthsDistinct` is the absence of duplicates
among the initial labels and the new births. -/
theorem birthsDistinct_iff {N : ℕ} (s : ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) (hb : ∀ j, (batchPrimes x d (h.1 j).2).length ≤ B) :
    BirthsDistinct (births s h) ↔ (initBirths s.2.1.1 + newBirths h).Nodup := by
  rw [birthsDistinct_iff_nodup]
  -- the three kinds of addresses
  have hsum : ∑ a, optBirth (births s h a) = initBirths s.2.1.1 + newBirths h := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, births, newBirths, initBirths,
      freshBirths]
    congr 1
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by
        rw [sum_optBirth_getElem? B _ <| hb j, coe_batchPrimes]
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl
  rw [hsum]

/-- On a history of nonzero weight every ghost choice is valid, so every batch fits into its
`B` addresses. -/
theorem length_batchPrimes_le {N : ℕ} {s : ChainState x d Y d₀ u v r B}
    {h : History x d Y d₀ u v r N} (hw : chainWeight q A₀ s h ≠ 0) (j : Fin <| N + 1) :
    (batchPrimes x d (h.1 j).2).length ≤ B := by
  classical
  have hv : GhostValid (HitsAt x d (chainVisit s h j).1.1) B (chainVisit s h j).2.2.1 <| h.1 j := by
    by_contra hv
    exact (fun h0 => hw <| by rw [chainWeight, prod_eq_zero (mem_univ j) h0, zero_mul]) <| by rw [chainGhostCoef, ghostCoef, ite_eq_right hv]
  rw [length_batchPrimes]
  refine le_trans (sum_le_sum fun xp _ => ?_) hv.2.2
  exact Nat.le_add_left _ _

/-! ### The running form -/

variable (Y d₀ u v r) in
open scoped Classical in
/-- The history sum of `𝒢_t ℰ ⋯ ℰ 𝒢_{t+n}` from `s`, ending in `𝐛`, over the histories whose
births are distinct and avoid the earlier births `Bn`. -/
def distinctFold (N : ℕ) : ℕ → ℕ → ChainState x d Y d₀ u v r B → Multiset ℕ → ℂ
  | 0, t, s, Bn => ∑ g ∈ multBox B ×ˢ multBox B,
      chainGhostCoef q x d Y d₀ u v r B N t s g * (if (Bn + batchBirths g.2).Nodup then 1 else 0) *
        chainInit x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g)
  | n + 1, t, s, Bn => ∑ g ∈ multBox B ×ˢ multBox B, ∑ c ∈ edgeChoices x d Y d₀ u v r,
      chainGhostCoef q x d Y d₀ u v r B N t s g *
        chainEdgeCoef q A₀ x d Y d₀ u v r B N (chainGhostOut x d Y d₀ u v r B s g) c *
        (if (Bn + batchBirths g.2 + freshBirths c).Nodup then 1 else 0) *
        distinctFold N n (t + 1)
          (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s g) c)
          (Bn + batchBirths g.2 + freshBirths c)

/-- The weight of a history with the ghost indices shifted by `t`. -/
def offsetWeight (M t : ℕ) {N : ℕ} (s : ChainState x d Y d₀ u v r B)
    (h : History x d Y d₀ u v r N) : ℂ :=
  (∏ j : Fin (N + 1), chainGhostCoef q x d Y d₀ u v r B M (j + t) (chainVisit s h j) (h.1 j)) *
    ∏ j : Fin N, chainEdgeCoef q A₀ x d Y d₀ u v r B M
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) <| h.1 j.castSucc) (h.2 j)

section
variable {N : ℕ} (s : ChainState x d Y d₀ u v r B) (c : GhostChoice x d)
  (e : EdgeChoice x d Y d₀ u v r) (h : History x d Y d₀ u v r N)

/-- The visits of a history after its first edge are the visits of its tail. -/
private theorem chainVisit_cons_succ (j : Fin <| N + 1) :
    chainVisit (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) j.succ =
      chainVisit (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    simp only [chainVisit] at ih ⊢
    rw [Fin.induction_succ, Fin.induction_succ, ← Fin.succ_castSucc, ih]
    simp

/-- The end of a history is the end of its tail. -/
private theorem chainEnd_cons :
    chainEnd (N := N + 1) s (Fin.cons c h.1, Fin.cons e h.2) =
      chainEnd (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
  rw [chainEnd, ← Fin.succ_last, chainVisit_cons_succ]
  rfl

end

/-- A history with no edges is a single ghost choice. -/
private theorem sum_histories_zero (F : History x d Y d₀ u v r 0 → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B 0, F h =
      ∑ c ∈ multBox B ×ˢ multBox B, F (fun _ => c, Fin.elim0) := by
  refine sum_nbij' (·.1 0) (fun c => (fun _ => c, Fin.elim0)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact hh.1 0
  · intro c hc
    simp only [histories, mem_product, Fintype.mem_piFinset] at hc ⊢
    exact ⟨fun _ => hc, fun i => i.elim0⟩
  · intro h _
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) <| Subsingleton.elim _ _
  · simp
  · intro h _
    congr 1
    exact Prod.ext (funext fun k => by rw [Fin.fin_one_eq_zero k]) <| Subsingleton.elim _ _

/-- A history with `N + 1` edges is a first ghost choice, a first edge choice, and a history
with `N` edges. -/
private theorem sum_histories_succ {N : ℕ} (F : History x d Y d₀ u v r (N + 1) → ℂ) :
    ∑ h ∈ histories x d Y d₀ u v r B <| N + 1, F h =
      ∑ c ∈ multBox B ×ˢ multBox B, ∑ e ∈ edgeChoices x d Y d₀ u v r,
        ∑ h ∈ histories x d Y d₀ u v r B N, F (Fin.cons c h.1, Fin.cons e h.2) := by
  simp only [← sum_product']
  refine sum_nbij' (fun h => (h.1 0, h.2 0, Fin.tail h.1, Fin.tail h.2))
    (fun t => (Fin.cons t.1 t.2.2.1, Fin.cons t.2.1 t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [histories, mem_product, Fintype.mem_piFinset] at hh ⊢
    exact ⟨hh.1 0, hh.2 0, fun i => hh.1 _, fun i => hh.2 _⟩
  · intro t ht
    simp only [histories, mem_product, Fintype.mem_piFinset] at ht ⊢
    exact ⟨Fin.cases ht.1 ht.2.2.1, Fin.cases ht.2.1 ht.2.2.2⟩
  · simp
  · simp
  simp

open scoped Classical in
/-- `distinctFold` is the history sum restricted to births that are distinct and avoid `Bn`. -/
theorem distinctFold_eq_sum (N : ℕ) :
    ∀ (n t : ℕ) (s : ChainState x d Y d₀ u v r B) (Bn : Multiset ℕ),
      distinctFold q A₀ Y d₀ u v r B N n t s Bn =
        ∑ h ∈ histories x d Y d₀ u v r B n, offsetWeight q A₀ B N t s h *
          (if (Bn + newBirths h).Nodup then 1 else 0) *
          chainInit x d Y d₀ u v r B (chainEnd s h) := by
  intro n
  induction n with
  | zero =>
    intro t s Bn
    rw [sum_histories_zero]
    simp only [distinctFold, offsetWeight, newBirths, Fin.prod_univ_succ, Fin.prod_univ_zero,
      mul_one, Fin.val_zero, zero_add, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  | succ n ih =>
    intro t s Bn
    rw [sum_histories_succ]
    simp only [distinctFold, ih, mul_sum]
    refine sum_congr rfl fun c _ => sum_congr rfl fun e _ => sum_congr rfl fun h _ => ?_
    -- the first visit and edge, and the births of the tail
    have h0 : chainVisit (N := n + 1) s (Fin.cons c h.1, Fin.cons e h.2) 0 = s := rfl
    have hw : offsetWeight q A₀ B N t s (N := n + 1) (Fin.cons c h.1, Fin.cons e h.2) =
        chainGhostCoef q x d Y d₀ u v r B N t s c *
          chainEdgeCoef q A₀ x d Y d₀ u v r B N (chainGhostOut x d Y d₀ u v r B s c) e *
          offsetWeight q A₀ B N (t + 1)
            (chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B s c) e) h := by
      simp only [offsetWeight, Fin.prod_univ_succ (n := n + 1), Fin.prod_univ_succ (n := n),
        chainVisit_cons_succ, Fin.cons_succ, Fin.cons_zero, Fin.val_succ, Fin.val_zero,
        ← Fin.succ_castSucc, Fin.castSucc_zero, h0, zero_add]
      simp only [add_assoc, add_comm 1 t]
      ring
    rw [hw, show newBirths (N := n + 1) (Fin.cons c h.1, Fin.cons e h.2) =
        batchBirths c.2 + freshBirths e + newBirths h by
      simp only [newBirths, Fin.sum_univ_succ (n := n + 1), Fin.sum_univ_succ (n := n),
        Fin.cons_zero, Fin.cons_succ]
      abel, chainEnd_cons, ← add_assoc Bn, ← add_assoc Bn]
    -- the running condition is implied by the final one
    by_cases hnd : (Bn + batchBirths c.2 + freshBirths e + newBirths h).Nodup
    · rw [ite_eq_left hnd, ite_eq_left (Multiset.nodup_add.1 hnd).1]
      ring
    · rw [ite_eq_right hnd]
      split_ifs <;> ring

open scoped Classical in
/-- The distinct-birth history sum through the running form. -/
theorem distinctSum_eq_sum_distinctFold (N : ℕ) :
    distinctSum q A₀ x d Y d₀ u v r B N =
      ∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) * chainInit x d Y d₀ u v r B s *
        distinctFold q A₀ Y d₀ u v r B N N 0 s (initBirths s.2.1.1) := by
  rw [distinctSum]
  refine sum_congr rfl fun s _ => ?_
  rw [distinctFold_eq_sum, sum_filter]
  congr 1
  refine sum_congr rfl fun h _ => ?_
  rw [show offsetWeight q A₀ B N 0 s h = chainWeight q A₀ s h by
    simp [offsetWeight, chainWeight]]
  by_cases h0 : chainWeight q A₀ s h = 0
  · simp [h0]
  · rw [birthsDistinct_iff B s h <| length_batchPrimes_le q A₀ B h0]
    split_ifs <;> simp

end Births

end Erdos408.OneSided
