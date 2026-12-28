module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuM3

/-!
# WP-M (E7-B, part 16): the answer of the interior cutter, and the slot registers

* `cut_out`: a path of unwrapped interior keys from the key of the start of the query to a value
  congruent to the key of its end, within one lap, gives the order facts `CutterOK` asks for (the
  first and last keys, consecutive keys, the tiling conjunct).
* `slotOK_edges`: the edges of the pieces of a valid slot lie in its stretch (the RAM's
  translation stays below `2 n`).
* `slotsOf c k`: the slots recorded in the registers `170200 + 5 j …` (`j < k`, flag `1`), in
  order; `SlotSt`: the invariant of the slot registers while the interior cutter calls the chain
  cutter (`SlotSt.keep`, `SlotSt.add`).
* `ee_bound`: a normalized query spans at most one lap.
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open ShootCut (Pc KPath)
/-! ## Indexed facts of a path of unwrapped keys -/

variable {Q P : Polygon} {N E Hγ e₁ k Gγ h₁ e₂ h₂ : ℕ} {x s e : WPos} {V0 V1 Va Vb V V' : ℝ}
  {m : ℕ → ℕ} {c c' : Config}

/-- Consecutive ends of a path of unwrapped keys are congruent. -/
theorem kpath_idx {M : Model} {Q : Polygon} {n : ℝ} : ∀ {V : ℝ} {ps : List Pc} {V' : ℝ},
    KPath M Q n V ps V' → ∀ i (hi : i + 1 < ps.length), ∃ (j j' : ℤ),
      M.key Q (ps[i]'(by omega)).e + j * n = M.key Q (ps[i + 1]'hi).s + j' * n
  | _, [], _, _, i, hi => by grind
  | _, [_], _, _, i, hi => by grind
  | _, pc :: q :: qs, _, ⟨_, V₁, _, ⟨j, hj⟩, hp⟩, i, hi => by
    rcases i with _ | i
    · grind [KPath]
    · have := auto kpath_idx hp i
      grind

/-- Keys of proper positions on the walk lie in `[0, n)`. -/
theorem pkey_bd {M : Model} (hx : M.ProperPos Q N x)
    (he : x.edge < M.W.n) : 0 ≤ M.key Q x ∧ M.key Q x < M.W.n := by
  have hk : M.key Q x = x.edge + M.param Q x := rfl
  have : (x.edge : ℝ) + 1 ≤ M.W.n := by exact_mod_cast he
  constructor <;> linarith [hx.1, hx.2.1, (Nat.cast_nonneg x.edge : (0 : ℝ) ≤ x.edge)]

set_option hygiene false

local macro "obtain_j_3" : tactic => `(tactic| (
    obtain ⟨j, hj⟩ := KPath.last hk hne
    obtain ⟨j', hj'⟩ := he
    exact auto ShootCut.key_eq_of_unw hn0 _ heb (i := j) (j := j')))

/-- **The answer of the interior cutter**: the order facts of `CutterOK` from a path of unwrapped
interior keys within one lap. -/
theorem cut_out {ps : List Pc}
    (hk : KPath P.sheared.interiorModel P.sheared P.sheared.n V0 ps V1)
    (hv : ∀ pc ∈ ps, PcV P P.sheared.interiorModel m E Hγ pc) (hne : ps ≠ [])
    (hs : V0 = P.sheared.interiorModel.key P.sheared s)
    (he : ∃ j : ℤ, V1 = P.sheared.interiorModel.key P.sheared e + j * P.sheared.n)
    (hsb : 0 ≤ P.sheared.interiorModel.key P.sheared s ∧
      P.sheared.interiorModel.key P.sheared s < P.sheared.n)
    (heb : 0 ≤ P.sheared.interiorModel.key P.sheared e ∧
      P.sheared.interiorModel.key P.sheared e < P.sheared.n)
    (hle : V1 ≤ V0 + P.sheared.n) :
    P.sheared.interiorModel.key P.sheared (ps[0]'(List.length_pos_iff.2 hne)).s =
        P.sheared.interiorModel.key P.sheared s ∧
      P.sheared.interiorModel.key P.sheared (ps[ps.length - 1]'(by
        have := List.length_pos_iff.2 hne; omega)).e = P.sheared.interiorModel.key P.sheared e ∧
      (∀ i hi, P.sheared.interiorModel.key P.sheared (ps[i]'(by omega)).e =
        P.sheared.interiorModel.key P.sheared (ps[i + 1]'hi).s) ∧
      (∀ i (hi : i + 1 < ps.length), sideInArc (P.sheared.interiorModel.key P.sheared (ps[i]'(by omega)).s)
        (P.sheared.interiorModel.key P.sheared e) (P.sheared.interiorModel.key P.sheared (ps[i]'(by omega)).e)) := by
  set M := P.sheared.interiorModel with hM
  set Q := P.sheared with hQd
  have hmi : M.W.n = Q.n := mi_n
  have hlen := List.length_pos_iff.2 hne
  have hn0 : (0 : ℝ) < Q.n := lt_of_le_of_lt hsb.1 hsb.2
  have hb : ∀ pc ∈ ps, (0 ≤ M.key Q pc.s ∧ M.key Q pc.s < Q.n) ∧
      (0 ≤ M.key Q pc.e ∧ M.key Q pc.e < Q.n) := by
    grind [PcV, pkey_bd]
  have hget : ∀ i (hi : i < ps.length), ps[i]'hi ∈ ps := by grind
  refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · -- the first key
    obtain ⟨pc, qs, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨⟨i, hi⟩, -⟩ := hk
    exact (ShootCut.key_eq_of_unw hn0 (by grind) hsb (i := i) (j := 0)
      (by grind)).symm.symm
  · -- the last key
    obtain_j_3
  · obtain ⟨j, j', h⟩ := kpath_idx hk i hi
    exact auto ShootCut.key_eq_of_unw
  · have := ShootCut.e6_of_kpath hn0 hk hle hb hne i hi
    have hl : M.key Q (ps.getLast hne).e = M.key Q e := by
      obtain_j_3
    grind

/-! ## The edges of the pieces of a slot -/

/-- **The pieces of a valid slot lie in its stretch**: their edges are at most `ℓ < n` beyond
`g₀`, and the stretch starts at an interior vertex. -/
theorem slotOK_edges {sl : Slot}
    (h : SlotOK P m E Hγ e₁ Va Vb sl) :
    sl.u₀ < P.sheared.n ∧ sl.L + 1 + 7 * sl.q ≤ E ∧ m sl.L = sl.q ∧ 1 ≤ sl.q ∧
      ∀ i, i < sl.q → (rdPc m sl.L i).s.edge - sl.g₀ < P.sheared.n ∧
        (rdPc m sl.L i).e.edge - sl.g₀ < P.sheared.n := by
  obtain ⟨C, ℓ, off, sa, ea, S, -, hq, hq1, hLE, h0, hl, hc, ht, hv, r1, r2, r3, -⟩ := h
  refine ⟨S.hu, hLE, hq, hq1, fun i hi => ?_⟩
  set_ps
  obtain ⟨m1, m2, m3⟩ := auto chain_mono hne r3 _ _ _ _ i
  rw [hget] at m1 m2 m3
  have hp := hv i hi
  obtain ⟨a1, a2, -⟩ := auto str_edge S (by rw [qn']; exact hp.1) (r1.trans m1)
  obtain ⟨b1, b2, -⟩ := auto str_edge S (by rw [qn']; exact hp.2.1) _ (m3.trans r2)
  have hℓ := S.hℓ
  omega

/-! ## The slot registers -/

/-- **Slot `k`** in the registers `170201 + 5 k … 170204 + 5 k` (its flag at `170200 + 5 k`). -/
def slotAt (c : Config) (k : ℕ) : Slot :=
  ⟨c.nreg (170201 + 5 * k), c.nreg (170202 + 5 * k), c.nreg (170203 + 5 * k),
    c.nreg (170204 + 5 * k)⟩

/-- **The recorded slots** among the first `k`, in order. -/
def slotsOf (c : Config) : ℕ → List Slot
  | 0 => []
  | k + 1 => slotsOf c k ++ (if c.nreg (170200 + 5 * k) = 1 then [slotAt c k] else [])

theorem slotsOf_congr {c c' : Config} :
    ∀ {k : ℕ}, (∀ j f, j < k → f < 5 → c'.nreg (170200 + 5 * j + f) = c.nreg (170200 + 5 * j + f)) →
      slotsOf c' k = slotsOf c k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := slotsOf_congr (k := k) fun j f hj hf => auto h j f
    have h0 := auto h k 0
    grind [slotsOf, slotAt]

theorem slotsOf_free {c : Config} {k : ℕ} :
    ∀ {K : ℕ}, k ≤ K → (∀ j, k ≤ j → j < K → c.nreg (170200 + 5 * j) = 0) →
      slotsOf c K = slotsOf c k
  | 0, hk, _ => by grind
  | K + 1, hk, h => by
    rcases hk.lt_or_eq with hk | hk
    · have ih := auto slotsOf_free (K := K) _ fun j h1 h2 => auto h j
      grind [slotsOf]
    grind

/-- Recording slot `k`. -/
theorem slotsOf_rec (hk : k < 4)
    (hfree : ∀ j, k ≤ j → j < 4 → c.nreg (170200 + 5 * j) = 0)
    (hfree' : ∀ j, k + 1 ≤ j → j < 4 → c'.nreg (170200 + 5 * j) = 0)
    (hr : agreesOn r c' c, r < 170200 + 5 * k)
    (hf : c'.nreg (170200 + 5 * k) = 1) :
    slotsOf c' 4 = slotsOf c 4 ++ [slotAt c' k] := by
  rw [auto slotsOf_free, slotsOf_free (by omega) hfree]
  grind [slotsOf, slotsOf_congr]

/-- **The slot state**: the recorded slots form a chain of valid slots from `V0` to `V`, the
slots from `k` on are free, the flags are bits, each slot has at most `Gγ` pieces. -/
structure SlotSt (P : Polygon) (Hγ Gγ e₁ : ℕ) (V0 V : ℝ) (k : ℕ) (c : Config) : Prop where
  ok : SlotsOK P c.nmem (c.nreg ALLOC) Hγ e₁ V0 (slotsOf c 4) V
  free : ∀ j, k ≤ j → j < 4 → c.nreg (170200 + 5 * j) = 0
  bit : ∀ j, j < 4 → c.nreg (170200 + 5 * j) ≤ 1
  qG : ∀ sl ∈ slotsOf c 4, sl.q ≤ Gγ

/-- **The slot state survives** steps keeping the slot registers and the memory below the
allocator, not lowering the allocator. -/
theorem SlotSt.keep {P : Polygon} {Hγ Gγ e₁ : ℕ} {V0 V : ℝ} {k : ℕ} {c c' : Config}
    (h : SlotSt P Hγ Gγ e₁ V0 V k c) (hr : agreesOn r c' c, 170200 ≤ r → r < 170220)
    (hm : sameBelow (c.nreg ALLOC) c'.nmem c.nmem) (ha : c.nreg ALLOC ≤ c'.nreg ALLOC) :
    SlotSt P Hγ Gγ e₁ V0 V k c' := by
  have hs : slotsOf c' 4 = slotsOf c 4 := auto slotsOf_congr
  refine ⟨?_, fun j h1 h2 => ?_, fun j hj => ?_, fun sl hsl => auto h.qG sl⟩
  · rw [hs]; exact h.ok.keep hm ha
  all_goals grind [bit, free]

/-- **Recording slot `k`**: a valid slot from `V` to `V'` with at most `Gγ` pieces. -/
theorem SlotSt.add
    (h : SlotSt P Hγ Gγ e₁ V0 V k c) (hk : k < 4)
    (hr : agreesOn r c' c, (r < 170200 + 5 * k ∨ 170205 + 5 * k ≤ r))
    (hf : c'.nreg (170200 + 5 * k) = 1) (hm : c'.nmem = c.nmem)
    (hs : SlotOK P c.nmem (c.nreg ALLOC) Hγ e₁ V V' (slotAt c' k)) (hq : (slotAt c' k).q ≤ Gγ) :
    SlotSt P Hγ Gγ e₁ V0 V' (k + 1) c' := by
  have hfree' : ∀ j, k + 1 ≤ j → j < 4 → c'.nreg (170200 + 5 * j) = 0 := by grind [free]
  have he := auto slotsOf_rec hk h.free
  refine ⟨?_, hfree', fun j hj => ?_, fun sl hsl => ?_⟩
  · rw [he, hm, show c'.nreg ALLOC = c.nreg ALLOC by grind]; exact h.ok.snoc hs
  · rcases (show j < k ∨ j = k ∨ k < j by omega) with h1 | h1 | h1
    · grind [bit]
    all_goals grind
  · rw [he, List.mem_append, List.mem_singleton] at hsl
    rcases hsl with hsl | rfl
    · exact h.qG sl hsl
    omega

/-- The number of recorded slots is at most `k`. -/
theorem slotsOf_length {c : Config} : ∀ {k : ℕ}, (slotsOf c k).length ≤ k
  | 0 => le_rfl
  | k + 1 => by
    have := slotsOf_length (c := c) (k := k)
    grind [slotsOf]

/-! ## One lap -/

/-- **A normalized query spans at most one lap.** -/
theorem ee_bound (hn : 1 ≤ Q.n)
    (hx : 0 ≤ Q.interiorModel.param Q ⟨e₁, h₁⟩)
    (hy : Q.interiorModel.param Q ⟨e₂, h₂⟩ < 1) :
    (eeOf Q e₁ h₁ e₂ h₂) + Q.interiorModel.param Q ⟨e₂, h₂⟩ ≤
      Q.n + Q.interiorModel.param Q ⟨e₁, h₁⟩ := by
  unfold eeOf
  split_ifs with h0 h1
  · push_cast; have : (1 : ℝ) ≤ Q.n := by exact_mod_cast hn
    linarith
  · grind
  · have : ((WalkEmbed.dOf Q.n e₁ e₂ : ℕ) : ℝ) + 1 ≤ Q.n := by exact_mod_cast (by exact auto Nat.mod_lt)
    linarith
