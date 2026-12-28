module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleCuM2

/-!
# WP-M (E7-B, part 15): the slots of the interior cutter

Each call of the chain cutter is recorded as a **slot** `(L, q, g₀, u₀)`: the list address, the
number of pieces, and the stretch of the call (`SlotOK`: a chain arc in a stretch, its pieces
valid and in increasing key order, with unwrapped interior keys from `Va` to `Vb`).  The interior
cutter copies the pieces of its slots, oldest first, translating their ends on the RAM (`trE`,
`trPcR`, `slotPcs`).

* `slotOK_out`: the translated pieces of a slot form a path of unwrapped interior keys from `Va`
  to `Vb` and are valid pieces of the interior walk (`PcV`);
* `slotsOK_out`: the same for a chain of slots (`SlotsOK`).
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open ShootCut (Pc KPath)

/-! ## The translation on the RAM -/

variable {n u₀ g₀ e L i E Hγ e₁ : ℕ} {m m' : ℕ → ℕ}

/-- The translated edge as the RAM computes it. -/
def trE (n u₀ g₀ e : ℕ) : ℕ := if u₀ + (e - g₀) < n then u₀ + (e - g₀) else u₀ + (e - g₀) - n

attribute [grind =] trE

section
variable (hu : u₀ < n)
include hu

theorem trE_eq (he : e - g₀ < n) :
    trE n u₀ g₀ e = (u₀ + (e - g₀)) % n := by
  unfold trE
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

/-- The translated piece as the RAM computes it. -/
def trPcR (n u₀ g₀ : ℕ) (pc : Pc) : Pc :=
  { pc with s := ⟨trE n u₀ g₀ pc.s.edge, pc.s.hgt⟩, e := ⟨trE n u₀ g₀ pc.e.edge, pc.e.hgt⟩ }

theorem trPcR_eq {pc : Pc} (hs : pc.s.edge - g₀ < n)
    (he : pc.e.edge - g₀ < n) : trPcR n u₀ g₀ pc = trPc n u₀ g₀ pc := by
  grind [trP, trPcR, trPc, trE_eq]

end

/-- The words of a piece record. -/
def pcW (pc : Pc) : ℕ → ℕ
  | 0 => pc.s.edge
  | 1 => pc.s.hgt
  | 2 => pc.e.edge
  | 3 => pc.e.hgt
  | 4 => pc.kind
  | 5 => pc.entry
  | _ => pc.x0

/-! ## Slots -/

/-- **A slot**: the list address, the number of pieces, the stretch start in the chain walk and
in the interior walk. -/
structure Slot where
  L : ℕ
  q : ℕ
  g₀ : ℕ
  u₀ : ℕ

/-- The translated pieces of a slot. -/
def slotPcs (m : ℕ → ℕ) (n : ℕ) (sl : Slot) : List Pc :=
  (List.range sl.q).map fun i => trPcR n sl.u₀ sl.g₀ (rdPc m sl.L i)

/-- **A valid slot**: the pieces of a chain arc `[sa, ea]` of the chain `C`, inside a stretch,
valid and in increasing key order, with unwrapped interior keys from `Va` to `Vb`. -/
def SlotOK (P : Polygon) (m : ℕ → ℕ) (E Hγ e₁ : ℕ) (Va Vb : ℝ) (sl : Slot) : Prop :=
  ∃ (C : Chain) (ℓ off : ℕ) (sa ea : WPos), Stretch P.sheared C sl.u₀ sl.g₀ ℓ ∧
    sl.u₀ = (e₁ + off) % P.sheared.n ∧ m sl.L = sl.q ∧ 1 ≤ sl.q ∧ sl.L + 1 + 7 * sl.q ≤ E ∧
    C.model.key P.sheared (rdPc m sl.L 0).s = C.model.key P.sheared sa ∧
    C.model.key P.sheared (rdPc m sl.L (sl.q - 1)).e = C.model.key P.sheared ea ∧
    (∀ i, i + 1 < sl.q → C.model.key P.sheared (rdPc m sl.L i).e =
      C.model.key P.sheared (rdPc m sl.L (i + 1)).s) ∧
    (∀ i, i + 1 < sl.q → sideInArc (C.model.key P.sheared (rdPc m sl.L i).s)
      (C.model.key P.sheared ea) (C.model.key P.sheared (rdPc m sl.L i).e)) ∧
    (∀ i, i < sl.q → PcV P C.model m E Hγ (rdPc m sl.L i)) ∧
    (sl.g₀ : ℝ) ≤ C.model.key P.sheared sa ∧
    C.model.key P.sheared ea ≤ sl.g₀ + ℓ ∧
    C.model.key P.sheared sa < C.model.key P.sheared ea ∧
    Va = (e₁ : ℝ) + off - sl.g₀ + C.model.key P.sheared sa ∧
    Vb = (e₁ : ℝ) + off - sl.g₀ + C.model.key P.sheared ea

theorem rdPc_congr (he : sameBelow E m' m)
    (hi : L + 1 + 7 * i + 7 ≤ E) : rdPc m' L i = rdPc m L i := by
  grind [rdPc]

set_option hygiene false

local macro "obtain_C" : tactic => `(tactic| (
    obtain ⟨C, ℓ, off, sa, ea, S, hu, hq, hq1, hLE, h0, hl, hc, ht, hv, r1, r2, r3, r4, r5⟩ := h))

/-- **A valid slot survives** memory changes at or above its bound. -/
theorem SlotOK.keep {P : Polygon} {m m' : ℕ → ℕ} {E E' Hγ e₁ : ℕ} {Va Vb : ℝ} {sl : Slot}
    (h : SlotOK P m E Hγ e₁ Va Vb sl) (he : sameBelow E m' m) (hE : E ≤ E') :
    SlotOK P m' E' Hγ e₁ Va Vb sl := by
  obtain_C
  have hr : ∀ i, i < sl.q → rdPc m' sl.L i = rdPc m sl.L i := fun i hi =>
    auto rdPc_congr
  refine ⟨C, ℓ, off, sa, ea, S, hu, by grind, hq1, by omega,
    by grind, by grind,
    by grind,
    by grind,
    fun i hi => by rw [hr i hi]; exact (hv i hi).keep he hE, r1, r2, r3, r4, r5⟩

/-- **The translated pieces of a valid slot** form a path of unwrapped interior keys and are
valid pieces of the interior walk. -/
theorem slotOK_out {P : Polygon} {Va Vb : ℝ} {sl : Slot}
    (h : SlotOK P m E Hγ e₁ Va Vb sl) :
    KPath P.sheared.interiorModel P.sheared P.sheared.n Va (slotPcs m P.sheared.n sl) Vb ∧
      (∀ pc ∈ slotPcs m P.sheared.n sl, PcV P P.sheared.interiorModel m E Hγ pc) ∧
      slotPcs m P.sheared.n sl ≠ [] := by
  obtain_C
  set_ps
  -- the order facts in list form
  have hl' : C.model.key P.sheared (ps[ps.length - 1]'(by omega)).e = C.model.key P.sheared ea := by
    grind
  have hpp : ∀ pc ∈ ps, C.model.ProperPos P.sheared P.sheared.n pc.s ∧
      C.model.ProperPos P.sheared P.sheared.n pc.e := by
    intro pc hpc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpc
    rw [hget]
    have := auto hv i
    rw [qn']; exact ⟨this.1, this.2.1⟩
  have hmono := chain_mono hne r3 (by grind) hl' (by grind) (by grind)
  -- the RAM translation is the translation
  have hslot : slotPcs m P.sheared.n sl = ps.map (trPc P.sheared.n sl.u₀ sl.g₀) := by
    unfold slotPcs
    rw [hps, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    obtain ⟨m1, m2, m3⟩ := auto hmono i
    rw [hget] at m1 m2 m3
    obtain ⟨a1, a2, -⟩ := auto str_edge S _ (r1.trans m1)
    obtain ⟨b1, b2, -⟩ := auto str_edge S _ _ (m3.trans r2)
    have hℓ := S.hℓ
    exact auto trPcR_eq S.hu
  refine ⟨?_, fun pc hpc => ?_, ?_⟩
  · rw [hslot, r4, r5]
    exact auto slot_kpath
  · rw [hslot] at hpc
    obtain ⟨pc', hpc', rfl⟩ := List.mem_map.1 hpc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpc'
    obtain ⟨m1, m2, m3⟩ := hmono i hi
    exact auto pcV_tr S _ (r1.trans m1) (m3.trans r2)
  · rw [hslot]; simpa using hne

/-! ## Chains of slots -/

/-- **A chain of valid slots** (oldest first), with unwrapped keys from `V` to `V'`. -/
def SlotsOK (P : Polygon) (m : ℕ → ℕ) (E Hγ e₁ : ℕ) : ℝ → List Slot → ℝ → Prop
  | V, [], V' => V = V'
  | V, sl :: sls, V' => ∃ V₁, SlotOK P m E Hγ e₁ V V₁ sl ∧ SlotsOK P m E Hγ e₁ V₁ sls V'

theorem SlotsOK.keep {P : Polygon} {m m' : ℕ → ℕ} {E E' Hγ e₁ : ℕ} (he : sameBelow E m' m)
    (hE : E ≤ E') : ∀ {V : ℝ} {sls : List Slot} {V' : ℝ}, SlotsOK P m E Hγ e₁ V sls V' →
      SlotsOK P m' E' Hγ e₁ V sls V'
  | _, [], _, h => h
  | _, _ :: _, _, ⟨V₁, h1, h2⟩ => ⟨V₁, h1.keep he hE, SlotsOK.keep he hE h2⟩

theorem SlotsOK.snoc {P : Polygon} {m : ℕ → ℕ} {E Hγ e₁ : ℕ} :
    ∀ {V : ℝ} {sls : List Slot} {V₁ : ℝ}, SlotsOK P m E Hγ e₁ V sls V₁ →
      ∀ {sl : Slot} {V₂ : ℝ}, SlotOK P m E Hγ e₁ V₁ V₂ sl → SlotsOK P m E Hγ e₁ V (sls ++ [sl]) V₂
  | _, [], _, h, _, _, hs => by grind [SlotsOK]
  | _, _ :: _, _, ⟨W₁, h1, h2⟩, _, _, hs => ⟨W₁, h1, SlotsOK.snoc h2 hs⟩

/-- **The translated pieces of a chain of valid slots.** -/
theorem slotsOK_out {P : Polygon} {m : ℕ → ℕ} {E Hγ e₁ : ℕ} :
    ∀ {V : ℝ} {sls : List Slot} {V' : ℝ}, SlotsOK P m E Hγ e₁ V sls V' →
      KPath P.sheared.interiorModel P.sheared P.sheared.n V (sls.flatMap (slotPcs m P.sheared.n)) V' ∧
        (∀ pc ∈ sls.flatMap (slotPcs m P.sheared.n), PcV P P.sheared.interiorModel m E Hγ pc) ∧
        (sls ≠ [] → sls.flatMap (slotPcs m P.sheared.n) ≠ [])
  | _, [], _, h => by simp only [SlotsOK] at h; grind [KPath]
  | _, sl :: sls, _, ⟨V₁, h1, h2⟩ => by
    obtain ⟨k1, v1, n1⟩ := slotOK_out h1
    obtain ⟨k2, v2, -⟩ := slotsOK_out h2
    refine ⟨?_, fun pc hpc => ?_, fun _ => ?_⟩
    · exact k1.append _ k2
    · rw [List.flatMap_cons, List.mem_append] at hpc
      rcases hpc with h | h
      · exact v1 pc h
      · exact v2 pc h
    · simp [n1]
