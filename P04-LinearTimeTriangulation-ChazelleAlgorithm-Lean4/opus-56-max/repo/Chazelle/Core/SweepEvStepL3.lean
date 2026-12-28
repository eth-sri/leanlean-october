module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStepL2
public import Chazelle.Core.SweepEvCount

/-!
# The sweep (WP-D), stage 3: one iteration, the frame and the next key (Task L1)

For one iteration `c → cw → cs → co → c'` that does not finish:

* `stp_co_keep`, `stp_key_keep`, `stp_co_mem`, `stp_c'_mem`, `stp_alloc_mono`: what is kept;
* `stp_key_some`: some candidate exists;
* `stp_next_key`: the next key is beyond the key, a word position, and one of the possible keys
  (`keyS`);
* `meas_lt`, `lC_lt`: the measure decreases, the log has room;
* `stopOff'`, `stops'`, `ptrL'`: the stops and the stop pointer at the next key.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepRam
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

variable {k i : ℕ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ : Config} {J : Merge.Junction} {N₁ N₂ : NF}
  {c cw cs co c' : Config}

/-- The registers kept from the start of the iteration to the configuration after the origins. -/
theorem stp_co_keep (hI : IterRel P J N₁ N₂ c cw cs co c')
    (hk : (600 ≤ k ∧ k < 700) ∨ (2400 ≤ k ∧ k ≤ 2406) ∨ (2430 ≤ k ∧ k ≤ 2459) ∨
      (2600 ≤ k ∧ k ≤ 2699)) : co.nreg (sw k) = c.nreg (sw k) := by
  obtain ⟨hW, -, hR, hB, -⟩ := hI
  obtain ⟨hkp, -⟩ := stp_pre_frame hW hR
  obtain ⟨hregB, -⟩ := hB
  have h := auto stp_batch_keep hR hregB (k := k)
  grind

/-- The registers kept by the next-key step. -/
theorem stp_key_keep (hK : KeyOut P J co c')
    (hk : (600 ≤ k ∧ k < 700) ∨ k = 2430 ∨ (2432 ≤ k ∧ k ≤ 2449) ∨ (2452 ≤ k ∧ k ≤ 2479) ∨
      (2500 ≤ k ∧ k ≤ 2699)) : c'.nreg (sw k) = co.nreg (sw k) :=
  auto hK.1 _ (band_sw_not (by grind))

/-- The registers kept by the whole iteration. -/
theorem stp_iter_keep (hI : IterRel P J N₁ N₂ c cw cs co c')
    (hk : (600 ≤ k ∧ k < 700) ∨ k = 2430 ∨ (2432 ≤ k ∧ k ≤ 2449) ∨ (2452 ≤ k ∧ k ≤ 2459) ∨
      (2600 ≤ k ∧ k ≤ 2699)) : c'.nreg (sw k) = c.nreg (sw k) :=
  (stp_key_keep hI.2.2.2.2 (by omega)).trans (auto stp_co_keep)

/-- The memory beyond the table, below the allocator, up to the configuration after the
origins. -/
theorem stp_co_mem (_L : LoopInv P J N₁ N₂ c₀ c) (hI : IterRel P J N₁ N₂ c cw cs co c') :
    ∀ x, x < c.nreg ALLOC → c.nreg cTB + 6 * N₂.nChords ≤ x → co.nmem x = c.nmem x := by
  obtain ⟨hW, hAl, hR, hB, -⟩ := hI
  obtain ⟨hkp, hmem, -⟩ := stp_pre_frame hW hR
  obtain ⟨-, -, A, hBA⟩ := hB
  have eAs : cs.nreg ALLOC = cw.nreg ALLOC := auto hR.2.2.2
  intro x hx hx'
  rw [auto hBA.memT x, hmem x hx]

section
variable (hI : IterRel P J N₁ N₂ c cw cs co c')
include hI

/-- The allocator grows. -/
theorem stp_alloc_mono :
    c.nreg ALLOC ≤ co.nreg ALLOC ∧ co.nreg ALLOC ≤ c'.nreg ALLOC := by
  obtain ⟨-, hAl, hR, hB, hK⟩ := hI
  have eAs : cs.nreg ALLOC = cw.nreg ALLOC := auto hR.2.2.2
  exact ⟨by have := hB.2.1; omega, hK.2.1⟩

/-- **Some candidate exists** when the iteration does not finish. -/
theorem stp_key_some (hd : c'.nreg dF = 0) :
    co.nreg bF = 1 ∨ co.nreg sP < co.nreg sC ∨ co.nreg wX = 0 := by
  by_contra h
  push Not at h
  have := (auto hI.2.2.2.2.2.2.1).1
  omega

end

section
variable (L : LoopInv P J N₁ N₂ c₀ c) (hI : IterRel P J N₁ N₂ c cw cs co c')
include L hI

/-- The memory beyond the table, below the allocator, outside the new log record, through the
iteration. -/
theorem stp_c'_mem
    (hd : c'.nreg dF = 0) :
    ∀ x, x < c.nreg ALLOC → c.nreg cTB + 6 * N₂.nChords ≤ x →
      (x < c.nreg lB + 7 * c.nreg lC ∨ c.nreg lB + 7 * c.nreg lC + 7 ≤ x) →
      c'.nmem x = c.nmem x := by
  intro x hx h1 h2
  have hA := stp_alloc_mono hI
  have elB : co.nreg lB = c.nreg lB := auto stp_co_keep
  have elC : co.nreg lC = c.nreg lC := auto stp_co_keep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmK⟩ :=
    hI.2.2.2.2.2.2.2 (stp_key_some hI hd)
  grind [stp_co_mem]

/-- The stop offsets after the origins. -/
theorem stp_stopOff_co
    (hi : i < c.nreg sC) : stopOff P J co i = stopOff P J c i :=
  ((iter_stops L hI).2.2.1 i hi)

/-- The stop records after the origins. -/
theorem stp_stopEH_co
    (hi : i < c.nreg sC) : stopE co i = stopE c i ∧ stopH co i = stopH c i := by
  have esB : co.nreg sB = c.nreg sB := auto stp_co_keep
  have hlay := L.lay1
  have hlay2 := L.lay2
  have hlay4 := L.lay4
  grind [stopE, stopH, stp_co_mem]

end

/-- **The next key**: beyond the key, a word position, one of the possible keys. -/
theorem stp_next_key (_E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
    (hI : IterRel P J N₁ N₂ c cw cs co c') (hd : c'.nreg dF = 0) :
    P.keyOff J c < P.keyOff J c' ∧ P.PosW J (c'.nreg kE) (c'.nreg kH) ∧
      P.keyOff J c' ∈ keyS P J N₁ N₂ := by
  have hsome := stp_key_some hI hd
  obtain ⟨esP, esC, -, ewX, ewE⟩ := iter_stops L hI
  have hst := fun {i : ℕ} (hi : i < c.nreg sC) => auto stp_stopEH_co
  obtain ⟨hW, -, hR, hB, hK⟩ := hI
  obtain ⟨hkp, -⟩ := stp_pre_frame hW hR
  obtain ⟨-, -, A, hBA⟩ := hB
  obtain ⟨-, hkey, -⟩ := hK.2.2.2 hsome
  rcases hkey with ⟨hbF, h1, h2⟩ | ⟨hsp, h1, h2⟩ | ⟨hwx, h1, h2⟩
  · -- the best candidate
    obtain ⟨⟨j, hj⟩, hlt⟩ := hBA.bAcc hbF
    obtain ⟨-, hmemF, hAt, -, -, hpw, -⟩ := (hBA.acc _ hj).2.2
    refine ⟨?_, by grind, ?_⟩
    · grind [Polygon.keyOff]
    · rw [show P.keyOff J c' = P.offK J (co.nreg bE) (co.nreg bH) by
          grind [Polygon.keyOff]]
      have hp0 := hpw.2.1.1
      have hp1 := hpw.2.1.2.1
      refine Or.inl ⟨_, ⟨_, hmemF, _, _, hAt, rfl⟩, by positivity, ?_, rfl⟩
      have : ((co.nreg bE : ℕ) : ℝ) + 1 ≤ J.whole.model.W.n := by exact_mod_cast hpw.1
      linarith
  · -- the next stop
    have hi : c.nreg sP < c.nreg sC := by omega
    obtain ⟨eE, eH⟩ := hst hi
    have ho' : P.keyOff J c' = stopOff P J c (c.nreg sP) := by
      grind [Polygon.keyOff, stopOff]
    refine_script
    · rw [ho']
      by_contra h
      have := (L.ptrL _ hi).2 (not_lt.1 h)
      omega
    · rw [h1, h2, esP, eE, eH]
      obtain ⟨rs, ax, hlen, -, hrec, -, -, hpw, -⟩ := L.stops
      obtain ⟨e0, e1, -⟩ := hrec _ (hlen ▸ hi)
      grind [stopE, stopH]
    · rw [ho']
      obtain ⟨e, he, p, t, hA, hoff, -⟩ := stp_stop_cut L hi
      rw [hoff]
      refine Or.inl ⟨_, ⟨e, he, p, t, hA, rfl⟩, by have := hA.2.1; positivity, ?_, rfl⟩
      have : ((p : ℕ) : ℝ) + 1 ≤ J.whole.model.W.n := by exact_mod_cast hA.1
      linarith [hA.2.2.1]
  · -- the window end
    rw [ewX] at hwx
    obtain ⟨rs₁, -, -, -, -, -, -, -, hwin, -⟩ := hW
    obtain ⟨hpw, hlt, hcut⟩ := hwin hwx
    refine ⟨by grind [Polygon.keyOff], by grind, ?_⟩
    rw [show P.keyOff J c' = P.offK J (cw.nreg wE) (cw.nreg wH) by
        grind [Polygon.keyOff]]
    right
    rcases hcut with h | ⟨d⟩
    · exact Or.inl h
    · exact auto Or.inr

section
variable (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (L : LoopInv P J N₁ N₂ c₀ c)
  (hI : IterRel P J N₁ N₂ c cw cs co c') (hd : c'.nreg dF = 0)
include E L hI hd

/-- **The measure decreases** and the log has room. -/
theorem stp_meas_step :
    (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c')).ncard < (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c)).ncard ∧
    c'.nreg lC + (keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c')).ncard ≤ (keyS P J N₁ N₂).ncard + 1 ∧
    c.nreg lC + 1 ≤ logCap N₁ N₂ ∧ c'.nreg lC = c.nreg lC + 1 := by
  obtain ⟨hlt, -, hmem⟩ := auto stp_next_key
  obtain ⟨hfin, hcard⟩ := countTask P J N₁ N₂ E.hP E.hNF₁ E.hNF₂
  have hsub : keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c') ⊂ keyS P J N₁ N₂ ∩ Ioi (P.keyOff J c) :=
    ⟨by grind, fun h => lt_irrefl _ (h (by grind)).2⟩
  have hlt' := ncard_lt_ncard hsub (hfin.subset inter_subset_left)
  have elC : co.nreg lC = c.nreg lC := auto stp_co_keep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlC, -⟩ := hI.2.2.2.2.2.2.2 (stp_key_some hI hd)
  have hm := L.meas
  grind [logCap, keyS]

/-- The stop and auxiliary arrays at the next key. -/
theorem stp_arrays_c' :
    c'.nreg sB = c.nreg sB ∧ c'.nreg aB = c.nreg aB ∧ c'.nreg sC = c.nreg sC ∧
    (∀ x, c.nreg sB ≤ x → x < c.nreg sB + 5 * c.nreg sC → c'.nmem x = c.nmem x) ∧
    (∀ x, c.nreg aB ≤ x → x < c.nreg aB + 5 * c.nreg sC → c'.nmem x = c.nmem x) := by
  have hcap := (auto stp_meas_step).2.2.1
  have l1 := L.lay1
  have l2 := L.lay2
  have l3 := L.lay3
  have l4 := L.lay4
  have l5 := L.lay5
  grind [stp_c'_mem, stp_iter_keep]

/-- **The stops at the next key.** -/
theorem stp_stops_c' :
    (∃ rs ax, StopData P J N₂ c' rs ax) ∧
    ∀ i, i < c.nreg sC → stopE c' i = stopE c i ∧ stopH c' i = stopH c i ∧
      stopOff P J c' i = stopOff P J c i := by
  obtain ⟨esB⟩ := auto stp_arrays_c'
  obtain ⟨rs, ax, hlen, hax, hrec, hrecA, hok, hpw, hauxOK, hbd⟩ := L.stops
  have hEH : ∀ i, i < c.nreg sC → stopE c' i = stopE c i ∧ stopH c' i = stopH c i := by
    grind [stopE, stopH]
  refine ⟨⟨rs, ax, by omega, hax, fun i hi => ?_, fun i hi => ?_, hok, hpw,
    hauxOK, hbd⟩, by grind [stopOff]⟩
  · obtain ⟨a0⟩ := hrec i hi
    grind
  · obtain ⟨a0⟩ := hrecA i hi
    grind

/-- **The stop pointer at the next key.** -/
theorem stp_ptr_c' :
    c.nreg sP ≤ c'.nreg sP ∧ c'.nreg sP ≤ c'.nreg sC ∧
    (∀ i, i < c'.nreg sC → (i < c'.nreg sP ↔ stopOff P J c' i ≤ P.keyOff J c')) ∧
    (∀ i, c.nreg sP ≤ i → i < c'.nreg sP → stopOff P J c i = P.keyOff J c') := by
  obtain ⟨-, -, esC', -⟩ := auto stp_arrays_c'
  have hlt := (auto stp_next_key).1
  obtain ⟨esP, esC, -⟩ := iter_stops L hI
  have hco := fun {i : ℕ} (hi : i < c.nreg sC) => auto stp_stopOff_co
  obtain ⟨-, -, -, k1, k2, k3, k4, -⟩ := (hI.2.2.2.2.2.2.2 (stp_key_some hI hd)).2.2
  rw [esP] at k1 k3
  rw [esC] at k2 k4
  rw [esC']
  have k3' : ∀ i, c.nreg sP ≤ i → i < c'.nreg sP → stopOff P J c i = P.keyOff J c' := by
    grind [Polygon.keyOff, stopOff]
  refine ⟨k1, k2, fun i hi => ?_, k3'⟩
  rw [(((auto stp_stops_c').2) i hi).2.2]
  constructor
  · intro h
    by_cases h' : i < c.nreg sP
    · have := (L.ptrL i hi).1 h'
      linarith
    grind
  · intro h
    by_contra h'
    have hle : stopOff P J c (c'.nreg sP) ≤ P.keyOff J c' :=
      (L.sorted _ i (by omega) hi).trans h
    have hge : P.keyOff J c' ≤ stopOff P J c (c'.nreg sP) := by
      rcases (show c'.nreg sP = c.nreg sP ∨ c.nreg sP < c'.nreg sP by omega) with h0 | h0
      · obtain ⟨-, -, -, hKs, -⟩ := (hI.2.2.2.2.2.2.2 (stp_key_some hI hd))
        grind [Polygon.keyOff, stopOff]
      · rw [← auto k3' (c'.nreg sP - 1)]
        exact auto L.sorted
    grind [Polygon.keyOff, stopOff]
