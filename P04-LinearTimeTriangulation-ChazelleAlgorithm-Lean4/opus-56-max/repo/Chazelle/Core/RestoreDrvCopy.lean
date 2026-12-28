module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreDrvProg

/-!
# WP-E, part 7: the restoration driver — copying the chord list and reserving room

* `copy_exec`: the copy loop writes the `K` chord triples read at `CB + 5 i` to the allocator
  `LB, LB + 3, …` and raises the allocator to `LB + 3 K`;
* `res_exec`: the reservation loop raises the allocator by `3 R`.
-/

namespace Chazelle.Core.Restore

open Machine Programs

@[expose] public section

variable {P : Polygon} {W s a K CB LB A₀ R A : ℕ} {c₀ c : Config}

/-- The copy-loop invariant. -/
structure CopyI (W K CB LB : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  i_le : c.nreg 80030 ≤ K
  src : c.nreg 80031 = CB + 5 * c.nreg 80030
  alloc : c.nreg ALLOC = LB + 3 * c.nreg 80030
  regs : ∀ r, r ≠ 80030 → r ≠ 80031 → r ≠ 80033 → r ≠ ALLOC → c.nreg r = c₀.nreg r
  low : ∀ a, a < LB → c.nmem a = c₀.nmem a
  copied : ∀ i, i < c.nreg 80030 → ∀ j, j < 3 → c.nmem (LB + 3 * i + j) = c₀.nmem (CB + 5 * i + j)
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

theorem copyBody_exec (c : Config) (hw : WordsBounded W c)
    (h31 : c.nreg 80031 = s) (hA : c.nreg ALLOC = a) (h20 : c.nreg 80020 = 1)
    (h22 : c.nreg 80022 = 3) (hs : s + 5 ≤ W) (ha : a + 3 ≤ W) (hi : c.nreg 80030 + 1 ≤ W)
    (hsa : s + 2 < a) :
    runsEq P W copyBody c 13 c', c'.nreg 80031 = s + 5 ∧ c'.nreg ALLOC = a + 3 ∧
      c'.nreg 80030 = c.nreg 80030 + 1 ∧
      c'.nmem = upd (upd (upd c.nmem a (c.nmem s)) (a + 1) (c.nmem (s + 1))) (a + 2)
        (c.nmem (s + 2)) ∧
      keeps c' c [80030, 80031, 80033, ALLOC] ∧
      sameRest c' c := by
  unfold copyBody
  have hA' : c.nreg 9999 = a := hA
  exec_block
  all_goals try (simp (disch := omega) only [Machine.upd_same,
    Machine.upd_other, h31, hA', h20, h22, ALLOC]; omega)
  refine ⟨rfl, ?_, ?_, ?_, ?_, fun r a1 a2 a3 a4 => ?_, rfl, rfl, rfl⟩
  · grind
  · grind
  · grind
  · simp (disch := omega) only [Machine.upd_same,
      Machine.upd_other, h31, hA', h20, ALLOC]
  · simp_disch

theorem copyBody_step
    (hI : CopyI W K CB LB c₀ c) (ht : c.nreg 80030 < K) (h20 : c₀.nreg 80020 = 1)
    (h22 : c₀.nreg 80022 = 3) (hCB : ∀ i, i < K → CB + 5 * i + 4 < LB)
    (hW : LB + 3 * K ≤ W) (hWK : K + 1 ≤ W) :
    ∃ c' k, Exec P W copyBody c c' k ∧ CopyI W K CB LB c₀ c' ∧ k = 13 ∧
      c'.nreg 80030 = c.nreg 80030 + 1 := by
  obtain ⟨i, hi⟩ : ∃ i, c.nreg 80030 = i := by grind
  rw [hi] at ht
  have hCBi := hCB i ht
  have hsrc : c.nreg 80031 = CB + 5 * i := by grind [CopyI.src]
  have hal : c.nreg ALLOC = LB + 3 * i := by grind [CopyI.alloc]
  obtain ⟨c', k, e, hk, r31, rA, r30, hm, R⟩ := auto copyBody_exec (P := P) c hI.wb hsrc
    hal (by grind [CopyI.regs])
    (by grind [CopyI.regs])
  rw [hi] at r30
  refine ⟨c', k, e, ⟨e.wb_right, by omega, by omega, by omega,
    fun r a1 a2 a3 a4 => ?_, fun a ha => ?_, fun i' hi' j hj => ?_, by grind [CopyI.rr],
    by grind [CopyI.rm], by grind [CopyI.out]⟩, hk, by omega⟩
  · grind [CopyI.regs]
  · rwd [hm, Machine.upd_other, Machine.upd_other,
      Machine.upd_other, hI.low a ha]
  · rw [r30] at hi'
    have hs : ∀ j, j < 3 → c.nmem (CB + 5 * i + j) = c₀.nmem (CB + 5 * i + j) :=
      fun j hj => auto hI.low
    rcases Nat.lt_or_ge i' i with hlt | hge
    · rwd [hm, Machine.upd_other, Machine.upd_other,
        Machine.upd_other, hI.copied]
    · have hii : i' = i := by omega
      subst hii
      rw [hm]
      grind

/-- **The copy loop.** -/
theorem copy_exec (hw : WordsBounded W c₀)
    (h13 : c₀.nreg 80013 = K) (h30 : c₀.nreg 80030 = 0) (h31 : c₀.nreg 80031 = CB)
    (hA : c₀.nreg ALLOC = LB) (h20 : c₀.nreg 80020 = 1) (h22 : c₀.nreg 80022 = 3)
    (hCB : ∀ i, i < K → CB + 5 * i + 4 < LB) (hW : LB + 3 * K ≤ W) (hWK : K + 1 ≤ W)
    (hA₀ : A₀ ≤ LB) :
    ∃ c' k, Exec P W copyS c₀ c' k ∧ k ≤ 15 * K + 2 ∧ c'.nreg ALLOC = LB + 3 * K ∧
      c'.nreg 80030 = K ∧
      keeps c' c₀ [80030, 80031, 80033, ALLOC] ∧
      sameBelow LB c'.nmem c₀.nmem ∧
      (∀ i, i < K → ∀ j, j < 3 → c'.nmem (LB + 3 * i + j) = c₀.nmem (CB + 5 * i + j)) ∧
      RF dBands A₀ c₀ c' k := by
  obtain ⟨c', k, e, I', hx, RFl, hk⟩ := whileLtN_frame (a := 80030)
    (b := 80013) (A₀ := A₀)
    (CopyI W K CB LB c₀) (fun c => K - c.nreg 80030) 13
    (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 80030 < K := by
        grind [CopyI.regs]
      obtain ⟨c', k, e, I', hk⟩ := auto copyBody_step (P := P)
      refine ⟨c', k, e, I', ?_, by grind⟩
      -- the frame of one step
      have hb : ∀ r, bandOf r ∉ dBands → r ≠ 80030 ∧ r ≠ 80031 ∧ r ≠ 80033 := fun r hr =>
        ⟨by grind,
         by grind,
         by grind⟩
      refine ⟨fun r hr hra => ?_, fun r _ => by rw [I'.rr, I.rr], fun a ha => ?_,
        fun a _ => by rw [I'.rm, I.rm], by rw [I'.out, I.out], ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hb r hr
        rw [auto I'.regs r, auto I.regs r]
      · rwd [I'.low, I.low]
      all_goals grind [CopyI.alloc]) ⟨hw, by omega, by omega,
      by omega, by omega, by omega,
      by omega, rfl, rfl, rfl⟩
  have hK' : c'.nreg 80030 = K := by
    rw [auto I'.regs 80013, h13] at hx
    have := I'.i_le; omega
  refine ⟨c', k, e, ?_, by grind [CopyI.alloc], hK', I'.regs, I'.low,
    fun i hi j hj => auto I'.copied i _ j, RFl⟩
  omega

/-- The reservation-loop invariant. -/
structure ResI (W R A : ℕ) (c₀ c : Config) : Prop where
  wb : WordsBounded W c
  j_le : c.nreg 80034 ≤ R
  alloc : c.nreg ALLOC = A + 3 * c.nreg 80034
  regs : ∀ r, r ≠ 80034 → r ≠ ALLOC → c.nreg r = c₀.nreg r
  mem : c.nmem = c₀.nmem
  rr : c.rreg = c₀.rreg
  rm : c.rmem = c₀.rmem
  out : c.output = c₀.output

theorem resBody_exec (c : Config) (hw : WordsBounded W c)
    (hA : c.nreg ALLOC = a) (h20 : c.nreg 80020 = 1) (ha : a + 3 ≤ W)
    (hj : c.nreg 80034 + 1 ≤ W) :
    runsEq P W resBody c 4 c', c'.nreg ALLOC = a + 3 ∧
      c'.nreg 80034 = c.nreg 80034 + 1 ∧
      keeps c' c [80034, ALLOC] ∧ c'.nmem = c.nmem ∧
      sameRest c' c := by
  exec_block
  all_goals grind

/-- **The reservation loop.** -/
theorem res_exec (hw : WordsBounded W c₀)
    (h14 : c₀.nreg 80014 = R) (h34 : c₀.nreg 80034 = 0) (hA : c₀.nreg ALLOC = A)
    (h20 : c₀.nreg 80020 = 1) (hW : A + 3 * R ≤ W) (hWR : R + 1 ≤ W) :
    ∃ c' k, Exec P W resS c₀ c' k ∧ k ≤ 6 * R + 2 ∧ c'.nreg ALLOC = A + 3 * R ∧
      keeps c' c₀ [80034, ALLOC] ∧ c'.nmem = c₀.nmem ∧
      RF dBands A₀ c₀ c' k := by
  obtain ⟨c', k, e, I', hx, RFl, hk⟩ := whileLtN_frame (a := 80034)
    (b := 80014) (B := dBands) (A₀ := A₀)
    (ResI W R A c₀) (fun c => R - c.nreg 80034) 4
    (fun _ h => h.wb)
    (fun c I ht => by
      have t : c.nreg 80034 < R := by
        grind [ResI.regs]
      obtain ⟨c', k, e, hk, qa, qj, qr, qm, qrr, qrm, qo⟩ := auto resBody_exec (P := P) c I.wb
        I.alloc (by grind [ResI.regs])
      refine ⟨c', k, e, ⟨e.wb_right, by omega, by omega,
        fun r a1 a2 => by grind [ResI.regs], by grind [ResI.mem],
        by grind [ResI.rr], by grind [ResI.rm], by grind [ResI.out]⟩,
        ⟨by grind, by grind,
          by grind, by grind, qo, by grind [ResI.alloc],
          by grind [ResI.alloc]⟩,
        by grind⟩) ⟨hw, by omega, by omega, by omega, rfl,
      rfl, rfl, rfl⟩
  have hR' : c'.nreg 80034 = R := by
    rw [auto I'.regs 80014, h14] at hx
    have := I'.j_le; omega
  refine ⟨c', k, e, ?_, by grind [ResI.alloc], I'.regs, I'.mem, RFl⟩
  omega
