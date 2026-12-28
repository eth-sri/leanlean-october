module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompProg

/-!
# Tree decomposition (WP-C), part 13: setup and initialisation on the RAM

* `setupS_exec`: the constants and field bases (`DRegs`), the allocator raised by `12`;
* `initS_exec`: every field entry cleared (sizes `1`), then the root visited, active, with the
  root slot; the allocator raised by `19 R`.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs

@[expose] public section

set_option maxHeartbeats 1000000

section setup

variable {P : Polygon} {W : ℕ}

/-- **The setup.** -/
theorem setupS_exec {c : Config} (hw : WordsBounded W c) {B K R CB RB LB : ℕ}
    (hB : c.nreg 60001 = B) (hK : c.nmem B = K) (hR : c.nmem (B + 2) = R)
    (hCB : c.nmem (B + 3) = CB) (hRB : c.nmem (B + 5) = RB) (hLB : c.nmem (B + 7) = LB)
    (hBW : B + 7 ≤ W) (hroom : c.nreg ALLOC + 12 + 20 * R + 3 * K ≤ W) :
    runsEq P W setupS c 38 c', DRegs (c.nreg ALLOC) R K CB RB LB c' ∧
      c'.nreg ALLOC = c.nreg ALLOC ∧
      c'.nreg 60086 = c.nreg ALLOC + 12 + 19 * R + 3 * K ∧ c'.nmem = c.nmem ∧ c'.rreg = c.rreg ∧
      c'.rmem = c.rmem ∧ c'.output = c.output ∧
      (agreesOn r c' c, (r < 60010 ∨ (60032 ≤ r ∧ r < 60086) ∨ (60087 ≤ r ∧ r < 60100) ∨ 60120 ≤ r) →
        r ≠ ALLOC) := by
  have hA : c.nreg 9999 = c.nreg ALLOC := rfl
  unfold setupS
  exec_block
  all_goals first
    | omega
    | (config_simp; simp (config := { failIfUnchanged := false }) only [hB, hR, hK, hA]; omega)
    | skip
  refine ⟨by omega, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · config_simp
  · config_simp
  · config_simp
  · config_simp; grind
  · config_simp; grind
  · config_simp; grind
  · config_simp; grind
  · config_simp; grind
  · rfl
  · config_simp; grind
  · intro f hf
    simp only [fb]
    interval_cases f <;> config_simp <;>
      simp only [hB, hR, hA] <;> omega
  · unfold ALLOC; config_simp
  · grind
  · intro r hr hra
    simp_disch

end setup

end

end Chazelle.Core.DecR

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs

@[expose] public section

theorem DRegs.b {A R K CB RB LB : ℕ} {c : Config} (h : DRegs A R K CB RB LB c) (f : ℕ)
    (hf : f < 20) : c.nreg (60100 + f) = A + 12 + f * R := h.base f hf

section alloc

variable {P : Polygon} {W : ℕ}

end alloc

section init

variable {P : Polygon} {W : ℕ}

theorem initBody_exec {A R K CB RB LB : ℕ} {c : Config} (hw : WordsBounded W c)
    (hR : DRegs A R K CB RB LB c) (hi : c.nreg 60020 < R) (hroom : A + 12 + 20 * R ≤ W) :
    runsEq P W initBody c 9 c', DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      c'.nreg 60020 = c.nreg 60020 + 1 ∧
      ∀ f j, f < 19 → j < R → fv c'.nmem A R f j =
        if j = c.nreg 60020 ∧ (f = 2 ∨ f = 7 ∨ f = 11 ∨ f = 12) then (if f = 7 then 1 else 0)
        else fv c.nmem A R f j := by
  have b2 := auto hR.b 2; have b7 := auto hR.b 7
  have b11 := auto hR.b 11; have b12 := auto hR.b 12
  have o := hR.one
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [b2, b7, b11, b12, o]; omega)
    | skip
  refine ⟨rfl, ?_, by grind, fun f j hf hj => ?_⟩
  · grind [DFr]
  · simp only [b2, b7, b11, b12, hR.zero, o]
    rw [fv_store hi hj, fv_store hi hj, fv_store hi hj, fv_store hi hj]
    grind

/-- The initialisation loop. -/
theorem initLoop_exec {A R K CB RB LB : ℕ} {c : Config} (hw : WordsBounded W c)
    (hR : DRegs A R K CB RB LB c) (h0 : c.nreg 60020 = 0) (hroom : A + 12 + 20 * R ≤ W) :
    runs P W (.whileLtN 60020 60013 initBody) c (11 * R + 2) c',
      WordsBounded W c' ∧ DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      ∀ j, j < R → fv c'.nmem A R 2 j = 0 ∧ fv c'.nmem A R 7 j = 1 ∧ fv c'.nmem A R 11 j = 0 ∧
        fv c'.nmem A R 12 j = 0 := by
  obtain ⟨c', k, e, ⟨hw', hf', hle⟩, htest, hk⟩ := auto Exec.whileLtN_potential (W := W)
    (a := 60020)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ d.nreg 60020 ≤ R ∧
      ∀ j, j < d.nreg 60020 → fv d.nmem A R 2 j = 0 ∧ fv d.nmem A R 7 j = 1 ∧
        fv d.nmem A R 11 j = 0 ∧ fv d.nmem A R 12 j = 0)
    (fun d => 11 * (R - d.nreg 60020)) _
    (fun d ⟨hwd, hfd, hled, hvd⟩ ht => by
      have hRd := hR.frame hfd
      rw [hRd.rR] at ht
      obtain ⟨d', k', e', rfl, hf', hi', hv'⟩ := auto initBody_exec (P := P)
      refine ⟨d', 9, e', ⟨e'.wb_right, hfd.trans hf', by omega, fun j hj => ?_⟩, by omega⟩
      rw [hi'] at hj
      have hjR : j < R := by omega
      rwd [hv', hv', hv',
        hv']
      by_cases e : j = d.nreg 60020
      · simp [e]
      · simp only [e, false_and, ite_false]
        exact auto hvd j)
    ⟨hw, DFr.refl _ _ c, by grind⟩
  rw [(hR.frame hf').rR] at htest
  grind

/-- **The initialisation.** -/
theorem initS_exec {A R K CB RB LB : ℕ} {c : Config} (hw : WordsBounded W c)
    (hR : DRegs A R K CB RB LB c) (hR1 : 1 ≤ R) (hroom : A + 12 + 20 * R ≤ W) :
    runs P W initS c (11 * R + 11) c', WordsBounded W c' ∧ DFr (A + 12) (A + 12 + 19 * R) c c' ∧
      (∀ j, j < R → fv c'.nmem A R 2 j = (if j = 0 then 1 else 0) ∧ fv c'.nmem A R 7 j = 1 ∧
        fv c'.nmem A R 11 j = 0 ∧ fv c'.nmem A R 12 j = 0) ∧
      fv c'.nmem A R 1 0 = 0 ∧ fv c'.nmem A R 13 0 = 1 ∧ fv c'.nmem A R 15 0 = 2 := by
  refine spec_seq (spec_instr (Exec.constN hw 60020 0 (Nat.zero_le _)) fun hw1 => ?_)
  have hf1 : DFr (A + 12) (A + 12 + 19 * R) c
      { c with nreg := upd c.nreg 60020 0 } :=
    auto DFr.nreg
  obtain ⟨c2, k2, e2, hk2, hw2, hf2, hv2⟩ := initLoop_exec (P := P) hw1 (hR.frame hf1)
    (by config_simp) hroom
  have hR2 := (hR.frame hf1).frame hf2
  refine spec_seq ⟨c2, k2, e2, ?_⟩
  have b1 := auto hR2.b 1; have b2 := auto hR2.b 2
  have b13 := auto hR2.b 13; have b15 := auto hR2.b 15
  have z := hR2.zero; have o := hR2.one; have t := hR2.two
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [b1, b2, b13, b15, z]; omega)
    | skip
  refine ⟨by omega, ‹_›, hf1.trans (hf2.trans ⟨fun r hr hra => ?_, rfl, rfl, rfl, fun a ha => ?_⟩),
    fun j hj => ?_, ?_, ?_, ?_⟩
  · grind
  · simp only [b1, b2, b13, b15, z]
    simp_disch
  · simp only [b1, b2, b13, b15, z, o, t]
    simp only [fv_store (show 0 < R by omega) hj]
    grind
  all_goals grind [fv]
