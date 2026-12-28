module

public import Chazelle.Auto
public import Chazelle.Core.NFBuildPhaseB1

/-!
# WP-C (BuildNF), RAM part 23: the region phase

`regPhase_exec`: from the tables of the main pass (chord table at `CT`, arc table at `AT`,
weights at `WT`), the region phase (counts, records, lists, sequence table, header) writes the
normal form `buildNF M Q L E` at `H`.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs
open BuildNF (cf af chordRec arcRec keyA wA upC dnC)

@[expose] public section

/-- The region phase. -/
def regPhase : Stmt :=
  .instr (.constN 43201 0) ;; zeroLoop ;; .instr (.constN 43201 0) ;;
    arcCntLoop ;; .instr (.constN 43201 0) ;; chCntLoop ;;
      block [.constN 43201 0, .constN 43210 0] ;; regRecLoop ;;
        .instr (.constN 43201 0) ;; arcFillLoop ;; .instr (.constN 43201 0) ;;
          chFillLoop ;; .instr (.constN 43201 0) ;; seqLoop ;; hdrB

/-- The registers the region phase writes. -/
def BregPhase (r : ℕ) : Bool :=
  decide (43201 ≤ r ∧ r < 43232) || decide (r = 40003)

attribute [grind =] BregPhase

theorem wr_regPhase : wrM BregPhase regPhase = true := by
  decide

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The region phase.** -/
theorem regPhase_exec (d : Config) (hw : WordsBounded W d) {D T B H lo hd kd K A : ℕ}
    (C : BConst D T K B H lo hd kd d) (hA : d.nreg 43102 = A) (hAle : A ≤ 2 * K)
    {keyF uF vF wF : ℕ → ℕ}
    (hkey : ∀ j, j < A → d.nmem (H + 12 + 5 * K + 5 * j) = keyF j)
    (hkR : ∀ j, j < A → keyF j < K + 1)
    (hwt : ∀ j, j < A → d.nmem (H + 17 + 28 * K + j) = wF j)
    (hu : ∀ i, i < K → d.nmem (H + 12 + 5 * i + 3) = uF i)
    (hv : ∀ i, i < K → d.nmem (H + 12 + 5 * i + 4) = vF i)
    (huR : ∀ i, i < K → uF i < K + 1) (hvR : ∀ i, i < K → vF i < K + 1)
    (hroom : H + sizeB K ≤ W) :
    ∃ d' k, Exec P W regPhase d d' k ∧ k ≤ 200 * K + 150 ∧ 26 * (K + 1) ≤ k ∧
      WordsBounded W d' ∧ FrameM BregPhase d d' ∧ d'.nreg 40003 = H ∧
      (∀ f, f < 12 → d'.nmem (H + f) = hdrW K A (K + 1) (H + 12) (H + 12 + 5 * K)
        (H + 12 + 15 * K) (H + 17 + 20 * K) (H + 17 + 22 * K) H f) ∧
      (∀ a, (a < H ∨ (H + 12 ≤ a ∧ a < H + 12 + 15 * K)) → d'.nmem a = d.nmem a) ∧
      (∀ r, r < K + 1 → ∀ f, f < 5 → d'.nmem (H + 12 + 15 * K + 5 * r + f) =
        rtv (cntF keyF A) (cnt2F uF vF K) (wmaxF keyF wF A) (5 * r + f)) ∧
      (∀ r, r < K + 1 → ∀ t, t < cntF keyF A r →
        d'.nmem (H + 17 + 22 * K + offF (cntF keyF A) (cnt2F uF vF K) r + t) =
          (lstF keyF A r).getD t 0) ∧
      (∀ r, r < K + 1 → ∀ t, t < cnt2F uF vF K r →
        d'.nmem (H + 17 + 22 * K + (offF (cntF keyF A) (cnt2F uF vF K) r + cntF keyF A r) + t) =
          (lst2F uF vF K r).getD t 0) ∧
      (∀ j, j < A → d'.nmem (H + 17 + 20 * K + j) = j) := by
  set m₃ := d.nmem with hm₃
  have z0 := Exec.constN (P := P) hw 43201 0 (Nat.zero_le _)
  set e₀ := { d with nreg := upd d.nreg 43201 0 } with he₀
  have C₀ : BConst D T K B H lo hd kd e₀ := auto C.frame (Bw := fun r => decide (r = 43201))
  obtain ⟨e₁, k₁, x₁, hk₁, w₁, f₁, m₁⟩ := auto zeroLoop_exec (P := P) e₀ z0.wb_right (m₀ := m₃) (fA := fun r => m₃ (H + 17 + 30 * K + r))
    (fC := fun r => m₃ (H + 17 + 30 * K + (K + 1) + r))
    (fW := fun r => m₃ (H + 17 + 30 * K + 2 * (K + 1) + r)) C₀.rCA C₀.rR C₀.r0 C₀.r1
    _ _ (by grind [regMem])
  have z2 := Exec.constN (P := P) w₁ 43201 0 (Nat.zero_le _)
  set e₂ := { e₁ with nreg := upd e₁.nreg 43201 0 } with he₂
  have C₂ : BConst D T K B H lo hd kd e₂ := auto (auto C₀.frame).frame (Bw := fun r => decide (r = 43201))
  have hA₂ : e₂.nreg 43102 = A := by
    grind
  obtain ⟨e₃, k₃, x₃, hk₃, w₃, f₃, m₃'⟩ := auto arcCntLoop_exec (P := P) e₂ z2.wb_right (m₀ := m₃) C₂.rCA C₂.rR C₂.r1 _ hA₂
    C₂.rAT C₂.rWT
  have z4 := Exec.constN (P := P) w₃ 43201 0 (Nat.zero_le _)
  set e₄ := { e₃ with nreg := upd e₃.nreg 43201 0 } with he₄
  have C₄ : BConst D T K B H lo hd kd e₄ := auto (auto C₂.frame).frame (Bw := fun r => decide (r = 43201))
  obtain ⟨e₅, k₅, x₅, hk₅, w₅, f₅, m₅⟩ := auto chCntLoop_exec (P := P) e₄ z4.wb_right (m₀ := m₃)
    C₄.rCA C₄.rR C₄.r1 C₄.r3 _ C₄.rK C₄.rCT
  have hA₅ : e₅.nreg 43102 = A := by
    grind
  -- abbreviations of the counts
  obtain ⟨cA, hcA⟩ : ∃ f : ℕ → ℕ, f = cntF (fun j => m₃ (H + 12 + 5 * K + 5 * j)) A := by grind
  obtain ⟨cC, hcC⟩ : ∃ f : ℕ → ℕ,
      f = cnt2F (fun i => m₃ (H + 12 + 5 * i + 3)) (fun i => m₃ (H + 12 + 5 * i + 4)) K :=
    by grind
  obtain ⟨wR, hwR⟩ : ∃ f : ℕ → ℕ, f = wmaxF (fun j => m₃ (H + 12 + 5 * K + 5 * j))
      (fun j => m₃ (H + 17 + 28 * K + j)) A := by grind
  rw [← hcA, ← hcC, ← hwR] at m₅
  have hoffR : offF cA cC (K + 1) ≤ A + 2 * K := by
    rw [hcA, hcC]; exact auto offF_R_le
  -- 4. region records
  have y1 := Exec.constN (P := P) w₅ 43201 0 (Nat.zero_le _)
  have y2 := Exec.constN (P := P) y1.wb_right 43210 0 (Nat.zero_le _)
  have X6 : Exec P W (block [.constN 43201 0, .constN 43210 0]) e₅ _ 2 :=
    y1 ;; y2 ;; .skip y2.wb_right
  set e₆ := { ({ e₅ with nreg := upd e₅.nreg 43201 0 }) with
    nreg := upd (upd e₅.nreg 43201 0) 43210 0 } with he₆
  have C₆ : BConst D T K B H lo hd kd e₆ := auto (auto C₄.frame).frame (Bw := fun r => decide (r = 43201 ∨ r = 43210))
  obtain ⟨e₇, k₇, x₇, hk₇, hk₇', w₇, f₇, m₇⟩ := auto regRecLoop_exec (P := P) e₆ X6.wb_right (cA := cA) (cC := cC) C₆.rCA C₆.rR C₆.r1
    _ _ C₆.rRT C₆.rFA
  have hA₇ : e₇.nreg 43102 = A := by
    grind
  obtain ⟨mem₇, hmem₇⟩ : ∃ f : ℕ → ℕ, f = recRMem (regMem m₃ (H + 17 + 30 * K) (K + 1) cA cC wR)
      (H + 12 + 15 * K) (H + 20 + 33 * K) (K + 1) cA cC wR (K + 1) := by grind
  rw [← hmem₇] at m₇
  have r₇ : ∀ a, (a < H + 12 + 15 * K ∨ (H + 17 + 20 * K ≤ a ∧ a < H + 17 + 30 * K)) →
      mem₇ a = m₃ a := fun a ha => by
    rw [hmem₇]; grind [recRMem, regMem]
  have rFA₇ : ∀ r, r < K + 1 → mem₇ (H + 20 + 33 * K + r) = offF cA cC r := fun r hr => by
    rw [hmem₇]; unfold recRMem
    rwd [ite_eq_right, ite_eq_left, show H + 20 + 33 * K + r - (H + 20 + 33 * K) = r by
      omega]
  have rFC₇ : ∀ r, r < K + 1 → mem₇ (H + 20 + 33 * K + (K + 1) + r) = offF cA cC r + cA r :=
    fun r hr => by
    rw [hmem₇]; unfold recRMem
    grind
  have rRT₇ : ∀ r, r < K + 1 → ∀ f, f < 5 →
      mem₇ (H + 12 + 15 * K + 5 * r + f) = rtv cA cC wR (5 * r + f) := fun r hr f hf => by
    rw [hmem₇]; unfold recRMem
    grind
  -- 5. the arc lists
  have z8 := Exec.constN (P := P) w₇ 43201 0 (Nat.zero_le _)
  set e₈ := { e₇ with nreg := upd e₇.nreg 43201 0 } with he₈
  have C₈ : BConst D T K B H lo hd kd e₈ := auto (auto C₆.frame).frame (Bw := fun r => decide (r = 43201))
  have hA₈ : e₈.nreg 43102 = A := by
    grind
  obtain ⟨e₉, k₉, x₉, hk₉, w₉, f₉, a1, a2, a3⟩ := auto arcFillLoop_exec (P := P) e₈ z8.wb_right
    (m₂ := mem₇) (key := fun j => m₃ (H + 12 + 5 * K + 5 * j)) (cC := cC)
    hA₈ C₈.rR C₈.r1 _ C₈.rAT C₈.rFA C₈.rLT
  rw [← hcA] at a1 a2 a3
  have hA₉ : e₉.nreg 43102 = A := by grind
  have hoffA : ∀ r, r < K + 1 → ∀ t, t < cA r → offF cA cC r + t < offF cA cC (K + 1) :=
    fun r hr t ht => by
    have := offF_succ cA cC r
    have := offF_mono cA cC (show r + 1 ≤ K + 1 by omega)
    omega
  have hoffC : ∀ r, r < K + 1 → ∀ t, t < cC r → offF cA cC r + cA r + t < offF cA cC (K + 1) :=
    fun r hr t ht => by
    have := offF_succ cA cC r
    have := offF_mono cA cC (show r + 1 ≤ K + 1 by omega)
    omega
  -- memory after the arc lists, outside the pointers and the arc cells
  have r₉ : ∀ a, (a < H + 17 + 22 * K ∨ H + 17 + 26 * K ≤ a) → (a < H + 20 + 33 * K ∨
      H + 21 + 34 * K ≤ a) → e₉.nmem a = mem₇ a := fun a h1 h2 =>
    auto a3 a _ fun r hr t ht => by grind
  have hu₉ : ∀ i, i < K → e₉.nmem (H + 12 + 5 * i + 3) = uF i := fun i hi => by
    rwd [r₉, r₇, hu i hi]
  have hv₉ : ∀ i, i < K → e₉.nmem (H + 12 + 5 * i + 4) = vF i := fun i hi => by
    rwd [r₉, r₇, hv i hi]
  have ccC : cnt2F (fun i => e₉.nmem (H + 12 + 5 * i + 3)) (fun i => e₉.nmem (H + 12 + 5 * i + 4))
      K = cC := by rw [cnt2F_congr hu₉ hv₉, hcC, cnt2F_congr hu hv]
  -- 6. the chord lists
  have z10 := Exec.constN (P := P) w₉ 43201 0 (Nat.zero_le _)
  set e₁₀ := { e₉ with nreg := upd e₉.nreg 43201 0 } with he₁₀
  have C₁₀ := auto (auto C₈.frame).frame (Bw := fun r => decide (r = 43201))
    (exec_frameM z10 (by decide))
  obtain ⟨e₁₁, k₁₁, x₁₁, hk₁₁, w₁₁, f₁₁, FI⟩ := auto chFillLoop_exec (P := P) e₁₀ z10.wb_right
    (m₃ := e₉.nmem) C₁₀.rK C₁₀.r1 C₁₀.r3
    (by rw [he₁₀]; simp) C₁₀.rCT C₁₀.rFC C₁₀.rLT
    (fun i hi => by rw [hu₉ i hi]; exact huR i hi) (fun i hi => by rw [hv₉ i hi]; exact hvR i hi)
    (fun r hr => by
      rwd [r₉, show H + 21 + 34 * K + r = H + 20 + 33 * K + (K + 1) + r by
        omega, rFC₇ r hr])
    (fun r r' h1 h2 => by
      rw [ccC]
      have := offF_succ cA cC r
      have := offF_mono cA cC (show r + 1 ≤ r' by omega)
      omega)
    (fun r hr t ht => by rw [ccC] at ht; grind)
    (fun r hr t ht => by rw [ccC] at ht; grind)
    (fun r hr => by omega) _ _ (by rw [he₁₀])
  rw [ccC] at FI
  have hA₁₁ : e₁₁.nreg 43102 = A := by
    rwd [f₁₁.1]
    show upd e₉.nreg 43201 0 43102 = A
    rwd [upd_other, hA₉]
  -- 7. the sequence table
  have z12 := Exec.constN (P := P) w₁₁ 43201 0 (Nat.zero_le _)
  set e₁₂ := { e₁₁ with nreg := upd e₁₁.nreg 43201 0 } with he₁₂
  have C₁₂ := auto (auto C₁₀.frame).frame (Bw := fun r => decide (r = 43201))
    (exec_frameM z12 (by decide))
  obtain ⟨e₁₃, k₁₃, x₁₃, hk₁₃, w₁₃, f₁₃, m₁₃⟩ := auto seqLoop_exec (P := P) e₁₂ z12.wb_right
    (by show upd e₁₁.nreg 43201 0 43102 = A; rwd [upd_other, hA₁₁])
    C₁₂.rQT C₁₂.r1 (by rw [he₁₂]; simp)
  have C₁₃ := auto C₁₂.frame
  have hA₁₃ : e₁₃.nreg 43102 = A := by
    rwd [f₁₃.1]
    show upd e₁₁.nreg 43201 0 43102 = A
    rwd [upd_other, hA₁₁]
  -- 8. the header
  obtain ⟨e₁₄, k₁₄, x₁₄, hk₁₄, w₁₄, f₁₄, h40003, hh1, hh2⟩ := auto hdrB_exec (P := P) e₁₃ w₁₃ C₁₃.rH C₁₃.rK hA₁₃ C₁₃.rR C₁₃.rCT
    C₁₃.rAT C₁₃.rRT C₁₃.rQT C₁₃.rLT C₁₃.r0 C₁₃.r1
  have X : Exec P W regPhase d e₁₄ _ :=
    z0 ;; x₁ ;; z2 ;; x₃ ;; z4 ;; x₅ ;; X6 ;; x₇ ;; z8 ;; x₉ ;;
      z10 ;; x₁₁ ;; z12 ;; x₁₃ ;; x₁₄
  -- the memory of `e₁₄` through the later writes
  have back : ∀ a, (a < H ∨ H + 12 ≤ a) → (a < H + 17 + 20 * K ∨ H + 17 + 20 * K + A ≤ a) →
      (a < H + 21 + 34 * K ∨ H + 21 + 34 * K + (K + 1) ≤ a) →
      (∀ r, r < K + 1 → ∀ t, t < cC r → a ≠ H + 17 + 22 * K + (offF cA cC r + cA r) + t) →
      e₁₄.nmem a = e₉.nmem a := fun a h1 h2 h3 h4 => by
    rw [hh2 a h1, m₁₃]
    unfold seqMem
    rwd [ite_eq_right]
    exact FI.rest a h3 h4
  have notch : ∀ a, (a < H + 17 + 22 * K ∨ H + 17 + 26 * K ≤ a) →
      ∀ r, r < K + 1 → ∀ t, t < cC r → a ≠ H + 17 + 22 * K + (offF cA cC r + cA r) + t :=
    fun a ha r hr t ht => by have := hoffC r hr t ht; omega
  have ecA : cA = cntF keyF A := by rw [hcA, cntF_congr hkey]
  have ecC : cC = cnt2F uF vF K := by rw [hcC, cnt2F_congr hu hv]
  refine ⟨e₁₄, _, X, by omega, by omega, w₁₄, exec_frameM X wr_regPhase, h40003, hh1,
    fun a ha => ?_, fun r hr f hf => ?_, fun r hr t ht => ?_, fun r hr t ht => ?_, fun j hj => ?_⟩
  · -- below `H` and the chord and arc tables
    rcases ha with ha | ha
    · rwd [auto back a _ _ _ (notch a (by omega)), r₉,
        r₇]
    · rwd [auto back a _ _ _ (notch a (by omega)), r₉,
        r₇]
  · -- the region table
    rwd [auto back _ _ _ _ (notch _ (by omega)), r₉,
      rRT₇ r hr f hf, ecA, ecC, show wR = wmaxF keyF wF A by rw [hwR, wmaxF_congr hkey hwt]]
  · -- the arc lists
    rw [← ecA] at ht
    rw [← ecA, ← ecC]
    have hlt := hoffA r hr t ht
    rw [auto back _ _ _ _ fun r' hr' t' ht' => by
      rcases Nat.lt_trichotomy r' r with h' | rfl | h'
      · have := offF_succ cA cC r'
        have := offF_mono cA cC (show r' + 1 ≤ r by omega)
        omega
      · omega
      · have := offF_succ cA cC r
        have := offF_mono cA cC (show r + 1 ≤ r' by omega)
        omega, a2 r hr t ht, lstF_congr hkey]
  · -- the chord lists
    rw [← ecC] at ht
    rw [← ecA, ← ecC, auto hh2, m₁₃]
    unfold seqMem
    rwd [ite_eq_right, FI.cells r hr t ht, lst2F_congr hu₉ hv₉]
  · -- the sequence table
    rwd [hh2, m₁₃]
    unfold seqMem
    rw [auto ite_eq_left]
    omega
