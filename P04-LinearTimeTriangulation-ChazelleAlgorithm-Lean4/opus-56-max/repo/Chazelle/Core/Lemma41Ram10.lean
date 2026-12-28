module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.Lemma41Ram9

/-!
# WP-J, part 18: the level array of the next level

`rbS`: walking the back links from the last cell, write the entries `[descriptor, NF]` of the
next level from the end of a fresh array at the allocator (two words per node, the allocator
bumped by two per node).  `rbS_exec`, and `levelAt_of_cells`: the new array holds the level.

Registers: `160094` the new base, `160095` the write pointer, `160096` the cell, `160097` the
counter, `160098`/`160099` scratch; `160064` the number of cells, `160063` the last cell.
-/

namespace Chazelle.Core.L41

open Machine Machine.Stmt Programs Finset

@[expose] public section

variable {c : Config} {p0 e0 t Al B J hp : ℕ} {e m m' : ℕ → ℕ}

/-- The start of the rebuild. -/
def rbInit : Stmt := block [.copyN 160094 9999, .addN 160095 9999 160064,
  .addN 160095 160095 160064, .copyN 160096 160063, .constN 160097 0]

/-- One entry, from the end. -/
def rbBody : Stmt := block [.subN 160095 160095 160080, .loadN 160098 160096,
  .storeN 160095 160098, .addN 160099 160096 160024, .loadN 160098 160099,
  .addN 160099 160095 160024, .storeN 160099 160098, .addN 160099 160096 160080,
  .loadN 160096 160099, .addN 160097 160097 160024, .addN 9999 9999 160080]

/-- **The rebuild of the level array.** -/
def rbS : Stmt := rbInit ;; .whileLtN 160097 160064 rbBody

/-- The registers written by `rbS` (besides the allocator). -/
def RbRG (r : ℕ) : Prop := 160094 ≤ r ∧ r ≤ 160099

/-- The registers written by `rbBody` (besides the allocator). -/
def RbBRG (r : ℕ) : Prop := 160095 ≤ r ∧ r ≤ 160099

attribute [grind =] RbRG RbBRG

section proofs

variable {P : Polygon} {W : ℕ}

section
variable (hw : WordsBounded W c)
include hw

theorem rbBody_exec
    (h95 : c.nreg 160095 = p0) (h96 : c.nreg 160096 = e0) (h97 : c.nreg 160097 = t)
    (hA : c.nreg ALLOC = Al) (h24 : c.nreg 160024 = 1) (h80 : c.nreg 160080 = 2)
    (hp : 2 ≤ p0) (he : e0 + 3 ≤ p0 - 2) (hWp : p0 ≤ W) (hWt : t + 1 ≤ W) (hWA : Al + 2 ≤ W) :
    runsEq P W rbBody c 11 c', WordsBounded W c' ∧
      c'.nreg 160095 = p0 - 2 ∧ c'.nreg 160096 = c.nmem (e0 + 2) ∧ c'.nreg 160097 = t + 1 ∧
      c'.nreg ALLOC = Al + 2 ∧ c'.nmem (p0 - 2) = c.nmem e0 ∧
      c'.nmem (p0 - 2 + 1) = c.nmem (e0 + 1) ∧
      (∀ a, a ≠ p0 - 2 → a ≠ p0 - 2 + 1 → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ RbBRG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  rw_ALLOC
  exec_block
  all_goals try (config_simp; (try simp only [h95, h96, h97, hA, h24, h80]); omega)
  refine ⟨rfl, ‹_›, by grind, by grind, ?_, ?_, ?_, ?_, by grind, by grind, rfl, rfl, rfl⟩
  all_goals grind

theorem rbInit_exec
    (hA : c.nreg ALLOC = B) (h64 : c.nreg 160064 = J) (hW : B + 2 * J ≤ W) :
    runsEq P W rbInit c 5 c', WordsBounded W c' ∧
      c'.nreg 160094 = B ∧ c'.nreg 160095 = B + 2 * J ∧ c'.nreg 160096 = c.nreg 160063 ∧
      c'.nreg 160097 = 0 ∧ (agreesOn r c' c, ¬ RbRG r) ∧
      c'.nmem = c.nmem ∧ sameRest c' c := by
  exec_block
  all_goals grind

/-- The invariant of the rebuild after `t` entries. -/
def RbInv (W : ℕ) (c0 : Config) (B J : ℕ) (e : ℕ → ℕ) (t : ℕ) (c : Config) : Prop :=
  WordsBounded W c ∧ c.nreg 160097 = t ∧ c.nreg 160064 = J ∧ c.nreg 160095 = B + 2 * (J - t) ∧
    c.nreg ALLOC = B + 2 * t ∧ (t < J → c.nreg 160096 = e (J - 1 - t)) ∧
    (∀ k, J - t ≤ k → k < J → c.nmem (B + 2 * k) = c0.nmem (e k) ∧
      c.nmem (B + 2 * k + 1) = c0.nmem (e k + 1)) ∧
    (∀ a, (a < B + 2 * (J - t) ∨ B + 2 * J ≤ a) → c.nmem a = c0.nmem a) ∧
    (agreesOn r c c0, ¬ RbBRG r → r ≠ ALLOC) ∧
    c.rreg = c0.rreg ∧ c.rmem = c0.rmem ∧ c.output = c0.output

set_option maxHeartbeats 16000000 in
/-- **The rebuild.** -/
theorem rbS_exec
    (hA : c.nreg ALLOC = B) (h64 : c.nreg 160064 = J) (h24 : c.nreg 160024 = 1)
    (h80 : c.nreg 160080 = 2) (h63 : 1 ≤ J → c.nreg 160063 = e (J - 1))
    (hcell : ∀ q, q < J → e q + 3 ≤ B) (hlink : ∀ q, q < J → 1 ≤ q → c.nmem (e q + 2) = e (q - 1))
    (hW : B + 2 * J + 1 ≤ W) :
    ∃ c' k, Exec P W rbS c c' k ∧ k ≤ 13 * J + 7 ∧ WordsBounded W c' ∧
      c'.nreg ALLOC = B + 2 * J ∧ c'.nreg ALLOC ≤ c.nreg ALLOC + k ∧ c'.nreg 160094 = B ∧
      (∀ k, k < J → c'.nmem (B + 2 * k) = c.nmem (e k) ∧
        c'.nmem (B + 2 * k + 1) = c.nmem (e k + 1)) ∧
      (∀ a, (a < B ∨ B + 2 * J ≤ a) → c'.nmem a = c.nmem a) ∧
      (agreesOn r c' c, ¬ RbRG r → r ≠ ALLOC) ∧
      sameRest c' c := by
  have_hAl
  obtain ⟨c1, k1, e1, hk1, hw1, i94, i95, i96, i97, fr1, hm1, hrr1⟩ :=
    auto rbInit_exec (P := P)
  obtain ⟨c', k, e', ⟨t, ⟨hw', h97', h64', h95', hA', h96', hent, hout⟩, htJ⟩,
      htest, hk, hψ⟩ :=
    whileLtN_potential_lb' (P := P) (W := W) (a := 160097) (b := 160064) (body := rbBody)
      (fun c => ∃ t, RbInv W c1 B J e t c ∧ t ≤ J) (fun c => 13 * (J - c.nreg 160097))
      (fun c => c.nreg ALLOC) (fun c ⟨t, h, _⟩ => h.1)
      (fun c2 ⟨t, ⟨hw2, h97, h64c, h95, hA2, h96, hent, hout, fr2, hrr2, hrm2, ho2⟩, htJ⟩ htest => by
        rw [h97, h64c] at htest
        set kk := J - 1 - t with hkk
        have hek := auto hcell kk
        obtain ⟨c3, k3, e3, hk3, hw3, q95, q96, q97, qA, qm0, qm1, qm, fr3⟩ :=
          auto rbBody_exec (P := P) hw2 h95 (h96 htest)
        have q64 : c3.nreg 160064 = J := by
          grind
        refine ⟨c3, k3, e3, ⟨t + 1, ⟨hw3, q97, q64, by omega, by omega,
          fun ht1 => ?_, fun k a1 a2 => ?_, fun a ha => ?_, by grind⟩, by omega⟩, ?_, by omega⟩
        · rwd [q96, hout _ (auto Or.inl), hm1, hlink]
          grind
        · rcases Nat.lt_or_ge k (J - t) with hk | hk
          · have hkq : k = kk := by omega
            subst hkq
            refine ⟨?_, ?_⟩
            · rw [show B + 2 * (J - 1 - t) = B + 2 * (J - t) - 2 by omega, qm0,
                hout _ (auto Or.inl), hm1]
            · rw [show B + 2 * (J - 1 - t) + 1 = B + 2 * (J - t) - 2 + 1 by omega, qm1,
                hout _ (auto Or.inl), hm1]
          · rwd [qm, qm]
            grind
        · rwd [qm]; grind
        all_goals grind)
      ⟨0, ⟨hw1, i97, by grind, by omega,
        by grind,
        by grind, by omega,
        by omega, by omega, rfl, rfl, rfl⟩, Nat.zero_le _⟩
  have hk' : k ≤ 13 * J + 2 := by
    omega
  have hA1 : c1.nreg ALLOC = B := by grind
  refine ⟨c', k1 + k, e1 ;; e', by omega, hw', by omega, by omega,
    by grind,
    fun k hk => ?_, by grind⟩
  · rw [← hm1]; exact auto hent k
  all_goals grind

end

end proofs

/-- **The new array holds the next level.** -/
theorem levelAt_of_cells {P : Polygon} {ns : List Shp}
    (hc : CellSt P m B hp ns e)
    (hent : ∀ k, k < ns.length → m' (B + 2 * k) = m (e k) ∧ m' (B + 2 * k + 1) = m (e k + 1))
    (hout : sameBelow B m' m) : LevelAt P m' (B + 2 * ns.length) B hp ns := by
  intro k hk
  obtain ⟨-, -, C, h1, h2, h3⟩ := hc k hk
  refine ⟨C, h1, h2, ?_⟩
  rw [(hent k hk).1, (hent k hk).2]
  exact auto (h3.agree hout).mono
