module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFDecompRamRound

/-!
# Tree decomposition (WP-C), part 20: the loop of rounds on the RAM

* `rinv_start`: the round invariant at round `0` for any state with nothing removed or pending,
  the root active with the root slot, and no finished leaf;
* `rounds_le_self`: at most `K` rounds;
* `roundsS_exec`: the loop of rounds ends with the round invariant and no active component.
-/

namespace Chazelle.Core.DecR

open Machine Machine.Stmt Programs Chazelle.Core.Dec

@[expose] public section

section start

variable {R K D : ℕ} {up dn ord pos prg pch isdn chOf : ℕ → ℕ}

section
variable (h : Rooted R K up dn ord pos prg pch)
include h

/-- With nothing removed, the root is the only top. -/
theorem istop_start {rem : ℕ → ℕ}
    (hrem : ∀ e, e < K → rem e = 0) {t : ℕ} (ht : t < R) : IsTop pch rem t ↔ t = 0 := by
  constructor
  · rintro (h0 | h1)
    · omega
    · by_contra h0
      have := hrem _ (h.pch_lt t ht h0)
      omega
  · intro h0; exact Or.inl h0

/-- **The invariant at the start**, for any state agreeing with `rs0` where it matters. -/
theorem rinv_start {σ : RS}
    (hrem : ∀ e, e < K → σ.rem e = 0) (hpend : ∀ e, e < K → σ.pend e = 0)
    (hact : σ.act 0 = 1) (hside : σ.side 0 = 2) (hfin : σ.fin = 0)
    (gc : ℕ → Finset ℕ) (cr : ℕ → ℕ) :
    RInv R K D prg pch isdn chOf 0 σ gc cr where
  i0 e he hp := by grind
  i1 e he hr := by grind
  i2 e he hr := by grind
  i3 e he hp := by grind
  i4 t ht htop _ := by
    grind [istop_start]
  i5 t ht htop hact' := by
    grind [istop_start]
  i6 t _ _ _ := by
    refine ⟨?_, Or.inl rfl⟩
    have := h.hR
    simp only [Function.iterate_zero, id]
    grind [sub, sz]
  i7 _ := by grind
  i8 hj := by omega
  i9 := by
    rw [hfin]
    symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    grind [istop_start]

end

/-- At most `K` rounds. -/
theorem rounds_le_self (D K : ℕ) : rounds D K ≤ K := by
  have key : ∀ i, (hstep D)^[i] K + i ≤ K ∨ (hstep D)^[i] K = 0 := by
    intro i
    induction i with
    | zero => left; simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.eq_zero_or_pos ((hstep D)^[i] K) with h0 | hpos
      · right; rw [h0]; have := hstep_le D 0; omega
      · rcases ih with ih | ih
        · left; have := hstep_lt D _ hpos; omega
        omega
  exact auto Nat.find_min'

end start

section loopram

variable {P : Polygon} {W : ℕ} {A R K D CB RB LB : ℕ}

/-- **The loop of rounds.** -/
theorem roundsS_exec {c : Config} (hw : WordsBounded W c) (hR : DRegs A R K CB RB LB c)
    (hAW : A + 12 + 20 * R ≤ W) {up dn pos : ℕ → ℕ} {mB : ℕ → ℕ}
    (h : Rooted R K up dn (tv mB A R 1) pos (tv mB A R 3) (tv mB A R 4))
    (hch : ∀ e, e < K → tv mB A R 6 e < R ∧ tv mB A R 6 e ≠ 0 ∧ tv mB A R 4 (tv mB A R 6 e) = e)
    (hdeg : ∀ v, v < R →
      (kids R (tv mB A R 3) (tv mB A R 4) rem0 v).card + (if v = 0 then 0 else 1) ≤ D)
    (hst : Stat mB c.nmem A R) (h7 : ∀ u, u < R → fv c.nmem A R 7 u = 1)
    (h11 : ∀ u, u < R → fv c.nmem A R 11 u = 0) (h12 : ∀ u, u < R → fv c.nmem A R 12 u = 0)
    (h13 : fv c.nmem A R 13 0 = 1) (h15 : fv c.nmem A R 15 0 = 2) :
    runs P W roundsS c ((175 * R + 45) * (rounds D K + 1) + 5) c',
      WordsBounded W c' ∧ DFr (A + 12) (A + 12 + 19 * R) c c' ∧ Stat mB c'.nmem A R ∧
      ∃ j gc cr, RInv R K D (tv mB A R 3) (tv mB A R 4) (tv mB A R 5) (tv mB A R 6) j
        (rsOf c'.nmem A R (c'.nreg 60024) (c'.nreg 60023)) gc cr ∧
      ∀ t, t < R → IsTop (tv mB A R 4) (rsOf c'.nmem A R (c'.nreg 60024) (c'.nreg 60023)).rem t →
        (rsOf c'.nmem A R (c'.nreg 60024) (c'.nreg 60023)).act t ≠ 1 := by
  have_hKR
  have_hR0
  have hrK := rounds_le_self D K
  unfold roundsS
  -- the three counters
  have e1 := Exec.constN (P := P) hw 60022 0 (Nat.zero_le _)
  set c1 := { c with nreg := upd c.nreg 60022 0 } with hc1
  have e2 := Exec.constN (P := P) e1.wb_right 60023 0 (Nat.zero_le _)
  set c2 := { c1 with nreg := upd c1.nreg 60023 0 } with hc2
  have e3 := Exec.constN (P := P) e2.wb_right 60024 0 (Nat.zero_le _)
  set c3 := { c2 with nreg := upd c2.nreg 60024 0 } with hc3
  have eB : Exec P W (block [.constN 60022 0, .constN 60023 0, .constN 60024 0]) c c3 3 :=
    e1 ;; e2 ;; e3 ;; .skip e3.wb_right
  have hf3 : DFr (A + 12) (A + 12 + 19 * R) c c3 :=
    auto DFr.nreg
  have m3 : c3.nmem = c.nmem := rfl
  have r22 : c3.nreg 60022 = 0 := by grind
  have r23 : c3.nreg 60023 = 0 := by grind
  have hI0 : RInv R K D (tv mB A R 3) (tv mB A R 4) (tv mB A R 5) (tv mB A R 6) 0
      (rsOf c3.nmem A R (c3.nreg 60024) (c3.nreg 60023)) (fun _ => ∅) (fun _ => 0) :=
    rinv_start h (fun e he => by
        show tv c3.nmem A R 11 e = 0
        grind [tv])
      (fun e he => by
        show tv c3.nmem A R 12 e = 0
        grind [tv])
      (by show tv c3.nmem A R 13 0 = 1; grind [tv])
      (by show tv c3.nmem A R 15 0 = 2; grind [tv])
      (by grind [rsOf]) _ _
  -- the loop
  obtain ⟨c', k, e, ⟨hw', hf', hst', h7', hjr, j, hjd, gc, cr, hI'⟩, htest, hk⟩ :=
    auto Exec.whileLtN_potential (W := W) (a := 60023)
    (fun d => WordsBounded W d ∧ DFr (A + 12) (A + 12 + 19 * R) c d ∧ Stat mB d.nmem A R ∧
      (∀ u, u < R → fv d.nmem A R 7 u = 1) ∧ d.nreg 60022 ≤ rounds D K + 1 ∧
      ∃ j, d.nreg 60022 = j ∧ ∃ gc cr, RInv R K D (tv mB A R 3) (tv mB A R 4) (tv mB A R 5)
        (tv mB A R 6) j (rsOf d.nmem A R (d.nreg 60024) (d.nreg 60023)) gc cr)
    (fun d => (175 * R + 45) * (rounds D K + 1 - d.nreg 60022)) _
    (fun d ⟨hwd, hfd, hstd, h7d, hjd, j, hjdef, gc, cr, hId⟩ ht => by
      have hRd := hR.frame hfd
      rw [hRd.rR] at ht
      obtain ⟨t, ht1, ht2, ht3⟩ := (fin_lt_iff h hId).1 ht
      have hjr := auto le_rounds_of_active
      obtain ⟨d', k', e', hk', hw'', hf'', hst'', h7'', hj'', gc', cr', hI''⟩ :=
        auto roundBody_exec (P := P)
      refine ⟨d', k', e', ⟨hw'', hfd.trans hf'', hst'', h7'', by omega, j + 1, hj'', gc', cr',
        hI''⟩, ?_⟩
      rw [hj'', hjdef]
      have : rounds D K + 1 - j = (rounds D K + 1 - (j + 1)) + 1 := by omega
      rw [this, Nat.mul_add]
      omega)
    ⟨e3.wb_right, hf3, by exact hst, by exact h7, by omega, 0, r22, _, _, hI0⟩
  have hR' := hR.frame hf'
  rw [hR'.rR] at htest
  subst hjd
  refine ⟨c', 3 + k, eB ;; e, by grind, hw', hf', hst', _, gc, cr, hI', fun t ht htop hact => htest (auto (fin_lt_iff h hI').2)⟩
