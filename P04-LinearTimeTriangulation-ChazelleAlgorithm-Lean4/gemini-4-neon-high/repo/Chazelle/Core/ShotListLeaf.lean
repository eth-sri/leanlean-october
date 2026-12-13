module

public import Chazelle.Core.ShotListCut2
public import Chazelle.Core.SweepPrimAbs

/-!
# Shooting at a list of arcs with holes, part 5: one shot and the running minimum

The **leaf** of the cutting recursion shoots at one piece (level-3 registers `R + 70 … R + 73`)
with the ray shooter `sh` (`ShooterOK`) and keeps the first hit over the pieces shot so far:
flag `R + 20`, position `R + 21`, `R + 22`, and the abscissa record (`absKey`) of its point in
`R + 24 … R + 27`.  Two hits on one ray are compared by abscissa (`absCmp`), in the direction of
the ray (`R + 35`: the bit `σ = 1`).

* `firstHit_union_*`, `noHit_union`: the first hit on a union;
* `BestOK`: the running minimum describes the first hit on the union `S` of the pieces shot;
* `leaf_exec`: one shot extends `S` by the piece.
-/

namespace Chazelle.Core

namespace ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

/-! ## First hits on unions -/

theorem noHit_union {A B : Set Point} {p : Point} {σ : ℝ} (hA : NoHit A p σ) (hB : NoHit B p σ) :
    NoHit (A ∪ B) p σ := fun t ht h => h.elim (hA t ht) (hB t ht)

theorem firstHit_union_left {A B : Set Point} {p : Point} {σ t : ℝ} (hA : FirstHit A p σ t)
    (hB : NoHit B p σ) : FirstHit (A ∪ B) p σ t :=
  ⟨hA.1, Or.inl hA.2.1, fun t' h1 h2 h => h.elim (hA.2.2 t' h1 h2) (hB t' h1)⟩

theorem firstHit_union_right {A B : Set Point} {p : Point} {σ t : ℝ} (hA : NoHit A p σ)
    (hB : FirstHit B p σ t) : FirstHit (A ∪ B) p σ t :=
  ⟨hB.1, Or.inr hB.2.1, fun t' h1 h2 h => h.elim (hA t' h1) (hB.2.2 t' h1 h2)⟩

theorem firstHit_union_le {A B : Set Point} {p : Point} {σ t t' : ℝ} (hA : FirstHit A p σ t)
    (hB : FirstHit B p σ t') (h : t ≤ t') : FirstHit (A ∪ B) p σ t :=
  ⟨hA.1, Or.inl hA.2.1, fun s h1 h2 hs => hs.elim (hA.2.2 s h1 h2)
    (hB.2.2 s h1 (lt_of_lt_of_le h2 h))⟩

theorem firstHit_union_le' {A B : Set Point} {p : Point} {σ t t' : ℝ} (hA : FirstHit A p σ t)
    (hB : FirstHit B p σ t') (h : t' ≤ t) : FirstHit (A ∪ B) p σ t' := by
  have := firstHit_union_le hB hA h
  rwa [Set.union_comm] at this

/-- On a ray, the parameters compare like the abscissae (in the direction of the ray). -/
theorem ray_lt_iff {p : Point} {σ t t' : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    t < t' ↔ (if σ = 1 then (rayPt p σ t).1 < (rayPt p σ t').1
      else (rayPt p σ t').1 < (rayPt p σ t).1) := by
  rcases hσ with rfl | rfl
  · simp
  · simp [rayPt_fst, show (-1 : ℝ) ≠ 1 by norm_num]; constructor <;> intro <;>
      linarith

/-! ## Copying records -/

/-- An abscissa record survives a copy of its four words. -/
theorem absRec_copy {P : Polygon} {c c' : Config} {r r' : ℕ} {x R : ℝ} (h : AbsRec P c r x R)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) (h3 : c'.nreg (r' + 3) = c.nreg (r + 3)) :
    AbsRec P c' r' x R := by
  obtain ⟨hR, hk⟩ := h
  refine ⟨hR, ?_⟩
  rcases hk with ⟨k, hx⟩ | ⟨k, hx⟩ | ⟨k, hx, s, hs, hl, he⟩
  · simp_all
  · simp_all
  · refine Or.inr (Or.inr ⟨h0.trans k, hx, s, ?_, hl, he⟩)
    have e1 : r' + 1 + 1 = r' + 2 := by omega
    have e2 : r + 1 + 1 = r + 2 := by omega
    have e3 : r' + 1 + 2 = r' + 3 := by omega
    have e4 : r + 1 + 2 = r + 3 := by omega
    exact NFLoc.symPtIn_copy hs h1 (by omega) (by omega)

/-- An origin survives a copy of its three words. -/
theorem originIn_copy {c c' : Config} {r r' : ℕ} {o : Origin} (h : OriginIn c r o)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) : OriginIn c' r' o := by
  cases o with
  | sym p => exact NFLoc.symPtIn_copy h h0 h1 h2
  | walk x => exact ⟨h0.trans h.1, h1.trans h.2.1, h2.trans h.2.2⟩

/-! ## The shooter with an edge bound on its hits -/

/-- **`ShooterOK` with the edge of the hit position in range** (spec amendments G9, G10: `ShooterOK`
now states the bound itself, and `shooterOKE_of` gives this contract from it). -/
def ShooterOKE (sh : Stmt) (B : Finset ℕ) (F : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop) : Prop :=
  Meets sh B
    (fun P W c => GoodEnv P ∧ hostWords P.n ≤ W ∧
      X.holds P c.nmem (rd c bShoot 13) (c.nreg ALLOC) ∧
      rd c bShoot 9 ≤ X.cap P c.nmem (rd c bShoot 13) ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bShoot 0) ∧
      (c.nmem (rd c bShoot 0) = 0 → ∀ H C, ChainDescAt c.nmem (rd c bShoot 0 + 1) (Qof P) H C →
        HostRegular (Qof P).n H) ∧
      ∃ M, ModelDescAt c.nmem (rd c bShoot 0) (Qof P) M ∧ Ok P M ∧
        ProperPos M (Qof P) P.n ⟨rd c bShoot 1, rd c bShoot 2⟩ ∧
        ProperPos M (Qof P) P.n ⟨rd c bShoot 3, rd c bShoot 4⟩ ∧
        rd c bShoot 1 < M.W.n ∧ rd c bShoot 3 < M.W.n ∧
        (rd c bShoot 2 = 0 ∨ M.InnerPt (M.pos (Qof P) ⟨rd c bShoot 1, rd c bShoot 2⟩)) ∧
        (rd c bShoot 4 = 0 ∨ M.InnerPt (M.pos (Qof P) ⟨rd c bShoot 3, rd c bShoot 4⟩)) ∧
        M.arcWt (M.key (Qof P) ⟨rd c bShoot 1, rd c bShoot 2⟩)
          (M.key (Qof P) ⟨rd c bShoot 3, rd c bShoot 4⟩) ≤ rd c bShoot 9 ∧
        ∃ o : Origin, o.Lt P.n M ∧ OriginIn c (bandReg bShoot 5) o ∧
          ((∃ p, o = .walk ⟨p, 0⟩) ∨ (M.InnerPt (o.eval M (Qof P)) ∧
            ∀ x, o = .walk x → ProperPos M (Qof P) P.n x)) ∧
          o.eval M (Qof P) ∉ M.arcSet (M.key (Qof P) ⟨rd c bShoot 1, rd c bShoot 2⟩)
            (M.key (Qof P) ⟨rd c bShoot 3, rd c bShoot 4⟩))
    (fun P c c' => ∀ M (o : Origin), ModelDescAt c.nmem (rd c bShoot 0) (Qof P) M →
      OriginIn c (bandReg bShoot 5) o →
        let A := M.arcSet (M.key (Qof P) ⟨rd c bShoot 1, rd c bShoot 2⟩)
          (M.key (Qof P) ⟨rd c bShoot 3, rd c bShoot 4⟩)
        (rd c' bShoot 10 = 1 → ∃ t, FirstHit A (o.eval M (Qof P)) (dirOf (rd c bShoot 8)) t ∧
          ProperPos M (Qof P) P.n ⟨rd c' bShoot 11, rd c' bShoot 12⟩ ∧
          rd c' bShoot 11 < M.W.n ∧
          M.pos (Qof P) ⟨rd c' bShoot 11, rd c' bShoot 12⟩ =
            Visibility.rayPt (o.eval M (Qof P)) (dirOf (rd c bShoot 8)) t) ∧
        (rd c' bShoot 10 ≠ 1 → NoHit A (o.eval M (Qof P)) (dirOf (rd c bShoot 8))))
    (fun _ c => F (rd c bShoot 9))

/-- **`ShooterOK` gives `ShooterOKE`** (the two contracts coincide since amendment G9). -/
theorem shooterOKE_of {sh : Stmt} {B : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (h : ShooterOK sh B F X Ok) : ShooterOKE sh B F X Ok := h

/-! ## The programs -/

/-- The shooter's inputs: model descriptor, the piece, the origin, direction, weight bound and
context. -/
def setList (R : ℕ) : List (ℕ × ℕ) := [(140000, R), (140001, R + 70), (140002, R + 71),
  (140003, R + 72), (140004, R + 73), (140005, R + 3), (140006, R + 4), (140007, R + 5),
  (140008, R + 6), (140009, R + 7), (140013, R + 8)]

/-- Setting up the shooter. -/
def leafSet (R : ℕ) : Stmt := block (copies (setList R))

/-! ## Execution of the blocks -/

/-- A block of copies, with the side conditions of `copies_exec` discharged by `simp`/`omega`. -/
theorem copies_run {P : Polygon} {W : ℕ} (l : List (ℕ × ℕ)) (c : Config) (hw : WordsBounded W c)
    (hd : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) (hnd : (l.map Prod.fst).Nodup) :
    ∃ c', Exec P W (block (copies l)) c c' l.length ∧ (∀ p ∈ l, c'.nreg p.1 = c.nreg p.2) ∧
      FrameB (fun r => (l.map Prod.fst).contains r) c c' := by
  obtain ⟨c', e, h1, h2, h3, h4, h5, h6⟩ := copies_exec l c hw hd hnd
  refine ⟨c', e, h1, fun r hr => h2 r (by simpa using hr), fun r _ => by rw [h3], h4, h5, h6⟩

/-- **Setting up the shooter.** -/
theorem leafSet_exec {P : Polygon} {W : ℕ} {R : ℕ} (hR : RegsOK R) (c : Config)
    (hw : WordsBounded W c) :
    ∃ c' k, Exec P W (leafSet R) c c' k ∧ k = 11 ∧ (∀ p ∈ setList R, c'.nreg p.1 = c.nreg p.2) ∧
      FrameB (fun r => ((setList R).map Prod.fst).contains r) c c' := by
  have h := hR; unfold RegsOK at h
  obtain ⟨c', e, h1, h2⟩ := copies_run (setList R) c hw (by
    simp only [setList, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega)
    (by simp [setList])
  exact ⟨c', _, e, rfl, h1, h2⟩

/-- A register of the caller's block is not written by a primitive. -/
theorem bprim_R' {R : ℕ} (hR : RegsOK R) {r : ℕ} (h1 : R ≤ r) (h2 : r < R + 300) :
    Bprim r = false := by
  have := bprim_R hR (i := r - R) (by omega)
  rwa [show R + (r - R) = r by omega] at this

theorem dirOf_eq_one {v : ℕ} (h : v = 1) : dirOf v = 1 := by simp [dirOf, h]

theorem dirOf_ne_one {v : ℕ} (h : v ≠ 1) : dirOf v = -1 := by simp [dirOf, h]

end

end ShotList

end Chazelle.Core
