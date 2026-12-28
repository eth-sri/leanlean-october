module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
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

namespace Chazelle.Core.ShotList

open Machine Machine.Stmt Programs SignK SweepPrim
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

@[expose] public section

/-! ## First hits on unions -/

variable {A B S : Set Point} {p z : Point} {σ t t' x xc xb Rd : ℝ} {P : Polygon} {c c' : Config}
  {r r' R W u v s : ℕ} {H : Host} {C : Chain}

theorem noHit_union (hA : NoHit A p σ) (hB : NoHit B p σ) :
    NoHit (A ∪ B) p σ := fun t ht h => h.elim (hA t ht) (hB t ht)

theorem firstHit_union_left (hA : FirstHit A p σ t)
    (hB : NoHit B p σ) : FirstHit (A ∪ B) p σ t :=
  ⟨hA.1, Or.inl hA.2.1, fun t' h1 h2 h => h.elim (hA.2.2 t' h1 h2) (hB t' h1)⟩

theorem firstHit_union_right (hA : NoHit A p σ)
    (hB : FirstHit B p σ t) : FirstHit (A ∪ B) p σ t :=
  ⟨hB.1, Or.inr hB.2.1, fun t' h1 h2 h => h.elim (hA t' h1) (hB.2.2 t' h1 h2)⟩

section
variable (hA : FirstHit A p σ t) (hB : FirstHit B p σ t')
include hA hB

theorem firstHit_union_le
    (h : t ≤ t') : FirstHit (A ∪ B) p σ t :=
  ⟨hA.1, Or.inl hA.2.1, fun s h1 h2 hs => hs.elim (hA.2.2 s h1 h2)
    (hB.2.2 s h1 (lt_of_lt_of_le h2 h))⟩

theorem firstHit_union_le'
    (h : t' ≤ t) : FirstHit (A ∪ B) p σ t' := by
  grind [FirstHit]

end

/-- On a ray, the parameters compare like the abscissae (in the direction of the ray). -/
theorem ray_lt_iff (hσ : σ = 1 ∨ σ = -1) :
    t < t' ↔ (if σ = 1 then (rayPt p σ t).1 < (rayPt p σ t').1
      else (rayPt p σ t').1 < (rayPt p σ t).1) := by
  rcases_hσ

/-! ## Copying records -/

/-- An abscissa record survives a copy of its four words. -/
theorem absRec_copy {R : ℝ} (h : AbsRec P c r x R)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) (h3 : c'.nreg (r' + 3) = c.nreg (r + 3)) :
    AbsRec P c' r' x R := by
  obtain_hR
  · grind
  · grind
  · refine_inr

/-- An origin survives a copy of its three words. -/
theorem originIn_copy {o : Origin} (h : c.OriginIn r o)
    (h0 : c'.nreg r' = c.nreg r) (h1 : c'.nreg (r' + 1) = c.nreg (r + 1))
    (h2 : c'.nreg (r' + 2) = c.nreg (r + 2)) : c'.OriginIn r' o := by
  cases o with
  | sym p => exact auto NFLoc.symPtIn_copy
  | walk x => grind [Config.OriginIn]

/-! ## The shooter with an edge bound on its hits -/

/-- **`ShooterOK` with the edge of the hit position in range** (spec amendments G9, G10: `ShooterOK`
now states the bound itself, and `shooterOKE_of` gives this contract from it). -/
def ShooterOKE (sh : Stmt) (B : Finset ℕ) (F : ℕ → ℕ) (X : MemCtx)
    (Ok : Polygon → Model → Prop) : Prop :=
  Meets sh B
    (fun P W c => P.GoodEnv ∧ hostWords P.n ≤ W ∧
      X.holds P c.nmem (rd c bShoot 13) (c.nreg ALLOC) ∧
      rd c bShoot 9 ≤ X.cap P c.nmem (rd c bShoot 13) ∧
      ModelDescWF P (c.nreg ALLOC) c.nmem (rd c bShoot 0) ∧
      (c.nmem (rd c bShoot 0) = 0 → ∀ H C, ChainDescAt c.nmem (rd c bShoot 0 + 1) P.sheared H C →
        HostRegular P.sheared.n H) ∧
      ∃ M, ModelDescAt c.nmem (rd c bShoot 0) P.sheared M ∧ Ok P M ∧
        M.ProperPos P.sheared P.n ⟨rd c bShoot 1, rd c bShoot 2⟩ ∧
        M.ProperPos P.sheared P.n ⟨rd c bShoot 3, rd c bShoot 4⟩ ∧
        rd c bShoot 1 < M.W.n ∧ rd c bShoot 3 < M.W.n ∧
        (rd c bShoot 2 = 0 ∨ M.InnerPt (M.pos P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)) ∧
        (rd c bShoot 4 = 0 ∨ M.InnerPt (M.pos P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩)) ∧
        M.arcWt (M.key P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)
          (M.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩) ≤ rd c bShoot 9 ∧
        ∃ o, o.Lt P.n M ∧ c.OriginIn (bandReg bShoot 5) o ∧
          ((∃ p, o = .walk ⟨p, 0⟩) ∨ (M.InnerPt (o.eval M P.sheared) ∧
            ∀ x, o = .walk x → M.ProperPos P.sheared P.n x)) ∧
          o.eval M P.sheared ∉ M.arcSet (M.key P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)
            (M.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩))
    (fun P c c' => ∀ M o, ModelDescAt c.nmem (rd c bShoot 0) P.sheared M →
      c.OriginIn (bandReg bShoot 5) o →
        let A := M.arcSet (M.key P.sheared ⟨rd c bShoot 1, rd c bShoot 2⟩)
          (M.key P.sheared ⟨rd c bShoot 3, rd c bShoot 4⟩)
        (rd c' bShoot 10 = 1 → ∃ t, FirstHit A (o.eval M P.sheared) (dirOf (rd c bShoot 8)) t ∧
          M.ProperPos P.sheared P.n ⟨rd c' bShoot 11, rd c' bShoot 12⟩ ∧
          rd c' bShoot 11 < M.W.n ∧
          M.pos P.sheared ⟨rd c' bShoot 11, rd c' bShoot 12⟩ =
            Visibility.rayPt (o.eval M P.sheared) (dirOf (rd c bShoot 8)) t) ∧
        (rd c' bShoot 10 ≠ 1 → NoHit A (o.eval M P.sheared) (dirOf (rd c bShoot 8))))
    fun _ c => F (rd c bShoot 9)

/-- **`ShooterOK` gives `ShooterOKE`** (the two contracts coincide since amendment G9). -/
theorem shooterOKE_of {sh : Stmt} {B : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (h : ShooterOK sh B F X Ok) : ShooterOKE sh B F X Ok := h

/-! ## The running minimum -/

/-- **The running minimum** at `R` describes the first hit of the ray from `z` in direction `σ`
on `S` (in the chain model `M` of `C`). -/
def BestOK (P : Polygon) (C : Chain) (R : ℕ) (c : Config) (S : Set Point) (z : Point) (σ : ℝ) :
    Prop :=
  c.nreg (R + 20) ≤ 1 ∧
    (c.nreg (R + 20) = 1 → ∃ t, FirstHit S z σ t ∧
      C.model.ProperPos P.sheared P.n ⟨c.nreg (R + 21), c.nreg (R + 22)⟩ ∧
      c.nreg (R + 21) < C.model.W.n ∧
      C.model.pos P.sheared ⟨c.nreg (R + 21), c.nreg (R + 22)⟩ = rayPt z σ t ∧
      AbsRec P c (R + 24) (rayPt z σ t).1 C.radius) ∧
    (c.nreg (R + 20) ≠ 1 → NoHit S z σ)

/-! ## The programs -/

/-- The shooter's inputs: model descriptor, the piece, the origin, direction, weight bound and
context. -/
def setList (R : ℕ) : List (ℕ × ℕ) := [(140000, R), (140001, R + 70), (140002, R + 71),
  (140003, R + 72), (140004, R + 73), (140005, R + 3), (140006, R + 4), (140007, R + 5),
  (140008, R + 6), (140009, R + 7), (140013, R + 8)]

/-- Setting up the shooter. -/
def leafSet (R : ℕ) : Stmt := block (copies (setList R))

/-- The candidate's position and the inputs of `absKey`. -/
def keyList (R : ℕ) : List (ℕ × ℕ) := [(R + 244, 140011), (R + 245, 140012), (50200, R + 34),
  (50201, 140011), (50202, 140012)]

/-- The candidate's abscissa record. -/
def recList (R : ℕ) : List (ℕ × ℕ) :=
  [(R + 240, 50210), (R + 241, 50211), (R + 242, 50212), (R + 243, 50213)]

/-- The candidate: its position into `R + 244`, `R + 245`, its abscissa record into
`R + 240 … R + 243`. -/
def leafKey (R : ℕ) : Stmt :=
  block (copies (keyList R)) ;; absKey ;; block (copies (recList R))

/-- The copies accepting the candidate. -/
def accList (R : ℕ) : List (ℕ × ℕ) := [(R + 21, R + 244), (R + 22, R + 245), (R + 24, R + 240),
  (R + 25, R + 241), (R + 26, R + 242), (R + 27, R + 243)]

/-- Accept the candidate. -/
def leafAcc (R : ℕ) : Stmt := .instr (.constN (R + 20) 1) ;; block (copies (accList R))

/-- Two abscissa records into the inputs of `absCmp`. -/
def cmpLoad (R u v : ℕ) : List (ℕ × ℕ) := [(50201, R + u), (50202, R + u + 1),
  (50203, R + u + 2), (50204, R + u + 3), (50205, R + v), (50206, R + v + 1),
  (50207, R + v + 2), (50208, R + v + 3)]

/-- The bits `cand < best` (`R + 246`) and `best < cand` (`R + 247`) of the abscissae. -/
def leafCmp (R : ℕ) : Stmt :=
  block (copies (cmpLoad R 240 24)) ;; absCmp ;; block [.copyN (R + 246) 50210] ;;
    block (copies (cmpLoad R 24 240)) ;; absCmp ;; block [.copyN (R + 247) 50210]

/-- Accept if the candidate comes first along the ray. -/
def leafDec (R : ℕ) : Stmt :=
  .ifLtN (R + 30) (R + 35) (.ifLtN (R + 30) (R + 246) (leafAcc R) .skip)
    (.ifLtN (R + 30) (R + 247) (leafAcc R) .skip)

/-- A hit: accept it if there is no minimum yet, else compare. -/
def leafHit (R : ℕ) : Stmt :=
  leafKey R ;; .ifLtN (R + 20) (R + 31) (leafAcc R) (leafCmp R ;; leafDec R)

/-- **The leaf**: one shot at the piece of level `3`, and the running minimum. -/
def leaf (sh : Stmt) (R : ℕ) : Stmt :=
  leafSet R ;; sh ;; .ifLtN (R + 31) 140010 .skip (.ifLtN 140010 (R + 31) .skip
    (leafHit R))

/-! ## Execution of the blocks -/

/-- A block of copies, with the side conditions of `copies_exec` discharged by `simp`/`omega`. -/
theorem copies_run (l : List (ℕ × ℕ)) (c : Config) (hw : WordsBounded W c)
    (hd : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) (hnd : (l.map Prod.fst).Nodup) :
    ∃ c', Exec P W (block (copies l)) c c' l.length ∧ (∀ p ∈ l, c'.nreg p.1 = c.nreg p.2) ∧
      FrameB (fun r => (l.map Prod.fst).contains r) c c' := by
  obtain ⟨c', e, h1, h2, h3, h4, h5, h6⟩ := copies_exec l c hw hd hnd
  refine ⟨c', e, h1, by grind, by grind, h4, h5, h6⟩

section
variable (hR : RegsOK R)
include hR

/-- **Setting up the shooter.** -/
theorem leafSet_exec (c : Config)
    (hw : WordsBounded W c) :
    runsEq P W (leafSet R) c 11 c', (∀ p ∈ setList R, c'.nreg p.1 = c.nreg p.2) ∧
      FrameB (fun r => ((setList R).map Prod.fst).contains r) c c' := by
  have h := hR; unfold RegsOK at h
  obtain ⟨c', e, h1, h2⟩ := copies_run (P := P) (setList R) c hw (by
    simp only [setList, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega)
    (by simp [setList])
  exact ⟨c', _, e, rfl, h1, h2⟩

/-- A register of the caller's block is not written by a primitive. -/
theorem bprim_R' (h1 : R ≤ r) (h2 : r < R + 300) :
    Bprim r = false := by
  grind

/-- The write set of `leafKey`. -/
def Bkey (R : ℕ) (r : ℕ) : Bool :=
  decide (R + 240 ≤ r ∧ r < R + 246) || Bprim r || decide (50200 ≤ r ∧ r < 50210)

attribute [grind =] Bkey

/-- **The abscissa record of the candidate.** -/
theorem leafKey_exec (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hHW : hostWords P.n ≤ W)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg (R + 34)))
    (hC : ChainDescAt c.nmem (c.nreg (R + 34)) P.sheared H C)
    (hreg : ∀ H', HostAt c.nmem (c.nmem (c.nreg (R + 34))) H' → HostRegular P.n H')
    (he : c.nreg 140011 < C.model.W.n)
    (hp : C.model.ProperPos P.sheared P.n ⟨c.nreg 140011, c.nreg 140012⟩)
    (hy : |(C.model.pos P.sheared ⟨c.nreg 140011, c.nreg 140012⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + 16700 ≤ W) :
    runs P W (leafKey R) c 16720 c', c'.nreg (R + 244) = c.nreg 140011 ∧
      c'.nreg (R + 245) = c.nreg 140012 ∧
      AbsRec P c' (R + 240) (C.model.pos P.sheared ⟨c.nreg 140011, c.nreg 140012⟩).1
        C.radius ∧ FrameB (Bkey R) c c' := by
  have h := hR; unfold RegsOK at h
  obtain ⟨c₁, e₁, v₁, f₁⟩ := copies_run (P := P) (keyList R) c hw (by grind [keyList])
    (by simp [keyList]; omega)
  simp only [keyList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₁
  obtain ⟨v44, v45, v00, v01⟩ := v₁
  have k₁ : agreesOn r c₁ c, r ≠ R + 244 → r ≠ R + 245 → ¬ (50200 ≤ r ∧ r < 50203) :=
    fun r h1 h2 h3 => f₁.1 r (by simp [keyList]; omega)
  have_hA1
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, -⟩ := auto absKey_meets P W c₁ e₁.wb_right
    ⟨hG, hHW, by grind, H, C, by rwa [f₁.2.2.1, v00],
      ⟨by omega, by grind, by grind⟩,
      by grind⟩
  replace hk₂ : k₂ ≤ 16700 := hk₂
  have F₂ := exec_frameB e₂ wr_absKey
  obtain ⟨c₃, e₃, v₃, f₃⟩ := copies_run (P := P) (recList R) c₂ e₂.wb_right (by
    simp only [recList, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;> simp <;> omega)
    (by simp [recList])
  simp only [recList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₃
  have k₃ : agreesOn r c₃ c₂, ¬ (R + 240 ≤ r ∧ r < R + 244) :=
    fun r hr => f₃.1 r (by simp [recList]; omega)
  have l1 : (keyList R).length = 5 := rfl
  have l3 : (recList R).length = 4 := rfl
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ?_, ?_, ?_, ?_⟩
  · grind [bprim_R']
  · grind [bprim_R']
  · have ar' : AbsRec P c₂ 50210 (C.model.pos P.sheared
        ⟨c₁.nreg 50201, c₁.nreg 50202⟩).1 C.radius := post₂ H C (by rwa [f₁.2.2.1, v00])
    grind [absRec_copy]
  · refine ((frameB_mono f₁ fun r hr => ?_).trans (frameB_mono F₂ fun r hr => ?_)).trans
      (frameB_mono f₃ fun r hr => ?_)
    · simp [keyList] at hr; simp only [Bkey, Bool.or_eq_true, decide_eq_true_eq]; omega
    · simp only [Bkey, hr, Bool.or_true, Bool.true_or]
    · simp [recList] at hr; simp only [Bkey, Bool.or_eq_true, decide_eq_true_eq]; omega

end

/-- **Accepting the candidate.** -/
theorem leafAcc_exec (_hR : RegsOK R) (c : Config)
    (hw : WordsBounded W c) (hW : 1 ≤ W) :
    runsEq P W (leafAcc R) c 7 c', c'.nreg (R + 20) = 1 ∧
      c'.nreg (R + 21) = c.nreg (R + 244) ∧ c'.nreg (R + 22) = c.nreg (R + 245) ∧
      c'.nreg (R + 24) = c.nreg (R + 240) ∧ c'.nreg (R + 25) = c.nreg (R + 241) ∧
      c'.nreg (R + 26) = c.nreg (R + 242) ∧ c'.nreg (R + 27) = c.nreg (R + 243) ∧
      FrameB (fun r => decide (R + 20 ≤ r ∧ r < R + 28)) c c' := by
  have_e₁_3
  obtain ⟨c₂, e₂, v₂, f₂⟩ := copies_run (P := P) (accList R) c₁ e₁.wb_right (by
    simp only [accList, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp)
    (by simp [accList])
  simp only [accList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₂
  obtain ⟨a1⟩ := v₂
  refine ⟨c₂, _, e₁ ;; e₂, rfl, ?_, by grind, by grind,
    by grind, by grind, by grind,
    by grind, ?_⟩
  · have g : ((accList R).map Prod.fst).contains (R + 20) = false := by simp [accList]
    grind
  · have fb : FrameB (fun r => decide (R + 20 ≤ r ∧ r < R + 28)) c₁ c₂ :=
      frameB_mono f₂ fun r hr => by
        simp [accList] at hr; grind
    grind

/-- The write set of `leafCmp`. -/
def Bcmp2 (R : ℕ) (r : ℕ) : Bool :=
  decide (R + 246 ≤ r ∧ r < R + 248) || Bprim r || decide (50200 ≤ r ∧ r < 50210)

attribute [grind =] Bcmp2

theorem cmpLoad_run (hR : RegsOK R) (hu : u + 4 ≤ 300)
    (hv : v + 4 ≤ 300) (c : Config) (hw : WordsBounded W c) :
    ∃ c', Exec P W (block (copies (cmpLoad R u v))) c c' 8 ∧
      (∀ i, i < 4 → c'.nreg (50201 + i) = c.nreg (R + u + i)) ∧
      (∀ i, i < 4 → c'.nreg (50205 + i) = c.nreg (R + v + i)) ∧
      FrameB (fun r => decide (50200 ≤ r ∧ r < 50210)) c c' := by
  have h := hR; unfold RegsOK at h
  obtain ⟨c', e, v', f⟩ := copies_run (P := P) (cmpLoad R u v) c hw (by
    simp only [cmpLoad, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp <;> omega)
    (by simp [cmpLoad])
  simp only [cmpLoad, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v'
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3⟩ := v'
  refine ⟨c', e, fun i hi => ?_, fun i hi => ?_, frameB_mono f fun r hr => by
    simp [cmpLoad] at hr; grind⟩
  · interval_cases i
    all_goals omega
  · interval_cases i
    all_goals omega

/-- An abscissa record read from `R + u …` into the input slot at `s`. -/
theorem absRec_moved {R : ℝ} (h : AbsRec P c r x R)
    (hc : ∀ i, i < 4 → c'.nreg (s + i) = c.nreg (r + i)) : AbsRec P c' s x R :=
  auto absRec_copy h (by simpa using auto hc 0)

/-- **Comparing the abscissae** of the candidate (record at `R + 240`) and of the minimum
(record at `R + 24`). -/
theorem leafCmp_exec (hR : RegsOK R) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W)
    (hc : AbsRec P c (R + 240) xc Rd) (hb : AbsRec P c (R + 24) xb Rd)
    (hroom : c.nreg ALLOC + 600 ≤ W) :
    runs P W (leafCmp R) c 600 c', BitIs c' (R + 246) (xc < xb) ∧
      BitIs c' (R + 247) (xb < xc) ∧ FrameB (Bcmp2 R) c c' := by
  have h := hR; obtain ⟨c₁, e₁, a₁, b₁, f₁⟩ := auto cmpLoad_run (P := P) (u := 240) (v := 24) hR _
    _ c
  obtain ⟨c₂, k₂, e₂, hk₂, post₂, -⟩ := auto absCmp_meets P W c₁ e₁.wb_right
    ⟨hG, hW, xc, xb, Rd, auto absRec_moved,
      auto absRec_moved⟩
  replace hk₂ : k₂ ≤ 260 := hk₂
  have bit₂ := post₂ xc xb Rd (auto absRec_moved)
    (auto absRec_moved)
  have F₂ := exec_frameB e₂ wr_absCmp
  have e₃ := Exec.copyN (P := P) e₂.wb_right (R + 246) 50210
  set c₃ := { c₂ with nreg := upd c₂.nreg (R + 246) (c₂.nreg 50210) } with hc₃
  have keep3 : agreesOn r c₃ c, R ≤ r → r < R + 300 → r ≠ R + 246 := by grind
  have hA3 : c₃.nreg ALLOC = c.nreg ALLOC := by
    grind
  -- second comparison
  obtain ⟨c₄, e₄, a₄⟩ := auto cmpLoad_run (P := P) (u := 24) (v := 240) hR _
    _ c₃ e₃.wb_right
  have mv : ∀ {u : ℕ} {x : ℝ}, u + 4 ≤ 246 → AbsRec P c (R + u) x Rd →
      ∀ {s : ℕ} {cc : Config}, (∀ i, i < 4 → cc.nreg (s + i) = c₃.nreg (R + u + i)) →
        AbsRec P cc s x Rd := fun hu hx s cc hcc =>
    by grind [absRec_moved]
  obtain ⟨c₅, k₅, e₅, hk₅, post₅, -⟩ := auto absCmp_meets P W c₄ e₄.wb_right
    ⟨hG, hW, xb, xc, Rd, by grind⟩
  replace hk₅ : k₅ ≤ 260 := hk₅
  have bit₅ := auto post₅ xb xc Rd _ ((by grind))
  have F₅ := exec_frameB e₅ wr_absCmp
  have e₆ := Exec.copyN (P := P) e₅.wb_right (R + 247) 50210
  refine ⟨_, _, e₁ ;; e₂ ;; Exec.block_cons e₃ (Exec.block_nil e₃.wb_right) ;;
        e₄ ;; e₅ ;; Exec.block_cons e₆ (Exec.block_nil e₆.wb_right), by omega, ?_, ?_, ?_⟩
  all_goals grind [BitIs]

/-! ## The running minimum after one hit -/

/-- The running minimum depends only on its registers. -/
theorem BestOK.congr
    (h : BestOK P C R c S z σ) (e0 : c'.nreg (R + 20) = c.nreg (R + 20))
    (e1 : c'.nreg (R + 21) = c.nreg (R + 21)) (e2 : c'.nreg (R + 22) = c.nreg (R + 22))
    (e4 : c'.nreg (R + 24) = c.nreg (R + 24)) (e5 : c'.nreg (R + 24 + 1) = c.nreg (R + 24 + 1))
    (e6 : c'.nreg (R + 24 + 2) = c.nreg (R + 24 + 2))
    (e7 : c'.nreg (R + 24 + 3) = c.nreg (R + 24 + 3)) : BestOK P C R c' S z σ := by
  grind [absRec_copy, BestOK]

theorem dirOf_eq_one (h : v = 1) : dirOf v = 1 := by grind [dirOf]

/-- The write set of `leafHit`. -/
def Bhit (R : ℕ) (r : ℕ) : Bool :=
  decide (R + 20 ≤ r ∧ r < R + 28) || decide (R + 240 ≤ r ∧ r < R + 250) || Bprim r ||
    decide (50200 ≤ r ∧ r < 50210)

attribute [grind =] Bhit

/-- **A hit updates the running minimum.** -/
theorem leafHit_exec (hR : RegsOK R) (c : Config)
    (hw : WordsBounded W c) (hG : P.GoodEnv) (hHW : hostWords P.n ≤ W)
    (hwf : ChainWF P (c.nreg ALLOC) c.nmem (c.nreg (R + 34)))
    (hC : ChainDescAt c.nmem (c.nreg (R + 34)) P.sheared H C)
    (hreg : ∀ H', HostAt c.nmem (c.nmem (c.nreg (R + 34))) H' → HostRegular P.n H')
 (hA : FirstHit A z σ t)
    (he : c.nreg 140011 < C.model.W.n)
    (hp : C.model.ProperPos P.sheared P.n ⟨c.nreg 140011, c.nreg 140012⟩)
    (hpos : C.model.pos P.sheared ⟨c.nreg 140011, c.nreg 140012⟩ = rayPt z σ t)
    (hz : |z.2| < C.radius) (h30 : c.nreg (R + 30) = 0) (h31 : c.nreg (R + 31) = 1)
    (hσb : BitIs c (R + 35) (c.nreg (R + 6) = 1)) (hσ : σ = dirOf (c.nreg (R + 6)))
    (hbest : BestOK P C R c S z σ) (hroom : c.nreg ALLOC + 17400 ≤ W) :
    runs P W (leafHit R) c 17400 c', BestOK P C R c' (S ∪ A) z σ ∧
      FrameB (Bhit R) c c' := by
  have h := hR; obtain ⟨c₁, k₁, e₁, hk₁, p44, p45, rc, f₁⟩ := auto leafKey_exec hR c
  rw [hpos] at rc
  have k1 : agreesOn r c₁ c, R ≤ r → r < R + 240 := by grind [bprim_R']
  have_hA1
  have best₁ : BestOK P C R c₁ S z σ := by grind [BestOK.congr]
  have f₁' : FrameB (Bhit R) c c₁ := (frameB_mono) f₁ ((by grind))
  -- the acceptance
  have accept : ∀ cc, WordsBounded W cc → FrameB (Bhit R) c cc →
      (agreesOn r cc c₁, R + 240 ≤ r → r < R + 246) →
      (NoHit S z σ ∨ ∃ tb, FirstHit S z σ tb ∧ t ≤ tb) →
      runsEq P W (leafAcc R) cc 7 c', BestOK P C R c' (S ∪ A) z σ ∧
        FrameB (Bhit R) c c' := by
    intro cc hcc fcc hr hS
    obtain ⟨c', k, ex, hk, a0, a1, a2, a4, a5, a6, a7, fa⟩ := leafAcc_exec hR cc hcc
      (by omega)
    refine ⟨c', k, ex, hk, ⟨by omega, fun _ => ⟨t, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩,
      fcc.trans (auto (frameB_mono) fa)⟩
    all_goals grind [firstHit_union_le', absRec_copy, firstHit_union_right]
  have c20 : c₁.nreg (R + 20) = c.nreg (R + 20) := by grind
  have_c31
  · -- no minimum yet
    obtain ⟨c', k, ex, hk, hb, fr⟩ := accept c₁ e₁.wb_right f₁' ((by omega)) (Or.inl (best₁.2.2 (by omega)))
    exact ⟨c', _, e₁ ;; .ifLtN_true hf ex, by omega, hb, fr⟩
  -- compare with the minimum
  obtain ⟨tb, htb, hpb, heb, hposb, rb⟩ := best₁.2.1 (by have := best₁.1; omega)
  obtain ⟨c₂, k₂, e₂, hk₂, b46, b47, f₂⟩ := auto leafCmp_exec hR c₁ e₁.wb_right
  have k2 : agreesOn r c₂ c₁, R ≤ r → r < R + 246 := fun r h1 h2 =>
    f₂.1 r (by grind [bprim_R'])
  have f₂' := f₁'.trans ((frameB_mono) f₂ ((by grind)))
  -- keeping the minimum
  have keep : tb ≤ t → BestOK P C R c₂ (S ∪ A) z σ := fun hle => by
    grind [BestOK, firstHit_union_le, absRec_copy]
  have_r35
  by_cases hs : c₂.nreg (R + 30) < c₂.nreg (R + 35)
  · -- `σ = 1`: accept iff `xc < xb`
    have_hv_4
    · have hlt := ord.2 (b46.2.1 (by have := b46.1; omega))
      obtain ⟨c', k, ex, hk, hbest', fr⟩ := auto accept c₂ w₂ f₂' _ ((by grind))
      exact_c_14
    · exact_c₂_2
  · -- `σ = -1`: accept iff `xb < xc`
    have_hv_2
    · have hlt := ord.2 (b47.2.1 (by have := b47.1; omega))
      obtain ⟨c', k, ex, hk, hbest', fr⟩ := auto accept c₂ w₂ f₂' _ ((by grind))
      exact_c_13
    · exact_c₂
