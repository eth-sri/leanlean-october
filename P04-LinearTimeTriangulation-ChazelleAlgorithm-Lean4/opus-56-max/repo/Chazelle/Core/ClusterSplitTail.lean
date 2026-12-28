module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ClusterSplitRam

/-!
# WP-I, part 34: the tail of the split step on the RAM

After the climb has found the centroid face `f` (register `130344`): the marks of the three
corners (`marksF`), the copy of the segment to `TMP` (`copyF`), the three class passes
(`passC`), the release of the separator (`sepMem`), the pushes of the large classes (`pushF`)
and the split counter.

* `StaticEq`: memories agreeing on the static slots (below slot `43` and from slot `49` on);
  `CpMem.of_static`, `MarkMem.of_static`;
* `splitTail_exec`.
-/

namespace Chazelle.Core.Cluster

open Machine Programs

@[expose] public section

variable {m m' m0 up : ℕ → ℕ} {lo hi e x f lbot ltop tp nsp : ℕ}

/-- Memories agreeing on the static slots. -/
def StaticEq (A0 U : ℕ) (m m' : ℕ → ℕ) : Prop :=
  ∀ a, (a < A0 + 43 * U ∨ A0 + 49 * U ≤ a) → m' a = m a

theorem StaticEq.refl (A0 U : ℕ) (m : ℕ → ℕ) : StaticEq A0 U m m := fun _ _ => rfl

theorem StaticEq.trans {A0 U : ℕ} {m1 m2 m3 : ℕ → ℕ} (h1 : StaticEq A0 U m1 m2)
    (h2 : StaticEq A0 U m2 m3) : StaticEq A0 U m1 m3 := fun a ha => (h2 a ha).trans (h1 a ha)

section

variable {W : ℕ} {S : SS} {A0 U : ℕ}

theorem CpMem.of_static (hL : S.Lay A0 U W) (h : StaticEq A0 U m m')
    (hCp : CpMem m W S.bSO S.bSF S.bFPAR S.bFPRE S.bFSZ S.N) :
    CpMem m' W S.bSO S.bSF S.bFPAR S.bFPRE S.bFSZ S.N := by
  have := hL.hFPRE; have := hL.hNU
  have_hL_2
  · rwd [h]; exact hCp.so_lt x hx
  · rwd [h]; exact hCp.sf_lt x hx
  · rwd [h]; exact hCp.fp_lt g hg
  · rwd [h, h]; exact hCp.prsz g hg

end

/-- The marks of the three corners of `f`, as a memory. -/
noncomputable def marksF (m0 : ℕ → ℕ) (S : SS) (lo hi lbot ltop : ℕ) (up : ℕ → ℕ) (f : ℕ) :
    ℕ → ℕ :=
  markStep (markStep (markStep m0 S lo hi lbot ltop up (m0 (S.bVERT + f))) S lo hi lbot ltop up
    (m0 (S.bVERT + m0 (S.bOPP + f)))) S lo hi lbot ltop up (m0 (S.bVERT + m0 (S.bATT + f)))

/-- The copy of the segment to `TMP`. -/
def copyF (m1 : ℕ → ℕ) (S : SS) (lo hi : ℕ) : ℕ → ℕ := fun a =>
  if S.bTMP + lo ≤ a ∧ a < S.bTMP + hi then m1 (S.bACT + (a - S.bTMP)) else m1 a

/-- The split counter. -/
def nspI : Stmt := .instr (.addN 130704 130704 130001)

/-- **The tail of the split step.** -/
def splitTail : Stmt := marksS ;; copyS ;; passesS ;; sepStmt ;; pushS ;; nspI

/-- A pass does not touch `TMP`. -/
theorem passMem_tmp {W : ℕ} {S : SS} {A0 U : ℕ} (_hL : S.Lay A0 U W)
    {sel : ℕ → Prop} (hhi : hi ≤ S.μ) (he : e ≤ hi)
    (hit : ∀ i, lo ≤ i → i < hi → m0 (S.bTMP + i) < S.μ)
    (hx : ¬ (S.bACT ≤ x ∧ x < S.bACT + 2 * S.μ) ∧ ¬ (S.bPOS ≤ x ∧ x < S.bPOS + S.μ)) :
    (passMem m0 sel S.bACT S.bPOS S.bTMP lo e (hi - lo)).1 x = m0 x := by
  have := passMem_ptr m0 sel S.bACT S.bPOS S.bTMP lo e (hi - lo)
  refine passMem_other m0 sel (hi - lo) (fun i a b => auto hit i) ⟨fun h => hx.1 ?_, hx.2⟩
  omega

theorem passC_tmp {W : ℕ} {S : SS} {A0 U : ℕ} (hL : S.Lay A0 U W)
    (hlh : lo ≤ hi) (hhi : hi ≤ S.μ) (hit : ∀ i, lo ≤ i → i < hi → m (S.bTMP + i) < S.μ)
    (hx : ¬ (S.bACT ≤ x ∧ x < S.bACT + 2 * S.μ) ∧ ¬ (S.bPOS ≤ x ∧ x < S.bPOS + S.μ))
    (hsum : (passB m S lo hi f).2 ≤ hi ∧ (passA m S lo hi f).2 ≤ hi) :
    (passC m S lo hi f).1 x = m x := by
  have := hL.hACT; have := hL.hPOS; have := hL.hTMP; have := hL.hμU
  have tA : ∀ i, lo ≤ i → i < hi → (passA m S lo hi f).1 (S.bTMP + i) = m (S.bTMP + i) :=
    fun i h1 h2 => auto passMem_tmp
  grind [passMem_tmp, passB, passC, passA]

section proofs

variable {P : Polygon} {W : ℕ}

/-- **The tail of the split step.** -/
theorem splitTail_exec {S : SS} {A0 U : ℕ} {c : Config} (hw : WordsBounded W c)
    (hR : S.Regs c) (hL : S.Lay A0 U W)
    (hlo : c.nreg 130300 = lo) (hhi : c.nreg 130301 = hi) (hbot : c.nreg 130609 = lbot)
    (htop : c.nreg 130610 = ltop) (hf : c.nreg 130344 = f) (htp : c.nreg 130701 = tp)
    (hnsp : c.nreg 130704 = nsp) (hlh : lo ≤ hi) (hhiμ : hi ≤ S.μ) (hfN : f < S.N)
    (hM : MarkMem c.nmem W S.bLEV S.bUPT S.bPOW S.L S.bPV S.bPOS S.bDF S.μ up)
    (hvert : ∀ d, d < S.N → c.nmem (S.bVERT + d) < S.μ)
    (hopp : c.nmem (S.bOPP + f) < S.N) (hatt : c.nmem (S.bATT + f) < S.N)
    (hCp : CpMem c.nmem W S.bSO S.bSF S.bFPAR S.bFPRE S.bFSZ S.N)
    (hfp : c.nmem (S.bFP + f) < S.N) (hfirst : ∀ v, v < S.μ → c.nmem (S.bFIRST + v) < S.N)
    (hact : ∀ i, lo ≤ i → i < hi → c.nmem (S.bACT + i) < S.μ)
    (hsum : let m2 := copyF (marksF c.nmem S lo hi lbot ltop up f) S lo hi
      cntS (SelI m2 S f f) lo hi + cntS (SelI m2 S (2 * S.N + m2 (S.bFP + f)) f) lo hi +
        cntS (SelI m2 S (S.N + f) f) lo hi ≤ hi - lo)
    (hwS : S.bSTK + tp + 6 ≤ W) (hnspW : nsp + 1 ≤ W) :
    let m2 := copyF (marksF c.nmem S lo hi lbot ltop up f) S lo hi
    let s0 := SelI m2 S f f
    let s1 := SelI m2 S (2 * S.N + m2 (S.bFP + f)) f
    let s2 := SelI m2 S (S.N + f) f
    let e1 := lo + cntS s0 lo hi
    let e2 := e1 + cntS s1 lo hi
    let e3 := e2 + cntS s2 lo hi
    runs P W splitTail c (3 * (12 * S.L + 12 * (ltop + 1 - lbot) + 34) + 8 * (hi - lo) + 7 +
        (3 * (32 * (hi - lo) + 48) + 20) + (15 * (hi - lo) + 3) + 27 + 1) c',
      WordsBounded W c' ∧
      (c'.nmem, c'.nreg 130701) = pushF S.bSTK S.s e2 e3 (pushF S.bSTK S.s e1 e2
        (pushF S.bSTK S.s lo e1 (sepMem (passC m2 S lo hi f).1 S.bTMP S.bPOS S.bDF S.μ lo
          (hi - lo), tp))) ∧
      c'.nreg 130704 = nsp + 1 ∧ (agreesOn r c' c, ¬ SplitRG r → r ≠ 130701 → r ≠ 130704) ∧ sameRest c' c := by
  intro m2 s0 s1 s2 e1 e2 e3
  have_hL_5
  have := hL.hNU; have := hL.hVERT; have := hL.hOPP; have := hL.hATT; have := hL.hW
  have := hL.hFIRST; have := hL.hFP; obtain ⟨c1, k1, x1, hk1, hw1, hm1, hr1, h1f, h1lo, h1hi, hrr1⟩ :=
    auto marksS_exec (P := P) hw hR hlo hhi hbot htop hf hM rfl rfl rfl _
      (hvert _ hopp) (hvert _ hatt)
  have hm1' : c1.nmem = marksF c.nmem S lo hi lbot ltop up f := hm1
  have hk1out : ∀ a, ¬ (S.bDF ≤ a ∧ a < S.bDF + S.μ) → c1.nmem a = c.nmem a := by
    intro a ha
    rw [hm1', marksF, markStep_other hM.up_lt (hvert _ hatt) ha, markStep_other hM.up_lt (hvert _ hopp) ha,
      auto markStep_other hM.up_lt]
  have hR1 := hR.of_frame hr1
  -- the copy
  obtain ⟨c2, k2, x2, hk2, hw2, hm2, hr2, hg2⟩ := auto copyS_exec (P := P)
  have hm2' : c2.nmem = m2 := by
    funext a
    rw [hm2 a]
    show _ = copyF (marksF c.nmem S lo hi lbot ltop up f) S lo hi a
    unfold copyF; rw [hm1']
  have hst2 : StaticEq A0 U c.nmem c2.nmem := fun a ha => auto (show ∀ a, ¬ (S.bDF ≤ a ∧ a < S.bDF + S.μ) → ¬ (S.bTMP ≤ a ∧ a < S.bTMP + S.μ) →
      c2.nmem a = c.nmem a by
      intro a h1 h2
      rwd [hm2 a, ite_eq_right]; grind) a
  have htmp2 : ∀ i, lo ≤ i → i < hi → c2.nmem (S.bTMP + i) = c.nmem (S.bACT + i) := by
    intro i h1 h2
    rwd [hm2, ite_eq_left, show S.bTMP + i - S.bTMP = i by omega]
    grind
  have hR2 := hR1.of_frame hr2
  -- the passes
  have hfp2 : c2.nmem (S.bFP + f) = c.nmem (S.bFP + f) := auto hst2
  obtain ⟨c3, k3, x3, hk3, hw3, hm3, h3e0, h3e1, h3e2, h3e3, hr3, h3f, h3lo, h3hi, hrr3⟩ := auto passesS_exec (P := P) hw2 hR2 hL _
    _ _ hfN
    _ (auto CpMem.of_static) hlh hhiμ
    _
    (fun v hv => by rwd [hst2]; grind) (by rw [hm2']; omega)
  rw [hm2'] at hm3 h3e1 h3e2 h3e3
  have hR3 := hR2.of_frame hr3
  -- the pass pointers
  have hpA : (passA m2 S lo hi f).2 = e1 := by
    show (passMem m2 s0 S.bACT S.bPOS S.bTMP lo lo (hi - lo)).2 = e1
    rw [passMem_ptr_eq, show lo + (hi - lo) = hi by omega]
  have hpB : (passB m2 S lo hi f).2 = e2 := by
    unfold passB; rw [hpA, passMem_ptr_eq, show lo + (hi - lo) = hi by omega]
  have htmp3 : ∀ i, lo ≤ i → i < hi → c3.nmem (S.bTMP + i) = c.nmem (S.bACT + i) := by
    intro i h1 h2
    rw [hm3, auto passC_tmp hL hlh hhiμ (fun i h1 h2 => by
        rw [← hm2', htmp2 i h1 h2]; grind) _ ⟨by grind,
      by grind⟩, ← hm2', htmp2 i h1 h2]
  -- the release of the separator
  obtain ⟨c4, k4, x4, hk4, hw4, hm4, hr4, hrr4⟩ := auto sepStmt_exec (P := P) hw3 hR3.one
    h3lo h3hi hR3.aTMP hR3.aPOS hR3.aDF hR3.rμ
  -- the pushes
  have g4 : agreesOn r c4 c3, r = 130670 ∨ r = 130671 ∨ r = 130672 ∨ r = 130673 ∨ r = 130701 ∨ r = 130704 := fun r hr => hr4 r (by unfold SepRG; omega)
  have hnsp3 : c3.nreg 130704 = nsp := by
    rw [auto hr3, auto hr2,
      auto hr1]; omega
  have hR4 := hR3.of_frame fun r hr => auto hr4 r
  obtain ⟨c5, k5, x5, hk5, hw5, hq5, hr5, hrr5⟩ := auto pushS_exec (P := P) hw4 hR4
    ((g4 _ (by omega)).trans h3e0) ((g4 _ (by omega)).trans h3e1)
    ((g4 _ (by omega)).trans h3e2) ((g4 _ (by omega)).trans h3e3)
    _ hwS
  -- the counter
  have h5n : c5.nreg 130704 = nsp := by
    grind
  have h51 := (hr5 _ (by omega) (by omega) (by omega)).trans hR4.one
  have x6 := auto Exec.addN (P := P) hw5 130704 130704 130001
  refine ⟨_, k1 + (k2 + (k3 + (k4 + (k5 + 1)))), x1 ;; x2 ;; x3 ;; x4 ;; x5 ;;
    x6, by omega, x6.wb_right, ?_, by grind, fun r hr h1 h2 => ?_, ?_, ?_, ?_⟩
  · grind
  · simp only [Machine.upd_apply]
    rw [ite_eq_right h2, auto hr5 r,
      auto hr4 r, hr3 r hr, hr2 r hr, hr1 r hr]
  all_goals grind
