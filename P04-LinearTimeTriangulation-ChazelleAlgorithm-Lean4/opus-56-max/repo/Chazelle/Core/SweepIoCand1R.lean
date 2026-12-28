module

public import Chazelle.Auto
public import Chazelle.Core.SweepIoCand1T

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, the run

* `tourB_irs`: a tour position (`prepL`, `normS`, `midB`, the decision tree);
* `cand1P_irs`: the candidate step (the local hit in the model of `C₂`, then the classes), from
  the bodies of the contracts of the table step, the shared-vertex step and the brute-force
  shot.
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam
open Chazelle.Visibility (rayPt)

@[expose] public section

namespace Cand1

section
variable (m f : ℕ → ℕ)

theorem prepL_val :
    regB m prepL f tE = f qE ∧ regB m prepL f tH = f qH ∧
      regB m prepL f y34 = f (sw 34) - f K1 ∧ regB m prepL f k2 = m (f (sw 4)) ∧
      regB m prepL f jx = f qJ - m (f (sw 4)) ∧
      (∀ q, (q < sw 4800 ∨ sw 4806 < q) → regB m prepL f q = f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩ <;>
    simp [prepL, regB, regI, upd, tE, tH, y34, k2, jx, sw, qE, qH, qJ, K1]
  grind

theorem prepL_ok {W : ℕ} : okB W m prepL f := by
  simp only [prepL, okB, okI]
  grind

end

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c c₂ : Config} {J : Merge.Junction} {H : Host} {N₁ N₂ : NF}
  {E : ℕ} {z : Point} {L : Set ℝ}
variable {tabB : Stmt} {shrB bruteS : Stmt → Stmt} {κT κS κB KB : ℕ}

section
variable (hT : TabBody tabB κT) (hS : ShrBody shrB κS) (hBr : BruteBody bruteS κB)
  (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands) (hXl : X.CapLocal)
  (hA : AEnv P W X Ok J H N₁ N₂ E c₀)
include hT hS hBr hsh hBs hXl hA

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- **A tour position.** -/
theorem tourB_irs
    (hq : QState P J 1 z c)
    (hend : c.nreg qJ < 2 * N₂.nChords →
      (c.nreg qE, c.nreg qH, c.nreg qD) = (sweepEndQ N₂.chords).getD (c.nreg qJ) (0, 0, 0))
    (hKB : BruteQ J N₂ (c.nreg qJ) z →
      κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) ≤ KB)
    (hI₂ : IInv W c₀ c₂) (hM : Mid P J z c c₂ L) (hnb : ¬ (c.nreg qE = 1 ∨ c.nreg qE = 3))
    (hroom : c₂.nreg ALLOC + (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB + 11068) ≤ W) :
    IRS P W c₀ (tourB tabB shrB bruteS sh) c₂
      (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB + 11068)
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨-, hqE, hpp, -, -, hpc, -⟩ := q1_facts hq
  obtain ⟨-, h6, -⟩ := tour_set J.right P.sheared hpc hnb hpp.1 hpp.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, -, -, h34, -⟩ := hA.hst
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5)))
      (c₀.nreg (sw 6))) KB := by grind
  rw [← hKK] at hroom ⊢
  have eE := candFr_qE hM.2.2.2
  have eH := candFr_qH hM.2.2.2
  obtain ⟨p1, p2, p3, p4, p5, po⟩ := prepL_val c₂.nmem c₂.nreg
  refine (IRS.seq (K₁ := 5) (K₂ := 11015 + (20 + (KK + 28)))
    ((IRS.block prepL hI₂ (prepL_ok c₂.nmem c₂.nreg)).mono (by simp [prepL]) fun _ h => h)
    ?_).mono (by omega) fun _ h => h
  rintro c₃ hI₃ hA₃ hA₃' rfl
  have hA3 : regB c₂.nmem prepL c₂.nreg ALLOC = c₂.nreg ALLOC :=
    by grind
  have hM₃ : Mid P J z c { c₂ with nreg := regB c₂.nmem prepL c₂.nreg } L :=
    auto mid_keep
  refine IRS.seq (normS_irs hI₃ (hA.hK.fix hI₃)
      (AEnv.ctxR hA hI₃) (by grind) (by unfold nO tE tH sw; omega)
      (by grind)
      (by grind)
      (by grind)
      (by grind)) ?_
  rintro c₄ hI₄ hA₄ hA₄' ⟨n1, n2, n3, n4, n5⟩
  refine IRS.seq (midB_irs hI₄ (hA.hK.fix hI₄) (AEnv.ctxR hA hI₄)) ?_
  rintro c₅ hI₅ hA₅ hA₅' ⟨t1, t2, t3⟩
  have tA : c₅.nreg ALLOC = c₄.nreg ALLOC := auto t2
  have hM₅ : Mid P J z c c₅ L := auto mid_keep (mid_keep hM₃
      (fun r a b d => auto n3 r) n4 n5) ((by grind))
  -- the values at `c₅`
  have k3 : ∀ q, OutM q → q ≠ tH → q ≠ nO → q ≠ nO + 1 → q ≠ ALLOC → bandOf q ∉ oracleBands →
      c₅.nreg q = regB c₂.nmem prepL c₂.nreg q := by grind
  have nb : ∀ q, 240000 ≤ q → q < 250000 → bandOf q ∉ oracleBands := fun q h1 h2 =>
    not_oracle_sw h1 h2
  have hNF : c₂.nmem (c₂.nreg (sw 4)) = N₂.nChords := by
    rw [auto hI₂.hin]
    exact (hA.hN₂ c₂.nmem fun a ha => hI₂.hm a (by have := hA.hE; omega)).1
  have tree : TreeH P W X Ok J H N₁ N₂ E c₀ c c₅ z L F κB KB :=
    { hA := hA, hq := hq, hend := hend, hKB := hKB, hI₂ := hI₅, hM := hM₅, hnb := hnb
      vE := candFr_qE hM₅.2.2.2
      vy := by
        rw [auto k3 y34, p3, show c₂.nreg (sw 34) = 2 * J.right.m + 7 by
            rw [auto hI₂.hin]; omega, (hA.hK.fix hI₂).2.1, show J.right.m = J.m₂ from rfl]
        omega
      vk := by
        rw [auto k3 k2, p4, hNF]
      vj := by
        rw [auto k3 jx, p5, hNF, candFr_qJ hM.2.2.2]
      vt := t1
      v41 := by
        rw [auto hI₅.hin]; grind
      hK := hA.hK.fix hI₅ }
  have hd := auto dec_irs
  rw [← hKK] at hd
  exact hd

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- **The candidate step of side `1`.** -/
theorem cand1P_irs
    (hI : IInv W c₀ c) (hq : QState P J 1 z c)
    (hend : c.nreg qJ < 2 * N₂.nChords →
      (c.nreg qE, c.nreg qH, c.nreg qD) = (sweepEndQ N₂.chords).getD (c.nreg qJ) (0, 0, 0))
    (hKB : BruteQ J N₂ (c.nreg qJ) z →
      κB * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) ≤ KB)
    (hacc0 : c.nreg accA = 0)
    (hroom : c.nreg ALLOC + (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) +
      (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB + 11076)) ≤ W) :
    IRS P W c₀ (cand1P tabB shrB bruteS sh) c
      (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) +
        (kD κT κS (lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6))) KB + 11076))
      (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
  obtain ⟨hzpos, hqE, hpp, habs, hz₂, hpc, hgeo, -⟩ := q1_facts hq
  obtain ⟨LK, hLK⟩ : ∃ LK, LK = lhsK (c₀.nreg TLR) (F (c₀.nreg (sw 5))) (c₀.nreg (sw 6)) :=
    by grind
  obtain ⟨KK, hKK⟩ : ∃ KK, KK = kD κT κS LK KB := by grind
  have hKK' : KK = 16749 + κT + κS + LK + KB := by grind
  rw [← hLK, ← hKK] at hroom ⊢
  have hbr1 := (hq.hbR.2).2 hz₂
  have hlhs := auto lhsR_irs hsh hBs hXl hA _ hI
    hqE hpp hzpos habs (by
      by_cases hb : c.nreg qE = 1 ∨ c.nreg qE = 3
      · omega
      · obtain ⟨hzC, h6, -⟩ := tour_set J.right P.sheared hpc hb hpp.1 hpp.2.1
        grind) (auto accOK_init accA) _ (show J.ModB (c.nreg bL) (c.nreg bR) 1 = J.right by
      grind [Merge.Junction.ModB]) rfl
  rw [← hLK] at hlhs
  refine IRS.seq hlhs ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨⟨L', a', s', g', geo'⟩, fr', hA', hm'⟩
  have hM : Mid P J z c c₁ L' := ⟨a', fun τ hτ => auto (g' τ hτ).elim _
    fun h => ⟨h.1, onCB_of_right J h.2⟩, geo' hgeo, auto candFr_lhw⟩
  have hK₁ := hA.hK.fix hI₁
  have eE := candFr_qE hM.2.2.2
  have hbox : ∀ hb : c.nreg qE = 1 ∨ c.nreg qE = 3,
      IRS P W c₀ (boxB sh) c₁ (KK + 11068) (fun c' => CandOut P J z c c' ∧ CandFr c c') := by
    intro hb
    have h := auto boxB_irs
    exact auto h.mono
  refine irs_ifEq' (K := KK + 11072) (by omega) (fun e => ?_) fun e => ?_
  · rw [eE, hK₁.2.1] at e
    exact (hbox (Or.inl e)).mono (by omega) (by grind)
  · rw [eE, hK₁.2.1] at e
    refine irs_ifEq' (K := KK + 11068) (by omega) (fun e' => ?_) fun e' => ?_
    · rw [eE, hK₁.2.2.2.2.2.2] at e'
      exact by grind
    · rw [eE, hK₁.2.2.2.2.2.2] at e'
      have ht := tourB_irs hT hS hBr hsh hBs hXl hA hq hend hKB hI₁ hM
        (by rintro (h | h) <;> contradiction) (by rw [← hLK, ← hKK]; omega)
      rw [← hLK, ← hKK] at ht
      exact ht
