module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvBLoop

/-!
# Down-phase base (D9): the region loop meets its contract

`regLoopSpec_of (hS : RegStepSpec s κR) : RegLoopSpec` with the program `regLoopS s` and the cost
constant `κR + 60`.
-/

namespace Chazelle.Core.DrvB

open Machine Programs BuildRam

@[expose] public section

variable {κR K X r : ℕ}

theorem room_aux (hr : r + 1 ≤ K + 1) :
    (r + 1) * (κR * X) ≤ (κR + 60) * (K + 1) * X := by
  have h1 : (r + 1) * (κR * X) ≤ (K + 1) * (κR * X) := Nat.mul_le_mul_right _ hr
  grind

set_option maxHeartbeats 8000000 in
/-- **The region loop of the base case.** -/
theorem regLoopSpec_of {s : Stmt} (hS : RegStepSpec s κR) : RegLoopSpec := by
  refine ⟨regLoopS s, κR + 60, ?_⟩
  intro P W c L E S₀ Cm hw hpre hroom
  have hQ : P.sheared.Simple := (shearInvariance P.epsOf P).1 hpre.hG.1
  obtain ⟨-, -, -, reg, g1, g2, g3, g4, -⟩ := DownMath.isNF_build hQ hpre.hok hpre.hperm hpre.hsort
  set Ev : BEnv := ⟨P, W, L, E, reg, c.nmem, c.nreg 210001, c.nreg 210005, c.nreg 212019, S₀, Cm⟩
    with hEv
  -- sizes
  set X := (S₀ + 1) * (Cm + 1) with hXdef
  have hX : 1 ≤ X := by grind
  have hper : κR * (S₀ + 1) * (Cm + 1) = κR * X := by grind
  rw [show (κR + 60) * (L.length + 1) * (S₀ + 1) * (Cm + 1) = (κR + 60) * (L.length + 1) * X by
      grind] at hroom ⊢
  have hAW : c.nreg ALLOC ≤ W := by omega
  have hBW : c.nreg 212019 + 10 * P.n ≤ W := by have := hpre.hroom; omega
  -- the facts of the data
  have hE : BGood Ev := by
    refine ⟨hpre.hG, hpre.hWh, hpre.hok, hpre.hperm, hpre.hsort, hpre.hdeg, ⟨g1, g2, g3, g4⟩,
      hpre.hNF, hpre.hMD, hpre.hMDW, hBW, hpre.hS₀, ?_⟩
    intro r hr t ht
    show (if L.length = 0 then P.n else _) ≤ Cm
    by_cases hK : L.length = 0
    · rw [ite_eq_left hK]; exact hpre.hCm0 hK
    · rw [ite_eq_right hK]
      apply hpre.hCm r hr
      grind [BEnv.nRg]
  -- bounds of the initialisation
  obtain ⟨nb1, -, -, nb4, -⟩ := Restore.nf_bounds hpre.hNF
  have hR0 := nb4 0 (by rw [hE.nRegions]; omega)
  obtain ⟨d1, k1, e1, hk1, a00, a01, a02, a10, a11, a12, b02, b03, b05, b06, b14, b16, b17, b31,
      a13, a14, a18, b20, b21, b22, f1⟩ := auto regInit_exec (P := P) c hw rfl hpre.hK rfl rfl _
    _ _ _ _
    _ (by have := hpre.hMDW; omega)
  have q1 := f1.1
  have hmem1 := f1.2.2.1
  have hal1 : d1.nreg ALLOC = c.nreg ALLOC := by grind
  have hrst0 : RSt Ev 0 d1 := by
    refine ⟨e1.wb_right, by
        refine ⟨a00, a01, a02, a10, ?_, a12, b02, b03, b05, b14, b16, ?_,
          by grind, by grind⟩
        · grind
        · rw [b17]; exact hpre.hNF.nfAt.2.1, b06, a14, by grind [BEnv.RP],
      by omega, by omega, ?_,
      by have := hpre.hroom; grind⟩
    refine ⟨by grind [BEnv.TL], by grind [BEnv.TL], by rw [b22]; rfl, ?_, ?_, ?_, ?_⟩
    · grind [ChordListAt, BEnv.TL]
    · intro _; exact ⟨fun q hq => by simp [BEnv.TL] at hq, fun q hq => by simp [BEnv.TL] at hq⟩
    all_goals grind [BEnv.TL]
  set A := c.nreg ALLOC with hAdef
  let I : Config → Prop := fun d => ∃ r, r ≤ L.length + 1 ∧ RSt Ev r d ∧
    d.nreg 212013 = L.length + 1 ∧ d.nreg ALLOC ≤ A + r * (κR * X) ∧
    ∀ q, (FixB q ∨ q = 212013 ∨ q = 216006) → d.nreg q = d1.nreg q
  have hI1 : I d1 := by grind
  obtain ⟨d', k', e', ⟨r', hr', rst', h13', hal', keep'⟩, hnot, rf', hk'⟩ :=
    Restore.whileLtN_frame (P := P) (W := W) (b := 212013) (A₀ := c.nreg 212019) I (fun d => L.length + 1 - d.nreg 212014) (κR * X)
      (fun d ⟨_, _, h, _⟩ => h.wb)
      (fun d ⟨r, hr, rst, h13, hal, keep⟩ hlt => by
        have hr1 : r < L.length + 1 := by rw [rst.r14, h13] at hlt; omega
        obtain ⟨d'', k, ex, hk, rst'', rf, kp⟩ := hS Ev hE r d hr1 rst (by
            show d.nreg ALLOC + κR * (S₀ + 1) * (Cm + 1) ≤ W
            rw [hper]
            have := auto room_aux (κR := κR) (X := X) (r := r) (K := L.length)
            grind)
        refine ⟨d'', k, ex, ⟨r + 1, by omega, rst'', by grind,
          ?_, by grind⟩, rf, by grind, ?_⟩
        · have := rf.2.2.2.2.2.2
          grind
        · rw [rst''.r14, rst.r14]; omega)
      hI1
  have hr'K : r' = L.length + 1 := by
    rw [rst'.r14, h13'] at hnot; omega
  subst hr'K
  -- the cost
  refine ⟨d', k1 + k', .seq e1 e', by
      rw [show L.length + 1 - d1.nreg 212014 = L.length + 1 by omega] at hk'
      grind, ?_, (show Restore.RF DrvR.drvBands (c.nreg 212019) c d1 k1 by
      grind [Restore.RF]).trans rf'⟩
  -- the postcondition
  have hout := rst'.out
  have hTL := Ev.TL_all
  obtain ⟨m1, m2, m3, m4⟩ := bktMath Ev hE (fun q => d'.nmem (Ev.BK + q)) (d'.nreg 212018)
    hout.bk hout.bk0 rst'.mx
  refine ⟨fun q hq1 hq2 => ?_, ?_, ?_, m1, hout.list, m2,
    m3, m4, rst'.mxS⟩
  · rw [keep' q (Or.inl (auto Or.inl)), auto q1 q]
  · rwd [keep' 212019 (Or.inl (auto Or.inr)), q1]
  · rw [hout.cnt, show (newLB (liBit c.nmem (c.nreg 210001)) P.sheared L E).length =
      (Ev.TL (L.length + 1)).length by
        show ((tagLB Ev.li Ev.Q Ev.L Ev.E).map Prod.snd).length = _
        grind]
