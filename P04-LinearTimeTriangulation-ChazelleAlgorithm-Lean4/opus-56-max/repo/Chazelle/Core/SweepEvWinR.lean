module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvWinM

/-!
# The sweep (WP-D), stage 3: the window of the event loop (RAM, part 1)

Registers `sw 3000 …` of the window, single-instruction run steps (`win_irs_add`, …, `win_Upd`), the key
read in the walk of `C₁` (`wKeyS`), the arc at a spine position (`arcS`) and the decision of the
window end (`decS`, `DecOut`).
-/

namespace Chazelle.Core.SweepEv

open Machine Machine.Stmt Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep
open Chazelle.Chain (sideInArc)

@[expose] public section

/-! ## Registers -/

variable {r v a b dst x n q : ℕ} {J : Merge.Junction}

def wD : ℕ := sw 3000
def wE1 : ℕ := sw 3001
def wO : ℕ := sw 3002
def wT : ℕ := sw 3003
def wA : ℕ := sw 3004
def wR : ℕ := sw 3005
def wEE : ℕ := sw 3006
def wEH : ℕ := sw 3007
def wL : ℕ := sw 3008
def wC : ℕ := sw 3010
def wCh : ℕ := sw 3012
def wDE : ℕ := sw 3013
def wPs : ℕ := sw 3014

attribute [grind =] wD wE1 wO wT wA wR wEE wEH wL wC wCh wDE wPs

/-! ## Single instructions -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- One register update. -/
def win_Upd (c c' : Config) (r v : ℕ) : Prop :=
  c'.nreg r = v ∧ keeps c' c [r] ∧ c'.nmem = c.nmem

theorem win_upd_of_eq {c' : Config} (h : c' = { c with nreg := upd c.nreg r v }) :
    win_Upd c c' r v := by
  subst h; grind [win_Upd]

section
variable (hI : IInv W c₀ c) (hr : IScr r)
include hI hr

theorem win_irs_add (hw : c.nreg a + c.nreg b ≤ W) :
    IRS P W c₀ (.instr (.addN r a b)) c 1 (fun c' => win_Upd c c' r (c.nreg a + c.nreg b)) :=
  (IRS.reg hI hr (Exec.addN hI.hw r a b hw)).mono le_rfl fun _ h => win_upd_of_eq h

theorem win_irs_sub :
    IRS P W c₀ (.instr (.subN r a b)) c 1 (fun c' => win_Upd c c' r (c.nreg a - c.nreg b)) :=
  (IRS.reg hI hr (Exec.subN hI.hw r a b)).mono le_rfl fun _ h => win_upd_of_eq h

theorem win_irs_copy :
    IRS P W c₀ (.instr (.copyN r a)) c 1 (fun c' => win_Upd c c' r (c.nreg a)) :=
  (IRS.reg hI hr (Exec.copyN hI.hw r a)).mono le_rfl fun _ h => win_upd_of_eq h

theorem win_irs_load :
    IRS P W c₀ (.instr (.loadN r a)) c 1 (fun c' => win_Upd c c' r (c.nmem (c.nreg a))) :=
  (IRS.reg hI hr (Exec.loadN hI.hw r a)).mono le_rfl fun _ h => win_upd_of_eq h

theorem win_irs_const' (hv : v ≤ W) :
    IRS P W c₀ (.instr (.constN r v)) c 1 (fun c' => win_Upd c c' r v) :=
  (IRS.reg hI hr (Exec.constN hI.hw r v hv)).mono le_rfl fun _ h => win_upd_of_eq h

end

theorem win_condSub_irs (hI : IInv W c₀ c) (hd : IScr dst) :
    IRS P W c₀ (condSub dst a b) c 3 (fun c' =>
      win_Upd c c' dst (if c.nreg a < c.nreg b then c.nreg a else c.nreg a - c.nreg b)) := by
  obtain ⟨c', k, hk, ex, v, o⟩ := condSub_exec (P := P) hI.hw dst a b
  refine (auto irs_of_out).mono le_rfl ?_
  grind [win_Upd, SweepIo.Out]

/-- The reduction of `x < 2 n` modulo `n`. -/
theorem win_condSub_mod (h : x < 2 * n) :
    (if x < n then x else x - n) = x % n := by
  split_ifs with h'
  · rw [Nat.mod_eq_of_lt h']
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

/-- Distinct registers. -/
macro "rne" : tactic => `(tactic| (simp only [wD, wE1, wO, wT, wA, wR, wEE, wEH, wL, wC, wCh,
  wDE, wPs, cGL, cNW, cLL, cLD, cLE, cB1, cN1, cE1, kE, kH, K0, K1, K2, K3, K4, K5, K6, wE, wH, wX,
  wGB, wGK, gL, gC, gNF, gBase, gK, ALLOC, MD₁, CD₁, TBR, TLR, sw, ne_eq]; omega))

/-! ## The program -/

/-- The key read in the walk of `C₁`: `wD := kd`, `wE1 := ke₁`. -/
def wKeyS : Stmt :=
  .instr (.addN wD kE cNW) ;; .instr (.subN wD wD cGL) ;; condSub wD wD cNW ;;
    .ifLtN wD cLL .skip (.instr (.addN wD wD cLD)) ;;
      .instr (.addN wE1 cB1 wD) ;; condSub wE1 wE1 cN1

/-- **The key in the walk of `C₁`.** -/
theorem wKeyS_irs (hI : IInv W c₀ c) (hM₀ : MapK J c₀)
    (he : c.nreg kE < J.whole.model.W.n) (hP : J.P.Simple)
    (hWn : 2 * J.whole.model.W.n ≤ W) (hkdE : kd J (c.nreg kE) < E₁ J) :
    IRS P W c₀ wKeyS c 12 (fun c' => c'.nreg wD = kd J (c.nreg kE) ∧
      c'.nreg wE1 = ke₁ J (c.nreg kE) ∧ keeps c' c [wD, wE1] ∧
      c'.nmem = c.nmem) := by
  have hM := hM₀.fix hI
  set n := J.whole.model.W.n with hn
  set n₁ := J.left.model.W.n with hn₁
  have hn7 : 7 ≤ n := by rw [hn, win_n_eq]; omega
  have hn₁n : n₁ ≤ n := by
    rw [hn₁, hn, win_n₁_eq, win_n_eq]; grind [Merge.Junction.left, Merge.Junction.whole]
  have sD : IScr wD := by grind
  have nDE : wE1 ≠ wD := by grind
  have hkr : kr J (c.nreg kE) < n := auto dOf_lt
  have hkd : kd J (c.nreg kE) < n₁ := lt_of_lt_of_le hkdE (E₁_le hP)
  refine IRS.seq (K₂ := 11) (win_irs_add hI sD (by rw [hM.nw]; omega)) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro_c₁
  refine IRS.seq (K₂ := 10) (win_irs_sub hI₁ sD) ?_ |>.mono (by norm_num) fun _ h => h
  rintro_c₂
  rw [v1, o1 _ (by rne), hM.gl, hM.nw] at v2
  refine IRS.seq (K₂ := 7) (win_condSub_irs hI₂ sD) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - ⟨v3, o3⟩
  rwd [v2, o2 _ (by rne), o1 _ (by rne), hM.nw,
    win_condSub_mod] at v3
  have vr : c₃.nreg wD = kr J (c.nreg kE) := v3
  have hM₃ := hM₀.fix hI₃
  -- beyond the gap
  refine IRS.seq (K₂ := 4) (show IRS P W c₀ (.ifLtN wD cLL .skip (.instr (.addN wD wD cLD))) c₃ 3
      (fun c' => win_Upd c₃ c' wD (kd J (c.nreg kE))) by
      by_cases h : c₃.nreg wD < c₃.nreg cLL
      · refine (IRS.ifT h (IRS.skip (K := 1) hI₃ ⟨?_, by omega, rfl⟩)).mono (by norm_num) fun _ h => h
        rw [vr]; rw [vr, hM₃.ll] at h; unfold kd d0Of; grind
      · refine (IRS.ifF h (win_irs_add hI₃ sD ?_)).mono (by norm_num) ?_
        · rw [vr, hM₃.ld]; rcases win_lδ_cases (J := J) with h' | h' <;> omega <;> omega
        · rintro c' ⟨a, b, d⟩
          refine ⟨?_, b, d⟩
          rw [a, vr, hM₃.ld]; rw [vr, hM₃.ll] at h; unfold kd d0Of; grind) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₄ hI₄ - - ⟨v4, o4⟩
  have hM₄ := hM₀.fix hI₄
  refine IRS.seq (K₂ := 3) (auto win_irs_add hI₄ _ (by rw [v4, hM₄.b1]; have := b₁_lt (J := J); omega)) ?_
    |>.mono (by norm_num) fun _ h => h
  rintro c₅ hI₅ - - ⟨v5, o5⟩
  rw [v4, hM₄.b1] at v5
  refine (win_condSub_irs hI₅ (by grind)).mono le_rfl ?_
  rintro c₆ ⟨v6, o6⟩
  have hM₅ := hM₀.fix hI₅
  rw [v5, hM₅.n1, win_condSub_mod (by have := b₁_lt (J := J); omega)] at v6
  grind [ke₁]


/-- Load the arc at the spine position `wO`: index `wA`, region `wR`, end `wEE, wEH`. -/
def arcL : List Instr :=
  [.addN wT (sw 3) K6, .loadN wT wT, .addN wT wT wO, .loadN wA wT,
    .addN wT (sw 3) K4, .loadN wT wT, .addN wT wT wA, .addN wT wT wA, .addN wT wT wA,
    .addN wT wT wA, .addN wT wT wA, .loadN wR wT, .addN wT wT K3, .loadN wEE wT, .addN wT wT K1,
    .loadN wEH wT]

def arcS : Stmt := block arcL

section
variable (m f : ℕ → ℕ)

theorem arcL_val (k6 : f K6 = 6) (k4 : f K4 = 4) (k3 : f K3 = 3) (k1 : f K1 = 1) :
    regB m arcL f wA = m (m (f (sw 3) + 6) + f wO) ∧
    regB m arcL f wR = m (m (f (sw 3) + 4) + 5 * m (m (f (sw 3) + 6) + f wO)) ∧
    regB m arcL f wEE = m (m (f (sw 3) + 4) + 5 * m (m (f (sw 3) + 6) + f wO) + 3) ∧
    regB m arcL f wEH = m (m (f (sw 3) + 4) + 5 * m (m (f (sw 3) + 6) + f wO) + 4) := by
  simp only [arcL, regB, regI, upd, wT, wA, wR, wEE, wEH, wO, K6, K4, K3, K1, sw]
  grind

theorem arcL_other (h1 : q ≠ wT) (h2 : q ≠ wA) (h3 : q ≠ wR)
    (h4 : q ≠ wEE) (h5 : q ≠ wEH) : regB m arcL f q = f q :=
  regB_other m arcL f fun i hi => by
    simp only [arcL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp only [dstI] <;> intro h <;> subst h <;> simp_all

theorem arcL_ok (k6 : f K6 = 6) (k4 : f K4 = 4) (k3 : f K3 = 3) (k1 : f K1 = 1)
    (hb1 : f (sw 3) + 6 ≤ W) (hb2 : m (f (sw 3) + 6) + f wO ≤ W)
    (hb3 : m (f (sw 3) + 4) + 5 * m (m (f (sw 3) + 6) + f wO) + 4 ≤ W) : okB W m arcL f := by
  simp only [arcL, okB, okI, regI, upd, wT, wA, wR, wEE, wEH, wO, K6, K4, K3, K1, sw]
  grind

end


/-- **The arc at the spine position `wO`.** -/
theorem arcS_irs {M : Model} {Q : Polygon} {N : NF} (hI : IInv W c₀ c) (hK : Consts c)
    (hNF : M.IsNF Q N) (hNA : NFAt c.nmem (c.nreg (sw 3)) N)
    (hB1 : c.nreg (sw 3) + 7 ≤ W) (hB2 : c.nmem (c.nreg (sw 3) + 4) + 5 * N.arcs.length ≤ W)
    (hB3 : c.nmem (c.nreg (sw 3) + 6) + N.arcs.length ≤ W) (ho : c.nreg wO < N.arcs.length) :
    IRS P W c₀ arcS c 16 (fun c' => c'.nreg wA = OracleQ.sj N (c.nreg wO) ∧
      c'.nreg wR = (N.arc (OracleQ.sj N (c.nreg wO))).reg ∧
      c'.nreg wEE = (N.arc (OracleQ.sj N (c.nreg wO))).e.edge ∧
      c'.nreg wEH = (N.arc (OracleQ.sj N (c.nreg wO))).e.hgt ∧
      keeps c' c [wT, wA, wR, wEE, wEH] ∧
      c'.nmem = c.nmem) := by
  obtain_k0
  have hsl := NFLoc.seq_length hNF
  have hsj : c.nmem (c.nmem (c.nreg (sw 3) + 6) + c.nreg wO) = OracleQ.sj N (c.nreg wO) :=
    auto hNA.2.2.2.2.2.2.2.2.1
  have hal := NFLoc.seq_lt hNF ho
  have hrec := hNA.2.2.2.2.2.2.1 _ hal
  unfold OracleQ.sj at hsj hal hrec ⊢
  refine (IRS.block arcL hI (auto arcL_ok (W := W) c.nmem c.nreg)).mono (by simp [arcL]) ?_
  rintro c' rfl
  grind [arcL_other, arcL_val]


/-! ## The decision -/

def clipE : Stmt :=
  .instr (.addN wE cGL cLL) ;; condSub wE wE cNW ;;
    .instr (.constN wH 0) ;; .instr (.constN wX 0)

def normE : Stmt :=
  .ifLtN wDE cLE (.instr (.copyN wPs wDE)) (.instr (.subN wPs wDE cLD)) ;;
    .instr (.addN wE cGL wPs) ;; condSub wE wE cNW ;;
      .instr (.copyN wH wEH) ;; .instr (.constN wX 0)

def midS : Stmt := .ifLtN K0 cLD (.ifLtN wD cLL (.ifLtN wDE cLL normE clipE) normE) normE

def decS : Stmt :=
  .ifLtN K0 (sw 3011) (.instr (.constN wX 1))
    (.instr (.addN wDE wEE cN1) ;; .instr (.subN wDE wDE cB1) ;;
      condSub wDE wDE cN1 ;; .ifLtN wDE cE1 midS (.instr (.constN wX 1)))

/-- The registers the decision writes. -/
def DecW (q : ℕ) : Prop := q = wX ∨ q = wE ∨ q = wH ∨ q = wDE ∨ q = wPs

attribute [grind =] DecW

/-- **The outcomes of the decision.** -/
def DecOut (J : Merge.Junction) (Pw : Prop) (d₀ eE hE : ℕ) (c' : Config) : Prop :=
  (c'.nreg wX = 1 ∧ (Pw ∨ E₁ J ≤ dOf J.left.model.W.n (b₁ J) eE)) ∨
  (c'.nreg wX = 0 ∧ ¬ Pw ∧ 0 < J.lδ ∧ d₀ < lL1 J ∧ lL1 J ≤ dOf J.left.model.W.n (b₁ J) eE ∧
    dOf J.left.model.W.n (b₁ J) eE < E₁ J ∧
    c'.nreg wE = (((gW J + Lst J) % J.whole.model.W.n) + lL1 J) % J.whole.model.W.n ∧
    c'.nreg wH = 0) ∨
  (c'.nreg wX = 0 ∧ ¬ Pw ∧
    ¬ (0 < J.lδ ∧ d₀ < lL1 J ∧ lL1 J ≤ dOf J.left.model.W.n (b₁ J) eE) ∧
    dOf J.left.model.W.n (b₁ J) eE < E₁ J ∧
    c'.nreg wE = (((gW J + Lst J) % J.whole.model.W.n) +
      (if dOf J.left.model.W.n (b₁ J) eE < lL1 J + J.lδ then
        dOf J.left.model.W.n (b₁ J) eE else dOf J.left.model.W.n (b₁ J) eE - J.lδ)) %
        J.whole.model.W.n ∧
    c'.nreg wH = hE)


theorem win_lL1_lt_n : lL1 J < J.whole.model.W.n := by
  rw [win_n_eq]; have := J.one_le_m₂; grind [Merge.Junction.whole, lL1]

theorem win_n₁_le_n : J.left.model.W.n ≤ J.whole.model.W.n := by
  rw [win_n₁_eq, win_n_eq]; grind [Merge.Junction.left, Merge.Junction.whole]

theorem wsX : IScr wX := by grind
theorem wsE : IScr wE := by grind
theorem wsH : IScr wH := by grind
theorem wsDE : IScr wDE := by grind
theorem wsP : IScr wPs := by grind

section
variable (hI : IInv W c₀ c) (hM₀ : MapK J c₀) (hWn : 2 * J.whole.model.W.n ≤ W)
include hI hM₀ hWn

theorem clipE_irs :
    IRS P W c₀ clipE c 6 (fun c' =>
      c'.nreg wE = (((gW J + Lst J) % J.whole.model.W.n) + lL1 J) %
        J.whole.model.W.n ∧ c'.nreg wH = 0 ∧ c'.nreg wX = 0 ∧
      (agreesOn q c' c, ¬ DecW q) ∧ c'.nmem = c.nmem) := by
  have hM := hM₀.fix hI
  have hgl : (gW J + Lst J) % J.whole.model.W.n < J.whole.model.W.n :=
    Nat.mod_lt _ (by have := win_gW_lt (J := J); omega)
  have hl := win_lL1_lt_n (J := J)
  refine IRS.seq (K₂ := 5) (win_irs_add hI wsE (by rw [hM.gl, hM.ll]; omega)) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro_c₁
  refine IRS.seq (K₂ := 2) (win_condSub_irs hI₁ wsE) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₂ hI₂ - - ⟨v2, o2⟩
  rwd [v1, hM.gl, hM.ll, o1 _ (by rne), hM.nw, win_condSub_mod] at v2
  refine IRS.seq (K₂ := 1) (win_irs_const' hI₂ wsH (Nat.zero_le _)) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - ⟨v3⟩
  refine (win_irs_const' hI₃ wsX (Nat.zero_le _)).mono le_rfl ?_
  grind [win_Upd]

theorem normE_irs
    (hDE : c.nreg wDE < J.whole.model.W.n) :
    IRS P W c₀ normE c 10 (fun c' =>
      c'.nreg wE = (((gW J + Lst J) % J.whole.model.W.n) +
        (if c.nreg wDE < lL1 J + J.lδ then c.nreg wDE else c.nreg wDE - J.lδ)) %
        J.whole.model.W.n ∧ c'.nreg wH = c.nreg wEH ∧ c'.nreg wX = 0 ∧
      (agreesOn q c' c, ¬ DecW q) ∧ c'.nmem = c.nmem) := by
  have hM := hM₀.fix hI
  have hgl : (gW J + Lst J) % J.whole.model.W.n < J.whole.model.W.n :=
    auto Nat.mod_lt
  unfold normE
  refine IRS.seq (K₂ := 7) (show IRS P W c₀ (.ifLtN wDE cLE (.instr (.copyN wPs wDE)) (.instr (.subN wPs wDE cLD))) c 3
      (fun c' => win_Upd c c' wPs
        (if c.nreg wDE < lL1 J + J.lδ then c.nreg wDE else c.nreg wDE - J.lδ)) by
      by_cases h : c.nreg wDE < c.nreg cLE
      · refine (IRS.ifT h (win_irs_copy hI wsP)).mono (by norm_num) ?_
        rintro c' ⟨a⟩
        rw [hM.le] at h; grind [win_Upd]
      · refine (IRS.ifF h (win_irs_sub hI wsP)).mono (by norm_num) ?_
        rintro c' ⟨a, b, d⟩
        rw [hM.le] at h; exact ⟨by rw [a, ite_eq_right h, hM.ld], b, d⟩) ?_ |>.mono (by norm_num) fun _ h => h
  rintro_c₁
  refine IRS.seq (K₂ := 6) (win_irs_add hI₁ wsE (by rw [v1, o1 _ (by rne), hM.gl]; grind))
    ?_ |>.mono (by norm_num) fun _ h => h
  rintro_c₂
  refine IRS.seq (K₂ := 3) (win_condSub_irs hI₂ wsE) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - ⟨v3, o3⟩
  rw [v2, v1, o1 _ (by rne), hM.gl, o2 _ (by rne), o1 _ (by rne), hM.nw,
    auto win_condSub_mod] at v3
  refine IRS.seq (K₂ := 1) (win_irs_copy hI₃ wsH) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₄ hI₄ - - ⟨v4⟩
  refine (win_irs_const' hI₄ wsX (Nat.zero_le _)).mono le_rfl ?_
  grind [win_Upd]

end


/-- **The decision.** -/
theorem decS_irs (hI : IInv W c₀ c) (hK₀ : Consts c₀) (hM₀ : MapK J c₀)
    {Pw : Prop} (hbit : BitIs c (sw 3011) Pw) (hEE : c.nreg wEE < J.left.model.W.n)
    (hWn : 2 * J.whole.model.W.n ≤ W) :
    IRS P W c₀ decS c 30 (fun c' => DecOut J Pw (c.nreg wD) (c.nreg wEE) (c.nreg wEH) c' ∧
      (agreesOn q c' c, ¬ DecW q) ∧ c'.nmem = c.nmem) := by
  have hM := hM₀.fix hI
  have hnn := win_n₁_le_n (J := J)
  have hb := b₁_lt (J := J)
  unfold decS
  by_cases hb1 : c.nreg K0 < c.nreg (sw 3011)
  · refine (IRS.ifT hb1 (auto win_irs_const')).mono (by norm_num) ?_
    rintro c' ⟨v⟩
    have hp := hbit.2.1 (by have := hbit.1; omega)
    grind [DecOut]
  have hnp : ¬ Pw := fun hp => hb1 (by rw [(hK₀.fix hI).1, hbit.2.2 hp]; norm_num)
  refine IRS.mono (IRS.ifF hb1 ?_) le_rfl fun _ h => h
  refine IRS.seq (K₂ := 27) (win_irs_add hI wsDE (by rw [hM.n1]; omega)) ?_ |>.mono (by norm_num)
    fun _ h => h
  rintro_c₁
  refine IRS.seq (K₂ := 26) (win_irs_sub hI₁ wsDE) ?_ |>.mono (by norm_num) fun _ h => h
  rintro_c₂
  refine IRS.seq (K₂ := 23) (win_condSub_irs hI₂ wsDE) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - ⟨v3, o3⟩
  have hM₁ := hM₀.fix hI₁
  have hM₂ := hM₀.fix hI₂
  rwd [v2, v1, o1 cB1 (by rne), hM.n1, hM.b1, o2 cN1 (by rne), o1 cN1 (by rne), hM.n1,
    win_condSub_mod] at v3
  set dE := dOf J.left.model.W.n (b₁ J) (c.nreg wEE) with hdE
  have vd : c₃.nreg wDE = dE := v3
  have hM₃ := hM₀.fix hI₃
  have hK₃ := hK₀.fix hI₃
  have hdn : dE < J.left.model.W.n := auto dOf_lt
  by_cases hb2 : c₃.nreg wDE < c₃.nreg cE1
  · rw [vd, hM₃.e1] at hb2
    refine IRS.mono (K := 18 + 2) (IRS.ifT (by rw [vd, hM₃.e1]; omega) ?_) (by norm_num)
      fun _ h => h
    unfold midS
    have eD : c₃.nreg wD = c.nreg wD := by grind
    have finN : ∀ c', (c'.nreg wE = (((gW J + Lst J) % J.whole.model.W.n) +
        (if c₃.nreg wDE < lL1 J + J.lδ then c₃.nreg wDE else c₃.nreg wDE - J.lδ)) %
        J.whole.model.W.n ∧ c'.nreg wH = c₃.nreg wEH ∧ c'.nreg wX = 0 ∧
        (agreesOn q c' c₃, ¬ DecW q) ∧ c'.nmem = c₃.nmem) →
        ¬ (0 < J.lδ ∧ c.nreg wD < lL1 J ∧ lL1 J ≤ dE) →
        DecOut J Pw (c.nreg wD) (c.nreg wEE) (c.nreg wEH) c' ∧
          (agreesOn q c' c, ¬ DecW q) ∧ c'.nmem = c.nmem := by
      grind [DecOut]
    by_cases hδ : c₃.nreg K0 < c₃.nreg cLD
    · have hδ' : 0 < J.lδ := by rw [hK₃.1, hM₃.ld] at hδ; omega
      refine IRS.mono (K := 16 + 2) (IRS.ifT hδ ?_) (by norm_num) fun _ h => h
      by_cases hd0 : c₃.nreg wD < c₃.nreg cLL
      · have hd0' : c.nreg wD < lL1 J := by rw [eD, hM₃.ll] at hd0; omega
        refine IRS.mono (K := 12 + 2) (IRS.ifT hd0 ?_) (by norm_num) fun _ h => h
        by_cases hd1 : c₃.nreg wDE < c₃.nreg cLL
        · refine IRS.mono (IRS.ifT hd1 ((normE_irs hI₃ hM₀ hWn (by omega)).mono le_rfl
            fun c' h => finN c' h ?_)) (by norm_num) (by grind)
          rw [vd, hM₃.ll] at hd1; omega
        · refine IRS.mono (K := 10 + 2) (IRS.ifF hd1 ((clipE_irs hI₃ hM₀ hWn).mono (by norm_num)
            ?_)) (by norm_num) fun _ h => h
          rintro c' ⟨a1⟩
          rw [vd, hM₃.ll] at hd1
          grind [DecOut]
      · have hd0' : ¬ c.nreg wD < lL1 J := by rw [eD, hM₃.ll] at hd0; omega
        refine IRS.mono (IRS.ifF hd0 ((normE_irs hI₃ hM₀ hWn (by omega)).mono le_rfl
          fun c' h => finN c' h ?_)) (by norm_num) (by grind)
        omega
    · have hδ' : ¬ 0 < J.lδ := by rw [hK₃.1, hM₃.ld] at hδ; omega
      refine IRS.mono (IRS.ifF hδ ((normE_irs hI₃ hM₀ hWn (by omega)).mono le_rfl
        fun c' h => finN c' h ?_)) (by norm_num) (by grind)
      omega
  · rw [vd, hM₃.e1] at hb2
    refine IRS.mono (IRS.ifF (by rw [vd, hM₃.e1]; omega)
      (auto win_irs_const')) (by norm_num) ?_
    grind [DecOut, win_Upd]
