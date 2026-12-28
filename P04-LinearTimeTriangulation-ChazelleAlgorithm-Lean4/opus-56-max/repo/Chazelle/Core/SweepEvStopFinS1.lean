module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopFinS0
public import Chazelle.Core.SweepEvStopRF

/-!
# The sweep (WP-D), stage 2: the counterpart of a stretch attachment (mathematics, helpers)

* `strD_eq`, `strQ_eq`, `strMod_eq`: the RAM values of the offset `d`, of `dq d` and of the
  reduction modulo `n₂`;
* `str_param`: corresponding positions of the walk of `C` and of `C₂` along the right stretch
  have the same parameter at the same height code;
* `slfAdd_irs`, `slfSub_irs`: one-register run steps.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep

@[expose] public section

variable {n g e s d r a b src dst g' n₂ : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Values -/

theorem strD_eq (hg : g < n) (he : e < n) :
    (if e < g then e + n - g else e - g) = dOf n g e := by
  unfold dOf
  split_ifs with h
  · rwd [Nat.mod_eq_of_lt]
  · rwd [show e + n - g = (e - g) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]

theorem strMod_eq (hs : s < 2 * n) : (if s < n then s else s - n) = s % n := by
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]

/-- **Corresponding positions along the right stretch** have the same parameter. -/
theorem str_param {J : Merge.Junction} (hP : J.P.Simple) (hd : d < Lst J) (Q : Polygon)
    (h : ℕ) :
    J.whole.model.param Q ⟨(gW J + d) % J.whole.model.W.n, h⟩ =
      J.right.model.param Q ⟨cpA J d, h⟩ := by
  obtain ⟨h1, h2⟩ := wab_of_sidePt ((sideConvR J hP).corr d hd)
  exact (param_pos_of_wab h1 h2 Q h).1

/-! ## One-register steps -/

section
variable (hI : IInv W c₀ c)
include hI

theorem slfAdd_irs (hr : 240700 ≤ r ∧ r < 250000)
    (hv : c.nreg a + c.nreg b ≤ W) :
    IRS P W c₀ (.instr (.addN r a b)) c 1 (fun c' => c'.nreg r = c.nreg a + c.nreg b ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem) := by
  refine (IRS.instr1 (i := .addN r a b) hI ⟨iscr_sw hr.1 hr.2, hv⟩).mono le_rfl ?_
  rintro_c_3

theorem slfSub_irs (hr : 240700 ≤ r ∧ r < 250000) :
    IRS P W c₀ (.instr (.subN r a b)) c 1 (fun c' => c'.nreg r = c.nreg a - c.nreg b ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem) := by
  refine (IRS.instr1 (i := .subN r a b) hI (iscr_sw hr.1 hr.2)).mono le_rfl ?_
  rintro_c_3

/-! ## The arithmetic of the counterpart -/

def sflN : ℕ := sw 4118
def slD' : ℕ := sw 4120
def slQ' : ℕ := sw 4121
def slA : ℕ := sw 4122
def slD1 : ℕ := sw 4123
def slQ1 : ℕ := sw 4124
def slB : ℕ := sw 4125

/-- The offset `d` of the position. -/
def slDS : Stmt :=
  .ifLtN slfSE cGW (.instr (.addN slD' slfSE (sw 35)) ;; .instr (.subN slD' slD' cGW))
    (.instr (.subN slD' slfSE cGW))

/-- `dq` of the offset in `src`. -/
def slQS (src dst : ℕ) : Stmt :=
  .ifLtN src (sw 42) (.instr (.copyN dst src)) (.instr (.addN dst src (sw 44)))

/-- The reduction modulo `n₂`. -/
def slModS (r : ℕ) : Stmt := .ifLtN r (sw 34) .skip (.instr (.subN r r (sw 34)))

/-- The positions for the faced regions. -/
def slFS : Stmt :=
  .ifLtN K0 slfSH (.instr (.copyN fqE slA) ;; .instr (.copyN fqH slfSH))
    (.instr (.copyN fqE slB) ;; .instr (.constN fqH 0))

/-- **The counterpart positions.** -/
def slAr : Stmt :=
  slDS ;; slQS slD' slQ' ;; .instr (.subN slD1 slD' K1) ;; slQS slD1 slQ1 ;;
    .instr (.addN slA (sw 41) slQ') ;; .instr (.addN slB (sw 41) slQ1) ;;
    .instr (.addN slB slB K1) ;; slModS slA ;; slModS slB ;;
    .instr (.copyN fpE slA) ;; .instr (.copyN fpH slfSH) ;; slFS

/-- The registers `slAr` writes. -/
def SlArW (q : ℕ) : Prop := (sw 4110 ≤ q ∧ q ≤ sw 4113) ∨ (sw 4120 ≤ q ∧ q ≤ sw 4125)

attribute [grind =] sflN slD' slQ' slA slD1 slQ1 slB SlArW

/-- A step keeping the registers outside `SlArW` and the memory. -/
def SlKp (c c' : Config) : Prop := (agreesOn q c' c, ¬ SlArW q) ∧ c'.nmem = c.nmem

theorem slQS_irs
    (hdr : 240700 ≤ dst ∧ dst < 250000) (hv : c.nreg src + c.nreg (sw 44) ≤ W) :
    IRS P W c₀ (slQS src dst) c 3 (fun c' =>
      c'.nreg dst = dq (c.nreg (sw 42)) (c.nreg (sw 44)) (c.nreg src) ∧
      keeps c' c [dst] ∧ c'.nmem = c.nmem) := by
  refine_ite
  · refine (copy1_irs hI hdr).mono le_rfl ?_
    grind
  · refine (slfAdd_irs hI hdr hv).mono (by norm_num) ?_
    grind

theorem slModS_irs (hdr : 240700 ≤ r ∧ r < 250000)
    (hs : c.nreg r < 2 * c.nreg (sw 34)) :
    IRS P W c₀ (slModS r) c 3 (fun c' => c'.nreg r = c.nreg r % c.nreg (sw 34) ∧
      keeps c' c [r] ∧ c'.nmem = c.nmem) := by
  refine_ite
  · refine IRS.skip hI ⟨?_, by omega, rfl⟩
    exact (Nat.mod_eq_of_lt h).symm
  · refine (slfSub_irs hI hdr).mono (by norm_num) ?_
    rintro c' ⟨a1, a2, a3⟩
    refine ⟨?_, a2, a3⟩
    rw [a1, ← strMod_eq hs, ite_eq_right h]

end

/-- Register disequalities of the counterpart arithmetic. -/
local macro "rne" : tactic => `(tactic| (simp only [slfSE, slfSH, slD', slQ', slA, slD1, slQ1,
  slB, fpE, fpH, fqE, fqH, cGW, K0, K1, sflN, sw, SlArW, ALLOC] at * <;> omega))

set_option maxHeartbeats 2000000 in
/-- **The counterpart positions** as a run step. -/
theorem slAr_irs (hI : IInv W c₀ c) (hE : c.nreg slfSE < n)
    (hn : c.nreg (sw 35) = n) (hg : c.nreg cGW = g) (hgn : g < n) (hg' : c.nreg (sw 41) = g')
    (hn2 : c.nreg (sw 34) = n₂) (hg'n : g' < n₂) (hK0 : c.nreg K0 = 0) (hK1 : c.nreg K1 = 1)
    (hq : dq (c.nreg (sw 42)) (c.nreg (sw 44)) (dOf n g (c.nreg slfSE)) < n₂)
    (hq1 : dq (c.nreg (sw 42)) (c.nreg (sw 44)) (dOf n g (c.nreg slfSE) - 1) < n₂)
    (hW : 2 * n ≤ W) (hn₂n : n₂ ≤ n) (hδ : c.nreg (sw 44) ≤ n₂) :
    IRS P W c₀ slAr c 26 (fun c' =>
      c'.nreg fpE = (g' + dq (c.nreg (sw 42)) (c.nreg (sw 44)) (dOf n g (c.nreg slfSE))) % n₂ ∧
      c'.nreg fpH = c.nreg slfSH ∧
      c'.nreg fqE = (if c.nreg slfSH = 0 then
        (g' + (dq (c.nreg (sw 42)) (c.nreg (sw 44)) (dOf n g (c.nreg slfSE) - 1) + 1)) % n₂ else
        (g' + dq (c.nreg (sw 42)) (c.nreg (sw 44)) (dOf n g (c.nreg slfSE))) % n₂) ∧
      c'.nreg fqH = (if c.nreg slfSH = 0 then 0 else c.nreg slfSH) ∧ SlKp c c') := by
  set d := dOf n g (c.nreg slfSE) with hd
  set L1 := c.nreg (sw 42) with hL1
  set δ := c.nreg (sw 44) with hδd
  have hdn : d < n := by grind
  refine IRS.seq (K₂ := 22) (show IRS P W c₀ slDS c 4 (fun c' => c'.nreg slD' = d ∧
      keeps c' c [slD'] ∧ c'.nmem = c.nmem) by
      refine_ite
      · refine IRS.seq (K₂ := 1) (auto slfAdd_irs hI (by rne)) ?_
        grind [slfSub_irs, strD_eq]
      · refine (slfSub_irs hI (by rne)).mono (by norm_num) ?_
        rintro c' ⟨b1, b2, b3⟩
        refine ⟨?_, b2, b3⟩
        rwd [b1, hg, hd, ← strD_eq hgn hE, ite_eq_right]) ?_
  rintro c₁ hI₁ - - ⟨v1, k1⟩
  have e1 : agreesOn q c₁ c, ¬ SlArW q := by grind
  -- 2. `dq d`
  refine IRS.seq (K₂ := 19) (slQS_irs hI₁ (by rne)
    (by rw [v1, e1 _ (by rne)]; omega)) ?_
  rintro c₂ hI₂ - - ⟨v2, k2, m2⟩
  rw [v1, e1 _ (by rne), e1 _ (by rne)] at v2
  refine IRS.seq (K₂ := 18) (slfSub_irs hI₂ (by rne)) ?_
  rintro c₃ hI₃ - - ⟨v3, k3⟩
  rw [k2 _ (by rne), v1, (show ∀ q, ¬ SlArW q → c₂.nreg q = c.nreg q by grind) _ (by rne), hK1] at v3
  have e3 : agreesOn q c₃ c, ¬ SlArW q := by grind
  have c3Q : c₃.nreg slQ' = dq L1 δ d := by grind
  -- 4. `dq (d - 1)`
  refine IRS.seq (K₂ := 15) (slQS_irs hI₃ (by rne)
    (by rw [v3, e3 _ (by rne)]; omega)) ?_
  rintro c₄ hI₄ - - ⟨v4, k4⟩
  rw [v3, e3 _ (by rne), e3 _ (by rne)] at v4
  have e4 : agreesOn q c₄ c, ¬ SlArW q := by grind
  have c4Q : c₄.nreg slQ' = dq L1 δ d := by grind
  -- 5. the sums
  refine IRS.seq (K₂ := 14) (slfAdd_irs hI₄ (by rne)
    (by rw [e4 _ (by rne), hg', c4Q]; omega)) ?_
  rintro c₅ hI₅ - - ⟨v5, k5⟩
  rw [e4 _ (by rne), hg', c4Q] at v5
  have e5 : agreesOn q c₅ c, ¬ SlArW q := by grind
  have c5Q1 : c₅.nreg slQ1 = dq L1 δ (d - 1) := by grind
  refine IRS.seq (K₂ := 13) (slfAdd_irs hI₅ (by rne)
    (by rw [e5 _ (by rne), hg', c5Q1]; omega)) ?_
  rintro c₆ hI₆ - - ⟨v6, k6⟩
  rw [e5 _ (by rne), hg', c5Q1] at v6
  have c6A : c₆.nreg slA = g' + dq L1 δ d := by grind
  refine IRS.seq (K₂ := 12) (auto slfAdd_irs hI₆ (by rne)) ?_
  rintro c₇ hI₇ - - ⟨v7, k7⟩
  rw [v6, (show ∀ q, ¬ SlArW q → c₆.nreg q = c.nreg q by grind) _ (by rne), hK1] at v7
  have c7A : c₇.nreg slA = g' + dq L1 δ d := by grind
  -- 6. the reductions
  have hn2' : c₇.nreg (sw 34) = n₂ := by grind
  refine IRS.seq (K₂ := 9) (auto slModS_irs hI₇ (by rne)) ?_
  rintro c₈ hI₈ - - ⟨v8, k8, m8⟩
  rw [c7A, hn2'] at v8
  have c8B : c₈.nreg slB = g' + dq L1 δ (d - 1) + 1 := by grind
  have hn2'' : c₈.nreg (sw 34) = n₂ := by grind
  refine IRS.seq (K₂ := 6) (auto slModS_irs hI₈ (by rne)) ?_
  rintro c₉ hI₉ - - ⟨v9, k9, m9⟩
  rw [c8B, hn2''] at v9
  have c9A : c₉.nreg slA = (g' + dq L1 δ d) % n₂ := by grind
  -- 7. the positions
  refine IRS.seq (K₂ := 5) (copy1_irs hI₉ (by rne)) ?_
  rintro c₁₀ hI₁₀ - - ⟨v10, k10, m10⟩
  rw [c9A] at v10
  have e10 : agreesOn q c₁₀ c, ¬ SlArW q :=
    fun q hq => (k10 q (by rne)).trans ((fun q hq => (k9 q (by rne)).trans ((fun q hq => (k8 q (by rne)).trans ((show ∀ q, ¬ SlArW q → c₇.nreg q = c.nreg q by grind) q hq)) q hq)) q hq)
  refine IRS.seq (K₂ := 4) (copy1_irs hI₁₀ (by rne)) ?_
  rintro c₁₁ hI₁₁ - - ⟨v11, k11, m11⟩
  rw [e10 _ (by rne)] at v11
  have e11 : agreesOn q c₁₁ c, ¬ SlArW q :=
    fun q hq => (k11 q (by rne)).trans (e10 q hq)
  have c11A : c₁₁.nreg slA = (g' + dq L1 δ d) % n₂ := by
    rw [k11 _ (by rne), k10 _ (by rne), c9A]
  have c11B : c₁₁.nreg slB = (g' + (dq L1 δ (d - 1) + 1)) % n₂ := by
    rw [k11 _ (by rne), k10 _ (by rne), v9, show g' + dq L1 δ (d - 1) + 1 =
      g' + (dq L1 δ (d - 1) + 1) by ring]
  have c11E : c₁₁.nreg fpE = (g' + dq L1 δ d) % n₂ := by grind
  have c11H : c₁₁.nreg slfSH = c.nreg slfSH := e11 _ (by rne)
  have c11K0 : c₁₁.nreg K0 = 0 := by rw [e11 _ (by rne), hK0]
  refine_ite
  · have hH : c.nreg slfSH ≠ 0 := by omega
    refine IRS.seq (K₂ := 1) (copy1_irs hI₁₁ (by rne)) ?_
    rintro c₁₂ hI₁₂ - - ⟨w1⟩
    refine (copy1_irs hI₁₂ (by rne)).mono le_rfl ?_
    grind [SlKp]
  · have hH : c.nreg slfSH = 0 := by omega
    refine IRS.seq (K₂ := 1) (copy1_irs hI₁₁ (by rne)) ?_
    rintro c₁₂ hI₁₂ - - ⟨w1⟩
    refine (set1_irs hI₁₂ (by rne) (Nat.zero_le _)).mono (by norm_num) ?_
    grind [SlKp]
