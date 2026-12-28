module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoQPos

/-!
# The sweep RAM (WP-D), answers: the flag and the record of an answer

For a query point `z` with a position `(zE, qH)` in the model `M` of `C = J.whole` and the
direction code `qD`:

* `flagS`: `arrivalPos` at `z` for the direction; the flag is `1` iff the direction is free for
  `C` at `z` (`arrival_of_freeC`, `freeAt_of_leave`), and then the position `(zP, zPh)` has the
  ray in its left sector;
* `recS`: for the first hit `w = rayPt z σ T` of `C` with a position `(yE, yH)` in `M`,
  `arrivalPos` at `w` for the reversed direction, and the record `(lp, rp)` of the chord seen
  (`Sweep.recordData_of_arrival`).
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam SweepPrim
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {z : Point} {σ T : ℝ} {J : Merge.Junction}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## Mathematics -/

section
variable (C : Chain) (hPC : C.P.Simple) (hσ : σ = 1 ∨ σ = -1)
  (hz : z ∈ C.set ∨ (|z.1| = C.radius ∧ |z.2| < C.radius))
include hPC hσ hz

/-- **A free direction at a point of a chain or of a vertical side of the box has a departure
position** in the walk of the chain model. -/
theorem arrival_of_freeC
    (hf : C.FreeAt z σ) : ∃ p t, Sweep.Arrival C.model.W z (-σ) p t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hf
  have hu0 : 0 < u := hu
  set T := u / 2
  have hee : z ≠ rayPt z σ T := by
    grind
  obtain ⟨p, t, hp, ht0, ht1, hpt, hl⟩ :=
    auto C.sideSees_chordEnd hPC C.sideBeta hee _ (by
      intro s hs
      rw [show Geometry.lerp z (rayPt z σ T) s = rayPt z σ (s * T) by
        grind]
      have hTu : T = u / 2 := rfl
      exact hsub ⟨mul_pos hs.1 (by positivity), by have := hs.2; nlinarith⟩)
  have_hpt
  have := (Sweep.sideLeft_rayPt_iff _ p t σ (by positivity) one_pos).1 (show sideLeft C.model.W p t (rayPt (C.model.W.sidePt p t) σ T) by
      grind)
  grind

/-- **The flag from `arrivalPos`**: free iff an arrival position exists. -/
theorem freeAt_iff_arr :
    C.FreeAt z σ ↔ ∃ p t, Sweep.Arrival C.model.W z (-σ) p t := by
  constructor
  · grind [arrival_of_freeC]
  · rintro ⟨p, t, hp, ht0, ht1, hpt, hl⟩
    rw [neg_neg] at hl
    exact auto Sweep.freeAt_of_leave C

end

/-! ## Registers of an answer -/

def qE : ℕ := sw 3210
def qH : ℕ := sw 3211
def qD : ℕ := sw 3212
def zE : ℕ := sw 3213
def zF : ℕ := sw 3214
def zP : ℕ := sw 3215
def zPh : ℕ := sw 3216
def yE : ℕ := sw 3217
def yH : ℕ := sw 3218
def wF : ℕ := sw 3219
def wP : ℕ := sw 3220
def wPh : ℕ := sw 3221
def rL : ℕ := sw 3222
def rR : ℕ := sw 3223
def rho : ℕ := sw 3224

attribute [grind =] qE qH qD zE zF zP zPh yE yH wF wP wPh rL rR rho

/-! ## The flag -/

/-- `arrivalPos` at the query point (position `(zE, qH)` of `M`, direction code `qD`). -/
def flagS : Stmt := callArr (sw 2) zE qH qD zF

/-- **The flag.** -/
theorem flagS_irs (hI : IInv W c₀ c) (hP : J.P.Simple)
    (hctx : ChainCtx P W c (sw 2) J.whole)
    (he : c.nreg zE < J.whole.model.W.n)
    (hpp : J.whole.model.ProperPos P.sheared P.n ⟨c.nreg zE, c.nreg qH⟩)
    (hz : J.whole.model.pos P.sheared ⟨c.nreg zE, c.nreg qH⟩ = z)
    (hzR : |z.2| < J.whole.radius)
    (hzC : z ∈ J.whole.set ∨ (|z.1| = J.whole.radius ∧ |z.2| < J.whole.radius))
    (hroom : c.nreg ALLOC + 35007 ≤ W) :
    IRS P W c₀ flagS c 35007 (fun c' =>
      c'.nreg zF ≤ 1 ∧ (c'.nreg zF = 1 ↔ J.whole.FreeAt z (dirOf (c.nreg qD))) ∧
      (c'.nreg zF = 1 → c'.nreg zP < J.whole.model.W.n ∧
        J.whole.model.ProperPos P.sheared P.n ⟨c'.nreg zP, c'.nreg zPh⟩ ∧
        Sweep.Arrival J.whole.model.W z (-dirOf (c.nreg qD)) (c'.nreg zP)
          (J.whole.model.param P.sheared ⟨c'.nreg zP, c'.nreg zPh⟩)) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ zF → r ≠ zP → r ≠ zPh → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  have hσ := dirOf_cases (c.nreg qD)
  refine (callArr_irs hI hctx (by grind) (by grind) he hpp (by grind) hroom).mono le_rfl ?_
  grind [Merge.Junction.whole, ArrAt, freeAt_iff_arr]

/-! ## The record -/

/-- `arrivalPos` at the hit point (position `(yE, yH)`, reversed direction), and the record. -/
def recS : Stmt :=
  block [.constN rho 1] ;; eqT qD K1 (.instr (.constN rho 0)) ;;
    callArr (sw 2) yE yH rho wF ;;
      block [.copyN rL wP, .copyN rR zP] ;; eqT qD K1 (block [.copyN rL zP, .copyN rR wP])

/-- The cost of the record. -/
def recK : ℕ := 35030

attribute [grind =] recK

set_option hygiene false

local macro "have_hs_2" : tactic => `(tactic| (
    have hs : ¬ σ = 1 := fun h => by grind
    exact hfin c₄ (by rw [v4L, ite_eq_right hs]) (by rw [v4R, ite_eq_right hs]) w4 (fun _ _ _ => rfl) rfl rfl))

set_option maxRecDepth 20000 in
/-- **The record of the answer.** -/
theorem recS_irs (hI : IInv W c₀ c) (hK : Consts c₀) (hP : J.P.Simple)
    (hctx : ChainCtx P W c (sw 2) J.whole)
    (hzt : z.2 ≤ J.whole.top.2) (hfree : J.whole.FreeAt z (dirOf (c.nreg qD)))
    (hT : J.whole.hitParam z (dirOf (c.nreg qD)) = T)
    (hAz : Sweep.Arrival J.whole.model.W z (-dirOf (c.nreg qD)) (c.nreg zP)
      (J.whole.model.param P.sheared ⟨c.nreg zP, c.nreg zPh⟩))
    (he : c.nreg yE < J.whole.model.W.n)
    (hpp : J.whole.model.ProperPos P.sheared P.n ⟨c.nreg yE, c.nreg yH⟩)
    (hw : J.whole.model.pos P.sheared ⟨c.nreg yE, c.nreg yH⟩ = rayPt z (dirOf (c.nreg qD)) T)
    (hzR : |z.2| < J.whole.radius) {h : ℕ} (hh : (P.sheared.vtx h).2 = z.2)
    (hroom : c.nreg ALLOC + recK ≤ W) :
    IRS P W c₀ recS c recK (fun c' =>
      Sweep.RecordData J P.sheared z (dirOf (c.nreg qD)) T h (c.nreg zP) (c'.nreg wP) (c'.nreg rL)
        (c'.nreg rR) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ rho → r ≠ wF → r ≠ wP → r ≠ wPh → r ≠ rL → r ≠ rR →
        r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
  set σ := dirOf (c.nreg qD) with hσd
  have hσ : σ = 1 ∨ σ = -1 := dirOf_cases _
  obtain ⟨hT0, -⟩ := auto Merge.hit_of_freeAt J.whole
  rw [hT] at hT0
  have hsr : ∀ r, 240700 ≤ r → r < 250000 → IScr r := fun r h1 h2 => iscr_sw h1 h2
  have hrho : IScr rho := hsr _ (by unfold rho sw; norm_num) (by unfold rho sw; norm_num)
  have hq1 : σ = 1 ↔ c.nreg qD = 1 := by
    rw [hσd]; unfold dirOf; split_ifs with h <;> norm_num [h]
  -- `rho := flip qD`
  refine (IRS.seq (K₂ := recK - 1) (IRS.block [.constN rho 1] hI ⟨⟨hrho, by have := hctx.2.1; unfold hostWords at this; omega⟩, trivial⟩) ?_).mono
    (by simp [recK]) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have r1 : c₁.nreg rho = 1 := by rw [hc1]; show upd c.nreg rho 1 rho = 1; rw [upd_same]
  have k1 : keeps c₁ c [rho] := fun r hr => by
    rw [hc1]; show upd c.nreg rho 1 r = _; rw [auto upd_other]
  have hm1 : c₁.nmem = c.nmem := by rw [hc1]
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := k1 _ (by unfold rho ALLOC sw; omega)
  have q1 : c₁.nreg qD = c.nreg qD := k1 _ (by unfold rho qD sw; omega)
  have kk1 : c₁.nreg K1 = 1 := by rw [k1 _ (by unfold rho K1 sw; omega), (hK.fix hI).2.1]
  refine (IRS.seq (K₂ := 35024) (show IRS P W c₀ (eqT qD K1 (.instr (.constN rho 0))) c₁ 5 (fun c' =>
      c'.nreg rho = (if c.nreg qD = 1 then 0 else 1) ∧ keeps c' c₁ [rho] ∧
      c'.nmem = c₁.nmem) by
      unfold eqT
      by_cases h1 : c₁.nreg qD < c₁.nreg K1
      · refine (IRS.ifT h1 (IRS.skip (K := 0) hI₁ ?_)).mono (by norm_num) fun _ h => h
        exact ⟨by rwd [r1, ite_eq_right], fun _ _ => rfl, rfl⟩
      refine IRS.mono (K := 5) (IRS.ifF h1 ?_) (by norm_num) fun _ h => h
      by_cases h2 : c₁.nreg K1 < c₁.nreg qD
      · refine (IRS.ifT h2 (IRS.skip (K := 0) hI₁ ?_)).mono (by norm_num) fun _ h => h
        exact ⟨by rwd [r1, ite_eq_right], fun _ _ => rfl, rfl⟩
      refine (IRS.ifF h2 (IRS.instr1 (i := .constN rho 0) hI₁ ⟨hrho, by omega⟩)).mono (by norm_num) ?_
      rintro_c_2
      · show upd c₁.nreg rho 0 rho = _; rwd [upd_same, ite_eq_left]
      · show upd c₁.nreg rho 0 r = _; rw [auto upd_other]) ?_).mono (by simp [recK]) fun _ h => h
  rintro c₂ hI₂ hA₂ - ⟨r2, k2, hm2⟩
  have ff : keeps c₂ c [rho] := fun r hr => by rw [k2 r hr, k1 r hr]
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := ff _ (by unfold rho ALLOC sw; omega)
  have y2 : c₂.nreg yE = c.nreg yE := ff _ (by unfold rho yE sw; omega)
  have h2' : c₂.nreg yH = c.nreg yH := ff _ (by unfold rho yH sw; omega)
  refine (IRS.seq (K₂ := 17) (auto callArr_irs hI₂ (hctx.transport
      (ff _ (by unfold rho sw; omega)) (fun a _ => by rw [hm2, hm1]) (by rw [hA2])) ⟨by unfold sw; norm_num, by unfold sw; norm_num,
    by unfold yE sw; norm_num, by unfold yE sw; norm_num, by unfold yH sw; norm_num,
    by unfold yH sw; norm_num, by unfold rho sw; norm_num, by unfold rho sw; norm_num⟩
    ⟨by unfold wF sw; norm_num, by unfold wF sw; norm_num⟩ (by rwa [y2])
    (by rwa [y2, h2']) (by
      rw [y2, h2', hw]; simpa [rayPt] using hzR)) ?_).mono le_rfl
    fun _ h => h
  rintro c₃ hI₃ hA₃ hA₃' ⟨⟨hf1, hf2, hf3⟩, fr3, hA3, hm3⟩
  rw [y2, h2', hw, r2] at hf2 hf3
  rw [show -dirOf (if c.nreg qD = 1 then 0 else 1) = σ from neg_dirOf_flip _] at hf2 hf3
  have e2 : wF + 2 = wPh := rfl
  rw [show wF + 1 = wP from rfl, e2] at hf2 fr3
  obtain ⟨-, -, hAw⟩ := hf2 (by
      by_contra hne
      obtain ⟨p, t, hA'⟩ := Sweep.arrival_exists J.whole hP hzt hσ ((Sweep.genuine_iff J.whole hzt hσ).2 ⟨hfree, hT⟩)
      exact hf3 hne p t hA')
  have hRD := auto Sweep.recordData_of_arrival J P.sheared
  have k3 : agreesOn r c₃ c, bandOf r ∉ oracleBands → r ≠ rho → r ≠ wF → r ≠ wP → r ≠ wPh → r ≠ ALLOC := fun r h0 h1 h2 h3 h4 h5 => by rw [auto fr3 r, ff r h1]
  have zp3 : c₃.nreg zP = c.nreg zP := k3 _ (not_oracle_sw (by unfold zP sw; norm_num)
    (by unfold zP sw; norm_num)) (by unfold zP rho sw; omega) (by unfold zP wF sw; omega)
    (by unfold zP wP sw; omega) (by unfold zP wPh sw; omega) (by unfold zP ALLOC sw; omega)
  refine (IRS.seq (K₂ := 15) (IRS.block [.copyN rL wP, .copyN rR zP] hI₃
    ⟨hsr _ (by unfold rL sw; norm_num) (by unfold rL sw; norm_num),
      hsr _ (by unfold rR sw; norm_num) (by unfold rR sw; norm_num), trivial⟩) ?_).mono
    (by simp) fun _ h => h
  rintro c₄ hI₄ - - hc4
  have v4L : c₄.nreg rL = c₃.nreg wP := by
    rw [hc4]; simp only [regB, regI]
    rw [upd_other _ _ _ (by unfold rL rR sw; omega), upd_same]
  have v4R : c₄.nreg rR = c.nreg zP := by
    rw [hc4]; simp only [regB, regI]
    rw [upd_same, upd_other _ _ _ (by unfold zP rL sw; omega), zp3]
  have k4 : keeps c₄ c₃ [rL, rR] := fun r h1 h2 => by
    rw [hc4]; simp only [regB, regI]; rw [auto upd_other, auto upd_other]
  have q4 : c₄.nreg qD = c.nreg qD := by rw [k4 _ (by unfold qD rL sw; omega)
    (by unfold qD rR sw; omega), k3 _ (not_oracle_sw (by unfold qD sw; norm_num)
                                             (by unfold qD sw; norm_num)) (by unfold qD rho sw; omega) (by unfold qD wF sw; omega)
                                             (by unfold qD wP sw; omega) (by unfold qD wPh sw; omega) (by unfold qD ALLOC sw; omega)]
  have kk4 := (hK.fix hI₄).2.1
  have w4 : c₄.nreg wP = c₃.nreg wP := k4 _ (by unfold wP rL sw; omega) (by unfold wP rR sw; omega)
  have hfin : ∀ c' : Config, c'.nreg rL = (if σ = 1 then c.nreg zP else c₃.nreg wP) →
      c'.nreg rR = (if σ = 1 then c₃.nreg wP else c.nreg zP) → c'.nreg wP = c₃.nreg wP →
      (keeps c' c₄ [rL, rR]) → c'.nmem = c₄.nmem →
      c'.nreg ALLOC = c₄.nreg ALLOC →
      Sweep.RecordData J P.sheared z σ T h (c.nreg zP) (c'.nreg wP) (c'.nreg rL) (c'.nreg rR) ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → r ≠ rho → r ≠ wF → r ≠ wP → r ≠ wPh → r ≠ rL → r ≠ rR →
        r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem) := by
    intro c' hl hr hwp hk hm hA
    refine ⟨by rwa [hl, hr, hwp], fun r h0 h1 h2 h3 h4 h5 h6 h7 => ?_, ?_, fun a ha => ?_⟩
    · rw [hk r h5 h6, k4 r h5 h6]; exact auto k3 r
    · rw [hA, k4 _ (by unfold rL ALLOC sw; omega) (by unfold rR ALLOC sw; omega), ← hA2]; exact hA3
    · rwd [hm, show c₄.nmem = c₃.nmem by rw [hc4], hm3, hm2, hm1]
  unfold eqT
  by_cases h1 : c₄.nreg qD < c₄.nreg K1
  · refine (IRS.ifT h1 (IRS.skip (K := 0) hI₄ ?_)).mono (by norm_num) fun _ h => h
    rw [q4, kk4] at h1
    have_hs_2
  refine IRS.mono (K := 15) (IRS.ifF h1 ?_) (by norm_num) fun _ h => h
  by_cases h2 : c₄.nreg K1 < c₄.nreg qD
  · refine (IRS.ifT h2 (IRS.skip (K := 0) hI₄ ?_)).mono (by norm_num) fun _ h => h
    rw [q4, kk4] at h2
    have_hs_2
  rw [q4, kk4] at h1 h2
  have hs := auto hq1.2
  refine (IRS.ifF (show ¬ c₄.nreg K1 < c₄.nreg qD by omega)
    (IRS.block [.copyN rL zP, .copyN rR wP] hI₄
      ⟨hsr _ (by unfold rL sw; norm_num) (by unfold rL sw; norm_num),
        hsr _ (by unfold rR sw; norm_num) (by unfold rR sw; norm_num), trivial⟩)).mono
    (by simp) ?_
  rintro c' rfl
  refine hfin _ ?_ ?_ ?_ (fun r h1 h2 => ?_) rfl ?_
  · simp only [regB, regI]
    rw [upd_other _ _ _ (by unfold rL rR sw; omega), upd_same, show c₄.nreg zP = c.nreg zP by
        rw [k4 _ (by unfold zP rL sw; omega) (by unfold zP rR sw; omega), zp3], ite_eq_left hs]
  · simp only [regB, regI]
    rw [upd_same, upd_other _ _ _ (by unfold wP rL sw; omega), w4, ite_eq_left hs]
  · simp only [regB, regI]
    rw [upd_other _ _ _ (by unfold wP rR sw; omega), upd_other _ _ _ (by unfold wP rL sw; omega), w4]
  · simp only [regB, regI]; rw [auto upd_other, auto upd_other]
  · simp only [regB, regI]
    rw [upd_other _ _ _ (by unfold rR ALLOC sw; omega), upd_other _ _ _ (by unfold rL ALLOC sw; omega)]
