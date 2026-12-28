module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTShotOps
public import Chazelle.Core.RestoreTIRec

/-!
# WP-E, the candidate test on the RAM: the abscissa comparison of the shot wrapper

`xcR a b d e` compares the abscissae of the points of two walk positions at one height (the
wrapper's `XG` contract): an abscissa record of each (`gRec`: `absKey` in a chain model, `iRec`
in the interior model), then `absCmp`.  The first record is saved in `10700 … 10703` (band
`bSign`, outside the registers of the primitives).

* `hostReg_run`: the host of the chain descriptor is regular throughout a run (G10/G11);
* `gRec_exec`: the record of one position, with the radius of the model (`KindRad`);
* `xcR_xG`: `xcR` is an abscissa comparison of the wrapper, for the admissible heights `YR M`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Machine.Stmt Programs SweepPrim SignK ShotList ShotListG

variable {Rd : ℝ}

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-! ## The programs -/

/-- The inputs of `absKey`. -/
def cRecL (a b : ℕ) : List (ℕ × ℕ) := [(50200, 83020), (50201, a), (50202, b)]

/-- The abscissa record of a chain position. -/
def cRec (a b : ℕ) : Stmt := block (copies (cRecL a b)) ;; absKey

/-- The abscissa record of a position, in either model. -/
def gRec (a b : ℕ) : Stmt := .ifLtN 83021 83023 (cRec a b) (iRec a b)

/-- Saving the first record. -/
def recSave : List (ℕ × ℕ) := [(10700, 50210), (10701, 50211), (10702, 50212), (10703, 50213)]

/-- The two records into the inputs of `absCmp`. -/
def recLoad : List (ℕ × ℕ) := [(50201, 10700), (50202, 10701), (50203, 10702), (50204, 10703),
  (50205, 50210), (50206, 50211), (50207, 50212), (50208, 50213)]

/-- **The abscissa comparison of the test.** -/
def xcR (a b d e : ℕ) : Stmt :=
  gRec a b ;; block (copies recSave) ;; gRec d e ;;
    block (copies recLoad) ;; absCmp

/-- The registers written by `xcR`. -/
def BxR (r : ℕ) : Bool :=
  Bprim r || decide (50200 ≤ r ∧ r < 50210) || decide (10700 ≤ r ∧ r < 10704)

attribute [grind =] BxR

theorem wr_gRec (a b : ℕ) : wr BgK (gRec a b) = true := by
  simp only [gRec, cRec, cRecL, copies, wr, block, wrOK, show wr BgK absKey = true from wr_mono wr_absKey (by grind), show wr BgK (iRec a b) = true from wr_mono (wr_iRec a b) (by grind), List.map_cons, List.map_nil,
    Bool.and_true]
  decide

theorem wr_xcR (a b d e : ℕ) : wr BxR (xcR a b d e) = true := by
  simp only [xcR, wr, show ∀ a b, wr BxR (gRec a b) = true from fun a b =>
      wr_mono (wr_gRec a b) (by grind), show wr BxR absCmp = true from wr_mono wr_absCmp (by grind), Bool.and_true, Bool.true_and]
  decide

theorem opW_BxR : OpW BxR := fun r hr => by
  grind

/-! ## The radius of the model -/

/-- The radius of the abscissa records of the model of a run: the box radius of the chain of the
descriptor, or `coordBound Q + 1` in the interior model. -/
def KindRad (P : Polygon) (M : Model) (c : Config) (Rd : ℝ) : Prop :=
  (c.nreg 83021 = 0 ∧ ∃ H C, ChainDescAt c.nmem (c.nreg 83020) P.sheared H C ∧ M = C.model ∧
    ChainWF P (c.nreg ALLOC) c.nmem (c.nreg 83020) ∧ HostRegular P.sheared.n H ∧
    Rd = C.radius) ∨
  (c.nreg 83021 = 1 ∧ M = P.sheared.interiorModel ∧
    (c.nmem (c.nreg 83020) = 1 ↔ P.sheared.LeftInside) ∧
    Rd = P.sheared.coordBound + 1)

/-- **The radius of a run.** -/
theorem kindRad_run (hE : TGood P W M N c₀) (hI : TInv W c₀ c) : ∃ Rd, KindRad P M c Rd := by
  have h21 := hI.h21
  have i0 := auto hI.hin 83000
  have hD := hE.hwfMD.1
  rcases_kind_2
  · obtain_H
    refine ⟨C'.radius, Or.inl ⟨by omega, H, C', hC, hM', hwf, ?_, rfl⟩⟩
    exact (hreg_keep hE.hwfMD hE.hMD hE.hreg (hI.hm)) (by rw [auto hI.hm]; omega) H C' (by rwa [← hI.h20])
  · refine ⟨_, Or.inr ⟨by omega, hMi, ?_, rfl⟩⟩
    rw [hI.h20, auto hI.hm]; omega

/-- The radius survives a frame that keeps the memory and the registers `83020`, `83021` and the
allocator. -/
theorem KindRad.frame {c' : Config} (h : KindRad P M c Rd) (hm : c'.nmem = c.nmem)
    (h20 : c'.nreg 83020 = c.nreg 83020) (h21 : c'.nreg 83021 = c.nreg 83021)
    (hA : c'.nreg ALLOC = c.nreg ALLOC) : KindRad P M c' Rd := by
  grind [KindRad]

/-! ## One record -/

section
variable (hE : TGood P W M N c₀)
include hE

/-- **The abscissa record of one position.** -/
theorem gRec_exec (hI : TInv W c₀ c) (hK : KindRad P M c Rd)
    {a b : ℕ} (ha : InR a) (hb : InR b)
    (hp : M.ProperPos P.sheared P.n ⟨c.nreg a, c.nreg b⟩) (he : c.nreg a < M.W.n)
    (hy : ∀ C : Chain, M = C.model → |(M.pos P.sheared ⟨c.nreg a, c.nreg b⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + 16800 ≤ W) :
    runs P W (gRec a b) c 16800 c',
      AbsRec P c' 50210 (M.pos P.sheared ⟨c.nreg a, c.nreg b⟩).1 Rd ∧ FrameB BgK c c' := by
  have h23 := hI.h23
  have hHW := hE.hW
  rcases hK with ⟨h21, H, C, hC, hMC, hwf, hreg, rfl⟩ | ⟨h21, hMi, hbit, rfl⟩
  · -- a chain model: `absKey`
    obtain ⟨c₁, c', k, h1, -, -, ex, hk, hout, -⟩ := auto callPrim absKey_meets (cRecL a b)
      (by grind [cRecL])
      (by simp [cRecL]) (by simp [cRecL]) (by simp [cRecL]) hI.hw hE.hG hHW hwf hC
      fun c₁ h1 _ hm => by
        have q1 := h1 (50201, a) (by simp [cRecL])
        have q2 := h1 (50202, b) (by simp [cRecL])
        refine ⟨⟨by grind, by grind,
          by grind⟩, fun H' hH' => ?_⟩
        rw [hm, h1 (50200, 83020) (by simp [cRecL])] at hH'
        have := NFLoc.hostAt_unique hH' hC.1
        have_hn
        grind
    have hr : AbsRec P c' 50210 (C.model.pos P.sheared ⟨c₁.nreg 50201, c₁.nreg 50202⟩).1
      C.radius := hout
    rw [h1 (50201, a) (by simp [cRecL]), h1 (50202, b) (by simp [cRecL]), ← hMC] at hr
    exact ⟨c', _, auto .ifLtN_true, by grind [cRecL], hr, exec_frameB (auto .ifLtN_true) (wr_gRec a b)⟩
  · -- the interior model: `iRec`
    subst hMi
    have hn := interior_n (P := P)
    obtain ⟨c', k, ex, hk, hr, -⟩ := auto iRec_exec hE.hG
      _ hI.hw hbit rfl hI.h22 ha hb hp
    exact ⟨c', _, auto .ifLtN_false, by omega, hr, exec_frameB (auto .ifLtN_false) (wr_gRec a b)⟩

/-! ## The comparison -/

/-- The admissible heights of the test's shots: inside the box of a chain model. -/
def YR (M : Model) (y : ℝ) : Prop := ∀ C : Chain, M = C.model → |y| < C.radius

/-- **`xcR` is an abscissa comparison of the wrapper.** -/
theorem xcR_xG :
    XG P W M RS0 (TInv W c₀) (YR M) xcR BxR 34000 := by
  intro a b d e ha hb hd he c hw hctx hp1 he1 hp2 he2 hyy hY hroom
  have inR : ∀ r, InB RS0 r → InR r := by grind
  have ha' := inR a ha
  have hb' := inR b hb
  have hd' := inR d hd
  have he' := inR e he
  obtain ⟨Rd, hK⟩ := kindRad_run hE hctx.1
  -- the first record
  obtain ⟨c₁, k₁, e₁, hk₁, r₁, f₁⟩ := gRec_exec hE hctx.1 hK (inR a ha) (inR b hb) hp1 he1 hY
    (by omega)
  obtain ⟨c₂, e₂, v₂, f₂⟩ := copies_run (P := P) recSave c₁ e₁.wb_right
    (by grind [recSave])
    (by simp [recSave])
  simp only [recSave, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₂
  obtain ⟨s0, s1, s2, s3⟩ := v₂
  have f₁' : FrameB BxR c c₁ := by grind
  have F02 := f₁'.trans (frameB_mono f₂ fun r hr => by
    simp [recSave] at hr; grind)
  have g₂ : agreesOn r c₂ c, 80000 ≤ r → r < 90000 := by grind
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := by grind
  obtain ⟨c₃, k₃, e₃, hk₃, r₃, f₃⟩ := gRec_exec hE (stable_tinv (by decide) c c₂ 0 hctx.1 e₂.wb_right
      (FrameR.of_frameB F02 (fun r hr => Or.inr (opW_BxR r hr).1) (opW_alloc opW_BxR) 0)) (show KindRad P M c₂ Rd by grind [KindRad.frame]) (inR d hd) (inR e he)
    (by grind)
    (by grind)
    (fun C hC => by rw [g₂ d hd'.1 hd'.2, g₂ e he'.1 he'.2, ← hyy]; exact hY C hC)
    (by omega)
  rw [g₂ d hd'.1 hd'.2, g₂ e he'.1 he'.2] at r₃
  obtain ⟨c₄, e₄, v₄, f₄⟩ := copies_run (P := P) recLoad c₃ e₃.wb_right
    (by simp only [recLoad, List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
    (by simp [recLoad])
  simp only [recLoad, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at v₄
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := v₄
  have x1 :=
    absRec_copy (absRec_copy (absRec_copy r₁ s0 (by omega) (by omega) (by omega)) (f₃.1 _ (by decide)) (f₃.1 _ (by decide)) (f₃.1 _ (by decide))
        (f₃.1 _ (by decide))) l1 (by omega) (by omega) (by omega)
  have x2 :=
    absRec_copy r₃ l5 (by omega) (by omega) (by omega)
  have hA4 : c₄.nreg ALLOC = c.nreg ALLOC := by
    rwd [f₄.1 _ (by simp [recLoad, ALLOC]), f₃.1, hA2]
  obtain ⟨c₅, k₅, e₅, hk₅, post₅, -⟩ := absCmp_meets P W c₄ e₄.wb_right
    ⟨hE.hG, by have := hE.hW; grind, _, _, Rd, x1, x2⟩ (by grind)
  replace hk₅ : k₅ ≤ 260 := hk₅
  refine ⟨c₅, _, e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅, by simp only [recSave, recLoad, List.length_cons, List.length_nil]; omega,
    post₅ _ _ Rd x1 x2, exec_frameB (e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅) (wr_xcR a b d e)⟩
