module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFTest
public import Chazelle.Core.RestoreTIntKey
public import Chazelle.Core.RestoreTDisp
public import Chazelle.Core.ShootCutShPt

/-!
# WP-E, the search on the RAM (`FindOK`), part 5: the height vertex of a walk vertex

`fHv a`: `81062 :=` the index of a vertex of `Q` at the height of the walk vertex `(e, 0)` of the
host model, `e` in register `a` (`81064` is scratch).  For a chain model the primitive `ptKey`
loads the ordinate record of the walk vertex (a point of the chain lies strictly inside the box,
so the record names a vertex); for the interior model the index is `iIdx bit n e`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim ShootCut

/-- The reversed index `n - 1 - e` of the interior walk. -/
def hvRev (a : ℕ) : Stmt := Stmt.block [.subN 81062 81020 81012, .subN 81062 81062 a]

/-- The interior model: `iIdx bit n e`. -/
def hvInt (a : ℕ) : Stmt :=
  Stmt.block [.addN 81064 81000 81012, .loadN 81064 81064] ;;
    .ifLtN 81012 81064 (hvRev a) (.ifLtN 81011 81064 (Stmt.block [.copyN 81062 a]) (hvRev a))

/-- A chain model: the ordinate record of `ptKey`. -/
def hvChainL (a : ℕ) : List Instr := [.addN 50200 81000 81012, .copyN 50201 a, .constN 50202 0]

def hvChain (a : ℕ) : Stmt :=
  Stmt.block (hvChainL a) ;; ptKey ;; Stmt.block [.copyN 81062 50215]

/-- **The height vertex** of the walk vertex in register `a`. -/
def fHv (a : ℕ) : Stmt :=
  Stmt.block [.loadN 81064 81000] ;; .ifLtN 81011 81064 (hvInt a) (hvChain a)

/-- The cost bound of `fHv`. -/
def hvK : ℕ := 15820

attribute [grind =] hvK

variable {E : FEnv} {c₀ c : Config}

theorem pos_vtx0 (M : Model) (Q : Polygon) (e : ℕ) : M.pos Q ⟨e, 0⟩ = M.wa e := by
  grind [Model.pos, Model.param]

/-- **The height vertex** as a run step of the search. -/
theorem fHv_fs (hE : FGood E c₀) {B : Finset ℕ} (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
    {a : ℕ} (ha1 : 80000 ≤ a) (ha2 : a < 90000) (ha62 : a ≠ 81062) (ha64 : a ≠ 81064)
    (hea : c.nreg a < E.M.W.n)
    (hset : ∀ C : Chain, E.M = C.model → E.M.pos E.P.sheared ⟨c.nreg a, 0⟩ ∈ C.set)
    (hroom : c.nreg ALLOC + hvK ≤ E.W) :
    FRS B E.P E.W c₀ (fHv a) c hvK (fun c' => c'.nreg 81062 < E.P.n ∧
      (E.P.sheared.vtx (c'.nreg 81062)).2 = (E.M.pos E.P.sheared ⟨c.nreg a, 0⟩).2 ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → q ≠ 81062 → q ≠ 81064) := by
  have hag := hI.agree hE
  have hA := hI.allocA hE
  obtain ⟨hMD, hwf⟩ := Gran.desc_agree' hE.hwf hE.hMD hag
  have hn3 := hE.hG.1.1
  have fx : ∀ c', FInv E.W c₀ c' → c'.nreg 81000 = E.MD ∧ c'.nreg 81011 = 0 ∧
      c'.nreg 81012 = 1 ∧ c'.nreg 81020 = E.P.n := fun c' hI' =>
    ⟨by rw [auto hI'.hin, hE.i0],
      by rw [auto hI'.hin, hE.k0],
      by rw [auto hI'.hin, hE.k1],
      by rw [auto hI'.hin, hE.pn]⟩
  obtain ⟨i0, k0⟩ := fx c hI
  have hAW := hI.hw.1 ALLOC
  have hMD6 : E.MD + 6 ≤ c.nreg ALLOC := le_trans hwf.1 hA
  refine (FRS.seq (K₂ := 15819) (FRS.block hB _ hI (by
      simp only [okB, okI]; grind)) fun c₁ hI₁ hA₁' h₁ => ?_).mono
    (by grind) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.loadN 81064 81000] c.nreg q := fun q => by rw [h₁]
  have r64 : c₁.nreg 81064 = c.nmem E.MD := by rw [e₁]; simp [regB, regI, upd, i0]
  have f₁ : keeps c₁ c [81064] := fun q hq => by
    rw_e₁_3
  obtain ⟨j0, j11, j12, j20⟩ := fx c₁ hI₁
  rcases hMD with ⟨h0, H, C, hC, hM⟩ | ⟨h1, hbit, hM⟩
  · -- a chain model: `ptKey`
    refine (FRS.ifF (by omega) ?_).mono (K := 15819) (by omega) fun _ h => h
    refine FRS.seq (K₂ := 15814) (FRS.block hB _ hI₁ (by
        simp only [hvChainL, okB, okI]
        grind)) fun c₂ hI₂ _ h₂ => ?_
    have e₂ : ∀ q, c₂.nreg q = regB c₁.nmem (hvChainL a) c₁.nreg q := fun q => by rw [h₂]
    have m₂ : c₂.nmem = c.nmem := by grind
    have s00 : c₂.nreg 50200 = E.MD + 1 := by
      rw [e₂]; simp [hvChainL, regB, regI, upd, j0, j12]
    have s01 : c₂.nreg 50201 = c.nreg a := by
      rw [e₂, ← f₁ a ha64]
      simp [hvChainL, regB, regI, upd, show a ≠ 50200 by omega]
    have s02 : c₂.nreg 50202 = 0 := by rw [e₂]; simp [hvChainL, regB, regI, upd]
    have f₂ : agreesOn q c₂ c₁, 80000 ≤ q := fun q hq => by
      rw [e₂]
      refine_regB_other
      simp only [hvChainL, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp only [dstI] <;> omega
    have h0' : E.m₀ E.MD = 0 := by rw [← hag _ (by have := hE.hwf.1; omega)]; omega
    obtain ⟨H₀, C₀, hC₀, -⟩ : ∃ H₀ C₀, ChainDescAt E.m₀ (E.MD + 1) E.P.sheared H₀ C₀ ∧
        E.M = C₀.model := by
      rcases hE.hMD with ⟨-, H₀⟩ | ⟨h1, -⟩
      all_goals grind
    have hreg₀ := hE.hreg h0' H₀ C₀ hC₀
    obtain ⟨-, -, hEb, -⟩ := (hE.hwf.2 h0').2 H₀ C₀ hC₀
    have hWn : C.model.W.n = E.M.W.n := by grind
    obtain ⟨c₃, k₃, ex₃, hk₃, post₃, hfr₃⟩ := auto ptKey_meets E.P E.W c₂ hI₂.hw ⟨hE.hG, hE.hWh, by
          rw [m₂, s00, show c₂.nreg ALLOC = c.nreg ALLOC by
              rw [e₂, regB_other _ _ _ fun i hi => ?_, show c₁.nreg ALLOC = c.nreg ALLOC by grind]
              simp only [hvChainL, List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl <;> simp only [dstI] <;> grind <;> omega]; exact (hwf.mono hA).2 h0, H, C, by rwa [m₂, s00],
        by omega,
        by grind [Core.Model.ProperPos, Model.param],
        Or.inl s02, by
          intro H' hH'
          rw [m₂, s00, hag _ (by have := hE.hwf.1; omega)] at hH'
          have := NFLoc.hostAt_unique (Gran.hostAt_agree' hC₀.1 hEb hag) hH'
          subst this
          rw [show E.P.sheared.n = E.P.n from shear_n _ _] at hreg₀
          omega⟩
    replace hk₃ : k₃ ≤ 15800 := hk₃
    obtain ⟨pr, -⟩ := post₃ H C (by rwa [m₂, s00])
    rw [s01, s02] at pr
    obtain ⟨-, hy, -⟩ := pr
    have hyR : |(C.model.pos E.P.sheared ⟨c.nreg a, 0⟩).2| < C.radius :=
      lt_of_le_of_lt (C.abs_le_coordBound_of_mem_set (by grind)).2 C.coordBound_lt_radius
    obtain ⟨t14, -, t15⟩ : c₃.nreg 50214 = 1 ∧ True ∧ c₃.nreg 50215 < E.P.n ∧
        (C.model.pos E.P.sheared ⟨c.nreg a, 0⟩).2 = (E.P.sheared.vtx (c₃.nreg 50215)).2 := by
      rcases hy with ⟨-, hv⟩ | ⟨-, hv⟩ | ⟨k, -, hl, hv⟩
      · grind
      · grind
      grind
    have h8 : agreesOn q c₃ c₂, 80000 ≤ q → q < 90000 := fun q h1 h2 =>
      auto hfr₃.1 q (by rw [band8 h1 h2]; simp [primBands, bRestore, bSign, bLocate])
    refine FRS.seq (K₂ := 1) (auto FRS.prim (Q := fun c' => c' = c₃) hB hI₂ ex₃ hfr₃ le_rfl _ rfl)
      fun c₄ hI₄ _ h₄ => ?_
    subst h₄
    refine (FRS.block hB _ hI₄ (by
        simp only [okB, okI]; grind)).mono le_rfl fun c₅ h₅ => ?_
    have e₅ : ∀ q, c₅.nreg q = regB c₄.nmem [.copyN 81062 50215] c₄.nreg q := fun q => by
      rw [h₅]
    have v62 : c₅.nreg 81062 = c₄.nreg 50215 := by rw [e₅]; simp [regB, regI, upd]
    refine ⟨by omega, by grind, (show ∀ c' : Config, (agreesOn q c' c₁, 80000 ≤ q → q < 90000 → q ≠ 81062 → q ≠ 81064) →
      ∀ q, 80000 ≤ q → q < 90000 → q ≠ 81062 → q ≠ 81064 → c'.nreg q = c.nreg q by grind) c₅ fun q h1 h2 h3 _ => ?_⟩
    rw [e₅, show regB c₄.nmem [.copyN 81062 50215] c₄.nreg q = c₄.nreg q by
      simp [regB, regI, upd, h3], h8 q h1 h2, f₂ q h1]
  · -- the interior model: `iIdx bit n e`
    refine (FRS.ifT (by omega) ?_).mono (K := 15819) (by omega) fun _ h => h
    refine FRS.seq (K₂ := 8) (FRS.block hB _ hI₁ (by
        simp only [okB, okI]
        grind)) (fun c₂ hI₂ _ h₂ => ?_) |>.mono
      (by simp) fun _ h => h
    have e₂ : ∀ q, c₂.nreg q = regB c₁.nmem [.addN 81064 81000 81012, .loadN 81064 81064]
        c₁.nreg q := fun q => by rw [h₂]
    set bit := c.nmem (E.MD + 1) with hbit'
    have b64 : c₂.nreg 81064 = bit := by rw [e₂]; simp [regB, regI, upd, j0, j12, show c₁.nmem = c.nmem by grind, hbit']
    have f₂ : keeps c₂ c₁ [81064] := fun q hq => by
      rw [e₂]; simp [regB, regI, upd, hq]
    obtain ⟨-, l11⟩ := fx c₂ hI₂
    have he : c.nreg a < E.P.n := by rw [hM, interior_n] at hea; omega
    have hrev : ∀ c' : Config, FInv E.W c₀ c' → (keeps c' c₂ [81064]) →
        c'.nreg 81064 = bit → bit ≠ 1 →
        FRS B E.P E.W c₀ (hvRev a) c' 2 (fun c'' => c''.nreg 81062 < E.P.n ∧
          (E.P.sheared.vtx (c''.nreg 81062)).2 = (E.M.pos E.P.sheared ⟨c.nreg a, 0⟩).2 ∧
          agreesOn q c'' c, 80000 ≤ q → q < 90000 → q ≠ 81062 → q ≠ 81064) := by
      intro c' hI' hc' _ hb1
      refine (FRS.block hB _ hI' (by
          simp only [okB, okI]
          grind)).mono le_rfl fun c'' h'' => ?_
      have e'' : ∀ q, c''.nreg q = regB c'.nmem [.subN 81062 81020 81012, .subN 81062 81062 a]
          c'.nreg q := fun q => by rw [h'']
      have v62 : c''.nreg 81062 = iIdx bit E.P.n (c.nreg a) := by
        rw [e'']
        unfold iIdx; rw [ite_eq_right hb1]
        simp [regB, regI, upd, ha62, show c'.nreg 81020 = E.P.n by grind, show c'.nreg 81012 = 1 by grind, show c'.nreg a = c.nreg a by grind]
      refine ⟨by grind, ?_, fun q h1 h2 h3 h4 => ?_⟩
      · rw [v62, hM, pos_vtx0, interior_wa hbit he]
      · rw [e'', show regB c'.nmem [.subN 81062 81020 81012, .subN 81062 81062 a] c'.nreg q =
          c'.nreg q by simp [regB, regI, upd, h3], hc' q h4, f₂ q h4, f₁ q h4]
    by_cases hb : 1 < bit
    · exact auto (FRS.ifT (by omega) (auto hrev c₂ hI₂ fun _ _ => rfl)).mono
    refine FRS.ifF (by omega) ?_ |>.mono (K := 8) (by omega) fun _ h => h
    by_cases hb0 : 0 < bit
    · refine FRS.ifT (by omega) ?_ |>.mono (K := 6) (by omega) fun _ h => h
      refine (FRS.block hB _ hI₂ (by
          simp only [okB, okI]; grind)).mono (by simp) fun c'' h'' => ?_
      have e'' : ∀ q, c''.nreg q = regB c₂.nmem [.copyN 81062 a] c₂.nreg q := fun q => by
        rw [h'']
      have v62 : c''.nreg 81062 = iIdx bit E.P.n (c.nreg a) := by
        rw [e'']; simp only [regB, regI, upd, ite_true]; grind
      refine ⟨by grind, ?_, fun q h1 h2 h3 h4 => ?_⟩
      · rw [v62, hM, pos_vtx0, interior_wa hbit he]
      · rw [e'', show regB c₂.nmem [.copyN 81062 a] c₂.nreg q = c₂.nreg q by
          simp [regB, regI, upd, h3], f₂ q h4, f₁ q h4]
    · exact auto (FRS.ifF (by omega) (auto hrev c₂ hI₂ fun _ _ => rfl)).mono
