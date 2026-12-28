module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFPairRun

/-!
# WP-E, the search on the RAM (`FindOK`), part 27: the loops over the ordered pairs of arcs

The outer loop runs `i` (`81030`) and the inner loop `j` (`81031`) over the `k` (`81032`) arcs of
region `r`; every pair runs `pairBody`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {i k Kp : ℕ} {B : Finset ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- **What the run of the pair `(i, j)` tells**, with the final flag `f`. -/
def PairDone (E : FEnv) (c₀ : Config) (i j f : ℕ) : Prop :=
  ∃ c₃ : Config, FInv E.W c₀ c₃ ∧ CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r i).s)
    (E.M.normOf E.P.sheared (arcOf E.N E.r i).e) c₃.nmem (c₃.nreg ALLOC) (c₃.nreg 81076) ∧
    c₃.nreg 81140 = (arcOf E.N E.r j).s.edge ∧ c₃.nreg 81141 = (arcOf E.N E.r j).s.hgt ∧
    ∀ i', i' < c₃.nmem (c₃.nreg 81076) →
      PieceDone (E.re c₃) c₃ c₃ (c₃.nreg 81076) i' f

theorem PairDone.mono {i j f f' : ℕ} (h : PairDone E c₀ i j f) (hf : f = 1 → f' = 1) :
    PairDone E c₀ i j f' := by
  obtain ⟨c₃, h1, h2, h3, h4, h5⟩ := h
  exact ⟨c₃, h1, h2, h3, h4, fun i' hi' => (h5 i' hi').mono hf⟩

/-- The piece obligations of the cut of arc `i` (piece bound `Kp`). -/
def PGood (E : FEnv) (c₀ : Config) (Kp i : ℕ) : Prop :=
  ∀ c', FInv E.W c₀ c' → CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r i).s)
    (E.M.normOf E.P.sheared (arcOf E.N E.r i).e) c'.nmem (c'.nreg ALLOC) (c'.nreg 81076) →
    ∀ i', i' < c'.nmem (c'.nreg 81076) → PieceGood (E.re c') c' (c'.nreg 81076) Kp i'

theorem nPair30 : ¬ PairW 81030 := by grind
theorem nPair31 : ¬ PairW 81031 := by grind
theorem nPair32 : ¬ PairW 81032 := by grind

/-! ## The inner loop -/

/-- **The inner loop** over `j`. -/
def innerLoop (cu sT : Stmt) : Stmt :=
  .whileLtN 81031 81032 (pairBody cu sT ;; Stmt.block [.addN 81031 81031 81012])

/-- The invariant of the inner loop (from its start `c`). -/
def IInv (E : FEnv) (c₀ c : Config) (i k : ℕ) (d : Config) : Prop :=
  FWin E d ∧ (agreesOn q d c, 81011 ≤ q → q < 83000 → ¬ PairW q → q ≠ 81031) ∧
    (c.nreg 81007 = 1 → d.nreg 81007 = 1) ∧ d.nreg 81031 ≤ k ∧
    ∀ j, j < d.nreg 81031 → PairDone E c₀ i j (d.nreg 81007)

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c)
  (hw : FWin E c)
include hE hB hBT hI hw

theorem innerLoop_fs
    (hi : c.nreg 81030 = i) (hk : c.nreg 81032 = k) (h0 : c.nreg 81031 = 0)
    (hAi : ArcOK E i) (hA : ∀ t, t < k → ArcOK E t) (hPG : PGood E c₀ Kp i)
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + (pairK E Kp + 3) * k ≤ E.W) :
    FRS B E.P E.W c₀ (innerLoop E.cu E.sT) c ((pairK E Kp + 3) * k + 2) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ PairW q → q ≠ 81031) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧ ∀ j, j < k → PairDone E c₀ i j (c'.nreg 81007)) := by
  have hq0 : c.nreg 81032 - c.nreg 81031 = k := by omega
  refine (FRS.while (IInv E c₀ c i k)
    (fun d => d.nreg 81032 - d.nreg 81031) (pairK E Kp + 1) (by omega)
    (fun d hId hd hlt hroomd => ?_) hI ⟨hw, by omega, id, by grind⟩ (by grind)).mono (by grind)
    fun c' hP => ?_
  · obtain ⟨dw, df⟩ := hd
    have d32 : d.nreg 81032 = k := by grind
    have d30 : d.nreg 81030 = i := by grind
    rw [d32] at hlt
    refine FRS.seq (pairBody_fs hE hB hBT hId dw d30 rfl hAi
      (hA _ hlt) hPG hnW (by omega)) fun c₁ hI₁ hA₁ h₁ => ?_
    obtain ⟨w₁, f₁, m₁⟩ := h₁
    have k1 : c₁.nreg 81012 = 1 := by rw [hI₁.hin _ (by grind), hE.k1]
    have j₁ := f₁ _ (by norm_num) (by norm_num) nPair31
    have ok : okB E.W c₁.nmem [.addN 81031 81031 81012] c₁.nreg := by
      grind [okI, okB]
    refine (FRS.block hB _ hI₁ ok).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₁.nmem [.addN 81031 81031 81012] c₁.nreg q := fun q => by
      rw [h']
    have f' : keeps c' c₁ [81031] := fun q h => by
      rw_e_3
    have v31 : c'.nreg 81031 = d.nreg 81031 + 1 := by
      rw [e']; simp [regB, regI, upd, k1, j₁]
    have g07 : c'.nreg 81007 = c₁.nreg 81007 := by grind
    have c32 : c'.nreg 81032 = k := by
      grind [nPair32]
    refine ⟨⟨auto w₁.congr', by grind, by omega,
      by omega, fun j hj => ?_⟩, by omega⟩
    rw [g07]
    rcases Nat.lt_or_ge j (d.nreg 81031) with h | h
    · grind [PairDone.mono]
    grind [PairDone]
  grind [nPair32, IInv]

/-! ## The outer loop -/

/-- **The outer loop** over `i`. -/
def outerLoop (cu sT : Stmt) : Stmt :=
  .whileLtN 81030 81032 (Stmt.block [.constN 81031 0] ;; innerLoop cu sT ;;
    Stmt.block [.addN 81030 81030 81012])

/-- The invariant of the outer loop (from its start `c`). -/
def OInv (E : FEnv) (c₀ c : Config) (k : ℕ) (d : Config) : Prop :=
  FWin E d ∧ (agreesOn q d c, 81011 ≤ q → q < 83000 → ¬ PairW q → q ≠ 81030 → q ≠ 81031) ∧ (c.nreg 81007 = 1 → d.nreg 81007 = 1) ∧ d.nreg 81030 ≤ k ∧
    ∀ i, i < d.nreg 81030 → ∀ j, j < k → PairDone E c₀ i j (d.nreg 81007)

/-- The cost bound of an outer step. -/
def outerK (E : FEnv) (Kp k : ℕ) : ℕ := (pairK E Kp + 3) * k + 4

theorem outerLoop_fs
    (hk : c.nreg 81032 = k) (h0 : c.nreg 81030 = 0)
    (hA : ∀ t, t < k → ArcOK E t) (hPG : ∀ t, t < k → PGood E c₀ Kp t)
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + (outerK E Kp k + 2) * k ≤ E.W) :
    FRS B E.P E.W c₀ (outerLoop E.cu E.sT) c ((outerK E Kp k + 2) * k + 2) (fun c' =>
      FWin E c' ∧ (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ PairW q → q ≠ 81030 → q ≠ 81031) ∧ (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      ∀ i, i < k → ∀ j, j < k → PairDone E c₀ i j (c'.nreg 81007)) := by
  have hq0 : c.nreg 81032 - c.nreg 81030 = k := by omega
  refine (FRS.while (OInv E c₀ c k)
    (fun d => d.nreg 81032 - d.nreg 81030) (outerK E Kp k) (by omega)
    (fun d hId hd hlt hroomd => ?_) hI ⟨hw, by omega, id, by grind⟩ (by grind)).mono (by grind)
    fun c' hP => ?_
  · obtain ⟨dw, df⟩ := hd
    have d32 : d.nreg 81032 = k := by
      grind
    rw [d32] at hlt
    have ok0 : okB E.W d.nmem [.constN 81031 0] d.nreg := by
      simp only [okB, okI, FScr, FOut]; norm_num
    refine FRS.seq (K₁ := 1) (K₂ := (pairK E Kp + 3) * k + 2 + 1) (auto FRS.block)
      (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono (by unfold outerK; omega) fun _ h => h
    have e₁ : ∀ q, c₁.nreg q = regB d.nmem [.constN 81031 0] d.nreg q := fun q => by rw [h₁]
    have f₁ : keeps c₁ d [81031] := fun q h => by
      rw_e₁_2
    have z31 : c₁.nreg 81031 = 0 := by rw [e₁]; simp [regB, regI, upd]
    have w₁ : FWin E c₁ := auto dw.congr'
    refine FRS.seq
      (auto innerLoop_fs hE hB hBT hI₁ w₁ ((by grind)) _ z31
        (hA _ hlt) hA (hPG _ hlt) hnW (by unfold outerK at hroomd; omega))
      fun c₂ hI₂ hA₂ h₂ => ?_
    obtain ⟨w₂, f₂⟩ := h₂
    have k1 : c₂.nreg 81012 = 1 := by rw [auto hI₂.hin, hE.k1]
    have i₂ : c₂.nreg 81030 = d.nreg 81030 := by
      grind [nPair30]
    have ok : okB E.W c₂.nmem [.addN 81030 81030 81012] c₂.nreg := by
      grind [okI, okB]
    refine (FRS.block hB _ hI₂ ok).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₂.nmem [.addN 81030 81030 81012] c₂.nreg q := fun q => by
      rw [h']
    have f' : keeps c' c₂ [81030] := fun q h => by
      rw_e_3
    have v30 : c'.nreg 81030 = d.nreg 81030 + 1 := by
      rw [e']; simp [regB, regI, upd, k1, i₂]
    have g07 : c'.nreg 81007 = c₂.nreg 81007 := by grind
    have c32 : c'.nreg 81032 = k := by
      grind [nPair32]
    refine ⟨⟨auto w₂.congr', by grind,
      by grind,
      by omega, fun i hi j hj => ?_⟩, by omega⟩
    rcases Nat.lt_or_ge i (d.nreg 81030) with h | h
    all_goals grind [PairDone.mono]
  grind [OInv, nPair32]
