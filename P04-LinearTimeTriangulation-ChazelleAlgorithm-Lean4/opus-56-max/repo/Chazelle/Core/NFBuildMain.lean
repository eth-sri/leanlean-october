module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildZero
public import Chazelle.Core.NFBuildPhaseA
public import Chazelle.Core.NFBuildSpec

/-!
# WP-C (BuildNF), RAM part 26: the procedure and `BuildNFSpec`

`buildStmt`: for `K > 0`, phase A (records, sort of the event codes by `codeLe`) then phase B
(main pass, regions, layout); for `K = 0`, `zeroCase`.

* `buildNFRam : BuildNF.BuildNFRamSpec`;
* **`Chazelle.Core.buildNF : BuildNFSpec`** (with `BuildNF.buildNFSpec_of_ram`).
-/

namespace Chazelle.Core

namespace BuildRam

open Machine Machine.Stmt Programs SignK SortL

@[expose] public section

variable {a n j k r : ℕ} {BN BR B : ℕ → Bool} {s : Stmt}

/-- **The procedure of `BuildNFSpec`.** -/
def buildStmt : Stmt :=
  .instr (.constN 43250 0) ;; .ifLtN 43250 40002 (phaseA ;; phaseB) zeroCase

/-- The constant of the cost bound. -/
def κBuild : ℕ := 70000

attribute [grind =] κBuild

theorem clog_two_mul_le (K : ℕ) : Nat.clog 2 (2 * K) ≤ Nat.clog 2 K + 1 := by
  apply Nat.clog_le_of_le_pow
  have := Nat.le_pow_clog (by norm_num : 1 < 2) K
  omega

theorem sortCost_le (K : ℕ) :
    SortR.sortCost 11010 (2 * K) ≤ 44160 * (K * (Nat.clog 2 K + 1) + 1) := by
  unfold SortR.sortCost
  have h1 := clog_two_mul_le K
  have h2 : 2 * K * (Nat.clog 2 (2 * K) + 1) ≤ 2 * K * (Nat.clog 2 K + 2) :=
    auto Nat.mul_le_mul_left
  grind

theorem seg_getD {m : ℕ → ℕ} {E : List ℕ} (h : seg m a n = E) (hj : j < n) :
    m (a + j) = E.getD j 0 := by
  grind [seg]

/-! ## Separate write sets with natural stores -/

/-- The instruction writes a natural register in `BN` (or natural memory) or a real one in
`BR`. -/
def wrOKM2 (BN BR : ℕ → Bool) : Instr → Bool
  | .storeN _ _ => true
  | .inputSize r | .constN r _ | .copyN r _ | .addN r _ _ | .subN r _ _ | .loadN r _ => BN r
  | .constR r _ | .copyR r _ | .addR r _ _ | .subR r _ _ | .mulR r _ _ | .divR r _ _ => BR r
  | .loadR r _ | .readX r _ | .readY r _ => BR r
  | _ => false

/-- Every instruction satisfies `wrOKM2 BN BR`. -/
def wrM2 (BN BR : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .instr i => wrOKM2 BN BR i
  | .seq s t => wrM2 BN BR s && wrM2 BN BR t
  | .ifLtN _ _ t e => wrM2 BN BR t && wrM2 BN BR e
  | .ifLtR _ _ t e => wrM2 BN BR t && wrM2 BN BR e
  | .whileLtN _ _ b => wrM2 BN BR b
  | .whileLtR _ _ b => wrM2 BN BR b

/-- **The real registers outside `BR` are unchanged.** -/
theorem exec_frameM2 {P : Polygon} {W : ℕ} {c c' : Config}
    (h : Exec P W s c c' k) (hs : wrM2 BN BR s = true) :
    ∀ r, BR r = false → c'.rreg r = c.rreg r := by
  induction h with
  | skip _ => grind
  | @instr ins c c' _ he _ _ =>
    simp only [wrM2] at hs
    cases ins <;> simp only [wrOKM2, Bool.false_eq_true] at hs <;>
      simp only [Instr.effect, Option.some.injEq] at he <;>
      (try split at he) <;> (try simp only [Option.some.injEq, reduceCtorEq] at he) <;> subst he <;>
      intro j hj <;>
      first_rfl
  | seq _ _ ih₁ ih₂ =>
    grind [wrM2]
  | ifLtN_true _ _ ih =>
    grind [wrM2]
  | ifLtN_false _ _ ih =>
    grind [wrM2]
  | ifLtR_true _ _ ih =>
    grind [wrM2]
  | ifLtR_false _ _ ih =>
    grind [wrM2]
  | whileLtN_false _ _ => grind
  | whileLtN_true _ _ _ ih₁ ih₂ => exact fun r hr => (ih₂ hs r hr).trans (ih₁ hs r hr)
  | whileLtR_false _ _ => grind
  | whileLtR_true _ _ _ ih₁ ih₂ => exact fun r hr => (ih₂ hs r hr).trans (ih₁ hs r hr)

theorem wrM2_of_wrM (hN : ∀ r, B r = true → BN r = true)
    (hR : ∀ r, B r = true → BR r = true) (h : wrM B s = true) :
    wrM2 BN BR s = true := by
  induction s with
  | skip => rfl
  | instr i =>
    simp only [wrM] at h; simp only [wrM2]
    cases i <;> simp only [wrOKM, wrOK] at h <;> simp only [wrOKM2] <;>
      first | exact hN _ h | exact hR _ h | omega
  | seq s t ihs iht =>
    grind [wrM, wrM2]
  | ifLtN a b s t ihs iht =>
    grind [wrM, wrM2]
  | ifLtR a b s t ihs iht =>
    grind [wrM, wrM2]
  | whileLtN a b s ih => simp only [wrM] at h; grind [wrM2]
  | whileLtR a b s ih => simp only [wrM] at h; grind [wrM2]

theorem wrM2_phaseB : wrM2 BphaseB BRb phaseB = true := by
  simp only [phaseB, phaseB1, wrM2, show wrM2 BphaseB BRb setupB = true by decide, show wrM2 BphaseB BRb lohiS = true by decide, show wrM2 BphaseB BRb passLoop = true by
      refine wrM2_of_wrM (B := Bpass) (fun r hr => ?_) (fun r hr => ?_) ?_
      · cases hb : Bpass r
        · grind
        · by_contra_hc
          grind
      · cases hb : Bpass r
        · grind
        · by_contra hc
          have hc' : ¬ (r / 10000 = 1 ∨ r / 10000 = 4) := by grind
          have : Bpass r = false := Bpass_false (by omega)
          grind
      · exact wr_passBody, show wrM2 BphaseB BRb regPhase = true from wrM2_of_wrM
      (by grind)
      (by grind) wr_regPhase, Bool.and_self]

theorem wrM2_zeroCase : wrM2 BphaseB BRb zeroCase = true := by decide

section
variable (hr : bandOf r ∉ ({bBuild, bSort, bSign} : Finset ℕ))
include hr

theorem BphaseB_false
    (hra : r ≠ ALLOC) : BphaseB r = false := by
  grind

theorem BRb_false :
    BRb r = false := by
  grind

end

section exec

variable {P : Polygon} {W : ℕ}

/-- **The RAM part of `BuildNFSpec`.** -/
theorem buildNFRam : BuildNF.BuildNFRamSpec := by
  refine ⟨buildStmt, κBuild, ?_⟩
  intro P W c hw hpre hcost
  obtain ⟨hG, hWn, hwf, M, L, hM, hgood, hlen, hBL, hCL, hok⟩ := hpre
  simp only [rd, bandReg, bBuild] at hwf hM hlen hBL hCL ⊢
  norm_num at hwf hM hlen hBL hCL ⊢
  set K := L.length with hKdef
  set A₀ := c.nreg ALLOC with hA₀
  have_hA_6
  have hX : 1 ≤ K * (Nat.clog 2 K + 1) + 1 := by omega
  have hcost' : A₀ + κBuild * (K * (Nat.clog 2 K + 1) + 1) ≤ W := by
    grind [rd]
  have hsc := sortCost_le K
  unfold κBuild at hcost'
  -- the first instruction
  have_x₀
  have g₀ : keeps c₀ c [43250] := by grind
  by_cases hK : 0 < K
  · -- phase A
    obtain ⟨c₁, k₁, x₁, hk₁, w₁, F₁, d1, d2, d3, d4, d5, d6, d7, hrec, e1, e2, E, hE, hperm,
      hsort⟩ := phaseA_exec (P := P) hG hWn c₀ x₀.wb_right (M := M) (L := L) (D := c.nreg 40000)
        (B := c.nreg 40001) hwf hM hok hCL hBL (by grind) (by grind)
        (by grind)
        (by grind)
    rw [show c₀.nreg ALLOC = A₀ from (by grind)] at d2 hrec e1
    set SE := c₁.nreg 30005 with hSEdef
    set H := c₁.nreg 9999 with hHdef
    have_hElen
    have hlow₁ : sameBelow A₀ c₁.nmem c.nmem := by grind
    have hAH : A₀ ≤ H := by grind
    obtain ⟨hM₁, hwf₁⟩ := auto desc_agree
    obtain ⟨c₂, k₂, x₂, hk₂⟩ := auto phaseB_exec (P := P) hG
      hWn c₁ w₁ (M := M) (L := L) (E := E) (D := c.nreg 40000) (T := A₀) (SE := SE)
      (B := c.nreg 40001) (H := H) ⟨walkAx_of_goodModel hgood, hok, hperm,
          auto BuildNF.sorted_of_codeLe (walkAx_of_goodModel hgood)⟩ hK d1 d2 d3 d4 d5 d6 d7 rfl rfl
      (modelDescWF_mono hwf₁ hAH) hM₁ hrec _ (fun i hi => by
        obtain ⟨a1⟩ := hCL i hi
        grind) _
      fun j hj => auto seg_getD
    refine ⟨c₂, _, x₀ ;; auto .ifLtN_true _ (x₁ ;; x₂), ?_, fun M' L' hM' hlen' hL' => ?_, ?_⟩
    · rw [hlen]; unfold κBuild; grind
    · obtain rfl := NFLoc.modelDesc_unique hM hM'
      obtain rfl := BuildNF.chordListAt_unique hCL hL' (hlen.symm.trans hlen')
      grind
    grind [exec_frameM2, wrM2_phaseB]
  · -- `K = 0`
    obtain ⟨c', k, x, hk⟩ := auto zeroCase_exec (P := P) hWn c₀
      x₀.wb_right (M := M) (L := L) (E := []) (D := c.nreg 40000) (H := A₀) _
      _ _ hwf hM (by nlinarith)
    refine ⟨c', _, x₀ ;; auto .ifLtN_false, by grind, fun M' L' hM' hlen' hL' => ?_, ?_⟩
    · obtain rfl := NFLoc.modelDesc_unique hM hM'
      grind
    · have R' : ∀ r, BRb r = false → c'.rreg r = c.rreg r := fun r hr =>
        auto (exec_frameM2 x wrM2_zeroCase r hr).trans
      grind

end exec

end

end BuildRam

end Chazelle.Core

namespace Chazelle.Core

@[expose] public section

/-- **WP-C: `BuildNFSpec`.** -/
theorem buildNF : BuildNFSpec := BuildNF.buildNFSpec_of_ram BuildRam.buildNFRam
