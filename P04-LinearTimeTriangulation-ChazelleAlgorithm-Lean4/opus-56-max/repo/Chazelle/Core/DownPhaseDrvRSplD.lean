module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDrvRSplC

/-!
# Down-phase driver (RAM side): the splice, part 3 (the merge)

`splC_exec`: `spl5 ; cpS ; spl6 ; cpS ; mergeE` copies `E` and the sorted new codes side by side
into a fresh array and merges them into a second fresh array (register `210071`).
-/

namespace Chazelle.Core.DrvR

open Machine Programs SortL BuildRam

@[expose] public section

/-- The third part of the splice. -/
def splC : Stmt := spl5 ;; cpS ;; spl6 ;; cpS ;; mergeE

/-- The registers `spl5`, `spl6` write. -/
def Bs56 (r : ℕ) : Bool :=
  decide (r = 210030) || decide (210061 ≤ r ∧ r ≤ 210063) || decide (210070 ≤ r ∧ r ≤ 210073) ||
    decide (r = 9999)

/-- The registers `spl6` writes. -/
def Bs6 (r : ℕ) : Bool := decide (210061 ≤ r ∧ r ≤ 210063)

attribute [grind =] Bs56 Bs6

theorem wrM2_spl5 : wrM2 Bs56 (fun _ => false) spl5 = true := by decide
theorem wrM2_spl6 : wrM2 Bs6 (fun _ => false) spl6 = true := by decide
theorem wrM2_cpS : wrM2 Bcp (fun _ => false) cpS = true := by decide

/-- The cost of `splC`. -/
def splCCost (K K₂ : ℕ) : ℕ := 14 * K + 7 * (2 * K₂) + 11026 * (2 * (K + K₂)) + 40

attribute [grind =] splCCost

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The merged event list.** -/
theorem splC_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {D T SE Rb K K₂ : ℕ} {M : Model} {L' : List (ℕ × ℕ × ℕ)}
    {E E₂ : List ℕ}
    (h27 : c.nreg 210027 = 2 * K) (h28 : c.nreg 210028 = 2 * K₂) (h29 : c.nreg 210029 = 2 * (K + K₂))
    (h04 : c.nreg 210004 = SE) (h48 : c.nreg 210048 = Rb) (h34 : c.nreg 210034 = 1)
    (h40 : c.nreg 40000 = D) (h42 : c.nreg 42000 = T) (h42' : c.nreg 42001 = 2 * L'.length)
    (hlen : L'.length = K + K₂)
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hok : M.ChordTriplesOK P.sheared L') (hrec : RecsAt c.nmem T L')
    (hT : T + 8 * L'.length ≤ c.nreg ALLOC)
    (hE : seg c.nmem SE (2 * K) = E) (hSE : SE + 2 * K ≤ c.nreg ALLOC)
    (hE₂ : seg c.nmem Rb (2 * K₂) = E₂) (hRb : Rb + 2 * K₂ ≤ c.nreg ALLOC)
    (hcodes : ∀ x ∈ E ++ E₂, x < 2 * L'.length)
    (hroom : c.nreg ALLOC + 4 * (2 * (K + K₂)) + splCCost K K₂ + 1 ≤ W) :
    runs P W splC c (splCCost K K₂) c', WordsBounded W c' ∧
      c'.nreg 210071 = c.nreg ALLOC + 2 * (K + K₂) ∧
      c'.nreg ALLOC = c.nreg ALLOC + 2 * (K + K₂) + 2 * (K + K₂) ∧
      seg c'.nmem (c'.nreg 210071) (2 * (K + K₂)) = List.merge E E₂ (DownDrv.codeLeB M P.sheared L') ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      (agreesOn r c' c, bandOf r ∉ ({bSort, bSign, bBuild} : Finset ℕ) → Bs56 r = false → Bcp r = false →
        r ≠ ALLOC) ∧
      (∀ r, bandOf r ∉ ({bSign, bBuild} : Finset ℕ) → c'.rreg r = c.rreg r) ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  set A₃ := c.nreg ALLOC with hA₃
  set h := 2 * (K + K₂) with hh
  -- the arrays and the arguments of the first copy
  obtain ⟨c₁, k₁, e₁, hk₁, v30, v71, vA, v70, v72, v73, v61, v62, v63, hm₁⟩ : runsEq P W spl5 c 9 c₁,
    c₁.nreg 210030 = A₃ ∧ c₁.nreg 210071 = A₃ + h ∧
      c₁.nreg ALLOC = A₃ + h + h ∧ c₁.nreg 210070 = A₃ ∧ c₁.nreg 210072 = 2 * K ∧
      c₁.nreg 210073 = h ∧ c₁.nreg 210061 = 2 * K ∧ c₁.nreg 210062 = SE ∧ c₁.nreg 210063 = A₃ ∧
      c₁.nmem = c.nmem := by
    exec_block
    all_goals try (config_simp; (try simp only [h29, h27, h04, show c.nreg 9999 = A₃ from rfl]); omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      (try simp only [show ALLOC = 9999 from rfl]) <;> config_simp <;>
      (try simp only [h29, h27, h04, show c.nreg 9999 = A₃ from rfl])
  have g₁ := (exec_frameM e₁ (by decide : wrM Bs56 spl5 = true)).1
  -- copy `E`
  obtain ⟨c₂, k₂, e₂, hk₂, w₂, hs₂, hm₂, f₂⟩ := auto cpS_exec (P := P) e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, u61, u62, u63, hm₃⟩ : runsEq P W spl6 c₂ 3 c₃,
    c₃.nreg 210061 = 2 * K₂ ∧ c₃.nreg 210062 = Rb ∧ c₃.nreg 210063 = A₃ + 2 * K ∧
      c₃.nmem = c₂.nmem := by
    exec_block
    all_goals grind
  have g₃ :=
    (exec_frameM e₃ (by decide : wrM Bs6 spl6 = true)).1
  -- copy the new codes
  obtain ⟨c₄, k₄, e₄, hk₄, w₄, hs₄, hm₄, f₄⟩ := auto cpS_exec (P := P) e₃.wb_right
  have k5 : agreesOn r c₄ c₁, Bcp r = false → Bs6 r = false := by grind
  have hlow4 : sameBelow A₃ c₄.nmem c.nmem := by grind
  have hseg4 : seg c₄.nmem A₃ (2 * K) = E := by
    rw [auto seg_congr (m' := c₂.nmem), hs₂, hm₁, hE]
  have hseg4' : seg c₄.nmem (A₃ + 2 * K) (h - 2 * K) = E₂ := by
    rw [show h - 2 * K = 2 * K₂ by omega, hs₄, hm₃, auto seg_congr (m' := c.nmem), hE₂]
  obtain ⟨hM₄, hwf₄⟩ := auto desc_agree
  have hrec4 : RecsAt c₄.nmem T L' := fun q hq => by
    obtain ⟨r1⟩ := hrec q hq
    grind
  -- the merge
  obtain ⟨c₅, k₅, e₅, hk₅, w₅, hseg5, hm₅, fr₅, hA₅, rr₅, rm₅, o₅, -, -, -, -⟩ :=
    auto mergeE_exec (P := P) (W := W) hG hWn c₄ w₄ (S := A₃) (Dst := A₃ + h) (mid := 2 * K) (hi := h)
      (D := D) (T := T) (M := M) (L := L') (E := E) (E₂ := E₂)
      _ _
      _ _
      _ _
      _ _
      (auto hwf₄.mono)
  have hA₄ : c₄.nreg ALLOC = A₃ + h + h := by rwd [k5, vA]
  refine ⟨c₅, k₁ + (k₂ + (k₃ + (k₄ + k₅))), e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅,
    by grind, w₅, ?_, by grind, ?_, fun a ha => ?_,
    fun r hr h1 h2 hra => ?_, fun r hr => ?_, ?_, ?_⟩
  · rwd [auto fr₅ _ (by simp [bandOf, bSort, bSign, bBuild]), k5, v71]
  · rw [auto fr₅ _ (by simp [bandOf, bSort, bSign, bBuild]), k5 _ (by decide) (by decide), v71]
    omega
  · rw [hm₅ a (auto Or.inl), hlow4 a ha]
  · rw [fr₅ r hr hra, (show ∀ r, Bcp r = false → Bs56 r = false → c₄.nreg r = c.nreg r by grind) r h2 h1]
  · rw [rr₅ r hr, exec_frameM2 e₄ wrM2_cpS r rfl, exec_frameM2 e₃ wrM2_spl6 r rfl,
      exec_frameM2 e₂ wrM2_cpS r rfl, exec_frameM2 e₁ wrM2_spl5 r rfl]
  · rw [rm₅, f₄.2.2.1, (exec_frameM e₃ (by decide : wrM Bs6 spl6 = true)).2.2.1, f₂.2.2.1,
      (exec_frameM e₁ (by decide : wrM Bs56 spl5 = true)).2.2.1]
  · rw [o₅, f₄.2.2.2, (exec_frameM e₃ (by decide : wrM Bs6 spl6 = true)).2.2.2, f₂.2.2.2,
      (exec_frameM e₁ (by decide : wrM Bs56 spl5 = true)).2.2.2]
