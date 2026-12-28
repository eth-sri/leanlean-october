module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvRSplA
public import Chazelle.Core.NFBuildMain

/-!
# Down-phase driver (RAM side): the splice, part 1 (the new chord list)

`splA_exec`: `spl0 ; cpS ; spl1 ; cpS` writes `L ++ L₂` at the entry allocator `A₀` and sets the
size registers.
-/

namespace Chazelle.Core.DrvR

open Machine Programs SortL BuildRam

@[expose] public section

variable {m m' : ℕ → ℕ} {B A K B₂ K₂ : ℕ} {L L₂ : List (ℕ × ℕ × ℕ)} {c c' : Config}

/-- A chord list read from a copied segment. -/
theorem chordListAt_of_seg
    (h : ChordListAt m B L) (hs : seg m' A (3 * L.length) = seg m B (3 * L.length)) :
    ChordListAt m' A L := by
  intro i hi
  have e : ∀ q, q < 3 * L.length → m' (A + q) = m (B + q) := fun q hq => by
    have := congrArg (fun l => l.getD q 0) hs
    simp only [SortL.seg_getD _ hq] at this
    exact this
  obtain ⟨h1⟩ := h i hi
  refine_script
  · grind
  · rw [show A + 3 * i + 1 = A + (3 * i + 1) by ring, auto e,
      show B + (3 * i + 1) = B + 3 * i + 1 by ring]; omega
  · rw [show A + 3 * i + 2 = A + (3 * i + 2) by ring, auto e,
      show B + (3 * i + 2) = B + 3 * i + 2 by ring]; omega

/-- A chord list is the concatenation of its two parts. -/
theorem chordListAt_append
    (h₁ : ChordListAt m A L) (h₂ : ChordListAt m (A + 3 * L.length) L₂) :
    ChordListAt m A (L ++ L₂) := by
  grind [ChordListAt]

/-- The registers `spl0 ; cpS ; spl1 ; cpS` writes. -/
def BsA (r : ℕ) : Bool :=
  decide (210025 ≤ r ∧ r ≤ 210029) || decide (r = 210034) || decide (210060 ≤ r ∧ r ≤ 210067) ||
    decide (r = 9999)

attribute [grind =] BsA

theorem wrM_spl0 : wrM BsA spl0 = true := by decide

/-- The registers `spl1` writes. -/
def Bs1 (r : ℕ) : Bool := decide (210061 ≤ r ∧ r ≤ 210063)

attribute [grind =] Bs1

theorem wrM_spl1 : wrM Bs1 spl1 = true := by decide

theorem FrameM.of_s1 (h : FrameM Bs1 c c') : FrameM BsA c c' :=
  by grind

theorem FrameM.of_cp (h : FrameM Bcp c c') : FrameM BsA c c' :=
  by grind

section exec

variable {P : Polygon} {W : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The new chord list.** -/
theorem splA_exec (c : Config) (hw : WordsBounded W c)
 (h02 : c.nreg 210002 = B) (h03 : c.nreg 210003 = K)
    (h20 : c.nreg 210020 = B₂) (h21 : c.nreg 210021 = K₂) (hK : K = L.length)
    (hK₂ : K₂ = L₂.length) (hL : ChordListAt c.nmem B L) (hL₂ : ChordListAt c.nmem B₂ L₂)
    (hB : B + 3 * K ≤ c.nreg ALLOC) (hB₂ : B₂ + 3 * K₂ ≤ c.nreg ALLOC)
    (hroom : c.nreg ALLOC + 3 * (K + K₂) + 22 ≤ W) :
    runs P W (spl0 ;; cpS ;; spl1 ;; cpS) c (21 * (K + K₂) + 30) c', WordsBounded W c' ∧
      c'.nreg 210025 = K + K₂ ∧ c'.nreg 210026 = c.nreg ALLOC ∧ c'.nreg 210027 = 2 * K ∧
      c'.nreg 210028 = 2 * K₂ ∧ c'.nreg 210029 = 2 * (K + K₂) ∧ c'.nreg 210034 = 1 ∧
      c'.nreg ALLOC = c.nreg ALLOC + 3 * (K + K₂) ∧
      ChordListAt c'.nmem (c.nreg ALLOC) (L ++ L₂) ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧ FrameM BsA c c' ∧ c'.rreg = c.rreg := by
  set A₀ := c.nreg ALLOC with hA₀
  -- sizes and the first copy's arguments
  obtain ⟨c₁, k₁, e₁, hk₁, v25, v26, v27, v28, v29, v34, vA, v67, v61, v62, v63, hm₁⟩ :
      runsEq P W spl0 c 14 c₁, c₁.nreg 210025 = K + K₂ ∧ c₁.nreg 210026 = A₀ ∧
      c₁.nreg 210027 = 2 * K ∧ c₁.nreg 210028 = 2 * K₂ ∧ c₁.nreg 210029 = 2 * (K + K₂) ∧
      c₁.nreg 210034 = 1 ∧ c₁.nreg ALLOC = A₀ + 3 * (K + K₂) ∧ c₁.nreg 210067 = 3 * K ∧
      c₁.nreg 210061 = 3 * K ∧ c₁.nreg 210062 = B ∧ c₁.nreg 210063 = A₀ ∧ c₁.nmem = c.nmem := by
    exec_block
    all_goals try (config_simp; (try simp only [h02, h03, h21, show c.nreg 9999 = A₀ from rfl]); omega)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;>
      (try simp only [show ALLOC = 9999 from rfl]) <;> config_simp <;>
      (try simp only [h02, h03, h21, show c.nreg 9999 = A₀ from rfl]) <;> omega
  have f₁ := exec_frameM e₁ wrM_spl0
  -- copy `L`
  obtain ⟨c₂, k₂, e₂, hk₂, w₂, hs₂, hm₂, f₂⟩ := auto cpS_exec (P := P) e₁.wb_right
  obtain ⟨c₃, k₃, e₃, hk₃, w61, w62, w63, hm₃⟩ : runsEq P W spl1 c₂ 4 c₃,
    c₃.nreg 210061 = 3 * K₂ ∧ c₃.nreg 210062 = B₂ ∧ c₃.nreg 210063 = A₀ + 3 * K ∧
      c₃.nmem = c₂.nmem := by
    exec_block
    all_goals grind
  have f₃ := exec_frameM e₃ wrM_spl1
  obtain ⟨c₄, k₄, e₄, hk₄, w₄, hs₄, hm₄, f₄⟩ := auto cpS_exec (P := P) e₃.wb_right
  have k : agreesOn r c₄ c₁, Bcp r = false → Bs1 r = false := by grind
  refine ⟨c₄, k₁ + (k₂ + (k₃ + k₄)), e₁ ;; e₂ ;; e₃ ;; e₄, by omega, w₄,
    by grind, by grind,
    by grind, by grind,
    by grind, by grind,
    by grind, ?_, fun a ha => ?_,
    ((f₁.trans (FrameM.of_cp f₂)).trans (FrameM.of_s1 f₃)).trans (FrameM.of_cp f₄), ?_⟩
  · refine chordListAt_append (chordListAt_of_seg hL ?_) (chordListAt_of_seg hL₂ ?_)
    · rw [← hK, auto seg_congr (m := c₄.nmem) (m' := c₂.nmem)]
      grind
    · rw [← hK, ← hK₂, hs₄, hm₃]
      apply seg_congr; grind
  · rw [hm₄ _ (auto Or.inl), hm₃, hm₂ _ (auto Or.inl), hm₁]
  · funext r
    exact auto exec_frameM2 (e₁ ;; e₂ ;; e₃ ;; e₄) (BN := BsA) (BR := fun _ => false)
      _ r rfl
