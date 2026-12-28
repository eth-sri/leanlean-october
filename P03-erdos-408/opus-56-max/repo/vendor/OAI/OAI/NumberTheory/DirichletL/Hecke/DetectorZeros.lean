module

public import OAI.NumberTheory.DirichletL.Hecke.BoundaryIntegration
public import OAI.NumberTheory.DirichletL.Detector
public import Mathlib.Analysis.Analytic.Order

@[expose] public noncomputable section

namespace OAI

open Set Filter

open scoped Classical

namespace SevenEighths.HeckeDetectorZeros

open HeckeFamily

section
variable (T : ℝ)

def rectangle : Set ℂ :=
  {s | 51/100 ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}

theorem rectangle_compact : IsCompact (rectangle T) := by
  rw [show rectangle T = Set.Icc (51/100) 1 ×ℂ Set.Icc (-T) T by
      ext z
      simp only [rectangle, Set.mem_ofPred_eq, Complex.mem_reProdIm, Set.mem_Icc, abs_le]
      tauto]
  exact isCompact_Icc.reProdIm isCompact_Icc

end

section
variable (χ : Character)

def zeros (T)  := {s ∈ rectangle T | LFunction χ s = 0}

theorem zeros_finite (hχ : χ.residue ≠ 1) (T) :
    (zeros χ T).Finite := by
  convert (rectangle_compact T).finite_sdiff_of_mem_codiscreteWithin
        (codiscreteWithin_mono (Set.subset_univ (rectangle T)) ((Complex.analyticOnNhd_univ_iff_differentiable.mpr (LFunction_entire_nonprincipal χ hχ)).preimage_zero_mem_codiscreteWithin
              (LFunction_ne_zero_of_one_lt_re χ (by norm_num))
              (Set.mem_univ 2) isConnected_univ)) using 1
  ext s
  simp [zeros]

section
variable (hχ : χ.residue ≠ 1) (T : ℝ)

def zeroFinset  :=
  (zeros_finite χ hχ T).toFinset

@[simp] theorem mem_zeroFinset (s : ℂ) :
    s ∈ zeroFinset χ hχ T ↔
      (51/100 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ LFunction χ s = 0 := by
  simp only [zeroFinset, Set.Finite.mem_toFinset, zeros, rectangle, Set.mem_ofPred_eq]
  tauto

end

end

variable {ι : Type*} [Fintype ι]

variable (χ : ι → Character)

section
variable (hχ : ∀ i, (χ i).residue ≠ 1) (T : ℝ)

def familyZeros  :=
  Finset.univ.biUnion (fun i => (zeroFinset (χ i) (hχ i) T).image (fun s => (i,s)))

@[simp] theorem mem_familyZeros (i : ι) (s : ℂ) :
    (i,s) ∈ familyZeros χ hχ T ↔
      (51/100 : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ LFunction (χ i) s = 0 := by
  simp [familyZeros]

def realParts  :=
  insert (51/100) ((familyZeros χ hχ T).image (fun p => p.2.re))

theorem realParts_nonempty :
    (realParts χ hχ T).Nonempty := Finset.insert_nonempty _ _

def zeroMaximum  :=
  (realParts χ hχ T).max' (realParts_nonempty χ hχ T)

theorem zero_re_le_maximum (i) {s } (hs : 51/100 ≤ s.re)
    (ht : |s.im| ≤ T) (hz : LFunction (χ i) s = 0) : s.re ≤ zeroMaximum χ hχ T := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(i,s), (mem_familyZeros χ hχ T i s).mpr ⟨hs, by
        by_contra hn
        exact LFunction_ne_zero_of_one_lt_re (χ i) (lt_of_not_ge hn) hz, ht, hz⟩, rfl⟩)

theorem maximum_attained
    (hmax : 51/100 < zeroMaximum χ hχ T) :
    ∃ i s, LFunction (χ i) s = 0 ∧ |s.im| ≤ T ∧ s.re = zeroMaximum χ hχ T := by
  have hm := show zeroMaximum χ hχ T ∈ realParts χ hχ T from Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with hm | hm
  · grind
  grind [mem_familyZeros]

end

theorem nonzero_on_buffered_disk (hχ : ∀ j, (χ j).residue ≠ 1)
    (T a e) (i : ℕ) (hT : 2 < T) (ha : 51/100 ≤ a) (he : 0 < e)
    (hmax : zeroMaximum χ hχ (3*(i+1 : ℕ)*T) < a+2*e)
    (j) (t) (ht : |t| ≤ (3*i+2 : ℕ)*T)
    {s } (hs : s ∈ Metric.closedBall (2 +t*Complex.I) (2-a-2*e)) :
    LFunction (χ j) s ≠ 0 := by
  have hn : ‖s-((2 : ℂ)+t*Complex.I)‖ ≤ 2-a-2*e := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hs
  have hr := Complex.abs_re_le_norm (s-((2 : ℂ)+t*Complex.I))
  have hi := Complex.abs_im_le_norm (s-(2+t*Complex.I))
  norm_num at hr hi
  have hre : a+2*e ≤ s.re := by grind
  intro hz
  have hle := zero_re_le_maximum χ hχ _ j (by linarith) (show |s.im| ≤ 3*(i+1 : ℕ)*T by grind) hz
  linarith
