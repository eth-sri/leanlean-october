module

public import OAI.NumberTheory.DirichletL.Detector.LowOriginalPools

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
variable {K : ℕ} (ell : Fin K→ℝ)

section
variable (J : Finset (Fin K))

def lowUnselectedLength  := ∑i∈J,ell i

def lowSelectedLength  := ∑i : SelectedSlot J,ell i.val

lemma lowLength_sum :
    lowUnselectedLength ell J+lowSelectedLength ell J=∑i,ell i := by
  rw [lowUnselectedLength,lowSelectedLength,Finset.sum_coe_sort]
  simp

end

lemma lowLength_bounds (hell : ∀i,0≤ell i)
    (hsum : ∑i,ell i≤1/6) (J) :
    0≤lowUnselectedLength ell J ∧ lowUnselectedLength ell J≤1/6 ∧
    0≤lowSelectedLength ell J ∧ lowSelectedLength ell J≤1/6-lowUnselectedLength ell J := by
  have hu : 0≤lowUnselectedLength ell J := Finset.sum_nonneg (fun i _=>hell i)
  have hs : 0≤lowSelectedLength ell J := Finset.sum_nonneg (fun i _=>hell i.val)
  grind [lowLength_sum]

end

lemma lowPhysicalScale_source (C) (Z L) (hZ : 0<Z) :
    lowPhysicalScale C (Z^(17/48:ℝ)/L) (Z^(23/48:ℝ)/L)=
      elementNorm C.generator*Z^(5/6:ℝ)/L^2 := by
  unfold lowPhysicalScale
  have he : Z^(17/48:ℝ)*Z^(23/48:ℝ)=Z^(5/6:ℝ) := by rw [←Real.rpow_add hZ];norm_num
  grind
