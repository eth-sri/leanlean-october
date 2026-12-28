module

public import OAI.NumberTheory.DirichletL.Reflection.DyadicTail

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss CompletedDyadic CanonicalQuadraticSieve

noncomputable section

lemma ramifiedScale_one_cube (m) : ramifiedScale 1 completedRamifiedStep m ^3= 3 ^m := by
  simp only [ramifiedScale,one_mul]
  rw [← pow_mul,Nat.mul_comm m 3,pow_mul,show completedRamifiedStep^3=3 by
      unfold completedRamifiedStep
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num]

variable (scale : ℝ)

lemma rawDyadicCenter_pow_lower (hs : 0≤scale) (i) :
    scale* 2 ^(i.1+i.2.2+3*i.2.1)≤rawDyadicCenter scale i := by
  unfold rawDyadicCenter
  rw [ramifiedScale_one_cube,pow_add,pow_add,Nat.mul_comm 3 i.2.1,pow_mul]
  simp only [mul_assoc]
  have hm : (2:ℝ)^i.1≤3^i.1 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  gcongr

variable (B : ℝ)

def retainedDyadicBox  :=
  let n := columnDyadicLength (max 1 (B/scale))
  Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)

lemma center_mem_retainedDyadicBox (hs : 0<scale)
    (i) (hi : rawDyadicCenter scale i≤B) : i∈retainedDyadicBox scale B := by
  let R := max 1 (B/scale)
  have hR : 1≤R := le_max_left _ _
  have hl := Real.log_le_log (by positivity) (show 2^(i.1+i.2.2+3*i.2.1)≤R from ((le_div_iff₀ hs).mpr (by nlinarith only [rawDyadicCenter_pow_lower scale hs.le i,hi])).trans (le_max_right _ _))
  rw [Real.log_pow] at hl
  have hc' : i.1+i.2.2+3*i.2.1≤columnDyadicLength R := by exact_mod_cast (show ((i.1+i.2.2+3*i.2.1:ℕ):ℝ)≤columnDyadicLength R by
      apply le_trans ((le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl)
      exact Nat.le_ceil _)
  simp only [retainedDyadicBox,Finset.mem_product,Finset.mem_range]
  grind

lemma retainedDyadicBox_card :
    (retainedDyadicBox scale B).card=(columnDyadicLength (max 1 (B/scale))+1)^3 := by
  simp only [retainedDyadicBox,Finset.card_product,Finset.card_range]
  ring
