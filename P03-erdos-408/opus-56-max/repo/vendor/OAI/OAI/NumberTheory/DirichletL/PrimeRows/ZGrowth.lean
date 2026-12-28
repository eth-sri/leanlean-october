module

public import OAI.NumberTheory.DirichletL.PrimeRows.FirstWGrowth
public import OAI.NumberTheory.DirichletL.Hecke.StripActual

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

theorem physicalRow_first_z_bounded (eps : ℝ)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail eps S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : FreeRow) (x w : ℂ)
    (hx : (51/100:ℝ)≤x.re) (hw : -(1/100:ℝ)≤w.re)
    (hxw : 1+eps≤x.re+w.re) :
    ∃C : ℝ,0≤C ∧ ∀z : ℂ,(17/50:ℝ)≤z.re →
      ‖physicalCompensatedRow S hS T hT η u x w z‖≤C := by
  obtain ⟨Ch,hCh,hh⟩ := unselectedCorrection_first_subpower 1 (by norm_num)
  let N : ℝ := ((Ideal.span {u.val}).absNorm:ℝ)
  let A : T→ℝ := fun P=>selectedFirstBound P.val.val.absNorm x.re
  let L : ℝ := HeckeReciprocalBound.bound 2*
    ‖HeckeOrigin.continued (rowCharacter S hS.prime u) w‖*
    ‖HeckeReciprocal.reciprocal ((targetRow η u).excludePrimes S hS.prime) x‖
  have hLb : 0≤HeckeReciprocalBound.bound 2 := by unfold HeckeReciprocalBound.bound; positivity
  have hA (P : T) : 0≤A P := selectedFirstBound_nonneg P.val.val.absNorm x.re (Nat.cast_nonneg _)
  have hprod : 0≤∏P:T,A P := Finset.prod_nonneg (fun P _=>hA P)
  refine ⟨L*(Ch*N)* ∏P:T,A P,by positivity,?_⟩
  intro z hz
  unfold physicalCompensatedRow continuedCompensatedRow
  simp only [norm_mul]
  rw [mul_assoc L]
  apply mul_le_mul _ (mul_le_mul (by simpa only [Real.rpow_one] using hh eps S hS hfirst T η u x w z hx hw hz hxw) (by
      rw [norm_prod]
      apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
      intro P hP
      exact continuedCompensatedLocal_first_bound η u P.val _
        (by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)) x.re x w z hx le_rfl
        hw hz (by linarith [hfirst.positive])) (norm_nonneg _) (by positivity))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (HeckeStripActual.LFunction_norm_le _ (by norm_num) (by norm_num;linarith)) (norm_nonneg _)) (norm_nonneg _)
