module

public import OAI.NumberTheory.DirichletL.PrimeRows.ZGrowth
public import OAI.NumberTheory.DirichletL.PrimeRows.ReciprocalGrowth

public section

namespace OAI.SevenEighths.ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical

theorem physicalRow_first_x_growth (e eps : ℝ) (he : 0<e) (he' : e<1/1000)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail eps S)
    (T : Finset PrimeIdeal) (hT : ∀P∈T,P.val∉S)
    (η : Character) (u : FreeRow) (w z : ℂ) (l r : ℝ)
    (hl : (51/100:ℝ)≤l) (hlβ : HeckeZeroSupremum.beta+8*e≤l)
    (hw : -(1/100:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re)
    (hlw : 1+eps≤l+w.re) :
    ∃C : ℝ,0≤C ∧ ∀x : ℂ,l≤x.re → x.re≤r →
      ‖physicalCompensatedRow S hS T hT η u x w z‖≤C*(3+|x.im|)^2 := by
  obtain ⟨Cr,hCr,hr⟩ := targetRow_reciprocal_growth e 1 he he' (by norm_num) (by norm_num) S hS.prime
  obtain ⟨Ch,hCh,hh⟩ := unselectedCorrection_first_subpower 1 (by norm_num)
  let N : ℝ := ((Ideal.span {u.val}).absNorm)
  let A : T→ℝ := fun P=>selectedFirstBound P.val.val.absNorm r
  let L : ℝ := ‖LFunction (fixedSourcePrincipal S hS.prime) (6*z)‖*
    ‖HeckeOrigin.continued (rowCharacter S hS.prime u) w‖
  let B : ℝ := Cr*η.modulus.absNorm*N
  have hA (P : T) : 0≤A P := selectedFirstBound_nonneg P.val.val.absNorm r (Nat.cast_nonneg _)
  have hprod : 0≤∏P:T,A P := Finset.prod_nonneg (fun P _=>hA P)
  refine ⟨L*B*(Ch*N)* ∏P:T,A P,by positivity,?_⟩
  intro x hxl hxr
  unfold physicalCompensatedRow continuedCompensatedRow
  simp only [norm_mul]
  calc
    _ ≤ _ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using hr η u x (hlβ.trans hxl)) (by positivity))
        (mul_le_mul (by simpa only [Real.rpow_one] using hh eps S hS hfirst T η u x w z (hl.trans hxl) hw hz (by linarith)) (show ‖∏P∈T.attach,continuedCompensatedLocal η u P.val (outside_prime_supported S hS.bad P.val (hT P.val P.property)) x w z (star (idealCoeff η P.val.val)*P.val.val.absNorm^x) (P.val.val.absNorm^(-w))‖≤∏P:T,A P by
            rw [norm_prod]
            apply Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _)
            intro P hP
            exact continuedCompensatedLocal_first_bound η u P.val _
              (by exact_mod_cast hS.tail.norm_four P.val (hT P.val P.property)) r x w z (hl.trans hxl) hxr
              hw hz (by linarith [hfirst.positive])) (norm_nonneg _) (by positivity))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by ring
