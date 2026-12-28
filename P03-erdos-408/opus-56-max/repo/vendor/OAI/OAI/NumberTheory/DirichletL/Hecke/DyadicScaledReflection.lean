module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicScaled

public section

namespace OAI

open Set Complex

open scoped ContDiff

namespace SevenEighths.HeckeDyadic

open HeckeFamily HeckeReciprocalGrowth

theorem scaled_reflected_bound (e κ) (he : 0<e) (he' : e<1/1000)
    (hκ : 0<κ) (hκ' : κ≤1) :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (U r R η σ freq V C₂ Cn : ℝ) (n : ℕ),
      (χ j).modulus.absNorm≤U → 0≤r → r≤R → 0≤η → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → (3+(3*i+2 : ℕ)*T)^4≤U^η → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W ((1-a-6*e-σ : ℝ) +t*I)‖≤C₂) →
      (∀ x ∈ Icc (1-a-6*e-σ) (2-σ), ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W (x +t*I)‖≤Cn) →
      ‖polynomial (χ j) false W (U^r) σ freq‖≤
        C*C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)+C*Cn*U^(2*R+2+η)/(1+V)^n := by
  obtain ⟨Cg,Cr,hCg,hCr,hbound⟩ := reflected_polynomial_bound e κ he he' hκ
  let E := HeckeReciprocalBound.bound 2
  have hE : 0≤E := tsum_nonneg (fun _ => norm_nonneg _)
  let C := 1+2*Cr*Real.pi+6*Cg+E*Real.pi
  have hC : 0<C := by positivity
  refine ⟨C,hC,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j W A B hA hWs hW
    U r R η σ freq V C₂ Cn n hQ hr hrR hη hV hfreq hheight hC₂ hCn hm₂ hmn
  let H : ℝ := (3*i+2 : ℕ)*T
  have hH : 0≤H := by positivity
  have hU : 1≤U := (HeckeLogarithmicInput.modulus_norm_ge_one (χ j)).trans hQ
  have hUp : 0<U := lt_of_lt_of_le zero_lt_one hU
  have hD : 1≤U^r := Real.one_le_rpow hU hr
  have hb := hbound χ hχ T a i hT ha ha' hmax j W A B hA hWs hW
    (U^r) σ freq V C₂ Cn n hD hV hfreq hC₂ hCn hm₂ hmn
  have hcentral := show ((χ j).modulus.absNorm : ℝ)^(a-1/2+6*e)* ((OAI.SevenEighths.HeckeDeletionBounds.radical (χ j).modulus).absNorm : ℝ)^(6*e+2*κ)*(3+H)^2* presentationComplexity (χ j) H ^κ*(U^r)^(1/2-a-6*e)≤ 2*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η) by
      have hU := lt_of_lt_of_le zero_lt_one ((HeckeLogarithmicInput.modulus_norm_ge_one (χ j)).trans hQ)
      have hcost := show ((χ j).modulus.absNorm : ℝ)^(a-1/2+6*e)* ((OAI.SevenEighths.HeckeDeletionBounds.radical (χ j).modulus).absNorm : ℝ)^(6*e+2*κ)≤U^(a-1/2+12*e+2*κ) by
          have hU := lt_of_lt_of_le zero_lt_one
            ((HeckeLogarithmicInput.modulus_norm_ge_one (χ j)).trans hQ)
          calc
            _ ≤ _ :=
              mul_le_mul (Real.rpow_le_rpow (by positivity) hQ (by linarith))
                (Real.rpow_le_rpow (by positivity) ((radical_norm_le_modulus (χ j)).trans hQ) (by positivity))
                (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hU.le _)
            _ = _ := by
              rw [←Real.rpow_add hU]
              congr 1
              ring
      have hcomplex := presentation_cost (χ j) U H κ hQ hH hκ.le hκ'
      have hcomplex0 : 0≤ presentationComplexity (χ j) H ^κ := Real.rpow_nonneg (by
        unfold presentationComplexity OAI.SevenEighths.HeckeLogarithmic.complexity
        positivity) _
      calc
        _ ≤ U^(a-1/2+12*e+2*κ)*(3+H)^2*(2*U^(2*κ)*(3+H)^2)*(U^r)^(1/2-a-6*e) := by
          gcongr
        _ = 2*(U^(a-1/2+12*e+2*κ)*(U^r)^(1/2-a-6*e))*U^(2*κ)*(3+H)^4 := by ring
        _ ≤ 2*(U^(a-1/2+12*e+2*κ)*(U^r)^(1/2-a-6*e))*U^(2*κ)*U^η :=
          mul_le_mul_of_nonneg_left hheight (by positivity)
        _ = _ := by
          rw [show U^(a-1/2+12*e+2*κ)*(U^r)^(1/2-a-6*e)= U^((a-1/2)*(1-r)+6*e*(2-r)+2*κ) by
              rw [←Real.rpow_mul hU.le,←Real.rpow_add hU]
              congr 1
              ring]
          calc
            _ = 2*(U^((a-1/2)*(1-r)+6*e*(2-r)+2*κ)*U^(2*κ)*U^η) := by ring
            _ = 2*U^((a-1/2)*(1-r)+6*e*(2-r)+2*κ +2*κ+η) := by
              rw [←Real.rpow_add hU,←Real.rpow_add hU]
            _ = _ := by ring
  have hexternal := show (U^r)^(3/2 : ℝ)*((χ j).modulus.absNorm : ℝ)^(3/5 : ℝ)* ((OAI.SevenEighths.HeckeDeletionBounds.radical (χ j).modulus).absNorm : ℝ)^(1/10+κ)*(3+H)^2≤U^(2*R+2+η) by
      have hU := (HeckeLogarithmicInput.modulus_norm_ge_one (χ j)).trans hQ
      have hUp := lt_of_lt_of_le zero_lt_one hU
      have hR := (radical_norm_le_modulus (χ j)).trans hQ
      have hh : (3+H)^2≤U^η :=
        (pow_le_pow_right₀ (by linarith) (by decide)).trans hheight
      calc
        _ ≤ (U^r)^(3/2 : ℝ)*U^(3/5 : ℝ)*U^(1/10+κ)*U^η := by
          gcongr
        _ = U^(r*(3/2)+ 3/5 +(1/10+κ)+η) := by
          rw [←Real.rpow_mul hUp.le,←Real.rpow_add hUp,←Real.rpow_add hUp,←Real.rpow_add hUp]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hU (by nlinarith)
  have hpow : (U^r)^(3/2 : ℝ)≤U^(2*R+2+η) := by
    rw [←Real.rpow_mul hUp.le]
    exact Real.rpow_le_rpow_of_exponent_le hU (by nlinarith)
  have hwidth : |1+a+6*e|≤3 := abs_le.mpr ⟨by linarith,by linarith⟩
  let Q : ℝ := (χ j).modulus.absNorm
  let Rad : ℝ := (HeckeDeletionBounds.radical (χ j).modulus).absNorm
  have hc : C₂*(U^r)^(1/2-a-6*e)*(Cr*Q^(a-1/2+6*e)*Rad^(6*e+2*κ)*(3+H)^2*
      presentationComplexity (χ j) H ^κ)*Real.pi≤
      2*Cr*Real.pi *C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η) := by
    calc
      _ = C₂*Cr*Real.pi *(Q^(a-1/2+6*e)*Rad^(6*e+2*κ)*(3+H)^2*
        presentationComplexity (χ j) H ^κ*(U^r)^(1/2-a-6*e)) := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left hcentral (by positivity)
      _ = _ := by ring
  have hj : 2*(Cn*(U^r)^(3/2 : ℝ)*(Cg*Q^(3/5 : ℝ)*Rad^(1/10+κ)*(3+H)^2)/(1+V)^n)*|1+a+6*e|≤
      6*Cg *Cn*U^(2*R+2+η)/(1+V)^n := by
    calc
      _ = 2*Cn*Cg*((U^r)^(3/2 : ℝ)*Q^(3/5 : ℝ)*Rad^(1/10+κ)*(3+H)^2)/(1+V)^n*|1+a+6*e| := by ring
      _ ≤ 2*Cn*Cg*U^(2*R+2+η)/(1+V)^n*3 := by gcongr
      _ = _ := by ring
  have ht : Cn*(U^r)^(3/2 : ℝ)*E /(1+V)^n*Real.pi≤
      E*Real.pi *Cn*U^(2*R+2+η)/(1+V)^n := by
    calc
      _ ≤ Cn*U^(2*R+2+η)*E /(1+V)^n*Real.pi := by gcongr
      _ = _ := by ring
  have hcomp : 0≤ presentationComplexity (χ j) H ^κ := Real.rpow_nonneg (by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity) _
  apply (hb.trans (mul_le_of_le_one_left (by positivity) (by
      apply (div_le_one (by positivity)).mpr
      linarith [Real.pi_gt_three]))).trans
  have hcC : 2*Cr*Real.pi≤C := by nlinarith only [hCg,mul_nonneg hE Real.pi_pos.le]
  have heC : 6*Cg+E*Real.pi≤C := by nlinarith only [mul_pos hCr Real.pi_pos]
  calc
    _ ≤ 2*Cr*Real.pi *C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)+
        6*Cg *Cn*U^(2*R+2+η)/(1+V)^n+ E*Real.pi *Cn*U^(2*R+2+η)/(1+V)^n := by
      gcongr
    _ = 2*Cr*Real.pi *C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)+
        (6*Cg+E*Real.pi)*Cn*U^(2*R+2+η)/(1+V)^n := by ring
    _ ≤ _ := by gcongr
