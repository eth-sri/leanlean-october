module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicScale
public import OAI.NumberTheory.DirichletL.Hecke.DyadicTailBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDyadic
open HeckeFamily HeckeDeletionBounds HeckeReciprocalGrowth HeckeLogarithmic

section
variable (χ : Character)

theorem presentation_cost (U H ε : ℝ)
    (hQ : (χ.modulus.absNorm : ℝ)≤U) (hH : 0≤H) (hε : 0≤ε) (hε' : ε≤1) :
    presentationComplexity χ H^ε≤2*U^(2*ε)*(3+H)^2 := by
  have hU := HeckeLogarithmicInput.modulus_norm_ge_one χ |>.trans hQ
  have hbase : 1≤3+H := by linarith
  have hc := presentationComplexity_le_of_modulus_le χ U H hQ
  rw [abs_of_nonneg hH] at hc
  have hp :=
    Real.rpow_le_rpow (by unfold presentationComplexity complexity; positivity) hc hε
  have he : (2*U^2*(3+H)^2)^ε=(2 : ℝ)^ε*U^(2*ε)*(3+H)^(2*ε) := by
    rw [Real.mul_rpow (by positivity) <| by positivity,Real.mul_rpow (by norm_num) <| by positivity]
    simp only [←Real.rpow_natCast,←Real.rpow_mul (by linarith : 0≤U),
      ←Real.rpow_mul (by linarith : 0≤3+H),Nat.cast_ofNat]
  rw [he] at hp
  have h2 : (2 : ℝ)^ε≤2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) hε'
  exact hp.trans <| mul_le_mul (mul_le_mul_of_nonneg_right h2 <| Real.rpow_nonneg (by linarith) _)
    (by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hbase <| by norm_num; linarith) (Real.rpow_nonneg (by linarith) _) <| by positivity

theorem positive_central_cost (U H a e ε η r : ℝ)
    (hQ : (χ.modulus.absNorm : ℝ)≤U) (hH : 0≤H) (hε : 0≤ε) (hε' : ε≤1)
    (hheight : (3+H)^4≤U^η) :
    (U^r)^(a+6*e-1/2)*presentationComplexity χ H^ε≤
      2*U^((a-1/2+6*e)*r+2*ε+η) := by
  have hU := lt_of_lt_of_le zero_lt_one <| HeckeLogarithmicInput.modulus_norm_ge_one χ |>.trans hQ
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (presentation_cost χ U H ε hQ hH hε hε' |>.trans
        <| mul_le_mul_of_nonneg_left (by
          apply le_trans _ hheight
          exact pow_le_pow_right₀ (by linarith) (by decide : 2≤4)) <| by positivity) <| by positivity) <| by
      rw [positive_scale_exponent U a e r hU, Real.rpow_add hU,Real.rpow_add hU]
      ring

theorem reflected_central_cost (U H a e ε η m : ℝ)
    (hQ : (χ.modulus.absNorm : ℝ)≤U) (hH : 0≤H) (ha : 1/2≤a)
    (he : 0≤e) (hε : 0≤ε) (hε' : ε≤1) (hheight : (3+H)^4≤U^η) :
    (χ.modulus.absNorm : ℝ)^(a-1/2+6*e)*
      𝒩 (radical χ.modulus)^(6*e+2*ε)*(3+H)^2*
      presentationComplexity χ H^ε*(U^m)^(1/2-a-6*e)≤
      2*U^((a-1/2)*(1-m)+6*e*(2-m)+4*ε+η) := by
  have hU := lt_of_lt_of_le zero_lt_one <| HeckeLogarithmicInput.modulus_norm_ge_one χ |>.trans hQ
  have hcost := reflected_conductor_cost χ U a e ε hQ ha he hε
  have hcomplex := presentation_cost χ U H ε hQ hH hε hε'
  have hcomplex0 : 0≤presentationComplexity χ H^ε := Real.rpow_nonneg (by
    unfold presentationComplexity complexity
    positivity) _
  calc
    _ ≤ U^(a-1/2+12*e+2*ε)*(3+H)^2*(2*U^(2*ε)*(3+H)^2)*(U^m)^(1/2-a-6*e) := by
      gcongr
    _ ≤ 2*(U^(a-1/2+12*e+2*ε)*(U^m)^(1/2-a-6*e))*U^(2*ε)*U^η :=
      le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left hheight <| by positivity
    _ = _ := by
      rw [reflected_scale_exponent U a e ε m hU]
      calc
        _ = 2*(U^((a-1/2)*(1-m)+6*e*(2-m)+2*ε)*U^(2*ε)*U^η) := by ring
        _ = 2*U^((a-1/2)*(1-m)+6*e*(2-m)+2*ε+2*ε+η) := by
          rw [←Real.rpow_add hU,←Real.rpow_add hU]
      ring

variable (U H κ η r R : ℝ) (hQ : (χ.modulus.absNorm : ℝ)≤U) (hH : 0≤H) (hκ : 0≤κ) (hκ' : κ≤1)
  (hr : 0≤r) (hrR : r≤R) (hheight : (3+H)^4≤U^η)
include hQ hH hκ hκ' hr hrR hheight

theorem direct_external_cost :
    (U^r) ^ᵣ (3/2)*presentationComplexity χ H^κ≤2*U^(2*R+2+η) := by
  have hU := HeckeLogarithmicInput.modulus_norm_ge_one χ |>.trans hQ
  have h := positive_central_cost χ U H 2 0 κ η r hQ hH hκ hκ' hheight
  norm_num only [mul_zero,add_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ <| by norm_num
  apply Real.rpow_le_rpow_of_exponent_le hU
  nlinarith

theorem reflected_external_cost :
    (U^r) ^ᵣ (3/2)*(χ.modulus.absNorm : ℝ) ^ᵣ (3/5)*
      𝒩 (radical χ.modulus)^(1/10+κ)*(3+H)^2≤U^(2*R+2+η) := by
  have hU := HeckeLogarithmicInput.modulus_norm_ge_one χ |>.trans hQ
  have hUp := lt_of_lt_of_le zero_lt_one hU
  have hR := radical_norm_le_modulus χ |>.trans hQ
  have hh :=
    pow_le_pow_right₀ (by linarith) (by decide : 2≤4) |>.trans hheight
  calc
    _ ≤ (U^r) ^ᵣ (3/2)*U ^ᵣ (3/5)*U^(1/10+κ)*U^η := by
      gcongr
    _ ≤ _ :=
      le_of_eq_of_le (by
      rw [←Real.rpow_mul hUp.le,←Real.rpow_add hUp,←Real.rpow_add hUp,←Real.rpow_add hUp]) <| Real.rpow_le_rpow_of_exponent_le hU <| by nlinarith

end

theorem central_squared_exponents (R a e κ η ε r m : ℝ)
    (hR : 0≤R) (he : 0≤e) (hκ : 0≤κ) (_hη : 0≤η)
    (hr : r≤R) (hm : 0≤m)
    (hbudget : 12*e*(R+2)+8*κ+2*η≤ε) :
    2*((a-1/2+6*e)*r+2*κ+η)≤(2*a-1)*r+ε ∧
    2*((a-1/2)*(1-m)+6*e*(2-m)+4*κ+η)≤(2*a-1)*(1-m)+ε := by
  have hEr := mul_le_mul_of_nonneg_left hr he
  have hEm := mul_nonneg he hm
  have hER := mul_nonneg he hR
  constructor <;> nlinarith

theorem indexed_height_bound (i I : ℕ) (hi : i≤I) (T : ℝ) (hT : 0≤T) :
    (3+(3*i+2 : ℕ)*T)^4≤(3*(I : ℝ)+5)^4*(1+T)^4 := by
  have hi' : (i : ℝ)≤I := by exact_mod_cast hi
  exact le_of_le_of_eq (pow_le_pow_left₀ (by positivity) (by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hi' hT,Nat.cast_nonneg (α:=ℝ) I]) 4)
    <| mul_pow _ _ _

theorem min_plain_bound (X C U δ m ε : ℝ)
    (h₁ : X≤C*U^(δ*m+ε)) (h₂ : X≤C*U^(δ*(1-m)+ε)) :
    X≤C*U^(δ*min m (1-m)+ε) := by
  grind

theorem squared_bound_of_central_and_error (z : ℂ) (U C E p b ε : ℝ)
    (hU : 1≤U) (hC : 0≤C) (hE : 0≤E) (hε : 0≤ε)
    (hb : 2*b≤ε)
    (hz : ‖z‖≤C*U^(p+b)+E*U^p) :
    ‖z‖^2≤(C+E)^2*U^(2*p+ε) := by
  have hUp := lt_of_lt_of_le zero_lt_one hU
  have hp₁ : U^(p+b)≤U^(p+ε/2) :=
    Real.rpow_le_rpow_of_exponent_le hU <| by linarith
  have hp₂ : U^p≤U^(p+ε/2) :=
    Real.rpow_le_rpow_of_exponent_le hU <| by linarith
  have hn : ‖z‖≤(C+E)*U^(p+ε/2) := le_trans hz <| le_of_le_of_eq (add_le_add
        (mul_le_mul_of_nonneg_left hp₁ hC) <| mul_le_mul_of_nonneg_left hp₂ hE) <| by ring
  exact le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) hn 2) <| by
      rw [mul_pow,show (U^(p+ε/2))^2=U^(2*p+ε) by
        rw [←Real.rpow_natCast,←Real.rpow_mul hUp.le]
        congr 1
        norm_num
        ring]

open scoped Classical Topology ContDiff
open Set Complex

section
variable (e κ : ℝ) (he : 0<e) (he' : e<1/1000) (hκ : 0<κ) (hκ' : κ≤1)
include he he' hκ hκ'

theorem scaled_direct_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (inverse : Bool) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (U r R η σ freq V C₂ Cn : ℝ) (n : ℕ),
      (χ j).modulus.absNorm≤U → 0≤r → r≤R → 0≤η → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → (3+(3*i+2 : ℕ)*T)^4≤U^η → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W <| ((a+6*e-σ : ℝ) : ℂ)+t*I‖≤C₂) →
      (∀ x ∈ Icc (a+6*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn) →
      ‖polynomial (χ j) inverse W (U^r) σ freq‖≤
        C*C₂*U^((a-1/2+6*e)*r+2*κ+η)+C*Cn*U^(2*R+2+η)/(1+V)^n := by
  obtain ⟨Cb,hCb,hbound⟩ := buffered_polynomial_bound e κ he he' hκ
  let E := HeckeReciprocalBound.bound 2
  have hE : 0≤E := tsum_nonneg fun _ => norm_nonneg _
  let C := 1+2*Cb*Real.pi+8*Cb+E*Real.pi
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j inverse W A B hA hWs hW
    U r R η σ freq V C₂ Cn n hQ hr hrR hη hV hfreq hheight hC₂ hCn hm₂ hmn
  let H := (3*i+2 : ℕ)*T
  have hH : 0≤H := by dsimp [H]; positivity
  have hU := HeckeLogarithmicInput.modulus_norm_ge_one (χ j) |>.trans hQ
  have hUp := lt_of_lt_of_le zero_lt_one hU
  have hb := hbound χ hχ T a i hT ha ha' hmax j inverse W A B hA hWs hW
    (U^r) σ freq V C₂ Cn n (Real.one_le_rpow hU hr) hV hfreq hC₂ hCn hm₂ hmn
  dsimp only at hb
  have hcentral := positive_central_cost (χ j) U H a e κ η r hQ hH hκ.le hκ' hheight
  have hexternal := direct_external_cost (χ j) U H κ η r R hQ hH hκ.le hκ' hr hrR hheight
  have hpow : (U^r) ^ᵣ (3/2)≤U^(2*R+2+η) := by
    rw [←Real.rpow_mul hUp.le]
    exact Real.rpow_le_rpow_of_exponent_le hU <| by nlinarith
  have hwidth : |2-a-6*e|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hc : C₂*(U^r)^(a+6*e-1/2)*(Cb*presentationComplexity (χ j) H^κ)*Real.pi≤
      2*Cb*Real.pi*C₂*U^((a-1/2+6*e)*r+2*κ+η) := by
    calc
      _ ≤ C₂*Cb*Real.pi*(2*U^((a-1/2+6*e)*r+2*κ+η)) :=
        le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left hcentral <| by positivity
      _ = _ := by ring
  have hj : 2*(Cn*(U^r) ^ᵣ (3/2)*(Cb*presentationComplexity (χ j) H^κ)/(1+V)^n)*|2-a-6*e|≤
      8*Cb*Cn*U^(2*R+2+η)/(1+V)^n := by
    calc
      _ = 2*Cn*Cb*((U^r) ^ᵣ (3/2)*presentationComplexity (χ j) H^κ)/(1+V)^n*|2-a-6*e| := by ring
      _ ≤ 2*Cn*Cb*(2*U^(2*R+2+η))/(1+V)^n*2 := by gcongr
      _ = _ := by ring
  have ht : Cn*(U^r) ^ᵣ (3/2)*E/(1+V)^n*Real.pi≤
      E*Real.pi*Cn*U^(2*R+2+η)/(1+V)^n := by
    calc
      _ ≤ Cn*U^(2*R+2+η)*E/(1+V)^n*Real.pi := by gcongr
      _ = _ := by ring
  have hfac : 1/(2*Real.pi)≤(1 : ℝ) := by
    apply div_le_one (by positivity) |>.mpr
    linarith [Real.pi_gt_three]
  have hcomp : 0≤presentationComplexity (χ j) H^κ := Real.rpow_nonneg (by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity) _
  apply hb.trans (mul_le_of_le_one_left (by positivity) hfac) |>.trans
  change _ ≤ _ at hc hj ht
  have hcC : 2*Cb*Real.pi≤C := by dsimp [C]; nlinarith [mul_nonneg hE Real.pi_pos.le]
  have heC : 8*Cb+E*Real.pi≤C := by dsimp [C]; nlinarith [Real.pi_pos]
  calc
    _ ≤ 2*Cb*Real.pi*C₂*U^((a-1/2+6*e)*r+2*κ+η)+
        8*Cb*Cn*U^(2*R+2+η)/(1+V)^n+E*Real.pi*Cn*U^(2*R+2+η)/(1+V)^n := by
      gcongr
    _ = 2*Cb*Real.pi*C₂*U^((a-1/2+6*e)*r+2*κ+η)+
        (8*Cb+E*Real.pi)*Cn*U^(2*R+2+η)/(1+V)^n := by ring
  gcongr

theorem scaled_reflected_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (T a : ℝ) (i : ℕ),
      2<T → 51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*T)<a+2*e →
      ∀ (j : ι) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ (U r R η σ freq V C₂ Cn : ℝ) (n : ℕ),
      (χ j).modulus.absNorm≤U → 0≤r → r≤R → 0≤η → 0≤V →
      |freq|+V≤(3*i+2 : ℕ)*T → (3+(3*i+2 : ℕ)*T)^4≤U^η → 0≤C₂ → 0≤Cn →
      (∀ t : ℝ, (1+|t|)^2*‖mellin W <| ((1-a-6*e-σ : ℝ) : ℂ)+t*I‖≤C₂) →
      (∀ x ∈ Icc (1-a-6*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤Cn) →
      ‖polynomial (χ j) false W (U^r) σ freq‖≤
        C*C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)+C*Cn*U^(2*R+2+η)/(1+V)^n := by
  obtain ⟨Cg,Cr,hCg,hCr,hbound⟩ := reflected_polynomial_bound e κ he he' hκ
  let E := HeckeReciprocalBound.bound 2
  have hE : 0≤E := tsum_nonneg fun _ => norm_nonneg _
  let C := 1+2*Cr*Real.pi+6*Cg+E*Real.pi
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ι _ χ hχ T a i hT ha ha' hmax j W A B hA hWs hW
    U r R η σ freq V C₂ Cn n hQ hr hrR hη hV hfreq hheight hC₂ hCn hm₂ hmn
  let H := (3*i+2 : ℕ)*T
  have hH : 0≤H := by dsimp [H]; positivity
  have hU := HeckeLogarithmicInput.modulus_norm_ge_one (χ j) |>.trans hQ
  have hUp := lt_of_lt_of_le zero_lt_one hU
  have hb := hbound χ hχ T a i hT ha ha' hmax j W A B hA hWs hW
    (U^r) σ freq V C₂ Cn n (Real.one_le_rpow hU hr) hV hfreq hC₂ hCn hm₂ hmn
  dsimp only at hb
  have hcentral := reflected_central_cost (χ j) U H a e κ η r hQ hH (by linarith) he.le hκ.le hκ' hheight
  have hexternal := reflected_external_cost (χ j) U H κ η r R hQ hH hκ.le hκ' hr hrR hheight
  have hpow : (U^r) ^ᵣ (3/2)≤U^(2*R+2+η) := by
    rw [←Real.rpow_mul hUp.le]
    exact Real.rpow_le_rpow_of_exponent_le hU <| by nlinarith
  have hwidth : |1+a+6*e|≤3 := abs_le.mpr ⟨by linarith,by linarith⟩
  let Q : ℝ := χ j |>.modulus.absNorm
  let Rad : ℝ := HeckeDeletionBounds.radical (χ j).modulus |>.absNorm
  have hc : C₂*(U^r)^(1/2-a-6*e)*(Cr*Q^(a-1/2+6*e)*Rad^(6*e+2*κ)*(3+H)^2*
      presentationComplexity (χ j) H^κ)*Real.pi≤
      2*Cr*Real.pi*C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η) := by
    calc
      _ ≤ C₂*Cr*Real.pi*(2*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)) :=
        le_of_eq_of_le (by ring) <| mul_le_mul_of_nonneg_left hcentral <| by positivity
      _ = _ := by ring
  have hj : 2*(Cn*(U^r) ^ᵣ (3/2)*(Cg*Q ^ᵣ (3/5)*Rad^(1/10+κ)*(3+H)^2)/(1+V)^n)*|1+a+6*e|≤
      6*Cg*Cn*U^(2*R+2+η)/(1+V)^n := by
    calc
      _ = 2*Cn*Cg*((U^r) ^ᵣ (3/2)*Q ^ᵣ (3/5)*Rad^(1/10+κ)*(3+H)^2)/(1+V)^n*|1+a+6*e| := by ring
      _ ≤ 2*Cn*Cg*U^(2*R+2+η)/(1+V)^n*3 := by gcongr
      _ = _ := by ring
  have ht : Cn*(U^r) ^ᵣ (3/2)*E/(1+V)^n*Real.pi≤
      E*Real.pi*Cn*U^(2*R+2+η)/(1+V)^n := by
    calc
      _ ≤ Cn*U^(2*R+2+η)*E/(1+V)^n*Real.pi := by gcongr
      _ = _ := by ring
  have hfac : 1/(2*Real.pi)≤(1 : ℝ) := by
    apply div_le_one (by positivity) |>.mpr
    linarith [Real.pi_gt_three]
  have hcomp : 0≤presentationComplexity (χ j) H^κ := Real.rpow_nonneg (by
    unfold presentationComplexity HeckeLogarithmic.complexity
    positivity) _
  apply hb.trans (mul_le_of_le_one_left (by positivity) hfac) |>.trans
  change _ ≤ _ at hc hj ht
  have hcC : 2*Cr*Real.pi≤C := by dsimp [C]; nlinarith only [hCg,mul_nonneg hE Real.pi_pos.le]
  have heC : 6*Cg+E*Real.pi≤C := by dsimp [C]; nlinarith only [mul_pos hCr Real.pi_pos]
  calc
    _ ≤ 2*Cr*Real.pi*C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)+
        6*Cg*Cn*U^(2*R+2+η)/(1+V)^n+E*Real.pi*Cn*U^(2*R+2+η)/(1+V)^n := by
      gcongr
    _ = 2*Cr*Real.pi*C₂*U^((a-1/2)*(1-r)+6*e*(2-r)+4*κ+η)+
        (6*Cg+E*Real.pi)*Cn*U^(2*R+2+η)/(1+V)^n := by ring
  gcongr

end

theorem source_dyadic_bounds (R dmax τ ε e κ η : ℝ)
    (hR : 0≤R) (hdmax : 0≤dmax) (hτ : 0<τ) (hε : 0<ε)
    (he : 0<e) (he' : e<1/1000) (hκ : 0<κ) (hκ' : κ≤1) (hη : 0≤η)
    (hbudget : 12*e*(R+2)+8*κ+2*η≤ε)
    (profileBound : ℕ → ℝ) (hprofile : ∀ k, 0≤profileBound k) :
    ∃ n : ℕ, ∃ C : ℝ, 0<C ∧
    ∀ (Z d : ℝ), 1≤Z → 0≤d → d≤dmax → 2<Z^τ →
    ∀ {ι : Type*} [Fintype ι] (χ : ι → Character)
      (hχ : ∀ j, (χ j).residue≠1) (a : ℝ) (i : ℕ),
      51/100≤a → a≤1 →
      HeckeDetectorZeros.zeroMaximum χ hχ (3*(i+1 : ℕ)*Z^τ)<a+2*e →
      ∀ (j : ι) (inverse : Bool) (W : ℝ → ℂ) (A B : ℝ),
      0<A → Function.support W⊆Icc A B → ContDiff ℝ ∞ W →
      ∀ r σ freq : ℝ, (χ j).modulus.absNorm≤Z^d → 0≤r → r≤R →
      |freq|+Z^τ/2≤(3*i+2 : ℕ)*Z^τ →
      (3+(3*i+2 : ℕ)*Z^τ)^4≤(Z^d)^η →
      (∀ x ∈ Icc (1-a-6*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^2*‖mellin W <| (x : ℂ)+t*I‖≤profileBound 2) →
      (∀ x ∈ Icc (1-a-6*e-σ) <| 2-σ, ∀ t : ℝ,
        (1+|t|)^(n+2)*‖mellin W <| (x : ℂ)+t*I‖≤profileBound (n+2)) →
      ‖polynomial (χ j) inverse W ((Z^d)^r) σ freq‖^2≤C*(Z^d)^((2*a-1)*r+ε) ∧
      ‖polynomial (χ j) false W ((Z^d)^r) σ freq‖^2≤C*(Z^d)^((2*a-1)*min r (1-r)+ε) := by
  obtain ⟨Cd,hCd,hdirect⟩ := scaled_direct_bound e κ he he' hκ hκ'
  obtain ⟨Cr,hCr,hreflect⟩ := scaled_reflected_bound e κ he he' hκ hκ'
  obtain ⟨n,htail⟩ := uniform_external_tail_order τ dmax (2*R+2+η) (R+1)
    hτ hdmax (by positivity) <| by positivity
  let K := Cd+Cr
  have hK := add_pos hCd hCr
  let M := K*profileBound 2
  let E := K*profileBound (n+2)*(2 : ℝ)^n
  let C := (M+E)^2+1
  have hM := mul_nonneg hK.le <| hprofile 2
  have hE : 0≤E := mul_nonneg (mul_nonneg hK.le <| hprofile <| n+2) <| by positivity
  refine ⟨n,C,by positivity,?_⟩
  intro Z d hZ hd hd' hT ι _ χ hχ a i ha ha' hmax j inverse W A B hA hWs hW
    r σ freq hQ hr hrR hfreq hheight hm₂ hmn
  let U := Z^d
  have hU := Real.one_le_rpow hZ hd
  have hV : 0≤Z^τ/2 := by positivity
  have hleft : a+6*e-σ ∈ Icc (1-a-6*e-σ) (2-σ) := ⟨by linarith,by linarith⟩
  have hsub : Icc (a+6*e-σ) (2-σ)⊆Icc (1-a-6*e-σ) (2-σ) := fun x hx => ⟨hleft.1.trans hx.1,hx.2⟩
  have hD (inv : Bool) := hdirect χ hχ (Z^τ) a i hT ha ha' hmax j inv W A B hA hWs hW
    U r R η σ freq (Z^τ/2) (profileBound 2) (profileBound <| n+2) n hQ hr hrR hη hV
    hfreq hheight (hprofile 2) (hprofile <| n+2)
    (hm₂ _ hleft) fun x hx => hmn x <| hsub hx
  have hP := hreflect χ hχ (Z^τ) a i hT ha ha' hmax j W A B hA hWs hW
    U r R η σ freq (Z^τ/2) (profileBound 2) (profileBound <| n+2) n hQ hr hrR hη hV
    hfreq hheight (hprofile 2) (hprofile <| n+2) (hm₂ _ ⟨le_rfl,by linarith⟩) hmn
  have hCdK : Cd≤K := le_add_of_nonneg_right hCr.le
  have hCrK : Cr≤K := le_add_of_nonneg_left hCd.le
  have hnormD (inv : Bool) :
      ‖polynomial (χ j) inv W (U^r) σ freq‖≤
        M*U^((a-1/2)*r+(6*e*r+2*κ+η))+
          K*profileBound (n+2)*U^(2*R+2+η)/(1+Z^τ/2)^n := by
    apply hD inv |>.trans
    dsimp only [M]
    rw [show (a-1/2+6*e)*r+2*κ+η=(a-1/2)*r+(6*e*r+2*κ+η) by ring]
    gcongr <;> exact hprofile _
  have hnormP : ‖polynomial (χ j) false W (U^r) σ freq‖≤
      M*U^((a-1/2)*(1-r)+(6*e*(2-r)+4*κ+η))+
        K*profileBound (n+2)*U^(2*R+2+η)/(1+Z^τ/2)^n := by
    apply hP.trans
    dsimp only [M]
    have hexp : (a-1/2)*(1-r)+6*e*(2-r)+4*κ+η=
        (a-1/2)*(1-r)+(6*e*(2-r)+4*κ+η) := by ring
    rw [hexp]
    gcongr <;> exact hprofile _
  have hfinish (z : ℂ) (p b : ℝ) (hp : -(R+1)≤p) (hb : 2*b≤ε)
      (hz : ‖z‖≤M*U^(p+b)+K*profileBound (n+2)*U^(2*R+2+η)/(1+Z^τ/2)^n) :
      ‖z‖^2≤C*U^(2*p+ε) := by
    have herror : K*profileBound (n+2)*U^(2*R+2+η)/(1+Z^τ/2)^n≤E*U^p := le_of_eq_of_le (by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (htail Z d p hZ hd hd' hp) <| mul_nonneg hK.le <| hprofile _) <| by ring
    have hs := squared_bound_of_central_and_error z U M E p b ε hU hM hE hε.le hb <| hz.trans <| add_le_add (le_refl _) herror
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg (by linarith) _
    dsimp [C]
    linarith
  have hpos : 0≤(a-1/2)*r := mul_nonneg (by linarith) hr
  have href : -(R+1)≤(a-1/2)*(1-r) := by
    have hp : (a-1/2)*r≤1/2*R := mul_le_mul (by linarith) hrR hr <| by norm_num
    nlinarith
  have hbud := central_squared_exponents R a e κ η ε r r hR he.le hκ.le hη hrR hr hbudget
  have hbD : 2*(6*e*r+2*κ+η)≤ε := by nlinarith [hbud.1]
  have hbP : 2*(6*e*(2-r)+4*κ+η)≤ε := by nlinarith [hbud.2]
  have hfinalD (inv : Bool) :
      ‖polynomial (χ j) inv W (U^r) σ freq‖^2≤C*U^((2*a-1)*r+ε) := by
    convert hfinish _ ((a-1/2)*r) (6*e*r+2*κ+η) (by linarith) hbD <| hnormD inv using 1 ;
      congr 2 ; ring
  exact ⟨hfinalD inverse,min_plain_bound _ C U (2*a-1) r ε (hfinalD false) <| by
    convert hfinish _ ((a-1/2)*(1-r)) (6*e*(2-r)+4*κ+η) href hbP hnormP using 1 ;
      congr 2 ; ring⟩

end OAI.SevenEighths.HeckeDyadic
