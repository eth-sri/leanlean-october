module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralRectangle

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbePhysical
variable {ι : Type*} [Fintype ι]

lemma central_source_crude_scale {Z a e : ℝ} (hZ : 1≤Z) (ha : 0≤a) (he : 0≤e) :
    (Z ^ᵣ (17/48))^(1/2-(17/50:ℝ))*Z^(2+(17/50:ℝ)-1)*
      (Z ^ᵣ (23/48))^(1-a-6*e-1)≤Z ^ᵣ 2 := by
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  simp_rw [←Real.rpow_mul hZ0.le]
  rw [←Real.rpow_add hZ0,←Real.rpow_add hZ0]
  exact Real.rpow_le_rpow_of_exponent_le hZ <| by nlinarith

variable {K : ℕ} (η : Character) (u : FreeRow) (P : Fin K→PrimeIdeal)

lemma central_prime_product_bound
    (Z b : ℝ) (hZ : 0<Z) (_hb : 0≤b) (length : Fin K→ℝ)
    (hlength : ∑j,length j=(1/6:ℝ)) (hP : ∀j,(P j |>.val.absNorm:ℝ)≤b*Z^length j) :
    (∏j,(P j |>.val.absNorm:ℝ))≤b^K*Z ^ᵣ (1/6) := le_of_le_of_eq (Finset.prod_le_prod₀ (fun j _=>Nat.cast_nonneg _) fun j _=>hP j) <| by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.rpow_sum_of_pos hZ,hlength]

lemma central_arithmetic_cost_bound
    (Z b ζ : ℝ) (hZ : 1≤Z) (hb : 0≤b) (hζ : ζ≤1/48)
    (hu : 𝒩 (⟮u.val⟯:HeckeIdeal)≤Z^((13/16:ℝ)+ζ))
    (length : Fin K→ℝ) (hlength : ∑j,length j=(1/6:ℝ))
    (hP : ∀j,(P j |>.val.absNorm:ℝ)≤b*Z^length j) :
    contourArithmeticCost η u P≤(η.modulus.absNorm:ℝ)^2*(b^K)^3*Z ^ᵣ (13/2) := by
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  have hu' :=
    hu.trans <| by simpa using Real.rpow_le_rpow_of_exponent_le hZ <| show (13/16:ℝ)+ζ≤1 by linarith
  have hp := central_prime_product_bound P Z b hZ0 hb length hlength hP
  have hp0 : 0≤∏j,(P j |>.val.absNorm:ℝ) := Finset.prod_nonneg fun j _=>Nat.cast_nonneg _
  unfold contourArithmeticCost
  calc
    _ ≤ (η.modulus.absNorm:ℝ)^2*Z^6*(b^K*Z ^ᵣ (1/6))^3 := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu' 6) <| sq_nonneg _)
        (pow_le_pow_left₀ hp0 hp 3) (pow_nonneg hp0 3) <| mul_nonneg (sq_nonneg _) <| pow_nonneg hZ0.le 6
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hZ0.le,←Real.rpow_natCast Z 6]
      rw [←show Z ^ᵣ 6*Z^((1/6:ℝ)*(3:ℕ))=Z ^ᵣ (13/2) by rw [←Real.rpow_add hZ0];norm_num]
      norm_num only [Nat.cast_ofNat]
      ring

end OAI.SevenEighths.ProbeHighRowFamily
