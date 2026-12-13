module

public import OAI.NumberTheory.DirichletL.PrimeRows.CentralErrorSaving
public import OAI.NumberTheory.DirichletL.PrimeRows.CentralCube

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open Set HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary
variable {ι : Type*} [Fintype ι]

theorem original_row_cube_arbitrary_saving (K : ℕ) (τ saving b ζ : ℝ)
    (hτ : 0<τ) (hb : 0<b) (hζ : ζ≤1/48)
    (e : ℝ) (he : 0<e) (he' : e<1/1000)
    (S : HeckeIdeals) (hS : SourceExclusions S) (hmax : ∀P∈S,P.IsMaximal)
    (hfirst : FirstTail (4*e) S)
    (W0 W1 : 𝒮ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1) :
    ∃C : ℝ,0≤C ∧ ∀(η : Character) (u : FreeRow),u.val≠1 →
      ∀(P : Fin K→PrimeIdeal),Function.Injective P → ∀hPS : ∀j,(P j).val∉S,
      ∀ψ : ι→Character,∀Z : ℝ,1≤Z →
      𝒩 (⟮u.val⟯:HeckeIdeal)≤Z^((13/16:ℝ)+ζ) →
      ∀length : Fin K→ℝ,(∑j,length j)=(1/6:ℝ) →
      (∀j,(P j |>.val.absNorm:ℝ)≤b*Z^length j) →
      ∀a B H : ℝ,∀i : ℕ,(51/100:ℝ)≤a → a≤1 → 2<B → Z^τ≤H → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ‖rowIntegral η S (calibrationForSet S hmax) (fun j=>CompletedGauss.primaryGenerator (P j).val)
          W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z u-
        centralCubeIntegral S hS hmax P hPS η u W0 W1 (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z a e H‖≤
        C*(η.modulus.absNorm:ℝ)^2*Z^(-saving) := by
  obtain ⟨N,hN⟩ := exists_nat_gt <| ((17/2:ℝ)+saving)/τ
  have hN' := (div_lt_iff₀ hτ).mp hN |>.trans_eq (mul_comm _ _)
  obtain ⟨C,hC,hbound⟩ := uniform_original_row_cube_error (ι:=ι) K e he he' S hS hmax hfirst
    W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 N
  refine ⟨C*(b^K)^3,mul_nonneg hC <| pow_nonneg (pow_nonneg hb.le _) _,?_⟩
  intro η u hu P hP hPS ψ Z hZ huZ length hl hp a B H i ha haTop hB hHlo hH hbin
  have hZ0 := lt_of_lt_of_le zero_lt_one hZ
  have hH0 := Real.rpow_nonneg hZ0.le τ |>.trans hHlo
  have hmain := hbound η u hu P hP hPS ψ (Z ^ᵣ (17/48)) (Z ^ᵣ (23/48)) Z
    (Real.rpow_pos_of_pos hZ0 _) (Real.rpow_pos_of_pos hZ0 _) hZ a B H i ha haTop hB hH0 hH hbin
  have hcost := central_arithmetic_cost_bound η u P Z b ζ hZ hb.le hζ huZ length hl hp
  have hscale := central_source_crude_scale hZ (by linarith : 0≤a) he.le
  have hden : Z^(τ*N)≤height H^N := by
    rw [Real.rpow_mul_natCast hZ0.le]
    apply pow_le_pow_left₀ (Real.rpow_nonneg hZ0.le _) (hHlo.trans _) N
    simp only [height,abs_of_nonneg hH0]
    linarith
  have hsave : Z ^ᵣ (17/2)/Z^(τ*N)≤Z^(-saving) := by
    rw [←Real.rpow_sub hZ0]
    exact Real.rpow_le_rpow_of_exponent_le hZ <| by linarith
  apply hmain.trans
  calc
    _ ≤ C*((η.modulus.absNorm:ℝ)^2*(b^K)^3*Z ^ᵣ (13/2))*Z ^ᵣ 2/height H^N := by
      apply div_le_div_of_nonneg_right _ <| pow_nonneg (height_pos _).le _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hcost hC) hscale (by positivity) <| by positivity
    _ = C*(b^K)^3*(η.modulus.absNorm:ℝ)^2*(Z ^ᵣ (17/2)/height H^N) := by
      rw [←show Z ^ᵣ (13/2)*Z ^ᵣ 2=Z ^ᵣ (17/2) by rw [←Real.rpow_add hZ0];norm_num]
      ring
    _ ≤ _ :=
      le_trans (by
      gcongr <;> linarith) <| mul_le_mul_of_nonneg_left hsave <| by positivity

end OAI.SevenEighths.ProbeHighRowFamily
