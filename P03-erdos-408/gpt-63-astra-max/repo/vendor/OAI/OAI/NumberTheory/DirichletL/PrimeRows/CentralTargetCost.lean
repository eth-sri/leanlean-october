module

public import OAI.NumberTheory.DirichletL.Detector.CentralRepeatedSubset
public import OAI.NumberTheory.DirichletL.PrimeRows.ExhaustivePartition
public import OAI.NumberTheory.DirichletL.PrimeRows.CentralSlotSum

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeHighRowFamily
open scoped Classical
open HeckeFamily HeckeInverseAmplification ProbeCentralRepeatedProduct ProbeRowReflectedAllocation
open ProbeRowRadicalConductor HeckeReciprocalGrowth HeckeDeletionBounds

private lemma cost_power_identity (N L A R eps : ℝ) (hN : 0<N) (hL : 0<L) :
    N^A*N^R*L^2*(2*N^2*L^2)^eps=
      (2:ℝ)^eps*N^(A+R+2*eps)*L^(2+2*eps) := by
  have hp : (2*N^2*L^2)^eps=(2:ℝ)^eps*N^(2*eps)*L^(2*eps) := by
    rw [Real.mul_rpow (by positivity) <| by positivity,Real.mul_rpow (by positivity) <| by positivity,
      ←Real.rpow_two N,←Real.rpow_two L,←Real.rpow_mul hN.le,←Real.rpow_mul hL.le]
  rw [hp]
  trans (2:ℝ)^eps*(N^A*N^R*N^(2*eps))*(L^2*L^(2*eps))
  · ring
  · rw [←Real.rpow_add hN,←Real.rpow_add hN,←Real.rpow_two L,←Real.rpow_add hL]

theorem central_rowCost_bound (S : HeckeIdeals) (hS : ∀P∈S,Prime P)
    (e eps : ℝ) (he : 0<e) (heps : 0<eps) :
    ∃C : ℝ,0<C ∧ ∀(u : FreeRow) (a H : ℝ),51/100≤a → a≤1 → 0≤H →
      rowCost S hS u a e eps H≤
        C*rowNorm u^(a-1/2+12*e+4*eps)*(3+H)^(2+2*eps) := by
  let F : ℝ := fixedConductorConstant S
  have hF : 1≤F := by
    dsimp [F]
    exact_mod_cast fixedConductorConstant_pos S hS
  have hFp := zero_lt_one.trans_le hF
  refine ⟨(2:ℝ)^eps*F^(1/2+12*e+4*eps),by positivity,?_⟩
  intro u a H ha ha1 hH
  let N := F*rowNorm u
  let L := 3+H
  let A := a-1/2+6*e
  let R := 6*e+2*eps
  have hn := zero_lt_one.trans_le <| rowNorm_ge_one u
  have hN := mul_pos hFp hn
  have hL : 0<L := by dsimp [L];linarith
  have hR : 0≤R := by dsimp [R];positivity
  have hrad :=
    original_row_deletion_radical_le S hS u
  have hc : presentationComplexity (rowCharacter S hS u) H≤2*N^2*L^2 := by
    unfold presentationComplexity HeckeLogarithmic.complexity
    rw [abs_of_nonneg hH]
    calc
      _ ≤ N*(2*N*L^2) := by
        apply mul_le_mul hrad _ (by positivity) hN.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (original_row_conductor_le S hS u) <| by norm_num) <| sq_nonneg L
      _ = _ := by ring
  have hrpow := Real.rpow_le_rpow (show (0:ℝ)≤(radical (rowCharacter S hS u).modulus).absNorm by positivity) hrad hR
  have hbound : rowCost S hS u a e eps H≤N^A*N^R*L^2*(2*N^2*L^2)^eps := by
    unfold rowCost
    apply mul_le_mul _ (Real.rpow_le_rpow (show 0≤presentationComplexity (rowCharacter S hS u) H by
      unfold presentationComplexity HeckeLogarithmic.complexity;positivity) hc heps.le) (Real.rpow_nonneg (by
      unfold presentationComplexity HeckeLogarithmic.complexity;positivity) _) <| by positivity
    apply mul_le_mul_of_nonneg_right _ <| sq_nonneg L
    exact mul_le_mul_of_nonneg_left hrpow <| Real.rpow_nonneg hN.le _
  rw [cost_power_identity N L A R eps hN hL] at hbound
  rw [show A+R+2*eps=a-1/2+12*e+4*eps by dsimp [A,R];ring] at hbound
  apply hbound.trans
  dsimp only [N]
  rw [Real.mul_rpow hFp.le hn.le]
  have hf := Real.rpow_le_rpow_of_exponent_le hF
    <| show a-1/2+12*e+4*eps≤1/2+12*e+4*eps by linarith
  calc
    _ = (2:ℝ)^eps*F^(a-1/2+12*e+4*eps)*rowNorm u^(a-1/2+12*e+4*eps)*L^(2+2*eps) := by ring
    _ ≤ _ := by
      gcongr

open ProbePhysical

lemma presentationComplexity_norm_bound (χ : Character) (H : ℝ) :
    presentationComplexity χ H≤2*(χ.modulus.absNorm:ℝ)^2*(3+|H|)^2 := by
  have hd : radical χ.modulus∣χ.modulus := by
    unfold radical SmoothMobiusCorrection.primeProduct
    rw [SmoothMobiusCorrection.prod_primeSet χ.modulus fun J =>J]
    exact IdealMobiusDivisorSum.support_product_dvd χ.modulus_ne_bot <| Finset.Subset.refl _
  have hn : 𝒩 (radical χ.modulus)≤χ.modulus.absNorm := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr
      <| Ideal.absNorm_eq_zero_iff.not.mpr χ.modulus_ne_bot) <| map_dvd Ideal.absNorm hd
  unfold presentationComplexity HeckeLogarithmic.complexity
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hn <| by positivity) <| by ring

section
variable (S : HeckeIdeals) (hS : ∀P∈S,Prime P) (η : Character) (u : FreeRow)

lemma target_complexity_norm_bound (H : ℝ) (hH : 0≤H) :
    presentationComplexity (targetRow η u |>.excludePrimes S hS) H≤
      2*((fixedConductorConstant S:ℝ)*η.modulus.absNorm*rowNorm u)^2*(3+H)^2 := by
  have hn : (targetRow η u |>.excludePrimes S hS |>.modulus.absNorm:ℝ)≤
      (fixedConductorConstant S:ℝ)*η.modulus.absNorm*rowNorm u := by
    unfold rowNorm
    exact_mod_cast (by simpa only [fixedConductorConstant,mul_assoc,mul_comm,mul_left_comm] using
      targetRow_excluded_conductor S hS η u)
  apply presentationComplexity_norm_bound _ H |>.trans
  rw [abs_of_nonneg hH]
  gcongr

lemma target_complexity_power_bound (H eps : ℝ) (hH : 0≤H) (heps : 0≤eps) :
    presentationComplexity (targetRow η u |>.excludePrimes S hS) H^eps≤
      (2*(fixedConductorConstant S:ℝ)^2)^eps*(η.modulus.absNorm:ℝ)^(2*eps)*
        rowNorm u^(2*eps)*(3+H)^(2*eps) := by
  apply Real.rpow_le_rpow (show 0≤presentationComplexity (targetRow η u |>.excludePrimes S hS) H by
    unfold presentationComplexity HeckeLogarithmic.complexity;positivity)
    (target_complexity_norm_bound S hS η u H hH) heps |>.trans_eq
  rw [show 2*((fixedConductorConstant S:ℝ)*η.modulus.absNorm*rowNorm u)^2*(3+H)^2=
    2*(fixedConductorConstant S:ℝ)^2*(η.modulus.absNorm:ℝ)^2*rowNorm u^2*(3+H)^2 by ring,
    Real.mul_rpow (by positivity) <| by positivity,
    Real.mul_rpow (by positivity) <| by positivity,Real.mul_rpow (by positivity) <| by positivity,
    ←Real.rpow_two (η.modulus.absNorm:ℝ),←Real.rpow_two <| rowNorm u,←Real.rpow_two <| 3+H,
    ←Real.rpow_mul (by positivity : (0:ℝ)≤η.modulus.absNorm),
    ←Real.rpow_mul (rowNorm_ge_one u |>.trans' (by norm_num : (0:ℝ)≤1)),
    ←Real.rpow_mul (by linarith : 0≤3+H)]

end

variable (e eps : ℝ) (he : 0<e) (he' : e<1/1000) (heps : 0<eps) (S : HeckeIdeals)
  (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
include he he' heps hfirst

theorem centralRemainingScalar_arithmetic_bound :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) {ι : Type*} [Fintype ι] (ψ : ι→Character)
      (B a H : ℝ) (i : ℕ),2<B → 51/100≤a → a≤1 → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀x w z : ℂ,x.re=a+16*e → w.re=1-a-6*e → z.re=17/50 → |x.im|≤H →
      ‖centralRemainingScalar S hS η u x w z‖≤
        C*(η.modulus.absNorm:ℝ)^(2*eps)*rowNorm u^(3*eps)*(3+H)^(2*eps) := by
  obtain ⟨C,hC,hbound⟩ := centralRemainingScalar_bound e eps he he' heps
  have hF : 0<(fixedConductorConstant S:ℝ) := by exact_mod_cast fixedConductorConstant_pos S hS.prime
  refine ⟨C*(2*(fixedConductorConstant S:ℝ)^2)^eps,by positivity,?_⟩
  intro η u ι _ ψ B a H i hB ha ha1 hH hbin x w z hx hw hz hxi
  have hh := abs_nonneg _ |>.trans hxi
  apply hbound S hS hfirst η u ψ B a H i hB ha ha1 hH hbin x w z hx hw hz hxi |>.trans
  have hc := target_complexity_power_bound S hS.prime η u H eps hh heps.le
  have hn := zero_lt_one.trans_le <| rowNorm_ge_one u
  calc
    _ ≤ C*rowNorm u^eps*((2*(fixedConductorConstant S:ℝ)^2)^eps*(η.modulus.absNorm:ℝ)^(2*eps)*
        rowNorm u^(2*eps)*(3+H)^(2*eps)) := mul_le_mul_of_nonneg_left hc <| by positivity
    _ = _ := by
      rw [show 3*eps=eps+2*eps by ring,Real.rpow_add hn]
      ring

theorem central_remaining_rowCost_bound :
    ∃C : ℝ,0<C ∧ ∀(η : Character) (u : FreeRow) {ι : Type*} [Fintype ι] (ψ : ι→Character)
      (B a H : ℝ) (i : ℕ),2<B → 51/100≤a → a≤1 → H≤(3*i+2:ℕ)*B →
      detectorMaximum (sourceDetectorFamily S hS.prime η u ψ) (3*(i+1:ℕ)*B)<a+2*e →
      ∀x w z : ℂ,x.re=a+16*e → w.re=1-a-6*e → z.re=17/50 → |x.im|≤H →
      ‖centralRemainingScalar S hS η u x w z‖*ProbeCentralRepeatedProduct.rowCost S hS.prime u a e eps H≤
        C*(η.modulus.absNorm:ℝ)^(2*eps)*rowNorm u^(a-1/2+12*e+7*eps)*(3+H)^(2+4*eps) := by
  obtain ⟨C0,hC0,h0⟩ := centralRemainingScalar_arithmetic_bound e eps he he' heps S hS hfirst
  obtain ⟨C1,hC1,h1⟩ := central_rowCost_bound S hS.prime e eps he heps
  refine ⟨C0*C1,mul_pos hC0 hC1,?_⟩
  intro η u ι _ ψ B a H i hB ha ha1 hH hbin x w z hx hw hz hxi
  have hh := abs_nonneg _ |>.trans hxi
  have hn := zero_lt_one.trans_le <| rowNorm_ge_one u
  have hL : 0<3+H := by linarith
  have h0' := h0 η u ψ B a H i hB ha ha1 hH hbin x w z hx hw hz hxi
  apply mul_le_mul h0' (h1 u a H ha ha1 hh) (ProbeCentralRepeatedProduct.rowCost_nonneg S hS.prime u a e eps H)
    (by positivity) |>.trans_eq
  have hnp : rowNorm u^(3*eps)*rowNorm u^(a-1/2+12*e+4*eps)=
      rowNorm u^(a-1/2+12*e+7*eps) := by rw [←Real.rpow_add hn];congr 1;ring
  have hlp : (3+H)^(2*eps)*(3+H)^(2+2*eps)=(3+H)^(2+4*eps) := by
    rw [←Real.rpow_add hL];congr 1;ring
  grind

end OAI.SevenEighths.ProbeHighRowFamily
