module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalization
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedRoot

public section

namespace OAI.SevenEighths.CenteredMomentFirstMixedNormalizationActual

open HeckeFamily CanonicalQuadraticSieve CompletedGauss ActualEisensteinCubic CenteredMomentSecondHeightFamily CenteredMomentFirstPhysicalSource CenteredMomentFirstCanonicalFamily CenteredMomentFirstExceptionalPrefactor CenteredMomentFirstMixedNormalization CenteredMomentFirstMixedAllowance CenteredMomentDescentLedger CenteredMomentSectorLocalization CenteredMomentCanonicalFirst CenteredMomentFirstScale CenteredMomentAmplificationErrorEnergy CenteredMomentFirstAmplificationChoice

local notation "O"=>HeckeFamily.O

variable (η τ : Character) (C D : Ideal O) (hC : Supported C)
include hC

theorem actual_reference_width
    (E)(K Z)(_hK:0<K)(_hZ:1<Z)
    (hmod:τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span { 72 }*
      Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E*activeConductor C D}):
    Real.logb Z K+Real.logb Z τ.modulus.absNorm -
      Real.logb Z ((Ideal.span {primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E}).absNorm)-
      Real.logb Z ((Ideal.span {activeConductor C D}).absNorm)=
      Real.logb Z K+Real.logb Z η.modulus.absNorm +Real.logb Z fixedPresentationCost :=by
  have hE:=norm_pos _ (subsetGenerator_supported C D hC E).1
  have hR:=active_norm_pos C D
  have hq:=norm_pos _ η.modulus_ne_bot
  have hfixed:=fixedPresentationCost_pos
  rw [fixed_presentation_norm η τ C D E hmod]
  simp only [eisEmbedding_norm_sq_eq_absNorm_span]
  simp (disch := positivity) only [Real.logb_mul]
  ring

variable (hD : Supported D) (hCD : primeSupport C=primeSupport D) (E : Finset (CommonIndex C D)) (K V Z j g : ℝ)
include hD hCD

theorem actual_exceptional_reference (w wo ell)
    (hK:0<K)(hV:0<V)(hZ:1<Z)
    (hmod:τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span { 72 }*
      Ideal.span {primeSubsetGenerator (fun P =>P.val) E*activeConductor C D}):
    let c:=Real.logb Z C.absNorm ;
    let d:=Real.logb Z D.absNorm ;
    let q:=Real.logb Z τ.modulus.absNorm ;
    let K0:=Real.logb Z (firstNominalScale C D
      (Ideal.span {primeSubsetGenerator (fun P =>P.val) E}) K V);
    let M:=Real.logb Z K+Real.logb Z η.modulus.absNorm +Real.logb Z fixedPresentationCost;
    V/ C.absNorm *Z^(-wo)*(V/ C.absNorm /Z^w)^((1:ℝ)/3)*
      (Z^(j+g))^((5:ℝ)/6)*Z^(-ell)/
      (τ.modulus.absNorm *(V/ C.absNorm)^2*Z^ allowance C D Z)=
      Z^(Real.logb Z V-5*M/6-firstSaving c (d+K0-j) w q wo (allowance C D Z) g ell) :=by
  have hh:=exceptional_reference_identity Z V C.absNorm D.absNorm
    ((Ideal.span {primeSubsetGenerator (fun P=>P.val) E}).absNorm)
    ((Ideal.span {activeConductor C D}).absNorm) K τ.modulus.absNorm
    w wo (allowance C D Z) j g ell hZ hV (norm_pos C hC.1) (norm_pos D hD.1)
    (norm_pos _ (subsetGenerator_supported C D hC E).1) (active_norm_pos C D) hK
    (norm_pos _ τ.modulus_ne_bot)
  dsimp only at hh ⊢
  rw [actual_reference_width η τ C D hC E K Z hK hZ hmod] at hh
  rwa [nominal_equal_support C D _ hC.1 hD.1 hCD K V]

theorem actual_error_reference_le(hK:0<K)(hV:0<V)(hZ:1<Z)
    (hmod:τ.modulus=η.modulus*Ideal.span {fixedBadMask}*Ideal.span { 72 }*
      Ideal.span {primeSubsetGenerator (fun P =>P.val) E*activeConductor C D})
    (p:O)(hp:p≠0)(k)(hk:k=1 ∨ k=6 ∨ k=7):
    let c:=Real.logb Z C.absNorm ;
    let d:=Real.logb Z D.absNorm ;
    let q:=Real.logb Z τ.modulus.absNorm ;
    let K0:=Real.logb Z (firstNominalScale C D
      (Ideal.span {primeSubsetGenerator (fun P =>P.val) E}) K V);
    let M:=Real.logb Z K+Real.logb Z η.modulus.absNorm +Real.logb Z fixedPresentationCost;
    V/ C.absNorm *localErrorCost p (k-1)*
      (V/ C.absNorm / normValue p ^k)^((1:ℝ)/3)*(Z^(j+g))^((5:ℝ)/6)/
      (τ.modulus.absNorm *(V/ C.absNorm)^2*Z^ allowance C D Z)≤
      Z^(Real.logb Z V-5*M/6-firstSaving c (d+K0-j) (errorRemoval p Z k) q
        (errorMoving p Z k) (allowance C D Z) g 0) :=by
  have hCpos:=norm_pos C hC.1
  have hqpos:=norm_pos _ τ.modulus_ne_bot
  have hnpos:=normValue_pos p hp
  have hh:=actual_exceptional_reference η τ C D hC hD hCD E K V Z j g
    (errorRemoval p Z k) (errorMoving p Z k) 0 hK hV hZ hmod
  dsimp only at hh ⊢
  rw [errorRemoval_power p hp Z hZ k,neg_zero,Real.rpow_zero,mul_one] at hh
  rw [←hh]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (actual_error_weight p hp Z hZ k hk) (by positivity)
