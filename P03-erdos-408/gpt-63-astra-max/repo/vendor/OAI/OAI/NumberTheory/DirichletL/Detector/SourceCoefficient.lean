module

public import OAI.NumberTheory.DirichletL.Detector.ReciprocityCRT
public import OAI.NumberTheory.DirichletL.Detector.CubicGaussCRT
public import OAI.NumberTheory.DirichletL.Detector.CompletedCRTPhase
public import OAI.NumberTheory.DirichletL.Detector.CalibrationCancellation

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open ActualEisensteinCubic CompletedGauss CanonicalRowCompletion CanonicalQuadraticSieve
open ConcretePrimeRowBridge ProbePhase

lemma supported_completed (c n : Eis) (hc : Supported ⟮c⟯)
    (hn : Supported ⟮n⟯) : Supported ⟮c*n^3⟯ := by
  rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow]
  apply supported_mul_iff _ _ |>.mpr
  refine ⟨hc,?_⟩
  have hn3 := supported_mul_iff _ _ |>.mpr ⟨(supported_mul_iff _ _ |>.mpr ⟨hn,hn⟩),hn⟩
  simpa only [pow_succ, pow_zero, one_mul] using hn3

lemma primary_completed (c n : Eis) (hc : goodLambda^2∣c-1)
    (hn : goodLambda^2∣n-1) : goodLambda^2∣c*n^3-1 := by
  convert (dvd_add (dvd_mul_of_dvd_left hc <| n^3)
    <| dvd_mul_of_dvd_left hn <| n^2+n+1) using 1 ; ring

def correctedFiniteCoefficient (I : EisIdeal) (hI : primaryGenerator I≠0)
    (A s : Eis) (hA : A≠0) (H : Eis) : ℂ :=
  gaussTwo I hI * star (G A) * reciprocityCoefficient A s hA H

theorem correctedFiniteCoefficient_product (I J : EisIdeal)
    (hI : CubicSieve.Admissible I) (hJ : CubicSieve.Admissible J)
    (hIJ : CubicSieve.Admissible <| I*J) (hIJcop : IsCoprime I J)
    (n m s r : Eis)
    (hc : Supported ⟮primaryGenerator I⟯) (hd : Supported ⟮primaryGenerator J⟯)
    (hn : Supported ⟮n⟯) (hm : Supported ⟮m⟯)
    (hs : Supported ⟮s⟯) (hr : Supported ⟮r⟯)
    (hpc : goodLambda^2∣primaryGenerator I-1) (hpd : goodLambda^2∣primaryGenerator J-1)
    (hpn : goodLambda^2∣n-1) (hpm : goodLambda^2∣m-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (primaryGenerator I*n^3*s) <| primaryGenerator J*m^3*r) (H : Eis) :
    let A := primaryGenerator I*n^3
    let B := primaryGenerator J*m^3
    let hA := supportedElement_ne_zero A <| supported_completed _ _ hc hn
    let hB := supportedElement_ne_zero B <| supported_completed _ _ hd hm
    correctedFiniteCoefficient (I*J) hIJ.2 (A*B) (s*r) (mul_ne_zero hA hB) H =
      correctedFiniteCoefficient I hI.2 A s hA H * correctedFiniteCoefficient J hJ.2 B r hB H := by
  dsimp only
  let c := primaryGenerator I
  let d := primaryGenerator J
  let A := c*n^3
  let B := d*m^3
  have hAs := supported_completed c n hc hn
  have hBs := supported_completed d m hd hm
  have hAB := hcop.of_mul_left_left.of_mul_right_left
  have hnA : n∣A := by refine ⟨c*n^2,?_⟩; dsimp only [A]; ring
  have hmB : m∣B := by refine ⟨d*m^2,?_⟩; dsimp only [B]; ring
  have hcA := dvd_mul_right c <| n^3
  have hdB := dvd_mul_right d <| m^3
  have hcd := hAB.of_isCoprime_of_dvd_left hcA |>.of_isCoprime_of_dvd_right hdB
  have hcm := hAB.of_isCoprime_of_dvd_left hcA |>.of_isCoprime_of_dvd_right hmB
  have hnd := hAB.of_isCoprime_of_dvd_left hnA |>.of_isCoprime_of_dvd_right hdB
  have hphase := completed_cubic_cross_cancel c n d m hc hn hd hm hpc hpn hpd hpm hcd hcm hnd <| hAB.of_isCoprime_of_dvd_left hnA |>.of_isCoprime_of_dvd_right hmB
  change sexticPair A B * sexticPair c d^2 * star (reciprocitySign A B)=1 at hphase
  change gaussTwo (I*J) hIJ.2 * star (G <| A*B) *
      reciprocityCoefficient (A*B) (s*r) _ H =
    gaussTwo I hI.2 * star (G A) * reciprocityCoefficient A s _ H *
    (gaussTwo J hJ.2 * star (G B) * reciprocityCoefficient B r _ H)
  rw [gaussTwo_coprime_product_sextic I J hI hJ hIJ hIJcop,
    G_mul A B (supported_residue_odd A hAs) <| supported_residue_odd B hBs,
    reciprocityCoefficient_product A B s r hAs hBs hs hr
      (primary_completed c n hpc hpn) (primary_completed d m hpd hpm) hps hpr hcop H]
  simp only [star_mul]
  change sexticPair c d^2 * gaussTwo I hI.2 * gaussTwo J hJ.2 *
    (star (reciprocitySign A B)*(star (G B)*star (G A))) *
    (sexticPair A B * reciprocityCoefficient A s _ H * reciprocityCoefficient B r _ H) = _
  grind

open ProbeRow

section
variable (C : CalibrationData) (η : HeckeFamily.Character) (I : EisIdeal)
  (hI : primaryGenerator I≠0) (A s : Eis) (hA : A≠0)

def sourceHighCoefficient (u a : Eis) : ℂ :=
  actualCongruenceCoefficient C A s hA (u*a^6) * idealRowHom C.generator ⟮s⟯ /
    ((Real.sqrt <| elementNorm C.generator:ℂ)*C.tau*C.residueMonoid s*star (C.residueMonoid u)) *
    gaussTwo I hI * star (FiniteGaussPhase.angularFactor A * G A) *
    targetMonoid η A * (C.Xi A)⁻¹ * reciprocitySign A s

def bareSourceCoefficient (H : Eis) : ℂ :=
  targetMonoid η A * star (FiniteGaussPhase.angularFactor A) *
    correctedFiniteCoefficient I hI A s hA H

end

theorem sourceHighCoefficient_eq_bare (S : EisIdeals) (hS : ∀ P∈S,P.IsMaximal)
    (η : HeckeFamily.Character) (I : EisIdeal) (hI : primaryGenerator I≠0)
    (A s : Eis) (hA : Supported ⟮A⟯) (hs : Supported ⟮s⟯)
    (hcop : IsCoprime (calibrationForSet S hS).generator <| A*s) (u a : Eis)
    (hH : IsCoprime (calibrationForSet S hS).generator <| u*a^6) :
    sourceHighCoefficient (calibrationForSet S hS) η I hI A s (supportedElement_ne_zero A hA) u a =
      bareSourceCoefficient η I hI A s (supportedElement_ne_zero A hA) (u*a^6) := by
  let C := calibrationForSet S hS
  have hval : C.residueMonoid (u*a^6)=C.residueMonoid u := by
    rw [map_mul,map_pow,calibrationForSet_residue_sixth S hS a <| hH.of_isCoprime_of_dvd_right <| by refine ⟨u*a^5,?_⟩; ring,mul_one]
  have he := calibration_coefficient_cancel S hS A s hA hs hcop (u*a^6) hH
  dsimp only at he
  dsimp only [C] at hval
  rw [hval] at he
  unfold sourceHighCoefficient bareSourceCoefficient correctedFiniteCoefficient reciprocityCoefficient
  simp only [star_mul]
  grind

theorem bareSourceCoefficient_product (η : HeckeFamily.Character) (I J : EisIdeal)
    (hI : CubicSieve.Admissible I) (hJ : CubicSieve.Admissible J)
    (hIJ : CubicSieve.Admissible <| I*J) (hIJcop : IsCoprime I J)
    (n m s r : Eis)
    (hc : Supported ⟮primaryGenerator I⟯) (hd : Supported ⟮primaryGenerator J⟯)
    (hn : Supported ⟮n⟯) (hm : Supported ⟮m⟯)
    (hs : Supported ⟮s⟯) (hr : Supported ⟮r⟯)
    (hpc : goodLambda^2∣primaryGenerator I-1) (hpd : goodLambda^2∣primaryGenerator J-1)
    (hpn : goodLambda^2∣n-1) (hpm : goodLambda^2∣m-1)
    (hps : goodLambda^2∣s-1) (hpr : goodLambda^2∣r-1)
    (hcop : IsCoprime (primaryGenerator I*n^3*s) <| primaryGenerator J*m^3*r) (H : Eis) :
    let A := primaryGenerator I*n^3
    let B := primaryGenerator J*m^3
    let hA := supportedElement_ne_zero A <| supported_completed _ _ hc hn
    let hB := supportedElement_ne_zero B <| supported_completed _ _ hd hm
    bareSourceCoefficient η (I*J) hIJ.2 (A*B) (s*r) (mul_ne_zero hA hB) H =
      bareSourceCoefficient η I hI.2 A s hA H * bareSourceCoefficient η J hJ.2 B r hB H := by
  have he := correctedFiniteCoefficient_product I J hI hJ hIJ hIJcop n m s r
    hc hd hn hm hs hr hpc hpd hpn hpm hps hpr hcop H
  dsimp only at he ⊢
  unfold bareSourceCoefficient
  rw [he,map_mul,angularFactor_mul,star_mul]
  ring

end OAI.SevenEighths.ProbePhysical
