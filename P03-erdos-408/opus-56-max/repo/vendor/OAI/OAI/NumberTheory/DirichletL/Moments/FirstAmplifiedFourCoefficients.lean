module

public import OAI.NumberTheory.DirichletL.Moments.SecondChildPowerBudget
public import OAI.NumberTheory.DirichletL.Moments.FirstAmplifiedPowerBudget
public import OAI.NumberTheory.DirichletL.Moments.FirstCommonReferencePower
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedExceptionalDeclared
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedDiagonal
public import OAI.NumberTheory.DirichletL.Moments.SuccessorPaidParameters

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAmplifiedFourCoefficients

open CanonicalQuadraticSieve CenteredMomentPrimeElements CenteredMomentFirstAmplificationChoice CenteredMomentAmplificationErrorEnergy CenteredMomentFirstMixedAllowance CenteredMomentSectorLocalization CenteredMomentFirstMixedNormalization

local notation "O"=>HeckeFamily.O

local notation "Ray"=>RayFourExpansion.RayCharacter

section
variable (q V C Z allowance : ℝ)

def reference :=q*(V/C)^2*Z^allowance

def mainCores (Kmain ell deficit paid eps saving r : ℝ):Fin 4→ℝ:=
  ![V/C *q*(V/C)*Z^(ell+deficit/6+paid)/reference q V C Z allowance,
    V/C *(V/C)^((1:ℝ)/3)*Kmain^((5:ℝ)/6)*Z^(-2*max r 0/3)/reference q V C Z allowance,
    V/C *Kmain*(V/C)^eps/reference q V C Z allowance,
    V/C *Kmain*Z^(-saving)/reference q V C Z allowance]

end

def errorCores (p:O)(k:ℕ)(q V C Z allowance Kerror deficit paid eps saving r:ℝ):Fin 4→ℝ:=
  ![V/C *localErrorCost p (k-1)*q*Z^ errorMoving p Z k *
      (V/C/ normValue p ^k)*Z^(errorRemoval p Z k+deficit/6+paid)/reference q V C Z allowance,
    V/C *localErrorCost p (k-1)*(V/C/ normValue p ^k)^((1:ℝ)/3)*
      Kerror^((5:ℝ)/6)*Z^(-2*max r 0/3)/reference q V C Z allowance,
    V/C *localErrorCost p (k-1)*Kerror*(V/C/ normValue p ^k)^eps/reference q V C Z allowance,
    V/C *localErrorCost p (k-1)*Kerror*Z^(-saving)/reference q V C Z allowance]

def lossVector (sigma delta reserve paid eps Mcap saving:ℝ):Fin 4→ℝ:=
  ![paid,3*sigma/2+5*(delta+reserve)/6,
    2*sigma+delta+reserve+eps*Mcap,2*sigma+delta+reserve-saving]

def averagedCoefficients (P:Finset (Ideal O))(mainFactor)(H main:Fin 4→ℝ)
    (error:elementPool P→Fin 3→Ray→Fin 4→ℝ) :=fun j=>
  56/ P.card *(mainFactor*H j*main j+
    ∑p:elementPool P,∑i:Fin 3,16*(errorIndex i+2)^2*∑χ:Ray,H j*error p i χ j)

lemma actual_valuation_mass : ∑i:Fin 3,16*(errorIndex i+2:ℝ)^2 =1872 := by
  norm_num [Fin.sum_univ_succ,errorIndex]

lemma main_paid_core (q V C Z allowance Kmain ell deficit paid eps saving r)
    (hq:0<q)(hV:0<V)(hC:0<C)(hZ:1<Z)(hB:0≤allowance)(hdef:0≤deficit):
    Z^(-ell)*mainCores q V C Z allowance Kmain ell deficit paid eps saving r 0≤
      Z^(deficit+paid) := by
  have hz := zero_lt_one.trans hZ
  rw [show mainCores q V C Z allowance Kmain ell deficit paid eps saving r 0= Z^(ell+deficit/6+paid-allowance) by
      dsimp [mainCores,reference]
      rw [Real.rpow_sub hz]
      field_simp,←Real.rpow_add hz]
  apply Real.rpow_le_rpow_of_exponent_le hZ.le
  linarith

lemma error_paid_core (p)(hp:p≠0)(k)(hk:k=1 ∨ k=6 ∨ k=7)
    (q V C Z allowance Kerror deficit paid eps saving r)
    (hq:0<q)(hV:0<V)(hC:0<C)(hZ:1<Z)(hB:0≤allowance)(hdef:0≤deficit):
    errorCores p k q V C Z allowance Kerror deficit paid eps saving r 0≤Z^(deficit+paid) := by
  have hz := zero_lt_one.trans hZ
  have hpv:=normValue_pos p hp
  rw [show errorCores p k q V C Z allowance Kerror deficit paid eps saving r 0= localErrorCost p (k-1)*Z^ errorMoving p Z k *Z^(deficit/6+paid-allowance) by
      dsimp [errorCores,reference]
      rw [Real.rpow_sub hz,show errorRemoval p Z k+deficit/6+paid=
        errorRemoval p Z k+(deficit/6+paid) by ring,Real.rpow_add hz,errorRemoval_power p hp Z hZ k]
      field_simp]
  calc
    _≤_:=mul_le_mul_of_nonneg_right (show localErrorCost p (k-1)*Z^ errorMoving p Z k ≤1 by
        have hh:=mul_le_mul_of_nonneg_right (actual_error_weight p hp Z hZ k hk) (Real.rpow_nonneg hz.le (errorMoving p Z k))
        rwa [←Real.rpow_add hz,neg_add_cancel,Real.rpow_zero] at hh) (Real.rpow_nonneg hz.le _)
    _≤Z^(deficit+paid):=by rw [one_mul];apply Real.rpow_le_rpow_of_exponent_le hZ.le;linarith

def sourceCoefficients (P:Finset (Ideal O))(mainFactor)(amain:Fin 4→ℝ)
    (aerror:elementPool P→Fin 3→Ray→Fin 4→ℝ)(alpha:Fin 4→ℝ) :=fun j=>
  56/ P.card *(mainFactor*amain j+
    ∑p:elementPool P,∑i:Fin 3,16*(errorIndex i+2)^2*localErrorCost p (errorIndex i)*
      ∑χ:Ray,aerror p i χ j*(normValue p ^(errorIndex i+1))^(-alpha j))

lemma shortened_power (V q:ℝ)(k)(alpha:ℝ)(hV:0≤V)(hq:0≤q):
    (V/q^k)^alpha=V^alpha*(q^k)^(-alpha) :=by
  rw [Real.div_rpow hV (pow_nonneg hq k),Real.rpow_neg (pow_nonneg hq k),div_eq_mul_inv]

section
variable (P : Finset (Ideal O))

theorem source_coefficients_identity(mainFactor V)(hV:0≤V)
    (amain)(aerror)(alpha):
    ∑j:Fin 4,sourceCoefficients P mainFactor amain aerror alpha j*V^ alpha j =
    56/ P.card *(mainFactor* ∑j:Fin 4,amain j*V^ alpha j +
      ∑p:elementPool P,∑i:Fin 3, 16*(errorIndex i+2)*localErrorCost p (errorIndex i) *
        (errorIndex i+2)*∑χ:Ray,∑j:Fin 4,aerror p i χ j*
          (V/ normValue p ^(errorIndex i+1))^ alpha j) := by
  have hnorm:∀p:O,0≤normValue p:=by intro p;unfold normValue;positivity
  let f:=fun j (p:elementPool P) (i:Fin 3) (χ:Ray)=>
    16*(errorIndex i+2:ℝ)^2*localErrorCost p (errorIndex i)*
      (aerror p i χ j*(normValue p ^(errorIndex i+1))^(-alpha j))*V^ alpha j
  have hswap: ∑j:Fin 4,∑p:elementPool P,∑i:Fin 3,∑χ:Ray,f j p i χ =
      ∑p:elementPool P,∑i:Fin 3,∑χ:Ray,∑j:Fin 4,f j p i χ:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  calc
    _= 56/(P.card:ℝ) *∑j:Fin 4,
        (mainFactor*amain j*V^ alpha j +
          (∑p:elementPool P,∑i:Fin 3,16*(errorIndex i+2:ℝ)^2*localErrorCost p (errorIndex i)*
            ∑χ:Ray,aerror p i χ j*(normValue p ^(errorIndex i+1))^(-alpha j))*V^ alpha j):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold sourceCoefficients
      ring
    _= 56/(P.card:ℝ) *(mainFactor* ∑j:Fin 4,amain j*V^ alpha j +
        ∑j:Fin 4,∑p:elementPool P,∑i:Fin 3,∑χ:Ray,f j p i χ):=by
      congr 1
      rw [Finset.sum_add_distrib]
      congr 1
      · simp only [Finset.mul_sum,mul_assoc]
      · simp only [f,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    _= 56/P.card *(mainFactor* ∑j:Fin 4,amain j*V^ alpha j +
        ∑p:elementPool P,∑i:Fin 3,∑χ:Ray,∑j:Fin 4,f j p i χ):=by grind
    _=_:=by
      congr 2
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.mul_sum]
      grind [shortened_power]

theorem averaged_coefficients_bound(hne:P.Nonempty)
    (hp:∀Q∈P,Prime Q)(hbad:∀Q∈P,Q∉fixedBadPrimes)
    (Z ell primeLoss mainFactor:ℝ)(hZ:1<Z)(hloss:0≤primeLoss)
    (hfactor:0≤mainFactor)(hcard:Z^(ell-primeLoss)≤ P.card)
    (H main loss:Fin 4→ℝ)(error:elementPool P→Fin 3→Ray→Fin 4→ℝ)
    (hH:∀j,0≤H j)(hm:∀j,Z^(-ell)*main j≤Z^ loss j)
    (he:∀p i χ j,error p i χ j≤Z^ loss j):
    ∀j,averagedCoefficients P mainFactor H main error j≤
      56*(mainFactor+1872*(Fintype.card Ray:ℝ))*H j*Z^(loss j+primeLoss) := by
  have hz := zero_lt_one.trans hZ
  intro j
  have herr:=show 1/(P.card:ℝ) * ∑p:elementPool P,∑i:Fin 3, 16*(errorIndex i+2:ℝ)^2*∑χ:Ray,(fun p i χ=>H j*error p i χ j) p i χ ≤ 1872*(Fintype.card Ray:ℝ)*(H j*Z^ loss j) by
      apply (mul_le_mul_of_nonneg_left (by
          apply Finset.sum_le_sum
          intro p _
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _=>(fun p i χ=>mul_le_mul_of_nonneg_left (he p i χ j) (hH j)) p i χ)) (by positivity)) (by positivity)).trans_eq
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [←Finset.sum_mul,actual_valuation_mass,show Fintype.card (elementPool P)=P.card by rw [Fintype.card_coe,elementPool_card P hp hbad]]
      field_simp
  calc
    _=56*(mainFactor*H j*(1/P.card *main j)+
      1/P.card * ∑p:elementPool P,∑i:Fin 3,
        16*(errorIndex i+2)^2*∑χ:Ray,H j*error p i χ j):=by
      unfold averagedCoefficients;ring
    _≤56*(mainFactor*H j*Z^(loss j+primeLoss)+
      1872* Fintype.card Ray *(H j*Z^(loss j+primeLoss))):=by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (by
            calc
              _≤_:=mul_le_mul_of_nonneg_left (show main j≤Z^(ell+loss j) by
                  have hh:=mul_le_mul_of_nonneg_left (hm j) (Real.rpow_nonneg hz.le ell)
                  rwa [←mul_assoc,←Real.rpow_add hz,add_neg_cancel,Real.rpow_zero,one_mul,
                    ←Real.rpow_add hz] at hh) (by positivity)
              _≤_:=mul_le_mul_of_nonneg_right (by simpa [one_div,←Real.rpow_neg hz.le,neg_sub,sub_eq_add_neg,add_comm] using one_div_le_one_div_of_le (Real.rpow_pos_of_pos hz _) hcard) (by positivity)
              _=_:=by rw [←Real.rpow_add hz];ring) (mul_nonneg hfactor (hH j))) (herr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show Z^ loss j ≤Z^(loss j+primeLoss) from Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith)) (hH j)) (by positivity)))) (by norm_num)
    _=_:=by ring

theorem source_normalized_identity(mainFactor b V C q Z allowance eps)
    (N)(alpha amain)
    (aerror)
    (hV:0<V)(hC:0<C)(hq:0<q)(hZ:0<Z):
    ∀j,CenteredMomentFirstCommonReferencePower.normalizedPower b V C q Z allowance eps
        (sourceCoefficients P mainFactor amain aerror alpha j) N (alpha j)=
      C^eps*(b^N)^ alpha j *averagedCoefficients P mainFactor (fun _=>1)
        (fun j=> V/C *amain j*(V/C)^ alpha j /reference q V C Z allowance)
        (fun p i χ j=> V/C *localErrorCost p (errorIndex i)*aerror p i χ j*
          (V/C/ normValue p ^(errorIndex i+1))^ alpha j /reference q V C Z allowance) j := by
  have hx := div_pos hV hC
  intro j
  have he:CenteredMomentFirstCommonReferencePower.normalizedPower b V C q Z allowance eps
      (sourceCoefficients P mainFactor amain aerror alpha j) N (alpha j)=
      C^eps*(b^N)^ alpha j *(V/C *sourceCoefficients P mainFactor amain aerror alpha j*
        (V/C)^ alpha j /reference q V C Z allowance):=by
    unfold CenteredMomentFirstCommonReferencePower.normalizedPower reference
    rw [Real.rpow_sub hx,Real.rpow_one,Real.rpow_neg hZ.le]
    field_simp
  rw [he]
  congr 1
  unfold sourceCoefficients averagedCoefficients
  simp only [one_mul]
  simp only [shortened_power _ _ _ _ hx.le ((show ∀p:O,0≤normValue p by
      intro p
      unfold normValue
      positivity) _)]
  simp only [div_eq_mul_inv,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  ring_nf

lemma source_coefficients_nonneg(mainFactor)(hmain:0≤mainFactor)
    (amain)(aerror)(alpha)
    (ha:∀j,0≤amain j)(he:∀p i χ j,0≤aerror p i χ j):
    ∀j,0≤sourceCoefficients P mainFactor amain aerror alpha j := by
  intro j
  unfold sourceCoefficients
  apply mul_nonneg (by positivity)
  apply add_nonneg (mul_nonneg hmain (ha j))
  apply Finset.sum_nonneg
  intro p _
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (mul_nonneg (by positivity) ((show ∀p:O,∀n:ℕ,0≤localErrorCost p n by
      intro p n
      have hn:0≤normValue p:=by unfold normValue;positivity
      unfold localErrorCost
      positivity) p _))
  apply Finset.sum_nonneg
  intro χ _
  exact mul_nonneg (he p i χ j) (Real.rpow_nonneg (by unfold normValue;positivity) _)

end

def mainPowers (q Z Kmain ell deficit paid saving r:ℝ):Fin 4→ℝ:=
  ![q*Z^(ell+deficit/6+paid),Kmain^((5:ℝ)/6)*Z^(-2*max r 0/3),Kmain,Kmain*Z^(-saving)]

def errorPowers (p:O)(k:ℕ)(q Z Kerror deficit paid saving r:ℝ):Fin 4→ℝ:=
  ![q*Z^ errorMoving p Z k *Z^(errorRemoval p Z k+deficit/6+paid),
    Kerror^((5:ℝ)/6)*Z^(-2*max r 0/3),Kerror,Kerror*Z^(-saving)]

lemma main_core_power (q V C Z allowance Kmain ell deficit paid eps saving r):
    ∀j,mainCores q V C Z allowance Kmain ell deficit paid eps saving r j=
      V/C *mainPowers q Z Kmain ell deficit paid saving r j*
        (V/C)^ CenteredMomentSecondChildPowerBudget.powers eps j /reference q V C Z allowance := by
  intro j
  fin_cases j <;> simp [mainCores,mainPowers,CenteredMomentSecondChildPowerBudget.powers] <;> ring

lemma error_core_power (p)(k)(q V C Z allowance Kerror deficit paid eps saving r):
    ∀j,errorCores p k q V C Z allowance Kerror deficit paid eps saving r j=
      V/C *localErrorCost p (k-1)*errorPowers p k q Z Kerror deficit paid saving r j*
        (V/C/ normValue p ^k)^ CenteredMomentSecondChildPowerBudget.powers eps j /reference q V C Z allowance := by
  intro j
  fin_cases j <;> simp [errorCores,errorPowers,CenteredMomentSecondChildPowerBudget.powers] <;> ring

theorem actual_power_reference_identity (P:Finset (Ideal O))(mainFactor b V C q Z allowance eps)
    (N)(H)(Kmain ell deficit paid saving rmain)
    (Kerror rerror:elementPool P→Fin 3→Ray→ℝ)
    (hV:0<V)(hC:0<C)(hq:0<q)(hZ:0<Z):
    let alpha:=CenteredMomentSecondChildPowerBudget.powers eps;
    let amain:=fun j=>H j*mainPowers q Z Kmain ell deficit paid saving rmain j;
    let aerror:=fun (p:elementPool P) (i:Fin 3) (χ:Ray) (j:Fin 4)=>
      H j*errorPowers p (errorIndex i+1) q Z (Kerror p i χ) deficit paid saving (rerror p i χ) j;
    ∀j,CenteredMomentFirstCommonReferencePower.normalizedPower b V C q Z allowance eps
      (sourceCoefficients P mainFactor amain aerror alpha j) N (alpha j)=
      C^eps*(b^N)^ alpha j *averagedCoefficients P mainFactor H
        (mainCores q V C Z allowance Kmain ell deficit paid eps saving rmain)
        (fun p i χ=>errorCores p (errorIndex i+1) q V C Z allowance (Kerror p i χ)
          deficit paid eps saving (rerror p i χ)) j := by
  dsimp only
  intro j
  rw [source_normalized_identity P mainFactor b V C q Z allowance eps N _ _ _ hV hC hq hZ j]
  congr 1
  unfold averagedCoefficients
  grind [main_core_power, error_core_power]
