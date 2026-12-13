module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongIntegral
public import OAI.NumberTheory.DirichletL.Descent.CanonicalReopeningHeight
public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateSupport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical
open ActualEisensteinCubic CanonicalRowCompletion ConcretePrimeRowBridge CanonicalQuadraticSieve
open FirstPassCubeLabels SecondPassArithmetic

def actualCubeLength (Z:ℝ)(j:ℕ):ℝ:=Real.logb Z <| normLogScale j

theorem actualCubeLength_power (Z:ℝ)(hZ:1<Z)(j:ℕ) :
    Z^actualCubeLength Z j=normLogScale j :=
  Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) <| normLogScale_pos j

theorem actual_long_bin_geometry
    (S:EisIdeals)(D:ℕ)(hbad:fixedBadPrimes⊆S)
    (b Z N V cutoff eta L:ℝ)(j:ℕ)(hZ:1<Z)(hL:1≤L)(heta:eta≤1)
    (hV:0≤V)(hparent:N+V≤L)(hb:b≤Z^eta)(hlog:1≤eta*Real.log Z)
    (hne:progressingCubes S D (Z^(cutoff-V)) (activeCubeLogBin S D b (Z^N) j) |>.Nonempty) :
    let ell:=actualCubeLength Z j;
    let r:=N-3*ell;
    let F:=InitialMeanSquare.outsideSquarefreeIdeals S D;
    let Q:=progressingCubes S D (Z^(cutoff-V)) <| activeCubeLogBin S D b (Z^N) j;
    0≤ell ∧ -eta≤r ∧ r≤L ∧ ell≤L ∧ r+3*ell+V≤L ∧ cutoff-eta≤ell+V ∧
      ∀v∈Q,Z^ell≤‖ConcreteTraceCRT.eisEmbedding <| primeProduct (poolPrimary F) v.support v‖^2 ∧
        ‖ConcreteTraceCRT.eisEmbedding <| primeProduct (poolPrimary F) v.support v‖^2≤Real.exp 1*Z^ell := by
  dsimp only
  have hz:0<Z:=zero_lt_one.trans hZ
  have hp:Z^actualCubeLength Z j=normLogScale j:=actualCubeLength_power Z hZ j
  have hel:0≤actualCubeLength Z j:=Real.logb_nonneg hZ <| normLogScale_ge_one j
  have hnorm (v:primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→₀ℕ)
      (hv:v∈activeCubeLogBin S D b (Z^N) j) :
      Z^actualCubeLength Z j≤𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ∧
      𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)≤Real.exp 1*Z^actualCubeLength Z j := by
    rw [hp]
    exact activeCubeLogBin_norms S D b (Z^N) j v hv
  obtain ⟨v,hv⟩:=hne
  have hvbin: v∈activeCubeLogBin S D b (Z^N) j := Finset.mem_filter.mp hv |>.1
  have hactive:= Finset.mem_filter.mp hvbin |>.1
  have hcube:𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)^3≤b*Z^N :=
    Finset.mem_filter.mp hactive |>.2
  have hsc:(Z^actualCubeLength Z j)^3≤Z^(N+eta) := by
    calc
      _≤𝒩 (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v)^3 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hz.le _) (hnorm v hvbin).1 3
      _≤b*Z^N:=hcube
      _≤Z^eta*Z^N:=mul_le_mul_of_nonneg_right hb <| Real.rpow_nonneg hz.le _
      _=Z^(N+eta):=by rw [Real.rpow_add hz];ring
  rw [←Real.rpow_mul_natCast hz.le] at hsc
  have hscale:actualCubeLength Z j*3≤N+eta := Real.rpow_le_rpow_left_iff hZ |>.mp hsc
  have hprogress:=long_cube_progress_with_slack S D (activeCubeLogBin S D b (Z^N) j)
    Z cutoff V (actualCubeLength Z j) eta hZ hlog ⟨v,hv⟩ fun v hv=>hnorm v hv |>.2
  refine ⟨hel,by linarith,by linarith,by linarith,by linarith,hprogress,?_⟩
  intro u hu
  rw [cubeIdeal_primeProduct_norm _ <| InitialMeanSquare.outsideSquarefree_admissible S D hbad]
  exact hnorm u (Finset.mem_filter.mp hu).1

open CompletedGauss InverseInitialClippedColumns

theorem normalizedColumnEnergy_eq_generator_sum {ι σ:Type*}[DecidableEq ι][DecidableEq σ]
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hcop:CoprimeSpans p)
    (hg:∀i,goodLambda∉⟮p i⟯)
    (pool:Finset ι)(Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (labels:EisIdeals)(hlabels:∀I∈labels,primaryGenerator I≠0)
    (weight:EisIdeal→ℝ)(W:ℝ→ℂ)(X Z F R:ℝ)(hZ:0<Z) :
    normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels
      (nonzeroChildFrequencyBall 1 R) weight W X Z F=
    Z^(-F)*(∑I∈labels,weight I*∑k∈nonzeroChildFrequencyBall 1 R,
      ‖finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (idealGenerator I) k slots lists a W X‖^2) := by
  have hn:‖((Z^(-F/2):ℝ):ℂ)‖^2=Z^(-F) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.rpow_pos_of_pos hZ _,
      ←Real.rpow_mul_natCast hZ.le]
    congr 1
    ring
  unfold normalizedColumnEnergy
  simp only [norm_mul,mul_pow,hn,←Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [canonical_ball_generator_energy p hp hcop hg pool Ψ m I <| hlabels I hI]
  ring

theorem outside_complete_normalized_energy {σ:Type*}[DecidableEq σ]
    (S:EisIdeals)(D:ℕ)(hbad:fixedBadPrimes⊆S)
    (Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)
    (lists:σ→Finset (primePool <| InitialMeanSquare.outsideSquarefreeIdeals S D))
    (a:σ→primePool (InitialMeanSquare.outsideSquarefreeIdeals S D)→ℂ)
    (labels:EisIdeals)(hlabels:∀I∈labels,Supported I)
    (weight:EisIdeal→ℝ)(W:ℝ→ℂ)(X Z Fexp R:ℝ)(hZ:0<Z) :
    let F:=InitialMeanSquare.outsideSquarefreeIdeals S D
    let hF:=InitialMeanSquare.outsideSquarefree_admissible S D hbad
    letI : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=
      fun i=>by rw [poolPrimary_span F hF i];infer_instance
    Z^(-Fexp)*(∑I∈labels,weight I*∑k∈nonzeroChildFrequencyBall 1 R,
      ‖outsideCanonicalMarkedRow S D hbad Ψ m (idealGenerator I) k slots lists a W X‖^2)=
    normalizedColumnEnergy (poolPrimary F) (poolPrimary_ne_zero F hF)
      (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Ψ m slots lists a labels
      (nonzeroChildFrequencyBall 1 R) weight W X Z Fexp := by
  let F:=InitialMeanSquare.outsideSquarefreeIdeals S D
  have hF:=InitialMeanSquare.outsideSquarefree_admissible S D hbad
  let : ∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=
    fun i=>by rw [poolPrimary_span F hF i];infer_instance
  dsimp only
  exact normalizedColumnEnergy_eq_generator_sum (poolPrimary F) (poolPrimary_ne_zero F hF)
    (poolPrimary_coprime F hF) (poolPrimary_good F hF) Finset.univ Ψ m slots lists a labels
    (fun I hI=>supported_primaryGenerator_ne_zero I <| hlabels I hI) weight W X Z Fexp R hZ |>.symm

end OAI.SevenEighths.InverseMoment
