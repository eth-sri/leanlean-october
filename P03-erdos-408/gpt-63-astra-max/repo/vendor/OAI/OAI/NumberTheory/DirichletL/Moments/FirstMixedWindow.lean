module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalAnnularCommonBound
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalizationActual

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstWindowBudgets
open scoped Classical
open CenteredMomentSecondWindowBudget

section
variable {α:Type*} (s:Finset α) (E:α→ℝ) (hE:∀i∈s,0≤E i)
include hE

lemma sqrt_sum_le :
    Real.sqrt (∑i∈s,E i)≤∑i∈s,Real.sqrt (E i):=by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    have hadd:Real.sqrt (E a+∑i∈s,E i)≤Real.sqrt (E a)+Real.sqrt (∑i∈s,E i):=by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [Real.sq_sqrt (hE a <| Finset.mem_insert_self _ _),Real.sq_sqrt (Finset.sum_nonneg fun i hi=>hE i <| Finset.mem_insert_of_mem hi),
          mul_nonneg (Real.sqrt_nonneg <| E a) (Real.sqrt_nonneg <| ∑i∈s,E i)]
    grind

lemma windowBudget_sum (J:ℕ)(t:ℝ):
    windowBudget J t (∑i∈s,E i)≤∑i∈s,windowBudget J t (E i):=by
  unfold windowBudget
  rw [←Finset.sum_mul,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sqrt_sum_le s E hE) <| pow_nonneg (heightEnvelope_pos t).le _)
    <| profileMoment_nonneg J

end

theorem windowBudget_pair_sum {α β:Type*}(s:Finset α)(u:Finset β)
    (E:α→ℝ)(F:β→ℝ)(hE:∀i∈s,0≤E i)(hF:∀j∈u,0≤F j)
    (J₁ J₂:ℕ)(t:ℝ):
    windowBudget J₁ t (∑i∈s,E i)*windowBudget J₂ t (∑j∈u,F j)≤
      ∑i∈s,∑j∈u,windowBudget J₁ t (E i)*windowBudget J₂ t (F j):=by
  apply mul_le_mul (windowBudget_sum s E hE J₁ t) (windowBudget_sum u F hF J₂ t)
    (windowBudget_nonneg J₂ t _) (Finset.sum_nonneg fun i _=>windowBudget_nonneg J₁ t <| E i) |>.trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]

end OAI.SevenEighths.CenteredMomentFirstWindowBudgets

namespace OAI.SevenEighths.CenteredMomentFirstMixedWindow
open scoped Classical SchwartzMap
open CenteredMomentFirstMixedRoot CenteredMomentFirstMixedAllowance
open CenteredMomentSecondWindowBudget CenteredMomentFirstPhysicalSource
open CenteredMomentCommonRadialData CenteredMomentExceptionalAmplitudePair
open CenteredMomentCanonicalFirst CenteredMomentRankinRadical HeckeFamily CanonicalQuadraticSieve
open CenteredMomentFirstScale

theorem original_four_budget_reference {ι:Type*}[Fintype ι][DecidableEq ι]
    (s:Input ι)(R seed:HeckeIdeal)(a₁ a₂:ℝ)(ha₁:0<a₁)(ha₂:0<a₂)
    (hs₁:∀x,s.W₁ x≠0→a₁≤x)(hs₂:∀x,s.W₂ x≠0→a₂≤x)
    (m A:HeckeO)(t:ℝ)(S:HeckeIdeals)(C D:HeckeIdeal)(hC:Supported C)(hD:Supported D)
    (hCD:CompletedGauss.primeSupport C=CompletedGauss.primeSupport D)
    (E:Finset <| CommonIndex C D)(ξ₁ ξ₂:RayFourExpansion.RayCharacter)
    (F:FixedPair s.η C D hC E ξ₁ ξ₂)
    (rows:Finset HeckeO)(W:𝒮ℂ)(U:Fin 4→ℝ→ℂ)
    (K K₀ H₀ A₀ B₀ M Z:ℝ)(EL ER:Fin 4→ℝ)(JL JR:ℕ)(height:ℝ)(hK:0<K)(hA:0<A₀)(hB:0<B₀)(hZ:1<Z)
    (hEL:∀i,0≤EL i)(hER:∀i,0≤ER i)(hwin:∀i y,U i y≠0→|y|≤M)
    (hn:block s.η m A t S (CenteredMomentOriginalCommonHarmonic.coefficient s R seed)
      C D hC hD E rows W U K K₀ H₀ A₀ B₀≠0):
    let V:=volume s.toData;
    ‖scalar C D hC E K A₀ B₀‖/V*
      (∑i:Fin 4,∑j:Fin 4,
        windowBudget JL height ((F.left.modulus.absNorm:ℝ)*(V/𝒩 C)^2*Z^allowance C D Z*EL i)*
        windowBudget JR height ((F.right.modulus.absNorm:ℝ)*(V/𝒩 D)^2*Z^allowance D C Z*ER j))≤
      ‖inactiveWeight C D E‖*(Real.exp M/((∏i,s.lo i)*a₁*a₂))*fixedPresentationCost*K*
        (s.η.modulus.absNorm:ℝ)/(commonRadical C D).absNorm*
        (∑i:Fin 4,∑j:Fin 4,windowBudget JL height (EL i)*windowBudget JR height (ER j)) :=by
  dsimp only
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hh:=original_fixed_reference_pair s R seed a₁ a₂ ha₁ ha₂ hs₁ hs₂
    m A t S C D hC hD hCD E ξ₁ ξ₂ F rows W U K K₀ H₀ A₀ B₀ M Z
    (EL i) (ER j) hK hA hB hZ (hEL i) (hER j) hwin hn
  have hqL :=norm_pos _ F.left.modulus_ne_bot
  have hCpos:=norm_pos C hC.1
  have hV:=volume_pos s.toData
  have hei:=hEL i
  have hh':=mul_le_mul_of_nonneg_right hh
    <| mul_nonneg (mul_nonneg (pow_nonneg (heightEnvelope_pos height).le JL)
      <| profileMoment_nonneg JL) <| mul_nonneg (pow_nonneg (heightEnvelope_pos height).le JR)
      <| profileMoment_nonneg JR
  simp only [Real.sqrt_mul (by positivity : 0≤
    (F.left.modulus.absNorm:ℝ)*(volume s.toData/𝒩 C)^2*Z^allowance C D Z*EL i),
    Real.sqrt_mul <| hEL i] at hh'
  unfold windowBudget
  nlinarith only [hh']

end OAI.SevenEighths.CenteredMomentFirstMixedWindow
