module

public import OAI.NumberTheory.DirichletL.Moments.FirstAmplificationChoice
public import OAI.NumberTheory.DirichletL.Moments.SmoothedWindowEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplifiedRetainedRadius

open HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstAmplificationChoice CenteredMomentGaussEnergy CenteredMomentSmoothedWindowEnergy CenteredMomentAmplificationErrorEnergy

local notation "O" => ActualEisensteinCubic.O

theorem ballProfile_support_upper (x) (hx : 0≤x) (h : ballProfile x≠0) : x<2 := by
  have hb : x∈Function.support QuadraticInitialBound.sieveBump := by
    intro hz
    exact h (by simp only [ballProfile,QuadraticInitialBound.sieveCutoff_apply,hz,Complex.ofReal_zero])
  rw [QuadraticInitialBound.sieveBump.support_eq] at hb
  simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx,
    QuadraticInitialBound.sieveBump] using hb

theorem ballProfile_radius_le (x Y V) (hx : 0≤x) (hY : 0<Y) (hV : 0<V)
    (hscale : 2*Y≤V) : (ballProfile (x/Y)).re≤(ballProfile (x/V)).re := by
  by_cases hz : ballProfile (x/Y)=0
  · simpa only [hz,Complex.zero_re] using ballProfile_nonneg (x/V)
  rw [ballProfile_one (x/V) (div_nonneg hx hV.le) ((div_le_one hV).mpr (((div_lt_iff₀ hY).mp (ballProfile_support_upper _ (div_nonneg hx hY.le) hz)).le.trans hscale))]
  simpa 
    using QuadraticInitialBound.sieveBump.le_one (x:=(x / Y))

theorem gaussEnergy_radius_le {α } (S) (a : α→O)
    (ha : ∀i,Supported (Ideal.span {a i})) (c : α→ℂ)
    (Y V) (hY : 0<Y) (hV : 0<V) (hscale : 2*Y≤V) :
    (gaussEnergy S a ha c ballProfile Y).re≤(gaussEnergy S a ha c ballProfile V).re := by
  have h1 := gaussEnergy_hasSum_re S a ha c ballProfile Y hY
  have h2 := gaussEnergy_hasSum_re S a ha c ballProfile V hV
  rw [←h1.tsum_eq,←h2.tsum_eq]
  apply Summable.tsum_le_tsum _ h1.summable h2.summable
  intro z
  exact mul_le_mul_of_nonneg_left
    (ballProfile_radius_le _ Y V (sq_nonneg _) hY hV hscale) (sq_nonneg _)

theorem childEnergy_radius_le {ι } [Fintype ι]
    (D : OriginalData ι) (τ) (p) (n)
    (t T Y V) (hT : 0≤T) (hY : 0<Y) (hV : 0<V) (hscale : 2*Y≤V) :
    D.childEnergy τ p n t T Y≤D.childEnergy τ p n t T V := by
  unfold OriginalData.childEnergy
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (by positivity) (localErrorCost_nonneg p n))
  apply div_le_div_of_nonneg_right _ (div_nonneg hT (by positivity))
  apply Finset.sum_le_sum
  intro χ _
  apply Finset.sum_le_sum
  intro B _
  exact gaussEnergy_radius_le _ _ _ _ Y V hY hV hscale

lemma envelope_exponent (d K0 j c g δ : ℝ) (hδ : 0≤δ) (hj : j≤K0+δ) :
    j+(max (d+K0-j-c) 0+g)≤K0+max (d-c) 0+g+δ := by
  grind

section
variable (d K0 j c sigma δ : ℝ)

theorem main_exponent_envelope (hδ : 0≤δ) (hj : j≤K0+δ) :
    j+mainGain (d+K0-j) c sigma≤K0+max (d-c) 0+2*sigma+δ :=
  envelope_exponent d K0 j c _ δ hδ hj

theorem error_exponent_envelope (Z) (p) (k)
    (hδ : 0≤δ) (hj : j≤K0+δ) :
    j+errorGain (d+K0-j) c sigma Z p k≤
      K0+max (d-c-2*errorRemoval p Z k+errorMoving p Z k) 0+sigma+δ := by
  have he := envelope_exponent d K0 j (c+2*errorRemoval p Z k-errorMoving p Z k) sigma δ hδ hj
  unfold errorGain
  grind

end

lemma doubled_radius_le (Z a b reserve : ℝ) (hZ : 1<Z) (hab : a≤b)
    (hreserve : 2≤Z^reserve) : 2*Z^a≤Z^(b+reserve) := by
  rw [Real.rpow_add (zero_lt_one.trans hZ)]
  calc
    _≤_ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ.le hab) (by norm_num)
    _≤_ := by
      rw [mul_comm (Z^b)]
      gcongr

variable (Z d K0 c sigma δ reserve : ℝ)

def mainCommonRadius  :=
  Z^(K0+max (d-c) 0+2*sigma+δ+reserve)

def errorCommonRadius (p) (k)  :=
  Z^(K0+max (d-c-2*errorRemoval p Z k+errorMoving p Z k) 0+sigma+δ+reserve)
