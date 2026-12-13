module

public import OAI.NumberTheory.DirichletL.Inversion.InitialRayAttachment
public import OAI.NumberTheory.DirichletL.Descent.SecondGenerator
public import OAI.NumberTheory.DirichletL.Descent.CommonMeasure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialOverlapInputFourier
open scoped Classical ContDiff
open MeasureTheory ActualEisensteinCubic FirstCauchyArithmetic SecondPassArithmetic
open InverseInitialArithmetic
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι→Eis) [MaximalSpans p]
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem input_integral (F : Finset ι) (Ψ : Eis→*ℂ) (j u : Eis)
    (H : Finset ι→ℝ→ℂ) (hH : ∀A∈F.powerset,Integrable (H A)) :
    inputConjugateRow p hg F Ψ j 1 1 (∫t:ℝ,H · t) u =
      ∫t:ℝ,inputConjugateRow p hg F Ψ j 1 1 (H · t) u := by
  rw [initial_input_row p hg]
  simp_rw [initial_input_row p hg]
  unfold supportConjugateSum
  have he (A:Finset ι) (t:ℝ) :
      supportMobius (spans p) A*
        (Ψ (∏i∈A,p i)*rowCoprimeMask (spans p) A j*H A t)*
        star (finiteSquarefreeRow (spans p) hg A u)=
      supportMobius (spans p) A*Ψ (∏i∈A,p i)*
        rowCoprimeMask (spans p) A j*
        star (finiteSquarefreeRow (spans p) hg A u)*H A t := by ring
  simp_rw [he]
  rw [integral_finsetSum _ fun A hA=>hH A hA |>.const_mul _]
  simp only [integral_const_mul]
  apply Finset.sum_congr rfl
  intro A hA
  ring

end OAI.SevenEighths.InverseInitialOverlapInputFourier

namespace OAI.SevenEighths.InverseInitialMarkedInputEnergy
open scoped Classical SchwartzMap
open MeasureTheory FourierBridge ActualEisensteinCubic FirstCauchyArithmetic SecondPassArithmetic
open FirstPassCubeLabels InverseMoment InverseInitialOverlapFourier InverseInitialRayAttachment
open InverseInitialArithmetic
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
  (p:ι→Eis) [MaximalSpans p]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem marked_input_integrable (g:𝒮ℂ)(F:Finset ι)(Ψ:Eis→*ℂ)(j u:Eis)
    (I:Finset σ)(L:σ→Finset ι)(a:σ→ι→ℂ)(y:σ→ι→ℝ)
    (wFresh:ℝ→ℂ)(Z D xj:ℝ) :
    Integrable fun t:ℝ=>density g xj t*
      (((Z^(-D/2):ℝ):ℂ)*inputConjugateRow p hg F Ψ j 1 1
        (initialTest p (primeMark I L fun i q=>a i q*logPhase (-t) (y i q))
          (childLogTest wFresh t) Z D) u) := by
  simp_rw [initial_input_row p hg]
  unfold supportConjugateSum
  simp only [Finset.mul_sum]
  apply integrable_finsetSum
  intro A hA
  have hh := overlap_mode_integrable g I L a y A xj
    (Real.log <| primeProductNorm p A/Z^D) |>.const_mul
    <| ((Z^(-D/2):ℝ):ℂ)*supportMobius (spans p) A*
      Ψ (∏i∈A,p i)*rowCoprimeMask (spans p) A j*
      star (finiteSquarefreeRow (spans p) hg A u)*
      wFresh (primeProductNorm p A/Z^D)
  convert hh using 1
  funext t
  unfold initialTest childLogTest
  ring

end OAI.SevenEighths.InverseInitialMarkedInputEnergy

namespace OAI.SevenEighths.InverseInitialOverlapHeight
open scoped Classical SchwartzMap FourierTransform
open MeasureTheory InverseInitialOverlapFourier InverseMoment JointLogSeparation

theorem twisted_polynomial_measure_energy (g:𝒮ℂ)(J:ℕ) :
    ∃C:ℝ,0≤C ∧ ∀(θ:ℝ),∀{κ:Type*}[Fintype κ](xj:ℝ)(φ:κ→ℝ→ℂ)(E:ℝ),
      0≤E→(∀k,Integrable fun t=>density (frequencyTwist g θ) xj t*φ k t)→
      (∀t,(∑k,‖φ k t‖^2)≤E*((1+‖t‖)^J)^2)→
      (∑k,‖∫t:ℝ,density (frequencyTwist g θ) xj t*φ k t‖^2)≤C*E*(1+‖θ‖)^(2*(J+(volume:Measure ℝ).integrablePower)) := by
  obtain ⟨C,hC,hboundMoment⟩ := frequencyTwist_fourier_moment J g
  refine ⟨C^2,sq_nonneg _,?_⟩
  intro θ κ inst xj φ E hE hφ hbound
  have hint:=AnalyticBridge.schwartz_fourier_one_plus_integrable (frequencyTwist g θ) J
  let h : ℝ→ℝ := fun t=>(1+‖t‖)^J
  have hp (t:ℝ) : 0<h t := by dsimp [h];positivity
  let b := fun t=>density (frequencyTwist g θ) xj t*(h t:ℂ)
  let f := fun k t=>φ k t/(h t:ℂ)
  have he (k:κ)(t:ℝ) : b t*f k t=density (frequencyTwist g θ) xj t*φ k t := by
    dsimp [b,f]
    have hn : (h t:ℂ)≠0 := by exact_mod_cast hp t |>.ne'
    field_simp
  have hbnorm (t:ℝ) : ‖b t‖=h t*‖density (frequencyTwist g θ) xj t‖ := by
    rw [show b t=density (frequencyTwist g θ) xj t*(h t:ℂ) from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| hp t,mul_comm]
  have hb : Integrable (‖b ·‖) := by
    simpa only [hbnorm,h,density_norm]
      using hint
  have hf : ∀k,Integrable fun t=>b t*f k t := by
    intro k
    simpa only [he] using hφ k
  have henergy (t:ℝ) : (∑k,‖f k t‖^2)≤E := by
    simp only [f,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| hp t,div_pow,←Finset.sum_div]
    apply div_le_iff₀ (sq_pos_of_pos <| hp t) |>.mpr
    exact hbound t
  have hbint : (∫t:ℝ,‖b t‖)≤C*(1+‖θ‖)^(J+(volume:Measure ℝ).integrablePower) := by
    simpa only [hbnorm,h,density_norm]
      using hboundMoment θ
  have hh := common_measure_energy volume b f E hE hb hf henergy
  simp only [he] at hh
  exact hh.trans <| by
    simpa only [mul_pow,←pow_mul,Nat.mul_comm,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _=>norm_nonneg _) hbint 2) hE

end OAI.SevenEighths.InverseInitialOverlapHeight
