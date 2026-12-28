module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseUniformSource
public import OAI.NumberTheory.DirichletL.Descent.ClippedEnergy
public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerClipping
public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerUniform

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge

open scoped SchwartzMap FourierTransform

namespace SevenEighths.DetectorDictionaryInverseClippedUniform

open DetectorDictionaryInverseUniform HeckeInverseAmplification InverseInitialOverlapFourier ActualEisensteinCubic

theorem source_support (scaled reverse) (n) (U tstar r σ t) :
    Function.support (inverseSourceSchwartz scaled reverse n U tstar r σ t) ⊆
      Set.Icc (1/4) (9/4) := by
  let W := inverseDetectorSchwartz reverse n (U^r/U^tstar) σ t
  have hw : Function.support W ⊆ Set.Icc (1/4) (9/4) := by
    rw [show W = twistProfile (baseProfile reverse n HeckeDetectorProfiles.cutoff HeckeDetectorDyadicProfiles.positiveAnnular (U^r/U^tstar)) σ t by
        funext x
        exact inverseDetectorSchwartz_apply _ _ _ _ _ _]
    exact (twistProfile_support _ _ _).trans
      ((baseProfile_support _ _ _ _ _).trans HeckeDetectorDyadicProfiles.positiveAnnular_support)
  cases scaled
  · exact hw
  · intro x hx
    by_contra hn
    have hd : deriv W x = 0 := by
      by_contra h
      exact hn ((closure_minimal hw isClosed_Icc) (support_deriv_subset h))
    apply hx
    change scaleCLM W x = 0
    rw [scaleCLM_apply]
    simp [scaleProfile, show W x = 0 by
        by_contra h
        exact hn (hw h), hd]

theorem exists_reference_window :
    ∃w : 𝓢(ℝ,ℂ), HasCompactSupport w ∧
      tsupport w ⊆ Set.Icc (1/18) (13/4) ∧
      ∀x∈Set.Icc (1/9) (9/4), w x = 1 := by
  obtain ⟨w,hc,hone,hs⟩ := InverseSecondChildWindows.positive_cutoff
    (1/9) (9/4) (by norm_num) (by norm_num)
  grind

def referenceWindow  := Classical.choose exists_reference_window

theorem referenceWindow_support : tsupport referenceWindow ⊆
    Set.Icc (1/18) (13/4) :=
  (Classical.choose_spec exists_reference_window).2.1

section
variable (scaled reverse : Bool) (n : ℕ) (U tstar r σ t : ℝ)

theorem referenceWindow_agrees (c y)
    (hc : 1≤c) (hcb : c≤9/4) (hy : 0<y) :
    referenceWindow y * inverseSourceSchwartz scaled reverse n U tstar r σ t (c*y) =
      inverseSourceSchwartz scaled reverse n U tstar r σ t (c*y) := by
  by_cases hz : inverseSourceSchwartz scaled reverse n U tstar r σ t (c*y) = 0
  · grind
  have hs := source_support scaled reverse n U tstar r σ t hz
  rw [show referenceWindow y = 1 from (Classical.choose_spec exists_reference_window).2.2 y (by constructor <;> nlinarith [hs.1,hs.2]),one_mul]

def logSource  :=
  CubicReflectionKernel.logPullbackCLM (1/4) (9/4)
    (inverseSourceSchwartz scaled reverse n U tstar r σ t)

theorem logSource_apply (x) :
    logSource scaled reverse n U tstar r σ t x =
      inverseSourceSchwartz scaled reverse n U tstar r σ t (Real.exp x) :=
  CubicReflectionKernel.logPullbackCLM_eq_actual _ _ (by norm_num) _
    (source_support scaled reverse n U tstar r σ t) x

end

theorem logSource_eq_logSchwartz (scaled reverse : Bool) (n : ℕ) (U tstar r σ t : ℝ) :
    logSource scaled reverse n U tstar r σ t =
      CubicReflectionKernel.logSchwartz (inverseSourceSchwartz scaled reverse n U tstar r σ t)
        (1/4) (9/4) (by norm_num) (source_support scaled reverse n U tstar r σ t)
        ((inverseSourceSchwartz scaled reverse n U tstar r σ t).smooth ⊤) := by
  ext x
  rw [logSource_apply,CubicReflectionKernel.logSchwartz_apply]

section
variable (scaled reverse : Bool) (n : ℕ) (U tstar r σ t c v : ℝ)

def familyDensity  :=
  density (logSource scaled reverse n U tstar r σ t) (Real.log c) v

theorem familyDensity_norm :
    ‖familyDensity scaled reverse n U tstar r σ t c v‖ =
      ‖(𝓕 (logSource scaled reverse n U tstar r σ t)) v‖ := density_norm _ _ _

end

theorem familyDensity_moment (J) :
    ∃K, ∃C, 0<C ∧ ∀scaled reverse, ∀n, n≤2 →
      ∀U, 0<U → ∀tstar r, ∀σ∈Set.Icc 0 1, ∀t c,
      ∫v : ℝ, (1+‖v‖)^J * ‖familyDensity scaled reverse n U tstar r σ t c v‖ ≤
        C*(1+‖t‖)^K := by
  let p := (volume : Measure ℝ).integrablePower
  let S : Finset (ℕ×ℕ) := Finset.Iic (p,J+p)
  obtain ⟨T,A,hA,hop⟩ := EisensteinSchwartzPoisson.schwartzCLM_finite_seminorm_control
    (CubicReflectionKernel.logPullbackCLM (1/4) (9/4)) S
  obtain ⟨K,B,hB,hsource⟩ := show ∃J : ℕ,∃C : ℝ,0<C ∧ ∀scaled reverse : Bool,∀n : ℕ,n≤2→ ∀U : ℝ,0<U→∀tstar r : ℝ,∀σ∈Set.Icc (0:ℝ) 1,∀t : ℝ, T.sup (schwartzSeminormFamily ℝ ℝ ℂ) (inverseSourceSchwartz scaled reverse n U tstar r σ t)≤C*(1+‖t‖)^J by
      obtain ⟨J,C,hC,hb⟩ := show ∃J : ℕ,∃C : ℝ,0<C ∧ ∀scaled reverse : Bool,∀n : ℕ,n≤2→ ∀R : ℝ,0≤R→∀σ∈Set.Icc (0:ℝ) 1,∀t : ℝ, T.sup (schwartzSeminormFamily ℝ ℝ ℂ) (inverseDetectorTest scaled reverse n R σ t)≤C*(1+‖t‖)^J by
          obtain ⟨J,C,hC,hb⟩ := show ∃J : ℕ,∃C : ℝ,0<C ∧ ∀scaled reverse : Bool,∀n : ℕ,n≤2→ ∀R∈Set.Icc (0:ℝ) 4,∀σ∈Set.Icc (0:ℝ) 1,∀t : ℝ, T.sup (schwartzSeminormFamily ℝ ℝ ℂ) (inverseDetectorTest scaled reverse n R σ t)≤C*(1+‖t‖)^J by
              choose degree C hC hb using fun q : Bool×Bool×Fin 3=>inverseSchwartz_operator_uniform
                q.2.1 q.2.2.val OAI.SevenEighths.HeckeDetectorProfiles.cutoff OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular (1/4) (9/4) (by norm_num)
                (OAI.SevenEighths.HeckeDetectorProfiles.cutoff.smooth ⊤) OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular_smooth OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular_support 4 (sourceOperator q.1) T
              let J := Finset.univ.sup degree
              have hsum : 0≤∑q : Bool×Bool×Fin 3,C q := Finset.sum_nonneg (fun q _=>(hC q).le)
              refine ⟨J,1+∑q : Bool×Bool×Fin 3,C q,by linarith,?_⟩
              intro scaled reverse n hn R hR σ hσ t
              let q : Bool×Bool×Fin 3 := (scaled,reverse,⟨n,by omega⟩)
              have he := hb q R hR σ hσ t
              exact he.trans (mul_le_mul (by
                  linarith [Finset.single_le_sum (fun q _=>(hC q).le) (Finset.mem_univ q)]) (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ q)))
                (by positivity) (by linarith))
          refine ⟨J,C,hC,?_⟩
          intro scaled reverse n hn R hR σ hσ t
          by_cases hh : R≤4
          · grind
          · rw [show inverseDetectorTest scaled reverse n R σ t=0 by
              rw [inverseDetectorTest,show inverseDetectorSchwartz reverse n R σ t=0 by
                  ext x
                  rw [inverseDetectorSchwartz_apply]
                  simp only [baseProfile, show OAI.SevenEighths.HeckeDetectorDyadicProfiles.ratioProfile OAI.SevenEighths.HeckeDetectorProfiles.cutoff OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular R=0 by
                      funext x
                      by_cases hx : OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular x=0
                      · simp [OAI.SevenEighths.HeckeDetectorDyadicProfiles.ratioProfile,hx]
                      · simp [OAI.SevenEighths.HeckeDetectorDyadicProfiles.ratioProfile,OAI.SevenEighths.HeckeDetectorProfiles.cutoff_zero _ (show 2≤R*x by nlinarith [(positiveAnnular_support_sharp hx).1])]]
                  cases reverse <;> simp [OAI.SevenEighths.HeckeDetectorCoefficientTransfer.orientedProfile,twistProfile,HeckeDyadic.shift,logTest_apply],map_zero],map_zero]
            positivity
      refine ⟨J,C,hC,?_⟩
      intro scaled reverse n hn U hU tstar r σ hσ t
      exact hb scaled reverse n hn _ (by positivity) σ hσ t
  let C := 1+2^J*(coefficientMomentBound 0 (2*A*B)+coefficientMomentBound J (2*A*B))
  refine ⟨K,C,by
      have h₀ := coefficientMomentBound_nonneg 0 (2*A*B) (by positivity)
      have hJ := coefficientMomentBound_nonneg J (2*A*B) (by positivity)
      positivity,?_⟩
  intro scaled reverse n hn U hU tstar r σ hσ t c
  let W := inverseSourceSchwartz scaled reverse n U tstar r σ t
  let g := logSource scaled reverse n U tstar r σ t
  have hb : S.sup (schwartzSeminormFamily ℝ ℝ ℂ) g ≤ A*B*(1+‖t‖)^K := (hop W).trans ((mul_le_mul_of_nonneg_left
      (hsource scaled reverse n hn U hU tstar r σ hσ t) hA.le).trans_eq (by ring))
  have hs (i : ℕ) (hi : i≤J+p) :
      (SchwartzMap.seminorm ℝ 0 i) g + (SchwartzMap.seminorm ℝ p i) g ≤
        2*A*B*(1+‖t‖)^K := by
    have h₁ := (Seminorm.le_def.mp (show schwartzSeminormFamily ℝ ℝ ℂ (0,i) ≤ S.sup (schwartzSeminormFamily ℝ ℝ ℂ) from Finset.le_sup (f:=schwartzSeminormFamily ℝ ℝ ℂ) (by simp [S,hi])) g).trans hb
    have h₂ := (Seminorm.le_def.mp (show schwartzSeminormFamily ℝ ℝ ℂ (p,i) ≤ S.sup (schwartzSeminormFamily ℝ ℝ ℂ) from Finset.le_sup (f:=schwartzSeminormFamily ℝ ℝ ℂ) (by simp [S,hi])) g).trans hb
    change (SchwartzMap.seminorm ℝ 0 i) g ≤ _ at h₁
    change (SchwartzMap.seminorm ℝ p i) g ≤ _ at h₂
    linarith
  have hmoment := uniform_fourier_one_plus_moment g J 1
    (2*A*B*(1+‖t‖)^K) (by norm_num) (by positivity)
    (by grind)
  simp only [one_mul] at hmoment
  simp only [familyDensity_norm]
  apply hmoment.trans
  rw [show 2^J*(coefficientMomentBound 0 (2*A*B*(1+‖t‖)^K)+ coefficientMomentBound J (2*A*B*(1+‖t‖)^K)) = 2^J*(coefficientMomentBound 0 (2*A*B)+coefficientMomentBound J (2*A*B)) *(1+‖t‖)^K by
      unfold coefficientMomentBound
      ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
