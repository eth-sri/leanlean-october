module

public import OAI.NumberTheory.DirichletL.Moments.DetectorEnergyInitialState

public section

namespace OAI.SevenEighths.CenteredMomentDetectorPlainProfileControl

open CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorDictionary CenteredMomentFiniteProfileExceptional

variable (S : Finset (ℕ×ℕ))

theorem paired_control:
    ∃J,∃C,0<C ∧ ∀reverse,∀j k,j+k≤2 →
      ∀σ∈Set.Icc 0 1,∀t,
      (detectorProfiles reverse j k σ t).control S ^2≤C*(1+‖t‖)^J :=by
  obtain ⟨J,C,hC,h⟩:=show ∃J : ℕ,∃C : ℝ,0<C ∧ ∀reverse : Bool,∀n : ℕ,n≤2→∀σ∈Set.Icc (0:ℝ) 1,∀t : ℝ, S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (detectorSchwartz reverse n σ t)≤C*(1+‖t‖)^J by
      choose degree C hC hb using fun q : Bool×Fin 3=>interpolatedProfile_uniform
        (OAI.SevenEighths.HeckeDetectorCoefficientTransfer.orientedProfile q.1 ((OAI.SevenEighths.HeckeDetectorRowwisePolynomial.logProfile^[q.2.val]) OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular)) (1/4) (9/4)
        (by norm_num) (oriented_detector_log_support q.1 q.2.val) (oriented_detector_log_smooth q.1 q.2.val) S
      let J := Finset.univ.sup degree
      have hsum : 0≤∑q : Bool×Fin 3,C q := Finset.sum_nonneg (fun q _=>(hC q).le)
      refine ⟨J,1+∑q : Bool×Fin 3,C q,by linarith,?_⟩
      intro reverse n hn σ hσ t
      let q : Bool×Fin 3 := (reverse,⟨n,by omega⟩)
      have he := hb q σ hσ (OAI.SevenEighths.HeckeDetectorCoefficientTransfer.orientedFrequency reverse t)
      rw [show ‖OAI.SevenEighths.HeckeDetectorCoefficientTransfer.orientedFrequency reverse t‖=‖t‖ by cases reverse <;> simp [OAI.SevenEighths.HeckeDetectorCoefficientTransfer.orientedFrequency]] at he
      exact he.trans (mul_le_mul (by
          linarith [Finset.single_le_sum (fun q _=>(hC q).le) (Finset.mem_univ q)]) (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ q)))
        (by positivity) (by linarith))
  refine ⟨4*J,C^4,by positivity,?_⟩
  intro reverse j k hjk σ hσ t
  have hj:=h reverse j (by omega) σ hσ t
  have hk:=h reverse k (by omega) σ hσ t
  calc
    _≤_:= pow_le_pow_left₀ (Profiles.control_nonneg _ _) (by
        simpa only [detectorProfiles,Profiles.control,sourceControl,Fin.zero_eta,ite_true,
          show ¬ (1:Fin 2)=0 by decide,ite_false,pow_two] using
          mul_le_mul hj hk (sourceControl_nonneg S (detectorSchwartz reverse k σ t)) (by positivity)) 2
    _=_:=by
      ring

theorem source_height_factor:
    ∃J,∃C,0<C ∧ ∀degree,∀reverse,∀j k,j+k≤2 →
      ∀σ∈Set.Icc 0 1,∀height t,0≤height → |t|≤height →
      (detectorProfiles reverse j k σ t).control S ^2*(1+|(0:ℝ)|+height)^degree
        ≤C*(1+height)^(J+degree) :=by
  obtain ⟨J,C,hC,h⟩:=paired_control S
  refine ⟨J,C,hC,?_⟩
  intro degree reverse j k hjk σ hσ height t hh ht
  have hb:(detectorProfiles reverse j k σ t).control S ^2≤C*(1+height)^J:=by
    apply (h reverse j k hjk σ hσ t).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply pow_le_pow_left₀ (by positivity)
    simpa only [Real.norm_eq_abs] using add_le_add le_rfl ht
  simpa only [abs_zero,add_zero,pow_add,mul_assoc] using
    mul_le_mul_of_nonneg_right hb (pow_nonneg (by linarith:0≤1+height) degree)
