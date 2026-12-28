module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceChildProfiles

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReferenceLowControl

open CenteredMomentEnergyReferenceChildProfiles CenteredMomentFiniteProfileExceptional

theorem reflected_child_control (a b)(ha:0<a)(hlo:a≤1/4)(hhi:1≤b)
    (S)(degree):
    ∃n,∃T,∃D,0<D ∧
      ∀W,∀hs,
      ∀j k,∀v t height,0≤height →
      (reflectionProfiles ha hlo hhi W hs j k v t).control S ^2*
        (1+|t|+height)^degree≤
        D* sourceControl T W ^2*(1+|t|+height)^(degree+2*n)*(1+‖v‖)^(2*n) :=by
  obtain ⟨n,T,D,hD,hd⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀W:𝓢(ℝ,ℂ),∀hs:Function.support (W:ℝ→ℂ)⊆Set.Icc a b, ∀j k:Fin 2,∀v t:ℝ, (reflectionProfiles ha hlo hhi W hs j k v t).control S≤ C*sourceControl T W*(1+‖v‖+‖t‖)^n by
      obtain ⟨n,T,C,hC,hc⟩:=independent_profile_control a b ha S
      obtain ⟨U,D,hD,hd⟩:=derivative_choice_control T
      let A:ℝ:=1+∑j:Fin 2,sourceControl T (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).profile j)
      have hA:0<A:=by
        have hh:=Finset.sum_nonneg (fun j (_:j∈Finset.univ)=>
          sourceControl_nonneg T (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).profile j))
        positivity
      refine ⟨2*n,U,C*A*D*(1+2*Real.pi)^(2*n),by positivity,?_⟩
      intro W hs j k v t
      have hheight:1+‖-2*Real.pi*v‖+‖t‖≤(1+2*Real.pi)*(1+‖v‖+‖t‖):=by
        rw [norm_mul,norm_mul,Real.norm_of_nonneg Real.pi_pos.le]
        norm_num only [norm_neg,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ))]
        nlinarith [Real.pi_pos,norm_nonneg v,norm_nonneg t]
      apply (hc (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).profile j) (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice W k)
            (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice_support _ _ _ (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).support j)
            (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice_support _ _ _ hs k) (-2*Real.pi*v) t).trans
      calc
        _≤C*(A*(D*sourceControl U W))*((1+2*Real.pi)*(1+‖v‖+‖t‖))^(2*n):=by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul (by
                  linarith [Finset.single_le_sum (fun j (_:j∈Finset.univ)=> sourceControl_nonneg T (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).profile j)) (Finset.mem_univ j)]) (hd W k) (sourceControl_nonneg _ _) hA.le) hC.le
          · gcongr
          · positivity
          · exact mul_nonneg hC.le (mul_nonneg hA.le (mul_nonneg hD.le (sourceControl_nonneg _ _)))
        _=_:=by rw [mul_pow];ring
  refine ⟨n,T,D^2,sq_pos_of_pos hD,?_⟩
  intro W hs j k v t height hheight
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Profiles.control_nonneg _ _) ((hd W hs j k v t).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (show 1+‖v‖+‖t‖≤(1+‖v‖)*(1+|t|+height) by
            simp only [Real.norm_eq_abs]
            nlinarith [abs_nonneg v,abs_nonneg t]) n) (mul_nonneg hD.le (sourceControl_nonneg _ _)))) 2) (by positivity)).trans_eq
  simp only [mul_pow] at *
  rw [pow_add,show (1+|t|+height)^(2*n)=((1+|t|+height)^n)^2 by ring,
    show (1+‖v‖)^(2*n)=((1+‖v‖)^n)^2 by ring]
  ring
