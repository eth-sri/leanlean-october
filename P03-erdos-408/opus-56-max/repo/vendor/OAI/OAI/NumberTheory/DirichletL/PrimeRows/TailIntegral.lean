module

public import OAI.NumberTheory.DirichletL.PrimeRows.BufferedIntegral

public section

namespace OAI

open MeasureTheory Set Complex

namespace SevenEighths.ProbeHighRowFamily

open ProbePhysical ProbeMellinBoundary

theorem source_profile_arithmetic_tails (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1)
    (ha0 : 0<a0) (ha1 : 0<a1) (hW0 : Function.support W0⊆Icc a0 b0)
    (hW1 : Function.support W1⊆Icc a1 b1)
    (slo shi zlo zhi wlo whi : ℝ) (hzlo : 0<zlo) (J N) :
    ∃K : ℝ,0<K ∧ ∀σ∈Icc slo shi,∀ξ∈Icc zlo zhi,∀υ∈Icc wlo whi,
      ∀A : ℝ,0≤A → ∀X Y Z : ℝ,0<X → 0<Y → 0<Z →
      ∀G : HeightSpace→ℂ,AEStronglyMeasurable G heightMeasure →
      (∀q,‖G q‖≤A*jointHeight q.1.1 q.1.2 q.2^J) →
      let F := fun q : HeightSpace=>sourceMellinWeight W0 W1 X Y Z
        ((σ:ℂ)+q.1.1*I) ((υ:ℂ)+q.2*I)
        ((ξ:ℂ)+q.1.2*I)*G q
      Integrable F heightMeasure ∧ ∀T : ℝ,0≤T →
        ∫q : HeightSpace in outsideBox T,‖F q‖ ∂heightMeasure ≤
          A*K*(X^(1/2-ξ)*Z^(σ+ξ-1)*Y^(υ-1))/(1+T)^N := by
  obtain ⟨K,hK,hbound⟩ := show ∃ K : ℝ, 0<K ∧ ∀σ∈Icc slo shi, ∀ξ∈Icc zlo zhi, ∀υ∈Icc wlo whi, ∀A : ℝ, 0≤A → ∀G : HeightSpace → ℂ, AEStronglyMeasurable G heightMeasure → (∀p, ‖G p‖≤A*jointHeight p.1.1 p.1.2 p.2^J) → Integrable (fun p => G p*onLines W0 W1 σ ξ υ p) heightMeasure ∧ ∀T : ℝ, 0≤T → ∫p : HeightSpace in outsideBox T, ‖G p*onLines W0 W1 σ ξ υ p‖ ∂heightMeasure ≤ A*K/(1+T)^N by
      obtain ⟨K,hK,hT⟩ := show ∃ K : ℝ, 0<K ∧ ∀σ∈Icc slo shi, ∀ξ∈Icc zlo zhi, ∀υ∈Icc wlo whi, ∀T : ℝ, 0≤T → ∫p : HeightSpace in outsideBox T, jointHeight p.1.1 p.1.2 p.2^J* ‖onLines W0 W1 σ ξ υ p‖ ∂heightMeasure ≤K/(1+T)^N by
          obtain ⟨K,hK,hM⟩ := profile_uniform_moments W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
            slo shi zlo zhi wlo whi hzlo _
          obtain ⟨K0,hK0,hM0⟩ := profile_uniform_moments W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
            slo shi zlo zhi wlo whi hzlo J
          refine ⟨K,hK,?_⟩
          intro σ hσ ξ hξ υ hυ T hT
          obtain ⟨hi,hb⟩ := hM σ hσ ξ hξ υ hυ
          calc
            _ ≤ _ := by
              apply setIntegral_mono_on ((hM0 σ hσ ξ hξ υ hυ).1).integrableOn (hi.div_const _).integrableOn (outsideBox_measurable T)
              intro p hp
              apply (le_div_iff₀ (by positivity)).mpr
              convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (show 1+T≤jointHeight p.1.1 p.1.2 p.2 by
                  rcases hp with h|h|h <;> unfold jointHeight <;>
                    linarith [abs_nonneg p.1.1,abs_nonneg p.1.2,abs_nonneg p.2]) N)
                    (mul_nonneg (pow_nonneg (jointHeight_pos p.1.1 p.1.2 p.2).le J) (norm_nonneg ((OAI.SevenEighths.ProbeMellinBoundary.onLines W0 W1 σ ξ υ) p))) using 1
              ring
            _ = (∫p : HeightSpace in outsideBox T,
                jointHeight p.1.1 p.1.2 p.2^(J+N)*‖onLines W0 W1 σ ξ υ p‖ ∂heightMeasure)/(1+T)^N :=
              integral_div _ _
            _ ≤ _ := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              apply setIntegral_le_integral hi
              exact Filter.Eventually.of_forall (fun p => mul_nonneg
                (pow_nonneg (jointHeight_pos _ _ _).le _) (norm_nonneg _))
            _ ≤ _ := div_le_div_of_nonneg_right hb (by positivity)
      obtain ⟨K0,hK0,hM⟩ := profile_uniform_moments W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        slo shi zlo zhi wlo whi hzlo J
      refine ⟨K,hK,?_⟩
      intro σ hσ ξ hξ υ hυ A hA G hG hbound
      have hi := profile_arithmetic_integrable W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
        σ ξ υ (hzlo.trans_le hξ.1) G hG A J hbound
      refine ⟨hi,?_⟩
      intro T hT0
      calc
        _ ≤ _ := by
          apply setIntegral_mono_on hi.norm.integrableOn
            (((hM σ hσ ξ hξ υ hυ).1).const_mul A).integrableOn (outsideBox_measurable T)
          intro p hp
          rw [norm_mul]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)
        _ = _ :=
          integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hT σ hσ ξ hξ υ hυ T hT0) hA
        _ = _ := by ring
  refine ⟨K,hK,?_⟩
  intro σ hσ ξ hξ υ hυ A hA X Y Z hX hY hZ G hG hGb
  let E : ℝ := X^(1/2-ξ)*Z^(σ+ξ-1)*Y^(υ-1)
  have hE : 0≤E := by positivity
  let S := fun q : HeightSpace=>sourceScale X Y Z ((σ:ℂ)+q.1.1*I)
    ((υ:ℂ)+q.2*I) ((ξ:ℂ)+q.1.2*I)
  have hS0 := (sourceScale_continuous X Y Z hX hY hZ).comp (show Continuous (fun p : HeightSpace => (((σ:ℂ)+p.1.1*I,(υ:ℂ)+p.2*I),(ξ:ℂ)+p.1.2*I)) by fun_prop)
  have hS : Continuous S := by fun_prop
  have hSn (q : HeightSpace) : ‖S q‖=E := by
    rw [sourceScale_norm X Y Z hX hY hZ]
    simp [E]
  have hb (q : HeightSpace) : ‖S q*G q‖≤ E*A *jointHeight
      q.1.1 q.1.2 q.2^J := by
    rw [norm_mul,hSn]
    exact (mul_le_mul_of_nonneg_left (hGb q) hE).trans_eq (by ring)
  obtain ⟨hi,hb⟩ := hbound σ hσ ξ hξ υ hυ _ (mul_nonneg hE hA)
    (fun q=>S q*G q) (hS.aestronglyMeasurable.mul hG) hb
  have heq : (fun q : HeightSpace=>sourceMellinWeight W0 W1 X Y Z
        ((σ:ℂ)+q.1.1*I) ((υ:ℂ)+q.2*I)
        ((ξ:ℂ)+q.1.2*I)*G q)=
      fun q=> S q*G q *onLines W0 W1 σ ξ υ q := by
    funext q
    rw [sourceMellinWeight_eq_scale]
    dsimp [S,onLines]
    ring
  dsimp only
  refine ⟨heq.symm ▸ hi,?_⟩
  intro T hT
  have hnorm := congrArg (fun f : HeightSpace→ℂ => ∫q : HeightSpace in outsideBox T,‖f q‖ ∂heightMeasure) heq
  grind
