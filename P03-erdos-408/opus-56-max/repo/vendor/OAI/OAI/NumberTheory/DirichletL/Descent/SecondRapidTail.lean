module

public import OAI.NumberTheory.DirichletL.Descent.SecondTailAbsorption

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open scoped SchwartzMap

noncomputable section

local notation "O" => ActualEisensteinCubic.O

theorem full_second_rapid_correlated_tail (Lcap tau saving : ℝ)
    (hLcap : 0≤Lcap) (htau : 0<tau) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ),0<C ∧
    ∀ {ι : Type*} [DecidableEq ι]
      (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
      (hinj : Function.Injective (fun i=>Ideal.span {p i}))
      (_hc : ∀i,ringChar (O⧸Ideal.span {p i})≠2)
      (F : Finset ι) (Ψ : O→*ℂ), (∀ a,‖Ψ a‖≤1) →
      ∀ (m c d : O),d≠0 → ∀ (Hcol : Finset ι→ℂ) (W : 𝓢(ℝ,ℂ))
      (Z B Y L : ℝ) (R : Finset ι→Finset ι→ℝ),
      1≤Z → 0≤B → 0<Y → 1≤L → Y≤Z^Lcap → Y⁻¹≤Z^Lcap → L≤Z^Lcap →
      (∀ U,‖Hcol U‖≤B) → (∀ U,Hcol U≠0 → primeProductNorm p U≤L) →
      (∀ G∈F.powerset,∀ E : G.powerset,correlatedSecondRadius p d G E.val L Y (Z^tau)≤R G E.val) →
      ‖secondSourceTail p hp hg hinj F Ψ m c d Hcol W Y
        (fun G E=>childFrequencyBall (d*primeSubsetGenerator (fun i=>Ideal.span {p i}) E) (R G E))‖≤
      C*B^2* s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W *Z^(-saving) := by
  obtain ⟨order,horder⟩ := show ∃ order : ℕ,∀ Z Y L B P : ℝ,1≤Z → 0<Y → 0≤L → 0≤B → 0≤P → Y≤Z^Lcap → Y⁻¹≤Z^Lcap → L≤Z^Lcap → (128*L)^4*(B^2*(Y*P*(1+L^3/Y)^2/(1+Z^tau)^order))≤ 4*128^4 *B^2*P*Z^(-saving) by
      obtain ⟨order,ho⟩ := exists_nat_gt ((13*Lcap+saving)/tau)
      refine ⟨order,?_⟩
      intro Z Y L B P hZ hY hL0 hB hP hy hyi hl
      have hz := zero_lt_one.trans_le hZ
      apply (show (128*L)^4*(B^2*(Y*P*(1+L^3/Y)^2/(1+ Z^tau)^order))≤ 4*128^4 *B^2*P*(Z ^ Lcap)^13/(1+ Z^tau)^order by
          have hscale : 1+L^3/Y≤2*(Z ^ Lcap)^4 := by
            calc
              _ ≤ 1+(Z ^ Lcap)^3* Z ^ Lcap := by rw [div_eq_mul_inv]; gcongr
              _ ≤ _ := by have hh : 1≤(Z ^ Lcap)^4 := one_le_pow₀ (Real.one_le_rpow hZ hLcap); nlinarith
          calc
            _ = (128*L)^4*B^2*Y*P*(1+L^3/Y)^2/(1+ Z^tau)^order := by ring
            _ ≤ (128* Z ^ Lcap)^4*B^2* Z ^ Lcap *P*(2*(Z ^ Lcap)^4)^2/(1+ Z^tau)^order := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              gcongr
            _ = _ := by ring).trans
      calc
        _ = 4*128^4 *B^2*P *((Z^Lcap)^13/(1+Z^tau)^order) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
            calc
              _ ≤ (Z^Lcap)^13/(Z^tau)^order := div_le_div_of_nonneg_left (by positivity)
                (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) order)
              _ = Z^(13*Lcap-tau*order) := by
                rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,←Real.rpow_sub hz]
                ring
              _ ≤ _ := by
                apply Real.rpow_le_rpow_of_exponent_le hZ
                nlinarith [(div_lt_iff₀ htau).mp ho]) (by positivity)
  obtain ⟨s,Ct,hCt,htail⟩ := full_second_correlated_tail order
  refine ⟨s, 4*128^4 *Ct,by positivity,?_⟩
  intro ι _ p hp _ hg hinj hc F Ψ hΨ m c d hd Hcol W Z B Y L R hZ hB hY hL hy hyi hl hcol hsupp hR
  have he := htail p hp hg hinj hc F Ψ hΨ m c d hd Hcol W B Y _ L R
    hB hY (Real.rpow_pos_of_pos (zero_lt_one.trans_le hZ) _).le hL hcol hsupp hR
  apply he.trans
  convert horder Z Y L B (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)
        hZ hY (zero_le_one.trans hL) hB (mul_nonneg hCt.le (apply_nonneg _ _)) hy hyi hl using 1 ; ring
