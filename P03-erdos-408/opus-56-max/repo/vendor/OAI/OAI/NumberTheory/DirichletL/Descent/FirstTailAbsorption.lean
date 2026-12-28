module

public import OAI.NumberTheory.DirichletL.Descent.FirstCanonicalTail

public section

namespace OAI.SevenEighths.InverseMoment

open SecondPassArithmetic

noncomputable section

theorem choose_first_tail_order (Lcap tau saving : ℝ) (hL : 0≤Lcap) (htau : 0<tau) :
    ∃ A : ℕ, ∀ (Z K D E U₁ U₂ G₁ G₂ P : ℝ),1≤Z →
      0<K → 0<D → 0<E → 0<U₁ → 0<U₂ → 0≤G₁ → 0≤G₂ → 0≤P →
      K≤Z^Lcap → K⁻¹≤Z^Lcap → D≤Z^Lcap → E≤Z^Lcap → U₁≤Z^Lcap → U₂≤Z^Lcap →
      128*U₁ *(128*U₂)*(G₁*G₂*K)*
        (P/(min 1 (K/(D*E*U₁*U₂)) ^2*(1+Z^tau)^A)) ≤
      65536*G₁*G₂*P*Z^(-saving) := by
  obtain ⟨A,hA⟩ := exists_nat_gt ((19*Lcap+saving)/tau)
  refine ⟨A,?_⟩
  intro Z K D E U₁ U₂ G₁ G₂ P hZ hK hD hE hU₁ hU₂ hG₁ hG₂ hP hKb hKi hDb hEb h₁ h₂
  have hz := zero_lt_one.trans_le hZ
  apply (show 128*U₁ *(128*U₂)*(G₁*G₂*K)* (P/(min 1 (K/(D*E*U₁*U₂)) ^2*(1+ Z^tau)^A)) ≤ 65536*G₁*G₂*P*(Z ^ Lcap)^19/(1+ Z^tau)^A by
      have hB := (Real.one_le_rpow hZ hL)
      have hscale : 1+(Z ^ Lcap)^3*(Z ^ Lcap)^4/K≤2*(Z ^ Lcap)^8 := by
        calc
          _ ≤ 1+(Z ^ Lcap)^3*(Z ^ Lcap)^4* Z ^ Lcap := by rw [div_eq_mul_inv]; gcongr
          _ ≤ 2*(Z ^ Lcap)^8 := by have hh : 1≤(Z ^ Lcap)^8 := one_le_pow₀ hB; linarith
      apply (show 128*U₁ *(128*U₂)*(G₁*G₂*K)* (P/(min 1 (K/(D*E*U₁*U₂)) ^2*(1+ Z^tau)^A))≤ (128* Z ^ Lcap)^2*(G₁*G₂*K)*P*(1+(Z ^ Lcap)^3*(Z ^ Lcap)^4/K)^2/(1+ Z^tau)^A by
          have hL := (zero_le_one.trans hB)
          have hDb : D≤ Z ^ Lcap *(Z ^ Lcap)^2 := (hDb.trans (by nlinarith))
          have hEb : E≤(Z ^ Lcap)^2 := (hEb.trans (by nlinarith))
          have hi:=firstTail_inverse_scale_bound K _ _ hK (by positivity) (show D*E*U₁*U₂≤(Z ^ Lcap)^3*(Z ^ Lcap)^4 by
              calc
                _ ≤ _:=mul_le_mul
                  (mul_le_mul (mul_le_mul hDb hEb hE.le (mul_nonneg hL (sq_nonneg _))) h₁ hU₁.le (by positivity))
                  h₂ hU₂.le (by positivity)
                _ = _:=by ring)
          calc
            _ = 128*U₁ *(128*U₂)*(G₁*G₂*K) *P* (min 1 (K/(D*E*U₁*U₂)))⁻¹ ^2/(1+ Z^tau)^A:=by
              ring
            _ ≤ _:=by
              apply div_le_div_of_nonneg_right _ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_right (by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  calc
                    _ ≤ _:=mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num))
                      (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (by positivity) (by positivity)
                    _ = _:=by ring) hP) hi (sq_nonneg _) (by positivity)).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (128* Z ^ Lcap)^2*(G₁*G₂* Z ^ Lcap)*P*(2*(Z ^ Lcap)^8)^2 := by gcongr
        _ = _ := by ring).trans
  calc
    _ = 65536*G₁*G₂*P *((Z^Lcap)^19/(1+Z^tau)^A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        calc
          _ ≤ (Z^Lcap)^19/(Z^tau)^A := div_le_div_of_nonneg_left (by positivity)
            (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) A)
          _ = Z^(19*Lcap-tau*A) := by
            rw [←Real.rpow_mul_natCast hz.le,←Real.rpow_mul_natCast hz.le,←Real.rpow_sub hz]
            ring
          _ ≤ _ := by
            apply Real.rpow_le_rpow_of_exponent_le hZ
            nlinarith [(div_lt_iff₀ htau).mp hA]) (by positivity)
