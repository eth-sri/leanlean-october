module

public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionApproximation
public import OAI.NumberTheory.DirichletL.Moments.UniformReflectionProfile

@[expose] public noncomputable section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentUniformReflectionApproximation

open HeckeFamily CenteredMomentReflectionDeletion CenteredMomentReflectionMass CenteredMomentComparisonReflection CenteredMomentReflectionTailMass CenteredMomentOriginalReflectionApproximation CenteredMomentSectorLocalization CenteredMomentNaturalPrimitive EisensteinSchwartzPoisson

local notation "O" => HeckeFamily.O

theorem deleted_discarded_negligible (xi saving L Cscale epsilon : ℝ)
    (hxi : 0<xi) (hscale : 0<Cscale) (hepsilon : 0<epsilon) :
    ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀(G : 𝓢(ℝ,ℂ))
      (S : Finset (Ideal O))(_hS : ∀P∈S,Prime P)(η ηi χ : Character)(Q X Z : ℝ),
      1≤Z → 0<Q → 0<X → Q*(Ideal.absNorm (∏P∈S,P):ℝ)≤Cscale*Z^L*X →
      let F := fun x=>(discardedWeight (Z^(xi/2)) x:ℂ)*paperRadialFourier G x
      (∀D∈S.powerset,Summable (fun I : SmoothIdeal S=>coefficient η ηi S D I*
        HeckeDyadic.polynomial χ false F
          (Q*(Ideal.absNorm (∏P∈D,P):ℝ)/(X*norm I.val)) 0 0)) ∧
      ‖∑D∈S.powerset,∑'I : SmoothIdeal S,coefficient η ηi S D I*
        HeckeDyadic.polynomial χ false F
          (Q*(Ideal.absNorm (∏P∈D,P):ℝ)/(X*norm I.val)) 0 0‖≤
        C*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G*
          (Ideal.absNorm (∏P∈S,P):ℝ)^epsilon*Z^(-saving) := by
  obtain ⟨H,C,hC,hCb⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀(G : 𝓢(ℝ,ℂ))(χ : Character)(Y Z : ℝ), 1≤Z → 0<Y → Y≤Cscale*Z^L → ‖HeckeDyadic.polynomial χ false (fun x=>(discardedWeight (Z^(xi/2)) x:ℂ)*paperRadialFourier G x) Y 0 0‖≤ C*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G*Z^(-saving) by
      obtain ⟨A,hA⟩ := exists_nat_gt ((saving+L*(3/2))/(xi/2))
      have hsav : saving+L*(3/2)≤xi/2*(A:ℝ) := by
        have hh := (div_le_iff₀ (by linarith : 0<xi/2)).mp hA.le
        nlinarith
      obtain ⟨H,C,hC,hbound⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀(G : 𝓢(ℝ,ℂ))(χ : Character)(Y R : ℝ), 0<Y → 0<R → ‖HeckeDyadic.polynomial χ false (fun x=>(discardedWeight R x:ℂ)*paperRadialFourier G x) Y 0 0‖≤ C*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G*(Y^2/Real.sqrt Y)/R^A by
          obtain ⟨H,D,hD,hDb⟩ := paperRadialFourier_euler_source_weighted_bound (2+A) 0
          obtain ⟨K,hK,hKb⟩ := plain_rapid_bound 2 (by omega)
          refine ⟨H,K*D,mul_pos hK hD,?_⟩
          intro G χ Y R hY hR
          have hG : 0≤H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G := apply_nonneg _ _
          exact (hKb χ _ _
            Y (by positivity) hY (discarded_rapid_control _ A 2 (D*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G)
                  R (by positivity) hR (by
                      intro x hx
                      have hh := hDb G 0 (by omega) x hx.le
                      simp only [LocalLogFourier.eulerDeriv,iteratedDeriv_zero,Real.exp_zero,mul_one] at hh
                      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le (by linarith) (2+A))
                        (norm_nonneg _)).trans hh))).trans_eq (by ring)
      refine ⟨H,C*Cscale^(3/2:ℝ),by positivity,?_⟩
      intro G χ Y Z hZ hY hYZ
      have hz := zero_lt_one.trans_le hZ
      have hd : (Z^(xi/2))^A=Z^(xi/2 *(A:ℝ)) := by
        rw [←Real.rpow_natCast,←Real.rpow_mul hz.le]
      calc
        _≤_ :=
          hbound G χ Y _ hY (Real.rpow_pos_of_pos hz _)
        _≤C*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G*
            (Cscale^(3/2:ℝ)*Z^(L*(3/2)))/(Z^(xi/2))^A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by
              rw [normalized_power_eq Y hY 2]
              norm_num only [Nat.cast_ofNat,show (2:ℝ)-1/2=3/2 by norm_num]
              calc
                _≤_ := Real.rpow_le_rpow hY.le hYZ (by norm_num)
                _=_ := by rw [Real.mul_rpow hscale.le (by positivity),←Real.rpow_mul hz.le]) (by positivity)) (by positivity)
        _= C*Cscale^(3/2:ℝ) *H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G*
            Z^(L*(3/2)- xi/2 *(A:ℝ)) := by
          rw [hd,Real.rpow_sub hz]
          ring
        _≤_ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hZ (by linarith)) (by positivity)
  obtain ⟨D,hD,hDb⟩ := coefficient_column_bound epsilon hepsilon
  refine ⟨H,D*C,mul_pos hD hC,?_⟩
  intro G S hS η ηi χ Q X Z hZ hQ hX hcap
  dsimp only
  have hh := hDb S hS η ηi
    _
    (C*H.sup (schwartzSeminormFamily ℝ ℝ ℂ) G*Z^(-saving)) (by positivity) (by
      intro E hE I
      have hy := dual_scale_bounds S E hS (Finset.mem_powerset.mp hE) I Q X (Cscale*Z^L) hQ hX hcap
      exact hCb G χ _ Z hZ hy.1 hy.2)
  grind

variable (χ ψ : Character) (G : 𝓢(ℝ,ℂ)) (X R : ℝ)

def retainedSchwartz  :=
  let S := redundantSet χ.modulus ψ.modulus
  ∑D∈S.powerset,∑'I : SmoothIdeal S,coefficient ψ ψ.inverse S D I*
    finiteAnnularColumn χ.inverse (paperRadialFourier G) R
      (ψ.modulus.absNorm * Ideal.absNorm (∏P∈D,P) /(X*norm I.val))

def discardedSchwartz  :=
  let S := redundantSet χ.modulus ψ.modulus
  ∑D∈S.powerset,∑'I : SmoothIdeal S,coefficient ψ ψ.inverse S D I*
    HeckeDyadic.polynomial χ.inverse false (fun x=> discardedWeight R x *paperRadialFourier G x)
      (ψ.modulus.absNorm * Ideal.absNorm (∏P∈D,P) /(X*norm I.val)) 0 0

lemma retainedSchwartz_eq (hX : 0<X) :
    retainedSchwartz χ ψ G X R=
      let S := redundantSet χ.modulus ψ.modulus
      ∑D∈S.powerset,∑'I : SmoothIdeal S,coefficient ψ ψ.inverse S D I*
        HeckeDyadic.polynomial χ.inverse false (fun x=> retainedWeight R x *paperRadialFourier G x)
          (ψ.modulus.absNorm * Ideal.absNorm (∏P∈D,P) /(X*norm I.val)) 0 0 := by
  unfold retainedSchwartz
  apply Finset.sum_congr rfl
  intro D hD
  apply tsum_congr
  intro I
  have hQ : 0<ψ.modulus.absNorm := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot)
  have hN := subset_product_norm_pos D (fun P hP=>redundantSet_prime _ _ P
    ((Finset.mem_powerset.mp hD) hP))
  have hI := norm_pos I.val
  rw [finiteAnnularColumn_eq _ _ (reflected_decayTwo G) _ _ (by positivity)]
