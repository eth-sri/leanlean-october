module

public import OAI.NumberTheory.DirichletL.Detector.GaussianCompletedSlots
public import OAI.NumberTheory.DirichletL.Detector.LowCompletion

public section

namespace OAI

open MeasureTheory FourierBridge CompletedGauss

namespace SevenEighths.ProbePhysical

open ProbeCompleted

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

lemma gaussian_selected_scale {ι } [Fintype ι]
    (Z) (P Q : ι→ℝ) (hP : ∀i,0<P i) :
    (Z*∏i,P i)* ∏i,Q i/P i =Z*∏i,Q i := by
  rw [Finset.prod_div_distrib]
  have hp : ∏i,P i ≠0 := ne_of_gt (Finset.prod_pos (fun i _=>hP i))
  field_simp

lemma gaussianFixedWindow_twist_compact (t) :
    HasCompactSupport (CompletedHeight.normTwistedSource gaussianFixedWindow t) := gaussianFixedWindow_compact.mul_left

lemma correctedGaussian_dyadic_summable (S) (D) (Ψ)
    (hΨ : ∀n,‖Ψ n‖≤1) (Z) (hZ : 0<Z) :
    Summable (fun j =>correctedCompletedT S D Ψ (gaussianDyadicProfile Z j) (2 ^j)) := by
  simpa only [correctedCompletedT,gaussian_dyadic_correctedSummand S D Ψ Z hZ,Prod.swap] using (annular_reassembly_summable
        (fun p : Id×Id=>correctedSummand S D Ψ gaussianCompletedProfile Z p.1 p.2)
        (fun p : Id×Id=> Ideal.absNorm p.1 * Ideal.absNorm p.2 ^3)
        (gaussian_correctedSummand_summable S D Ψ hΨ Z hZ)
        (fun p=>gaussian_correctedSummand_norm_ge_one S D Ψ Z p.1 p.2)).prod_symm.prod

theorem gaussian_selected_tuple_reassembly {ι α } [Fintype ι]
    (W : ι→ℝ→ℂ) (V : SchwartzMap ℝ ℂ) (hV : HasCompactSupport V)
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/ ∏i,q i)=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i (q i)*logPhase (-t) (Real.log (q i)))*gaussianJointDensity V hV R t)
    (F) (a : α→ℂ) (S) (D : α→Id) (Ψ : α→O→*ℂ)
    (hΨ : ∀k∈F,∀n,‖Ψ k n‖≤1) (Z) (hZ : 0<Z)
    (q : α→ι→ℝ) (hq : ∀k∈F,∀i,0<q k i) :
    ∑k∈F,a k*(∏i,W i (q k i))*correctedCompletedT S (D k) (Ψ k)
      gaussianCompletedProfile (Z*∏i,q k i) =
      ∑'j : ℕ,∫t : ℝ,(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
        ∏i,W i (q k i)*logPhase (-t) (Real.log (q k i)))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
  have hp (k : α) (hk : k∈F) : 0<Z*∏i,q k i :=
    mul_pos hZ (Finset.prod_pos (fun i _=>hq k hk i))
  have hd (k : α) (hk : k∈F) : Summable (fun j : ℕ=>a k*(∏i,W i (q k i))*
      correctedCompletedT S (D k) (Ψ k) (gaussianDyadicProfile (Z*∏i,q k i) j) (2^j)) :=
    (correctedGaussian_dyadic_summable S _ _ (hΨ k hk) _ (hp k hk)).mul_left _
  calc
    _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [correctedGaussian_eq_tsum_dyadic S (D k) (Ψ k) (hΨ k hk) _ (hp k hk),tsum_mul_left]
    _ = _ := (Summable.tsum_finsetSum hd).symm
    _ = _ := by
      apply tsum_congr
      intro j
      have hi (k : α) : Integrable (fun t : ℝ=>a k*correctedCompletedT S (D k) (Ψ k)
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
            (∏i,W i (q k i)*logPhase (-t) (Real.log (q k i)))*
              gaussianJointDensity V hV ((2:ℝ)^j/Z) t) := by
        simpa only [mul_assoc] using (gaussian_selected_completed_integrable W (q k) _ S (D k) (Ψ k) _ (by positivity)).const_mul _
      simp_rw [Finset.sum_mul]
      rw [integral_finsetSum _ (fun k _=>hi k)]
      apply Finset.sum_congr rfl
      intro k hk
      have hh := show (∏i,W i ((q k) i))*correctedCompletedT S (D k) (Ψ k) (gaussianDyadicProfile (Z*∏i,(q k) i) j) ((2:ℝ)^j)= ∫t : ℝ,correctedCompletedT S (D k) (Ψ k) (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)* (∏i,W i ((q k) i)*logPhase (-t) (Real.log ((q k) i)))* gaussianJointDensity V hV ((2:ℝ)^j/Z) t by
          let hf := correctedSummand_fixed_finite S (D k) (Ψ k) (2^j) (by positivity)
          have hz (p : Id×Id) (hp : p∉hf.toFinset) :
              correctedSummand S (D k) (Ψ k) gaussianFixedWindow (2^j) p.1 p.2=0 := by
            simpa  using hp
          have hr (t : ℝ) : correctedCompletedT S (D k) (Ψ k)
              (CompletedHeight.normTwistedSource gaussianFixedWindow t) (2^j)=
              ∑p∈hf.toFinset,correctedSummand S (D k) (Ψ k)
                (CompletedHeight.normTwistedSource gaussianFixedWindow t) (2^j) p.1 p.2 := tsum_eq_sum (fun p hp=>by rw [correctedSummand_normTwisted,hz p hp,mul_zero])
          have hi (p : Id×Id) : Integrable (fun t=>
              correctedSummand S (D k) (Ψ k) (CompletedHeight.normTwistedSource gaussianFixedWindow t) (2^j) p.1 p.2*
                (∏i,W i ((q k) i)*logPhase (-t) (Real.log ((q k) i)))*
                  gaussianJointDensity V hV (2^j/Z) t) := by
            simp_rw [correctedSummand_normTwisted]
            exact gaussian_slot_integrable W (q k) _ _ _
          rw [show correctedCompletedT S (D k) (Ψ k) (gaussianDyadicProfile (Z*∏i,(q k) i) j) (2^j)= ∑p∈hf.toFinset,correctedSummand S (D k) (Ψ k) (gaussianDyadicProfile (Z*∏i,(q k) i) j) (2^j) p.1 p.2 by exact tsum_eq_sum (fun p hp=>by rw [correctedSummand_gaussian_factor,hz p hp,mul_zero]),Finset.mul_sum]
          simp_rw [hr,Finset.sum_mul]
          rw [integral_finsetSum _ (fun p _=>hi p)]
          apply Finset.sum_congr rfl
          intro p hp
          exact gaussian_selected_summand W V hV hsep S (D k) (Ψ k) Z hZ j (q k) (hq k hk) p.1 p.2
      calc
        _ = a k*((∏i,W i (q k i))*correctedCompletedT S (D k) (Ψ k)
          (gaussianDyadicProfile (Z*∏i,q k i) j) ((2:ℝ)^j)) := by ring
        _ = a k*∫t : ℝ,correctedCompletedT S (D k) (Ψ k)
          (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
          (∏i,W i (q k i)*logPhase (-t) (Real.log (q k i)))*
            gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by grind
        _ = _ := by
          rw [←integral_const_mul]
          grind
