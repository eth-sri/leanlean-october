module

public import OAI.NumberTheory.DirichletL.Descent.SecondAdmissible

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open InverseInitialArithmetic (sourceIdeal sourceIdeal_ne_zero)

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis) (hp : ∀ i, p i ≠ 0)
  [∀ i, (Ideal.span {p i}).IsMaximal]

include hp in

theorem actual_second_child_margins_from_cubes
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    {Jo Jn : ℕ} (x : MarkedSecondSource ι Jo Jn)
    (hE : x.second.divisor ⊆ x.second.sourceCommon) (ht0 : x.quotient ≠ 0)
    (u v) (m : Eis) (hm : m ≠ 0)
    (Z F M Q z c ell A t g theta V j delta eta) (hZ : 1 < Z)
    (hparent : CanonicalMargins F M Q z c)
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hV : 0 ≤ V) (hj : 0 ≤ j) (hdelta : 0 ≤ delta) (heta : 0 ≤ eta)
    (hQ : (Ideal.absNorm (Ideal.span {m} : Ideal Eis).radical : ℝ) ≤ Z^Q)
    (h1 : ‖eisEmbedding (primeProduct p x.cube.support x.cube.leftExponent)‖^2 ≤ Z^(ell+eta))
    (h2 : ‖eisEmbedding (primeProduct p x.cube.support x.cube.rightExponent)‖^2 ≤ Z^(ell+eta))
    (hT : (Ideal.absNorm x.quotient : ℝ) ≤ Z^(t+eta))
    (hG : primeProductNorm p x.second.sourceCommon ≤ Z^(g+eta))
    (hD : Z^(theta-eta) ≤ primeProductNorm p x.second.divisor) :
    CanonicalMargins (childF F ell A t g theta V j delta)
      (childM M ell A t g theta V j eta)
      (actualSecondPunctureWidth Z m (actualSecondChild p u v x).1) z (c-7*eta) := by
  apply child_margins hparent hA ht hV hj
    (actual_second_common_center p hp x hE Z g theta eta hZ hG hD) hdelta heta
  unfold decrease
  linarith [show actualSecondPunctureWidth Z m (actualSecondChild p u v x).1 ≤ Q+ell+t+g-theta+4*eta by
      have hr0 := radicalGenerator_ne_zero _ (actual_second_inherited_puncture_ne_zero p hp hpr x ht0 u v m hm)
      apply (Real.logb_le_iff_le_rpow hZ (sq_pos_of_pos
        (norm_pos_iff.mpr (ConcreteTraceCRT.eisEmbedding_ne_zero hr0)))).mpr
      have hZ := (zero_lt_one.trans hZ)
      have hr := second_residual_norm_power_bound p hp _ _ hE Z g theta eta hZ hG hD
      have hb := show (Ideal.absNorm (actualSecondChild p u v x).1.q0 : ℝ) ≤ Z ^ (ell + eta) by
          change Ideal.absNorm (Ideal.span {(b0Label p x.cube.support
            (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)}) ≤ Z ^ (ell + eta)
          rw [←eisEmbedding_norm_sq_eq_absNorm_span]
          exact (cube_label_norm_bounds p hp _ _ _ _ _ x.cube.support_pos (Z ^ (ell + eta)) ((Real.rpow_pos_of_pos hZ _).le) h1 h2).2.1
      apply (show ‖ConcreteTraceCRT.eisEmbedding (actualSecondInheritedRadicalPuncture m (actualSecondChild p u v x).1)‖^2 ≤ (Ideal.absNorm (Ideal.span {m} : Ideal Eis).radical : ℝ) * Ideal.absNorm x.quotient * (Ideal.absNorm (actualSecondChild p u v x).1.q0 : ℝ) * primeProductNorm p (x.second.sourceCommon\x.second.divisor) by
          apply (show ‖ConcreteTraceCRT.eisEmbedding (actualSecondRadicalPuncture (m * OAI.ConcretePrimeRowBridge.idealGenerator x.quotient) (actualSecondChild p u v x).1)‖^2 ≤ (Ideal.absNorm (Ideal.span { m * OAI.ConcretePrimeRowBridge.idealGenerator x.quotient } : Ideal Eis).radical : ℝ) * (Ideal.absNorm (actualSecondChild p u v x).1.q0 : ℝ) * primeProductNorm p (x.second.sourceCommon\x.second.divisor) by
              rw [eisEmbedding_norm_sq_eq_absNorm_span]
              simp only [actualSecondRadicalPuncture,ConcretePrimeRowBridge.span_idealGenerator,show Ideal.span {actualSecondPuncture (m * OAI.ConcretePrimeRowBridge.idealGenerator x.quotient) (actualSecondChild p u v x).1} = Ideal.span { m * OAI.ConcretePrimeRowBridge.idealGenerator x.quotient } * Ideal.span { b0Label p x.cube.support (fun i => x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit } * sourceIdeal p (x.second.sourceCommon\x.second.divisor) by
                  rw [←actual_second_puncture_span p hp hpr x hE u v (m * OAI.ConcretePrimeRowBridge.idealGenerator x.quotient)]
                  simp only [←Ideal.span_singleton_mul_span_singleton,secondExpansionQuotient_of_subset p x.second hE,
                    secondMaskQuotient_span,sourceIdeal,FiniteGaussPhase.span_finset_prod]]
              have hn (S : Finset ι) : (Ideal.absNorm (sourceIdeal p S) : ℝ)=primeProductNorm p S := by
                simpa only [sourceIdeal,primeProductNorm,map_prod] using
                  (eisEmbedding_norm_sq_eq_absNorm_span (∏ i ∈ S,p i)).symm
              rw [←hn (x.second.sourceCommon\x.second.divisor)]
              exact radical_product_norm_le _ _ _ _ (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero hm (ConcretePrimeRowBridge.idealGenerator_ne_zero x.quotient ht0)))
                (Ideal.span_singleton_eq_bot.not.mpr (primeProduct_ne_zero p hp _ _))
                (sourceIdeal_ne_zero p hp _) Ideal.le_radical).trans
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by
                rw [←Ideal.span_singleton_mul_span_singleton,ConcretePrimeRowBridge.span_idealGenerator]
                simpa  using radical_product_norm_le (Ideal.span {m}) 1 1 x.quotient
                  (Ideal.span_singleton_eq_bot.not.mpr hm) one_ne_zero ht0 Ideal.le_radical) (Nat.cast_nonneg _)) (primeProductNorm_pos p hp _).le).trans
      calc
        _ ≤ Z^Q*Z^(t+eta) *Z^(ell+eta)*Z^(g-theta+2*eta) := by
          have hr0 := (primeProductNorm_pos p hp (x.second.sourceCommon\x.second.divisor)).le
          gcongr
        _ = Z^(Q+(t+eta) +(ell+eta)+(g-theta+2*eta)) := by
          rw [←Real.rpow_add hZ,←Real.rpow_add hZ,←Real.rpow_add hZ]
        _ = _ := by ring]
