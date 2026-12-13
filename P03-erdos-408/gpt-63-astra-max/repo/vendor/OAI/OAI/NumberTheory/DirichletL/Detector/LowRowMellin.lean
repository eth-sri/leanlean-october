module

public import OAI.NumberTheory.DirichletL.Detector.GaussianSlots
public import OAI.NumberTheory.DirichletL.Detector.Windows
public import OAI.NumberTheory.DirichletL.Detector.MellinPowers

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
open scoped Classical ContDiff Topology
open MeasureTheory FourierBridge CompletedGauss ProbeCompleted

section
variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ)

lemma correctedSummand_normTwisted (W : ℝ→ℂ) (T t : ℝ) (I J : EisIdeal) :
    correctedSummand S D Ψ (CompletedHeight.normTwistedSource W t) T I J=
      logPhase t (Real.log <| 𝒩 I*𝒩 J^3/T)*
        correctedSummand S D Ψ W T I J := by
  unfold correctedSummand markedSummand CompletedGauss.summand Vstar
    CompletedHeight.normTwistedSource
  ring

lemma correctedSummand_fixed_finite (T : ℝ) (hT : 0<T) :
    Function.support (fun p : EisIdeal×EisIdeal=>correctedSummand S D Ψ gaussianFixedWindow T p.1 p.2) |>.Finite := by
  apply completedT_finite_support Ψ gaussianFixedWindow gaussianFixedWindow_compact T hT |>.subset
  intro p hp hz
  exact hp <| by simp only [correctedSummand,markedSummand,hz,mul_zero]

end

section
variable {ι : Type*} [Fintype ι] (W : ι→ℝ→ℂ)

lemma gaussian_slot_integrable (q : ι→ℝ) (b : 𝒮ℂ) (x : ℝ) (c : ℂ) :
    Integrable fun t : ℝ=>logPhase t x*c*
      (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*b t := by
  have hh : Integrable fun t : ℝ=>b t*(logPhase t x*c*
      ∏i,W i (q i)*logPhase (-t) (Real.log <| q i)) := by
    apply b.integrable.mul_bdd (c:=‖c‖*∏i,‖W i <| q i‖)
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul <| logPhase_continuous_left x |>.mul_const c
      apply continuous_finsetProd
      intro i hi
      exact logPhase_continuous_left (Real.log <| q i) |>.comp continuous_neg |>.const_mul _
    · apply Filter.Eventually.of_forall
      intro t
      simp only [norm_mul,norm_prod,logPhase_norm,mul_one,one_mul,le_refl]
  simpa only [mul_comm (b _) _] using hh

lemma gaussian_selected_summand (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t)
    (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ) (Z : ℝ) (hZ : 0<Z) (j : ℕ)
    (q : ι→ℝ) (hq : ∀i,0<q i) (I J : EisIdeal) :
    (∏i,W i (q i))*correctedSummand S D Ψ
      (gaussianDyadicProfile (Z*∏i,q i) j) ((2:ℝ)^j) I J=
      ∫t : ℝ,correctedSummand S D Ψ
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j) I J*
        (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
  by_cases hI : I=0
  · subst I
    simp [correctedSummand,markedSummand,CompletedGauss.summand]
  by_cases hJ : J=0
  · subst J
    simp [correctedSummand,markedSummand,CompletedGauss.summand]
  have hi : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hj : (0:ℝ)<Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ
  have hT : (0:ℝ)<2^j := by positivity
  have hN := div_pos (mul_pos hi <| pow_pos hj 3) hT
  have hh := hsep ((2:ℝ)^j/Z) (div_pos hT hZ) _ hN q hq
  have he : (2:ℝ)^j/Z*(𝒩 I*𝒩 J^3/(2:ℝ)^j)/(∏i,q i)=
      (2:ℝ)^j*(𝒩 I*𝒩 J^3/(2:ℝ)^j)/(Z*∏i,q i) := by ring
  rw [he] at hh
  unfold correctedSummand markedSummand CompletedGauss.summand
  rw [gaussianDyadicProfile_Vstar _ _ _ hN]
  let c := completedCorrection I J*completedMask S D I J*
    (columnWeight Ψ I/(Real.sqrt <| Ideal.absNorm I:ℂ))*cubeWeight Ψ J
  calc
    _ = c*(gaussianAnnulus (𝒩 I*𝒩 J^3/(2:ℝ)^j)*
      (∏i,W i (q i))*gaussianMellinProfile
        ((2:ℝ)^j*(𝒩 I*𝒩 J^3/(2:ℝ)^j)/(Z*∏i,q i))) := by ring
    _ = c*∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t)
      (𝒩 I*𝒩 J^3/(2:ℝ)^j)*
        (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by rw [hh]
    _ = _ := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      ring

end

lemma correctedSummand_gaussian_factor (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ)
    (Z : ℝ) (j : ℕ) (I J : EisIdeal) :
    correctedSummand S D Ψ (gaussianDyadicProfile Z j) ((2:ℝ)^j) I J=
      gaussianMellinProfile ((2:ℝ)^j/Z*(𝒩 I*𝒩 J^3/(2:ℝ)^j))*
        correctedSummand S D Ψ gaussianFixedWindow ((2:ℝ)^j) I J := by
  rw [gaussianDyadicProfile_factor]
  unfold correctedSummand markedSummand CompletedGauss.summand Vstar
  ring

section
variable {ι : Type*} [Fintype ι] (W : ι→ℝ→ℂ)

lemma gaussian_selected_completed_integrable (q : ι→ℝ) (b : 𝒮ℂ)
    (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ) (T : ℝ) (hT : 0<T) :
    Integrable fun t : ℝ=>correctedCompletedT S D Ψ
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
      (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*b t := by
  let hf := correctedSummand_fixed_finite S D Ψ T hT
  have hz (p : EisIdeal×EisIdeal) (hp : p∉hf.toFinset) :
      correctedSummand S D Ψ gaussianFixedWindow T p.1 p.2=0 := by
    simpa only [Set.Finite.mem_toFinset,Function.mem_support,not_not] using hp
  have hr (t : ℝ) : correctedCompletedT S D Ψ
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T=
      ∑p∈hf.toFinset,correctedSummand S D Ψ
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) T p.1 p.2 := tsum_eq_sum fun p hp=>by rw [correctedSummand_normTwisted,hz p hp,mul_zero]
  simp_rw [hr,Finset.sum_mul]
  apply integrable_finsetSum
  intro p hp
  simp_rw [correctedSummand_normTwisted]
  apply gaussian_slot_integrable

theorem gaussian_selected_completed (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t)
    (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ) (Z : ℝ) (hZ : 0<Z) (j : ℕ)
    (q : ι→ℝ) (hq : ∀i,0<q i) :
    (∏i,W i (q i))*correctedCompletedT S D Ψ
      (gaussianDyadicProfile (Z*∏i,q i) j) ((2:ℝ)^j)=
      ∫t : ℝ,correctedCompletedT S D Ψ
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
        (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
  let hf := correctedSummand_fixed_finite S D Ψ ((2:ℝ)^j) <| by positivity
  have hz (p : EisIdeal×EisIdeal) (hp : p∉hf.toFinset) :
      correctedSummand S D Ψ gaussianFixedWindow ((2:ℝ)^j) p.1 p.2=0 := by
    simpa only [Set.Finite.mem_toFinset,Function.mem_support,not_not] using hp
  have hl : correctedCompletedT S D Ψ (gaussianDyadicProfile (Z*∏i,q i) j) ((2:ℝ)^j)=
      ∑p∈hf.toFinset,correctedSummand S D Ψ (gaussianDyadicProfile (Z*∏i,q i) j) ((2:ℝ)^j) p.1 p.2 := tsum_eq_sum fun p hp=>by rw [correctedSummand_gaussian_factor,hz p hp,mul_zero]
  have hr (t : ℝ) : correctedCompletedT S D Ψ
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)=
      ∑p∈hf.toFinset,correctedSummand S D Ψ
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j) p.1 p.2 := tsum_eq_sum fun p hp=>by rw [correctedSummand_normTwisted,hz p hp,mul_zero]
  have hi (p : EisIdeal×EisIdeal) : Integrable fun t : ℝ=>
      correctedSummand S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j) p.1 p.2*
        (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
    simp_rw [correctedSummand_normTwisted]
    exact gaussian_slot_integrable W q _ _ _
  rw [hl,Finset.mul_sum]
  simp_rw [hr,Finset.sum_mul]
  rw [integral_finsetSum _ fun p _=>hi p]
  apply Finset.sum_congr rfl
  intro p hp
  apply gaussian_selected_summand <;> assumption

end

lemma gaussian_selected_tuple_sum {ι α : Type*} [Fintype ι]
    (W : ι→ℝ→ℂ) (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t)
    (F : Finset α) (a : α→ℂ) (S : EisIdeals) (D : α→EisIdeal) (Ψ : α→Eis→*ℂ)
    (Z : ℝ) (hZ : 0<Z) (j : ℕ) (q : α→ι→ℝ) (hq : ∀k∈F,∀i,0<q k i) :
    (∑k∈F,a k*(∏i,W i (q k i))*correctedCompletedT S (D k) (Ψ k)
      (gaussianDyadicProfile (Z*∏i,q k i) j) ((2:ℝ)^j))=
      ∫t : ℝ,(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
        (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
  have hi (k : α) : Integrable fun t : ℝ=>a k*correctedCompletedT S (D k) (Ψ k)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
        (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
    simpa only [mul_assoc] using gaussian_selected_completed_integrable W (q k) _ S (D k) (Ψ k) _ (by positivity) |>.const_mul _
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _=>hi k]
  apply Finset.sum_congr rfl
  intro k hk
  calc
    _ = a k*((∏i,W i (q k i))*correctedCompletedT S (D k) (Ψ k)
      (gaussianDyadicProfile (Z*∏i,q k i) j) ((2:ℝ)^j)) := by ring
    _ = a k*∫t : ℝ,correctedCompletedT S (D k) (Ψ k)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
      (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i))*
        gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by rw [gaussian_selected_completed W V hV hsep S (D k) (Ψ k) Z hZ j (q k) <| hq k hk]
    _ = _ := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t=>by ring

lemma gaussian_selected_scale {ι : Type*} [Fintype ι]
    (Z : ℝ) (P Q : ι→ℝ) (hP : ∀i,0<P i) :
    (Z*∏i,P i)*(∏i,Q i/P i)=Z*∏i,Q i := by
  rw [Finset.prod_div_distrib]
  have hp : (∏i,P i)≠0 := ne_of_gt <| Finset.prod_pos fun i _=>hP i
  field_simp

lemma gaussianFixedWindow_twist_compact (t : ℝ) :
    HasCompactSupport <| CompletedHeight.normTwistedSource gaussianFixedWindow t := gaussianFixedWindow_compact.mul_left

lemma correctedGaussian_dyadic_summable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ)
    (hΨ : ∀n,‖Ψ n‖≤1) (Z : ℝ) (hZ : 0<Z) :
    Summable fun j : ℕ=>correctedCompletedT S D Ψ (gaussianDyadicProfile Z j) <| (2:ℝ)^j := by
  have hh := annular_reassembly_summable
    (fun p =>correctedSummand S D Ψ gaussianCompletedProfile Z p.1 p.2)
    (fun p : EisIdeal×EisIdeal=>𝒩 p.1*𝒩 p.2^3)
    (gaussian_correctedSummand_summable S D Ψ hΨ Z hZ)
    (fun p=>gaussian_correctedSummand_norm_ge_one S D Ψ Z p.1 p.2) |>.prod_symm.prod
  simpa only [correctedCompletedT,gaussian_dyadic_correctedSummand S D Ψ Z hZ,Prod.swap] using hh

theorem gaussian_selected_tuple_reassembly {ι α : Type*} [Fintype ι]
    (W : ι→ℝ→ℂ) (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ))
    (hsep : ∀R : ℝ,0<R→∀x : ℝ,0<x→∀q : ι→ℝ,(∀i,0<q i)→
      gaussianAnnulus x*(∏i,W i (q i))*gaussianMellinProfile (R*x/(∏i,q i))=
        ∫t : ℝ,Vstar (CompletedHeight.normTwistedSource gaussianFixedWindow t) x*
          (∏i,W i (q i)*logPhase (-t) (Real.log <| q i))*gaussianJointDensity V hV R t)
    (F : Finset α) (a : α→ℂ) (S : EisIdeals) (D : α→EisIdeal) (Ψ : α→Eis→*ℂ)
    (hΨ : ∀k∈F,∀n,‖Ψ k n‖≤1) (Z : ℝ) (hZ : 0<Z)
    (q : α→ι→ℝ) (hq : ∀k∈F,∀i,0<q k i) :
    (∑k∈F,a k*(∏i,W i (q k i))*correctedCompletedT S (D k) (Ψ k)
      gaussianCompletedProfile (Z*∏i,q k i))=
      ∑'j : ℕ,∫t : ℝ,(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) ((2:ℝ)^j)*
        (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*
          gaussianJointDensity V hV ((2:ℝ)^j/Z) t := by
  have hp (k : α) (hk : k∈F) : 0<Z*∏i,q k i :=
    mul_pos hZ <| Finset.prod_pos fun i _=>hq k hk i
  have hd (k : α) (hk : k∈F) : Summable fun j : ℕ=>a k*(∏i,W i (q k i))*
      correctedCompletedT S (D k) (Ψ k) (gaussianDyadicProfile (Z*∏i,q k i) j) ((2:ℝ)^j) :=
    correctedGaussian_dyadic_summable S (D k) (Ψ k) (hΨ k hk) _ (hp k hk) |>.mul_left _
  calc
    _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [correctedGaussian_eq_tsum_dyadic S (D k) (Ψ k) (hΨ k hk) _ <| hp k hk,tsum_mul_left]
    _ = _ :=
      Eq.trans (Summable.tsum_finsetSum hd).symm <| by
      apply tsum_congr
      intro j
      apply gaussian_selected_tuple_sum <;> assumption

open ProbeRow CanonicalQuadraticSieve

abbrev PhysicalRowIndex := {I : EisIdeal // Supported I}×Eis

def physicalRowMonoid (η : HeckeFamily.Character) (C : CalibrationData) (r : PhysicalRowIndex) : Eis→*ℂ :=
  rowCoefficient η C.Xi (primaryGenerator r.1.val)
    (supported_span_primaryGenerator_iff r.1.val |>.mpr r.1.property) r.2

def physicalRowWeight (C : CalibrationData) (W0 W1 : ℝ→ℂ) (X Y : ℝ) (r : PhysicalRowIndex) : ℂ :=
  if ∀P∈C.excluded,¬P∣r.1.val then
    let a := primaryGenerator r.1.val
    let ha := supported_primaryGenerator_ne_zero r.1.val r.1.property
    let q : ℝ := Ideal.absNorm r.1.val
    (Y:ℂ)⁻¹*W1 (q/Y)*CanonicalRowCompletion.idealRowHom C.generator r.1.val/
      (C.tau*C.residueMonoid a*(Real.sqrt <| elementNorm C.generator*q*X:ℂ))*
      C.residueMonoid r.2*(Real.sqrt q:ℂ)⁻¹*sexticGauss a ha (-r.2)*
        W0 (elementNorm r.2/(elementNorm C.generator*q*X))
  else 0

lemma physicalRowMonoid_norm (η : HeckeFamily.Character) (C : CalibrationData)
    (r : PhysicalRowIndex) (n : Eis) : ‖physicalRowMonoid η C r n‖≤1 :=
  rowCoefficient_norm_le_one η C.Xi C.Xi_norm_le_one _ _ r.2 n

section
variable (C : CalibrationData)

section
variable (W0 W1 : ℝ→ℂ) (X Y : ℝ) (r : PhysicalRowIndex)

lemma physicalRowWeight_outer_zero (h : W1 (𝒩 r.1.val/Y)=0) :
    physicalRowWeight C W0 W1 X Y r=0 := by
  unfold physicalRowWeight
  split_ifs <;> simp [h]

lemma physicalRowWeight_inner_zero
    (h : W0 (elementNorm r.2/(elementNorm C.generator*𝒩 r.1.val*X))=0) :
    physicalRowWeight C W0 W1 X Y r=0 := by
  unfold physicalRowWeight
  split_ifs <;> simp [h]

end

lemma physicalRowScale_pos (X : ℝ) (hX : 0<X)
    (s : {I : EisIdeal // Supported I}) : 0<elementNorm C.generator*𝒩 s.val*X := by
  have hc : 0<elementNorm C.generator := by
    unfold elementNorm
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero
  have hs : (0:ℝ)<Ideal.absNorm s.val := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr s.property.1
  positivity

variable (W0 W1 : ℝ→ℂ) (hW0 : HasCompactSupport W0) (hW1 : HasCompactSupport W1) (X Y : ℝ)
  (hX : 0<X) (hY : 0<Y)
include hW0 hW1 hX hY

theorem physicalRowWeight_finite_support :
    Function.support (physicalRowWeight C W0 W1 X Y) |>.Finite := by
  have ho := idealWindow_finite_support W1 hW1 Y hY |>.preimage
    (f:=fun s : {I : EisIdeal // Supported I}=>s.val) Subtype.val_injective.injOn
  apply Set.Finite.of_finite_fibers Prod.fst
  · apply ho.subset
    rintro s ⟨r,hr,rfl⟩
    exact fun hz=>hr <| physicalRowWeight_outer_zero C W0 W1 X Y r hz
  · intro s hs
    have hm := elementWindow_finite_support W0 hW0 _ <| physicalRowScale_pos C X hX s
    apply Set.finite_singleton s |>.prod hm |>.subset
    intro r hr
    have he : r.1=s := hr.2
    refine ⟨he,?_⟩
    intro hz
    apply hr.1
    apply physicalRowWeight_inner_zero C W0 W1 X Y r
    simpa only [he] using hz

lemma physicalRowWeight_mul_summable (F : PhysicalRowIndex→ℂ) :
    Summable fun r=>physicalRowWeight C W0 W1 X Y r*F r := by
  apply summable_of_hasFiniteSupport
  apply physicalRowWeight_finite_support C W0 W1 hW0 hW1 X Y hX hY |>.subset
  simp

end

section
variable (η : HeckeFamily.Character) (C : CalibrationData) (D : EisIdeal) (W0 W1 : ℝ→ℂ)
  (hW0 : HasCompactSupport W0) (hW1 : HasCompactSupport W1) (X Y Z : ℝ) (hX : 0<X) (hY : 0<Y)
include hW0 hW1 hX hY

theorem markedPhysicalProbe_eq_rows :
    markedPhysicalProbe η C D W0 W1 X Y Z=
      ∑'r : PhysicalRowIndex,physicalRowWeight C W0 W1 X Y r*
        verticalIntegral 4 (fun t=>(Z:ℂ)^t*Complex.exp (t^2)*spectralRow C.excluded D (physicalRowMonoid η C r) t) := by
  have hf := physicalRowWeight_mul_summable C W0 W1 hW0 hW1 X Y hX hY
    fun r=>verticalIntegral 4 fun t=>(Z:ℂ)^t*Complex.exp (t^2)*spectralRow C.excluded D (physicalRowMonoid η C r) t
  rw [hf.tsum_prod]
  unfold markedPhysicalProbe
  rw [←tsum_mul_left]
  apply tsum_congr
  intro s
  by_cases hc : ∀P∈C.excluded,¬P∣s.val
  · simp only [physicalRowWeight,physicalRowMonoid]
    simp only [ite_eq_left hc]
    rw [←tsum_mul_left,←tsum_mul_left]
    apply tsum_congr
    intro m
    ring
  · simp only [physicalRowWeight]
    simp [*]

theorem markedPhysicalProbe_eq_gaussian_rows (hZ : 0<Z) :
    markedPhysicalProbe η C D W0 W1 X Y Z=
      ∑'r : PhysicalRowIndex,physicalRowWeight C W0 W1 X Y r*
        correctedCompletedT C.excluded D (physicalRowMonoid η C r) gaussianCompletedProfile Z := by
  rw [markedPhysicalProbe_eq_rows η C D W0 W1 hW0 hW1 X Y Z hX hY]
  apply tsum_congr
  intro r
  rw [spectralRow_eq_gaussianCompleted _ _ _ (physicalRowMonoid_norm η C r) 4 (by norm_num) Z hZ]

end
open CanonicalRowCompletion RayFourExpansion

abbrev PhysicalRayElement := {s : Eis // Supported ⟮s⟯}
def physicalRay (s : Eis) : RayRing := Ideal.Quotient.mk ⟮(4:Eis)⟯ s

def physicalRayRepresentative (σ : RayRing) : PhysicalRayElement :=
  if h : ∃s : PhysicalRayElement,physicalRay s.val=σ then Classical.choose h
  else ⟨1,by
    simp [Supported,Ideal.span_singleton_one,←Ideal.one_eq_top]
    change (1:EisIdeal)≠0
    exact one_ne_zero⟩

lemma physicalRayRepresentative_spec (s : PhysicalRayElement) :
    physicalRay (physicalRayRepresentative <| physicalRay s.val).val=physicalRay s.val := by
  have hh : ∃r : PhysicalRayElement,physicalRay r.val=physicalRay s.val := ⟨s,rfl⟩
  simp only [physicalRayRepresentative,dite_eq_left hh]
  exact Classical.choose_spec hh

lemma rowCoefficient_congr_ray (η : HeckeFamily.Character) (Xi : Eis→*ℂ)
    (s r : PhysicalRayElement) (h : physicalRay s.val=physicalRay r.val) (m : Eis) :
    rowCoefficient η Xi s.val s.property m=rowCoefficient η Xi r.val r.property m := by
  apply MonoidHom.ext
  intro n
  rw [rowCoefficient_apply,rowCoefficient_apply]
  have he : sexticReciprocityPhase s.val n=sexticReciprocityPhase r.val n := by
    unfold sexticReciprocityPhase
    rw [QuadraticGaussRay.residue_eq_of_four_dvd_sub s.val r.val <| Ideal.mem_span_singleton.mp <| Ideal.Quotient.eq.mp h]
  rw [he]

def physicalRayRowMonoid (η : HeckeFamily.Character) (C : CalibrationData)
    (σ : RayRing) (m : Eis) : Eis→*ℂ :=
  rowCoefficient η C.Xi (physicalRayRepresentative σ).val (physicalRayRepresentative σ).property m

def physicalIdealRay (s : {I : EisIdeal // Supported I}) : RayRing := physicalRay <| primaryGenerator s.val

variable (η : HeckeFamily.Character)

lemma physicalRowMonoid_eq_ray (C : CalibrationData) (r : PhysicalRowIndex) :
    physicalRowMonoid η C r=physicalRayRowMonoid η C (physicalIdealRay r.1) r.2 := by
  let s : PhysicalRayElement :=
    ⟨primaryGenerator r.1.val,supported_span_primaryGenerator_iff r.1.val |>.mpr r.1.property⟩
  exact rowCoefficient_congr_ray η C.Xi s (physicalRayRepresentative <| physicalRay s.val)
    (physicalRayRepresentative_spec s).symm r.2

variable (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)

def physicalRayPeriodicBase (σ : RayRing) (χ : RayCharacter) : Eis→*ℂ :=
  lowPeriodicBase η (calibrationForSet S hS) (calibrationForSet S hS).generator
    (calibrationLowData S hS) (physicalRayRepresentative σ).val
      (physicalRayRepresentative σ).property χ

theorem physicalRayRow_eq_periodic_inverse (hbad : fixedBadPrimes⊆S)
    (σ : RayRing) (m : Eis) (D : EisIdeal) (W : ℝ→ℂ) (hW : HasCompactSupport W)
    (T : ℝ) (hT : 0<T) :
    correctedCompletedT S D (physicalRayRowMonoid η (calibrationForSet S hS) σ m) W T=
      ∑χ : RayCharacter,correctionCoeff χ*
        InverseMoment.markedCompletedT
          (rowTwist (physicalRayPeriodicBase η S hS σ χ) (calibrationForSet S hS).generator 1 m)
          W T (if D∣· then (1:ℂ) else 0) :=
  correctedPhysicalRow_eq_periodic_inverse η S hS hbad
    (physicalRayRepresentative σ).val (physicalRayRepresentative σ).property m D W hW T hT
      <| calibrationLowData S hS

end

section
open scoped Classical ContDiff

def lowOuterCutoff (a b x : ℝ) : ℂ :=
  (Real.smoothTransition <| 2*x/a-1:ℂ)*(Real.smoothTransition <| 2-x/b:ℂ)

section
variable (a b : ℝ)

lemma lowOuterCutoff_small (ha : 0<a) (x : ℝ) (hx : x≤a/2) :
    lowOuterCutoff a b x=0 := by
  have h : 2*x/a-1≤0 := by
    have hh : 2*x/a≤1 := div_le_iff₀ ha |>.mpr <| by linarith
    linarith
  simp only [lowOuterCutoff,Real.smoothTransition.zero_of_nonpos h,Complex.ofReal_zero,zero_mul]

lemma lowOuterCutoff_large (hb : 0<b) (x : ℝ) (hx : 2*b≤x) :
    lowOuterCutoff a b x=0 := by
  have h : 2-x/b≤0 := by
    have hh : 2≤x/b := le_div_iff₀ hb |>.mpr hx
    linarith
  simp only [lowOuterCutoff,Real.smoothTransition.zero_of_nonpos h,Complex.ofReal_zero,mul_zero]

lemma lowOuterCutoff_one (ha : 0<a) (hb : 0<b) (x : ℝ) (hlo : a≤x) (hhi : x≤b) :
    lowOuterCutoff a b x=1 := by
  have hl : 1≤2*x/a-1 := by
    have hh : 2≤2*x/a := le_div_iff₀ ha |>.mpr <| by linarith
    linarith
  have hr : 1≤2-x/b := by
    have hh : x/b≤1 := div_le_iff₀ hb |>.mpr <| by simpa using hhi
    linarith
  simp only [lowOuterCutoff,Real.smoothTransition.one_of_one_le hl,
    Real.smoothTransition.one_of_one_le hr,Complex.ofReal_one,mul_one]

lemma lowOuterCutoff_smooth : ContDiff ℝ ∞ <| lowOuterCutoff a b := by
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp <| by fun_prop) |>.mul
    <| Complex.ofRealCLM.contDiff.comp <| Real.smoothTransition.contDiff.comp <| by fun_prop

variable (ha : 0<a) (hb : 0<b)
include ha hb

lemma lowOuterCutoff_support :
    Function.support (lowOuterCutoff a b)⊆Set.Icc (a/2) (2*b) := by
  intro x hx
  constructor
  · by_contra hh
    exact hx <| lowOuterCutoff_small a b ha x <| le_of_lt <| lt_of_not_ge hh
  · by_contra hh
    exact hx <| lowOuterCutoff_large a b hb x <| le_of_lt <| lt_of_not_ge hh

lemma lowOuterCutoff_compact :
    HasCompactSupport <| lowOuterCutoff a b :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc <| lowOuterCutoff_support a b ha hb

end

lemma physical_ratio_factor (B q X Y m : ℝ) (hq : 0<q) (hY : 0<Y) :
    m/(B*X*Y)=q/Y*(m/(B*q*X)) := by
  field_simp

variable (C : CalibrationData) (W0 W1 : ℝ→ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
  (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
include ha0 ha1 hW0 hW1

lemma physical_window_cutoff_one (B q X Y m : ℝ) (hq : 0<q) (hY : 0<Y)
    (h0 : W0 (m/(B*q*X))≠0) (h1 : W1 (q/Y)≠0) :
    lowOuterCutoff (a0*a1) (max 1 <| b0*b1) (m/(B*X*Y))=1 := by
  have h0b := hW0 h0
  have h1b := hW1 h1
  apply lowOuterCutoff_one _ _ (mul_pos ha0 ha1) <| lt_of_lt_of_le (by norm_num) <| le_max_left _ _
  · rw [physical_ratio_factor B q X Y m hq hY]
    simpa only [mul_comm] using (mul_le_mul h0b.1 h1b.1 ha1.le <| le_trans ha0.le h0b.1)
  · rw [physical_ratio_factor B q X Y m hq hY]
    have hh := mul_le_mul h0b.2 h1b.2 (le_trans ha1.le h1b.1) <| le_trans ha0.le <| h0b.1.trans h0b.2
    grind

theorem physicalRowWeight_insert_cutoff
    (X Y : ℝ) (hY : 0<Y) (r : PhysicalRowIndex) :
    physicalRowWeight C W0 W1 X Y r=
      lowOuterCutoff (a0*a1) (max 1 <| b0*b1) (elementNorm r.2/(elementNorm C.generator*X*Y))*
        physicalRowWeight C W0 W1 X Y r := by
  by_cases hz : physicalRowWeight C W0 W1 X Y r=0
  · simp only [hz,mul_zero]
  have h0 :=
    fun h=>hz <| physicalRowWeight_inner_zero C W0 W1 X Y r h
  have h1 :=
    fun h=>hz <| physicalRowWeight_outer_zero C W0 W1 X Y r h
  rw [physical_window_cutoff_one W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1
    (elementNorm C.generator) (Ideal.absNorm r.1.val) X Y (elementNorm r.2) (by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1) hY h0 h1,one_mul]

end

section
open scoped Classical ContDiff
open MeasureTheory CompletedGauss

lemma low_mellin_phase_norm (a v : ℝ) (ha : 0<a) :
    ‖(a:ℂ)^((v:ℂ)*Complex.I)‖=1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ha]
  simp

section
variable (W : ℝ→ℂ) (a0 b0 : ℝ) (ha0 : 0<a0) (hW : Function.support W⊆Set.Icc a0 b0)
  (hWs : ContDiff ℝ ∞ W) (a b : ℝ) (ha : 0<a) (hb : 0<b)
include ha0 hW hWs ha hb

lemma low_mellin_ratio_integrable :
    Integrable fun v : ℝ=>(a:ℂ)^(-((v:ℂ)*Complex.I))*(b:ℂ)^((v:ℂ)*Complex.I)*
      mellin W ((v:ℂ)*Complex.I) := by
  have hm : Integrable fun v : ℝ=>mellin W <| (v:ℂ)*Complex.I := by
    have hh := compactMellin_vertical_integrable W a0 b0 ha0 hW hWs 0
    change Integrable fun v : ℝ=>mellin W <| (0:ℂ)+v*Complex.I at hh
    simpa using hh
  have hc : Continuous fun v : ℝ=>(a:ℂ)^(-((v:ℂ)*Complex.I))*(b:ℂ)^((v:ℂ)*Complex.I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl <| Complex.ofReal_ne_zero.mpr ha.ne') |>.mul
      <| Continuous.const_cpow (by fun_prop) <| Or.inl <| Complex.ofReal_ne_zero.mpr hb.ne'
  have hp : ∀v : ℝ,‖(a:ℂ)^(-((v:ℂ)*Complex.I))*(b:ℂ)^((v:ℂ)*Complex.I)‖≤1 := by
    intro v
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ha,Complex.norm_cpow_eq_rpow_re_of_pos hb]
    simp
  simpa only [mul_comm] using hm.mul_bdd hc.aestronglyMeasurable <| Filter.Eventually.of_forall hp

lemma low_mellin_ratio :
    W (a/b)=(1/(2*Real.pi):ℂ)*∫v : ℝ,
      (a:ℂ)^(-((v:ℂ)*Complex.I))*(b:ℂ)^((v:ℂ)*Complex.I)*mellin W ((v:ℂ)*Complex.I) := by
  rw [compactMellin_inversion W a0 b0 ha0 hW hWs 0 _ <| div_pos ha hb]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  dsimp only
  rw [Complex.ofReal_zero,zero_add,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg ha.le hb.le]
  simp only [div_eq_mul_inv,←Complex.cpow_neg,neg_neg]

end

lemma low_sqrt_ratio (B q X Y : ℝ) (hB : 0<B) (hq : 0<q) (hX : 0<X) (hY : 0<Y) :
    (Real.sqrt <| B*q*X:ℂ)⁻¹=
      (Real.sqrt <| B*X*Y:ℂ)⁻¹*((q/Y:ℝ):ℂ)^(-(1/2:ℂ)) := by
  have hQ : 0<B*X*Y := by positivity
  rw [show B*q*X=B*X*Y*(q/Y) by field_simp,Real.sqrt_mul hQ.le,Complex.ofReal_mul,Complex.cpow_neg,ProbeEuler.cpow_half_eq_sqrt _ (div_pos hq hY).le]
  ring

theorem physical_radial_low_mellin (W : ℝ→ℂ) (a0 b0 : ℝ) (ha0 : 0<a0)
    (hW : Function.support W⊆Set.Icc a0 b0) (hWs : ContDiff ℝ ∞ W)
    (B q X Y m : ℝ) (hB : 0<B) (hq : 0<q) (hX : 0<X) (hY : 0<Y) (hm : 0<m) :
    (Real.sqrt <| B*q*X:ℂ)⁻¹*W (m/(B*q*X))=
      (Real.sqrt <| B*X*Y:ℂ)⁻¹*(1/(2*Real.pi):ℂ)*
        ∫v : ℝ,((m/(B*X*Y):ℝ):ℂ)^(-((v:ℂ)*Complex.I))*
          ((q/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)*mellin W ((v:ℂ)*Complex.I) := by
  have hQ : 0<B*X*Y := by positivity
  have ha := div_pos hm hQ
  have hb := div_pos hq hY
  have hbc := Complex.ofReal_ne_zero.mpr hb.ne'
  have he : m/(B*q*X)=m/(B*X*Y)/(q/Y) := by field_simp
  rw [he,low_mellin_ratio W a0 b0 ha0 hW hWs _ _ ha hb,low_sqrt_ratio B q X Y hB hq hX hY]
  simp_rw [Complex.cpow_add _ _ hbc]
  rw [show (fun v : ℝ=>((m/(B*X*Y):ℝ):ℂ)^(-((v:ℂ)*Complex.I))*
    (((q/Y:ℝ):ℂ)^(-(1/2:ℂ))*((q/Y:ℝ):ℂ)^((v:ℂ)*Complex.I))*mellin W ((v:ℂ)*Complex.I))=
    (fun v : ℝ=>((q/Y:ℝ):ℂ)^(-(1/2:ℂ))*
      (((m/(B*X*Y):ℝ):ℂ)^(-((v:ℂ)*Complex.I))*((q/Y:ℝ):ℂ)^((v:ℂ)*Complex.I)*mellin W ((v:ℂ)*Complex.I))) by funext v; ring,
    integral_const_mul]
  ring

end
open scoped Classical ContDiff
open MeasureTheory CompletedGauss CanonicalQuadraticSieve CanonicalRowCompletion

section
variable (C : CalibrationData)

def lowAdditiveCoefficient (W1 : ℝ→ℂ) (Y : ℝ)
    (s : {I : EisIdeal // Supported I}) (m : Eis) (v : ℝ) : ℂ :=
  if ∀P∈C.excluded,¬P∣s.val then
    let a := primaryGenerator s.val
    let ha := supported_primaryGenerator_ne_zero s.val s.property
    let q : ℝ := Ideal.absNorm s.val
    (Y:ℂ)⁻¹*W1 (q/Y)*idealRowHom C.generator s.val/(C.tau*C.residueMonoid a)*
      ((q/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)*(Real.sqrt q:ℂ)⁻¹*sexticGauss a ha (-m)
  else 0

def lowPhysicalScale (X Y : ℝ) : ℝ := elementNorm C.generator*X*Y

def lowRowMellinIntegrand (W0 W1 Ω : ℝ→ℂ)
    (X Y : ℝ) (r : PhysicalRowIndex) (v : ℝ) : ℂ :=
  mellin W0 ((v:ℂ)*Complex.I)*Ω (elementNorm r.2/lowPhysicalScale C X Y)*C.residueMonoid r.2*
    ((elementNorm r.2/lowPhysicalScale C X Y:ℝ):ℂ)^(-((v:ℂ)*Complex.I))*
      lowAdditiveCoefficient C W1 Y r.1 r.2 v

lemma calibration_elementNorm_pos : 0<elementNorm C.generator := by
  unfold elementNorm
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero

lemma lowPhysicalScale_pos (X Y : ℝ) (hX : 0<X) (hY : 0<Y) :
    0<lowPhysicalScale C X Y := mul_pos (mul_pos (calibration_elementNorm_pos C) hX) hY

lemma lowAdditiveCoefficient_outer_zero (W1 : ℝ→ℂ) (Y : ℝ)
    (s : {I : EisIdeal // Supported I}) (m : Eis) (v : ℝ) (h : W1 (𝒩 s.val/Y)=0) :
    lowAdditiveCoefficient C W1 Y s m v=0 := by
  unfold lowAdditiveCoefficient
  split_ifs <;> simp [h]

section
variable (W0 W1 Ω : ℝ→ℂ)

lemma lowRowMellinIntegrand_nonzero_form
    (X Y : ℝ) (hY : 0<Y) (r : PhysicalRowIndex) (v : ℝ)
    (hc : ∀P∈C.excluded,¬P∣r.1.val) :
    lowRowMellinIntegrand C W0 W1 Ω X Y r v=
      (Y:ℂ)⁻¹*W1 (𝒩 r.1.val/Y)*idealRowHom C.generator r.1.val/
        (C.tau*C.residueMonoid (primaryGenerator r.1.val))*
          ((𝒩 r.1.val/Y:ℝ):ℂ)^(-(1/2:ℂ))*
          (Real.sqrt <| Ideal.absNorm r.1.val:ℂ)⁻¹*
          sexticGauss (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2)*
          Ω (elementNorm r.2/lowPhysicalScale C X Y)*C.residueMonoid r.2*
        (((elementNorm r.2/lowPhysicalScale C X Y:ℝ):ℂ)^(-((v:ℂ)*Complex.I))*
          ((𝒩 r.1.val/Y:ℝ):ℂ)^((v:ℂ)*Complex.I)*mellin W0 ((v:ℂ)*Complex.I)) := by
  have hq : (0:ℝ)<Ideal.absNorm r.1.val := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1
  have hqc := Complex.ofReal_ne_zero.mpr (div_pos hq hY).ne'
  unfold lowRowMellinIntegrand lowAdditiveCoefficient
  rw [ite_eq_left hc]
  dsimp only
  rw [Complex.cpow_add _ _ hqc]
  ring

lemma lowRowMellinIntegrand_integrable
    (a0 b0 : ℝ) (ha0 : 0<a0) (hW0 : Function.support W0⊆Set.Icc a0 b0)
    (hWs : ContDiff ℝ ∞ W0) (hΩ : Ω 0=0) (X Y : ℝ) (hX : 0<X) (hY : 0<Y)
    (r : PhysicalRowIndex) : Integrable <| lowRowMellinIntegrand C W0 W1 Ω X Y r := by
  by_cases hm : r.2=0
  · rw [show lowRowMellinIntegrand C W0 W1 Ω X Y r=0 by
        funext v
        simp [lowRowMellinIntegrand,hm,elementNorm,hΩ]]
    simp
  by_cases hc : ∀P∈C.excluded,¬P∣r.1.val
  · have hq : (0:ℝ)<Ideal.absNorm r.1.val := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1
    have hmpos : 0<elementNorm r.2 := by
      unfold elementNorm
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hm
    change Integrable (lowRowMellinIntegrand C W0 W1 Ω X Y r ·)
    simp_rw [lowRowMellinIntegrand_nonzero_form C W0 W1 Ω X Y hY r _ hc]
    exact low_mellin_ratio_integrable W0 a0 b0 ha0 hW0 hWs _ _
      (div_pos hmpos <| lowPhysicalScale_pos C X Y hX hY) (div_pos hq hY) |>.const_mul _
  · rw [show lowRowMellinIntegrand C W0 W1 Ω X Y r=0 by
        funext v
        simp [lowRowMellinIntegrand,lowAdditiveCoefficient,hc]]
    simp

end

theorem physicalRowWeight_low_mellin (W0 W1 : ℝ→ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y : ℝ) (hX : 0<X) (hY : 0<Y) (r : PhysicalRowIndex) :
    physicalRowWeight C W0 W1 X Y r=
      (Real.sqrt <| lowPhysicalScale C X Y:ℂ)⁻¹*(1/(2*Real.pi):ℂ)*
        ∫v : ℝ,lowRowMellinIntegrand C W0 W1 (lowOuterCutoff (a0*a1) <| max 1 <| b0*b1) X Y r v := by
  let Ω := lowOuterCutoff (a0*a1) <| max 1 <| b0*b1
  have hΩ : Ω 0=0 := lowOuterCutoff_small _ _ (mul_pos ha0 ha1) 0 <| by positivity
  by_cases hm : r.2=0
  · simp [physicalRowWeight,lowRowMellinIntegrand,hm,elementNorm,show W0 0=0 by
        by_contra hh
        have hx := hW0 hh |>.1
        linarith,hΩ,Ω]
  by_cases hc : ∀P∈C.excluded,¬P∣r.1.val
  · have hq : (0:ℝ)<Ideal.absNorm r.1.val := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1
    have hmpos : 0<elementNorm r.2 := by
      unfold elementNorm
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hm
    rw [physicalRowWeight_insert_cutoff C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y hY r]
    unfold physicalRowWeight lowRowMellinIntegrand lowAdditiveCoefficient lowPhysicalScale
    dsimp only
    simp only [ite_eq_left hc]
    calc
      _ = Ω (elementNorm r.2/(elementNorm C.generator*X*Y))*(Y:ℂ)⁻¹*
        W1 (𝒩 r.1.val/Y)*idealRowHom C.generator r.1.val*
        (C.tau*C.residueMonoid (primaryGenerator r.1.val))⁻¹*C.residueMonoid r.2*
        (Real.sqrt <| Ideal.absNorm r.1.val:ℂ)⁻¹*
        sexticGauss (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2)*
        ((Real.sqrt <| elementNorm C.generator*𝒩 r.1.val*X:ℂ)⁻¹*
          W0 (elementNorm r.2/(elementNorm C.generator*𝒩 r.1.val*X))) := by ring
      _ = _ := by
        rw [physical_radial_low_mellin W0 a0 b0 ha0 hW0 hWs
          (elementNorm C.generator) (Ideal.absNorm r.1.val) X Y (elementNorm r.2)
          (calibration_elementNorm_pos C) hq hX hY hmpos]
        repeat rw [←integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v=>by ring
  · simp [physicalRowWeight,lowRowMellinIntegrand,lowAdditiveCoefficient,hc]

def lowArithmeticCoefficient (s : {I : EisIdeal // Supported I}) : ℂ :=
  if ∀P∈C.excluded,¬P∣s.val then
    idealRowHom C.generator s.val/(C.tau*C.residueMonoid (primaryGenerator s.val))
  else 0

lemma calibration_residue_inverse_norm (a : Eis) : ‖(C.residueMonoid a)⁻¹‖≤1 := by
  let := Ring.HasFiniteQuotients.finiteQuotient
    <| Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero
  let : Fintype <| Eis ⧸ ⟮C.generator⟯ := Fintype.ofFinite _
  change ‖(C.residue <| Ideal.Quotient.mk ⟮C.generator⟯ a)⁻¹‖≤1
  simpa only [MulChar.inv_apply_eq_inv'] using
    FiniteRayExpansion.norm_char_le_one C.residue⁻¹ <| Ideal.Quotient.mk ⟮C.generator⟯ a

lemma lowArithmeticCoefficient_norm (s : {I : EisIdeal // Supported I}) :
    ‖lowArithmeticCoefficient C s‖≤‖C.tau‖⁻¹ := by
  unfold lowArithmeticCoefficient
  split_ifs
  · simp only [div_eq_mul_inv,mul_inv_rev,norm_mul,norm_inv]
    have hi := calibration_residue_inverse_norm C <| primaryGenerator s.val
    rw [norm_inv] at hi
    simpa only [mul_assoc] using mul_le_of_le_one_left (inv_nonneg.mpr <| norm_nonneg C.tau) <| mul_le_of_le_one_left (inv_nonneg.mpr <| norm_nonneg _) (idealRowHom_norm C.generator s.val) |>.trans hi
  · simp

end

lemma lowArithmeticCoefficient_source_norm (S : EisIdeals) (hS : ∀P∈S,P.IsMaximal)
    (s : {I : EisIdeal // Supported I}) : ‖lowArithmeticCoefficient (calibrationForSet S hS) s‖≤1 := by
  simpa only [calibrationForSet_tau_norm,inv_one] using lowArithmeticCoefficient_norm (calibrationForSet S hS) s

lemma lowAdditiveCoefficient_eq (C : CalibrationData) (W1 : ℝ→ℂ) (Y : ℝ)
    (s : {I : EisIdeal // Supported I}) (m : Eis) (v : ℝ) :
    lowAdditiveCoefficient C W1 Y s m v=
      (Y:ℂ)⁻¹*W1 (𝒩 s.val/Y)*lowArithmeticCoefficient C s*
        ((𝒩 s.val/Y:ℝ):ℂ)^(-(1/2:ℂ)+(v:ℂ)*Complex.I)*
          (Real.sqrt <| Ideal.absNorm s.val:ℂ)⁻¹*
            sexticGauss (primaryGenerator s.val) (supported_primaryGenerator_ne_zero s.val s.property) (-m) := by
  unfold lowAdditiveCoefficient lowArithmeticCoefficient
  split_ifs <;> simp only [mul_zero,zero_mul]
  ring

end OAI.SevenEighths.ProbePhysical
