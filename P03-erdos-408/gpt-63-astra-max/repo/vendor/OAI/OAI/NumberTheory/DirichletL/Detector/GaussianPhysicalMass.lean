module

public import OAI.NumberTheory.DirichletL.Detector.LowSlotWeights
public import OAI.NumberTheory.DirichletL.Detector.LowGramFixedCoefficient

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical
open ProbeCompleted ProbeRow CompletedGauss CubicEisenstein FourierBridge

lemma gaussianAnnulus_norm_le_one (y : ℝ) : ‖gaussianAnnulus y‖≤1 := by
  rw [gaussianAnnulus_norm]
  change Real.smoothTransition (2-y)-Real.smoothTransition (2-2*y)≤1
  linarith [Real.smoothTransition.le_one (2-y),Real.smoothTransition.nonneg (2-2*y)]

lemma gaussianAnnulus_scaled_square (N T : ℝ) (hN : 0<N) (hT : 0<T) :
    N^2*‖gaussianAnnulus <| N/T‖≤4*T^2 := by
  by_cases hz : gaussianAnnulus (N/T)=0
  · rw [hz,norm_zero,mul_zero]
    positivity
  have hn' := div_lt_iff₀ hT |>.mp <| by
    by_contra hh
    exact hz <| gaussianAnnulus_large _ <| le_of_not_gt hh
  exact le_trans (mul_le_of_le_one_right (sq_nonneg _) <| gaussianAnnulus_norm_le_one _) <| by nlinarith

section
variable (S : EisIdeals) (D : EisIdeal) (Ψ : Eis→*ℂ) (hΨ : ∀n,‖Ψ n‖≤1) (T t : ℝ) (hT : 0<T) (I J : EisIdeal)
include hT

lemma gaussianFixedWindow_spectral_identity (hI : I≠0) (hJ : J≠0) :
    correctedSummand S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T I J=
      spectralSummand S D Ψ 2 I J*
        (((𝒩 I*𝒩 J^3:ℝ):ℂ)^2*
          (gaussianAnnulus (𝒩 I*𝒩 J^3/T)*
            logPhase t (Real.log <| 𝒩 I*𝒩 J^3/T))) := by
  have hi : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hj : (0:ℝ)<Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ
  have hic : (Ideal.absNorm I:ℂ)≠0 := by exact_mod_cast hi.ne'
  have hjc : (Ideal.absNorm J:ℂ)≠0 := by exact_mod_cast hj.ne'
  unfold correctedSummand markedSummand CompletedGauss.summand spectralSummand fullIdealWeight
  rw [gaussianFixedWindow_Vstar_twist t _ <| div_pos (mul_pos hi <| pow_pos hj 3) hT]
  simp only [ite_eq_right hI,ite_eq_right hJ]
  norm_num only [show (3:ℂ)*2=6 by norm_num,Complex.cpow_neg,Complex.cpow_ofNat]
  push_cast
  field_simp

include hΨ in
lemma gaussianFixedWindow_summand_crude :
    ‖correctedSummand S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T I J‖≤
      4*T^2*rowMajorant 2 (I,J) := by
  by_cases hI : I=0
  · subst I
    simp only [correctedSummand,markedSummand,summand_zero_left,mul_zero,norm_zero]
    unfold rowMajorant
    positivity
  by_cases hJ : J=0
  · subst J
    simp only [correctedSummand,markedSummand,summand_zero_right,mul_zero,norm_zero]
    unfold rowMajorant
    positivity
  have hi : (0:ℝ)<Ideal.absNorm I := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hI
  have hj : (0:ℝ)<Ideal.absNorm J := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hJ
  have hN := mul_pos hi <| pow_pos hj 3
  rw [gaussianFixedWindow_spectral_identity S D Ψ T t hT I J hI hJ,
    norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,
    norm_mul,logPhase_norm,mul_one]
  have hs : ‖spectralSummand S D Ψ 2 I J‖≤rowMajorant 2 (I,J) := by
    simpa only [Complex.ofReal_ofNat,Complex.ofReal_zero,zero_mul,add_zero] using
      spectralSummand_vertical_bound S D Ψ hΨ 2 0 (I,J)
  exact mul_le_mul hs (gaussianAnnulus_scaled_square _ T hN hT) (by positivity) (by unfold rowMajorant;positivity) |>.trans_eq <| by ring

end

theorem gaussianFixedWindow_completed_crude :
    ∃C : ℝ,0<C ∧ ∀S : EisIdeals,∀D : EisIdeal,∀Ψ : Eis→*ℂ,
      (∀n,‖Ψ n‖≤1)→∀T t : ℝ,0<T→
      ‖correctedCompletedT S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T‖≤C*T^2 := by
  let M := ∑'p : EisIdeal×EisIdeal,rowMajorant 2 p
  have hM : 0≤M := tsum_nonneg fun p=>by unfold rowMajorant;positivity
  refine ⟨4*M+1,by positivity,?_⟩
  intro S D Ψ hΨ T t hT
  have hs := correctedSummand_summable S D Ψ _ (gaussianFixedWindow_twist_compact t) T hT
  change ‖∑'p : EisIdeal×EisIdeal,correctedSummand S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T p.1 p.2‖≤_
  calc
    _ ≤ ∑'p : EisIdeal×EisIdeal,4*T^2*rowMajorant 2 p :=
      le_trans (norm_tsum_le_tsum_norm hs.norm) <| hs.norm.tsum_le_tsum
      (fun p=>gaussianFixedWindow_summand_crude S D Ψ hΨ T t hT p.1 p.2)
      <| rowMajorant_summable 2 (by norm_num) |>.mul_left <| 4*T^2
    _ = 4*M*T^2 := by rw [tsum_mul_left];ring
  nlinarith [sq_nonneg T]

open MeasureTheory

section
variable {α ι : Type*} [Fintype ι] (F : Finset α) (a : α→ℂ)

def gaussianCompletedFamilyIntegral (S : EisIdeals) (D : α→EisIdeal) (Ψ : α→Eis→*ℂ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (T Z : ℝ) : ℂ :=
  ∫t : ℝ,(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
    (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
    (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*gaussianJointDensity V hV (T/Z) t

section
variable (W : ι→ℝ→ℂ) (q : α→ι→ℝ)

def gaussianCompletedFamilyMass : ℝ :=
  ∑k∈F,‖a k‖*∏i,‖W i <| q k i‖

lemma gaussianCompletedFamilyMass_nonneg :
    0≤gaussianCompletedFamilyMass F a W q := by
  unfold gaussianCompletedFamilyMass
  positivity

end

lemma gaussianCompletedFamily_integrable (S : EisIdeals) (D : α→EisIdeal) (Ψ : α→Eis→*ℂ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (T Z : ℝ) (hT : 0<T) :
    Integrable fun t : ℝ=>(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
      (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*gaussianJointDensity V hV (T/Z) t := by
  simpa only [Finset.sum_mul,mul_assoc] using (integrable_finsetSum F fun k _=>gaussian_selected_completed_integrable W (q k)
    (gaussianJointDensity V hV <| T/Z) S (D k) (Ψ k) T hT |>.const_mul <| a k)

end

theorem gaussianCompletedFamily_crude :
    ∃C : ℝ,0<C ∧ ∀{α ι : Type*} [Fintype ι],∀F : Finset α,∀a : α→ℂ,
      ∀S : EisIdeals,∀D : α→EisIdeal,∀Ψ : α→Eis→*ℂ,
      (∀k∈F,∀n,‖Ψ k n‖≤1)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀V : 𝒮ℂ,∀hV : HasCompactSupport (V:ℝ→ℂ),∀T Z : ℝ,0<T→
      ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV T Z‖≤
        C*T^2*gaussianCompletedFamilyMass F a W q*gaussianJointMoment V hV 0 (T/Z) := by
  obtain ⟨C,hC,hb⟩ := gaussianFixedWindow_completed_crude
  refine ⟨C,hC,?_⟩
  intro α ι _ F a S D Ψ hΨ W q V hV T Z hT
  have hf := gaussianCompletedFamily_integrable F a S D Ψ W q V hV T Z hT
  have hp (t : ℝ) :
      ‖(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
        (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*gaussianJointDensity V hV (T/Z) t‖≤
      C*T^2*gaussianCompletedFamilyMass F a W q*‖gaussianJointDensity V hV (T/Z) t‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ <| norm_nonneg _
    calc
      _ ≤ ∑k∈F,‖a k‖*(C*T^2)*(∏i,‖W i <| q k i‖) :=
        le_trans (norm_sum_le _ _) <| by
        apply Finset.sum_le_sum
        intro k hk
        simp only [norm_mul,norm_prod,logPhase_norm,mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb S (D k) (Ψ k) (hΨ k hk) T t hT) <| norm_nonneg _)
          <| Finset.prod_nonneg fun _ _=>norm_nonneg _
      _ = _ := by unfold gaussianCompletedFamilyMass;rw [Finset.mul_sum];congr 1;funext k;ring
  exact le_trans
    (norm_integral_le_integral_norm _)
    <| le_of_le_of_eq
      (integral_mono hf.norm (gaussianJointDensity V hV (T/Z) |>.integrable.norm.const_mul _) hp)
      <| by simp only [integral_const_mul,gaussianJointMoment,pow_zero,one_mul]

theorem gaussianCompletedFamily_remote (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (N : ℕ) :
    ∃C : ℝ,0<C ∧ ∀{α ι : Type*} [Fintype ι],∀F : Finset α,∀a : α→ℂ,
      ∀S : EisIdeals,∀D : α→EisIdeal,∀Ψ : α→Eis→*ℂ,
      (∀k∈F,∀n,‖Ψ k n‖≤1)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀Z A : ℝ,0<Z→1≤A→
      Summable (fun j : ℕ=>if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0) ∧
      (∑'j : ℕ,if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0)≤
          C*gaussianCompletedFamilyMass F a W q*Z^2/A^N := by
  obtain ⟨Cr,hCr,hr⟩ := gaussianCompletedFamily_crude
  obtain ⟨Cg,hCg,hg⟩ := gaussianRemoteMoment_summed V hV 0 N 2 <| by norm_num
  refine ⟨Cr*Cg,by positivity,?_⟩
  intro α ι _ F a S D Ψ hΨ W q Z A hZ hA
  obtain ⟨hs,ht⟩ := hg Z A hZ hA
  let M := gaussianCompletedFamilyMass F a W q
  have hM := gaussianCompletedFamilyMass_nonneg F a W q
  have hb (j : ℕ) :
      (if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0)≤
      Cr*M*gaussianRemoteMoment V hV 0 2 Z A j := by
    unfold gaussianRemoteMoment
    split_ifs
    · simpa only [M,Real.rpow_two,mul_assoc,mul_comm,mul_left_comm] using
        hr F a S D Ψ hΨ W q V hV ((2:ℝ)^j) Z <| by positivity
    · simp
  have hnon (j : ℕ) : 0≤(if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
      ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0) := by split_ifs <;> positivity
  have hsum := Summable.of_nonneg_of_le hnon hb <| hs.mul_left <| Cr*M
  refine ⟨hsum,?_⟩
  exact le_trans
    (le_of_le_of_eq (hsum.tsum_le_tsum hb <| hs.mul_left <| Cr*M) tsum_mul_left)
    <| le_of_le_of_eq (mul_le_mul_of_nonneg_left ht <| mul_nonneg hCr.le hM) <| by simp <;> ring

section
variable {α ι : Type*} [Fintype ι]

def gaussianPhysicalFamilyIntegral
    (η : HeckeFamily.Character) (C : CalibrationData) (W0 W1 : ℝ→ℂ)
    (F : Finset α) (a : α→ℂ) (D : α→EisIdeal) (X Y : α→ℝ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (T Z : ℝ) : ℂ :=
  ∫t : ℝ,(∑k∈F,a k*
    (∑'r : PhysicalRowIndex,physicalRowWeight C W0 W1 (X k) (Y k) r*
      correctedCompletedT C.excluded (D k) (physicalRowMonoid η C r)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) T)*
    (∏i,W i (q k i)*logPhase (-t) (Real.log <| q k i)))*gaussianJointDensity V hV (T/Z) t

section
variable (C : CalibrationData) (W0 W1 : ℝ→ℂ) (F : Finset α) (a : α→ℂ) (X Y : α→ℝ) (W : ι→ℝ→ℂ)
  (q : α→ι→ℝ)

def gaussianPhysicalFamilyMass : ℝ :=
  ∑k∈F,‖a k‖*(∏i,‖W i <| q k i‖)*∑'r : PhysicalRowIndex,‖physicalRowWeight C W0 W1 (X k) (Y k) r‖

lemma gaussianPhysicalFamily_mass_eq (R : Finset PhysicalRowIndex)
    (hR : ∀k∈F,∀r∉R,physicalRowWeight C W0 W1 (X k) (Y k) r=0) :
    gaussianCompletedFamilyMass (F×ˢR)
      (fun p=>a p.1*physicalRowWeight C W0 W1 (X p.1) (Y p.1) p.2) W (q ·.1)=
      gaussianPhysicalFamilyMass C W0 W1 F a X Y W q := by
  unfold gaussianCompletedFamilyMass gaussianPhysicalFamilyMass
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [tsum_eq_sum (s:=R) fun r hr=>by simp [*],Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [norm_mul]
  ring

end

lemma gaussianPhysicalFamily_integral_eq
    (η : HeckeFamily.Character) (C : CalibrationData) (W0 W1 : ℝ→ℂ)
    (F : Finset α) (a : α→ℂ) (D : α→EisIdeal) (X Y : α→ℝ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (T Z : ℝ) (R : Finset PhysicalRowIndex)
    (hR : ∀k∈F,∀r∉R,physicalRowWeight C W0 W1 (X k) (Y k) r=0) :
    gaussianPhysicalFamilyIntegral η C W0 W1 F a D X Y W q V hV T Z=
      gaussianCompletedFamilyIntegral (F×ˢR)
        (fun p=>a p.1*physicalRowWeight C W0 W1 (X p.1) (Y p.1) p.2)
        C.excluded (D ·.1) (physicalRowMonoid η C ·.2) W (q ·.1) V hV T Z := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  dsimp only
  congr 1
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [tsum_eq_sum (s:=R) fun r hr=>by simp [*],Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  ring

end

theorem gaussianPhysicalFamily_remote (V : 𝒮ℂ)
    (hV : HasCompactSupport (V:ℝ→ℂ)) (N : ℕ) :
    ∃C0 : ℝ,0<C0 ∧ ∀{α ι : Type*} [Fintype ι],
      ∀η : HeckeFamily.Character,∀C : CalibrationData,∀W0 W1 : ℝ→ℂ,
      HasCompactSupport W0→HasCompactSupport W1→
      ∀F : Finset α,∀a : α→ℂ,∀D : α→EisIdeal,∀X Y : α→ℝ,
      (∀k∈F,0<X k)→(∀k∈F,0<Y k)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀Z A : ℝ,0<Z→1≤A→
      Summable (fun j : ℕ=>if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianPhysicalFamilyIntegral η C W0 W1 F a D X Y W q V hV ((2:ℝ)^j) Z‖ else 0) ∧
      (∑'j : ℕ,if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianPhysicalFamilyIntegral η C W0 W1 F a D X Y W q V hV ((2:ℝ)^j) Z‖ else 0)≤
          C0*gaussianPhysicalFamilyMass C W0 W1 F a X Y W q*Z^2/A^N := by
  obtain ⟨C0,hC0,hb⟩ := gaussianCompletedFamily_remote V hV N
  refine ⟨C0,hC0,?_⟩
  intro α ι _ η C W0 W1 hW0 hW1 F a D X Y hX hY W q Z A hZ hA
  obtain ⟨R,hR⟩ := physicalRows_common_finset C W0 W1 hW0 hW1 F X Y hX hY
  have hh := hb (F×ˢR) (fun p=>a p.1*physicalRowWeight C W0 W1 (X p.1) (Y p.1) p.2)
    C.excluded (D ·.1) (physicalRowMonoid η C ·.2)
    (fun p _=>physicalRowMonoid_norm η C p.2) W (q ·.1) Z A hZ hA
  rw [gaussianPhysicalFamily_mass_eq C W0 W1 F a X Y W q R hR] at hh
  simpa only [gaussianPhysicalFamily_integral_eq η C W0 W1 F a D X Y W q V hV _ Z R hR] using hh

open CanonicalQuadraticSieve CanonicalRowCompletion ConcreteTraceCRT

lemma calibration_elementNorm_ge_one (C : CalibrationData) : 1≤elementNorm C.generator := by
  unfold elementNorm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr
    <| Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero

lemma sexticGauss_norm_le (s : Eis) (hs : s≠0) (m : Eis) : ‖sexticGauss s hs m‖≤elementNorm s := by
  let := finite_quotient_span hs
  let : Fintype <| Eis⧸⟮s⟯ := Fintype.ofFinite _
  rw [sexticGauss,tsum_fintype]
  calc
    _ ≤ ∑_d : Eis⧸⟮s⟯,(1:ℝ) :=
      le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun d _=>by
      rw [norm_mul,quotientTrace s hs |>.norm_apply,mul_one]
      exact idealRowHom_norm _ _
    _ = _ := by simp [elementNorm,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]

section
variable (C : CalibrationData) (W0 W1 : ℝ→ℂ)

lemma physicalRowWeight_arithmetic_form (X Y : ℝ) (r : PhysicalRowIndex) :
    physicalRowWeight C W0 W1 X Y r=
      (Y:ℂ)⁻¹*W1 (𝒩 r.1.val/Y)*lowArithmeticCoefficient C r.1*
        (Real.sqrt <| elementNorm C.generator*𝒩 r.1.val*X:ℂ)⁻¹*
        C.residueMonoid r.2*(Real.sqrt <| Ideal.absNorm r.1.val:ℂ)⁻¹*
        sexticGauss (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) (-r.2)*
        W0 (elementNorm r.2/(elementNorm C.generator*𝒩 r.1.val*X)) := by
  unfold physicalRowWeight lowArithmeticCoefficient
  split_ifs <;> simp only [mul_zero,zero_mul]
  ring

lemma physicalRowWeight_crude_point (B0 B1 : ℝ) (hB0 : 0≤B0) (hB1 : 0≤B1)
    (hW0 : ∀x,‖W0 x‖≤B0) (hW1 : ∀x,‖W1 x‖≤B1)
    (X Y : ℝ) (hX : 1≤X) (hY : 0<Y) (r : PhysicalRowIndex) :
    ‖physicalRowWeight C W0 W1 X Y r‖≤B0*B1*‖C.tau‖⁻¹/Y := by
  have hq : (0:ℝ)<Ideal.absNorm r.1.val := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr r.1.property.1
  have hb := calibration_elementNorm_ge_one C
  have hscale :=
    physicalRowScale_pos C X (lt_of_lt_of_le zero_lt_one hX) r.1
  have hqscale : 𝒩 r.1.val≤elementNorm C.generator*𝒩 r.1.val*X := by
    have hbx : 1≤elementNorm C.generator*X := one_le_mul_of_one_le_of_one_le hb hX
    nlinarith
  have hrad : (Real.sqrt <| elementNorm C.generator*𝒩 r.1.val*X)⁻¹*
      (Real.sqrt 𝒩 r.1.val)⁻¹*𝒩 r.1.val≤1 := by
    have hspos : 0<Real.sqrt (elementNorm C.generator*𝒩 r.1.val*X)*
      Real.sqrt 𝒩 r.1.val := mul_pos (Real.sqrt_pos.mpr hscale) <| Real.sqrt_pos.mpr hq
    calc
      _ = 𝒩 r.1.val/(Real.sqrt (elementNorm C.generator*𝒩 r.1.val*X)*
        Real.sqrt 𝒩 r.1.val) := by simp only [div_eq_mul_inv,mul_inv_rev];ring
      _ ≤ 1 := div_le_one hspos |>.mpr <| by nlinarith [mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqscale) (Real.sqrt_nonneg 𝒩 r.1.val), Real.sq_sqrt hq.le]
  have hg := sexticGauss_norm_le (primaryGenerator r.1.val) (supported_primaryGenerator_ne_zero r.1.val r.1.property) <| -r.2
  have he := primaryGenerator_spec r.1.val (supported_primaryGenerator_ne_zero r.1.val r.1.property) |>.1
  unfold elementNorm at hg
  rw [he] at hg
  rw [physicalRowWeight_arithmetic_form]
  simp only [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hY,
    abs_of_nonneg <| Real.sqrt_nonneg _]
  calc
    _ ≤ Y⁻¹*B1*‖C.tau‖⁻¹*(Real.sqrt <| elementNorm C.generator*𝒩 r.1.val*X)⁻¹*
      1*(Real.sqrt 𝒩 r.1.val)⁻¹*𝒩 r.1.val*B0 := by
      gcongr
      · exact hW1 _
      · apply lowArithmeticCoefficient_norm
      · exact C.residueMonoid_norm_le_one r.2
      · exact hW0 _
    _ = B0*B1*‖C.tau‖⁻¹/Y*((Real.sqrt <| elementNorm C.generator*𝒩 r.1.val*X)⁻¹*
        (Real.sqrt 𝒩 r.1.val)⁻¹*𝒩 r.1.val) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hrad

end

lemma lowNumeratorRows_card (a b : ℝ) (ha : 0<a) (hb : 0<b) (Q : ℝ) (hQ : 1≤Q) :
    (lowNumeratorRows a b ha hb Q (lt_of_lt_of_le zero_lt_one hQ) |>.card:ℝ)≤256*max 1 b*Q := by
  have hscale : 1≤2*max 1 b*Q := by nlinarith [le_max_left 1 b]
  have hh := DescentFiberCost.finite_element_count_real (lowNumeratorRows a b ha hb Q <| lt_of_lt_of_le zero_lt_one hQ) _ hscale
    <| by
      intro m hm
      have hn := div_le_iff₀ (lt_of_lt_of_le zero_lt_one hQ) |>.mp (lowOuterCutoff_support a b ha hb <| lowNumeratorRows_mem a b ha hb Q (lt_of_lt_of_le zero_lt_one hQ) m |>.mp hm).2
      rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
      change elementNorm m≤2*max 1 b*Q
      exact hn.trans <| by gcongr;exact le_max_right _ _
  convert hh using 1 ; ring

lemma lowPhysicalScale_ge_one (C : CalibrationData) (X Y : ℝ) (hX : 1≤X) (hY : 1≤Y) :
    1≤lowPhysicalScale C X Y :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (calibration_elementNorm_ge_one C) hX) hY

lemma physicalRowWeight_source_rectangle (C : CalibrationData) (W0 W1 : ℝ→ℂ)
    (hW1c : HasCompactSupport W1) (a0 b0 a1 b1 : ℝ) (ha0 : 0<a0) (ha1 : 0<a1)
    (hW0 : Function.support W0⊆Set.Icc a0 b0) (hW1 : Function.support W1⊆Set.Icc a1 b1)
    (X Y : ℝ) (hX : 0<X) (hY : 0<Y) (r : PhysicalRowIndex)
    (hr : r∉(lowGaussColumns W1 hW1c Y hY) ×ˢ
      (lowNumeratorRows (a0*a1) (max 1 <| b0*b1) (mul_pos ha0 ha1)
        (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) (lowPhysicalScale C X Y)
        <| lowPhysicalScale_pos C X Y hX hY)) :
    physicalRowWeight C W0 W1 X Y r=0 := by
  by_cases hs : r.1∈lowGaussColumns W1 hW1c Y hY
  · have hm : r.2∉lowNumeratorRows (a0*a1) (max 1 <| b0*b1) (mul_pos ha0 ha1)
        (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) (lowPhysicalScale C X Y)
        (lowPhysicalScale_pos C X Y hX hY) := fun hm=>hr <| Finset.mem_product.mpr ⟨hs,hm⟩
    have hz : lowOuterCutoff (a0*a1) (max 1 <| b0*b1) (elementNorm r.2/lowPhysicalScale C X Y)=0 := by
      simpa only [lowNumeratorRows_mem,not_not] using hm
    rw [physicalRowWeight_insert_cutoff C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y hY r]
    change lowOuterCutoff _ _ (elementNorm r.2/lowPhysicalScale C X Y)*_=0
    rw [hz,zero_mul]
  · apply physicalRowWeight_outer_zero
    simpa only [lowGaussColumns_mem,not_not] using hs

theorem physicalRowWeight_source_mass (a0 b0 a1 b1 B0 B1 : ℝ)
    (ha0 : 0<a0) (ha1 : 0<a1) (hB0 : 0≤B0) (hB1 : 0≤B1) :
    ∃K : ℝ,0<K ∧ ∀S : EisIdeals,∀hS : ∀P∈S,P.IsMaximal,
      ∀W0 W1 : ℝ→ℂ,∀_hW1c : HasCompactSupport W1,
      Function.support W0⊆Set.Icc a0 b0 → Function.support W1⊆Set.Icc a1 b1 →
      (∀x,‖W0 x‖≤B0) → (∀x,‖W1 x‖≤B1) →
      ∀X Y : ℝ,1≤X → 1≤Y →
      (∑'r : PhysicalRowIndex,‖physicalRowWeight (calibrationForSet S hS) W0 W1 X Y r‖)≤
        K*lowPhysicalScale (calibrationForSet S hS) X Y := by
  let K := 32768*max 1 b1*max 1 (b0*b1)*B0*B1+1
  refine ⟨K,by positivity,?_⟩
  intro S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 X Y hX hY
  let C := calibrationForSet S hS
  have hx := lt_of_lt_of_le zero_lt_one hX
  have hy := lt_of_lt_of_le zero_lt_one hY
  let Q := lowPhysicalScale C X Y
  have hQ := lowPhysicalScale_ge_one C X Y hX hY
  let F := lowGaussColumns W1 hW1c Y hy
  let R := lowNumeratorRows (a0*a1) (max 1 <| b0*b1) (mul_pos ha0 ha1)
    (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) Q <| lowPhysicalScale_pos C X Y hx hy
  have hzero (r : PhysicalRowIndex) (hr : r∉F×ˢR) : ‖physicalRowWeight C W0 W1 X Y r‖=0 := by
    rw [physicalRowWeight_source_rectangle C W0 W1 hW1c a0 b0 a1 b1 ha0 ha1 hW0 hW1 X Y hx hy r hr,norm_zero]
  have hpoint (r : PhysicalRowIndex) : ‖physicalRowWeight C W0 W1 X Y r‖≤B0*B1/Y := by
    simpa only [C,calibrationForSet_tau_norm,inv_one,mul_one] using (physicalRowWeight_crude_point C W0 W1 B0 B1 hB0 hB1 hWB0 hWB1 X Y hX hy r)
  have hF := lowGaussColumns_card W1 hW1c Y hY a1 b1 hW1
  have hR : (R.card:ℝ)≤256*max 1 (b0*b1)*Q := by
    simpa only [R,max_eq_right <| le_max_left 1 <| b0*b1] using lowNumeratorRows_card (a0*a1) (max 1 <| b0*b1) (mul_pos ha0 ha1)
      (lt_of_lt_of_le zero_lt_one <| le_max_left _ _) Q hQ
  rw [tsum_eq_sum (s:=F×ˢR) hzero]
  calc
    _ ≤ (F.card:ℝ)*(R.card:ℝ)*(B0*B1/Y) :=
      le_of_le_of_eq (Finset.sum_le_sum fun r _=>hpoint r) <| by simp
    _ ≤ 128*max 1 b1*Y*(256*max 1 (b0*b1)*Q)*(B0*B1/Y) := by gcongr
    _ = 32768*max 1 b1*max 1 (b0*b1)*B0*B1*Q := by field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [K];linarith) <| le_trans zero_le_one hQ

def gaussianPhysicalScaleMass {α ι : Type*} [Fintype ι]
    (C : CalibrationData) (F : Finset α) (a : α→ℂ) (X Y : α→ℝ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) : ℝ :=
  ∑k∈F,‖a k‖*(∏i,‖W i <| q k i‖)*lowPhysicalScale C (X k) (Y k)

variable (V : 𝒮ℂ) (hV : HasCompactSupport (V:ℝ→ℂ)) (N : ℕ) (a0 b0 a1 b1 B0 B1 : ℝ)
  (ha0 : 0<a0) (ha1 : 0<a1) (hB0 : 0≤B0) (hB1 : 0≤B1)
include ha0 ha1 hB0 hB1

theorem gaussianPhysicalFamily_mass_bound :
    ∃K : ℝ,0<K ∧ ∀{α ι : Type*} [Fintype ι],
      ∀S : EisIdeals,∀hS : ∀P∈S,P.IsMaximal,
      ∀W0 W1 : ℝ→ℂ,∀_hW1c : HasCompactSupport W1,
      Function.support W0⊆Set.Icc a0 b0 → Function.support W1⊆Set.Icc a1 b1 →
      (∀x,‖W0 x‖≤B0) → (∀x,‖W1 x‖≤B1) →
      ∀F : Finset α,∀a : α→ℂ,∀X Y : α→ℝ,
      (∀k∈F,1≤X k)→(∀k∈F,1≤Y k)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      gaussianPhysicalFamilyMass (calibrationForSet S hS) W0 W1 F a X Y W q≤
        K*gaussianPhysicalScaleMass (calibrationForSet S hS) F a X Y W q := by
  obtain ⟨K,hK,hb⟩ := physicalRowWeight_source_mass a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1
  refine ⟨K,hK,?_⟩
  intro α ι _ S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 F a X Y hX hY W q
  unfold gaussianPhysicalFamilyMass gaussianPhysicalScaleMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_left (hb S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 (X k) (Y k) (hX k hk) <| hY k hk) <| by positivity) <| by ring

theorem gaussianPhysicalFamily_remote_polynomial :
    ∃K : ℝ,0<K ∧ ∀{α ι : Type*} [Fintype ι],
      ∀η : HeckeFamily.Character,∀S : EisIdeals,∀hS : ∀P∈S,P.IsMaximal,
      ∀W0 W1 : ℝ→ℂ,HasCompactSupport W0→HasCompactSupport W1→
      Function.support W0⊆Set.Icc a0 b0 → Function.support W1⊆Set.Icc a1 b1 →
      (∀x,‖W0 x‖≤B0) → (∀x,‖W1 x‖≤B1) →
      ∀F : Finset α,∀a : α→ℂ,∀D : α→EisIdeal,∀X Y : α→ℝ,
      (∀k∈F,1≤X k)→(∀k∈F,1≤Y k)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀Z A : ℝ,0<Z→1≤A→
      Summable (fun j : ℕ=>if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianPhysicalFamilyIntegral η (calibrationForSet S hS) W0 W1 F a D X Y W q V hV ((2:ℝ)^j) Z‖ else 0) ∧
      (∑'j : ℕ,if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianPhysicalFamilyIntegral η (calibrationForSet S hS) W0 W1 F a D X Y W q V hV ((2:ℝ)^j) Z‖ else 0)≤
          K*gaussianPhysicalScaleMass (calibrationForSet S hS) F a X Y W q*Z^2/A^N := by
  obtain ⟨C0,hC0,hremote⟩ := gaussianPhysicalFamily_remote V hV N
  obtain ⟨C1,hC1,hmass⟩ := gaussianPhysicalFamily_mass_bound a0 b0 a1 b1 B0 B1 ha0 ha1 hB0 hB1
  refine ⟨C0*C1,mul_pos hC0 hC1,?_⟩
  intro α ι _ η S hS W0 W1 hW0c hW1c hW0 hW1 hWB0 hWB1 F a D X Y hX hY W q Z A hZ hA
  have hh := hremote η (calibrationForSet S hS) W0 W1 hW0c hW1c F a D X Y
    (fun k hk=>lt_of_lt_of_le zero_lt_one <| hX k hk) (fun k hk=>lt_of_lt_of_le zero_lt_one <| hY k hk) W q Z A hZ hA
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hm := hmass S hS W0 W1 hW1c hW0 hW1 hWB0 hWB1 F a X Y hX hY W q
  calc
    _ ≤ C0*(C1*gaussianPhysicalScaleMass (calibrationForSet S hS) F a X Y W q)*Z^2/A^N := by gcongr
    _ = _ := by ring

end OAI.SevenEighths.ProbePhysical
