module

public import OAI.NumberTheory.DirichletL.Detector.GaussianCrude
public import OAI.NumberTheory.DirichletL.Detector.GaussianTailBudget

@[expose] public noncomputable section

namespace OAI

open MeasureTheory FourierBridge

namespace SevenEighths.ProbePhysical

open ProbeCompleted

local notation "O" => ActualEisensteinCubic.O

local notation "Id" => Ideal O

section
variable {α ι : Type*} [Fintype ι] (F : Finset α) (a : α→ℂ)

def gaussianCompletedFamilyIntegral (S) (D : α→Id) (Ψ : α→O→*ℂ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) (V : SchwartzMap ℝ ℂ)
    (hV : HasCompactSupport V) (T Z)  :=
  ∫t : ℝ,(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
    (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
    ∏i,W i (q k i)*logPhase (-t) (Real.log (q k i)))*gaussianJointDensity V hV (T/Z) t

section
variable (W : ι→ℝ→ℂ) (q : α→ι→ℝ)

def gaussianCompletedFamilyMass  :=
  ∑k∈F,‖a k‖*∏i,‖W i (q k i)‖

lemma gaussianCompletedFamilyMass_nonneg :
    0≤gaussianCompletedFamilyMass F a W q := by
  unfold gaussianCompletedFamilyMass
  positivity

end

lemma gaussianCompletedFamily_integrable (S) (D : α→Id) (Ψ : α→O→*ℂ)
    (W : ι→ℝ→ℂ) (q : α→ι→ℝ) (V : SchwartzMap ℝ ℂ)
    (hV : HasCompactSupport V) (T Z) (hT : 0<T) :
    Integrable (fun t : ℝ=>(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
      (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
      ∏i,W i (q k i)*logPhase (-t) (Real.log (q k i)))*gaussianJointDensity V hV (T/Z) t) := by
  have hh := integrable_finsetSum F (fun k _=>(gaussian_selected_completed_integrable W (q k)
    (gaussianJointDensity V hV (T/Z)) S (D k) (Ψ k) T hT).const_mul (a k))
  simpa only [Finset.sum_mul,mul_assoc] using hh

end

theorem gaussianCompletedFamily_crude :
    ∃C : ℝ,0<C ∧ ∀{α ι : Type*} [Fintype ι],∀F : Finset α,∀a : α→ℂ,
      ∀S : Finset Id,∀D : α→Id,∀Ψ : α→O→*ℂ,
      (∀k∈F,∀n,‖Ψ k n‖≤1)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀V : SchwartzMap ℝ ℂ,∀hV : HasCompactSupport V,∀T Z : ℝ,0<T→
      ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV T Z‖≤
        C*T^2*gaussianCompletedFamilyMass F a W q*gaussianJointMoment V hV 0 (T/Z) := by
  obtain ⟨C,hC,hb⟩ := show ∃C : ℝ,0<C ∧ ∀S : Finset Id,∀D : Id,∀Ψ : O→*ℂ, (∀n,‖Ψ n‖≤1)→∀T t : ℝ,0<T→ ‖correctedCompletedT S D Ψ (CompletedHeight.normTwistedSource gaussianFixedWindow t) T‖≤C*T^2 by
      let M : ℝ := ∑'p : Id×Id,OAI.SevenEighths.ProbeRow.rowMajorant 2 p
      have hM : 0≤M := tsum_nonneg (fun p=>by unfold OAI.SevenEighths.ProbeRow.rowMajorant;positivity)
      refine ⟨4*M+1,by positivity,?_⟩
      intro S D Ψ hΨ T t hT
      have hs := show Summable (fun p : Ideal O × Ideal O => correctedSummand S D Ψ (OAI.CompletedHeight.normTwistedSource OAI.SevenEighths.ProbePhysical.gaussianFixedWindow t) T p.1 p.2) by
          apply summable_of_hasFiniteSupport
          apply (OAI.CompletedGauss.completedT_finite_support Ψ (OAI.CompletedHeight.normTwistedSource OAI.SevenEighths.ProbePhysical.gaussianFixedWindow t) (gaussianFixedWindow_twist_compact t) T hT).subset
          intro p hp
          exact fun hz => hp (by simp only [correctedSummand, markedSummand, hz, mul_zero])
      calc
        _ ≤ _ := norm_tsum_le_tsum_norm hs.norm
        _ ≤ _ := hs.norm.tsum_le_tsum
          (fun p=>gaussianFixedWindow_summand_crude S D Ψ hΨ T t hT p.1 p.2)
          ((OAI.SevenEighths.ProbeRow.rowMajorant_summable 2 (by norm_num)).mul_left (4*T^2))
        _ = 4*M *T^2 := by rw [tsum_mul_left];ring
        _ ≤ _ := by nlinarith
  refine ⟨C,hC,?_⟩
  intro α ι _ F a S D Ψ hΨ W q V hV T Z hT
  have hp (t : ℝ) :
      ‖(∑k∈F,a k*correctedCompletedT S (D k) (Ψ k)
        (CompletedHeight.normTwistedSource gaussianFixedWindow t) T*
        ∏i,W i (q k i)*logPhase (-t) (Real.log (q k i)))*gaussianJointDensity V hV (T/Z) t‖≤
      C*T^2*gaussianCompletedFamilyMass F a W q *‖gaussianJointDensity V hV (T/Z) t‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [norm_mul,norm_prod,logPhase_norm,mul_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hb S _ _ (hΨ k hk) T t hT) (norm_nonneg _))
          (Finset.prod_nonneg (fun _ _=>norm_nonneg _))
      _ = _ := by unfold gaussianCompletedFamilyMass;rw [Finset.mul_sum];grind
  calc
    _ ≤ _ :=
      norm_integral_le_integral_norm _
    _ ≤ _ :=
      integral_mono (gaussianCompletedFamily_integrable F a S D Ψ W q V hV T Z hT).norm ((gaussianJointDensity V hV (T/Z)).integrable.norm.const_mul _) hp
    _ = _ := by simp only [integral_const_mul,gaussianJointMoment,pow_zero,one_mul]

theorem gaussianCompletedFamily_remote (V : SchwartzMap ℝ ℂ)
    (hV : HasCompactSupport V) (N) :
    ∃C : ℝ,0<C ∧ ∀{α ι : Type*} [Fintype ι],∀F : Finset α,∀a : α→ℂ,
      ∀S : Finset Id,∀D : α→Id,∀Ψ : α→O→*ℂ,
      (∀k∈F,∀n,‖Ψ k n‖≤1)→∀W : ι→ℝ→ℂ,∀q : α→ι→ℝ,
      ∀Z A : ℝ,0<Z→1≤A→
      Summable (fun j : ℕ=>if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0) ∧
      (∑'j : ℕ,if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0)≤
          C*gaussianCompletedFamilyMass F a W q*Z^2/A^N := by
  obtain ⟨Cr,hCr,hr⟩ := gaussianCompletedFamily_crude
  obtain ⟨Cg,hCg,hg⟩ := gaussianRemoteMoment_summed V hV 0 N 2 (by norm_num)
  refine ⟨Cr*Cg,by positivity,?_⟩
  intro α ι _ F a S D Ψ hΨ W q Z A hZ hA
  obtain ⟨hs,ht⟩ := hg Z A hZ hA
  let M := gaussianCompletedFamilyMass F a W q
  have hM : 0≤M := gaussianCompletedFamilyMass_nonneg F a W q
  have hb (j : ℕ) :
      (if (2:ℝ)^j/Z≤A⁻¹ ∨ A≤(2:ℝ)^j/Z then
        ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV ((2:ℝ)^j) Z‖ else 0)≤
      Cr*M *gaussianRemoteMoment V hV 0 2 Z A j := by
    unfold gaussianRemoteMoment
    split_ifs
    · simpa only [M,Real.rpow_two,mul_assoc,mul_comm,mul_left_comm] using
        hr F a S D Ψ hΨ W q V hV _ Z (by positivity)
    · simp
  have hnon (j : ℕ) : 0≤ if 2^j/Z≤A⁻¹ ∨ A≤2^j/Z then
      ‖gaussianCompletedFamilyIntegral F a S D Ψ W q V hV (2^j) Z‖ else 0 := by positivity
  have hsum := Summable.of_nonneg_of_le hnon hb (hs.mul_left (Cr*M))
  refine ⟨hsum,?_⟩
  calc
    _ ≤ _ := hsum.tsum_le_tsum hb (hs.mul_left (Cr*M))
    _ = _ := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (mul_nonneg hCr.le hM)
    _ = _ := by rw [Real.rpow_two];ring
