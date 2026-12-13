module
public import GeneralDirichletDifference
public import CenteredMixedTrace

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

/-- The three adjacent-moment terms in the reflected centered matrix. -/
def adjacentCenteredBudget (K : ℕ) (T L R : ℝ) : ℝ :=
  L*R^2+T*R^(2-1/(K:ℝ))+L*T^(1/(2*(K:ℝ)))*R^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))

lemma adjacentCenteredBudget_nonneg (K : ℕ) {T L R : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    0 ≤ adjacentCenteredBudget K T L R := by
  unfold adjacentCenteredBudget
  positivity

lemma adjacentCenteredBudget_first (K : ℕ) {T L R : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    L*R^2 ≤ adjacentCenteredBudget K T L R := by
  unfold adjacentCenteredBudget
  have : 0 ≤ T*R^(2-1/(K:ℝ)) := by positivity
  have : 0 ≤ L*T^(1/(2*(K:ℝ)))*R^(2-(2*(K:ℝ)+1)/(2*K*(K+1))) := by positivity
  linarith

theorem reflection_complete_pair_general {K : ℕ} (hK : 1 ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ : ℝ, 1 < T → ∀ M : ℕ, 0 < M → (M:ℝ) ≤ 4*T →
      ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.completePairEnergy M W ≤ C*T^η*
        ((M:ℝ)*(W.card:ℝ)^2+(M:ℝ)^2*(W.card:ℝ)^(2-1/(K:ℝ))+
        (M:ℝ)*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))) := by
  obtain ⟨C,hC,hbound⟩ := general_dirichlet_difference hK hη (B:=4) (by norm_num)
  refine ⟨C,hC,fun T t₀ hT M hM hMT W hW hsep => ?_⟩
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [completePairEnergy_eq_sum_phase hM]
  have hh := hbound T t₀ ((M:ℝ)-1/2) hT (by linarith) (by linarith)
    (Ico M (2*M)) (dyadic_Ico_bounds hM) W hW hsep (fun _ => 1) (by simp)
  exact hh.trans ((by gcongr <;> linarith :
    C*T^η*((M:ℝ)-1/2)*((W.card:ℝ)^2+((M:ℝ)-1/2)*(W.card:ℝ)^(2-1/(K:ℝ))+
      T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))) ≤
    C*T^η*(M:ℝ)*((W.card:ℝ)^2+(M:ℝ)*(W.card:ℝ)^(2-1/(K:ℝ))+
      T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1))))).trans_eq (by ring))

theorem reflection_local_energy_general {K : ℕ} (hK : 1 ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L H : ℝ, 1 < T → 1 ≤ L → 0 < H → H ≤ 2*T →
      ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.localReflectionEnergy L H W ≤ C*T^η*
        ((H/L)*(W.card:ℝ)^2+(H/L)^2*(W.card:ℝ)^(2-1/(K:ℝ))+
        (H/L)*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))) := by
  obtain ⟨C,hC,hbound⟩ := reflection_complete_pair_general hK hη
  refine ⟨120*C,by positivity,fun T t₀ L H hT hL hH hHT W hW hsep => ?_⟩
  have hLp : 0 < L := by linarith
  let X := (H/L)*(W.card:ℝ)^2
  let Y := (H/L)^2*(W.card:ℝ)^(2-1/(K:ℝ))
  let Z := (H/L)*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine (localReflectionEnergy_le_of_pair hLp hH (B := 4*(C*T^η*(X+Y+Z))) (by dsimp [X,Y,Z]; positivity) W fun M hM => ?_).trans_eq (by ring)
  obtain ⟨hM0, hMU⟩ := reflectionBlock_scale_le_two hLp hH hM
  have hMT : (M:ℝ) ≤ 4*T := by have := div_le_self hH.le hL; linarith
  have hm : (M:ℝ)^2 ≤ 4*(H/L)^2 := by nlinarith [sq_nonneg ((M:ℝ)-2*(H/L))]
  refine (hbound T t₀ hT M hM0 hMT W hW hsep).trans ?_
  calc _ ≤ C*T^η*(2*X + 4*Y + 2*Z) := by
        dsimp [X, Y, Z]
        rw [show 2*((H/L)*(W.card:ℝ)^2) = (2*(H/L))*(W.card:ℝ)^2 by ring,
            show 4*((H/L)^2*(W.card:ℝ)^(2-1/(K:ℝ))) = (4*(H/L)^2)*(W.card:ℝ)^(2-1/(K:ℝ)) by ring,
            show 2*((H/L)*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))) =
              (2*(H/L))*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1))) by ring]
        gcongr
    _ ≤ 4*(C*T^η*(X+Y+Z)) :=
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity : 0 ≤ C*T^η)).trans_eq (by ring)

theorem centered_shell_general (w : MathCollab.Density.ReflectionCutoff)
    {K A : ℕ} (hK : 1 ≤ K) (hA : 1 < A) {η : ℝ} (hη : 0 < η) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T t₀ L H : ℝ,
      1 < T → 1 ≤ L → 0 < H → H ≤ 2*T → ∀ W : Finset ℝ,
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.shellEnergy w L H W ≤
        C*T^η*adjacentCenteredBudget K T L W.card + B*(W.card:ℝ)^2*L^(2-2*(A:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := reflection_local_energy_general hK hη
  obtain ⟨B,hB,href⟩ := MathCollab.Density.uniform_reflection w hA
  let F : ℝ := (20000/Real.pi^2)*(MathCollab.Density.mellinMass w)^2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1+2*F*C,4*B^2,by positivity,by positivity,fun T t₀ L H hT hL hH hHT W hW hsep => ?_⟩
  have hLp : 0 < L := by linarith
  let X := L*(W.card:ℝ)^2
  let Y := T*(W.card:ℝ)^(2-1/(K:ℝ))
  let Z := L*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1)))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hm : F*(L^2/H)*MathCollab.Density.localReflectionEnergy L H W ≤
      (2*F*C)*T^η*adjacentCenteredBudget K T L W.card := calc
    _ ≤ F*(L^2/H)*(C*T^η*((H/L)*(W.card:ℝ)^2+(H/L)^2*(W.card:ℝ)^(2-1/(K:ℝ))+
        (H/L)*T^(1/(2*(K:ℝ)))*(W.card:ℝ)^(2-(2*(K:ℝ)+1)/(2*K*(K+1))))) := by
      have := hbound T t₀ L H hT hL hH hHT W hW hsep; gcongr
    _ = (F*C)*T^η*(X + H*(W.card:ℝ)^(2-1/(K:ℝ)) + Z) := by dsimp [X, Z]; field_simp
    _ ≤ (F*C)*T^η*(X + 2*Y + Z) := by dsimp [Y]; rw [show 2*(T*(W.card:ℝ)^(2-1/(K:ℝ))) = (2*T)*(W.card:ℝ)^(2-1/(K:ℝ)) by ring]; gcongr
    _ ≤ _ := by
      change _ ≤ (2*F*C)*T^η*(X+Y+Z)
      exact (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity : 0 ≤ F*C*T^η)).trans_eq (by ring)
  exact (href L H W hLp hH).1.trans (add_le_add (hm.trans (mul_le_mul_of_nonneg_right
    (by gcongr; linarith) (adjacentCenteredBudget_nonneg K (by linarith) (by linarith) (Nat.cast_nonneg _)))) le_rfl)

end Montgomery.RationalMoment
