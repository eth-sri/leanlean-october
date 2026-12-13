module
public import CenteredShortReflection
public import RationalDilatedDifference

@[expose] public section

set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
namespace Montgomery.RationalMoment

theorem reflection_complete_pair_dilated_short_range {K : ℕ} (hK : 1 ≤ K)
    {η B : ℝ} (hη : 0 < η) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T t₀ : ℝ), 1 < T → ∀ M : ℕ, 0 < M → ∀ U : ℝ, 0 ≤ U → (M:ℝ) ≤ B*U →
      ∀ W : Finset ℝ,
      T^(((K : ℝ)+1)/(2*K+1)) ≤ W.card → U^K ≤ W.card →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.completePairEnergy M W ≤ C*T^η*U*(W.card : ℝ)^2 := by
  obtain ⟨C,hC,hbound⟩ := dilated_dyadic_dirichlet_difference hK hη hB
  refine ⟨C,hC,fun T t₀ hT M hM U hU hMU W hR hUR hW hsep => ?_⟩
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [completePairEnergy_eq_sum_phase hM]
  exact hbound T t₀ ((M:ℝ)-1/2) U hT (by linarith) hU (by linarith)
    (Ico M (2*M)) (dyadic_Ico_bounds hM) W hR hUR hW hsep (fun _ => 1) (by simp)

/-- Fixed dilations in the reflected band are absorbed in the constant,
not imposed on the cardinality threshold. -/
theorem reflection_local_energy_dilated_short_range {K : ℕ} (hK : 1 ≤ K)
    {η B : ℝ} (hη : 0 < η) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ T t₀ L H : ℝ, 1 < T → 0 < L → 0 < H →
      ∀ W : Finset ℝ,
      T^(((K:ℝ)+1)/(2*K+1)) ≤ W.card → (H/(B*L))^K ≤ W.card →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.localReflectionEnergy L H W ≤
        C*T^η*(H/L)*(W.card:ℝ)^2 := by
  obtain ⟨C,hC,hbound⟩ := reflection_complete_pair_dilated_short_range hK hη
    (B := 2*B) (by linarith)
  have hBp : 0 < B := by linarith
  refine ⟨30*C,by positivity,fun T t₀ L H hT hL hH W hR hlen hW hsep => ?_⟩
  let U : ℝ := H/(B*L)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUL : U ≤ H/L := div_le_div_of_nonneg_left hH.le hL (by nlinarith)
  refine (localReflectionEnergy_le_of_pair hL hH (B := C*T^η*(H/L)*(W.card:ℝ)^2) (by positivity) W fun M hM => ?_).trans_eq (by ring)
  obtain ⟨hM0, hMhi⟩ := reflectionBlock_scale_le_two hL hH hM
  have hMU : (M:ℝ) ≤ (2*B)*U := hMhi.trans_eq (by dsimp [U]; field_simp)
  exact (hbound T t₀ hT M hM0 U hU hMU W hR hlen hW hsep).trans (by gcongr)

theorem centered_shell_dilated_short_range (w : MathCollab.Density.ReflectionCutoff)
    {K A : ℕ} (hK : 1 ≤ K) (hA : 1 < A) {η D : ℝ} (hη : 0 < η) (hD : 1 ≤ D) :
    ∃ C B : ℝ, 0 < C ∧ 0 ≤ B ∧ ∀ T t₀ L H : ℝ,
      1 < T → 0 < L → 0 < H → ∀ W : Finset ℝ,
      T^(((K : ℝ)+1)/(2*K+1)) ≤ W.card →
      (H/(D*L))^K ≤ W.card →
      (∀ t ∈ W, t ∈ Set.Icc t₀ (t₀+T)) →
      (∀ t ∈ W, ∀ u ∈ W, t ≠ u → 1 ≤ |t-u|) →
      MathCollab.Density.shellEnergy w L H W ≤
        C*T^η*L*(W.card : ℝ)^2 + B*(W.card : ℝ)^2*L^(2-2*(A:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := reflection_local_energy_dilated_short_range hK hη hD
  obtain ⟨B,hB,href⟩ := MathCollab.Density.uniform_reflection w hA
  let F : ℝ := (20000/Real.pi^2)*(MathCollab.Density.mellinMass w)^2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨1+F*C,4*B^2,by positivity,by positivity,?_⟩
  intro T t₀ L H hT hL hH W hR hlen hW hsep
  have he := (href L H W hL hH).1
  have hb := hbound T t₀ L H hT hL hH W hR hlen hW hsep
  have hm : F*(L^2/H)*MathCollab.Density.localReflectionEnergy L H W ≤
      (F*C)*T^η*L*(W.card : ℝ)^2 := by
    calc
      _ ≤ F*(L^2/H)*(C*T^η*(H/L)*(W.card : ℝ)^2) := by gcongr
      _ = _ := by field_simp
  exact he.trans (add_le_add (hm.trans (by gcongr; linarith)) le_rfl)


end Montgomery.RationalMoment
