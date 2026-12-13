/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Shifts.Seeds.Reflection
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.ShiftEquations.Shift.FullShift
import DOZZ.ShiftEquations.DualR.SegFactors
import DOZZ.ShiftEquations.Shift.Wrappers
import DOZZ.FourPoint.Crossing.GammaHalfCrossing
import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
import DOZZ.Brownian.Reflection.RtheorAnalytic
import DOZZ.Hypergeom.PhysicalRange

/-!
# Continuation of the dual reflection identity in the first charge
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology

namespace DOZZ.Proofs

private lemma seeds_extSeiberg {γ α₁ α₂ α₃ : ℝ} (hγ : 0 < γ)
    (h₁ : α₁ < Q γ) (h₂ : α₂ < Q γ) (h₃ : α₃ < Q γ) (hs : 0 < sExp γ α₁ α₂ α₃) :
    ExtendedSeiberg3 γ α₁ α₂ α₃ := by
  refine ⟨h₁, h₂, h₃, ?_⟩
  have h2γ : 0 < 2 / γ := div_pos two_pos hγ
  have hmin := lt_min (show (0 : ℝ) < 4 / γ ^ 2 by positivity)
    (lt_min (mul_pos h2γ (sub_pos.2 h₁)) (lt_min (mul_pos h2γ (sub_pos.2 h₂)) (mul_pos h2γ (sub_pos.2 h₃))))
  linarith

/-- On the same interval, the reflected triple is ordinary Seiberg. -/
theorem seeds_reflected_triple {γ α α₂ α₃ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ) (hα : α < Q γ) (hs : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
    0 < sExp γ (2 * Q γ - α - 2 / γ) α₂ α₃ ∧ ExtendedSeiberg3 γ (2 * Q γ - α - 2 / γ) α₂ α₃ := by
  have hlow := (dual_seed_charge_lower γ α α₂ α₃ hα hα₂ hα₃ hs).1
  have hhalf : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ two_pos hγ]; nlinarith
  have hQ : Q γ = γ / 2 + 2 / γ := by unfold Q; ring
  have hpos : 0 < sExp γ (2 * Q γ - α - 2 / γ) α₂ α₃ := div_pos (by linarith) hγ
  exact ⟨hpos, seeds_extSeiberg hγ (by linarith) hα₂ hα₃ hpos⟩

/-- **Continuation of the dual reflection identity in the first charge.** For fixed spectators below
`Q`, the identity `C(α₁ - 2/γ, α₂, α₃) r(α₁) = R(α₁) C(2Q - α₁ - 2/γ, α₂, α₃)` near `Q` (`hnear`)
extends to every `α₁ < Q` with `α₁ + α₂ + α₃ > 2Q + 2/γ`, for every witness of `R(α₁)`. -/
theorem dual_reflection_identity_continuation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ)
    (γ μ α₂ α₃ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (hα₂ : α₂ < Q γ) (hα₃ : α₃ < Q γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (hnear : ∀ α₁ : ℝ, α₁ < Q γ → Q γ - α₁ < dualSeedWindow γ →
      2 * Q γ + 2 / γ < α₁ + α₂ + α₃ →
      ∀ (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ),
        IsReflectionData P γ α₁ B Z →
        structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
            gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
              (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
          reflectionR P γ μ α₁ B Z *
            structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃)
    (α₁ : ℝ) (hα₁ : α₁ < Q γ) (hs : 2 * Q γ + 2 / γ < α₁ + α₂ + α₃)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : IsReflectionData P γ α₁ B Z) :
    structureConstant P M γ μ (α₁ - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α₁ α₂ α₃)
          (gaussParameterB γ (2 / γ) α₁ α₂ α₃) (gaussParameterC γ (2 / γ) α₁) =
      reflectionR P γ μ α₁ B Z * structureConstant P M γ μ (2 * Q γ - α₁ - 2 / γ) α₂ α₃ := by
  set a₀ : ℝ := 2 * Q γ + 2 / γ - α₂ - α₃
  have ha₀ : a₀ < α₁ := by dsimp [a₀]; linarith
  have hint (y : ℝ) (hy : a₀ < y) : 2 * Q γ + 2 / γ < y + α₂ + α₃ := by dsimp [a₀] at hy; linarith
  have hhalf : γ / 2 < 2 / γ := by rw [div_lt_div_iff₀ two_pos hγ]; nlinarith
  have hlowI : ∀ y ∈ Ioo a₀ (Q γ), γ / 2 < y ∧ y < Q γ := fun y hy =>
    ⟨by linarith [(dual_seed_charge_lower γ y α₂ α₃ hy.2 hα₂ hα₃ (hint y hy.1)).1], hy.2⟩
  have hshifted {α : ℝ} (hα : α < Q γ) (hs' : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
      0 < sExp γ (α - 2 / γ) α₂ α₃ ∧ ExtendedSeiberg3 γ (α - 2 / γ) α₂ α₃ := by
    have hpos : 0 < sExp γ (α - 2 / γ) α₂ α₃ := div_pos (by linarith) hγ
    exact ⟨hpos, seeds_extSeiberg hγ (by linarith [div_pos two_pos hγ]) hα₂ hα₃ hpos⟩
  obtain ⟨V, hVo, hVmem, f, hf, hfeq⟩ :=
    unitVolumeStructureConstant_holomorphic_near_extended_domain P X M γ hγ hγ2 hX hM
  obtain ⟨B', Z', -, hB', VR, hVRo, hVRmem, fR, -, -, hGd, hGval⟩ :=
    reflectionBarR_holomorphic_representation_of_crossing P X M γ hγ hγ2 hX hM
      (fun μ' α' ε α hμ' h1 h2 h3 h4 h5 => (gammaHalf_crossing P X M γ μ' α' ε α hγ hγ2 hμ' h1 h2 h3 h4 h5 hX hM).2)
      (Ioo a₀ (Q γ)) hlowI
  set rC : ℂ → ℂ → ℂ → ℂ := fun a b c =>
    -(Complex.Gamma c ^ 2 * Complex.Gamma (1 - a) * Complex.Gamma (1 - b) *
      Complex.Gamma (a - c + 1) * Complex.Gamma (b - c + 1)) /
      (Complex.Gamma (2 - c) ^ 2 * Complex.Gamma (c - a) * Complex.Gamma (c - b) * Complex.Gamma a * Complex.Gamma b)
  set pA : ℂ → ℂ := fun z => (gaussParameterA γ (2 / γ) 0 α₂ α₃ : ℂ) + z / γ
  set pB : ℂ → ℂ := fun z => (gaussParameterB γ (2 / γ) 0 α₂ α₃ : ℂ) + z / γ
  set pC : ℂ → ℂ := fun z => (gaussParameterC γ (2 / γ) 0 : ℂ) + 2 * z / γ
  set shL : ℂ → Fin 3 → ℂ := fun z => ![z - 2 / γ, (α₂ : ℂ), (α₃ : ℂ)]
  set rfL : ℂ → Fin 3 → ℂ := fun z => ![2 * (Q γ : ℂ) - z - 2 / γ, (α₂ : ℂ), (α₃ : ℂ)]
  set G : ℂ → ℂ := fun z => rbarCoefficient γ z * fR z
  set Lf : ℂ → ℂ := fun z => structureConstantH f γ μ (shL z) * rC (pA z) (pB z) (pC z)
  set Rf : ℂ → ℂ := fun z => reflectionRFromBar γ μ G z * structureConstantH f γ μ (rfL z)
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ.ne'
  have hpA_R (α : ℝ) : pA α = (gaussParameterA γ (2 / γ) α α₂ α₃ : ℂ) := by
    dsimp [pA]; unfold gaussParameterA; push_cast; field_simp; ring
  have hpB_R (α : ℝ) : pB α = (gaussParameterB γ (2 / γ) α α₂ α₃ : ℂ) := by
    dsimp [pB]; unfold gaussParameterB; push_cast; field_simp; ring
  have hpC_R (α : ℝ) : pC α = (gaussParameterC γ (2 / γ) α : ℂ) := by
    dsimp [pC]; unfold gaussParameterC; push_cast; field_simp; ring
  have hshL_R (α : ℝ) : shL α = complexifyNCharges ![α - 2 / γ, α₂, α₃] := by
    rw [← vec3_ofReal]; dsimp [shL]; push_cast; rfl
  have hrfL_R (α : ℝ) : rfL α = complexifyNCharges ![2 * Q γ - α - 2 / γ, α₂, α₃] := by
    rw [← vec3_ofReal]; dsimp [rfL]; push_cast; rfl
  have hshL_d : Differentiable ℂ shL := differentiable_pi.2 fun i => by fin_cases i <;> [fun_prop; exact differentiable_const _; exact differentiable_const _]
  have hrfL_d : Differentiable ℂ rfL := differentiable_pi.2 fun i => by fin_cases i <;> [fun_prop; exact differentiable_const _; exact differentiable_const _]
  have hLf_R {α : ℝ} (hα : α < Q γ) (hs' : 2 * Q γ + 2 / γ < α + α₂ + α₃) :
      Lf α = ((structureConstant P M γ μ (α - 2 / γ) α₂ α₃ *
        gaussCoefficientRatio (gaussParameterA γ (2 / γ) α α₂ α₃)
          (gaussParameterB γ (2 / γ) α α₂ α₃) (gaussParameterC γ (2 / γ) α) : ℝ) : ℂ) := by
    dsimp only [Lf]
    rw [hshL_R, structureConstantH_complexify P M hμ _ (hfeq _ (hshifted hα hs').2),
      hpA_R, hpB_R, hpC_R, show ∀ a b c : ℝ, rC a b c = (gaussCoefficientRatio a b c : ℂ) from fun a b c => by
        dsimp [rC]; unfold gaussCoefficientRatio; push_cast [fun x : ℝ => (Complex.Gamma_ofReal x).symm]; ring,
      Complex.ofReal_mul]; rfl
  have hRf_R {α : ℝ} (hα : α < Q γ) (hs' : 2 * Q γ + 2 / γ < α + α₂ + α₃) (ha' : a₀ < α) :
      Rf α = ((reflectionR P γ μ α (B' α) Z' * structureConstant P M γ μ (2 * Q γ - α - 2 / γ) α₂ α₃ : ℝ) : ℂ) := by
    dsimp only [Rf]
    rw [reflectionRFromBar_ofReal P hμ α (B' α) Z' (hGval α ⟨ha', hα⟩), hrfL_R,
      structureConstantH_complexify P M hμ _ (hfeq _ (seeds_reflected_triple hγ hγ2 hα₂ hα₃ hα hs').2),
      Complex.ofReal_mul]; rfl
  have hsne {a b c : ℝ} (hs' : 0 < sExp γ a b c) (n : ℕ) : sExpC γ (complexifyNCharges ![a, b, c]) ≠ -(n : ℂ) := fun hn => by
    rw [sExpC_complexify] at hn
    have hn' : sExp γ a b c = -(n : ℝ) := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        using (by exact_mod_cast hn : _ = -(n : ℝ))
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw := dualSeedWindow_pos hγ hγ2
  set m : ℝ := max a₀ (Q γ - dualSeedWindow γ)
  have hmQ : m < Q γ := max_lt (by linarith) (by linarith)
  set x₀ : ℝ := (m + Q γ) / 2
  have hx₀m : m < x₀ := by dsimp [x₀]; linarith
  have hx₀Q : x₀ < Q γ := by dsimp [x₀]; linarith
  set U : Set ℂ := segC x₀ α₁ ⁻¹' (shL ⁻¹' V ∩ (rfL ⁻¹' V ∩ VR))
  have hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (t : ℂ) ∈ U := fun t ht0 ht1 => by
    have h2 : x₀ + t * (α₁ - x₀) < Q γ := add_mul_sub_lt_of_lt hx₀Q hα₁ ht0 ht1
    have h1 : a₀ < x₀ + t * (α₁ - x₀) := by
      have := add_mul_sub_lt_of_lt (c := -a₀) (x := -x₀) (y := -α₁)
        (by linarith [le_max_left a₀ (Q γ - dualSeedWindow γ)]) (by linarith) ht0 ht1
      linarith
    show segC x₀ α₁ (t : ℂ) ∈ shL ⁻¹' V ∩ (rfL ⁻¹' V ∩ VR)
    rw [segC_ofReal]
    refine ⟨?_, ?_, hVRmem _ ⟨h1, h2⟩⟩
    · show shL _ ∈ V; rw [hshL_R]; exact hVmem _ (hshifted h2 (hint _ h1)).2
    · show rfL _ ∈ V; rw [hrfL_R]; exact hVmem _ (seeds_reflected_triple hγ hγ2 hα₂ hα₃ h2 (hint _ h1)).2
  have hF₁ : MeromorphicOn (fun t => Lf (segC x₀ α₁ t)) U := fun t ht => by
    have h1 := meromorphicOn_structureConstantH_comp (γ := γ) hVo hf hμ hshL_d _ ht.1
    have hG (g : ℂ → ℂ) (hg : AnalyticAt ℂ g (segC x₀ α₁ t)) : MeromorphicAt (fun z => Complex.Gamma (g z)) (segC x₀ α₁ t) :=
      (meromorphicAt_complexGamma (g _)).comp_analyticAt hg
    have ha : AnalyticAt ℂ pA (segC x₀ α₁ t) := (show Differentiable ℂ pA by unfold pA; fun_prop).analyticAt _
    have hb : AnalyticAt ℂ pB (segC x₀ α₁ t) := (show Differentiable ℂ pB by unfold pB; fun_prop).analyticAt _
    have hc : AnalyticAt ℂ pC (segC x₀ α₁ t) := (show Differentiable ℂ pC by unfold pC; fun_prop).analyticAt _
    have h2 : MeromorphicAt (fun z => rC (pA z) (pB z) (pC z)) (segC x₀ α₁ t) :=
      ((((((hG _ hc).fun_pow 2).fun_mul (hG _ (analyticAt_const.sub ha))).fun_mul
        (hG _ (analyticAt_const.sub hb))).fun_mul (hG _ ((ha.sub hc).add analyticAt_const))).fun_mul
        (hG _ ((hb.sub hc).add analyticAt_const))).fun_neg.fun_div
      ((((((hG _ (analyticAt_const.sub hc)).fun_pow 2).fun_mul (hG _ (hc.sub ha))).fun_mul
        (hG _ (hc.sub hb))).fun_mul (hG _ ha)).fun_mul (hG _ hb))
    exact (h1.fun_mul h2).comp_analyticAt (g := segC x₀ α₁) (analyticAt_segC x₀ α₁ t)
  have hF₂ : MeromorphicOn (fun t => Rf (segC x₀ α₁ t)) U := fun t ht => by
    have h1 := meromorphicOn_reflectionRFromBar (γ := γ) hμ
      (fun z hz => (hGd.analyticAt (hVRo.mem_nhds hz)).meromorphicAt) _ ht.2.2
    have h2 := meromorphicOn_structureConstantH_comp (γ := γ) hVo hf hμ hrfL_d _ ht.2.1
    exact (h1.fun_mul h2).comp_analyticAt (g := segC x₀ α₁) (analyticAt_segC x₀ α₁ t)
  have hstart : ∀ᶠ t : ℝ in 𝓝[>] 0, Lf (segC x₀ α₁ t) = Rf (segC x₀ α₁ t) :=
    (eventually_segC_mem (b := α₁) isOpen_Ioo (show x₀ ∈ Ioo m (Q γ) from ⟨hx₀m, hx₀Q⟩)).mono fun t ⟨hym, hyQ⟩ => by
      have hya : a₀ < x₀ + t * (α₁ - x₀) := (le_max_left _ _).trans_lt hym
      have hyw : Q γ - (x₀ + t * (α₁ - x₀)) < dualSeedWindow γ := by linarith [(le_max_right _ _).trans_lt hym]
      rw [segC_ofReal, hLf_R hyQ (hint _ hya), hRf_R hyQ (hint _ hya) hya,
        hnear _ hyQ hyw (hint _ hya) (B' _) Z' (hB' _ ⟨hya, hyQ⟩)]
  have hF₁1 : AnalyticAt ℂ (fun t => Lf (segC x₀ α₁ t)) 1 := by
    refine AnalyticAt.comp_of_eq ?_ (analyticAt_segC x₀ α₁ 1) (segC_one x₀ α₁)
    obtain ⟨hspos, hES⟩ := hshifted hα₁ hs
    have h1 := analyticAt_structureConstantH_comp hVo hf hμ hshL_d
      (by rw [hshL_R]; exact hVmem _ hES) (by rw [hshL_R]; exact hsne hspos)
    obtain ⟨ha0, hab, hbc, hc1, -⟩ := gauss_physical_parameter_range γ (2 / γ) α₁ α₂ α₃ hγ hγ2 (Or.inr rfl) hs hα₁ hα₂ hα₃
    have hΓ (g : ℂ → ℂ) (r : ℝ) (hg : AnalyticAt ℂ g α₁) (hgr : g α₁ = r) (hr : 0 < r) : AnalyticAt ℂ (fun z => Complex.Gamma (g z)) α₁ :=
      AnalyticAt.comp_of_eq (analyticAt_Gamma_ofReal_pos hr) hg hgr
    have hΓne (g : ℂ → ℂ) (r : ℝ) (hgr : g α₁ = r) (hr : 0 < r) : Complex.Gamma (g α₁) ≠ 0 := by
      rw [hgr]; exact Complex.Gamma_ne_zero_of_re_pos (by simpa using hr)
    have ha : AnalyticAt ℂ pA α₁ := (show Differentiable ℂ pA by unfold pA; fun_prop).analyticAt _
    have hb : AnalyticAt ℂ pB α₁ := (show Differentiable ℂ pB by unfold pB; fun_prop).analyticAt _
    have hc : AnalyticAt ℂ pC α₁ := (show Differentiable ℂ pC by unfold pC; fun_prop).analyticAt _
    have h2 : AnalyticAt ℂ (fun z => rC (pA z) (pB z) (pC z)) α₁ :=
      ((((((hΓ _ _ hc (hpC_R α₁) (by linarith)).fun_pow 2).fun_mul
        (hΓ _ _ (analyticAt_const.sub ha) (by simp [hpA_R]) (by linarith))).fun_mul
        (hΓ _ _ (analyticAt_const.sub hb) (by simp [hpB_R]) (by linarith))).fun_mul
        (hΓ _ _ ((ha.sub hc).add analyticAt_const) (by simp [hpA_R, hpC_R]) (by linarith))).fun_mul
        (hΓ _ _ ((hb.sub hc).add analyticAt_const) (by simp [hpB_R, hpC_R]) (by linarith))).fun_neg.fun_div
      ((((((hΓ _ _ (analyticAt_const.sub hc) (by simp [hpC_R]) (by linarith)).fun_pow 2).fun_mul
        (hΓ _ _ (hc.sub ha) (by simp [hpA_R, hpC_R]) (by linarith))).fun_mul
        (hΓ _ _ (hc.sub hb) (by simp [hpB_R, hpC_R]) (by linarith))).fun_mul
        (hΓ _ _ ha (hpA_R α₁) ha0)).fun_mul (hΓ _ _ hb (hpB_R α₁) (by linarith)))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 2 (hΓne _ _ (by simp [hpC_R]) (by linarith)))
        (hΓne _ _ (by simp [hpA_R, hpC_R]) (by linarith)))
        (hΓne _ _ (by simp [hpB_R, hpC_R]) (by linarith)))
        (hΓne _ _ (hpA_R α₁) ha0)) (hΓne _ _ (hpB_R α₁) (by linarith)))
    exact h1.mul h2
  have hF₂1 : AnalyticAt ℂ (fun t => Rf (segC x₀ α₁ t)) 1 := by
    refine AnalyticAt.comp_of_eq ?_ (analyticAt_segC x₀ α₁ 1) (segC_one x₀ α₁)
    obtain ⟨hspos, hES⟩ := seeds_reflected_triple hγ hγ2 hα₂ hα₃ hα₁ hs
    have hlow := (dual_seed_charge_lower γ α₁ α₂ α₃ hα₁ hα₂ hα₃ hs).1
    have hp0 : 0 < reflectionExponent γ α₁ := div_pos (by linarith) hγ
    have hp1 : reflectionExponent γ α₁ < 1 := by
      unfold reflectionExponent; rw [div_lt_one hγ]; have : Q γ = 2 / γ + γ / 2 := by unfold Q; ring
      linarith
    have hΓ : AnalyticAt ℂ Complex.Gamma (-reflectionExponentC γ α₁) := by
      rw [reflectionExponentC_ofReal, ← Complex.ofReal_neg]
      exact analyticAt_Gamma_ofReal_neg_one_lt (by linarith) (by linarith)
    have hp : AnalyticAt ℂ (reflectionExponentC γ) α₁ := by unfold reflectionExponentC; fun_prop
    have h1 : AnalyticAt ℂ (reflectionRFromBar γ μ G) α₁ :=
      (((analyticAt_const.cpow hp (Complex.ofReal_mem_slitPlane.2 hμ)).mul
        (AnalyticAt.comp_of_eq hΓ hp.neg rfl)).mul hp).mul (hGd.analyticAt (hVRo.mem_nhds (hVRmem _ ⟨ha₀, hα₁⟩)))
    have h2 := analyticAt_structureConstantH_comp hVo hf hμ hrfL_d
      (by rw [hrfL_R]; exact hVmem _ hES) (by rw [hrfL_R]; exact hsne hspos)
    exact h1.mul h2
  have hmain := eq_at_one_of_segment hseg hF₁ hF₂ hstart hF₁1 hF₂1
  simp only [segC_one] at hmain
  rw [hLf_R hα₁ hs, hRf_R hα₁ hs ha₀] at hmain
  rw [Complex.ofReal_injective hmain, reflectionR_eq_of_isReflectionData P P γ μ α₁ (B' α₁) Z' B Z (hB' _ ⟨ha₀, hα₁⟩) hB]

end DOZZ.Proofs
