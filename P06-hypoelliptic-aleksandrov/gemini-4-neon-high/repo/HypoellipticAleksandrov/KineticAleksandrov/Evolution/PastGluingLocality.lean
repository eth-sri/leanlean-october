module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.FiniteSlabBarriersTerminal
public import HypoellipticAleksandrov.KineticAleksandrov.EvolutionProblem
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Filter

variable {n : ℕ}

section
open Set
open scoped Topology
/-- A Euclidean ball is the moving ball of the constant curve with that centre. -/
theorem euclideanBall_eq_movingDomain_const (x : Vec n) {R : ℝ} (hR : 0 < R) :
    euclideanBall x R =
      movingDomain (euclideanBall (0 : Vec n) R) (fun _ : ℝ => x) 0 := by
  ext y
  rw [mem_movingDomain_euclideanBall_iff_norm_lt hR,
    mem_euclideanBall_iff_vecEuclideanNorm_lt hR, add_zero]

/-- The geometric radii `α k = r / 2 · (1/4)ᵏ`. -/
def innerBallRadius (r : ℝ) (k : ℕ) : ℝ := r / 2 * (1 / 4) ^ k

section
variable {r : ℝ} (hr : 0 < r) (k : ℕ)
include hr

theorem innerBallRadius_pos : 0 < innerBallRadius r k := by
  unfold innerBallRadius; positivity

theorem innerBallRadius_lt : innerBallRadius r k < r := by
  unfold innerBallRadius
  have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

end

theorem innerBallRadius_succ (r : ℝ) (k : ℕ) :
    innerBallRadius r (k + 1) = innerBallRadius r k / 4 := by
  unfold innerBallRadius; rw [pow_succ]; ring

theorem tendsto_innerBallRadius (r : ℝ) : Tendsto (innerBallRadius r) atTop (𝓝 0) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (r / 2)
  rw [mul_zero] at this
  exact this

/-- Nested curve approximation for the regularized truncations. -/
theorem exists_nested_smooth_inner_balls {γ : ℝ → Vec n} (hγ : IsContinuousPiecewiseC1 γ)
    (a τ r : ℝ) (haτ : a < τ) (hr : 0 < r) :
    ∃ (α : ℕ → ℝ) (g : ℕ → ℝ → Vec n) (L : ℝ),
      0 ≤ L ∧ (∀ k, 0 < α k ∧ α k < r) ∧
      (∀ k, α (k + 1) ≤ α k / 4) ∧ Tendsto α atTop (nhds 0) ∧
      (∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k)) ∧
      (∀ k s, s ∈ Icc a τ →
        vecEuclideanNorm (g k s - γ s) ≤ α k / 2) ∧
      (∀ k s t, vecEuclideanNorm (g k s - g k t) ≤ L * |s - t|) ∧
      (∀ k s, s ∈ Icc a τ →
        euclideanBall (g k s) (r - α k) ⊆
          euclideanBall (g (k + 1) s) (r - α (k + 1))) ∧
      (∀ s ∈ Icc a τ,
        (⋃ k, euclideanBall (g k s) (r - α k)) =
          euclideanBall (γ s) r) := by
  obtain ⟨L, hL0, hL⟩ := exists_evolution_curve_lipschitzOn hγ a τ haτ
  have hext := slabExtension_lipschitz haτ.le hL0 hL
  have hcont := continuous_slabExtension hγ.1 a τ
  have hα := innerBallRadius_pos hr
  have hex : ∀ k, ∃ g : ℝ → Vec n, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ s t, vecEuclideanNorm (g s - g t) ≤ L * |s - t|) ∧
      ∀ s, vecEuclideanNorm (g s - slabExtension γ a τ s) ≤ innerBallRadius r k / 2 :=
    fun k => exists_smooth_lipschitz_approx hcont hL0 hext (half_pos (hα k))
  choose g hg hgL hgε using hex
  have hclose : ∀ k s, s ∈ Icc a τ →
      vecEuclideanNorm (g k s - γ s) ≤ innerBallRadius r k / 2 := by
    intro k s hs
    simpa [slabExtension_eq γ hs] using hgε k s
  refine ⟨innerBallRadius r, g, L, hL0, fun k => ⟨hα k, innerBallRadius_lt hr k⟩,
    fun k => (innerBallRadius_succ r k).le, tendsto_innerBallRadius r, hg, hclose, hgL,
    fun k s hs => ?_, fun s hs => ?_⟩
  · have hk : 0 < r - innerBallRadius r k := by linarith [innerBallRadius_lt hr k]
    have hk' : 0 < r - innerBallRadius r (k + 1) := by
      linarith [innerBallRadius_lt hr (k + 1)]
    rw [euclideanBall_eq_movingDomain_const _ hk, euclideanBall_eq_movingDomain_const _ hk']
    exact movingDomain_approx_mono (innerBallRadius_lt hr k) (hα (k + 1)).le
      (innerBallRadius_succ r k).le (γ := fun _ => γ s) (γ₁ := fun _ => g k s)
      (γ₂ := fun _ => g (k + 1) s) (fun _ => hclose k s hs) (fun _ => hclose (k + 1) s hs) 0
  · have hk : ∀ k, 0 < r - innerBallRadius r k := fun k => by
      linarith [innerBallRadius_lt hr k]
    have := iUnion_movingDomain_approx (c := (0 : Vec n)) (r₀ := r) (hα) (innerBallRadius_lt hr)
      (tendsto_innerBallRadius r) (γ := fun _ => γ s) (γs := fun k _ => g k s)
      (fun k _ => hclose k s hs) 0
    rw [euclideanBall_eq_movingDomain_const (γ s) hr, ← this]
    refine iUnion_congr fun k => ?_
    exact euclideanBall_eq_movingDomain_const _ (hk k)
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set MeasureTheory
open scoped Topology MatrixOrder
section Cutoff

variable {n : ℕ}

/-- A smooth bump in the transported coordinate: equal to one on the unit ball, supported in the
ball of radius two, with values in `[0, 1]`. -/
theorem exists_zCutoff (n : ℕ) :
    ∃ χ : Vec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∀ z, ‖z‖ ≤ 1 → χ z = 1 := by
  obtain ⟨f, hs, hc, -, h01, h1⟩ := exists_smooth_bump_of_isCompact_subset_isOpen
    (K := Metric.closedBall (0 : Vec n) 1) (V := Metric.ball (0 : Vec n) 2)
    (isCompact_closedBall 0 1) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num))
  exact ⟨f, hs, hc, h01, fun z hz => h1 z (by simpa using hz)⟩

/-- The chosen bump. -/
def zCutoff (n : ℕ) : Vec n → ℝ := (exists_zCutoff n).choose

theorem contDiff_zCutoff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (zCutoff n) :=
  (exists_zCutoff n).choose_spec.1

theorem hasCompactSupport_zCutoff (n : ℕ) : HasCompactSupport (zCutoff n) :=
  (exists_zCutoff n).choose_spec.2.1

theorem zCutoff_mem_Icc (n : ℕ) (z : Vec n) : 0 ≤ zCutoff n z ∧ zCutoff n z ≤ 1 :=
  (exists_zCutoff n).choose_spec.2.2.1 z

theorem zCutoff_eq_one (n : ℕ) {z : Vec n} (hz : ‖z‖ ≤ 1) : zCutoff n z = 1 :=
  (exists_zCutoff n).choose_spec.2.2.2 z hz

/-- The cutoff at scale `N + 1`. -/
def zCutoffN (n N : ℕ) (z : Vec n) : ℝ := zCutoff n (((N : ℝ) + 1)⁻¹ • z)

theorem contDiff_zCutoffN (n N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (zCutoffN n N) :=
  (contDiff_zCutoff n).comp (contDiff_const_smul _)

theorem hasCompactSupport_zCutoffN (n N : ℕ) : HasCompactSupport (zCutoffN n N) := by
  have hne : ((N : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  exact (hasCompactSupport_zCutoff n).comp_homeomorph (Homeomorph.smulOfNeZero _ hne)

theorem zCutoffN_mem_Icc (n N : ℕ) (z : Vec n) : 0 ≤ zCutoffN n N z ∧ zCutoffN n N z ≤ 1 :=
  zCutoff_mem_Icc n _

theorem zCutoffN_eq_one {n N : ℕ} {z : Vec n} (hz : ‖z‖ ≤ (N : ℝ) + 1) :
    zCutoffN n N z = 1 := by
  apply zCutoff_eq_one
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-- The cutoff datum `F(y) χ_N(z)` as a bounded Borel kinetic datum. -/
def cutoffDatum (F : BoundedBorel (Vec n)) (N : ℕ) : BoundedBorel (EvolutionAmbientState n) :=
  ⟨fun x => F x.1 * zCutoffN n N x.2,
    ⟨(F.measurable.comp measurable_fst).mul
      ((contDiff_zCutoffN n N).continuous.measurable.comp measurable_snd),
    by
      obtain ⟨C, hC0, hC⟩ := F.exists_bound
      refine ⟨C, hC0, fun x => ?_⟩
      rw [abs_mul]
      calc |F x.1| * |zCutoffN n N x.2| ≤ C * 1 := by
            refine mul_le_mul (hC x.1) ?_ (abs_nonneg _) hC0
            rw [abs_of_nonneg (zCutoffN_mem_Icc n N x.2).1]
            exact (zCutoffN_mem_Icc n N x.2).2
        _ = C := mul_one C⟩⟩

/-- The `z`-independent datum `F(y)` as a bounded Borel kinetic datum. -/
def lowerDatum (F : BoundedBorel (Vec n)) : BoundedBorel (EvolutionAmbientState n) :=
  F.pullback Prod.fst measurable_fst

@[simp] theorem cutoffDatum_apply (F : BoundedBorel (Vec n)) (N : ℕ)
    (x : EvolutionAmbientState n) : cutoffDatum F N x = F x.1 * zCutoffN n N x.2 := rfl

@[simp] theorem lowerDatum_apply (F : BoundedBorel (Vec n)) (x : EvolutionAmbientState n) :
    lowerDatum F x = F x.1 := rfl

/-- The cutoff data are smooth compactly supported terminal data in the open fiber. -/
theorem cutoffDatum_isSmoothCompact {Ω : Set (Vec n)} {γ : ℝ → Vec n} {τ : ℝ}
    {F : BoundedBorel (Vec n)}
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum Ω γ τ F) (N : ℕ) :
    IsSmoothCompactTerminalDatum Ω γ τ (cutoffDatum F N) := by
  have hsub : tsupport (cutoffDatum F N : EvolutionAmbientState n → ℝ) ⊆
      tsupport (F : Vec n → ℝ) ×ˢ tsupport (zCutoffN n N) := by
    have h : Function.support (cutoffDatum F N : EvolutionAmbientState n → ℝ) ⊆
        Function.support (F : Vec n → ℝ) ×ˢ Function.support (zCutoffN n N) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · intro h0
        exact hx (by simp [h0])
      · intro h0
        exact hx (by simp [h0])
    refine (closure_mono h).trans ?_
    rw [closure_prod_eq]
    exact Subset.rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (hF.1.comp contDiff_fst).mul ((contDiff_zCutoffN n N).comp contDiff_snd)
  · exact ((hF.2.1.prod (hasCompactSupport_zCutoffN n N))).of_isClosed_subset
      (isClosed_tsupport _) hsub
  · intro x hx
    exact ⟨hF.2.2 (hsub hx).1, mem_univ _⟩

/-- A cutoff datum is bounded by the bound of `F`. -/
theorem abs_cutoffDatum_le {F : BoundedBorel (Vec n)} {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hC0 : 0 ≤ C) (N : ℕ) (x : EvolutionAmbientState n) : |cutoffDatum F N x| ≤ C := by
  rw [cutoffDatum_apply, abs_mul]
  calc |F x.1| * |zCutoffN n N x.2| ≤ C * 1 := by
        refine mul_le_mul (hC x.1) ?_ (abs_nonneg _) hC0
        rw [abs_of_nonneg (zCutoffN_mem_Icc n N x.2).1]
        exact (zCutoffN_mem_Icc n N x.2).2
    _ = C := mul_one C

/-- A large transported coordinate has large Euclidean norm square. -/
theorem sq_lt_vecNormSq_of_lt_norm {z : Vec n} {r : ℝ} (hr : 0 ≤ r) (hz : r < ‖z‖) :
    r ^ 2 < vecNormSq z := by
  by_contra hcon
  push Not at hcon
  have : ‖z‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by linarith [sq_apply_le_vecNormSq z i]) hr
  linarith

/-- The quadratic tail bound for the difference of two cutoff data. -/
theorem abs_cutoffDatum_sub_le {F : BoundedBorel (Vec n)} {C : ℝ} (hC : ∀ x, |F x| ≤ C)
    (hC0 : 0 ≤ C) {N M : ℕ} (hNM : N ≤ M) (x : EvolutionAmbientState n) :
    |cutoffDatum F M x - cutoffDatum F N x| ≤
      C / ((N : ℝ) + 1) ^ 2 * (1 + vecNormSq x.1 + vecNormSq x.2) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hRHS : 0 ≤ C / ((N : ℝ) + 1) ^ 2 * (1 + vecNormSq x.1 + vecNormSq x.2) := by
    have := vecNormSq_nonneg x.1
    have := vecNormSq_nonneg x.2
    positivity
  have hdiff : cutoffDatum F M x - cutoffDatum F N x =
      F x.1 * (zCutoffN n M x.2 - zCutoffN n N x.2) := by
    simp
    ring
  rw [hdiff, abs_mul]
  by_cases hz : ‖x.2‖ ≤ (N : ℝ) + 1
  · have hz' : ‖x.2‖ ≤ (M : ℝ) + 1 := hz.trans (by
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      linarith)
    rw [zCutoffN_eq_one hz, zCutoffN_eq_one hz']
    simpa using hRHS
  · push Not at hz
    have hsq := sq_lt_vecNormSq_of_lt_norm hN.le hz
    have h1 : |zCutoffN n M x.2 - zCutoffN n N x.2| ≤ 1 := by
      have := zCutoffN_mem_Icc n M x.2
      have := zCutoffN_mem_Icc n N x.2
      rw [abs_le]
      constructor <;> linarith
    have h2 : 1 ≤ vecNormSq x.2 / ((N : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : vecNormSq x.2 / ((N : ℝ) + 1) ^ 2 ≤
        (1 + vecNormSq x.1 + vecNormSq x.2) / ((N : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := vecNormSq_nonneg x.1
      linarith
    calc |F x.1| * |zCutoffN n M x.2 - zCutoffN n N x.2| ≤ C * 1 :=
          mul_le_mul (hC x.1) h1 (abs_nonneg _) hC0
      _ ≤ C * ((1 + vecNormSq x.1 + vecNormSq x.2) / ((N : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hC0
      _ = _ := by ring

end Cutoff

section Comparison

variable {n : ℕ}

/-- **Growth tail comparison** (Proposition 2.1, `ε = 0`).  There is a constant `C`
depending only on `Λ`, `b 0` and `L_b` such that, for classical terminal solutions `u₁, u₂` whose
terminal data satisfy `F₁ - F₂ ≤ c (1 + |y|² + |z|²)` over the closed fiber, one has
`u₁ - u₂ ≤ c Φ_τ` on the whole past closed cylinder, `Φ_τ = e^{C(τ-σ)}(1 + |y|² + |z|²)`. -/
theorem classical_sub_le_growthBarrier {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : ℝ) (F₁ F₂ : BoundedBorel (EvolutionAmbientState n))
      (u₁ u₂ : KineticPoint n → ℝ) (c : ℝ), 0 ≤ c →
      IsClassicalTerminalSolution Ω γ B b τ F₁ u₁ →
      IsClassicalTerminalSolution Ω γ B b τ F₂ u₂ →
      (∀ x : EvolutionAmbientState n, x.1 ∈ closure (movingDomain Ω γ τ) →
        F₁ x - F₂ x ≤ c * (1 + vecNormSq x.1 + vecNormSq x.2)) →
      ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p - u₂ p ≤ c * growthBarrier C τ p := by
  obtain ⟨C, hC0, hCΦ⟩ := exists_growthConstant (fun σ y z => (hB σ y z).2) hb
  refine ⟨C, hC0, fun τ F₁ F₂ u₁ u₂ c hc h₁ h₂ hF p₀ hp₀ => ?_⟩
  have h₁' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₁ u₁).2 h₁
  have h₂' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₂ u₂).2 h₂
  have hslab : ∀ a, movingClosedSlab Ω γ a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω γ a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  obtain ⟨C₁, -, hC₁⟩ := h₁'.1
  obtain ⟨C₂, -, hC₂⟩ := h₂'.1
  have hp₀slab : p₀ ∈ movingClosedSlab Ω γ p₀.time τ := ⟨le_rfl, hp₀.1, hp₀.2⟩
  have hres := growth_comparison (a := p₀.time) (T := τ)
    (u := fun q => u₁ q - u₂ q - c * growthBarrier C τ q) hΩ hγ hlam hB hb le_rfl zero_le_one
    ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀slab
  · linarith
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have h1 := hC₁ p (hslab _ hp)
    have h2 := hC₂ p (hslab _ hp)
    have h3 := le_abs_self (u₁ p)
    have h4 := neg_abs_le (u₂ p)
    have h5 := mul_nonneg hc (growthBarrier_pos C τ p).le
    show u₁ p - u₂ p - c * growthBarrier C τ p ≤ C₁ + C₂
    linarith
  · exact ((h₁'.2.1.mono (hslab _)).sub (h₂'.2.1.mono (hslab _))).sub
      (continuousOn_const.mul (continuous_growthBarrier C τ).continuousOn)
  · intro p hp
    exact ((h₁'.isSliceRegularAt hΩ hγ (hact _ hp)).sub
      (h₂'.isSliceRegularAt hΩ hγ (hact _ hp))).sub
      ((isSliceRegularAt_growthBarrier C τ p).const_mul c)
  · intro p hp
    have hr₁ := h₁'.isSliceRegularAt hΩ hγ (hact _ hp)
    have hr₂ := h₂'.isSliceRegularAt hΩ hγ (hact _ hp)
    have hrΦ := (isSliceRegularAt_growthBarrier C τ p).const_mul c
    rw [viscousTransportedOperator_sub (hr₁.sub hr₂) hrΦ, viscousTransportedOperator_sub hr₁ hr₂,
      viscousTransportedOperator_const_mul c (isSliceRegularAt_growthBarrier C τ p),
      h₁'.2.2.2.1 p (hact _ hp), h₂'.2.2.2.1 p (hact _ hp)]
    have hΦ := hCΦ 0 le_rfl zero_le_one τ p
    have hΦpos := growthBarrier_pos C τ p
    nlinarith
  · intro p hp hpT
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have hF' := hF (p.position, p.velocity) hterm.2
    have e1 := h₁'.2.2.2.2.1 p hterm
    have e2 := h₂'.2.2.2.2.1 p hterm
    have hΦτ : growthBarrier C τ p = 1 + vecNormSq p.position + vecNormSq p.velocity := by
      unfold growthBarrier radialSq
      rw [hpT]
      simp
      ring
    show u₁ p - u₂ p - c * growthBarrier C τ p ≤ 0
    rw [hΦτ]
    linarith
  · intro p hp hfr
    have hlat : p ∈ evolutionLateralFrontier Ω γ τ := ⟨hp.2.1, hfr⟩
    show u₁ p - u₂ p - c * growthBarrier C τ p ≤ 0
    rw [h₁'.2.2.2.2.2 p hlat, h₂'.2.2.2.2.2 p hlat]
    have h5 := mul_nonneg hc (growthBarrier_pos C τ p).le
    linarith

end Comparison
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set MeasureTheory
section Scalar

variable {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n} {B : FullKineticCoefficient n}
  {b : Vec n → Vec n} {τ : ℝ} {F : BoundedBorel (Vec n)}

theorem classicalGradient_const_eq_zero (c : ℝ) (x : Vec n) :
    classicalGradient (fun _ : Vec n => c) x = 0 := by
  ext i
  simp [classicalGradient]

/-- A classical scalar terminal solution, lifted along `(σ, y, z) ↦ (σ, y)`, is a classical
kinetic terminal solution for the `z`-independent datum, when `B` does not depend on `z`. -/
theorem ParabolicProbe.IsClassicalScalarTerminalSolution.toKinetic
    {W : TimeVelocity n → ℝ}
    (hBz : ∀ (σ : ℝ) (y z z' : Vec n), B σ y z = B σ y z')
    (hW : ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F W) :
    IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F)
      (fun p => W (p.time, p.position)) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hW
  have hpr : Continuous (fun p : KineticPoint n => (p.time, p.position)) :=
    continuous_time.prodMk continuous_position
  refine ⟨⟨C, hC0, fun p hp => hC _ hp⟩, hcont.comp hpr.continuousOn (fun p hp => hp), ?_, ?_,
    ?_, ?_⟩
  · have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec n × Vec n) => (q.1, q.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact hsmooth.comp h2.contDiffOn (fun q hq => hq)
  · intro p hp
    have h0 := hop (p.time, p.position) hp
    have hz : kineticVelocityGradient (fun p : KineticPoint n => W (p.time, p.position)) p = 0 :=
      classicalGradient_const_eq_zero (n := n) (W (p.time, p.position)) p.velocity
    have hv1 : vecDot (b p.position) (0 : Vec n) = 0 := by simp [vecDot]
    have hv2 : ∀ g : Vec n,
        vecDot ((0 : ℝ → Vec n → Vec n) p.time p.position) g = 0 := by
      intro g
      simp [vecDot]
    rw [transportedForwardOperator_apply, hz, hv1, fullKineticCoefficientAt_apply,
      hBz p.time p.position p.velocity 0, add_zero]
    rw [scalarParabolicOperator_apply, hv2, add_zero] at h0
    exact h0
  · intro p hp
    exact hterm (p.time, p.position) hp
  · intro p hp
    exact hlat (p.time, p.position) hp

/-- A classical kinetic terminal solution of the `z`-independent datum which does not depend on
`z` on the past closed cylinder restricts, at `z = 0`, to a classical scalar terminal solution. -/
theorem IsClassicalTerminalSolution.toScalar
    {V : KineticPoint n → ℝ}
    (hV : IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F) V)
    (hz : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, V p = V ⟨p.time, p.position, 0⟩) :
    ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F
      (fun q => V ⟨q.1, q.2, 0⟩) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hV
  have hin : ∀ q : TimeVelocity n,
      q ∈ ParabolicProbe.scalarPastClosedCylinder Ω γ τ →
        (⟨q.1, q.2, 0⟩ : KineticPoint n) ∈ evolutionPastClosedCylinder Ω γ τ :=
    fun q hq => hq
  have hemb : Continuous (fun q : TimeVelocity n => (⟨q.1, q.2, 0⟩ : KineticPoint n)) :=
    (KineticPoint.homeomorphProd n).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  refine ⟨⟨C, hC0, fun q hq => hC _ (hin q hq)⟩, hcont.comp hemb.continuousOn hin, ?_, ?_, ?_, ?_⟩
  · have h2 : ContDiff ℝ (⊤ : ℕ∞)
        (fun q : TimeVelocity n => ((q.1, (q.2, (0 : Vec n))) :
          ℝ × (Vec n × Vec n))) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    exact hsmooth.comp h2.contDiffOn (fun q hq => hq)
  · intro q hq
    have h0 := hop ⟨q.1, q.2, 0⟩ hq
    have hconst : (fun v : Vec n => V ⟨q.1, q.2, v⟩) = fun _ => V ⟨q.1, q.2, 0⟩ := by
      funext v
      exact hz ⟨q.1, q.2, v⟩ ⟨hq.1.le, subset_closure hq.2⟩
    have hg : kineticVelocityGradient V ⟨q.1, q.2, 0⟩ = 0 := by
      show classicalGradient (fun v : Vec n => V ⟨q.1, q.2, v⟩) 0 = 0
      rw [hconst]
      exact classicalGradient_const_eq_zero _ _
    have hv1 : vecDot (b q.2) (0 : Vec n) = 0 := by simp [vecDot]
    have hv2 : ∀ g : Vec n,
        vecDot ((0 : ℝ → Vec n → Vec n) q.1 q.2) g = 0 := by
      intro g
      simp [vecDot]
    rw [transportedForwardOperator_apply, hg] at h0
    change kineticTimeDerivative V ⟨q.1, q.2, 0⟩ +
      matrixContraction (B q.1 q.2 0) (diffusedHessian V ⟨q.1, q.2, 0⟩) +
        vecDot (b q.2) (0 : Vec n) = 0 at h0
    rw [hv1, add_zero] at h0
    rw [scalarParabolicOperator_apply, hv2, add_zero]
    exact h0
  · intro q hq
    have := hterm ⟨q.1, q.2, 0⟩ hq
    simpa using this
  · intro q hq
    exact hlat ⟨q.1, q.2, 0⟩ hq

end Scalar
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped Topology MatrixOrder
/-- Interior raw coordinates of a finite past moving slab. -/
def evolutionFiniteInteriorRaw (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (a τ : ℝ) : Set (ℝ × (Vec n × Vec n)) :=
  {q | a < q.1 ∧ q ∈ evolutionPastInteriorRaw Ω γ τ}

/-- A bounded classical viscous solution on a finite slab, without lower-time data. -/
def IsClassicalViscousFiniteSolution (Ω : Set (Vec n))
    (γ : ℝ → Vec n) (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (ε a τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n))
    (u : KineticPoint n → ℝ) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ movingClosedSlab Ω γ a τ, |u p| ≤ C) ∧
    ContinuousOn u (movingClosedSlab Ω γ a τ) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => u ⟨q.1, q.2.1, q.2.2⟩)
      (evolutionFiniteInteriorRaw Ω γ a τ) ∧
    (∀ p ∈ movingActiveSlab Ω γ a τ, a < p.time →
      viscousTransportedOperator B b ε u p = 0) ∧
    (∀ p ∈ evolutionTerminalClosure Ω γ τ, u p = F (p.position, p.velocity)) ∧
    (∀ p ∈ movingClosedSlab Ω γ a τ,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p = 0)

/-- The strict finite-slab interior is open. -/
theorem isOpen_evolutionFiniteInteriorRaw {Ω : Set (Vec n)}
    (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ) (a τ : ℝ) :
    IsOpen (evolutionFiniteInteriorRaw Ω γ a τ) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_evolutionPastInteriorRaw hΩ hγ τ)

/-- Finite-slab smoothness supplies slice regularity strictly above the lower time. -/
theorem IsClassicalViscousFiniteSolution.isSliceRegularAt
    {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n} (hγ : Continuous γ)
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} {ε a τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalViscousFiniteSolution Ω γ B b ε a τ F u)
    {p : KineticPoint n} (hp : p ∈ movingActiveSlab Ω γ a τ) (ha : a < p.time) :
    IsSliceRegularAt u p := by
  apply IsSliceRegularAt.of_contDiffAt
  have hmem : (p.time, p.position, p.velocity) ∈ evolutionFiniteInteriorRaw Ω γ a τ :=
    ⟨ha, hp.2⟩
  exact (hu.2.2.1.contDiffAt
    ((isOpen_evolutionFiniteInteriorRaw hΩ hγ a τ).mem_nhds hmem)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

/-- Ordered data give comparison on the common finite past, above both lower endpoints. -/
theorem finite_classical_comparison {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a₁ a₂ τ : ℝ}
    {F₁ F₂ : BoundedBorel (EvolutionAmbientState n)} {u₁ u₂ : KineticPoint n → ℝ}
    (h₁ : IsClassicalViscousFiniteSolution Ω γ B b ε a₁ τ F₁ u₁)
    (h₂ : IsClassicalViscousFiniteSolution Ω γ B b ε a₂ τ F₂ u₂)
    (hF : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F₁ (y, z) ≤ F₂ (y, z)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ,
      a₁ < p.time → a₂ < p.time → u₁ p ≤ u₂ p := by
  intro p₀ hp₀ ha₁ ha₂
  have hs₁ : movingClosedSlab Ω γ p₀.time τ ⊆ movingClosedSlab Ω γ a₁ τ :=
    fun p hp => ⟨ha₁.le.trans hp.1, hp.2⟩
  have hs₂ : movingClosedSlab Ω γ p₀.time τ ⊆ movingClosedSlab Ω γ a₂ τ :=
    fun p hp => ⟨ha₂.le.trans hp.1, hp.2⟩
  have hr₁ : ∀ p ∈ movingActiveSlab Ω γ p₀.time τ, IsSliceRegularAt u₁ p :=
    fun p hp => h₁.isSliceRegularAt hΩ hγ ⟨ha₁.le.trans hp.1, hp.2⟩ (ha₁.trans_le hp.1)
  have hr₂ : ∀ p ∈ movingActiveSlab Ω γ p₀.time τ, IsSliceRegularAt u₂ p :=
    fun p hp => h₂.isSliceRegularAt hΩ hγ ⟨ha₂.le.trans hp.1, hp.2⟩ (ha₂.trans_le hp.1)
  obtain ⟨C₁, hC₁0, hC₁⟩ := h₁.1
  obtain ⟨C₂, hC₂0, hC₂⟩ := h₂.1
  have hres := growth_comparison (a := p₀.time) (T := τ) (u := fun q => u₁ q - u₂ q)
    hΩ hγ hlam hB hb hε0 hε1 ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀⟩
  · exact sub_nonpos.mp hres
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have h1 := (abs_le.mp (hC₁ p (hs₁ hp))).2
    have h2 := (abs_le.mp (hC₂ p (hs₂ hp))).1
    linarith
  · exact (h₁.2.1.mono hs₁).sub (h₂.2.1.mono hs₂)
  · exact fun p hp => (hr₁ p hp).sub (hr₂ p hp)
  · intro p hp
    rw [viscousTransportedOperator_sub (hr₁ p hp) (hr₂ p hp),
      h₁.2.2.2.1 p ⟨ha₁.le.trans hp.1, hp.2⟩ (ha₁.trans_le hp.1),
      h₂.2.2.2.1 p ⟨ha₂.le.trans hp.1, hp.2⟩ (ha₂.trans_le hp.1)]
    simp
  · intro p hp hpT
    have ht : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hpT ▸ hp.2.2⟩
    rw [h₁.2.2.2.2.1 p ht, h₂.2.2.2.2.1 p ht]
    exact sub_nonpos.mpr (hF _ _ ht.2)
  · intro p hp hfr
    rw [h₁.2.2.2.2.2 p (hs₁ hp) hfr, h₂.2.2.2.2.2 p (hs₂ hp) hfr]
    simp

/-- Finite-past uniqueness makes different lower-time constructions compatible. -/
theorem finite_classical_unique {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a₁ a₂ τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u₁ u₂ : KineticPoint n → ℝ}
    (h₁ : IsClassicalViscousFiniteSolution Ω γ B b ε a₁ τ F u₁)
    (h₂ : IsClassicalViscousFiniteSolution Ω γ B b ε a₂ τ F u₂) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ,
      a₁ < p.time → a₂ < p.time → u₁ p = u₂ p := by
  intro p hp ha₁ ha₂
  exact le_antisymm
    (finite_classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₁ h₂
      (fun _ _ _ => le_rfl) p hp ha₁ ha₂)
    (finite_classical_comparison hΩ hγ hlam hB hb hε0 hε1 h₂ h₁
      (fun _ _ _ => le_rfl) p hp ha₂ ha₁)
end

section
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open scoped Topology
section
variable {u v : Vec n → ℝ} {x : Vec n} (h : u =ᶠ[𝓝 x] v)
include h

/-- Equal scalar germs have equal classical gradient germs. -/
theorem pastGluing_gradient_germ : classicalGradient u =ᶠ[𝓝 x] classicalGradient v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  funext i
  exact congrArg (fun L : Vec n →L[ℝ] ℝ => L (basisVec i)) hy

/-- A scalar germ determines its gradient and differentiated-gradient values. -/
theorem pastGluing_gradient_hessian_eq :
    classicalGradient u x = classicalGradient v x ∧
      fderiv ℝ (classicalGradient u) x = fderiv ℝ (classicalGradient v) x :=
  ⟨(pastGluing_gradient_germ h).eq_of_nhds, (pastGluing_gradient_germ h).fderiv_eq⟩

end

/-- Equal kinetic germs have equal viscous operator values, without regularity assumptions. -/
theorem viscousTransportedOperator_congr_germ
    (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    {u v : KineticPoint n → ℝ} {p : KineticPoint n} (h : u =ᶠ[𝓝 p] v) :
    viscousTransportedOperator B b ε u p = viscousTransportedOperator B b ε v p := by
  have ht : (fun s => u ⟨s, p.position, p.velocity⟩) =ᶠ[𝓝 p.time]
      (fun s => v ⟨s, p.position, p.velocity⟩) :=
    h.comp_tendsto ((KineticPoint.continuous_mk continuous_id continuous_const
      continuous_const).tendsto p.time)
  have hy :=
    h.comp_tendsto ((KineticPoint.continuous_mk continuous_const continuous_id
      continuous_const).tendsto p.position)
  have hz : (fun z => u ⟨p.time, p.position, z⟩) =ᶠ[𝓝 p.velocity]
      (fun z => v ⟨p.time, p.position, z⟩) :=
    h.comp_tendsto ((KineticPoint.continuous_mk continuous_const continuous_const
      continuous_id).tendsto p.velocity)
  have ey := pastGluing_gradient_hessian_eq hy
  have ez := pastGluing_gradient_hessian_eq hz
  have hd : diffusedHessian u p = diffusedHessian v p := by
    ext i j
    simp only [diffusedHessian_apply, kineticPositionGradient]
    exact congrArg (fun L : Vec n →L[ℝ] Vec n => L (basisVec i) j) ey.2
  simp only [viscousTransportedOperator, transportedForwardOperator, kineticTimeDerivative,
    kineticVelocityGradient, kineticVelocityHessian, ht.deriv_eq, hd, ez.1, ez.2]
end

end HypoellipticAleksandrov.KineticAleksandrov
