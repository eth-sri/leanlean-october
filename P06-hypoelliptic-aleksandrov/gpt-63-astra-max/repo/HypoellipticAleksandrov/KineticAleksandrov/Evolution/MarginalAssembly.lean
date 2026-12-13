module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ClassicalTerminalLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.CompositionTrace
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Transported cutoffs and the growth tail comparison (outside context)

Companion paper, Proposition 2.1 (marginal smoothness).  For a smooth compactly
supported scalar datum `F` the cutoff data `F_N(y, z) = F(y) χ(z / (N + 1))` are smooth compactly
supported kinetic data supported in the open terminal fiber, and the data difference
`F_M - F_N` (`M ≥ N`) is bounded by `‖F‖ (1 + |y|² + |z|²) / (N + 1)²`.  The growth comparison
(Proposition 2.1) turns an inequality of terminal data of this form into
`u₁ - u₂ ≤ c Φ_τ` on the whole past closed cylinder.

* `zCutoff`, `zCutoffN`: the transported-coordinate cutoffs.
* `cutoffDatum`, `lowerDatum`: `F(y) χ_N(z)` and `F(y)` as bounded Borel kinetic data.
* `cutoffDatum_isSmoothCompact`: the cutoff data are admissible smooth compact terminal data.
* `abs_cutoffDatum_sub_le`: the quadratic tail bound for the data difference.
* `classical_sub_le_growthBarrier`: the growth tail comparison for classical solutions.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set MeasureTheory
open scoped Topology MatrixOrder

section Cutoff

variable {n : ℕ}

section
variable (n : ℕ)

/-- A smooth bump in the transported coordinate: equal to one on the unit ball, supported in the
ball of radius two, with values in `[0, 1]`. -/
theorem exists_zCutoff :
    ∃ χ : PDE.Vec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∀ z, ‖z‖ ≤ 1 → χ z = 1 := by
  obtain ⟨f, hs, hc, -, h01, h1⟩ := HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.exists_smooth_cutoff
    (C := Metric.closedBall (0 : PDE.Vec n) 1) (V := Metric.ball 0 2)
    (isCompact_closedBall 0 1) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (by norm_num))
  exact ⟨f, hs, hc, h01, fun z hz => h1 z (by simpa using hz)⟩

/-- The chosen bump. -/
def zCutoff : PDE.Vec n → ℝ := (exists_zCutoff n).choose

theorem zCutoff_mem_Icc z : 0 ≤ zCutoff n z ∧ zCutoff n z ≤ 1 :=
  (exists_zCutoff n).choose_spec.2.2.1 z

theorem zCutoff_eq_one {z} (hz : ‖z‖ ≤ 1) : zCutoff n z = 1 :=
  (exists_zCutoff n).choose_spec.2.2.2 z hz

end

/-- The cutoff at scale `N + 1`. -/
def zCutoffN (n N : ℕ) (z : PDE.Vec n) : ℝ := zCutoff n (((N : ℝ) + 1)⁻¹ • z)

theorem contDiff_zCutoffN n N : ContDiff ℝ (⊤ : ℕ∞) (zCutoffN n N) :=
  (exists_zCutoff n).choose_spec.1.comp (contDiff_const_smul _)

theorem hasCompactSupport_zCutoffN n N : HasCompactSupport (zCutoffN n N) := by
  have hne : ((N : ℝ) + 1)⁻¹ ≠ 0 := by positivity
  exact (exists_zCutoff n).choose_spec.2.1.comp_homeomorph (Homeomorph.smulOfNeZero _ hne)

theorem zCutoffN_mem_Icc n N z : 0 ≤ zCutoffN n N z ∧ zCutoffN n N z ≤ 1 :=
  zCutoff_mem_Icc n _

theorem zCutoffN_eq_one {n N : ℕ} {z} (hz : ‖z‖ ≤ N + 1) :
    zCutoffN n N z = 1 := by
  apply zCutoff_eq_one
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  bound

/-- The cutoff datum `F(y) χ_N(z)` as a bounded Borel kinetic datum. -/
def cutoffDatum (F : BoundedBorel (PDE.Vec n)) (N : ℕ) : BoundedBorel (EvolutionAmbientState n) :=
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
def lowerDatum (F : BoundedBorel (PDE.Vec n)) : BoundedBorel (EvolutionAmbientState n) :=
  F.pullback Prod.fst measurable_fst

@[simp] theorem cutoffDatum_apply F N
    x : cutoffDatum F N x = F x.1 * zCutoffN n N x.2 := rfl

@[simp] theorem lowerDatum_apply F (x : EvolutionAmbientState n) :
    lowerDatum F x = F x.1 := rfl

/-- The cutoff data are smooth compactly supported terminal data in the open fiber. -/
theorem cutoffDatum_isSmoothCompact {Ω} {γ : ℝ → PDE.Vec n} {τ}
    {F}
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum Ω γ τ F) N :
    IsSmoothCompactTerminalDatum Ω γ τ (cutoffDatum F N) := by
  have hsub : tsupport (cutoffDatum F N) ⊆
      tsupport F ×ˢ tsupport (zCutoffN n N) := by
    have h : Function.support (cutoffDatum F N) ⊆
        Function.support F ×ˢ Function.support (zCutoffN n N) := by
      simp_all
    refine (closure_mono h).trans ?_
    rw [closure_prod_eq]
    exact Subset.rfl
  refine ⟨?_, ?_, ?_⟩
  · exact (hF.1.comp contDiff_fst).mul ((contDiff_zCutoffN n N).comp contDiff_snd)
  · exact (hF.2.1.prod (hasCompactSupport_zCutoffN n N)).of_isClosed_subset
      (isClosed_tsupport _) hsub
  · intro x hx
    exact ⟨hF.2.2 (hsub hx).1, mem_univ _⟩

/-- A cutoff datum is bounded by the bound of `F`. -/
theorem abs_cutoffDatum_le {F} {C} (hC : ∀ x, |F x| ≤ C)
    (hC0 : 0 ≤ C) N (x : EvolutionAmbientState n) : |cutoffDatum F N x| ≤ C := by
  rw [cutoffDatum_apply, abs_mul]
  calc |F x.1| * |zCutoffN n N x.2| ≤ C * 1 := by
        refine mul_le_mul (hC x.1) ?_ (abs_nonneg _) hC0
        rw [abs_of_nonneg (zCutoffN_mem_Icc n N x.2).1]
        exact (zCutoffN_mem_Icc n N x.2).2
    _ = C := mul_one C

/-- A large transported coordinate has large Euclidean norm square. -/
theorem sq_lt_vecNormSq_of_lt_norm {z : PDE.Vec n} {r} (hr : 0 ≤ r) (hz : r < ‖z‖) :
    r ^ 2 < PDE.vecNormSq z := by
  by_contra hcon
  push Not at hcon
  have : ‖z‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr]
    intro i
    exact abs_le_of_sq_le_sq (by linarith [PDE.sq_apply_le_vecNormSq z i]) hr
  linarith

/-- The quadratic tail bound for the difference of two cutoff data. -/
theorem abs_cutoffDatum_sub_le {F} {C} (hC : ∀ x, |F x| ≤ C)
    (hC0 : 0 ≤ C) {N M} (hNM : N ≤ M) (x : EvolutionAmbientState n) :
    |cutoffDatum F M x - cutoffDatum F N x| ≤
      C / (N + 1) ^ 2 * (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) := by
  have hN : 0 < (N : ℝ) + 1 := by positivity
  have hRHS : 0 ≤ C / ((N : ℝ) + 1) ^ 2 * (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) := by
    have := PDE.vecNormSq_nonneg x.1
    have := PDE.vecNormSq_nonneg x.2
    positivity
  have hdiff : cutoffDatum F M x - cutoffDatum F N x =
      F x.1 * (zCutoffN n M x.2 - zCutoffN n N x.2) := by
    simp [cutoffDatum_apply]
    ring
  rw [hdiff, abs_mul]
  by_cases hz : ‖x.2‖ ≤ (N : ℝ) + 1
  · rw [zCutoffN_eq_one hz, zCutoffN_eq_one (hz.trans (by
      have : (N : ℝ) ≤ M := by exact_mod_cast hNM
      linarith))]
    simpa using hRHS
  · push Not at hz
    have hsq := sq_lt_vecNormSq_of_lt_norm hN.le hz
    have h1 : |zCutoffN n M x.2 - zCutoffN n N x.2| ≤ 1 := by
      have := zCutoffN_mem_Icc n M x.2
      have := zCutoffN_mem_Icc n N x.2
      rw [abs_le]
      constructor <;> linarith
    have h2 : 1 ≤ PDE.vecNormSq x.2 / ((N : ℝ) + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : PDE.vecNormSq x.2 / ((N : ℝ) + 1) ^ 2 ≤
        (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) / ((N : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := PDE.vecNormSq_nonneg x.1
      linarith
    calc |F x.1| * |zCutoffN n M x.2 - zCutoffN n N x.2| ≤ C * 1 :=
          mul_le_mul (hC x.1) h1 (abs_nonneg _) hC0
      _ ≤ C * ((1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2) / ((N : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hC0
      _ = _ := by ring

end Cutoff

section Comparison

variable {n : ℕ}

/-- **Growth tail comparison** (Proposition 2.1, `ε = 0`).  There is a constant `C`
depending only on `Λ`, `b 0` and `L_b` such that, for classical terminal solutions `u₁, u₂` whose
terminal data satisfy `F₁ - F₂ ≤ c (1 + |y|² + |z|²)` over the closed fiber, one has
`u₁ - u₂ ≤ c Φ_τ` on the whole past closed cylinder, `Φ_τ = e^{C(τ-σ)}(1 + |y|² + |z|²)`. -/
theorem classical_sub_le_growthBarrier {Ω} (hΩ : IsOpen Ω)
    {γ} (hγ : Continuous γ) {lam Lam} (hlam : 0 < lam)
    {B} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb}
    {b} (hb : HasEuclideanLipschitzDrift Lb b) :
    ∃ C, 0 ≤ C ∧ ∀ τ F₁ F₂
      u₁ u₂ c, 0 ≤ c →
      IsClassicalTerminalSolution Ω γ B b τ F₁ u₁ →
      IsClassicalTerminalSolution Ω γ B b τ F₂ u₂ →
      (∀ x : EvolutionAmbientState n, x.1 ∈ closure (movingDomain Ω γ τ) →
        F₁ x - F₂ x ≤ c * (1 + PDE.vecNormSq x.1 + PDE.vecNormSq x.2)) →
      ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p - u₂ p ≤ c * growthBarrier C τ p := by
  obtain ⟨C, hC0, hCΦ⟩ :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → ∀ T p,
    viscousTransportedOperator B b ε (growthBarrier C T) p ≤ -growthBarrier C T p := by
    refine ⟨growthConstant n Lam (PDE.vecEuclideanNorm (b 0)) Lb, ?_, ?_⟩
    · unfold growthConstant
      have : 0 ≤ PDE.vecEuclideanNorm (b 0) := PDE.vecEuclideanNorm_nonneg _
      bound
    · intro ε _ hε1 T p
      exact viscousTransportedOperator_growthBarrier_le hε1 (fun σ y z => (hB σ y z).2) hb T p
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
    rw [viscousTransportedOperator_sub (hr₁.sub hr₂) ((isSliceRegularAt_growthBarrier C τ p).const_mul c), viscousTransportedOperator_sub hr₁ hr₂,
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
    have hΦτ : growthBarrier C τ p = 1 + PDE.vecNormSq p.position + PDE.vecNormSq p.velocity := by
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

end HypoellipticAleksandrov.KineticAleksandrov

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set MeasureTheory Evolution
open scoped Topology MatrixOrder

/-!
# The cutoff limit is a classical solution (Proposition 2.1)

Let `F` be a smooth compactly supported scalar datum and `u_N` classical terminal solutions for the
cutoff data `F_N(y, z) = F(y) χ((z)/(N+1))`.  By the growth tail comparison
(`classical_sub_le_growthBarrier`) the sequence `u_N(p)` is Cauchy at EVERY point of the past closed
cylinder, with `|V - u_N| ≤ ‖F‖ Φ_τ / (N + 1)²`; hence the limit `V` is a locally uniform limit of
functions continuous on the closed cylinder and is itself continuous there, including the terminal
and lateral faces (continuity BEFORE Hörmander).  The weak equation passes to the limit by bounded
convergence; the Hörmander input `` gives a smooth representative, which coincides with
the continuous `V` everywhere.  The limit is a classical terminal solution for the `z`-independent
datum `F(y)`; no covariance and no hypothesis on `B` beyond the standing ones are used.
-/

theorem tendsto_quadratic_tail K :
    Tendsto (fun N : ℕ => K / ((N : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))

/-- A sequence with the quadratic tail bound `|a M - a N| ≤ K / (N+1)²` (`M ≥ N`) is Cauchy. -/
theorem cauchySeq_of_quadratic_tail {a} {K}
    (h : ∀ N M : ℕ, N ≤ M → |a M - a N| ≤ K / ((N : ℝ) + 1) ^ 2) : CauchySeq a := by
  refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (K / ((N : ℝ) + 1) ^ 2)) ?_ ?_
  · intro n m N hn hm
    have h1 := h N n hn
    have h2 := h N m hm
    rw [Real.dist_eq]
    calc |a n - a m| ≤ |a n - a N| + |a N - a m| := abs_sub_le _ _ _
      _ = |a n - a N| + |a m - a N| := by rw [abs_sub_comm (a N) (a m)]
      _ ≤ 2 * (K / ((N : ℝ) + 1) ^ 2) := by linarith
  · simpa using (tendsto_quadratic_tail K).const_mul 2

/-- **Cutoff limit** (Proposition 2.1).  The pointwise limit of classical
solutions `u_N` of the cutoff data `F(y) χ_N(z)` exists on the past closed cylinder and is a
classical terminal solution for the `z`-independent datum `F(y)`. -/
theorem exists_cutoff_limit_classical
    n (hn : 1 ≤ n) lam Lam m L_b
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hm : 0 < m) (hmLb : m ≤ L_b)
    Ω γ
    B b
    (hΩ : IsAdmissibleEvolutionDomain Ω) (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b) (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    τ F C (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (u : ℕ → KineticPoint n → ℝ)
    (hu : ∀ N, IsClassicalTerminalSolution Ω γ B b τ (cutoffDatum F N) (u N))
    (hbd : ∀ N, ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u N p| ≤ C) :
    ∃ V,
      (∀ p ∈ evolutionPastClosedCylinder Ω γ τ, Tendsto (fun N => u N p) atTop (𝓝 (V p))) ∧
      IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F) V := by
  let : SecondCountableTopology (KineticPoint n) :=
    (KineticPoint.homeomorphProd n).isEmbedding.secondCountableTopology
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  let S := evolutionPastClosedCylinder Ω γ τ
  let U := evolutionPastOpenCylinder Ω γ τ
  have hU := isOpen_evolutionPastOpenCylinder hΩo hγ.1 τ
  have hUS : U ⊆ S := fun p hp => ⟨hp.1.le, subset_closure hp.2⟩
  obtain ⟨Ct, hCt0, hCt⟩ := classical_sub_le_growthBarrier hΩo hγ.1 hlam hB_ell hb_lipschitz
  -- tail bound
  have hTail : ∀ N M, N ≤ M → ∀ p ∈ S,
      |u M p - u N p| ≤ C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N M hNM p hp
    have hc : 0 ≤ C / ((N : ℝ) + 1) ^ 2 := by positivity
    have h1 := hCt τ (cutoffDatum F M) (cutoffDatum F N) (u M) (u N) _ hc (hu M) (hu N)
      (fun x _ => (le_abs_self _).trans (abs_cutoffDatum_sub_le hC hC0 hNM x)) p hp
    have h2 := hCt τ (cutoffDatum F N) (cutoffDatum F M) (u N) (u M) _ hc (hu N) (hu M)
      (fun x _ => (le_abs_self _).trans (by
          rw [abs_sub_comm]
          exact abs_cutoffDatum_sub_le hC hC0 hNM x)) p hp
    rw [abs_le]
    constructor <;> linarith
  have hlimex := fun p hp =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_quadratic_tail (fun N M hNM => by
        have := hTail N M hNM p hp
        rwa [div_mul_eq_mul_div] at this))
  let V := fun p => limUnder atTop (u · p)
  have hV := fun p hp =>
    tendsto_nhds_limUnder (hlimex p hp)
  -- the limit is bounded and satisfies the tail bound
  have hVbd := fun p hp =>
    le_of_tendsto' (hV p hp).abs (hbd · p hp)
  have hVtail : ∀ N, ∀ p ∈ S,
      |V p - u N p| ≤ C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ p := by
    intro N p hp
    refine le_of_tendsto ((hV p hp).sub_const (u N p) |>.abs) ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hTail N M hM p hp
  -- continuity on the closed cylinder
  have hcont : ContinuousOn V S := by
    have hloc : TendstoLocallyUniformlyOn u V atTop S := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      refine ⟨S ∩ {q | growthBarrier Ct τ q < growthBarrier Ct τ x + 1}, ?_, ?_⟩
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          ((continuous_growthBarrier Ct τ).continuousAt.eventually_lt continuousAt_const
            (lt_add_one _) |>.mono fun q hq => hq))
      · filter_upwards [(tendsto_quadratic_tail (C * (growthBarrier Ct τ x + 1))).eventually (gt_mem_nhds hε)] with N hN y hy
        rw [Real.dist_eq]
        have h1 := hVtail N y hy.1
        have h2 : C / ((N : ℝ) + 1) ^ 2 * growthBarrier Ct τ y ≤
            C * (growthBarrier Ct τ x + 1) / ((N : ℝ) + 1) ^ 2 := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hy.2.le hC0
        linarith
    exact hloc.continuousOn (Eventually.of_forall fun N => (hu N).2.1).frequently
  -- terminal and lateral values
  have hweak : IsKineticWeakTransportedSolution B b U V (fun _ => 0) := by
    refine weak_transport_equation_of_vanishing_viscosity n hn lam Lam m L_b hlam hlamLam hm hmLb
      Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive τ
      (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds u V C hC0 ?_ ?_ ?_ ?_ ?_
    · intro N
      exact classical_viscous_terminalSolution_isWeak hΩo hγ.1 hB_smooth hB_symm hb_smooth
        ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ _ _).2 (hu N))
    · intro N
      filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hbd N p (hUS hp)
    · exact (hcont.mono hUS).aestronglyMeasurable hU.measurableSet
    · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
      exact hVbd p (hUS hp)
    · intro ψ hψ
      refine tendsto_integral_of_dominated_convergence (C * |ψ ·|) ?_ ?_ ?_ ?_
      · intro N
        exact (((hu N).2.1.mono hUS).aestronglyMeasurable hU.measurableSet).mul
          hψ.aestronglyMeasurable
      · exact hψ.norm.const_mul C
      · intro N
        filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        bound
      · filter_upwards [ae_restrict_mem hU.measurableSet] with p hp
        exact (hV p (hUS hp)).mul_const _
  obtain ⟨V', hV', hrep⟩ := exists_smooth_kinetic_representative hlam hB_smooth hB_ell
    hb_smooth hm hb_coercive U hU V hweak
  have hVsmooth := hV'.congr fun x hx => (eqOn_of_ae_eq_of_continuousOn_kinetic hU
        ((hcont.mono hUS).comp (evolutionHomeomorph n).continuous.continuousOn (fun x hx => hx)) hV'.continuousOn hrep) hx
  refine ⟨V, hV, ⟨C, hC0, hVbd⟩, hcont, ?_, ?_, ?_, ?_⟩
  · rw [evolutionPastInteriorRaw_eq_image]
    exact contDiffOn_comp_evolutionHomeomorph_iff.mp hVsmooth
  · exact transportedForwardOperator_eq_zero_of_smooth_weak hB_smooth hB_symm hb_smooth hU
      hweak hVsmooth (Filter.EventuallyEq.refl _ _)
  · intro p hp
    refine tendsto_nhds_unique (hV p ⟨hp.1.le, hp.1 ▸ hp.2⟩) ?_
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖p.velocity‖
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [(hu N).2.2.2.2.1 p hp, cutoffDatum_apply, lowerDatum_apply,
      zCutoffN_eq_one (by
        have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
        simp only
        linarith), mul_one]
  · intro p hp
    refine tendsto_nhds_unique (hV p ⟨hp.1, frontier_subset_closure hp.2⟩) ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    exact ((hu N).2.2.2.2.2 p hp).symm

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Scalar versus `z`-independent kinetic classical solutions (outside context)

A scalar classical terminal solution `W` of the parabolic problem with coefficient `B σ y 0` and
terminal datum `F` is the same thing as a classical terminal solution `W(σ, y)` of the transported
kinetic problem with the `z`-independent datum `F(y)`, provided `B` does not depend on `z`
(`hBz`; needed only for scalar to kinetic).  This is the reduction that makes the scalar marginal
uniqueness a consequence of the kinetic comparison.

* `IsClassicalScalarTerminalSolution.toKinetic`: scalar solution lifted along `(σ, y, z) ↦ (σ, y)`.
* `IsClassicalTerminalSolution.toScalar`: a `z`-independent kinetic solution restricted to `z = 0`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set MeasureTheory

/-- A classical kinetic terminal solution of the `z`-independent datum which does not depend on
`z` on the past closed cylinder restricts, at `z = 0`, to a classical scalar terminal solution. -/
theorem IsClassicalTerminalSolution.toScalar
    {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n} {B : FullKineticCoefficient n} {b : PDE.Vec n → PDE.Vec n} {τ : ℝ} {F : BoundedBorel (PDE.Vec n)}
    {V}
    (hV : IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F) V)
    (hz : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, V p = V ⟨p.time, p.position, 0⟩) :
    ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F
      (fun q => V ⟨q.1, q.2, 0⟩) := by
  obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hV
  have hin : ∀ q,
      q ∈ ParabolicProbe.scalarPastClosedCylinder Ω γ τ →
        ⟨q.1, q.2, 0⟩ ∈ evolutionPastClosedCylinder Ω γ τ :=
    fun q hq => hq
  refine ⟨⟨C, hC0, fun q hq => hC _ (hin q hq)⟩, hcont.comp
    ((KineticPoint.homeomorphProd n).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).continuousOn hin, ?_, ?_, ?_, ?_⟩
  · exact hsmooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn (fun q hq => hq)
  · intro q hq
    have h0 := hop ⟨q.1, q.2, 0⟩ hq
    have hconst : (V ⟨q.1, q.2, ·⟩) = fun _ => V ⟨q.1, q.2, 0⟩ := by
      funext v
      exact hz ⟨q.1, q.2, v⟩ ⟨hq.1.le, subset_closure hq.2⟩
    have hg : kineticVelocityGradient V ⟨q.1, q.2, 0⟩ = 0 := by
      show PDE.classicalGradient (V ⟨q.1, q.2, ·⟩) 0 = 0
      rw [hconst]
      exact classicalGradient_const _ _
    have hv1 : PDE.vecDot (b q.2) 0 = 0 := by simp [PDE.vecDot]
    have hv2 : ∀ g,
        PDE.vecDot ((0 : ℝ → PDE.Vec n → PDE.Vec n) q.1 q.2) g = 0 := by
      intro g
      simp [PDE.vecDot]
    rw [transportedForwardOperator_apply, hg] at h0
    rw [hv1, add_zero] at h0
    rw [scalarParabolicOperator_apply, hv2, add_zero]
    exact h0
  · intro q hq
    have := hterm ⟨q.1, q.2, 0⟩ hq
    simpa using this
  · intro q hq
    exact hlat ⟨q.1, q.2, 0⟩ hq

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The canonical scalar marginal solution (Proposition 2.1)

Companion paper, Proposition 2.1 (marginal smoothness and the scalar marginal clause).  Assume `B`
does not depend on the transported coordinate (`hBz`), and let `F` be a smooth compactly supported
scalar datum in the moving terminal domain.

1. The cutoff solutions `u_N` of `F(y) χ_N(z)` (from the premise `hEx`) converge on the whole past
   closed cylinder to a classical solution `V` of the `z`-independent datum `F(y)`
   (`exists_cutoff_limit_classical`, uses the Hörmander input ``).
2. `V` is the canonical integral `∫ F(y') dμ_{σ,y,z}(y', z')` of the terminal measures,
   by bounded convergence, and is `z`-independent by the translation covariance.
3. Restricting to `z = 0` gives the scalar classical solution; the scalar solution is unique
   (the lifted scalar solution is a kinetic classical solution with the same datum).

The statement holds for every `K : MovingFiberKernel Ω γ` whose master measures are
the terminal measures `μ q` of terminal measures (the master kernel `K₀` is such a kernel by
definition), in the pattern of `terminalKernel_translation_of_master_eq`.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Filter Set MeasureTheory
open scoped Topology ENNReal ProbabilityTheory

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The limit `V` of the cutoff solutions at a point of the open fiber is the integral of the
`z`-independent datum against the terminal measure, and it is invariant under the shift of the
transported coordinate. -/
theorem terminalMeasure_integral_lowerDatum_limit {τ}
    F C (hC0 : 0 ≤ C) (hC : ∀ x, |F x| ≤ C)
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum Ω γ τ F)
    (u : ℕ → KineticPoint n → ℝ)
    (hu : ∀ N, IsClassicalTerminalSolution Ω γ B b τ (cutoffDatum F N) (u N))
    σ hστ s v
    (hv : Tendsto (fun N => u N ⟨σ, s.1.1, s.1.2⟩) atTop (𝓝 v)) :
    v = ∫ x, lowerDatum F x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ s)) := by
  have hspec := terminalMeasure_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
    (evolutionQueryOfState Ω γ σ τ hστ s)
  have : IsFiniteMeasure (μ (evolutionQueryOfState Ω γ σ τ hστ s)) :=
    ⟨lt_of_le_of_lt hspec.1 ENNReal.one_lt_top⟩
  refine tendsto_nhds_unique (hv.congr ?_) (by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun N => (cutoffDatum F N).measurable.aestronglyMeasurable) (integrable_const C)
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact abs_cutoffDatum_le hC hC0 N x
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖x.2‖
      filter_upwards [eventually_ge_atTop N₀] with N hN
      rw [cutoffDatum_apply, lowerDatum_apply,
        zCutoffN_eq_one (by
          have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
          linarith), mul_one])
  intro N
  rw [hspec.2.2 (cutoffDatum F N) (cutoffDatum_isSmoothCompact hF N)]
  exact (terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ s _
    (cutoffDatum_isSmoothCompact hF N) (u N) (hu N)).symm

/-- **Scalar marginal solution** (Proposition 2.1, scalar clause), for
every moving fiber kernel `K` whose master measures are the terminal measures `μ q`.  If `B` does
not depend on the transported coordinate, the canonical marginal integral
`V(σ, y) = ∫ F(y') dK_{σ,τ}` is the unique classical scalar terminal solution with datum
`F` and zero lateral trace.  The Hörmander input `` is used for the interior smoothness
of the cutoff limit. -/
theorem exists_classical_terminalMarginal_of_master_eq
    K (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    τ F
    (hF : ParabolicProbe.IsSmoothCompactScalarTerminalDatum Ω γ τ F) :
    ∃ V,
      ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F V ∧
      (∀ σ hστ y,
        V (σ, y.1) = ∫ y', F y'.1 ∂(parabolicMarginalKernel K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y)) ∧
      (∀ W,
        ParabolicProbe.IsClassicalScalarTerminalSolution Ω γ B τ F W →
          EqOn W V (ParabolicProbe.scalarPastClosedCylinder Ω γ τ)) := by
  have hΩo := isOpen_of_isAdmissibleEvolutionDomain hΩ
  obtain ⟨C, hC0, hC⟩ := F.exists_bound
  have hFN := fun N => cutoffDatum_isSmoothCompact hF N
  choose u hu hub _ using fun N => hEx τ (cutoffDatum F N) (hFN N)
  obtain ⟨V, hVlim, hVcl⟩ := exists_cutoff_limit_classical n hn lam Lam m L_b hlam hlamLam hm
    hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive τ F C hC0 hC
    u hu (fun N => hub N C hC0 (fun q => abs_cutoffDatum_le hC hC0 N q))
  have hint := fun σ hστ s =>
    terminalMeasure_integral_lowerDatum_limit n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx F C hC0 hC hF u hu
      σ hστ s _ (hVlim _ (mk_mem_evolutionPastClosedCylinder hστ s))
  have hshift : ∀ (σ : ℝ) (hστ : σ ≤ τ) (s : EvolutionState Ω γ σ) (h : PDE.Vec n),
      V ⟨σ, s.1.1, s.1.2 + h⟩ = V ⟨σ, s.1.1, s.1.2⟩ := by
    intro σ hστ s h
    have e1 := hint σ hστ (evolutionStateShift Ω γ σ h s)
    rw [← terminalMeasure_shift n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx hBz σ τ hστ h s,
      integral_map (HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.measurable_evolutionAmbientStateShift h).aemeasurable
        (lowerDatum F).measurable.aestronglyMeasurable] at e1
    exact e1.trans (hint σ hστ s).symm
  refine ⟨fun q => V ⟨q.1, q.2, 0⟩, hVcl.toScalar (by
    intro p hp
    by_cases hy : p.position ∈ movingDomain Ω γ p.time
    · have := hshift p.time hp.1 ⟨(p.position, 0), ⟨hy, mem_univ _⟩⟩ p.velocity
      simpa using this
    · have hf : p.position ∈ frontier (movingDomain Ω γ p.time) := by
        rw [(isOpen_movingDomain hΩo p.time).frontier_eq]
        exact ⟨hp.2, hy⟩
      rw [hVcl.2.2.2.2.2 p ⟨hp.1, hf⟩, hVcl.2.2.2.2.2 ⟨p.time, p.position, 0⟩ ⟨hp.1, hf⟩]), ?_, ?_⟩
  · intro σ hστ y
    have hrhs : ∫ y', F y'.1 ∂(parabolicMarginalKernel K
        (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y) =
        ∫ x, lowerDatum F x ∂(μ (evolutionQueryOfState Ω γ σ τ hστ
          (positionStateZero Ω γ σ y))) := by
      rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
        ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
        integral_map (MovingFiberKernel.measurable_firstPosition Ω γ τ).aemeasurable
          (f := fun y' => F y'.1)
          (F.measurable.comp measurable_subtype_coe).aestronglyMeasurable, ← hK,
        ← MovingFiberKernel.map_fiberKernel_eq_master K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ (positionStateZero Ω γ σ y),
        integral_map measurable_subtype_coe.aemeasurable
          (lowerDatum F).measurable.aestronglyMeasurable]
      rfl
    rw [hrhs]
    exact hint σ hστ (positionStateZero Ω γ σ y)
  · intro W hW q hq
    have toKinetic :
      IsClassicalTerminalSolution Ω γ B b τ (lowerDatum F)
      (fun p => W (p.time, p.position)) := by
      obtain ⟨⟨C, hC0, hC⟩, hcont, hsmooth, hop, hterm, hlat⟩ := hW
      refine ⟨⟨C, hC0, fun p hp => hC _ hp⟩, hcont.comp (continuous_time.prodMk continuous_position).continuousOn (fun p hp => hp), ?_, ?_,
        ?_, ?_⟩
      · exact hsmooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn (fun q hq => hq)
      · intro p hp
        have h0 := hop (p.time, p.position) hp
        have hz : kineticVelocityGradient (fun p : KineticPoint n => W (p.time, p.position)) p = 0 :=
          classicalGradient_const (n := n) (W (p.time, p.position)) p.velocity
        have hv1 : PDE.vecDot (b p.position) (0 : PDE.Vec n) = 0 := by simp [PDE.vecDot]
        have hv2 : ∀ g : PDE.Vec n,
            PDE.vecDot ((0 : ℝ → PDE.Vec n → PDE.Vec n) p.time p.position) g = 0 := by
          intro g
          simp [PDE.vecDot]
        rw [transportedForwardOperator_apply, hz, hv1, fullKineticCoefficientAt_apply,
          hBz p.time p.position p.velocity 0, add_zero]
        rw [scalarParabolicOperator_apply, hv2, add_zero] at h0
        exact h0
      · intro p hp
        exact hterm (p.time, p.position) hp
      · intro p hp
        exact hlat (p.time, p.position) hp
    exact (IsClassicalTerminalSolution.eqOn_of_lam hΩo hγ.1 hlam hB_ell hb_lipschitz
      (toKinetic) hVcl) (show ⟨q.1, q.2, 0⟩ ∈ evolutionPastClosedCylinder Ω γ τ from hq)

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# The scalar marginal kernels and operators

Companion paper, Proposition 2.1 (marginal clause).  All of the following is about the single moving
fiber kernel `K`; the scalar marginal kernel is the zero-`z` pullback of its first marginal
(`parabolicMarginalKernel`).

* `parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq`: if `B` does not depend on
  the transported coordinate, the first marginal of the fiber kernel does not depend on the
  transported coordinate of the source, so the zero-`z` pullback is the first marginal at every `z`.
* `exists_unique_marginalIntegralOperator`, `marginalOperators`: the integral operators of
  the marginal kernels as the unique real-linear maps of bounded Borel functions; positivity and
  contraction (no hypothesis on `B`).
* `measurable_parabolicMarginalAmbientMeasure`: the constrained joint measurability of the
  ambient marginal measure (no hypothesis on `B`).
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped ENNReal ProbabilityTheory

section Outside

variable {n : ℕ} {Ω : Set (PDE.Vec n)} {γ : ℝ → PDE.Vec n}
  (K : MovingFiberKernel Ω γ) (hΩ : MeasurableSet Ω)

section
variable (σ τ : ℝ)

/-- The scalar marginal kernel has mass at most one. -/
theorem parabolicMarginalKernel_univ_le_one hστ
    y : parabolicMarginalKernel K hΩ σ τ hστ y univ ≤ 1 := by
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    Measure.map_apply (MovingFiberKernel.measurable_firstPosition Ω γ τ) MeasurableSet.univ,
    preimage_univ]
  exact K.fiberKernel_mass_le_one hΩ σ τ hστ _

/-- The scalar marginal kernel is a finite kernel. -/
theorem isFiniteKernel_parabolicMarginalKernel hστ :
    ProbabilityTheory.IsFiniteKernel (parabolicMarginalKernel K hΩ σ τ hστ) :=
  ⟨⟨1, ENNReal.one_lt_top, parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ⟩⟩

/-- The integral of a bounded Borel function against the scalar marginal kernel, as a bounded
Borel function of the source position. -/
def marginalIntegralDatum (hστ : σ ≤ τ) (f : BoundedBorel (EvolutionPosition Ω γ τ)) :
    BoundedBorel (EvolutionPosition Ω γ σ) :=
  haveI := isFiniteKernel_parabolicMarginalKernel K hΩ σ τ hστ
  ⟨fun y => ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y),
    (MeasureTheory.StronglyMeasurable.integral_kernel f.measurable.stronglyMeasurable :
      StronglyMeasurable fun y => ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y)).measurable,
    by
      obtain ⟨C, hC0, hC⟩ := f.exists_bound
      exact ⟨C, hC0, fun y => abs_integral_boundedBorel_le f _
        (parabolicMarginalKernel_univ_le_one K hΩ σ τ hστ y) hC0 hC⟩⟩

/-- The integral operator against the scalar marginal kernel is the unique real-linear
map of bounded Borel functions with the integral formula. -/
theorem exists_unique_marginalIntegralOperator hστ :
    ∃! T : BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionPosition Ω γ σ),
      ∀ f y,
        T f y = ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) := by
  let T : BoundedBorel (EvolutionPosition Ω γ τ) →ₗ[ℝ] BoundedBorel (EvolutionPosition Ω γ σ) :=
    { toFun := marginalIntegralDatum K hΩ σ τ hστ
      map_add' := fun f g => BoundedBorel.ext fun y => by
        simp
        have := isFiniteKernel_parabolicMarginalKernel K hΩ σ τ hστ
        exact integral_add (integrable_boundedBorel f _) (integrable_boundedBorel g _)
      map_smul' := fun c f => BoundedBorel.ext fun y => integral_const_mul c _ }
  refine ⟨T, fun f y => rfl, fun T' hT' => ?_⟩
  exact LinearMap.ext fun f => BoundedBorel.ext fun y => by
    rw [hT']; rfl

end

/-- The family `Q₀` of scalar marginal integral operators, chosen from the `∃!`
statements `exists_unique_marginalIntegralOperator`. -/
def marginalOperators : ParabolicOperatorFamily Ω γ :=
  fun σ τ hστ => (exists_unique_marginalIntegralOperator K hΩ σ τ hστ).choose

/-- The integral formula for the marginal operators. -/
theorem marginalOperators_apply σ τ hστ
    f y :
    marginalOperators K hΩ σ τ hστ f y =
      ∫ y', f y' ∂(parabolicMarginalKernel K hΩ σ τ hστ y) :=
  (exists_unique_marginalIntegralOperator K hΩ σ τ hστ).choose_spec.1 f y

/-- The lift of a parabolic query to the kinetic query with transported source `0`. -/
def parabolicQueryLift (q : ParabolicEvolutionQuery Ω γ) : EvolutionQuery Ω γ :=
  evolutionQueryOfState Ω γ q.1.1 q.1.2.1 q.property.1
    (positionStateZero Ω γ q.1.1 (parabolicQuerySource q))

/-- The ambient marginal measure is the first marginal of the master measure at the lifted query. -/
theorem parabolicMarginalAmbientMeasure_eq q :
    parabolicMarginalAmbientMeasure K hΩ q = K.firstMarginal (parabolicQueryLift q) := by
  rw [parabolicMarginalAmbientMeasure, parabolicMarginalKernel_apply,
    MovingFiberKernel.map_fiberFirstMarginal_eq_firstMarginal]
  rfl

end Outside

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- **Marginal independence** (Proposition 2.1, first clause), for every moving fiber kernel `K`
whose master measures are the terminal measures `μ q`.  If `B` does not depend on the transported
coordinate, the zero-`z` pullback of the first marginal equals the first marginal at every
transported coordinate `z` of the source. -/
theorem parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq
    K (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    σ τ hστ y z :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ y =
      K.fiberFirstMarginal (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        σ τ hστ (evolutionStateOfPosition Ω γ σ y z) := by
  have hs : evolutionStateOfPosition Ω γ σ y z =
      evolutionStateShift Ω γ σ z (positionStateZero Ω γ σ y) :=
    Subtype.ext (Prod.ext rfl (zero_add z).symm)
  rw [parabolicMarginalKernel_apply, hs, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ τ),
    ← terminalKernel_translation_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK hBz σ τ hστ z,
    Measure.map_map (MovingFiberKernel.measurable_firstPosition Ω γ τ)
      (SectionTwo.measurable_evolutionStateShift Ω γ τ z)]
  congr 1

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov

/-!
# Assembly of the parabolic marginal package (Proposition 2.1)

The final marginal conjunct (`SectionTwo.HasParabolicMarginalBundle`) for a moving fiber
kernel `K` whose master measures are the terminal measures `μ q` (the master kernel `K₀` is
such a kernel by definition).  The ten subclauses come from

* marginal independence: `parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq`;
* the marginal operators `marginalOperators` (the shared `Q₀`: operator integral, positivity,
  contraction);
* joint measurability `measurable_parabolicMarginalAmbientMeasure` (joint Borel);
* the endpoint (`terminalFiberKernel_self`), giving the endpoint identity of the marginal kernel
  and `Q σ σ = id`;
* Chapman-Kolmogorov for the marginal kernels (and for `Q`) from the Chapman-Kolmogorov identity of
  the fiber kernel `K.HasComposition` (Proposition 2.1, composition), the marginal independence
  at the intermediate state and the first-coordinate push-forward;
* `exists_classical_terminalMarginal_of_master_eq` (the full scalar solution with the shared
  `V`, representation through `Q` and uniqueness).
-/

namespace HypoellipticAleksandrov.KineticAleksandrov

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic MeasureTheory Set
open scoped ENNReal ProbabilityTheory

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (PDE.Vec n)) (γ : ℝ → PDE.Vec n)
variable (B : FullKineticCoefficient n) (b : PDE.Vec n → PDE.Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "μ" => terminalMeasure n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx
local notation "κ" => terminalFiberKernel n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

section
variable (K : MovingFiberKernel Ω γ)

/-- The fiber kernel of a moving fiber kernel with master measures `μ q` is `κ`. -/
theorem fiberKernel_eq_terminalFiberKernel_of_master_eq (hK : ∀ q, K.master q = μ q) σ τ hστ :
    K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ τ hστ = κ σ τ hστ := by
  refine ProbabilityTheory.Kernel.ext fun p => ?_
  rw [MovingFiberKernel.fiberKernel_apply, hK]
  rfl

/-- Endpoint identity of the fiber kernel for a kernel with master measures `μ q`. -/
theorem hasEndpoint_of_master_eq (hK : ∀ q, K.master q = μ q) :
    K.HasEndpoint (measurableSet_of_isAdmissibleEvolutionDomain hΩ) := fun σ => by
  rw [fiberKernel_eq_terminalFiberKernel_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ
    B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK]
  exact terminalFiberKernel_self n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ

/-- Endpoint identity of the scalar marginal kernel (clause 8). -/
theorem parabolicMarginalKernel_self_of_master_eq (hK : ∀ q, K.master q = μ q) σ :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ σ le_rfl =
      ProbabilityTheory.Kernel.id := by
  refine ProbabilityTheory.Kernel.ext fun y => ?_
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (MovingFiberKernel.measurable_firstPosition Ω γ σ),
      hasEndpoint_of_master_eq n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
        hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx K hK σ,
    ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.id_apply]
  exact Measure.map_dirac' (MovingFiberKernel.measurable_firstPosition Ω γ σ)
    (positionStateZero Ω γ σ y)

/-- Chapman-Kolmogorov for the scalar marginal kernels (clause 9), from the Chapman-Kolmogorov
identity `hComp` of the fiber kernel and the marginal independence. -/
theorem parabolicMarginalKernel_comp_of_master_eq (hK : ∀ q, K.master q = μ q)
    (hBz : ∀ σ y z z', B σ y z = B σ y z')
    (hComp : K.HasComposition (measurableSet_of_isAdmissibleEvolutionDomain hΩ))
    σ r τ hσr hrτ :
    parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
        σ τ (hσr.trans hrτ) =
      parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ ∘ₖ
        parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ r hσr := by
  refine ProbabilityTheory.Kernel.ext fun y => Measure.ext fun s hs => ?_
  have hfirst :=
    MovingFiberKernel.measurable_firstPosition Ω γ
  have hind : ∀ x,
      parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ
          (MovingFiberKernel.firstPosition Ω γ r x) =
        K.fiberFirstMarginal (measurableSet_of_isAdmissibleEvolutionDomain hΩ) r τ hrτ x := by
    intro x
    have := parabolicMarginalKernel_eq_fiberFirstMarginal_of_master_eq n hn lam Lam m L_b hlam
      hlamLam hm hmLb Ω γ B b hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive
      hEx K hK hBz r τ hrτ (MovingFiberKernel.firstPosition Ω γ r x) x.1.2
    exact this
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hs]
  rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (hfirst τ), Measure.map_apply (hfirst τ) hs,
    hComp σ r τ hσr hrτ, ProbabilityTheory.Kernel.comp_apply' _ _ _ (hfirst τ hs)]
  have hmarg : parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
      σ r hσr y =
      Measure.map (MovingFiberKernel.firstPosition Ω γ r)
        (K.fiberKernel (measurableSet_of_isAdmissibleEvolutionDomain hΩ) σ r hσr
          (positionStateZero Ω γ σ y)) := by
    rw [parabolicMarginalKernel_apply, MovingFiberKernel.fiberFirstMarginal,
      ProbabilityTheory.Kernel.map_apply _ (hfirst r)]
  rw [hmarg, lintegral_map ((parabolicMarginalKernel K (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
    r τ hrτ).measurable_coe hs) (hfirst r)]
  refine lintegral_congr fun x => ?_
  rw [hind, MovingFiberKernel.fiberFirstMarginal,
    ProbabilityTheory.Kernel.map_apply _ (hfirst τ), Measure.map_apply (hfirst τ) hs]

end

end EvolutionData

end HypoellipticAleksandrov.KineticAleksandrov
