module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import PDEFoundation.Measure.LpDominatedConvergence
public import PDEFoundation.Sobolev.W1p.ConvexApprox.Density
public import PDEFoundation.Sobolev.W1p.Graph

/-!
# From Sobolev representatives to the closed weak-gradient graph

This file packages a concrete scalar representative and its native coordinate
gradient into the quotient `L^p` product used by `PDE.W1pGraph`.  Graph
membership is proved from the literal integral characterization
`PDE.mem_weakGradientGraph_iff_integral`; no distributional condition is
hidden in a new assumption.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace PDE

open MeasureTheory

section
variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

section
variable {u : Vec d → ℝ} {Du : Vec d → Vec d}

/-- The quotient `L^p` value-gradient pair associated with concrete
representatives. -/
def weakGradientLpPairOfRepresentatives
    (hu : MemLpOn U p u) (hDu : GradMemLpOn U p Du) :
    WeakGradientLpPair U p :=
  (hu.toScalarLp, hDu.toHilbertVectorLp)

section
variable (hu : MemLpOn U p u) (hDu : GradMemLpOn U p Du)

/-- The value component of
`PDE.weakGradientLpPairOfRepresentatives` has the original representative. -/
theorem coeFn_weakGradientLpPairOfRepresentatives_fst :
    ⇑(weakGradientLpPairOfRepresentatives hu hDu).1
      =ᵐ[volumeOn U] u :=
  hu.coeFn_toLp

/-- Coordinatewise a.e. representative identity for the gradient component
of `PDE.weakGradientLpPairOfRepresentatives`. -/
theorem coeFn_weakGradientLpPairOfRepresentatives_snd_apply
    (i : Fin d) :
    (fun x => (weakGradientLpPairOfRepresentatives hu hDu).2 x i)
      =ᵐ[volumeOn U] fun x => Du x i :=
  by
    filter_upwards [hDu.coeFn_toHilbertVectorLp] with x hx
    exact congrArg (· i) hx

end

end

section
variable [Fact (1 ≤ p)] {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : MemLpOn U p u)
  (hDu : GradMemLpOn U p Du)

/-- Concrete weak-gradient representatives determine an element of the
closed weak-gradient graph. -/
theorem weakGradientLpPairOfRepresentatives_mem_weakGradientGraph
    (hweak : HasWeakGradientOn U u Du) :
    weakGradientLpPairOfRepresentatives hu hDu ∈
      weakGradientGraph U p := by
  rw [mem_weakGradientGraph_iff_integral]
  intro i φ
  have hvalueIntegral :
      (∫ x,
          (weakGradientLpPairOfRepresentatives hu hDu).1 x *
            φ.partialDeriv i x ∂volumeOn U) =
        ∫ x, u x * φ.partialDeriv i x ∂volumeOn U := by
    apply integral_congr_ae
    filter_upwards
      [coeFn_weakGradientLpPairOfRepresentatives_fst hu hDu]
      with x hx
    rw [hx]
  have hgradIntegral :
      (∫ x,
          (weakGradientLpPairOfRepresentatives hu hDu).2 x i *
            φ x ∂volumeOn U) =
        ∫ x, Du x i * φ x ∂volumeOn U := by
    apply integral_congr_ae
    filter_upwards
      [coeFn_weakGradientLpPairOfRepresentatives_snd_apply hu hDu i]
      with x hx
    rw [hx]
  rw [hvalueIntegral, hgradIntegral]
  exact eq_neg_iff_add_eq_zero.mp ((hasWeakPartialDerivOn_iff_forall_testFunction.mp
    (hweak i)) φ)

end

end

end PDE

/-!
# Domain energies controlled by the `H¹` graph distance

The scalar value error and the Euclidean magnitude of the gradient error each
have squared integral at most the squared distance in the complete `H¹`
graph.  Both component comparisons have constant one.
-/

open scoped ENNReal

namespace PDE

open scoped ENNReal Topology
open Filter MeasureTheory

/-!
# Closure of representative weak gradients under `L^p` convergence

This file exposes the closed-graph limit principle behind Sobolev
composition and truncation arguments.  If values and every native gradient
coordinate converge in `L^p`, then a limit of weak-gradient pairs is again a
weak-gradient pair.

The proof passes through the quotient `L^p` closed graph.  The native gradient
is lifted internally to `HilbertVec`; the public assumptions and conclusion
remain on `Vec d`, and coordinatewise convergence is converted to the exact
Euclidean-gradient norm without a dimension-dependent loss.
-/

/-- Weak gradients are closed under value and coordinatewise gradient
convergence in `L^p`, for every exponent `p ≥ 1`. -/
theorem HasWeakGradientOn.of_tendsto_eLpNorm
    {d} {U} {p}
    [Fact (1 ≤ p)]
    {u} {Du}
    {uSeq : ℕ → Vec d → ℝ}
    {DuSeq : ℕ → Vec d → Vec d}
    (hu : MemLpOn U p u) (hDu : GradMemLpOn U p Du)
    (huSeq : ∀ n, MemLpOn U p (uSeq n))
    (hDuSeq : ∀ n, GradMemLpOn U p (DuSeq n))
    (hweak :
      ∀ n, HasWeakGradientOn U (uSeq n) (DuSeq n))
    (hValue :
      Tendsto
        (fun n =>
          eLpNorm (uSeq n - u) p (volumeOn U))
        atTop (𝓝 0))
    (hGradient :
      ∀ i,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => DuSeq n x i - Du x i)
              p (volumeOn U))
          atTop (𝓝 0)) :
    HasWeakGradientOn U u Du := by
  have hValueLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        uSeq huSeq u hu).mpr hValue
  have hGradientEuclidean :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              vecEuclideanNorm (DuSeq n x - Du x))
            p (volumeOn U))
        atTop (𝓝 0) := by
    apply
      tendsto_eLpNorm_vecEuclideanNorm_sub_zero_of_coordinate
        Fact.out
    · intro n i
      exact
        (hDuSeq n i).aestronglyMeasurable.sub
          (hDu i).aestronglyMeasurable
    · exact hGradient
  have hGradientLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n => toHilbertVecField (DuSeq n))
        (fun n =>
          gradMemLpOn_iff_memLp_toHilbertVecField.mp
            (hDuSeq n))
        (toHilbertVecField Du)
        (gradMemLpOn_iff_memLp_toHilbertVecField.mp hDu)).mpr
        (by
          have hEq : ∀ n,
              eLpNorm (toHilbertVecField (DuSeq n) - toHilbertVecField Du) p (volumeOn U) =
                eLpNorm (fun x => vecEuclideanNorm (DuSeq n x - Du x)) p (volumeOn U) :=
            fun n => eLpNorm_toHilbertVecField_eq _ _ _
              (aemeasurable_pi_iff.2 fun i =>
                ((hDuSeq n i).aestronglyMeasurable.sub
                  (hDu i).aestronglyMeasurable).aemeasurable).aestronglyMeasurable
          simpa [hEq] using
            hGradientEuclidean)
  have hmem := (weakGradientGraph U p).isClosed.mem_of_tendsto (hValueLp.prodMk_nhds hGradientLp) (Eventually.of_forall fun n => weakGradientLpPairOfRepresentatives_mem_weakGradientGraph (huSeq n) (hDuSeq n) (hweak n))
  intro i
  rw [hasWeakPartialDerivOn_iff_forall_testFunction]
  intro φ
  have hconstraint :=
    (mem_weakGradientGraph_iff_integral
      (weakGradientLpPairOfRepresentatives hu hDu)).mp
      hmem i φ
  have hvalueIntegral :
      (∫ x,
          (weakGradientLpPairOfRepresentatives hu hDu).1 x *
            φ.partialDeriv i x ∂volumeOn U) =
        ∫ x, u x * φ.partialDeriv i x ∂volumeOn U := by
    apply integral_congr_ae
    filter_upwards
      [coeFn_weakGradientLpPairOfRepresentatives_fst hu hDu]
      with x hx
    rw [hx]
  have hgradIntegral :
      (∫ x,
          (weakGradientLpPairOfRepresentatives hu hDu).2 x i *
            φ x ∂volumeOn U) =
        ∫ x, Du x i * φ x ∂volumeOn U := by
    apply integral_congr_ae
    filter_upwards
      [coeFn_weakGradientLpPairOfRepresentatives_snd_apply
        hu hDu i]
      with x hx
    rw [hx]
  rw [hvalueIntegral, hgradIntegral] at hconstraint
  exact eq_neg_iff_add_eq_zero.mpr hconstraint

end PDE

/-!
# Bounded-derivative composition in `W^{1,p}`

This file proves the `C¹` chain rule on bounded open convex domains for every
finite exponent `p ≥ 1`.  If `|G'| ≤ M`, then

`D(G ∘ u) = G'(u) Du`

with the exact multiplier `M` in the value and gradient estimates.

The proof follows the non-circular route used later for truncations:

1. approximate `u` smoothly on the convex domain;
2. extract an almost-everywhere convergent subsequence;
3. use domination by `2 M |Du|` for the nonlinear gradient term;
4. pass to the limit through the closed `W^{1,p}` graph.

No general Lipschitz Sobolev chain rule is asserted here.  Such a theorem also
requires Stampacchia's null-preimage result at the nondifferentiability set.
-/

open scoped ENNReal Topology

namespace PDE

open Filter MeasureTheory

/-- A differentiable real function with derivative bounded by `M` is
`M`-Lipschitz. -/
theorem lipschitzWith_of_abs_deriv_le
    {G : ℝ → ℝ} {M} (hM : 0 ≤ M)
    (hG : Differentiable ℝ G)
    (hderiv : ∀ t, |deriv G t| ≤ M) :
    LipschitzWith M.toNNReal G := by
  apply lipschitzWith_of_nnnorm_deriv_le hG
  intro t
  rw [← NNReal.coe_le_coe, coe_nnnorm,
    Real.coe_toNNReal M hM, Real.norm_eq_abs]
  exact hderiv t

/-- Coordinate form of the classical chain rule. -/
theorem fderiv_comp_basisVec
    {d} {G : ℝ → ℝ} {w}
    {x} {i : Fin d}
    (hG : DifferentiableAt ℝ G (w x))
    (hw : DifferentiableAt ℝ w x) :
    (fderiv ℝ (fun y => G (w y)) x) (basisVec i) =
      deriv G (w x) *
        (fderiv ℝ w x) (basisVec i) := by
  have hcomp :
      HasFDerivAt
        (fun y => G (w y))
        ((fderiv ℝ G (w x)).comp (fderiv ℝ w x)) x :=
    hG.hasFDerivAt.comp x hw.hasFDerivAt
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply,
    fderiv_eq_deriv_mul]

namespace W1pFunction

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

/-- A bounded-derivative `C¹` composition has the expected weak gradient on a
bounded open convex domain, for every finite `p ≥ 1`. -/
theorem hasWeakGradient_comp_contDiff_of_deriv_bounded
    (hU : IsOpenBoundedConvexDomain U)
    (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    (u : W1pFunction U p)
    {G} (hG : ContDiff ℝ 1 G)
    {M} (hM : 0 ≤ M)
    (hderiv : ∀ t, |deriv G t| ≤ M) :
    HasWeakGradientOn U
      (fun x => G (u.toFun x))
      (fun x i =>
        deriv G (u.toFun x) * u.grad x i) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : IsFiniteMeasure (volumeOn U) :=
    hU.isSobolevRegularDomain.isFiniteMeasure_volumeOn
  rcases U.eq_empty_or_nonempty with hUEmpty | hUNonempty
  · subst U
    intro i φ _hφSmooth _hφCompact _hφSupport
    simp only [Measure.restrict_empty,
      integral_zero_measure, neg_zero]
  obtain ⟨x0, r, hr, hball⟩ :=
    exists_metricClosedBall_subset_of_isOpenBoundedConvexDomain
      hU hUNonempty
  have hGDiff :=
    hG.differentiable (by norm_num)
  have hGLip :=
    lipschitzWith_of_abs_deriv_le hM hGDiff hderiv
  have hderivContinuous :=
    hG.continuous_deriv (by norm_num)
  have hGZeroLip :
      LipschitzWith M.toNNReal
        (fun t => G t - G 0) := by
    intro a b
    simpa only [edist_sub_right] using hGLip a b
  have hcompMem :
      ∀ v : Vec d → ℝ,
        MemLp v p (volumeOn U) →
          MemLp (fun x => G (v x)) p (volumeOn U) := by
    intro v hv
    have hshift :
        MemLp (fun x => G (v x) - G 0)
          p (volumeOn U) := by
      simpa only [Function.comp_apply] using!
        hGZeroLip.comp_memLp (by simp) hv
    refine (hshift.add (memLp_const (G 0))).ae_eq ?_
    filter_upwards with x
    simp only [Pi.add_apply]
    ring
  have hcompGradMem :
      ∀ (v : Vec d → ℝ) (Dv : Vec d → Vec d),
        MemLp v p (volumeOn U) →
        GradMemLpOn U p Dv →
          GradMemLpOn U p
            (fun x i => deriv G (v x) * Dv x i) := by
    intro v Dv hv hDv i
    refine MemLp.of_le_mul (c := M) (hDv i) ?_ ?_
    · exact
        (hderivContinuous.comp_aestronglyMeasurable
          hv.aestronglyMeasurable).mul
          (hDv i).aestronglyMeasurable
    · filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs]
      exact
        mul_le_mul_of_nonneg_right
          (hderiv (v x)) (abs_nonneg (Dv x i))
  let ψ :=
    convexApproxSmoothW1p hU hp u x0 hr
  have hψSmooth :
      ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n).toFun := by
    intro n
    exact
      contDiff_convexApproxSmoothW1p_toFun
        hU hp u x0 hr n
  let valueSeq :=
    fun n x => G ((ψ n).toFun x)
  let gradSeq :=
    fun n x i =>
      deriv G ((ψ n).toFun x) * (ψ n).grad x i
  have hvalueSeqMem :
      ∀ n, MemLpOn U p (valueSeq n) := by
    intro n
    exact hcompMem (ψ n).toFun (ψ n).memLp
  have hgradSeqMem :
      ∀ n, GradMemLpOn U p (gradSeq n) := by
    intro n
    exact
      hcompGradMem (ψ n).toFun (ψ n).grad
        (ψ n).memLp (ψ n).gradMemLp
  have hweakSeq :
      ∀ n,
        HasWeakGradientOn U (valueSeq n) (gradSeq n) := by
    intro n
    have hcompSmooth :=
      hG.comp ((hψSmooth n).of_le (by norm_num))
    have hgradient :
        classicalGradient
            (fun x => G ((ψ n).toFun x)) =
          gradSeq n := by
      funext x i
      rw [classicalGradient_apply]
      exact
        fderiv_comp_basisVec
          hGDiff.differentiableAt
          ((hψSmooth n).differentiable
            (by norm_num)).differentiableAt
    rw [← hgradient]
    simpa only [classicalGradient_apply] using!
      HasWeakGradientOn.of_contDiff hcompSmooth
  have hψValue := tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub
        hU hp hpTop u hball hr
  have hvalueSeq :
      Tendsto
        (fun n =>
          eLpNorm
            (fun x =>
              valueSeq n x - G (u.toFun x))
            p (volumeOn U))
        atTop (𝓝 0) := by
    refine       tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds ?_
        (fun _ => zero_le)
        (fun n =>
          (by
            let f := (ψ n).toFun
            have hpoint :
                ∀ x,
                  ‖G (f x) - G (u.toFun x)‖ ≤
                    ‖M • (f x - u.toFun x)‖ := by
              intro x
              rw [norm_smul]
              simp [Real.norm_eq_abs, abs_of_nonneg hM]
              simpa [Real.dist_eq, Real.coe_toNNReal M hM] using (hGLip.dist_le_mul (f x) (u.toFun x))
            calc
              eLpNorm (fun x => G (f x) - G (u.toFun x)) p (volumeOn U) ≤
                  eLpNorm (fun x => M • (f x - u.toFun x)) p (volumeOn U) :=
                eLpNorm_mono ((hGLip.continuous.comp_aestronglyMeasurable (ψ n).memLp.aestronglyMeasurable).sub (hGLip.continuous.comp_aestronglyMeasurable u.memLp.aestronglyMeasurable)) hpoint
              _ = ENNReal.ofReal M *
                    eLpNorm (fun x => f x - u.toFun x) p (volumeOn U) := by
                rw [show
                  (fun x => M • (f x - u.toFun x)) =
                    M • (fun x => f x - u.toFun x) by rfl,
                  eLpNorm_const_smul]
                rw [Real.enorm_eq_ofReal hM]))
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hψValue
        (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨σ, hσStrictMono, hσAe⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm
      (ne_of_gt (zero_lt_one.trans_le hp)) hψValue).exists_seq_tendsto_ae
  have hψGradCoordinate :
      ∀ i,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x =>
                (ψ n).grad x i - u.grad x i)
              p (volumeOn U))
          atTop (𝓝 0) := by
    intro i
    exact tendsto_convexApproxSmoothW1p_grad_coord_eLpNorm_sub
        hU hp hpTop u hball hr i
  have hgradSeq :
      ∀ i,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x =>
                gradSeq (σ n) x i -
                  deriv G (u.toFun x) * u.grad x i)
              p (volumeOn U))
          atTop (𝓝 0) := by
    intro i
    let first :=
      fun n x =>
        deriv G ((ψ (σ n)).toFun x) *
          ((ψ (σ n)).grad x i - u.grad x i)
    let second :=
      fun n x =>
        (deriv G ((ψ (σ n)).toFun x) -
            deriv G (u.toFun x)) *
          u.grad x i
    have hfirstMeas :
        ∀ n,
          AEStronglyMeasurable
            (first n) (volumeOn U) := by
      intro n
      exact
        (hderivContinuous.comp_aestronglyMeasurable
          (ψ (σ n)).memLp.aestronglyMeasurable).mul
          (((ψ (σ n)).grad_memLp i).aestronglyMeasurable.sub
            (u.grad_memLp i).aestronglyMeasurable)
    have hfirst :
        Tendsto
          (fun n =>
            eLpNorm (first n) p (volumeOn U))
          atTop (𝓝 0) := by
      refine         tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds ?_
          (fun _ => zero_le) (by
            intro n
            have hpoint :
                ∀ x,
                  ‖first n x‖ ≤
                    ‖M •
                      ((ψ (σ n)).grad x i -
                        u.grad x i)‖ := by
              intro x
              simp only [first, norm_mul, Real.norm_eq_abs,
                norm_smul, abs_of_nonneg hM]
              exact
                mul_le_mul_of_nonneg_right
                  (hderiv ((ψ (σ n)).toFun x))
                  (abs_nonneg
                    ((ψ (σ n)).grad x i - u.grad x i))
            calc
              eLpNorm (first n) p (volumeOn U) ≤
                  eLpNorm
                    (fun x =>
                      M •
                        ((ψ (σ n)).grad x i -
                          u.grad x i))
                    p (volumeOn U) :=
                eLpNorm_mono (hfirstMeas n) hpoint
              _ = ENNReal.ofReal M *
                    eLpNorm
                      (fun x =>
                        (ψ (σ n)).grad x i - u.grad x i)
                      p (volumeOn U) := by
                rw [show
                  (fun x =>
                    M •
                      ((ψ (σ n)).grad x i -
                        u.grad x i)) =
                    M •
                      (fun x =>
                        (ψ (σ n)).grad x i -
                          u.grad x i) by rfl,
                  eLpNorm_const_smul,
                  Real.enorm_eq_ofReal hM])
      simpa only [mul_zero, Function.comp_apply] using
        ENNReal.Tendsto.const_mul ((hψGradCoordinate i).comp
          hσStrictMono.tendsto_atTop)
          (Or.inr ENNReal.ofReal_ne_top)
    let secondBound : Vec d → ℝ :=
      fun x => (2 * M) * u.grad x i
    have hsecondBound :
        ∀ n, ∀ᵐ x ∂(volumeOn U),
          ‖second n x‖ ≤ ‖secondBound x‖ := by
      intro n
      filter_upwards with x
      have hdiff :
          |deriv G ((ψ (σ n)).toFun x) -
              deriv G (u.toFun x)| ≤
            2 * M := by
        calc
          |deriv G ((ψ (σ n)).toFun x) -
              deriv G (u.toFun x)| ≤
              |deriv G ((ψ (σ n)).toFun x)| +
                |deriv G (u.toFun x)| :=
            abs_sub _ _
          _ ≤ M + M :=
            add_le_add
              (hderiv ((ψ (σ n)).toFun x))
              (hderiv (u.toFun x))
          _ = 2 * M := by ring
      simp only [second, secondBound, norm_mul,
        Real.norm_eq_abs]
      simpa only [abs_of_nonneg hM,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] using
        mul_le_mul_of_nonneg_right hdiff
          (abs_nonneg (u.grad x i))
    have hsecondAe :
        ∀ᵐ x ∂(volumeOn U),
          Tendsto
            (fun n => second n x)
            atTop (𝓝 0) := by
      filter_upwards [hσAe] with x hx
      have hderivTendsto :
          Tendsto
            (fun n =>
              deriv G ((ψ (σ n)).toFun x))
            atTop
            (𝓝 (deriv G (u.toFun x))) :=
        (hderivContinuous.tendsto (u.toFun x)).comp hx
      have hdifference :=
        hderivTendsto.sub
          (tendsto_const_nhds :
            Tendsto
              (fun _ : ℕ => deriv G (u.toFun x))
              atTop
              (𝓝 (deriv G (u.toFun x))))
      simpa only [second, sub_self, zero_mul] using (hdifference.mul_const (u.grad x i))
    have hsecondZero :
        Tendsto
          (fun n =>
            eLpNorm (second n) p (volumeOn U))
          atTop (𝓝 0) := by
      simpa only [Pi.sub_apply, sub_zero] using (tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        hp hpTop (by
          intro n
          exact
            ((hderivContinuous.comp_aestronglyMeasurable
              (ψ (σ n)).memLp.aestronglyMeasurable).sub
              (hderivContinuous.comp_aestronglyMeasurable
                u.memLp.aestronglyMeasurable)).mul
              (u.grad_memLp i).aestronglyMeasurable)
        (MeasureTheory.MemLp.zero :
          MemLp (0 : Vec d → ℝ) p (volumeOn U))
        ((u.grad_memLp i).const_mul (2 * M)) hsecondBound hsecondAe)
    have hdecomp :
        ∀ n,
          (fun x =>
            gradSeq (σ n) x i -
              deriv G (u.toFun x) * u.grad x i) =
            first n + second n := by
      intro n
      funext x
      simp only [gradSeq, first, second,
        Pi.add_apply]
      ring
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by
          simpa only [zero_add] using hfirst.add hsecondZero)
        (fun _ => zero_le)
        (fun n => by
          rw [hdecomp n]
          exact
            eLpNorm_add_le hp)
  exact
    HasWeakGradientOn.of_tendsto_eLpNorm
      (hcompMem u.toFun u.memLp) (hcompGradMem u.toFun u.grad u.memLp u.gradMemLp)
      (fun n => hvalueSeqMem (σ n))
      (fun n => hgradSeqMem (σ n))
      (fun n => hweakSeq (σ n))
      (hvalueSeq.comp hσStrictMono.tendsto_atTop)
      hgradSeq

/-- Compose a representative-level Sobolev function with a `C¹` real
function whose derivative is bounded by `M`. -/
def compContDiffOfDerivBounded
    (hU : IsOpenBoundedConvexDomain U)
    (hp : 1 ≤ p) (hpTop : p ≠ ∞)
    (u : W1pFunction U p)
    {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ t, |deriv G t| ≤ M) :
    W1pFunction U p where
  toFun := fun x => G (u.toFun x)
  grad := fun x i =>
    deriv G (u.toFun x) * u.grad x i
  memLp := by
    let : IsFiniteMeasure (volumeOn U) :=
      hU.isSobolevRegularDomain.isFiniteMeasure_volumeOn
    have hGDiff : Differentiable ℝ G :=
      hG.differentiable (by norm_num)
    have hGLip : LipschitzWith M.toNNReal G :=
      lipschitzWith_of_abs_deriv_le hM hGDiff hderiv
    have hGZeroLip :
        LipschitzWith M.toNNReal
          (fun t => G t - G 0) := by
      intro a b
      simpa only [edist_sub_right] using hGLip a b
    have hshift :
        MemLp
          (fun x => G (u.toFun x) - G 0)
          p (volumeOn U) := by
      exact hGZeroLip.comp_memLp (by simp) u.memLp
    refine
      (hshift.add
        (memLp_const (G 0) :
          MemLp (fun _ : Vec d => G 0)
            p (volumeOn U))).ae_eq ?_
    filter_upwards with x
    simp only [Pi.add_apply]
    ring
  gradMemLp := by
    have hderivContinuous : Continuous (deriv G) :=
      hG.continuous_deriv (by norm_num)
    intro i
    refine MemLp.of_le_mul (c := M) (u.grad_memLp i) ?_ ?_
    · exact
        (hderivContinuous.comp_aestronglyMeasurable
          u.memLp.aestronglyMeasurable).mul
          (u.grad_memLp i).aestronglyMeasurable
    · filter_upwards with x
      simp only [norm_mul, Real.norm_eq_abs]
      exact
        mul_le_mul_of_nonneg_right
          (hderiv (u.toFun x))
          (abs_nonneg (u.grad x i))
  hasWeakGradient :=
    hasWeakGradient_comp_contDiff_of_deriv_bounded
      hU hp hpTop u hG hM hderiv

end W1pFunction

end PDE
