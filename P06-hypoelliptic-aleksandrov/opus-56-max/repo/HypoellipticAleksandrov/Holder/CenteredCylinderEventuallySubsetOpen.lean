module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.StackRelativePath
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import HypoellipticAleksandrov.Holder.MacroscopicPropagationScaling
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.T5
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Basic

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal MatrixOrder BigOperators Topology Convolution Pointwise ContDiff Matrix.Norms.Elementwise

namespace KineticAleksandrovChallenge

/-- The same near-full threshold determines the contractive height and both positivity steps.
The gain `c` is the dimension-only gain supplied by the internally proved ink-spots theorem. -/
theorem exists_joint_growth_parameters (d : ℕ) (hd : 1 ≤ d) (lam Lam eta : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (heta : 0 < eta) (heta1 : eta < 1)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    ∃ (m : ℕ) (delta eps : ℝ), 0 < m ∧
      0 < (((m : ℝ) + 1) / (m : ℝ)) * (1 - c * eta) ∧
      (((m : ℝ) + 1) / (m : ℝ)) * (1 - c * eta) < 1 ∧
      0 < delta ∧ delta < 1 ∧ 0 < eps ∧ eps < 1 ∧
      kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps ''
        referenceRegion d m (referenceBound m) ⊆
          backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
      closure (kineticAffine (⟨0, 0, 0⟩ : KineticPoint d) eps '' samplingCylinder d m) ⊆
        backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
      (∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
        ∀ (P0 : KineticPoint d) (r ell : ℝ), 0 < r → 0 ≤ ell →
        ∀ O : Set (KineticPoint d), IsOpen O →
          closure (kineticAffine P0 r '' stackComparisonRegion d m) ⊆ O →
        ∀ u : KineticPoint d → ℝ, (∀ Z ∈ O, 0 ≤ u Z) →
          IsGrowing A O eta u →
          (1 - eta) * (volume (backwardCylinder P0 r)).toReal ≤
            (volume ({Z | ell ≤ u Z} ∩ backwardCylinder P0 r)).toReal →
          ∀ Z ∈ forwardStack P0 r m, delta * ell ≤ u Z) := by
  obtain ⟨m, hm, ha, ha1⟩ := exists_contractive_stack_height hc hc1 heta heta1
  -- A common dimensionless propagation constant works for every physical cap-to-stack path.
  obtain ⟨delta, hdelta, hdelta1, hstack⟩ : ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
          ∀ (P0 : KineticPoint d) (r ell : ℝ), 0 < r → 0 ≤ ell →
          ∀ O : Set (KineticPoint d), IsOpen O →
            closure (kineticAffine P0 r '' stackComparisonRegion d m) ⊆ O →
          ∀ u : KineticPoint d → ℝ, (∀ P ∈ O, 0 ≤ u P) →
            IsComparable A O u →
            (∀ Z ∈ kineticAffine P0 r '' cap d, (3 / 4 : ℝ) * ell ≤ u Z) →
            ∀ P ∈ forwardStack P0 r m, delta * ell ≤ u P := by
      let M := (m : ℝ) + 1
      have hM : 0 < M := by dsimp only [M]; positivity
      have hacc : 0 < stackAcceleration m := by unfold stackAcceleration; positivity
      obtain ⟨c, hc, hc1, hprop⟩ := propagation_dimensionless d hd lam Lam
        (1 / (32 * M)) (stackAcceleration m * Real.sqrt M)
        (1 / (1024 * M ^ (3 / 2 : ℝ))) (1 / (16 * Real.sqrt M))
        hlam hLam (by positivity) (by
          apply (div_le_one (by positivity : 0 < 32 * M)).mpr
          dsimp only [M]
          have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith only [hm]) (by positivity) (by positivity) (by positivity)
      refine ⟨(3 / 4 : ℝ) * c, by positivity, by linarith only [hc1], ?_⟩
      intro A hA P0 r ell hr hell O hO hregion u hnonneg hu hcap P hP
      -- Exact source cap and comparison-region corridors for every stack endpoint.
      obtain ⟨x, v, hsk, _, _, hxP, hvP, hTlo, hThi, hcapCorr, hfullCorr⟩ : ∃ x v ,
              IsSkeleton x v ((384*(m+2)+32)/r)
                (-(r^2/32)) (P.time-stackStartTime P0 r) ∧
              x 0 = stackStartPosition P0 r ∧ v 0 = P0.velocity ∧
              x (P.time-stackStartTime P0 r) = P.position ∧
              v (P.time-stackStartTime P0 r) = P.velocity ∧
              r^2/8 ≤ P.time-stackStartTime P0 r ∧
              P.time-stackStartTime P0 r ≤ (m+1)*r^2 ∧
              corridor (stackStartTime P0 r) (-(r^2/32)) 0 (r^3/(2*8^3)) (r/16) x v ⊆
                kineticAffine P0 r '' cap d ∧
              corridor (stackStartTime P0 r) (-(r^2/32)) (P.time-stackStartTime P0 r)
                (r^3/(2*8^3)) (r/16) x v ⊆ kineticAffine P0 r '' stackComparisonRegion d m := by
          obtain ⟨hlo, hhi, -, -⟩ := stack_endpoint_data P0 P hr m hP
          obtain ⟨x, v, hsk, hx0, hv0, hxT, hvT, hleft, hb⟩ := exists_stack_path P0 P hr m hP
          -- A uniformly bounded path corridor stays in the fixed comparison box.
          have full_corridor_subset_comparison : corridor (stackStartTime P0 r) (-(r^2/32)) (stackTravelTime P0 P r)
                (r^3/(2*8^3)) (r/16) x v ⊆ kineticAffine P0 r '' stackComparisonRegion d m := by
            intro Z hZ
            apply (mem_kineticAffine_image_iff P0 Z hr.ne' _).mpr
            have hsq := pow_pos hr 2
            have hcube := pow_pos hr 3
            obtain ⟨hx, hv⟩ := hb _ hZ.1
            have hrel : relativePosition P0 Z =
                (Z.position-x (Z.time-stackStartTime P0 r))+
                  (x (Z.time-stackStartTime P0 r)-stackStartPosition P0 r-
                    (Z.time-stackStartTime P0 r) • P0.velocity) := by
              rw [← stack_relative_path]
              ext i
              simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              ring
            have hn := vecEuclideanNorm_add_le
              (Z.position-x (Z.time-stackStartTime P0 r))
              (x (Z.time-stackStartTime P0 r)-stackStartPosition P0 r-
                (Z.time-stackStartTime P0 r) • P0.velocity)
            rw [← hrel] at hn
            have hvn := vecEuclideanNorm_add_le
              (Z.velocity-v (Z.time-stackStartTime P0 r))
              (v (Z.time-stackStartTime P0 r)-P0.velocity)
            rw [sub_add_sub_cancel] at hvn
            refine ⟨?_, ?_, ?_, ?_⟩
            · apply (lt_div_iff₀ hsq).mpr
              have := hZ.1.1
              dsimp [stackStartTime] at this
              nlinarith
            · apply (div_lt_iff₀ hsq).mpr
              have := hZ.1.2
              dsimp [stackStartTime] at this
              nlinarith
            · rw [inverse_position_norm P0 Z hr]
              apply (div_lt_iff₀ hcube).mpr
              have := hZ.2.1
              linarith
            · rw [inverse_velocity_norm P0 Z hr]
              apply (div_lt_iff₀ hr).mpr
              have := hZ.2.2
              linarith
          exact ⟨x, v, hsk, hx0, hv0, hxT, hvT, hlo, hhi,
            initial_corridor_subset_cap P0 hr x v hleft,
            full_corridor_subset_comparison⟩
      -- The source normalized corridor parameters recover their exact physical values.
      obtain ⟨hscaleTime, hscaleH, hscaleX, hscaleV⟩ : (1 / (32 * (m + 1))) * ((m + 1) * r ^ 2) = r ^ 2 / 32 ∧
            (stackAcceleration m * Real.sqrt (m + 1)) /
              Real.sqrt ((m + 1) * r ^ 2) = stackAcceleration m / r ∧
            (1 / (1024 * ((m + 1) ^ (3 / 2 : ℝ)))) *
              ((m + 1) * r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 / (2 * 8 ^ 3) ∧
            (1 / (16 * Real.sqrt (m + 1))) *
              Real.sqrt ((m + 1) * r ^ 2) = r / 16 := by
        have hM : 0 < (m : ℝ) + 1 := by positivity
        have hsqrt : Real.sqrt ((m + 1) * r ^ 2) =
            Real.sqrt (m + 1) * r := by
          rw [Real.sqrt_mul hM.le, Real.sqrt_sq_eq_abs, abs_of_pos hr]
        have hpow : ((m + 1) * r ^ 2) ^ (3 / 2 : ℝ) =
            (m + 1) ^ (3 / 2 : ℝ) * r ^ 3 := by
          rw [Real.mul_rpow hM.le (sq_nonneg r), ← Real.rpow_natCast r 2,
            ← Real.rpow_mul hr.le]
          norm_num
        refine ⟨?_, ?_, ?_, ?_⟩
        · field_simp
        · grind
        · rw [hpow]
          norm_num
          field_simp
        grind
      have hT1 : 0 < M * r ^ 2 := mul_pos hM (sq_pos_of_pos hr)
      have hPO : P ∈ O := by
        have hpoint : P ∈ corridor (stackStartTime P0 r) (-(r ^ 2 / 32))
            (P.time - stackStartTime P0 r) (r ^ 3 / (2 * 8 ^ 3)) (r / 16) x v := by
          refine ⟨⟨by linarith only [hTlo, sq_pos_of_pos hr], le_rfl⟩, ?_, ?_⟩
          · rw [hxP, sub_self]
            norm_num [vecEuclideanNorm, vecNormSq, vecDot]
            positivity
          · rw [hvP, sub_self]
            norm_num [vecEuclideanNorm, vecNormSq, vecDot]
            positivity
        exact hregion (subset_closure (hfullCorr hpoint))
      have hprop' := hprop (M * r ^ 2) hT1 A hA O hO
        (stackStartTime P0 r) P hPO
      rw [neg_mul, hscaleTime, hscaleH, hscaleX, hscaleV] at hprop'
      have htlo : r ^ 2 / 32 ≤ P.time - stackStartTime P0 r := by
        linarith only [hTlo, sq_pos_of_pos hr]
      have hbound := hprop' htlo hThi x v (by simpa only [stackAcceleration] using hsk) hxP hvP
        (fun Q hQ => hregion (subset_closure (hfullCorr hQ))) ((3 / 4 : ℝ) * ell)
        (mul_nonneg (by norm_num) hell) u hnonneg hu
        (fun Q hQ ht => hcap Q (hcapCorr ⟨⟨hQ.1.1, sub_nonpos.mpr ht⟩, hQ.2⟩))
      convert hbound using 1
      ring
  obtain ⟨eps, heps, heps1, _, _, _, _, hscaled, hsigma⟩ := exists_reference_geometry d m
  refine ⟨m, delta, eps, hm, ha, ha1, hdelta, hdelta1,
    heps, heps1, hscaled, hsigma, ?_⟩
  intro A hA P0 r ell hr hell O hO hregion u hnonneg hu hdensity
  have hQO : closure (backwardCylinder P0 r) ⊆ O := by
    apply (closure_mono ?_).trans hregion
    rw [← kineticAffine_image_unitCylinder P0 hr]
    apply image_mono
    exact subset_closure.trans (stackComparisonRegion_geometry d m).2.2.1
  exact hstack A hA P0 r ell hr hell O hO hregion u hnonneg hu.1
    (hu.2 P0 r ell hr hell hQO hdensity)

/-- The power sum has the shifted recurrence used in the density ladder. -/
theorem ladder_power_sum_succ (q : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), q ^ k) =
      q * (∑ k ∈ Finset.range n, q ^ k) + 1 := by
  rw [Finset.sum_range_succ']
  simp
  rw [Finset.mul_sum]
  ring

/-- The exact source ladder gives its terminal-level lower bound by numeric induction. -/
theorem density_ladder_numeric {a beta L0 : ℝ} (ha : 0 < a) (e : ℕ → ℝ) (N : ℕ)
    (hzero : beta ≤ e 0) (hstep : ∀ j < N, e j ≤ a * (e (j + 1) + L0)) :
    a⁻¹ ^ N * beta - L0 * (∑ k ∈ Finset.range N, a⁻¹ ^ k) ≤ e N := by
  have hrec : ∀ j < N, a⁻¹ * e j - L0 ≤ e (j + 1) := by
    intro j hj
    have he := mul_le_mul_of_nonneg_left (hstep j hj) (inv_nonneg.mpr ha.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul] at he
    linarith
  have hbound : ∀ n, n ≤ N →
      a⁻¹ ^ n * beta - L0 * (∑ k ∈ Finset.range n, a⁻¹ ^ k) ≤ e n := by
    intro n
    induction n with
    | zero => simp_all
    | succ n ih =>
      intro hn
      have he := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn))
        (inv_nonneg.mpr ha.le)
      have hr := hrec n (Nat.lt_of_succ_le hn)
      rw [ladder_power_sum_succ, pow_succ]
      linarith
  grind

/-- Fixing N first allows the source leakage radius to be chosen strictly positive and small. -/
theorem exists_density_leakage_choice {a eta beta C V : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (_heta1 : eta < 1) (hbeta : 0 < beta) (hC : 0 < C) (hV : 0 < V)
    (m : ℕ) (hm : 0 < m) :
    ∃ N , 1 ≤ N ∧ a⁻¹ ^ N * beta > 1 - eta ∧
      ∃ r0 , 0 < r0 ∧ r0 < 1 ∧
        (C * m * r0 ^ 2 / V) * (∑ k ∈ Finset.range N, a⁻¹ ^ k) <
          a⁻¹ ^ N * beta - (1 - eta) := by
  have hq := (one_lt_inv₀ ha).mpr ha1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 - eta) / beta) hq
  let N := n + 1
  have hN : 1 ≤ N := by omega
  have hn' := pow_le_pow_right₀ hq.le (Nat.le_succ n)
  have hbig : 1 - eta < a⁻¹ ^ N * beta := (div_lt_iff₀ hbeta).mp (hn.trans_le hn')
  let S := ∑ k ∈ Finset.range N, a⁻¹ ^ k
  have hS : 0 < S := Finset.sum_pos (fun k _ => pow_pos (inv_pos.mpr ha) k)
    (Finset.nonempty_range_iff.mpr (by omega))
  let D := (C * m / V) * S
  have hD : 0 < D := mul_pos (div_pos (mul_pos hC (Nat.cast_pos.mpr hm)) hV) hS
  let gap := a⁻¹ ^ N * beta - (1 - eta)
  have hgap := sub_pos.mpr hbig
  let r0 := min (1 / 2) (Real.sqrt (gap / (2 * D)))
  have hr0 : 0 < r0 := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hr01 : r0 < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hrsq : r0 ^ 2 ≤ gap / (2 * D) := by
    have he := (sq_le_sq₀ hr0.le (Real.sqrt_nonneg _)).mpr (min_le_right _ _)
    rwa [Real.sq_sqrt (by positivity)] at he
  have hhalf : D * r0 ^ 2 ≤ gap / 2 := by
    have he := mul_le_mul_of_nonneg_left hrsq hD.le
    apply he.trans_eq
    field_simp
  refine ⟨N, hN, hbig, r0, hr0, hr01, ?_⟩
  have heq : (C * m * r0 ^ 2 / V) * S = D * r0 ^ 2 := by
    ring
  rw [heq]
  exact hhalf.trans_lt (by linarith only [hgap])

/-- Every bounded kinetic set has a compact coordinate envelope. -/
theorem bounded_kinetic_compact_envelope {d : ℕ} {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) : ∃ K : Set (KineticPoint d), IsCompact K ∧ E ⊆ K := by
  let e := KineticPoint.isometryEquivProd d
  have hb := e.isometry.lipschitzWith.isBounded_image hE
  refine ⟨(KineticPoint.homeomorphProd d).symm '' closure (e '' E),
    hb.isCompact_closure.image (KineticPoint.homeomorphProd d).symm.continuous, ?_⟩
  intro P hP
  exact ⟨e P, subset_closure ⟨P, hP, rfl⟩, e.symm_apply_apply P⟩

/-- Affine images of bounded kinetic sets have compact coordinate envelopes. -/
theorem isBounded_kineticAffine_image {d : ℕ} (P0 : KineticPoint d) (R : ℝ)
    {E : Set (KineticPoint d)} (hE : Bornology.IsBounded E) :
    Bornology.IsBounded (kineticAffine P0 R '' E) := by
  obtain ⟨K, hK, hEK⟩ := bounded_kinetic_compact_envelope hE
  exact (hK.image (continuous_kineticAffine P0 R)).isBounded.subset (image_mono hEK)

/-- The exact source stack identity is preserved by arbitrary affine composition. -/
theorem kineticAffine_image_stack {d : ℕ} (P0 P : KineticPoint d)
    (R r : ℝ) (hR : 0 < R) (hr : 0 < r) (m : ℕ) :
    kineticAffine P0 R '' forwardStack P r m =
      forwardStack (kineticAffine P0 R P) (R * r) m := by
  rw [← kineticAffine_image_forwardStack P hr m, image_image, ← Function.comp_def,
    kineticAffine_comp,
    kineticAffine_image_forwardStack _ (mul_pos hR hr) m]

/-- The unit backward cylinder used by the covering theorem. -/
def unitCylinder (d : ℕ) : Set (KineticPoint d) := backwardCylinder ⟨0, 0, 0⟩ 1

/-- Proportional gain from factor-eight kinetic selection. -/
def coveringGain (d : ℕ) : ℝ := (8^(4*d+2))⁻¹

/-- A single dimension-only constant absorbs both spatial and delayed leakage shells. -/
def coveringLeakage (d : ℕ) : ℝ :=
  (32+4*5^d+4*d)*(volume (unitCylinder d)).toReal

/-- The gain is positive and no larger than one half. -/
theorem coveringGain_bounds (d : ℕ) : 0 < coveringGain d ∧ coveringGain d ≤ 1/2 := by
  have hB : 2 ≤ (8 : ℝ)^(4*d+2) := by
    rw [pow_add]
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := 4*d)
    norm_num
    nlinarith
  have heq : coveringGain d*(8 : ℝ)^(4*d+2) = 1 := inv_mul_cancel₀ (by positivity)
  exact ⟨inv_pos.mpr (by positivity), by nlinarith⟩

/-- The delayed multiplier is at least one for every positive natural height. -/
theorem delay_multiplier_ge_one {m : ℕ} (hm : 0 < m) :
    1 ≤ (m+1)/(m : ℝ) := by
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

/-- A positive threshold leaves at least half of the multiplicative density factor. -/
theorem density_factor_bounds (d : ℕ) {eta : ℝ} (heta : 0 < eta) (heta1 : eta < 1) :
    1/2 ≤ 1-coveringGain d*eta ∧ 1-coveringGain d*eta ≤ 1 := by
  obtain ⟨hc, hc1⟩ := coveringGain_bounds d
  constructor <;> nlinarith

/-- The leakage constant is positive and at least 32 times unit volume. -/
theorem coveringLeakage_bounds (d : ℕ) : 0 < coveringLeakage d ∧
    32*(volume (unitCylinder d)).toReal ≤ coveringLeakage d := by
  have hV : 0 < (volume (unitCylinder d)).toReal := ENNReal.toReal_pos
    (volume_cylinder_pos_ne_top _ zero_lt_one).1.ne'
    (volume_cylinder_pos_ne_top _ zero_lt_one).2
  have hk : 0 ≤ (5 : ℝ)^d := by positivity
  dsimp [coveringLeakage]
  constructor <;> nlinarith

/-- When the error height is at least 1/16 the desired upper bound is already unit volume. -/
theorem trivial_large_height {V f C q a h : ℝ} (hV : 0 ≤ V) (hf : 0 ≤ f)
    (hC : 32*V ≤ C) (hq : 1 ≤ q) (ha : 1/2 ≤ a) (hh : 1/16 ≤ h) :
    V ≤ q*a*(f+C*h) := by
  have hqa : 1/2 ≤ q*a := by nlinarith
  have hnon : 0 ≤ f+C*h := by nlinarith
  nlinarith

/-- The top of a time-centered cylinder based at P. -/
def centeredTop {d : ℕ} (P : KineticPoint d) (r : ℝ) : KineticPoint d :=
  ⟨P.time + r ^ 2 / 2, P.position + (r ^ 2 / 2) • P.velocity, P.velocity⟩

/-- The literal time-centered cylinder used for differentiation. -/
def centeredCylinder {d : ℕ} (P : KineticPoint d) (r : ℝ) : Set (KineticPoint d) :=
  backwardCylinder (centeredTop P r) r

/-- Centering preserves the free-transport position coordinate. -/
theorem relativePosition_centeredTop {d : ℕ} (P X : KineticPoint d) (r : ℝ) :
    relativePosition (centeredTop P r) X = relativePosition P X := by
  ext i
  simp [relativePosition, centeredTop, Pi.add_apply]
  ring

/-- Membership in the centered basis is stated in its physical Euclidean coordinates. -/
theorem mem_centeredCylinder_iff {d : ℕ} (P X : KineticPoint d) {r : ℝ}
    (hr : 0 < r) :
    X ∈ centeredCylinder P r ↔
      |X.time-P.time| < r ^ 2 / 2 ∧
      vecEuclideanNorm (X.velocity-P.velocity) < r ∧
      vecEuclideanNorm (relativePosition P X) < r ^ 3 := by
  rw [centeredCylinder, mem_backwardCylinder_iff,
    mem_euclideanBall_iff_vecEuclideanNorm_lt hr,
    mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3),
    relativePosition_centeredTop, sub_zero]
  simp [centeredTop]
  grind

/-- The distinguished point belongs to each positive centered cylinder. -/
theorem self_mem_centeredCylinder {d : ℕ} (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) : P ∈ centeredCylinder P r := by
  rw [mem_centeredCylinder_iff P P hr]
  have hz : vecEuclideanNorm (0 : Vec d) = 0 :=
    vecEuclideanNorm_eq_zero_iff.mpr rfl
  simp_all

/-- Every bounded kinetic set has finite volume. -/
theorem volume_bounded_ne_top {d : ℕ} {E : Set (KineticPoint d)}
    (hE : Bornology.IsBounded E) : volume E ≠ ⊤ := by
  -- The transported product metric is proper; this statement concerns topology only.
  let : ProperSpace (KineticPoint d) := by
    refine ⟨fun P R => ?_⟩
    have h := (isCompact_closedBall ((KineticPoint.isometryEquivProd d) P) R).image
      (KineticPoint.isometryEquivProd d).symm.continuous
    rw [(KineticPoint.isometryEquivProd d).symm.image_closedBall,
      (KineticPoint.isometryEquivProd d).symm_apply_apply] at h
    exact h
  -- Literal kinetic Lebesgue volume is locally finite.
  let : IsLocallyFiniteMeasure (volume : Measure (KineticPoint d)) :=
    by
      refine ⟨fun P => ?_⟩
      refine ⟨centeredCylinder P 1,
        (isOpen_cylinder (centeredTop P 1) 1).mem_nhds (self_mem_centeredCylinder P zero_lt_one),
        ?_⟩
      exact lt_top_iff_ne_top.mpr (volume_cylinder_pos_ne_top (centeredTop P 1) zero_lt_one).2
  exact hE.measure_lt_top.ne

/-- Critical cylinders have exactly the prescribed density and lie inside Q. -/
def criticalParameters {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ) :
    Set (KineticPoint d × ℝ) :=
  {z | 0 < z.2 ∧ backwardCylinder z.1 z.2 ⊆ unitCylinder d ∧
    (volume (E ∩ backwardCylinder z.1 z.2)).toReal =
      (1-eta)*(volume (backwardCylinder z.1 z.2)).toReal}

/-- The open union of all critical cylinders. -/
def criticalUnion {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ) : Set (KineticPoint d) :=
  ⋃ z ∈ criticalParameters E eta, backwardCylinder z.1 z.2

/-- The critical union is open. -/
theorem isOpen_criticalUnion {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ) :
    IsOpen (criticalUnion E eta) := isOpen_biUnion fun z _ => isOpen_cylinder z.1 z.2

/-- Round product boxes use native Euclidean spatial and velocity balls. -/
def roundBox (d : ℕ) (a b R : ℝ) : Set (KineticPoint d) :=
  {X | a < X.time ∧ X.time < b ∧
    X.position ∈ euclideanBall 0 R ∧ X.velocity ∈ euclideanBall 0 1}

/-- The spatial core whose complement is charged in the critical-cylinder proof. -/
def spatialCore (d : ℕ) (R : ℝ) : Set (KineticPoint d) := roundBox d (-1) 0 (1-2*R^2)

/-- Centers of a path retaining X while shrinking velocity toward the origin. -/
def saturationCenter {d : ℕ} (X : KineticPoint d) (r : ℝ) : KineticPoint d :=
  ⟨(1-r^2)*X.time, X.position+(((1-r^2)*X.time)-X.time) • ((1-r) • X.velocity),
    (1-r) • X.velocity⟩

/-- Native coordinate inequalities for membership in the unit cylinder. -/
theorem mem_unitCylinder_iff {d : ℕ} (X : KineticPoint d) :
    X ∈ unitCylinder d ↔ -1 < X.time ∧ X.time < 0 ∧
      vecEuclideanNorm X.velocity < 1 ∧ vecEuclideanNorm X.position < 1 := by
  simp [unitCylinder, mem_backwardCylinder_iff, zero_sub, one_pow,
    mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero,
    relativePosition, smul_zero]

/-- The point retained by the admissible path has zero relative position. -/
theorem relativePosition_saturationCenter {d : ℕ} (X : KineticPoint d) (r : ℝ) :
    relativePosition (saturationCenter X r) X = 0 := by
  ext i
  simp [relativePosition, saturationCenter, Pi.smul_apply]
  ring

/-- Every positive-radius path cylinder contains its point. -/
theorem self_mem_saturationCylinder {d : ℕ} {X : KineticPoint d}
    (hX : X ∈ unitCylinder d) {r : ℝ} (hr : 0 < r) :
    X ∈ backwardCylinder (saturationCenter X r) r := by
  obtain ⟨htlo, hthi, hv, _⟩ := (mem_unitCylinder_iff X).mp hX
  have hr2 := sq_pos_of_pos hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1-r^2)*X.time-r^2 < X.time
    nlinarith
  · change X.time < (1-r^2)*X.time
    nlinarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt hr]
    have heq : X.velocity-(saturationCenter X r).velocity = r • X.velocity := by
      ext i
      simp [saturationCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, vecEuclideanNorm_smul, abs_of_pos hr]
    nlinarith
  · rw [relativePosition_saturationCenter]
    exact center_mem_euclideanBall 0 (pow_pos hr 3)

/-- Intersection volume minus the near-full threshold along the admissible path. -/
def saturationGap {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ)
    (X : KineticPoint d) (r : ℝ) : ℝ :=
  (volume (E ∩ backwardCylinder (saturationCenter X r) r)).toReal-
    (1-eta)*(volume (backwardCylinder (saturationCenter X r) r)).toReal

/-- Two points in the same backward cylinder differ in time by less than its squared radius. -/
theorem abs_time_sub_lt_sq {d : ℕ} {P X Y : KineticPoint d} {r : ℝ}
    (hX : X ∈ backwardCylinder P r) (hY : Y ∈ backwardCylinder P r) :
    |X.time - Y.time| < r ^ 2 := by
  rw [abs_lt]
  constructor <;> linarith only [hX.1, hX.2.1, hY.1, hY.2.1]

/-- Points of a path cylinder stay within r² in time of its retained point. -/
theorem saturationCylinder_time_bound {d : ℕ} {X Y : KineticPoint d}
    (hX : X ∈ unitCylinder d) {r : ℝ} (hr : 0 < r)
    (hY : Y ∈ backwardCylinder (saturationCenter X r) r) :
    |Y.time-X.time| < r^2 :=
  abs_time_sub_lt_sq hY (self_mem_saturationCylinder hX hr)

/-- The path is contained in the unit cylinder away from a spatial shell. -/
theorem saturationCylinder_subset_unit {d : ℕ} {X : KineticPoint d}
    (hX : X ∈ unitCylinder d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hR : R ≤ 1) (hx : vecEuclideanNorm X.position < 1-2*R^2) :
    backwardCylinder (saturationCenter X r) r ⊆ unitCylinder d := by
  obtain ⟨htlo, hthi, hv, _⟩ := (mem_unitCylinder_iff X).mp hX
  have hv0 := vecEuclideanNorm_nonneg X.velocity
  have hvc : vecEuclideanNorm (saturationCenter X r).velocity ≤ 1-r := by
    change vecEuclideanNorm ((1-r) • X.velocity) ≤ 1-r
    rw [vecEuclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr (hrR.trans hR))]
    nlinarith
  intro Y hY
  apply (mem_unitCylinder_iff Y).mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbot : -1 ≤ (saturationCenter X r).time-r^2 := by
      change -1 ≤ (1-r^2)*X.time-r^2
      have : 0 ≤ 1-r^2 := by nlinarith
      nlinarith
    exact hbot.trans_lt hY.1
  · have htop : (saturationCenter X r).time ≤ 0 := by
      change (1-r^2)*X.time ≤ 0
      apply mul_nonpos_of_nonneg_of_nonpos <;> nlinarith
    exact hY.2.1.trans_le htop
  · have hy := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hY.2.2.1
    have heq : Y.velocity = (Y.velocity-(saturationCenter X r).velocity)+
        (saturationCenter X r).velocity := by abel
    rw [heq]
    exact (vecEuclideanNorm_add_le _ _).trans_lt (by linarith)
  · have hy := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (pow_pos hr 3)).mp hY.2.2.2
    rw [sub_zero] at hy
    have heq : Y.position = X.position+relativePosition (saturationCenter X r) Y+
        (Y.time-X.time) • (saturationCenter X r).velocity := by
      ext i
      simp [relativePosition, saturationCenter, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hnorm := vecEuclideanNorm_add_le X.position
      (relativePosition (saturationCenter X r) Y)
    have hnorm2 := vecEuclideanNorm_add_le
      (X.position+relativePosition (saturationCenter X r) Y)
      ((Y.time-X.time) • (saturationCenter X r).velocity)
    have hmul :=
      calc
        _ ≤ r^2*(1-r) := mul_le_mul (saturationCylinder_time_bound hX hr hY).le hvc
          (vecEuclideanNorm_nonneg _) (sq_nonneg r)
        _ ≤ r^2 := by nlinarith
    rw [vecEuclideanNorm_smul] at hnorm2
    have hs : r^2 ≤ R^2 := by nlinarith
    have hc : r^3 ≤ r^2 := by nlinarith
    rw [heq]
    linarith

/-- Exact homogeneous scaling of cylinder volume, independent of the center. -/
theorem volume_cylinder_eq_unit {d : ℕ} (P : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    volume (backwardCylinder P r) = ENNReal.ofReal (r ^ (4*d+2)) *
      volume (backwardCylinder (⟨0,0,0⟩ : KineticPoint d) 1) := by
  rw [volume_cylinder_product P hr, volume_cylinder_product ⟨0,0,0⟩ zero_lt_one]
  rw [volume_euclideanBall_eq_unit_mul_of_pos 0 (pow_pos hr 3),
    volume_euclideanBall_eq_unit_mul_of_pos 0 hr]
  simp
  have hp : r ^ 2 * (r ^ 3) ^ d * r ^ d = r ^ (4*d+2) := by
    ring
  have hcoeff : ENNReal.ofReal (r ^ (4*d+2)) = ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal ((r ^ 3) ^ d) * ENNReal.ofReal (r ^ d) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le 2),
      ← ENNReal.ofReal_mul (by positivity), hp]
  rw [hcoeff]
  ring

/-- Points of E with arbitrarily small failures of a fixed near-full density threshold. -/
def densityFailure {d : ℕ} (E : Set (KineticPoint d)) (eta : ℝ) : Set (KineticPoint d) :=
  {P | P ∈ E ∧ ∀ r0 , 0 < r0 → ∃ r , 0 < r ∧ r < r0 ∧
    (volume (E ∩ centeredCylinder P r)).toReal <
      (1-eta)*(volume (centeredCylinder P r)).toReal}

/-- The union of radius-at-most-one cylinders where E occupies at least the threshold.
The threshold is in ENNReal so the measure calculation stays exact before finite conversions. -/
def maximalCylinderUnion {d : ℕ} (E : Set (KineticPoint d)) (tau : ENNReal) :
    Set (KineticPoint d) :=
  ⋃ z ∈ {z : KineticPoint d × ℝ | 0 < z.2 ∧ z.2 ≤ 1 ∧
    tau * volume (backwardCylinder z.1 z.2) ≤ volume (E ∩ backwardCylinder z.1 z.2)},
    backwardCylinder z.1 z.2

/-- Kinetic Lebesgue volume is outer regular by its defining coordinate homeomorphism. -/
theorem outerRegular_kinetic_volume (d : ℕ) :
    Measure.OuterRegular (volume : Measure (KineticPoint d)) := by
  change Measure.OuterRegular
    (Measure.map (KineticPoint.homeomorphProd d).symm
      (volume : Measure (ℝ × (Vec d × Vec d))))
  let : Measure.Regular (volume : Measure (ℝ × (Vec d × Vec d))) :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure volume
  exact Measure.OuterRegular.map (KineticPoint.homeomorphProd d).symm volume

/-- Centered kinetic inflation by the factor k. -/
def inflatedCylinder {d : ℕ} (P : KineticPoint d) (r k : ℝ) :
    Set (KineticPoint d) := backwardCylinder (inflationCenter P r k) (k * r)

/-- Eightfold centered inflation has exactly the homogeneous volume multiplier. -/
theorem volume_inflatedCylinder {d : ℕ} (P : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    volume (inflatedCylinder P r 8) = ENNReal.ofReal (8 ^ (4*d+2)) *
      volume (backwardCylinder P r) := by
  rw [inflatedCylinder, volume_cylinder_eq_unit _ (mul_pos (by norm_num) hr),
    volume_cylinder_eq_unit P hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Positive-radius cylinders have an explicit interior point. -/
theorem cylinder_nonempty {d : ℕ} (P : KineticPoint d) {r : ℝ} (hr : 0 < r) :
    (backwardCylinder P r).Nonempty := by
  refine ⟨⟨P.time - r ^ 2 / 2, P.position - (r ^ 2 / 2) • P.velocity, P.velocity⟩,
    ?_, ?_, center_mem_euclideanBall _ hr, ?_⟩
  · nlinarith
  · nlinarith
  · have heq : relativePosition P
        ⟨P.time - r ^ 2 / 2, P.position - (r ^ 2 / 2) • P.velocity, P.velocity⟩ = 0 := by
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      ring
    rw [heq]
    exact center_mem_euclideanBall 0 (pow_pos hr 3)

/-- Inflation preserves the free-transport position coordinates. -/
theorem relativePosition_inflationCenter {d : ℕ} (P Z : KineticPoint d) (r k : ℝ) :
    relativePosition (inflationCenter P r k) Z = relativePosition P Z := by
  ext i
  simp [relativePosition, inflationCenter, Pi.add_apply]
  ring

/-- A cylinder intersecting another of at least half its radius lies in its eightfold inflation. -/
theorem cylinder_subset_inflation_of_inter {d : ℕ} {P Q : KineticPoint d} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrs : r ≤ 2 * s)
    (hinter : (backwardCylinder P r ∩ backwardCylinder Q s).Nonempty) :
    backwardCylinder P r ⊆ inflatedCylinder Q s 8 := by
  obtain ⟨Z, hZP, hZQ⟩ := hinter
  have hr2 : r ^ 2 ≤ 4 * s ^ 2 := by
    nlinarith
  have hr3 : r ^ 3 ≤ 8 * s ^ 3 := by
    nlinarith
  -- Euclidean velocity separation between intersecting cylinders.
  have velocity_centers_lt : vecEuclideanNorm (P.velocity - Q.velocity) < r + s := by
    have hP := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hZP.2.2.1
    have hQ := (mem_euclideanBall_iff_vecEuclideanNorm_lt hs).mp hZQ.2.2.1
    have heq : P.velocity - Q.velocity =
        -(Z.velocity - P.velocity) + (Z.velocity - Q.velocity) := by abel
    rw [heq]
    calc
      _ ≤ vecEuclideanNorm (-(Z.velocity - P.velocity)) +
          vecEuclideanNorm (Z.velocity - Q.velocity) := vecEuclideanNorm_add_le _ _
      _ < r + s := by rw [vecEuclideanNorm_neg]; linarith
  have hvPQ := velocity_centers_lt
  intro X hX
  have htime := abs_time_sub_lt_sq hX hZP
  have hXP := (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mp hX.2.2.2
  have hZP' := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hr 3)).mp hZP.2.2.2
  have hZQ' := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos hs 3)).mp hZQ.2.2.2
  simp at hXP hZP' hZQ'
  have hpos : vecEuclideanNorm (relativePosition Q X) < 29 * s ^ 3 := by
    -- Relative position at different centers can be compared using a shared point.
    have relativePosition_change_center : relativePosition Q X = relativePosition P X - relativePosition P Z +
          relativePosition Q Z + (X.time - Z.time) • (P.velocity - Q.velocity) := by
      ext i
      simp [relativePosition, Pi.add_apply]
      ring
    rw [relativePosition_change_center]
    have htri := vecEuclideanNorm_add_le
      (relativePosition P X - relativePosition P Z + relativePosition Q Z)
      ((X.time - Z.time) • (P.velocity - Q.velocity))
    have htri' := vecEuclideanNorm_add_le
      (relativePosition P X - relativePosition P Z) (relativePosition Q Z)
    have htri'' := vecEuclideanNorm_add_le
      (relativePosition P X) (-(relativePosition P Z))
    rw [← sub_eq_add_neg, vecEuclideanNorm_neg] at htri''
    rw [vecEuclideanNorm_smul] at htri
    have hprod : |X.time - Z.time| *
        vecEuclideanNorm (P.velocity - Q.velocity) ≤ 12 * s ^ 3 := by
      calc
        _ ≤ (4 * s ^ 2) * (3 * s) :=
          mul_le_mul (htime.le.trans hr2) (by linarith)
            (vecEuclideanNorm_nonneg _) (by positivity)
        _ = 12 * s ^ 3 := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [inflationCenter]
    nlinarith only [(abs_lt.mp htime).1, hZQ.1, hr2]
  · simp [inflationCenter]
    nlinarith only [(abs_lt.mp htime).2, hZQ.2.1, hr2]
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity)).mpr
    change vecEuclideanNorm (X.velocity - Q.velocity) < 8 * s
    have hXPv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mp hX.2.2.1
    have heq : X.velocity - Q.velocity =
        (X.velocity - P.velocity) + (P.velocity - Q.velocity) := by abel
    rw [heq]
    have htri := vecEuclideanNorm_add_le
      (X.velocity - P.velocity) (P.velocity - Q.velocity)
    linarith
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (pow_pos (by positivity) 3)).mpr
    rw [sub_zero, relativePosition_inflationCenter]
    nlinarith

/-- A density-threshold cylinder family satisfies the homogeneous weak measure estimate. -/
theorem cylinder_family_weak_type {d : ℕ} {ι : Type*}
    (P : ι → KineticPoint d) (r : ι → ℝ) (t : Set ι) (R : ℝ)
    (hr : ∀ i ∈ t, 0 < r i) (hR : ∀ i ∈ t, r i ≤ R)
    (E : Set (KineticPoint d)) (tau : ENNReal)
    (hdensity : ∀ i ∈ t, tau * volume (backwardCylinder (P i) (r i)) ≤
      volume (E ∩ backwardCylinder (P i) (r i))) :
    tau * volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
      ENNReal.ofReal (8 ^ (4*d+2)) * volume E := by
  -- Disjoint selected cylinders charge their intersections to any set E, while their
  -- inflations cover the original family. No measurability of E is needed for this charging.
  obtain ⟨u, hut, _, _, hcover, hcharge⟩ : ∃ u ⊆ t, u.Countable ∧
          u.PairwiseDisjoint (fun i => backwardCylinder (P i) (r i)) ∧
          volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
            ∑' i : u, volume (inflatedCylinder (P i) (r i) 8) ∧
          (∑' i : u, volume (E ∩ backwardCylinder (P i) (r i))) ≤ volume E := by
      -- A bounded-radius family admits a countable disjoint selection covering its union
      -- by eightfold centered kinetic inflations.
      obtain ⟨u, hut, hcount, hdisj, hcover⟩ : ∃ u ⊆ t, u.Countable ∧
              u.PairwiseDisjoint (fun i => backwardCylinder (P i) (r i)) ∧
              (⋃ i ∈ t, backwardCylinder (P i) (r i)) ⊆
                ⋃ i ∈ u, inflatedCylinder (P i) (r i) 8 := by
          let : SecondCountableTopology (KineticPoint d) :=
            (KineticPoint.homeomorphProd d).secondCountableTopology
          obtain ⟨u, hut, hdisj, hcover⟩ :=
            Vitali.exists_disjoint_subfamily_covering_enlargement
              (fun i => backwardCylinder (P i) (r i)) t r 2 (by norm_num)
              (fun i hi => (hr i hi).le) R hR (fun i hi => cylinder_nonempty (P i) (hr i hi))
          have hcount : u.Countable := hdisj.countable_of_nonempty_interior fun i hi => by
            rw [(isOpen_cylinder (P i) (r i)).interior_eq]
            exact cylinder_nonempty (P i) (hr i (hut hi))
          refine ⟨u, hut, hcount, hdisj, ?_⟩
          intro X hX
          obtain ⟨i, hi, hXi⟩ := mem_iUnion₂.mp hX
          obtain ⟨j, hj, hij, hrj⟩ := hcover i hi
          exact mem_iUnion₂.mpr ⟨j, hj,
            cylinder_subset_inflation_of_inter (hr i hi) (hr j (hut hj)) hrj hij hXi⟩
      exact ⟨u, hut, hcount, hdisj, (measure_mono hcover).trans
          (measure_biUnion_le volume hcount (fun i => inflatedCylinder (P i) (r i) 8)), by calc
          (∑' i : u, volume (E ∩ backwardCylinder (P i) (r i))) =
              ∑' i : u, (volume.restrict E) (backwardCylinder (P i) (r i)) := by
            apply tsum_congr
            intro i
            rw [Measure.restrict_apply (isOpen_cylinder (P i) (r i)).measurableSet,
              inter_comm]
          _ = _ :=
            (measure_biUnion hcount hdisj
              (fun i _ => (isOpen_cylinder (P i) (r i)).measurableSet)).symm
          _ ≤ _ := measure_mono (subset_univ _)
          _ = _ := Measure.restrict_apply_univ E⟩
  let C := ENNReal.ofReal (8 ^ (4*d+2))
  calc
    tau * volume (⋃ i ∈ t, backwardCylinder (P i) (r i)) ≤
        tau * ∑' i : u, volume (inflatedCylinder (P i) (r i) 8) :=
      mul_le_mul_right hcover tau
    _ = C * ∑' i : u, tau * volume (backwardCylinder (P i) (r i)) := by
      simp_rw [volume_inflatedCylinder (P _) (hr _ (hut (Subtype.prop _)))]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      ring
    _ ≤ C * ∑' i : u, volume (E ∩ backwardCylinder (P i) (r i)) := by
      apply mul_le_mul_right
      exact ENNReal.tsum_le_tsum fun i => hdensity i (hut i.2)
    _ ≤ _ := mul_le_mul_right hcharge C

/-- The literal kinetic maximal set satisfies a weak (1,1) estimate for indicators. -/
theorem maximalCylinderUnion_weak_type {d : ℕ} (E : Set (KineticPoint d)) (tau : ENNReal) :
    tau * volume (maximalCylinderUnion E tau) ≤
      ENNReal.ofReal (8 ^ (4*d+2)) * volume E := cylinder_family_weak_type Prod.fst Prod.snd
    {z | 0 < z.2 ∧ z.2 ≤ 1 ∧
      tau * volume (backwardCylinder z.1 z.2) ≤ volume (E ∩ backwardCylinder z.1 z.2)}
    1 (fun _ hz => hz.1) (fun _ hz => hz.2.1) E tau (fun _ hz => hz.2.2)

/-- A finite-volume density deficit forces the corresponding complement measure. -/
theorem measure_density_defect {d : ℕ} {E C : Set (KineticPoint d)}
    (hE : NullMeasurableSet E volume) (hC : volume C ≠ ⊤)
    {eta : ℝ} (heta : 0 ≤ eta)
    (hdef : (volume (E ∩ C)).toReal ≤ (1-eta)*(volume C).toReal) :
    ENNReal.ofReal eta * volume C ≤ volume (C \ E) := by
  have hI : volume (C ∩ E) ≠ ⊤ := ne_top_of_le_ne_top hC (measure_mono inter_subset_left)
  have hD : volume (C \ E) ≠ ⊤ := ne_top_of_le_ne_top hC (measure_mono sdiff_subset)
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) C hE)
  rw [ENNReal.toReal_add hI hD, inter_comm] at hsum
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) hD).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal heta]
  linarith only [hdef, hsum]

theorem abs_apply_le_vecEuclideanNorm {d : ℕ}
    (x : Vec d) (i : Fin d) :
    |x i| ≤ vecEuclideanNorm x := Real.abs_le_sqrt (sq_apply_le_vecNormSq x i)

theorem norm_le_vecEuclideanNorm {d : ℕ} (x : Vec d) :
    ‖x‖ ≤ vecEuclideanNorm x := by
  rw [pi_norm_le_iff_of_nonneg (vecEuclideanNorm_nonneg x)]
  intro i
  simpa using
    abs_apply_le_vecEuclideanNorm x i

/-- Relative position plus transport displacement is the physical position difference. -/
theorem position_sub_eq_relative {d : ℕ} (P X : KineticPoint d) :
    X.position-P.position = relativePosition P X + (X.time-P.time) • P.velocity := by
  simp [relativePosition]

/-- Small centered cylinders have uniformly small Euclidean coordinate displacements. -/
theorem centeredCylinder_coordinate_bounds {d : ℕ} (P : KineticPoint d) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) {X : KineticPoint d}
    (hX : X ∈ centeredCylinder P r) :
    |X.time-P.time| < r ∧
      vecEuclideanNorm (X.velocity-P.velocity) < r ∧
      vecEuclideanNorm (X.position-P.position) <
        r*(1+vecEuclideanNorm P.velocity) := by
  obtain ⟨ht, hv, hx⟩ := (mem_centeredCylinder_iff P X hr).mp hX
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r := by
    nlinarith
  have ht' : |X.time-P.time| < r := by linarith
  refine ⟨ht', hv, ?_⟩
  rw [position_sub_eq_relative]
  calc
    _ ≤ vecEuclideanNorm (relativePosition P X) +
        vecEuclideanNorm ((X.time-P.time) • P.velocity) :=
      vecEuclideanNorm_add_le _ _
    _ = vecEuclideanNorm (relativePosition P X) +
        |X.time-P.time| *vecEuclideanNorm P.velocity := by
      rw [vecEuclideanNorm_smul]
    _ < _ :=
      add_lt_add_of_lt_of_le (hx.trans_le hr3)
        (mul_le_mul_of_nonneg_right ht'.le (vecEuclideanNorm_nonneg _))
    _ = r*(1+vecEuclideanNorm P.velocity) := by ring

/-- Every sufficiently small centered cylinder stays in a prescribed open neighborhood. -/
theorem centeredCylinder_eventually_subset_open {d : ℕ} {U : Set (KineticPoint d)}
    (hU : IsOpen U) {P : KineticPoint d} (hP : P ∈ U) :
    ∃ r0 , 0 < r0 ∧ ∀ r , 0 < r → r < r0 → centeredCylinder P r ⊆ U := by
  obtain ⟨eps, heps, hball⟩ := Metric.isOpen_iff.mp hU P hP
  -- The centered kinetic basis eventually fits in every ordinary metric neighborhood.
  obtain ⟨r0, hr0, hsmall⟩ : ∃ r0 , 0 < r0 ∧ ∀ r , 0 < r → r < r0 →
        centeredCylinder P r ⊆ Metric.ball P eps := by
    let L := 1 + vecEuclideanNorm P.velocity
    have hL : 0 < L := by linarith [vecEuclideanNorm_nonneg P.velocity]
    have hL1 : 1 ≤ L := by linarith [vecEuclideanNorm_nonneg P.velocity]
    refine ⟨min 1 (eps/L), lt_min zero_lt_one (div_pos heps hL), ?_⟩
    intro r hr hrr X hX
    have hrL := (lt_div_iff₀ hL).mp (hrr.trans_le (min_le_right _ _))
    obtain ⟨ht, hv, hx⟩ := centeredCylinder_coordinate_bounds P hr (hrr.trans_le (min_le_left _ _)).le hX
    have hrle : r ≤ r*L := by nlinarith
    have hpos : dist X.position P.position < eps := by
      rw [dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans_lt (hx.trans hrL)
    have hvel : dist X.velocity P.velocity < eps := by
      rw [dist_eq_norm]
      exact (norm_le_vecEuclideanNorm _).trans_lt (hv.trans_le hrle |>.trans hrL)
    rw [Metric.mem_ball]
    change max (dist X.time P.time)
      (max (dist X.position P.position) (dist X.velocity P.velocity)) < eps
    rw [max_lt_iff, max_lt_iff]
    exact ⟨ht.trans_le hrle |>.trans hrL, hpos, hvel⟩
  grind

end KineticAleksandrovChallenge
