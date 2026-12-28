module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Holder.IntervalDelayOfBoundedUnion
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.T5
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Basic
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.CenteredCylinderEventuallySubsetOpen
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.MeasureTheory.Measure.Restrict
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
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz
public import HypoellipticAleksandrov.Holder.StackRelativePath
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.GroupWithZero.OrderIso
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.UniformSpace.HeineCantor
public import HypoellipticAleksandrov.Evolution.GaussianProfilePositionDeriv
public import HypoellipticAleksandrov.Evolution.GaussianBarrierOverlapCompare

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology Convolution BigOperators MatrixOrder

namespace KineticAleksandrovChallenge

/-- Countable delayed interval families satisfy the same sharp factor. -/
theorem interval_delay_countable {ι : Type*} [Countable ι] (a h : ι → ℝ)
    {m : ℝ} (hm : 0 < m) (hh : ∀ i, 0 < h i) :
    volume (⋃ i, Ioo (a i-h i) (a i)) ≤
      ENNReal.ofReal ((m+1)/m) * volume (⋃ i, Ioo (a i) (a i+m*h i)) := by
  classical
  let B : Finset ι → Set ℝ := fun s => ⋃ i ∈ s, Ioo (a i-h i) (a i)
  have hB : Monotone B := by
    intro s t hst x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hst hi, hxi⟩
  have heq : (⋃ s, B s) = ⋃ i, Ioo (a i-h i) (a i) := by
    ext x
    simp only [B, mem_iUnion, exists_prop]
    constructor
    · grind
    · rintro ⟨i, hx⟩
      exact ⟨{i}, i, Finset.mem_singleton_self i, hx⟩
  rw [← heq, hB.measure_iUnion]
  apply iSup_le
  intro s
  -- The sharp delayed-union inequality for a finite interval family.
  calc
    volume (B s) ≤ ENNReal.ofReal ((m+1)/m) *
        volume (⋃ i ∈ s, Ioo (a i) (a i+m*h i)) :=
      (by
          apply interval_delay_of_bounded_union a h s hm (fun i x => hh i)
          · obtain ⟨l, hl⟩ := (s.finite_toSet.image a).bddBelow
            refine ⟨l, ?_⟩
            intro x hx
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
            exact (hl (mem_image_of_mem a hi)).trans hxi.1.le
          · obtain ⟨b, hb⟩ := (s.finite_toSet.image (fun i => a i+m*h i)).bddAbove
            refine ⟨b, ?_⟩
            intro x hx
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
            exact hxi.2.le.trans (hb (mem_image_of_mem (fun i => a i+m*h i) hi)))
    _ ≤ ENNReal.ofReal ((m+1)/m) * volume (⋃ i, Ioo (a i) (a i+m*h i)) := by
      apply mul_le_mul_right
      apply measure_mono
      intro x hx
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩

/-- Each transport slice satisfies the sharp one-dimensional delayed-union inequality. -/
theorem delayed_union_slice {d : ℕ} {ι : Type*} [Countable ι]
    (P : ι → KineticPoint d) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (m : ℕ) (hm : 0 < m) (v y : Vec d) :
    volume {t | transportChart (v,y,t) ∈ ⋃ i, backwardCylinder (P i) (r i)} ≤
      ENNReal.ofReal ((m+1)/m) *
        volume {t | transportChart (v,y,t) ∈ ⋃ i, openForwardStack (P i) (r i) m} := by
  let A := {i | v ∈ euclideanBall (P i).velocity (r i) ∧
    y ∈ euclideanBall ((P i).position-(P i).time • v) (2*(r i)^3)}
  have hback : {t | transportChart (v,y,t) ∈ ⋃ i, backwardCylinder (P i) (r i)} ⊆
      ⋃ i : A, Ioo ((P i).time-(r i)^2) (P i).time := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    obtain ⟨htime, hv, hy⟩ := cylinder_transport_slice (P i) (hr i) v y t hi
    exact mem_iUnion.mpr ⟨⟨i, hv, hy⟩, htime⟩
  have hforward : (⋃ i : A, Ioo (P i).time ((P i).time+m*(r i)^2)) ⊆
      {t | transportChart (v,y,t) ∈ ⋃ i, openForwardStack (P i) (r i) m} := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    exact mem_iUnion.mpr ⟨i, delayed_transport_slice (P i) (hr i) m v y t hi i.2.1 i.2.2, hi.2⟩
  calc
    _ ≤ volume (⋃ i : A, Ioo ((P i).time-(r i)^2) (P i).time) := measure_mono hback
    _ ≤ _ :=
      interval_delay_countable (fun i : A => (P i).time) (fun i => (r i)^2)
        (by positivity) (fun i => sq_pos_of_pos (hr i))
    _ ≤ _ := mul_le_mul_right (measure_mono hforward) _

/-- A delayed stack lies in the time-spatial leakage envelope. -/
theorem forwardStack_subset_roundBox {d : ℕ} {P : KineticPoint d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hsub : backwardCylinder P r ⊆ unitCylinder d) (m : ℕ) (hm : 0 < m) :
    forwardStack P r m ⊆ roundBox d (-1) (m*R^2) (1+4*m*R^2) := by
  -- A cylinder inside Q has bounded top time, position center, and velocity center.
  obtain ⟨htlo, hthi, hx, hv⟩ : -1 ≤ P.time ∧ P.time ≤ 0 ∧ vecEuclideanNorm P.position ≤ 1 ∧
        vecEuclideanNorm P.velocity < 1 := by
    have hb := closure_cylinder_bounds ⟨0,0,0⟩ 1 (closure_mono hsub
      (top_mem_closure_cylinder P hr (center_mem_euclideanBall _ hr)))
    have hp : vecNormSq P.position ≤ 1 := by
      simpa [relativePosition, smul_zero] using hb.2.2.2
    have hs := vecEuclideanNorm_sq P.position
    obtain ⟨Y, hY⟩ := cylinder_nonempty P hr
    let Z : KineticPoint d := ⟨Y.time, Y.position, P.velocity⟩
    exact ⟨by simpa using hb.1, hb.2.1, by nlinarith, ((mem_unitCylinder_iff Z).mp (hsub ⟨hY.1, hY.2.1, center_mem_euclideanBall _ hr, hY.2.2.2⟩)).2.2.1⟩
  have hmR : 0 < (m : ℝ) := by positivity
  have hr1 := hrR.le.trans hR
  intro Z hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz := hZ.1
    linarith
  · have hz := hZ.2.1
    have hs : r^2 < R^2 := by nlinarith
    nlinarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
    have hy := (mem_euclideanBall_iff_vecEuclideanNorm_lt
      (by positivity)).mp hZ.2.2.2
    rw [sub_zero] at hy
    have heq : Z.position = P.position+relativePosition P Z+(Z.time-P.time) • P.velocity := by
      ext i
      simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
      ring
    have hn₁ := vecEuclideanNorm_add_le P.position (relativePosition P Z)
    have hn₂ := vecEuclideanNorm_add_le (P.position+relativePosition P Z)
      ((Z.time-P.time) • P.velocity)
    rw [vecEuclideanNorm_smul, abs_of_pos hZ.1] at hn₂
    have hprod : (Z.time-P.time)*vecEuclideanNorm P.velocity ≤ m*r^2 := by
      nlinarith only [hZ.2.1, hv, hZ.1]
    have hc : r^3 ≤ r^2 := by nlinarith
    have hs : r^2 ≤ R^2 := by nlinarith
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hy
    rw [heq]
    nlinarith
  · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
    -- Every velocity in the source velocity ball of a subcylinder lies in the unit ball.
    obtain ⟨Y, hY⟩ := cylinder_nonempty P hr
    let Z : KineticPoint d := ⟨Y.time, Y.position, (Z.velocity)⟩
    exact ((mem_unitCylinder_iff Z).mp (hsub ⟨hY.1, hY.2.1, hZ.2.2.1, hY.2.2.2⟩)).2.2.1

/-- Linear excess volume of the stack envelope for h between zero and one. -/
theorem leakage_envelope_volume {d : ℕ} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    (volume (roundBox d (-1) h (1+4*h))).toReal ≤
      (volume (unitCylinder d)).toReal+
        (2*5^d)*(volume (unitCylinder d)).toReal*h := by
  rw [volume_roundBox_toReal d (by linarith) (by positivity)]
  -- Convex chord bound for the particular polynomial controlling spatial leakage.
  have one_add_four_mul_pow_le : (1+4*h)^d ≤ 1+(5^d-1)*h := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, pow_succ]
      have hpow : 1 ≤ (5 : ℝ)^d := one_le_pow₀ (by norm_num)
      have hs : h^2 ≤ h := by nlinarith
      nlinarith
  have hp := one_add_four_mul_pow_le
  have hv := ENNReal.toReal_nonneg (a := volume (unitCylinder d))
  have hpow : 1 ≤ (5 : ℝ)^d := one_le_pow₀ (by norm_num)
  have hs : h^2 ≤ h := by nlinarith
  have hpoly : (h-(-1))*(1+4*h)^d ≤ 1+2*5^d*h := by nlinarith
  nlinarith

/-- Linear volume bound for the portion of the leakage envelope outside Q. -/
theorem leakage_shell_volume (d : ℕ) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    (volume (roundBox d (-1) h (1+4*h) \ unitCylinder d)).toReal ≤
      2*5^d*(volume (unitCylinder d)).toReal*h := by
  have hQ : NullMeasurableSet (unitCylinder d) volume :=
    (isOpen_cylinder _ _).measurableSet.nullMeasurableSet
  -- Q is contained in the positive-height leakage envelope.
  rw [volume_sdiff_toReal_of_subset hQ
    (by
        intro X hX
        obtain ⟨htlo, hthi, hv, hx⟩ := (mem_unitCylinder_iff X).mp hX
        refine ⟨htlo, hthi.trans h0, ?_, ?_⟩
        · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity), sub_zero]
          linarith
        · rw [mem_euclideanBall_iff_vecEuclideanNorm_lt zero_lt_one, sub_zero]
          exact hv)
    (volume_roundBox_ne_top d (-1) h (by positivity))]
  have hb := leakage_envelope_volume (d := d) h0 h1
  linarith

/-- The two small-height errors fit inside the chosen final leakage constant. -/
theorem absorb_covering_errors {e f V k n a q h s : ℝ}
    (hV : 0 ≤ V) (hk : 0 ≤ k) (hn : 0 ≤ n) (ha : 1/2 ≤ a) (hq : 1 ≤ q)
    (hh : 0 ≤ h) (hs : s ≤ h)
    (he : e ≤ a*q*(f+2*k*V*h)+2*n*V*s) :
    e ≤ q*a*(f+(32+4*k+4*n)*V*h) := by
  have hcoeff : 2*n*V ≤ (1/2)*((32+4*k+4*n)*V-2*k*V) := by nlinarith
  have herr : 2*n*V*s ≤ q*a*(((32+4*k+4*n)*V-2*k*V)*h) := by
    calc
      _ ≤ 2*n*V*h := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (1/2)*(((32+4*k+4*n)*V-2*k*V)*h) := by
        nlinarith only [mul_le_mul_of_nonneg_right hcoeff hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg (by nlinarith) hh)
  linarith

/-- A nonzero affine preimage of a bounded kinetic set remains bounded. -/
theorem isBounded_kineticAffine_preimage {d : ℕ} (P0 : KineticPoint d) {R : ℝ}
    (hR : R ≠ 0) {E : Set (KineticPoint d)} (hE : Bornology.IsBounded E) :
    Bornology.IsBounded (kineticAffine P0 R ⁻¹' E) := by
  obtain ⟨K, hK, hEK⟩ := bounded_kinetic_compact_envelope hE
  exact ((kineticAffineHomeomorph P0 R hR).isCompact_preimage.mpr hK).isBounded.subset
    (preimage_mono hEK)

/-- Affine pullbacks of measurable levels are measurable in the same Lebesgue space. -/
theorem measurableSet_kineticAffine_preimage {d : ℕ} (P0 : KineticPoint d) (R : ℝ)
    {E : Set (KineticPoint d)} (hE : MeasurableSet E) :
    MeasurableSet (kineticAffine P0 R ⁻¹' E) :=
  hE.preimage (continuous_kineticAffine P0 R).measurable

/-- The proved ink-spots constants work uniformly after any kinetic affine change of scale. -/
theorem exists_affine_ink_spots_constants (d : ℕ) (hd : 1 ≤ d) :
    ∃ c C , 0 < c ∧ c < 1 ∧ 0 < C ∧
      ∀ m , 0 < m →
      ∀ eta r0 , 0 < eta → eta < 1 → 0 < r0 → r0 < 1 →
      ∀ P0 R, 0 < R →
      ∀ E F ,
        Bornology.IsBounded E → Bornology.IsBounded F →
        MeasurableSet E → MeasurableSet F → E ⊆ F ∩ backwardCylinder P0 R →
        (∀ (P : KineticPoint d) r, 0 < r →
          backwardCylinder P r ⊆ backwardCylinder P0 R →
          (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
            (volume (E ∩ backwardCylinder P r)).toReal →
          r < r0 * R ∧ forwardStack P r m ⊆ F) →
        (volume E).toReal ≤ ((m + 1) / m) * (1 - c * eta) *
          ((volume (F ∩ backwardCylinder P0 R)).toReal +
            R ^ (4 * d + 2) * C * m * r0 ^ 2) := by
  -- Kinetic crawling ink spots with dimension-only constants and the leakage error.
  obtain ⟨c, C, hc, hc1, hC, hink⟩ : ∃ c_d C_d , 0 < c_d ∧ c_d < 1 ∧ 0 < C_d ∧
        ∀ m, 0 < m →
        ∀ eta r₀, 0 < eta → eta < 1 → 0 < r₀ → r₀ < 1 →
        ∀ E F,
          Bornology.IsBounded E → Bornology.IsBounded F →
          NullMeasurableSet E volume → NullMeasurableSet F volume →
          E ⊆ F ∩ backwardCylinder ⟨0, 0, 0⟩ 1 →
          (∀ P r, 0 < r →
            backwardCylinder P r ⊆ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 →
            (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
              (volume (E ∩ backwardCylinder P r)).toReal →
            r < r₀ ∧ forwardStack P r m ⊆ F) →
          (volume E).toReal ≤
            ((m + 1) / m) * (1 - c_d * eta) *
              ((volume (F ∩ backwardCylinder ⟨0, 0, 0⟩ 1)).toReal +
                C_d * m * r₀ ^ 2) := by
    obtain ⟨hc, hc1⟩ := coveringGain_bounds d
    obtain ⟨hC, hCV⟩ := coveringLeakage_bounds d
    refine ⟨coveringGain d, coveringLeakage d, hc, by linarith, hC, ?_⟩
    intro m hm eta R heta heta1 hR hR1 E F hEb _hFb hE _hF hEF hstack
    have hEQ : E ⊆ unitCylinder d := fun X hX => (hEF hX).2
    by_cases hsmall : R ≤ 1/4
    · by_cases hheight : m*R^2 ≤ 1
      · -- Small-cutoff ink spots follow from critical density, delayed unions and the two shells.
        show (volume E).toReal ≤ ((m+1)/m)*(1-coveringGain d*eta)*
            ((volume (F ∩ unitCylinder d)).toReal+coveringLeakage d*m*R^2)
        have hcutoff :=
          fun P r hr hsub hd => (hstack P r hr hsub hd).1
        have hout := volume_outside_criticalUnion_le hE hEb hEQ heta hR hsmall hcutoff
        have hred := criticalUnion_density_reduction hE heta.le hcutoff
        have hEfinite := volume_bounded_ne_top hEb
        have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) E
          (isOpen_criticalUnion E eta).measurableSet.nullMeasurableSet)
        rw [ENNReal.toReal_add (ne_top_of_le_ne_top hEfinite (measure_mono inter_subset_left)) (ne_top_of_le_ne_top hEfinite (measure_mono sdiff_subset))] at hsum
        have he : (volume E).toReal ≤ (1-coveringGain d*eta)*(volume (criticalUnion E eta)).toReal+
            2*d*(volume (unitCylinder d)).toReal*R^2 := by
          have heq : eta/8^(4*d+2) = coveringGain d*eta := by
            rw [coveringGain, div_eq_mul_inv, mul_comm]
          rw [heq] at hred
          linarith
        have ha := density_factor_bounds d heta heta1
        have hq := delay_multiplier_ge_one hm
        -- The critical union is controlled by F inside Q and a linear small-height leakage error.
        have criticalUnion_delay_bound : (volume (criticalUnion E eta)).toReal ≤
              ((m+1)/m)*((volume (F ∩ unitCylinder d)).toReal+
                2*5^d*(volume (unitCylinder d)).toReal*(m*R^2)) := by
          -- A countable family of critical cylinders has exactly the same union.
          obtain ⟨T, hT, hTc, hcover⟩ : ∃ T ⊆ criticalParameters E eta, T.Countable ∧
                (⋃ z ∈ T, backwardCylinder z.1 z.2) = criticalUnion E eta := by
            let :=
              (KineticPoint.homeomorphProd d).secondCountableTopology
            exact TopologicalSpace.isOpen_biUnion_countable (criticalParameters E eta)
              (fun z => backwardCylinder z.1 z.2) (fun z _ => isOpen_cylinder z.1 z.2)
          let := hTc.to_subtype
          let P : T → KineticPoint d := fun z => z.1.1
          let r : T → ℝ := fun z => z.1.2
          have hz (z : T) := hT z.2
          have hs (z : T) :=
            hstack (P z) (r z) (hz z).1 (hz z).2.1 (hz z).2.2.symm.le
          let J := ⋃ z , openForwardStack (P z) (r z) m
          have hJF : J ⊆ F := by
            intro X hX
            obtain ⟨z, hz⟩ := mem_iUnion.mp hX
            exact (hs z).2 hz.1
          have hJbox : J ⊆ roundBox d (-1) (m*R^2) (1+4*m*R^2) := by
            intro X hX
            obtain ⟨z, hmem⟩ := mem_iUnion.mp hX
            exact forwardStack_subset_roundBox (hz z).1 (hs z).1 (hsmall.trans (by norm_num)) (hz z).2.1 m hm hmem.1
          have hboxfinite := volume_roundBox_ne_top d (-1) (m*R^2)
            (by positivity : 0 < 1+4*(m : ℝ)*R^2)
          have hFQfinite : volume (F ∩ unitCylinder d) ≠ ⊤ :=
            ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
              (measure_mono inter_subset_right)
          have hDfinite : volume (roundBox d (-1) ((m : ℝ)*R^2)
              (1+4*(m : ℝ)*R^2) \ unitCylinder d) ≠ ⊤ :=
            ne_top_of_le_ne_top hboxfinite (measure_mono sdiff_subset)
          have hJbound : (volume J).toReal ≤ (volume (F ∩ unitCylinder d)).toReal+
              2*5^d*(volume (unitCylinder d)).toReal*(m*R^2) := by
            have hsub : J ⊆ (F ∩ unitCylinder d) ∪
                (roundBox d (-1) (m*R^2) (1+4*m*R^2) \ unitCylinder d) := by
              grind
            have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFQfinite, hDfinite⟩) ((measure_mono hsub).trans (measure_union_le _ _))
            rw [ENNReal.toReal_add hFQfinite hDfinite] at hreal
            have hshell : (volume (roundBox d (-1) (m*R^2)
                (1+4*m*R^2) \ unitCylinder d)).toReal ≤
                2*5^d*(volume (unitCylinder d)).toReal*(m*R^2) := by
              simpa [mul_assoc] using leakage_shell_volume d (mul_pos (by positivity) (sq_pos_of_pos hR)) hheight
            linarith
          have hH : (⋃ z , backwardCylinder (P z) (r z)) = criticalUnion E eta := by
            rw [iUnion_subtype]
            exact hcover
          -- Countable kinetic cylinder families satisfy the sharp delayed-union estimate.
          have delayed_union_countable : volume (⋃ i, backwardCylinder (P i) (r i)) ≤
                ENNReal.ofReal ((m+1)/m) *
                  volume (⋃ i, openForwardStack (P i) (r i) m) := by
            rw [volume_transport_slices (isOpen_iUnion (fun i => isOpen_cylinder (P i) (r i))).measurableSet,
              volume_transport_slices
                (isOpen_iUnion (fun i => isOpen_openForwardStack (P i) (r i) m)).measurableSet,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            apply lintegral_mono
            intro v
            dsimp only
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono (delayed_union_slice P r (fun z => (hz z).1) m hm v)
          have hdelay := delayed_union_countable
          rw [hH] at hdelay
          have hreal := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hboxfinite (measure_mono hJbox))) hdelay
          have hq : 0 ≤ ((m : ℝ)+1)/m := by positivity
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq] at hreal
          exact hreal.trans (mul_le_mul_of_nonneg_left hJbound hq)
        have hdelay' := mul_le_mul_of_nonneg_left (criticalUnion_delay_bound)
          (by linarith : 0 ≤ 1-coveringGain d*eta)
        have he' : (volume E).toReal ≤
            (1-coveringGain d*eta)*((m+1)/m)*
              ((volume (F ∩ unitCylinder d)).toReal+
                2*5^d*(volume (unitCylinder d)).toReal*(m*R^2))+
            2*d*(volume (unitCylinder d)).toReal*R^2 := by
          linarith
        have hs : R^2 ≤ m*R^2 := by
          have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [sq_nonneg R]
        simpa only [coveringLeakage, mul_assoc] using absorb_covering_errors
          (ENNReal.toReal_nonneg )
          (by positivity) (Nat.cast_nonneg d) ha.1 hq
          (by positivity) hs he'
      · have hlarge : 1/16 ≤ m*R^2 := by linarith
        have hbound := trivial_large_height
          (ENNReal.toReal_nonneg )
          (ENNReal.toReal_nonneg (a := volume (F ∩ unitCylinder d))) hCV
          (delay_multiplier_ge_one hm) (density_factor_bounds d heta heta1).1 hlarge
        exact (ENNReal.toReal_mono (volume_cylinder_pos_ne_top _ zero_lt_one).2
          (measure_mono hEQ)).trans (by simpa [mul_assoc, unitCylinder] using hbound)
    · have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have hlarge : 1/16 ≤ m*R^2 := by nlinarith
      have hbound := trivial_large_height
        (ENNReal.toReal_nonneg )
        (ENNReal.toReal_nonneg (a := volume (F ∩ unitCylinder d))) hCV
        (delay_multiplier_ge_one hm) (density_factor_bounds d heta heta1).1 hlarge
      exact (ENNReal.toReal_mono (volume_cylinder_pos_ne_top _ zero_lt_one).2
        (measure_mono hEQ)).trans (by simpa [mul_assoc, unitCylinder] using hbound)
  refine ⟨c, C, hc, hc1, hC, ?_⟩
  intro m hm eta r0 heta heta1 hr0 hr01 P0 R hR E F hEb hFb hE hF hEF hstack
  let phi := kineticAffine P0 R
  let Ep := phi ⁻¹' E
  let Fp := phi ⁻¹' F
  let Q := backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1
  have hEp := measurableSet_kineticAffine_preimage P0 R hE
  have hFp := measurableSet_kineticAffine_preimage P0 R hF
  have hEpF : Ep ⊆ Fp ∩ Q := by
    intro P hP
    have hh := hEF hP
    exact ⟨hh.1, (kineticAffine_mem_cylinder P0 P hR).mp hh.2⟩
  have hfactor : 0 < R ^ (4 * d + 2) := pow_pos hR _
  have hphiInj : Function.Injective phi :=
    (kineticAffineHomeomorph P0 R hR.ne').injective
  have hphiF : phi '' Fp = F :=
    (kineticAffineHomeomorph P0 R hR.ne').toEquiv.image_preimage F
  have hphiQ :=
    kineticAffine_image_unitCylinder P0 hR
  have hphiE : phi '' Ep = E := (kineticAffineHomeomorph P0 R hR.ne').toEquiv.image_preimage E
  have hphiFQ : phi '' (Fp ∩ Q) = F ∩ backwardCylinder P0 R := by
    rw [image_inter hphiInj, hphiF, hphiQ]
  have hlocal (P : KineticPoint d) (r : ℝ) (hr : 0 < r)
      (hsub : backwardCylinder P r ⊆ Q)
      (hdense : (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
        (volume (Ep ∩ backwardCylinder P r)).toReal) :
      r < r0 ∧ forwardStack P r m ⊆ Fp := by
    have himage := kineticAffine_image_cylinder P0 P R r hR hr
    have hsubp : backwardCylinder (phi P) (R * r) ⊆ backwardCylinder P0 R := by
      rw [← himage, ← kineticAffine_image_unitCylinder P0 hR]
      exact image_mono hsub
    have hinter : phi '' (Ep ∩ backwardCylinder P r) =
        E ∩ backwardCylinder (phi P) (R * r) := by
      rw [image_inter hphiInj, hphiE, himage]
    have hdensep : (1 - eta) *
        (volume (backwardCylinder (phi P) (R * r))).toReal ≤
          (volume (E ∩ backwardCylinder (phi P) (R * r))).toReal := by
      rw [← hinter, ← himage, volume_affine_image_toReal P0 hR,
        volume_affine_image_toReal P0 hR]
      nlinarith only [mul_le_mul_of_nonneg_left hdense hfactor.le]
    obtain ⟨hsmall, hforward⟩ := hstack (phi P) (R * r) (mul_pos hR hr) hsubp hdensep
    refine ⟨?_, ?_⟩
    · nlinarith only [hsmall, hR]
    · intro Z hZ
      apply hforward
      rw [← kineticAffine_image_stack P0 P R r hR hr m]
      exact ⟨Z, hZ, rfl⟩
  have hbound := hink m hm eta r0 heta heta1 hr0 hr01 Ep Fp
    (isBounded_kineticAffine_preimage P0 hR.ne' hEb)
    (isBounded_kineticAffine_preimage P0 hR.ne' hFb)
    hEp.nullMeasurableSet hFp.nullMeasurableSet hEpF hlocal
  have hvolE := volume_affine_image_toReal P0 hR Ep
  have hvolF := volume_affine_image_toReal P0 hR (Fp ∩ Q)
  rw [hphiE] at hvolE
  rw [hphiFQ] at hvolF
  rw [hvolE, hvolF]
  nlinarith only [mul_le_mul_of_nonneg_left hbound hfactor.le]

/-- The kinetic growth lemma, with every intermediate estimate proved internally. -/
theorem kinetic_growth_lemma_aux
    (d : ℕ) (hd : 1 ≤ d) (lam Lam eta : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (heta : 0 < eta) (heta1 : eta < 1) :
    ∃ theta : ℝ, 0 < theta ∧ theta < 1 ∧
      ∃ (P_Sigma : KineticPoint d) (r_Sigma : ℝ), 0 < r_Sigma ∧
        closure (backwardCylinder P_Sigma r_Sigma) ⊆
          backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1 ∧
        ∀ beta : ℝ, 0 < beta → beta ≤ 1 →
          ∃ kappa_beta : ℝ, 0 < kappa_beta ∧
            ∀ A : FullKineticCoefficient d,
              Measurable (fullKineticCoefficientAt A) →
              (∀ P : KineticPoint d, (fullKineticCoefficientAt A P).IsSymm) →
              (∀ᵐ P ∂(volume : Measure (KineticPoint d)),
                lam • (1 : Mat d) ≤ fullKineticCoefficientAt A P) →
              (∀ᵐ P ∂(volume : Measure (KineticPoint d)),
                fullKineticCoefficientAt A P ≤ Lam • (1 : Mat d)) →
              ∀ (P₀ : KineticPoint d) (R : ℝ), 0 < R →
              ∀ O : Set (KineticPoint d), IsOpen O →
                closure (backwardCylinder P₀ R) ⊆ O →
              ∀ u : KineticPoint d → ℝ,
                (∀ P ∈ O, 0 ≤ u P) → IsGrowing A O eta u →
                beta * (volume (kineticAffine P₀ R ''
                  backwardCylinder P_Sigma r_Sigma)).toReal ≤
                    (volume ({P | 1 ≤ u P} ∩ (kineticAffine P₀ R ''
                      backwardCylinder P_Sigma r_Sigma))).toReal →
                ∀ P ∈ backwardCylinder P₀ (theta * R), kappa_beta ≤ u P := by
  -- All-density growth with coefficient conditions grouped only by their literal abbreviation.
  obtain ⟨theta, ht, ht1, S, r, hr, hS, hbeta⟩ : ∃ theta , 0 < theta ∧ theta < 1 ∧
          ∃ (Psigma : KineticPoint d) (rsigma : ℝ), 0 < rsigma ∧
            closure (backwardCylinder Psigma rsigma) ⊆
              backwardCylinder ⟨0, 0, 0⟩ 1 ∧
            ∀ beta , 0 < beta → beta ≤ 1 → ∃ kappa , 0 < kappa ∧
              ∀ A , FullElliptic lam Lam A →
              ∀ P0 R, 0 < R →
              ∀ O , IsOpen O → closure (backwardCylinder P0 R) ⊆ O →
              ∀ u , (∀ P ∈ O, 0 ≤ u P) →
                IsGrowing A O eta u →
                beta * (volume (kineticAffine P0 R '' backwardCylinder Psigma rsigma)).toReal ≤
                  (volume ({P | 1 ≤ u P} ∩
                    kineticAffine P0 R '' backwardCylinder Psigma rsigma)).toReal →
                ∀ P ∈ backwardCylinder P0 (theta * R), kappa ≤ u P := by
      obtain ⟨c, C, hc, hc1, hC, hink⟩ := exists_affine_ink_spots_constants d hd
      obtain ⟨m, delta, eps, hm, ha, ha1, hdelt, hdelt1,
        heps, heps1, hscaled, hsigma, hstack⟩ :=
        exists_joint_growth_parameters d hd lam Lam eta hlam hLam heta heta1 c hc hc1
      let a := ((m + 1) / m) * (1 - c * eta)
      let V := (volume (backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal
      have hV : 0 < V := ENNReal.toReal_pos
        (volume_cylinder_pos_ne_top _ zero_lt_one).1.ne'
        (volume_cylinder_pos_ne_top _ zero_lt_one).2
      refine ⟨eps, heps, heps1,
        kineticAffine ⟨0, 0, 0⟩ eps (samplingCenter d m),
        eps, heps, ?_, ?_⟩
      · rw [← physical_sampling_image _ heps m]
        exact hsigma
      intro beta hbeta _hbeta1
      obtain ⟨N, hN, _, r0, hr0, hr01, herror⟩ :=
        exists_density_leakage_choice ha ha1 heta1 hbeta hC hV m hm
      obtain ⟨cmac, hcmac, _, hmacro⟩ :=
        exists_physical_macroscopic_cap_constant d hd lam Lam hlam hLam m r0 hr0 hr01
      let kappa := (3 / 4) * cmac * delta ^ N
      refine ⟨kappa, by positivity, ?_⟩
      intro A hA P0 R hR O hO hdomain u hnonneg hu hdensity
      let scale := R * eps
      have hscale : 0 < scale := mul_pos hR heps
      let G := kineticAffine P0 scale '' referenceRegion d m (referenceBound m)
      let S := kineticAffine P0 scale (samplingCenter d m)
      let Sigma := backwardCylinder S scale
      have hGO :=
        buffered_reference_preserves_domain P0 hR m hscaled O hdomain
      have hSigmaO :=
        (physical_sampling_closure_subset P0 hscale m).trans hGO
      have hSigmaG : Sigma ⊆ G := by
        dsimp only [Sigma, S]
        rw [← physical_sampling_image P0 hscale m]
        exact image_mono (subset_closure.trans
          (sampling_closure_subset_reference d m (referenceBound_large m)))
      have hGb := isBounded_kineticAffine_image P0 scale
        (isBounded_referenceRegion d m (by linarith only [referenceBound_large m]))
      have hGopen := (kineticAffineHomeomorph P0 scale hscale.ne').isOpenMap _
        (isOpen_referenceRegion d m (referenceBound m))
      have hSigmab :=
        (isCompact_closure_backwardCylinder S scale hscale).isBounded.subset subset_closure
      have hSigmaMeas := (isOpen_cylinder S scale).measurableSet
      let E := fun j => {P | delta ^ j ≤ u P} ∩ Sigma
      let F := fun j => {P | delta ^ (j + 1) ≤ u P} ∩ G
      have hEMeas (j : ℕ) : MeasurableSet (E j) := measurableSet_superlevel_inter hO
        hSigmaMeas (subset_closure.trans hSigmaO) hu.1.1 _
      have hFMeas (j : ℕ) : MeasurableSet (F j) := measurableSet_superlevel_inter hO
        hGopen.measurableSet (subset_closure.trans hGO) hu.1.1 _
      have hEb (j : ℕ) : Bornology.IsBounded (E j) :=
        superlevel_inter_isBounded hSigmab u _
      have hFb (j : ℕ) : Bornology.IsBounded (F j) :=
        superlevel_inter_isBounded hGb u _
      have hdown (j : ℕ) : delta ^ (j + 1) ≤ delta ^ j := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hdelt.le j) hdelt1.le
      have hEF (j : ℕ) : E j ⊆ F j ∩ Sigma := by
        intro P hP
        exact ⟨⟨(hdown j).trans hP.1, hSigmaG hP.2⟩, hP.2⟩
      have hFQ (j : ℕ) : F j ∩ Sigma = E (j + 1) := by
        ext P
        constructor
        · intro hP; exact ⟨hP.1.1, hP.2⟩
        · intro hP; exact ⟨⟨hP.1, hSigmaG hP.2⟩, hP.2⟩
      have hlocalLevel (j : ℕ) (Q : KineticPoint d) (r : ℝ)
          (hsub : backwardCylinder Q r ⊆ Sigma) :
          E j ∩ backwardCylinder Q r = {Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r := by
        ext Z
        constructor
        · intro hZ; exact ⟨hZ.1.1, hZ.2⟩
        · intro hZ; exact ⟨⟨hZ.1, hsub hZ.2⟩, hZ.2⟩
      have hmacDensity (j : ℕ) (Q : KineticPoint d) (r : ℝ) (hr : 0 < r)
          (hsub : backwardCylinder Q r ⊆ Sigma) (hbig : r0 * scale ≤ r)
          (hden : (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
            (volume ({Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r)).toReal) :
          ∀ Z ∈ backwardCylinder P0 scale, (3 / 4) * cmac * delta ^ j ≤ u Z := by
        have hQO := (closure_mono hsub).trans hSigmaO
        have hcap := hu.2 Q r (delta ^ j) hr (pow_nonneg hdelt.le j) hQO hden
        have hb := hmacro A hA P0 scale hscale O hO hGO u hnonneg hu.1
          Q r ((3 / 4) * delta ^ j) hr hbig hsub (by positivity) hcap
        intro Z hZ
        convert hb Z hZ using 1
        ring
      have hSigmaVol : (volume Sigma).toReal = scale ^ (4 * d + 2) * V := by
        dsimp only [Sigma]
        rw [← kineticAffine_image_unitCylinder S hscale, volume_affine_image_toReal S hscale]
      have hSigmaVolPos : 0 < (volume Sigma).toReal := by rw [hSigmaVol]; positivity
      have hphysicalSigma : kineticAffine P0 R ''
          backwardCylinder
            (kineticAffine ⟨0, 0, 0⟩ eps (samplingCenter d m)) eps = Sigma := by
        rw [← physical_sampling_image _ heps m]
        rw [image_image]
        have hc0 : kineticAffine P0 R ∘ kineticAffine ⟨0, 0, 0⟩ eps =
            kineticAffine P0 scale := by
          rw [kineticAffine_comp]
          congr 1
          ext i <;> simp
        rw [← Function.comp_def, hc0, physical_sampling_image P0 hscale m]
      rw [hphysicalSigma] at hdensity
      have htarget : backwardCylinder P0 (eps * R) = backwardCylinder P0 scale := by
        rw [mul_comm eps R]
      rw [htarget]
      by_cases hmac : ∃ j , j < N ∧ ∃ (Q : KineticPoint d) (r : ℝ),
          0 < r ∧ backwardCylinder Q r ⊆ Sigma ∧ r0 * scale ≤ r ∧
          (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
            (volume ({Z | delta ^ j ≤ u Z} ∩ backwardCylinder Q r)).toReal
      · obtain ⟨j, hj, Q, r, hr, hsub, hbig, hden⟩ := hmac
        have hpow :=
          pow_le_pow_of_le_one hdelt.le hdelt1.le hj.le
        intro Z hZ
        exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (hmacDensity j Q r hr hsub hbig hden Z hZ)
      let e := fun j => (volume (E j)).toReal / (volume Sigma).toReal
      let L0 := C * m * r0 ^ 2 / V
      have hzero : beta ≤ e 0 := by
        apply (le_div_iff₀ hSigmaVolPos).mpr
        simpa only [E, pow_zero] using hdensity
      have hstep (j : ℕ) (hj : j < N) : e j ≤ a * (e (j + 1) + L0) := by
        have hcriterion (Q : KineticPoint d) (r : ℝ) (hr : 0 < r)
            (hsub : backwardCylinder Q r ⊆ Sigma)
            (hden : (1 - eta) * (volume (backwardCylinder Q r)).toReal ≤
              (volume (E j ∩ backwardCylinder Q r)).toReal) :
            r < r0 * scale ∧ forwardStack Q r m ⊆ F j := by
          rw [hlocalLevel j Q r hsub] at hden
          have hsmall : r < r0 * scale := by
            by_contra hs
            exact hmac ⟨j, hj, Q, r, hr, hsub, le_of_not_gt hs, hden⟩
          refine ⟨hsmall, ?_⟩
          have hcomp := physical_sampling_comparison_image_subset P0 Q hscale hr m hsub
          have hcompO := (closure_mono hcomp).trans hGO
          have hvis := hstack A hA Q r (delta ^ j) hr (pow_nonneg hdelt.le j)
            O hO hcompO u hnonneg hu hden
          intro Z hZ
          exact ⟨by simpa only [mem_ofPred_eq, pow_succ, mul_comm delta] using hvis Z hZ,
            hcomp (forwardStack_subset_comparison Q hr m hZ)⟩
        have hb := hink m hm eta r0 heta heta1 hr0 hr01 S scale hscale
          (E j) (F j) (hEb j) (hFb j) (hEMeas j) (hFMeas j) (hEF j) hcriterion
        rw [hFQ j] at hb
        apply (div_le_iff₀ hSigmaVolPos).mpr
        have heq : a * (e (j + 1) + L0) * (volume Sigma).toReal =
            a * ((volume (E (j + 1))).toReal + scale ^ (4 * d + 2) * C * m * r0 ^ 2) := by
          dsimp only [e, L0]
          rw [hSigmaVol]
          field_simp
        rw [heq]
        exact hb
      have hterminal := density_ladder_numeric ha e N hzero hstep
      have hterminalDense : 1 - eta < e N := by linarith only [hterminal, herror]
      have hdenSigma :=
        (le_div_iff₀ hSigmaVolPos).mp hterminalDense.le
      have hbigSigma :=
        (mul_le_mul_of_nonneg_right hr01.le hscale.le).trans_eq (one_mul scale)
      exact hmacDensity N S scale hscale Subset.rfl hbigSigma hdenSigma
  refine ⟨theta, ht, ht1, S, r, hr, hS, ?_⟩
  intro beta hb hb1
  obtain ⟨kappa, hk, hbound⟩ := hbeta beta hb hb1
  refine ⟨kappa, hk, ?_⟩
  intro A hmeas hsym hlo hhi
  exact hbound A ⟨hmeas, hsym, hlo, hhi⟩

/-- Restriction preserves source admissibility without changing the constants. -/
theorem IsAdmissibleSupersolution.mono {d : ℕ} {A : FullKineticCoefficient d}
    {O U : Set (KineticPoint d)} {p C_A : ℝ} {u : KineticPoint d → ℝ}
    (hu : IsAdmissibleSupersolution A O p C_A u) (hUO : U ⊆ O) :
    IsAdmissibleSupersolution A U p C_A u :=
  ⟨hu.1.mono hUO, fun P R hR hQU psi hpsi =>
    hu.2 P R hR (hQU.trans hUO) psi hpsi⟩

/-- Comparison boundaries are nonempty for every positive radius. -/
theorem kineticBoundary_nonempty {d : ℕ} (P₀ : KineticPoint d)
    {R : ℝ} (hR : 0 < R) : (kineticBoundary P₀ R).Nonempty :=
  ⟨_, (by
      let f : ℝ → KineticPoint d := fun t =>
        ⟨t, P₀.position + (t-P₀.time) • P₀.velocity, P₀.velocity⟩
      have hsub : f '' Ioo (P₀.time-R^2) P₀.time ⊆ backwardCylinder P₀ R := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨ht.1, ht.2, center_mem_euclideanBall _ hR, ?_⟩
        have heq : relativePosition P₀ (f t) = 0 := by
          ext i
          simp [relativePosition, f]
        rw [heq]
        exact center_mem_euclideanBall 0 (pow_pos hR 3)
      have ht : P₀.time-R^2 ∈ closure (Ioo (P₀.time-R^2) P₀.time) := by
        rw [closure_Ioo (sub_lt_self _ (sq_pos_of_pos hR)).ne]
        exact ⟨le_rfl, sub_le_self _ (sq_nonneg R)⟩
      have hm := closure_mono hsub ((KineticPoint.continuous_mk continuous_id
        (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const))
        continuous_const).continuousOn.image_closure
        (mem_image_of_mem f ht))
      aesop)⟩

/-- Smooth-near functions are continuous on the indicated set. -/
theorem IsSmoothNear.continuousOn {d : ℕ} {psi : KineticPoint d → ℝ}
    {E : Set (KineticPoint d)} (h : IsSmoothNear psi E) : ContinuousOn psi E := by
  obtain ⟨U, _, hEU, hpsi⟩ := h
  exact ((hpsi.continuousOn.comp
    (KineticPoint.homeomorphProd d).continuous.continuousOn
    (fun P hP => mem_image_of_mem _ hP)).mono hEU).congr (fun P _ =>
    congrArg psi ((KineticPoint.equivProd d).symm_apply_apply P))

/-- Positive rescaling and constant shifting preserve source-near smoothness. -/
theorem IsSmoothNear.affine {d : ℕ} {psi : KineticPoint d → ℝ}
    {E : Set (KineticPoint d)} (h : IsSmoothNear psi E) (a b : ℝ) :
    IsSmoothNear (fun P => a * psi P + b) E := by
  obtain ⟨U, hU, hEU, hpsi⟩ := h
  exact ⟨U, hU, hEU, contDiffOn_const.mul hpsi |>.add contDiffOn_const⟩

/-- Additivity of the kinetic time derivative under its slice differentiability. -/
theorem comparison_time_add {d : ℕ} {u v : KineticPoint d → ℝ} {P : KineticPoint d}
    (hu : DifferentiableAt ℝ (fun t => u ⟨t,P.position,P.velocity⟩) P.time)
    (hv : DifferentiableAt ℝ (fun t => v ⟨t,P.position,P.velocity⟩) P.time) :
    kineticTimeDerivative (fun Q => u Q + v Q) P =
      kineticTimeDerivative u P + kineticTimeDerivative v P := deriv_add hu hv

/-- Additivity of the kinetic velocity Hessian with only velocity-slice regularity. -/
theorem comparison_hessian_add {d : ℕ} {u v : KineticPoint d → ℝ} {P : KineticPoint d}
    (hu : ContDiffAt ℝ 2 (fun w => u ⟨P.time,P.position,w⟩) P.velocity)
    (hv : ContDiffAt ℝ 2 (fun w => v ⟨P.time,P.position,w⟩) P.velocity) :
    kineticVelocityHessian (fun Q => u Q + v Q) P =
      kineticVelocityHessian u P + kineticVelocityHessian v P := by
  simp [kineticVelocityHessian_eq_sliceHessian]
  exact sliceHessian_add hu hv

/-- All classical kinetic derivatives of a constant vanish. -/
theorem comparison_const_formulas {d : ℕ} (c : ℝ) (P : KineticPoint d) :
    kineticTimeDerivative (fun _ => c) P = 0 ∧
    kineticPositionGradient (fun _ => c) P = 0 ∧
    kineticVelocityGradient (fun _ => c) P = 0 ∧
    kineticVelocityHessian (fun _ => c) P = 0 := by
  refine ⟨deriv_const _ _,?_,?_,?_⟩
  · ext i
    simp [kineticPositionGradient, classicalGradient]
  · ext i
    simp [kineticVelocityGradient]
  · have hg : (classicalGradient (fun _ : Vec d => c)) =
        fun _ => 0 := by
      aesop
    unfold kineticVelocityHessian
    aesop

/-- Near smoothness gives smoothness of each physical coordinate slice. -/
theorem IsSmoothNear.slices {d : ℕ} {psi : KineticPoint d → ℝ}
    {E : Set (KineticPoint d)} (h : IsSmoothNear psi E) {P : KineticPoint d}
    (hP : P ∈ E) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun t => psi ⟨t, P.position, P.velocity⟩) P.time ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x => psi ⟨P.time, x, P.velocity⟩) P.position ∧
    ContDiffAt ℝ (⊤ : ℕ∞) (fun v => psi ⟨P.time, P.position, v⟩) P.velocity := by
  obtain ⟨U, hU, hEU, hpsi⟩ := h
  have hg := hpsi.contDiffAt (((KineticPoint.homeomorphProd d).isOpenMap _ hU).mem_nhds (mem_image_of_mem _ (hEU hP)))
  have htime := hg.comp P.time (contDiff_id.prodMk contDiff_const).contDiffAt
  have hposition := hg.comp P.position (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hvelocity := hg.comp P.velocity (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffAt
  tauto

end KineticAleksandrovChallenge
