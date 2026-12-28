module

public import HypoellipticAleksandrov.Definitions
public import HypoellipticAleksandrov.Foundation.ParabolicLinear
public import HypoellipticAleksandrov.Occupation.DerivDerivNonposOfIsLocalMax
public import HypoellipticAleksandrov.Parabolic.ContinuationKernel
public import HypoellipticAleksandrov.Holder.IsComparable
public import HypoellipticAleksandrov.Holder.BarrierCutoffOne
public import HypoellipticAleksandrov.Holder.CovarianceDet
public import HypoellipticAleksandrov.Evolution.GaussianBarrierOverlapCompare
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped MatrixOrder ENNReal Matrix.Norms.Elementwise ContDiff Topology

namespace KineticAleksandrovChallenge

/-- Successive source Gaussian blocks propagate their comparison through the halved tube. -/
theorem propagation_overlap_induction {d : ℕ} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell TP : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (n : ℕ) (hnTP : n * h ≤ TP)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    (O : Set (KineticPoint d)) (tminus : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    (u : KineticPoint d → ℝ) (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsComparable A O u)
    (hinitial : ∀ P ∈ corridor tminus (-T0) TP (kx / 2) (kv / 2) x v,
      P.time ≤ tminus → ell ≤ u P) :
    ∀ k , k < n → ∀ P ∈ closure (backwardCylinder
      ⟨tminus + k * h + h, x (k * h + h), v (k * h + h)⟩
      (barrierW d lam Lam H T1 * Real.sqrt h)),
      gaussianBarrier lam Lam H h (barrierL d lam Lam H T1)
        ((barrierGamma (barrierL d lam Lam H T1)) ^ k *
          Real.exp (-(barrierL d lam Lam H T1) ^ 2 / 512) * ell)
        tminus (k * h) x v P ≤ u P := by
  let L := barrierL d lam Lam H T1
  let gamma := barrierGamma L
  let a := fun k => gamma ^ k * Real.exp (-L ^ 2 / 512) * ell
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hgamma := (barrierGamma_bounds hL).1
  have ha : ∀ k, 0 ≤ a k := fun k =>
    mul_nonneg (mul_nonneg (pow_nonneg hgamma.le k) (Real.exp_pos _).le) hell
  have hstep : ∀ k, a (k + 1) = gamma * a k := by
    grind
  intro k
  induction k with
  | zero =>
    intro hkn
    simp only [Nat.cast_zero, zero_mul]
    have hb : h ≤ TP := by
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
      grind
    apply propagation_one_block hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar (ha 0)
      A hA O tminus 0 TP (by norm_num) (by linarith)
      hx hv hkin hLip htube u hnonneg hu
    intro P hP ht
    have hcont := propagation_block_containment hH hT1 hkx hkv hh hhstar
      tminus 0 TP (by norm_num) (by
        linarith) hv.continuous hkin hLip hP
    have hupper := gaussianBarrier_initial_upper hlam hh Lam H L (a 0) tminus 0
      hLam (ha 0) (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P
    have heq : a 0 * Real.exp (L ^ 2 / 512) = ell := by
      dsimp only [a]
      rw [pow_zero, one_mul, mul_comm _ ell, mul_assoc, ← Real.exp_add]
      simp only [neg_div, neg_add_cancel, Real.exp_zero, mul_one]
    grind
  | succ k ih =>
    intro hkn
    have hk := Nat.lt_trans (Nat.lt_succ_self k) hkn
    have hb : (k + 1 : ℕ) * h + h ≤ TP := by
      have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkn) hh.le
      grind
    apply propagation_one_block hd hlam hLam hH hT0 hT1 hkx hkv hh hhstar (ha (k + 1))
      A hA O tminus ((k + 1 : ℕ) * h) TP (by positivity) hb
      hx hv hkin hLip htube u hnonneg hu
    intro P hP ht
    by_cases hp : 0 < gaussianBarrier lam Lam H h L (a (k + 1))
        tminus ((k + 1 : ℕ) * h) x v P
    · rw [hstep] at hp
      obtain ⟨hprev, hcompare⟩ := gaussianBarrier_overlap_compare hd hlam hLam hH hT0 hT1
        hh hhstar (ha k) tminus ((k + 1 : ℕ) * h)
        hv.continuous hkin hLip P ht hp
      grind
    · have hcont := propagation_block_containment hH hT1 hkx hkv hh hhstar
        tminus ((k + 1 : ℕ) * h) TP (by positivity) hb hv.continuous hkin hLip hP
      grind

/-- The source endpoint allowance closes propagation along a smooth approximating path. -/
theorem propagation_smooth_endpoint {d : ℕ} (hd : 1 ≤ d)
    {lam Lam H T0 T1 kx kv h ell TP : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hH : 0 ≤ H) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (hkx : 0 < kx) (hkv : 0 < kv)
    (hh : 0 < h) (hhstar : h ≤ stepSize d lam Lam H T0 T1 kx kv) (hell : 0 ≤ ell)
    (n : ℕ) (hn : 0 < n) (hnTP : n * h = TP)
    (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A)
    (O : Set (KineticPoint d)) (tminus : ℝ)
    {x v : ℝ → Vec d} (hx : ContDiff ℝ (⊤ : ℕ∞) x)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hkin : ∀ s, HasDerivAt x (v s) s)
    (hLip : ∀ s t, vecEuclideanNorm (v s - v t) ≤ H * |s - t|)
    (htube : corridor tminus (-T0) TP (kx / 2) (kv / 2) x v ⊆ O)
    (u : KineticPoint d → ℝ) (hnonneg : ∀ P ∈ O, 0 ≤ u P)
    (hu : IsComparable A O u)
    (hinitial : ∀ Q ∈ corridor tminus (-T0) TP (kx / 2) (kv / 2) x v,
      Q.time ≤ tminus → ell ≤ u Q)
    (P : KineticPoint d) (htime : P.time = tminus + TP)
    (hposition : vecEuclideanNorm (P.position - x TP) ≤
      (barrierL d lam Lam H T1 * Real.sqrt lam / 8) * h ^ (3 / 2 : ℝ))
    (hvelocity : vecEuclideanNorm (P.velocity - v TP) ≤
      (barrierL d lam Lam H T1 * Real.sqrt lam / 8) * Real.sqrt h) :
    (barrierGamma (barrierL d lam Lam H T1)) ^ n * ell ≤ u P := by
  let L := barrierL d lam Lam H T1
  let W := barrierW d lam Lam H T1
  let C := L * Real.sqrt lam / 8
  let a := (barrierGamma L) ^ (n - 1) * Real.exp (-L ^ 2 / 512) * ell
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hg := (barrierGamma_bounds hL).1
  have hW : 2 ≤ W := two_le_barrierW hH
  have hCW : C < W := by
    have he : 0 ≤ L * Real.sqrt lam := mul_nonneg hL.le (Real.sqrt_nonneg _)
    dsimp only [C, W, barrierW]
    linarith only [he, mul_nonneg hH (Real.sqrt_nonneg T1)]
  have hcube : W ≤ W ^ 3 := by
    have hw : 0 ≤ W := by positivity
    have hw2 : 1 ≤ W ^ 2 := by nlinarith only [hW]
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr hw2)]
  have hR := mul_pos (by linarith only [hW])
    (Real.sqrt_pos.mpr hh)
  have hnstep : (n - 1 : ℕ) * h + h = TP := by
    have he' := congrArg (fun k : ℕ => k * h) (Nat.sub_add_cancel hn)
    push_cast at he'
    linarith only [he', hnTP]
  have hclosure : P ∈ closure (backwardCylinder
      ⟨tminus + (n - 1 : ℕ) * h + h,
        x ((n - 1 : ℕ) * h + h), v ((n - 1 : ℕ) * h + h)⟩
      (W * Real.sqrt h)) := by
    rw [add_assoc tminus, hnstep]
    apply mem_closure_backwardCylinder_of_strict_spatial _ P
    · rw [htime]
      nlinarith only [sq_pos_of_pos hR]
    · exact htime.le
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mpr
      exact hvelocity.trans_lt (mul_lt_mul_of_pos_right hCW (Real.sqrt_pos.mpr hh))
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hR 3)).mpr
      have hrel : relativePosition ⟨tminus + TP, x TP, v TP⟩ P = P.position - x TP := by
        simp [relativePosition, htime, sub_self, zero_smul, sub_zero]
      rw [hrel, sub_zero, propagation_block_radius_cube hh.le]
      exact hposition.trans_lt
        (mul_lt_mul_of_pos_right (hCW.trans_le hcube) (Real.rpow_pos_of_pos hh _))
  have hcomparison := propagation_overlap_induction hd hlam hLam hH hT0 hT1 hkx hkv
    hh hhstar hell n hnTP.le A hA O tminus hx hv hkin hLip htube u hnonneg hu
    hinitial (n - 1) (Nat.sub_lt hn (by norm_num)) P hclosure
  have hs : P.time - tminus - (n - 1 : ℕ) * h = h := by
    linarith
  have hPt : P.time - tminus = TP := by linarith only [htime]
  have hq := qform_endpoint_half hlam hh hL.le
    (P.position - x TP) (P.velocity - v TP) hposition hvelocity
  have hlower := gaussianBarrier_terminal_lower hh Lam H L a tminus
    ((n - 1 : ℕ) * h) (by positivity) (Xi_nonneg d hlam hLam hh)
    (propagation_step_damping hd hlam hLam hH hT0 hT1 hh hhstar) x v P (by linarith) (by linarith) (by rw [hs, hPt]; exact hq)
  have heq : a * barrierCb L = (barrierGamma L) ^ n * ell := by
    rw [(Nat.sub_add_cancel hn).symm, pow_succ]
    dsimp only [a, barrierGamma]
    ring
  linarith

/-- The explicit source constant propagates along the original C-one-one skeleton. -/
theorem propagation_explicit (d : ℕ) (hd : 1 ≤ d) (lam Lam H T0 T1 kx kv : ℝ) (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 < H) (hkx : 0 < kx) (hkv : 0 < kv) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) (A : FullKineticCoefficient d) (hA : FullElliptic lam Lam A) (O : Set (KineticPoint d)) (tminus : ℝ) (P : KineticPoint d) (hTP0 : T0 ≤ P.time - tminus) (hTP1 : P.time - tminus ≤ T1) (x v : ℝ → Vec d) (hsk : IsSkeleton x v H (-T0) (P.time - tminus)) (hxP : x (P.time - tminus) = P.position) (hvP : v (P.time - tminus) = P.velocity) (htube : corridor tminus (-T0) (P.time - tminus) kx kv x v ⊆ O) (ell : ℝ) (hell : 0 ≤ ell) (u : KineticPoint d → ℝ) (hnonneg : ∀ Q ∈ O, 0 ≤ u Q) (hu : IsComparable A O u) (hinitial : ∀ Q ∈ corridor tminus (-T0) (P.time - tminus) kx kv x v,
      Q.time ≤ tminus → ell ≤ u Q):
    (barrierGamma (barrierL d lam Lam H T1)) ^
      Nat.ceil (T1 / stepSize d lam Lam H T0 T1 kx kv) * ell ≤ u P := by
  let TP := P.time - tminus
  let hs := stepSize d lam Lam H T0 T1 kx kv
  let L := barrierL d lam Lam H T1
  let C := L * Real.sqrt lam / 8
  have hhs : 0 < hs := stepSize_pos hH.le hT0 hkx hkv
  have hhsTP : hs ≤ TP := by
    have he := (propagation_step_time hH.le hhs (le_refl hs)).2
    linarith
  obtain ⟨hn, hh, hhstar, hhalf, hnstar, hnTP⟩ :=
    propagation_ceiling_steps hhs hhsTP hTP1
  let n := Nat.ceil (TP / hs)
  let h := TP / n
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  let eps := min (kx / 2) (min (kv / 2)
    (min (C * (hs / 2) ^ (3 / 2 : ℝ)) (C * Real.sqrt (hs / 2))))
  obtain ⟨y, w, hy, hw, hkin, hLip, hclose⟩ :=
    smooth_skeleton_approx x v H (-T0) TP (by linarith)
      hH.le hsk eps (by positivity)
  have hcontain := corridor_half_subset_of_approximation tminus (-T0) TP kx kv eps
    x v y w (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)) hclose
  have hfinal := hclose TP ⟨by linarith, le_rfl⟩
  have hposition : vecEuclideanNorm (P.position - y TP) ≤ C * h ^ (3 / 2 : ℝ) := by
    rw [vecEuclideanNorm_sub_comm, ← hxP]
    apply hfinal.1.le.trans (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans ?_)
    gcongr
  have hvelocity : vecEuclideanNorm (P.velocity - w TP) ≤ C * Real.sqrt h := by
    rw [vecEuclideanNorm_sub_comm, ← hvP]
    exact hfinal.2.le.trans
      (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhalf) (div_pos (mul_pos hL (Real.sqrt_pos.mpr hlam)) (by norm_num)).le))
  have hg := barrierGamma_bounds hL
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg.1.le hg.2.le hnstar) hell).trans (propagation_smooth_endpoint hd hlam hLam hH.le hT0 hT1 hkx hkv
    hh hhstar hell n hn hnTP A hA O tminus hy hw hkin hLip (hcontain.trans htube)
    u hnonneg hu (fun Q hQ ht => hinitial Q (hcontain hQ) ht) P
    (by ring) hposition hvelocity)

/-- The dimensional substitution preserves the source barrier height and width. -/
theorem propagation_barrier_scaling (d : ℕ) (lam Lam b : ℝ) {T : ℝ} (hT : 0 < T) :
    barrierL d lam Lam (b / Real.sqrt T) T = barrierL d lam Lam b 1 ∧
      barrierW d lam Lam (b / Real.sqrt T) T = barrierW d lam Lam b 1 := by
  have hL : barrierL d lam Lam (b / Real.sqrt T) T = barrierL d lam Lam b 1 := by
    unfold barrierL XiStar
    grind
  refine ⟨hL, ?_⟩
  unfold barrierW
  grind

/-- The propagation constant depends only on the source dimensionless parameters. -/
theorem propagation_dimensionless
    (d : ℕ) (hd : 1 ≤ d) (lam Lam a0 b0 cx cv : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha0 : 0 < a0) (ha01 : a0 ≤ 1)
    (hb0 : 0 < b0) (hcx : 0 < cx) (hcv : 0 < cv) :
  ∃ cprop : ℝ, 0 < cprop ∧ cprop ≤ 1 ∧
    ∀ T1 : ℝ, 0 < T1 →
    ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
    ∀ O : Set (KineticPoint d), IsOpen O →
    ∀ (tminus : ℝ) (P : KineticPoint d), P ∈ O →
      a0*T1 ≤ P.time-tminus → P.time-tminus ≤ T1 →
    ∀ x v : ℝ → Vec d,
      IsSkeleton x v (b0/Real.sqrt T1) (-a0*T1) (P.time-tminus) →
      x (P.time-tminus) = P.position → v (P.time-tminus) = P.velocity →
      corridor tminus (-a0*T1) (P.time-tminus)
        (cx*T1^(3/2 : ℝ)) (cv*Real.sqrt T1) x v ⊆ O →
    ∀ ell : ℝ, 0 ≤ ell →
    ∀ u : KineticPoint d → ℝ,
      (∀ Q ∈ O, 0 ≤ u Q) → IsComparable A O u →
      (∀ Q ∈ corridor tminus (-a0*T1) (P.time-tminus)
          (cx*T1^(3/2 : ℝ)) (cv*Real.sqrt T1) x v,
        Q.time ≤ tminus → ell ≤ u Q) → cprop*ell ≤ u P := by
  let L := barrierL d lam Lam b0 1
  let hs := stepSize d lam Lam b0 a0 1 cx cv
  have hL : 0 < L := barrierL_pos hd hlam hLam (by norm_num)
  have hg := barrierGamma_bounds hL
  refine ⟨(barrierGamma L) ^ Nat.ceil (1 / hs), pow_pos hg.1 _,
    pow_le_one₀ hg.1.le hg.2.le, ?_⟩
  intro T1 hT1 A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial
  have hsqrt : 0 < Real.sqrt T1 := Real.sqrt_pos.mpr hT1
  have hkx : 0 < cx * T1 ^ (3 / 2 : ℝ) :=
    mul_pos hcx (Real.rpow_pos_of_pos hT1 _)
  have hkv : 0 < cv * Real.sqrt T1 := mul_pos hcv hsqrt
  have hH : 0 < b0 / Real.sqrt T1 := div_pos hb0 hsqrt
  have hT0 : 0 < a0 * T1 := mul_pos ha0 hT1
  have hT01 : a0 * T1 ≤ T1 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha01 hT1.le
  have hbarrier := (propagation_barrier_scaling d lam Lam b0 hT1).1
  -- The complete source step restriction scales linearly with the terminal time.
  have propagation_step_scaling : stepSize d lam Lam (b0 / Real.sqrt T1) (a0 * T1) T1
        (cx * T1 ^ (3 / 2 : ℝ)) (cv * Real.sqrt T1) =
        T1 * stepSize d lam Lam b0 a0 1 cx cv := by
    -- Both dimensional tube coefficients equal their normalized counterparts.
    obtain ⟨hc1, hc2⟩ : velocityTubeConstant d lam Lam (b0 / Real.sqrt T1) T1 =
            velocityTubeConstant d lam Lam b0 1 ∧
          positionTubeConstant d lam Lam (b0 / Real.sqrt T1) T1 =
            positionTubeConstant d lam Lam b0 1 := by
      have hW := (propagation_barrier_scaling d lam Lam b0 hT1).2
      constructor
      · unfold velocityTubeConstant
        grind
      · unfold positionTubeConstant
        grind
    obtain ⟨_, hc2pos⟩ := tubeConstants_pos hb0.le
    have htime : a0 * T1 / barrierW d lam Lam b0 1 ^ 2 =
        T1 * (a0 / barrierW d lam Lam b0 1 ^ 2) := by ring
    have hvel : (cv * Real.sqrt T1 / (2 * velocityTubeConstant d lam Lam b0 1)) ^ 2 =
        T1 * (cv / (2 * velocityTubeConstant d lam Lam b0 1)) ^ 2 := by
      grind
    have hpos : (cx * T1 ^ (3 / 2 : ℝ) / (2 * positionTubeConstant d lam Lam b0 1)) ^
        (2 / 3 : ℝ) = T1 * (cx / (2 * positionTubeConstant d lam Lam b0 1)) ^ (2 / 3 : ℝ) := by
      have he : cx * T1 ^ (3 / 2 : ℝ) / (2 * positionTubeConstant d lam Lam b0 1) =
          (cx / (2 * positionTubeConstant d lam Lam b0 1)) * T1 ^ (3 / 2 : ℝ) := by ring
      rw [he, Real.mul_rpow (div_nonneg hcx.le (by positivity))
        (Real.rpow_nonneg hT1.le _), ← Real.rpow_mul hT1.le]
      norm_num
      ring
    unfold stepSize
    rw [(propagation_barrier_scaling d lam Lam b0 hT1).2, hc1, hc2, htime, hvel, hpos]
    rw [mul_min_of_nonneg _ _ hT1.le, mul_min_of_nonneg _ _ hT1.le]
  have hstep := propagation_step_scaling
  have hratio : T1 / (T1 * hs) = 1 / hs := by
    field_simp
  have hconstant :
      (barrierGamma (barrierL d lam Lam (b0 / Real.sqrt T1) T1)) ^
        Nat.ceil (T1 / stepSize d lam Lam (b0 / Real.sqrt T1) (a0 * T1) T1
          (cx * T1 ^ (3 / 2 : ℝ)) (cv * Real.sqrt T1)) =
      (barrierGamma L) ^ Nat.ceil (1 / hs) := by
    rw [hbarrier, hstep, hratio]
  have hresult := propagation_explicit d hd lam Lam (b0 / Real.sqrt T1) (a0 * T1) T1
    (cx * T1 ^ (3 / 2 : ℝ)) (cv * Real.sqrt T1) hlam hLam hH hkx hkv hT0 hT01
    A hA O tminus P hTP0 hTP1 x v
    (by simpa only [neg_mul] using hsk) hxP hvP
    (by simpa only [neg_mul] using htube) ell hell u hnonneg hu
    (by simpa only [neg_mul] using hinitial)
  rw [hconstant] at hresult
  exact hresult

/-- The exact source acceleration bound for reference travel paths. -/
def macroscopicAcceleration (m : ℕ) : ℝ := 6 * (m + 5) + 8

/-- Position path in physical affine coordinates, parameterized from its own start time. -/
def physicalPathPosition {d : ℕ} (P0 : KineticPoint d) (scale start : ℝ)
    (x : ℝ → Vec d) (s : ℝ) : Vec d :=
  P0.position + scale ^ 3 • x (s / scale ^ 2) +
    (scale ^ 2 * start + s) • P0.velocity

/-- Velocity of the physically transported position path. -/
def physicalPathVelocity {d : ℕ} (P0 : KineticPoint d) (scale : ℝ)
    (v : ℝ → Vec d) (s : ℝ) : Vec d :=
  P0.velocity + scale • v (s / scale ^ 2)

/-- Smaller closed intervals and Euclidean widths preserve corridor inclusion. -/
theorem corridor_mono {d : ℕ} (tminus : ℝ) {a a' b b' kx kx' kv kv' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hx : kx' ≤ kx) (hv : kv' ≤ kv)
    (x v : ℝ → Vec d) :
    corridor tminus a' b' kx' kv' x v ⊆ corridor tminus a b kx kv x v := fun P hP => ⟨⟨ha.trans hP.1.1, hP.1.2.trans hb⟩, hP.2.1.trans hx, hP.2.2.trans hv⟩

/-- Integrating the endpoint-constant velocity gives the tangent extension of position. -/
def extendPosition {d : ℕ} (x v : ℝ → Vec d) (a b : ℝ) (hab : a ≤ b) :
    ℝ → Vec d := fun s => x a + ∫ t in a..s, extendVelocity v a b hab t

/-- The tangent extension agrees with the original position throughout its interval. -/
theorem extendPosition_eq {d : ℕ} {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hx : IsSkeleton x v H a b) {s : ℝ} (hs : s ∈ Icc a b) :
    extendPosition x v a b hab s = x s := by
  rw [hx.position_eq_integral hs]
  unfold extendPosition
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact extendVelocity_eq v hab
    ⟨(mem_Icc.mp ((uIcc_of_le hs.1) ▸ ht)).1,
      (mem_Icc.mp ((uIcc_of_le hs.1) ▸ ht)).2.trans hs.2⟩

/-- The tangent extension is compatible with the endpoint-constant velocity globally. -/
theorem hasDerivAt_extendPosition {d : ℕ} {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hx : IsSkeleton x v H a b) (s : ℝ) :
    HasDerivAt (extendPosition x v a b hab) (extendVelocity v a b hab s) s := by
  have hc := continuous_extendVelocity hab hx.1
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a s)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (x a)

/-- Before the initial time, the extension is exactly the initial tangent line. -/
theorem extendPosition_left {d : ℕ} (x v : ℝ → Vec d) {a b s : ℝ}
    (hab : a ≤ b) (hs : s ≤ a) :
    extendPosition x v a b hab s = x a + (s - a) • v a := by
  unfold extendPosition
  congr 1
  calc
    _ = ∫ _ in a..s, v a := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_comm, uIcc_of_le hs] at ht
      simp [extendVelocity, projIcc_of_le_left hab ht.2]
    _ = _ := intervalIntegral.integral_const _

/-- The compatible tangent extension retains the original acceleration bound on any interval. -/
theorem extendPosition_isSkeleton {d : ℕ} {x v : ℝ → Vec d} {H a b : ℝ}
    (hab : a ≤ b) (hH : 0 ≤ H) (hx : IsSkeleton x v H a b) (c e : ℝ) :
    IsSkeleton (extendPosition x v a b hab) (extendVelocity v a b hab) H c e :=
  ⟨(continuous_extendVelocity hab hx.1).continuousOn,
    fun s _ => (hasDerivAt_extendPosition hab hx s).hasDerivWithinAt,
    fun s _ t _ => extendVelocity_lipschitz hab hH hx s t⟩

/-- The source's literal cubic Hermite position polynomial. -/
def hermitePosition {d : ℕ} (T : ℝ) (x0 v0 x1 v1 : Vec d) (s : ℝ) : Vec d :=
  let z := s / T
  (2 * z ^ 3 - 3 * z ^ 2 + 1) • x0 + ((z ^ 3 - 2 * z ^ 2 + z) * T) • v0 +
    (-2 * z ^ 3 + 3 * z ^ 2) • x1 + ((z ^ 3 - z ^ 2) * T) • v1

/-- Velocity in displacement-difference coordinates. -/
def hermiteVelocity {d : ℕ} (T : ℝ) (x0 v0 x1 v1 : Vec d) (s : ℝ) : Vec d :=
  let z := s / T
  v0 + ((6 * z - 6 * z ^ 2) / T) • (x1 - x0 - T • v0) +
    (3 * z ^ 2 - 2 * z) • (v1 - v0)

/-- Position takes the prescribed initial endpoint. -/
theorem hermitePosition_zero {d : ℕ} (T : ℝ) (x0 v0 x1 v1 : Vec d) :
    hermitePosition T x0 v0 x1 v1 0 = x0 := by
  simp [hermitePosition]

/-- Position takes the prescribed terminal endpoint. -/
theorem hermitePosition_end {d : ℕ} {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) : hermitePosition T x0 v0 x1 v1 T = x1 := by
  norm_num [hermitePosition, hT]

/-- Velocity takes the prescribed initial endpoint. -/
theorem hermiteVelocity_zero {d : ℕ} (T : ℝ) (x0 v0 x1 v1 : Vec d) :
    hermiteVelocity T x0 v0 x1 v1 0 = v0 := by
  simp [hermiteVelocity]

/-- Velocity takes the prescribed terminal endpoint. -/
theorem hermiteVelocity_end {d : ℕ} {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) : hermiteVelocity T x0 v0 x1 v1 T = v1 := by
  norm_num [hermiteVelocity, hT]

/-- Acceleration in displacement-difference coordinates. -/
def hermiteAcceleration {d : ℕ} (T : ℝ) (x0 v0 x1 v1 : Vec d) (s : ℝ) :
    Vec d :=
  let z := s / T
  ((6 - 12 * z) / T ^ 2) • (x1 - x0 - T • v0) +
    ((6 * z - 2) / T) • (v1 - v0)

/-- Equivalent displacement representation of the literal polynomial. -/
theorem hermitePosition_eq {d : ℕ} {T : ℝ} (hT : T ≠ 0)
    (x0 v0 x1 v1 : Vec d) (s : ℝ) :
    hermitePosition T x0 v0 x1 v1 s =
      x0 + s • v0 + (3 * (s / T) ^ 2 - 2 * (s / T) ^ 3) •
        (x1 - x0 - T • v0) + (T * ((s / T) ^ 3 - (s / T) ^ 2)) • (v1 - v0) := by
  ext i
  simp [hermitePosition, Pi.smul_apply]
  grind

/-- The displayed acceleration is the derivative of Hermite velocity. -/
theorem hasDerivAt_hermiteVelocity {d : ℕ} {T : ℝ} (x0 v0 x1 v1 : Vec d) (s : ℝ):
    HasDerivAt (hermiteVelocity T x0 v0 x1 v1)
      (hermiteAcceleration T x0 v0 x1 v1 s) s := by
  have hz := (hasDerivAt_id s).div_const T
  convert (((hasDerivAt_const s v0).add
    ((((hz.const_mul 6).sub ((hz.pow 2).const_mul 6)).div_const T).smul_const
      (x1 - x0 - T • v0))).add
    ((((hz.pow 2).const_mul 3).sub (hz.const_mul 2)).smul_const (v1 - v0))) using 1
  · rfl
  · ext i
    simp [hermiteAcceleration, id_eq]
    ring

/-- A continuous derivative bounded in Euclidean norm bounds increments with the same constant. -/
theorem euclidean_lipschitz_of_derivative {d : ℕ} {v acc : ℝ → Vec d}
    {a b H : ℝ} (ha : Continuous acc)
    (hder : ∀ s, HasDerivAt v (acc s) s)
    (hbound : ∀ s ∈ Icc a b, vecEuclideanNorm (acc s) ≤ H) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      vecEuclideanNorm (v s - v t) ≤ H * |s - t| := by
  have hkey : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      vecEuclideanNorm (v t - v s) ≤ H * |t - s| := by
    intro s hs t ht hst
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hder u) (ha.intervalIntegrable s t)]
    apply vecEuclideanNorm_intervalIntegral_le (ha.intervalIntegrable s t)
    grind
  intro s hs t ht
  rcases le_total t s with hts | hst
  · simp_all
  · rw [vecEuclideanNorm_sub_comm, abs_sub_comm]
    simp_all

/-- The cubic Hermite path is an admissible skeleton with the source acceleration constant. -/
theorem hermite_isSkeleton {d : ℕ} {T : ℝ} (hT : 0 < T)
    (x0 v0 x1 v1 : Vec d) :
    IsSkeleton (hermitePosition T x0 v0 x1 v1)
      (hermiteVelocity T x0 v0 x1 v1)
      (6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
        4 * vecEuclideanNorm (v1 - v0) / T) 0 T := by
  -- The Hermite velocity polynomial is smooth.
  have contDiff_hermiteVelocity : ContDiff ℝ (⊤ : ℕ∞) (hermiteVelocity T x0 v0 x1 v1) := by
    unfold hermiteVelocity
    fun_prop
  -- The Hermite velocity is the derivative of position.
  refine ⟨(contDiff_hermiteVelocity).continuous.continuousOn, fun s _ =>
    ((by
        have hz := (hasDerivAt_id s).div_const T
        convert ((((hasDerivAt_const s x0).add ((hasDerivAt_id s).smul_const v0)).add
          ((((hz.pow 2).const_mul 3).sub ((hz.pow 3).const_mul 2)).smul_const
            (x1 - x0 - T • v0))).add ((((hz.pow 3).sub (hz.pow 2)).const_mul T).smul_const (v1 - v0))) using 1
        · funext t
          exact hermitePosition_eq hT.ne' x0 v0 x1 v1 t
        · ext i
          simp [hermiteVelocity, Nat.reduceSub]
          field_simp
          ring : HasDerivAt (hermitePosition T x0 v0 x1 v1)
            (hermiteVelocity T x0 v0 x1 v1 s) s)).hasDerivWithinAt, ?_⟩
  apply euclidean_lipschitz_of_derivative
    (by
      unfold hermiteAcceleration
      fun_prop)
    (hasDerivAt_hermiteVelocity x0 v0 x1 v1)
  -- Source acceleration bound, with Euclidean norms and no dimension-dependent loss.
  exact fun s hs => by
      have hz0 := div_nonneg hs.1 hT.le
      have hz1 := (div_le_one hT).mpr hs.2
      refine (vecEuclideanNorm_add_le _ _).trans ?_
      rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_div, abs_div,
        abs_of_pos (sq_pos_of_pos hT), abs_of_pos hT]
      calc
        _ ≤ (6 / T ^ 2) * vecEuclideanNorm (x1 - x0 - T • v0) +
            (4 / T) * vecEuclideanNorm (v1 - v0) :=
          add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg T)) (vecEuclideanNorm_nonneg (x1 - x0 - T • v0)))
            (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hT.le) (vecEuclideanNorm_nonneg (v1 - v0)))
        _ = _ := by ring

/-- Elementary absolute-value bounds for the four Hermite coefficients. -/
theorem hermite_unit_coefficients {z : ℝ} (hz : z ∈ Icc 0 1) :
    |3*z^2-2*z^3| ≤ 1 ∧ |z^3-z^2| ≤ 1 ∧
      |6*z-6*z^2| ≤ 6 ∧ |3*z^2-2*z| ≤ 5 := by
  have hz2 : z^2 ≤ z := by nlinarith only [hz.1, hz.2]
  have hpos : 0 ≤ 3*z^2-2*z^3 := by nlinarith
  have hupper : 3*z^2-2*z^3 ≤ 1 := by
    have h := mul_nonneg (sq_nonneg (1-z)) (by gcongr)
    nlinarith
  refine ⟨abs_le.mpr ⟨by linarith, hupper⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- Source-relative position and velocity bounds for the unextended Hermite path. -/
theorem stack_hermite_bounds {d : ℕ} {r T : ℝ} (hr : 0 < r) (m : ℕ)
    (hTlo : r^2/8 ≤ T) (hThi : T ≤ (m+1)*r^2)
    (x0 v0 x1 v1 : Vec d)
    (hx : vecEuclideanNorm (x1-x0-T • v0) ≤ (m+2)*r^3)
    (hv : vecEuclideanNorm (v1-v0) ≤ r) {s : ℝ} (hs : s ∈ Icc 0 T) :
    vecEuclideanNorm (hermitePosition T x0 v0 x1 v1 s-x0-s • v0) ≤
      stackPathBound m*r^3 ∧
    vecEuclideanNorm (hermiteVelocity T x0 v0 x1 v1 s-v0) ≤ stackPathBound m*r := by
  have hT := (by positivity : 0 < r^2/8).trans_le hTlo
  obtain ⟨hc₁, hc₂, hc₃, hc₄⟩ := hermite_unit_coefficients ⟨div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  have hn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  constructor
  · rw [hermitePosition_eq hT.ne']
    have heq : x0+s • v0+(3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0)+
        (T*((s/T)^3-(s/T)^2)) • (v1-v0)-x0-s • v0 =
        (3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0)+
          (T*((s/T)^3-(s/T)^2)) • (v1-v0) := by abel
    rw [heq]
    have hsum := vecEuclideanNorm_add_le
      ((3*(s/T)^2-2*(s/T)^3) • (x1-x0-T • v0))
      ((T*((s/T)^3-(s/T)^2)) • (v1-v0))
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul,
      abs_mul, abs_of_pos hT] at hsum
    unfold stackPathBound
    nlinarith only [hsum, (mul_le_mul hc₁ hx (vecEuclideanNorm_nonneg _) (by norm_num)), (mul_le_mul_of_nonneg_left (mul_le_mul hc₂ hv (vecEuclideanNorm_nonneg _) (by norm_num)) hT.le), (mul_le_mul_of_nonneg_right hThi hr.le), hn, pow_pos hr 3]
  · change vecEuclideanNorm
      (v0+((6*(s/T)-6*(s/T)^2)/T) • (x1-x0-T • v0)+
        (3*(s/T)^2-2*(s/T)) • (v1-v0)-v0) ≤ stackPathBound m*r
    rw [add_assoc, add_sub_cancel_left]
    have hsum := vecEuclideanNorm_add_le
      (((6*(s/T)-6*(s/T)^2)/T) • (x1-x0-T • v0))
      ((3*(s/T)^2-2*(s/T)) • (v1-v0))
    rw [vecEuclideanNorm_smul, vecEuclideanNorm_smul, abs_div,
      abs_of_pos hT] at hsum
    have h₁ : (|6*(s/T)-6*(s/T)^2|/T)*vecEuclideanNorm (x1-x0-T • v0) ≤
        (6/(r^2/8))*((m+2)*r^3) := by
      apply mul_le_mul
      · exact div_le_div₀ (by norm_num) hc₃ (by positivity) hTlo
      · exact hx
      · exact vecEuclideanNorm_nonneg _
      · positivity
    have heq : (6/(r^2/8))*((m+2)*r^3) = 48*(m+2)*r := by
      field_simp
      ring
    rw [heq] at h₁
    unfold stackPathBound
    nlinarith only [hsum, h₁, (mul_le_mul hc₄ hv (vecEuclideanNorm_nonneg _) (by norm_num)), hn, hr]

/-- Increasing the acceleration bound preserves a skeleton. -/
theorem skeleton_mono_bound {d : ℕ} {x v : ℝ → Vec d} {H K a b : ℝ}
    (hx : IsSkeleton x v H a b) (hHK : H ≤ K) : IsSkeleton x v K a b :=
  ⟨hx.1, hx.2.1, fun s hs t ht => (hx.2.2 s hs t ht).trans
    (mul_le_mul_of_nonneg_right hHK (abs_nonneg _))⟩

/-- The reference Hermite acceleration has exactly the source upper bound. -/
theorem reference_hermite_acceleration {d : ℕ} (m : ℕ) {T : ℝ}
    (hTlo : m + 1 ≤ T) (x0 v0 x1 v1 : Vec d)
    (hx : vecEuclideanNorm (x1 - x0 - T • v0) ≤ m + 5)
    (hv : vecEuclideanNorm (v1 - v0) ≤ 2) :
    6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 +
      4 * vecEuclideanNorm (v1 - v0) / T ≤ 6 * (m + 5) + 8 := by
  have hT : 1 ≤ T := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have he1 : 6 * vecEuclideanNorm (x1 - x0 - T • v0) / T ^ 2 ≤
      6 * (m + 5) := by
    apply (div_le_iff₀ (sq_pos_of_pos hT0)).mpr
    nlinarith
  have he2 : 4 * vecEuclideanNorm (v1 - v0) / T ≤ 8 := by
    apply (div_le_iff₀ hT0).mpr
    linarith
  linarith

/-- Every reference endpoint has an actual source Hermite/tangent path in the buffered box. -/
theorem exists_reference_corridor {d : ℕ} (m : ℕ) (S P : KineticPoint d)
    (hS : S ∈ closure (samplingCylinder d m))
    (hP : P ∈ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1) :
    ∃ x v : ℝ → Vec d,
      x (P.time - S.time) = P.position ∧ v (P.time - S.time) = P.velocity ∧
      (∀ s ≤ 0, x s = S.position + s • S.velocity ∧ v s = S.velocity) ∧
      Continuous v ∧ (∀ s, HasDerivAt x (v s) s) ∧
      (∀ s t, vecEuclideanNorm (v s - v t) ≤
        (6 * ((m : ℝ) + 5) + 8) * |s - t|) ∧
      corridor S.time (-1) (P.time - S.time) 1 1 x v ⊆
        referenceRegion d m (referenceBound m) := by
  obtain ⟨hTlo, hThi, hx, hv⟩ := reference_endpoint_bounds m S P hS hP
  obtain ⟨hstlo, _, hsx, hsv⟩ := sampling_closure_bounds d m S hS
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  let T := P.time - S.time
  have hT : 0 < T := by linarith only [hTlo, hm]
  let xh := hermitePosition T S.position S.velocity P.position P.velocity
  let vh := hermiteVelocity T S.position S.velocity P.position P.velocity
  let H := 6 * vecEuclideanNorm (P.position - S.position - T • S.velocity) / T ^ 2 +
    4 * vecEuclideanNorm (P.velocity - S.velocity) / T
  have hH : 0 ≤ H := by
    have hx0 := vecEuclideanNorm_nonneg (P.position - S.position - T • S.velocity)
    have hv0 := vecEuclideanNorm_nonneg (P.velocity - S.velocity)
    dsimp only [H]
    positivity
  have hsk : IsSkeleton xh vh H 0 T := hermite_isSkeleton hT _ _ _ _
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hleft (s : ℝ) (hs : s ≤ 0) : x s = S.position + s • S.velocity ∧
      v s = S.velocity := by
    constructor
    · dsimp only [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp only [xh, vh, hermitePosition_zero, hermiteVelocity_zero, sub_zero]
    · dsimp only [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  have hB : 0 ≤ stackPathBound m := by unfold stackPathBound; positivity
  have hbounds : ∀ s ∈ Icc (-1) T,
      vecEuclideanNorm (x s) ≤ (m : ℝ) + 4 + 8 * stackPathBound m ∧
        vecEuclideanNorm (v s) ≤ 1 + 2 * stackPathBound m := by
    intro s hs
    by_cases h : s ≤ 0
    · rw [(hleft s h).1, (hleft s h).2]
      have habs : |s| ≤ 1 := by rw [abs_of_nonpos h]; linarith only [hs.1]
      have hvbound := mul_le_mul habs hsv (vecEuclideanNorm_nonneg _) (by norm_num)
      have hb := vecEuclideanNorm_add_le S.position (s • S.velocity)
      rw [vecEuclideanNorm_smul] at hb
      constructor <;> linarith only [hb, hvbound, hsx, hsv, hm, hB]
    · have hs' : s ∈ Icc 0 T := ⟨(lt_of_not_ge h).le, hs.2⟩
      have hb := stack_hermite_bounds (by norm_num : (0 : ℝ) < 2) m
        (by norm_num; linarith only [hTlo, hm])
        (by norm_num; linarith only [hThi, hm])
        S.position S.velocity P.position P.velocity
        (by norm_num; linarith only [hx, hm]) (by exact hv) hs'
      norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num] at hb
      have hxs : x s = xh s := extendPosition_eq hT.le hsk hs'
      have hvs : v s = vh s := extendVelocity_eq vh hT.le hs'
      rw [hxs, hvs]
      have heq : xh s = S.position + s • S.velocity +
          (xh s - S.position - s • S.velocity) := by abel
      have hvq : vh s = S.velocity + (vh s - S.velocity) := by abel
      have hsbound := hs.2.trans hThi
      have hvnorm := mul_le_mul_of_nonneg_left hsv hs'.1
      have hxp := vecEuclideanNorm_add_le S.position (s • S.velocity)
      rw [vecEuclideanNorm_smul, abs_of_nonneg hs'.1] at hxp
      constructor
      · rw [heq]
        have he := vecEuclideanNorm_add_le (S.position + s • S.velocity)
          (xh s - S.position - s • S.velocity)
        linarith only [he, hxp, hvnorm, hsx, hsbound, hb.1]
      · rw [hvq]
        have he := vecEuclideanNorm_add_le S.velocity (vh s - S.velocity)
        linarith only [he, hsv, hb.2]
  refine ⟨x, v, ?_, ?_, hleft,
    continuous_extendVelocity hT.le hsk.1,
    hasDerivAt_extendPosition hT.le hsk, ?_, ?_⟩
  · dsimp only [x]
    rw [extendPosition_eq hT.le hsk (right_mem_Icc.mpr hT.le)]
    exact hermitePosition_end hT.ne' _ _ _ _
  · dsimp only [v]
    rw [extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
    exact hermiteVelocity_end hT.ne' _ _ _ _
  · intro s t
    exact (extendVelocity_lipschitz hT.le hH hsk s t).trans
      (mul_le_mul_of_nonneg_right
        (reference_hermite_acceleration m hTlo _ _ _ _ hx hv) (abs_nonneg _))
  · intro Q hQ
    have hb := hbounds (Q.time - S.time) hQ.1
    have hpt : P.time < 0 := hP.2.1
    have hxq : Q.position = (Q.position - x (Q.time - S.time)) +
        x (Q.time - S.time) := by abel
    have hvq : Q.velocity = (Q.velocity - v (Q.time - S.time)) +
        v (Q.time - S.time) := by abel
    refine ⟨by linarith only [hQ.1.1, hstlo],
      by linarith only [hQ.1.2, hpt], ?_, ?_⟩
    · rw [hxq]
      apply (vecEuclideanNorm_add_le _ _).trans_lt
      dsimp only [referenceBound]
      linarith only [hQ.2.1, hb.1, hB]
    · rw [hvq]
      apply (vecEuclideanNorm_add_le _ _).trans_lt
      dsimp only [referenceBound]
      linarith only [hQ.2.2, hb.2, hB, hm]

/-- The minimum duration and widths recover their physical values at every scale. -/
theorem macroscopic_propagation_scaling (m : ℕ) (r0 : ℝ) {scale : ℝ}
    (hscale : 0 < scale) :
    (r0 ^ 2 / (32 * (m + 3))) * ((m + 3) * scale ^ 2) =
        (r0 ^ 2 / 32) * scale ^ 2 ∧
      (macroscopicAcceleration m * Real.sqrt (m + 3)) /
        Real.sqrt ((m + 3) * scale ^ 2) = macroscopicAcceleration m / scale ∧
      (r0 ^ 3 / (1024 * ((m + 3) ^ (3 / 2 : ℝ)))) *
        ((m + 3) * scale ^ 2) ^ (3 / 2 : ℝ) = (r0 ^ 3 / 1024) * scale ^ 3 ∧
      (r0 / (16 * Real.sqrt (m + 3))) *
        Real.sqrt ((m + 3) * scale ^ 2) = (r0 / 16) * scale := by
  have hM : 0 < (m : ℝ) + 3 := by positivity
  have hsqrt : Real.sqrt ((m + 3) * scale ^ 2) =
      Real.sqrt (m + 3) * scale := by
    rw [Real.sqrt_mul hM.le, Real.sqrt_sq_eq_abs, abs_of_pos hscale]
  have hpow : ((m + 3) * scale ^ 2) ^ (3 / 2 : ℝ) =
      (m + 3) ^ (3 / 2 : ℝ) * scale ^ 3 := by
    rw [Real.mul_rpow hM.le (sq_nonneg scale), ← Real.rpow_natCast scale 2,
      ← Real.rpow_mul hscale.le]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · grind
  · rw [hpow]
    field_simp
  grind

end KineticAleksandrovChallenge
