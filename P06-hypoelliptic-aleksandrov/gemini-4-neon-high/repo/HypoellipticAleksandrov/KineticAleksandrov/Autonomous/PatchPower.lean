module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.CoreDominationLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ScalarBorelInnerErrorLimit
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.TerminalLevel
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import HypoellipticAleksandrov.KineticAleksandrov.Holder.OscillationContractionGeometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open PDE

variable (lam Lam : ℝ)

section
open HypoellipticAleksandrov Parabolic Set MeasureTheory Holder Holder.Growth
/-- The homogeneous solutions used for propagation live on the full positive-time slab. -/
def IsNonnegativeHomogeneousSolution {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)
    (u : Point → ℝ) : Prop :=
  (∃ M : ℝ, ∀ p, 0 < p.time → |u p| ≤ M) ∧
    (∀ p, 0 < p.time → 0 ≤ u p) ∧
    IsKineticC112On u {p | 0 < p.time} ∧
    (∀ p, 0 < p.time → autonomousScalarOperator A.a u p = 0)

/-- The later cylinder follows the same transport centre and doubles the radius. -/
def returnDoubleCenter (z : Point) (ell : ℝ) : Point :=
  ⟨z.time + 8 * ell ^ 2, z.position + (8 * ell ^ 2) • z.velocity, z.velocity⟩

/-- Smooth autonomous scalar coefficients satisfy the full ellipticity predicate. -/
theorem autonomous_fullElliptic {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) :
    FullElliptic lam Lam (autonomousCoefficient A.a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fullKineticCoefficientAt (autonomousCoefficient A.a)) := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      exact A.smooth.continuous.comp
        ((continuous_apply 0 |>.comp continuous_position).prodMk
          (continuous_apply 0 |>.comp continuous_velocity))
    exact hc.measurable
  · intro p
    exact autonomousCoefficient_symmetric A.a p.time p.position p.velocity
  · exact Filter.Eventually.of_forall fun p =>
      (autonomousCoefficient_bounds A p.time p.position p.velocity).1
  · exact Filter.Eventually.of_forall fun p =>
      (autonomousCoefficient_bounds A p.time p.position p.velocity).2

/-- The p-six hypothesis supplies admissibility on the positive-time slab. -/
theorem return_solution_admissible {lam Lam : ℝ}
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ (A : SmoothAutonomous lam Lam) (u : Point → ℝ),
      IsNonnegativeHomogeneousSolution A u →
      IsAdmissibleSolution (autonomousCoefficient A.a) {p | 0 < p.time} 6 C_A u := by
  obtain ⟨C_A, hC, h⟩ := hp6
  refine ⟨C_A, hC, ?_⟩
  intro A u hu
  exact h A _ (isOpen_lt continuous_const continuous_time) u hu.2.2.1
    (ae_restrict_of_forall_mem (measurableSet_lt measurable_const continuous_time.measurable)
      (fun p hp => hu.2.2.2 p hp))

/-- Each sufficiently small doubling loses the same factor, uniformly over its radius. -/
theorem return_patch_double (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (A : SmoothAutonomous lam Lam) (u : Point → ℝ),
      IsNonnegativeHomogeneousSolution A u → ∀ (z : Point) (ell k : ℝ),
      0 < ell → 12 * ell ^ 2 < z.time → 0 ≤ k →
      (∀ p ∈ backwardCylinder z ell, k ≤ u p) →
      ∀ p ∈ backwardCylinder (returnDoubleCenter z ell) (2 * ell), c * k ≤ u p := by
  obtain ⟨c, hc, hc1, hmacro⟩ := exists_physical_macroscopic_cap_constant
    1 (by omega) lam Lam hlam hLam 0 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨C_A, _hC, hadm⟩ := return_solution_admissible hp6
  refine ⟨c, hc, hc1, ?_⟩
  intro A u hu z ell k hell htime hk hpatch p hp
  let z' := returnDoubleCenter z ell
  have hscale : 0 < 2 * ell := by positivity
  have hcenter : kineticAffine z' (2 * ell) (samplingCenter 1 0) = z := by
    ext i <;> simp [z', returnDoubleCenter, kineticAffine, samplingCenter] <;> ring
  have hregion : closure (kineticAffine z' (2 * ell) ''
      referenceRegion 1 0 (referenceBound 0)) ⊆ {p | 0 < p.time} := by
    have hclosed : IsClosed {p : Point | z.time - 12 * ell ^ 2 ≤ p.time} :=
      isClosed_le continuous_const continuous_time
    have hsub : kineticAffine z' (2 * ell) '' referenceRegion 1 0 (referenceBound 0) ⊆
        {p : Point | z.time - 12 * ell ^ 2 ≤ p.time} := by
      rintro _ ⟨q, hq, rfl⟩
      have ht : -5 < q.time := by simpa only [Nat.cast_zero, zero_add] using hq.1
      change z.time - 12 * ell ^ 2 ≤ z.time + 8 * ell ^ 2 + (2 * ell) ^ 2 * q.time
      nlinarith [sq_nonneg ell]
    intro q hq
    have hq' := closure_minimal hsub hclosed hq
    change z.time - 12 * ell ^ 2 ≤ q.time at hq'
    change 0 < q.time
    linarith
  apply hmacro 6 C_A (by norm_num) _ (autonomous_fullElliptic A) z' (2 * ell) hscale
    _ (isOpen_lt continuous_const continuous_time) hregion u
    (fun q hq => hu.2.1 q hq) (hadm A u hu).1 z ell k hell (by linarith)
    (by rw [hcenter]; exact backwardCylinder_radius_mono z hell (by linarith)) hk
    (fun q hq => hpatch q ?_) p hp
  rcases hq with ⟨q, hq, rfl⟩
  exact (kineticAffine_mem_cylinder z q hell).mpr
    ((cap_subset_closedCap 1).trans (closedCap_subset_unitCylinder 1) hq)
end

section
open HypoellipticAleksandrov Parabolic Set Holder Holder.Growth
/-- A fixed positive patch reaches every endpoint with the indicated bounded displacement.
The displacement is measured relative to the initial transport velocity. -/
theorem return_fixed_patch_path (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1 / 8) :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : SmoothAutonomous lam Lam) (u : Point → ℝ),
      IsNonnegativeHomogeneousSolution A u → ∀ (z P : Point) (k : ℝ),
      1 / 2 ≤ z.time → 1 / 2 ≤ P.time - z.time → P.time - z.time ≤ 3 →
      vecEuclideanNorm (P.position - z.position -
        (P.time - z.time) • z.velocity) ≤ 12 →
      vecEuclideanNorm (P.velocity - z.velocity) ≤ 4 →
      0 ≤ k → (∀ q ∈ backwardCylinder z r, k ≤ u q) → c * k ≤ u P := by
  obtain ⟨c, hc, _hc1, hprop⟩ := propagation 1 (by omega) lam Lam hlam hLam
    1000 (r ^ 3 / 2) (r / 2) (r ^ 2 / 8) 4
    (by norm_num) (by positivity) (by positivity) (by positivity)
    (by nlinarith [sq_nonneg r])
  obtain ⟨C_A, _hC, hadm⟩ := return_solution_admissible hp6
  refine ⟨c, hc, ?_⟩
  intro A u hu z P k hzt hgap hgap1 hx hv hk hpatch
  let a := r ^ 2 / 8
  let tminus := z.time - a
  let T := P.time - tminus
  let x0 := z.position - a • z.velocity
  let xh := hermitePosition T x0 z.velocity P.position P.velocity
  let vh := hermiteVelocity T x0 z.velocity P.position P.velocity
  have hr2 : r ^ 2 ≤ 1 / 64 := by nlinarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hT : 0 < T := by dsimp [T, tminus]; linarith
  have hTlo : 1 / 2 ≤ T := by dsimp [T, tminus]; linarith
  have hThi : T ≤ 4 := by dsimp [T, tminus, a]; linarith
  have hres : P.position - x0 - T • z.velocity =
      P.position - z.position - (P.time - z.time) • z.velocity := by
    dsimp [x0, T, tminus]
    module
  have hacc : 6 * vecEuclideanNorm (P.position - x0 - T • z.velocity) / T ^ 2 +
      4 * vecEuclideanNorm (P.velocity - z.velocity) / T ≤ 1000 := by
    rw [hres]
    have h₁ : 6 * vecEuclideanNorm
        (P.position - z.position - (P.time - z.time) • z.velocity) / T ^ 2 ≤ 288 := by
      apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
      nlinarith
    have h₂ : 4 * vecEuclideanNorm (P.velocity - z.velocity) / T ≤ 32 := by
      apply (div_le_iff₀ hT).mpr
      nlinarith
    linarith
  have hs := hermite_isSkeleton hT x0 z.velocity P.position P.velocity
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hacc0 : 0 ≤ 6 * vecEuclideanNorm (P.position - x0 - T • z.velocity) / T ^ 2 +
      4 * vecEuclideanNorm (P.velocity - z.velocity) / T :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (vecEuclideanNorm_nonneg _))
      (sq_nonneg T))
      (div_nonneg (mul_nonneg (by norm_num) (vecEuclideanNorm_nonneg _)) hT.le)
  have hsk : IsSkeleton x v 1000 (-a) T := by
    apply skeleton_mono_bound (extendPosition_isSkeleton hT.le hacc0 hs (-a) T)
    exact hacc
  have hleft (s : ℝ) (hs : s ≤ 0) : x s = x0 + s • z.velocity ∧ v s = z.velocity := by
    constructor
    · dsimp only [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp only [xh, vh, hermitePosition_zero, hermiteVelocity_zero, sub_zero]
    · dsimp only [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  have hxend : x T = P.position := by
    rw [show x T = xh T from extendPosition_eq hT.le hs (right_mem_Icc.mpr hT.le)]
    exact hermitePosition_end hT.ne' _ _ _ _
  have hvend : v T = P.velocity := by
    rw [show v T = vh T from extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
    exact hermiteVelocity_end hT.ne' _ _ _ _
  have htube : corridor tminus (-a) T (r ^ 3 / 2) (r / 2) x v ⊆
      {q | 0 < q.time} := by
    intro q hq
    change 0 < q.time
    have hqt := hq.1.1
    dsimp [tminus, a] at hqt
    linarith
  apply hprop 6 C_A (by norm_num) _ (autonomous_fullElliptic A)
    _ (isOpen_lt continuous_const continuous_time) tminus P
    (by change 0 < P.time; linarith) (by dsimp [T, tminus]; linarith) hThi
    x v hsk hxend hvend htube k hk u (fun q hq => hu.2.1 q hq) (hadm A u hu).1
  intro q hq hqt
  change q.time - tminus ∈ Icc (-a) T ∧
    vecEuclideanNorm (q.position - x (q.time - tminus)) ≤ r ^ 3 / 2 ∧
    vecEuclideanNorm (q.velocity - v (q.time - tminus)) ≤ r / 2 at hq
  have hs0 := sub_nonpos.mpr hqt
  obtain ⟨hxq, hvq⟩ := hleft (q.time - tminus) hs0
  apply hpatch q
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := hq.1.1
    dsimp [tminus, a] at ht
    nlinarith [sq_pos_of_pos hr]
  · dsimp [tminus] at hqt
    linarith
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr
    rw [hvq] at hq
    exact hq.2.2.trans_lt (by linarith)
  · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mpr
    simp only [sub_zero]
    have he : relativePosition z q = q.position - x (q.time - tminus) := by
      rw [hxq]
      dsimp [relativePosition, x0, tminus]
      module
    rw [he]
    exact hq.2.1.trans_lt (by nlinarith [pow_pos hr 3])
end

section
open HypoellipticAleksandrov Parabolic Set
/-- The radius after `n` doublings. -/
def returnExpandedRadius (ell : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * ell

/-- The transported centre after `n` doublings, with the geometric time sum evaluated. -/
def returnExpandedCenter (z : Point) (ell : ℝ) (n : ℕ) : Point :=
  let dt := (8 / 3 : ℝ) * ((returnExpandedRadius ell n) ^ 2 - ell ^ 2)
  ⟨z.time + dt, z.position + dt • z.velocity, z.velocity⟩

/-- Radius doubling is multiplication by two. -/
theorem returnExpandedRadius_succ (ell : ℝ) (n : ℕ) :
    returnExpandedRadius ell (n + 1) = 2 * returnExpandedRadius ell n := by
  simp only [returnExpandedRadius, pow_succ]
  ring

/-- The explicit geometric sum agrees with the one-step transported centre. -/
theorem returnExpandedCenter_succ (z : Point) (ell : ℝ) (n : ℕ) :
    returnExpandedCenter z ell (n + 1) =
      returnDoubleCenter (returnExpandedCenter z ell n) (returnExpandedRadius ell n) := by
  rw [returnExpandedCenter, returnExpandedRadius_succ]
  ext i <;> simp only [returnExpandedCenter, returnDoubleCenter,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The expanded radius never decreases. -/
theorem returnExpandedRadius_mono {ell : ℝ} (hell : 0 ≤ ell) {m n : ℕ} (hmn : m ≤ n) :
    returnExpandedRadius ell m ≤ returnExpandedRadius ell n := by
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hell

/-- All intermediate centres stay later than the initial centre. -/
theorem returnExpandedCenter_time_ge (z : Point) {ell : ℝ} (hell : 0 ≤ ell) (n : ℕ) :
    z.time ≤ (returnExpandedCenter z ell n).time := by
  have h := returnExpandedRadius_mono hell (Nat.zero_le n)
  rw [show returnExpandedRadius ell 0 = ell by simp [returnExpandedRadius]] at h
  have hsq := pow_le_pow_left₀ hell h 2
  dsimp only [returnExpandedCenter]
  linarith

/-- The same coefficient-independent loss can be iterated as long as the radius stays small. -/
theorem return_patch_doublings (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (A : SmoothAutonomous lam Lam) (u : Point → ℝ),
      IsNonnegativeHomogeneousSolution A u → ∀ (z : Point) (ell k : ℝ) (N : ℕ),
      0 < ell → 1 / 2 ≤ z.time → returnExpandedRadius ell N ≤ 1 / 64 → 0 ≤ k →
      (∀ p ∈ backwardCylinder z ell, k ≤ u p) →
      ∀ p ∈ backwardCylinder (returnExpandedCenter z ell N) (returnExpandedRadius ell N),
        c ^ N * k ≤ u p := by
  obtain ⟨c, hc, hc1, hd⟩ := return_patch_double lam Lam hlam hLam hp6
  refine ⟨c, hc, hc1, ?_⟩
  intro A u hu z ell k N hell hzt hrad hk hpatch
  have hrpos (n : ℕ) : 0 < returnExpandedRadius ell n := by
    dsimp only [returnExpandedRadius]
    positivity
  have hi : ∀ n, n ≤ N →
      ∀ p ∈ backwardCylinder (returnExpandedCenter z ell n) (returnExpandedRadius ell n),
        c ^ n * k ≤ u p := by
    intro n
    induction n with
    | zero =>
      intro _ p hp
      simpa only [returnExpandedCenter, returnExpandedRadius, pow_zero, one_mul,
        sub_self, mul_zero, add_zero, zero_smul] using hpatch p (by simpa only
          [returnExpandedCenter, returnExpandedRadius, pow_zero, one_mul, sub_self,
            mul_zero, add_zero, zero_smul] using hp)
    | succ n ih =>
      intro hn p hp
      have hnN : n ≤ N := by omega
      have hsmall :=
        (returnExpandedRadius_mono hell.le hnN).trans hrad
      have ht := returnExpandedCenter_time_ge z hell.le n
      have htime : 12 * (returnExpandedRadius ell n) ^ 2 <
          (returnExpandedCenter z ell n).time := by
        have hnn := (hrpos n).le
        nlinarith
      rw [returnExpandedCenter_succ, returnExpandedRadius_succ] at hp
      have h := hd A u hu (returnExpandedCenter z ell n) (returnExpandedRadius ell n)
        (c ^ n * k) (hrpos n) htime (mul_nonneg (pow_nonneg hc.le n) hk)
        (ih hnN) p hp
      simpa only [pow_succ', mul_assoc] using h
  exact hi N le_rfl
end

/-- A fixed contraction dominates a sufficiently large integer power of one half. -/
theorem return_loss_exponent {c : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, 0 < m ∧ (1 / 2 : ℝ) ^ m ≤ c := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n + 1, by omega, ?_⟩
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

/-- Stop doubling at a radius between the fixed cutoff and twice that cutoff. -/
theorem return_doubling_cutoff (r ell : ℝ) (_hr : 0 < r) (hell : 0 < ell)
    (hsmall : ell ≤ r) :
    ∃ N : ℕ, r ≤ returnExpandedRadius ell N ∧ returnExpandedRadius ell N ≤ 2 * r := by
  obtain ⟨n, hn, hn1⟩ := exists_nat_pow_near
    ((one_le_div hell).mpr hsmall) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · dsimp [returnExpandedRadius]
    exact ((div_lt_iff₀ hell).mp hn1).le
  · have hh := (le_div_iff₀ hell).mp hn
    dsimp [returnExpandedRadius]
    rw [pow_succ]
    nlinarith

/-- The power loss is bounded by the accumulated uniform contractions. -/
theorem return_loss_power {c ell : ℝ} {m N : ℕ}
    (_hc : 0 ≤ c) (hell : 0 ≤ ell) (hbase : (1 / 2 : ℝ) ^ m ≤ c)
    (hrad : returnExpandedRadius ell N ≤ 1) : ell ^ m ≤ c ^ N := by
  have hR : 0 ≤ returnExpandedRadius ell N := by
    dsimp [returnExpandedRadius]
    positivity
  have hpow : (returnExpandedRadius ell N) ^ m ≤ 1 :=
    pow_le_one₀ hR hrad
  have hcoeff : ((1 / 2 : ℝ) ^ m) ^ N ≤ c ^ N :=
    pow_le_pow_left₀ (pow_nonneg (by norm_num) m) hbase N
  have he : ((1 / 2 : ℝ) ^ m) ^ N * (returnExpandedRadius ell N) ^ m = ell ^ m := by
    dsimp [returnExpandedRadius]
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m N]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hpow (pow_nonneg (pow_nonneg (by norm_num) m) N)).trans
    (by simpa only [mul_one] using hcoeff)

section
open HypoellipticAleksandrov Parabolic Set Holder
/-- The fixed compact reference box around time one. -/
def returnReferenceRegion : Set Point :=
  {z | z.time ∈ Icc (15 / 16) (17 / 16) ∧
    vecEuclideanNorm z.position ≤ 1 / 8 ∧ vecEuclideanNorm z.velocity ≤ 2}

/-- The fixed compact future box, separated from the reference box in time. -/
def returnFutureRegion : Set Point :=
  {z | z.time ∈ Icc 2 3 ∧
    vecEuclideanNorm z.position ≤ 1 / 8 ∧ vecEuclideanNorm z.velocity ≤ 2}

private theorem norm_sub_le (x y : Vec 1) :
    vecEuclideanNorm (x - y) ≤ vecEuclideanNorm x + vecEuclideanNorm y := by
  simpa only [sub_eq_add_neg, vecEuclideanNorm_neg] using
    vecEuclideanNorm_add_le x (-y)

/-- A positive neighbourhood reaches the later reference box with only a power loss. -/
theorem return_patch_power (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ beta c₀ : ℝ, 0 < beta ∧ 0 < c₀ ∧
      ∀ (A : SmoothAutonomous lam Lam) (u : Point → ℝ),
      IsNonnegativeHomogeneousSolution A u → ∀ (ell k : ℝ) (z zStar : Point),
      0 < ell → ell ≤ 1 → 0 ≤ k → z ∈ returnReferenceRegion →
      zStar ∈ returnFutureRegion → (∀ p ∈ backwardCylinder z ell, k ≤ u p) →
      c₀ * ell ^ beta * k ≤ u zStar := by
  obtain ⟨c, hc, hc1, hd⟩ := return_patch_doublings lam Lam hlam hLam hp6
  obtain ⟨m, hm, hmloss⟩ := return_loss_exponent hc
  obtain ⟨cf, hcf, hf⟩ := return_fixed_patch_path lam Lam hlam hLam hp6
    (1 / 128) (by norm_num) (by norm_num)
  refine ⟨(m : ℝ), cf * (1 / 128 : ℝ) ^ m, by exact_mod_cast hm, by positivity, ?_⟩
  intro A u hu ell k z zStar hell hell1 hk hz hstar hpatch
  let e := min ell (1 / 128 : ℝ)
  have he : 0 < e := lt_min hell (by norm_num)
  have heell : e ≤ ell := min_le_left _ _
  have hecut : e ≤ 1 / 128 := min_le_right _ _
  have hebase : (1 / 128 : ℝ) * ell ≤ e := by
    apply le_min
    · linarith
    · linarith
  obtain ⟨N, hRlo, hRhi⟩ := return_doubling_cutoff (1 / 128) e (by norm_num) he hecut
  have hsmall : returnExpandedRadius e N ≤ 1 / 64 := by linarith
  have hinit : ∀ p ∈ backwardCylinder z e, k ≤ u p :=
    fun p hp => hpatch p (backwardCylinder_radius_mono z he heell hp)
  have hexpand := hd A u hu z e k N he (by linarith [hz.1.1]) hsmall hk hinit
  let zN := returnExpandedCenter z e N
  let dt := (8 / 3 : ℝ) * ((returnExpandedRadius e N) ^ 2 - e ^ 2)
  have hdt0 : 0 ≤ dt := by
    have hR := returnExpandedRadius_mono he.le (Nat.zero_le N)
    rw [show returnExpandedRadius e 0 = e by simp [returnExpandedRadius]] at hR
    have hs := pow_le_pow_left₀ he.le hR 2
    dsimp [dt]
    linarith
  have hdt1 : dt ≤ 1 / 128 := by
    have hRp : 0 ≤ returnExpandedRadius e N := by dsimp [returnExpandedRadius]; positivity
    dsimp [dt]
    nlinarith [sq_nonneg e]
  have htN : zN.time = z.time + dt := rfl
  have hxN : zN.position = z.position + dt • z.velocity := rfl
  have hvN : zN.velocity = z.velocity := rfl
  have hNlo : 1 / 2 ≤ zN.time := by rw [htN]; linarith [hz.1.1]
  have hgaplo : 1 / 2 ≤ zStar.time - zN.time := by
    rw [htN]
    linarith [hstar.1.1, hz.1.2]
  have hgaphi : zStar.time - zN.time ≤ 3 := by
    rw [htN]
    linarith [hstar.1.2, hz.1.1]
  have hxNb : vecEuclideanNorm zN.position ≤ 1 := by
    rw [hxN]
    have h := vecEuclideanNorm_add_le z.position (dt • z.velocity)
    rw [vecEuclideanNorm_smul, abs_of_nonneg hdt0] at h
    have hmul := mul_le_mul_of_nonneg_left hz.2.2 hdt0
    linarith [hz.2.1]
  have hvNb : vecEuclideanNorm zN.velocity ≤ 2 := by rw [hvN]; exact hz.2.2
  have hdisp : vecEuclideanNorm
      (zStar.position - zN.position - (zStar.time - zN.time) • zN.velocity) ≤ 12 := by
    have h₁ := norm_sub_le zStar.position zN.position
    have h₂ := norm_sub_le (zStar.position - zN.position)
      ((zStar.time - zN.time) • zN.velocity)
    rw [vecEuclideanNorm_smul, abs_of_nonneg (by linarith :
      0 ≤ zStar.time - zN.time)] at h₂
    have hm := mul_le_mul_of_nonneg_left hvNb (by linarith :
      0 ≤ zStar.time - zN.time)
    linarith [hstar.2.1]
  have hvel : vecEuclideanNorm (zStar.velocity - zN.velocity) ≤ 4 :=
    (norm_sub_le _ _).trans (by linarith [hstar.2.2])
  have hlast := hf A u hu zN zStar (c ^ N * k) hNlo hgaplo hgaphi hdisp hvel
    (mul_nonneg (pow_nonneg hc.le N) hk) (fun p hp => hexpand p
      (backwardCylinder_radius_mono zN (by norm_num) hRlo hp))
  have hpower : e ^ m ≤ c ^ N := return_loss_power hc.le he.le hmloss (by linarith)
  have hsmallpower : (1 / 128 : ℝ) ^ m * ell ^ m ≤ e ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hebase m
  have hcoeff := hsmallpower.trans hpower
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff hcf.le) hk
  rw [Real.rpow_natCast]
  simpa only [mul_assoc] using hfinal.trans (by simpa only [mul_assoc] using hlast)
end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
