module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.ClockCalculusAssembly
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.Assembly
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Growth.MacroscopicPropagationPhysical
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Full-coefficient smoothness, symmetry, and Loewner adapters -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous

open scoped MatrixOrder

/-- Swapping physical coordinates preserves smoothness for the evolution convention. -/
theorem evolutionCoefficient_smooth {lam Lam} (A : SmoothAutonomous lam Lam) :
    IsSmoothFullKineticCoefficient (evolutionCoefficient A.a) :=
      fun i j => A.smooth.comp
        (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.snd).prodMk
          ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst))

/-- A one-dimensional scalar coefficient is symmetric. -/
theorem autonomousCoefficient_symmetric a :
    IsSymmetricFullKineticCoefficient (autonomousCoefficient a) := by
  intro t x v
  rfl

/-- The evolution coefficient is symmetric too. -/
theorem evolutionCoefficient_symmetric a :
    IsSymmetricFullKineticCoefficient (evolutionCoefficient a) := by
  intro t y z
  rfl

private theorem scalar_matrix_le {a b : ℝ} (hab : a ≤ b) :
    Matrix.diagonal (fun _ => a) ≤ Matrix.diagonal (fun _ : Fin 1 => b) := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.mpr hab

section
variable (a : ℝ)

private theorem scalar_diagonal :
    Matrix.diagonal (fun _ : Fin 1 => a) = fun _ _ => a := by
  ext i j
  have hi := Fin.eq_zero i
  have hj := Fin.eq_zero j
  subst i
  subst j
  rfl

private theorem scalar_smul_identity :
    a • (1 : PDE.Mat 1) = fun _ _ => a := by
  ext i j
  have hi := Fin.eq_zero i
  have hj := Fin.eq_zero j
  subst i
  subst j
  simp

end

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam)

/-- Pointwise scalar ellipticity is exactly full-matrix Loewner ellipticity in dimension one. -/
theorem autonomousCoefficient_bounds :
    HasEverywhereLoewnerBounds lam Lam (autonomousCoefficient A.a) := by
  intro t x v
  simp [scalar_smul_identity]
  have heq : autonomousCoefficient A.a t x v =
      Matrix.diagonal (fun _ => A.a (x 0) (v 0)) :=
    (scalar_diagonal _).symm
  rw [← scalar_diagonal, ← scalar_diagonal, heq]
  exact ⟨scalar_matrix_le (A.bounds (x 0) (v 0)).1,
    scalar_matrix_le (A.bounds (x 0) (v 0)).2⟩

/-- The physical bounds survive the Section Two coordinate exchange. -/
theorem evolutionCoefficient_bounds :
    HasEverywhereLoewnerBounds lam Lam (evolutionCoefficient A.a) := by
  intro t y z
  simp [scalar_smul_identity]
  have heq : evolutionCoefficient A.a t y z =
      Matrix.diagonal (fun _ => A.a (z 0) (y 0)) :=
    (scalar_diagonal _).symm
  rw [← scalar_diagonal, ← scalar_diagonal, heq]
  exact ⟨scalar_matrix_le (A.bounds (z 0) (y 0)).1,
    scalar_matrix_le (A.bounds (z 0) (y 0)).2⟩

end

open HypoellipticAleksandrov Parabolic Set MeasureTheory Holder Holder.Growth

/-! # One radius doubling in the return-time propagation argument

The macroscopic propagation theorem supplies a uniform loss at each doubling.
-/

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
theorem autonomous_fullElliptic {lam Lam} (A : SmoothAutonomous lam Lam) :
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
theorem return_solution_admissible {lam Lam}
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ C_A, 0 < C_A ∧ ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u →
      IsAdmissibleSolution (autonomousCoefficient A.a) {p | 0 < p.time} 6 C_A u := by
  obtain ⟨C_A, hC, h⟩ := hp6
  refine ⟨C_A, hC, ?_⟩
  intro A u hu
  exact h A _ (isOpen_lt continuous_const continuous_time) u hu.2.2.1
    (ae_restrict_of_forall_mem (measurableSet_lt measurable_const continuous_time.measurable)
      hu.2.2.2)

/-! # Finite doubling iteration for a positive return patch -/

/-- The radius after `n` doublings. -/
def returnExpandedRadius (ell : ℝ) (n : ℕ) : ℝ := (2 : ℝ) ^ n * ell

/-- The transported centre after `n` doublings, with the geometric time sum evaluated. -/
def returnExpandedCenter (z : Point) (ell : ℝ) (n : ℕ) : Point :=
  let dt := (8 / 3 : ℝ) * ((returnExpandedRadius ell n) ^ 2 - ell ^ 2)
  ⟨z.time + dt, z.position + dt • z.velocity, z.velocity⟩

/-- Radius doubling is multiplication by two. -/
theorem returnExpandedRadius_succ ell n :
    returnExpandedRadius ell (n + 1) = 2 * returnExpandedRadius ell n := by
  simp [returnExpandedRadius]
  ring

/-- The explicit geometric sum agrees with the one-step transported centre. -/
theorem returnExpandedCenter_succ z ell n :
    returnExpandedCenter z ell (n + 1) =
      returnDoubleCenter (returnExpandedCenter z ell n) (returnExpandedRadius ell n) := by
  rw [returnExpandedCenter, returnExpandedRadius_succ]
  ext i <;> simp only [returnExpandedCenter, returnDoubleCenter,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The expanded radius never decreases. -/
theorem returnExpandedRadius_mono {ell} (hell : 0 ≤ ell) {m n} (hmn : m ≤ n) :
    returnExpandedRadius ell m ≤ returnExpandedRadius ell n := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hmn) hell

/-- The same coefficient-independent loss can be iterated as long as the radius stays small. -/
theorem return_patch_doublings lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ (z : Point) ell k N,
      0 < ell → 1 / 2 ≤ z.time → returnExpandedRadius ell N ≤ 1 / 64 → 0 ≤ k →
      (∀ p ∈ backwardCylinder z ell, k ≤ u p) →
      ∀ p ∈ backwardCylinder (returnExpandedCenter z ell N) (returnExpandedRadius ell N),
        c ^ N * k ≤ u p := by
  obtain ⟨c, hc, hc1, hmacro⟩ := exists_physical_macroscopic_cap_constant
    1 (by omega) lam Lam hlam hLam 0 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨C_A, _hC, hadm⟩ := return_solution_admissible hp6
  have hd : ∀ (A : SmoothAutonomous lam Lam) u, IsNonnegativeHomogeneousSolution A u → ∀ z ell k, 0 < ell → 12 * ell ^ 2 < z.time → 0 ≤ k → (∀ p ∈ backwardCylinder z ell, k ≤ u p) → ∀ p ∈ backwardCylinder (returnDoubleCenter z ell) (2 * ell), c * k ≤ u p := by
    intro A u hu z ell k hell htime hk hpatch p hp
    let z' := returnDoubleCenter z ell
    have hcenter : kineticAffine z' (2 * ell) (samplingCenter 1 0) = z := by
      ext i <;> simp [z', returnDoubleCenter, kineticAffine, samplingCenter] <;> ring
    apply hmacro 6 C_A (by norm_num) _ (autonomous_fullElliptic A) z' (2 * ell) (by positivity)
      _ (isOpen_lt continuous_const continuous_time) (by
        intro q hq
        have hq' := closure_minimal (by
          rintro _ ⟨q, hq, rfl⟩
          have ht := by simpa using hq.1
          change z.time - 12 * ell ^ 2 ≤ z.time + 8 * ell ^ 2 + (2 * ell) ^ 2 * q.time
          nlinarith [sq_nonneg ell]) (isClosed_le continuous_const continuous_time) hq
        change _ ≤ q.time at hq'
        change 0 < q.time
        linarith) u
      hu.2.1 (hadm A u hu).1 z ell k hell (by linarith)
      (by rw [hcenter]; exact backwardCylinder_radius_mono z hell (by linarith)) hk
      (fun q hq => hpatch q ?_) p hp
    rcases hq with ⟨q, hq, rfl⟩
    exact (kineticAffine_mem_cylinder z q hell).mpr
      ((cap_subset_closedCap 1).trans (closedCap_subset_unitCylinder 1) hq)
  refine ⟨c, hc, hc1, ?_⟩
  intro A u hu z ell k N hell hzt hrad hk hpatch
  have hrpos n : 0 < returnExpandedRadius ell n := by
    dsimp [returnExpandedRadius]
    positivity
  have hi : ∀ n, n ≤ N →
      ∀ p ∈ backwardCylinder (returnExpandedCenter z ell n) (returnExpandedRadius ell n),
        c ^ n * k ≤ u p := by
    intro n
    induction n with
    | zero =>
      intro _ p hp
      simpa using hpatch p (by simpa [returnExpandedCenter, returnExpandedRadius] using hp)
    | succ n ih =>
      intro hn p hp
      have hnN : n ≤ N := by omega
      have hsmall :=
        (returnExpandedRadius_mono hell.le hnN).trans hrad
      have ht : z.time ≤ (returnExpandedCenter z ell n).time := by
        have h := returnExpandedRadius_mono hell.le (Nat.zero_le n)
        rw [show returnExpandedRadius ell 0 = ell by simp [returnExpandedRadius]] at h
        have hsq := pow_le_pow_left₀ hell.le h 2
        dsimp [returnExpandedCenter]
        linarith
      rw [returnExpandedCenter_succ, returnExpandedRadius_succ] at hp
      have h := hd A u hu (returnExpandedCenter z ell n) (returnExpandedRadius ell n)
        (c ^ n * k) (hrpos n) (by
          have hnn := (hrpos n).le
          nlinarith) (mul_nonneg (pow_nonneg hc.le n) hk)
        (ih hnN) p hp
      simpa [pow_succ', mul_assoc] using h
  exact hi N le_rfl

/-! # Turning a finite number of uniform doubling losses into a power -/

/-! # The last fixed-width path in return-time propagation -/

/-- A fixed positive patch reaches every endpoint with the indicated bounded displacement.
The displacement is measured relative to the initial transport velocity. -/
theorem return_fixed_patch_path lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) r (hr : 0 < r) (hr1 : r ≤ 1 / 8) :
    ∃ c, 0 < c ∧ ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ (z P : Point) k,
      1 / 2 ≤ z.time → 1 / 2 ≤ P.time - z.time → P.time - z.time ≤ 3 →
      PDE.vecEuclideanNorm (P.position - z.position -
        (P.time - z.time) • z.velocity) ≤ 12 →
      PDE.vecEuclideanNorm (P.velocity - z.velocity) ≤ 4 →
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
  have ha : 0 < a := by positivity
  have hT : 0 < T := by linarith
  have hTlo : 1 / 2 ≤ T := by linarith
  have hres : P.position - x0 - T • z.velocity =
      P.position - z.position - (P.time - z.time) • z.velocity := by
    module
  have hacc : 6 * PDE.vecEuclideanNorm (P.position - x0 - T • z.velocity) / T ^ 2 +
      4 * PDE.vecEuclideanNorm (P.velocity - z.velocity) / T ≤ 1000 := by
    rw [hres]
    have h₁ : 6 * PDE.vecEuclideanNorm
        (P.position - z.position - (P.time - z.time) • z.velocity) / T ^ 2 ≤ 288 := by
      apply (div_le_iff₀ (sq_pos_of_pos hT)).mpr
      nlinarith
    have h₂ : 4 * PDE.vecEuclideanNorm (P.velocity - z.velocity) / T ≤ 32 := by
      apply (div_le_iff₀ hT).mpr
      nlinarith
    linarith
  have hs := hermite_isSkeleton hT x0 z.velocity P.position P.velocity
  let x := extendPosition xh vh 0 T hT.le
  let v := extendVelocity vh 0 T hT.le
  have hleft s (hs : s ≤ 0) : x s = x0 + s • z.velocity ∧ v s = z.velocity := by
    constructor
    · dsimp [x]
      rw [extendPosition_left xh vh hT.le hs]
      simp [xh, vh, hermitePosition_zero, hermiteVelocity_zero]
    · dsimp [v, extendVelocity]
      rw [projIcc_of_le_left hT.le hs]
      exact hermiteVelocity_zero _ _ _ _ _
  apply hprop 6 C_A (by norm_num) _ (autonomous_fullElliptic A)
    _ (isOpen_lt continuous_const continuous_time) tminus P
    (by change 0 < P.time; linarith) (by linarith) (by dsimp [T, tminus, a]; linarith)
    x v (by
      apply skeleton_mono_bound (extendPosition_isSkeleton hT.le
        (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (PDE.vecEuclideanNorm_nonneg _))
          (sq_nonneg T))
          (div_nonneg (mul_nonneg (by norm_num) (PDE.vecEuclideanNorm_nonneg _)) hT.le)) hs (-a) T)
      exact hacc) (by
      rw [show x T = xh T from extendPosition_eq hT.le hs (right_mem_Icc.mpr hT.le)]
      exact hermitePosition_end hT.ne' _ _ _ _) (by
      rw [show v T = vh T from extendVelocity_eq vh hT.le (right_mem_Icc.mpr hT.le)]
      exact hermiteVelocity_end hT.ne' _ _ _ _) (by
      intro q hq
      change 0 < q.time
      have hqt := hq.1.1
      dsimp [tminus, a] at hqt
      linarith) k hk u hu.2.1 (hadm A u hu).1
  intro q hq hqt
  change q.time - tminus ∈ Icc (-a) T ∧
    _ at hq
  obtain ⟨hxq, hvq⟩ := hleft (q.time - tminus) (sub_nonpos.mpr hqt)
  apply hpatch q
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := hq.1.1
    dsimp [tminus, a] at ht
    nlinarith [sq_pos_of_pos hr]
  · linarith
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hr).mpr
    rw [hvq] at hq
    exact hq.2.2.trans_lt (by linarith)
  · apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (pow_pos hr 3)).mpr
    simp [sub_zero]
    have he : relativePosition z q = q.position - x (q.time - tminus) := by
      rw [hxq]
      dsimp [relativePosition, x0, tminus]
      module
    rw [he]
    exact hq.2.1.trans_lt (by nlinarith [pow_pos hr 3])

/-! # Power-loss propagation of a positive return patch

The reference and future boxes are concrete and have a fixed positive time separation.
-/

/-- The fixed compact reference box around time one. -/
def returnReferenceRegion : Set Point :=
  {z | z.time ∈ Icc (15 / 16) (17 / 16) ∧
    PDE.vecEuclideanNorm z.position ≤ 1 / 8 ∧ PDE.vecEuclideanNorm z.velocity ≤ 2}

/-- The fixed compact future box, separated from the reference box in time. -/
def returnFutureRegion : Set Point :=
  {z | z.time ∈ Icc 2 3 ∧
    PDE.vecEuclideanNorm z.position ≤ 1 / 8 ∧ PDE.vecEuclideanNorm z.velocity ≤ 2}

private theorem norm_sub_le (x y : PDE.Vec 1) :
    PDE.vecEuclideanNorm (x - y) ≤ PDE.vecEuclideanNorm x + PDE.vecEuclideanNorm y := by
  simpa [sub_eq_add_neg, PDE.vecEuclideanNorm_neg] using
    PDE.vecEuclideanNorm_add_le x (-y)

/-- A positive neighbourhood reaches the later reference box with only a power loss. -/
theorem return_patch_power lam Lam (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hp6 : SmoothAutonomousP6Statement lam Lam) :
    ∃ beta c₀ : ℝ, 0 < beta ∧ 0 < c₀ ∧
      ∀ (A : SmoothAutonomous lam Lam) u,
      IsNonnegativeHomogeneousSolution A u → ∀ ell k z zStar,
      0 < ell → ell ≤ 1 → 0 ≤ k → z ∈ returnReferenceRegion →
      zStar ∈ returnFutureRegion → (∀ p ∈ backwardCylinder z ell, k ≤ u p) →
      c₀ * ell ^ beta * k ≤ u zStar := by
  obtain ⟨c, hc, hc1, hd⟩ := return_patch_doublings lam Lam hlam hLam hp6
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (1 / 2 : ℝ) < 1)
  let m := n + 1
  have hm : 0 < m := by omega
  have hmloss : (1 / 2 : ℝ) ^ m ≤ c := by
    rw [pow_succ]
    linarith
  obtain ⟨cf, hcf, hf⟩ := return_fixed_patch_path lam Lam hlam hLam hp6
    (1 / 128) (by norm_num) (by norm_num)
  refine ⟨(m : ℝ), cf * (1 / 128 : ℝ) ^ m, by exact_mod_cast hm, by positivity, ?_⟩
  intro A u hu ell k z zStar hell hell1 hk hz hstar hpatch
  let e := min ell (1 / 128 : ℝ)
  have he : 0 < e := lt_min hell (by norm_num)
  have hecut : e ≤ 1 / 128 := min_le_right _ _
  obtain ⟨n, hn, hn1⟩ := exists_nat_pow_near
    ((one_le_div he).mpr hecut) (by norm_num : (1 : ℝ) < 2)
  let N := n + 1
  have hRlo := ((div_lt_iff₀ he).mp hn1).le
  have hRhi : returnExpandedRadius e N ≤ 2 * (1 / 128) := by
    have hh := (le_div_iff₀ he).mp hn
    dsimp [returnExpandedRadius]
    rw [pow_succ]
    nlinarith
  have hexpand := hd A u hu z e k N he (by linarith [hz.1.1]) (by linarith) hk
    (fun p hp => hpatch p (backwardCylinder_radius_mono z he (min_le_left _ _) hp))
  let zN := returnExpandedCenter z e N
  let dt := (8 / 3 : ℝ) * ((returnExpandedRadius e N) ^ 2 - e ^ 2)
  have hdt0 : 0 ≤ dt := by
    have hR := returnExpandedRadius_mono he.le (Nat.zero_le N)
    rw [show returnExpandedRadius e 0 = e by simp [returnExpandedRadius]] at hR
    have hs := pow_le_pow_left₀ he.le hR 2
    positivity
  have hdt1 : dt ≤ 1 / 128 := by
    have hRp : 0 ≤ returnExpandedRadius e N := by positivity
    dsimp [dt]
    nlinarith [sq_nonneg e]
  have htN : zN.time = z.time + dt := rfl
  have hxN : zN.position = z.position + dt • z.velocity := rfl
  have hvN : zN.velocity = z.velocity := rfl
  have hNlo : 1 / 2 ≤ zN.time := by linarith [hz.1.1]
  have hgaplo : 1 / 2 ≤ zStar.time - zN.time := by
    rw [htN]
    linarith [hstar.1.1, hz.1.2]
  have hgaphi : zStar.time - zN.time ≤ 3 := by
    rw [htN]
    linarith [hstar.1.2, hz.1.1]
  have hxNb : PDE.vecEuclideanNorm zN.position ≤ 1 := by
    rw [hxN]
    have h := PDE.vecEuclideanNorm_add_le z.position (dt • z.velocity)
    rw [PDE.vecEuclideanNorm_smul, abs_of_nonneg hdt0] at h
    have hmul := mul_le_mul_of_nonneg_left hz.2.2 hdt0
    linarith [hz.2.1]
  have hvNb : PDE.vecEuclideanNorm zN.velocity ≤ 2 := hz.2.2
  have hdisp : PDE.vecEuclideanNorm
      (zStar.position - zN.position - (zStar.time - zN.time) • zN.velocity) ≤ 12 := by
    have h₁ := norm_sub_le zStar.position zN.position
    have h₂ := norm_sub_le (zStar.position - zN.position)
      ((zStar.time - zN.time) • zN.velocity)
    rw [PDE.vecEuclideanNorm_smul, abs_of_nonneg (by linarith :
      0 ≤ zStar.time - zN.time)] at h₂
    have hm := mul_le_mul_of_nonneg_left hvNb (by linarith :
      0 ≤ zStar.time - zN.time)
    linarith [hstar.2.1]
  have hvel : PDE.vecEuclideanNorm (zStar.velocity - zN.velocity) ≤ 4 :=
    (norm_sub_le _ _).trans (by linarith [hstar.2.2])
  have hlast := hf A u hu zN zStar (c ^ N * k) hNlo hgaplo hgaphi hdisp hvel
    (mul_nonneg (pow_nonneg hc.le N) hk) (fun p hp => hexpand p
      (backwardCylinder_radius_mono zN (by norm_num) hRlo hp))
  have hsmallpower : (1 / 128 : ℝ) ^ m * ell ^ m ≤ e ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by
      apply le_min
      · linarith
      · linarith) m
  rw [Real.rpow_natCast]
  simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsmallpower.trans (show e ^ m ≤ c ^ N from by
        have hrad : returnExpandedRadius e N ≤ 1 := (by linarith)
        have he : ((1 / 2 : ℝ) ^ m) ^ N * (returnExpandedRadius e N) ^ m = e ^ m := by
          dsimp [returnExpandedRadius]
          rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m N]
          simp
        rw [← he]
        exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by
          dsimp [returnExpandedRadius]
          positivity) hrad) (pow_nonneg (pow_nonneg (by norm_num) m) N)).trans
          (by simpa using (pow_le_pow_left₀ (pow_nonneg (by norm_num) m) hmloss N)))) hcf.le) hk).trans (by simpa only [mul_assoc] using hlast)

open Filter
open scoped Topology

/-! # Literal cutoff construction for the clock coefficient extensions

The cutoff has inner radius `3/4` and outer radius `7/8`, so its support stays
strictly inside the source coefficient region `|y| < 1`.
-/

/-- A fixed genuine smooth cutoff with the required normalized radii. -/
def clockCutoff : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 7 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The cutoff equals one throughout the normalized active interval. -/
theorem clockCutoff_eq_one {y} (hy : |y| ≤ 3 / 4) : clockCutoff y = 1 := by
  apply clockCutoff.one_of_mem_closedBall
  simpa [clockCutoff] using hy

/-- Away from the cutoff region it vanishes on a neighborhood, not just at one point. -/
theorem clockCutoff_eventually_zero {y} (hy : ¬ |y| < 1) :
    ∀ᶠ t in 𝓝 y, clockCutoff t = 0 := by
  have hh : (7 / 8) < |y| := by linarith only [not_lt.mp hy]
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hh] with t ht
  apply clockCutoff.zero_of_le_dist
  simpa [clockCutoff] using ht.le

/-- The exact convex diffusion extension from the source proof. -/
def Clock.extendedDiffusion (c : Clock) (lam : ℝ) (a : ℝ → ℝ → ℝ)
    (e : Point) (s y : ℝ) : ℝ :=
  clockCutoff y * c.diffusion a e s y + (1 - clockCutoff y) * lam

/-- The exact convex derivative to be integrated for the transport extension. -/
def Clock.extendedDriftDerivative (c : Clock) (y : ℝ) : ℝ :=
  clockCutoff y * (c.vbar ^ 2 / (c.vbar + c.r * y) ^ 2) + 1 - clockCutoff y

/-- The exact integral transport extension, normalized to vanish at zero. -/
def Clock.extendedDrift (c : Clock) (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, c.extendedDriftDerivative t

/-- The extended drift derivative is globally smooth. -/
theorem Clock.extendedDriftDerivative_smooth (c : Clock) :
    ContDiff ℝ (⊤ : ℕ∞) c.extendedDriftDerivative := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : |y| < 1
  · exact ((clockCutoff.contDiffAt.mul (contDiffAt_const.div
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).pow 2)
      (pow_ne_zero _ (c.normalized_ne_zero hy)))).add contDiffAt_const).sub clockCutoff.contDiffAt
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [clockCutoff_eventually_zero hy] with t ht
    simp [Clock.extendedDriftDerivative, ht, zero_mul, zero_add, sub_zero]

/-- The global diffusion bounds depend only on the original ellipticity constants. -/
theorem Clock.extendedDiffusion_bounds {lam Lam} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) (c : Clock) (A : SmoothAutonomous lam Lam)
    e s y :
    3 * lam / 5 ≤ c.extendedDiffusion lam A.a e s y ∧
      c.extendedDiffusion lam A.a e s y ≤ 3 * Lam := by
  by_cases hy : |y| < 1
  · have hb : 3 * lam / 5 ≤ c.diffusion A.a e s y ∧ c.diffusion A.a e s y ≤ 3 * Lam := by
      have hv := abs_pos.mpr c.nonzero
      have hd := abs_pos.mpr (c.normalized_ne_zero hy)
      have hb := c.normalized_abs_bounds hy
      have ha := A.bounds (e.position 0 + c.vbar * c.r ^ 2 * s) (c.vbar + c.r * y)
      change 3 * lam / 5 ≤ _ / _ ∧ _ / _ ≤ 3 * Lam
      constructor
      · rw [le_div_iff₀ hd]
        nlinarith only [mul_le_mul_of_nonneg_left hb.2 hlam.le, mul_le_mul_of_nonneg_left ha.1 hv.le]
      · rw [div_le_iff₀ hd]
        nlinarith only [mul_le_mul_of_nonneg_left hb.1 (hlam.trans_le hLam).le, mul_le_mul_of_nonneg_left ha.2 hv.le]
    have ht0 : 0 ≤ clockCutoff y := clockCutoff.nonneg
    have ht1 : clockCutoff y ≤ 1 := clockCutoff.le_one
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr hb.1)
    have h2 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by
      linarith only [hlam] : 3 * lam / 5 ≤ lam))
    have h3 := mul_nonneg ht0 (sub_nonneg.mpr hb.2)
    have h4 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (by linarith : lam ≤ 3 * Lam))
    simp [Clock.extendedDiffusion]
    constructor <;> nlinarith only [h1, h2, h3, h4]
  · have ht : clockCutoff y = 0 := by
      apply clockCutoff.zero_of_le_dist
      have hh : (7 / 8) ≤ |y| := by linarith only [not_lt.mp hy]
      simpa [clockCutoff] using hh
    simp [Clock.extendedDiffusion, ht, zero_mul, sub_zero, one_mul, zero_add]
    constructor <;> linarith only [hlam, hLam]

section
variable (c : Clock)

/-- The integrated extension has exactly the constructed derivative at every point. -/
theorem Clock.hasDerivAt_extendedDrift y :
    HasDerivAt c.extendedDrift (c.extendedDriftDerivative y) y := by
  have hc := c.extendedDriftDerivative_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The transport extension is globally C-infinity, not merely continuously differentiable. -/
theorem Clock.extendedDrift_smooth :
    ContDiff ℝ (⊤ : ℕ∞) c.extendedDrift := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (c.hasDerivAt_extendedDrift y).differentiableAt, ?_⟩
  rw [funext (fun y => (c.hasDerivAt_extendedDrift y).deriv)]
  exact c.extendedDriftDerivative_smooth

/-- The derivative of the extension has the universal bounds everywhere. -/
theorem Clock.extendedDrift_deriv_bounds y :
    (9 / 25) ≤ deriv c.extendedDrift y ∧ deriv c.extendedDrift y ≤ 9 := by
  rw [(c.hasDerivAt_extendedDrift y).deriv]
  by_cases hy : |y| < 1
  · have hb : 9 / 25 ≤ deriv c.drift y ∧ deriv c.drift y ≤ 9 := by
      rw [(c.hasDerivAt_drift hy).deriv]
      have hb := c.normalized_abs_bounds hy
      have hp := sq_pos_of_ne_zero (c.normalized_ne_zero hy)
      have h1 :=
        pow_le_pow_left₀ (abs_pos.mpr (c.normalized_ne_zero hy)).le hb.2 2
      have h2 :=
        pow_le_pow_left₀ (by positivity) hb.1 2
      simp only [div_pow, mul_pow, sq_abs] at h1 h2
      constructor
      · rw [le_div_iff₀ hp]
        nlinarith only [h1]
      · rw [div_le_iff₀ hp]
        nlinarith only [h2]
    rw [(c.hasDerivAt_drift hy).deriv] at hb
    have ht0 : 0 ≤ clockCutoff y := clockCutoff.nonneg
    have ht1 : clockCutoff y ≤ 1 := clockCutoff.le_one
    have h1 := mul_nonneg ht0 (sub_nonneg.mpr hb.1)
    have h2 := mul_nonneg ht0 (sub_nonneg.mpr hb.2)
    simp only [Clock.extendedDriftDerivative]
    constructor <;> nlinarith only [h1, h2, ht0, ht1]
  · have ht : clockCutoff y = 0 := by
      apply clockCutoff.zero_of_le_dist
      have hh : (7 / 8) ≤ |y| := by linarith only [not_lt.mp hy]
      simpa [clockCutoff] using hh
    simp only [Clock.extendedDriftDerivative, ht, zero_mul, zero_add, sub_zero]
    norm_num

/-- The integrated transport extension agrees with the original drift on `J*`. -/
theorem Clock.extendedDrift_eq {y} (hy : y ∈ normalizedActive) :
    c.extendedDrift y = c.drift y := by
  have hy' := hy
  have hd : ∀ t ∈ Set.uIcc 0 y, |t| ≤ 3 / 4 := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonneg ht.1]
      exact ht.2.trans hy'.2.le
    · rw [abs_of_nonpos ht.2]
      linarith only [ht.1, hy'.1]
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt (by
    intro t ht
    have hb := hd t ht
    have hs : |t| < 1 := by linarith only [hb]
    simpa only [Clock.extendedDriftDerivative, clockCutoff_eq_one hb, one_mul,
      add_sub_cancel_right] using! c.hasDerivAt_drift hs)
    (c.extendedDriftDerivative_smooth.continuous.intervalIntegrable 0 y)
  simpa [Clock.extendedDrift, Clock.drift, mul_zero, zero_div, sub_zero] using heq

end

open HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open HypoellipticAleksandrov.KineticAleksandrov.Decay

/-! # The extended clock coefficients satisfy the case-I setting -/

/-- The global normalized diffusion on the coefficient carrier. -/
def Clock.extendedCoefficient (c : Clock) (lam : ℝ) (a : ℝ → ℝ → ℝ) (e : Point) :
    CoefficientField 1 := fun s y _ _ => c.extendedDiffusion lam a e s (y 0)

/-- The global normalized drift on the native vector carrier. -/
def Clock.extendedVectorDrift (c : Clock) : PDE.Vec 1 → PDE.Vec 1 :=
  fun y _ => c.extendedDrift (y 0)

private theorem lifted_fderiv (c : Clock) y w :
    fderiv ℝ c.extendedVectorDrift y w =
      fun _ => deriv c.extendedDrift (y 0) * w 0 := by
  have hd' : HasFDerivAt c.extendedVectorDrift
      (ContinuousLinearMap.pi fun _ =>
        (ContinuousLinearMap.toSpanSingleton ℝ (c.extendedDriftDerivative (y 0))).comp
          (ContinuousLinearMap.proj 0)) y :=
    hasFDerivAt_pi.mpr (fun _ => (c.hasDerivAt_extendedDrift (y 0)).hasFDerivAt.comp y
      (ContinuousLinearMap.proj 0 : PDE.Vec 1 →L[ℝ] ℝ).hasFDerivAt)
  rw [hd'.fderiv, (c.hasDerivAt_extendedDrift (y 0)).deriv]
  ext i
  simp
  ring

/-- The literal global clock extensions have case-I structural constants independent of
centre, scale, starting point, and coefficient derivatives. -/
theorem Clock.extended_sourceSetting
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (c : Clock) (A : SmoothAutonomous lam Lam) e :
    SourceSetting (3 * lam / 5) (3 * Lam) (9 / 25) 9
      (PDE.oneDimensionalAxisBox (-3 / 4) (3 / 4))
      (c.extendedCoefficient lam A.a e) c.extendedVectorDrift := by
  refine ⟨by
      let E : SmoothAutonomous (3 * lam / 5) (3 * Lam) :=
        ⟨c.extendedDiffusion lam A.a e, by
            apply contDiff_iff_contDiffAt.mpr
            intro q
            by_cases hy : |q.2| < 1
            · exact ((clockCutoff.contDiffAt.comp q contDiffAt_snd).mul
                ((contDiffAt_const.mul (A.smooth.comp
                    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
                      (contDiff_const.add (contDiff_const.mul contDiff_snd)))).contDiffAt).div
                    ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).abs (normalized_ne_zero c hy))
                    (abs_ne_zero.mpr (normalized_ne_zero c hy)))).add
                ((contDiffAt_const.sub (clockCutoff.contDiffAt.comp q contDiffAt_snd)).mul
                  contDiffAt_const)
            · apply (contDiffAt_const (c := lam)).congr_of_eventuallyEq
              filter_upwards [continuous_snd.continuousAt.tendsto.eventually (clockCutoff_eventually_zero hy)] with p hp
              simp [Function.uncurry, Clock.extendedDiffusion, hp, zero_mul, sub_zero, one_mul, zero_add],
          c.extendedDiffusion_bounds hlam hLam A e⟩
      refine ⟨by positivity, by linarith, ?_, ?_, ?_, ?_⟩
      · intro i j
        exact E.smooth.comp (contDiff_fst.prodMk
          ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd.fst))
      · intro s y
        rfl
      · intro s y
        exact (autonomousCoefficient_bounds E 0 (fun _ => s) y).1
      · intro s y
        exact (autonomousCoefficient_bounds E 0 (fun _ => s) y).2,
    by
      apply contDiff_pi.mpr
      intro i
      exact c.extendedDrift_smooth.comp (contDiff_apply ℝ ℝ 0), by norm_num, by norm_num,
    by
      constructor
      · have hl : LipschitzWith 9 c.extendedDrift :=
          lipschitzWith_of_nnnorm_deriv_le
            (fun y => (c.hasDerivAt_extendedDrift y).differentiableAt) (fun y => by
              change |deriv c.extendedDrift y| ≤ 9
              have hb := c.extendedDrift_deriv_bounds y
              rw [abs_of_nonneg (by linarith only [hb.1])]
              exact hb.2)
        intro y y'
        rw [HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one, HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one]
        exact hl.norm_sub_le (y 0) (y' 0)
      · intro y w hw
        rw [HypoellipticAleksandrov.KineticAleksandrov.vecEuclideanNorm_vec_one] at hw
        have hs : w 0 ^ 2 = 1 := by nlinarith only [sq_abs (w 0), hw]
        rw [lifted_fderiv]
        simp [PDE.vecDot, Fin.sum_univ_one]
        have heq : w 0 * (deriv c.extendedDrift (y 0) * w 0) =
            deriv c.extendedDrift (y 0) := by
          calc
            _ = deriv c.extendedDrift (y 0) * w 0 ^ 2 := by ring
            _ = deriv c.extendedDrift (y 0) := by rw [hs, mul_one]
        rw [heq]
        exact (c.extendedDrift_deriv_bounds (y 0)).1, Or.inr ?_⟩
  grind

/-! # The unique autonomous killed evolution on a velocity interval

The diffused coordinate is physical velocity; the transported coordinate is physical position.
Only the Lieberman ellipsoid and Hörmander inputs are used.
-/

/-- The literal interval in the one-dimensional diffused coordinate. -/
def intervalDomain (H : Interval) : Set (PDE.Vec 1) :=
  PDE.oneDimensionalAxisBox H.lo H.hi

/-- A nonempty bounded velocity interval is an admissible evolution domain. -/
theorem intervalDomain_admissible H :
    IsAdmissibleEvolutionDomain (intervalDomain H) :=
  Or.inr (Or.inr ⟨rfl, H.lo, H.hi, H.ordered, rfl⟩)

/-- The literal interval domain is Borel. -/
theorem intervalDomain_measurable H : MeasurableSet (intervalDomain H) :=
  measurableSet_of_isAdmissibleEvolutionDomain (intervalDomain_admissible H)

/-- A pair of operator and kernel families on the stationary interval. -/
abbrev StripEvolution (H : Interval) :=
  TerminalOperatorFamily (intervalDomain H) (fun _ => 0) ×
    MovingFiberKernel (intervalDomain H) (fun _ => 0)

section
variable {lam Lam : ℝ}

/-- The autonomous realization, with the physical position and velocity correctly exchanged. -/
def IsStripEvolution (A : SmoothAutonomous lam Lam) (H : Interval)
    (E : StripEvolution H) : Prop :=
  RealizesTerminalEvolution (intervalDomain H) (fun _ => 0) (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2

/-- Existence and uniqueness precede the definition of a canonical killed family. -/
theorem existsUnique_stripEvolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) H :
    ∃! E, IsStripEvolution A H E := by
  obtain ⟨E, hE⟩ : ∃ E, IsStripEvolution A H E := by
    obtain ⟨S, K, hc, -, -, -, -, hi, -, -, -, -, he, hcomp, -, -, -⟩ :=
      exists_terminalEvolution_of_classical 1 (by omega) lam Lam 1 1
        hlam hLam one_pos le_rfl (intervalDomain H) (fun _ => 0)
        (evolutionCoefficient A.a) (identityDrift 1) (intervalDomain_admissible H)
        (zeroCurve_piecewiseC1 1) (evolutionCoefficient_smooth A)
        (evolutionCoefficient_symmetric A.a) (evolutionCoefficient_bounds A)
        (identityDrift_smooth 1) (identityDrift_bounds 1).1 (identityDrift_bounds 1).2
    exact ⟨(S, K), hc, hi, he, hcomp⟩
  exact ⟨E, hE, fun E' hE' => by
      obtain ⟨hS, hK⟩ := terminalEvolution_unique (intervalDomain H) (fun _ => 0)
        (intervalDomain_admissible H) (evolutionCoefficient A.a) (identityDrift 1)
        E'.1 E.1 E'.2 E.2 hE' hE
      exact Prod.ext hS hK⟩

/-- The canonical pair is chosen solely from its proved unique characterization. -/
def stripEvolution (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (H : Interval) : StripEvolution H :=
  (existsUnique_stripEvolution hlam hLam A H).exists.choose

/-- The canonical pair realizes precisely the autonomous operator on the interval. -/
theorem stripEvolution_spec hlam hLam
    (A : SmoothAutonomous lam Lam) H :
    IsStripEvolution A H (stripEvolution hlam hLam A H) :=
  (existsUnique_stripEvolution hlam hLam A H).exists.choose_spec

end

open SectionTwo

/-! # Remaining killed mass and its monotonicity

Source: companion paper, Corollary 8.4 (survival decay). Remaining mass uses the actual
uniquely characterized killed operator, with absolute times and interior states.
-/

/-- Remaining mass of the actual killed evolution between two ordered absolute times. -/
def stripSurvivingMass (H : Interval) (E : StripEvolution H) (s t : ℝ) (hst : s ≤ t)
    (z : EvolutionState (intervalDomain H) (fun _ => 0) s) : ℝ :=
  E.1 s t hst 1 z

section
variable {lam Lam : ℝ} (A : SmoothAutonomous lam Lam) (H : Interval) (E : StripEvolution H)
  (hE : IsStripEvolution A H E)
include hE

/-- Remaining mass is the real mass of the native killed terminal kernel. -/
theorem stripSurvivingMass_eq_kernel_mass s t hst
    z :
    stripSurvivingMass H E s t hst z =
      (E.2.fiberKernel (intervalDomain_measurable H) s t hst z univ).toReal := by
  rw [stripSurvivingMass, hE.2.1]
  simp [BoundedBorel.one_apply, integral_const, smul_eq_mul, mul_one, measureReal_def]

/-- Sub-Markov positivity bounds every killed survival mass between zero and one. -/
theorem stripSurvivingMass_bounds s t hst
    z :
    0 ≤ stripSurvivingMass H E s t hst z ∧ stripSurvivingMass H E s t hst z ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [stripSurvivingMass_eq_kernel_mass A H E hE]
    exact ENNReal.toReal_nonneg
  · exact realizes_contraction (intervalDomain_measurable H)
      (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t hst z

/-- Composition and contraction make remaining mass nonincreasing in the terminal time. -/
theorem stripSurvivingMass_antitone (s t u : ℝ) hst (htu : t ≤ u)
    z :
    stripSurvivingMass H E s u (hst.trans htu) z ≤
      stripSurvivingMass H E s t hst z := by
  have hm : E.1 s t hst (E.1 t u htu 1) ≤ E.1 s t hst 1 := by
    intro z
    have : IsFiniteMeasure (E.2.fiberKernel (intervalDomain_measurable H) s t hst z) :=
      ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H) s t hst z).trans_lt
        ENNReal.one_lt_top⟩
    rw [hE.2.1, hE.2.1]
    exact integral_mono (boundedBorel_integrable (E.1 t u htu 1) _) (boundedBorel_integrable 1 _) (realizes_contraction (intervalDomain_measurable H) (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE t u htu)
  change E.1 s u (hst.trans htu) 1 z ≤ _
  rw [realizes_composition (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t u hst htu]
  exact hm z

/-- A uniform later survival bound multiplies the surviving mass at the restart time. -/
theorem stripSurvivingMass_le_mul_of_later_bound s t u k hst htu
    (hk : ∀ w, E.1 t u htu 1 w ≤ k)
    z :
    stripSurvivingMass H E s u (hst.trans htu) z ≤
      k * stripSurvivingMass H E s t hst z := by
  have : IsFiniteMeasure (E.2.fiberKernel (intervalDomain_measurable H) s t hst z) :=
    ⟨(E.2.fiberKernel_mass_le_one (intervalDomain_measurable H) s t hst z).trans_lt
      ENNReal.one_lt_top⟩
  change E.1 s u (hst.trans htu) 1 z ≤ _
  rw [realizes_composition (intervalDomain_measurable H)
    (evolutionCoefficient A.a) (identityDrift 1) E.1 E.2 hE s t u hst htu]
  change E.1 s t hst (E.1 t u htu 1) z ≤ k * E.1 s t hst 1 z
  rw [hE.2.1, hE.2.1]
  simpa [BoundedBorel.one_apply, integral_const, smul_eq_mul, mul_one, one_mul, mul_comm] using integral_mono (boundedBorel_integrable (E.1 t u htu 1) _)
      (integrable_const k) hk

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous

/-! # Subtraction of weak solutions and homogeneous smooth representatives

Weak solutions with the same forcing have a homogeneous difference. Hörmander's
theorem then gives a smooth almost-everywhere representative. This module
keeps almost-everywhere regularity separate from the pointwise Green formula.
-/

namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Set MeasureTheory HypoellipticAleksandrov
open Evolution Occupation SectionTwo

private theorem integrableOn_weak_mul_test {U}
    {u ψ : EvolutionVec 1 → ℝ} (hu : LocallyIntegrableOn u U volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    IntegrableOn (fun x => u x * ψ x) U volume := by
  have hglobal := by
    apply (integrableOn_iff_integrable_of_support_subset ?_).mp
      ((hu.integrableOn_compact_subset hs hc.isCompact).mul_continuousOn hψ.continuousOn hc.isCompact)
    intro x hx
    exact tsupport_mul_subset_right (subset_closure hx)
  exact hglobal.integrableOn

section
variable {lam Lam : ℝ}

section
variable (A : SmoothAutonomous lam Lam)

/-- Weak transported equations restrict to any smaller domain. -/
theorem weak_solution_restrict
    {U D} (hDU : D ⊆ U) {u g}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) D u g := by
  refine ⟨hu.1.mono_set hDU, ?_⟩
  intro ψ hψ hc hs
  have hl : ∀ x ∉ D,
      u x * transportedAdjoint (evolutionCoefficient A.a) (identityDrift 1) ψ x = 0 := by
    intro x hx
    rw [transportedAdjoint_eq_zero_of_notMem_tsupport ψ (fun h => hx (hs h)), mul_zero]
  have hr : ∀ x ∉ D, g x * ψ x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  have heq := hu.2 ψ hψ hc (hs.trans hDU)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hl x (fun h => hx (hDU h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hr x (fun h => hx (hDU h)))] at heq
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hl,
    setIntegral_eq_integral_of_forall_compl_eq_zero hr]
  exact heq

/-- Two weak transported solutions with the same source have homogeneous difference. -/
theorem weak_same_source_sub
    {U} {u v g}
    (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u g)
    (hv : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U v g) :
    IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U
      (fun x => u x - v x) (fun _ => 0) := by
  refine ⟨hu.1.sub hv.1, ?_⟩
  intro ψ hψ hc hs
  have hLc := (contDiff_transportedAdjoint (evolutionCoefficient_smooth A)
    (identityDrift_smooth 1) hψ).continuous
  have hLk := hasCompactSupport_transportedAdjoint
    (B := evolutionCoefficient A.a) (b := identityDrift 1) hc
  have hLs : tsupport (transportedAdjoint (evolutionCoefficient A.a)
      (identityDrift 1) ψ) ⊆ U := by
    refine (closure_minimal ?_ (isClosed_tsupport ψ)).trans hs
    intro x hx
    by_contra hn
    exact hx (transportedAdjoint_eq_zero_of_notMem_tsupport ψ hn)
  simp_rw [sub_mul]
  rw [integral_sub (integrableOn_weak_mul_test hu.1 hLc hLk hLs) (integrableOn_weak_mul_test hv.1 hLc hLk hLs), hu.2 ψ hψ hc hs, hv.2 ψ hψ hc hs, sub_self]
  simp

end

section
variable (hlam : 0 < lam) (A : SmoothAutonomous lam Lam) {U : Set (EvolutionVec 1)}
  (hU : IsOpen U) {u : EvolutionVec 1 → ℝ}
  (hu : IsWeakTransportedSolution (evolutionCoefficient A.a) (identityDrift 1) U u (fun _ => 0))
include hlam hU hu

/-- The homogeneous weak difference has a smooth almost-everywhere representative. -/
theorem homogeneous_weak_smooth_representative :
    ∃ f, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f := exists_smooth_representative_transported_source hlam
    (evolutionCoefficient_smooth A) (evolutionCoefficient_bounds A)
    (identityDrift_smooth 1) zero_lt_one (identityDrift_bounds 1).2 hU hu
    contDiffOn_const

/-- The smooth representative of a homogeneous weak solution solves the equation pointwise. -/
theorem homogeneous_weak_smooth_solution :
    ∃ f, ContDiffOn ℝ (⊤ : ℕ∞) f U ∧
      u =ᵐ[volume.restrict U] f ∧
      ∀ x ∈ U, transportedOperator (evolutionCoefficient A.a) (identityDrift 1) f x = 0 := by
  obtain ⟨f, hf, hae⟩ := homogeneous_weak_smooth_representative hlam A hU hu
  refine ⟨f, hf, hae, duhamel_operator_eq_of_smooth_weak hU
    (evolutionCoefficient_smooth A) (evolutionCoefficient_symmetric A.a)
    (identityDrift_smooth 1) hf continuousOn_const ?_⟩
  refine ⟨hf.continuousOn.locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hc hs
  refine (integral_congr_ae ?_).trans (hu.2 ψ hψ hc hs)
  filter_upwards [hae] with x hx
  rw [hx]

end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
