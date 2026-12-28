module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.PrincipalDifference

@[expose] public noncomputable section

namespace OAI

open MulChar Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped SchwartzMap

namespace CanonicalQuadraticSieve

open EisensteinSchwartzPoisson

theorem column_sqrt_ratio_bounds (N n) (hN : 0 < N) (hn : N / 2 ≤ n ∧ n ≤ N) :
    1 / 4 ≤ Real.sqrt (n / N) ∧ Real.sqrt (n / N) ≤ 2 := by
  have hq1 : 1 / 2 ≤ n / N := (le_div_iff₀ hN).mpr (by linarith)
  have hq2 : n / N ≤ 1 := (div_le_one hN).mpr hn.2
  have hs := Real.sq_sqrt (show 0 ≤ n / N from div_nonneg (by linarith) hN.le)
  have hp := Real.sqrt_nonneg (n / N)
  constructor <;> nlinarith

section
variable (M B b N i j F : ℝ)

theorem dual_middle_sqrt_identity
    (hM : 0 < M) (hB : 0 < B) (hb : 0 < b) (hN : 0 < N)
    (hi : 0 < i) (hj : 0 < j) (hF : 0 < F) :
    N * Real.sqrt (F / (M * B)) * Real.sqrt (B / b) * Real.sqrt (i / N) * Real.sqrt (j / N) =
      Real.sqrt (F * i * j / (M * b)) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  simp only [mul_pow, Real.sq_sqrt (show 0 ≤ F / (M * B) by positivity),
    Real.sq_sqrt (show 0 ≤ B / b by positivity), Real.sq_sqrt (show 0 ≤ i / N by positivity),
    Real.sq_sqrt (show 0 ≤ j / N by positivity), Real.sq_sqrt (show 0 ≤ F * i * j / (M * b) by positivity)]
  field_simp

theorem dual_middle_argument (D₁ d D₂ e q)
    (hM : 0 < M) (hB : 0 < B) (hb : B / 2 ≤ b ∧ b ≤ B) (hN : 0 < N)
    (hi : N / 2 ≤ i ∧ i ≤ N) (hj : N / 2 ≤ j ∧ j ≤ N) (hF : 0 < F)
    (hD₁ : 0 < D₁) (hd : D₁ ≤ d ∧ d ≤ 2 * D₁)
    (hD₂ : 0 < D₂) (he : D₂ ≤ e ∧ e ≤ 2 * D₂) :
    N * Real.sqrt (F / (M * B)) * q / (D₁ * D₂) *
      Real.exp (Real.log (middleRatio B b D₁ d D₂ e) +
        (Real.log (Real.sqrt (i / N)) + Real.log (Real.sqrt (j / N)))) =
      Real.sqrt (F * i * j / (M * b)) * q / (d * e) := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := hD₁.trans_le hd.1
  have he0 : 0 < e := hD₂.trans_le he.1
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by
      linarith [middleRatio_bounds B b D₁ d D₂ e hB hb hD₁ hd hD₂ he]),
    Real.exp_log (Real.sqrt_pos.mpr (div_pos (by linarith) hN)),
    Real.exp_log (Real.sqrt_pos.mpr (div_pos (by linarith) hN))]
  unfold middleRatio
  calc
    _ = N * Real.sqrt (F / (M * B)) * Real.sqrt (B / b) * Real.sqrt (i / N) * Real.sqrt (j / N) * q / (d * e) := by
      field_simp

    _ = _ := by grind [dual_middle_sqrt_identity]

end

theorem actual_dual_middle_radial_block_bound (W : 𝓢(ℝ, ℂ)) (A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
        [DecidableEq m] [DecidableEq n] [DecidableEq p]
        (ε : ℝ) (hε : 0 < ε) (S T : Finset (Ideal O))
        (D₁ D₂ B N M F : ℝ) (_hD₁ : 1 ≤ D₁) (_hD₂ : 1 ≤ D₂) (_hB : 1 ≤ B) (_hN : 1 ≤ N)
        (_hM : 0 < M) (_hF : 0 < F)
        (_hS : ∀ D ∈ S, D₁ ≤ Ideal.absNorm D ∧ Ideal.absNorm D ≤ 2 * D₁)
        (_hT : ∀ E ∈ T, D₂ ≤ Ideal.absNorm E ∧ Ideal.absNorm E ≤ 2 * D₂)
        (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O)
        (_hr : Function.Injective rows) (_hl : Function.Injective left) (_hri : Function.Injective right)
        (_hrows : ∀ i, Admissible (rows i) ∧ B / 2 ≤ Ideal.absNorm (rows i) ∧ Ideal.absNorm (rows i) ≤ B)
        (_hleft : ∀ j, Admissible (left j) ∧ N / 2 ≤ Ideal.absNorm (left j) ∧ Ideal.absNorm (left j) ≤ N)
        (_hright : ∀ k, Admissible (right k) ∧ N / 2 ≤ Ideal.absNorm (right k) ∧ Ideal.absNorm (right k) ≤ N)
        (a : n → ℂ) (b : p → ℂ) (h : O), h ≠ 0 →
        (1 + N * Real.sqrt (F / (M * B)) * ‖eisEmbedding h‖ ^ 2 / (D₁ * D₂)) ^ A *
          ∑ D : S, ∑ E : T, ∑ i, ‖∑ j, ∑ k,
            originalTerm rows left right a b D.val E.val i j k * paperRadialFourier W
              (Real.sqrt (F * Ideal.absNorm (left j) * Ideal.absNorm (right k) /
                (M * Ideal.absNorm (rows i))) * ‖eisEmbedding h‖ ^ 2 /
                  (Ideal.absNorm D.val * Ideal.absNorm E.val))‖ ≤
          C * Real.sqrt (divisorBlockCost ε hε D₁ D₂ B N a b) := by
  obtain ⟨C, hC, hb⟩ := canonical_original_radial_divisor_block_bound W 4 4 4 (by norm_num) (by norm_num) (by norm_num) A
  refine ⟨C, hC, ?_⟩
  intro m n p _ _ _ _ _ _ ε hε S T D₁ D₂ B N M F hD₁ hD₂ hB hN hM hF hS hT rows left right hr hl hri hrows hleft hright a b h hh
  have hD₁0 : 0 < D₁ := by linarith
  have hD₂0 : 0 < D₂ := by linarith
  have hB0 : 0 < B := by linarith
  have hN0 : 0 < N := by linarith
  let R := N * Real.sqrt (F / (M * B)) * ‖eisEmbedding h‖ ^ 2 / (D₁ * D₂)
  have hR : 0 < R := div_pos (mul_pos (mul_pos hN0 (Real.sqrt_pos.mpr (by positivity)))
    (sq_pos_of_pos (norm_pos_iff.mpr (eisEmbedding_ne_zero hh)))) (mul_pos hD₁0 hD₂0)
  let x : S → T → m → ℝ := fun D E i => Real.log
    (middleRatio B (Ideal.absNorm (rows i)) D₁ (Ideal.absNorm D.val) D₂ (Ideal.absNorm E.val))
  let y : n → ℝ := fun j => Real.log (Real.sqrt ((Ideal.absNorm (left j) : ℝ) / N))
  let z : p → ℝ := fun k => Real.log (Real.sqrt ((Ideal.absNorm (right k) : ℝ) / N))
  have hx (D : S) (E : T) (i : m) : |x D E i| ≤ 4 :=
    middleRatio_log_bound _ (middleRatio_bounds _ _ _ _ _ _ hB0 (hrows i).2 hD₁0
      (hS D.val D.property) hD₂0 (hT E.val E.property))
  have hy (j : n) : |y j| ≤ 4 := middleRatio_log_bound _ (column_sqrt_ratio_bounds N _ hN0 (hleft j).2)
  have hz (k : p) : |z k| ≤ 4 := middleRatio_log_bound _ (column_sqrt_ratio_bounds N _ hN0 (hright k).2)
  have harg (D : S) (E : T) (i : m) (j : n) (k : p) : R * Real.exp (x D E i + (y j + z k)) =
      Real.sqrt (F * (Ideal.absNorm (left j) : ℝ) * (Ideal.absNorm (right k) : ℝ) /
        (M * Ideal.absNorm (rows i))) * ‖eisEmbedding h‖ ^ 2 /
          (Ideal.absNorm D.val * Ideal.absNorm E.val) :=
    dual_middle_argument _ _ _ _ _ _ _ _ _ _ _ _ hM hB0 (hrows i).2 hN0 (hleft j).2 (hright k).2 hF
      hD₁0 (hS D.val D.property) hD₂0 (hT E.val E.property)
  simpa only [harg, R] using hb R hR ε hε S T D₁ D₂ B N hD₁ hD₂ hN hS hT rows left right hr hl hri
        (fun i => ⟨(hrows i).1, (hrows i).2.2⟩) (fun j => ⟨(hleft j).1, (hleft j).2.2⟩)
        (fun k => ⟨(hright k).1, (hright k).2.2⟩) a b x y z hx hy hz

theorem principal_middle_prefactor_bound (M B b D₁ d D₂ e)
    (hM : 0 < M) (hB : 0 < B) (hb : B / 2 ≤ b)
    (hD₁ : 0 < D₁) (hd : D₁ ≤ d) (hD₂ : 0 < D₂) (he : D₂ ≤ e) :
    Real.sqrt (M / b) / (d * e) ≤ 2 * Real.sqrt (M / B) / (D₁ * D₂) := by
  have hb0 : 0 < b := by linarith
  have hd0 := hD₁.trans_le hd
  have hq : M / b ≤ 4 * (M / B) := by
    calc
      _ ≤ 4 * M / B := (div_le_div_iff₀ hb0 hB).mpr (by nlinarith)
      _ = _ := by ring
  calc
    _ ≤ _ := div_le_div_of_nonneg_right (by
        have hh := Real.sqrt_le_sqrt hq
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
        have hs4 : Real.sqrt (4 : ℝ) = 2 := by
          simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using Real.sqrt_sq (show 0 ≤ 2 by norm_num)
        grind) (mul_pos hd0 (hD₂.trans_le he)).le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (mul_pos hD₁ hD₂)
      (mul_le_mul hd he hD₂.le hd0.le)

theorem principal_middle_prefactor_sum {m } [Fintype m]
    (S T : Finset (Ideal O)) (rows : m → Ideal O) (f : S → T → m → ℝ)
    (hf : ∀ D E i, 0 ≤ f D E i) (M B D₁ D₂)
    (hM : 0 < M) (hB : 0 < B) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hrows : ∀ i, B / 2 ≤ (Ideal.absNorm (rows i) : ℝ))
    (hS : ∀ D ∈ S, D₁ ≤ (Ideal.absNorm D : ℝ)) (hT : ∀ E ∈ T, D₂ ≤ (Ideal.absNorm E : ℝ)) :
    ∑ D : S, ∑ E : T, ∑ i,
      Real.sqrt (M / (Ideal.absNorm (rows i) : ℝ)) /
        (Ideal.absNorm D.val * Ideal.absNorm E.val) * f D E i ≤
      2 * Real.sqrt (M / B) / (D₁ * D₂) * ∑ D : S, ∑ E : T, ∑ i, f D E i := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D _
  apply Finset.sum_le_sum
  intro E _
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (hf D E i)
  grind [principal_middle_prefactor_bound]

theorem dual_principal_prefactor_identity (M F b i j)
    (hM : 0 < M) (hF : 0 < F) (hb : 0 < b) (hi : 0 < i) (hj : 0 < j) :
    M / (Real.sqrt (i * j) * F) * Real.sqrt (F * i * j / (M * b)) =
      Real.sqrt (M / F / b) := by
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  simp only [mul_pow, div_pow, Real.sq_sqrt (show 0 ≤ i * j by positivity),
    Real.sq_sqrt (show 0 ≤ F * i * j / (M * b) by positivity),
    Real.sq_sqrt (show 0 ≤ M / F / b by positivity)]
  field_simp

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq m] [DecidableEq n] [DecidableEq p]

variable (S T : Finset (Ideal O)) (D₁ D₂ B N M : ℝ) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hB : 1 ≤ B) (hN : 1 ≤ N) (hM : 0 < M) (hS : ∀ D ∈ S, D₁ ≤ (Ideal.absNorm D : ℝ) ∧ (Ideal.absNorm D : ℝ) ≤ 2 * D₁) (hT : ∀ E ∈ T, D₂ ≤ (Ideal.absNorm E : ℝ) ∧ (Ideal.absNorm E : ℝ) ≤ 2 * D₂) (rows : m → Ideal O) (left : n → Ideal O) (right : p → Ideal O) (hr : Function.Injective rows) (hl : Function.Injective left) (hri : Function.Injective right) (hrows : ∀ i, Admissible (rows i) ∧ B / 2 ≤ (Ideal.absNorm (rows i) : ℝ) ∧ (Ideal.absNorm (rows i) : ℝ) ≤ B) (h : O) (hh : h ≠ 0)

include hD₁ hD₂ hB hN hM hS hT hr hl hri hrows hh

end CanonicalQuadraticSieve

namespace CubicEisenstein

lemma abs_le_inv_of_mul_sq_le_one {v t : ℝ} (hv : 0<v) (h : v^2*t^2≤1) :
    |t|≤1/v := by
  apply (le_div_iff₀ hv).mpr
  have he : |v*t|≤1 := (sq_le_one_iff_abs_le_one _).mp (by linarith)
  grind

section
variable (A B C D x y v : ℝ) (hrel : A*D=B^2+C^2) (hv : 0<v)
include hrel hv

lemma heightLog_first_bounds
    (hq : quadraticHeightDenominator A B C D x y v≠0) :
    |heightLogDx A B C D x y v|≤1/v ∧
    |heightLogDy A B C D x y v|≤1/v ∧
    |heightLogDv A B C D x y v|≤1/v := by
  have he := heightLog_eikonal A B C D x y v hrel hv.ne' hq
  have hx := mul_nonneg (sq_nonneg v) (sq_nonneg (heightLogDx A B C D x y v))
  have hy := mul_nonneg (sq_nonneg v) (sq_nonneg (heightLogDy A B C D x y v))
  have hz := mul_nonneg (sq_nonneg v) (sq_nonneg (heightLogDv A B C D x y v))
  grind [abs_le_inv_of_mul_sq_le_one]

lemma heightLog_second_bounds
    (hA : 0≤A) (hq : 0<quadraticHeightDenominator A B C D x y v)
    (hAv : A*v^2≤quadraticHeightDenominator A B C D x y v) :
    |heightLogDxx A B C D x y v|≤7/v^2 ∧
    |heightLogDyy A B C D x y v|≤7/v^2 ∧
    |heightLogDvv A B C D x y v|≤7/v^2 := by
  let q := quadraticHeightDenominator A B C D x y v
  let r := v^2*A/q
  have he := heightLog_eikonal A B C D x y v hrel hv.ne' hq.ne'
  have hx := mul_nonneg (sq_nonneg v) (sq_nonneg (heightLogDx A B C D x y v))
  have hy := mul_nonneg (sq_nonneg v) (sq_nonneg (heightLogDy A B C D x y v))
  have hz := mul_nonneg (sq_nonneg v) (sq_nonneg (heightLogDv A B C D x y v))
  have hx1 : v^2* heightLogDx A B C D x y v ^2≤1 := by nlinarith
  have hy1 : v^2* heightLogDy A B C D x y v ^2≤1 := by nlinarith
  have hxx : v^2*heightLogDxx A B C D x y v =
      v^2* heightLogDx A B C D x y v ^2-2*r := by
    dsimp [heightLogDxx,heightLogDx,r,q]
    field_simp
    ; ring
  have hyy : v^2*heightLogDyy A B C D x y v =
      v^2* heightLogDy A B C D x y v ^2-2*r := by
    dsimp [heightLogDyy,heightLogDy,r,q]
    field_simp
    ; ring
  have hvv : v^2*heightLogDvv A B C D x y v = -1-2*r+4*r^2 := by
    dsimp [heightLogDvv,r,q]
    grind
  have hconv (a : ℝ) (ha : |v^2*a|≤7) : |a|≤7/v^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv)).mpr
    simpa only [abs_mul,abs_of_nonneg (sq_nonneg v),mul_comm] using ha
  refine ⟨hconv _ (abs_le.mpr ⟨?_,?_⟩), hconv _ (abs_le.mpr ⟨?_,?_⟩),
    hconv _ (abs_le.mpr ⟨?_,?_⟩)⟩
  all_goals nlinarith [sq_nonneg r,mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg v) hA) hq.le) (sub_nonneg.mpr (show r≤1 from (div_le_one hq).mpr (by simpa only [mul_comm] using hAv)))]

end

abbrev SpatialCoordinates := Fin 3 → ℝ

def axisSlice (f : SpatialCoordinates → ℂ) (p : SpatialCoordinates) (j)  :=
  fun t => f (Function.update p j t)

section
variable (A B C D : ℝ) (p : SpatialCoordinates)

def spatialLogD : Fin 3 → ℝ :=
  ![heightLogDx A B C D (p 0) (p 1) (p 2),
    heightLogDy A B C D (p 0) (p 1) (p 2),
    heightLogDv A B C D (p 0) (p 1) (p 2)]

def spatialLogDD : Fin 3 → ℝ :=
  ![heightLogDxx A B C D (p 0) (p 1) (p 2),
    heightLogDyy A B C D (p 0) (p 1) (p 2),
    heightLogDvv A B C D (p 0) (p 1) (p 2)]

end

lemma spatial_axis_hasDerivAt (s) (A B C D) (p) (j)
    (hv : p 2≠0) (hq : quadraticHeightDenominator A B C D (p 0) (p 1) (p 2)≠0) :
    HasDerivAt (axisSlice (fun q => spatialHeightPower s A B C D (q 0) (q 1) (q 2)) p j)
      (spatialHeightPower s A B C D (p 0) (p 1) (p 2)*s* spatialLogD A B C D p j) (p j) := by
  unfold axisSlice
  fin_cases j
  · simpa [axisSlice,Function.update,spatialHeightPower,spatialLogD,heightLogDx] using hasDerivAt_logRatioPower s (hasDerivAt_const (p 0) (p 2))
            (quadraticHeightDenominator_hasDerivAt_x A B C D (p 0) (p 1) (p 2)) hv hq
  · simpa [axisSlice,Function.update,spatialHeightPower,spatialLogD,heightLogDy] using hasDerivAt_logRatioPower s (hasDerivAt_const (p 1) (p 2))
            (quadraticHeightDenominator_hasDerivAt_y A B C D (p 0) (p 1) (p 2)) hv hq
  · simpa [axisSlice,Function.update,spatialHeightPower,spatialLogD,heightLogDv] using hasDerivAt_logRatioPower s (hasDerivAt_id (p 2))
            (quadraticHeightDenominator_hasDerivAt_v A B C D (p 0) (p 1) (p 2)) hv hq

lemma spatial_axis_hasDerivAt_deriv (s) (A B C D) (p) (j)
    (hv : p 2≠0) (hq : quadraticHeightDenominator A B C D (p 0) (p 1) (p 2)≠0) :
    HasDerivAt (deriv (axisSlice (fun q => spatialHeightPower s A B C D (q 0) (q 1) (q 2)) p j))
      (spatialHeightPower s A B C D (p 0) (p 1) (p 2)*
        (s^2* spatialLogD A B C D p j ^2+s* spatialLogDD A B C D p j)) (p j) := by
  unfold axisSlice
  fin_cases j
  · simpa [axisSlice,Function.update,spatialHeightPower,spatialLogD,spatialLogDD,heightLogDx,heightLogDxx] using hasDerivAt_deriv_logRatioPower s (fun _ => p 2)
            (fun t => quadraticHeightDenominator A B C D t (p 1) (p 2)) (fun _ => 0)
            (fun t => 2*(A*t+B)) (p 0) 0 (2*A)
            (fun t => hasDerivAt_const t (p 2))
            (fun t => quadraticHeightDenominator_hasDerivAt_x A B C D t (p 1) (p 2))
            (hasDerivAt_const (p 0) 0)
            (by simpa  using ((hasDerivAt_id (p 0)).const_mul A |>.add_const B).const_mul 2)
            hv hq
  · simpa [axisSlice,Function.update,spatialHeightPower,spatialLogD,spatialLogDD,heightLogDy,heightLogDyy] using hasDerivAt_deriv_logRatioPower s (fun _ => p 2)
            (fun t => quadraticHeightDenominator A B C D (p 0) t (p 2)) (fun _ => 0)
            (fun t => 2*(A*t+C)) (p 1) 0 (2*A)
            (fun t => hasDerivAt_const t (p 2))
            (fun t => quadraticHeightDenominator_hasDerivAt_y A B C D (p 0) t (p 2))
            (hasDerivAt_const (p 1) 0)
            (by simpa  using ((hasDerivAt_id (p 1)).const_mul A |>.add_const C).const_mul 2)
            hv hq
  · simpa [axisSlice,Function.update,spatialHeightPower,spatialLogD,spatialLogDD,heightLogDv,heightLogDvv,div_eq_mul_inv] using hasDerivAt_deriv_logRatioPower s (fun t => t)
            (quadraticHeightDenominator A B C D (p 0) (p 1)) (fun _ => 1)
            (fun t => 2*A*t) (p 2) 0 (2*A)
            hasDerivAt_id
            (quadraticHeightDenominator_hasDerivAt_v A B C D (p 0) (p 1))
            (hasDerivAt_const (p 2) 1)
            (by simpa  using (hasDerivAt_id (p 2)).const_mul (2*A))
            hv hq

def rowSmoothPower (s) (u : Fin 2 → ℂ) (p : SpatialCoordinates)  :=
  spatialHeightPower s (Complex.normSq (u 0)) ((u 0*star (u 1)).re)
    (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) (p 0) (p 1) (p 2)

section
variable (u : Fin 2 → ℂ)

section
variable (p : SpatialCoordinates) (j : Fin 3)

def rowLogD  :=
  spatialLogD (Complex.normSq (u 0)) ((u 0*star (u 1)).re)
    (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) p j

def rowLogDD  :=
  spatialLogDD (Complex.normSq (u 0)) ((u 0*star (u 1)).re)
    (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) p j

end

section
variable (hu : u≠0) (p : SpatialCoordinates) (hv : 0<p 2)
include hu hv

lemma row_denominator_pos :
    0 < quadraticHeightDenominator (Complex.normSq (u 0)) ((u 0*star (u 1)).re)
      (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) (p 0) (p 1) (p 2) := by
  rw [← heightDenominator_eq_quadratic]
  exact heightDenominator_pos _ _ hv u hu

lemma rowLogD_bound (j) :
    |rowLogD u p j| ≤ 1/ p 2 := by
  have h := heightLog_first_bounds _ _ _ _ (p 0) (p 1) _
    (complex_row_quadratic_relation (u 0) (u 1)) hv (row_denominator_pos u hu p hv).ne'
  fin_cases j <;> simp only [rowLogD,spatialLogD,]
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end

end

lemma row_axis_hasDerivAt (s) (u) (hu : u≠0)
    (p) (hv : 0<p 2) (j) :
    HasDerivAt (axisSlice (rowSmoothPower s u) p j)
      (rowSmoothPower s u p*s* rowLogD u p j) (p j) :=
  spatial_axis_hasDerivAt _ _ _ _ _ p j hv.ne' (row_denominator_pos u hu p hv).ne'

lemma row_axis_hasDerivAt_deriv (s) (u) (hu : u≠0)
    (p) (hv : 0<p 2) (j) :
    HasDerivAt (deriv (axisSlice (rowSmoothPower s u) p j))
      (rowSmoothPower s u p*(s^2* rowLogD u p j ^2+s* rowLogDD u p j)) (p j) :=
  spatial_axis_hasDerivAt_deriv _ _ _ _ _ p j hv.ne' (row_denominator_pos u hu p hv).ne'

lemma hasDerivAt_deriv_tsum_of_bounds {ι } (f : ι → ℝ → ℂ)
    (M₁ M₂) (U) (x)
    (hU : IsOpen U) (hUc : IsPreconnected U) (hx : x ∈ U)
    (hM₁ : Summable M₁) (hM₂ : Summable M₂)
    (hfirst : ∀i y, y∈U → DifferentiableAt ℝ (f i) y)
    (hsecond : ∀i y, y∈U → DifferentiableAt ℝ (deriv (f i)) y)
    (hbound₁ : ∀i y, y∈U → ‖deriv (f i) y‖≤M₁ i)
    (hbound₂ : ∀i y, y∈U → ‖deriv (deriv (f i)) y‖≤M₂ i)
    (hsum : Summable (fun i => f i x)) :
    HasDerivAt (deriv (fun y => ∑'i,f i y)) (∑'i,deriv (deriv (f i)) x) x := by
  have hfirstSum (y : ℝ) (hy : y∈U) :=
    hasDerivAt_tsum_of_isPreconnected hM₁ hU hUc
      (fun i z hz => (hfirst i z hz).hasDerivAt) hbound₁ hx hsum hy
  have hsumFirst : Summable (fun i => deriv (f i) x) :=
    Summable.of_norm_bounded hM₁ (fun i => hbound₁ i x hx)
  apply (hasDerivAt_tsum_of_isPreconnected hM₂ hU hUc
        (fun i z hz => (hsecond i z hz).hasDerivAt) hbound₂ hx hsumFirst hx).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hx] with y hy
  exact (hfirstSum y hy).deriv

section
variable (s : ℂ) (r : CuspCosets) (p : SpatialCoordinates)

def smoothSummand  :=
  (cosetCharacter r)⁻¹ * rowSmoothPower s (embeddedRow r) p

section
variable (hv : 0<p 2)
include hv

lemma smoothSummand_eq_actual :
    smoothSummand s r p =
      summand (upperSection (p 0 + p 1 *Complex.I) (p 2) hv) s r := by
  rw [smoothSummand,← eigenfunction_summand_eq_actual_series]
  congr 1
  exact (show actualHeightPower s (embeddedRow r) (p 0) (p 1) (p 2) = spatialHeightPower s (Complex.normSq ((embeddedRow r) 0)) (((embeddedRow r) 0*star ((embeddedRow r) 1)).re) (-((embeddedRow r) 0*star ((embeddedRow r) 1)).im) (Complex.normSq ((embeddedRow r) 1)) (p 0) (p 1) (p 2) by
      rw [actualHeightPower,spatialHeightPower,logRatioPower_eq_cpow s hv]
      · rw [transformedHeight,heightDenominator_eq_quadratic]
      · rw [← heightDenominator_eq_quadratic]
        exact heightDenominator_pos _ _ hv (embeddedRow r) (embeddedRow_ne_zero r)).symm

section
variable (j : Fin 3)

lemma smooth_axis_differentiable :
    DifferentiableAt ℝ (axisSlice (smoothSummand s r) p j) (p j) :=
  ((row_axis_hasDerivAt s _ (embeddedRow_ne_zero r) p hv j).const_mul _).differentiableAt

lemma smooth_axis_deriv_differentiable :
    DifferentiableAt ℝ (deriv (axisSlice (smoothSummand s r) p j)) (p j) := by
  change DifferentiableAt ℝ (deriv (fun t => (cosetCharacter r)⁻¹ *
    axisSlice (rowSmoothPower s (embeddedRow r)) p j t)) (p j)
  rw [deriv_const_mul_field']
  exact ((row_axis_hasDerivAt_deriv s _ (embeddedRow_ne_zero r) p hv j).const_mul _).differentiableAt

lemma norm_smooth_axis_deriv :
    ‖deriv (axisSlice (smoothSummand s r) p j) (p j)‖ ≤
      ‖smoothSummand s r p‖ * (‖s‖ * (1/ p 2)) := by
  have h := show ‖deriv (axisSlice (rowSmoothPower s (embeddedRow r)) p j) (p j)‖ ≤ ‖rowSmoothPower s (embeddedRow r) p‖ * (‖s‖ * (1/ p 2)) by
      have hu := (embeddedRow_ne_zero r)
      rw [(row_axis_hasDerivAt s (embeddedRow r) hu p hv j).deriv,norm_mul,norm_mul,
        Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (rowLogD_bound (embeddedRow r) hu p hv j) (by positivity)
        _ = _ := by ring
  unfold axisSlice at h ⊢
  simpa only [smoothSummand,deriv_const_mul_field,norm_mul,norm_inv,
    norm_cosetCharacter,inv_one,one_mul] using h

lemma norm_smooth_axis_deriv2 :
    ‖deriv (deriv (axisSlice (smoothSummand s r) p j)) (p j)‖ ≤
      ‖smoothSummand s r p‖ * (‖s‖^2 * (1/ p 2)^2 + ‖s‖ * (7/ p 2 ^2)) := by
  have h := show ‖deriv (deriv (axisSlice (rowSmoothPower s (embeddedRow r)) p j)) (p j)‖ ≤ ‖rowSmoothPower s (embeddedRow r) p‖ * (‖s‖^2 * (1/ p 2)^2 + ‖s‖ * (7/ p 2 ^2)) by
      have hu := (embeddedRow_ne_zero r)
      rw [(row_axis_hasDerivAt_deriv s (embeddedRow r) hu p hv j).deriv,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ _ := norm_add_le _ _
        _ = ‖s‖^2*|rowLogD (embeddedRow r) p j|^2 + ‖s‖*|rowLogDD (embeddedRow r) p j| := by
          simp
        _ ≤ _ := by
          have hfirst := rowLogD_bound (embeddedRow r) hu p hv j
          have hsecond := show |rowLogDD (embeddedRow r) p j| ≤ 7/ p 2 ^2 by
              have h := heightLog_second_bounds _ _ _ _ (p 0) (p 1) _
                (complex_row_quadratic_relation ((embeddedRow r) 0) ((embeddedRow r) 1)) hv (Complex.normSq_nonneg _)
                (row_denominator_pos (embeddedRow r) hu p hv) (by
                    rw [← heightDenominator_eq_quadratic]
                    unfold heightDenominator
                    rw [Complex.normSq_eq_norm_sq]
                    simp)
              fin_cases j <;> simp only [rowLogDD,spatialLogDD,]
              · exact h.1
              · exact h.2.1
              · exact h.2.2
          gcongr
  unfold axisSlice at h ⊢
  simpa only [smoothSummand,deriv_const_mul_field',deriv_const_mul_field,norm_mul,norm_inv,
    norm_cosetCharacter,inv_one,one_mul] using h

end

end

lemma smoothSummand_axis_update
    (j) (t) :
    axisSlice (smoothSummand s r) (Function.update p j t) j =
      axisSlice (smoothSummand s r) p j := by
  funext z
  simp only [axisSlice,Function.update_idem]

end

section
variable (deltaLoss : ℝ) (hδ : 0<deltaLoss)

def clampedCoordinates (p : SpatialCoordinates) : UpperCoordinates :=
  ⟨(p 0 + p 1 *Complex.I,max deltaLoss (p 2)),lt_of_lt_of_le hδ (le_max_left _ _)⟩

lemma continuous_clampedCoordinates :
    Continuous (clampedCoordinates deltaLoss hδ) := by
  apply Continuous.subtype_mk
  fun_prop

end

lemma continuous_axis_update (p : SpatialCoordinates) (j) :
    Continuous (fun t : ℝ => Function.update p j t) := by
  fun_prop

lemma smoothSummand_eq_clamped (s) (r) (p)
    (deltaLoss) (hδ : 0<deltaLoss) (hp : deltaLoss≤p 2) :
    smoothSummand s r p = summand (coordinateSection (clampedCoordinates deltaLoss hδ p)) s r := by
  have hv : 0<p 2 := lt_of_lt_of_le hδ hp
  simpa only [coordinateSection,clampedCoordinates,max_eq_right hp] using smoothSummand_eq_actual s r p hv
