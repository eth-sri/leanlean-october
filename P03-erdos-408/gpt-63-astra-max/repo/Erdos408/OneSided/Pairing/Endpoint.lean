module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Erdos408.OneSided.Goodness

/-!
# Cells, compression and spectral Hölder

The finite-dimensional part of PD §3.3 (`blueprint/one_sided_type_ii.md` §5.1), for an
arbitrary complex matrix `A` on a finite index type, with the unnormalized inner product
`⟨u, v⟩ = ∑ ū v` and `B = A A^*`.

* `halfPow A R` is the alternating product `⋯ A A^* A A^*` of `R` factors, so that
  `(halfPow A R)^* halfPow A R = B^R`.
* Spectral Hölder: the moments `m_k = ∑_c ‖halfPow A k v_c‖²` of a family of vectors are
  log-convex, so `m_1^R ≤ m_0^{R - 1} m_R`. Summing over a family is Hölder in the family.
* Compression: for `v = ∑_P F(P) u_P`, `‖W v‖² ≤ (∑_P |F(P)|²) ∑_P ‖W u_P‖²`.
* `norm_pow_le_of_cells`: if the indices carry positions `π`, the positions carry cells,
  `A` joins only cells at distance at most `w`, and `f` is constant on positions, then
  `|⟨f, A f⟩|^{2R} ≤ (2w + 1)^R ‖f‖^{2(2R - 1)} N sup|f|² ∑_P ⟨u_P, B^R u_P⟩`, where `N`
  bounds the number of positions in a cell.
-/

/-! ### Vectors -/

@[expose] public section

namespace Erdos408.OneSided

section
open Finset
open scoped Matrix
variable {ι : Type*} [Fintype ι]

section
variable (v : ι → ℂ)

/-- The squared norm `‖v‖² = ∑ |v_i|²`. -/
noncomputable def sqNorm : ℝ := ∑ i, ‖v i‖ ^ 2

/-- `‖v‖² ≥ 0`. -/
theorem sqNorm_nonneg : 0 ≤ sqNorm v :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- `⟨v, v⟩ = ‖v‖²`. -/
theorem star_dotProduct_self : star v ⬝ᵥ v = (sqNorm v : ℂ) := by
  simp only [dotProduct, sqNorm, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact sum_congr rfl fun i _ => Complex.conj_mul' <| v i

end

/-- Cauchy–Schwarz: `|⟨u, v⟩|² ≤ ‖u‖² ‖v‖²`. -/
theorem norm_star_dotProduct_sq_le (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ sqNorm u * sqNorm v := by
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    refine norm_sum_le _ _ |>.trans_eq <| sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, norm_mul, norm_star]) 2 |>.trans <| sum_mul_sq_le_sq_mul_sq _ _ _

/-- The adjoint: `⟨u, M v⟩ = ⟨M^* u, v⟩`. -/
theorem star_dotProduct_mulVec (M : Matrix ι ι ℂ) (u v : ι → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = star (Mᴴ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- Compression: `‖∑_P c_P v_P‖² ≤ (∑_P |c_P|²) ∑_P ‖v_P‖²`. -/
theorem sqNorm_sum_smul_le {κ : Type*} (T : Finset κ) (c : κ → ℂ) (v : κ → ι → ℂ) :
    sqNorm (∑ P ∈ T, c P • v P) ≤ (∑ P ∈ T, ‖c P‖ ^ 2) * ∑ P ∈ T, sqNorm (v P) := by
  unfold sqNorm
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    rw [Finset.sum_apply]
    refine norm_sum_le _ _ |>.trans_eq <| sum_congr rfl fun P _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul]) 2 |>.trans <| sum_mul_sq_le_sq_mul_sq _ _ _

/-! ### Alternating powers -/

/-- The alternating product `halfPow A R = ⋯ A A^* A A^*` of `R` factors. -/
noncomputable def halfPow [DecidableEq ι] (A : Matrix ι ι ℂ) : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | k + 1 => (if Even k then Aᴴ else A) * halfPow A k

variable [DecidableEq ι]

section
variable (A : Matrix ι ι ℂ)

/-- Consecutive factors are adjoint: `halfPow A (k + 2) = M^* halfPow A (k + 1)` with
`halfPow A (k + 1) = M halfPow A k`. -/
theorem halfPow_add_two (k : ℕ) :
    halfPow A (k + 2) = (if Even k then Aᴴ else A)ᴴ * halfPow A (k + 1) := by
  rw [halfPow]
  congr 1
  by_cases hk : Even k
  · simp [*]
  grind

/-- `halfPow A (2r) = B^r` and `halfPow A (2r + 1) = A^* B^r`. -/
theorem halfPow_two_mul (r : ℕ) :
    halfPow A (2 * r) = (A * Aᴴ) ^ r ∧ halfPow A (2 * r + 1) = Aᴴ * (A * Aᴴ) ^ r := by
  induction r with
  | zero => simp [halfPow]
  | succ r ih =>
    have h₁ : halfPow A (2 * (r + 1)) = (A * Aᴴ) ^ (r + 1) := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, halfPow, ih.2,
        ite_eq_right_iff.2 fun h => absurd h <| by simp,
        pow_succ', Matrix.mul_assoc]
    refine ⟨h₁, ?_⟩
    rw [halfPow, h₁, ite_eq_left_iff.2 fun h => absurd (by simp) h]

/-- `(halfPow A R)^* halfPow A R = B^R`. -/
theorem conjTranspose_halfPow_mul_halfPow (R : ℕ) :
    (halfPow A R)ᴴ * halfPow A R = (A * Aᴴ) ^ R := by
  have hB : (A * Aᴴ)ᴴ = A * Aᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' R
  · rw [halfPow_two_mul A r |>.1, Matrix.conjTranspose_pow, hB, ← pow_add, two_mul]
  · rw [halfPow_two_mul A r |>.2, Matrix.conjTranspose_mul, Matrix.conjTranspose_pow, hB,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc A,
      ← pow_succ', ← pow_add]
    ring_nf

end

/-! ### Spectral Hölder -/

/-- A nonnegative log-convex sequence satisfies `m_1^R ≤ m_0^{R - 1} m_R`. -/
theorem pow_le_of_logConvex {m : ℕ → ℝ} (hm : ∀ k, 0 ≤ m k)
    (hlog : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2)) (R : ℕ) :
    m 1 ^ (R + 1) ≤ m 0 ^ R * m (R + 1) := by
  -- the ratios increase: `m_1 m_{k+1} ≤ m_0 m_{k+2}`
  have hratio : ∀ k, m 1 * m (k + 1) ≤ m 0 * m (k + 2) := by
    intro k
    induction k with
    | zero => simpa [sq] using hlog 0
    | succ k ih =>
      rcases hm (k + 2) |>.eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact mul_nonneg (hm 0) <| hm _
      · have h₁ := hlog <| k + 1
        have h₂ := mul_le_mul_of_nonneg_right ih <| hm <| k + 3
        refine le_of_mul_le_mul_right ?_ h
        nlinarith [hm 1]
  induction R with
  | zero => simp
  | succ R ih =>
    exact le_trans
      (le_of_eq_of_le (pow_succ _ _) <| mul_le_mul_of_nonneg_right ih <| hm 1)
      <| le_of_eq_of_le (by ring) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hratio R) <| pow_nonneg (hm 0) _) <| by ring

/-- Spectral Hölder for a family of vectors: with `m_k = ∑_c ‖halfPow A k v_c‖²`,
`(∑_c ‖A^* v_c‖²)^R ≤ (∑_c ‖v_c‖²)^{R - 1} m_R`. -/
theorem sum_sqNorm_pow_le {κ : Type*} (A : Matrix ι ι ℂ) (T : Finset κ) (v : κ → ι → ℂ)
    (R : ℕ) :
    (∑ c ∈ T, sqNorm (Aᴴ *ᵥ v c)) ^ (R + 1) ≤
      (∑ c ∈ T, sqNorm (v c)) ^ R * ∑ c ∈ T, sqNorm (halfPow A (R + 1) *ᵥ v c) := by
  set m : ℕ → ℝ := fun k => ∑ c ∈ T, sqNorm (halfPow A k *ᵥ v c) with hm
  have hm0 : ∀ k, 0 ≤ m k := fun k => sum_nonneg fun c _ => sqNorm_nonneg _
  -- log-convexity: `‖w_{k+1}‖² = ⟨w_k, w_{k+2}⟩`, then Cauchy–Schwarz
  have hlog : ∀ k, m (k + 1) ^ 2 ≤ m k * m (k + 2) := by
    intro k
    set M := if Even k then Aᴴ else A
    have hterm : ∀ c, sqNorm (halfPow A (k + 1) *ᵥ v c) ≤
        √(sqNorm (halfPow A k *ᵥ v c)) * √(sqNorm (halfPow A (k + 2) *ᵥ v c)) := by
      intro c
      rw [← Real.sqrt_mul <| sqNorm_nonneg _]
      refine Real.le_sqrt_of_sq_le ?_
      have heq : star (halfPow A k *ᵥ v c) ⬝ᵥ (halfPow A (k + 2) *ᵥ v c) =
          (sqNorm (halfPow A (k + 1) *ᵥ v c) : ℂ) := by
        rw [halfPow_add_two, ← Matrix.mulVec_mulVec, star_dotProduct_mulVec,
          Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec, ← halfPow,
          star_dotProduct_self]
      have := norm_star_dotProduct_sq_le (halfPow A k *ᵥ v c) (halfPow A (k + 2) *ᵥ v c)
      rwa [heq, Complex.norm_real, Real.norm_of_nonneg <| sqNorm_nonneg _] at this
    exact le_of_le_of_eq (pow_le_pow_left₀ (hm0 _) ((sum_le_sum fun c _ => hterm c).trans
              <| Real.sum_sqrt_mul_sqrt_le T (fun c => sqNorm_nonneg _) fun c => sqNorm_nonneg _) 2) <| by
          rw [mul_pow, Real.sq_sqrt <| hm0 _, Real.sq_sqrt <| hm0 _]
  have h := pow_le_of_logConvex hm0 hlog R
  have h0 : m 0 = ∑ c ∈ T, sqNorm (v c) := by simp [hm, halfPow]
  rwa [h0, show m 1 = ∑ c ∈ T, sqNorm (Aᴴ *ᵥ v c) by simp [hm, halfPow]] at h

/-! ### Cells -/

variable {β : Type*} [DecidableEq β]

omit [DecidableEq ι] in
/-- The moment `∑_P ⟨u_P, W^* W u_P⟩ = ∑_P ‖W u_P‖²`, where `u_P` is one at the indices of
position `P` and the left side sums the entries of `W^* W` between indices of equal
position. -/
theorem sum_ite_conjTranspose_mul (W : Matrix ι ι ℂ) (π : ι → β) :
    ∑ s, ∑ s', (if π s = π s' then (Wᴴ * W) s s' else 0) =
      ((∑ P ∈ univ.image π, sqNorm (W *ᵥ fun s => if π s = P then 1 else 0) : ℝ) : ℂ) := by
  -- `‖W u_P‖² = ⟨u_P, W^* W u_P⟩`
  have key : ∀ P, (sqNorm (W *ᵥ fun s => if π s = P then 1 else 0) : ℂ) =
      ∑ s, ∑ s', if π s = P then (if π s' = P then (Wᴴ * W) s s' else 0) else 0 := by
    intro P
    have h := star_dotProduct_mulVec Wᴴ (if π · = P then 1 else 0)
      (W *ᵥ fun s => if π s = P then 1 else 0)
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mulVec_mulVec] at h
    rw [← star_dotProduct_self, ← h]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    split_ifs <;> simp
  push_cast
  simp_rw [key]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s' _ => ?_
  rw [sum_ite_eq, ite_eq_left <| mem_image_of_mem π <| mem_univ s]
  by_cases h : π s = π s'
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right fun h' => h h'.symm, ite_eq_right h]

/-- PD §3.3 for an abstract matrix. The indices carry positions `π`, the positions carry
cells, `A` joins only cells at distance at most `w`, at most `N` positions lie in a cell, and
`f` is constant on positions with `|f|² ≤ σ`. Then
`|⟨f, A f⟩|^{2M} ≤ (2w + 1)^M ‖f‖^{2(2M - 1)} N σ |∑_P ⟨u_P, (A A^*)^M u_P⟩|`
with `M = R + 1`. -/
theorem norm_pow_le_of_cells (A : Matrix ι ι ℂ) (π : ι → β) (cell : β → ℤ) (f : ι → ℂ)
    {w N : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (R : ℕ)
    (hA : ∀ s s', A s s' ≠ 0 → |cell (π s) - cell (π s')| ≤ w)
    (hf : ∀ s s', π s = π s' → f s = f s')
    (hN : ∀ j, ((univ.image π).filter fun P => cell P = j).card ≤ N)
    (hfσ : ∀ s, ‖f s‖ ^ 2 ≤ σ) :
    ‖star f ⬝ᵥ (A *ᵥ f)‖ ^ (2 * (R + 1)) ≤
      (2 * w + 1) ^ (R + 1) * sqNorm f ^ (2 * R + 1) * (N * σ) *
        ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖ := by
  set Js := univ.image fun s => cell <| π s with hJs
  set Ps := univ.image π with hPs
  set fj : ℤ → ι → ℂ := fun j s => if cell (π s) = j then f s else 0 with hfj
  set gj : ℤ → ι → ℂ := fun j s => if |cell (π s) - j| ≤ w then f s else 0 with hgj
  set W := halfPow A <| R + 1 with hW
  set u : β → ι → ℂ := fun P s => if π s = P then 1 else 0 with hu
  -- split the pairing into cells; `A f` on cell `j` only sees the neighbours `g_j`
  have hsplit : star f ⬝ᵥ (A *ᵥ f) = ∑ j ∈ Js, star (fj j) ⬝ᵥ (A *ᵥ gj j) := by
    have hloc : ∀ s, (A *ᵥ gj (cell <| π s)) s = (A *ᵥ f) s := by
      intro s
      simp only [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun s' _ => ?_
      by_cases h : A s s' = 0
      · rw [h, zero_mul, zero_mul]
      · grind
    simp only [dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [hfj, Pi.star_apply, apply_ite star, star_zero, ite_mul, zero_mul]
    rw [sum_ite_eq, ite_eq_left <| mem_image_of_mem _ <| mem_univ s, hloc]
  -- Cauchy–Schwarz in each cell and over the cells
  have hcs : ‖star f ⬝ᵥ (A *ᵥ f)‖ ^ 2 ≤
      (∑ j ∈ Js, sqNorm (Aᴴ *ᵥ fj j)) * ∑ j ∈ Js, sqNorm (gj j) := by
    have h₁ : ∀ j, ‖star (fj j) ⬝ᵥ (A *ᵥ gj j)‖ ≤
        √(sqNorm (Aᴴ *ᵥ fj j)) * √(sqNorm <| gj j) := by
      intro j
      rw [star_dotProduct_mulVec, ← Real.sqrt_mul <| sqNorm_nonneg _]
      exact Real.le_sqrt_of_sq_le <| norm_star_dotProduct_sq_le _ _
    have h₂ := (norm_sum_le _ _).trans <| (sum_le_sum fun j _ => h₁ j).trans
      <| Real.sum_sqrt_mul_sqrt_le Js (fun j => sqNorm_nonneg _) fun j => sqNorm_nonneg _
    rw [hsplit]
    exact le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) <| by
          rw [mul_pow, Real.sq_sqrt <| sum_nonneg fun _ _ => sqNorm_nonneg _,
            Real.sq_sqrt <| sum_nonneg fun _ _ => sqNorm_nonneg _]
  -- bounded overlap: each index lies in at most `2w + 1` neighbourhoods
  have hoverlap : ∑ j ∈ Js, sqNorm (gj j) ≤ (2 * w + 1) * sqNorm f := by
    simp only [sqNorm, hgj]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun s _ => ?_
    simp_rw [apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ <| sq_nonneg _
    have hsub : Js.filter (|cell (π s) - ·| ≤ w) ⊆
        Icc (cell (π s) - w) (cell (π s) + w) := by
      intro j hj
      have := abs_le.1 (mem_filter.1 hj).2
      rw [mem_Icc]
      constructor <;> linarith
    have hcard := card_le_card hsub
    rw [Int.card_Icc, show cell (π s) + w + 1 - (cell (π s) - w) = ((2 * w + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast] at hcard
    exact_mod_cast hcard
  -- the cells partition `f`
  have hpart : ∑ j ∈ Js, sqNorm (fj j) = sqNorm f := by
    simp only [sqNorm, hfj]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp_rw [apply_ite (‖·‖ ^ 2), norm_zero, zero_pow two_ne_zero]
    rw [sum_ite_eq, ite_eq_left <| mem_image_of_mem _ <| mem_univ s]
  -- `f = F ∘ π`
  set F : β → ℂ := fun P => if h : ∃ s, π s = P then f h.choose else 0 with hF
  have hFπ : ∀ s, F (π s) = f s := by
    intro s
    have h : ∃ s', π s' = π s := ⟨s, rfl⟩
    rw [hF]
    dsimp only
    rw [dite_eq_left h]
    exact hf _ _ h.choose_spec
  -- compression in each cell
  have hcomp : ∀ j, sqNorm (W *ᵥ fj j) ≤
      (N * σ) * ∑ P ∈ Ps.filter (cell · = j), sqNorm (W *ᵥ u P) := by
    intro j
    have hfj' : fj j = ∑ P ∈ Ps.filter (cell · = j), F P • u P := by
      funext s
      simp only [hfj, hu, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [sum_ite_eq]
      by_cases h : cell (π s) = j
      · grind
      · grind
    rw [hfj', Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    refine (sqNorm_sum_smul_le _ _ _).trans
      <| mul_le_mul_of_nonneg_right ?_ <| sum_nonneg fun _ _ => sqNorm_nonneg _
    exact le_trans (sum_le_card_nsmul _ _ _ <| by
      intro P hP
      obtain ⟨s, -, rfl⟩ := mem_image.1 (mem_filter.1 hP).1
      rw [hFπ]
      exact hfσ s) <| by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN j) hσ
  -- the moment
  have hmom : ∑ j ∈ Js, ∑ P ∈ Ps.filter (cell · = j), sqNorm (W *ᵥ u P) =
      ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖ := by
    rw [sum_fiberwise_of_maps_to fun P hP => ?_, ← conjTranspose_halfPow_mul_halfPow,
      sum_ite_conjTranspose_mul, Complex.norm_real,
      Real.norm_of_nonneg <| sum_nonneg fun _ _ => sqNorm_nonneg _]
    obtain ⟨s, -, rfl⟩ := mem_image.1 hP
    exact mem_image_of_mem _ <| mem_univ s
  -- assemble
  have hhold := sum_sqNorm_pow_le A Js fj R
  rw [hpart] at hhold
  have hW' : ∑ j ∈ Js, sqNorm (W *ᵥ fj j) ≤ (N * σ) *
      ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖ := by
    rw [← hmom, mul_sum]
    exact sum_le_sum fun j _ => hcomp j
  calc _
      = _ := by rw [pow_mul]
    _ ≤ _ :=
        pow_le_pow_left₀ (sq_nonneg _) hcs _
    _ ≤ (sqNorm f ^ R * ((N * σ) *
          ‖∑ s, ∑ s', if π s = π s' then ((A * Aᴴ) ^ (R + 1)) s s' else 0‖)) *
          ((2 * w + 1) * sqNorm f) ^ (R + 1) :=
      le_of_eq_of_le (mul_pow _ _ _) <| by
        refine mul_le_mul (hhold.trans <| mul_le_mul_of_nonneg_left hW'
          <| pow_nonneg (sqNorm_nonneg _) _) (pow_le_pow_left₀
            (sum_nonneg fun _ _ => sqNorm_nonneg _) hoverlap _)
          (pow_nonneg (sum_nonneg fun _ _ => sqNorm_nonneg _) _) ?_
        exact mul_nonneg (pow_nonneg (sqNorm_nonneg _) _)
          <| mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hσ) <| norm_nonneg _
    _ = _ := by
        rw [mul_pow, show 2 * R + 1 = R + (R + 1) by ring, pow_add]
        ring

end

/-!
# The endpoint vector

The facts about `f = ᾱ_m β_{P₂}` used in PD §3.3 (`blueprint/one_sided_type_ii.md` §4,
Lemma 4.2).

* With disjoint bands the labels of a state are distinct primes dividing `P₁`, so the list
  product divides `P₁`.
* `f` is constant on the lists at a position: if `f ≠ 0` at one list, then `m = P₁ / G` is
  rough, so every label of another list divides `G`, and the two lists have the same labels
  in each group.
* `|f|² ≤ L^{4C}`, and `‖f‖² ≤ 64 σ U V` whenever `|f|² ≤ σ`: at a fixed list with product
  `G` there are at most `32 U / G` first coordinates `P₁ = G m` with `α_m ≠ 0`, and
  `∏_i V_i^{-M} ∑_{lists} 1 / G ≤ 1`.
-/

open Finset
variable {K : ℕ} {x : ℝ} {d : Data K} {Y d₀ : ℝ}

/-- The defining properties of a state. -/
theorem state_props (s : State x d Y d₀) :
    s.1.1 ∈ positions d Y d₀ ∧ (∀ i h, s.1.2 i h ∈ band x (d.a i)) ∧
      (∀ i, Function.Injective <| s.1.2 i) ∧ ∀ i h, s.1.2 i h ∣ s.1.1.1 := by
  have hs := s.2
  unfold states lists at hs
  grind

section
variable {J : ℕ} {p : Lists K J} {n : ℕ}
  (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
  (hband : ∀ i h, p i h ∈ band x (d.a i)) (hinj : ∀ i, Function.Injective <| p i)
include hdisj hband hinj

/-- With disjoint bands, the labels of a state are distinct across groups and slots. -/
theorem label_injective :
    Function.Injective fun ih : Fin K × Fin (J + 1) => p ih.1 ih.2 := by
  rintro ⟨i, h⟩ ⟨i', h'⟩ heq
  simp only at heq
  have hi : i = i' := by
    by_contra hne
    exact disjoint_left.1 (hdisj i i' hne) (hband i h) <| heq ▸ hband i' h'
  subst hi
  rw [hinj i heq]

/-- With disjoint bands, the list product of distinct band primes dividing `n` divides `n`. -/
theorem listProd_dvd_of_dvd (hdvd : ∀ i h, p i h ∣ n) : listProd p ∣ n := by
  have hg := label_injective hdisj hband hinj
  have himg : ∏ v ∈ univ.image fun ih : Fin K × Fin (J + 1) => p ih.1 ih.2, v =
      ∏ ih : Fin K × Fin (J + 1), p ih.1 ih.2 :=
    prod_image fun a _ b _ h => hg h
  unfold listProd
  rw [← Fintype.prod_prod_type' p, ← himg]
  refine prod_primes_dvd _ (fun a ha => ?_) fun a ha => ?_
  · obtain ⟨⟨i, h⟩, -, rfl⟩ := mem_image.1 ha
    exact TypeII.band_prime (hband i h) |>.prime
  grind

end

/-- With disjoint bands, the list product of a state divides `P₁`. -/
theorem listProd_dvd (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
    (s : State x d Y d₀) : listProd s.1.2 ∣ s.1.1.1 := by
  obtain ⟨-, hband, hinj, hdvd⟩ := state_props s
  exact listProd_dvd_of_dvd hdisj hband hinj hdvd

section
variable {C CX alo ahi g : ℝ} (hd : Admissible C CX alo ahi g x d)
  (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
  (hrough : ∀ i, ∀ p ∈ band x <| d.a i, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m) (hHm : 0 < d.Hm)
  {s s' : State x d Y d₀} (hpos : s.1.1 = s'.1.1)
include hd hdisj hrough hHm hpos

/-- If `α_{P₁ / G} ≠ 0` at one list with product `G`, then every list at the same position
has the product `G`. -/
theorem listProd_eq_of_alpha_ne_zero
    (hα : d.α (s.1.1.1 / listProd s.1.2) ≠ 0) : listProd s'.1.2 = listProd s.1.2 := by
  obtain ⟨-, hband, hinj, -⟩ := state_props s
  obtain ⟨-, hband', hinj', hdvd'⟩ := state_props s'
  set G := listProd s.1.2 with hG
  set m := s.1.1.1 / G
  obtain ⟨hm₁, -, hmr, -⟩ := hd.α_supp m hα
  have hm₀ : m ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hm₁
    linarith
  -- every label of `s'` in group `i` is a label of `s` in group `i`
  have hsub : ∀ i, univ.image (s'.1.2 i) ⊆ univ.image (s.1.2 i) := by
    intro i v hv
    obtain ⟨h, -, rfl⟩ := mem_image.1 hv
    have hpr := TypeII.band_prime (hband' i h) |>.prime
    have hdvdG : s'.1.2 i h ∣ G := by
      have h₁ : s'.1.2 i h ∣ G * m := by rw [← Nat.mul_div_cancel' (listProd_dvd hdisj s) |>.symm, hpos]; exact hdvd' i h
      exact hpr.dvd_or_dvd h₁ |>.resolve_right <| hrough i _ (hband' i h) m hm₀ hmr
    obtain ⟨i', -, hi'⟩ := hpr.exists_mem_finset_dvd hdvdG
    obtain ⟨h', -, hh'⟩ := hpr.exists_mem_finset_dvd hi'
    have heq := Nat.prime_dvd_prime_iff_eq (TypeII.band_prime <| hband' i h)
      (TypeII.band_prime <| hband i' h') |>.1 hh'
    have hii : i' = i := by
      by_contra hne
      exact disjoint_left.1 (hdisj i' i hne) (hband i' h') <| heq ▸ hband' i h
    subst hii
    exact mem_image.2 ⟨h', mem_univ _, heq.symm⟩
  -- both images have `J + 1` elements, so they agree
  have himage : ∀ i, univ.image (s'.1.2 i) = univ.image (s.1.2 i) := by
    intro i
    refine eq_of_subset_of_card_le (hsub i) ?_
    rw [card_image_of_injective _ <| hinj i, card_image_of_injective _ <| hinj' i]
  unfold listProd
  refine prod_congr rfl fun i _ => ?_
  have h₁ : ∏ v ∈ univ.image <| s'.1.2 i, v = ∏ h, s'.1.2 i h :=
    prod_image fun a _ b _ h => hinj' i h
  have h₂ : ∏ v ∈ univ.image <| s.1.2 i, v = ∏ h, s.1.2 i h :=
    prod_image fun a _ b _ h => hinj i h
  rw [← h₁, ← h₂, himage i]

/-- `f` is constant on the lists at a position. -/
theorem endVec_eq_of_pos_eq :
    endVec x d Y d₀ s = endVec x d Y d₀ s' := by
  unfold endVec
  by_cases hα : d.α (s.1.1.1 / listProd s.1.2) = 0
  · by_cases hα' : d.α (s'.1.1.1 / listProd s'.1.2) = 0
    · rw [hα, hα', star_zero, zero_mul, zero_mul]
    · rw [listProd_eq_of_alpha_ne_zero hd hdisj hrough hHm hpos.symm hα', hpos]
  · rw [listProd_eq_of_alpha_ne_zero hd hdisj hrough hHm hpos hα, hpos]

end

/-! ### Norms -/

/-- `|f|² ≤ L^{4C}`, from `|α|, |β| ≤ L^C`. -/
theorem norm_endVec_sq_le {C CX alo ahi g : ℝ} (hd : Admissible C CX alo ahi g x d)
    (hL : 0 < Real.log x) (s : State x d Y d₀) :
    ‖endVec x d Y d₀ s‖ ^ 2 ≤ Real.log x ^ (4 * C) := by
  have hα : ∀ m, ‖d.α m‖ ≤ Real.log x ^ C := by
    intro m
    by_cases h : d.α m = 0
    · rw [h, norm_zero]
      positivity
    · exact hd.α_supp m h |>.2.2.2
  have hβ : ∀ n, ‖d.β n‖ ≤ Real.log x ^ C := by
    intro n
    by_cases h : d.β n = 0
    · rw [h, norm_zero]
      positivity
    · exact hd.β_supp n h |>.2.2.2
  unfold endVec
  rw [norm_mul, norm_star]
  exact le_of_le_of_eq (pow_le_pow_left₀ (by positivity)
          (mul_le_mul (hα _) (hβ _) (norm_nonneg _) <| by positivity) 2) <| by
        rw [← Real.rpow_add hL, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
        congr 1
        push_cast
        ring

/-- `∏_i V_i ≥ 0`. -/
theorem bandMass_nonneg (x : ℝ) (d : Data K) : 0 ≤ d.bandMass x :=
  prod_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity

/-- The state measure is nonnegative. -/
theorem stateMass_nonneg (x : ℝ) (d : Data K) : 0 ≤ stateMass x d :=
  pow_nonneg (inv_nonneg.2 <| bandMass_nonneg x d) _

/-- `∏_i V_i^{-M} ∑_{lists} 1 / G ≤ 1`: dropping distinctness, the sum is `∏_i V_i^M`. -/
theorem stateMass_mul_sum_inv_listProd_le (x : ℝ) (d : Data K) :
    stateMass x d * ∑ p ∈ lists x d <| padCount x, ((listProd p : ℕ) : ℝ)⁻¹ ≤ 1 := by
  set J := padCount x
  have hsum : ∑ p ∈ lists x d J, ((listProd p : ℕ) : ℝ)⁻¹ ≤ d.bandMass x ^ (J + 1) := by
    calc _ ≤ ∏ i, ∑ q ∈ Fintype.piFinset fun _ : Fin <| J + 1 => band x <| d.a i,
            ∏ h, ((q h : ℕ) : ℝ)⁻¹ :=
        le_of_le_of_eq (by
          refine (sum_congr rfl fun p _ => ?_).trans_le
            <| sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity
          unfold listProd
          push_cast
          simp_rw [prod_inv_distrib]) (prod_univ_sum (fun i => Fintype.piFinset fun _ : Fin <| J + 1 => band x <| d.a i)
            fun _ q => ∏ h, ((q h : ℕ) : ℝ)⁻¹).symm
      _ = d.bandMass x ^ (J + 1) :=
        Eq.trans (prod_congr rfl fun i _ =>
            (prod_univ_sum (fun _ : Fin <| J + 1 => band x <| d.a i)
              fun _ r => ((r : ℕ) : ℝ)⁻¹).symm) <| by
          unfold Data.bandMass harmonicMass
          rw [← prod_pow]
          simp
  calc _ ≤ ((d.bandMass x)⁻¹ * d.bandMass x) ^ (J + 1) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hsum <| stateMass_nonneg x d) (mul_pow _ _ _).symm
    _ ≤ 1 := by
        rcases eq_or_ne (d.bandMass x) 0 with h | h
        · grind
        · rw [inv_mul_cancel₀ h, one_pow]

/-- `#(ℕ ∩ [a, b]) ≤ b - a + 1`. -/
theorem card_Icc_ceil_floor_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Icc ⌈a⌉₊ ⌊b⌋₊ |>.card : ℝ) ≤ b - a + 1 := by
  have h := Nat.card_Icc ⌈a⌉₊ ⌊b⌋₊
  rcases (show (Icc ⌈a⌉₊ ⌊b⌋₊).card + ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 ∨ (Icc ⌈a⌉₊ ⌊b⌋₊).card = 0 by omega)
    with h₁ | h₁
  · have h₂ : (Icc ⌈a⌉₊ ⌊b⌋₊ |>.card : ℝ) + ⌈a⌉₊ ≤ ⌊b⌋₊ + 1 := by exact_mod_cast h₁
    linarith [Nat.le_ceil a, Nat.floor_le (ha.trans hab)]
  · rw [h₁, Nat.cast_zero]
    linarith

/-- PD (3.18): `‖f‖² ≤ 64 σ U V` when `|f|² ≤ σ`, with `U = d₀ Y H_m` and `V = H_n`. -/
theorem stateMass_mul_sqNorm_endVec_le {C CX alo ahi g : ℝ}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
    (hHm : 1 ≤ d.Hm) (hHn : 1 ≤ d.Hn) (hd₀Y : 0 < d₀ * Y) {σ : ℝ} (hσ : 0 ≤ σ)
    (hfσ : ∀ s, ‖endVec x d Y d₀ s‖ ^ 2 ≤ σ) :
    stateMass x d * sqNorm (endVec x d Y d₀) ≤ 64 * σ * (d₀ * Y * d.Hm * d.Hn) := by
  set U := d₀ * Y * d.Hm with hU
  have hU₀ : 0 < U := mul_pos hd₀Y <| by linarith
  set e : (ℕ × ℕ) × Lists K (padCount x) → ℝ :=
    fun s => if d.α (s.1.1 / listProd s.2) ≠ 0 then σ else 0 with he
  have he₀ : ∀ s, 0 ≤ e s := fun s => by
    positivity
  -- pointwise, `|f|² ≤ σ` where `α_m ≠ 0`
  have h₁ : sqNorm (endVec x d Y d₀) ≤ ∑ s ∈ states x d Y d₀, e s := by
    unfold sqNorm
    rw [← sum_coe_sort (states x d Y d₀) e]
    refine sum_le_sum fun s _ => ?_
    by_cases hα : d.α (s.1.1.1 / listProd s.1.2) = 0
    · rw [show endVec x d Y d₀ s = 0 by
          unfold endVec
          rw [hα, star_zero, zero_mul], norm_zero, zero_pow two_ne_zero]
      exact he₀ _
    · grind
  -- at a fixed list with product `G`, at most `(32 U / G) (2 V)` positions contribute
  have h₂ : ∀ p ∈ lists x d <| padCount x, ∑ P ∈ positions d Y d₀,
      (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0) ≤
        64 * σ * (U * d.Hn) * ((listProd p : ℕ) : ℝ)⁻¹ := by
    intro p hp
    unfold lists at hp
    rw [mem_filter, Fintype.mem_piFinset] at hp
    have hband : ∀ i h, p i h ∈ band x (d.a i) := fun i h => Fintype.mem_piFinset.1 (hp.1 i) h
    set G := listProd p with hG
    have hG₀' : (0 : ℝ) < G := Nat.cast_pos.2 <| prod_pos fun i _ => prod_pos fun h _ =>
      TypeII.band_prime (hband i h) |>.pos
    set A₁ := Icc ⌈U⌉₊ ⌊16 * U⌋₊ |>.filter fun n => G ∣ n ∧ d.α (n / G) ≠ 0 with hA₁
    set A₂ := Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊ with hA₂
    -- the contributing positions lie in `A₁ × A₂`
    have hcount : ∑ P ∈ positions d Y d₀, (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0) ≤
        σ * ((A₁.card : ℝ) * A₂.card) := by
      calc ∑ P ∈ positions d Y d₀, (if ∀ i h, p i h ∣ P.1 then e (P, p) else 0)
          ≤ ∑ P ∈ positions d Y d₀, (if P ∈ A₁ ×ˢ A₂ then σ else 0) := by
            refine sum_le_sum fun P hP => ?_
            unfold positions at hP
            rw [mem_filter, mem_product] at hP
            by_cases hQ : ∀ i h, p i h ∣ P.1
            · rw [ite_eq_left hQ]
              simp only [he]
              by_cases hα : d.α (P.1 / G) = 0
              · grind
              · rw [ite_eq_left hα, ite_eq_left]
                rw [mem_product, hA₁, mem_filter]
                exact ⟨⟨hP.1.1, listProd_dvd_of_dvd hdisj hband hp.2 hQ, hα⟩, hP.1.2⟩
            · grind
        _ = σ * ((positions d Y d₀ ∩ A₁ ×ˢ A₂).card : ℝ) := by
            rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ σ * ((A₁.card : ℝ) * A₂.card) := by
            refine mul_le_mul_of_nonneg_left ?_ hσ
            rw [← Nat.cast_mul, ← card_product]
            exact_mod_cast card_le_card inter_subset_right
    -- `#A₂ ≤ 2V`
    have hA₂card : (A₂.card : ℝ) ≤ 2 * d.Hn := by
      have := card_Icc_ceil_floor_le (by linarith : 0 ≤ d.Hn) (by linarith : d.Hn ≤ 2 * d.Hn)
      linarith
    -- `#A₁ G ≤ 32 U`: `n ↦ n / G` is injective into `[H_m, 2H_m]`, and `G H_m ≤ 16 U`
    have hA₁card : (A₁.card : ℝ) * G ≤ 32 * U := by
      rcases A₁.eq_empty_or_nonempty with h | ⟨n₀, hn₀⟩
      · rw [h, card_empty, Nat.cast_zero, zero_mul]
        positivity
      have hmaps : ∀ n ∈ A₁, n / G ∈ Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊ := by
        intro n hn
        obtain ⟨h₁, h₂, -, -⟩ := hd.α_supp _ (mem_filter.1 hn).2.2
        rw [mem_Icc]
        exact ⟨Nat.ceil_le.2 h₁, Nat.le_floor h₂⟩
      have hinj : Set.InjOn (· / G) A₁ := by
        intro n hn n' hn' h
        simp only at h
        rw [← Nat.div_mul_cancel (mem_filter.1 hn).2.1,
          ← Nat.div_mul_cancel (mem_filter.1 hn').2.1, h]
      have hcard : (A₁.card : ℝ) ≤ (Icc ⌈d.Hm⌉₊ ⌊2 * d.Hm⌋₊).card := by
        exact_mod_cast card_le_card_of_injOn _ hmaps hinj
      have hIcc := card_Icc_ceil_floor_le (by linarith : 0 ≤ d.Hm) (by linarith : d.Hm ≤ 2 * d.Hm)
      have hGHm : (G : ℝ) * d.Hm ≤ 16 * U := by
        obtain ⟨hn₀I, hn₀G, hn₀α⟩ := mem_filter.1 hn₀
        obtain ⟨h₁, -, -, -⟩ := hd.α_supp _ hn₀α
        have hn₀16 : (n₀ : ℝ) ≤ 16 * U :=
          Nat.le_floor_iff (by positivity) |>.1 (mem_Icc.1 hn₀I).2
        have hn₀eq : (n₀ : ℝ) = G * (n₀ / G : ℕ) := by
          exact_mod_cast Nat.mul_div_cancel' hn₀G |>.symm
        nlinarith
      nlinarith
    calc _ ≤ σ * (32 * U * (G : ℝ)⁻¹ * (2 * d.Hn)) :=
        le_trans hcount <| by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hA₂card (Nat.cast_nonneg _)
            <| by positivity) hσ
          rw [← div_eq_mul_inv, le_div_iff₀ hG₀']
          exact hA₁card
      _ = _ := by ring
  -- sum over the lists
  have h₃ : ∑ s ∈ states x d Y d₀, e s ≤
      64 * σ * (U * d.Hn) * ∑ p ∈ lists x d <| padCount x, ((listProd p : ℕ) : ℝ)⁻¹ := by
    unfold states
    rw [sum_filter, sum_product_right, mul_sum]
    exact sum_le_sum h₂
  calc _ ≤ 64 * σ * (U * d.Hn) *
          (stateMass x d * ∑ p ∈ lists x d <| padCount x, ((listProd p : ℕ) : ℝ)⁻¹) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (h₁.trans h₃) <| stateMass_nonneg x d) <| by ring
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (stateMass_mul_sum_inv_listProd_le x d) <| by positivity
    _ = _ := by ring

end Erdos408.OneSided
