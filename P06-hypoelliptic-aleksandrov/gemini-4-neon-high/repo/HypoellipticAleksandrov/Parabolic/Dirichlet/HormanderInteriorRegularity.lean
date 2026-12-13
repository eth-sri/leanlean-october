module

public import HypoellipticAleksandrov.KineticAleksandrov.HormanderBridge
public import HypoellipticAleksandrov.Parabolic.ScalarClassical
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Parabolic interior regularity via Hörmander hypoellipticity

Smooth Cholesky factorization reduces any uniformly parabolic operator
`∂ₜ + a : D² + b · ∇ + c` with smooth coefficients to a Hörmander sum of
squares whose generators already span the full tangent space. Applying
`Hormander.Interface.exists_smooth_aeRepresentative` yields interior `C^∞`
regularity directly for both variational solutions and uniform limits of
classical solutions.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace

namespace HypoellipticAleksandrov.Parabolic.Dirichlet
open PDE

variable {d : ℕ}

/-! ## Part 1: Smooth Cholesky factorization -/

/-- Column-by-column lower-triangular Cholesky factor `L` of a matrix `M`. -/
def choleskyCol (M : Mat d) : (j : ℕ) → Fin d → ℝ
  | j =>
    if hj : j < d then
      let s := M ⟨j, hj⟩ ⟨j, hj⟩ - ∑ k : Fin j, (choleskyCol M k.1 ⟨j, hj⟩) ^ 2
      let diag := Real.sqrt s
      fun i =>
        if i.1 < j then 0
        else if i.1 = j then diag
        else (M i ⟨j, hj⟩ - ∑ k : Fin j, choleskyCol M k.1 i * choleskyCol M k.1 ⟨j, hj⟩) / diag
    else 0
termination_by j => j

section
variable (M : Mat d)
include M

/-- The Cholesky factor `L` of `M`, with `L i j = choleskyCol M j i`. -/
def choleskyL : Mat d :=
  fun i j => choleskyCol M j.1 i

theorem choleskyL_eq_zero_of_lt {i j : Fin d} (hij : i < j) :
    choleskyL M i j = 0 := by
  unfold choleskyL
  rw [choleskyCol]
  simp [j.2, hij]

theorem choleskyL_diag (j : Fin d) :
    choleskyL M j j = Real.sqrt (M j j - ∑ k : Fin j.1, (choleskyL M j ⟨k.1, k.2.trans j.2⟩) ^ 2) := by
  unfold choleskyL
  rw [choleskyCol]
  simp [j.2]

theorem choleskyL_of_gt {i j : Fin d} (hji : j < i) :
    choleskyL M i j =
      (M i j - ∑ k : Fin j.1, choleskyL M i ⟨k.1, k.2.trans j.2⟩ * choleskyL M j ⟨k.1, k.2.trans j.2⟩) /
        choleskyL M j j := by
  have hne := Nat.ne_of_gt hji
  rw [choleskyL_diag]
  unfold choleskyL
  rw [choleskyCol]
  simp [j.2, not_lt.2 hji.le, hne]

end

/-- Backward substitution for an upper-triangular system `∑_{p < j} L_{p,k} ξ_p = -L_{j,k}` (`k < j`). -/
private def backSub (L : Mat d) (j : Fin d) : (t : ℕ) → ℝ
  | t =>
    if ht : t < j.1 then
      let p : Fin d := ⟨j.1 - 1 - t, by omega⟩
      (-L j p - ∑ m : Fin t, L ⟨j.1 - 1 - m.1, by omega⟩ p * backSub L j m.1) / L p p
    else 0
termination_by t => t

section
variable {lam : ℝ} (hlam : 0 < lam) {M : Mat d} (hM : lam • (1 : Mat d) ≤ M)
include hlam hM

private theorem cholesky_ind :
    ∀ n : ℕ, n ≤ d →
      (∀ k : Fin d, k.1 < n →
        lam ≤ M k k - ∑ r : Fin k.1, (choleskyL M k ⟨r.1, r.2.trans k.2⟩) ^ 2) ∧
      (∀ i j : Fin d, min i.1 j.1 < n →
        ∑ r : Fin (min i.1 j.1 + 1),
          choleskyL M i ⟨r.1, by omega⟩ * choleskyL M j ⟨r.1, by omega⟩ = M i j) := by
  have hSymm : M.IsSymm := by
    have h1 := (Matrix.le_iff.mp hM).isHermitian
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      star_trivial, smul_eq_mul, eq_comm (a := j)] at hij
    simp only [Matrix.transpose_apply]
    linarith
  have hQuad : ∀ ξ : Vec d, lam * (∑ i : Fin d, ξ i ^ 2) ≤ ∑ i : Fin d, ∑ j : Fin d, ξ i * M i j * ξ j := by
    intro ξ
    have h0 := (Matrix.le_iff.mp hM).dotProduct_mulVec_nonneg ξ
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, sub_nonneg] at h0
    refine le_trans (le_of_eq ?_) (h0.trans (le_of_eq ?_))
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  intro n
  induction n with
  | zero => intro _; exact ⟨fun k hk => by omega, fun i j hij => by omega⟩
  | succ m ih =>
    intro hmd
    obtain ⟨hdiag_prev, hmul_prev⟩ := ih (by omega)
    let j : Fin d := ⟨m, hmd⟩
    -- Prove the diagonal positivity at column m
    have hdiag_m : lam ≤ M j j - ∑ r : Fin m, (choleskyL M j ⟨r.1, by omega⟩) ^ 2 := by
      have hpos : ∀ r : Fin m, 0 < choleskyL M ⟨r.1, by omega⟩ ⟨r.1, by omega⟩ := fun r => by
        rw [choleskyL_diag]
        exact Real.sqrt_pos.2 (lt_of_lt_of_le hlam (hdiag_prev ⟨r.1, by omega⟩ r.2))
      -- Define ξ supported on {0, ..., m} with ξ_m = 1 and ∑_{p < m} L_{p,k} ξ_p = -L_{m,k}
      let ξ : Vec d := fun p =>
        if hp : p.1 < m then backSub (choleskyL M) j (m - 1 - p.1)
        else if p.1 = m then 1 else 0
      have hξ_eq : ∀ k : Fin m,
          ∑ p : Fin m, choleskyL M ⟨p.1, by omega⟩ ⟨k.1, by omega⟩ * ξ ⟨p.1, by omega⟩ =
            -choleskyL M j ⟨k.1, by omega⟩ := by
        intro ⟨k, hk⟩
        -- Strong downward induction via t = m - 1 - k
        suffices ∀ t : ℕ, (ht : t < m) →
            ∑ p : Fin m, choleskyL M ⟨p.1, by omega⟩ ⟨m - 1 - t, by omega⟩ *
              ξ ⟨p.1, by omega⟩ = -choleskyL M j ⟨m - 1 - t, by omega⟩ by
          have h1 := this (m - 1 - k) (by omega)
          have h2 : m - 1 - (m - 1 - k) = k := by omega
          simpa [h2] using h1
        intro t ht
        let p0 : Fin d := ⟨m - 1 - t, by omega⟩
        -- Split sum: terms with p < p0 vanish because L_{p, p0} = 0; p = p0 gives L_{p0, p0} * backSub t
        have hsplit : ∑ p : Fin m, choleskyL M ⟨p.1, by omega⟩ p0 * ξ ⟨p.1, by omega⟩ =
            choleskyL M p0 p0 * ξ p0 +
              ∑ r : Fin t, choleskyL M ⟨m - 1 - r.1, by omega⟩ p0 *
                ξ ⟨m - 1 - r.1, by omega⟩ := by
          have h0 : ∑ p : Fin m, choleskyL M ⟨p.1, by omega⟩ p0 * ξ ⟨p.1, by omega⟩ =
              ∑ p ∈ Finset.univ.filter (fun p : Fin m => p0.1 ≤ p.1),
                choleskyL M ⟨p.1, by omega⟩ p0 * ξ ⟨p.1, by omega⟩ := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
            rw [choleskyL_eq_zero_of_lt M hp, zero_mul]
          rw [h0]
          have hmem : (⟨p0.1, by dsimp [p0]; omega⟩ : Fin m) ∈
              Finset.univ.filter (fun p : Fin m => p0.1 ≤ p.1) := by
            simp
          rw [← Finset.add_sum_erase _ _ hmem]
          congr 1
          refine Finset.sum_bij (fun (p : Fin m) hp => ⟨m - 1 - p.1, by
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
                Fin.ext_iff, p0] at hp; omega⟩) ?_ ?_ ?_ ?_
          · intro p _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            have h : m - 1 - p₁.1 = m - 1 - p₂.1 := congrArg Fin.val heq
            ext; omega
          · intro r _
            refine ⟨⟨m - 1 - r.1, by omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
                Fin.ext_iff, p0]
              omega
            · apply Fin.ext; dsimp; omega
          · intro p hp
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have h1 : m - 1 - (m - 1 - p.1) = p.1 := by omega
            congr 1 <;> [congr 1; congr 1] <;> ext <;> exact h1.symm
        rw [hsplit]
        have hξp0 : ξ p0 = backSub (choleskyL M) j t := by
          simp only [ξ, p0, show m - 1 - t < m by omega, ↓reduceDIte, show m - 1 - (m - 1 - t) = t by omega]
        have hξr : ∀ r : Fin t, ξ ⟨m - 1 - r.1, by omega⟩ = backSub (choleskyL M) j r.1 := fun r => by
          simp only [ξ, show m - 1 - r.1 < m by omega, ↓reduceDIte, show m - 1 - (m - 1 - r.1) = r.1 by omega]
        rw [hξp0]
        simp_rw [hξr]
        rw [backSub]
        simp only [j, ht, ↓reduceDIte]
        have hne : choleskyL M p0 p0 ≠ 0 := (hpos ⟨m - 1 - t, by omega⟩).ne'
        field_simp [p0, hne]
        ring
      -- Now evaluate ξᵀ M ξ = M j j - ∑_{r < m} L_{j, r}^2
      have hquad_eq : ∑ p : Fin d, ∑ q : Fin d, ξ p * M p q * ξ q =
          M j j - ∑ r : Fin m, (choleskyL M j ⟨r.1, by omega⟩) ^ 2 := by
        have hzero : ∀ p : Fin d, m < p.1 → ξ p = 0 := fun p hp => by
          simp [ξ, not_lt.2 hp.le, hp.ne']
        have hξj : ξ j = 1 := by simp [ξ, j]
        have hsplit1 : ∀ f : Fin d → ℝ, (∀ p : Fin d, m < p.1 → f p = 0) →
            ∑ p : Fin d, f p = f j + ∑ p : Fin m, f ⟨p.1, by omega⟩ := fun f hf => by
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun p : Fin d => p.1 ≤ m))
            (Finset.subset_univ _) (fun p _ hp => hf p (by simpa using hp))]
          rw [← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.filter (fun p : Fin d => p.1 ≤ m) by simp [j])]
          congr 1
          refine Finset.sum_bij (fun p hp => ⟨p.1, by
              simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
                Fin.ext_iff, j] at hp; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.1, by omega⟩, by simp [j, Fin.ext_iff]; omega, rfl⟩)
            (fun _ _ => rfl)
        have hM_eq : ∀ (p q : Fin d), min p.1 q.1 < m →
            M p q = ∑ r : Fin m, choleskyL M p ⟨r.1, by omega⟩ * choleskyL M q ⟨r.1, by omega⟩ := by
          intro p q hpq
          rw [← hmul_prev p q hpq]
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun r : Fin m => r.1 ≤ min p.1 q.1))
            (Finset.subset_univ _) (fun r _ hr => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hr
              rcases lt_or_ge p.1 q.1 with h | h
              · rw [choleskyL_eq_zero_of_lt M (i := p) (Fin.lt_def.2 (by dsimp; omega)), zero_mul]
              · rw [choleskyL_eq_zero_of_lt M (i := q) (Fin.lt_def.2 (by dsimp; omega)), mul_zero])]
          refine Finset.sum_bij (fun r hr => ⟨r.1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.1, by omega⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff]
              have h := Nat.lt_succ_iff.1 r.2
              exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hsplit1 _ (fun p hp => by simp [hzero p hp])]
        rw [hsplit1 _ (fun q hq => by simp [hzero q hq])]
        have hinner : ∀ p : Fin m,
            ∑ q : Fin d, ξ ⟨p.1, by omega⟩ * M ⟨p.1, by omega⟩ q * ξ q =
              ξ ⟨p.1, by omega⟩ * M ⟨p.1, by omega⟩ j * ξ j +
                ∑ q : Fin m, ξ ⟨p.1, by omega⟩ * M ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ * ξ ⟨q.1, by omega⟩ :=
          fun p => hsplit1 _ (fun q hq => by simp [hzero q hq])
        simp_rw [hinner, hξj, one_mul, mul_one, Finset.sum_add_distrib]
        have hcross : ∑ p : Fin m, M j ⟨p.1, by omega⟩ * ξ ⟨p.1, by omega⟩ =
            -∑ r : Fin m, (choleskyL M j ⟨r.1, by omega⟩) ^ 2 := by
          have h1 : ∀ p : Fin m, M j ⟨p.1, by omega⟩ * ξ ⟨p.1, by omega⟩ =
              ∑ r : Fin m, choleskyL M j ⟨r.1, by omega⟩ *
                (choleskyL M ⟨p.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨p.1, by omega⟩) := fun p => by
            rw [hM_eq j ⟨p.1, by omega⟩ (by simp [j]), Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun r _ => by
            rw [← Finset.mul_sum, hξ_eq r]; ring
        have hcross2 : ∑ p : Fin m, ξ ⟨p.1, by omega⟩ * M ⟨p.1, by omega⟩ j =
            -∑ r : Fin m, (choleskyL M j ⟨r.1, by omega⟩) ^ 2 := by
          rw [← hcross]
          refine Finset.sum_congr rfl fun p _ => by
            rw [mul_comm, hSymm.apply j ⟨p.1, by omega⟩]
        have hbb : ∑ p : Fin m, ∑ q : Fin m,
              ξ ⟨p.1, by omega⟩ * M ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ * ξ ⟨q.1, by omega⟩ =
            ∑ r : Fin m, (choleskyL M j ⟨r.1, by omega⟩) ^ 2 := by
          have h1 : ∀ p q : Fin m,
              ξ ⟨p.1, by omega⟩ * M ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ * ξ ⟨q.1, by omega⟩ =
              ∑ r : Fin m,
                (choleskyL M ⟨p.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨p.1, by omega⟩) *
                (choleskyL M ⟨q.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨q.1, by omega⟩) := fun p q => by
            rw [hM_eq ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ (by simp), Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp_rw [h1]
          calc ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m,
                (choleskyL M ⟨p.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨p.1, by omega⟩) *
                (choleskyL M ⟨q.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨q.1, by omega⟩)
              = ∑ p : Fin m, ∑ r : Fin m, ∑ q : Fin m,
                (choleskyL M ⟨p.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨p.1, by omega⟩) *
                (choleskyL M ⟨q.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨q.1, by omega⟩) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ r : Fin m, ∑ p : Fin m, ∑ q : Fin m,
                (choleskyL M ⟨p.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨p.1, by omega⟩) *
                (choleskyL M ⟨q.1, by omega⟩ ⟨r.1, by omega⟩ * ξ ⟨q.1, by omega⟩) := Finset.sum_comm
            _ = ∑ r : Fin m, (choleskyL M j ⟨r.1, by omega⟩) ^ 2 := by
                refine Finset.sum_congr rfl fun r _ => ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hξ_eq r]
                ring
        rw [hcross, hcross2, hbb]; ring
      have hge := hQuad ξ
      have hξ_norm : 1 ≤ ∑ p : Fin d, ξ p ^ 2 := by
        have h1 :=
          Finset.single_le_sum (fun p _ => sq_nonneg (ξ p)) (Finset.mem_univ j)
        have h2 : ξ j = 1 := by simp [ξ, j]
        simpa [h2] using h1
      nlinarith
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | heq
      · exact hdiag_prev k hlt
      · have hkj : k = j := Fin.ext heq
        subst hkj; exact hdiag_m
    · intro p q hpq
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hpq) with hlt | heq
      · exact hmul_prev p q hlt
      · -- min p.1 q.1 = m
        have hre : ∑ r : Fin (min p.1 q.1 + 1),
              choleskyL M p ⟨r.1, by omega⟩ * choleskyL M q ⟨r.1, by omega⟩ =
            ∑ r : Fin (m + 1), choleskyL M p ⟨r.1, by omega⟩ * choleskyL M q ⟨r.1, by omega⟩ :=
          Finset.sum_bij (fun r _ => ⟨r.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        rw [hre, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hpos_m : 0 < choleskyL M j j := by
          rw [choleskyL_diag]; exact Real.sqrt_pos.2 (lt_of_lt_of_le hlam hdiag_m)
        have hne := hpos_m.ne'
        rcases lt_trichotomy p.1 q.1 with hlt | hpeq | hgt
        · have hp : p = j := Fin.ext (by dsimp [j]; omega)
          subst hp
          have hqj := hlt
          change ∑ i : Fin m, choleskyL M j ⟨i.1, by omega⟩ * choleskyL M q ⟨i.1, by omega⟩ +
              choleskyL M j j * choleskyL M q j = M j q
          rw [choleskyL_of_gt M hqj, hSymm.apply j q]
          have hsum_eq : ∑ x : Fin m, choleskyL M j ⟨x.1, by omega⟩ * choleskyL M q ⟨x.1, by omega⟩ =
              ∑ x : Fin j.1, choleskyL M q ⟨x.1, x.2.trans j.2⟩ * choleskyL M j ⟨x.1, x.2.trans j.2⟩ :=
            Finset.sum_congr rfl fun x _ => mul_comm _ _
          rw [hsum_eq]; field_simp [hne]; ring
        · have hp : p = j := Fin.ext (by dsimp [j]; omega)
          have hq : q = j := Fin.ext (by dsimp [j]; omega)
          subst hp; subst hq
          change ∑ i : Fin m, choleskyL M j ⟨i.1, by omega⟩ * choleskyL M j ⟨i.1, by omega⟩ +
              choleskyL M j j * choleskyL M j j = M j j
          have hsq : choleskyL M j j * choleskyL M j j =
              M j j - ∑ x : Fin j.1, (choleskyL M j ⟨x.1, x.2.trans j.2⟩) ^ 2 := by
            rw [choleskyL_diag, Real.mul_self_sqrt (le_trans hlam.le hdiag_m)]
          rw [hsq]
          have hsum_eq : ∑ x : Fin m, choleskyL M j ⟨x.1, by omega⟩ * choleskyL M j ⟨x.1, by omega⟩ =
              ∑ x : Fin j.1, (choleskyL M j ⟨x.1, x.2.trans j.2⟩) ^ 2 :=
            Finset.sum_congr rfl fun x _ => (sq _).symm
          rw [hsum_eq]; ring
        · have hq : q = j := Fin.ext (by dsimp [j]; omega)
          subst hq
          have hpj := hgt
          change ∑ i : Fin m, choleskyL M p ⟨i.1, by omega⟩ * choleskyL M j ⟨i.1, by omega⟩ +
              choleskyL M p j * choleskyL M j j = M p j
          rw [choleskyL_of_gt M hpj]
          field_simp [hne]; ring

theorem choleskyL_diag_pos (j : Fin d) : 0 < choleskyL M j j := by
  rw [choleskyL_diag]
  exact Real.sqrt_pos.2 (lt_of_lt_of_le hlam ((cholesky_ind hlam hM d le_rfl).1 j j.2))

theorem choleskyL_mul_transpose (i j : Fin d) :
    ∑ k : Fin d, choleskyL M i k * choleskyL M j k = M i j := by
  have h1 := (cholesky_ind hlam hM d le_rfl).2 i j (by omega)
  rw [← h1, ← Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin d => k.1 ≤ min i.1 j.1))
    (Finset.subset_univ _) (fun k _ hk => by
      simp at hk
      rcases lt_or_ge i.1 j.1 with h | h
      · rw [choleskyL_eq_zero_of_lt M (i := i) (Fin.lt_def.2 (by omega)), zero_mul]
      · rw [choleskyL_eq_zero_of_lt M (i := j) (Fin.lt_def.2 (by omega)), mul_zero])]
  refine Finset.sum_bij (fun k hk => ⟨k.1, by
      simp at hk; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun r _ => ⟨⟨r.1, by omega⟩, by
      simp
      have h := Nat.lt_succ_iff.1 r.2
      exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩, rfl⟩)
    (fun _ _ => rfl)

end

theorem choleskyL_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {S : Set E} {lam : ℝ} (hlam : 0 < lam) {A : E → Mat d}
    (hA : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A z i j) S)
    (hLower : ∀ z ∈ S, lam • (1 : Mat d) ≤ A z) :
    ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => choleskyL (A z) i j) S := by
  suffices ∀ n : ℕ, ∀ i j : Fin d, j.1 < n → ContDiffOn ℝ (⊤ : ℕ∞) (fun z => choleskyL (A z) i j) S by
    intro i j; exact this d i j j.2
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro i j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | heq
    · exact ih i j hlt
    · have hsub : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun z => A z j j - ∑ k : Fin j.1, (choleskyL (A z) j ⟨k.1, k.2.trans j.2⟩) ^ 2) S :=
        (hA j j).sub (ContDiffOn.sum fun k _ => (ih j ⟨k.1, k.2.trans j.2⟩ (by dsimp; omega)).pow 2)
      have hdiag : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => choleskyL (A z) j j) S := by
        have hEq :=
          funext fun z => choleskyL_diag (A z) j
        rw [hEq]
        exact hsub.sqrt fun z hz => (lt_of_lt_of_le hlam ((cholesky_ind hlam (hLower z hz) d le_rfl).1 j j.2)).ne'
      rcases lt_trichotomy i j with hij | rfl | hji
      · simpa [choleskyL_eq_zero_of_lt _ hij] using (contDiffOn_const (c := (0 : ℝ)))
      · exact hdiag
      · have hEq : (fun z => choleskyL (A z) i j) = fun z =>
            (A z i j - ∑ k : Fin j.1, choleskyL (A z) i ⟨k.1, k.2.trans j.2⟩ *
              choleskyL (A z) j ⟨k.1, k.2.trans j.2⟩) / choleskyL (A z) j j :=
          funext fun z => choleskyL_of_gt (A z) hji
        rw [hEq]
        refine ((hA i j).sub (ContDiffOn.sum fun k _ =>
          (ih i ⟨k.1, k.2.trans j.2⟩ (by dsimp; omega)).mul
          (ih j ⟨k.1, k.2.trans j.2⟩ (by dsimp; omega)))).div hdiag fun z hz =>
            (choleskyL_diag_pos hlam (hLower z hz) j).ne'

theorem choleskyL_columns_span {lam : ℝ} (hlam : 0 < lam) {M : Mat d}
    (hM : lam • (1 : Mat d) ≤ M) :
    Submodule.span ℝ (Set.range (fun j : Fin d => (fun i : Fin d => choleskyL M i j))) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (fun j : Fin d => (fun i : Fin d => choleskyL M i j)))
  change S = ⊤
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin d, v i • basisVec i := by
    ext k; simp [basisVec, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  suffices ∀ t : ℕ, ∀ i : Fin d, d - 1 - i.1 ≤ t → basisVec i ∈ S by
    exact this d i (by omega)
  intro t
  induction t with
  | zero =>
    intro i hi
    have hcol : (fun k : Fin d => choleskyL M k i) = choleskyL M i i • basisVec i := by
      ext k
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · simp [choleskyL_eq_zero_of_lt M hlt, basisVec, hlt.ne]
      · simp [basisVec]
      · omega
    have hmem : choleskyL M i i • basisVec i ∈ S := hcol ▸ Submodule.subset_span ⟨i, rfl⟩
    have hne : choleskyL M i i ≠ 0 := (choleskyL_diag_pos hlam hM i).ne'
    simpa [smul_smul, inv_mul_cancel₀ hne] using Submodule.smul_mem S (choleskyL M i i)⁻¹ hmem
  | succ t ih =>
    intro i hi
    have hcol : (fun k : Fin d => choleskyL M k i) =
        choleskyL M i i • basisVec i +
          ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k), choleskyL M k i • basisVec k := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, basisVec,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · simp [choleskyL_eq_zero_of_lt M hlt, hlt.ne, not_lt.2 hlt.le]
      · simp
      · simp [hgt, hgt.ne']
    have hmem_col : (fun k : Fin d => choleskyL M k i) ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hmem_tail : ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        choleskyL M k i • basisVec k ∈ S :=
      Submodule.sum_mem S fun k hk => by
        simp at hk
        exact Submodule.smul_mem S _ (ih k (by have : i.1 < k.1 := hk; omega))
    have hmem : choleskyL M i i • basisVec i ∈ S := by
      have := Submodule.sub_mem S hmem_col hmem_tail
      rwa [hcol, add_sub_cancel_right] at this
    have hne := (choleskyL_diag_pos hlam hM i).ne'
    simpa [smul_smul, inv_mul_cancel₀ hne] using Submodule.smul_mem S (choleskyL M i i)⁻¹ hmem

/-! ## Part 2: Parabolic Hörmander vector fields and integration by parts -/

/-- Continuous linear equivalence between `TimeVelocity d = ℝ × Vec d` and `Vec (d + 1)`. -/
def tvEquivVec (d : ℕ) : TimeVelocity d ≃L[ℝ] Vec (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => Fin.cons z.1 z.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      map_add' := fun _ _ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      map_smul' := fun _ _ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }

@[simp] theorem tvEquivVec_apply_zero (z : TimeVelocity d) :
    tvEquivVec d z 0 = z.1 := rfl

@[simp] theorem tvEquivVec_apply_succ (z : TimeVelocity d) (i : Fin d) :
    tvEquivVec d z i.succ = z.2 i := rfl

@[simp] theorem tvEquivVec_symm_apply (x : Vec (d + 1)) :
    (tvEquivVec d).symm x = (x 0, fun i => x i.succ) := rfl

theorem measurePreserving_tvEquivVec (d : ℕ) :
    MeasurePreserving (tvEquivVec d) volume volume := by
  have h := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have heq : ⇑(tvEquivVec d) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm := by
    funext ⟨t, y⟩; ext i
    refine Fin.cases ?_ ?_ i <;> simp [tvEquivVec, MeasurableEquiv.piFinSuccAbove]
  rwa [heq]

section
variable (a : TimeVelocity d → Mat d)
include a

/-- The drift correction `driftL_j = ∑_{k,i} L_{ik} ∂_i L_{jk}` turning `∑ X_k²` into `a : D²`. -/
def choleskyDrift (x : Vec (d + 1)) : Vec d :=
  fun j => ∑ k : Fin d, ∑ i : Fin d,
    choleskyL (a ((tvEquivVec d).symm x)) i k *
      fderiv ℝ (fun z => choleskyL (a ((tvEquivVec d).symm z)) j k) x (basisVec i.succ)

/-- The `d + 1` Hörmander vector fields representing `∂ₜ + a : D² + b · ∇`. -/
def parabolicHormanderFields
    (b : TimeVelocity d → Vec d) : Fin (d + 1) → Vec (d + 1) → Vec (d + 1) :=
  Fin.cons
    (fun x => Fin.cons 1 (fun j => b ((tvEquivVec d).symm x) j - choleskyDrift a x j))
    (fun k x => Fin.cons 0 (fun i => choleskyL (a ((tvEquivVec d).symm x)) i k))

end

section
variable {D : Set (TimeVelocity d)}

theorem parabolicHormanderFields_contDiffOn (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {a : TimeVelocity d → Mat d} {b : TimeVelocity d → Vec d}
    (ha : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a z i j) D)
    (hb : ∀ j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b z j) D)
    (hLower : ∀ z ∈ D, lam • (1 : Mat d) ≤ a z) :
    ∀ m : Fin (d + 1),
      ContDiffOn ℝ (⊤ : ℕ∞) (parabolicHormanderFields a b m) ((tvEquivVec d).symm ⁻¹' D) := by
  let U := (tvEquivVec d).symm ⁻¹' D
  have hU : IsOpen U := hD.preimage (tvEquivVec d).symm.continuous
  have hL :=
    choleskyL_contDiffOn hlam
      (fun i j => (ha i j).comp (tvEquivVec d).symm.contDiff.contDiffOn (fun _ hx => hx))
      (fun x hx => hLower _ hx)
  refine Fin.cases ?_ ?_
  · rw [contDiffOn_pi]
    refine Fin.cases ?_ ?_
    · exact contDiffOn_const
    · intro j
      have hbj : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => b ((tvEquivVec d).symm x) j) U :=
        (hb j).comp (tvEquivVec d).symm.contDiff.contDiffOn (fun _ hx => hx)
      have hdr : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => choleskyDrift a x j) U :=
        ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ => (hL i k).mul
          (((hL j k).fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU (by simp)).clm_apply contDiffOn_const)
      exact hbj.sub hdr
  · intro k
    rw [contDiffOn_pi]
    refine Fin.cases contDiffOn_const (fun i => hL i k)

theorem parabolicHormanderFields_spans
    {lam : ℝ} (hlam : 0 < lam) {a : TimeVelocity d → Mat d} {b : TimeVelocity d → Vec d}
    (hLower : ∀ z ∈ D, lam • (1 : Mat d) ≤ a z) :
    KineticAleksandrov.LieAlgebraSpansOn ((tvEquivVec d).symm ⁻¹' D)
      (parabolicHormanderFields a b) := by
  intro x hx
  let X := parabolicHormanderFields a b
  let S := Submodule.span ℝ (Set.range (fun w : KineticAleksandrov.LieWord d =>
    KineticAleksandrov.LieWord.eval X w x))
  change S = ⊤
  rw [eq_top_iff]
  have hgen : ∀ m : Fin (d + 1), X m x ∈ S := fun m =>
    Submodule.subset_span ⟨.generator m, rfl⟩
  -- Every purely spatial vector (0, w) lies in S
  have hsp : ∀ w : Vec d, Fin.cons (0 : ℝ) w ∈ S := by
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range (fun k : Fin d =>
        (fun i : Fin d => choleskyL (a ((tvEquivVec d).symm x)) i k))) := by
      rw [choleskyL_columns_span hlam (hLower _ hx)]; trivial
    let emb : Vec d →ₗ[ℝ] Vec (d + 1) :=
      { toFun := fun u => Fin.cons (0 : ℝ) u
        map_add' := fun _ _ => by ext i; refine Fin.cases (by simp) (fun _ => rfl) i
        map_smul' := fun _ _ => by ext i; refine Fin.cases (by simp) (fun _ => rfl) i }
    have hmem : emb w ∈ Submodule.map emb (Submodule.span ℝ (Set.range (fun k : Fin d =>
        (fun i : Fin d => choleskyL (a ((tvEquivVec d).symm x)) i k)))) :=
      Submodule.mem_map_of_mem hw
    rw [Submodule.map_span] at hmem
    refine Submodule.span_le.mpr ?_ hmem
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hgen k.succ
  intro v _
  have hv : v = v 0 • X 0 x +
      Fin.cons 0 (fun i => v i.succ - v 0 * (X 0 x) i.succ) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [X, parabolicHormanderFields]
    · intro j; simp [X, parabolicHormanderFields]
  rw [hv]
  exact Submodule.add_mem S (Submodule.smul_mem S _ (hgen 0)) (hsp _)

/-- Pointwise identity: `hormanderAdjointTest` of `parabolicHormanderFields` equals the
explicit parabolic formal adjoint `-∂ₜφ + ∑_{j,i} ∂ⱼ∂ᵢ(aᵢⱼ φ) - ∑ⱼ ∂ⱼ(bⱼ φ) + c φ`. -/
theorem hormanderAdjointTest_parabolic_eq (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam)
    {a : TimeVelocity d → Mat d} {b : TimeVelocity d → Vec d} {c : TimeVelocity d → ℝ}
    (ha : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a z i j) D)
    (hb : ∀ j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b z j) D)
    (hLower : ∀ z ∈ D, lam • (1 : Mat d) ≤ a z)
    (φ : Vec (d + 1) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {x : Vec (d + 1)} (hx : x ∈ (tvEquivVec d).symm ⁻¹' D) :
    KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields a b)
        (fun z => c ((tvEquivVec d).symm z)) φ x =
      -fderiv ℝ φ x (basisVec 0) +
      ∑ j : Fin d, fderiv ℝ (fun z =>
        ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w) i j * φ w) z
          (basisVec i.succ)) x (basisVec j.succ) -
      ∑ j : Fin d, fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ) +
      c ((tvEquivVec d).symm x) * φ x := by
  let U := (tvEquivVec d).symm ⁻¹' D
  have hU : IsOpen U := hD.preimage (tvEquivVec d).symm.continuous
  let L : Vec (d + 1) → Mat d := fun z => choleskyL (a ((tvEquivVec d).symm z))
  have hL : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L z i j) U :=
    choleskyL_contDiffOn hlam
      (fun i j => (ha i j).comp (tvEquivVec d).symm.contDiff.contDiffOn (fun _ hz => hz))
      (fun z hz => hLower _ hz)
  have hhb : ∀ j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b ((tvEquivVec d).symm z) j) U :=
    fun j => (hb j).comp (tvEquivVec d).symm.contDiff.contDiffOn (fun _ hz => hz)
  have hdiv_pi : ∀ (V : Vec (d + 1) → Vec (d + 1)) (z : Vec (d + 1)),
      (∀ m, DifferentiableAt ℝ (fun w => V w m) z) →
      KineticAleksandrov.euclideanDivergence V z =
        ∑ m : Fin (d + 1), fderiv ℝ (fun w => V w m) z (basisVec m) := fun V z hV => by
    unfold KineticAleksandrov.euclideanDivergence
    rw [(hasFDerivAt_pi.2 fun r => (hV r).hasFDerivAt).fderiv]
    simp
  -- Step 1: Inner divergence div(φ • X_{k+1}) = ∑_i ∂_i (L_{ik} φ)
  have hinner_div : ∀ (k : Fin d) (z : Vec (d + 1)), z ∈ U →
      KineticAleksandrov.euclideanDivergence
        (fun q => φ q • parabolicHormanderFields a b k.succ q) z =
      ∑ i : Fin d, fderiv ℝ (fun w => L w i k * φ w) z (basisVec i.succ) := by
    intro k z hz
    rw [hdiv_pi _ z (Fin.cases (by simp [parabolicHormanderFields]) (fun i =>
      (hφ.differentiable (by simp) z).fun_mul
        ((hL i k).contDiffAt (hU.mem_nhds hz) |>.differentiableAt (by simp))))]
    rw [Fin.sum_univ_succ]
    simp only [parabolicHormanderFields, Fin.cons_succ, Fin.cons_zero, Pi.smul_apply, smul_eq_mul,
      mul_zero, fderiv_const_apply, zero_apply, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; congr 1; funext w; ring
  -- Step 2: Key identity on U: ∑_i ∂_i (a_{ij} φ) = choleskyDrift a j * φ + ∑_k L_{jk} * div(φ X_{k+1})
  have hkey : ∀ (j : Fin d),
      (fun z => ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w) i j * φ w) z
          (basisVec i.succ)) =ᶠ[nhds x]
      (fun z => choleskyDrift a z j * φ z +
        ∑ k : Fin d, KineticAleksandrov.euclideanDivergence
          (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) := by
    intro j
    filter_upwards [hU.mem_nhds hx] with z hz
    have hmul : ∀ i : Fin d, (fun w => a ((tvEquivVec d).symm w) i j * φ w) =ᶠ[nhds z]
        (fun w => ∑ k : Fin d, L w j k * (L w i k * φ w)) := fun i => by
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [← choleskyL_mul_transpose hlam (hLower _ hw) i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hterm : ∀ i : Fin d,
        fderiv ℝ (fun w => a ((tvEquivVec d).symm w) i j * φ w) z (basisVec i.succ) =
        ∑ k : Fin d, (fderiv ℝ (fun w => L w j k) z (basisVec i.succ) * (L z i k * φ z) +
          L z j k * fderiv ℝ (fun w => L w i k * φ w) z (basisVec i.succ)) := fun i => by
      rw [(hmul i).fderiv_eq]
      have hd1 : ∀ k : Fin d, DifferentiableAt ℝ (fun w => L w j k) z := fun k =>
        ((hL j k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hd2 : ∀ k : Fin d, DifferentiableAt ℝ (fun w => L w i k * φ w) z := fun k =>
        (((hL i k).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).fun_mul (hφ.differentiable (by simp) z)
      rw [fderiv_fun_sum (fun k _ => (hd1 k).fun_mul (hd2 k))]
      simp
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fderiv_fun_mul (hd1 k) (hd2 k)]
      simp
      ring
    simp_rw [hterm, Finset.sum_add_distrib, hinner_div _ z hz, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      simp only [choleskyDrift, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  -- Step 3: Differentiate hkey in direction j.succ and combine with -div(φ X_0)
  have hX0 : KineticAleksandrov.euclideanDivergence
      (fun y => φ y • parabolicHormanderFields a b 0 y) x =
      fderiv ℝ φ x (basisVec 0) +
      ∑ j : Fin d, fderiv ℝ (fun z => (b ((tvEquivVec d).symm z) j - choleskyDrift a z j) * φ z) x
        (basisVec j.succ) := by
    have hcd0 := parabolicHormanderFields_contDiffOn hD hlam ha hb hLower 0
    rw [hdiv_pi (fun y => φ y • parabolicHormanderFields a b 0 y) x (fun m =>
      (hφ.differentiable (by simp) x).fun_mul
        (((contDiffOn_pi.1 hcd0 m).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)))]
    rw [Fin.sum_univ_succ]
    simp only [parabolicHormanderFields, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
      mul_one]
    congr 1; refine Finset.sum_congr rfl fun j _ => by congr 1; congr 1; funext z; ring
  have hinner_cd : ∀ k : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z =>
      KineticAleksandrov.euclideanDivergence
        (fun q => φ q • parabolicHormanderFields a b k.succ q) z) U := fun k => by
    refine ContDiffOn.congr (f := fun z => ∑ i : Fin d, fderiv ℝ (fun w => L w i k * φ w) z (basisVec i.succ))
      (ContDiffOn.sum fun i _ =>
        (((hL i k).mul hφ.contDiffOn).fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU (by simp)).clm_apply
          contDiffOn_const) (fun z hz => hinner_div k z hz)
  have hXk : ∀ k : Fin d,
      KineticAleksandrov.euclideanDivergence
        (fun y => KineticAleksandrov.euclideanDivergence
          (fun q => φ q • parabolicHormanderFields a b k.succ q) y •
          parabolicHormanderFields a b k.succ y) x =
      ∑ j : Fin d, fderiv ℝ (fun z => KineticAleksandrov.euclideanDivergence
          (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) x
        (basisVec j.succ) := by
    intro k
    rw [hdiv_pi _ x (Fin.cases (by simp [parabolicHormanderFields]) (fun j =>
      ((hinner_cd k).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp)).fun_mul
        ((hL j k).contDiffAt (hU.mem_nhds hx) |>.differentiableAt (by simp))))]
    rw [Fin.sum_univ_succ]
    simp [parabolicHormanderFields, L]
  unfold KineticAleksandrov.hormanderAdjointTest
  rw [hX0]
  simp_rw [hXk]
  rw [Finset.sum_comm]
  have hdiff_j : ∀ j : Fin d,
      fderiv ℝ (fun z => ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w) i j * φ w) z
          (basisVec i.succ)) x (basisVec j.succ) -
      fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ) =
      -fderiv ℝ (fun z => (b ((tvEquivVec d).symm z) j - choleskyDrift a z j) * φ z) x
        (basisVec j.succ) +
      ∑ k : Fin d, fderiv ℝ (fun z => KineticAleksandrov.euclideanDivergence
          (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) x
        (basisVec j.succ) := by
    intro j
    rw [(hkey j).fderiv_eq]
    have hdr_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => choleskyDrift a z j) U :=
      ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ => (hL i k).mul
        (((hL j k).fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU (by simp)).clm_apply contDiffOn_const)
    have hd_dr : DifferentiableAt ℝ (fun z => choleskyDrift a z j * φ z) x :=
      ((hdr_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fun_mul (hφ.differentiable (by simp) x)
    have hd_b : DifferentiableAt ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x :=
      (((hhb j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fun_mul (hφ.differentiable (by simp) x)
    have hd_k : ∀ k : Fin d, DifferentiableAt ℝ (fun z =>
        KineticAleksandrov.euclideanDivergence
          (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) x := fun k =>
      (((hinner_cd k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).fun_mul
        (((hL j k).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    have hsum_fderiv : fderiv ℝ (fun z => choleskyDrift a z j * φ z +
          ∑ k : Fin d, KineticAleksandrov.euclideanDivergence
            (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) x (basisVec j.succ) =
        fderiv ℝ (fun z => choleskyDrift a z j * φ z) x (basisVec j.succ) +
        ∑ k : Fin d, fderiv ℝ (fun z => KineticAleksandrov.euclideanDivergence
            (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) x (basisVec j.succ) := by
      rw [fderiv_fun_add hd_dr (DifferentiableAt.fun_sum fun k _ => hd_k k),
        fderiv_fun_sum (fun k _ => hd_k k)]
      simp
    have hsub_fderiv : fderiv ℝ (fun z => (b ((tvEquivVec d).symm z) j - choleskyDrift a z j) * φ z) x
          (basisVec j.succ) =
        fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ) -
        fderiv ℝ (fun z => choleskyDrift a z j * φ z) x (basisVec j.succ) := by
      have heq : (fun z => (b ((tvEquivVec d).symm z) j - choleskyDrift a z j) * φ z) =
          fun z => b ((tvEquivVec d).symm z) j * φ z - choleskyDrift a z j * φ z :=
        funext fun z => sub_mul _ _ _
      rw [heq, fderiv_fun_sub hd_b hd_dr]; simp
    rw [hsum_fderiv, hsub_fderiv]; ring
  have hsum_comb : ∑ j : Fin d, (fderiv ℝ (fun z => ∑ i : Fin d, fderiv ℝ (fun w => a ((tvEquivVec d).symm w) i j * φ w) z
        (basisVec i.succ)) x (basisVec j.succ) -
      fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ)) =
      -(∑ j : Fin d, fderiv ℝ (fun z => (b ((tvEquivVec d).symm z) j - choleskyDrift a z j) * φ z) x
        (basisVec j.succ)) +
      ∑ j : Fin d, ∑ k : Fin d, fderiv ℝ (fun z => KineticAleksandrov.euclideanDivergence
          (fun q => φ q • parabolicHormanderFields a b k.succ q) z * L z j k) x
        (basisVec j.succ) := by
    simp_rw [hdiff_j, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib] at hsum_comb
  linarith

end

/-! ## Part 3: Integration by parts for `C¹,²` functions and uniform-limit regularity -/

private lemma continuous_mul_test {N : ℕ} {U : Set (Vec N)} (hU : IsOpen U)
    {f g : Vec N → ℝ} (hf : ContinuousOn f U) (hg : Continuous g) (hgs : tsupport g ⊆ U) :
    Continuous (fun x => f x * g x) :=
  continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.EventuallyEq.symm (by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds (fun h => hx (hgs h))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]))

/-- Fundamental lemma of calculus of variations on an open set `U ⊆ ℝ^N`. -/
theorem eq_zero_of_integral_mul_test_eq_zero {N : ℕ} {U : Set (Vec N)} (hU : IsOpen U)
    {h : Vec N → ℝ} (hh : ContinuousOn h U)
    (hint : ∀ φ : Vec N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∫ x in U, h x * φ x) = 0) :
    ∀ x ∈ U, h x = 0 := by
  intro x₀ hx₀; by_contra hne
  wlog hpos : 0 < h x₀ generalizing h with H
  · exact absurd (H hh.neg (fun φ hφ hcs hts => by
      simpa only [Pi.neg_apply, neg_mul, integral_neg, neg_eq_zero] using hint φ hφ hcs hts)
      (by simp [hne]) (by simp; exact lt_of_le_of_ne (not_lt.1 hpos) hne)) (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hh.isOpen_inter_preimage hU isOpen_Ioi) x₀ ⟨hx₀, hpos⟩
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hts : tsupport b ⊆ U := b.tsupport_eq.subset.trans fun y hy =>
    (hball (Metric.closedBall_subset_ball (by dsimp [b]; linarith) hy)).1
  have hzero := hint b b.contDiff b.hasCompactSupport hts
  have hnonneg : ∀ y ∈ U, 0 ≤ h y * b y := fun y _ => by
    by_cases hyb : y ∈ Metric.ball x₀ (r / 2)
    · exact mul_nonneg (hball (Metric.ball_subset_ball (by linarith) hyb)).2.le b.nonneg
    · have : b y = 0 := by_contra fun h0 => hyb (b.support_eq ▸ Function.mem_support.2 h0)
      simp [this]
  have hcont_hb := continuous_mul_test hU hh b.continuous hts
  have hhb_pos : 0 < h x₀ * b x₀ := by
    simpa [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [b]; positivity))] using hpos
  have hset_pos := (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hU.measurableSet).2 (Filter.Eventually.of_forall hnonneg))
    (hcont_hb.integrable_of_hasCompactSupport b.hasCompactSupport.mul_left).integrableOn).2 <|
    lt_of_lt_of_le ((hU.inter (isOpen_lt continuous_const hcont_hb)).measure_pos volume ⟨x₀, hx₀, hhb_pos⟩)
      (measure_mono fun y ⟨hyU, hypos⟩ => ⟨ne_of_gt hypos, hyU⟩)
  linarith

/-- Coordinate integration by parts on an open set `U ⊆ ℝⁿ`. -/
theorem integral_mul_fderiv_coord_eq_neg {n : ℕ} {U : Set (Vec n)} (hU : IsOpen U)
    (k : Fin n) {f df g : Vec n → ℝ}
    (hf : ContinuousOn f U) (hdf : ContinuousOn df U)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ U)
    (hd : ∀ x ∈ U, HasDerivAt (fun s => f (Function.update x k s)) (df x) (x k)) :
    (∫ x in U, f x * fderiv ℝ g x (basisVec k)) = -∫ x in U, df x * g x := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    let F1 : Vec (m + 1) → ℝ := fun x => df x * g x + f x * fderiv ℝ g x (basisVec k)
    have hcont1 := continuous_mul_test hU hdf hg.continuous hgs
    have hcont2 := continuous_mul_test hU hf ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
      ((tsupport_fderiv_apply_subset ℝ (basisVec k)).trans hgs)
    have hint1 : Integrable (fun x => df x * g x) volume := hcont1.integrable_of_hasCompactSupport hgc.mul_left
    have hint2 : Integrable (fun x => f x * fderiv ℝ g x (basisVec k)) volume :=
      hcont2.integrable_of_hasCompactSupport ((hgc.fderiv_apply (𝕜 := ℝ) (basisVec k)).mul_left)
    have h0 : ∫ x in U, F1 x = 0 := by
      have hcompl : ∀ x ∉ U, F1 x = 0 := fun x hx => by
        simp [F1, image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h)),
          image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ g y (basisVec k))
            (fun h => hx (hgs (tsupport_fderiv_apply_subset ℝ (basisVec k) h)))]
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k
      have hintF : Integrable (fun p => F1 (e.symm p)) (volume.prod volume) :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (hint1.add hint2)
      rw [← hmp.symm.integral_comp' (g := F1),
        show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
        integral_prod_symm _ hintF]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_)
      change (∫ s : ℝ, F1 (e.symm (s, y))) = 0
      obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Vec (m + 1))
      let M := max R 0 + 1
      have hM : 0 < M := by dsimp [M]; positivity
      have he_symm : ∀ (s : ℝ) (i : Fin (m + 1)), e.symm (s, y) i = k.insertNth (α := fun _ => ℝ) s y i := fun _ _ => rfl
      have hupd : ∀ s t : ℝ, Function.update (e.symm (s, y)) k t = e.symm (t, y) := fun s t => by
        ext i; refine k.succAboveCases (by simp [he_symm]) (fun r => by simp [he_symm]) i
      have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ => e.symm (t, y)) (basisVec k) s := fun s =>
        hasDerivAt_pi.2 (k.succAboveCases (by simpa [he_symm, basisVec] using hasDerivAt_id' s) fun r => by
          simpa [he_symm, basisVec, Fin.succAbove_ne] using hasDerivAt_const s (y r))
      have hcont_e : Continuous (fun s : ℝ => e.symm (s, y)) :=
        continuous_iff_continuousAt.2 fun t => (hline t).continuousAt
      have hvan : ∀ s : ℝ, M ≤ |s| → g (e.symm (s, y)) = 0 := fun s hs => by
        by_contra hne
        have hmem := hR (subset_tsupport g hne); rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have hk := (norm_le_pi_norm (e.symm (s, y)) k).trans hmem
        have heval : e.symm (s, y) k = s := Fin.insertNth_apply_same (α := fun _ => ℝ) k s y
        rw [heval, Real.norm_eq_abs] at hk; linarith [le_max_left R 0]
      let p : ℝ → ℝ := fun s => f (e.symm (s, y)) * g (e.symm (s, y))
      have hderiv_p : ∀ s : ℝ, HasDerivAt p (F1 (e.symm (s, y))) s := fun s => by
        by_cases hs : e.symm (s, y) ∈ U
        · have hgd := (hg.differentiable (by simp) (e.symm (s, y))).hasFDerivAt.comp_hasDerivAt s (hline s)
          have hfd := hd (e.symm (s, y)) hs
          rw [show e.symm (s, y) k = s from Fin.insertNth_apply_same (α := fun _ => ℝ) k s y,
            show (fun t => f (Function.update (e.symm (s, y)) k t)) = fun t => f (e.symm (t, y)) from
              funext fun t => congrArg f (hupd s t)] at hfd
          simpa [p, F1] using hfd.fun_mul hgd
        · have hev : p =ᶠ[nhds s] 0 := by
            filter_upwards [(hcont_e.isOpen_preimage _ (isClosed_tsupport g).isOpen_compl).mem_nhds
              (fun h => hs (hgs h))] with t ht
            simp [p, image_eq_zero_of_notMem_tsupport ht]
          rw [hcompl _ hs]; exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      have hF_van : ∀ s ∉ Set.Icc (-M) M, F1 (e.symm (s, y)) = 0 := fun s hs => by
        have hlt : M < |s| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs
          rcases hs with h | h <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;> linarith
        exact (hderiv_p s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hlt] with t ht
          simp [p, hvan t ht.le]))
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hF_van,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv_p s)
          (((hcont1.add hcont2).comp hcont_e).intervalIntegrable _ _)]
      simp [p, hvan M (by rw [abs_of_pos hM]), hvan (-M) (by rw [abs_neg, abs_of_pos hM])]
    rw [integral_add hint1.integrableOn hint2.integrableOn] at h0; linarith

section
variable {D : Set (TimeVelocity d)} (hD : IsOpen D)
include hD

/-- Integration by parts in `t` for a function differentiable in `t` with continuous `scalarTimeDerivative`. -/
theorem integral_mul_fderiv_time_eq_neg
    {w : TimeVelocity d → ℝ}
    (hw_cont : ContinuousOn w D)
    (hw_diff : ∀ z ∈ D, DifferentiableAt ℝ (fun r => w (r, z.2)) z.1)
    (hw_dt : ContinuousOn (scalarTimeDerivative w) D)
    {φ : Vec (d + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' D) :
    (∫ x in (tvEquivVec d).symm ⁻¹' D, w ((tvEquivVec d).symm x) * fderiv ℝ φ x (basisVec 0)) =
      -∫ x in (tvEquivVec d).symm ⁻¹' D, scalarTimeDerivative w ((tvEquivVec d).symm x) * φ x :=
  integral_mul_fderiv_coord_eq_neg (hD.preimage (tvEquivVec d).symm.continuous) 0
    (hw_cont.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx)
    (hw_dt.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx) hφ hφc hφs fun x hx => by
      have heq : (fun s => w ((tvEquivVec d).symm (Function.update x 0 s))) =
          fun s => w (s, ((tvEquivVec d).symm x).2) := funext fun s => congrArg w
        (Prod.ext (by simp [tvEquivVec_symm_apply]) (funext fun i => by simp [tvEquivVec_symm_apply]))
      rw [heq]; exact (hw_diff _ hx).hasDerivAt

/-- Spatial integration by parts in direction `j : Fin d` for a `C¹`-in-space function on open `D`. -/
theorem integral_mul_fderiv_spatial_eq_neg
    (j : Fin d) {w : TimeVelocity d → ℝ}
    (hw_cont : ContinuousOn w D)
    (hw_diff : ∀ z ∈ D, ContDiffAt ℝ 1 (fun y => w (z.1, y)) z.2)
    (hw_grad : ContinuousOn (fun z => scalarSpatialGradient w z j) D)
    {φ : Vec (d + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' D) :
    (∫ x in (tvEquivVec d).symm ⁻¹' D, w ((tvEquivVec d).symm x) * fderiv ℝ φ x (basisVec j.succ)) =
      -∫ x in (tvEquivVec d).symm ⁻¹' D, scalarSpatialGradient w ((tvEquivVec d).symm x) j * φ x :=
  integral_mul_fderiv_coord_eq_neg (hD.preimage (tvEquivVec d).symm.continuous) j.succ
    (hw_cont.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx)
    (hw_grad.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx) hφ hφc hφs fun x hx => by
      have hline : HasDerivAt (fun s : ℝ => Function.update (((tvEquivVec d).symm x).2) j s) (basisVec j) (x j.succ) :=
        hasDerivAt_pi.2 fun i => by
          by_cases hij : i = j
          · subst hij; simpa [basisVec] using hasDerivAt_id' (x i.succ)
          · simpa [basisVec, Function.update_of_ne hij, Pi.single_eq_of_ne hij] using hasDerivAt_const (x j.succ) (x i.succ)
      have heq : (fun s => w ((tvEquivVec d).symm (Function.update x j.succ s))) =
          fun s => w (((tvEquivVec d).symm x).1, Function.update (((tvEquivVec d).symm x).2) j s) := funext fun s => by
        congr 1; apply Prod.ext
        · simp [tvEquivVec_symm_apply, Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · ext i; simp [tvEquivVec_symm_apply, Function.update_apply]
      have hupd : Function.update (((tvEquivVec d).symm x).2) j (x j.succ) = ((tvEquivVec d).symm x).2 := by
        ext i; by_cases hij : i = j <;> simp [tvEquivVec_symm_apply, Function.update_apply, hij]
      rw [heq]
      have hfd := ((hw_diff _ hx).differentiableAt (by simp)).hasFDerivAt
      rw [← hupd] at hfd
      have hres := hfd.comp_hasDerivAt (x j.succ) hline
      rw [hupd] at hres; exact hres

private theorem contDiff_mul_test
    {f : TimeVelocity d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D)
    {φ : Vec (d + 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' D) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => f ((tvEquivVec d).symm x) * φ x) :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ (tvEquivVec d).symm ⁻¹' D
    · exact ((hf.comp (tvEquivVec d).symm.contDiff.contDiffOn (fun _ hz => hz)).contDiffAt
        ((hD.preimage (tvEquivVec d).symm.continuous).mem_nhds hx)).mul hφ.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hx (hφs h))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy])

end

theorem integrableOn_mul_test {U : Set (Vec (d + 1))} (hU : IsOpen U)
    {f g : Vec (d + 1) → ℝ} (hf : ContinuousOn f U) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ U) :
    IntegrableOn (fun x => f x * g x) U volume :=
  ((continuous_mul_test hU hf hg hgs).integrable_of_hasCompactSupport hgc.mul_left).integrableOn

section
variable {D : Set (TimeVelocity d)} (hD : IsOpen D)
include hD

private theorem integral_parabolic_ibp_c12_a
    {a : TimeVelocity d → Mat d}
    (ha : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a z i j) D)
    {w : TimeVelocity d → ℝ} (hw : IsScalarC12On w D)
    {φ : Vec (d + 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' D) (j : Fin d) :
    (∫ x in (tvEquivVec d).symm ⁻¹' D, w ((tvEquivVec d).symm x) * fderiv ℝ (fun z =>
      ∑ i : Fin d, fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z
        (basisVec i.succ)) x (basisVec j.succ)) =
    ∑ i : Fin d, ∫ x in (tvEquivVec d).symm ⁻¹' D,
      a ((tvEquivVec d).symm x) i j * scalarSpatialHessian w ((tvEquivVec d).symm x) i j * φ x := by
  let U := (tvEquivVec d).symm ⁻¹' D
  have hU := hD.preimage (tvEquivVec d).symm.continuous
  have hcd_aij := fun i => contDiff_mul_test hD (ha i j) hφ hφs
  have hcd_d1 := fun i => ((hcd_aij i).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (contDiff_const (c := basisVec i.succ))
  have hts_d1_φ : ∀ i : Fin d, tsupport
      (fun z => fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z (basisVec i.succ)) ⊆ tsupport φ :=
    fun _ => (tsupport_fderiv_apply_subset ℝ _).trans tsupport_mul_subset_right
  have hts_sum_φ : tsupport
      (fun z => ∑ i : Fin d, fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z (basisVec i.succ)) ⊆ tsupport φ :=
    closure_minimal (fun x hx => by_contra fun hnot => hx (Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z (basisVec i.succ))
        fun hi => hnot (hts_d1_φ i hi))) (isClosed_tsupport φ)
  rw [integral_mul_fderiv_spatial_eq_neg hD j hw.continuousOn
    (fun z hz => (hw.2.2.1 z hz).of_le (by norm_num))
    ((continuous_apply j).comp_continuousOn hw.2.2.2.2.1)
    ((ContDiff.sum fun i _ => hcd_d1 i).of_le (by simp))
    (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) hts_sum_φ) (hts_sum_φ.trans hφs)]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => by
    exact integrableOn_mul_test hU
      (((continuous_apply j).comp_continuousOn hw.2.2.2.2.1).comp (tvEquivVec d).symm.continuous.continuousOn fun _ hz => hz)
      (hcd_d1 i).continuous ((hφc.mul_left).fderiv_apply (𝕜 := ℝ) (basisVec i.succ)) ((hts_d1_φ i).trans hφs)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hgj_grad : ∀ z ∈ D, scalarSpatialGradient (fun q => scalarSpatialGradient w q j) z i = scalarSpatialHessian w z i j := fun z hz => by
    unfold scalarSpatialGradient scalarSpatialHessian classicalGradient
    have h2 := (hw.2.2.1 z hz).fderiv_right (m := (1 : ℕ∞)) (by norm_num)
    have hdiff_grad : DifferentiableAt ℝ (fun v : Vec d => classicalGradient (fun y => w (z.1, y)) v) z.2 :=
      differentiableAt_pi.2 fun _ => (h2.clm_apply contDiffAt_const).differentiableAt (by simp)
    exact congrArg (fun f => f (basisVec i))
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp z.2 hdiff_grad.hasFDerivAt).fderiv)
  rw [integral_mul_fderiv_spatial_eq_neg hD i (w := fun z => scalarSpatialGradient w z j)
    ((continuous_apply j).comp_continuousOn hw.2.2.2.2.1)
    (fun z hz => ((hw.2.2.1 z hz).fderiv_right (m := (1 : ℕ∞)) (by norm_num)).clm_apply contDiffAt_const)
    ((continuousOn_pi.1 (continuousOn_pi.1 hw.2.2.2.2.2 i) j).congr hgj_grad)
    ((hcd_aij i).of_le (by simp)) hφc.mul_left (tsupport_mul_subset_right.trans hφs), neg_neg]
  exact setIntegral_congr_fun hU.measurableSet fun x hx => by rw [hgj_grad _ hx]; ring

/-- Full parabolic integration by parts for a `C¹,²` function `w` against a `C^∞_c` test `φ`. -/
theorem integral_parabolic_ibp_c12
    {lam : ℝ} (hlam : 0 < lam)
    {a : TimeVelocity d → Mat d} {b : TimeVelocity d → Vec d} {c : TimeVelocity d → ℝ}
    (ha : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a z i j) D)
    (hb : ∀ j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => b z j) D)
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c D)
    (hLower : ∀ z ∈ D, lam • (1 : Mat d) ≤ a z)
    {w : TimeVelocity d → ℝ} (hw : IsScalarC12On w D)
    {φ : Vec (d + 1) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (tvEquivVec d).symm ⁻¹' D) :
    (∫ x in (tvEquivVec d).symm ⁻¹' D,
        w ((tvEquivVec d).symm x) *
          KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields a b)
            (fun z => c ((tvEquivVec d).symm z)) φ x) =
      ∫ x in (tvEquivVec d).symm ⁻¹' D,
        (scalarTimeDerivative w ((tvEquivVec d).symm x) +
          matrixContraction (a ((tvEquivVec d).symm x)) (scalarSpatialHessian w ((tvEquivVec d).symm x)) +
          vecDot (b ((tvEquivVec d).symm x)) (scalarSpatialGradient w ((tvEquivVec d).symm x)) +
          c ((tvEquivVec d).symm x) * w ((tvEquivVec d).symm x)) * φ x := by
  let U := (tvEquivVec d).symm ⁻¹' D
  have hU := hD.preimage (tvEquivVec d).symm.continuous
  have hpt : ∀ x ∈ U, w ((tvEquivVec d).symm x) *
        KineticAleksandrov.hormanderAdjointTest (parabolicHormanderFields a b)
          (fun z => c ((tvEquivVec d).symm z)) φ x =
      -(w ((tvEquivVec d).symm x) * fderiv ℝ φ x (basisVec 0)) +
      ∑ j : Fin d, w ((tvEquivVec d).symm x) * fderiv ℝ (fun z =>
        ∑ i : Fin d, fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z
          (basisVec i.succ)) x (basisVec j.succ) -
      ∑ j : Fin d, w ((tvEquivVec d).symm x) *
        fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ) +
      (c ((tvEquivVec d).symm x) * w ((tvEquivVec d).symm x)) * φ x := fun x hx => by
    rw [hormanderAdjointTest_parabolic_eq hD hlam ha hb hLower φ hφ hx]
    simp only [mul_add, mul_sub, mul_neg, Finset.mul_sum]; ring
  rw [setIntegral_congr_fun hU.measurableSet hpt]
  have hwU := hw.continuousOn.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx
  have hInt_t : IntegrableOn (fun x => -(w ((tvEquivVec d).symm x) * fderiv ℝ φ x (basisVec 0))) U volume :=
    (integrableOn_mul_test hU hwU ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply (𝕜 := ℝ) (basisVec 0)) ((tsupport_fderiv_apply_subset ℝ _).trans hφs)).neg
  have hts_sum_φ : ∀ j : Fin d, tsupport
      (fun z => ∑ i : Fin d, fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z (basisVec i.succ)) ⊆ tsupport φ := fun j =>
    closure_minimal (fun x hx => by_contra fun hnot => hx (Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (f := fun z => fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z (basisVec i.succ))
        fun hi => hnot (((tsupport_fderiv_apply_subset ℝ _).trans tsupport_mul_subset_right) hi))) (isClosed_tsupport φ)
  have hInt_a : ∀ j : Fin d, IntegrableOn (fun x => w ((tvEquivVec d).symm x) * fderiv ℝ (fun z =>
      ∑ i : Fin d, fderiv ℝ (fun y => a ((tvEquivVec d).symm y) i j * φ y) z (basisVec i.succ)) x (basisVec j.succ)) U volume := fun j =>
    integrableOn_mul_test hU hwU
      (((ContDiff.sum fun i _ => ((contDiff_mul_test hD (ha i j) hφ hφs).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        (contDiff_const (c := basisVec i.succ))).continuous_fderiv (by simp)).clm_apply continuous_const)
      (HasCompactSupport.fderiv_apply (𝕜 := ℝ) (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hts_sum_φ j)) (basisVec j.succ))
      ((tsupport_fderiv_apply_subset ℝ _).trans ((hts_sum_φ j).trans hφs))
  have hInt_b : ∀ j : Fin d, IntegrableOn (fun x => w ((tvEquivVec d).symm x) *
      fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ)) U volume := fun j =>
    integrableOn_mul_test hU hwU
      (((contDiff_mul_test hD (hb j) hφ hφs).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hφc.mul_left).fderiv_apply (𝕜 := ℝ) (basisVec j.succ))
      ((tsupport_fderiv_apply_subset ℝ _).trans (tsupport_mul_subset_right.trans hφs))
  have hInt_c : IntegrableOn (fun x => (c ((tvEquivVec d).symm x) * w ((tvEquivVec d).symm x)) * φ x) U volume :=
    integrableOn_mul_test hU
      ((hc.continuousOn.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx).mul hwU) hφ.continuous hφc hφs
  have hInt_a_sum := integrable_finsetSum Finset.univ fun j _ => hInt_a j
  have hInt_b_sum := integrable_finsetSum Finset.univ fun j _ => hInt_b j
  rw [integral_add (by exact (hInt_t.add hInt_a_sum).sub hInt_b_sum) hInt_c,
    integral_sub (by exact hInt_t.add hInt_a_sum) hInt_b_sum,
    integral_add hInt_t hInt_a_sum, integral_neg,
    integral_finsetSum _ fun j _ => hInt_a j, integral_finsetSum _ fun j _ => hInt_b j,
    integral_mul_fderiv_time_eq_neg hD hw.continuousOn hw.2.1 hw.2.2.2.1 (hφ.of_le (by simp)) hφc hφs, neg_neg]
  have hb_ibp : ∀ j : Fin d,
      (∫ x in U, w ((tvEquivVec d).symm x) *
        fderiv ℝ (fun z => b ((tvEquivVec d).symm z) j * φ z) x (basisVec j.succ)) =
      -∫ x in U, scalarSpatialGradient w ((tvEquivVec d).symm x) j * (b ((tvEquivVec d).symm x) j * φ x) := fun j =>
    integral_mul_fderiv_spatial_eq_neg hD j hw.continuousOn
      (fun z hz => (hw.2.2.1 z hz).of_le (by norm_num)) ((continuous_apply j).comp_continuousOn hw.2.2.2.2.1)
      ((contDiff_mul_test hD (hb j) hφ hφs).of_le (by simp)) hφc.mul_left (tsupport_mul_subset_right.trans hφs)
  rw [Finset.sum_congr rfl fun j _ => integral_parabolic_ibp_c12_a hD ha hw hφ hφc hφs j,
    Finset.sum_congr rfl fun j _ => hb_ibp j, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hInt_dt : IntegrableOn (fun x => scalarTimeDerivative w ((tvEquivVec d).symm x) * φ x) U volume :=
    integrableOn_mul_test hU
      (hw.2.2.2.1.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx) hφ.continuous hφc hφs
  have hInt_a2 : ∀ j i : Fin d, IntegrableOn
      (fun x => a ((tvEquivVec d).symm x) i j * scalarSpatialHessian w ((tvEquivVec d).symm x) i j * φ x) U volume := fun j i =>
    integrableOn_mul_test hU
      (((ha i j).continuousOn.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx).mul
        ((continuousOn_pi.1 (continuousOn_pi.1 hw.2.2.2.2.2 i) j).comp
          (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx)) hφ.continuous hφc hφs
  have hInt_b2 : ∀ j : Fin d, IntegrableOn
      (fun x => scalarSpatialGradient w ((tvEquivVec d).symm x) j * (b ((tvEquivVec d).symm x) j * φ x)) U volume := fun j =>
    integrableOn_mul_test hU
      (((continuous_apply j).comp_continuousOn hw.2.2.2.2.1).comp
        (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx)
      (contDiff_mul_test hD (hb j) hφ hφs).continuous hφc.mul_left (tsupport_mul_subset_right.trans hφs)
  have hInt_a2_sum := fun j : Fin d => integrable_finsetSum Finset.univ fun i _ => hInt_a2 j i
  have hInt_a2_tot := integrable_finsetSum Finset.univ fun j _ => hInt_a2_sum j
  have hInt_b2_tot := integrable_finsetSum Finset.univ fun j _ => hInt_b2 j
  have hcomb_a : (∑ j : Fin d, ∑ i : Fin d, ∫ x in U,
        a ((tvEquivVec d).symm x) i j * scalarSpatialHessian w ((tvEquivVec d).symm x) i j * φ x) =
      ∫ x in U, ∑ j : Fin d, ∑ i : Fin d,
        a ((tvEquivVec d).symm x) i j * scalarSpatialHessian w ((tvEquivVec d).symm x) i j * φ x := by
    rw [integral_finsetSum _ fun j _ => hInt_a2_sum j]
    exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun i _ => hInt_a2 j i).symm
  rw [hcomb_a, ← integral_finsetSum _ fun j _ => hInt_b2 j,
    ← integral_add hInt_dt hInt_a2_tot, ← integral_add (by exact hInt_dt.add hInt_a2_tot) hInt_b2_tot,
    ← integral_add (by exact (hInt_dt.add hInt_a2_tot).add hInt_b2_tot) hInt_c]
  refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
  unfold matrixContraction vecDot; rw [Finset.sum_comm]
  simp only [add_mul, Finset.sum_mul]; congr 1; congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `ContDiffOn ℝ ⊤` on `vecToTv ⁻¹' D` implies `IsScalarC12On` on open `D`. -/
theorem isScalarC12On_of_contDiffOn_vec
    {f : Vec (d + 1) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f ((tvEquivVec d).symm ⁻¹' D)) :
    IsScalarC12On (fun z => f (tvEquivVec d z)) D := by
  let w : TimeVelocity d → ℝ := fun z => f (tvEquivVec d z)
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w D :=
    hf.comp (tvEquivVec d).contDiff.contDiffOn fun _ hz => by simpa using hz
  have hw_at : ∀ z ∈ D, ContDiffAt ℝ (⊤ : ℕ∞) w z := fun z hz => hw_cd.contDiffAt (hD.mem_nhds hz)
  have hinc : ∀ z : TimeVelocity d, HasFDerivAt (fun y : Vec d => (z.1, y)) (ContinuousLinearMap.inr ℝ ℝ (Vec d)) z.2 :=
    fun z => (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hw_dt_eq : ∀ z ∈ D, scalarTimeDerivative w z = fderiv ℝ w z (1, 0) := fun z hz => by
    exact (((hw_at z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have hw_grad_eq : ∀ z ∈ D, ∀ j : Fin d, scalarSpatialGradient w z j = fderiv ℝ w z (0, basisVec j) := fun z hz j => by
    exact congrArg (fun L => L (basisVec j)) ((((hw_at z hz).differentiableAt (by simp)).hasFDerivAt.comp z.2 (hinc z)).fderiv)
  have hcd1 : ∀ j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ w q (0, basisVec j)) D := fun _ =>
    (hw_cd.fderiv_of_isOpen hD (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const
  have hw_hess_eq : ∀ z ∈ D, ∀ i j : Fin d,
      scalarSpatialHessian w z i j = fderiv ℝ (fun q => fderiv ℝ w q (0, basisVec j)) z (0, basisVec i) := fun z hz i j => by
    have hopen : IsOpen {y : Vec d | (z.1, y) ∈ D} := hD.preimage (continuous_const.prodMk continuous_id)
    have hproj := fun k => (((hcd1 k).contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.2 (hinc z)
      |>.congr_of_eventuallyEq (by filter_upwards [hopen.mem_nhds hz] with y hy using hw_grad_eq (z.1, y) hy k)
    have hgrad_diff : DifferentiableAt ℝ (fun y => scalarSpatialGradient w (z.1, y)) z.2 :=
      differentiableAt_pi.2 fun k => (hproj k).differentiableAt
    exact congrArg (fun L => L (basisVec i))
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt.comp z.2 hgrad_diff.hasFDerivAt).unique (hproj j))
  refine ⟨hw_cd.continuousOn,
    fun z hz => by exact (((hw_at z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))).differentiableAt,
    fun z hz => by
      have h1 : ContDiffAt ℝ 2 w (z.1, z.2) := (hw_at z hz).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      exact h1.comp z.2 (contDiffAt_const.prodMk contDiffAt_id),
    (((hw_cd.fderiv_of_isOpen hD (m := (1 : ℕ∞)) (by simp)).continuousOn).clm_apply continuousOn_const).congr hw_dt_eq,
    continuousOn_pi.2 fun j => (((hw_cd.fderiv_of_isOpen hD (m := (1 : ℕ∞)) (by simp)).continuousOn).clm_apply
      continuousOn_const).congr fun z hz => hw_grad_eq z hz j,
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      ((((hcd1 j).fderiv_of_isOpen hD (m := (1 : ℕ∞)) (by simp)).continuousOn).clm_apply
        continuousOn_const).congr fun z hz => hw_hess_eq z hz i j⟩

end

/-! ## Part 4a: Uniform limits of homogeneous classical solutions via Hörmander -/

/-- If `u = v` on an open set `D`, then `IsScalarC12On` and all pointwise derivatives transfer. -/
theorem isScalarC12On_congr_open {D : Set (TimeVelocity d)} (hD : IsOpen D)
    {u v : TimeVelocity d → ℝ} (huv : ∀ z ∈ D, u z = v z) (hu : IsScalarC12On u D) :
    IsScalarC12On v D ∧
      (∀ z ∈ D, scalarTimeDerivative v z = scalarTimeDerivative u z) ∧
      (∀ z ∈ D, scalarSpatialGradient v z = scalarSpatialGradient u z) ∧
      (∀ z ∈ D, scalarSpatialHessian v z = scalarSpatialHessian u z) := by
  have hev_t : ∀ z ∈ D, (fun r => v (r, z.2)) =ᶠ[nhds z.1] (fun r => u (r, z.2)) := fun z hz => by
    filter_upwards [(hD.preimage (continuous_id.prodMk continuous_const)).mem_nhds hz] with r hr using (huv (r, z.2) hr).symm
  have hev_y : ∀ z ∈ D, (fun y => v (z.1, y)) =ᶠ[nhds z.2] (fun y => u (z.1, y)) := fun z hz => by
    filter_upwards [(hD.preimage (continuous_const.prodMk continuous_id)).mem_nhds hz] with y hy using (huv (z.1, y) hy).symm
  have hdt := fun z hz => (hev_t z hz).deriv_eq
  have hgr : ∀ z ∈ D, scalarSpatialGradient v z = scalarSpatialGradient u z := fun z hz => by
    ext j; exact congrArg (fun L => L (basisVec j)) ((hev_y z hz).fderiv_eq (𝕜 := ℝ))
  have hhs : ∀ z ∈ D, scalarSpatialHessian v z = scalarSpatialHessian u z := fun z hz => by
    have hev_gr : (fun y => scalarSpatialGradient v (z.1, y)) =ᶠ[nhds z.2] (fun y => scalarSpatialGradient u (z.1, y)) := by
      filter_upwards [(hD.preimage (continuous_const.prodMk continuous_id)).mem_nhds hz] with y hy using hgr (z.1, y) hy
    ext i j; exact congrArg (fun L => L (basisVec i) j) (hev_gr.fderiv_eq (𝕜 := ℝ))
  refine ⟨⟨hu.continuousOn.congr (fun z hz => (huv z hz).symm),
    fun z hz => (hu.2.1 z hz).congr_of_eventuallyEq (hev_t z hz),
    fun z hz => (hu.2.2.1 z hz).congr_of_eventuallyEq (hev_y z hz),
    hu.2.2.2.1.congr hdt, hu.2.2.2.2.1.congr hgr, hu.2.2.2.2.2.congr hhs⟩, hdt, hgr, hhs⟩

/-- If `φ` vanishes on a neighborhood of `x`, then `hormanderAdjointTest X c φ x = 0`. -/
theorem hormanderAdjointTest_eq_zero_of_notMem_tsupport {k N : ℕ}
    (X : Fin (k + 1) → Vec N → Vec N) (c φ : Vec N → ℝ)
    {x : Vec N} (hx : x ∉ tsupport φ) :
    KineticAleksandrov.hormanderAdjointTest X c φ x = 0 := by
  have hdiv0 : ∀ (V : Vec N → Vec N) (y : Vec N),
      (V =ᶠ[nhds y] 0) → KineticAleksandrov.euclideanDivergence V y = 0 := fun V y hV =>
    Finset.sum_eq_zero fun _ _ => by rw [hV.fderiv_eq (𝕜 := ℝ)]; simp
  have h0_at : ∀ y ∉ tsupport φ, φ =ᶠ[nhds y] 0 := fun y hy => by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz using image_eq_zero_of_notMem_tsupport hz
  have h0 := h0_at x hx
  unfold KineticAleksandrov.hormanderAdjointTest
  have h1 := hdiv0 (fun y => φ y • X 0 y) x (by filter_upwards [h0] with z hz; simp [hz])
  have h2 := fun i : Fin k => hdiv0 (fun y => KineticAleksandrov.euclideanDivergence (fun q => φ q • X i.succ q) y • X i.succ y) x (by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    simp [hdiv0 (fun q => φ q • X i.succ q) y (by filter_upwards [h0_at y hy] with z hz; simp [hz])])
  simp [h1, h2, h0.self_of_nhds]

/-- A locally uniformly bounded pointwise limit of homogeneous classical parabolic solutions on an
open domain `D` is classical and solves the same homogeneous equation on `D`. -/
theorem uniformLimit_isScalarC12On_and_pde {D : Set (TimeVelocity d)} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam)
    {a : TimeVelocity d → Mat d}
    (ha : ∀ i j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => a z i j) D)
    (hLower : ∀ z ∈ D, lam • (1 : Mat d) ≤ a z)
    {u : ℕ → TimeVelocity d → ℝ} {v : TimeVelocity d → ℝ}
    (hu : ∀ n, IsScalarC12On (u n) D)
    (hEq : ∀ n, ∀ z ∈ D, scalarTimeDerivative (u n) z +
      matrixContraction (a z) (scalarSpatialHessian (u n) z) = 0)
    (hv : ContinuousOn v D)
    {B : ℝ} (hbound : ∀ n, ∀ z ∈ D, |u n z| ≤ B)
    (htend : ∀ z ∈ D, Tendsto (fun n => u n z) atTop (𝓝 (v z))) :
    IsScalarC12On v D ∧
      ∀ z ∈ D, scalarTimeDerivative v z +
        matrixContraction (a z) (scalarSpatialHessian v z) = 0 := by
  let U := (tvEquivVec d).symm ⁻¹' D
  have hU := hD.preimage (tvEquivVec d).symm.continuous
  let X := parabolicHormanderFields a (fun _ _ => (0 : ℝ))
  have hb0 : ∀ j : Fin d, ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : TimeVelocity d => (0 : ℝ)) D := fun _ => contDiffOn_const
  have hvU := hv.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx
  have hWeak : KineticAleksandrov.HasWeakHormanderEquation U X (fun _ => 0) (fun _ => 0)
      (fun x => v ((tvEquivVec d).symm x)) := by
    refine ⟨hvU.locallyIntegrableOn hU.measurableSet, contDiffOn_const, fun φ hφ hφc hφs => ?_⟩
    simp only [zero_mul, integral_zero]
    let ψ := KineticAleksandrov.hormanderAdjointTest X (fun _ => 0) φ
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ U
      · refine (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).neg.add
          (continuous_finsetSum _ fun j _ => ((ContDiff.sum fun i _ =>
            ((contDiff_mul_test hD (ha i j) hφ hφs).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
              contDiff_const).continuous_fderiv (by simp)).clm_apply continuous_const)).continuousAt.congr (by
          filter_upwards [hU.mem_nhds hx] with y hy
          simpa [ψ, X] using (hormanderAdjointTest_parabolic_eq hD hlam ha hb0 (c := fun _ => 0) hLower φ hφ hy).symm)
      · exact continuousAt_const.congr (by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds (fun h => hx (hφs h))] with y hy
          exact (hormanderAdjointTest_eq_zero_of_notMem_tsupport X (fun _ => 0) φ hy).symm)
    have hψ_supp : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hφc.isCompact fun x hx =>
      by_contra fun hnot => hx (hormanderAdjointTest_eq_zero_of_notMem_tsupport X (fun _ => 0) φ hnot)
    have hseq : ∀ n, (∫ x in U, u n ((tvEquivVec d).symm x) * ψ x) = 0 := fun n => by
      rw [integral_parabolic_ibp_c12 hD hlam ha hb0 contDiffOn_const hLower (hu n) hφ hφc hφs]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hEq n _ hx]; simp [vecDot]
    exact tendsto_nhds_unique
      (tendsto_integral_of_dominated_convergence (fun x => max B 0 * |ψ x|)
        (fun n => (((hu n).continuousOn.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx).mul
          hψ_cont.continuousOn).aestronglyMeasurable hU.measurableSet)
        ((continuous_const.mul hψ_cont.abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact fun _ hx =>
            subset_tsupport ψ fun h0 => hx (by simp [h0]))).integrableOn
        (fun n => by
          filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hbound n _ hx).trans (le_max_left B 0)) (abs_nonneg _))
        (by filter_upwards [ae_restrict_mem hU.measurableSet] with x hx using (htend _ hx).mul_const (ψ x)))
      (tendsto_const_nhds.congr fun n => (hseq n).symm)
  obtain ⟨f, hf_cd, hvf_ae⟩ := KineticAleksandrov.exists_smooth_aeRepresentative_of_hormander_aux hU X (fun _ => 0)
    (fun _ => 0) (fun x => v ((tvEquivVec d).symm x)) (parabolicHormanderFields_contDiffOn hD hlam ha hb0 hLower)
    (parabolicHormanderFields_spans hlam hLower (b := fun _ _ => (0 : ℝ))) contDiffOn_const hWeak
  have hvf_eq : ∀ x ∈ U, f x = v ((tvEquivVec d).symm x) := fun x hx =>
    sub_eq_zero.1 (eq_zero_of_integral_mul_test_eq_zero hU (hf_cd.continuousOn.sub hvU) (fun _ _ _ _ =>
      integral_eq_zero_of_ae (by filter_upwards [hvf_ae] with y hy; simp only [Pi.sub_apply, Function.comp_apply, hy, sub_self, zero_mul, Pi.zero_apply])) x hx)
  obtain ⟨hv_c12, _, _, _⟩ := isScalarC12On_congr_open hD
    (fun z hz => by simpa using hvf_eq (tvEquivVec d z) (by simpa [U] using hz)) (isScalarC12On_of_contDiffOn_vec hD hf_cd)
  refine ⟨hv_c12, fun z hz => ?_⟩
  have hres_cont : ContinuousOn (fun x =>
      scalarTimeDerivative v ((tvEquivVec d).symm x) +
        matrixContraction (a ((tvEquivVec d).symm x)) (scalarSpatialHessian v ((tvEquivVec d).symm x))) U :=
    (hv_c12.2.2.2.1.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx).add
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((ha i j).continuousOn.comp (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx).mul
          ((continuousOn_pi.1 (continuousOn_pi.1 hv_c12.2.2.2.2.2 i) j).comp
            (tvEquivVec d).symm.continuous.continuousOn fun _ hx => hx))
  simpa using eq_zero_of_integral_mul_test_eq_zero hU hres_cont (fun φ hφ hφc hφs => by
    have hibp := integral_parabolic_ibp_c12 hD hlam ha hb0 (c := fun _ => 0) contDiffOn_const hLower hv_c12 hφ hφc hφs
    have hw := hWeak.2.2 φ hφ hφc hφs; simp only [zero_mul, integral_zero] at hw; rw [hw] at hibp
    simpa only [vecDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] using hibp.symm)
    (tvEquivVec d z) (by simpa [U] using hz)

end HypoellipticAleksandrov.Parabolic.Dirichlet
