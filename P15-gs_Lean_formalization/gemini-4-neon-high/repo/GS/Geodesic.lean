module

public import GS.SharedOrbit
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix Filter GS.SharedOrbit
open scoped BigOperators Topology

namespace GS.Geodesic

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

private lemma frob_eq_trace {n : ℕ} (A B : Mat n) : frob A B = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using frob_eq_re_trace (𝕜 := ℝ) A B

private lemma frob_symm_skew {n : ℕ} {A B : Mat n} (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    frob A B = 0 := by
  have h : frob A B = -frob A B := by
    calc frob A B = ∑ i, ∑ j, Aᵀ i j * (-Bᵀ i j) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [hA, hB]; simp
      _ = -(∑ i, ∑ j, A j i * B j i) := by simp [Finset.sum_neg_distrib]
      _ = -frob A B := by rw [Finset.sum_comm]; simp [frob]
  linarith

private lemma frob_no_overlap {n : ℕ} {b₁ b₂ : ℕ} {σ : Equiv.Perm (Fin n)}
    (hno : Function.Injective (fun i : Fin n => (i.val / b₁, (σ i).val / b₂)))
    {A B : Mat n} (hA : BlockDiagonal b₂ A) (hB : BlockDiagonal b₁ B)
    (hskew : Aᵀ = -A ∨ Bᵀ = -B) :
    frob (A * permMatrix σ) (permMatrix σ * B) = 0 := by
  have hdiag : ∀ {X : Mat n}, Xᵀ = -X → ∀ i, X i i = 0 := fun hX i => by
    have := congrFun (congrFun hX i) i; simp at this; linarith
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have h1 : (A * permMatrix σ) i j = A i (σ j) := by simp [Matrix.mul_apply, permMatrix]
  have h2 : (permMatrix σ * B) i j = B (σ.symm i) j := pMat_mul (𝕜 := ℝ) σ B i j
  simp only [RCLike.re_to_real, star_trivial, h1, h2]
  by_cases ha : i.val / b₂ = (σ j).val / b₂
  · by_cases hb : (σ.symm i).val / b₁ = j.val / b₁
    · have heq : σ.symm i = j := hno (Prod.ext hb (by simpa using ha))
      have hi : i = σ j := (Equiv.symm_apply_eq σ).mp heq
      subst hi
      rcases hskew with h | h
      · simp [hdiag h (σ j)]
      · simp [heq, hdiag h j]
    · simp [hB (σ.symm i) j hb]
  · simp [hA i (σ j) ha]

private lemma exp_mem_shared {n : ℕ} (s : Pat n)
    {C : Mat n} (hC : BlockDiagonal s.b C ∧ Cᵀ = -C ∧ GlobalGeometry.TiedEntries s.b s.τ C) (t : ℝ) :
    GlobalGeometry.SharedOrthogonalFactor s.b s.τ (NormedSpace.exp (t • C)) := by
  let : SeminormedRing (Mat n) := Matrix.linftyOpSemiNormedRing
  let : NormedRing (Mat n) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Mat n) := Matrix.linftyOpNormedAlgebra
  let : NormedAlgebra ℚ (Mat n) := Matrix.linftyOpNormedAlgebra
  let A := t • C
  have hA_alg : InAlg s A := (AlgSub ℝ s).smul_mem t ⟨hC.1, hC.2.2⟩
  have hpow : ∀ k : ℕ, InAlg s (A ^ k) := fun k => by
    induction k with
    | zero => exact inAlg_one s
    | succ k ih => rw [pow_succ]; exact inAlg_mul ih hA_alg
  have hev : ∀ (X : Mat n) (i j : Fin n),
      HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹ • X ^ k) i j) (NormedSpace.exp X i j) := fun X i j =>
    let L : Mat n →L[ℝ] ℝ := { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := by fun_prop }
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).map L.toAddMonoidHom L.continuous
  refine ⟨fun i j hij => by rw [← (hev A i j).tsum_eq]; simp [(hpow _).1 i j hij], ?_,
    fun i j i' j' h1 h2 h3 h4 h5 => by
      rw [← (hev A i j).tsum_eq, ← (hev A i' j').tsum_eq]
      congr 1; ext k; simp [(hpow k).2 i j i' j' h1 h2 h3 h4 h5]⟩
  have htr : (NormedSpace.exp A)ᵀ = NormedSpace.exp Aᵀ := by
    ext i j; rw [Matrix.transpose_apply, ← (hev A j i).tsum_eq, ← (hev Aᵀ i j).tsum_eq]
    congr 1; ext k; simp [← Matrix.transpose_pow]
  have hl : (NormedSpace.exp A)ᵀ * NormedSpace.exp A = 1 := by
    rw [htr, show Aᵀ = -A by simp [A, hC.2.1],
      ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl A)), neg_add_cancel, NormedSpace.exp_zero]
  exact ⟨hl, mul_eq_one_comm.mp hl⟩

private lemma hasDerivAt_exp_smul_entry {n : ℕ} (C : Mat n) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C) i j) ((NormedSpace.exp (t • C) * C) i j) t ∧
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C) i j) ((C * NormedSpace.exp (t • C)) i j) t := by
  let : SeminormedRing (Mat n) := Matrix.linftyOpSemiNormedRing
  let : NormedRing (Mat n) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Mat n) := Matrix.linftyOpNormedAlgebra
  let L : Mat n →L[ℝ] ℝ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, cont := by fun_prop }
  exact ⟨L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) C t),
         L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' (𝕂 := ℝ) C t)⟩

private lemma hasDerivAt_exp_smul {n : ℕ} (C : Mat n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C)) (NormedSpace.exp (t • C) * C) t ∧
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C)) (C * NormedSpace.exp (t • C)) t :=
  ⟨hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hasDerivAt_exp_smul_entry C t i j).1,
   hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => (hasDerivAt_exp_smul_entry C t i j).2⟩

private lemma hasDerivAt_mat_mul {n : ℕ} {f g : ℝ → Mat n} {f' g' : Mat n} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => f s * g s) (f' * g t + f t * g') t :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => by
    simpa [Matrix.mul_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hf) i)) k).mul ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hg) k)) j)

theorem orthogonal_shared_block_geodesic {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (σ : Equiv.Perm (Fin n))
    (hno : Function.Injective (fun i : Fin n => (i.val / b₁, (σ i).val / b₂)))
    (L R C Ω : Mat n)
    (hL : GlobalGeometry.SharedOrthogonalFactor b₂ τ₂ L)
    (hR : GlobalGeometry.SharedOrthogonalFactor b₁ τ₁ R)
    (hC : BlockDiagonal b₂ C ∧ Cᵀ = -C ∧ GlobalGeometry.TiedEntries b₂ τ₂ C)
    (hΩ : BlockDiagonal b₁ Ω ∧ Ωᵀ = -Ω ∧ GlobalGeometry.TiedEntries b₁ τ₁ Ω) :
    let γ : ℝ → Mat n := fun t =>
      L * NormedSpace.exp (t • C) * permMatrix σ * (NormedSpace.exp (t • Ω) * R)
    ∀ t : ℝ,
      GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ (permMatrix σ) (γ t) ∧
      HasDerivAt γ (deriv γ t) t ∧
      HasDerivAt (deriv γ) (deriv (deriv γ) t) t ∧
      (∀ Z : Mat n, GSPalomar.RealDirections b₁ b₂ τ₁ τ₂ (γ t) Z →
        (∑ i, ∑ j, deriv (deriv γ) t i j * Z i j) = 0) ∧
      (∑ i, ∑ j, (deriv γ t i j) ^ 2) =
        (∑ i, ∑ j, (C i j) ^ 2) + (∑ i, ∑ j, (Ω i j) ^ 2) := by
  intro γ
  let s₁ : Pat n := ⟨b₁, hb₁, hd₁, τ₁⟩; let s₂ : Pat n := ⟨b₂, hb₂, hd₂, τ₂⟩
  let P := permMatrix σ
  let fL : ℝ → Mat n := fun t => L * NormedSpace.exp (t • C)
  let fR : ℝ → Mat n := fun t => NormedSpace.exp (t • Ω) * R
  have hfL : ∀ t, HasDerivAt fL (fL t * C) t := fun t => by
    simpa [fL, Matrix.mul_assoc] using hasDerivAt_mat_mul (hasDerivAt_const t L) (hasDerivAt_exp_smul C t).1
  have hfR : ∀ t, HasDerivAt fR (Ω * fR t) t := fun t => by
    simpa [fR, Matrix.mul_assoc] using hasDerivAt_mat_mul (hasDerivAt_exp_smul Ω t).2 (hasDerivAt_const t R)
  let v : ℝ → Mat n := fun t => fL t * (C * P + P * Ω) * fR t
  let a : ℝ → Mat n := fun t => fL t * (C * C * P + (2 : ℝ) • (C * P * Ω) + P * (Ω * Ω)) * fR t
  have hv : ∀ t, HasDerivAt γ (v t) t := fun t => by
    convert hasDerivAt_mat_mul (hasDerivAt_mat_mul (hfL t) (hasDerivAt_const t P)) (hfR t) using 1
    simp [v, mul_add, add_mul, Matrix.mul_assoc]
  have hderiv : deriv γ = v := funext fun t => (hv t).deriv
  have ha : ∀ t, HasDerivAt v (a t) t := fun t => by
    convert hasDerivAt_mat_mul (hasDerivAt_mat_mul (hfL t) (hasDerivAt_const t (C * P + P * Ω))) (hfR t) using 1
    simp only [a, Matrix.mul_zero, add_zero, mul_add, add_mul, Matrix.mul_assoc, two_smul]; abel
  have hd2 : deriv (deriv γ) = a := by rw [hderiv]; exact funext fun t => (ha t).deriv
  have hP : IsU P := pMat_isU (𝕜 := ℝ) σ
  intro t
  have heC := exp_mem_shared s₂ hC t; have heΩ := exp_mem_shared s₁ hΩ t
  have hfL_sh : GlobalGeometry.SharedOrthogonalFactor b₂ τ₂ (fL t) :=
    (inAlg_real_iff s₂ _).mp ⟨inAlg_mul ((inAlg_real_iff s₂ _).mpr hL).1 ((inAlg_real_iff s₂ _).mpr heC).1,
      ((inAlg_real_iff s₂ _).mpr hL).2.mul ((inAlg_real_iff s₂ _).mpr heC).2⟩
  have hfR_sh : GlobalGeometry.SharedOrthogonalFactor b₁ τ₁ (fR t) :=
    (inAlg_real_iff s₁ _).mp ⟨inAlg_mul ((inAlg_real_iff s₁ _).mpr heΩ).1 ((inAlg_real_iff s₁ _).mpr hR).1,
      ((inAlg_real_iff s₁ _).mpr heΩ).2.mul ((inAlg_real_iff s₁ _).mpr hR).2⟩
  refine ⟨⟨fL t, fR t, hfL_sh, hfR_sh, rfl⟩, hderiv ▸ hv t, hd2 ▸ hderiv ▸ ha t, ?_, ?_⟩
  · rintro Z ⟨C', Ω', hC', hΩ', rfl⟩
    rw [hd2]
    let Ctilde := (fL t)ᵀ * C' * fL t; let Ωtilde := fR t * Ω' * (fR t)ᵀ
    have hCt_bd : BlockDiagonal b₂ Ctilde := Supp.mul (Supp.mul (Supp.conjTranspose hfL_sh.1) hC'.1) hfL_sh.1
    have hΩt_bd : BlockDiagonal b₁ Ωtilde := Supp.mul (Supp.mul hfR_sh.1 hΩ'.1) (Supp.conjTranspose hfR_sh.1)
    have hCt_skew : Ctildeᵀ = -Ctilde := by simp [Ctilde, Matrix.transpose_mul, hC'.2.1, Matrix.mul_assoc]
    have hΩt_skew : Ωtildeᵀ = -Ωtilde := by simp [Ωtilde, Matrix.transpose_mul, hΩ'.2.1, Matrix.mul_assoc]
    have hZ : C' * γ t + γ t * Ω' = fL t * (Ctilde * P + P * Ωtilde) * fR t := by
      have h1 : fL t * Ctilde * P * fR t = C' * γ t := by
        change fL t * ((fL t)ᵀ * C' * fL t) * P * fR t = C' * (fL t * P * fR t)
        simp only [← Matrix.mul_assoc, hfL_sh.2.1.2, Matrix.one_mul]
      have h2 : fL t * P * Ωtilde * fR t = γ t * Ω' := by
        change fL t * P * (fR t * Ω' * (fR t)ᵀ) * fR t = fL t * P * fR t * Ω'
        simp only [Matrix.mul_assoc, hfR_sh.2.1.1, Matrix.mul_one]
      rw [← h1, ← h2]; simp only [mul_add, add_mul, Matrix.mul_assoc]
    change frob (a t) (C' * γ t + γ t * Ω') = 0
    rw [hZ]; dsimp only [a]
    rw [frob_isU_right (isU_real_iff.mpr hfR_sh.2.1), frob_isU_left (isU_real_iff.mpr hfL_sh.2.1)]
    have h1 : frob (C * C * P) (Ctilde * P) = 0 := by
      rw [frob_isU_right hP]; exact frob_symm_skew (by simp [Matrix.transpose_mul, hC.2.1]) hCt_skew
    have h2 : frob (C * C * P) (P * Ωtilde) = 0 := frob_no_overlap hno (Supp.mul hC.1 hC.1) hΩt_bd (Or.inr hΩt_skew)
    have h3 : frob (C * P * Ω) (Ctilde * P) = 0 := by
      rw [show frob (C * P * Ω) (Ctilde * P) = frob (Cᵀ * Ctilde * P) (P * Ω) by
        rw [frob_eq_trace, frob_eq_trace, ← Matrix.trace_transpose ((C * P * Ω)ᵀ * _)]
        simp [Matrix.transpose_mul, Matrix.mul_assoc]]
      exact frob_no_overlap hno (Supp.mul (Supp.conjTranspose hC.1) hCt_bd) hΩ.1 (Or.inr hΩ.2.1)
    have h4 : frob (C * P * Ω) (P * Ωtilde) = 0 := by
      rw [show frob (C * P * Ω) (P * Ωtilde) = frob (C * P) (P * (Ωtilde * Ωᵀ)) by
        rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc Ωᵀ,
          Matrix.trace_mul_comm Ωᵀ, Matrix.mul_assoc, Matrix.mul_assoc]]
      exact frob_no_overlap hno hC.1 (Supp.mul hΩt_bd (Supp.conjTranspose hΩ.1)) (Or.inl hC.2.1)
    have h5 : frob (P * (Ω * Ω)) (Ctilde * P) = 0 := by
      rw [show frob (P * (Ω * Ω)) (Ctilde * P) = frob (Ctilde * P) (P * (Ω * Ω)) by simp [frob, mul_comm]]
      exact frob_no_overlap hno hCt_bd (Supp.mul hΩ.1 hΩ.1) (Or.inl hCt_skew)
    have h6 : frob (P * (Ω * Ω)) (P * Ωtilde) = 0 := by
      rw [frob_isU_left hP]; exact frob_symm_skew (by simp [Matrix.transpose_mul, hΩ.2.1]) hΩt_skew
    have hadd : ∀ X Y W : Mat n, frob (X + Y) W = frob X W + frob Y W := fun _ _ _ => by simp [frob, add_mul, Finset.sum_add_distrib]
    have haddR : ∀ X Y W : Mat n, frob X (Y + W) = frob X Y + frob X W := fun _ _ _ => by simp [frob, mul_add, Finset.sum_add_distrib]
    have hsmul : ∀ (c : ℝ) (X Y : Mat n), frob (c • X) Y = c * frob X Y := fun _ _ _ => by simp [frob, mul_assoc, Finset.mul_sum]
    rw [hadd, hadd, haddR, haddR, haddR, hsmul, hsmul, h1, h2, h3, h4, h5, h6]; ring
  · rw [hderiv]
    have hsq : ∀ M : Mat n, (∑ i, ∑ j, M i j ^ 2) = frob M M := fun _ => by simp [frob, sq]
    rw [hsq, hsq, hsq]; dsimp only [v]
    rw [frob_isU_right (isU_real_iff.mpr hfR_sh.2.1), frob_isU_left (isU_real_iff.mpr hfL_sh.2.1)]
    have hcross : frob (C * P) (P * Ω) = 0 := frob_no_overlap hno hC.1 hΩ.1 (Or.inl hC.2.1)
    have hadd : ∀ X Y : Mat n, frob (X + Y) (X + Y) = frob X X + 2 * frob X Y + frob Y Y := fun X Y => by
      have : frob Y X = frob X Y := by simp [frob, mul_comm]
      calc frob (X + Y) (X + Y) = frob X X + frob X Y + (frob Y X + frob Y Y) := by
            simp [frob, add_mul, mul_add, Finset.sum_add_distrib]; ring
        _ = _ := by rw [this]; ring
    rw [hadd, hcross, frob_isU_right hP, frob_isU_left hP]; ring

end GS.Geodesic
