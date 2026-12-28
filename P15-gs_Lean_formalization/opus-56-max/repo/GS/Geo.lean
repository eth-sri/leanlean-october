import GS.Pt
open Matrix NormedSpace
namespace GS

open scoped Matrix.Norms.Operator in
theorem curve_aux {n : ℕ} (L C M Ω R : Mat n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => L * exp (t • C) * M * (exp (t • Ω) * R)) (L * exp (t • C) * (C * M + M * Ω) * (exp (t • Ω) * R)) t :=
  ((((hasDerivAt_exp_smul_const C t).const_mul L).mul_const M).mul ((hasDerivAt_exp_smul_const' Ω t).mul_const R)).congr_deriv (by noncomm_ring)

section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem curve {n : ℕ} (L C M Ω R : Mat n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => L * exp (t • C) * M * (exp (t • Ω) * R)) (L * exp (t • C) * (C * M + M * Ω) * (exp (t • Ω) * R)) t := curve_aux ..

theorem exp_mem_sub {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (𝒜 : StarSubalgebra ℝ (Matrix n n 𝕜)) {A : Matrix n n 𝕜} (h : A ∈ 𝒜) : exp A ∈ 𝒜 :=
  NormedSpace.exp_mem (s := 𝒜) (Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule 𝒜.toSubalgebra) : IsClosed (𝒜 : Set (Matrix n n 𝕜))) h

theorem perm_unit' {n : ℕ} (σ : Equiv.Perm (Fin n)) : permMatrix σ ∈ unitary (Mat n) := by
  have h : (permMatrix σ)ᵀ * permMatrix σ = 1 := by ext; simp [mul_apply, permMatrix, one_apply, eq_comm]
  exact Unitary.mem_iff.2 ⟨h, mul_eq_one_comm.1 h⟩

/-- blocks meeting at most once are orthogonal off the diagonal -/
theorem no_overlap {n b₁ b₂ : ℕ} {σ : Equiv.Perm (Fin n)} (hno : Function.Injective (fun i : Fin n => (i.val / b₁, (σ i).val / b₂)))
    {Z Y : Mat n} (hZ : BlockDiagonal b₂ Z) (hY : BlockDiagonal b₁ Y) (h : (∀ k, Z k k = 0) ∨ ∀ k, Y k k = 0) : trace ((permMatrix σ)ᵀ * Z * permMatrix σ * Y) = 0 := by
  have hP : (permMatrix σ)ᵀ * Z * permMatrix σ = Z.submatrix σ σ := by ext; simp [mul_apply, permMatrix]
  rw [hP, trace]
  refine Finset.sum_eq_zero fun k _ => (mul_apply ..).trans (Finset.sum_eq_zero fun j _ => ?_)
  rcases eq_or_ne k j with rfl | e
  · rcases h with h | h <;> simp [h]
  · by_cases e1 : (σ k).1 / b₂ = (σ j).1 / b₂
    · rw [hY j k fun e2 => e (hno (Prod.ext e2.symm e1)), mul_zero]
    · rw [submatrix_apply, hZ _ _ e1, zero_mul]

theorem geodesic {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (σ : Equiv.Perm (Fin n))
    (hno : Function.Injective (fun i : Fin n => (i.val / b₁, (σ i).val / b₂)))
    (L R C Ω : Mat n)
    (hL : GS.GlobalGeometry.SharedOrthogonalFactor b₂ τ₂ L)
    (hR : GS.GlobalGeometry.SharedOrthogonalFactor b₁ τ₁ R)
    (hC : BlockDiagonal b₂ C ∧ Cᵀ = -C ∧ GS.GlobalGeometry.TiedEntries b₂ τ₂ C)
    (hΩ : BlockDiagonal b₁ Ω ∧ Ωᵀ = -Ω ∧ GS.GlobalGeometry.TiedEntries b₁ τ₁ Ω) :
    let γ : ℝ → Mat n := fun t =>
      L * NormedSpace.exp (t • C) * permMatrix σ * (NormedSpace.exp (t • Ω) * R)
    ∀ t : ℝ,
      GS.GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ (permMatrix σ) (γ t) ∧
      HasDerivAt γ (deriv γ t) t ∧
      HasDerivAt (deriv γ) (deriv (deriv γ) t) t ∧
      (∀ Z : Mat n, GSPalomar.RealDirections b₁ b₂ τ₁ τ₂ (γ t) Z →
        (∑ i, ∑ j, deriv (deriv γ) t i j * Z i j) = 0) ∧
      (∑ i, ∑ j, (deriv γ t i j)^2) =
        (∑ i, ∑ j, (C i j)^2) + (∑ i, ∑ j, (Ω i j)^2) := by
  intro γ t
  set P := permMatrix σ
  have h1 : deriv γ = _ := funext fun t => (curve L C P Ω R t).deriv
  have h2 : deriv (deriv γ) = _ := (congrArg deriv h1).trans (funext fun t => (curve L C _ Ω R t).deriv)
  have ip (A B : Mat n) : ∑ i, ∑ j, A i j * B i j = trace (Aᵀ * B) := by
    simp only [trace, diag, mul_apply, transpose_apply]
    exact Finset.sum_comm
  have mL : L ∈ Pat ℝ n b₂ τ₂ := (mem_Pat hb₂ hd₂).2 ⟨hL.1, hL.2.2⟩
  have mR : R ∈ Pat ℝ n b₁ τ₁ := (mem_Pat hb₁ hd₁).2 ⟨hR.1, hR.2.2⟩
  have mC : C ∈ Pat ℝ n b₂ τ₂ := (mem_Pat hb₂ hd₂).2 ⟨hC.1, hC.2.2⟩
  have mΩ : Ω ∈ Pat ℝ n b₁ τ₁ := (mem_Pat hb₁ hd₁).2 ⟨hΩ.1, hΩ.2.2⟩
  have skew {A : Mat n} (h : Aᵀ = -A) (t : ℝ) : exp (t • A) ∈ unitary (Mat n) := exp_unit (by rw [star_smul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, h, smul_neg]; rfl)
  set u := L * exp (t • C)
  set w := exp (t • Ω) * R
  have uu : u ∈ unitary (Mat n) := mul_mem hL.2.1 (skew hC.2.1 t)
  have uw : w ∈ unitary (Mat n) := mul_mem (skew hΩ.2.1 t) hR.2.1
  have mu : u ∈ Pat ℝ n b₂ τ₂ := mul_mem mL (exp_mem_sub _ (SMulMemClass.smul_mem t mC))
  have mw : w ∈ Pat ℝ n b₁ τ₁ := mul_mem (exp_mem_sub _ (SMulMemClass.smul_mem t mΩ)) mR
  have cT := hC.2.1
  have oT := hΩ.2.1
  have pp := Unitary.mem_iff.1 (show P ∈ unitary (Mat n) from perm_unit' σ)
  have uu' : uᵀ * u = 1 := (Unitary.mem_iff.1 uu).1
  have ww' : w * wᵀ = 1 := (Unitary.mem_iff.1 uw).2
  have diag0 {A : Mat n} (h : Aᵀ = -A) k : A k k = 0 := by have := congr($h k k); simp at this; linarith
  have bC {A : Mat n} (h : A ∈ Pat ℝ n b₂ τ₂) : BlockDiagonal b₂ A := ((mem_Pat hb₂ hd₂).1 h).1
  have bΩ {A : Mat n} (h : A ∈ Pat ℝ n b₁ τ₁) : BlockDiagonal b₁ A := ((mem_Pat hb₁ hd₁).1 h).1
  refine ⟨⟨u, w, ⟨((mem_Pat hb₂ hd₂).1 mu).1, uu, ((mem_Pat hb₂ hd₂).1 mu).2⟩, ⟨((mem_Pat hb₁ hd₁).1 mw).1, uw, ((mem_Pat hb₁ hd₁).1 mw).2⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact curve ..
  · rw [h2, h1]; exact curve ..
  · rintro Z ⟨C', Ω', hC', hΩ', rfl⟩
    rw [h2, ip]
    let C'' := uᵀ * C' * u
    let Ω'' := w * Ω' * wᵀ
    have mC'' : C'' ∈ Pat ℝ n b₂ τ₂ := mul_mem (mul_mem (star_mem mu) ((mem_Pat hb₂ hd₂).2 ⟨hC'.1, hC'.2.2⟩)) mu
    have mΩ'' : Ω'' ∈ Pat ℝ n b₁ τ₁ := mul_mem (mul_mem mw ((mem_Pat hb₁ hd₁).2 ⟨hΩ'.1, hΩ'.2.2⟩)) (star_mem mw)
    have sC : C''ᵀ = -C'' := by simp [C'', hC'.2.1, Matrix.mul_assoc]
    have sΩ : Ω''ᵀ = -Ω'' := by simp [Ω'', hΩ'.2.1, Matrix.mul_assoc]
    have sym {A B : Mat n} (hA : Aᵀ = -A) (hB : Bᵀ = -B) : trace (A * A * B) = 0 := by
      have := trace_transpose (A * A * B)
      rw [transpose_mul, transpose_mul, hA, hB, neg_mul_neg, neg_mul, trace_neg, trace_mul_comm] at this
      linarith
    have a1 := no_overlap hno (bC (mul_mem mC mC)) (bΩ mΩ'') (.inr (diag0 sΩ))
    have a2 := no_overlap hno (bC (mul_mem mC mC'')) (bΩ mΩ) (.inr (diag0 oT))
    have a3 := no_overlap hno (bC mC) (bΩ (mul_mem mΩ'' mΩ)) (.inl (diag0 cT))
    have a4 := no_overlap hno (bC mC'') (bΩ (mul_mem mΩ mΩ)) (.inl (diag0 sC))
    have a5 := sym cT sC
    have a6 := sym oT sΩ
    have e1 : (u * (C * (C * P + P * Ω) + (C * P + P * Ω) * Ω) * w)ᵀ * (C' * (u * P * w) + u * P * w * Ω') =
        wᵀ * ((Pᵀ * (C * C * C'') * P + Pᵀ * (C * C) * P * Ω'' + 2 • (Ω * (Pᵀ * (C * C'') * P)) + 2 • (Ω * (Pᵀ * C * P * Ω'')) + Ω * Ω * (Pᵀ * C'' * P) + Ω * Ω * (Pᵀ * P) * Ω'') * w) := by
      have : (u * (C * (C * P + P * Ω) + (C * P + P * Ω) * Ω) * w)ᵀ = wᵀ * ((Pᵀ * C * C + 2 • (Ω * Pᵀ * C) + Ω * Ω * Pᵀ) * uᵀ) := by
        simp only [transpose_mul, transpose_add, cT, oT]
        noncomm_ring
      rw [this]
      have b1 : uᵀ * (C' * (u * P * w) + u * P * w * Ω') = (C'' * P + P * Ω'') * w := by
        simp only [mul_add, add_mul, C'', Ω'', Matrix.mul_assoc]
        rw [← Matrix.mul_assoc uᵀ u, uu', one_mul, show wᵀ * w = 1 from (Unitary.mem_iff.1 uw).1, mul_one]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, b1]
      noncomm_ring
    rw [e1, trace_mul_comm, Matrix.mul_assoc, ww', mul_one]
    simp only [trace_add, trace_smul]
    rw [a1, trace_mul_cycle, show P * Pᵀ = 1 from pp.2, one_mul, a5, trace_mul_comm Ω, a2, trace_mul_comm Ω, Matrix.mul_assoc _ Ω'', a3, trace_mul_comm (Ω * Ω), a4, show Pᵀ * P = 1 from pp.1, mul_one, a6]
    simp
  · simp only [pow_two]
    rw [h1, ip, ip, ip]
    have a1 := no_overlap hno (bC mC) (bΩ mΩ) (.inr (diag0 oT))
    have e1 : (u * (C * P + P * Ω) * w)ᵀ * (u * (C * P + P * Ω) * w) = wᵀ * ((Pᵀ * (Cᵀ * C) * P + (Ωᵀ * (Pᵀ * P) * Ω) - Pᵀ * C * P * Ω - Ω * (Pᵀ * C * P)) * w) := by
      have : (u * (C * P + P * Ω) * w)ᵀ * (u * (C * P + P * Ω) * w) = wᵀ * ((C * P + P * Ω)ᵀ * (uᵀ * u) * (C * P + P * Ω)) * w := by
        simp only [transpose_mul]; noncomm_ring
      rw [this, uu', mul_one]
      simp only [transpose_mul, transpose_add, cT, oT]
      noncomm_ring
    rw [e1, trace_mul_comm, Matrix.mul_assoc, ww', mul_one, trace_sub, trace_sub, trace_add, a1, trace_mul_comm Ω, a1, trace_mul_cycle, show P * Pᵀ = 1 from pp.2, one_mul, show Pᵀ * P = 1 from pp.1, mul_one]
    simp
end
end GS
