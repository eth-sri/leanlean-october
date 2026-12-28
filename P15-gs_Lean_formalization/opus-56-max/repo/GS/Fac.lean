import GS.Geo
import GS.Refl
open Matrix
open scoped InnerProductSpace
namespace GS
section
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- QR with the support of an invertible factor -/
theorem qr {B : Matrix (Fin n) (Fin n) 𝕜} (hB : IsUnit B) {l : Fin n → ℕ} (hl : ∀ i j, l i ≠ l j → B i j = 0) :
    ∃ Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜), (∀ i j, j < i → (star Q * B) i j = 0) ∧ ∀ i j, l i ≠ l j → (star Q * B) i j = 0 := by
  let f (j : Fin n) : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 fun i => B i j
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := 𝕜) (by simp) f
  let Q : Matrix (Fin n) (Fin n) 𝕜 := of fun i j => b j i
  have hQ : star Q * Q = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    simpa [Q, mul_apply, PiLp.inner_apply, one_apply, mul_comm] using this
  have hQ : Q ∈ unitary _ := Unitary.mem_iff.2 ⟨hQ, mul_eq_one_comm.1 hQ⟩
  have ht i j (h : j < i) : (star Q * B) i j = 0 := by
    have := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular (𝕜 := 𝕜) (h := by simp) f h
    simpa [Q, mul_apply, PiLp.inner_apply, f, mul_comm] using this
  refine ⟨Q, hQ, ht, ?_⟩
  set R := star Q * B with hR
  have h1 : star R * R = star B * B := by
    rw [hR, star_mul, star_star, mul_assoc, ← mul_assoc Q, (Unitary.mem_iff.1 hQ).2, one_mul]
  have h2 i : R i i ≠ 0 := by
    have : IsUnit R := (Unitary.toUnits ⟨_, Unitary.star_mem hQ⟩).isUnit.mul hB
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular fun i j => ht i j, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at this
    exact this i (Finset.mem_univ i)
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    intro j hij
    have h3 := congr($h1 i j)
    rw [mul_apply, mul_apply, Finset.sum_eq_single i, Finset.sum_eq_zero] at h3
    · simpa [h2 i] using h3
    · intro k _
      by_cases hk : l k = l i
      · rw [hl k j (hk ▸ hij), mul_zero]
      · rw [star_apply, hl k i hk, star_zero, zero_mul]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · by_cases h : l k = l i
        · rw [ih k hk j (h ▸ hij), mul_zero]
        · rw [star_apply, ih k hk i h, star_zero, zero_mul]
      · rw [star_apply, ht k i hk, star_zero, zero_mul]
    · simp

theorem supp_iff {l : Fin n → ℕ} {X : Matrix (Fin n) (Fin n) 𝕜} : (∀ i j, l i ≠ l j → X i j = 0) ↔ Commute X (diagonal fun i => (l i : 𝕜)) := by
  rw [Commute, SemiconjBy, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero (a := _ * _), ← sub_mul, mul_eq_zero, sub_eq_zero (a := (l j : 𝕜)), Nat.cast_inj, eq_comm (a := l j), or_iff_not_imp_left]

/-- QR whose triangular factor is ordered by a given label -/
theorem qr_lab {B : Matrix (Fin n) (Fin n) 𝕜} (hB : IsUnit B) {l : Fin n → ℕ} (hl : ∀ i j, l i ≠ l j → B i j = 0) (a : Fin n → ℤ) :
    ∃ Q ∈ unitary (Matrix (Fin n) (Fin n) 𝕜), (∀ i j, l i ≠ l j → Q i j = 0) ∧ BlockTriangular (star Q * B) a := by
  let e := Tuple.sort a
  have hB' : IsUnit (B.submatrix e e) := (isUnit_submatrix_equiv e e).2 hB
  obtain ⟨Q, hQ, h1, h2⟩ := qr hB' (l := l ∘ e) fun i j h => hl _ _ h
  have h (i j) : (star (Q.submatrix e.symm e.symm) * B) i j = (star Q * B.submatrix e e) (e.symm i) (e.symm j) := by
    rw [mul_apply, mul_apply, ← Equiv.sum_comp e]
    simp
  refine ⟨Q.submatrix e.symm e.symm, (unit_sub _).2 hQ, ?_, fun i j hij => ?_⟩
  · obtain ⟨u, rfl⟩ := hB
    have h3 := supp_iff.1 fun i j (hij : l i ≠ l j) => (h i j).trans (h2 _ _ (by simpa using hij))
    have h4 := h3.mul_left (supp_iff.1 hl).units_inv_left
    rw [mul_assoc, Units.mul_inv, mul_one] at h4
    have h4 := supp_iff.2 h4
    intro i j hij
    simpa using h4 j i hij.symm
  · rw [h]
    refine h1 _ _ (lt_of_not_ge fun h' => hij.not_ge ?_)
    simpa [e] using Tuple.monotone_sort a h'

theorem perm_mem {σ : Equiv.Perm (Fin n)} {P : Matrix (Fin n) (Fin n) 𝕜} (h : ∀ i j, P i j = if i = σ j then 1 else 0) : P ∈ unitary _ := by
  have : star P * P = 1 := by ext; simp [mul_apply, h, one_apply, eq_comm]
  exact Unitary.mem_iff.2 ⟨this, mul_eq_one_comm.1 this⟩

theorem three_unit {σ₁ σ₂ : Equiv.Perm (Fin n)} {b₁ b₂ b₃ : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A ∈ unitary _) {P₁ P₂ B₁ B₂ B₃ : Matrix (Fin n) (Fin n) 𝕜}
    (h₁ : ∀ i j, P₁ i j = if i = σ₁ j then 1 else 0) (h₂ : ∀ i j, P₂ i j = if i = σ₂ j then 1 else 0)
    (s₁ : Sp (·.1 / b₁) B₁) (s₂ : Sp (·.1 / b₂) B₂) (s₃ : Sp (·.1 / b₃) B₃)
    (h : A = B₃ * P₂ * B₂ * P₁ * B₁) : ∃ B₁ B₂ B₃ : Matrix (Fin n) (Fin n) 𝕜, Sp (·.1 / b₁) B₁ ∧ Sp (·.1 / b₂) B₂ ∧ Sp (·.1 / b₃) B₃ ∧
      B₁ ∈ unitary _ ∧ B₂ ∈ unitary _ ∧ B₃ ∈ unitary _ ∧ A = B₃ * P₂ * B₂ * P₁ * B₁ := by
  have uA : IsUnit A := (Unitary.toUnits ⟨_, hA⟩).isUnit
  have u₃ : IsUnit B₃ := by
    rw [h, mul_assoc, mul_assoc, mul_assoc] at uA
    exact isUnit_of_mul_isUnit_left uA
  have u₁ : IsUnit B₁ := by
    rw [h] at uA
    exact isUnit_of_mul_isUnit_right uA
  obtain ⟨Q₃, q₃, t₃, r₃⟩ := qr_lab u₃ s₃ fun i => ((σ₂.symm i).1 / b₂ : ℕ)
  obtain ⟨Q₁, q₁, t₁, r₁⟩ := qr_lab u₁.star (l := fun i => i.1 / b₁) (fun i j hij => by simp [s₁ j i hij.symm]) fun i => -((σ₁ i).1 / b₂ : ℕ)
  have p₁ := perm_mem h₁
  have p₂ := perm_mem h₂
  let a (i : Fin n) : ℤ := (i.1 / b₂ : ℕ)
  let W := star P₂ * star Q₃ * A * Q₁ * star P₁
  have hW : W ∈ unitary _ := mul_mem (mul_mem (mul_mem (mul_mem (Unitary.star_mem p₂) (Unitary.star_mem q₃)) hA) q₁) (Unitary.star_mem p₁)
  have c {σ : Equiv.Perm (Fin n)} {P : Matrix (Fin n) (Fin n) 𝕜} (h : ∀ i j, P i j = if i = σ j then 1 else 0) (X : Matrix (Fin n) (Fin n) 𝕜) (i j) :
      (star P * X * P) i j = X (σ i) (σ j) ∧ (P * X * star P) i j = X (σ.symm i) (σ.symm j) := by
    constructor
    · simp [mul_apply, h]
    · simp [mul_apply, h, ← Equiv.symm_apply_eq]
  have e₃ : BlockTriangular (star P₂ * (star Q₃ * B₃) * P₂) a := fun i j hij => by
    rw [(c h₂ ..).1]
    exact r₃ (by simpa [a] using hij)
  have e₁ : BlockTriangular (P₁ * (B₁ * Q₁) * star P₁) a := fun i j hij => by
    rw [(c h₁ ..).2, ← star_star (B₁ * Q₁), star_mul, star_apply, r₁ (by simpa [a] using hij), star_zero]
  have hW' : W = star P₂ * (star Q₃ * B₃) * P₂ * B₂ * (P₁ * (B₁ * Q₁) * star P₁) := by
    simp only [W, h, mul_assoc]
  have hs := unit_tri hW (a := a) (hW' ▸ (e₃.mul fun i j hij => s₂ i j fun e => hij.ne' (congrArg Nat.cast e)).mul e₁)
  refine ⟨star Q₁, W, Q₃, fun i j hij => by simp [t₁ j i hij.symm], fun i j hij => hs i j fun e => hij (Nat.cast_injective e), t₃, Unitary.star_mem q₁, hW, q₃, ?_⟩
  have c {U : Matrix (Fin n) (Fin n) 𝕜} (h : U ∈ unitary _) (X : Matrix (Fin n) (Fin n) 𝕜) : U * (star U * X) = X ∧ star U * (U * X) = X := by
    rw [← mul_assoc, ← mul_assoc, (Unitary.mem_iff.1 h).1, (Unitary.mem_iff.1 h).2, one_mul]
    exact ⟨rfl, rfl⟩
  simp only [W, mul_assoc]
  rw [(c p₂ _).1, (c q₃ _).1, (c p₁ _).2, (Unitary.mem_iff.1 q₁).2, mul_one]

theorem three_iff {σ₁ σ₂ : Equiv.Perm (Fin n)} {b₁ b₂ b₃ : ℕ} {A P₁ P₂ : Matrix (Fin n) (Fin n) 𝕜}
    (h₁ : ∀ i j, P₁ i j = if i = σ₁ j then 1 else 0) (h₂ : ∀ i j, P₂ i j = if i = σ₂ j then 1 else 0) :
    ((∃ B₁ B₂ B₃ : Matrix (Fin n) (Fin n) 𝕜, Sp (·.1 / b₁) B₁ ∧ Sp (·.1 / b₂) B₂ ∧ Sp (·.1 / b₃) B₃ ∧
      A = B₃ * P₂ * B₂ * P₁ * B₁) ∧ A ∈ unitary _) ↔ ∃ B₁ B₂ B₃ : Matrix (Fin n) (Fin n) 𝕜, Sp (·.1 / b₁) B₁ ∧ Sp (·.1 / b₂) B₂ ∧ Sp (·.1 / b₃) B₃ ∧
      B₁ ∈ unitary _ ∧ B₂ ∈ unitary _ ∧ B₃ ∈ unitary _ ∧ A = B₃ * P₂ * B₂ * P₁ * B₁ := by
  constructor
  · rintro ⟨⟨B₁, B₂, B₃, s₁, s₂, s₃, h⟩, hA⟩
    exact three_unit hA h₁ h₂ s₁ s₂ s₃ h
  · rintro ⟨B₁, B₂, B₃, s₁, s₂, s₃, u₁, u₂, u₃, rfl⟩
    exact ⟨⟨B₁, B₂, B₃, s₁, s₂, s₃, rfl⟩, mul_mem (mul_mem (mul_mem (mul_mem u₃ (perm_mem h₂)) u₂) (perm_mem h₁)) u₁⟩

theorem two_iff {σ : Equiv.Perm (Fin n)} {b₁ b₂ : ℕ} {A P : Matrix (Fin n) (Fin n) 𝕜} (hP : ∀ i j, P i j = if i = σ j then 1 else 0) :
    ((∃ B₁ B₂ : Matrix (Fin n) (Fin n) 𝕜, Sp (·.1 / b₁) B₁ ∧ Sp (·.1 / b₂) B₂ ∧ A = B₂ * P * B₁) ∧ A ∈ unitary _) ↔
      ∃ B₁ B₂ : Matrix (Fin n) (Fin n) 𝕜, Sp (·.1 / b₁) B₁ ∧ Sp (·.1 / b₂) B₂ ∧ B₁ ∈ unitary _ ∧ B₂ ∈ unitary _ ∧ A = B₂ * P * B₁ := by
  constructor
  · rintro ⟨⟨B₁, B₂, s₁, s₂, h⟩, hA⟩
    obtain ⟨C₁, D, C₃, t₁, t₂, t₃, u₁, u₂, u₃, h⟩ := three_unit (σ₁ := 1) (P₁ := 1) (B₂ := 1) (b₂ := 1) hA (fun _ _ => rfl) hP s₁
      (fun i j hij => one_apply_ne fun e => hij (e ▸ rfl)) s₂ (by simpa using h)
    refine ⟨D * C₁, C₃, fun i j hij => ?_, t₃, mul_mem u₂ u₁, u₃, by simpa [mul_assoc] using h⟩
    refine (mul_apply ..).trans (Finset.sum_eq_zero fun k _ => ?_)
    by_cases e : i = k
    · rw [← e, t₁ i j hij, mul_zero]
    · rw [t₂ i k (by simpa [Fin.val_inj] using e), zero_mul]
  · rintro ⟨B₁, B₂, s₁, s₂, u₁, u₂, rfl⟩
    exact ⟨⟨B₁, B₂, s₁, s₂, rfl⟩, mul_mem (mul_mem u₂ (perm_mem hP)) u₁⟩
end
end GS
