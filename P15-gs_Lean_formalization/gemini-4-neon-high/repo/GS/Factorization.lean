module

public import GS.Defs
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix InnerProductSpace
open scoped BigOperators InnerProductSpace

namespace GS.Factorization

/-! ### Part 1: Unified `[RCLike 𝕜]` 2-factor and 3-factor orthogonal/unitary sufficiency -/
section UnitarySufficiency
variable {𝕜 : Type*} [RCLike 𝕜]

lemma unitary_blockTriangular_supp {n : ℕ} {block : Fin n → ℕ} {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : IsU U) (ht : ∀ i j, block j < block i → U i j = 0) : Supp block U := by
  intro i₀ j₀ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let S : Finset (Fin n) := Finset.univ.filter (fun i => block i ≤ block i₀)
    have hrow : ∀ i, ∑ j, ‖U i j‖ ^ 2 = 1 := fun i => by
      simpa [Matrix.mul_apply, RCLike.mul_conj, ← sq] using congrArg RCLike.re (congrFun (congrFun hU.2 i) i)
    have hcol : ∀ j, ∑ i, ‖U i j‖ ^ 2 = 1 := fun j => by
      simpa [Matrix.mul_apply, RCLike.conj_mul, ← sq] using congrArg RCLike.re (congrFun (congrFun hU.1 j) j)
    have h1 : ∑ i ∈ S, ∑ j, ‖U i j‖ ^ 2 = (S.card : ℝ) := by simp [hrow]
    have h2 : ∑ i ∈ S, ∑ j ∈ S, ‖U i j‖ ^ 2 = (S.card : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_congr rfl fun j hj => Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj hi; simp [ht i j (by omega)]]
      simp [hcol]
    have hdiff : ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, ‖U i j‖ ^ 2 = 0 := by
      rw [Finset.sum_congr rfl fun i _ => (Finset.sum_sdiff (Finset.subset_univ S)).symm.trans (add_comm _ _),
        Finset.sum_add_distrib] at h1; linarith
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hdiff i₀ (by simp [S])
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hinner j₀ (by simp [S]; omega)))
  · exact ht i₀ j₀ hgt

lemma exists_ordinary_qr {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ V R : Matrix (Fin n) (Fin n) 𝕜, IsU V ∧ (∀ i j : Fin n, j < i → R i j = 0) ∧ A = V * R := by
  let e₀ := EuclideanSpace.basisFun (Fin n) 𝕜
  let f : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j => ∑ k, A k j • e₀ k
  have hdim : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by simp
  let e := gramSchmidtOrthonormalBasis hdim f
  let U : Matrix (Fin n) (Fin n) 𝕜 := fun i j => ⟪e₀ i, e j⟫_𝕜
  refine ⟨U, fun i j => ⟪e i, f j⟫_𝕜, isU_of_left ?_,
    fun i j hij => gramSchmidtOrthonormalBasis_inv_triangular hdim f hij, ?_⟩
  · ext i j
    calc (Uᴴ * U) i j = ∑ k : Fin n, ⟪e i, e₀ k⟫_𝕜 * ⟪e₀ k, e j⟫_𝕜 := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by
            simp only [U, Matrix.conjTranspose_apply, ← inner_conj_symm (e i) (e₀ k)]; rfl
      _ = ⟪e i, e j⟫_𝕜 := e₀.sum_inner_mul_inner _ _
      _ = (1 : Matrix (Fin n) (Fin n) 𝕜) i j := by simpa [Matrix.one_apply] using orthonormal_iff_ite.mp e.orthonormal i j
  · ext i j
    have hcoords : ⟪e₀ i, f j⟫_𝕜 = A i j := by
      simp [f, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e₀.orthonormal]
    exact hcoords.symm.trans (e.sum_inner_mul_inner _ _).symm

lemma upper_diag_ne_zero {n : ℕ} {R : Matrix (Fin n) (Fin n) 𝕜}
    (ht : ∀ i j : Fin n, j < i → R i j = 0) (hdet : IsUnit R.det) (i : Fin n) : R i i ≠ 0 := fun hi =>
  hdet.ne_zero (by rw [Matrix.det_of_isUpperTriangular fun a b h => ht a b h]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)

lemma upper_gram_supp {n : ℕ} {block : Fin n → ℕ} {R : Matrix (Fin n) (Fin n) 𝕜}
    (ht : ∀ i j : Fin n, j < i → R i j = 0) (hdet : IsUnit R.det) (hG : Supp block (Rᴴ * R)) :
    Supp block R := by
  suffices ∀ m (i j : Fin n), i.val = m → block i ≠ block j → R i j = 0 from fun i j => this i.val i j rfl
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j hm hij
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => hij (congrArg block e)) with _ | hgt
    · have h0 : (Rᴴ * R) i j = 0 := hG i j hij
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
      · exact (mul_eq_zero.mp h0).resolve_left (by simpa using upper_diag_ne_zero ht hdet i)
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt_k | hgt_k
        · by_cases hbk : block k = block i
          · rw [ih k.val (by omega) k j rfl (hbk ▸ hij), mul_zero]
          · simp [ih k.val (by omega) k i rfl hbk]
        · simp [ht k i hgt_k]
      · simp
    · exact ht i j hgt

lemma upper_inv_supp {n : ℕ} {block : Fin n → ℕ} {R : Matrix (Fin n) (Fin n) 𝕜}
    (ht : ∀ i j : Fin n, j < i → R i j = 0) (hdet : IsUnit R.det) (hR : Supp block R) :
    Supp block R⁻¹ := by
  suffices ∀ d (i j : Fin n), n - 1 - i.val = d → block i ≠ block j → R⁻¹ i j = 0 from
    fun i j => this (n - 1 - i.val) i j rfl
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hd hij
    have h0 : (R * R⁻¹) i j = 0 := by
      rw [Matrix.mul_nonsing_inv R hdet]; simp [show i ≠ j from fun e => hij (congrArg block e)]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
    · exact (mul_eq_zero.mp h0).resolve_left (upper_diag_ne_zero ht hdet i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt_k | hgt_k
      · simp [ht i k hlt_k]
      · by_cases hbk : block k = block j
        · simp [hR i k (hbk ▸ hij)]
        · rw [ih (n - 1 - k.val) (by omega) k j rfl hbk, mul_zero]
    · simp

lemma structuredQR {n : ℕ} (block : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) 𝕜)
    (σ : Equiv.Perm (Fin n)) (hB : Supp block B) (hdet : IsUnit B.det) :
    ∃ U R : Matrix (Fin n) (Fin n) 𝕜,
      Supp block U ∧ IsU U ∧ (∀ i j : Fin n, j < i → R i j = 0) ∧
      B * pMat σ = U * pMat σ * R := by
  let P : Matrix (Fin n) (Fin n) 𝕜 := pMat σ
  have hP : IsU P := pMat_isU σ
  let B' := Pᴴ * B * P
  have hB' : Supp (block ∘ σ) B' := fun i j h => by
    simp only [B', P, pMat_conjTranspose, Matrix.mul_assoc, pMat_mul, mul_pMat, Equiv.symm_symm]
    exact hB (σ i) (σ j) h
  obtain ⟨U', R, hU', htR, hfac⟩ := exists_ordinary_qr B'
  have hPdet : P.det ≠ 0 := fun hz => by have := congrArg Matrix.det hP.1; simp [Matrix.det_mul, hz] at this
  have hdetR : IsUnit R.det := isUnit_iff_ne_zero.mpr fun hz =>
    (by simp [B', Matrix.det_mul, hdet.ne_zero, hPdet] : B'.det ≠ 0) (by rw [hfac, Matrix.det_mul, hz, mul_zero])
  have hGram : Rᴴ * R = B'ᴴ * B' := by
    rw [hfac, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U'ᴴ U', hU'.1, Matrix.one_mul]
  have hRsupp : Supp (block ∘ σ) R := upper_gram_supp htR hdetR (hGram ▸ hB'.conjTranspose.mul hB')
  have hU'supp : Supp (block ∘ σ) U' := by
    rw [show U' = B' * R⁻¹ by rw [hfac, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdetR, Matrix.mul_one]]
    exact hB'.mul (upper_inv_supp htR hdetR hRsupp)
  refine ⟨P * U' * Pᴴ, R, fun i j hij => ?_, (hP.mul hU').mul hP.conjTranspose, htR, ?_⟩
  · simp only [P, pMat_conjTranspose, pMat_mul, mul_pMat]; exact hU'supp (σ.symm i) (σ.symm j) (by simpa using hij)
  · calc B * P = P * B' := by simp only [B', ← Matrix.mul_assoc, hP.2, Matrix.one_mul]
      _ = P * U' * Pᴴ * P * R := by rw [hfac]; simp only [Matrix.mul_assoc, hP.1, Matrix.mul_one]

lemma structuredRQ {n : ℕ} (block : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) 𝕜)
    (σ : Equiv.Perm (Fin n)) (hB : Supp block B) (hdet : IsUnit B.det) :
    ∃ U R : Matrix (Fin n) (Fin n) 𝕜,
      Supp block U ∧ IsU U ∧ (∀ i j : Fin n, j < i → R i j = 0) ∧
      pMat σ * B = R * pMat σ * U := by
  let ρ : Equiv.Perm (Fin n) := Fin.revPerm
  let J : Matrix (Fin n) (Fin n) 𝕜 := pMat ρ
  have hJ : IsU J := pMat_isU ρ
  obtain ⟨V, T, hV, hoV, hT, he⟩ := structuredQR block Bᴴ (ρ.trans σ.symm) hB.conjTranspose
    (by rw [Matrix.det_conjTranspose]; exact hdet.map (starRingEnd 𝕜))
  refine ⟨Vᴴ, J * Tᴴ * Jᴴ, hV.conjTranspose, hoV.conjTranspose, fun i j hji => ?_, ?_⟩
  · simp only [J, pMat_conjTranspose, pMat_mul, mul_pMat, Matrix.conjTranspose_apply]
    simp [hT (ρ.symm j) (ρ.symm i) (by simp only [Fin.lt_def, ρ, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]; omega)]
  · have h := congrArg (fun X => J * Xᴴ) he
    rw [pMat_trans, ← pMat_conjTranspose] at h
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, show (pMat ρ : Matrix (Fin n) (Fin n) 𝕜) = J from rfl, hJ.2, Matrix.one_mul] using h

theorem threeFactor_RCLike {n : ℕ} (b₁ b₂ b₃ : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∃ B₁ B₂ B₃, Supp (·.val / b₁) B₁ ∧ Supp (·.val / b₂) B₂ ∧ Supp (·.val / b₃) B₃ ∧
      A = B₃ * pMat σ₂ * B₂ * pMat σ₁ * B₁) ∧ IsU A ↔
    ∃ U₁ U₂ U₃, Supp (·.val / b₁) U₁ ∧ Supp (·.val / b₂) U₂ ∧ Supp (·.val / b₃) U₃ ∧
      IsU U₁ ∧ IsU U₂ ∧ IsU U₃ ∧ A = U₃ * pMat σ₂ * U₂ * pMat σ₁ * U₁ := by
  let P₁ : Matrix (Fin n) (Fin n) 𝕜 := pMat σ₁; let P₂ : Matrix (Fin n) (Fin n) 𝕜 := pMat σ₂
  have hP₁ : IsU P₁ := pMat_isU σ₁; have hP₂ : IsU P₂ := pMat_isU σ₂
  refine ⟨?_, fun ⟨U₁, U₂, U₃, hu₁, hu₂, hu₃, ho₁, ho₂, ho₃, hA⟩ =>
    ⟨⟨U₁, U₂, U₃, hu₁, hu₂, hu₃, hA⟩, hA ▸ (((ho₃.mul hP₂).mul ho₂).mul hP₁).mul ho₁⟩⟩
  rintro ⟨⟨B₁, B₂, B₃, hb₁, hb₂, hb₃, he⟩, hA⟩
  have hprod : B₃.det * P₂.det * B₂.det * P₁.det * B₁.det ≠ 0 := by
    have hdetA : A.det ≠ 0 := fun hz => by have := congrArg Matrix.det hA.1; simp [Matrix.det_mul, hz] at this
    simpa [he, Matrix.det_mul] using hdetA
  obtain ⟨U₃, R₃, hu₃, ho₃, ht₃, eq₃⟩ := structuredQR (·.val / b₃) B₃ σ₂ hb₃
    (isUnit_iff_ne_zero.mpr fun h => hprod (by simp [h]))
  obtain ⟨U₁, R₁, hu₁, ho₁, ht₁, eq₁⟩ := structuredRQ (·.val / b₁) B₁ σ₁ hb₁
    (isUnit_iff_ne_zero.mpr fun h => hprod (by simp [h]))
  let U₂ := R₃ * B₂ * R₁
  have hA' : A = U₃ * P₂ * U₂ * P₁ * U₁ := by
    calc A = (B₃ * P₂) * B₂ * (P₁ * B₁) := by rw [he]; simp only [P₁, P₂, Matrix.mul_assoc]
      _ = U₃ * P₂ * U₂ * P₁ * U₁ := by rw [eq₃, eq₁]; simp only [U₂, P₁, P₂, Matrix.mul_assoc]
  have ho₂ : IsU U₂ := by
    have hU₂ : U₂ = P₂ᴴ * U₃ᴴ * A * U₁ᴴ * P₁ᴴ := by
      rw [hA']; symm
      calc P₂ᴴ * U₃ᴴ * (U₃ * P₂ * U₂ * P₁ * U₁) * U₁ᴴ * P₁ᴴ
          = (P₂ᴴ * (U₃ᴴ * U₃) * P₂) * U₂ * (P₁ * (U₁ * U₁ᴴ) * P₁ᴴ) := by simp only [Matrix.mul_assoc]
        _ = U₂ := by rw [ho₃.1, Matrix.mul_one, hP₂.1, Matrix.one_mul, ho₁.2, Matrix.mul_one, hP₁.2, Matrix.mul_one]
    rw [hU₂]; exact (((hP₂.conjTranspose.mul ho₃.conjTranspose).mul hA).mul ho₁.conjTranspose).mul hP₁.conjTranspose
  have htri : ∀ {X Y : Matrix (Fin n) (Fin n) 𝕜},
      (∀ i j, j.val / b₂ < i.val / b₂ → X i j = 0) →
      (∀ i j, j.val / b₂ < i.val / b₂ → Y i j = 0) →
      ∀ i j, j.val / b₂ < i.val / b₂ → (X * Y) i j = 0 := fun hX hY i j hij => by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by
      rcases lt_or_ge (k.val / b₂) (i.val / b₂) with h | h
      · simp [hX i k h]
      · simp [hY k j (lt_of_lt_of_le hij h)]
  have hdiv : ∀ {i j : Fin n}, j.val / b₂ < i.val / b₂ → j < i := fun h =>
    lt_of_not_ge fun hle => not_le_of_gt h (Nat.div_le_div_right hle)
  exact ⟨U₁, U₂, U₃, hu₁, unitary_blockTriangular_supp ho₂
    (htri (htri (fun _ _ h => ht₃ _ _ (hdiv h)) (fun _ _ h => hb₂ _ _ (ne_of_gt h)))
      (fun _ _ h => ht₁ _ _ (hdiv h))), hu₃, ho₁, ho₂, ho₃, hA'⟩

theorem twoFactor_RCLike {n : ℕ} (b₁ b₂ : ℕ) (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∃ B₁ B₂, Supp (·.val / b₁) B₁ ∧ Supp (·.val / b₂) B₂ ∧ A = B₂ * pMat σ * B₁) ∧ IsU A ↔
    ∃ U₁ U₂, Supp (·.val / b₁) U₁ ∧ Supp (·.val / b₂) U₂ ∧ IsU U₁ ∧ IsU U₂ ∧
      A = U₂ * pMat σ * U₁ := by
  have h1 : (pMat (Equiv.refl (Fin n)) : Matrix (Fin n) (Fin n) 𝕜) = 1 := by
    ext i j; by_cases h : i = j <;> simp [pMat, Matrix.one_apply, h]
  refine ⟨?_, fun ⟨U₁, U₂, hu₁, hu₂, ho₁, ho₂, hA⟩ => ⟨⟨U₁, U₂, hu₁, hu₂, hA⟩, hA ▸ (ho₂.mul (pMat_isU σ)).mul ho₁⟩⟩
  rintro ⟨⟨B₁, B₂, hb₁, hb₂, he⟩, hA⟩
  obtain ⟨U₁, U₂, U₃, hu₁, hu₂, hu₃, ho₁, ho₂, ho₃, hprod⟩ :=
    (threeFactor_RCLike b₁ b₂ 1 σ (Equiv.refl _) A).mp ⟨⟨B₁, B₂, 1, hb₁, hb₂, Supp.one, by simp [he, h1]⟩, hA⟩
  have hu₃' : Supp (·.val / b₂) U₃ := fun i j h => hu₃ i j fun e => by
    simp only [Nat.div_one] at e; exact h (congrArg (·.val / b₂) (Fin.ext e))
  exact ⟨U₁, U₃ * U₂, hu₁, hu₃'.mul hu₂, ho₁, ho₃.mul ho₂, by simpa [h1, Matrix.mul_assoc] using hprod⟩

end UnitarySufficiency

/-! ### Part 2: Four-factor counterexample (unitary obstruction + real witness) -/
section FourFactor
set_option maxHeartbeats 800000

def bd6 (d : Fin 3 → Mat 2) : Mat 6 := fun i j =>
  if i.val / 2 = j.val / 2 then d ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ else 0

lemma bd6_supp (d : Fin 3 → Mat 2) : BlockDiagonal 2 (bd6 d) := fun _ _ h => ite_eq_right_iff.mpr fun e => (h e).elim

def b2 : Fin 3 → Mat 2 := ![!![1, 1; 1, -3], !![1, 1; 1, -1/3], !![1, 1; 1, 1/3]]
def b3 : Fin 3 → Mat 2 := ![!![1, 1; 1, 1/3], !![1, 1; 1, -1/3], !![1, 1; 1, -3]]
def bH : Fin 3 → Mat 2 := ![!![7/4, -3; -3, 21/4], !![1/4, 1/3; 1/3, 1/2], !![3/4, -1; -1, 3/2]]
def bG : Fin 3 → Mat 2 := ![!![2, -8/3; -8/3, 4], !![4/3, 8/9; 8/9, 2/3], !![28/9, -16/3; -16/3, 28/3]]
def b1 : Fin 3 → Mat 2 :=
  let s2 := Real.sqrt 2; let s3 := Real.sqrt 3; let s7 := Real.sqrt 7
  ![!![1/2 * s7, 0; -6/7 * s7, 1/14 * s3 * s7], !![1/2, 0; 2/3, 1/6 * s2], !![1/2 * s3, 0; -2/3 * s3, 1/6 * s2 * s3]]
def b4 : Fin 3 → Mat 2 :=
  let s2 := Real.sqrt 2; let s3 := Real.sqrt 3; let s7 := Real.sqrt 7
  ![!![1/2 * s2, 0; 2, 3/2], !![1/2 * s3, 0; -s2 * s3, 3/2 * s2 * s3], !![3/14 * s7, 0; 6/7 * s3 * s7, 1/2 * s3 * s7]]
def C : Mat 6 := !![1, 1, 1, 0, 1, 0; 1, 0, -3, 1, 0, 1;
  0, -1/3, 0, 1, 1, 1/3; 1, 1/3, 1, 0, 1/3, 0;
  -1/3, 0, 1, 1, 0, 1; 0, -1/3, 0, -3, 1, -1]

def Q : Mat 6 := bd6 b4 * C * bd6 b1
def ofR (M : Mat 6) : CMat 6 := fun i j => (M i j : ℂ)

lemma ofR_mul (A B : Mat 6) : ofR (A * B) = ofR A * ofR B := by ext i j; simp [ofR, Matrix.mul_apply]

lemma ofR_orth {A : Mat 6} (h : Orthogonal A) : Unitary (ofR A) := by
  have hH : (ofR A)ᴴ = ofR Aᵀ := by ext i j; simp [ofR]
  have h1 : ofR (1 : Mat 6) = 1 := by ext i j; by_cases e : i = j <;> simp [ofR, Matrix.one_apply, e]
  exact ⟨by rw [hH, ← ofR_mul, h.1, h1], by rw [hH, ← ofR_mul, h.2, h1]⟩

lemma bd6_mul (d₁ d₂ : Fin 3 → Mat 2) : bd6 d₁ * bd6 d₂ = bd6 fun k => d₁ k * d₂ k := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bd6, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two]

lemma bd6_transpose (d : Fin 3 → Mat 2) : (bd6 d)ᵀ = bd6 fun k => (d k)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bd6]

lemma Q_inA4 : InA4 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P Q := by
  have hcore : GS.M4.P * bd6 b3 * GS.M4.P * bd6 b2 * GS.M4.P = C := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [GS.M4.P, bd6, b2, b3, C, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_six]
  exact ⟨bd6 b1, bd6 b2, bd6 b3, bd6 b4, bd6_supp _, bd6_supp _, bd6_supp _, bd6_supp _,
    by simp [Q, product4, ← hcore, Matrix.mul_assoc]⟩

lemma Q_orth : Orthogonal Q := by
  have h1 : C * bd6 bH * Cᵀ = bd6 bG := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, bd6, bH, bG, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_six] <;> norm_num
  have h2 : bd6 b1 * (bd6 b1)ᵀ = bd6 bH := by
    rw [bd6_transpose, bd6_mul]; congr 1; funext k; ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [b1, bH, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Real.sq_sqrt] <;> norm_num
  have h3 : bd6 b4 * bd6 bG * (bd6 b4)ᵀ = 1 := by
    rw [bd6_transpose, bd6_mul, bd6_mul]
    have h1eq : (1 : Mat 6) = bd6 fun _ => 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [bd6]
    rw [h1eq]; congr 1; funext k; ext a b
    fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [b4, bG, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Real.sq_sqrt] <;> norm_num
  have hQQ : Q * Qᵀ = 1 := by
    calc Q * Qᵀ = bd6 b4 * (C * (bd6 b1 * (bd6 b1)ᵀ) * Cᵀ) * (bd6 b4)ᵀ := by simp [Q, Matrix.mul_assoc]
      _ = 1 := by rw [h2, h1, h3]
  exact ⟨mul_eq_one_comm.mp hQQ, hQQ⟩

def cell (i : Fin 3) (a : Fin 2) : Fin 6 := ⟨2 * i.val + a.val, by omega⟩
def blk2 {α : Type*} (M : Matrix (Fin 6) (Fin 6) α) (i j : Fin 3) : Matrix (Fin 2) (Fin 2) α :=
  M.submatrix (cell i) (cell j)
def ndb (M : CMat 6) (i j : Fin 3) : ℝ := ‖(blk2 M i j).det‖

lemma blk2_outer {α : Type*} [CommRing α] (A M B : Matrix (Fin 6) (Fin 6) α)
    (hA : ∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 → A i j = 0)
    (hB : ∀ i j : Fin 6, i.val / 2 ≠ j.val / 2 → B i j = 0) (i j : Fin 3) :
    blk2 (A * M * B) i j = blk2 A i i * blk2 M i j * blk2 B j j := by
  ext a b; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [blk2, cell, Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_two, hA, hB]

lemma blk2_unitary (A : CMat 6) (hA : UnitaryGeometry.CBlockDiagonal 2 A)
    (ho : Unitary A) (i : Fin 3) : Unitary (blk2 A i i) := by
  have h := blk2_outer Aᴴ 1 A (fun r c hrc => by simp [hA c r hrc.symm]) hA i i
  rw [Matrix.mul_one, ho.1, show blk2 (1 : CMat 6) i i = 1 by
    ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [blk2, cell], Matrix.mul_one] at h
  exact ⟨h.symm, mul_eq_one_comm.mp h.symm⟩

lemma unitary_norm_det {n : ℕ} (U : CMat n) (hU : Unitary U) : ‖U.det‖ = 1 := by
  have h := congrArg (fun X : CMat n => ‖X.det‖) hU.1
  simp only [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star, Matrix.det_one, norm_one] at h
  nlinarith [norm_nonneg U.det]

lemma unitary2_norms (W : CMat 2) (hW : Unitary W) :
    ‖W 1 0‖ = ‖W 0 1‖ ∧ ‖W 1 1‖ = ‖W 0 0‖ ∧ ‖W 0 0‖ ^ 2 + ‖W 0 1‖ ^ 2 = 1 := by
  have h00 := congrArg Complex.re (congrFun (congrFun hW.1 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun hW.1 1) 1)
  have hr0 := congrArg Complex.re (congrFun (congrFun hW.2 0) 0)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Complex.add_re, Complex.one_re, Complex.star_def, Complex.conj_mul', Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re] at h00 h11 hr0
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith),
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith), hr0⟩

lemma not_QC_inA4U : ¬ UnitaryGeometry.CInA4Unitary 2 2 2 2 (ofR GS.M4.P) (ofR GS.M4.P) (ofR GS.M4.P) (ofR Q) := by
  let PC := ofR GS.M4.P; let QC := ofR Q
  rintro ⟨U₁, U₂, U₃, U₄, hu₁, hu₂, hu₃, hu₄, ho₁, ho₂, ho₃, ho₄, hQ⟩
  have hndb : ∀ i j, ndb QC i j = ndb (PC * U₃ * PC * U₂ * PC) i j := fun i j => by
    have hmul : QC = U₄ * (PC * U₃ * PC * U₂ * PC) * U₁ := by simpa [UnitaryGeometry.product4, Matrix.mul_assoc] using hQ
    rw [ndb, hmul, blk2_outer _ _ _ hu₄ hu₁, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul,
      unitary_norm_det _ (blk2_unitary U₄ hu₄ ho₄ i), unitary_norm_det _ (blk2_unitary U₁ hu₁ ho₁ j), one_mul, mul_one]; rfl
  have hQsq : ∀ i j, ndb QC i j ^ 2 = (b4 i).det ^ 2 * (blk2 C i j).det ^ 2 * (b1 j).det ^ 2 := fun i j => by
    have hbd : ∀ d k, blk2 (bd6 d) k k = d k := fun d k => by ext a b; fin_cases k <;> fin_cases a <;> fin_cases b <;> simp [blk2, cell, bd6]
    have hQC : (blk2 QC i j).det = ((blk2 Q i j).det : ℂ) := by simp [blk2, QC, ofR, Matrix.det_fin_two]
    rw [ndb, hQC, Complex.norm_real, Real.norm_eq_abs, sq_abs, Q,
      blk2_outer _ C _ (bd6_supp b4) (bd6_supp b1) i j, hbd, hbd, Matrix.det_mul, Matrix.det_mul]
    ring
  have hdsq : ndb QC 0 0 ^ 2 = 27 / 128 ∧ ndb QC 0 2 ^ 2 = 9 / 64 ∧ ndb QC 1 0 ^ 2 = 27 / 128 ∧
      ndb QC 1 1 ^ 2 = 9 / 64 ∧ ndb QC 2 1 ^ 2 = 27 / 128 ∧ ndb QC 2 2 ^ 2 = 27 / 128 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hQsq]; simp [b1, b4, C, blk2, cell, Matrix.det_fin_two, mul_pow, Real.sq_sqrt]; norm_num)
  let W : Fin 3 → CMat 2 := fun i => blk2 U₃ i i; let Y : Fin 3 → CMat 2 := fun i => blk2 U₂ i i
  have hw := fun i => unitary2_norms (W i) (blk2_unitary U₃ hu₃ ho₃ i)
  have hy := fun i => unitary2_norms (Y i) (blk2_unitary U₂ hu₂ ho₂ i)
  let a := fun i => ‖W i 0 0‖; let b := fun i => ‖W i 0 1‖
  let e := fun i => ‖Y i 0 0‖; let f := fun i => ‖Y i 0 1‖
  have hU3z : ∀ r c : Fin 6, r.val / 2 ≠ c.val / 2 → U₃ r c = 0 := hu₃
  have hU2z : ∀ r c : Fin 6, r.val / 2 ≠ c.val / 2 → U₂ r c = 0 := hu₂
  have hw1 : ∀ i, ‖U₃ (cell i 1) (cell i 0)‖ = b i := fun i => (hw i).1
  have hw2 : ∀ i, ‖U₃ (cell i 1) (cell i 1)‖ = a i := fun i => (hw i).2.1
  have hy1 : ∀ i, ‖U₂ (cell i 1) (cell i 0)‖ = f i := fun i => (hy i).1
  have hy2 : ∀ i, ‖U₂ (cell i 1) (cell i 1)‖ = e i := fun i => (hy i).2.1
  have he : ndb QC 0 0 = b 0 * b 1 * f 1 * f 0 ∧ ndb QC 0 2 = a 1 * b 0 * e 1 * f 2 ∧
      ndb QC 1 0 = a 2 * b 0 * e 0 * e 1 ∧ ndb QC 1 1 = b 2 * b 0 * f 0 * f 2 ∧
      ndb QC 2 1 = a 1 * a 2 * f 2 * e 0 ∧ ndb QC 2 2 = b 1 * b 2 * f 2 * f 1 := by
    have h3 : ‖U₃ 1 0‖ = b 0 ∧ ‖U₃ 3 2‖ = b 1 ∧ ‖U₃ 5 4‖ = b 2 ∧ ‖U₃ 3 3‖ = a 1 ∧ ‖U₃ 5 5‖ = a 2 :=
      ⟨hw1 0, hw1 1, hw1 2, hw2 1, hw2 2⟩
    have h2 : ‖U₂ 1 0‖ = f 0 ∧ ‖U₂ 3 2‖ = f 1 ∧ ‖U₂ 5 4‖ = f 2 ∧ ‖U₂ 1 1‖ = e 0 ∧ ‖U₂ 3 3‖ = e 1 :=
      ⟨hy1 0, hy1 1, hy1 2, hy2 0, hy2 1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hndb, ndb]
       simp [blk2, cell, PC, ofR, GS.M4.P, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_six,
         hU3z, hU2z, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2,
         h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, a, b, e, f, W, Y]; ring)
  rcases hdsq with ⟨hd00, hd02, hd10, hd11, hd21, hd22⟩
  rcases he with ⟨e00, e02, e10, e11, e21, e22⟩
  have hmul1 : b 0 ^ 2 * e 1 ^ 2 = 3 / 8 := by
    have : (a 1 * a 2 * f 2 * e 0) ^ 2 * (b 0 ^ 2 * e 1 ^ 2) ^ 2 =
        (a 1 * b 0 * e 1 * f 2) ^ 2 * (a 2 * b 0 * e 0 * e 1) ^ 2 := by ring
    rw [← e21, ← e02, ← e10, hd21, hd02, hd10] at this; nlinarith [mul_nonneg (sq_nonneg (b 0)) (sq_nonneg (e 1))]
  have hmul2 : a 1 ^ 2 * f 2 ^ 2 = 3 / 8 := by
    have : (a 2 * b 0 * e 0 * e 1) ^ 2 * (a 1 ^ 2 * f 2 ^ 2) ^ 2 =
        (a 1 * b 0 * e 1 * f 2) ^ 2 * (a 1 * a 2 * f 2 * e 0) ^ 2 := by ring
    rw [← e10, ← e02, ← e21, hd10, hd02, hd21] at this; nlinarith [mul_nonneg (sq_nonneg (a 1)) (sq_nonneg (f 2))]
  have hmul3 : b 1 ^ 2 * f 1 ^ 2 = 9 / 16 := by
    have : (b 2 * b 0 * f 0 * f 2) ^ 2 * (b 1 ^ 2 * f 1 ^ 2) ^ 2 =
        (b 0 * b 1 * f 1 * f 0) ^ 2 * (b 1 * b 2 * f 2 * f 1) ^ 2 := by ring
    rw [← e11, ← e00, ← e22, hd11, hd00, hd22] at this; nlinarith [mul_nonneg (sq_nonneg (b 1)) (sq_nonneg (f 1))]
  have hb0 : b 0 ^ 2 ≤ 1 := by linarith [(hw 0).2.2, sq_nonneg (a 0)]
  have hf2 : f 2 ^ 2 ≤ 1 := by linarith [(hy 2).2.2, sq_nonneg (e 2)]
  have h1 : f 1 ^ 2 ≤ 1 - b 0 ^ 2 * e 1 ^ 2 := by nlinarith [(hy 1).2.2, sq_nonneg (e 1)]
  have h2 : b 1 ^ 2 ≤ 1 - a 1 ^ 2 * f 2 ^ 2 := by nlinarith [(hw 1).2.2, sq_nonneg (a 1)]
  nlinarith [sq_nonneg (f 1), sq_nonneg (b 1)]

lemma ofR_bd {M : Mat 6} (h : BlockDiagonal 2 M) : UnitaryGeometry.CBlockDiagonal 2 (ofR M) :=
  fun i j hij => by simp [ofR, h i j hij]

lemma unitary_four_factor_counterexample :
    ∃ A : CMat 6, let P : CMat 6 := fun i j => (GS.M4.P i j : ℂ)
      UnitaryGeometry.CInA4 2 2 2 2 P P P A ∧ Unitary A ∧
      ¬ UnitaryGeometry.CInA4Unitary 2 2 2 2 P P P A := by
  refine ⟨ofR Q, ?_, ofR_orth Q_orth, not_QC_inA4U⟩
  rcases Q_inA4 with ⟨B₁, B₂, B₃, B₄, hb₁, hb₂, hb₃, hb₄, hQ⟩
  exact ⟨ofR B₁, ofR B₂, ofR B₃, ofR B₄, ofR_bd hb₁, ofR_bd hb₂, ofR_bd hb₃, ofR_bd hb₄,
    by simpa [product4, UnitaryGeometry.product4, ofR_mul,
      show (fun i j => (GS.M4.P i j : ℂ)) = ofR GS.M4.P from rfl] using congrArg ofR hQ⟩

lemma four_factor_counterexample :
    ∃ A : Mat 6, InA4 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P A ∧ Orthogonal A ∧
      ¬ InA4Orth 2 2 2 2 GS.M4.P GS.M4.P GS.M4.P A := by
  refine ⟨Q, Q_inA4, Q_orth, ?_⟩
  rintro ⟨B₁, B₂, B₃, B₄, hb₁, hb₂, hb₃, hb₄, ho₁, ho₂, ho₃, ho₄, hQ⟩
  exact not_QC_inA4U ⟨ofR B₁, ofR B₂, ofR B₃, ofR B₄, ofR_bd hb₁, ofR_bd hb₂, ofR_bd hb₃, ofR_bd hb₄,
    ofR_orth ho₁, ofR_orth ho₂, ofR_orth ho₃, ofR_orth ho₄,
    by simpa [product4, UnitaryGeometry.product4, ofR_mul] using congrArg ofR hQ⟩

end FourFactor

end GS.Factorization
