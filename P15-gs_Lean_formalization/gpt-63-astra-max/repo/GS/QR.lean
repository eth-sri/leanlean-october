module

public import GS.Basic
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

/-! # Structured Gram–Schmidt

The columns may be processed in *any* linear order. The recursion never
introduces entries in other blocks: its projection coefficients onto such
blocks vanish. Applying this once with the dual order gives RQ as well. -/
noncomputable section
open Matrix InnerProductSpace
namespace GS
variable {K : Type} [RCLike K]

theorem qr {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    {b : ι → ℕ} (σ : Equiv.Perm ι) {A : Matrix ι ι K} (ha : Supp b A) (hu : IsUnit A) :
    ∃ V : Matrix ι ι K, IsU V ∧ Supp b (V * (perm K σ)ᴴ) ∧
      (Vᴴ * (A * perm K σ)).IsUpperTriangular := by
  let f (j : ι) : EuclideanSpace K ι := WithLp.toLp 2 (A.col (σ j))
  have hf : LinearIndependent K f :=
    ((linearIndependent_cols_of_isUnit hu).comp σ σ.injective).map'
      (WithLp.linearEquiv 2 K _).symm.toLinearMap (LinearEquiv.ker _)
  have dim := @finrank_euclideanSpace ι K _ _
  let e := gramSchmidtOrthonormalBasis dim f
  have hz : ∀ j i, b i ≠ b (σ j) → gramSchmidt K f j i = 0 := by
    intro j
    apply wellFounded_lt.induction j
    intro j ih i hi
    rw [gramSchmidt_def]
    simp [Submodule.starProjection_singleton, show f j i = 0 from ha i _ hi]
    apply Finset.sum_eq_zero
    intro k hk
    specialize ih k (Finset.mem_Iio.mp hk)
    by_cases h : b i = b (σ k)
    · have h0 : ⟪gramSchmidt K f k, f j⟫_K = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        apply Finset.sum_eq_zero
        intro l _
        simp only [Pi.star_apply, f, col_apply]
        grind [Supp,star_zero]
      simp [h0]
    · simp [ih i h]
  refine ⟨Matrix.of fun i j => e j i, (EuclideanSpace.basisFun ι K).toMatrix_orthonormalBasis_mem_unitary e, ?_, ?_⟩
  · intro i j hij
    rw [perm_adj, mul_perm]
    have hn : gramSchmidtNormed K f (σ.symm j) ≠ 0 := by
      simp [gramSchmidtNormed, gramSchmidt_ne_zero _ hf]
    change e _ i = 0
    rw [gramSchmidtOrthonormalBasis_apply dim hn]
    simp [gramSchmidtNormed, hz (σ.symm j) i (by simpa)]
  · intro i j hij
    have h := gramSchmidtOrthonormalBasis_inv_triangular dim f hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    rw [mul_apply]
    simp only [mul_perm]
    exact h

variable {n : ℕ}

/-- Unitary and block triangular implies block diagonal, by inversion. -/
theorem triangular {b : Fin n → ℕ} {A : M K n} (u : IsU A) (h : A.BlockTriangular b) :
    Supp b A := by
  let := u.unit.invertible
  have h' := blockTriangular_inv_of_blockTriangular h
  rw [inv_eq_left_inv u.1] at h'
  simp only [BlockTriangular,conjTranspose_apply,star_eq_zero] at h h'
  grind [Supp]

set_option backward.isDefEq.respectTransparency false in
theorem three (a b c : ℕ) (σ τ : Equiv.Perm (Fin n)) (A : M K n) :
    (∃ X Y Z, BD a X ∧ BD b Y ∧ BD c Z ∧ A = Z * perm K τ * Y * perm K σ * X) ∧ IsU A ↔
      Layers a b c (perm K σ) (perm K τ) A := by
  have p : IsU (perm K σ) := perm_u _
  have q : IsU (perm K τ) := perm_u _
  constructor
  · rintro ⟨⟨X,Y,Z,x,y,z,rfl⟩, h⟩
    have d := h.unit
    simp only [IsUnit.mul_iff] at d
    obtain ⟨V,v,hv,t⟩ := qr τ z d.1.1.1.1
    obtain ⟨(W : M K n),w,hw,s⟩ := qr (ι := (Fin n)ᵒᵈ) σ.symm x.adj d.2.star
    rw [← perm_adj, conjTranspose_conjTranspose] at hw
    rw [← perm_adj] at s
    let r (i : Fin n) := i.val / b
    have ord {i j} (e : r i < r j) : i < j := lt_of_not_ge fun k => e.not_ge (Nat.div_le_div_right k)
    have left : (Vᴴ * (Z * perm K τ)).BlockTriangular r :=
      fun {_ _} e => t (ord e)
    have right : (perm K σ * X * W).BlockTriangular r := by
      intro i j e
      have hh := s (ord e)
      rw [← conjTranspose_mul, ← conjTranspose_mul] at hh
      simpa using hh
    have middle : Y.BlockTriangular r := fun {_ _} e => y _ _ e.ne'
    have tri := (left.mul middle).mul right
    have m := (v.adj.mul h).mul w
    simp only [Matrix.mul_assoc] at m tri
    refine ⟨(W * perm K σ)ᴴ, _, V * (perm K τ)ᴴ, hw.adj, triangular m tri, hv,
      (w.mul p).adj, m, v.mul q.adj, ?_⟩
    simp only [conjTranspose_mul, Matrix.mul_assoc, p.cancel', w.2, q.cancel, v.cancel', Matrix.mul_one]
  · exact fun h => ⟨by grind [Layers], h.unit p q⟩

theorem two (a b : ℕ) (σ : Equiv.Perm (Fin n)) (A : M K n) :
    (∃ X Y, BD a X ∧ BD b Y ∧ A = Y * perm K σ * X) ∧ IsU A ↔
    ∃ X Y, BD a X ∧ BD b Y ∧ IsU X ∧ IsU Y ∧ A = Y * perm K σ * X := by
  constructor
  · rintro ⟨⟨X,Y,x,y,rfl⟩,h⟩
    have e : perm K (Equiv.refl (Fin n)) = 1 := by ext; simp [perm, Matrix.one_apply]; rfl
    obtain ⟨U,V,W,u,v,w,l,m,k,h'⟩ := (three a b b σ (.refl _) _).mp
      ⟨⟨X,Y,1,x,y,fun i j d => one_apply_ne (fun h => d (h ▸ rfl)),by simp [e]⟩,h⟩
    exact ⟨U,W*V,u,w.mul v,l,k.mul m,by simpa [e] using h'⟩
  · rintro ⟨X,Y,x,y,u,v,rfl⟩
    exact ⟨⟨X,Y,x,y,rfl⟩,(v.mul (perm_u σ)).mul u⟩

end GS
