module
public import GS.Blocks
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # Cosine–sine exhaustion over either field

Diagonalize one Gram matrix; its complement is diagonal in the same basis.
Gram–Schmidt already takes care of the zero columns. Complete the resulting
first block column by the adjoint quarter turn. -/
noncomputable section
open Matrix InnerProductSpace
namespace GS
variable {K : Type} [RCLike K] {p : ℕ}

lemma normalize {A : M K p} (h : (Aᴴ * A).IsDiag) :
    ∃ U : M K p, IsU U ∧ ∃ d, Uᴴ * A = diagonal d := by
  let f (i) : EuclideanSpace K (Fin p) := WithLp.toLp 2 (A.col i)
  have hf : Pairwise fun i j => ⟪f i, f j⟫_K = 0 := by
    intro i j e
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact h e
  have dim := @finrank_euclideanSpace (Fin p) K _ _
  let E := gramSchmidtOrthonormalBasis dim f
  let U := Matrix.of fun i j => E j i
  have u : IsU U := (EuclideanSpace.basisFun _ _).toMatrix_orthonormalBasis_mem_unitary E
  refine ⟨U,u,fun j => ↑‖f j‖,?_⟩
  have e : A = U * diagonal (fun j => (‖f j‖ : K)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change f j i = E j i * _
    by_cases hj : f j = 0
    · simp [hj]
    · rw [gramSchmidtOrthonormalBasis_apply_of_orthogonal dim hf hj]
      simp [mul_comm, hj]
  rw [e, u.cancel]

lemma first_col (T : Grid K 2 p) (h : IsU T) :
    (T 0 0)ᴴ * T 0 0 + (T 1 0)ᴴ * T 1 0 = 1 := by
  simpa [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] using congr($(h.1) 0 0)

lemma complete {T : Grid K 2 p} (t : IsU T) {c s : Fin p → K}
    (hc : T 0 0 = diagonal c) (hs : T 1 0 = diagonal s) :
    ∃ D : Grid K p 2, D.IsDiag ∧ IsU D ∧ ((flipGrid D)ᴴ * T).IsDiag := by
  let C : Grid K 2 p := !![diagonal c, -(diagonal s)ᴴ; diagonal s, (diagonal c)ᴴ]
  have eq (i : Fin 2) : C i 0 = T i 0 := by fin_cases i <;> simp [C, hc, hs]
  have h := first_col T t
  simp only [hc, hs, diagonal_conjTranspose, diagonal_mul_diagonal] at h
  have u : IsU C := by
    apply IsU.of
    rw [← Matrix.ext_iff]
    simpa [Fin.forall_fin_two,C,mul_apply,Fin.sum_univ_two,diagonal_conjTranspose,
      diagonal_mul_diagonal,star_eq_conjTranspose,mul_comm,add_comm] using h
  refine ⟨flipGrid C, ?_, u.flip, ?_⟩
  · intro i j hij
    simp [← Matrix.ext_iff,Fin.forall_fin_two,C,hij]
  · change (Cᴴ * T).IsDiag
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · simpa [mul_apply, eq, Matrix.one_apply] using congr($(t.1) 0 1)
    · simpa [mul_apply, eq, Matrix.one_apply] using congr($(u.1) 1 0)

theorem cs {A : M K (2*p)} : Shuffle A ↔ IsU A := by
  refine ⟨fun h => h.unit (perm_u _) (perm_u _).adj, fun h => ?_⟩
  let T := blocks A
  have t : IsU T := (view_u _ _).mpr h
  let H := isHermitian_conjTranspose_mul_self (T 0 0)
  let V : M K p := H.eigenvectorUnitary
  have v : IsU V := H.eigenvectorUnitary.property
  let R := diagonal ![V,(1 : M K p)]
  have r : IsU R := (diagonal_u _).mpr (Fin.forall_fin_two.mpr ⟨v,IsU.one⟩)
  let B := T * R
  have d : ((B 0 0)ᴴ * B 0 0).IsDiag := by
    simp only [B,R,mul_diagonal,cons_val_zero,conjTranspose_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ (T 0 0)ᴴ]
    have e := H.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at e
    rw [e]
    exact isDiag_diagonal _
  obtain ⟨U,u,c,hc⟩ := normalize d
  obtain ⟨W,w,s,hs⟩ := normalize (A := B 1 0) (by
    rw [eq_sub_of_add_eq' (first_col B (t.mul r))]; exact isDiag_one.sub d)
  let L := diagonal ![U,W]
  have l : IsU L := (diagonal_u _).mpr (Fin.forall_fin_two.mpr ⟨u,w⟩)
  have a (i) : (Lᴴ * B) i 0 = (![U,W] i)ᴴ * B i 0 := by simp [L,star_eq_conjTranspose,diagonal_conjTranspose]
  have m := l.adj.mul (t.mul r)
  obtain ⟨D,d,b,e⟩ := complete m ((a 0).trans hc) ((a 1).trans hs)
  have y := b.flip
  have x := (y.adj.mul m).mul r.adj
  let X := (flipGrid D)ᴴ * (Lᴴ * B) * Rᴴ
  have f : X.IsDiag := by
    unfold X B
    rw [← e.diagonal_diag]
    simp [R, diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [shuffle_iff]
  refine ⟨X.diag,D.diag,![U,W],(diagonal_u _).mp ?_, (diagonal_u _).mp ?_,(diagonal_u _).mp l,?_⟩
  · rw [f.diagonal_diag]; exact x
  · rw [d.diagonal_diag]; exact b
  · rw [d.diagonal_diag,f.diagonal_diag]
    simp only [X,B,Matrix.mul_assoc,r.2,Matrix.mul_one,y.cancel']
    exact (l.cancel' _).symm
end GS
