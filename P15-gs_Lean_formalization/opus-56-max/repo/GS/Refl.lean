import GS.Fam
import GS.Key
open Matrix NormedSpace Filter Topology
namespace GS
section
variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

theorem euc_tr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) {S : Set X} {T : Set Y} (H : ∀ x, x ∈ S ↔ h x ∈ T) {x : X} (hE : EuclideanAtSubset S x) : EuclideanAtSubset T (h x) :=
  let ⟨hx, U, hU, hxU, d, V, hV, ⟨φ⟩⟩ := hE
  ⟨(H x).1 hx, h.symm ⁻¹' U, hU.preimage h.symm.continuous, by simpa, d, V, hV, ⟨(h.subtype fun y => by simp [H]).symm.trans φ⟩⟩

/-- transfer of a singular base point to consecutive indices -/
theorem sing_tr {q : ℕ} {S : Set (Matrix (Fin (q*2)) (Fin (q*2)) 𝕜)} (hS : ∀ M, M ∈ S ↔ M.submatrix finProdFinEquiv finProdFinEquiv ∈ Fam 𝕜 (Fin q) (Fin 2)) {x : Matrix (Fin q × Fin 2) (Fin q × Fin 2) 𝕜} (sx : Sp Prod.snd x) (ux : x ∈ unitary _)
    (h : ¬EuclideanAtSubset (Fam 𝕜 (Fin q) (Fin 2)) x) : x.submatrix finProdFinEquiv.symm finProdFinEquiv.symm ∈ S ∧ ¬EuclideanAtSubset S (x.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) := by
  have s1 : Sp Prod.fst (1 : Matrix (Fin q × Fin 2) (Fin q × Fin 2) 𝕜) := fun i j h => one_apply_ne fun e => h (e ▸ rfl)
  exact ⟨(hS _).2 (by simpa using ⟨1, x, 1, s1, sx, s1, one_mem _, ux, one_mem _, by simp⟩), fun hE => h (by
    convert euc_tr ⟨reindex finProdFinEquiv.symm finProdFinEquiv.symm, continuous_id.matrix_submatrix _ _, continuous_id.matrix_submatrix _ _⟩ hS hE
    exact Matrix.ext fun i j => congrArg₂ x (finProdFinEquiv.symm_apply_apply i).symm (finProdFinEquiv.symm_apply_apply j).symm)⟩

theorem unit_near {x : Matrix ι ι 𝕜} (hx : x ∈ unitary _) : ∀ᶠ M in 𝓝 x, M ∈ unitary _ → star (star x * M) = star x * M → M = x := by
  have h := Unitary.mem_iff.1 hx
  have : ContinuousAt (fun M => (star x * M + 1).det) x := by fun_prop
  filter_upwards [this.eventually_ne (y := 0) (by simp [h.1, ← two_smul 𝕜 (1 : Matrix ι ι 𝕜)])] with M hM u hs
  have h' : (star x * M + 1) * (star x * M - 1) = 0 := by
    have := (Unitary.mem_iff.1 (mul_mem (Unitary.star_mem hx) u)).1
    rw [hs] at this
    rw [add_mul, mul_sub, this]; simp
  have := congr(x * $(sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM)).mul_right_eq_zero.1 h')))
  rwa [← mul_assoc, h.2, one_mul, mul_one] at this

theorem unit_tri {W : Matrix ι ι 𝕜} (hW : W ∈ unitary _) {a : ι → ℤ} (h : BlockTriangular W a) (i j) (hij : a i ≠ a j) : W i j = 0 := by
  rcases lt_or_gt_of_ne hij with h' | h'
  · have := invertibleOfLeftInverse _ _ (Unitary.mem_iff.1 hW).1
    have := blockTriangular_inv_of_blockTriangular h h'
    rw [inv_eq_left_inv (Unitary.mem_iff.1 hW).1] at this
    simpa using this
  · exact h h'

/-- hermitian involutions of trace zero -/
def Rf (s : Matrix (Fin 2) (Fin 2) 𝕜) : Prop := s 1 1 = -s 0 0 ∧ s 1 0 = star (s 0 1) ∧ star (s 0 0) = s 0 0 ∧ s 0 0 * s 0 0 + s 0 1 * star (s 0 1) = 1

theorem rf_conj {g : Matrix (Fin 2) (Fin 2) 𝕜} (h : g ∈ unitary _) : Rf (g * diagonal ![1, -1] * star g) := by
  have ⟨h1, h2⟩ := Unitary.mem_iff.1 h
  have d : star (diagonal ![1, -1]) = (diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) 𝕜) := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have e1 : star (g * diagonal ![1, -1] * star g) = g * diagonal ![1, -1] * star g := by rw [star_mul, star_mul, star_star, d, mul_assoc]
  have e2 : g * diagonal ![1, -1] * star g * (g * diagonal ![1, -1] * star g) = 1 := by
    rw [mul_assoc, ← mul_assoc (star g), ← mul_assoc (star g), h1, one_mul, mul_assoc, ← mul_assoc (diagonal _), diagonal_mul_diagonal]
    convert h2
    convert one_mul _
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, congr($e1 1 0).symm, congr($e1 0 0), ?_⟩
  · have a := congr($h1 0 0)
    have b := congr($h1 1 1)
    simp [mul_apply] at a b ⊢
    linear_combination a - b
  · have := congr($e2 0 0)
    rw [mul_apply, Fin.sum_univ_two, ← congr($e1 1 0)] at this
    exact this

theorem bl_mul {A B : Matrix (ι × Fin 2) (ι × Fin 2) 𝕜} (i j) : (Sp Prod.fst A → (A * B).submatrix (Prod.mk i) (Prod.mk j) = A.submatrix (Prod.mk i) (Prod.mk i) * B.submatrix (Prod.mk i) (Prod.mk j)) ∧
    (Sp Prod.fst B → (A * B).submatrix (Prod.mk i) (Prod.mk j) = A.submatrix (Prod.mk i) (Prod.mk j) * B.submatrix (Prod.mk j) (Prod.mk j)) := by
  constructor <;> intro h <;> ext r s <;> simp only [submatrix_apply, mul_apply, Fintype.sum_prod_type]
  · exact Finset.sum_eq_single i (fun k _ hk => Finset.sum_eq_zero fun t _ => by rw [h (i, r) (k, t) hk.symm, zero_mul]) (by simp)
  · exact Finset.sum_eq_single j (fun k _ hk => Finset.sum_eq_zero fun t _ => by rw [h (k, t) (j, s) hk, mul_zero]) (by simp)

theorem bl_unit {u : Matrix (ι × Fin 2) (ι × Fin 2) 𝕜} (su : Sp Prod.fst u) (uu : u ∈ unitary _) (i : ι) : u.submatrix (Prod.mk i) (Prod.mk i) ∈ unitary _ := by
  have := congr(submatrix $((Unitary.mem_iff.1 uu).2) (Prod.mk i) (Prod.mk i))
  rw [(bl_mul i i).1 su, submatrix_one _ (Prod.mk_right_injective i)] at this
  exact Unitary.mem_iff.2 ⟨mul_eq_one_comm.1 this, this⟩

/-- blocks of a member of the family intertwine reflections attached to rows and columns -/
theorem bl_refl {w v u : Matrix (ι × Fin 2) (ι × Fin 2) 𝕜} (sw : Sp Prod.fst w) (sv : Sp Prod.snd v) (su : Sp Prod.fst u) (uw : w ∈ unitary _) (uu : u ∈ unitary _) (i j) :
    (u * v * w).submatrix (Prod.mk i) (Prod.mk j) * (star (w.submatrix (Prod.mk j) (Prod.mk j)) * diagonal ![1, -1] * w.submatrix (Prod.mk j) (Prod.mk j)) =
      u.submatrix (Prod.mk i) (Prod.mk i) * diagonal ![1, -1] * star (u.submatrix (Prod.mk i) (Prod.mk i)) * (u * v * w).submatrix (Prod.mk i) (Prod.mk j) := by
  have hv : v.submatrix (Prod.mk i) (Prod.mk j) * diagonal ![1, -1] = diagonal ![1, -1] * v.submatrix (Prod.mk i) (Prod.mk j) := by
    ext r s
    have := sv (i, r) (j, s)
    fin_cases r <;> fin_cases s <;> simp_all
  have h1 X : w.submatrix (Prod.mk j) (Prod.mk j) * (star (w.submatrix (Prod.mk j) (Prod.mk j)) * X) = X := by rw [← mul_assoc, (Unitary.mem_iff.1 (bl_unit sw uw j)).2, one_mul]
  have h2 X : star (u.submatrix (Prod.mk i) (Prod.mk i)) * (u.submatrix (Prod.mk i) (Prod.mk i) * X) = X := by rw [← mul_assoc, (Unitary.mem_iff.1 (bl_unit su uu i)).1, one_mul]
  rw [(bl_mul i j).2 sw, (bl_mul i j).1 su]
  simp only [mul_assoc, h1, h2]
  rw [← mul_assoc (v.submatrix _ _), hv, mul_assoc]

theorem fam_refl {M : Matrix (ι × Fin 2) (ι × Fin 2) 𝕜} (h : M ∈ Fam 𝕜 ι (Fin 2)) : M ∈ unitary _ ∧ ∃ a b : ι → Matrix (Fin 2) (Fin 2) 𝕜, (∀ i, Rf (a i)) ∧ (∀ i, Rf (b i)) ∧
    ∀ i j, M.submatrix (Prod.mk i) (Prod.mk j) * b j = a i * M.submatrix (Prod.mk i) (Prod.mk j) := by
  obtain ⟨w, v, u, sw, sv, su, uw, uv, uu, rfl⟩ := h
  exact ⟨mul_mem (mul_mem uu uv) uw, _, _, fun i => rf_conj (bl_unit su uu i), fun j => by simpa using rf_conj (Unitary.star_mem (bl_unit sw uw j)), bl_refl sw sv su uw uu⟩
end

noncomputable section
theorem dexp3 {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormedAddCommGroup E] [NormedSpace ℝ E] (x : R) (a b c T : E →L[ℝ] R) (hT : ∀ w, T w = a w * x + x * b w + x * c w) :
    HasStrictFDerivAt (fun w => exp (a w) * x * exp (b w) * exp (c w)) T 0 := by
  have h (u : E →L[ℝ] R) : HasStrictFDerivAt (fun x => exp (u x)) u 0 :=
    HasStrictFDerivAt.comp (g := exp) (g' := 1) 0 (by simpa using hasStrictFDerivAt_exp_zero) u.hasStrictFDerivAt
  exact ((((h a).mul_const' x).mul' (h b)).mul' (h c)).congr_fderiv (by ext1 w; simp [hT]; abel)

section
variable {𝕜 κ α : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ] [DecidableEq α]

open scoped Matrix.Norms.Operator in
theorem dF {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (x : Matrix κ κ 𝕜) (a b c T : W →ₗ[ℝ] Matrix κ κ 𝕜) (hT : ∀ w, T w = a w * x + x * b w + x * c w) :
    HasStrictFDerivAt (fun w => exp (a w) * x * exp (b w) * exp (c w)) T.toContinuousLinearMap 0 :=
  dexp3 x a.toContinuousLinearMap b.toContinuousLinearMap c.toContinuousLinearMap T.toContinuousLinearMap hT

/-- skew part of the blocks of a labelling -/
def sk' (f : κ → α) : Matrix κ κ 𝕜 →ₗ[ℝ] Matrix κ κ 𝕜 where
  toFun Y := of fun a b => if f a = f b then (Y - star Y) a b else 0
  map_add' X Y := by ext; simp; split_ifs <;> ring
  map_smul' c Y := by ext; simp [smul_sub]

theorem sk'_mem (f : κ → α) (Y : Matrix κ κ 𝕜) : Sp f (sk' f Y) ∧ star (sk' f Y) = -sk' f Y := by
  refine ⟨fun i j h => ite_eq_right h, ?_⟩
  ext i j
  by_cases h : f i = f j <;> simp [sk', h, eq_comm]
end
end
end GS
