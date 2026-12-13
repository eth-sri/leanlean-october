module
public import GS.Axis
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The sphere of axes in two dimensions

A traceless Hermitian involution has two antipodal orderings of its
one-dimensional eigenspaces. No continuous choice of eigenvectors is needed. -/
noncomputable section
open Matrix RCLike
namespace GS
variable {K : Type} [RCLike K]

abbrev pair (a b : K) := diagonal ![a,b]

def H (i : Axis K) : M K 2 := !![↑i.val.1,i.val.2;star i.val.2,-↑i.val.1]

def mid (i : Axis K) (a b : K) := ((a+b)/2) • (1:M K 2) + ((a-b)/2) • H i

lemma H_inj : Function.Injective (H (K := K)) := fun _ _ e =>
  Subtype.ext (Prod.ext (ofReal_injective congr($e 0 0)) congr($e 0 1))

variable (i : Axis K)

lemma H_neg : H (-i) = - H i := by
  simp [H]

lemma H_adj : (H i)ᴴ = H i := by
  simp [← Matrix.ext_iff,Fin.forall_fin_two,H,star_def]

lemma H_det : det (H i) = -1 := by
  simpa [H,det_fin_two,star_def,mul_conj,← pow_two,sub_eq_add_neg,add_comm] using
    congrArg (fun x : ℝ => -(x:K)) i.property

lemma H_sq : H i * H i = 1 := by
  have e : (H i).adjugate = -H i := by simp [H,adjugate_fin_two]
  simpa [H_det,e] using (H i).mul_adjugate

lemma H_trace : (H i).trace = 0 := by simp [H,trace_fin_two]

lemma mid_diag {g : M K 2} (hg : IsU g)
    (e : g * H pole * gᴴ = H i) (a b : K) : g * pair a b * gᴴ = mid i a b := by
  have h : pair a b = mid pole a b := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [H,mid,pair,pole] <;> ring
  simp [h,mid,Matrix.mul_add,Matrix.add_mul,hg.2,e]

lemma toAxis {g : M K 2} (hg : IsU g) : ∃ i, ∀ a b, g * pair a b * gᴴ = mid i a b := by
  let T := g * H pole * gᴴ
  have t : Tᴴ = T := by simp [T,H_adj,Matrix.mul_assoc]
  have s : det T = -1 := by
    unfold T; rw [det_mul_comm,hg.cancel,H_det]
  have tr : T 1 1 = -T 0 0 := by
    unfold T; rw [eq_neg_iff_add_eq_zero,add_comm,← trace_fin_two,trace_mul_cycle,hg.1,Matrix.one_mul,H_trace]
  obtain ⟨x,hx⟩ := conj_eq_iff_real.mp (show star (T 0 0) = T 0 0 from congr($t 0 0))
  have hy : T 1 0 = star (T 0 1) := congr($t 1 0).symm
  have h : x^2 + ‖T 0 1‖^2 = 1 := by
    apply ofReal_injective (K := K)
    simpa [det_fin_two,hx,hy,tr,star_def,mul_conj,← pow_two,sub_eq_add_neg,add_comm] using congrArg Neg.neg s
  refine ⟨⟨(x,T 0 1),h⟩,mid_diag _ hg ?_⟩
  change T = _
  simp [← Matrix.ext_iff, Fin.forall_fin_two,H,hx,hy,tr]

lemma fromAxis : ∃ g : M K 2, IsU g ∧ ∀ a b, g * pair a b * gᴴ = mid i a b := by
  have h : (H i).IsHermitian := H_adj i
  have p : (H (K := K) pole).IsHermitian := H_adj _
  have e := (h.eigenvalues_eq_eigenvalues_iff p).mpr (by
    rw [charpoly_fin_two,charpoly_fin_two,H_det,H_det,H_trace,H_trace])
  let g := h.eigenvectorUnitary * star p.eigenvectorUnitary
  refine ⟨g,g.property,mid_diag _ g.property ?_⟩
  change Unitary.conjStarAlgAut K _ g (H pole) = _
  rw [Unitary.conjStarAlgAut_mul_apply, p.conjStarAlgAut_star_eigenvectorUnitary,
    ← e,← h.spectral_theorem]

@[simp] lemma mid_same (a : K) : mid i a a = a • (1:M K 2) := by
  simp [mid,← two_mul]

lemma mid_neg (a b : K) : mid (-i) a b = mid i b a := by
  rw [mid,mid,H_neg,add_comm a,← neg_sub a b,neg_div,neg_smul,smul_neg]

/-- The traceless part has the same fibres as an ordinary rank-one tensor. -/
lemma lines {α : Type} (i j : Axis K) (v w : α → K) :
    (∀ t, v t • H i = w t • H j) ↔ Twin i v j w := by
  constructor
  · intro h
    have n : H j ≠ 0 := by intro e; simpa [e] using H_det j
    suffices v = 0 ∨ i = j ∨ i = -j by
      rcases this with rfl|rfl|rfl <;>
        simp [Twin,H_neg,← neg_smul,smul_left_inj n,eq_comm (a := (0:M K 2)),smul_eq_zero,n,funext_iff] at h ⊢ <;> grind
    by_cases a : v = 0
    · exact .inl a
    obtain ⟨t,ht⟩ := Function.ne_iff.mp a
    have p : v t ^ 2 = w t ^ 2 := by simpa [det_smul,H_det] using congr($(h t).det)
    have k := smul_right_injective (M K 2) (show v t ≠ 0 from ht)
    right
    rw [← H_inj.eq_iff,← H_inj.eq_iff,H_neg]
    refine (or_congr k.eq_iff k.eq_iff).mp ?_
    simpa only [smul_neg,← neg_smul,h,smul_left_inj n] using sq_eq_sq_iff_eq_or_eq_neg.mp p.symm
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [H_neg]

lemma mid_fibres {q : ℕ} (i j : Axis K) (A B C D : M K q) :
    (∀ r s, mid i (A r s) (B r s) = mid j (C r s) (D r s)) ↔
    (A = C ∧ B = D ∧ (i = j ∨ A = B)) ∨ (A = D ∧ B = C ∧ i = -j) := by
  constructor
  · intro h
    have a (r s) : A r s + B r s = C r s + D r s := by
      simpa [mid,trace_smul,H_trace] using congr($(h r s).trace)
    have b := (lines i j (Function.uncurry (A-B)) (Function.uncurry (C-D))).mp (by
      rintro ⟨r,s⟩
      specialize h r s
      rw [mid,mid,a,add_right_inj] at h
      simpa [← mul_smul,Function.uncurry,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)] using congr((2:K) • $h))
    have eq : A+B = C+D := Matrix.ext a
    have e : Twin i (A-B) j (C-D) := by
      simpa [Twin,Function.uncurry,funext_iff,Prod.forall,← Matrix.ext_iff] using b
    have : IsAddTorsionFree (M K q) := .of_isTorsionFree K _
    grind only [Twin]
  · rintro (⟨rfl,rfl,rfl|rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp [mid_neg]
end GS
