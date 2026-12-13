module
public import GS.Collision
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

/-! # Dimensions and an unconditional base -/
noncomputable section
open Matrix Module
open scoped Matrix.Norms.L2Operator
namespace GS
set_option backward.isDefEq.respectTransparency false
attribute [local instance] matrixAlgebra
variable {q : ℕ}

lemma reflection (K : Type) [RCLike K] (hq : 3 ≤ q) : ∃ Q : M K q, IsU Q ∧ Full Q := by
  let C : M K q := Matrix.of fun _ _ => 2 / q
  have n : (q:K) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  refine ⟨1-C,IsU.of ?_,fun i j => ?_⟩
  · have h : C * C = C+C := by
      ext i j; simp [C,mul_apply]; field_simp; ring
    have k : Cᴴ = C := by ext; simp [C]
    simp [k,sub_mul,mul_sub,h]
  · rw [Matrix.sub_apply,sub_ne_zero,Matrix.one_apply]
    change _ ≠ (2:K) / q
    rw [Ne,eq_div_iff n]; split <;> simp; exact_mod_cast (show q ≠ 2 by omega)

lemma real_collision (hq : 3 ≤ q) {Q : M ℝ q} (u : IsU Q) (h : Full Q) :
    Shuffle (tensor Q) ∧ ¬EuclideanAtSubset {T | Shuffle T} (tensor Q) := by
  let o : Fin q := ⟨0,by omega⟩
  refine collision o u h (Axis.circle (finrank ℝ (Sk (M ℝ q)) - 2)) ?_
  have t : finrank ℝ (Sk ℝ) = 0 := by
    exact Submodule.finrank_eq_zero.mpr (eq_bot_iff.mpr fun x hx => neg_eq_self.mp (Eq.symm hx))
  let r : Sk (M ℝ q) →ₗ[ℝ] (Rest o → ℝ) := {
    toFun z j := z.val o j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have s : Function.Surjective r := by
    intro y
    let T : M ℝ q := fun _ j => if h : j = o then 0 else y ⟨j,h⟩
    refine ⟨⟨T-Tᵀ,?_⟩,?_⟩
    · change (T-Tᵀ)ᵀ = _; simp
    · funext j; change T o j - T j o = _; simp [T,j.property]
  have := LinearMap.finrank_le_finrank_of_surjective s
  simp [Rest,Phases,finrank_prod,finrank_pi_fintype,Fintype.card_subtype_compl,Axis.Plane,t] at this ⊢
  omega

open Complex
lemma twice (G : Type) [NormedRing G] [NormedAlgebra ℝ G] [StarRing G] [StarModule ℝ G]
    [Module ℂ G] [StarModule ℂ G] [SMulCommClass ℂ ℝ G] [FiniteDimensional ℝ G] :
    finrank ℝ G = 2 * finrank ℝ (Sk G) := by
  let e : selfAdjoint G ≃ₗ[ℝ] skewAdjoint G := {
    toFun x := ⟨I • x.val,by simp⟩
    invFun x := ⟨-I • x.val,by simp [selfAdjoint.mem_iff]⟩
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp [smul_comm I]
    left_inv := by intro x; ext; simp [smul_smul]
    right_inv := by intro x; ext; simp [smul_smul] }
  rw [two_mul,← finrank_prod]
  exact ((StarModule.decomposeProdAdjoint ℝ G).trans (e.prodCongr (.refl ..))).finrank_eq

/-- The involution itself acts on pairs of complex coordinates. Composing
with the reference involution makes the action at the pole the identity. -/
abbrev Four (m : ℕ) := Matrix (Fin 2) (Fin m) ℂ

def sphere (m : ℕ) (hm : 0 < m) : Thin (Axis ℂ) (Four m) (Four m) := by
  have e (i : Axis ℂ) (v : Four m) : H i * (H i * v) = v := by
    rw [← Matrix.mul_assoc,H_sq,Matrix.one_mul]
  refine ⟨fun p => H p.1 * (H pole * p.2),{p | p.1 = pole},by fun_prop,
    isClosed_eq continuous_fst continuous_const,?_,?_,fun y => ⟨pole,y,rfl,e _ _,rfl⟩,?_,?_⟩
  · rintro i v j w (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [H_neg]
  · intro i v h; rw [← e pole v,← e i (H pole * v),h,Matrix.mul_zero,Matrix.mul_zero]
  · rintro i v j w (a : i = pole) (b : j = pole) h
    subst i j; exact .inr (.inl ⟨rfl,by simpa [e] using h⟩)
  · refine ⟨⟨(0,1),by simp⟩,fun _ _ => 1,fun h => one_ne_zero congr($h 0 ⟨0,hm⟩),fun _ _ => ?_⟩
    simp [pole,Subtype.ext_iff]

lemma complex_collision (hq : 3 ≤ q) (odd : Odd q) {Q : M ℂ q} (u : IsU Q) (h : Full Q) :
    Shuffle (tensor Q) ∧ ¬EuclideanAtSubset {T | Shuffle T} (tensor Q) := by
  obtain ⟨m,rfl⟩ := odd
  refine collision ⟨0,by omega⟩ u h (sphere (m*m) (Nat.mul_pos (by omega) (by omega))) ?_
  have a := twice ℂ
  have b := twice (M ℂ (2*m+1))
  simp [Phases,Rest,Four,finrank_matrix,finrank_prod,finrank_pi_fintype,Fintype.card_subtype_compl] at a b ⊢
  nlinarith
end GS
