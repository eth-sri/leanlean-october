module
public import GS.Shared
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-! # Shared block geodesics

In the moving frame the velocity pairs against another infinitesimal
action as in the direct product (even when only one input is skew).
Normality follows by moving the generator across the pairing: the
commutator that arises pairs to zero by cyclicity of trace. -/
noncomputable section
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GS
variable {a b n : ℕ} {σ : Equiv.Perm (Fin n)} {τ : ℕ → ℕ} {X Y : Mat n}

lemma Factor.mul (d : a ∣ n) (h : Factor a τ X) (k : Factor a τ Y) : Factor a τ (X*Y) :=
  ⟨h.1.mul k.1,h.2.1.mul k.2.1,tied_mul d h.1 k.1 h.2.2 k.2.2⟩

lemma Gen.expFactor (d : a ∣ n) (h : Gen a τ X) (t : ℝ) : Factor a τ (exp (t • X)) := by
  let A := layer ℝ τ d
  have e : exp (t • X) ∈ A := exp_mem (R := ℝ) (s := A.toSubalgebra)
    A.toSubalgebra.toSubmodule.closed_of_finiteDimensional (A.smul_mem ⟨h.1,h.2.2⟩ t)
  let : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℝ _
  exact ⟨e.1,exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t h.2.1),e.2⟩

lemma fr (X Y : Mat n) : frob X Y = ∑ i, ∑ j, X i j * Y i j := frob_eq X Y

lemma fr_swap (X Y : Mat n) : frob X Y = frob Y X := by simp [fr,mul_comm]

lemma skew {C W : Mat n} (hc : Cᵀ = -C) (hw : Wᵀ = -W) (X Y : Mat n) :
    frob (C * X + X * W) Y = -frob X (C * Y + Y * W) := by
  change ((C * X + X * W)ᵀ * Y).trace = -(Xᵀ * _).trace
  simp [add_mul,mul_add,Matrix.mul_assoc,hc,hw]
  rw [trace_mul_cycle' Xᵀ Y W,add_comm]

lemma cycle (h : Xᵀ = -X) (Y : Mat n) : frob X (X*Y) = frob X (Y*X) := by
  change (Xᵀ * _).trace = (Xᵀ * _).trace
  simp [h,trace_mul_cycle' X Y X]

lemma flow (C W L R P : Mat n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => L * exp (s • C) * P * (exp (s • W) * R))
      (L * exp (t • C) * (C * P + P * W) * (exp (t • W) * R)) t := by
  simpa [Matrix.mul_assoc,mul_add,add_mul] using!
    (((hasDerivAt_exp_smul_const C t).const_mul L).mul_const P).fun_mul
      ((hasDerivAt_exp_smul_const' W t).mul_const R)

variable (hn : Function.Injective (fun i : Fin n => (i.val / b, (σ i).val / a)))
include hn

lemma cross (hx : BD a X) (hy : BD b Y) (h : Xᵀ = -X ∨ Yᵀ = -Y) :
    frob (X * perm ℝ σ) (perm ℝ σ * Y) = 0 := by
  rw [fr]
  apply Finset.sum_eq_zero; intro i _
  obtain ⟨i,rfl⟩ := σ.surjective i
  apply Finset.sum_eq_zero; intro j _
  simp only [mul_perm,perm_mul,Equiv.symm_apply_apply]
  simp only [← Matrix.ext_iff,transpose_apply,Matrix.neg_apply] at h
  specialize @hn i j
  grind [Supp]

variable {C W D T : Mat n} (c : BD a C) (hc : Cᵀ = -C) (w : BD b W) (hw : Wᵀ = -W)
  (d : BD a D) (t : BD b T)
include c hc w hw d t

lemma pairing :
    let P := perm ℝ σ
    frob (C * P + P * W) (D * P + P * T) = frob C D + frob W T := by
  have h := frob_mul IsU.one (perm_u σ) C D
  have k := frob_mul (perm_u σ) IsU.one W T
  simp only [Matrix.one_mul,Matrix.mul_one] at h k
  simp only [map_add,LinearMap.add_apply,h,k,fr_swap (perm ℝ σ * W) (D * perm ℝ σ),
    cross hn c t (.inl hc),cross hn d w (.inr hw),zero_add,add_zero]

lemma acceleration (hd : Dᵀ = -D) (ht : Tᵀ = -T) :
    let P := perm ℝ σ
    let V := C * P + P * W
    frob (C * V + V * W) (D * P + P * T) = 0 := by
  intro P V
  have h := skew hd ht V V
  rw [fr_swap _ V] at h
  rw [skew hc hw, show C * (D * P + P * T) + (D * P + P * T) * W = (D * V + V * T) +
    (C * D * P + P * (T * W)) - (D * C * P + P * (W * T)) by unfold V; noncomm_ring,
    map_sub,map_add,pairing hn c hc w hw (c.mul d) (t.mul w),pairing hn c hc w hw (d.mul c) (w.mul t),
    cycle hc,cycle hw,neg_eq_self.mp h.symm]
  abel

end GS
