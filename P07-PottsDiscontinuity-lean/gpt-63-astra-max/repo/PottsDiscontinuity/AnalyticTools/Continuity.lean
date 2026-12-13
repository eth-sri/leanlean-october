module

public import Mathlib

public section

noncomputable section

namespace PottsDiscontinuity.AnalyticTools

open Filter Set Matrix
open scoped Topology Classical Matrix.Norms.L2Operator RealInnerProductSpace

/-!
# Analytic inverse function theorem

This module records the local analytic inverse theorem in the form needed by the Bethe
equation argument.  Mathlib constructs the local inverse as an `OpenPartialHomeomorph`; its
analyticity follows from the analytic power series of the original map and an invertible
derivative.
-/

/-- The local inverse of an analytic map between complete real normed spaces is analytic at the
image of the base point whenever its derivative is a continuous linear equivalence. -/
theorem analyticAt_localInverse
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} {e : E ≃L[ℝ] F}
    (hf : AnalyticAt ℝ f a)
    (hstrict : HasStrictFDerivAt f (e : E →L[ℝ] F) a) :
    AnalyticAt ℝ (hstrict.toOpenPartialHomeomorph f).symm (f a) := by
  let R := hstrict.toOpenPartialHomeomorph f
  exact R.analyticAt_symm' hstrict.mem_toOpenPartialHomeomorph_source hf (by
    simpa [R] using hstrict.hasFDerivAt.fderiv)

/-!
# Real analytic implicit functions in finite dimension

For an equation `F (t, x) = 0`, the map `(t, x) ↦ (t, F (t, x))` has an invertible derivative
whenever the derivative of `F` in `x` is invertible.  Applying the analytic inverse theorem to
that map gives a local analytic solution branch.
-/

def parameterShear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ →L[ℝ] E) : (ℝ × E) ≃L[ℝ] (ℝ × E) where
  toFun p := (p.1, A p.1 + p.2)
  invFun p := (p.1, p.2 - A p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    change (p.1 + q.1, A (p.1 + q.1) + (p.2 + q.2)) =
      (p.1 + q.1, A p.1 + p.2 + (A q.1 + q.2))
    rw [map_add]
    congr 1
    abel
  map_smul' c p := by
    change (c • p.1, A (c • p.1) + c • p.2) =
      (c • p.1, c • (A p.1 + p.2))
    rw [map_smul, smul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A finite-dimensional real analytic implicit function theorem with a one-dimensional
parameter.  The branch is defined on all of `ℝ` by the local inverse's totalized inverse map;
the equation is asserted on a neighborhood of the base parameter. -/
theorem exists_analytic_implicitFunction_with_local_uniqueness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × E → E}
    {t₀ : ℝ} {x₀ : E}
    (hF : AnalyticAt ℝ F (t₀, x₀))
    (hzero : F (t₀, x₀) = 0)
    (e : E ≃L[ℝ] E)
    (hDx : (fderiv ℝ F (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ E) =
      e) :
    ∃ ψ : ℝ → E,
      ψ t₀ = x₀ ∧ AnalyticAt ℝ ψ t₀ ∧
      ∃ W : Set (ℝ × E), ∃ V : Set ℝ,
        IsOpen W ∧ IsOpen V ∧ (t₀, x₀) ∈ W ∧ t₀ ∈ V ∧
        (∀ t ∈ V, (t, ψ t) ∈ W ∧ F (t, ψ t) = 0) ∧
        (∀ t y, (t, y) ∈ W → F (t, y) = 0 → y = ψ t) := by
  let z₀ : ℝ × E := (t₀, x₀)
  let D := fderiv ℝ F z₀
  let A : ℝ →L[ℝ] E := D.comp (ContinuousLinearMap.inl ℝ ℝ E)
  let J :=
    (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) e).trans
      (parameterShear A)
  let g : ℝ × E → ℝ × E := fun z => (z.1, F z)
  let Dg :=
    (ContinuousLinearMap.fst ℝ ℝ E).prod D
  have hsplit (z : ℝ × E) : D z = A z.1 + e z.2 := by
    have hz : z = ContinuousLinearMap.inl ℝ ℝ E z.1 +
        ContinuousLinearMap.inr ℝ ℝ E z.2 := by
      simp
    rw [hz, map_add]
    simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      Prod.fst_add, Prod.snd_add, zero_add, add_zero]
    change D (z.1, 0) + D (0, z.2) = D (z.1, 0) + e z.2
    congr 1
    have hb := congrArg (fun L : E →L[ℝ] E => L z.2) hDx
    assumption
  have hJ (z : ℝ × E) : J z = (z.1, A z.1 + e z.2) := rfl
  have hDg (z : ℝ × E) : Dg z = (z.1, D z) := rfl
  have hlin : Dg = J := by
    apply DFunLike.ext
    simp [*]
  have hGstrict : HasStrictFDerivAt g (J : (ℝ × E) →L[ℝ] (ℝ × E)) z₀ := by
    have h : HasStrictFDerivAt g Dg z₀ := hasStrictFDerivAt_fst.prodMk hF.hasStrictFDerivAt
    rw [hlin] at h
    exact h
  have hzero' : g z₀ = (t₀, 0) := by simp [g, z₀, hzero]
  let R := hGstrict.toOpenPartialHomeomorph g
  let q : ℝ → ℝ × E := fun t => (t, 0)
  let pairBranch : ℝ → ℝ × E := R.symm ∘ q
  let ψ : ℝ → E := fun t => (pairBranch t).2
  have hsource : z₀ ∈ R.source := hGstrict.mem_toOpenPartialHomeomorph_source
  have hψ₀ : ψ t₀ = x₀ := by
    have hqbase : q t₀ = g z₀ := by simp [q, g, z₀, hzero]
    have hleft : R.symm (q t₀) = z₀ := by
      simpa [R, hqbase] using R.left_inv hsource
    simp [ψ, pairBranch, z₀, hleft]
  have hinverse' : AnalyticAt ℝ R.symm (t₀, 0) := by
    simpa [R, g, z₀, hzero] using analyticAt_localInverse (analyticAt_fst.prod hF) hGstrict
  refine ⟨ψ, hψ₀,
    analyticAt_snd.comp (by
      fun_prop), R.source, q ⁻¹' R.target, R.open_source,
    IsOpen.preimage (by fun_prop) R.open_target, hsource, by simpa [hzero'] using
      hGstrict.image_mem_toOpenPartialHomeomorph_target, ?_, ?_⟩
  · intro t ht
    have heq : g (pairBranch t) = q t := R.right_inv ht
    have hfst := congrArg Prod.fst heq
    have hpairEq : pairBranch t = (t, ψ t) := by
      apply Prod.ext
      · exact hfst
      · rfl
    constructor
    · rw [← hpairEq]
      exact R.map_target ht
    · simpa [hpairEq] using congrArg Prod.snd heq
  · intro t y hyW hyzero
    have hgy : g (t, y) = q t := by simp [g, q, hyzero]
    have hleft := R.left_inv hyW
    change R.symm (g (t, y)) = (t, y) at hleft
    rw [hgy] at hleft
    exact (congrArg Prod.snd hleft).symm

end PottsDiscontinuity.AnalyticTools
