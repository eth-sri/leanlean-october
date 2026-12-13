module

public import RequestProject.LocalRank
public import RequestProject.CutPhase

/-!
# The local spectral bound

The flux inequality is diagonal on a spectral arc. Hence projection of
observations onto Neumann traces is injective there. No inversion of the
Cayley transform is needed, even when the central energy is an eigenvalue.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace
local notation "L" => (2 * π)
local notation "Op" => (Ell2 →L[ℂ] Ell2)

abbrev modes (Ω : Set ℂ) (e : ℝ) := (h1HelmholtzForm Ω e).toLinearMap.ker

variable {Ω : Set ℂ} {γ : ℝ → ℂ} (hb : Bornology.IsBounded Ω)
  (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ)

instance (Ω : Set ℂ) (e : ℝ) : CompleteSpace (modes Ω e) :=
  (h1HelmholtzForm Ω e).isClosed_ker.completeSpace_coe

include hb hL in
theorem modes_finite (e : ℝ) : FiniteDimensional ℂ (modes Ω e) := by
  let T := ((e+1 : ℝ):ℂ) • ((ContinuousLinearMap.adjoint (h1Value Ω)).comp (h1Value Ω))
  have ht : IsCompactOperator T :=
    ((h1Value_isCompactOperator hb hL).clm_comp (ContinuousLinearMap.adjoint (h1Value Ω))).smul ((e+1 : ℝ):ℂ)
  have he : modes Ω e = Module.End.eigenspace T.toLinearMap 1 := by
    ext u
    change u - T u = 0 ↔ _
    rw [Module.End.mem_eigenspace_iff,one_smul,sub_eq_zero,eq_comm]; rfl
  rw [he]; exact ContinuousLinearMap.finite_dimensional_eigenspace ht _ one_ne_zero

private def detect (e : ℝ) : BoundaryL2 →ₗ[ℂ] modes Ω e :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := ↥(modes Ω e)) (F := BoundaryL2) ((h1BoundaryTrace hb hL hγ).domRestrict (modes Ω e))).toLinearMap

variable {hb hL hγ} {e δ : ℝ}

private lemma perp {b} (h : detect hb hL hγ e b = 0) : PerpAt hb hL hγ e b := by
  intro u hu
  change u ∈ modes Ω e at hu
  have hi := congrArg (inner ℂ (⟨u, hu⟩ : modes Ω e)) h
  rw [detect, ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right] at hi
  refine hi.trans ?_
  change ⟪u, (0 : NeumannH1 Ω)⟫_ℂ = 0
  rw [Submodule.coe_inner, Submodule.coe_zero, inner_zero_right]

def arc (ε : ℝ) (U : Op) := {p : EigIdx U | argNeg (eigVal U p) + L < ε}

private lemma arc_estimate (hd : 0 < δ) {z : ℂ} (hz : ‖z‖ = 1)
    (ha : argNeg z + L < min (π/2) (δ * (2/π))) : ‖conj z - 1‖^2 < δ * z.im := by
  let t := argNeg z + L
  have ht : 0 < t := by unfold t; linarith [(argNeg_mem z).1]
  have hex : Complex.exp (t * Complex.I) = z := by
    unfold t; push_cast
    rw [add_mul, Complex.exp_add, exp_argNeg hz, Complex.exp_two_pi_mul_I, mul_one]
  have hn := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
  rw [mul_comm, hex, Real.norm_eq_abs, abs_of_pos ht] at hn
  have hsin : 2/π*t ≤ z.im := by
    rw [← hex, Complex.exp_ofReal_mul_I_im]
    exact Real.mul_le_sin ht.le (lt_min_iff.mp ha).1.le
  rw [show conj z - 1 = conj (z-1) by simp, RCLike.norm_conj]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_lt ?_
  rw [sq]; refine lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_min_iff.mp ha).2 ht) ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsin hd.le

private lemma bound_arc {U : Op} (hU : Diagonal U) (hd : 0 < δ)
    {ε : ℝ} (hε : ε ≤ min (π/2) (δ * (2/π))) {F : Type*} [AddCommGroup F] [Module ℂ F]
    (f : Ell2 →ₗ[ℂ] F)
    (hf : ∀ v, f v = 0 → δ * -(⟪v, star U v⟫_ℂ).im ≤ ‖star U v - v‖^2) :
    LinearIndependent ℂ (fun i : arc ε U => f (eigVec U i.1)) := by
  let b (i : arc ε U) := eigVec U i.1
  let z (i : arc ε U) : ℂ := eigVal U i.1
  have ho : Orthonormal ℂ b := (eigVec U).orthonormal.comp _ Subtype.val_injective
  have hlt i : ‖conj (z i) - 1‖ ^ 2 < δ * (z i).im :=
    arc_estimate hd (norm_eigVal U i.1) (lt_of_lt_of_le i.property hε)
  have hs (i) : star U (b i) = conj (z i) • b i :=
    hU.star_apply _
  rw [linearIndependent_iff']
  intro s c he j hj
  by_contra hne
  let v := ∑ i ∈ s, c i • b i
  have hi := hf v (by unfold v; rw [map_sum]; simp_rw [map_smul]; exact he)
  apply hi.not_gt
  have heq : star U v = ∑ i ∈ s, (c i * conj (z i)) • b i := by
    simp [v, hs, smul_smul]
  have hsub : star U v - v = ∑ i ∈ s, (c i * (conj (z i) - 1)) • b i := by
    rw [heq]; simp only [v, ← Finset.sum_sub_distrib, ← sub_smul, mul_sub, mul_one]
  rw [hsub, heq, norm_sq_eq_re_inner (𝕜 := ℂ), ho.inner_sum, ho.inner_sum c]
  change (∑ _i ∈ s, _ : ℂ).re < _
  rw [Complex.re_sum, Complex.im_sum, ← Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, norm_mul, mul_pow]
  simp only [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_im, zero_mul, add_zero, Complex.ofReal_re, Complex.conj_im, mul_neg, neg_neg]
  simp_rw [mul_assoc δ, mul_left_comm δ]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (sq_nonneg _))
    ⟨j,hj,mul_lt_mul_of_pos_left (hlt j) (by positivity)⟩

include hb hL hγ in
theorem arc_rank (he : 0 ≤ e) : ∃ δ > 0, ∃ a > 0, ∀ E ≥ 0, |E - e| < δ →
    ∀ ε ≤ a, (arc ε (monodromyAt γ E)).Finite ∧
      (arc ε (monodromyAt γ E)).ncard ≤ Module.finrank ℂ (modes Ω e) := by
  obtain ⟨δ, hd, h⟩ := local_flux hb hL hγ he
  refine ⟨δ,hd,min (π/2) (δ*(2/π)),by positivity,fun E hE hEe ε hε => ?_⟩
  obtain ⟨_,hK⟩ := hγ.lipschitz
  obtain ⟨W,hW⟩ := transport_exists_of_lipschitz γ hK E
  have hs : star (monodromyAt γ E) = W L := by
    rw [monodromyAt_eq hW, monodromy, ← ContinuousLinearMap.star_eq_adjoint, star_star]
  have hi := bound_arc (diagonal_monodromy hK hγ.periodic.eq hE) hd hε
    ((detect hb hL hγ e).comp (observations hW)) (fun v hv => by
      rw [hs]; exact h hE hEe hW v (perp hv))
  haveI := modes_finite hb hL e
  haveI := hi.finite
  letI := Fintype.ofFinite (arc ε (monodromyAt γ E))
  exact ⟨Set.toFinite _, by rw [← Set.fintypeCard_eq_ncard]; exact hi.fintype_card_le_finrank⟩

include hb hL hγ in
/-- The fixed space cannot exhaust ℓ²: on it, every observation must
itself be an eigenfunction trace by reconstruction. -/
theorem nonempty_spectrum (he : 0 < e) : ∃ i, eigVal (monodromyAt γ e) i ≠ 1 := by
  obtain ⟨_,hK⟩ := hγ.lipschitz
  obtain ⟨W,hW⟩ := transport_exists_of_lipschitz γ hK e
  by_contra! hn
  have hi : monodromyAt γ e = 1 := by
    ext1 v
    let U := monodromyAt γ e
    apply (eigVec U).repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      (diagonal_monodromy hK hγ.periodic.eq he.le).star_apply,hn, map_one,one_smul]; rfl
  have h1 : W L = 1 := by
    rw [monodromyAt_eq hW, monodromy, ← ContinuousLinearMap.star_eq_adjoint] at hi
    rw [← star_star (W L), hi, star_one]
  let F := (detect hb hL hγ e).comp (observations hW)
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hc : Compatible hγ e (observations hW v) := fun a ha => by
      rw [obs_pairing hγ hW v ha, h1]; simp
    obtain ⟨u,hu⟩ := lift_lip hb hL hγ (lip_obs hW v) (by simp [obs, hW.zero, h1])
    change h1BoundaryTrace hb hL hγ u = observations hW v at hu
    rw [← hu] at hc
    obtain ⟨w,hw,ht⟩ := compatible_lift hb hL hγ he u hc
    have hz := perp (b := observations hW v) (show detect hb hL hγ e _ = 0 from hv) w hw
    rw [ht, hu, inner_self_eq_zero] at hz
    exact obs_injective hγ he hW v hz
  haveI := modes_finite hb hL e
  haveI := FiniteDimensional.of_injective F hinj
  have ho : Orthonormal ℂ basisVec := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases h : i = j <;> simp [basisVec, lp.inner_single_left, lp.single_apply, h]
  haveI := ho.linearIndependent.finite
  exact not_finite ℕ

end PolyaNeumann
end
