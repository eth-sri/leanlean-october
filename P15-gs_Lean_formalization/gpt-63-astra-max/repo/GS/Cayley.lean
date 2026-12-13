module
public import GS.Atlas
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-! # The Cayley transform and local product coordinates in finite dimension -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace GS
set_option backward.isDefEq.respectTransparency false
variable {G : Type} [NormedRing G] [NormedAlgebra ℝ G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cay (x : G) : G := (1 + (2:ℝ)⁻¹ • x) * Ring.inverse (1 - (2:ℝ)⁻¹ • x)

@[simp] lemma cay_zero : cay (0 : G) = 1 := by simp [cay]

variable [FiniteDimensional ℝ G]

lemma cay_comp (L : E →L[ℝ] G) : HasFDerivAt (fun z => cay (L z)) L 0 := by
  have hi : HasFDerivAt Ring.inverse (-(ContinuousLinearMap.id ℝ G))
      (1 - (2:ℝ)⁻¹ • L 0) := by
    rw [map_zero,smul_zero,sub_zero]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Gˣ)).congr_fderiv (by ext; simp)
  have d := L.hasFDerivAt (x := 0) |>.const_smul (2:ℝ)⁻¹
  refine ((d.const_add 1).mul' (hi.comp (0:E) (d.const_sub 1))).congr_fderiv ?_
  ext; norm_num [← add_smul]

variable [StarRing G]

abbrev Sk (G : Type) [NormedRing G] [NormedAlgebra ℝ G] [StarRing G] [StarModule ℝ G] :=
  skewAdjoint.submodule ℝ G

section
variable [CStarRing G]

lemma compact_unitary : IsCompact (unitary G : Set G) := by
  apply (isCompact_sphere (0:G) ‖(1:G)‖).of_isClosed_subset isClosed_unitary
  intro x hx
  simpa using CStarRing.norm_mem_unitary_mul 1 hx

lemma denom {x : G} (hx : x ∈ skewAdjoint G) : IsUnit (1 - x) := by
  have := IsArtinianRing.of_finite ℝ G
  rw [IsArtinianRing.isUnit_iff_isRightRegular,isRightRegular_iff_left_eq_zero_of_mul]
  intro y h
  rw [mul_sub,mul_one,sub_eq_zero] at h
  have e := skewAdjoint.mem_iff.mp (skewAdjoint.conjugate hx y)
  rw [← h,star_mul,star_star] at e
  have : IsAddTorsionFree G := .of_isTorsionFree ℝ G
  exact (CStarRing.mul_star_self_eq_zero_iff y).mp (neg_eq_self.mp e.symm)

variable [StarModule ℝ G]

lemma cay_unit {x : G} (hx : x ∈ skewAdjoint G) : cay x ∈ unitary G := by
  let u := (denom ((Sk G).smul_mem (2:ℝ)⁻¹ hx)).unit
  have h : 1 + (2:ℝ)⁻¹ • x = ↑(star u) := by simp [u,star_smul, skewAdjoint.mem_iff.mp hx]
  change _ * Ring.inverse (u : G) ∈ unitary G
  rw [h,Ring.inverse_unit,Units.mul_inv_mem_unitary,star_star]
  apply Units.ext
  simp [u,star_smul,skewAdjoint.mem_iff.mp hx]
  generalize (2:ℝ)⁻¹ • x = y; noncomm_ring

lemma cay_smooth_comp {f : E → G} (hf : ContDiff ℝ ⊤ f) (hs : ∀ y, f y ∈ skewAdjoint G) :
    ContDiff ℝ ⊤ (fun y => cay (f y)) := by
  have d := hf.const_smul (2:ℝ)⁻¹
  refine (contDiff_const.add d).mul (contDiff_iff_contDiffAt.mpr fun y => ?_)
  exact (contDiffAt_ringInverse ℝ (denom ((Sk G).smul_mem _ (hs y))).unit).comp y
    (contDiff_const.sub d).contDiffAt
end

variable [StarModule ℝ G]

structure Param {A E : Type} [TopologicalSpace A] [TopologicalSpace E] [Zero E]
    (P : A → Prop) (x : A) (f : E → A) : Prop where
  center : f 0 = x
  good : ∃ U ∈ 𝓝 0, InjOn f U ∧ ∀ z ∈ U, P (f z) ∧ ContinuousAt f z
  cover : ∀ U ∈ 𝓝 0, ∀ᶠ y in 𝓝 x, P y → y ∈ f '' U

/-- Thicken in self-adjoint directions, so that the derivative is just left
multiplication by the central unitary. The ordinary IFT now gives coverage. -/
lemma unitary_param {Q : G} {f : Sk G → G} (hf : ContDiff ℝ ⊤ f) (h0 : f 0 = Q)
    (hu : ∀ x, f x ∈ unitary G) (hd : HasFDerivAt f (Q • (Sk G).subtypeL) 0) :
    Param (· ∈ unitary G) Q f := by
  have q : IsUnit Q := h0 ▸ _root_.Unitary.isUnit_coe (U := ⟨_,hu 0⟩)
  obtain ⟨g,_,hg⟩ := coords hf.contDiffAt hd fun _ _ e => Subtype.ext (q.mul_left_cancel e)
  refine ⟨h0,⟨_,hg,?_,fun x _ => ⟨hu _,hf.continuous.continuousAt⟩⟩,fun V hv => ?_⟩
  · exact fun _ a _ b h => a.symm.trans ((congrArg g h).trans b)
  let S := selfAdjoint.submodule ℝ G
  let s := S.subtypeL.comp (ContinuousLinearMap.fst ℝ S (Sk G))
  let F (x : S × Sk G) := f x.2 * (1 + s x)
  let e : (S × Sk G) ≃ₗ[ℝ] G := (StarModule.decomposeProdAdjoint ℝ G).symm.trans
    (Units.mulLeftLinearEquiv ℝ G q.unit)
  have d : HasFDerivAt F e.toContinuousLinearEquiv.toContinuousLinearMap 0 := by
    refine ((hd.comp (0 : S × Sk G) hasFDerivAt_snd).fun_mul'
      (s.hasFDerivAt.const_add 1)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro x; simp [h0,e,← mul_add]; rfl
  have c : ContDiff ℝ ⊤ F := (hf.comp contDiff_snd).mul (contDiff_const.add s.contDiff)
  have m := (c.contDiffAt.hasStrictFDerivAt' d (by simp)).map_nhds_eq_of_equiv
  rw [show F 0 = Q by simp [F,h0]] at m
  rw [← m, eventually_map]
  have h : ∀ᶠ x in 𝓝 0, IsUnit (2 + s x) :=
    (continuous_const.add s.continuous).continuousAt (Units.isOpen.mem_nhds (by
      simpa [map_ofNat] using (isUnit_of_invertible (2:ℝ)).map (algebraMap ℝ G)))
  filter_upwards [h,continuous_snd.continuousAt hv] with x hx hx'
  intro u
  have he : star (s x) = s x := x.1.property
  have h' : star (F x) * F x = 1 := u.1
  unfold F at h'
  rw [star_mul,star_add,star_one,he,mul_assoc,← mul_assoc (star (f _)),(hu _).1,one_mul] at h'
  have hz : s x = 0 := hx.mul_left_cancel (by rw [mul_zero,← sub_eq_zero.mpr h']; noncomm_ring)
  exact ⟨x.2,hx',by simp [F,hz]⟩

lemma unit_chart [CStarRing G] {Q : G} (u : Q ∈ unitary G) :
    ∃ f, Param (· ∈ unitary G) Q f ∧ ContDiff ℝ ⊤ f ∧ (∀ z, f z ∈ unitary G) ∧
      HasFDerivAt f (Q • (Sk G).subtypeL) 0 := by
  have c : ContDiff ℝ ⊤ (fun z : Sk G => Q * cay z.val) :=
    contDiff_const.mul (cay_smooth_comp (Sk G).subtypeL.contDiff fun z => z.property)
  have d := (cay_comp (Sk G).subtypeL).const_mul Q
  have h (z : Sk G) := (unitary G).mul_mem u (cay_unit z.property)
  exact ⟨_,unitary_param c (by simp) h d,c,h,d⟩

/- Real scalar structure on the operator-norm matrix ring. -/
open scoped Matrix.Norms.L2Operator in
@[instance_reducible] def matrixAlgebra {K : Type} [RCLike K] {q : ℕ} : NormedAlgebra ℝ (M K q) := by
  refine ⟨fun r x => ?_⟩
  rw [← IsScalarTower.algebraMap_smul K,norm_smul,RCLike.algebraMap_eq_ofReal,
    RCLike.norm_ofReal,Real.norm_eq_abs]

end GS
