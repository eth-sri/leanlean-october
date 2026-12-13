module

public import RequestProject.MonodromyCompact

/-! # Diagonalization of unitary compact perturbations of the identity

We use a full eigenbasis (including the fixed space), so the matrix of
squared overlaps of any two such bases has all row and column sums one.
-/

@[expose] public section
open Set ContinuousLinearMap
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace PolyaNeumann
local notation "Op" => (Ell2 →L[ℂ] Ell2)

/-- A nontrivial invariant summand contains a unit eigenvector. -/
private lemma eigen_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H} [IsStarNormal T] (h : IsCompactOperator T) :
    ∃ (v : H) (k : ℂ), ‖v‖ = 1 ∧ T v = k • v := by
  suffices ∃ (v : H) (k : ℂ), v ≠ 0 ∧ T v = k • v by
    obtain ⟨v,k,hv,he⟩ := this
    exact ⟨((‖v‖⁻¹:ℝ):ℂ) • v,k,by simp [norm_smul, hv],by rw [map_smul,he,smul_comm]⟩
  by_cases hT : T = 0
  · obtain ⟨v,hv⟩ := exists_ne (0:H)
    exact ⟨v,0,hv,by simp [hT]⟩
  obtain ⟨k,hk,he⟩ := spectrum.exists_nnnorm_eq_spectralRadius T
  rw [IsStarNormal.spectralRadius_eq_nnnorm,ENNReal.coe_inj] at he
  obtain ⟨v,hv,hv'⟩ := exists_eigenvector_of_mem_spectrum h hk (by rintro rfl; simpa [hT] using he.symm)
  exact ⟨v,k,hv,hv'⟩

private lemma eigen_restr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (ht : IsStarNormal T) (hc : IsCompactOperator T)
    {K : Submodule ℂ H} [CompleteSpace K] [Nontrivial K]
    (hT : ∀ w ∈ K, T w ∈ K) (hA : ∀ w ∈ K, adjoint T w ∈ K) :
    ∃ (v : K) (k : ℂ), ‖v‖ = 1 ∧ T.restrict hT v = k • v := by
  haveI : IsStarNormal (T.restrict hT) := by
    have he : (adjoint T).restrict hA = adjoint (T.restrict hT) :=
      (eq_adjoint_iff _ _).mpr fun x y => adjoint_inner_left T y x
    rw [isStarNormal_iff_norm_eq_adjoint,← he]
    exact fun v => isStarNormal_iff_norm_eq_adjoint.mp ht v
  exact eigen_unit (T := T.restrict hT) (hc.restrict' hT)

variable {U : Op}

lemma star_apply_of_eigen (hU : U ∈ unitary Op) {z : ℂ} {v : Ell2} (hz : ‖z‖ = 1)
    (hv : U v = z • v) : star U v = conj z • v := by
  have he : star U (U v) = v := by rw [← ContinuousLinearMap.mul_apply,Unitary.star_mul_self_of_mem hU]; rfl
  have h1 : conj z * z = 1 := by simp [Complex.conj_mul',hz]
  rw [hv,map_smul] at he
  exact ((one_smul ℂ _).symm.trans (by rw [← h1,mul_smul,he]))

structure Diagonal (U : Op) : Prop where
  unitary : U ∈ unitary Op
  compact : IsCompactOperator ⇑(U-1)

theorem diagonalize (U : Op) : ∃ (s : Set Ell2) (b : HilbertBasis s ℂ Ell2),
    ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ (Diagonal U → U (b i) = z • b i) := by
  classical
  by_cases hU : Diagonal U
  · let S := {v | ∃ z : ℂ, ‖z‖ = 1 ∧ U v = z • v}
    obtain ⟨s,⟨ho,hs⟩,hmax⟩ := zorn_subset {s : Set Ell2 | Orthonormal ℂ (Subtype.val : s → Ell2) ∧ s ⊆ S}
      (fun c hc h => ⟨⋃₀ c,⟨orthonormal_sUnion_of_directed h.directedOn (fun _ he => (hc he).1),
        sUnion_subset_iff.mpr fun _ he => (hc he).2⟩,fun _ => subset_sUnion_of_mem⟩)
    suffices H : (Submodule.span ℂ s)ᗮ = ⊥ by
      have h := HilbertBasis.coe_mkOfOrthogonalEqBot ho (by simpa)
      refine ⟨s,HilbertBasis.mkOfOrthogonalEqBot ho (by simpa),fun i => ?_⟩
      obtain ⟨z,hz,he⟩ := hs i.property
      exact ⟨z,hz,fun _ => by rw [h]; exact he⟩
    let K := (Submodule.span ℂ s)ᗮ
    have mem (w) : w ∈ K ↔ ∀ x ∈ s, ⟪x,w⟫_ℂ = 0 := by
      unfold K; rw [Submodule.mem_orthogonal]
      constructor
      · exact fun h x hx => h x (Submodule.subset_span hx)
      · intro h x hx
        have hl : Submodule.span ℂ s ≤ (innerSL ℂ w).ker :=
          Submodule.span_le.mpr fun y hy => (inner_eq_zero_symm.mp (h y hy))
        exact inner_eq_zero_symm.mp (hl hx)
    have hT (w) (hw : w ∈ K) : (U-1) w ∈ K := by
      rw [mem] at hw ⊢
      intro x hx
      obtain ⟨z,hz,he⟩ := hs hx
      simp only [sub_apply,one_apply_eq_self,inner_sub_right,← adjoint_inner_left U,
        ← star_eq_adjoint,star_apply_of_eigen hU.unitary hz he,inner_smul_left,hw x hx,mul_zero,sub_zero]
    have hA (w) (hw : w ∈ K) : adjoint (U-1) w ∈ K := by
      rw [mem] at hw ⊢
      intro x hx
      obtain ⟨z,hz,he⟩ := hs hx
      rw [adjoint_inner_right]; simp [he,inner_sub_left,inner_smul_left,hw x hx]
    rw [← Submodule.subsingleton_iff_eq_bot]
    by_contra! hK
    have ht : IsStarNormal (U-1) := by
      haveI := isStarNormal_of_mem_unitary hU.unitary
      exact Commute.isStarNormal_sub (by rw [star_one]; exact Commute.one_right _)
    obtain ⟨v,k,hv,he⟩ := eigen_restr ht hU.compact hT hA
    have he' : U v - v = k • (v : Ell2) := congrArg Subtype.val he
    have hnorm : ‖(v : Ell2)‖ = 1 := hv
    have hev : U v = (k+1) • (v:Ell2) := by rw [add_smul,one_smul,← he',sub_add_cancel]
    have hm : (v:Ell2) ∈ S := ⟨_,norm_eq_one_of_eigen hU.unitary (by intro h; simp [h] at hnorm) hev,hev⟩
    have hv0 (x) (hx : x ∈ s) : ⟪x,(v:Ell2)⟫_ℂ = 0 := (mem _).mp v.property _ hx
    have hn : (v : Ell2) ∉ s := fun h => by simpa [inner_self_eq_norm_sq_to_K,hnorm] using hv0 _ h
    apply hn
    refine hmax (y := insert (v:Ell2) s) ⟨?_,insert_subset hm hs⟩ (subset_insert _ _) (mem_insert _ _)
    rw [orthonormal_subtype_iff_ite]
    rintro x (rfl | hx) y (rfl | hy)
    · simp [inner_self_eq_norm_sq_to_K,hnorm]
    · rw [if_neg (show (v:Ell2) ≠ y from fun h => hn (h ▸ hy))]; exact inner_eq_zero_symm.mp (hv0 _ hy)
    · rw [if_neg (show x ≠ (v:Ell2) from fun h => hn (h ▸ hx))]; exact hv0 _ hx
    exact orthonormal_subtype_iff_ite.mp ho x hx y hy
  · obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ Ell2
    exact ⟨s,b,fun _ => ⟨1,norm_one,fun h => (hU h).elim⟩⟩

abbrev EigIdx (U : Op) := ↥(diagonalize U).choose

def eigVec (U : Op) := (diagonalize U).choose_spec.choose

def eigVal (U : Op) (i : EigIdx U) := ((diagonalize U).choose_spec.choose_spec i).choose

lemma norm_eigVal (U : Op) (i : EigIdx U) : ‖eigVal U i‖ = 1 :=
  ((diagonalize U).choose_spec.choose_spec i).choose_spec.1

lemma Diagonal.apply (h : Diagonal U) (i) : U (eigVec U i) = eigVal U i • eigVec U i :=
  ((diagonalize U).choose_spec.choose_spec i).choose_spec.2 h

lemma Diagonal.star_apply (h : Diagonal U) (i) : star U (eigVec U i) = conj (eigVal U i) • eigVec U i :=
  star_apply_of_eigen h.unitary (norm_eigVal _ i) (h.apply i)

instance (U : Op) : Countable (EigIdx U) := by
  apply countable_univ_iff.mp
  refine (countable_iUnion (fun n => ((eigVec U).hasSum_inner_mul_inner
    (basisVec n) (basisVec n)).summable.countable_support)).mono fun i _ => ?_
  by_contra! hn
  apply (eigVec U).orthonormal.ne_zero i
  ext n
  have h := fun h => hn (mem_iUnion.mpr ⟨n,h⟩)
  simp [Function.mem_support,basisVec,lp.inner_single_left,lp.inner_single_right] at h
  simpa using h

end PolyaNeumann
