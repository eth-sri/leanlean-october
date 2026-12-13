module

public import GS.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Set
open scoped BigOperators Topology Manifold ContDiff InnerProductSpace

namespace GS.SharedOrbit

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-! ### Section 1: Real Frobenius pairing and smooth matrix calculus over `[RCLike 𝕜]` -/
section MatrixSmooth
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev M (n : ℕ) (𝕜 : Type) := Matrix (Fin n) (Fin n) 𝕜

def frob {n : ℕ} (A B : M n 𝕜) : ℝ := ∑ i, ∑ j, RCLike.re (star (A i j) * B i j)

lemma frob_eq_re_trace (A B : M n 𝕜) : frob A B = RCLike.re (Aᴴ * B).trace := by
  rw [frob, Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum]

lemma frob_isU_left {U A B : M n 𝕜} (hU : IsU U) : frob (U * A) (U * B) = frob A B := by
  rw [frob_eq_re_trace, frob_eq_re_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul]

lemma frob_isU_right {V A B : M n 𝕜} (hV : IsU V) : frob (A * V) (B * V) = frob A B := by
  rw [frob_eq_re_trace, frob_eq_re_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ,
    Matrix.trace_mul_comm Vᴴ, Matrix.mul_assoc Aᴴ, Matrix.mul_assoc B, hV.2, Matrix.mul_one]

lemma conj_cancel_L {U V A : M n 𝕜} (hU : IsU U) (hV : IsU V) : Uᴴ * (U * A * V) * Vᴴ = A := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU.1, Matrix.one_mul, hV.2, Matrix.mul_one]

lemma conj_cancel_R {U V A : M n 𝕜} (hU : IsU U) (hV : IsU V) : U * (Uᴴ * A * Vᴴ) * V = A := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U, hU.2, Matrix.one_mul, hV.1, Matrix.mul_one]

def matMulBL : M n 𝕜 →L[ℝ] M n 𝕜 →L[ℝ] M n 𝕜 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (LinearMap.mul ℝ (M n 𝕜) A).toContinuousLinearMap
      map_add' := fun A B => ContinuousLinearMap.ext fun C => add_mul A B C
      map_smul' := fun c A => ContinuousLinearMap.ext fun C => Matrix.smul_mul c A C }

@[simp] lemma matMulBL_apply (A B : M n 𝕜) : matMulBL A B = A * B := rfl

lemma contDiffAt_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → M n 𝕜} {x : E} (hA : ContDiffAt ℝ ⊤ A x) (hB : ContDiffAt ℝ ⊤ B x) :
    ContDiffAt ℝ ⊤ (fun y => A y * B y) x :=
  (matMulBL (𝕜 := 𝕜) (n := n)).isBoundedBilinearMap.contDiff.contDiffAt.comp x (hA.prodMk hB)

lemma contDiff_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → M n 𝕜} (hA : ContDiff ℝ ⊤ A) (hB : ContDiff ℝ ⊤ B) :
    ContDiff ℝ ⊤ (fun y => A y * B y) :=
  (matMulBL (𝕜 := 𝕜) (n := n)).isBoundedBilinearMap.contDiff.comp (hA.prodMk hB)

lemma hasFDerivAt_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → M n 𝕜} {A' B' : E →L[ℝ] M n 𝕜} {x : E}
    (hA : HasFDerivAt A A' x) (hB : HasFDerivAt B B' x) :
    HasFDerivAt (fun y => A y * B y)
      (((matMulBL (𝕜 := 𝕜) (n := n)).isBoundedBilinearMap.deriv (A x, B x)).comp (A'.prod B')) x := by
  simpa [Function.comp_def] using
    ((matMulBL (𝕜 := 𝕜) (n := n)).isBoundedBilinearMap.hasFDerivAt (A x, B x)).comp x (hA.prodMk hB)

lemma contDiff_matEntry (i j : Fin n) : ContDiff ℝ ⊤ (fun A : M n 𝕜 => A i j) :=
  contDiff_pi.mp (contDiff_pi.mp (contDiff_id : ContDiff ℝ ⊤ (fun A : M n 𝕜 => A)) i) j

lemma contDiff_matConjTranspose : ContDiff ℝ ⊤ (fun A : M n 𝕜 => Aᴴ) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    (RCLike.conjCLE (K := 𝕜)).contDiff.comp (contDiff_matEntry j i)

lemma contDiff_matDet : ContDiff ℝ ⊤ (fun A : M n 𝕜 => A.det) := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul <| contDiff_prod fun i _ => contDiff_matEntry (σ i) i

lemma contDiff_matAdjugate : ContDiff ℝ ⊤ (fun A : M n 𝕜 => A.adjugate) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => by
    simp only [Matrix.adjugate_apply]
    refine contDiff_matDet.comp (contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_)
    by_cases ha : a = j
    · subst a; simpa [Matrix.updateRow] using contDiff_const
    · simpa [Matrix.updateRow, Function.update_of_ne ha] using contDiff_matEntry a b

lemma contDiffAt_matInv {A : M n 𝕜} (hdet : IsUnit A.det) :
    ContDiffAt ℝ ⊤ (fun X : M n 𝕜 => X⁻¹) A := by
  refine ((contDiff_matDet.contDiffAt.inv hdet.ne_zero).smul contDiff_matAdjugate.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage contDiff_matDet.continuous).mem_nhds hdet.ne_zero] with X hX
  rw [Matrix.inv_def, Ring.inverse_of_isUnit (isUnit_iff_ne_zero.mpr hX)]; simp

def cay (K : M n 𝕜) : M n 𝕜 := (1 - K)⁻¹ * (1 + K)
def icay (U : M n 𝕜) : M n 𝕜 := (U - 1) * (U + 1)⁻¹

lemma cay_zero : cay (0 : M n 𝕜) = 1 := by simp [cay]
lemma icay_one : icay (1 : M n 𝕜) = 0 := by simp [icay]

lemma inv_comm_of_comm {A B : M n 𝕜} (hA : IsUnit A.det) (h : A * B = B * A) :
    A⁻¹ * B = B * A⁻¹ := by
  rw [← Matrix.mul_one (A⁻¹ * B), ← Matrix.mul_nonsing_inv A hA, ← Matrix.mul_assoc,
    Matrix.mul_assoc A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]

lemma isUnit_one_add_one : IsUnit ((1 : M n 𝕜) + 1).det := by
  rw [show (1 : M n 𝕜) + 1 = (2 : 𝕜) • (1 : M n 𝕜) by ext i j; simp; ring,
    Matrix.det_smul, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero)

lemma isUnit_one_sub_skew {K : M n 𝕜} (hK : Kᴴ = -K) : IsUnit (1 - K).det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hKv : K *ᵥ v = v := (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec] using hmv)).symm
  have hdot : dotProduct (star v) v = 0 := by
    have h1 : dotProduct (star v) (K *ᵥ v) = dotProduct (star (Kᴴ *ᵥ v)) v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
        Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hK, Matrix.neg_mulVec, hKv, star_neg, neg_dotProduct] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : 𝕜) * dotProduct (star v) v = 0)).resolve_left two_ne_zero
  have hre : ∑ i, ‖v i‖ ^ 2 = 0 := by
    have h := congrArg RCLike.re hdot
    simp only [dotProduct, map_sum, map_zero] at h
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact hv (funext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j‖).mp hre i (Finset.mem_univ i))))

lemma cay_isU {K : M n 𝕜} (hK : Kᴴ = -K) : IsU (cay K) := by
  have h1 := isUnit_one_sub_skew hK
  have h2 : IsUnit (1 + K).det := by simpa [sub_neg_eq_add] using isUnit_one_sub_skew (K := -K) (by simp [hK])
  have hcomm_inv : (1 + K)⁻¹ * (1 - K)⁻¹ = (1 - K)⁻¹ * (1 + K)⁻¹ := by
    have := congrArg Inv.inv (show (1 - K) * (1 + K) = (1 + K) * (1 - K) by noncomm_ring)
    rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev] at this
  have hH : (1 - K)⁻¹ᴴ = (1 + K)⁻¹ := (Matrix.inv_eq_right_inv <| by
    have : (1 - K)ᴴ * (1 - K)⁻¹ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ h1, Matrix.conjTranspose_one]
    simpa [hK, sub_neg_eq_add] using this).symm
  refine isU_of_left ?_
  calc (cay K)ᴴ * cay K = (1 - K) * ((1 + K)⁻¹ * (1 - K)⁻¹) * (1 + K) := by
        simp [cay, Matrix.conjTranspose_mul, hK, hH, Matrix.mul_assoc, ← sub_eq_add_neg]
    _ = ((1 - K) * (1 - K)⁻¹) * ((1 + K)⁻¹ * (1 + K)) := by rw [hcomm_inv]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ h1, Matrix.nonsing_inv_mul _ h2, Matrix.mul_one]

lemma cay_conj {U K : M n 𝕜} (hU : IsU U) (hK : Kᴴ = -K) :
    cay (U * K * Uᴴ) = U * cay K * Uᴴ := by
  have hinv : (1 - U * K * Uᴴ)⁻¹ = U * (1 - K)⁻¹ * Uᴴ := Matrix.inv_eq_right_inv <| by
    calc (1 - U * K * Uᴴ) * (U * (1 - K)⁻¹ * Uᴴ) = U * ((1 - K) * (1 - K)⁻¹) * Uᴴ := by
            simp only [sub_mul, mul_sub, one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU.1]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_one_sub_skew hK), Matrix.mul_one, hU.2]
  rw [cay, hinv]
  calc U * (1 - K)⁻¹ * Uᴴ * (1 + U * K * Uᴴ)
      = U * (1 - K)⁻¹ * (Uᴴ + (Uᴴ * U) * K * Uᴴ) := by simp only [mul_add, mul_one, Matrix.mul_assoc]
    _ = U * cay K * Uᴴ := by rw [hU.1, Matrix.one_mul]; simp only [cay, mul_add, add_mul, mul_one, Matrix.mul_assoc]

lemma icay_cay {K : M n 𝕜} (hK : Kᴴ = -K) : icay (cay K) = K := by
  have h1 := isUnit_one_sub_skew hK
  have hadd : cay K + 1 = (1 - K)⁻¹ * ((2 : 𝕜) • (1 : M n 𝕜)) := by
    rw [cay]; conv_lhs => rhs; rw [← Matrix.nonsing_inv_mul _ h1]
    rw [← mul_add]; congr 1; ext i j; simp; ring
  have hsub : cay K - 1 = (1 - K)⁻¹ * ((2 : 𝕜) • K) := by
    rw [cay]; conv_lhs => rhs; rw [← Matrix.nonsing_inv_mul _ h1]
    rw [← mul_sub]; congr 1; ext i j; simp; ring
  have h2 : IsUnit (cay K + 1).det := by
    rw [hadd, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (Matrix.isUnit_det_of_right_inverse (Matrix.nonsing_inv_mul _ h1)).mul
      (isUnit_iff_ne_zero.mpr (pow_ne_zero _ two_ne_zero))
  have hprod : cay K - 1 = K * (cay K + 1) := by
    rw [hsub, hadd, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      inv_comm_of_comm h1 (by noncomm_ring)]
  rw [icay, hprod, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]

lemma icay_skew {U : M n 𝕜} (hU : IsU U) (hdet : IsUnit (U + 1).det) :
    (icay U)ᴴ = -icay U := by
  have h2 : (U + 1)ᴴ * (U - 1) = -((U - 1)ᴴ * (U + 1)) := by
    have hmul : (Uᴴ + 1) * (U - 1) + (Uᴴ - 1) * (U + 1) = 0 := by
      rw [show (Uᴴ + 1) * (U - 1) + (Uᴴ - 1) * (U + 1) = (2 : 𝕜) • (Uᴴ * U - 1) by rw [two_smul]; noncomm_ring,
        hU.1, sub_self, smul_zero]
    simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_sub] using eq_neg_of_add_eq_zero_left hmul
  have hdetH : IsUnit (U + 1)ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hdet.map (starRingEnd 𝕜)
  have hinvH : (U + 1)⁻¹ᴴ = (U + 1)ᴴ⁻¹ := (Matrix.inv_eq_right_inv <| by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.conjTranspose_one]).symm
  rw [icay, Matrix.conjTranspose_mul, hinvH]
  calc (U + 1)ᴴ⁻¹ * (U - 1)ᴴ = (U + 1)ᴴ⁻¹ * ((U - 1)ᴴ * (U + 1)) * (U + 1)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = -((U + 1)ᴴ⁻¹ * (U + 1)ᴴ * (U - 1) * (U + 1)⁻¹) := by
        rw [← neg_neg ((U - 1)ᴴ * (U + 1)), ← h2]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((U - 1) * (U + 1)⁻¹) := by rw [Matrix.nonsing_inv_mul _ hdetH, Matrix.one_mul]

lemma cay_icay {U : M n 𝕜} (hU : IsU U) (hdet : IsUnit (U + 1).det) :
    cay (icay U) = U := by
  have h1 : 1 - icay U = ((2 : 𝕜) • (1 : M n 𝕜)) * (U + 1)⁻¹ := by
    rw [icay]; conv_lhs => lhs; rw [← Matrix.mul_nonsing_inv _ hdet]
    rw [← sub_mul]; congr 1; ext i j; simp; ring
  have h2 : 1 + icay U = ((2 : 𝕜) • U) * (U + 1)⁻¹ := by
    rw [icay]; conv_lhs => lhs; rw [← Matrix.mul_nonsing_inv _ hdet]
    rw [← add_mul]; congr 1; ext i j; simp; ring
  have hcomm : (1 - icay U) * U = 1 + icay U := by
    rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      inv_comm_of_comm hdet (by noncomm_ring)]
  rw [cay, ← hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_one_sub_skew (icay_skew hU hdet)), Matrix.one_mul]

lemma contDiffAt_cay {K : M n 𝕜} (hdet : IsUnit (1 - K).det) :
    ContDiffAt ℝ ⊤ (cay (n := n) (𝕜 := 𝕜)) K :=
  contDiffAt_matMul ((contDiffAt_matInv hdet).comp K (contDiffAt_const.sub contDiffAt_id))
    (contDiffAt_const.add contDiffAt_id)

lemma contDiffAt_icay {U : M n 𝕜} (hdet : IsUnit (U + 1).det) :
    ContDiffAt ℝ ⊤ (icay (n := n) (𝕜 := 𝕜)) U :=
  contDiffAt_matMul (contDiffAt_id.sub contDiffAt_const)
    ((contDiffAt_matInv hdet).comp U (contDiffAt_id.add contDiffAt_const))

lemma hasFDerivAt_cay_zero :
    HasFDerivAt (cay (n := n) (𝕜 := 𝕜)) ((2 : ℝ) • ContinuousLinearMap.id ℝ (M n 𝕜)) 0 := by
  have hdiff := ((contDiffAt_cay (n := n) (𝕜 := 𝕜) (K := 0) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun K : M n 𝕜 => (1 - K) * cay K) =ᶠ[𝓝 (0 : M n 𝕜)] (fun K => 1 + K) := by
    filter_upwards [(isOpen_ne.preimage (contDiff_matDet.continuous.comp
      (continuous_const.sub continuous_id))).mem_nhds (by simp : (1 - (0 : M n 𝕜)).det ≠ 0)] with K hK
    change (1 - K).det ≠ 0 at hK
    rw [cay, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hK), Matrix.one_mul]
  have hunique := ((hasFDerivAt_matMul
    (by simpa using (hasFDerivAt_const (1 : M n 𝕜) (0 : M n 𝕜)).fun_sub (hasFDerivAt_id (0 : M n 𝕜)))
    hdiff).congr_of_eventuallyEq heq.symm).unique
    (by simpa using (hasFDerivAt_const (1 : M n 𝕜) (0 : M n 𝕜)).fun_add (hasFDerivAt_id (0 : M n 𝕜)))
  refine hdiff.congr_fderiv (ContinuousLinearMap.ext fun K => ?_)
  have hK := congrArg (fun L : M n 𝕜 →L[ℝ] M n 𝕜 => L K) hunique
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply,
    matMulBL_apply, _root_.neg_apply, ContinuousLinearMap.id_apply, cay_zero, Matrix.mul_one, Matrix.one_mul,
    sub_zero, neg_mul, _root_.smul_apply] at hK ⊢
  rw [two_smul]; exact eq_add_of_sub_eq (by rw [sub_eq_add_neg]; exact hK)

lemma hasFDerivAt_icay_one :
    HasFDerivAt (icay (n := n) (𝕜 := 𝕜)) ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (M n 𝕜)) 1 := by
  have hdet : IsUnit ((1 : M n 𝕜) + 1).det := isUnit_one_add_one
  have hdiff := ((contDiffAt_icay (n := n) (𝕜 := 𝕜) hdet).differentiableAt (by simp)).hasFDerivAt
  have heq : (fun U : M n 𝕜 => icay U * (U + 1)) =ᶠ[𝓝 (1 : M n 𝕜)] (fun U => U - 1) := by
    filter_upwards [(isOpen_ne.preimage (contDiff_matDet.continuous.comp
      (continuous_id.add continuous_const))).mem_nhds hdet.ne_zero] with U hU
    change (U + 1).det ≠ 0 at hU
    rw [icay, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU), Matrix.mul_one]
  have hunique := ((hasFDerivAt_matMul hdiff
    (by simpa using (hasFDerivAt_id (1 : M n 𝕜)).fun_add (hasFDerivAt_const (1 : M n 𝕜) (1 : M n 𝕜)))).congr_of_eventuallyEq heq.symm).unique
    (by simpa using (hasFDerivAt_id (1 : M n 𝕜)).fun_sub (hasFDerivAt_const (1 : M n 𝕜) (1 : M n 𝕜)))
  refine hdiff.congr_fderiv (ContinuousLinearMap.ext fun V => ?_)
  have hV := congrArg (fun L : M n 𝕜 →L[ℝ] M n 𝕜 => L V) hunique
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply,
    matMulBL_apply, ContinuousLinearMap.id_apply, icay_one, Matrix.zero_mul, zero_add, _root_.smul_apply] at hV ⊢
  have h2r : (2 : ℝ) • fderiv ℝ icay 1 V = V := by simpa [mul_add, two_smul] using hV
  conv_rhs => rw [← h2r]
  rw [smul_smul]; norm_num

lemma cay_stabilize {C Ω P : M n 𝕜} (hC : Cᴴ = -C) (hΩ : Ωᴴ = -Ω) (h0 : C * P + P * Ω = 0) :
    cay ((2 : ℝ)⁻¹ • C) * P * cay ((2 : ℝ)⁻¹ • Ω) = P := by
  let c := (2 : ℝ)⁻¹ • C; let o := (2 : ℝ)⁻¹ • Ω
  have hco : c * P = -(P * o) := eq_neg_of_add_eq_zero_left <| by
    simp only [c, o, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h0, smul_zero]
  have h1 : (1 + c) * P = P * (1 - o) := by rw [add_mul, mul_sub, one_mul, mul_one, hco, sub_eq_add_neg]
  have h2 : (1 - c) * P = P * (1 + o) := by rw [sub_mul, mul_add, one_mul, mul_one, hco, sub_neg_eq_add]
  calc cay c * P * cay o = (1 - c)⁻¹ * ((1 + c) * P) * ((1 - o)⁻¹ * (1 + o)) := by simp only [cay, Matrix.mul_assoc]
    _ = (1 - c)⁻¹ * (P * ((1 - o) * (1 - o)⁻¹)) * (1 + o) := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = ((1 - c)⁻¹ * (1 - c)) * P := by
          rw [Matrix.mul_nonsing_inv _ (isUnit_one_sub_skew (by simp [o, hΩ])), Matrix.mul_one, Matrix.mul_assoc, ← h2, Matrix.mul_assoc]
    _ = P := by rw [Matrix.nonsing_inv_mul _ (isUnit_one_sub_skew (by simp [c, hC])), Matrix.one_mul]

lemma isCompact_isU : IsCompact {U : M n 𝕜 | IsU U} :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (contDiff_matMul contDiff_matConjTranspose contDiff_id).continuous continuous_const).inter
      (isClosed_eq (contDiff_matMul contDiff_id contDiff_matConjTranspose).continuous continuous_const))
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1, fun U hU => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      have hrow : ∑ k, ‖U i k‖ ^ 2 = 1 := by
        have h := congrArg RCLike.re (congrFun (congrFun hU.2 i) i)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, map_sum, RCLike.one_re] at h
        rw [← h]; exact Finset.sum_congr rfl fun k _ => by
          rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have hle : ‖U i j‖ ^ 2 ≤ 1 := hrow ▸ Finset.single_le_sum (fun k _ => sq_nonneg ‖U i k‖) (Finset.mem_univ j)
      nlinarith [norm_nonneg (U i j)]⟩)

end MatrixSmooth

/-! ### Section 2: Shared pattern subalgebra, compact unitary group, and Lie algebra -/
section PatternGroup
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def Tied (b : ℕ) (τ : ℕ → ℕ) (A : M n 𝕜) : Prop :=
  ∀ i j i' j' : Fin n, i.val / b = j.val / b → i'.val / b = j'.val / b →
    τ (i.val / b) = τ (i'.val / b) → i.val % b = i'.val % b → j.val % b = j'.val % b → A i j = A i' j'

structure Pat (n : ℕ) where
  b : ℕ
  hb : 0 < b
  hd : b ∣ n
  τ : ℕ → ℕ

def InAlg (s : Pat n) (A : M n 𝕜) : Prop := Supp (·.val / s.b) A ∧ Tied s.b s.τ A

def AlgSub (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (s : Pat n) : Submodule ℝ (M n 𝕜) where
  carrier := {X | InAlg s X}
  add_mem' hA hB := ⟨fun i j h => by simp [hA.1 i j h, hB.1 i j h],
    fun i j i' j' h1 h2 h3 h4 h5 => by simp [hA.2 i j i' j' h1 h2 h3 h4 h5, hB.2 i j i' j' h1 h2 h3 h4 h5]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  smul_mem' c _ hA := ⟨fun i j h => by simp [hA.1 i j h],
    fun i j i' j' h1 h2 h3 h4 h5 => by simp [hA.2 i j i' j' h1 h2 h3 h4 h5]⟩

lemma inAlg_one (s : Pat n) : InAlg s (1 : M n 𝕜) := by
  refine ⟨Supp.one, fun i j i' j' h1 h2 _ h4 h5 => ?_⟩
  have hiff : i = j ↔ i' = j' := by
    have hdi := Nat.div_add_mod i.val s.b; have hdj := Nat.div_add_mod j.val s.b
    have hdi' := Nat.div_add_mod i'.val s.b; have hdj' := Nat.div_add_mod j'.val s.b
    rw [h1] at hdi; rw [h2] at hdi'
    constructor <;> intro e <;> ext <;> (have := congrArg Fin.val e; omega)
  by_cases e : i = j <;> simp [Matrix.one_apply, e, hiff.mp, ← hiff]

lemma inAlg_conjTranspose {s : Pat n} {A : M n 𝕜} (hA : InAlg s A) : InAlg s Aᴴ :=
  ⟨hA.1.conjTranspose, fun i j i' j' h1 h2 h3 h4 h5 =>
    congrArg star (hA.2 j i j' i' h1.symm h2.symm (by rw [← h1, ← h2]; exact h3) h5 h4)⟩

lemma inAlg_mul {s : Pat n} {A B : M n 𝕜} (hA : InAlg s A) (hB : InAlg s B) : InAlg s (A * B) := by
  refine ⟨hA.1.mul hB.1, ?_⟩
  rcases s with ⟨b, hb, ⟨q, rfl⟩, τ⟩
  intro i j i' j' hij hij' hτ hi hj
  have hidx : ∀ (u : Fin (b * q)) (r : Fin b), (u.val / b) * b + r.val < b * q := fun u r => by
    have : u.val / b < q := Nat.div_lt_of_lt_mul (by linarith [u.isLt, mul_comm b q]); nlinarith [r.isLt]
  have hdiv : ∀ (u : Fin (b * q)) (r : Fin b), ((u.val / b) * b + r.val) / b = u.val / b := fun u r => by
    rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : ∀ (u : Fin (b * q)) (r : Fin b), ((u.val / b) * b + r.val) % b = r.val := fun u r => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hsum : ∀ u v : Fin (b * q), (A * B) u v = ∑ r : Fin b,
      A u ⟨(u.val / b) * b + r.val, hidx u r⟩ * B ⟨(u.val / b) * b + r.val, hidx u r⟩ v := fun u v => by
    rw [Matrix.mul_apply, ← Finset.sum_filter_of_ne (p := fun k : Fin (b * q) => k.val / b = u.val / b)
      (fun k _ hne => by by_contra hne'; exact hne (by rw [hA.1 u k (Ne.symm hne'), zero_mul]))]
    symm
    refine Finset.sum_nbij (fun r : Fin b => (⟨(u.val / b) * b + r.val, hidx u r⟩ : Fin (b * q)))
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv u r⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun k hk => ⟨⟨k.val % b, Nat.mod_lt _ hb⟩, Finset.mem_univ _, Fin.ext (by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        dsimp; rw [← hk, mul_comm]; exact Nat.div_add_mod k.val b)⟩) (fun _ _ => rfl)
  rw [hsum i j, hsum i' j']
  exact Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·)
    (hA.2 _ _ _ _ (by rw [hdiv]) (by rw [hdiv]) hτ hi (by rw [hmod, hmod]))
    (hB.2 _ _ _ _ (by rw [hdiv, hij]) (by rw [hdiv, hij']) (by rw [hdiv, hdiv]; exact hτ) (by rw [hmod, hmod]) hj)

lemma inAlg_inv {s : Pat n} {A : M n 𝕜} (hA : InAlg s A) (hdet : IsUnit A.det) : InAlg s A⁻¹ := by
  let L : AlgSub 𝕜 s →ₗ[ℝ] AlgSub 𝕜 s :=
    { toFun := fun X => ⟨A * X.1, inAlg_mul hA X.2⟩
      map_add' := fun X Y => Subtype.ext (mul_add A X.1 Y.1)
      map_smul' := fun c X => Subtype.ext (Matrix.mul_smul A c X.1) }
  have hinj : Function.Injective L := fun X Y h => Subtype.ext <| by
    simpa [L, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet] using congrArg (A⁻¹ * ·) (congrArg Subtype.val h)
  obtain ⟨Y, hY⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨1, inAlg_one s⟩
  have hAY : A * Y.1 = 1 := congrArg Subtype.val hY
  have hinv : A⁻¹ = Y.1 := by
    rw [← Matrix.mul_one A⁻¹, ← hAY, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  exact hinv ▸ Y.2

def LieAlg (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (s : Pat n) : Submodule ℝ (M n 𝕜) where
  carrier := {K | InAlg s K ∧ Kᴴ = -K}
  add_mem' h1 h2 := ⟨(AlgSub 𝕜 s).add_mem h1.1 h2.1, by simp [h1.2, h2.2, add_comm]⟩
  zero_mem' := ⟨(AlgSub 𝕜 s).zero_mem, by simp⟩
  smul_mem' c _ h := ⟨(AlgSub 𝕜 s).smul_mem c h.1, by simp [h.2]⟩

lemma conj_mem_lieAlg {s : Pat n} {U K : M n 𝕜} (hU : InAlg s U) (hK : K ∈ LieAlg 𝕜 s) :
    U * K * Uᴴ ∈ LieAlg 𝕜 s :=
  ⟨inAlg_mul (inAlg_mul hU hK.1) (inAlg_conjTranspose hU), by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hK.2,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]⟩

abbrev UGrp (𝕜 : Type) [RCLike 𝕜] {n : ℕ} (s : Pat n) := {U : M n 𝕜 // InAlg s U ∧ IsU U}

instance (s : Pat n) : CompactSpace (UGrp 𝕜 s) :=
  isCompact_iff_compactSpace.mp <| (isCompact_isU (𝕜 := 𝕜)).inter_left (AlgSub 𝕜 s).closed_of_finiteDimensional

lemma cay_mem_uGrp {s : Pat n} {K : M n 𝕜} (hK : K ∈ LieAlg 𝕜 s) :
    InAlg s (cay K) ∧ IsU (cay K) :=
  ⟨inAlg_mul (inAlg_inv ((AlgSub 𝕜 s).sub_mem (inAlg_one s) hK.1) (isUnit_one_sub_skew hK.2))
    ((AlgSub 𝕜 s).add_mem (inAlg_one s) hK.1), cay_isU hK.2⟩

lemma icay_mem_lieAlg {s : Pat n} {U : M n 𝕜} (hU : InAlg s U ∧ IsU U) (hdet : IsUnit (U + 1).det) :
    icay U ∈ LieAlg 𝕜 s :=
  ⟨inAlg_mul ((AlgSub 𝕜 s).sub_mem hU.1 (inAlg_one s))
    (inAlg_inv ((AlgSub 𝕜 s).add_mem hU.1 (inAlg_one s)) hdet), icay_skew hU.2 hdet⟩

end PatternGroup

/-! ### Section 3: Orbit setup, Frobenius inner-product projections, and horizontal model -/
def FMat (n : ℕ) (𝕜 : Type) := EuclideanSpace 𝕜 (Fin n × Fin n)

local instance {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : NormedAddCommGroup (FMat n 𝕜) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace 𝕜 (Fin n × Fin n)))
local instance {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : InnerProductSpace ℝ (FMat n 𝕜) :=
  InnerProductSpace.rclikeToReal 𝕜 (EuclideanSpace 𝕜 (Fin n × Fin n))

def toFMat {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : M n 𝕜 ≃L[ℝ] FMat n 𝕜 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A => WithLp.toLp 2 (fun p : Fin n × Fin n => A p.1 p.2)
      invFun := fun v i j => (v : EuclideanSpace 𝕜 (Fin n × Fin n)).ofLp (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun r A => by
        show WithLp.toLp 2 (fun p : Fin n × Fin n => (r • A) p.1 p.2) =
          (r : 𝕜) • WithLp.toLp 2 (fun p : Fin n × Fin n => A p.1 p.2)
        ext p; simp [RCLike.real_smul_eq_coe_mul]
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

local instance {𝕜 : Type} [RCLike 𝕜] {n : ℕ} : FiniteDimensional ℝ (FMat n 𝕜) :=
  (toFMat (n := n) (𝕜 := 𝕜)).toLinearEquiv.finiteDimensional

section OrbitLinear
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma inner_toFMat (A B : M n 𝕜) : inner ℝ (toFMat A) (toFMat B) = frob A B := by
  let a : EuclideanSpace 𝕜 (Fin n × Fin n) := toFMat A
  let b : EuclideanSpace 𝕜 (Fin n × Fin n) := toFMat B
  change RCLike.re (inner 𝕜 a b) = frob A B
  rw [PiLp.inner_apply, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [RCLike.inner_apply, RCLike.star_def, mul_comm]; rfl

abbrev FPair (n : ℕ) (𝕜 : Type) := WithLp 2 (FMat n 𝕜 × FMat n 𝕜)

def toFPair : (M n 𝕜 × M n 𝕜) ≃L[ℝ] FPair n 𝕜 :=
  ((toFMat (n := n) (𝕜 := 𝕜)).prodCongr (toFMat (n := n) (𝕜 := 𝕜))).trans
    (WithLp.linearEquiv 2 ℝ (FMat n 𝕜 × FMat n 𝕜)).symm.toContinuousLinearEquiv

lemma inner_toFPair (u v : M n 𝕜 × M n 𝕜) :
    inner ℝ (toFPair u) (toFPair v) = frob u.1 v.1 + frob u.2 v.2 := by
  simp [toFPair, WithLp.prod_inner_apply, inner_toFMat]

structure OrbitSetup (𝕜 : Type) [RCLike 𝕜] (n : ℕ) where
  s₁ : Pat n
  s₂ : Pat n
  P : M n 𝕜

variable (S : OrbitSetup 𝕜 n)

def OrbitSet : Set (M n 𝕜) :=
  {X | ∃ L R : M n 𝕜, (InAlg S.s₂ L ∧ IsU L) ∧ (InAlg S.s₁ R ∧ IsU R) ∧ X = L * S.P * R}

abbrev Orbit := {X : M n 𝕜 // X ∈ OrbitSet S}

def Dir (X Z : M n 𝕜) : Prop :=
  ∃ C Ω : M n 𝕜, C ∈ LieAlg 𝕜 S.s₂ ∧ Ω ∈ LieAlg 𝕜 S.s₁ ∧ Z = C * X + X * Ω

def gSub : Submodule ℝ (M n 𝕜 × M n 𝕜) := (LieAlg 𝕜 S.s₂).prod (LieAlg 𝕜 S.s₁)

def actLin : (M n 𝕜 × M n 𝕜) →ₗ[ℝ] M n 𝕜 where
  toFun v := v.1 * S.P + S.P * v.2
  map_add' _ _ := by simp [add_mul, mul_add]; abel
  map_smul' _ _ := by simp

def KerSub : Submodule ℝ (M n 𝕜 × M n 𝕜) := gSub S ⊓ LinearMap.ker (actLin S)

def HorizSub : Submodule ℝ (M n 𝕜 × M n 𝕜) :=
  gSub S ⊓ (((KerSub S).map toFPair.toLinearMap)ᗮ.comap toFPair.toLinearMap)

def TangSub : Submodule ℝ (M n 𝕜) := (gSub S).map (actLin S)

abbrev Model := HorizSub S

lemma mem_horizSub_iff (v : M n 𝕜 × M n 𝕜) :
    v ∈ HorizSub S ↔ v ∈ gSub S ∧ ∀ k ∈ KerSub S, frob v.1 k.1 + frob v.2 k.2 = 0 := by
  simp only [HorizSub, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_orthogonal,
    Submodule.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact and_congr_right fun _ => forall₂_congr fun k _ => by
    change inner ℝ (toFPair k) (toFPair v) = 0 ↔ _; rw [real_inner_comm, inner_toFPair]

lemma horiz_ker_eq_zero {v : M n 𝕜 × M n 𝕜} (hh : v ∈ HorizSub S) (hk : v ∈ KerSub S) : v = 0 :=
  toFPair.injective <| by
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_toFPair]; exact ((mem_horizSub_iff S v).mp hh).2 v hk

lemma exists_horiz_ker_decomp (v : M n 𝕜 × M n 𝕜) (hv : v ∈ gSub S) :
    ∃ h ∈ HorizSub S, ∃ k ∈ KerSub S, v = h + k := by
  let K : Submodule ℝ (FPair n 𝕜) := (KerSub S).map toFPair.toLinearMap
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let k := toFPair.symm (K.orthogonalProjectionOnto (toFPair v) : FPair n 𝕜)
  have hk : k ∈ KerSub S := by
    obtain ⟨w, hw, heq⟩ := (K.orthogonalProjectionOnto (toFPair v)).2; rwa [show k = w by simp [k, ← heq]]
  refine ⟨v - k, ⟨(gSub S).sub_mem hv hk.1, ?_⟩, k, hk, (sub_add_cancel v k).symm⟩
  change toFPair (v - k) ∈ Kᗮ
  rw [map_sub, show toFPair k = K.starProjection (toFPair v) from toFPair.apply_symm_apply _]
  exact Submodule.sub_starProjection_mem_orthogonal (K := K) (toFPair v)

def horizEquivTang : Model S ≃L[ℝ] TangSub S :=
  (LinearEquiv.ofBijective
    (((actLin S).comp (HorizSub S).subtype).codRestrict (TangSub S) fun h => ⟨h.1, h.2.1, rfl⟩)
    ⟨fun h1 h2 heq => Subtype.ext <| sub_eq_zero.mp <| horiz_ker_eq_zero S
      ((HorizSub S).sub_mem h1.2 h2.2)
      ⟨(gSub S).sub_mem h1.2.1 h2.2.1, LinearMap.mem_ker.mpr <| by
        rw [map_sub, show actLin S h1.1 = actLin S h2.1 from congrArg Subtype.val heq, sub_self]⟩,
     fun ⟨_, ⟨v, hv, rfl⟩⟩ => by
       obtain ⟨h, hh, k, hk, rfl⟩ := exists_horiz_ker_decomp S v hv
       exact ⟨⟨h, hh⟩, Subtype.ext (by change actLin S h = actLin S (h + k); rw [map_add, LinearMap.mem_ker.mp hk.2, add_zero])⟩⟩).toContinuousLinearEquiv

def sumHorizKerEquiv : (Model S × KerSub S) ≃L[ℝ] gSub S :=
  (LinearEquiv.ofBijective
    ({ toFun := fun p => ⟨p.1.1 + p.2.1, (gSub S).add_mem p.1.2.1 p.2.2.1⟩
       map_add' := fun _ _ => Subtype.ext (by simp [add_left_comm, add_comm])
       map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) } : (Model S × KerSub S) →ₗ[ℝ] gSub S)
    ⟨fun p q heq => by
       have hsum : p.1.1 - q.1.1 = -(p.2.1 - q.2.1) := eq_neg_of_add_eq_zero_left <| by
         have h0 : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val heq
         rw [← sub_eq_zero] at h0; convert h0 using 1; abel
       have h1 : p.1.1 - q.1.1 = 0 := horiz_ker_eq_zero S ((HorizSub S).sub_mem p.1.2 q.1.2)
         (hsum ▸ (KerSub S).neg_mem ((KerSub S).sub_mem p.2.2 q.2.2))
       exact Prod.ext (Subtype.ext (sub_eq_zero.mp h1)) (Subtype.ext (sub_eq_zero.mp (neg_eq_zero.mp (h1 ▸ hsum).symm))),
     fun ⟨v, hv⟩ => by obtain ⟨h, hh, k, hk, rfl⟩ := exists_horiz_ker_decomp S v hv; exact ⟨(⟨h, hh⟩, ⟨k, hk⟩), rfl⟩⟩).toContinuousLinearEquiv

def projP : M n 𝕜 →L[ℝ] M n 𝕜 :=
  let T : Submodule ℝ (FMat n 𝕜) := (TangSub S).map toFMat.toLinearMap
  have : T.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace T
  toFMat.symm.toContinuousLinearMap.comp (T.subtypeL.comp (T.orthogonalProjectionOnto.comp toFMat.toContinuousLinearMap))

lemma projP_mem (Z : M n 𝕜) : projP S Z ∈ TangSub S := by
  let T : Submodule ℝ (FMat n 𝕜) := (TangSub S).map toFMat.toLinearMap
  have : T.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace T
  obtain ⟨Y, hY, heq⟩ := (T.orthogonalProjectionOnto (toFMat Z)).2
  rwa [show projP S Z = Y from by change toFMat.symm (T.orthogonalProjectionOnto (toFMat Z)).1 = Y; rw [← heq]; exact toFMat.symm_apply_apply Y]

lemma projP_normal (Z Y : M n 𝕜) (hY : Y ∈ TangSub S) : frob (Z - projP S Z) Y = 0 := by
  let T : Submodule ℝ (FMat n 𝕜) := (TangSub S).map toFMat.toLinearMap
  have : T.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace T
  rw [← inner_toFMat, real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hY : toFMat Y ∈ T) <| by
    rw [map_sub, show toFMat (projP S Z) = T.starProjection (toFMat Z) from toFMat.apply_symm_apply _]
    exact Submodule.sub_starProjection_mem_orthogonal (K := T) (toFMat Z)

lemma projP_unique {Z Y : M n 𝕜} (hY : Y ∈ TangSub S)
    (horth : ∀ W ∈ TangSub S, frob (Z - Y) W = 0) : Y = projP S Z := by
  have hmem := (TangSub S).sub_mem hY (projP_mem S Z)
  have h0 : inner ℝ (toFMat (Y - projP S Z)) (toFMat (Y - projP S Z)) = 0 := by
    conv_lhs => arg 2; rw [show Y - projP S Z = (Z - projP S Z) - (Z - Y) by abel]
    rw [map_sub, inner_sub_left, inner_toFMat, inner_toFMat, projP_normal S Z _ hmem, horth _ hmem, sub_zero]
  exact sub_eq_zero.mp (toFMat.injective (by rw [map_zero]; exact inner_self_eq_zero.mp h0))

lemma projP_eq_self {Z : M n 𝕜} (hZ : Z ∈ TangSub S) : projP S Z = Z :=
  (projP_unique S hZ fun _ _ => by simp [frob]).symm

def projPSub : M n 𝕜 →L[ℝ] TangSub S :=
  ({ toFun := fun Z => ⟨projP S Z, projP_mem S Z⟩
     map_add' := fun X Y => Subtype.ext (map_add (projP S) X Y)
     map_smul' := fun c X => Subtype.ext (map_smul (projP S) c X) } :
    M n 𝕜 →ₗ[ℝ] TangSub S).toContinuousLinearMap

def liftP : M n 𝕜 →L[ℝ] Model S :=
  (horizEquivTang S).symm.toContinuousLinearMap.comp (projPSub S)

lemma actLin_liftP (Z : M n 𝕜) : actLin S (liftP S Z).1 = projP S Z :=
  congrArg Subtype.val ((horizEquivTang S).apply_symm_apply (projPSub S Z))

lemma liftP_actLin (h : Model S) : liftP S (actLin S h.1) = h := by
  change (horizEquivTang S).symm (projPSub S (actLin S h.1)) = h
  rw [show projPSub S (actLin S h.1) = horizEquivTang S h from Subtype.ext (projP_eq_self S ⟨h.1, h.2.1, rfl⟩),
    (horizEquivTang S).symm_apply_apply]

end OrbitLinear

/-! ### Section 4: Cayley local slice, compactness neighborhood, and smooth atlas -/
section OrbitAtlas
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (S : OrbitSetup 𝕜 n)

def cayAct (v : M n 𝕜 × M n 𝕜) (X : M n 𝕜) : M n 𝕜 :=
  cay ((2 : ℝ)⁻¹ • v.1) * X * cay ((2 : ℝ)⁻¹ • v.2)

lemma cayAct_zero (X : M n 𝕜) : cayAct (0 : M n 𝕜 × M n 𝕜) X = X := by simp [cayAct, cay_zero]

lemma cayAct_mem_orbitSet {v : M n 𝕜 × M n 𝕜} (hv : v ∈ gSub S) {X : M n 𝕜} (hX : X ∈ OrbitSet S) :
    cayAct v X ∈ OrbitSet S := by
  rcases hX with ⟨L, R, hL, hR, rfl⟩
  have h1 := cay_mem_uGrp ((LieAlg 𝕜 S.s₂).smul_mem (2 : ℝ)⁻¹ hv.1)
  have h2 := cay_mem_uGrp ((LieAlg 𝕜 S.s₁).smul_mem (2 : ℝ)⁻¹ hv.2)
  exact ⟨cay ((2 : ℝ)⁻¹ • v.1) * L, R * cay ((2 : ℝ)⁻¹ • v.2),
    ⟨inAlg_mul h1.1 hL.1, h1.2.mul hL.2⟩, ⟨inAlg_mul hR.1 h2.1, hR.2.mul h2.2⟩, by simp only [cayAct, Matrix.mul_assoc]⟩

lemma base_mem_orbitSet : S.P ∈ OrbitSet S :=
  ⟨1, 1, ⟨inAlg_one S.s₂, isU_one⟩, ⟨inAlg_one S.s₁, isU_one⟩, by simp⟩

lemma contDiffAt_cayHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] M n 𝕜) {x : E} (hskew : (L x)ᴴ = -L x) :
    ContDiffAt ℝ ⊤ (fun y => cay ((2 : ℝ)⁻¹ • L y)) x :=
  (contDiffAt_cay (isUnit_one_sub_skew (by simp [hskew]))).comp x (((2 : ℝ)⁻¹ • L).contDiff.contDiffAt)

lemma hasFDerivAt_cayHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] M n 𝕜) :
    HasFDerivAt (fun x => cay ((2 : ℝ)⁻¹ • L x)) L 0 := by
  have hc0 : HasFDerivAt (cay (n := n) (𝕜 := 𝕜))
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (M n 𝕜)) ((2 : ℝ)⁻¹ • L 0) := by
    simpa using hasFDerivAt_cay_zero (n := n) (𝕜 := 𝕜)
  refine (hc0.comp 0 (L.hasFDerivAt.const_smul (2 : ℝ)⁻¹)).congr_fderiv (ContinuousLinearMap.ext fun _ => ?_)
  simp [smul_smul]

lemma contDiffAt_cayAct {v : M n 𝕜 × M n 𝕜} (hv : v ∈ gSub S) (X : M n 𝕜) :
    ContDiffAt ℝ ⊤ (fun w : M n 𝕜 × M n 𝕜 => cayAct w X) v :=
  contDiffAt_matMul (contDiffAt_matMul
    (contDiffAt_cayHalf (ContinuousLinearMap.fst ℝ (M n 𝕜) (M n 𝕜)) hv.1.2) contDiffAt_const)
    (contDiffAt_cayHalf (ContinuousLinearMap.snd ℝ (M n 𝕜) (M n 𝕜)) hv.2.2)

lemma contDiff_conj_cayAct (L R : M n 𝕜) :
    ContDiff ℝ ⊤ (fun h : Model S => L * cayAct h.1 S.P * R) :=
  contDiff_iff_contDiffAt.mpr fun h => contDiffAt_matMul (contDiffAt_matMul contDiffAt_const
    ((contDiffAt_cayAct S h.2.1 S.P).comp h (HorizSub S).subtypeL.contDiff.contDiffAt)) contDiffAt_const

lemma hasFDerivAt_cayAct_zero (X : M n 𝕜) :
    HasFDerivAt (fun v : M n 𝕜 × M n 𝕜 => cayAct v X)
      ({ toFun := fun v => v.1 * X + X * v.2
         map_add' := fun _ _ => by simp [add_mul, mul_add]; abel
         map_smul' := fun _ _ => by simp } : (M n 𝕜 × M n 𝕜) →ₗ[ℝ] M n 𝕜).toContinuousLinearMap 0 := by
  refine (hasFDerivAt_matMul (hasFDerivAt_matMul
    (hasFDerivAt_cayHalf (ContinuousLinearMap.fst ℝ (M n 𝕜) (M n 𝕜))) (hasFDerivAt_const X 0))
    (hasFDerivAt_cayHalf (ContinuousLinearMap.snd ℝ (M n 𝕜) (M n 𝕜)))).congr_fderiv
    (ContinuousLinearMap.ext fun _ => by simp [IsBoundedBilinearMap.deriv_apply, cay_zero, add_comm])

def projSlice : Model S → TangSub S := fun h => projPSub S (cayAct h.1 S.P - S.P)

lemma contDiff_projSlice : ContDiff ℝ ⊤ (projSlice S) :=
  (projPSub S).contDiff.comp <| (contDiff_iff_contDiffAt.mpr fun h =>
    (contDiffAt_cayAct S h.2.1 S.P).comp h (HorizSub S).subtypeL.contDiff.contDiffAt).sub contDiff_const

lemma hasFDerivAt_projSlice_zero :
    HasFDerivAt (projSlice S) (horizEquivTang S).toContinuousLinearMap 0 := by
  have hcomp := (projPSub S).hasFDerivAt.comp (0 : Model S)
    (((hasFDerivAt_cayAct_zero S.P).comp (0 : Model S) (HorizSub S).subtypeL.hasFDerivAt).sub_const S.P)
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun h => Subtype.ext ?_)
  change projP S (h.1.1 * S.P + S.P * h.1.2) = actLin S h.1
  exact projP_eq_self S ⟨h.1, h.2.1, rfl⟩

lemma exists_local_product_nhd (U₀ : Set (Model S)) (hU₀_open : IsOpen U₀)
    (h0_U₀ : (0 : Model S) ∈ U₀) :
    let G := UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁
    let oneG : G := (⟨1, inAlg_one S.s₂, isU_one⟩, ⟨1, inAlg_one S.s₁, isU_one⟩)
    ∃ V_G : Set G, IsOpen V_G ∧ oneG ∈ V_G ∧
      ∀ g ∈ V_G, ∃ h ∈ U₀, g.1.1 * S.P * g.2.1 = cayAct h.1 S.P := by
  intro G oneG
  let p11 : Model S × KerSub S →L[ℝ] M n 𝕜 := (ContinuousLinearMap.fst ℝ _ _).comp ((HorizSub S).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
  let p21 : Model S × KerSub S →L[ℝ] M n 𝕜 := (ContinuousLinearMap.fst ℝ _ _).comp ((KerSub S).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
  let p22 : Model S × KerSub S →L[ℝ] M n 𝕜 := (ContinuousLinearMap.snd ℝ _ _).comp ((KerSub S).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
  let p12 : Model S × KerSub S →L[ℝ] M n 𝕜 := (ContinuousLinearMap.snd ℝ _ _).comp ((HorizSub S).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
  let prodMap : Model S × KerSub S → M n 𝕜 × M n 𝕜 := fun p =>
    (cay ((2 : ℝ)⁻¹ • p11 p) * cay ((2 : ℝ)⁻¹ • p21 p), cay ((2 : ℝ)⁻¹ • p22 p) * cay ((2 : ℝ)⁻¹ • p12 p))
  have hprod_act : ∀ p, (prodMap p).1 * S.P * (prodMap p).2 = cayAct p.1.1 S.P := fun p => by
    have hstab := cay_stabilize p.2.2.1.1.2 p.2.2.1.2.2 p.2.2.2
    calc (prodMap p).1 * S.P * (prodMap p).2
        = cay ((2 : ℝ)⁻¹ • p.1.1.1) * (cay ((2 : ℝ)⁻¹ • p.2.1.1) * S.P * cay ((2 : ℝ)⁻¹ • p.2.1.2)) *
            cay ((2 : ℝ)⁻¹ • p.1.1.2) := by simp only [prodMap, p11, p21, p22, p12, Matrix.mul_assoc]; rfl
      _ = cayAct p.1.1 S.P := by rw [hstab]; rfl
  have hprod_uGrp : ∀ p, (InAlg S.s₂ (prodMap p).1 ∧ IsU (prodMap p).1) ∧ (InAlg S.s₁ (prodMap p).2 ∧ IsU (prodMap p).2) := fun p => by
    have h1 := cay_mem_uGrp ((LieAlg 𝕜 S.s₂).smul_mem (2 : ℝ)⁻¹ p.1.2.1.1)
    have h2 := cay_mem_uGrp ((LieAlg 𝕜 S.s₂).smul_mem (2 : ℝ)⁻¹ p.2.2.1.1)
    have h3 := cay_mem_uGrp ((LieAlg 𝕜 S.s₁).smul_mem (2 : ℝ)⁻¹ p.2.2.1.2)
    have h4 := cay_mem_uGrp ((LieAlg 𝕜 S.s₁).smul_mem (2 : ℝ)⁻¹ p.1.2.1.2)
    exact ⟨⟨inAlg_mul h1.1 h2.1, h1.2.mul h2.2⟩, ⟨inAlg_mul h3.1 h4.1, h3.2.mul h4.2⟩⟩
  have hprod0 : prodMap 0 = (1, 1) := by simp [prodMap, cay_zero]
  have hdet11 : IsUnit ((1 : M n 𝕜) + 1).det := isUnit_one_add_one
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (gSub S).subtype (gSub S).ker_subtype
  let retG : (M n 𝕜 × M n 𝕜) →L[ℝ] gSub S := f.toContinuousLinearMap
  have hretG : ∀ x : gSub S, retG x.1 = x := fun x => by simpa [retG] using LinearMap.congr_fun hf x
  let logProd : Model S × KerSub S → gSub S := fun p => retG ((2 : ℝ) • icay (prodMap p).1, (2 : ℝ) • icay (prodMap p).2)
  have hprod_cd0 : ContDiffAt ℝ ⊤ prodMap 0 :=
    (contDiffAt_matMul (contDiffAt_cayHalf p11 (by simp)) (contDiffAt_cayHalf p21 (by simp))).prodMk
      (contDiffAt_matMul (contDiffAt_cayHalf p22 (by simp)) (contDiffAt_cayHalf p12 (by simp)))
  have hlog_cd0 : ContDiffAt ℝ ⊤ logProd 0 :=
    retG.contDiff.contDiffAt.comp 0 <|
      (((by simpa [hprod0] using contDiffAt_icay (n := n) (𝕜 := 𝕜) hdet11 : ContDiffAt ℝ ⊤ icay (prodMap 0).1).comp 0
          (contDiff_fst.contDiffAt.comp 0 hprod_cd0)).const_smul (2 : ℝ)).prodMk
      (((by simpa [hprod0] using contDiffAt_icay (n := n) (𝕜 := 𝕜) hdet11 : ContDiffAt ℝ ⊤ icay (prodMap 0).2).comp 0
          (contDiff_snd.contDiffAt.comp 0 hprod_cd0)).const_smul (2 : ℝ))
  have hlog_fd0 : HasFDerivAt logProd (sumHorizKerEquiv S).toContinuousLinearMap 0 := by
    have hmulFD : ∀ {L₁ L₂ : Model S × KerSub S →L[ℝ] M n 𝕜},
        HasFDerivAt (fun p => (2 : ℝ) • icay (cay ((2 : ℝ)⁻¹ • L₁ p) * cay ((2 : ℝ)⁻¹ • L₂ p))) (L₁ + L₂) 0 := fun {L₁ L₂} => by
      have hm : HasFDerivAt (fun p => cay ((2 : ℝ)⁻¹ • L₁ p) * cay ((2 : ℝ)⁻¹ • L₂ p)) (L₁ + L₂) 0 := by
        refine (hasFDerivAt_matMul (hasFDerivAt_cayHalf L₁) (hasFDerivAt_cayHalf L₂)).congr_fderiv (ContinuousLinearMap.ext fun _ => ?_)
        simp [IsBoundedBilinearMap.deriv_apply, cay_zero, add_comm]
      have hi0 : HasFDerivAt (icay (n := n) (𝕜 := 𝕜)) ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (M n 𝕜))
          (cay ((2 : ℝ)⁻¹ • L₁ 0) * cay ((2 : ℝ)⁻¹ • L₂ 0)) := by simpa [cay_zero] using hasFDerivAt_icay_one (n := n) (𝕜 := 𝕜)
      refine ((hi0.comp 0 hm).const_smul (2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun _ => ?_)
      simp [smul_smul]
    refine (retG.hasFDerivAt.comp 0 (hmulFD.prodMk hmulFD)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change retG (p11 p + p21 p, p22 p + p12 p) = sumHorizKerEquiv S p
    rw [show (p11 p + p21 p, p22 p + p12 p) = (sumHorizKerEquiv S p).1 by ext i j <;> simp [sumHorizKerEquiv, p11, p21, p22, p12, add_comm], hretG]
  let eProd := hlog_cd0.toOpenPartialHomeomorph logProd hlog_fd0 (by simp)
  have hlog0 : logProd 0 = 0 := by
    change retG _ = 0
    rw [show ((2 : ℝ) • icay (prodMap 0).1, (2 : ℝ) • icay (prodMap 0).2) = (0 : gSub S).1 by simp [hprod0, icay_one], hretG]
  let Q_prod : Set (Model S × KerSub S) :=
    eProd.source ∩ (U₀ ×ˢ univ) ∩ {p | ((prodMap p).1 + 1).det ≠ 0 ∧ ((prodMap p).2 + 1).det ≠ 0}
  have hQ_open : IsOpen Q_prod := by
    have hcayCont : ∀ (L : Model S × KerSub S →L[ℝ] M n 𝕜), (∀ p, (L p)ᴴ = -L p) →
        Continuous (fun p => cay ((2 : ℝ)⁻¹ • L p)) := fun L hL =>
      continuous_iff_continuousAt.mpr fun p => (contDiffAt_cayHalf L (hL p)).continuousAt
    have hprod_cont : Continuous prodMap :=
      ((contDiff_matMul contDiff_fst contDiff_snd).continuous.comp
        ((hcayCont p11 fun p => p.1.2.1.1.2).prodMk (hcayCont p21 fun p => p.2.2.1.1.2))).prodMk
      ((contDiff_matMul contDiff_fst contDiff_snd).continuous.comp
        ((hcayCont p22 fun p => p.2.2.1.2.2).prodMk (hcayCont p12 fun p => p.1.2.1.2.2)))
    exact (eProd.open_source.inter (hU₀_open.prod isOpen_univ)).inter
      ((isOpen_ne.preimage (contDiff_matDet.continuous.comp ((continuous_fst.comp hprod_cont).add continuous_const))).inter
       (isOpen_ne.preimage (contDiff_matDet.continuous.comp ((continuous_snd.comp hprod_cont).add continuous_const))))
  let W_g : Set (gSub S) := eProd '' Q_prod
  have hWg_open : IsOpen W_g := eProd.isOpen_image_of_subset_source hQ_open (inter_subset_left.trans inter_subset_left)
  have h0_Wg : (0 : gSub S) ∈ W_g :=
    ⟨0, ⟨⟨hlog_cd0.mem_toOpenPartialHomeomorph_source hlog_fd0 (by simp), h0_U₀, trivial⟩, by simp [hprod0, hdet11.ne_zero]⟩, hlog0⟩
  let D_G : Set G := {g | (g.1.1 + 1).det ≠ 0 ∧ (g.2.1 + 1).det ≠ 0}
  let V_G : Set G := D_G ∩ (fun g : G => retG ((2 : ℝ) • icay g.1.1, (2 : ℝ) • icay g.2.1)) ⁻¹' W_g
  have hVG_open : IsOpen V_G := ContinuousOn.isOpen_inter_preimage
    (fun g hg => (retG.continuous.continuousAt.comp
      ((((contDiffAt_icay (isUnit_iff_ne_zero.mpr hg.1)).continuousAt.comp (f := fun x : G => x.1.1)
          (continuous_subtype_val.comp continuous_fst).continuousAt).const_smul (2 : ℝ)).prodMk
       (((contDiffAt_icay (isUnit_iff_ne_zero.mpr hg.2)).continuousAt.comp (f := fun x : G => x.2.1)
          (continuous_subtype_val.comp continuous_snd).continuousAt).const_smul (2 : ℝ)))).continuousWithinAt)
    ((isOpen_ne.preimage (contDiff_matDet.continuous.comp ((continuous_subtype_val.comp continuous_fst).add continuous_const))).inter
     (isOpen_ne.preimage (contDiff_matDet.continuous.comp ((continuous_subtype_val.comp continuous_snd).add continuous_const)))) hWg_open
  refine ⟨V_G, hVG_open, ⟨⟨hdet11.ne_zero, hdet11.ne_zero⟩, ?_⟩, ?_⟩
  · change retG _ ∈ W_g
    rw [show ((2 : ℝ) • icay (1 : M n 𝕜), (2 : ℝ) • icay (1 : M n 𝕜)) = (0 : gSub S).1 by simp [icay_one], hretG]; exact h0_Wg
  · rintro g ⟨⟨hd1, hd2⟩, ⟨p, hpQ, hp_eq⟩⟩
    have hg_mem : ((2 : ℝ) • icay g.1.1, (2 : ℝ) • icay g.2.1) ∈ gSub S :=
      ⟨(LieAlg 𝕜 S.s₂).smul_mem 2 (icay_mem_lieAlg g.1.2 (isUnit_iff_ne_zero.mpr hd1)),
       (LieAlg 𝕜 S.s₁).smul_mem 2 (icay_mem_lieAlg g.2.2 (isUnit_iff_ne_zero.mpr hd2))⟩
    have hp_mem : ((2 : ℝ) • icay (prodMap p).1, (2 : ℝ) • icay (prodMap p).2) ∈ gSub S :=
      ⟨(LieAlg 𝕜 S.s₂).smul_mem 2 (icay_mem_lieAlg (hprod_uGrp p).1 (isUnit_iff_ne_zero.mpr hpQ.2.1)),
       (LieAlg 𝕜 S.s₁).smul_mem 2 (icay_mem_lieAlg (hprod_uGrp p).2 (isUnit_iff_ne_zero.mpr hpQ.2.2))⟩
    have heq_sub : (⟨_, hp_mem⟩ : gSub S) = ⟨_, hg_mem⟩ := by rw [← hretG ⟨_, hp_mem⟩, ← hretG ⟨_, hg_mem⟩]; exact hp_eq
    have h2ic : ∀ {A B : M n 𝕜}, IsU A → IsU B → (A + 1).det ≠ 0 → (B + 1).det ≠ 0 →
        (2 : ℝ) • icay A = (2 : ℝ) • icay B → B = A := fun hA hB hdA hdB h => by
      rw [← cay_icay hB (isUnit_iff_ne_zero.mpr hdB), ← smul_right_injective (M n 𝕜) (by norm_num : (2 : ℝ) ≠ 0) h,
        cay_icay hA (isUnit_iff_ne_zero.mpr hdA)]
    exact ⟨p.1, hpQ.1.2.1, by
      rw [h2ic (hprod_uGrp p).1.2 g.1.2.2 hpQ.2.1 hd1 (congrArg (fun x : gSub S => x.1.1) heq_sub),
          h2ic (hprod_uGrp p).2.2 g.2.2.2 hpQ.2.2 hd2 (congrArg (fun x : gSub S => x.1.2) heq_sub), hprod_act]⟩

structure SliceData (S : OrbitSetup 𝕜 n) where
  Ω : Set (M n 𝕜)
  U_H : Set (Model S)
  V₀ : Set (TangSub S)
  ψ : TangSub S → Model S
  hΩ_open : IsOpen Ω
  hP_Ω : S.P ∈ Ω
  hUH_open : IsOpen U_H
  h0_UH : (0 : Model S) ∈ U_H
  hV₀_open : IsOpen V₀
  h0_V₀ : (0 : TangSub S) ∈ V₀
  hψ_cd : ContDiffOn ℝ ⊤ ψ V₀
  hΩ_V₀ : ∀ X ∈ Ω, projPSub S (X - S.P) ∈ V₀
  hUH_hit : ∀ h ∈ U_H, cayAct h.1 S.P ∈ Ω ∧ ψ (projPSub S (cayAct h.1 S.P - S.P)) = h
  hΩ_hit : ∀ X ∈ OrbitSet S ∩ Ω, ψ (projPSub S (X - S.P)) ∈ U_H ∧
    cayAct (ψ (projPSub S (X - S.P))).1 S.P = X

lemma nonempty_sliceData : Nonempty (SliceData S) := by
  have h0eq : projSlice S 0 = 0 := by simp [projSlice, cayAct_zero]
  have hcd := (contDiff_projSlice S).contDiffAt (x := (0 : Model S))
  have hfd := hasFDerivAt_projSlice_zero S
  let eSlice := hcd.toOpenPartialHomeomorph (projSlice S) hfd (by simp)
  have h0_src : (0 : Model S) ∈ eSlice.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have h0_tgt : (0 : TangSub S) ∈ eSlice.target := by simpa [h0eq] using hcd.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
  have hsym0 : eSlice.symm 0 = 0 := by simpa [eSlice, h0eq] using eSlice.left_inv h0_src
  have hsym_cd : ContDiffAt ℝ ⊤ eSlice.symm 0 := eSlice.contDiffAt_symm h0_tgt (by rw [hsym0]; exact hfd) (by rw [hsym0]; exact hcd)
  obtain ⟨V₀, hV₀_sub, hV₀_open, h0_V₀⟩ := mem_nhds_iff.mp <| (hsym_cd.eventually (by simp)).and (eSlice.open_target.mem_nhds h0_tgt)
  let U₀ : Set (Model S) := eSlice.source ∩ (projSlice S) ⁻¹' V₀
  have hU₀_open : IsOpen U₀ := eSlice.open_source.inter (hV₀_open.preimage (contDiff_projSlice S).continuous)
  have h0_U₀ : (0 : Model S) ∈ U₀ := ⟨h0_src, by simpa [h0eq] using h0_V₀⟩
  let G := UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁
  obtain ⟨V_G, hVG_open, hone_VG, hVG_orbit⟩ := exists_local_product_nhd S U₀ hU₀_open h0_U₀
  let mulStab : G → G → G := fun s g =>
    (⟨g.1.1 * s.1.1, inAlg_mul g.1.2.1 s.1.2.1, g.1.2.2.mul s.1.2.2⟩,
     ⟨s.2.1 * g.2.1, inAlg_mul s.2.2.1 g.2.2.1, s.2.2.2.mul g.2.2.2⟩)
  let mulStabInv : G → G → G := fun s g =>
    (⟨g.1.1 * s.1.1ᴴ, inAlg_mul g.1.2.1 (inAlg_conjTranspose s.1.2.1), g.1.2.2.mul s.1.2.2.conjTranspose⟩,
     ⟨s.2.1ᴴ * g.2.1, inAlg_mul (inAlg_conjTranspose s.2.2.1) g.2.2.1, s.2.2.2.conjTranspose.mul g.2.2.2⟩)
  let U_stab : Set G := ⋃ s ∈ {s : G | s.1.1 * S.P * s.2.1 = S.P}, mulStab s '' V_G
  have hUstab_open : IsOpen U_stab := isOpen_biUnion fun s _ => by
    have heq : mulStab s '' V_G = mulStabInv s ⁻¹' V_G := Set.ext fun g =>
      ⟨by rintro ⟨v, hv, rfl⟩
          simpa [show mulStabInv s (mulStab s v) = v from Prod.ext
            (Subtype.ext (by change v.1.1 * s.1.1 * s.1.1ᴴ = v.1.1; rw [Matrix.mul_assoc, s.1.2.2.2, Matrix.mul_one]))
            (Subtype.ext (by change s.2.1ᴴ * (s.2.1 * v.2.1) = v.2.1; rw [← Matrix.mul_assoc, s.2.2.2.1, Matrix.one_mul]))] using hv,
       fun hg => ⟨mulStabInv s g, hg, Prod.ext
          (Subtype.ext (by change g.1.1 * s.1.1ᴴ * s.1.1 = g.1.1; rw [Matrix.mul_assoc, s.1.2.2.1, Matrix.mul_one]))
          (Subtype.ext (by change s.2.1 * (s.2.1ᴴ * g.2.1) = g.2.1; rw [← Matrix.mul_assoc, s.2.2.2.2, Matrix.one_mul]))⟩⟩
    rw [heq]
    exact hVG_open.preimage <|
      (((contDiff_matMul (E := M n 𝕜) contDiff_id contDiff_const).continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      (((contDiff_matMul (E := M n 𝕜) contDiff_const contDiff_id).continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  let Ω₁ : Set (M n 𝕜) := ((fun g : G => g.1.1 * S.P * g.2.1) '' U_stabᶜ)ᶜ
  have hΩ₁_open : IsOpen Ω₁ :=
    (hUstab_open.isClosed_compl.isCompact.image <|
      (contDiff_matMul (contDiff_matMul contDiff_fst contDiff_const) contDiff_snd).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).isClosed.isOpen_compl
  have hP_Ω₁ : S.P ∈ Ω₁ := fun ⟨s, hsK, hs_eq⟩ => hsK <|
    mem_iUnion₂.mpr ⟨s, hs_eq, (⟨1, inAlg_one S.s₂, isU_one⟩, ⟨1, inAlg_one S.s₁, isU_one⟩), hone_VG,
      Prod.ext (Subtype.ext (Matrix.one_mul _)) (Subtype.ext (Matrix.mul_one _))⟩
  let Ω : Set (M n 𝕜) := Ω₁ ∩ {X | projPSub S (X - S.P) ∈ V₀}
  have hΩ_open : IsOpen Ω := hΩ₁_open.inter (hV₀_open.preimage ((projPSub S).continuous.comp (continuous_id.sub continuous_const)))
  have hP_Ω : S.P ∈ Ω := ⟨hP_Ω₁, by simpa using h0_V₀⟩
  exact ⟨{
    Ω := Ω, U_H := U₀ ∩ (fun h : Model S => cayAct h.1 S.P) ⁻¹' Ω, V₀ := V₀, ψ := eSlice.symm
    hΩ_open := hΩ_open, hP_Ω := hP_Ω
    hUH_open := hU₀_open.inter (hΩ_open.preimage (continuous_iff_continuousAt.mpr fun h =>
      (contDiffAt_cayAct S h.2.1 S.P).continuousAt.comp (HorizSub S).subtypeL.continuous.continuousAt))
    h0_UH := ⟨h0_U₀, by simpa [cayAct_zero] using hP_Ω⟩
    hV₀_open := hV₀_open, h0_V₀ := h0_V₀
    hψ_cd := fun _ hy => (hV₀_sub hy).1.contDiffWithinAt
    hΩ_V₀ := fun _ hX => hX.2
    hUH_hit := fun _ hh => ⟨hh.2, eSlice.left_inv hh.1.1⟩
    hΩ_hit := fun X ⟨⟨L, R, hL, hR, hX_eq0⟩, hXΩ⟩ => by
      subst hX_eq0
      have hgU : (⟨L, hL⟩, ⟨R, hR⟩) ∈ U_stab := by_contra fun hnot => hXΩ.1 ⟨_, hnot, rfl⟩
      rcases mem_iUnion₂.mp hgU with ⟨s, hs_stab, v, hv_VG, hv_eq⟩
      obtain ⟨h, hhU₀, hh_eq⟩ := hVG_orbit v hv_VG
      have hX_eq : L * S.P * R = cayAct h.1 S.P := by
        rw [show L = v.1.1 * s.1.1 from congrArg (fun x : G => x.1.1) hv_eq.symm,
            show R = s.2.1 * v.2.1 from congrArg (fun x : G => x.2.1) hv_eq.symm]
        calc v.1.1 * s.1.1 * S.P * (s.2.1 * v.2.1) = v.1.1 * (s.1.1 * S.P * s.2.1) * v.2.1 := by simp only [Matrix.mul_assoc]
          _ = cayAct h.1 S.P := by rw [hs_stab, hh_eq]
      rw [hX_eq, show eSlice.symm (projPSub S (cayAct h.1 S.P - S.P)) = h from eSlice.left_inv hhU₀.1]
      exact ⟨⟨hhU₀, by show cayAct h.1 S.P ∈ Ω; rwa [← hX_eq]⟩, rfl⟩ }⟩

def sliceData : SliceData S := Classical.choice (nonempty_sliceData S)

def baseChart : OpenPartialHomeomorph (Orbit S) (Model S) where
  toFun X := (sliceData S).ψ (projPSub S (X.1 - S.P))
  invFun h := ⟨cayAct h.1 S.P, cayAct_mem_orbitSet S h.2.1 (base_mem_orbitSet S)⟩
  source := {X : Orbit S | X.1 ∈ (sliceData S).Ω}
  target := (sliceData S).U_H
  map_source' X hX := ((sliceData S).hΩ_hit X.1 ⟨X.2, hX⟩).1
  map_target' h hh := ((sliceData S).hUH_hit h hh).1
  left_inv' X hX := Subtype.ext ((sliceData S).hΩ_hit X.1 ⟨X.2, hX⟩).2
  right_inv' h hh := ((sliceData S).hUH_hit h hh).2
  open_source := (sliceData S).hΩ_open.preimage continuous_subtype_val
  open_target := (sliceData S).hUH_open
  continuousOn_toFun := (sliceData S).hψ_cd.continuousOn.comp
    ((projPSub S).continuous.comp (continuous_subtype_val.sub continuous_const)).continuousOn fun X hX => (sliceData S).hΩ_V₀ X.1 hX
  continuousOn_invFun := ((continuous_iff_continuousAt.mpr fun h =>
    (contDiffAt_cayAct S h.2.1 S.P).continuousAt.comp (HorizSub S).subtypeL.continuous.continuousAt).subtype_mk _).continuousOn

def actOrbit (g : UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁) (X : Orbit S) : Orbit S :=
  ⟨g.1.1 * X.1 * g.2.1, by
    rcases X.2 with ⟨L, R, hL, hR, hX⟩
    exact ⟨g.1.1 * L, R * g.2.1, ⟨inAlg_mul g.1.2.1 hL.1, g.1.2.2.mul hL.2⟩,
      ⟨inAlg_mul hR.1 g.2.2.1, hR.2.mul g.2.2.2⟩, by rw [hX]; simp only [Matrix.mul_assoc]⟩⟩

def invG (g : UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁) : UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁ :=
  (⟨g.1.1ᴴ, inAlg_conjTranspose g.1.2.1, g.1.2.2.conjTranspose⟩,
   ⟨g.2.1ᴴ, inAlg_conjTranspose g.2.2.1, g.2.2.2.conjTranspose⟩)

def actHomeo (g : UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁) : Orbit S ≃ₜ Orbit S where
  toFun := actOrbit S g
  invFun := actOrbit S (invG S g)
  left_inv _ := Subtype.ext <| conj_cancel_L g.1.2.2 g.2.2.2
  right_inv _ := Subtype.ext <| conj_cancel_R g.1.2.2 g.2.2.2
  continuous_toFun := ((contDiff_matMul (contDiff_matMul contDiff_const contDiff_id) contDiff_const).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((contDiff_matMul (contDiff_matMul contDiff_const contDiff_id) contDiff_const).continuous.comp continuous_subtype_val).subtype_mk _

def rep (X : Orbit S) : UGrp 𝕜 S.s₂ × UGrp 𝕜 S.s₁ :=
  (⟨X.2.choose, X.2.choose_spec.choose_spec.1⟩, ⟨X.2.choose_spec.choose, X.2.choose_spec.choose_spec.2.1⟩)

lemma rep_spec (X : Orbit S) : (rep S X).1.1 * S.P * (rep S X).2.1 = X.1 :=
  X.2.choose_spec.choose_spec.2.2.symm

def orbitChart (X : Orbit S) : OpenPartialHomeomorph (Orbit S) (Model S) :=
  (actHomeo S (rep S X)).symm.toOpenPartialHomeomorph.trans (baseChart S)

lemma mem_orbitChart_source (X : Orbit S) : X ∈ (orbitChart S X).source :=
  ⟨trivial, by
    change (rep S X).1.1ᴴ * X.1 * (rep S X).2.1ᴴ ∈ (sliceData S).Ω
    rw [← rep_spec S X, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2]; exact (sliceData S).hP_Ω⟩

lemma orbitChart_self (X : Orbit S) : orbitChart S X X = 0 := by
  have heq : (actHomeo S (rep S X)).symm X = ⟨S.P, base_mem_orbitSet S⟩ := Subtype.ext <| by
    change (rep S X).1.1ᴴ * X.1 * (rep S X).2.1ᴴ = S.P
    rw [← rep_spec S X, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2]
  change baseChart S ((actHomeo S (rep S X)).symm X) = 0
  rw [heq]; simpa [baseChart, cayAct_zero] using ((sliceData S).hUH_hit 0 (sliceData S).h0_UH).2

lemma orbitChart_symm_val (X : Orbit S) (h : Model S) :
    ((orbitChart S X).symm h).1 = (rep S X).1.1 * cayAct h.1 S.P * (rep S X).2.1 := rfl

@[instance_reducible]
def orbitChartedSpace : ChartedSpace (Model S) (Orbit S) where
  atlas := Set.range (orbitChart S)
  chartAt := orbitChart S
  mem_chart_source := mem_orbitChart_source S
  chart_mem_atlas X := ⟨X, rfl⟩

local instance instOrbitChartedSpace : ChartedSpace (Model S) (Orbit S) := orbitChartedSpace S

lemma contDiffOn_chart_transition (X Y : Orbit S) :
    ContDiffOn ℝ ⊤ ((orbitChart S X).symm.trans (orbitChart S Y))
      ((orbitChart S X).symm.trans (orbitChart S Y)).source :=
  (sliceData S).hψ_cd.comp
    ((projPSub S).contDiff.comp ((contDiff_matMul (contDiff_matMul contDiff_const
      (contDiff_conj_cayAct S (rep S X).1.1 (rep S X).2.1)) contDiff_const).sub contDiff_const)).contDiffOn
    fun _ hh => (sliceData S).hΩ_V₀ _ hh.2.2

theorem orbitIsManifold : IsManifold (𝓘(ℝ, Model S)) ⊤ (Orbit S) where
  compatible := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    exact ⟨by simpa [modelWithCornersSelf_coe, range_id] using contDiffOn_chart_transition S X Y,
           by simpa [modelWithCornersSelf_coe, range_id] using contDiffOn_chart_transition S Y X⟩

end OrbitAtlas

/-! ### Section 5: Embedded geometry, smooth projector, Cayley retraction, and gradient section -/
section OrbitGeometry
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (S : OrbitSetup 𝕜 n)

local instance instOrbitChartedSpace' : ChartedSpace (Model S) (Orbit S) := orbitChartedSpace S
local instance instOrbitIsManifold' : IsManifold (𝓘(ℝ, Model S)) ⊤ (Orbit S) := orbitIsManifold S

lemma chartAt_orbit (X : Orbit S) : chartAt (Model S) X = orbitChart S X := rfl

lemma contMDiff_val :
    ContMDiff (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) ⊤ (fun X : Orbit S => X.1) := fun X => by
  rw [contMDiffAt_iff]
  exact ⟨continuous_subtype_val.continuousAt, by
    simpa [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, PartialEquiv.refl_coe,
      chartAt_orbit, orbitChart_symm_val, Function.comp_def] using
      (contDiff_conj_cayAct S (rep S X).1.1 (rep S X).2.1).contDiffAt.contDiffWithinAt⟩

lemma contMDiff_to_orbit_iff {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace N] [ChartedSpace H N] (I : ModelWithCorners ℝ E H) {φ : N → Orbit S} :
    ContMDiff I (𝓘(ℝ, Model S)) ⊤ φ ↔ ContMDiff I (𝓘(ℝ, M n 𝕜)) ⊤ (fun y => (φ y).1) := by
  refine ⟨(contMDiff_val S).comp, fun h y₀ => ?_⟩
  let g : M n 𝕜 → TangSub S := fun Z => projPSub S ((rep S (φ y₀)).1.1ᴴ * Z * (rep S (φ y₀)).2.1ᴴ - S.P)
  have hg_cd : ContDiff ℝ ⊤ g := (projPSub S).contDiff.comp
    ((contDiff_matMul (contDiff_matMul contDiff_const contDiff_id) contDiff_const).sub contDiff_const)
  have hg0 : g (φ y₀).1 = 0 := by simp [g, ← rep_spec S (φ y₀), conj_cancel_L (rep S (φ y₀)).1.2.2 (rep S (φ y₀)).2.2.2]
  have hcomp_md := ((hg0 ▸ (sliceData S).hψ_cd.contDiffAt ((sliceData S).hV₀_open.mem_nhds (sliceData S).h0_V₀) :
    ContDiffAt ℝ ⊤ (sliceData S).ψ (g (φ y₀).1)).contMDiffAt).comp y₀ ((hg_cd.contMDiff.contMDiffAt).comp y₀ (h y₀))
  rw [contMDiffAt_iff] at hcomp_md ⊢
  exact ⟨(h.continuous.subtype_mk _).continuousAt, by
    simpa [g, extChartAt_model_space_eq_id, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, PartialEquiv.refl_coe, Function.comp_def,
      chartAt_orbit, orbitChart, actHomeo, actOrbit, invG, baseChart] using hcomp_md.2⟩

def valDerivCLM (X : Orbit S) : Model S →L[ℝ] M n 𝕜 :=
  ({ toFun := fun v => (rep S X).1.1 * actLin S v.1 * (rep S X).2.1
     map_add' := fun _ _ => by simp [map_add, mul_add, add_mul]
     map_smul' := fun _ _ => by simp [map_smul] } : Model S →ₗ[ℝ] M n 𝕜).toContinuousLinearMap

lemma hasMFDerivAt_val (X : Orbit S) :
    HasMFDerivAt (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.1) X (valDerivCLM S X) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [show extChartAt (𝓘(ℝ, Model S)) X X = 0 from orbitChart_self S X]
  have hf : HasFDerivAt (fun h : Model S => (rep S X).1.1 * cayAct h.1 S.P * (rep S X).2.1) (valDerivCLM S X) 0 := by
    have hc := (hasFDerivAt_cayAct_zero S.P).comp (0 : Model S) (HorizSub S).subtypeL.hasFDerivAt
    refine (hasFDerivAt_matMul (hasFDerivAt_matMul (hasFDerivAt_const (rep S X).1.1 0) hc)
      (hasFDerivAt_const (rep S X).2.1 0)).congr_fderiv (ContinuousLinearMap.ext fun _ => ?_)
    simp [IsBoundedBilinearMap.deriv_apply, valDerivCLM, actLin]
  have hEq : (extChartAt (𝓘(ℝ, M n 𝕜)) X.1 ∘ (fun Y : Orbit S => Y.1) ∘
      (extChartAt (𝓘(ℝ, Model S)) X).symm) = (fun h : Model S => (rep S X).1.1 * cayAct h.1 S.P * (rep S X).2.1) :=
    funext fun _ => by simp [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.refl_coe, chartAt_orbit, orbitChart_symm_val]
  change HasFDerivWithinAt (extChartAt (𝓘(ℝ, M n 𝕜)) X.1 ∘ (fun Y : Orbit S => Y.1) ∘
      (extChartAt (𝓘(ℝ, Model S)) X).symm) _ _ 0
  rw [hEq]; exact (hf.hasFDerivWithinAt (s := range (𝓘(ℝ, Model S)))).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

lemma mfderiv_val_apply (X : Orbit S) (v : Model S) :
    mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.1) X v =
      (rep S X).1.1 * actLin S v.1 * (rep S X).2.1 := by rw [(hasMFDerivAt_val S X).mfderiv]; rfl

lemma mfderiv_val_injective (X : Orbit S) :
    Function.Injective (mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.1) X) := fun u v h => by
  have := congrArg (fun M : M n 𝕜 => (rep S X).1.1ᴴ * M * (rep S X).2.1ᴴ) (by simpa only [mfderiv_val_apply] using h)
  rw [conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2] at this
  exact (horizEquivTang S).injective (Subtype.ext this)

lemma conj_actLin {gL gR : M n 𝕜} (hgL : IsU gL) (hgR : IsU gR) (hstab : gL * S.P * gR = S.P)
    (v : M n 𝕜 × M n 𝕜) : actLin S (gL * v.1 * gLᴴ, gRᴴ * v.2 * gR) = gL * actLin S v * gR := by
  change (gL * v.1 * gLᴴ) * S.P + S.P * (gRᴴ * v.2 * gR) = gL * (v.1 * S.P + S.P * v.2) * gR
  rw [mul_add, add_mul]; congr 1
  · conv_lhs => rw [← hstab]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gLᴴ gL, hgL.1, Matrix.one_mul]
  · conv_lhs => rw [← hstab]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc gR gRᴴ, hgR.2, Matrix.one_mul]

lemma dir_iff_mem_tangSub_of_rep {X Z : M n 𝕜} {L R : M n 𝕜}
    (hL : InAlg S.s₂ L ∧ IsU L) (hR : InAlg S.s₁ R ∧ IsU R) (hX : L * S.P * R = X) :
    Dir S X Z ↔ Lᴴ * Z * Rᴴ ∈ TangSub S := by
  constructor
  · rintro ⟨C, Ω, hC, hΩ, rfl⟩
    refine ⟨(Lᴴ * C * L, R * Ω * Rᴴ),
      ⟨by simpa using conj_mem_lieAlg (inAlg_conjTranspose hL.1) hC, conj_mem_lieAlg hR.1 hΩ⟩, ?_⟩
    change (Lᴴ * C * L) * S.P + S.P * (R * Ω * Rᴴ) = Lᴴ * (C * X + X * Ω) * Rᴴ
    rw [← hX, mul_add, add_mul]; congr 1
    · rw [← Matrix.mul_one (Lᴴ * C * L * S.P), ← hR.2.2]; simp only [Matrix.mul_assoc]
    · rw [← Matrix.one_mul (S.P * _), ← hL.2.1]; simp only [Matrix.mul_assoc]
  · rintro ⟨⟨C', Ω'⟩, ⟨hC', hΩ'⟩, heq⟩
    refine ⟨L * C' * Lᴴ, Rᴴ * Ω' * R, conj_mem_lieAlg hL.1 hC',
      by simpa using conj_mem_lieAlg (inAlg_conjTranspose hR.1) hΩ', ?_⟩
    rw [← conj_cancel_R (A := Z) hL.2 hR.2, ← heq, ← hX]
    change L * (C' * S.P + S.P * Ω') * R = L * C' * Lᴴ * (L * S.P * R) + L * S.P * R * (Rᴴ * Ω' * R)
    rw [mul_add, add_mul]; congr 1
    · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Lᴴ L, hL.2.1, Matrix.one_mul]
    · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc R Rᴴ, hR.2.2, Matrix.one_mul]

lemma dir_iff_range_mfderiv_val (X : Orbit S) (Z : M n 𝕜) :
    Dir S X.1 Z ↔ ∃ v : Model S, mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.1) X v = Z := by
  rw [dir_iff_mem_tangSub_of_rep S (rep S X).1.2 (rep S X).2.2 (rep_spec S X)]
  refine ⟨fun hZ => ⟨(horizEquivTang S).symm ⟨_, hZ⟩, ?_⟩, fun ⟨v, hv⟩ => ?_⟩
  · rw [mfderiv_val_apply, show actLin S ((horizEquivTang S).symm ⟨_, hZ⟩).1 = (rep S X).1.1ᴴ * Z * (rep S X).2.1ᴴ from
      congrArg Subtype.val ((horizEquivTang S).apply_symm_apply ⟨_, hZ⟩), conj_cancel_R (rep S X).1.2.2 (rep S X).2.2.2]
  · rw [← hv, mfderiv_val_apply, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2]; exact ⟨v.1, v.2.1, rfl⟩

lemma stab_conj_tangSub {gL gR : M n 𝕜}
    (hgL : InAlg S.s₂ gL ∧ IsU gL) (hgR : InAlg S.s₁ gR ∧ IsU gR) (hstab : gL * S.P * gR = S.P)
    {Y : M n 𝕜} (hY : Y ∈ TangSub S) : gL * Y * gR ∈ TangSub S := by
  have : Dir S S.P (gL * Y * gR) := by
    rw [dir_iff_mem_tangSub_of_rep S hgL hgR hstab, conj_cancel_L hgL.2 hgR.2]; exact hY
  rcases this with ⟨C, Ω, hC, hΩ, h⟩; exact ⟨(C, Ω), ⟨hC, hΩ⟩, h.symm⟩

lemma stab_conj_kerSub {gL gR : M n 𝕜}
    (hgL : InAlg S.s₂ gL ∧ IsU gL) (hgR : InAlg S.s₁ gR ∧ IsU gR) (hstab : gL * S.P * gR = S.P)
    {k : M n 𝕜 × M n 𝕜} (hk : k ∈ KerSub S) : (gL * k.1 * gLᴴ, gRᴴ * k.2 * gR) ∈ KerSub S :=
  ⟨⟨conj_mem_lieAlg hgL.1 hk.1.1, by simpa using conj_mem_lieAlg (inAlg_conjTranspose hgR.1) hk.1.2⟩, by
    change actLin S (gL * k.1 * gLᴴ, gRᴴ * k.2 * gR) = 0
    rw [conj_actLin S hgL.2 hgR.2 hstab, LinearMap.mem_ker.mp hk.2, Matrix.mul_zero, Matrix.zero_mul]⟩

lemma stab_conj_horizSub {gL gR : M n 𝕜}
    (hgL : InAlg S.s₂ gL ∧ IsU gL) (hgR : InAlg S.s₁ gR ∧ IsU gR) (hstab : gL * S.P * gR = S.P)
    {h : M n 𝕜 × M n 𝕜} (hh : h ∈ HorizSub S) : (gL * h.1 * gLᴴ, gRᴴ * h.2 * gR) ∈ HorizSub S := by
  obtain ⟨hhg, hhorth⟩ := (mem_horizSub_iff S h).mp hh
  have hstab' : gLᴴ * S.P * gRᴴ = S.P := by conv_lhs => rw [← hstab]; exact conj_cancel_L hgL.2 hgR.2
  refine (mem_horizSub_iff S _).mpr ⟨⟨conj_mem_lieAlg hgL.1 hhg.1, by
    have h2 := conj_mem_lieAlg (inAlg_conjTranspose hgR.1) hhg.2; rw [Matrix.conjTranspose_conjTranspose] at h2; exact h2⟩,
    fun k hk => ?_⟩
  have hk' : (gLᴴ * k.1 * gL, gR * k.2 * gRᴴ) ∈ KerSub S := by
    have h0 := stab_conj_kerSub S ⟨inAlg_conjTranspose hgL.1, hgL.2.conjTranspose⟩
      ⟨inAlg_conjTranspose hgR.1, hgR.2.conjTranspose⟩ hstab' hk
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose] at h0; exact h0
  have h1 : frob (gL * h.1 * gLᴴ) k.1 = frob h.1 (gLᴴ * k.1 * gL) := by
    calc frob (gL * h.1 * gLᴴ) k.1 = frob (gLᴴ * (gL * h.1 * gLᴴ) * gL) (gLᴴ * k.1 * gL) := by
          rw [frob_isU_right hgL.2, frob_isU_left hgL.2.conjTranspose]
      _ = frob h.1 (gLᴴ * k.1 * gL) := by
          rw [show gLᴴ * (gL * h.1 * gLᴴ) * gL = h.1 by
            simpa only [Matrix.conjTranspose_conjTranspose] using conj_cancel_L (A := h.1) hgL.2 hgL.2.conjTranspose]
  have h2 : frob (gRᴴ * h.2 * gR) k.2 = frob h.2 (gR * k.2 * gRᴴ) := by
    calc frob (gRᴴ * h.2 * gR) k.2 = frob (gR * (gRᴴ * h.2 * gR) * gRᴴ) (gR * k.2 * gRᴴ) := by
          rw [frob_isU_right hgR.2.conjTranspose, frob_isU_left hgR.2]
      _ = frob h.2 (gR * k.2 * gRᴴ) := by
          rw [show gR * (gRᴴ * h.2 * gR) * gRᴴ = h.2 by
            simpa only [Matrix.conjTranspose_conjTranspose] using conj_cancel_R (A := h.2) hgR.2 hgR.2.conjTranspose]
  dsimp only; rw [h1, h2]; exact hhorth (gLᴴ * k.1 * gL, gR * k.2 * gRᴴ) hk'

lemma rep_stab_conj (X : Orbit S) {L R : M n 𝕜}
    (hL : InAlg S.s₂ L ∧ IsU L) (hR : InAlg S.s₁ R ∧ IsU R) (hX : L * S.P * R = X.1) :
    let gL := (rep S X).1.1ᴴ * L; let gR := R * (rep S X).2.1ᴴ
    (InAlg S.s₂ gL ∧ IsU gL) ∧ (InAlg S.s₁ gR ∧ IsU gR) ∧ gL * S.P * gR = S.P :=
  ⟨⟨inAlg_mul (inAlg_conjTranspose (rep S X).1.2.1) hL.1, (rep S X).1.2.2.conjTranspose.mul hL.2⟩,
   ⟨inAlg_mul hR.1 (inAlg_conjTranspose (rep S X).2.2.1), hR.2.mul (rep S X).2.2.2.conjTranspose⟩,
   calc (rep S X).1.1ᴴ * L * S.P * (R * (rep S X).2.1ᴴ)
       = (rep S X).1.1ᴴ * (L * S.P * R) * (rep S X).2.1ᴴ := by simp only [Matrix.mul_assoc]
     _ = S.P := by rw [hX, ← rep_spec S X, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2]⟩

def pointProj (p : Orbit S × M n 𝕜) : M n 𝕜 :=
  (rep S p.1).1.1 * projP S ((rep S p.1).1.1ᴴ * p.2 * (rep S p.1).2.1ᴴ) * (rep S p.1).2.1

lemma pointProj_eq_of_rep (X : Orbit S) (Z : M n 𝕜) {L R : M n 𝕜}
    (hL : InAlg S.s₂ L ∧ IsU L) (hR : InAlg S.s₁ R ∧ IsU R) (hX : L * S.P * R = X.1) :
    L * projP S (Lᴴ * Z * Rᴴ) * R = pointProj S (X, Z) := by
  let L₀ := (rep S X).1.1; let R₀ := (rep S X).2.1
  let gL := L₀ᴴ * L; let gR := R * R₀ᴴ
  obtain ⟨hgL, hgR, hstab⟩ := rep_stab_conj S X hL hR hX
  have hY : gL * projP S (Lᴴ * Z * Rᴴ) * gR = projP S (L₀ᴴ * Z * R₀ᴴ) := by
    refine projP_unique S (stab_conj_tangSub S hgL hgR hstab (projP_mem S _)) fun W hW => ?_
    have hW' := stab_conj_tangSub S ⟨inAlg_conjTranspose hgL.1, hgL.2.conjTranspose⟩
      ⟨inAlg_conjTranspose hgR.1, hgR.2.conjTranspose⟩ (by conv_lhs => rw [← hstab]; exact conj_cancel_L hgL.2 hgR.2) hW
    have heqZ : gLᴴ * (L₀ᴴ * Z * R₀ᴴ) * gRᴴ = Lᴴ * Z * Rᴴ := by
      calc gLᴴ * (L₀ᴴ * Z * R₀ᴴ) * gRᴴ = Lᴴ * (L₀ * L₀ᴴ) * Z * (R₀ᴴ * R₀) * Rᴴ := by
            simp only [gL, gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = Lᴴ * Z * Rᴴ := by rw [(rep S X).1.2.2.2, (rep S X).2.2.2.1, Matrix.mul_one, Matrix.mul_one]
    rw [← frob_isU_left hgL.2.conjTranspose, ← frob_isU_right hgR.2.conjTranspose,
      mul_sub, sub_mul, heqZ, conj_cancel_L hgL.2 hgR.2]
    exact projP_normal S _ _ hW'
  calc L * projP S (Lᴴ * Z * Rᴴ) * R
      = (L₀ * L₀ᴴ) * L * projP S (Lᴴ * Z * Rᴴ) * R * (R₀ᴴ * R₀) := by rw [(rep S X).1.2.2.2, (rep S X).2.2.2.1, Matrix.one_mul, Matrix.mul_one]
    _ = L₀ * (gL * projP S (Lᴴ * Z * Rᴴ) * gR) * R₀ := by simp only [gL, gR, Matrix.mul_assoc]
    _ = pointProj S (X, Z) := by rw [hY]; rfl

lemma pointProj_spec (X : Orbit S) (Z : M n 𝕜) :
    Dir S X.1 (pointProj S (X, Z)) ∧ ∀ Y, Dir S X.1 Y → frob (Z - pointProj S (X, Z)) Y = 0 :=
  ⟨(dir_iff_mem_tangSub_of_rep S (rep S X).1.2 (rep S X).2.2 (rep_spec S X)).mpr <| by
      simpa [pointProj, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2] using projP_mem S _,
   fun Y hY => by
      rw [dir_iff_mem_tangSub_of_rep S (rep S X).1.2 (rep S X).2.2 (rep_spec S X)] at hY
      rw [← frob_isU_left (rep S X).1.2.2.conjTranspose, ← frob_isU_right (rep S X).2.2.2.conjTranspose,
        mul_sub, sub_mul, pointProj, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2]
      exact projP_normal S _ _ hY⟩

def pointLift (p : Orbit S × M n 𝕜) : M n 𝕜 × M n 𝕜 :=
  let h := liftP S ((rep S p.1).1.1ᴴ * p.2 * (rep S p.1).2.1ᴴ)
  ((rep S p.1).1.1 * h.1.1 * (rep S p.1).1.1ᴴ, (rep S p.1).2.1ᴴ * h.1.2 * (rep S p.1).2.1)

lemma pointLift_mem_gSub (p : Orbit S × M n 𝕜) : pointLift S p ∈ gSub S :=
  ⟨conj_mem_lieAlg (rep S p.1).1.2.1 (liftP S _).2.1.1, by
    have h := conj_mem_lieAlg (inAlg_conjTranspose (rep S p.1).2.2.1)
      (liftP S ((rep S p.1).1.1ᴴ * p.2 * (rep S p.1).2.1ᴴ)).2.1.2
    rw [Matrix.conjTranspose_conjTranspose] at h; exact h⟩

lemma pointLift_eq_of_rep (X : Orbit S) (Z : M n 𝕜) {L R : M n 𝕜}
    (hL : InAlg S.s₂ L ∧ IsU L) (hR : InAlg S.s₁ R ∧ IsU R) (hX : L * S.P * R = X.1) :
    let h := liftP S (Lᴴ * Z * Rᴴ)
    (L * h.1.1 * Lᴴ, Rᴴ * h.1.2 * R) = pointLift S (X, Z) := by
  intro h
  let L₀ := (rep S X).1.1; let R₀ := (rep S X).2.1
  let gL := L₀ᴴ * L; let gR := R * R₀ᴴ
  obtain ⟨hgL, hgR, hstab⟩ := rep_stab_conj S X hL hR hX
  have hh'_eq : (⟨(gL * h.1.1 * gLᴴ, gRᴴ * h.1.2 * gR), stab_conj_horizSub S hgL hgR hstab h.2⟩ : Model S) =
      liftP S (L₀ᴴ * Z * R₀ᴴ) := by
    rw [← (horizEquivTang S).symm_apply_apply ⟨_, _⟩]
    refine congrArg (horizEquivTang S).symm (Subtype.ext ?_)
    change actLin S (gL * h.1.1 * gLᴴ, gRᴴ * h.1.2 * gR) = projP S (L₀ᴴ * Z * R₀ᴴ)
    rw [conj_actLin S hgL.2 hgR.2 hstab, actLin_liftP]
    have hp := congrArg (fun M => L₀ᴴ * M * R₀ᴴ) (pointProj_eq_of_rep S X Z hL hR hX)
    calc gL * projP S (Lᴴ * Z * Rᴴ) * gR = L₀ᴴ * (L * projP S (Lᴴ * Z * Rᴴ) * R) * R₀ᴴ := by simp only [gL, gR, Matrix.mul_assoc]
      _ = projP S (L₀ᴴ * Z * R₀ᴴ) := by rw [hp, pointProj, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2]
  have h1 : gL * h.1.1 * gLᴴ = (liftP S (L₀ᴴ * Z * R₀ᴴ)).1.1 := congrArg (fun x : Model S => x.1.1) hh'_eq
  have h2 : gRᴴ * h.1.2 * gR = (liftP S (L₀ᴴ * Z * R₀ᴴ)).1.2 := congrArg (fun x : Model S => x.1.2) hh'_eq
  refine Prod.ext ?_ ?_
  · calc L * h.1.1 * Lᴴ = (L₀ * L₀ᴴ) * L * h.1.1 * Lᴴ * (L₀ * L₀ᴴ) := by rw [(rep S X).1.2.2.2, Matrix.one_mul, Matrix.mul_one]
      _ = L₀ * (gL * h.1.1 * gLᴴ) * L₀ᴴ := by simp only [gL, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = L₀ * (liftP S (L₀ᴴ * Z * R₀ᴴ)).1.1 * L₀ᴴ := by rw [h1]
  · calc Rᴴ * h.1.2 * R = (R₀ᴴ * R₀) * Rᴴ * h.1.2 * R * (R₀ᴴ * R₀) := by rw [(rep S X).2.2.2.1, Matrix.one_mul, Matrix.mul_one]
      _ = R₀ᴴ * (gRᴴ * h.1.2 * gR) * R₀ := by simp only [gR, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = R₀ᴴ * (liftP S (L₀ᴴ * Z * R₀ᴴ)).1.2 * R₀ := by rw [h2]

lemma contMDiff_of_orbitChart_rep {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Orbit S × M n 𝕜 → W}
    (hrep : ∀ X₀ : Orbit S, ∃ F : Model S × M n 𝕜 → W, ContDiff ℝ ⊤ F ∧
      ∀ q, g ((orbitChart S X₀).symm q.1, q.2) = F q) :
    ContMDiff ((𝓘(ℝ, Model S)).prod (𝓘(ℝ, M n 𝕜))) (𝓘(ℝ, W)) ⊤ g := fun ⟨X₀, Z₀⟩ => by
  obtain ⟨F, hF_cd, heq⟩ := hrep X₀
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have hnhds : (orbitChart S X₀).source ×ˢ (univ : Set (M n 𝕜)) ∈ 𝓝 (X₀, Z₀) :=
      ((orbitChart S X₀).open_source.prod isOpen_univ).mem_nhds ⟨mem_orbitChart_source S X₀, trivial⟩
    have hcc : ContinuousOn (fun p : Orbit S × M n 𝕜 => F (orbitChart S X₀ p.1, p.2)) ((orbitChart S X₀).source ×ˢ univ) :=
      hF_cd.continuous.comp_continuousOn (((orbitChart S X₀).continuousOn.comp continuousOn_fst fun _ hp => hp.1).prodMk continuousOn_snd)
    refine (hcc.continuousAt hnhds).congr ?_
    filter_upwards [hnhds] with ⟨X, Z⟩ ⟨hX, _⟩
    rw [← heq (orbitChart S X₀ X, Z), (orbitChart S X₀).left_inv hX]
  · rw [show (extChartAt (𝓘(ℝ, W)) (g (X₀, Z₀)) ∘ g ∘
        (extChartAt ((𝓘(ℝ, Model S)).prod (𝓘(ℝ, M n 𝕜))) (X₀, Z₀)).symm) = F from funext fun ⟨h, Z⟩ => heq (h, Z)]
    simpa [extChartAt_prod, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_prodMap, range_id, chartAt_orbit, orbitChart_self S X₀] using hF_cd.contDiffAt.contDiffWithinAt

lemma chartLR_props (X₀ : Orbit S) :
    let Lh : Model S → M n 𝕜 := fun h => (rep S X₀).1.1 * cay ((2 : ℝ)⁻¹ • h.1.1)
    let Rh : Model S → M n 𝕜 := fun h => cay ((2 : ℝ)⁻¹ • h.1.2) * (rep S X₀).2.1
    ContDiff ℝ ⊤ Lh ∧ ContDiff ℝ ⊤ Rh ∧ ∀ h,
      (InAlg S.s₂ (Lh h) ∧ IsU (Lh h)) ∧ (InAlg S.s₁ (Rh h) ∧ IsU (Rh h)) ∧
      Lh h * S.P * Rh h = ((orbitChart S X₀).symm h).1 :=
  ⟨contDiff_iff_contDiffAt.mpr fun h => contDiffAt_matMul contDiffAt_const
      (contDiffAt_cayHalf ((ContinuousLinearMap.fst ℝ _ _).comp (HorizSub S).subtypeL) h.2.1.1.2),
   contDiff_iff_contDiffAt.mpr fun h => contDiffAt_matMul
      (contDiffAt_cayHalf ((ContinuousLinearMap.snd ℝ _ _).comp (HorizSub S).subtypeL) h.2.1.2.2) contDiffAt_const,
   fun h =>
    have hL1 := cay_mem_uGrp ((LieAlg 𝕜 S.s₂).smul_mem (2 : ℝ)⁻¹ h.2.1.1)
    have hR1 := cay_mem_uGrp ((LieAlg 𝕜 S.s₁).smul_mem (2 : ℝ)⁻¹ h.2.1.2)
    ⟨⟨inAlg_mul (rep S X₀).1.2.1 hL1.1, (rep S X₀).1.2.2.mul hL1.2⟩,
     ⟨inAlg_mul hR1.1 (rep S X₀).2.2.1, hR1.2.mul (rep S X₀).2.2.2⟩, by simp only [orbitChart_symm_val, cayAct, Matrix.mul_assoc]⟩⟩

lemma contMDiff_pointProj :
    ContMDiff ((𝓘(ℝ, Model S)).prod (𝓘(ℝ, M n 𝕜))) (𝓘(ℝ, M n 𝕜)) ⊤ (pointProj S) :=
  contMDiff_of_orbitChart_rep S fun X₀ => by
    obtain ⟨hLh, hRh, hmem⟩ := chartLR_props S X₀
    exact ⟨_, contDiff_matMul (contDiff_matMul (hLh.comp contDiff_fst)
        ((projP S).contDiff.comp (contDiff_matMul (contDiff_matMul
          (contDiff_matConjTranspose.comp (hLh.comp contDiff_fst)) contDiff_snd)
          (contDiff_matConjTranspose.comp (hRh.comp contDiff_fst))))) (hRh.comp contDiff_fst),
      fun ⟨h, Z⟩ => (pointProj_eq_of_rep S _ Z (hmem h).1 (hmem h).2.1 (hmem h).2.2).symm⟩

lemma contMDiff_pointLift :
    ContMDiff ((𝓘(ℝ, Model S)).prod (𝓘(ℝ, M n 𝕜))) (𝓘(ℝ, M n 𝕜 × M n 𝕜)) ⊤ (pointLift S) :=
  contMDiff_of_orbitChart_rep S fun X₀ => by
    obtain ⟨hLh, hRh, hmem⟩ := chartLR_props S X₀
    have hliftF := (liftP S).contDiff.comp (contDiff_matMul (contDiff_matMul
      (contDiff_matConjTranspose.comp (hLh.comp contDiff_fst)) contDiff_snd)
      (contDiff_matConjTranspose.comp (hRh.comp contDiff_fst)))
    exact ⟨_, (contDiff_matMul (contDiff_matMul (hLh.comp contDiff_fst)
        (((ContinuousLinearMap.fst ℝ _ _).comp (HorizSub S).subtypeL).contDiff.comp hliftF))
        (contDiff_matConjTranspose.comp (hLh.comp contDiff_fst))).prodMk
      (contDiff_matMul (contDiff_matMul (contDiff_matConjTranspose.comp (hRh.comp contDiff_fst))
        (((ContinuousLinearMap.snd ℝ _ _).comp (HorizSub S).subtypeL).contDiff.comp hliftF))
        (hRh.comp contDiff_fst)),
      fun ⟨h, Z⟩ => (pointLift_eq_of_rep S _ Z (hmem h).1 (hmem h).2.1 (hmem h).2.2).symm⟩

def ambientRet (p : Orbit S × M n 𝕜) : Orbit S :=
  ⟨cayAct (pointLift S p) p.1.1, cayAct_mem_orbitSet S (pointLift_mem_gSub S p) p.1.2⟩

def tanProj (X : Orbit S) (Z : M n 𝕜) : Model S :=
  liftP S ((rep S X).1.1ᴴ * Z * (rep S X).2.1ᴴ)

lemma ambientRet_val_eq (X : Orbit S) (Z : M n 𝕜) :
    (ambientRet S (X, Z)).1 = (rep S X).1.1 * cayAct (tanProj S X Z).1 S.P * (rep S X).2.1 := by
  let L := (rep S X).1.1; let R := (rep S X).2.1; let h := tanProj S X Z
  have h1 : cay ((2 : ℝ)⁻¹ • (L * h.1.1 * Lᴴ)) = L * cay ((2 : ℝ)⁻¹ • h.1.1) * Lᴴ := by
    rw [show (2 : ℝ)⁻¹ • (L * h.1.1 * Lᴴ) = L * ((2 : ℝ)⁻¹ • h.1.1) * Lᴴ by simp]
    exact cay_conj (rep S X).1.2.2 (((LieAlg 𝕜 S.s₂).smul_mem (2 : ℝ)⁻¹ h.2.1.1).2)
  have h2 : cay ((2 : ℝ)⁻¹ • (Rᴴ * h.1.2 * R)) = Rᴴ * cay ((2 : ℝ)⁻¹ • h.1.2) * R := by
    rw [show (2 : ℝ)⁻¹ • (Rᴴ * h.1.2 * R) = Rᴴ * ((2 : ℝ)⁻¹ • h.1.2) * Rᴴᴴ by simp]
    simpa using cay_conj (rep S X).2.2.2.conjTranspose (((LieAlg 𝕜 S.s₁).smul_mem (2 : ℝ)⁻¹ h.2.1.2).2)
  change cay ((2 : ℝ)⁻¹ • (L * h.1.1 * Lᴴ)) * X.1 * cay ((2 : ℝ)⁻¹ • (Rᴴ * h.1.2 * R)) = _
  rw [h1, h2, ← rep_spec S X]
  calc L * cay ((2 : ℝ)⁻¹ • h.1.1) * Lᴴ * (L * S.P * R) * (Rᴴ * cay ((2 : ℝ)⁻¹ • h.1.2) * R)
      = L * cay ((2 : ℝ)⁻¹ • h.1.1) * (Lᴴ * L) * S.P * (R * Rᴴ) * cay ((2 : ℝ)⁻¹ • h.1.2) * R := by simp only [Matrix.mul_assoc]
    _ = L * cayAct h.1 S.P * R := by
          rw [(rep S X).1.2.2.1, (rep S X).2.2.2.2, Matrix.mul_one, Matrix.mul_one]; simp only [cayAct, Matrix.mul_assoc]

lemma ambientRet_zero (X : Orbit S) : ambientRet S (X, 0) = X := Subtype.ext <| by
  rw [ambientRet_val_eq, show tanProj S X 0 = 0 by simp [tanProj]]; simpa [cayAct_zero] using rep_spec S X

lemma contMDiff_ambientRet :
    ContMDiff ((𝓘(ℝ, Model S)).prod (𝓘(ℝ, M n 𝕜))) (𝓘(ℝ, Model S)) ⊤ (ambientRet S) := by
  rw [contMDiff_to_orbit_iff]; intro p
  have hv := pointLift_mem_gSub S p
  have hcay_pair : ContDiffAt ℝ ⊤ (fun q : (M n 𝕜 × M n 𝕜) × M n 𝕜 => cayAct q.1 q.2) (pointLift S p, p.1.1) :=
    contDiffAt_matMul (contDiffAt_matMul
      (contDiffAt_cayHalf ((ContinuousLinearMap.fst ℝ (M n 𝕜) (M n 𝕜)).comp
        (ContinuousLinearMap.fst ℝ (M n 𝕜 × M n 𝕜) (M n 𝕜))) hv.1.2) contDiff_snd.contDiffAt)
      (contDiffAt_cayHalf ((ContinuousLinearMap.snd ℝ (M n 𝕜) (M n 𝕜)).comp
        (ContinuousLinearMap.fst ℝ (M n 𝕜 × M n 𝕜) (M n 𝕜))) hv.2.2)
  change ContMDiffAt _ _ _ ((fun q : (M n 𝕜 × M n 𝕜) × M n 𝕜 => cayAct q.1 q.2) ∘ fun q => (pointLift S q, q.1.1)) p
  exact hcay_pair.contMDiffAt.comp p ((contMDiff_pointLift S p).prodMk_space (((contMDiff_val S).comp contMDiff_fst) p))

def bundleRet (p : TangentBundle (𝓘(ℝ, Model S)) (Orbit S)) : Orbit S :=
  ambientRet S (p.1, (tangentMap (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.1) p).2)

lemma bundleRet_val_eq (X : Orbit S) (v : Model S) :
    (bundleRet S ⟨X, v⟩).1 = (rep S X).1.1 * cayAct v.1 S.P * (rep S X).2.1 := by
  change (ambientRet S (X, mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.1) X v)).1 = _
  rw [ambientRet_val_eq, mfderiv_val_apply]
  simp only [tanProj, conj_cancel_L (rep S X).1.2.2 (rep S X).2.2.2, liftP_actLin]

lemma bundleRet_zero (X : Orbit S) : bundleRet S ⟨X, 0⟩ = X := Subtype.ext <| by
  rw [bundleRet_val_eq]; simpa [cayAct_zero] using rep_spec S X

lemma contMDiff_bundleRet :
    ContMDiff (𝓘(ℝ, Model S)).tangent (𝓘(ℝ, Model S)) ⊤ (bundleRet S) := by
  have hsnd : ContMDiff (M := ModelProd (M n 𝕜) (M n 𝕜))
      ((𝓘(ℝ, M n 𝕜)).prod (𝓘(ℝ, M n 𝕜))) (𝓘(ℝ, M n 𝕜)) ⊤ (fun q : ModelProd (M n 𝕜) (M n 𝕜) => q.2) := by
    rw [← modelWithCornersSelf_prod]; exact (ContinuousLinearMap.snd ℝ (M n 𝕜) (M n 𝕜)).contMDiff
  exact (contMDiff_ambientRet S).comp ((Bundle.contMDiff_proj (TangentSpace (𝓘(ℝ, Model S)))).prodMk
    (hsnd.comp (contMDiff_tangentBundleModelSpaceHomeomorph.comp ((contMDiff_val S).contMDiff_tangentMap le_top))))

lemma bundleRet_fiber_contMDiff (X : Orbit S) :
    ContMDiff (𝓘(ℝ, Model S)) (𝓘(ℝ, Model S)) ⊤ (fun v : Model S => bundleRet S ⟨X, v⟩) := by
  rw [contMDiff_to_orbit_iff]
  simpa [bundleRet_val_eq] using (contDiff_conj_cayAct S (rep S X).1.1 (rep S X).2.1).contMDiff

lemma mfderiv_bundleRet_zero (X : Orbit S) :
    mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, Model S)) (fun v : Model S => bundleRet S ⟨X, v⟩) 0 =
      ContinuousLinearMap.id ℝ (Model S) := by
  refine HasMFDerivAt.mfderiv ⟨(bundleRet_fiber_contMDiff S X).continuous.continuousAt, ?_⟩
  have hev : (fun v : Model S => orbitChart S X (bundleRet S ⟨X, v⟩)) =ᶠ[𝓝 (0 : Model S)] id := by
    filter_upwards [(sliceData S).hUH_open.mem_nhds (sliceData S).h0_UH] with v hv
    rw [show bundleRet S ⟨X, v⟩ = (orbitChart S X).symm v from Subtype.ext (bundleRet_val_eq S X v),
      (orbitChart S X).right_inv (by simpa [orbitChart, baseChart] using hv)]; rfl
  have hEq : (extChartAt (𝓘(ℝ, Model S)) (bundleRet S ⟨X, 0⟩) ∘
      (fun v : Model S => bundleRet S ⟨X, v⟩) ∘ (extChartAt (𝓘(ℝ, Model S)) (0 : Model S)).symm) =
      (fun v : Model S => orbitChart S X (bundleRet S ⟨X, v⟩)) :=
    funext fun _ => by simp [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.refl_coe, bundleRet_zero, chartAt_orbit]
  change HasFDerivWithinAt (extChartAt (𝓘(ℝ, Model S)) (bundleRet S ⟨X, 0⟩) ∘
      (fun v : Model S => bundleRet S ⟨X, v⟩) ∘ (extChartAt (𝓘(ℝ, Model S)) (0 : Model S)).symm) _ _ 0
  rw [hEq]
  exact (((hasFDerivAt_id (0 : Model S)).congr_of_eventuallyEq hev).hasFDerivWithinAt
    (s := range (𝓘(ℝ, Model S)))).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

lemma contMDiff_tangent_lift {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : ModelWithCorners ℝ E H) [IsManifold I ⊤ M]
    (F : M × V → M) (hF : ContMDiff (I.prod (𝓘(ℝ, V))) I ⊤ F)
    (T : ∀ x : M, V → TangentSpace I x)
    (hT : ∀ x v, (⟨F (x, 0), mfderiv (I.prod (𝓘(ℝ, V))) I F (x, 0) (0, v)⟩ : TangentBundle I M) = ⟨x, T x v⟩) :
    ContMDiff (I.prod (𝓘(ℝ, V))) I.tangent ⊤ (fun p : M × V => (⟨p.1, T p.1 p.2⟩ : TangentBundle I M)) := by
  have hp : ContMDiff (M' := ModelProd V V) (I.prod (𝓘(ℝ, V))) ((𝓘(ℝ, V)).prod (𝓘(ℝ, V))) ⊤
      (fun p : M × V => ((0, p.2) : ModelProd V V)) := by
    rw [← modelWithCornersSelf_prod]; exact contMDiff_const.prodMk_space contMDiff_snd
  exact ((hF.contMDiff_tangentMap le_top).comp <|
    (contMDiff_equivTangentBundleProd_symm (I := I) (I' := 𝓘(ℝ, V)) (M := M) (M' := V)).comp <|
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst).prodMk
        ((contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, V))).comp hp)).congr
    fun ⟨x, v⟩ => (hT x v).symm

lemma mfderiv_partial_retraction {E H M V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : ModelWithCorners ℝ E H) (F : M × V → M) (x : M)
    (hF : MDifferentiableAt (I.prod (𝓘(ℝ, V))) I F (x, 0))
    (R : E → M) (L : V →L[ℝ] E) (hR : MDifferentiableAt (𝓘(ℝ, E)) I R 0)
    (hD : mfderiv (𝓘(ℝ, E)) I R 0 = ContinuousLinearMap.id ℝ E)
    (hEq : (fun w => F (x, w)) = R ∘ L) (v : V) :
    mfderiv (I.prod (𝓘(ℝ, V))) I F (x, 0) (0, v) = L v := by
  have he : MDifferentiableAt (𝓘(ℝ, V)) (I.prod (𝓘(ℝ, V))) (fun w : V => (x, w)) 0 :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h1 : mfderiv (𝓘(ℝ, V)) I (fun w : V => F (x, w)) 0 v = mfderiv (I.prod (𝓘(ℝ, V))) I F (x, 0) (0, v) := by
    simpa only [TangentSpace, mfderiv_prod_right, ContinuousLinearMap.inr_apply, Function.comp_def] using
      mfderiv_comp_apply_of_eq (0 : V) hF he rfl v
  rw [← h1, hEq]
  simpa only [TangentSpace, ContinuousLinearMap.mfderiv_eq, hD, ContinuousLinearMap.id_apply] using
    mfderiv_comp_apply_of_eq (0 : V) hR L.mdifferentiableAt (map_zero L) v

lemma contMDiff_tanProjBundle :
    ContMDiff ((𝓘(ℝ, Model S)).prod (𝓘(ℝ, M n 𝕜))) (𝓘(ℝ, Model S)).tangent ⊤
      (fun p : Orbit S × M n 𝕜 => (⟨p.1, tanProj S p.1 p.2⟩ : TangentBundle (𝓘(ℝ, Model S)) (Orbit S))) := by
  refine contMDiff_tangent_lift (𝓘(ℝ, Model S)) (ambientRet S) (contMDiff_ambientRet S) (tanProj S) fun X Z =>
    Bundle.TotalSpace.ext (ambientRet_zero S X) (heq_of_eq ?_)
  let L : M n 𝕜 →L[ℝ] Model S := (liftP S).comp
    ({ toFun := fun W => (rep S X).1.1ᴴ * W * (rep S X).2.1ᴴ
       map_add' := fun _ _ => by simp [mul_add, add_mul]
       map_smul' := fun _ _ => by simp
       cont := (contDiff_matMul (contDiff_matMul contDiff_const contDiff_id) contDiff_const).continuous } : M n 𝕜 →L[ℝ] M n 𝕜)
  exact mfderiv_partial_retraction (𝓘(ℝ, Model S)) (ambientRet S) X
    ((contMDiff_ambientRet S).mdifferentiable (by simp) (X, 0))
    (fun v : Model S => bundleRet S ⟨X, v⟩) L
    ((bundleRet_fiber_contMDiff S X).mdifferentiable (by simp) 0) (mfderiv_bundleRet_zero S X)
    (funext fun W => Subtype.ext (by dsimp only [Function.comp_def]; rw [ambientRet_val_eq, bundleRet_val_eq]; rfl)) Z

def ambientGrad (f : M n 𝕜 → ℝ) (X : M n 𝕜) : M n 𝕜 :=
  toFMat.symm ((InnerProductSpace.toDual ℝ (FMat n 𝕜)).symm
    ((fderiv ℝ f X).comp (toFMat (n := n) (𝕜 := 𝕜)).symm.toContinuousLinearMap))

theorem sharedOrbit_geometry (S : OrbitSetup 𝕜 n)
    (S' : Set (M n 𝕜)) (D' : M n 𝕜 → M n 𝕜 → Prop) (pair' : M n 𝕜 → M n 𝕜 → ℝ)
    (hS : OrbitSet S = S') (hD : Dir S = D') (hP : frob = pair') :
    GSPalomar.EmbeddedGeometry pair' S' D' := by
  subst hS hD hP
  refine ⟨Model S, inferInstance, inferInstance, inferInstance,
    orbitChartedSpace S, orbitIsManifold S, contMDiff_val S, mfderiv_val_injective S,
    dir_iff_range_mfderiv_val S,
    ⟨pointProj S, contMDiff_pointProj S, pointProj_spec S⟩,
    ⟨bundleRet S, contMDiff_bundleRet S, bundleRet_zero S, mfderiv_bundleRet_zero S⟩, fun f hf => ?_⟩
  have hgrad_cd : ContDiff ℝ ∞ (ambientGrad f) :=
    ((toFMat (n := n) (𝕜 := 𝕜)).symm.contDiff (n := ∞)).comp <|
      ((InnerProductSpace.toDual ℝ (FMat n 𝕜)).symm.contDiff (n := ∞)).comp <|
        (((ContinuousLinearMap.compL ℝ (FMat n 𝕜) (M n 𝕜) ℝ).flip
          (toFMat (n := n) (𝕜 := 𝕜)).symm.toContinuousLinearMap).contDiff (n := ∞)).comp
          (hf.fderiv_right (m := ∞) (by simp))
  refine ⟨fun X => tanProj S X (ambientGrad f X.val),
    ((contMDiff_tanProjBundle S).of_le le_top).comp
      (contMDiff_id.prodMk (hgrad_cd.comp_contMDiff ((contMDiff_val S).of_le le_top))), fun X v => ?_⟩
  set dv : M n 𝕜 := mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.val) X v
  have hval_g : mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.val) X
      (tanProj S X (ambientGrad f X.val)) = pointProj S (X, ambientGrad f X.val) := by
    rw [mfderiv_val_apply, tanProj, actLin_liftP]; rfl
  have horth := (pointProj_spec S X (ambientGrad f X.val)).2 dv ((dir_iff_range_mfderiv_val S X _).mpr ⟨v, rfl⟩)
  have hdiff : frob (pointProj S (X, ambientGrad f X.val)) dv = frob (ambientGrad f X.val) dv := by
    rw [← inner_toFMat, ← inner_toFMat]; rw [← inner_toFMat, map_sub, inner_sub_left] at horth; linarith
  have hfrob_g : frob (ambientGrad f X.val) dv = fderiv ℝ f X.val dv := by
    rw [← inner_toFMat, ambientGrad, ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]; simp
  have hchain : HasMFDerivAt (𝓘(ℝ, Model S)) (𝓘(ℝ, ℝ)) (fun Y : Orbit S => f Y.val) X
      ((fderiv ℝ f X.val).comp (valDerivCLM S X)) :=
    ((hf.differentiable (by simp) X.val).hasFDerivAt.hasMFDerivAt).comp X (hasMFDerivAt_val S X)
  rw [hval_g, hdiff, hfrob_g, hchain.mfderiv, show dv = valDerivCLM S X v by
    change mfderiv (𝓘(ℝ, Model S)) (𝓘(ℝ, M n 𝕜)) (fun Y : Orbit S => Y.val) X v = _
    rw [(hasMFDerivAt_val S X).mfderiv]; rfl]; rfl

end OrbitGeometry

/-! ### Section 6: Real and unitary instantiations -/
section Instantiations

lemma inAlg_real_iff {n : ℕ} (s : Pat n) (A : GS.Mat n) :
    (InAlg s A ∧ IsU A) ↔ GS.GlobalGeometry.SharedOrthogonalFactor s.b s.τ A := by
  simp [InAlg, Supp, Tied, isU_real_iff, GS.GlobalGeometry.SharedOrthogonalFactor,
    GS.BlockDiagonal, GS.Supported, GS.GlobalGeometry.TiedEntries]; tauto

theorem orthogonal_shared_geometry_thm {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n) (τ₁ τ₂ : ℕ → ℕ) (P : GS.Mat n) :
    GSPalomar.EmbeddedGeometry (fun A B : GS.Mat n => ∑ i, ∑ j, A i j * B i j)
      {X | GS.GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ P X} (GSPalomar.RealDirections b₁ b₂ τ₁ τ₂) :=
  sharedOrbit_geometry ⟨⟨b₁, hb₁, hd₁, τ₁⟩, ⟨b₂, hb₂, hd₂, τ₂⟩, P⟩ _ _ _
    (by ext X; simp only [OrbitSet, inAlg_real_iff, Set.mem_ofPred_eq,
      GS.GlobalGeometry.InSharedA2Orth, GS.product2, Matrix.mul_assoc])
    (by ext X Z; simp only [Dir, GSPalomar.RealDirections]
        refine exists₂_congr fun C Ω => ?_
        have h : ∀ (s : Pat n) (A : GS.Mat n), A ∈ LieAlg ℝ s ↔
            GS.BlockDiagonal s.b A ∧ Aᵀ = -A ∧ GS.GlobalGeometry.TiedEntries s.b s.τ A := fun s A => by
          change (InAlg s A ∧ Aᴴ = -A) ↔ _
          simp [InAlg, Supp, Tied, Matrix.conjTranspose_eq_transpose_of_trivial,
            GS.BlockDiagonal, GS.Supported, GS.GlobalGeometry.TiedEntries]; tauto
        simp only [h])
    (by ext A B; simp [frob])

theorem unitary_shared_geometry_thm {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n) (τ₁ τ₂ : ℕ → ℕ) (P : GS.CMat n) :
    GSPalomar.EmbeddedGeometry (fun A B : GS.CMat n =>
      ∑ i, ∑ j, ((A i j).re * (B i j).re + (A i j).im * (B i j).im))
      {X | GS.UnitarySharing.InSharedA2Unitary b₁ b₂ τ₁ τ₂ P X} (GSPalomar.ComplexDirections b₁ b₂ τ₁ τ₂) :=
  sharedOrbit_geometry ⟨⟨b₁, hb₁, hd₁, τ₁⟩, ⟨b₂, hb₂, hd₂, τ₂⟩, P⟩ _ _ _
    (by ext X; simp only [OrbitSet, Set.mem_ofPred_eq, GS.UnitarySharing.InSharedA2Unitary,
          GS.UnitaryGeometry.product2, Matrix.mul_assoc]
        refine exists₂_congr fun L R => ?_
        have h : ∀ (s : Pat n) (A : GS.CMat n), (InAlg s A ∧ IsU A) ↔ GS.UnitarySharing.SharedUnitaryFactor s.b s.τ A :=
          fun s A => by simp [InAlg, Supp, Tied, IsU, GS.UnitarySharing.SharedUnitaryFactor,
            GS.UnitaryGeometry.CSupported, GS.Unitary, GS.UnitarySharing.TiedEntries]; tauto
        simp only [h])
    (by ext X Z; simp only [Dir, GSPalomar.ComplexDirections]
        refine exists₂_congr fun C Ω => ?_
        have h : ∀ (s : Pat n) (A : GS.CMat n), A ∈ LieAlg ℂ s ↔
            GS.UnitaryGeometry.CBlockDiagonal s.b A ∧ Aᴴ = -A ∧ GS.UnitarySharing.TiedEntries s.b s.τ A := fun s A => by
          change (InAlg s A ∧ Aᴴ = -A) ↔ _
          simp [InAlg, Supp, Tied, GS.UnitaryGeometry.CBlockDiagonal, GS.UnitaryGeometry.CSupported,
            GS.UnitarySharing.TiedEntries]; tauto
        simp only [h])
    (by ext A B; simp only [frob, RCLike.re_to_complex, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add])

end Instantiations

end GS.SharedOrbit
