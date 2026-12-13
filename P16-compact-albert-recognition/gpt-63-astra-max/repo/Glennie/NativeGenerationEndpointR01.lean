/- The perpendicular space is invariant under multiplication by any element
of the proposed subalgebra. Its entire visible component must vanish. -/
module
public import Glennie.Native.PairReduction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace Glennie.NativeGenerationEndpointR01
open scoped Matrix InnerProductSpace
set_option maxHeartbeats 1500000

private theorem diagonal (x w : Albert) (d : IsDiagonal x)
    (a : x.d0 ≠ x.d1) (b : x.d1 ≠ x.d2) (c : x.d2 ≠ x.d0)
    (h : inner 1 w = 0) (i : inner x w = 0) (j : inner (jordan x x) w = 0) : SameDiag w 0 := by
  simp [inner_coordinates,d.1,d.2.1,d.2.2,jordan_coord,oct_coord] at h i j
  simp [SameDiag]
  grind

variable (K : Submodule ℝ Albert) (h1 : (1:Albert) ∈ K)
  (hj : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
  {x z : Albert} {n : Normal} (hx : x ∈ K) (hy : n.y ∈ K) (hz : z ∈ K)

private theorem right_mul (u w : Albert) (h : hiddenMatrix u = 0) :
    hiddenMatrix (trace u • w - (2:ℝ) • jordan u w) = hiddenMatrix w * sectorComplexMatrix u := by
  rw [map_sub,map_smul,map_smul]
  rw [hiddenMatrix_jordan,h,Response.hidden,trace_sectorComplexMatrix,
    Matrix.mul_sub, Matrix.mul_smul,Matrix.mul_one,← Complex.coe_smul]
  module

include h1 hj hx hy hz in
private theorem reduced (d : IsDiagonal x) (hp : phi x n.y z ≠ 0) : K = ⊤ := by
  rw [n.response _ _ d] at hp
  simp [sub_eq_zero,and_assoc] at hp
  obtain ⟨a,b,c,r,s,t,det⟩ := hp
  have hjp u (hu : u ∈ K) w (hw : w ∈ Kᗮ) : jordan u w ∈ Kᗮ := by
    intro p h
    change inner p (jordan u w) = 0
    rw [← inner_jordan_associative]; exact hw _ (hj _ h _ hu)
  have diag w (hw : w ∈ Kᗮ) := diagonal x w d a b c (hw _ h1) (hw _ hx) (hw _ (hj _ hx _ hx))
  have zero w (hw : w ∈ Kᗮ) := n.detects ⟨r,s,t⟩ w (diag w hw)
    (diag _ (hjp _ hy w hw)) (diag _ (hjp _ (hj _ hy _ hy) w hw))
  let A : Albert → SectorMatrix := fun w => (hiddenMatrix z)ᴴ * hiddenMatrix w
  have right u (hu : u ∈ K) (v : InComplexSector u) w (hw : w ∈ Kᗮ) :
      ∃ t ∈ Kᗮ, A t = A w * sectorComplexMatrix u := by
    refine ⟨_,Kᗮ.sub_mem (Kᗮ.smul_mem (trace u) hw)
      (Kᗮ.smul_mem (2:ℝ) (hjp _ hu w hw)),?_⟩
    unfold A
    rw [right_mul _ _ (hiddenMatrix_eq_zero u v),mul_assoc]
  have sk w (hw : w ∈ Kᗮ) : (A w)ᴴ = -A w := by
    simp [A,eq_neg_iff_add_eq_zero,gram_pair,zero _ hw,jordan_comm w z,zero _ (hjp _ hz w hw)]
  -- A is skew, as is A times the real diagonal, so A must be diagonal.
  have dg w (hw : w ∈ Kᗮ) : ∀ i j, i ≠ j → A w i j = 0 := by
    obtain ⟨u,hu,e⟩ := right x hx (diagonal_inComplex _ d) w hw
    have h := sk u hu
    rw [e,Matrix.conjTranspose_mul,sectorComplexMatrix_isHermitian x,sk w hw,
      Matrix.mul_neg,neg_inj] at h
    simp only [← Matrix.ext_iff,Fin.forall_fin_succ,Matrix.mul_apply,Fin.sum_univ_three] at h
    simp [sectorComplexMatrix,d.1,d.2.1,d.2.2,complexPart,Complex.ext_iff] at h
    simp [Fin.forall_fin_succ,Complex.ext_iff]; grind only
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine (Submodule.eq_bot_iff _).mpr fun w hw => ?_
  apply native_sector_ext
  · simp [zero _ hw]
  have ne : (hiddenMatrix z).det ≠ 0 := fun e => det (by rw [e]; rfl)
  have hu : IsUnit ((hiddenMatrix z)ᴴ) := by
    simp [Matrix.isUnit_iff_isUnit_det,Matrix.det_conjTranspose,ne]
  rw [map_zero,← hu.mul_right_inj,mul_zero]
  change A w = 0
  -- A times the second generator is also diagonal.
  obtain ⟨u,h,e⟩ := right _ hy n.sector w hw
  have k := dg u h
  rw [e] at k
  simp [Fin.forall_fin_succ,Matrix.mul_apply,Fin.sum_univ_three,
    sectorComplexMatrix,complexPart,Normal.y,octScalar,Complex.ext_iff,r,s,dg w hw] at k
  apply Matrix.ext
  simp [Fin.forall_fin_succ,Complex.ext_iff,dg w hw]
  grind only

include h1 hj in
theorem eq_top_of_phi_ne_zero (x y z : Albert) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hphi : phi x y z ≠ 0) : K = ⊤ := by
  obtain ⟨g,n,d,e⟩ := normal_pair x y
  have h := reduced (K.map g.equiv.toLinearMap) ⟨1,h1,g.map_unit⟩
    (by rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩; exact ⟨_,hj p hp q hq,g.map_jordan p q⟩)
    (x := g.equiv x) ⟨x,hx,rfl⟩ (n := n) ⟨y,hy,e⟩ (z := g.equiv z) ⟨z,hz,rfl⟩ d
    (by rw [← e,g.phi_map]; exact hphi)
  simpa using h
end Glennie.NativeGenerationEndpointR01
