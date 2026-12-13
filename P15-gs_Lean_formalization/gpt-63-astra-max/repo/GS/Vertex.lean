module
public import GS.Spin

@[expose] public section

/-! # Two-row rank-one matrices -/
noncomputable section
open Matrix Filter Set
open scoped Topology
namespace GS
open Axis
variable {d e k : ℕ}

abbrev Rect (d : ℕ) := Matrix (Fin 2) (Fin d) ℝ

def outer (i : Axis ℝ) (v : Fin d → ℝ) : Rect d :=
  vecMulVec ![i.val.1,i.val.2] v

lemma outer_fib {i j : Axis ℝ} {v w : Fin d → ℝ} : outer i v = outer j w ↔ Twin i v j w := by
  rw [← lines]
  simp only [outer,← Matrix.ext_iff,Fin.forall_fin_two,vecMulVec_apply]
  simp [H,mul_comm,forall_and]; tauto

lemma outer_surj {A : Rect d} (h : A.rank ≤ 1) : ∃ i v, A = outer i v := by
  obtain ⟨L,R,rfl⟩ := (factor (ι := Fin 1) A).mp (by simpa using h)
  let z := Complex.mk (L 0 0) (L 1 0)
  obtain ⟨i,e⟩ := direction z
  have h : L 0 0 = ‖z‖ * i.val.1 := by simpa [z,Axis.z] using congrArg Complex.re e.symm
  have k : L 1 0 = ‖z‖ * i.val.2 := by simpa [z,Axis.z] using congrArg Complex.im e.symm
  refine ⟨i,‖z‖ • R 0,?_⟩
  ext r s; simp only [outer,vecMulVec_apply]; fin_cases r <;> simp [mul_apply,h,k] <;> ring

lemma cone (l : Plane k ≃L[ℝ] (Fin d → ℝ)) (e : ℕ) :
    ¬EuclideanAtSubset {p : (Fin e → ℝ) × Rect d | p.2.rank ≤ 1} (0, 0) := by
  let F (p : Axis ℝ × Plane k × (Fin e → ℝ)) := (p.2.2,outer p.1 (l p.2.1))
  have c : Continuous F := by
    refine continuous_snd.snd.prodMk (continuous_pi fun i => continuous_pi fun j => ?_)
    fin_cases i <;> simp [outer] <;> fun_prop
  refine And.right (singular (circle k) F ?_ (Eventually.of_forall fun _ _ =>
    ⟨c.continuousAt,rank_vecMulVec_le _ _⟩) (Eventually.of_forall ?_) ?_)
  · intro i; ext <;> simp only [F,outer,vecMulVec_apply] <;> simp
  · rintro ⟨⟨v,a⟩,⟨w,b⟩⟩ i j
    simp only [F, Prod.mk.injEq, outer_fib,Twin,← map_neg l, map_eq_zero_iff l l.injective, l.injective.eq_iff]
  · intro U hu
    let r (p : (Fin e → ℝ) × Rect d) (i : Axis ℝ) :=
      (l.symm fun j => i.val.1 * p.2 0 j + i.val.2 * p.2 1 j,p.1)
    have he : ∀ᶠ p in 𝓝 (0,0), ∀ i ∈ univ, r p i ∈ U := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro i _
      have h : Continuous (Function.uncurry r) := by unfold Function.uncurry r; fun_prop
      exact h.tendsto' ((0,0),i) 0 (by simp [Function.uncurry,r,← Pi.zero_def]) hu
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hr
    obtain ⟨i,v,h⟩ := outer_surj hr
    refine ⟨(i,l.symm v,p.1),⟨trivial,?_⟩,Prod.ext rfl (by simp [F,h])⟩
    convert hp i trivial using 1
    simp only [r,h]
    congr 2
    funext j
    have hi : i.val.1^2 + i.val.2^2 = 1 := by simpa using i.property
    simp [outer]; linear_combination -(v j)*hi
end GS
