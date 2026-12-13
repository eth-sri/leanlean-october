module
public import GS.Cone
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! # Real and complex axes

Squaring the unit complex direction loses exactly a sign. This gives a thin section
for the real case in every dimension at least two. -/
noncomputable section
open Set Metric
namespace GS
variable {K : Type} [RCLike K]

abbrev Axis (K : Type) [RCLike K] := {p : ℝ × K // p.1^2 + ‖p.2‖^2 = 1}

instance : InvolutiveNeg (Axis K) where
  neg v := ⟨-v.val,by simpa using v.property⟩
  neg_neg v := Subtype.ext (neg_neg v.val)

@[simp] lemma neg_val (i : Axis K) : (-i).val = -i.val := rfl

instance : CompactSpace (Axis K) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall 0 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  rintro ⟨a,b⟩ (h : a^2 + ‖b‖^2 = 1)
  simp [Prod.norm_def,abs_le]
  constructor <;> try constructor
  all_goals nlinarith [sq_nonneg ‖b‖,sq_nonneg a]

def pole : Axis K := ⟨(1,0),by simp⟩

open RCLike in
lemma phase (z : K) : ∃ u ∈ unitary K, z = u * ↑‖z‖ := by
  obtain ⟨u,h,e⟩ := exists_norm_mul_eq_self z
  exact ⟨u,by simp [Unitary.mem_iff,star_def,RCLike.conj_mul,mul_conj,h],e.symm⟩

namespace Axis

def z (i : Axis ℝ) := Complex.mk i.val.1 i.val.2

@[simp] lemma z_neg (i : Axis ℝ) : z (-i) = -z i := rfl
@[simp] lemma norm_z (i : Axis ℝ) : ‖z i‖ = 1 := by
  rw [Complex.norm_def,Complex.normSq_apply]
  simpa [z,pow_two] using congrArg Real.sqrt i.property

lemma inj : Function.Injective z := Complex.equivRealProd.symm.injective.comp Subtype.val_injective

lemma direction (x : ℂ) : ∃ i : Axis ℝ, ‖x‖ • z i = x := by
  obtain ⟨u,hu,h⟩ := phase x
  have n := congrArg Complex.re hu.1
  refine ⟨⟨(u.re,u.im),by simpa [Complex.star_def,pow_two] using n⟩,?_⟩
  rw [Complex.real_smul,mul_comm]; exact h.symm

abbrev Plane (k : ℕ) := ℂ × (Fin k → ℝ)

def circle (k : ℕ) : Thin (Axis ℝ) (Plane k) ℂ := by
  let f (i : Axis ℝ) (t : ℝ) : Plane k := (t • z i,0)
  let r (i : Axis ℝ) (v : Plane k) := ‖v‖ • (z i ^ 2)
  have cz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  have hr (i v) : ‖r i v‖ = ‖v‖ := by simp [r]
  refine ⟨fun p => r p.1 p.2,{p | p.2 = f p.1 ‖p.2‖},by unfold r; fun_prop,
    isClosed_eq continuous_snd (by unfold f; fun_prop),?_,?_,?_,?_,?_⟩
  · rintro i v j w (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [r]
  · intro i v h; simpa [h] using (hr i v).symm
  · intro y
    obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 2)
    obtain ⟨i,e⟩ := direction u
    subst y
    let v := f i ‖u^2‖
    have l : ‖v‖ = ‖u^2‖ := by simp [v,f,Prod.norm_def]
    exact ⟨i,v,congrArg (f i) l.symm,by unfold r; rw [l,norm_pow,← smul_pow,e],l⟩
  · rintro i v j w (a : v = f i ‖v‖) (b : w = f j ‖w‖) e
    have h : ‖v‖ = ‖w‖ := by rw [← hr i,← hr j w,e]
    have d : ‖w‖ = 0 ∨ i = j ∨ i = -j := by
      simpa only [r,h,← smul_sub,smul_eq_zero,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg,
        ← z_neg,inj.eq_iff] using sub_eq_zero.mpr e
    have s : f (-j) ‖w‖ = -f j ‖w‖ := by simp [f]
    grind only [Twin,norm_eq_zero]
  · refine ⟨pole,(Complex.I,0),by simp,fun t ht => ?_⟩
    simp [f,z,pole,Complex.ext_iff,ht.ne']

end Axis
end GS
