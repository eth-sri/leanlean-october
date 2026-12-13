module

public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityZeroPhysical
public import OAI.NumberTheory.DirichletL.Descent.GlobalPriorityTailPhysical

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical SchwartzMap ContDiff
open SecondPassArithmetic InverseWholePriorityRetainedSource RayFourExpansion
variable {ι σ:Type} [DecidableEq ι] [DecidableEq σ]

def globalPriorityRetainedAggregate
    (p:ι→Eis)[MaximalSpans p]
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (hp:∀i,p i≠0)(hcop:CoprimeSpans p)
    {Jo:ℕ}(extra:CubeCoordinates ι→Finset ι)(pool:Finset ι)
    (original:Finset <| InverseFirstPriorityParents.Source ι Jo)(w:InverseFirstPriorityParents.Source ι Jo→ℂ)
    (negative:Bool)(Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (V:𝒮ℂ)(X Y:ℝ)(R:Finset ι→Finset ι→ℝ):ℝ:=
  32*512*(2:ℝ)^slots.card*∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
    ‖∑z:SecondRayIndex,(Y:ℂ)*secondRayCoefficient z*
      ∑x∈unifiedSource p pool (InverseMomentWholePriorityParents.wholeAssignedParents p (fun x=>extra x.cube) original negative J lists) fun _=>R,
        globalPriorityWeight p hg negative Ψ m ray core w J a x*
        wholeRow p hp hcop hg extra pool negative (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
          m slots J lists a V X Y z x‖

end

section
open scoped Classical SchwartzMap
open SecondPassArithmetic InverseFirstPriorityParents InverseMomentWholePriorityParents
open InverseWholePriorityRetainedSource RayFourExpansion InversePrioritySecondSource
open InverseSecondPrincipalCaller
variable {ι σ:Type*} [DecidableEq ι] [DecidableEq σ] {Jo:ℕ}
variable (p:ι→Eis) [MaximalSpans p]
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem global_priority_slice_full_tail
    (hp:∀i,p i≠0) (hcop:CoprimeSpans p)
    (hinj:Function.Injective <| spans p)
    (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (extra:CubeCoordinates ι→Finset ι) (pool:Finset ι)
    (original:Finset <| Source ι Jo) (w:Source ι Jo→ℂ) (negative:Bool) (Ψ:Eis→*ℂ) (m:Eis)
    (ray:RayCharacter×RayCharacter) (core:FirstCoreIndex)
    (slots assigned:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ)
    (om:𝒮ℂ) (lo hi:ℝ) (hlo:0<lo) (hs:Function.support om⊆Set.Icc lo hi)
    (X t Y:ℝ) (hX:0<X) (hY:0<Y) (R:Finset ι→Finset ι→ℝ):
    let V:=principalWindow om lo hi hlo hs negative t
    let Ψ₀:=firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core
    let parents:=wholeAssignedParents p (fun x=>extra x.cube) original negative assigned lists
    let source:=unifiedSource p pool parents fun _=>R
    ‖∑x∈original,globalPriorityOuter p hg negative Ψ m ray core w x*
      (‖primeMark assigned lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
      parentPoisson p hp hg hinj pool negative Ψ m slots assigned (lists ·\extra x.cube) a om X t Y ray core (parent p x)‖≤
    (∑x∈original,‖globalPriorityOuter p hg negative Ψ m ray core w x‖*
      ‖primeMark assigned lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2*
      ‖priorityZeroParent p hg extra pool negative Ψ₀ m slots assigned lists a V X Y R <| parent p x‖)+
    ‖∑z:SecondRayIndex,(Y:ℂ)*secondRayCoefficient z * ∑x∈source,
      globalPriorityWeight p hg negative Ψ m ray core w assigned a x *
        wholeRow p hp hcop hg extra pool negative Ψ₀ m slots assigned lists a V X Y z x‖+
    ‖∑x∈original,globalPriorityOuter p hg negative Ψ m ray core w x*
      (‖primeMark assigned lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
      priorityTailParent p hg hp hinj extra pool negative Ψ₀ m slots assigned lists a V X Y R (parent p x)‖ := by
  intro V Ψ₀ parents source
  rw [global_priority_signed_branches p hg hp hcop hinj hc hpr extra pool original w negative
    Ψ m ray core slots assigned lists a om lo hi hlo hs X t Y hX hY R]
  have hn (H:Source ι Jo→ℂ):
      ‖∑x∈original,globalPriorityOuter p hg negative Ψ m ray core w x*
        (‖primeMark assigned lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*H x‖≤
      ∑x∈original,‖globalPriorityOuter p hg negative Ψ m ray core w x‖*
        ‖primeMark assigned lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2*‖H x‖:=by
    apply norm_sum_le _ _ |>.trans
    apply Finset.sum_le_sum
    intro x hx
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg <| sq_nonneg _]
  exact norm_add_le _ _ |>.trans <| add_le_add (norm_add_le _ _ |>.trans <| add_le_add (hn _) <| le_refl _) <| le_refl _

end
open scoped Classical SchwartzMap
open ActualEisensteinCubic SecondPassArithmetic RayFourExpansion InverseSecondPrincipalCaller
open InversePrioritySecondSource InverseFirstPriorityParents InverseMomentWholePriorityParents
open InverseMomentGlobalPriorityTail
variable {ι σ:Type}[DecidableEq ι][DecidableEq σ]{Jo:ℕ}
variable (p:ι→Eis)[MaximalSpans p](hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (hp:∀i,p i≠0)

section
variable (hinj:Function.Injective <| spans p) (extra:CubeCoordinates ι→Finset ι)
  (pool:Finset ι) (original:Finset <| Source ι Jo) (w:Source ι Jo→ℂ) (negative:Bool) (Ψ:Eis→*ℂ)
  (m:Eis) (slots:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ)

def globalPriorityOriginalEnergy (om:ℝ→ℂ)(X t Y:ℝ):ℝ:=
  32*512*(2:ℝ)^slots.card*∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
    (∑x∈original,globalPriorityOuter p hg negative Ψ m ray core w x*
      (‖primeMark J lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
      parentPoisson p hp hg hinj pool negative Ψ m slots J (fun i=>lists i\extra x.cube)
        a om X t Y ray core (parent p x)).re

def globalPriorityTailAggregate (V:𝒮ℂ)(X Y:ℝ)(R:Finset ι→Finset ι→ℝ):ℝ:=
  32*512*(2:ℝ)^slots.card*∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
    ‖∑y∈wholeAssignedParents p (fun x=>extra x.cube) original negative J lists,
      coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) y*
      priorityTailParent p hg hp hinj extra pool negative
        (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
        m slots J lists a V X Y R y‖

end

theorem global_priority_three_branches (hcop:CoprimeSpans p)
    (hinj:Function.Injective <| spans p)
    (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)(hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (extra:CubeCoordinates ι→Finset ι)(pool:Finset ι)(original:Finset <| Source ι Jo)(w:Source ι Jo→ℂ)
    (negative:Bool)(Ψ:Eis→*ℂ)(m:Eis)(slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)
    (om:𝒮ℂ)(lo hi:ℝ)(hlo:0<lo)(hs:Function.support om⊆Set.Icc lo hi)
    (X t Y:ℝ)(hX:0<X)(hY:0<Y)(R:Finset ι→Finset ι→ℝ):
    let V:=principalWindow om lo hi hlo hs negative t;
    globalPriorityOriginalEnergy p hg hp hinj extra pool original w negative Ψ m slots lists a om X t Y≤
      globalPriorityZeroAggregate p hg extra pool original w negative Ψ m slots lists a V X Y R+
      globalPriorityRetainedAggregate p hg hp hcop extra pool original w negative Ψ m slots lists a V X Y R+
      globalPriorityTailAggregate p hg hp hinj extra pool original w negative Ψ m slots lists a V X Y R:=by
  dsimp only
  unfold globalPriorityOriginalEnergy globalPriorityZeroAggregate globalPriorityRetainedAggregate globalPriorityTailAggregate
  rw [←mul_add,←mul_add]
  simp only [←Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  apply Finset.sum_le_sum
  intro ray hray
  apply Finset.sum_le_sum
  intro core hcore
  apply Finset.sum_le_sum
  intro J hJ
  have hb:=global_priority_slice_full_tail p hg hp hcop hinj hc hpr extra pool original w negative Ψ m
    ray core slots J lists a om lo hi hlo hs X t Y hX hY R
  rw [original_paired_tail p hg hp hinj]
  exact Complex.re_le_norm _ |>.trans hb

end OAI.SevenEighths.InverseMoment
