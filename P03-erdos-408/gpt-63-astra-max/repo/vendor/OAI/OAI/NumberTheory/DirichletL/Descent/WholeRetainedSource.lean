module

public import OAI.NumberTheory.DirichletL.Descent.WholePriorityParents
public import OAI.NumberTheory.DirichletL.Inversion.PrioritySecondSource
public import OAI.NumberTheory.DirichletL.Descent.SecondDeletedModeEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentWholePriorityPhysical
open scoped Classical SchwartzMap
open ActualEisensteinCubic SecondPassArithmetic InverseMoment InverseInitialArithmetic
open InverseFirstPriorityParents InverseMomentWholePriorityParents InversePrioritySecondSource
open InversePrincipalEnergy InverseSecondPrincipalCaller RayFourExpansion
variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ] [Fintype κ]
variable {Jo : ℕ} (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

def fullPhysical (hinj : Function.Injective <| spans p)
    (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι)
    (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis)
    (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (V : 𝒮ℂ) (X Y : ℝ) (r : RayCharacter×RayCharacter) (core : FirstCoreIndex)
    (R : Finset ι→Finset ι→ℝ) (label : Finset ι→SecondExpansionData ι→κ)
    (y : SecondParentSource ι Jo) : ℂ :=
  let Ψ₀ := firstCoreTwist negative (if negative then r.1 else r.2) Ψ core
  let ll := fun i=>lists i\extra y.cube
  let H := markedRadial p (slots\J) (residualLists p negative ll y) a ∅ V X
  let K := secondVariableCutoff p y R
  truncatedSecondZero p hg pool Ψ₀ (secondParentPuncture p m y)
      (secondParentLabel p y) (secondParentDivisor p y) H rowMajorant Y K +
    (∑ ray : SecondRayIndex,∑ residual∈pool.powerset,∑ j : κ,
      (Y:ℂ)*secondRayCoefficient ray *
        ∑ x∈secondDyadicSector pool K residual label j |>.image <| attachSecondExpansion y,
          retainedRow p hp hcop hg pool negative Ψ₀ m slots J ll a V X Y ray x) +
    secondSourceTail p hp hg hinj pool Ψ₀ (secondParentPuncture p m y)
      (secondParentLabel p y) (secondParentDivisor p y) H rowMajorant Y K

variable (hinj : Function.Injective <| spans p)
  (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
  (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (extra : CubeCoordinates ι→Finset ι)
  (pool : Finset ι) (source : Finset <| Source ι Jo) (w : Source ι Jo→ℂ) (negative : Bool)
  (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (om : 𝒮ℂ)
  (lo hi : ℝ) (hlo : 0<lo) (hs : Function.support om⊆Set.Icc lo hi) (X t Y : ℝ) (hX : 0<X)
  (hY : 0<Y) (r : RayCharacter×RayCharacter) (core : FirstCoreIndex) (R : Finset ι→Finset ι→ℝ)
  (label : Finset ι→SecondExpansionData ι→κ)
include hc hpr hX hY

theorem whole_parent_full
    (y : SecondParentSource ι Jo) (hq : y.quotient=sourceIdeal p (quotientSupport p y)) :
    parentPoisson p hp hg hinj pool negative Ψ m slots J
      (lists ·\extra y.cube) a om X t Y r core y =
    fullPhysical p hp hcop hg hinj extra pool negative Ψ m slots J lists a
      (principalWindow om lo hi hlo hs negative t) X Y r core R label y :=
  parentPoisson_full p hp hcop hg hinj hc hpr y pool hq negative Ψ m slots J
    (lists ·\extra y.cube) a om lo hi hlo hs X t Y hX hY r core R label

theorem whole_signed_source_full :
    (∑ x∈source,w x*(‖primeMark J lists a
      <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
      parentPoisson p hp hg hinj pool negative Ψ m slots J
        (lists ·\extra x.cube) a om X t Y r core (parent p x)) =
    ∑ y∈wholeAssignedParents p (fun x=>extra x.cube) source negative J lists,
      coefficient p J a w y *
        fullPhysical p hp hcop hg hinj extra pool negative Ψ m slots J lists a
          (principalWindow om lo hi hlo hs negative t) X Y r core R label y := by
  have he := wholePaired_parent_sq_sum p (fun x=>extra x.cube) hinj source negative J lists a w
    (fun y=>parentPoisson p hp hg hinj pool negative Ψ m slots J
      (lists ·\extra y.cube) a om X t Y r core y)
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro y hy
  obtain ⟨x,hx,q,hq,rfl⟩ :=
    mem_wholeAssignedParents p (fun x=>extra x.cube) source negative J lists y |>.mp hy
  rw [forget_attach]
  apply congrArg (coefficient p J a w (attach p J (x,q))* ·)
  exact whole_parent_full p hp hcop hg hinj hc hpr extra pool negative Ψ m slots J lists a
    om lo hi hlo hs X t Y hX hY r core R label (attach p J (x,q)) <| by
      rw [quotientSupport_attach p hinj];rfl

end OAI.SevenEighths.InverseMomentWholePriorityPhysical

namespace OAI.SevenEighths.InverseMomentWholeRetainedSource
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic InverseMoment InverseInitialArithmetic
open InverseFirstPriorityParents InversePrioritySecondSource InverseMomentWholePriorityParents
variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ]
variable {Jo : ℕ} (p : ι→Eis) [MaximalSpans p]

def deleted (extra : CubeCoordinates ι→Finset ι) (negative : Bool)
    (x : MarkedSecondSource ι Jo 0) : Finset ι :=
  extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon∪
    quotientSupport p (secondParentOf x))

theorem retained_deleted_support
    (hinj : Function.Injective <| spans p)
    (extra : CubeCoordinates ι→Finset ι)
    (source : Finset <| Source ι Jo) (hs : ∀ x∈source,SourceValid p x)
    (hextra : ∀ x∈source,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
    (R : SecondParentSource ι (Jo+(J.card+J.card))→Finset ι→Finset ι→ℝ)
    (label : SecondParentSource ι (Jo+(J.card+J.card))→Finset ι→SecondExpansionData ι→κ)
    (residual : Finset ι) (j : κ) (x : MarkedSecondSource ι (Jo+(J.card+J.card)) 0)
    (hx : x∈retainedPool p pool (wholeAssignedParents p (fun x=>extra x.cube) source negative J lists)
      R label residual j) :
    ∀ i∈deleted p extra negative x,i∈x.cube.support∪x.firstCommon ∨ (⟮p i⟯:EisIdeal)∣x.quotient := by
  have hy := mem_retainedPool p pool _ R label residual j x |>.mp hx |>.1
  obtain ⟨s,hs₀,q,hq,he⟩ := mem_wholeAssignedParents p (fun x=>extra x.cube) source negative J lists _ |>.mp hy
  have hc : x.cube=s.cube := congrArg SecondParentSource.cube he |>.symm
  have hC : x.firstCommon=s.firstCommon := congrArg SecondParentSource.firstCommon he |>.symm
  have ht : x.quotient=sourceIdeal p s.quotientSupport := congrArg SecondParentSource.quotient he |>.symm
  have hqs : quotientSupport p (secondParentOf x)=s.quotientSupport := by
    rw [←he,quotientSupport_attach p hinj]
  intro i hi
  change i∈extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon∪
    quotientSupport p (secondParentOf x)) at hi
  rw [hc,hC,hqs] at hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact Or.inl <| Finset.mem_union_left _ <| hc.symm ▸ hextra s hs₀ hi
  · rcases Finset.mem_union.mp hi with hi|hi
    · left
      rw [hc,hC]
      rcases Finset.mem_union.mp hi with hi|hi
      · apply Finset.mem_union_left
        cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi
        · exact hs s hs₀ |>.admissible.1 hi
        · exact hs s hs₀ |>.admissible.2 hi
      · exact Finset.mem_union_right _ hi
    · right
      rw [ht]
      exact source_prime_dvd p _ i hi

theorem whole_coefficient_norm
    (hinj : Function.Injective <| spans p)
    (extra : Source ι Jo→Finset ι) (source : Finset <| Source ι Jo)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι)
    (a : σ→ι→ℂ) (w : Source ι Jo→ℂ) (B : ℝ)
    (ha : ∀ i∈J,∀ k∈lists i,‖a i k‖≤1) (hw : ∀ x∈source,‖w x‖≤B)
    (y : SecondParentSource ι <| Jo+(J.card+J.card))
    (hy : y∈wholeAssignedParents p extra source negative J lists) :
    ‖coefficient p J a w y‖≤B := by
  obtain ⟨x,hx,q,hq,rfl⟩ := mem_wholeAssignedParents p extra source negative J lists y |>.mp hy
  rw [coefficient_attach p hinj,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pairedSlotWeight_norm_le_one J J lists lists a a
    _ q hq ha ha) |>.trans <| hw x hx

end OAI.SevenEighths.InverseMomentWholeRetainedSource
