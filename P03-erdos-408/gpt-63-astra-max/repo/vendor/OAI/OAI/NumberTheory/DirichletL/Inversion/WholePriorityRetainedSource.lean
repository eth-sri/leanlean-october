module

public import OAI.NumberTheory.DirichletL.Descent.WholeRetainedSource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseWholePriorityValidSource
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic InverseMoment InverseFirstPriorityParents
open InversePrioritySecondSource RayFourExpansion
variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ]
variable {Jo : ℕ}
variable (p : ι→Eis) [MaximalSpans p]
variable (hp : ∀ i,p i≠0) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

section
variable (hinj : Function.Injective <| spans p) (pool : Finset ι)
  (b : CubeCoordinates ι) (C E extra : Finset ι) (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis)

theorem priorityOuter_zero
    (selector : Finset ι→ℂ) (r : RayCharacter×RayCharacter) (core : FirstCoreIndex)
    (D : Finset ι) (hD : selector D=0) : priorityOuter p hg b negative Ψ m selector r core D=0 := by
  simp only [priorityOuter,hD,norm_zero,mul_zero,zero_mul]

def wholePriorityPoisson (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (om : ℝ→ℂ) (X t Y : ℝ) (r : RayCharacter×RayCharacter) (core : FirstCoreIndex) (D : Finset ι) : ℂ :=
  firstFreshSecondPoisson p hp hg hinj pool D b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit negative
    (if negative then r.1 else r.2) Ψ m
    (fun U=>primeMark (slots\J)
      (fun i=>lists i\(extra∪((if negative then b.rightDivisor else b.leftDivisor)∪C)∪D)) a U)
    om X (∏ i∈C,p i) (primeSubsetGenerator (spans p) E) core t Y

end

theorem parentPoisson_fixed_whole (hinj : Function.Injective <| spans p)
    (pool : Finset ι) (b : CubeCoordinates ι) (C E extra D : Finset ι)
    (old : Fin Jo→SmoothMobiusCorrection.PrimeIdeal) (negative : Bool)
    (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (om : ℝ→ℂ) (X t Y : ℝ) (r : RayCharacter×RayCharacter) (core : FirstCoreIndex) :
    parentPoisson p hp hg hinj pool negative Ψ m slots J (lists ·\extra) a om X t Y r core
      (parent p <| fixedPoint b C E old D) =
    wholePriorityPoisson p hp hg hinj pool b C E extra negative Ψ m slots J lists a om X t Y r core D := by
  have hl : residualLists p negative (lists ·\extra)
      (parent p <| fixedPoint b C E old D) =
      (fun i=>lists i\(extra∪((if negative then b.rightDivisor else b.leftDivisor)∪C)∪D)) := by
    funext i
    unfold residualLists
    rw [quotientSupport_parent p hinj]
    change (lists i\extra)\((if negative then b.rightDivisor else b.leftDivisor)∪C∪D)=_
    ext k
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  unfold parentPoisson wholePriorityPoisson
  rw [quotientSupport_parent p hinj,hl]
  rfl

end OAI.SevenEighths.InverseWholePriorityValidSource

namespace OAI.SevenEighths.InverseWholePriorityRetainedSource
open scoped Classical SchwartzMap
open ActualEisensteinCubic SecondPassArithmetic InverseMoment InverseFirstPriorityParents
open InversePrioritySecondSource InverseMomentWholePriorityParents
open InverseMomentWholePriorityPhysical RayFourExpansion InversePrincipalEnergy
variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ]
variable {Jo : ℕ} (p : ι→Eis) [MaximalSpans p]

section
variable (pool : Finset ι) (parents : Finset <| SecondParentSource ι Jo)
  (R : SecondParentSource ι Jo→Finset ι→Finset ι→ℝ)

def unifiedSource :
    Finset <| MarkedSecondSource ι Jo 0 :=
  attachedSecondFamily parents fun y=>secondExpansionPool pool
    fun G E=>secondVariableCutoff p y (R y) G E |>.erase 0

section
variable (x : MarkedSecondSource ι Jo 0)

omit [MaximalSpans p] in
theorem mem_unifiedSource :
    x∈unifiedSource p pool parents R ↔ secondParentOf x∈parents ∧
      x.second.sourceCommon⊆pool ∧ x.second.divisor⊆x.second.sourceCommon ∧
      x.second.overlap⊆pool ∧ x.second.frequency∈nonzeroChildFrequencyBall
        (actualSecondMultiplier p x) (R (secondParentOf x) x.second.sourceCommon x.second.divisor) := by
  rw [unifiedSource,mem_attachedSecondFamily,mem_secondExpansionPool]
  rfl

omit [MaximalSpans p] in
theorem unified_frequency_ne_zero
    (hx : x∈unifiedSource p pool parents R) : x.second.frequency≠0 :=
  Finset.mem_erase.mp (mem_unifiedSource p pool parents R x |>.mp hx).2.2.2.2 |>.1

end

omit [MaximalSpans p] in

theorem unified_mem_sector
    (label : SecondParentSource ι Jo→Finset ι→SecondExpansionData ι→κ)
    (x : MarkedSecondSource ι Jo 0) (hx : x∈unifiedSource p pool parents R) :
    x∈retainedPool p pool parents R label (x.second.sourceCommon\x.second.divisor)
      (label (secondParentOf x) (x.second.sourceCommon\x.second.divisor) x.second) := by
  obtain ⟨hy,hz⟩ := mem_attachedSecondFamily _ _ x |>.mp hx
  apply mem_retainedPool p _ _ _ _ _ _ x |>.mpr
  exact ⟨hy,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩

end

section
variable [Fintype κ] (pool : Finset ι) (parents : Finset <| SecondParentSource ι Jo)
  (R : SecondParentSource ι Jo→Finset ι→Finset ι→ℝ)
  (label : SecondParentSource ι Jo→Finset ι→SecondExpansionData ι→κ)
  (w : SecondParentSource ι Jo→ℂ) (H : MarkedSecondSource ι Jo 0→ℂ)

omit [MaximalSpans p] in

theorem sectors_sum :
    (∑ residual∈pool.powerset,∑ j : κ,∑ x∈retainedPool p pool parents R label residual j,H x)=
      ∑ x∈unifiedSource p pool parents R,H x := by
  simp only [retainedPool,unifiedSource,sum_attachedSecondFamily]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_comm]
  simp_rw [sum_secondDyadicSector]
  exact sum_secondExpansionSector pool _ _

omit [MaximalSpans p] in

theorem parent_retained_sum :
    (∑ y∈parents,w y*(∑ residual∈pool.powerset,∑ j : κ,
      ∑ x∈secondDyadicSector pool (secondVariableCutoff p y <| R y) residual (label y) j |>.image
        <| attachSecondExpansion y,H x)) =
      ∑ x∈unifiedSource p pool parents R,w (secondParentOf x)*H x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext residual; rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,retained_sum]
  apply sectors_sum

end

section
variable (hp : ∀ i,p i≠0) (hinj : Function.Injective <| spans p)
  (extra : CubeCoordinates ι→Finset ι) (source : Finset <| Source ι Jo)
  (hs : ∀ x∈source,SourceValid p x) (he : ∀ x∈source,extra x.cube⊆x.cube.support)
  (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
  (R : SecondParentSource ι (Jo+(J.card+J.card))→Finset ι→Finset ι→ℝ)
include hs he

include hp in
theorem unified_conditions :
    ActualSecondSourceConditions p <| unifiedSource p pool
      (wholeAssignedParents p (fun x=>extra x.cube) source negative J lists) R := by
  apply whole_assigned_family_conditions p hp (fun x=>extra x.cube) source hs he negative J lists
  intro y hy x hx
  exact mem_secondExpansionPool _ _ x |>.mp hx |>.2.1

include hinj in
theorem unified_deleted_support
    (x : MarkedSecondSource ι (Jo+(J.card+J.card)) 0)
    (hx : x∈unifiedSource p pool (wholeAssignedParents p (fun x=>extra x.cube)
      source negative J lists) R) :
    ∀ i∈InverseMomentWholeRetainedSource.deleted p extra negative x,
      i∈x.cube.support∪x.firstCommon ∨ (⟮p i⟯:EisIdeal)∣x.quotient := InverseMomentWholeRetainedSource.retained_deleted_support p hinj extra source hs he
    negative J lists pool R (fun _ _ _=>()) _ () x
    <| unified_mem_sector p pool _ R (fun _ _ _=>()) x hx

end

omit [DecidableEq σ] [MaximalSpans p] in

theorem deleted_lists (extra : CubeCoordinates ι→Finset ι) (negative : Bool)
    (lists : σ→Finset ι) (x : MarkedSecondSource ι Jo 0) :
    residualLists p negative (lists ·\extra x.cube) (secondParentOf x)=
      fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x := by
  funext i
  ext k
  simp only [residualLists,InverseMomentWholeRetainedSource.deleted,Finset.mem_sdiff,Finset.mem_union]
  tauto

section
variable (hp : ∀ i,p i≠0)

def wholeRow
    (hcop : CoprimeSpans p)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι) (negative : Bool)
    (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (V : ℝ→ℂ) (X Y : ℝ) (ray : SecondRayIndex) (x : MarkedSecondSource ι Jo 0) : ℂ :=
  retainedRow p hp hcop hg pool negative Ψ m slots J (fun i=>lists i\extra x.cube) a V X Y ray x

theorem wholeRow_eq
    (hcop : CoprimeSpans p)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι) (negative : Bool)
    (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (V : ℝ→ℂ) (X Y : ℝ) (ray : SecondRayIndex) (x : MarkedSecondSource ι Jo 0) :
    wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a V X Y ray x =
      actualSecondSignedWeight p hp hcop hg Ψ
        (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
      actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
        (slots\J) (slots\J)
        (lists ·\InverseMomentWholeRetainedSource.deleted p extra negative x)
        (lists ·\InverseMomentWholeRetainedSource.deleted p extra negative x)
        a a V V rowMajorant Y X := by
  unfold wholeRow retainedRow
  rw [deleted_lists]

end

theorem whole_retained_sum [Fintype κ] (hp : ∀ i,p i≠0)
    (hcop : CoprimeSpans p)
    (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι)
    (parents : Finset <| SecondParentSource ι Jo) (w : SecondParentSource ι Jo→ℂ)
    (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ)
    (lists : σ→Finset ι) (a : σ→ι→ℂ) (V : ℝ→ℂ) (X Y : ℝ)
    (R : SecondParentSource ι Jo→Finset ι→Finset ι→ℝ)
    (label : SecondParentSource ι Jo→Finset ι→SecondExpansionData ι→κ) :
    (∑ y∈parents,w y*(∑ ray : SecondRayIndex,∑ residual∈pool.powerset,∑ j : κ,
      (Y:ℂ)*secondRayCoefficient ray *
        ∑ x∈secondDyadicSector pool (secondVariableCutoff p y <| R y) residual (label y) j |>.image
          <| attachSecondExpansion y,
          retainedRow p hp hcop hg pool negative Ψ m slots J (lists ·\extra y.cube)
            a V X Y ray x)) =
    ∑ ray : SecondRayIndex,(Y:ℂ)*secondRayCoefficient ray *
      ∑ x∈unifiedSource p pool parents R,w (secondParentOf x)*
        wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a V X Y ray x := by
  have hrow (y : SecondParentSource ι Jo) (ray : SecondRayIndex) (residual : Finset ι) (j : κ) :
      (∑ x∈secondDyadicSector pool (secondVariableCutoff p y <| R y) residual (label y) j |>.image
          <| attachSecondExpansion y,
          retainedRow p hp hcop hg pool negative Ψ m slots J (lists ·\extra y.cube)
            a V X Y ray x) =
      ∑ x∈secondDyadicSector pool (secondVariableCutoff p y <| R y) residual (label y) j |>.image
          <| attachSecondExpansion y,
          wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a V X Y ray x := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    rfl
  simp_rw [hrow,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ray hray
  simp_rw [←Finset.mul_sum]
  simp_rw [mul_left_comm _ <| (Y:ℂ)*secondRayCoefficient ray,←Finset.mul_sum]
  congr 1
  apply parent_retained_sum

def coefficientBound : ℝ := 512*(32*512)
theorem coefficientBound_pos : 0<coefficientBound := by norm_num [coefficientBound]

variable (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem priorityOuter_norm (b : CubeCoordinates ι) (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis)
    (selector : Finset ι→ℂ) (r : RayCharacter×RayCharacter) (core : FirstCoreIndex) (D : Finset ι)
    (hselector : ‖selector D‖≤1) (hΨ : ‖Ψ <| ∏ i∈D,p i‖≤1) :
    ‖(priorityOuter p hg b negative Ψ m selector r core D:ℂ)‖≤coefficientBound := by
  have hr :=
    Finset.single_le_sum (fun j _=>norm_nonneg <| crossCoeff r.1 j) (Finset.mem_univ r.2) |>.trans
      <| Finset.single_le_sum (fun j _=>Finset.sum_nonneg fun k _=>norm_nonneg <| crossCoeff j k)
        (Finset.mem_univ r.1) |>.trans crossCoeff_sum_norm_le
  have hc :=
    Finset.single_le_sum (fun c _=>norm_nonneg <| firstCoreOuter p hg b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit negative Ψ m D c)
      (Finset.mem_univ core) |>.trans
      <| firstCoreOuter_mass p hg b.support _ b.leftBit b.rightBit negative Ψ m D hΨ
  rw [Complex.norm_real,Real.norm_of_nonneg <| by unfold priorityOuter; positivity]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) hselector |>.trans hr) hc
    (norm_nonneg _) <| by norm_num

theorem fullPhysical_unified [Fintype κ] (hp : ∀ i,p i≠0)
    (hcop : CoprimeSpans p)
    (hinj : Function.Injective <| spans p)
    (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι)
    (parents : Finset <| SecondParentSource ι Jo) (w : SecondParentSource ι Jo→ℂ)
    (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ)
    (lists : σ→Finset ι) (a : σ→ι→ℂ) (V : 𝒮ℂ) (X Y : ℝ)
    (r : RayCharacter×RayCharacter) (core : FirstCoreIndex)
    (R : Finset ι→Finset ι→ℝ) (label : Finset ι→SecondExpansionData ι→κ) :
    let Ψ₀ := firstCoreTwist negative (if negative then r.1 else r.2) Ψ core
    let H := fun y : SecondParentSource ι Jo=>markedRadial p (slots\J)
      (residualLists p negative (lists ·\extra y.cube) y) a ∅ V X
    let K := fun y : SecondParentSource ι Jo=>secondVariableCutoff p y R
    (∑ y∈parents,w y*fullPhysical p hp hcop hg hinj extra pool negative Ψ m slots J lists a
      V X Y r core R label y) =
      (∑ y∈parents,w y*truncatedSecondZero p hg pool Ψ₀ (secondParentPuncture p m y)
        (secondParentLabel p y) (secondParentDivisor p y) (H y) rowMajorant Y (K y)) +
      (∑ ray : SecondRayIndex,(Y:ℂ)*secondRayCoefficient ray *
        ∑ x∈unifiedSource p pool parents fun _=>R,w (secondParentOf x)*
          wholeRow p hp hcop hg extra pool negative Ψ₀ m slots J lists a V X Y ray x) +
      (∑ y∈parents,w y*secondSourceTail p hp hg hinj pool Ψ₀ (secondParentPuncture p m y)
        (secondParentLabel p y) (secondParentDivisor p y) (H y) rowMajorant Y (K y)) := by
  intro Ψ₀ H K
  simp only [fullPhysical,mul_add,Finset.sum_add_distrib]
  rw [whole_retained_sum p hp hcop hg extra pool parents w negative Ψ₀ m slots J lists a
    V X Y (fun _=>R) fun _=>label]

end OAI.SevenEighths.InverseWholePriorityRetainedSource
