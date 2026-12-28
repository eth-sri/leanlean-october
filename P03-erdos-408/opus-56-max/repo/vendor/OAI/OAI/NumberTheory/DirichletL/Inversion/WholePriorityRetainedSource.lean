module

public import OAI.NumberTheory.DirichletL.Inversion.WholePriorityValidSource

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseWholePriorityRetainedSource

open ActualEisensteinCubic SecondPassArithmetic InverseMoment InverseInitialArithmetic InverseFirstPriorityParents InversePrioritySecondSource InverseMomentWholePriorityParents InverseMomentWholePriorityPhysical RayFourExpansion InversePrincipalEnergy

local notation "O" => ActualEisensteinCubic.O

variable {ι σ κ : Type*} [DecidableEq ι] [DecidableEq σ] [DecidableEq κ]

variable {Jo : ℕ} (p : ι→O) [∀ i,(Ideal.span {p i}).IsMaximal]

section
variable (pool : Finset ι) (parents : Finset (SecondParentSource ι Jo)) (R : SecondParentSource ι Jo→Finset ι→Finset ι→ℝ)

def unifiedSource  :=
  attachedSecondFamily parents (fun y=>secondExpansionPool pool
    (fun G E=>(secondVariableCutoff p y (R y) G E).erase 0))

section
variable (x : MarkedSecondSource ι Jo 0)

omit [∀ i,(Ideal.span {p i}).IsMaximal] in
theorem mem_unifiedSource :
    x∈unifiedSource p pool parents R ↔ secondParentOf x∈parents ∧
      x.second.sourceCommon⊆pool ∧ x.second.divisor⊆x.second.sourceCommon ∧
      x.second.overlap⊆pool ∧ x.second.frequency∈nonzeroChildFrequencyBall
        (actualSecondMultiplier p x) (R (secondParentOf x) x.second.sourceCommon x.second.divisor) := by
  rw [unifiedSource,mem_attachedSecondFamily,mem_secondExpansionPool]
  rfl

omit [∀ i,(Ideal.span {p i}).IsMaximal] in
theorem unified_frequency_ne_zero
    (hx : x∈unifiedSource p pool parents R) : x.second.frequency≠0 :=
  (Finset.mem_erase.mp ((mem_unifiedSource p pool parents R x).mp hx).2.2.2.2).1

end

end

theorem unified_conditions (hp : ∀ i,p i≠0)
    (extra : CubeCoordinates ι→Finset ι) (source : Finset (Source ι Jo))
    (hs : ∀ x∈source,SourceValid p x) (he : ∀ x∈source,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists) (pool : Finset ι)
    (R) :
    ActualSecondSourceConditions p (unifiedSource p pool
      (wholeAssignedParents p (fun x=>extra x.cube) source negative J lists) R) := by
  apply whole_assigned_family_conditions p hp (fun x=>extra x.cube) source hs he negative J lists
  intro y hy x hx
  exact ((mem_secondExpansionPool _ _ x).mp hx).2.1

theorem unified_deleted_support
    (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (extra : CubeCoordinates ι→Finset ι) (source : Finset (Source ι Jo))
    (hs : ∀ x∈source,SourceValid p x) (he : ∀ x∈source,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists) (pool : Finset ι)
    (R)
    (x : MarkedSecondSource ι (Jo+(J.card+J.card)) 0)
    (hx : x∈unifiedSource p pool (wholeAssignedParents p (fun x=>extra x.cube)
      source negative J lists) R) :
    ∀ i∈InverseMomentWholeRetainedSource.deleted p extra negative x,
      i∈x.cube.support∪x.firstCommon ∨ Ideal.span {p i} ∣x.quotient := by
          obtain ⟨s,hs₀,q,hq,he⟩ := (mem_wholeAssignedParents p (fun x=>extra x.cube) source negative J lists _).mp (((mem_retainedPool p pool _ R (fun _ _ _=>()) (x.second.sourceCommon \ x.second.divisor) () x).mp (by
              obtain ⟨hy,hz⟩ := (mem_attachedSecondFamily _ _ x).mp hx
              apply (mem_retainedPool p _ _ _ _ _ _ x).mpr
              exact ⟨hy,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,rfl⟩,rfl⟩⟩)).1)
          have hc : x.cube=s.cube := (congrArg SecondParentSource.cube he).symm
          have hC : x.firstCommon=s.firstCommon := (congrArg SecondParentSource.firstCommon he).symm
          have ht : x.quotient=sourceIdeal p s.quotientSupport := (congrArg SecondParentSource.quotient he).symm
          have hqs : quotientSupport p (secondParentOf x)=s.quotientSupport := by
            rw [←he,quotientSupport_attach p hinj]
          intro i hi
          change i∈extra x.cube∪((if negative then x.cube.rightDivisor else x.cube.leftDivisor)∪x.firstCommon ∪
            quotientSupport p (secondParentOf x)) at hi
          rw [hc,hC,hqs] at hi
          rcases Finset.mem_union.mp hi with hi|hi
          · grind
          · rcases Finset.mem_union.mp hi with hi|hi
            · left
              rw [hc,hC]
              rcases Finset.mem_union.mp hi with hi|hi
              · apply Finset.mem_union_left
                cases negative <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hi
                · exact (hs s hs₀).admissible.1 hi
                · exact (hs s hs₀).admissible.2 hi
              grind
            · right
              rw [ht]
              exact source_prime_dvd p _ i hi

omit [DecidableEq σ] [∀ i,(Ideal.span {p i}).IsMaximal] in

theorem deleted_lists (extra : CubeCoordinates ι→Finset ι) (negative : Bool)
    (lists : σ→Finset ι) (x : MarkedSecondSource ι Jo 0) :
    residualLists p negative (fun i=>lists i\extra x.cube) (secondParentOf x)=
      fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x := by
  funext i
  ext k
  simp only [residualLists,InverseMomentWholeRetainedSource.deleted,Finset.mem_sdiff,Finset.mem_union]
  tauto

section
variable (hp : ∀ i,p i≠0) (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i}) (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι) (negative : Bool) (Ψ : O→*ℂ) (m : O) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (V : ℝ→ℂ) (X Y : ℝ) (ray : SecondRayIndex) (x : MarkedSecondSource ι Jo 0)

def wholeRow  :=
  retainedRow p hp hcop hg pool negative Ψ m slots J (fun i=>lists i\extra x.cube) a V X Y ray x

theorem wholeRow_eq :
    wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a V X Y ray x =
      actualSecondSignedWeight p hp hcop hg Ψ
        (m*ConcretePrimeRowBridge.idealGenerator x.quotient) ray x *
      actualSecondProfileRow p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
        (slots\J) (slots\J)
        (fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x)
        (fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x)
        a a V V rowMajorant Y X := by
  unfold wholeRow retainedRow
  rw [deleted_lists]

end

def coefficientBound : ℝ := 512*(32*512)

theorem coefficientBound_pos : 0<coefficientBound := by norm_num [coefficientBound]

variable (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem priorityOuter_norm (b) (negative) (Ψ) (m)
    (selector) (r) (core) (D)
    (hselector : ‖selector D‖≤1) (hΨ : ‖Ψ (∏ i∈D,p i)‖≤1) :
    ‖(priorityOuter p hg b negative Ψ m selector r core D:ℂ)‖≤coefficientBound := by
  rw [Complex.norm_real,Real.norm_of_nonneg (by unfold priorityOuter; positivity)]
  unfold priorityOuter coefficientBound
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hselector).trans ((Finset.single_le_sum (fun j _=>norm_nonneg (crossCoeff r.1 j)) (Finset.mem_univ r.2)).trans
        ((Finset.single_le_sum (fun j _=>Finset.sum_nonneg (fun k _=>norm_nonneg (crossCoeff j k)))
          (Finset.mem_univ r.1)).trans crossCoeff_sum_norm_le))) ((Finset.single_le_sum (fun c _=>norm_nonneg (firstCoreOuter p hg b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit negative Ψ m D c))
        (Finset.mem_univ core)).trans
        (firstCoreOuter_mass p hg b.support _ b.leftBit b.rightBit negative Ψ m D hΨ))
    (norm_nonneg _) (by norm_num)

theorem fullPhysical_unified [Fintype κ] (hp : ∀ i,p i≠0)
    (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι)
    (parents : Finset (SecondParentSource ι Jo)) (w : SecondParentSource ι Jo→ℂ)
    (negative : Bool) (Ψ : O→*ℂ) (m : O) (slots J : Finset σ)
    (lists : σ→Finset ι) (a : σ→ι→ℂ) (V : 𝓢(ℝ,ℂ)) (X Y : ℝ)
    (r : RayCharacter×RayCharacter) (core : FirstCoreIndex)
    (R : Finset ι→Finset ι→ℝ) (label : Finset ι→SecondExpansionData ι→κ) :
    let Ψ₀ := firstCoreTwist negative (if negative then r.1 else r.2) Ψ core
    let H := fun y : SecondParentSource ι Jo=>markedRadial p (slots\J)
      (residualLists p negative (fun i=>lists i\extra y.cube) y) a ∅ V X
    let K := fun y : SecondParentSource ι Jo=>secondVariableCutoff p y R
    ∑ y∈parents,w y*fullPhysical p hp hcop hg hinj extra pool negative Ψ m slots J lists a
      V X Y r core R label y =
      ∑ y∈parents,w y*truncatedSecondZero p hg pool Ψ₀ (secondParentPuncture p m y)
        (secondParentLabel p y) (secondParentDivisor p y) (H y) rowMajorant Y (K y) +
      ∑ ray : SecondRayIndex,(Y:ℂ)*secondRayCoefficient ray *
        ∑ x∈unifiedSource p pool parents (fun _=>R),w (secondParentOf x)*
          wholeRow p hp hcop hg extra pool negative Ψ₀ m slots J lists a V X Y ray x +
      ∑ y∈parents,w y*secondSourceTail p hp hg hinj pool Ψ₀ (secondParentPuncture p m y)
        (secondParentLabel p y) (secondParentDivisor p y) (H y) rowMajorant Y (K y) := by
  intro Ψ₀ H K
  simp only [fullPhysical,mul_add,Finset.sum_add_distrib]
  rw [show ∑ y∈parents,w y* ∑ ray : SecondRayIndex,∑ residual∈pool.powerset,∑ j : κ, (Y:ℂ)*secondRayCoefficient ray * ∑ x∈(secondDyadicSector pool (secondVariableCutoff p y ((fun x => R) y)) residual ((fun x => label) y) j).image (attachSecondExpansion y), retainedRow p hp hcop hg pool negative Ψ₀ m slots J (fun i=>lists i\extra y.cube) a V X Y ray x = ∑ ray : SecondRayIndex,(Y:ℂ)*secondRayCoefficient ray * ∑ x∈unifiedSource p pool parents (fun x => R),w (secondParentOf x)* wholeRow p hp hcop hg extra pool negative Ψ₀ m slots J lists a V X Y ray x by
      have hrow (y : SecondParentSource ι Jo) (ray : SecondRayIndex) (residual : Finset ι) (j : κ) :
          ∑ x∈(secondDyadicSector pool (secondVariableCutoff p y ((fun x => R) y)) residual ((fun x => label) y) j).image
              (attachSecondExpansion y),
              retainedRow p hp hcop hg pool negative Ψ₀ m slots J (fun i=>lists i\extra y.cube)
                a V X Y ray x =
          ∑ x∈(secondDyadicSector pool (secondVariableCutoff p y ((fun x => R) y)) residual ((fun x => label) y) j).image
              (attachSecondExpansion y),
              wholeRow p hp hcop hg extra pool negative Ψ₀ m slots J lists a V X Y ray x := by
        apply Finset.sum_congr rfl
        intro x hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        rfl
      simp_rw [hrow,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ray hray
      simp_rw [←Finset.mul_sum]
      simp_rw [mul_left_comm _ (Y*secondRayCoefficient ray),←Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext residual; rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum,retained_sum]
      simp only [retainedPool,unifiedSource,sum_attachedSecondFamily]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.sum_comm]
      simp_rw [sum_secondDyadicSector]
      exact sum_secondExpansionSector pool _ _]
