module

public import OAI.NumberTheory.DirichletL.Inversion.SecondUniformCutoff
public import OAI.NumberTheory.DirichletL.Descent.ActualChildStateTriples
public import OAI.NumberTheory.DirichletL.Descent.GlobalPrioritySource

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates

section
open scoped Classical
open InverseMoment InverseFirstPriorityParents InverseMomentWholePriorityParents
open InverseWholePriorityRetainedSource InverseInitialArithmetic ActualEisensteinCubic
open FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}
variable (p : ι→Eis) [MaximalSpans p]

section
variable (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo) (negative : Bool)
  (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι) (cutoff : Finset ι→Finset ι→ℝ)

def retainedSource : Finset <| MarkedSecondSource ι (Jo+(J.card+J.card)) 0 :=
  unifiedSource p pool (wholeAssignedParents p (fun x=>extra x.cube) original negative J lists) fun _=>cutoff

variable (x : MarkedSecondSource ι (Jo+(J.card+J.card)) 0)
  (hx : x∈retainedSource p extra original negative J lists pool cutoff)
include hx

lemma original_parent_witness :
    ∃y∈original,forgetAppended (Jo:=Jo) (secondParentOf x)=parent p y := by
  obtain ⟨y,hy,q,hq,he⟩ := mem_wholeAssignedParents p (fun x=>extra x.cube) original negative J lists _ |>.mp (mem_unifiedSource p pool _ (fun _=>cutoff) x |>.mp hx).1
  exact ⟨y,hy,by simpa using congrArg (forgetAppended (Jo:=Jo)) he.symm⟩

lemma original_coordinates :
    ∃y∈original,x.cube=y.cube ∧ x.firstCommon=y.firstCommon ∧
      x.firstDivisor=y.firstDivisor ∧ x.quotient=sourceIdeal p y.quotientSupport ∧
      (∀i:Fin Jo,x.oldAssigned (Fin.castAdd (J.card+J.card) i)=y.oldAssigned i) := by
  obtain ⟨y,hy,he⟩ := original_parent_witness p extra original negative J lists pool cutoff x hx
  exact ⟨y,hy,congrArg SecondParentSource.cube he,congrArg SecondParentSource.firstCommon he,
    congrArg SecondParentSource.firstDivisor he,congrArg SecondParentSource.quotient he,
    fun i=>congrArg (fun z=>z.oldAssigned i) he⟩

end

variable (hp : ∀i,p i≠0) (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo)
  (hvalid : ∀x∈original,SourceValid p x) (hextra : ∀x∈original,extra x.cube⊆x.cube.support)
  (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
  (cutoff : Finset ι→Finset ι→ℝ)

include hp hvalid hextra in
lemma retained_conditions :
    ActualSecondSourceConditions p <| retainedSource p extra original negative J lists pool cutoff :=
  unified_conditions p hp extra original hvalid hextra negative J lists pool fun _=>cutoff

lemma original_numeric_gates (B A C Q JL JU D : ℝ)
    (hB₁ : ∀y∈original,‖eisEmbedding <| primeProduct p y.cube.support y.cube.leftExponent‖^2≤B)
    (hB₂ : ∀y∈original,‖eisEmbedding <| primeProduct p y.cube.support y.cube.rightExponent‖^2≤B)
    (hA : ∀y∈original,primeProductNorm p (cubeActiveSupport y.cube.support
      (fun i=>y.cube.leftExponent i+y.cube.rightExponent i) y.cube.leftBit y.cube.rightBit)≤A)
    (hC : ∀y∈original,primeProductNorm p y.firstCommon≤C)
    (hQ : ∀y∈original,primeProductNorm p y.quotientSupport≤Q)
    (hJ : ∀y∈original,JL≤‖eisEmbedding <| jLabel p y.cube.support
      (fun i=>y.cube.leftExponent i+y.cube.rightExponent i) y.cube.leftBit y.cube.rightBit‖^2 ∧
      ‖eisEmbedding <| jLabel p y.cube.support (fun i=>y.cube.leftExponent i+y.cube.rightExponent i)
        y.cube.leftBit y.cube.rightBit‖^2≤JU)
    (hD : ∀y∈original,primeProductNorm p y.firstDivisor≤D) :
    ∀x∈retainedSource p extra original negative J lists pool cutoff,
      ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤B ∧
      ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤B ∧
      primeProductNorm p (cubeActiveSupport x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit)≤A ∧ primeProductNorm p x.firstCommon≤C ∧
      𝒩 x.quotient≤Q ∧
      JL≤‖eisEmbedding <| jLabel p x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit‖^2 ∧
      ‖eisEmbedding <| jLabel p x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit‖^2≤JU ∧
      primeProductNorm p x.firstDivisor≤D := by
  intro x hx
  obtain ⟨y,hy,hb,hc,hd,hq,ho⟩ := original_coordinates p extra original negative J lists pool cutoff x hx
  rw [hb,hc,hd,hq]
  refine ⟨hB₁ y hy,hB₂ y hy,hA y hy,hC y hy,?_,hJ y hy |>.1,hJ y hy |>.2,hD y hy⟩
  simpa only [sourceIdeal,←eisEmbedding_norm_sq_eq_absNorm_span,primeProductNorm] using hQ y hy

end

section
open scoped Classical SchwartzMap
open InverseMoment InverseWholePriorityRetainedSource ActualEisensteinCubic FirstPassCubeLabels
open SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]

section
variable (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

lemma actual_profile_zero_of_geometry
    (F : Finset ι) (x : SecondProfileData ι) (slots₁ slots₂ : Finset σ)
    (lists₁ lists₂ : σ→Finset ι) (a₁ a₂ : σ→ι→ℂ)
    (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (Y X b : ℝ) (hX : 0<X)
    (hW : ∀y,W₁ y≠0 → y≤b)
    (hgeom : b*X<primeProductNorm p x.common*primeProductNorm p x.overlap) :
    actualSecondProfileRow p hp hcop hg F x slots₁ slots₂ lists₁ lists₂ a₁ a₂ W₁ W₂ Φ Y X=0 := by
  rw [actualSecondProfileRow_eq_whole]
  apply Finset.sum_eq_zero
  intro N hN
  apply Finset.sum_eq_zero
  intro M hM
  have hzero : W₁ (primeProductNorm p x.common*primeProductNorm p x.overlap*primeProductNorm p N/X)=0 := by
    by_contra hn
    have hh := div_le_iff₀ hX |>.mp <| hW _ hn
    have hlo := le_mul_of_one_le_right
      (mul_nonneg (primeProductNorm_pos p hp x.common).le (primeProductNorm_pos p hp x.overlap).le)
      <| primeProductNorm_ge_one p hp N
    linarith
  simp [secondNormProfile,secondActualNorms,hzero]

lemma wholeRow_zero_of_geometry
    {Jo : ℕ} (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι) (negative : Bool)
    (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (W : ℝ→ℂ) (X Y b : ℝ) (hX : 0<X) (hW : ∀y,W y≠0 → y≤b)
    (ray : SecondRayIndex) (x : MarkedSecondSource ι Jo 0)
    (hgeom : b*X<primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap) :
    wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a W X Y ray x=0 := by
  rw [wholeRow_eq]
  rw [actual_profile_zero_of_geometry p hp hcop hg pool (secondInheritedProfile p x Ψ m ray)
    (slots\J) (slots\J) (fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x)
    (fun i=>lists i\InverseMomentWholeRetainedSource.deleted p extra negative x) a a W W rowMajorant Y X b hX hW hgeom,mul_zero]

end

section
variable {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn) (b X : ℝ)

omit hp [MaximalSpans p] in
def geometrySource :
    Finset <| MarkedSecondSource ι Jo Jn :=
  source.filter fun x=>primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*X

omit hp [MaximalSpans p] in
omit [DecidableEq ι] in
lemma geometrySource_subset :
    geometrySource p source b X⊆source := Finset.filter_subset _ _

omit hp [MaximalSpans p] in
omit [DecidableEq ι] in
lemma geometrySource_gate :
    ∀x∈geometrySource p source b X,
      primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*X :=
  fun _x hx=>Finset.mem_filter.mp hx |>.2

end

lemma original_retained_geometry_sum
    (hcop : CoprimeSpans p)
    (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
    {Jo : ℕ} (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι)
    (source : Finset <| MarkedSecondSource ι Jo 0) (w : MarkedSecondSource ι Jo 0→ℂ)
    (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ)
    (lists : σ→Finset ι) (a : σ→ι→ℂ) (W : ℝ→ℂ) (X Y b : ℝ)
    (hX : 0<X) (hW : ∀y,W y≠0 → y≤b) (ray : SecondRayIndex) :
    (∑x∈source,w x*wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a W X Y ray x)=
    ∑x∈geometrySource p source b X,w x*wholeRow p hp hcop hg extra pool negative Ψ m slots J lists a W X Y ray x := by
  rw [geometrySource,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  split_ifs with hg₀
  · rfl
  · rw [wholeRow_zero_of_geometry p hp hcop hg extra pool negative Ψ m slots J lists a W X Y b hX hW
      ray x <| lt_of_not_ge hg₀,mul_zero]

end
open scoped Classical
open InverseMoment InverseFirstPriorityParents InverseWholePriorityRetainedSource
open InverseSecondUniformCutoff ActualEisensteinCubic SecondPassArithmetic
open InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}
variable (p : ι→Eis) [MaximalSpans p]

section
variable (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo) (negative : Bool)
  (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι) (cutoff : Finset ι→Finset ι→ℝ) (b X : ℝ)

def supportedRetainedSource : Finset <| MarkedSecondSource ι (Jo+(J.card+J.card)) 0 :=
  geometrySource p (retainedSource p extra original negative J lists pool cutoff) b X

lemma supported_subset :
    supportedRetainedSource p extra original negative J lists pool cutoff b X⊆
      retainedSource p extra original negative J lists pool cutoff := geometrySource_subset p _ b X

end

lemma supported_conditions (hp : ∀i,p i≠0)
    (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo)
    (hvalid : ∀x∈original,SourceValid p x) (hextra : ∀x∈original,extra x.cube⊆x.cube.support)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
    (cutoff : Finset ι→Finset ι→ℝ) (b X : ℝ) :
    ActualSecondSourceConditions p <| supportedRetainedSource p extra original negative J lists pool cutoff b X :=
  ActualSecondSourceConditions.mono p (retained_conditions p hp extra original hvalid hextra negative J lists pool cutoff)
    <| supported_subset p extra original negative J lists pool cutoff b X

section
variable (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo) (negative : Bool)
  (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)

lemma supported_frequency_ne_zero (cutoff : Finset ι→Finset ι→ℝ) (b X : ℝ) :
    ∀x∈supportedRetainedSource p extra original negative J lists pool cutoff b X,x.second.frequency≠0 := fun x hx => unified_frequency_ne_zero p pool _ (fun _=>cutoff) x
    <| supported_subset p extra original negative J lists pool cutoff b X hx

lemma supported_uniform_frequency_gate (Z delta eta L Y tau b X : ℝ) :
    ∀x∈supportedRetainedSource p extra original negative J lists pool
      (fun G E=>uniformSecondRadius p Z delta eta G E L Y <| Z^tau) b X,
      x.second.frequency∈nonzeroChildFrequencyBall (actualSecondMultiplier p x)
        (uniformSecondRadius p Z delta eta x.second.sourceCommon x.second.divisor L Y <| Z^tau) := fun x hx => mem_unifiedSource p pool _ _ x |>.mp
    (supported_subset p extra original negative J lists pool _ b X hx) |>.2.2.2.2

end

theorem supported_cell_row_gates (hp : ∀i,p i≠0)
    (extra : CubeCoordinates ι→Finset ι) (original : Finset <| Source ι Jo)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (pool : Finset ι)
    (Z M r ell V delta A B j t eta tau L b X : ℝ)
    (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta) (hL0 : 0≤L)
    (hL : L≤Z^(r-A-B-t+4*eta)) :
    let source := supportedRetainedSource p extra original negative J lists pool
      (fun G E=>uniformSecondRadius p Z delta eta G E L
        (Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau)) <| Z^tau) b X
    (∀x∈source,x.second.frequency∈nonzeroChildFrequencyBall (actualSecondMultiplier p x)
      (actualCellRowRadius Z M ell A t V j eta <| index p x)) ∧
    (∀d∈keys p source,0≤actualCellRowExponent Z M ell A t V j eta d) := by
  intro source
  have hgates := actual_cell_uniform_source_gates p hp source Z M r ell V delta A B j t eta tau L
    hZ heta hbin hL0 hL <| supported_uniform_frequency_gate p extra original negative J lists pool Z delta eta L _ tau b X
  refine ⟨?_,actual_cell_radius_nonnegative_on_keys p source Z M ell A t V j eta hZ hgates⟩
  intro x hx
  exact hgates (index p x) x <| Finset.mem_filter.mpr ⟨hx,rfl⟩

end OAI.SevenEighths.InverseMomentGlobalRetainedGates
