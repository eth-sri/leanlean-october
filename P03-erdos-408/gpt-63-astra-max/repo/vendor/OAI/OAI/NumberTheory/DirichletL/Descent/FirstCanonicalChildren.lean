module

public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesCaps
public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesRank
public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicCell
public import OAI.NumberTheory.DirichletL.Descent.ActualDepthBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates
open scoped Classical
open InverseMoment InverseSecondSourceBlocks ActualEisensteinCubic

variable {ι : Type*} [DecidableEq ι] (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  {Jo Jn : ℕ} (source : Finset <| MarkedSecondSource ι Jo Jn)
  (hk : ∀x∈source,x.second.frequency≠0)
include hp hk

theorem source_cell_exponent_cap (Z Lcap : ℝ) (hZ : 1<Z)
    (hnorm : ∀x∈source,∀i,outerNorms p x i≤Z^Lcap)
    (d : BlockIndex) (hd : d∈keys p source) (i : Fin 4) :
    secondCellExponent Z d i≤Lcap := by
  obtain ⟨x,hx⟩ := mem_keys_iff p source d |>.mp hd
  have hs : scales d i≤outerNorms p x i := by
    simpa only [one_mul,scales] using le_div_iff₀ (dyadScale_pos _) |>.mp (cell_ratios p hp source hk d x hx i).1
  apply Real.rpow_le_rpow_left_iff hZ |>.mp
  rw [second_cell_scale_rpow Z d i hZ]
  exact hs.trans <| hnorm x (cell_subset p source d hx) i

theorem source_cell_mass_gate
    (Z Lcap ell Ractive j t eta eps pi : ℝ) (hZ : 1<Z) (hj : 0≤j) (heps : 0≤eps)
    (hnorm : ∀x∈source,∀i,outerNorms p x i≤Z^Lcap)
    (hbudget : eps*(ell+Ractive/2+t+Lcap+11*eta/2)≤pi) :
    ∀d∈keys p source,eps*(secondCount ell Ractive j t
      (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)≤pi := by
  intro d hd
  have hg := source_cell_exponent_cap p hp source hk Z Lcap hZ hnorm d hd 0
  have htheta := secondCellExponent_nonneg Z d 1 hZ
  apply le_trans (mul_le_mul_of_nonneg_left (show
    secondCount ell Ractive j t (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2≤
      ell+Ractive/2+t+Lcap+11*eta/2 by unfold secondCount; linarith) heps) hbudget

end OAI.SevenEighths.InverseMomentGlobalRetainedGates

namespace OAI.SevenEighths.InverseMomentFirstLabelCell

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseMomentFirstChildWindows
open InverseFirstPriorityParents InverseFirstGlobalParents InverseMomentGlobalRetainedGates
open InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]

section
variable (negative : Bool) (c : CubeCoordinates ι)

def extra : Finset ι :=
  if negative then c.rightExponent.support else c.leftExponent.support

lemma extra_subset : extra negative c⊆c.support := by
  cases negative
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

end

lemma dyadic_exponent_nonneg (Z : ℝ) (hZ : 1<Z) (n : ℕ) :
    0≤InverseFirstGlobalCaps.dyadicExponent Z n :=
  Real.logb_nonneg hZ <| by exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) (l j : ℕ)

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma label_parent_valid :
    ∀y∈InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k l j,SourceValid p y := by
  intro y hy
  obtain ⟨o,ho,D,hD,hs,rfl⟩ := InverseFirstGlobalCaps.mem_parentCell p pool Q (fun _ _=>1) k l y |>.mp
    (Finset.mem_filter.mp hy).1
  exact original_fill_valid p pool Q o (Finset.mem_filter.mp ho).1 D

variable (Z ell eta : ℝ) (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta)
  (hQ : ∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
include hZ heta hbin hQ

include hp in
omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem label_parent_bounds :
    ∀y∈InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k l j,
      ‖eisEmbedding <| primeProduct p y.cube.support y.cube.leftExponent‖^2≤Z^(ell+eta) ∧
      ‖eisEmbedding <| primeProduct p y.cube.support y.cube.rightExponent‖^2≤Z^(ell+eta) ∧
      primeProductNorm p (cubeActiveSupport y.cube.support
        (fun i=>y.cube.leftExponent i+y.cube.rightExponent i) y.cube.leftBit y.cube.rightBit)
        ≤Z^(InverseFirstGlobalCaps.dyadicExponent Z (k 4)+eta) ∧
      primeProductNorm p y.firstCommon≤Z^(InverseFirstGlobalCaps.dyadicExponent Z (k 2)+eta) ∧
      primeProductNorm p y.quotientSupport≤Z^(InverseFirstGlobalCaps.dyadicExponent Z l+eta) ∧
      Z^(InverseFirstGlobalCaps.dyadicExponent Z j-eta)≤InverseFirstGlobalCaps.jNorm p (toOriginal y) ∧
      InverseFirstGlobalCaps.jNorm p (toOriginal y)≤Z^(InverseFirstGlobalCaps.dyadicExponent Z j+eta) ∧
      primeProductNorm p y.firstDivisor≤Z^(InverseFirstGlobalCaps.dyadicExponent Z (k 3)+eta) := by
  intro y hy
  have hparent := Finset.mem_filter.mp hy |>.1
  have hc := InverseFirstGlobalCaps.parentCell_cube_bounds p pool Q (fun _ _=>1) k l Z ell eta hQ y hparent
  have hn := InverseFirstGlobalCaps.parentCell_norm_bounds p hp pool Q (fun _ _=>1) k l Z eta hZ hbin y hparent
  have hi := InverseFirstGlobalCaps.parentCell_ideal_bounds p hp pool Q (fun _ _=>1) k l Z eta hZ hbin y hparent
  have hj := InverseFirstGlobalCaps.labelParentCell_bounds p hp pool Q (fun _ _=>1) k l j Z eta hZ hbin y hy
  refine ⟨hc.1,hc.2,?_,hi.1.2,?_,?_,hj.2.2,?_⟩
  · simpa only [InverseFirstGlobalCaps.sourceIdeal_norm] using hi.2.2.2
  · linarith
  · exact Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith) |>.trans hj.2.1
  · simpa only [InverseFirstGlobalCaps.sourceIdeal_norm] using hi.2.1.2

include hp in

theorem retained_label_numeric
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (cutoff : Finset ι→Finset ι→ℝ) (b X : ℝ) :
    let source := supportedRetainedSource p (extra negative)
      (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k l j) negative J lists pool cutoff b X
    ∀x∈source,
      ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤Z^(ell+eta) ∧
      ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤Z^(ell+eta) ∧
      primeProductNorm p (cubeActiveSupport x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit)
        ≤Z^(InverseFirstGlobalCaps.dyadicExponent Z (k 4)+eta) ∧
      primeProductNorm p x.firstCommon≤Z^(InverseFirstGlobalCaps.dyadicExponent Z (k 2)+eta) ∧
      𝒩 x.quotient≤Z^(InverseFirstGlobalCaps.dyadicExponent Z l+eta) ∧
      Z^(InverseFirstGlobalCaps.dyadicExponent Z j-eta)≤
        ‖eisEmbedding <| jLabel p x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i)
          x.cube.leftBit x.cube.rightBit‖^2 ∧
      ‖eisEmbedding <| jLabel p x.cube.support (fun i=>x.cube.leftExponent i+x.cube.rightExponent i)
        x.cube.leftBit x.cube.rightBit‖^2≤Z^(InverseFirstGlobalCaps.dyadicExponent Z j+eta) ∧
      primeProductNorm p x.firstDivisor≤Z^(InverseFirstGlobalCaps.dyadicExponent Z (k 3)+eta) := by
  intro source x hx
  have h := label_parent_bounds p hp pool Q k l j Z ell eta hZ heta hbin hQ
  exact original_numeric_gates p (extra negative) _ negative J lists pool cutoff _ _ _ _ _ _ _
    (fun y hy=>h y hy |>.1) (fun y hy=>h y hy |>.2.1) (fun y hy=>h y hy |>.2.2.1)
    (fun y hy=>h y hy |>.2.2.2.1) (fun y hy=>h y hy |>.2.2.2.2.1)
    (fun y hy=>⟨h y hy |>.2.2.2.2.2.1,h y hy |>.2.2.2.2.2.2.1⟩)
    (fun y hy=>h y hy |>.2.2.2.2.2.2.2) x <| supported_subset p _ _ negative J lists pool cutoff b X hx

end

section
open scoped Classical
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels InverseMomentFirstChildWindows
open InverseMomentGlobalRetainedGates InverseSecondSourceBlocks InverseSecondUniformCutoff
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

abbrev exponent := InverseFirstGlobalCaps.dyadicExponent

def columnA (Z : ℝ) (k : SourceIndex) (negative : Bool) : ℝ :=
  exponent Z <| k <| if negative then 0 else 1

def columnScale (Z r : ℝ) (k : SourceIndex) (l : ℕ) (negative : Bool) : ℝ :=
  Z^(r-columnA Z k negative-exponent Z (k 2)-exponent Z l)

section
variable (p : ι→Eis)

def secondCutoff (Z M r ell V eta tau window : ℝ) (k : SourceIndex) (l j : ℕ)
    (negative : Bool) (G E : Finset ι) : ℝ :=
  uniformSecondRadius p Z (exponent Z <| k 3) eta G E
    (columnScale Z r k l negative*Real.exp window) (firstCellRadius Z M r ell V eta tau k j) <| Z^tau

def source [MaximalSpans p]
    (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) (l j : ℕ)
    (negative : Bool) (J : Finset σ) (lists : σ→Finset ι) (Z M r ell V eta tau window b : ℝ) :=
  supportedRetainedSource p (extra negative)
    (InverseFirstGlobalCaps.labelParentCell p pool Q (fun _ _=>1) k l j)
    negative J lists pool (secondCutoff p Z M r ell V eta tau window k l j negative)
    b <| columnScale Z r k l negative

end
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) (l j : ℕ) (negative : Bool)
  (J : Finset σ) (lists : σ→Finset ι)

section
variable (Z M r ell V eta tau window b : ℝ)

include hp in
theorem source_valid :
    ActualSecondSourceConditions p <| source p pool Q k l j negative J lists Z M r ell V eta tau window b :=
  supported_conditions p hp _ _ (label_parent_valid p pool Q k l j) (fun y _hy=>extra_subset negative y.cube)
    negative J lists pool _ b _

lemma source_frequency_ne_zero :
    ∀x∈source p pool Q k l j negative J lists Z M r ell V eta tau window b,x.second.frequency≠0 :=
  supported_frequency_ne_zero p _ _ negative J lists pool _ b _

lemma source_geometry :
    ∀x∈source p pool Q k l j negative J lists Z M r ell V eta tau window b,
      primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*columnScale Z r k l negative :=
  geometrySource_gate p _ b _

include hp in
theorem source_row_gates
    (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta) (hwindow : Real.exp window≤Z^(4*eta)) :
    let S := source p pool Q k l j negative J lists Z M r ell V eta tau window b
    (∀x∈S,x.second.frequency∈nonzeroChildFrequencyBall (actualSecondMultiplier p x)
      (actualCellRowRadius Z M ell (columnA Z k negative) (exponent Z l) V (exponent Z j) eta <| index p x)) ∧
    (∀d∈keys p S,0≤actualCellRowExponent Z M ell (columnA Z k negative) (exponent Z l) V (exponent Z j) eta d) := by
  intro S
  have hz := zero_lt_one.trans hZ
  exact supported_cell_row_gates p hp _ _ negative J lists pool Z M r ell V (exponent Z <| k 3)
    (columnA Z k negative) (exponent Z <| k 2) (exponent Z j) (exponent Z l) eta tau
    (columnScale Z r k l negative*Real.exp window) b (columnScale Z r k l negative)
    hZ heta hbin (by unfold columnScale;positivity) <| by
      unfold columnScale
      rw [Real.rpow_add hz]
      exact mul_le_mul_of_nonneg_left hwindow <| Real.rpow_nonneg hz.le _

end

include hp in
theorem source_outer_caps (Z M r ell V eta tau window b Lcol LY Lcap : ℝ)
    (hZ : 1<Z)
    (hcol : columnScale Z r k l negative*Real.exp window≤Z^Lcol)
    (hYi : (firstCellRadius Z M r ell V eta tau k j)⁻¹≤Z^LY)
    (hgeom : b*columnScale Z r k l negative≤Z^Lcap)
    (hphysical : exponent Z (k 3)+eta+2*Lcol+tau+LY≤Lcap) :
    ∀x∈source p pool Q k l j negative J lists Z M r ell V eta tau window b,
      ∀i,outerNorms p x i≤Z^Lcap := supported_outer_caps p hp _ _ negative J lists pool Z (exponent Z <| k 3) eta
    (columnScale Z r k l negative*Real.exp window) (firstCellRadius Z M r ell V eta tau k j)
    tau b (columnScale Z r k l negative) Lcol LY Lcap hZ.le
    (by unfold columnScale;positivity) (by exact Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _)
    hcol hYi hgeom hphysical

end
open scoped Classical
open InverseMoment ActualEisensteinCubic FirstPassCubeLabels InverseMomentFirstChildWindows
open InverseMomentGlobalRetainedGates InverseSecondSourceBlocks
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]

section
variable (hpr : ∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool : Finset ι)
  (Q : Finset (ι→₀ℕ)) (k : SourceIndex) (l j : ℕ) (negative : Bool) (J : Finset σ)
  (lists : σ→Finset ι) (Z M r ell V eta tau window b : ℝ) (m : Eis) (hm : m≠0) (Qwidth z c : ℝ)
  (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta) (hV : 0≤V)
  (hparent : CanonicalMargins (r+3*ell+V) M Qwidth z c)
  (hpuncture : 𝒩 (⟮m⟯:EisIdeal).radical≤Z^Qwidth)
  (hQ : ∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))
include hZ heta hbin hQ

include hp in
theorem source_labels :
    let S := source p pool Q k l j negative J lists Z M r ell V eta tau window b
    (∀d,∀x∈cell p S d,(actualSecondChild p 1 1 x).2.1∈actualCellLabels p S d) ∧
    (∀d,∀I∈actualCellLabels p S d |>.filter Squarefree,
      Squarefree I ∧ I≠0 ∧ 𝒩 I≤
        Z^actualCellLabelExponent Z (exponent Z <| k 2) (exponent Z j) eta d) := by
  intro S
  have hb := label_parent_bounds p hp pool Q k l j Z ell eta hZ heta hbin hQ
  exact supported_label_gates p hp _ _ negative J lists pool _ b (columnScale Z r k l negative)
    Z (exponent Z <| k 2) (exponent Z j) eta hZ hbin
    (fun y hy=>hb y hy |>.2.2.2.1) fun y hy=>hb y hy |>.2.2.2.2.2.2.1

include hpr hm hV hparent hpuncture in
include hp in
theorem source_child_margins :
    let S := source p pool Q k l j negative J lists Z M r ell V eta tau window b
    ∀d,∀γ∈actualSecondTriples p 1 1 <| cell p S d,
      actualSecondInheritedRadicalPuncture m γ≠0 ∧ 0≤actualSecondPunctureWidth Z m γ ∧
      ‖eisEmbedding <| actualSecondInheritedRadicalPuncture m γ‖^2=Z^actualSecondPunctureWidth Z m γ ∧
      CanonicalMargins (actualCellTotalExponent Z (columnScale Z r k l negative)
        (exponent Z <| k 2) (exponent Z j) eta d)
        (childM M ell (columnA Z k negative) (exponent Z l) (secondCellExponent Z d 0)
          (secondCellExponent Z d 1) V (exponent Z j) eta)
        (actualSecondPunctureWidth Z m γ) z (c-7*eta) := by
  intro S
  have hb := label_parent_bounds p hp pool Q k l j Z ell eta hZ heta hbin hQ
  exact supported_child_margins p hp hpr _ _ (label_parent_valid p pool Q k l j)
    (fun y hy=>extra_subset negative y.cube) negative J lists pool _ b m hm
    Z r ell V M Qwidth z c (columnA Z k negative) (exponent Z <| k 2) (exponent Z l) (exponent Z j) eta
    hZ hparent (dyadic_exponent_nonneg Z hZ _) (dyadic_exponent_nonneg Z hZ _) hV
    (dyadic_exponent_nonneg Z hZ _) heta hbin hpuncture
    (fun y hy=>hb y hy |>.1) (fun y hy=>hb y hy |>.2.1) fun y hy=>hb y hy |>.2.2.2.2.1

end

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (k : SourceIndex) (l j : ℕ) (negative : Bool)
  (J : Finset σ) (lists : σ→Finset ι)

include hp in
theorem source_row_decrease (Z M r ell V eta tau window b short : ℝ)
    (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta)
    (hterminal : short≤ell+V) (hsmall : eta≤short/16)
    (hQ : ∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta)) :
    let S := source p pool Q k l j negative J lists Z M r ell V eta tau window b
    ∀d∈keys p S,actualCellRowExponent Z M ell (columnA Z k negative)
      (exponent Z l) V (exponent Z j) eta d+3*short/2≤M := by
  intro S
  have hb := label_parent_bounds p hp pool Q k l j Z ell eta hZ heta hbin hQ
  exact supported_row_rank_decrease p hp _ _ (label_parent_valid p pool Q k l j)
    (fun y hy=>extra_subset negative y.cube) negative J lists pool _ b (columnScale Z r k l negative)
    Z M ell (columnA Z k negative) (exponent Z l) V (exponent Z j) eta short hZ
    (dyadic_exponent_nonneg Z hZ _) (dyadic_exponent_nonneg Z hZ _) heta hbin hterminal hsmall
    (fun y hy=>hb y hy |>.1) (fun y hy=>hb y hy |>.2.1) fun y hy=>hb y hy |>.2.2.2.2.2.1

include hp in
theorem source_mass_gate (Z M r ell V eta tau window b Lcol LY Lcap eps pi : ℝ)
    (hZ : 1<Z) (heps : 0≤eps)
    (hcol : columnScale Z r k l negative*Real.exp window≤Z^Lcol)
    (hYi : (firstCellRadius Z M r ell V eta tau k j)⁻¹≤Z^LY)
    (hgeom : b*columnScale Z r k l negative≤Z^Lcap)
    (hphysical : exponent Z (k 3)+eta+2*Lcol+tau+LY≤Lcap)
    (hbudget : eps*(ell+exponent Z (k 4)/2+exponent Z l+Lcap+11*eta/2)≤pi) :
    let S := source p pool Q k l j negative J lists Z M r ell V eta tau window b
    ∀d∈keys p S,eps*(secondCount ell (exponent Z <| k 4) (exponent Z j) (exponent Z l)
      (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)≤pi := by
  intro S
  exact source_cell_mass_gate p hp S (source_frequency_ne_zero p pool Q k l j negative J lists Z M r ell V eta tau window b)
    Z Lcap ell (exponent Z <| k 4) (exponent Z j) (exponent Z l) eta eps pi hZ
    (dyadic_exponent_nonneg Z hZ _) heps
    (source_outer_caps p hp pool Q k l j negative J lists Z M r ell V eta tau window b Lcol LY Lcap
      hZ hcol hYi hgeom hphysical) hbudget

include hp in
theorem source_total_cap (Z M r ell V eta tau window b:ℝ)
    (hZ:1<Z)(heta:0≤eta)(hbin:2≤Z^eta)(hell:0≤ell)(hV:0≤V)
    (hb:1≤b)(hbt:b≤Z^(6*eta))
    (hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta)):
    let S:=source p pool Q k l j negative J lists Z M r ell V eta tau window b;
    ∀d∈keys p S,actualCellTotalExponent Z (columnScale Z r k l negative)
      (exponent Z <| k 2) (exponent Z j) eta d≤r+3*ell+V+15*eta :=by
  intro S d hd
  obtain ⟨x,hx⟩:=mem_keys_iff p S d |>.mp hd
  have hn:=retained_label_numeric p hp pool Q k l j Z ell eta hZ heta hbin hQ negative J lists
    (secondCutoff p Z M r ell V eta tau window k l j negative) b (columnScale Z r k l negative)
    x <| cell_subset p S d hx
  exact actual_cell_child_total_upper p hp S
    (source_valid p hp pool Q k l j negative J lists Z M r ell V eta tau window b)
    (source_frequency_ne_zero p pool Q k l j negative J lists Z M r ell V eta tau window b)
    d x hx Z r ell V (columnA Z k negative) (exponent Z <| k 2) (exponent Z l) (exponent Z j) eta b hZ
    (dyadic_exponent_nonneg Z hZ _) (dyadic_exponent_nonneg Z hZ _) hell hV heta hbin hb hbt
    (source_geometry p pool Q k l j negative J lists Z M r ell V eta tau window b)
    hn.1 hn.2.1 hn.2.2.2.2.2.1

include hp in
theorem source_state_bounds (Z M r ell V eta tau window b cutoff:ℝ)
    (hZ:1<Z)(heta:0≤eta)(hbin:2≤Z^eta)(hell:0≤ell)(hV:0≤V)
    (hb:1≤b)(hbt:b≤Z^(6*eta))(hwindow:Real.exp window≤Z^(4*eta))
    (hterminal:cutoff≤ell+V)(hsmall:eta≤cutoff/16)
    (hQ:∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta)):
    let S:=source p pool Q k l j negative J lists Z M r ell V eta tau window b;
    ∀d∈keys p S,
      0≤max 0 (secondCellColumnExponent Z (columnScale Z r k l negative) d) ∧
      0≤actualCellLabelExponent Z (exponent Z <| k 2) (exponent Z j) eta d ∧
      actualCellTotalExponent Z (columnScale Z r k l negative) (exponent Z <| k 2) (exponent Z j) eta d≤r+3*ell+V+15*eta ∧
      0≤actualCellRowExponent Z M ell (columnA Z k negative) (exponent Z l) V (exponent Z j) eta d ∧
      actualCellRowExponent Z M ell (columnA Z k negative) (exponent Z l) V (exponent Z j) eta d+3*cutoff/2≤M :=by
  intro S d hd
  refine ⟨le_max_left _ _,actual_cell_label_nonneg Z _ _ eta d hZ
    (dyadic_exponent_nonneg Z hZ _) (dyadic_exponent_nonneg Z hZ _) heta,?_,?_,?_⟩
  · exact source_total_cap p hp pool Q k l j negative J lists Z M r ell V eta tau window b hZ heta hbin hell hV hb hbt hQ d hd
  · exact source_row_gates p hp pool Q k l j negative J lists Z M r ell V eta tau window b hZ heta hbin hwindow |>.2 d hd
  · exact source_row_decrease p hp pool Q k l j negative J lists Z M r ell V eta tau window b cutoff hZ heta hbin hterminal hsmall hQ d hd

end OAI.SevenEighths.InverseMomentFirstLabelCell
