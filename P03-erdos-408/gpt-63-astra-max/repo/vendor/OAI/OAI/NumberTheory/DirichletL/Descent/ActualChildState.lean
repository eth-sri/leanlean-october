module

public import OAI.NumberTheory.DirichletL.Descent.PriorityProfile
public import OAI.NumberTheory.DirichletL.Inversion.SecondSourceBlocks
public import OAI.NumberTheory.DirichletL.Descent.PhysicalBlockBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open ActualEisensteinCubic SecondPassArithmetic InverseSecondSourceBlocks

section
variable (Z X:ℝ) (d:BlockIndex)

def secondCellColumnExponent :ℝ :=
  Real.logb Z <| X/(scales d 0*scales d 2)

variable (hZ:1<Z) (hX:0<X)
include hZ hX

theorem second_cell_column_scale :
    Z^secondCellColumnExponent Z X d=X/(scales d 0*scales d 2) := Real.rpow_logb (by linarith) (ne_of_gt hZ)
    <| div_pos hX <| mul_pos (dyadScale_pos _) <| dyadScale_pos _

theorem second_cell_physical_scale :
    scales d 0*scales d 2*Z^secondCellColumnExponent Z X d=X := by
  rw [second_cell_column_scale Z X d hZ hX]
  field_simp [scales,ne_of_gt <| dyadScale_pos <| d 0,ne_of_gt <| dyadScale_pos <| d 2]

end

theorem second_cell_clipping_ratio (Z X b:ℝ) (d:BlockIndex) (hZ:1<Z) (hX:0<X)
    (hb:1≤b) (hsource:scales d 0*scales d 2≤b*X) :
    1≤Z^(max 0 (secondCellColumnExponent Z X d)-secondCellColumnExponent Z X d) ∧
    Z^(max 0 (secondCellColumnExponent Z X d)-secondCellColumnExponent Z X d)≤b := by
  let N:=secondCellColumnExponent Z X d
  have hz :=lt_trans zero_lt_one hZ
  constructor
  · exact Real.one_le_rpow hZ.le <| sub_nonneg.mpr <| le_max_right _ _
  · by_cases hN:0≤N
    · rw [max_eq_right hN,sub_self,Real.rpow_zero];exact hb
    · rw [max_eq_left <| le_of_not_ge hN,zero_sub,Real.rpow_neg hz.le,second_cell_column_scale Z X d hZ hX,inv_div]
      exact div_le_iff₀ hX |>.mpr hsource

theorem actual_source_block_ratios {ι:Type*} [DecidableEq ι]
    (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
    {Jo Jn:ℕ} (source:Finset <| MarkedSecondSource ι Jo Jn) (d:BlockIndex)
    (hcell:∀x∈source,index p x=d) (hk:∀x∈source,x.second.frequency≠0) :
    ∀x∈source,∀i,InverseSecondChildWindows.actualOuterRatios p x
      (scales d 0) (scales d 1) (scales d 2) (scales d 3) i∈Set.Icc 1 2 := by
  intro x hx i
  have hr:=cell_ratios p hp source hk d x (mem_cell p source d x |>.mpr ⟨hx,hcell x hx⟩) i
  rw [show InverseSecondChildWindows.actualOuterRatios p x
      (scales d 0) (scales d 1) (scales d 2) (scales d 3) i=outerNorms p x i/scales d i by
    fin_cases i <;> simp [InverseSecondChildWindows.actualOuterRatios,outerNorms,
      primeSubsetGenerator_norm_eq_productNorm]]
  exact ⟨hr.1,hr.2.le⟩

open FirstPassCubeLabels InverseInitialArithmetic
open ConcreteTraceCRT (eisEmbedding)

section
variable (Z:ℝ) (d:BlockIndex) (i:Fin 4)

def secondCellExponent :ℝ:=Real.logb Z <| scales d i

theorem secondCellExponent_nonneg (hZ:1<Z):
    0≤secondCellExponent Z d i := by
  apply Real.logb_nonneg hZ
  exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)

theorem second_cell_scale_rpow (hZ:1<Z):
    Z^secondCellExponent Z d i=scales d i :=
  Real.rpow_logb (by linarith) (ne_of_gt hZ) <| dyadScale_pos _

end

theorem second_cell_formal_column (Z r A B t:ℝ) (d:BlockIndex) (hZ:1<Z):
    secondCellColumnExponent Z (Z^(r-A-B-t)) d=
      secondFormalColumn r A B t (secondCellExponent Z d 0) (secondCellExponent Z d 2) := by
  have hz :=zero_lt_one.trans hZ
  apply Real.rpow_right_inj hz (ne_of_gt hZ) |>.mp
  rw [second_cell_column_scale Z _ d hZ <| Real.rpow_pos_of_pos hz _,
    ←second_cell_scale_rpow Z d 0 hZ,←second_cell_scale_rpow Z d 2 hZ,
    ←Real.rpow_add hz,←Real.rpow_sub hz]
  congr 1
  unfold secondFormalColumn
  ring

section
variable {ι:Type*} [DecidableEq ι] (p:ι→Eis)

theorem actual_second_child_label_norm [MaximalSpans p]
    {Jo Jn:ℕ} (x:MarkedSecondSource ι Jo Jn) (u v:Eisˣ):
    𝒩 (actualSecondChild p u v x).2.1=
      ‖eisEmbedding <| jLabel p x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2*
      primeProductNorm p x.firstCommon*primeProductNorm p x.second.divisor*
      primeProductNorm p x.second.overlap := by
  have hn(S:Finset ι):𝒩 (sourceIdeal p S)=primeProductNorm p S:=by
    simpa only [sourceIdeal,primeProductNorm,map_prod] using
      eisEmbedding_norm_sq_eq_absNorm_span (∏i∈S,p i) |>.symm
  change 𝒩 (⟮jLabel p x.cube.support
      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit⟯ *
      sourceIdeal p x.firstCommon * sourceIdeal p x.second.divisor * sourceIdeal p x.second.overlap)=_
  simp only [map_mul,Nat.cast_mul,hn,←eisEmbedding_norm_sq_eq_absNorm_span]

variable (hp:∀i,p i≠0) [MaximalSpans p] {Jo Jn:ℕ}
  (source:Finset <| MarkedSecondSource ι Jo Jn) (hk:∀x∈source,x.second.frequency≠0) (d:BlockIndex)
  (x:MarkedSecondSource ι Jo Jn) (hx:x∈cell p source d) (u v:Eisˣ)
include hp hk hx

theorem actual_cell_child_label_bound :
    𝒩 (actualSecondChild p u v x).2.1≤
      4*‖eisEmbedding <| jLabel p x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2*
      primeProductNorm p x.firstCommon*scales d 1*scales d 2 := by
  have hE:= cell_ratios p hp source hk d x hx 1 |>.2.le
  have hV:= cell_ratios p hp source hk d x hx 2 |>.2.le
  have he:primeProductNorm p x.second.divisor≤2*scales d 1:=
    div_le_iff₀ (dyadScale_pos _) |>.mp hE
  have hv:primeProductNorm p x.second.overlap≤2*scales d 2:=
    div_le_iff₀ (dyadScale_pos _) |>.mp hV
  rw [actual_second_child_label_norm]
  calc
    _ ≤ ‖eisEmbedding <| jLabel p x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2*
      primeProductNorm p x.firstCommon*(2*scales d 1)*(2*scales d 2) := by
      have hc0 := primeProductNorm_pos p hp x.firstCommon |>.le
      have hv0 := primeProductNorm_pos p hp x.second.overlap |>.le
      have hs0 := dyadScale_pos (d 1) |>.le
      have hs1 : 0 ≤ scales d 1 := hs0
      gcongr
    _ = _ := by ring

theorem actual_cell_child_label_power (Z B j eta:ℝ) (hZ:1<Z) (hbin:2≤Z^eta)
    (hC:primeProductNorm p x.firstCommon≤Z^(B+eta))
    (hJ:‖eisEmbedding <| jLabel p x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2≤Z^(j+eta)) :
    𝒩 (actualSecondChild p u v x).2.1≤
      Z^(secondFormalLabel B (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta) := by
  have hz :=zero_lt_one.trans hZ
  have hfour:(4:ℝ)≤Z^(2*eta):=by
    have hh:=mul_le_mul hbin hbin (by norm_num) <| Real.rpow_nonneg hz.le _
    norm_num only [←Real.rpow_add hz,show eta+eta=2*eta by ring] at hh
    exact hh
  apply actual_cell_child_label_bound p hp source hk d x hx u v |>.trans
  calc
    _≤Z^(2*eta)*Z^(j+eta)*Z^(B+eta)*scales d 1*scales d 2:=by
      have hc0:0≤primeProductNorm p x.firstCommon:=primeProductNorm_pos p hp _ |>.le
      have hs1:0≤scales d 1:=dyadScale_pos _ |>.le
      have hs2:0≤scales d 2:=dyadScale_pos _ |>.le
      gcongr
    _= _:=by
      rw [←second_cell_scale_rpow Z d 1 hZ,←second_cell_scale_rpow Z d 2 hZ,
        ←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz]
      congr 1
      unfold secondFormalLabel
      ring

end

theorem second_cell_clipping_width (Z X b eta:ℝ) (d:BlockIndex)
    (hZ:1<Z) (hX:0<X) (hb:1≤b)
    (hsource:scales d 0*scales d 2≤b*X) (hthreshold:b≤Z^(6*eta)) :
    max 0 (secondCellColumnExponent Z X d)-secondCellColumnExponent Z X d≤6*eta := Real.rpow_le_rpow_left_iff hZ |>.mp
    <| second_cell_clipping_ratio Z X b d hZ hX hb hsource |>.2.trans hthreshold

end

section
open InverseSecondSourceBlocks

theorem priority_cell_physical_budget
    (Z:ℝ) (hZ:1<Z) (d:BlockIndex)
    (M r ell V delta A B R j t eta tau pi eps epsmass b C:ℝ)
    (ray:ℂ) (hC:0≤C) (hb:1≤b)
    (hsource:scales d 0*scales d 2≤b*Z^(r-A-B-t))
    (hthreshold:b≤Z^(6*eta))
    (hmass:epsmass*(secondCount ell R j t (secondCellExponent Z d 0)
      (secondCellExponent Z d 1)+11*eta/2)≤pi) :
    let N:=secondCellColumnExponent Z (Z^(r-A-B-t)) d
    let Vchild:=secondFormalLabel B (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta
    C*Z^firstKappa M r ell V delta A B R*Real.exp ((9/2:ℝ)*(eta*Real.log Z))*
      (Real.exp (6*(eta*Real.log Z))*
        ‖((Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau):ℝ):ℂ)*ray*
          ((scales d 1*scales d 2*Z^N:ℝ):ℂ)⁻¹‖)*
      Z^((secondCount ell R j t (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)*(1+epsmass))*
      Z^(2*(max 0 N+Vchild)+eps)≤
    C*‖ray‖*Z^(r+3*ell+V+48*eta+tau+pi+eps) := by
  intro N Vchild
  have hclip:=second_cell_clipping_width Z (Z^(r-A-B-t)) b eta d hZ
    (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _) hb hsource hthreshold
  rw [second_cell_formal_column Z r A B t d hZ] at hclip
  have he:=physical_block_scalar_budget Z hZ.le M r ell V delta A B R j t
    (secondCellExponent Z d 0) (secondCellExponent Z d 1) (secondCellExponent Z d 2)
    eta tau pi (eps+8*eta) epsmass ray C hC hclip hmass
  dsimp only [N,Vchild]
  rw [second_cell_formal_column Z r A B t d hZ]
  rw [second_cell_scale_rpow Z d 1 hZ,second_cell_scale_rpow Z d 2 hZ] at he
  convert he using 1 <;> congr 1 <;> ring_nf

end
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels InverseSecondSourceBlocks

def priorityCellScalar (Z Y L X ell Ractive j t eta eps epsmass B:ℝ) (ray:ℂ) (d:BlockIndex):ℝ :=
  Real.exp (6*L)*‖(Y:ℂ)*ray*((scales d 1*scales d 2*Z^secondCellColumnExponent Z X d:ℝ):ℂ)⁻¹‖*
    Z^((secondCount ell Ractive j t (secondCellExponent Z d 0) (secondCellExponent Z d 1)+11*eta/2)*(1+epsmass))*
    Z^(2*(max 0 (secondCellColumnExponent Z X d)+
      (secondFormalLabel B (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta))+eps)

theorem source_cell_joint_bound {ι:Type*} [DecidableEq ι]
    (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
    {Jo Jn:ℕ} (source:Finset <| MarkedSecondSource ι Jo Jn) (hk:∀x∈source,x.second.frequency≠0)
    (b X:ℝ) (hgeom:∀x∈source,primeProductNorm p x.second.sourceCommon*
      primeProductNorm p x.second.overlap≤b*X) (d:BlockIndex) (hd:d∈keys p source):
    scales d 0*scales d 2≤b*X := by
  obtain ⟨x,hx⟩:=mem_keys_iff p source d |>.mp hd
  have h0:scales d 0≤primeProductNorm p x.second.sourceCommon:=by
    simpa [outerNorms,scales] using le_div_iff₀ (dyadScale_pos _) |>.mp (cell_ratios p hp source hk d x hx 0).1
  have h2:scales d 2≤primeProductNorm p x.second.overlap:=by
    simpa [outerNorms,scales] using le_div_iff₀ (dyadScale_pos _) |>.mp (cell_ratios p hp source hk d x hx 2).1
  exact mul_le_mul h0 h2 (dyadScale_pos _).le (primeProductNorm_pos p hp _).le |>.trans
    <| hgeom x <| cell_subset p source d hx

theorem priority_source_scalar_budget (caps:Fin 4→ℝ) (hcaps:∀i,0≤caps i) :
    ∃ Cbin:ℝ,0≤Cbin ∧ ∀ {ι:Type*} [DecidableEq ι]
    (p:ι→Eis) (_hp:∀i,p i≠0) [MaximalSpans p]
    {Jo Jn:ℕ} (source:Finset <| MarkedSecondSource ι Jo Jn)
    (Z M r ell V delta A B Ractive j t eta tau pi eps epsmass b C:ℝ)
    (ray:ℂ), 2≤Z → 0≤C → 1≤b → b≤Z^(6*eta) →
    (∀x∈source,x.second.frequency≠0) →
    (∀x∈source,∀i,outerNorms p x i≤Z^caps i) →
    (∀x∈source,primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*Z^(r-A-B-t)) →
    (∀d∈keys p source,epsmass*(secondCount ell Ractive j t (secondCellExponent Z d 0)
      (secondCellExponent Z d 1)+11*eta/2)≤pi) →
    C*Z^firstKappa M r ell V delta A B Ractive*Real.exp ((9/2:ℝ)*(eta*Real.log Z))*
      (∑d∈keys p source,priorityCellScalar Z (Z^(firstPhysicalHeight M r ell V delta B j+12*eta+tau))
        (eta*Real.log Z) (Z^(r-A-B-t)) ell Ractive j t eta eps epsmass B ray d) ≤
    C*‖ray‖*(1+Cbin*Real.log Z)^4*Z^(r+3*ell+V+48*eta+tau+pi+eps) := by
  refine ⟨capConstant caps,capConstant_nonneg caps hcaps,?_⟩
  intro ι _ p hp _ Jo Jn source Z M r ell V delta A B Ractive j t eta tau pi eps epsmass b C
    ray hZ hC hb hthreshold hk hnorm hgeom hmass
  have hZ':1<Z:=lt_of_lt_of_le (by norm_num) hZ
  have hcard:(keys p source |>.card:ℝ)≤(1+capConstant caps*Real.log Z)^4:=by
    have hr:(keys p source |>.card:ℝ)≤∏i:Fin 4,((dyadIndex <| Z^caps i:ℝ)+1):=by exact_mod_cast (keys_card_le_product p hp source hk caps Z hnorm)
    apply hr.trans
    exact le_of_le_of_eq (Finset.prod_le_prod₀ (fun _ _=>by positivity) fun i _=>cap_bin_bound caps hcaps Z hZ i) <| by simp
  rw [Finset.mul_sum]
  calc
    _≤∑_d∈keys p source,C*‖ray‖*Z^(r+3*ell+V+48*eta+tau+pi+eps):=by
      apply Finset.sum_le_sum
      intro d hd
      convert (priority_cell_physical_budget Z hZ' d M r ell V delta A B Ractive j t eta tau pi eps epsmass b C
        ray hC hb (source_cell_joint_bound p hp source hk b _ hgeom d hd) hthreshold <| hmass d hd) using 1 ; dsimp only [priorityCellScalar] ; ring
    _= (keys p source |>.card:ℝ)*(C*‖ray‖*Z^(r+3*ell+V+48*eta+tau+pi+eps)):=by simp
    _ ≤ _ := le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard <| by positivity) <| by ring

open ConcreteTraceCRT (eisEmbedding)

def actualCellLabelExponent (Z B j eta : ℝ) (d : BlockIndex) : ℝ :=
  secondFormalLabel B (secondCellExponent Z d 1) (secondCellExponent Z d 2) j+4*eta

def actualCellTotalExponent (Z X B j eta : ℝ) (d : BlockIndex) : ℝ :=
  max 0 (secondCellColumnExponent Z X d)+actualCellLabelExponent Z B j eta d

def actualCellClipping (Z X : ℝ) (d : BlockIndex) : ℝ :=
  max 0 (secondCellColumnExponent Z X d)-secondCellColumnExponent Z X d

lemma actual_cell_total_transition (Z r ell V A B t j eta : ℝ) (d : BlockIndex) (hZ : 1<Z) :
    actualCellTotalExponent Z (Z^(r-A-B-t)) B j eta d=
      childF (r+3*ell+V) ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j
        (actualCellClipping Z (Z^(r-A-B-t)) d+4*eta) := by
  unfold actualCellTotalExponent actualCellLabelExponent actualCellClipping
  rw [second_cell_formal_column Z r A B t d hZ]
  unfold childF decrease secondFormalColumn secondFormalLabel
  ring

lemma actual_cell_label_nonneg (Z B j eta : ℝ) (d : BlockIndex)
    (hZ : 1<Z) (hB : 0≤B) (hj : 0≤j) (heta : 0≤eta) :
    0≤actualCellLabelExponent Z B j eta d := by
  have h1 := secondCellExponent_nonneg Z d 1 hZ
  have h2 := secondCellExponent_nonneg Z d 2 hZ
  unfold actualCellLabelExponent secondFormalLabel
  positivity

variable {ι : Type*} [DecidableEq ι] (p : ι→Eis) (hp : ∀i,p i≠0)
  [MaximalSpans p]
include hp

section
variable (hpr : ∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) {Jo Jn : ℕ}
  (source : Finset <| MarkedSecondSource ι Jo Jn) (hs : ActualSecondSourceConditions p source)
  (hk : ∀x∈source,x.second.frequency≠0) (d : BlockIndex) (x : MarkedSecondSource ι Jo Jn)
  (hx : x∈cell p source d)
include hk hx

omit [DecidableEq ι] in
theorem actual_cell_norm_centers
    (Z eta : ℝ) (hZ : 1<Z) (heta : 0≤eta) (hbin : 2≤Z^eta) (i : Fin 4) :
    Z^(secondCellExponent Z d i-eta)≤outerNorms p x i ∧
      outerNorms p x i≤Z^(secondCellExponent Z d i+eta) := by
  have hr := cell_ratios p hp source hk d x hx i
  have hz := zero_lt_one.trans hZ
  have hlo := le_div_iff₀ (dyadScale_pos <| d i) |>.mp hr.1
  have hhi := div_le_iff₀ (dyadScale_pos <| d i) |>.mp hr.2.le
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hZ.le (by linarith : secondCellExponent Z d i-eta≤secondCellExponent Z d i) |>.trans
    simpa only [second_cell_scale_rpow Z d i hZ,one_mul,scales] using hlo
  · calc
      _ ≤ Z^eta*scales d i := le_trans hhi <| mul_le_mul_of_nonneg_right hbin (dyadScale_pos _).le
      _ = _ := by rw [←second_cell_scale_rpow Z d i hZ,←Real.rpow_add hz];congr 1;ring

include hpr hs in
theorem actual_cell_child_margins (u v : Eisˣ) (m : Eis) (hm : m≠0)
    (Z r ell V M Q z c A B t j eta : ℝ) (hZ : 1<Z)
    (hparent : CanonicalMargins (r+3*ell+V) M Q z c)
    (hA : 0≤A) (ht : 0≤t) (hV : 0≤V) (hj : 0≤j) (heta : 0≤eta) (hbin : 2≤Z^eta)
    (hQ : 𝒩 (⟮m⟯:EisIdeal).radical≤Z^Q)
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤Z^(ell+eta))
    (hT : 𝒩 x.quotient≤Z^(t+eta)) :
    CanonicalMargins (actualCellTotalExponent Z (Z^(r-A-B-t)) B j eta d)
      (childM M ell A t (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j eta)
      (actualSecondPunctureWidth Z m (actualSecondChild p u v x).1) z <| c-7*eta := by
  have hxs := cell_subset p source d hx
  have hG := actual_cell_norm_centers p hp source hk d x hx Z eta hZ heta hbin 0 |>.2
  have hD := actual_cell_norm_centers p hp source hk d x hx Z eta hZ heta hbin 1 |>.1
  rw [actual_cell_total_transition Z r ell V A B t j eta d hZ]
  apply actual_second_child_margins_from_cubes p hp hpr x (hs.second_divisor x hxs)
    (hs.quotient_nonzero x hxs) u v m hm Z (r+3*ell+V) M Q z c ell A t
    (secondCellExponent Z d 0) (secondCellExponent Z d 1) V j _ eta hZ hparent hA ht hV hj
    (by unfold actualCellClipping;grind)
    heta hQ h1 h2 hT
  · exact hG
  assumption

end

theorem actual_cell_child_total_upper {Jo Jn : ℕ}
    (source : Finset <| MarkedSecondSource ι Jo Jn) (hs : ActualSecondSourceConditions p source)
    (hk : ∀x∈source,x.second.frequency≠0) (d : BlockIndex)
    (x : MarkedSecondSource ι Jo Jn) (hx : x∈cell p source d)
    (Z r ell V A B t j eta b : ℝ) (hZ : 1<Z)
    (hA : 0≤A) (ht : 0≤t) (hell : 0≤ell) (hV : 0≤V) (heta : 0≤eta) (hbin : 2≤Z^eta)
    (hb : 1≤b) (hthreshold : b≤Z^(6*eta))
    (hgeom : ∀x∈source,primeProductNorm p x.second.sourceCommon*primeProductNorm p x.second.overlap≤b*Z^(r-A-B-t))
    (h1 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤Z^(ell+eta))
    (h2 : ‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤Z^(ell+eta))
    (hJ : Z^(j-eta)≤‖eisEmbedding <| jLabel p x.cube.support
      (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit‖^2) :
    actualCellTotalExponent Z (Z^(r-A-B-t)) B j eta d≤r+3*ell+V+15*eta := by
  have hxs := cell_subset p source d hx
  have hG := actual_cell_norm_centers p hp source hk d x hx Z eta hZ heta hbin 0 |>.2
  have hD := actual_cell_norm_centers p hp source hk d x hx Z eta hZ heta hbin 1 |>.1
  have hgt := actual_second_common_center p hp x (hs.second_divisor x hxs) Z
    (secondCellExponent Z d 0) (secondCellExponent Z d 1) eta hZ
    hG hD
  have hj := actual_second_label_center p hp x Z ell j eta hZ h1 h2 hJ
  have hc := second_cell_clipping_width Z (Z^(r-A-B-t)) b eta d hZ
    (Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _) hb
    (source_cell_joint_bound p hp source hk b _ hgeom d <| mem_keys_iff p source d |>.mpr ⟨x,hx⟩) hthreshold
  rw [actual_cell_total_transition Z r ell V A B t j eta d hZ]
  unfold childF decrease actualCellClipping
  linarith

end OAI.SevenEighths.InverseMoment
