module

public import OAI.NumberTheory.DirichletL.Inversion.InitialTotalFourier
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawInitialEnergy
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawInput
public import OAI.NumberTheory.DirichletL.Dictionary.InverseRawCompact

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseRawInputBound
open scoped Classical SchwartzMap ContDiff
open ConcretePrimeRowBridge ActualEisensteinCubic ConcreteTraceCRT SecondPassArithmetic
open CanonicalQuadraticSieve CanonicalRowCompletion CanonicalCoefficientClass InverseMoment
open InverseInitialRayAttachment InverseInitialQuotientGeometry InverseInitialProfileBounds

theorem raw_input_bound
    (W:𝒮ℂ)(a b:ℝ)(ha:0<a)(hs:Function.support W⊆Set.Icc a b)
    (Φ:𝒮ℂ)(gap eps π η τ loss:ℝ)
    (hgap:0<gap)(heps:0<eps)(hπ:0<π)(hη:0<η)(hηone:η≤1)
    (hηsmall:η≤gap/50)(hτ:0<τ)(hτsmall:τ≤gap/50)(hloss:0<loss):
    ∃J:ℕ,∃Btree:ℝ,1≤Btree ∧ ∀q:ℕ,q≠0→∃C Z₀:ℝ,0<C ∧ 1<Z₀ ∧
    ∀Z:ℝ,Z₀≤Z→∀Dpool:ℕ,Btree*Z^3≤Dpool→
    let F:=InitialMeanSquare.outsideSquarefreeIdeals (reflectionExcludedPrimes q) Dpool;
    let hF:=InitialMeanSquare.outsideSquarefree_admissible (reflectionExcludedPrimes q) Dpool <| reflectionExcludedPrimes_bad q;
    letI:∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=fun i=>by rw [poolPrimary_span F hF i];infer_instance;
    let p:=poolPrimary F;
    let hg:=poolPrimary_good F hF;
    ∀Ψ:Eis→*ℂ,(∀u,‖Ψ u‖≤1)→FactorsModulo (fixedBaseConductor q) Ψ→
    ∀ (r t : ℝ), (-2 : ℝ) ≤ r → r ≤ 1 - 2 * gap → 2 * r ≤ 3 - 2 * gap → r + 7 * η ≤ 2 →
    ‖∑'u:Eis,Φ (‖eisEmbedding u‖^2/Z)*
      (‖((Z^(-r/2):ℝ):ℂ)*inputConjugateRow p hg Finset.univ Ψ 1 1 1
        (initialTest p (fun _=>1) (childLogTest W t) Z r) u‖^2:ℝ)‖≤
      C*Z^(1+15*η+π+eps+loss)*(1+‖t‖)^(2*J) := by
  obtain ⟨degree,Btree,hBtree,hbound⟩:=InverseInitialTotalEnergy.original_input_bound
    W a b 1 ha le_rfl hs (W.smooth ⊤) Φ _ (apply_nonneg _ _) (fun x=>by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using W.le_seminorm ℝ 0 0 x) 2 gap eps π η τ loss
    (by norm_num) hgap heps hπ hη hηone hηsmall hτ hτsmall hloss 0
  refine ⟨InverseClippingProfiles.momentOrder <| 4*degree,Btree,hBtree,?_⟩
  intro q hq
  obtain ⟨C,Z₀,hC,hZ₀,hbound⟩:=hbound q hq
  refine ⟨C,Z₀,hC,hZ₀,?_⟩
  intro Z hZ Dpool hpool F hF
  intro p hg Ψ hΨ hperiod r t hrlo hr₁ hr₂ hrcap
  have hZp :=hZ₀.trans_le hZ
  have hpool':Btree*Z^((2:ℝ)+1)≤Dpool:=by norm_num;exact hpool
  have hp:=Real.one_le_rpow hZp.le hη.le
  have h:=hbound Z hZ Dpool hpool' (σ:=Fin 0) ∅ ∅ (by simp) (by simp)
    (fun _=>∅) (fun _=>1) (fun _ _=>0) (by simp) (by simp) (by simp) (by simp)
    (fun _=>1) (fun _=>0) (fun _=>1) (fun _=>1) (fun _ _=>0)
    (by simp) (by simp) (by simp) (by simp) Ψ hΨ hperiod r 1 r
    (by norm_num) (by norm_num) hrlo (by simpa using hp) (by simpa [assignedCenter] using hp)
    (by simp [assignedCenter]) (by simpa [assignedCenter] using hr₁)
    (by simpa [assignedCenter] using hr₂) (by simpa [assignedCenter] using hrcap)
    1 t le_rfl le_rfl
  simp only [Finset.sdiff_self,assignedElement,Finset.prod_empty] at h
  rw [show primeMark (∅:Finset (Fin 0)) (fun _=> (∅:Finset (primePool F)))
      (fun _ _=> (0:ℂ))=(fun _=>1) by
    funext A
    exact primeMark_empty _ _ A] at h
  simpa only [
    Real.rpow_one,←childLogTest_eq_clipped] using h

end OAI.SevenEighths.DetectorDictionaryInverseRawInputBound

namespace OAI.SevenEighths.DetectorDictionaryInverseRawReference
open scoped Classical SchwartzMap Topology
open Filter HeckeFamily HeckeDyadic HeckeInverseAmplification InverseMoment ConcreteTraceCRT
open ConcretePrimeRowBridge CanonicalRowCompletion CanonicalQuadraticSieve
open InverseInitialRawDictionary InverseInitialConjugateEnergy InverseInitialExcludedPeriod
open InverseInitialRayAttachment DetectorDictionaryInverseRawInitialGates
open DetectorDictionaryInverseRawInitialEnergy DetectorDictionaryInverseRawInput
open DetectorDictionaryInverseRawInputBound DetectorDictionaryInverseRawConjugateGates
open DetectorDictionaryInverseRawRealRadial DetectorDictionaryInverseRawGeometry
open IdealMobiusDivisorSum

variable (W:𝒮ℂ) (a b c κ:ℝ) (ha:0<a) (hb:0<b) (hs:Function.support W⊆Set.Icc a b) (hc:0<c)
  (hκ:0<κ)
include ha hb hs hc hκ

theorem raw_reference_large :
    ∃J:ℕ,∀data:RowData,∃C H₀:ℝ,0<C ∧ 1<H₀ ∧
      ∀(t H D:ℝ),H₀≤H→1≤D→D^(1+c)≤H→∀rows:Finset NonzeroElement,
      (∀u∈rows,𝒩 ⟮u.val⟯≤H)→
      (∑u∈rows,‖polynomial (data.character u) true (childLogTest W t) D 0 0‖^2)≤
        (C*(1+‖t‖)^(2*J))*H*(H*max 1 D)^κ := by
  obtain ⟨Φ,hΦcompact,hΦ,hreal,hone⟩:=exists_real_raw_radial_majorant
  obtain ⟨η,τ,π,eps,hη,hτ,hπ,heps,hηone,hηgap,hτgap,hcost⟩:=
    raw_fixed_reserves c (κ/2) hc <| by positivity
  let gap:=capacityGap c/4
  have hgap:0<gap:=by dsimp [gap];exact div_pos (capacityGap_pos c hc) <| by norm_num
  have hηsmall:η≤gap/50:=by dsimp [gap];nlinarith
  have hτsmall:τ≤gap/50:=by dsimp [gap];nlinarith
  let Wbar:=SecondPassIntegration.conjugateProfile W
  have hsbar:Function.support Wbar⊆Set.Icc a b:=fun x hx => hs <| by simpa only [Wbar,Function.mem_support,SecondPassIntegration.conjugateProfile_apply,star_ne_zero] using hx
  obtain ⟨J,Btree,hBtree,hinput⟩:=raw_input_bound Wbar a b ha hsbar Φ
    gap eps π η τ (κ/4) hgap heps hπ hη hηone hηsmall hτ hτsmall <| by positivity
  refine ⟨J,?_⟩
  intro data
  obtain ⟨hq,hqset,hn,hperiod⟩:=raw_conjugate_base_gates data
  obtain ⟨C,Hq,hC,hHq,hinput⟩:=hinput (deletedPeriod <| basePeriod data) hq
  obtain ⟨Hg,hg⟩:=eventually_atTop.mp <| shifted_raw_geometry_eventually data c η hc hη
  let T:=idealDivisors <| ∏P∈excluded data,P
  let Ctotal:=((T.card:ℝ)+1)^2*C
  refine ⟨Ctotal,max Hq Hg,by dsimp [Ctotal];positivity,lt_max_of_lt_left hHq,?_⟩
  intro t H D hH hD hcapacity rows hrows
  have hHq' :=(le_max_left _ _).trans hH
  obtain ⟨hHp,hgeom⟩:=hg H <| (le_max_right _ _).trans hH
  have hHpos :=zero_lt_one.trans hHp
  have hraw:=raw_rows_le_initial Φ hΦ hone data (childLogTest W t) H D c b Btree 2 0 0
    hHp hD hc hcapacity hb.le (by
      intro x hx
      exact (hs ((mul_ne_zero_iff.mp hx).1)).2) rows hrows
  have hterm (j:HeckeIdeal)(hj:j∈T):
      smoothedEnergy Φ H (initialFunction data (childLogTest W t) H b Btree 2 D 0 0 j)≤
        C*H^(1+15*η+π+eps+κ/4)*(1+‖t‖)^(2*J):=by
    obtain ⟨hrlo,hr₁,hr₂,hex,hrcap,hDH⟩:=hgeom D hD hcapacity j hj
    let r:=Real.logb H <| D/𝒩 j
    let Dpool:=completeCutoff H b Btree 2
    have hpool:Btree*H^3≤(Dpool:ℝ):=by
      convert completeCutoff_tree H b Btree 2 using 1 ; norm_num
    have hbcover:b*H^r≤(Dpool:ℝ):=by
      rw [hex]
      exact completeCutoff_columns H b Btree 2 D _ hb.le (zero_lt_one.trans_le hD).le hDH
        (excluded_divisor_norm data j hj).1
    have hbound:=hinput H hHq' Dpool hpool
      (elementCharacter <| conjugateIdealCharacter (idealCoeff <| deletedBase data).toMonoidHom)
      hn hperiod r (-t) (by linarith)
      (by dsimp [gap] at *;linarith [(capacityGap_pos c hc).le])
      (by dsimp [gap] at *;linarith [(capacityGap_pos c hc).le])
      <| by linarith
    let F:=InitialMeanSquare.outsideSquarefreeIdeals (reflectionExcludedPrimes <| deletedPeriod <| basePeriod data) Dpool
    let hF:=InitialMeanSquare.outsideSquarefree_admissible (reflectionExcludedPrimes <| deletedPeriod <| basePeriod data) Dpool
      <| reflectionExcludedPrimes_bad <| deletedPeriod <| basePeriod data
    let:∀i:primePool F,⟮poolPrimary F i⟯.IsMaximal:=fun i=>by
      rw [poolPrimary_span F hF i];infer_instance
    rw [show initialFunction data (childLogTest W t) H b Btree 2 D 0 0 j=
        originalTotalPolynomial F 1 (idealCoeff <| deletedBase data).toMonoidHom
          (fun _=>1) (childLogTest W t) H r 0 by
      unfold initialFunction
      dsimp only [F]
      rw [hqset]
      congr 1
      funext x
      simp [twistedProfile,HeckeDyadic.shift],smoothedEnergy_eq_complex_norm Φ hΦ hreal H hHpos]
    have he: (∑'u:HeckeO,Φ (‖eisEmbedding u‖^2/H)*
        (‖originalTotalPolynomial F 1 (idealCoeff <| deletedBase data).toMonoidHom
          (fun _=>1) (childLogTest W t) H r 0 u‖^2:ℝ))=
        (∑'u:HeckeO,Φ (‖eisEmbedding u‖^2/H)*
        (‖((H^(-r/2):ℝ):ℂ)*SecondPassArithmetic.inputConjugateRow
          (poolPrimary F) (poolPrimary_good F <| InitialMeanSquare.outsideSquarefree_admissible
            (reflectionExcludedPrimes <| deletedPeriod <| basePeriod data) Dpool
            <| reflectionExcludedPrimes_bad <| deletedPeriod <| basePeriod data)
          Finset.univ (elementCharacter <| conjugateIdealCharacter
            (idealCoeff <| deletedBase data).toMonoidHom) 1 1 1
          (initialTest (poolPrimary F) (fun _=>1) (childLogTest Wbar <| -t) H r) u‖^2:ℝ)):=by
      apply tsum_congr
      intro u
      congr 2
      exact original_complete_child_norm (reflectionExcludedPrimes <| deletedPeriod <| basePeriod data)
        (reflectionExcludedPrimes_prime <| deletedPeriod <| basePeriod data) Dpool
        (reflectionExcludedPrimes_bad <| deletedPeriod <| basePeriod data) _ W b H r t hHpos
        (fun x hx=>(hs hx).2) hbcover u
    rw [he]
    simpa only [norm_neg] using hbound
  apply hraw.trans
  calc
    _ ≤ (T.card:ℝ)^2*C*H^(1+15*η+π+eps+κ/4)*(1+‖t‖)^(2*J) :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) <| Nat.cast_nonneg _) <| by
      simp only [Finset.sum_const,nsmul_eq_mul];ring
    _≤Ctotal*H^(1+15*η+π+eps+κ/4)*(1+‖t‖)^(2*J):=by
      dsimp [Ctotal]
      gcongr
      nlinarith [Nat.cast_nonneg (α:=ℝ) T.card]
    _≤_:=by
      have hh:=raw_output_budget H D κ (15*η+π+eps+κ/4) hHp.le hκ.le <| by linarith
      rw [show (1+15*η+π+eps+κ/4:ℝ)=1+(15*η+π+eps+κ/4) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hh
        (show 0≤Ctotal*(1+‖t‖)^(2*J) by dsimp [Ctotal];positivity)]

theorem raw_reference_moment :
    ∃J:ℕ,∀data:RowData,∃C:ℝ,0<C ∧ ∀t:ℝ,
      RawMoment data (childLogTest W t) c κ <| C*(1+‖t‖)^(2*J) := by
  obtain ⟨J,hlarge⟩:=raw_reference_large W a b c κ ha hb hs hc hκ
  refine ⟨J,?_⟩
  intro data
  obtain ⟨C,H₀,hC,hH₀,hlarge⟩:=hlarge data
  obtain ⟨C₀,hC₀,hcomplete⟩:=DetectorDictionaryInverseRawCompact.rawMoment_of_large_rows_ge_one
    W a b ha hs H₀ hH₀.le
  refine ⟨C+C₀,add_pos hC hC₀,?_⟩
  exact hcomplete data c κ C J hc.le hκ.le hC.le hlarge

end OAI.SevenEighths.DetectorDictionaryInverseRawReference
