module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedReferenceDeletedEnergy
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedPhysicalRows

public section

namespace OAI

open scoped Classical ContDiff

namespace SevenEighths.DetectorDictionaryInverseMarkedReference

open HeckeFamily HeckeInverseAmplification HeckeDyadic HeckeDetectorRawFiber HeckeDetectorCoefficientTransfer InverseMoment ConcreteTraceCRT ConcretePrimeRowBridge DetectorDictionaryInverseRawInitialGates DetectorDictionaryInverseMarkedPhysicalRows InverseInitialPhysicalSlots IdealMobiusDivisorSum

local notation "O"=>HeckeFamily.O

theorem fiber_reference_energy {Δ:ℝ}{D:Parameters.HighData Δ}
    (S:ProbeFinalAssembly.SourceData D)
    (W)(ao bo)(hao:0<ao)(hab:ao≤bo)
    (hsW:Function.support W⊆Set.Icc ao bo)(hW:ContDiff ℝ ∞ W)
    (εm:ℝ)(hεm:0<εm)(K:ℕ):
    ∃degree:ℕ,∀data:RowData,∃C U₀:ℝ,0<C ∧ 1<U₀ ∧
    ∀U:ℝ,U₀≤U →
    ∀(M:Ideal O)[NeZero M](H:Subgroup (O⧸M)ˣ)
      {Label Slot:Type}{a ε tstar T allowance:ℝ}{i:ℕ}
      (F:Fiber M H Label Slot U a ε tstar T allowance i)(selected:Finset Slot),
      F.rowData=data → selected.card≤K →
      (∀s∈selected,F.profile s=S.W) → (∀s∈selected,F.upper s=2) →
      (∀s∈selected,0≤F.widths s) → (∀s∈selected,(F.external s).re≤1) →
      ((Finset.univ:Finset selected):Set selected).PairwiseDisjoint (fiberLists F selected) →
      (∀s∈selected,((deletedBase data).modulus.absNorm:ℝ)<U^ F.widths s) →
      0≤F.r → F.r+2* ∑s∈selected,F.widths s <1 →
      2*F.r+8* ∑s∈selected,F.widths s <3 → ∀v:ℝ,
      ∑u∈F.rows,‖polynomial (F.family u F.label) true (childLogTest W v) (U^F.r) 0 0*
        F.physicalProduct selected u‖^2 ≤C*U^(1+εm)*((1+‖v‖)^degree)^2 := by
  have hsor (b:Bool):Function.support (orientedProfile b W)⊆Set.Icc ao bo := by
    cases b
    · exact hsW
    · intro x hx
      apply hsW
      simpa [orientedProfile] using hx
  have hWor (b:Bool):ContDiff ℝ ∞ (orientedProfile b W) := by
    cases b
    · exact hW
    · exact Complex.conjCLE.contDiff.comp hW
  choose J hj using fun b:Bool=>show ∃degree:ℕ,∀data:RowData,∃C U₀:ℝ,0<C ∧ 1<U₀ ∧ ∀U:ℝ,U₀≤U → ∀{ι:Type}[Fintype ι],Fintype.card ι≤K → ∀(M:Ideal O)[NeZero M](H:Subgroup (O⧸M)ˣ)(ell:ι→ℝ)(ζ:ι→ℂ), (∀i,0≤ell i) → (∀i,(ζ i).re≤1) → ((Finset.univ:Finset ι):Set ι).PairwiseDisjoint (fun i=>livePrimes M H S.W 2 (U^ ell i)) → (∀i,((deletedBase data).modulus.absNorm:ℝ)<U^ ell i) → ∀r:ℝ,0≤r → r+2* ∑i,ell i <1 → 2*r+8* ∑i,ell i <3 → ∀j∈idealDivisors (∏P∈excluded data,P), ∀rows:Finset O,(∀u∈rows,‖eisEmbedding u‖^2≤U) → ∀θ:ℝ, ∑u∈rows,‖deletedSelectedSource data M H (childLogTest (orientedProfile b W) θ) (fun _=>S.W) U (shiftedExponent data U r j) 0 0 bo (fun _=>2) ell ζ u‖^2 ≤ C*U^(1+εm)*((1+‖θ‖)^degree)^2 by
      obtain ⟨eta,heta,degree,henergy⟩:=show ∃eta:ℝ,0<eta ∧ ∃degree:ℕ,∀q:ℕ,q≠0 → ∃C U₀:ℝ,0<C ∧ 1<U₀ ∧ ∀U:ℝ,U₀≤U → ∀{ι:Type}[Fintype ι][DecidableEq ι],Fintype.card ι≤K → ∀(L:ι → Finset (Ideal O))(ell:ι → ℝ)(coeff:ι → Ideal O → ℂ), (∀i,0≤ell i) → (∀i,∀P∈L i,Prime P) → (∀i,∀P∈L i,OAI.CanonicalQuadraticSieve.Supported P) → ((Finset.univ:Finset ι):Set ι).PairwiseDisjoint L → (∀i,∀P∈L i, (P.absNorm:ℝ)/U^ ell i ∈Set.Icc (1:ℝ) 2) → (∀i,∀P∈L i,‖coeff i P‖≤1) → (∀i,∀P∈L i,InverseInitialExcludedPool.outside (OAI.CanonicalRowCompletion.reflectionExcludedPrimes q) P) → ∀(primeW:ι → ℝ → ℂ), (∀i,Function.support (primeW i)⊆Set.Icc (1:ℝ) 2) → (∀i,∀P∈L i,primeW i ((P.absNorm:ℝ)/U^ ell i)≠0) → ∀χ:Ideal O →*ℂ,(∀I,‖χ I‖≤1) → OAI.CanonicalCoefficientClass.FactorsModulo (OAI.CanonicalCoefficientClass.fixedBaseConductor q) (OAI.SevenEighths.InverseInitialRayAttachment.elementCharacter (OAI.SevenEighths.InverseInitialConjugateEnergy.conjugateIdealCharacter χ)) → (∀I,¬InverseInitialExcludedPool.outside (OAI.CanonicalRowCompletion.reflectionExcludedPrimes q) I → OAI.SevenEighths.InverseInitialConjugateEnergy.conjugateIdealCharacter χ I=0) → ∀r rr:ℝ,0≤r → r-eta≤rr → rr≤r → r+2* ∑i,ell i <1 → 2*r+8* ∑i,ell i <3 → ∀rows:Finset O,(∀u∈rows,‖eisEmbedding u‖^2≤U) → ∀θ:ℝ, ∑u∈rows,‖∑x:Tuple L,(∏i,coeff i (x i).val)* OAI.SevenEighths.InverseInitialConjugateEnergy.originalTotalPolynomial (OAI.SevenEighths.InverseInitialEnergyCallerWindow.originalSource U rr bo) (∏i,(x i).val) χ (fun _=>1) (childLogTest (orientedProfile b W) θ) U rr (∑i,ell i) u‖^2 ≤ C*U^(1+εm)*((1+‖θ‖)^degree)^2 by
          obtain ⟨ρ,gap,eta,τ,π,eps,loss,hρ,hρmax,hρε,hgap,hgapρ,heta,hetamax,hetagap,
            hτ,hτgap,hπ,heps,hloss,hcost⟩:=show ∃ρ gap η τ π eps loss:ℝ, 0<ρ ∧ ρ≤1/4 ∧ ρ≤εm/4 ∧ 0<gap ∧ 2*gap≤ρ ∧ 0<η ∧ η≤1/7 ∧ η≤gap/50 ∧ 0<τ ∧ τ≤gap/50 ∧ 0<π ∧ 0<eps ∧ 0<loss ∧ ρ+15*η+π+eps+loss≤εm by
                let ρ:=min (εm/4) (1/4)
                have hρ:0<ρ:=by positivity
                have hρa:ρ≤εm/4:=min_le_left _ _
                have hρb:ρ≤1/4:=min_le_right _ _
                refine ⟨ρ,ρ/4,ρ/400,ρ/400,ρ/16,ρ/16,ρ/16,hρ,hρb,hρa,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
          obtain ⟨degree,henergy⟩:=original_source_energy (orientedProfile b W) ao bo hao hab (hsor b) (hWor b)
            gap eps π eta τ loss hgap heps hπ heta (by linarith) hetagap hτ hτgap hloss K
          obtain ⟨Uscale,hscale⟩:=Filter.eventually_atTop.mp ((tendsto_rpow_atTop heta).eventually (Filter.eventually_ge_atTop _))
          refine ⟨eta,heta,degree,?_⟩
          intro q hq
          obtain ⟨C,U₀,hC,hU₀,henergy⟩:=henergy q hq
          refine ⟨C,max U₀ Uscale,hC,lt_max_of_lt_left hU₀,?_⟩
          intro U hU ι inst dec hK L ell coeff hell hp hs hdis hratio hc hout primeW hprimeW hlive
            χ hχ hperiod hzero r rr hr hrlo hrhi hfirst hsecond rows hrows θ
          have hU0 := (le_max_left _ _).trans hU
          have hUone := hU₀.trans_le hU0
          have hG (J:Finset ι):0≤∑i∈J,ell i:=Finset.sum_nonneg (fun i _=>hell i)
          have hGmax (J:Finset ι): ∑i∈J,ell i ≤∑i,ell i:=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>hell i)
          have hcap (J:Finset ι):
              0≤1+ρ ∧ 1+ρ≤2 ∧ -2≤rr+ ∑i,ell i -2* ∑i∈J,ell i ∧
              rr+2* ∑i,ell i ≤1+ρ-2*gap ∧
              2*rr+8* ∑i,ell i ≤3*(1+ρ)-2*gap ∧ rr+ ∑i,ell i +7*eta≤2 :=
            by grind
          have hbase:=hcap ∅
          have hh:=henergy U hU0 (hscale U ((le_max_right _ _).trans hU)) hK L ell coeff hell hp hs
            hdis hratio hc hout primeW hprimeW hlive χ hχ hperiod hzero _ rr
            hbase.1 hbase.2.1 (fun J=>(hcap J).2.2.1) hbase.2.2.2.1 hbase.2.2.2.2.1
            hbase.2.2.2.2.2 rows (by
                intro u hu
                refine (hrows u hu).trans ?_
                calc U=_:=(Real.rpow_one U).symm
                     _≤_:=Real.rpow_le_rpow_of_exponent_le hUone.le (by linarith)) θ
          refine hh.trans ?_
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hC.le
          apply Real.rpow_le_rpow_of_exponent_le hUone.le
          linarith
      refine ⟨degree,?_⟩
      intro data
      obtain ⟨hq,hqset,hn,hperiod⟩:=OAI.SevenEighths.DetectorDictionaryInverseRawConjugateGates.raw_conjugate_base_gates data
      obtain ⟨C,U₀,hC,hU₀,henergy⟩:=henergy (OAI.SevenEighths.InverseInitialExcludedPeriod.deletedPeriod (basePeriod data)) hq
      obtain ⟨Ushift,hshift⟩:=Filter.eventually_atTop.mp (show ∀ᶠU:ℝ in Filter.atTop,1<U ∧ ∀j∈idealDivisors (∏P∈excluded data,P),∀r:ℝ, r-eta≤shiftedExponent data U r j ∧ shiftedExponent data U r j≤r ∧ U^ shiftedExponent data U r j =U^r/(j.absNorm:ℝ) by
          have ht:∀ᶠU:ℝ in Filter.atTop, (∏P∈excluded data,P).absNorm ≤U^eta :=
            (tendsto_rpow_atTop heta).eventually (Filter.eventually_ge_atTop _)
          filter_upwards [Filter.eventually_gt_atTop 1,ht] with U hU ht
          refine ⟨hU,?_⟩
          intro j hj r
          obtain ⟨hn,hnB⟩:=excluded_divisor_norm data j hj
          have hU0 := zero_lt_one.trans hU
          have hn0 := zero_lt_one.trans_le hn
          have hl0:0≤Real.logb U j.absNorm:=
            div_nonneg (Real.log_nonneg hn) (Real.log_pos hU).le
          have hl:Real.logb U j.absNorm≤eta:=
            (Real.logb_le_iff_le_rpow hU hn0).mpr (hnB.trans ht)
          refine ⟨by dsimp [shiftedExponent];linarith,by dsimp [shiftedExponent];linarith,?_⟩
          rw [shiftedExponent,Real.rpow_sub hU0,Real.rpow_logb hU0 hU.ne' hn0])
      refine ⟨C,max U₀ Ushift,hC,lt_max_of_lt_left hU₀,?_⟩
      intro U hU ι inst hK M neM H ell ζ hell hζ hdis hlarge r hr hfirst hsecond j hj rows hrows θ
      have hU0:U₀≤U:=(le_max_left _ _).trans hU
      have hjshift := (hshift U ((le_max_right _ _).trans hU)).2 j hj r
      let L:ι→Finset (Ideal O):=fun i=>livePrimes M H S.W 2 (U^ ell i)
      let coeff:ι→Ideal O→ℂ:=fun i P=>star (OAI.SevenEighths.InverseInitialDetectorSource.primeProfile S.W (U^ ell i) (ζ i) P)/
        idealCoeff (deletedBase data) P
      have hg (i:ι)(P:Ideal O)(hP:P∈L i):
          Prime P ∧ InverseInitialExcludedPool.outside (excluded data) P ∧
          idealCoeff (deletedBase data) P≠0 ∧ ‖idealCoeff (deletedBase data) P‖=1 ∧
          ‖coeff i P‖≤1:=
        deleted_source_live_prime S data M H _ (Real.rpow_pos_of_pos (zero_lt_one.trans (hU₀.trans_le hU0)) _) (ζ i) (hζ i) (hlarge i) P hP
      have hratio (i:ι)(P:Ideal O)(hP:P∈L i): (P.absNorm:ℝ)/U^ ell i ∈Set.Icc (1:ℝ) 2:=
        S.complex_support (Finset.mem_filter.mp hP).2
      simpa only [deletedSelectedSource_tuple,L,coeff] using henergy U hU0 hK L ell coeff hell
            (fun i P hP=>(hg i P hP).1)
            (fun i P hP=>by
                by_contra hn
                exact ((hg i P hP).2.2.1) (deletedBase_zero_unsupported data P hn))
            hdis hratio (fun i P hP=>(hg i P hP).2.2.2.2)
            (fun i P hP=>by rw [hqset];exact (hg i P hP).2.1)
            (fun _=>S.W) (fun _=>S.complex_support)
            (fun i P hP=>(Finset.mem_filter.mp hP).2)
            (idealCoeff (deletedBase data)).toMonoidHom (idealCoeff_norm_le_one (deletedBase data))
            hperiod (fun I hI=>OAI.SevenEighths.DetectorDictionaryInverseRawConjugateGates.raw_conjugate_zero_outside data I (by simpa [hqset] using hI))
            r (shiftedExponent data U r j) hr hjshift.1 hjshift.2.1 hfirst hsecond rows hrows θ
  refine ⟨∑b:Bool,J b,?_⟩
  intro data
  choose C U₀ hC hU₀ hb using fun b:Bool=>hj b data
  let Tbad:=idealDivisors (∏P∈excluded data,P)
  let Ctotal:ℝ:=((Tbad.card:ℝ)+1)^2* ∑b:Bool,C b
  have hCsum:0<∑b:Bool,C b:=Finset.sum_pos (fun b _=>hC b) Finset.univ_nonempty
  refine ⟨Ctotal,max (U₀ false) (U₀ true),mul_pos (by positivity) hCsum,
    lt_max_of_lt_left (hU₀ false),?_⟩
  intro U hU M neM H Label Slot a ε tstar T allowance i F selected hdata hK hprofile hupper
    hell hext hdis hlarge hr hfirst hsecond v
  have hUb (b:Bool):U₀ b≤U:=by cases b <;> exact le_trans (by simp) hU
  have hUone:1<U:=(hU₀ false).trans_le (hUb false)
  have hpr (s:selected):F.profile s=S.W:=hprofile s s.property
  have hup (s:selected):F.upper s=2:=hupper s s.property
  have hprof:(fun s:selected=>F.profile s)= fun _=>(S.W:ℝ→ℂ) :=funext hpr
  have hups:(fun s:selected=>F.upper s)= fun _=>2 :=funext hup
  have hslots:∀s∈selected,∀x,F.profile s x≠0 → x∈Set.Icc (1:ℝ) (F.upper s) := by
    intro s hs x hx
    rw [hprofile s hs] at hx
    rw [hupper s hs]
    exact S.complex_support hx
  have hlarge':∀s∈selected,((deletedBase F.rowData).modulus.absNorm:ℝ)<1*U^ F.widths s :=by
    simpa only [hdata,one_mul] using hlarge
  have hphys:=by
      have hw:∀x,childLogTest W v x≠0→x≤bo:=by
        intro x hx
        apply (fun x hx=>(hsW hx).2) x
        intro hz
        exact hx (by simp only [childLogTest,hz,zero_mul])
      simpa only [oriented_child,orientedFrequency,neg_zero,ite_self] using show ∑u∈F.rows,‖polynomial (F.family u F.label) true (childLogTest W v) (U^F.r) 0 0* F.physicalProduct selected u‖^2 ≤ ((idealDivisors (∏P∈excluded F.rowData,P)).card:ℝ)* ∑j∈idealDivisors (∏P∈excluded F.rowData,P),∑u∈F.rows, ‖deletedSelectedSource F.rowData M H (orientedProfile F.reverse (childLogTest W v)) (fun s:selected=>F.profile s) U (shiftedExponent F.rowData U F.r j) 0 (orientedFrequency F.reverse 0) bo (fun s:selected=>F.upper s) (fun s:selected=>F.widths s) (fun s:selected=>F.external s) u.val‖^2 by
          have hU0:0<U:=zero_lt_one.trans hUone
          let mark:NonzeroElement→ℂ:=fun u=>∏s:selected,
            HeckePrimeRow.canonicalPrimeAmplitude M H u.val (F.profile s) (F.upper s)
              (U^ F.widths s) (F.external s)
          have hw:∀x,orientedProfile F.reverse (childLogTest W v) x≠0→x≤bo:=by
            intro x hx
            apply hw x
            intro hz
            exact hx (by cases F.reverse <;> simp [orientedProfile,hz])
          have he: ∑u∈F.rows,‖polynomial (F.family u F.label) true (childLogTest W v) (U^F.r) 0 0*
                F.physicalProduct selected u‖^2 =
              ∑u∈F.rows.image actualRow,‖polynomial (F.rowData.character u) true
                (orientedProfile F.reverse (childLogTest W v)) (U^F.r) 0 (orientedFrequency F.reverse 0)*mark u‖^2:=by
            rw [actual_rows_sum]
            apply Finset.sum_congr rfl
            intro u hu
            have hn:=norm_of_oriented_coefficients (F.family u F.label)
              (F.rowData.character (actualRow u)) F.reverse (F.row_coeff u hu)
              true (childLogTest W v) (U^F.r) 0 0 (Real.rpow_pos_of_pos hU0 _)
            rw [norm_mul,hn,physicalProduct_eq,norm_mul]
            rfl
          rw [he]
          apply (marked_fixed_deletion F.rowData (F.rows.image actualRow)
            (orientedProfile F.reverse (childLogTest W v)) (U^F.r) 0 (orientedFrequency F.reverse 0) bo
            (Real.rpow_pos_of_pos hU0 _) hw mark).trans_eq
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          rw [actual_rows_sum]
          apply Finset.sum_congr rfl
          intro u hu
          have hjpos:0<(j.absNorm:ℝ):=zero_lt_one.trans_le (excluded_divisor_norm F.rowData j hj).1
          have hr:U^ shiftedExponent F.rowData U F.r j =U^F.r/(j.absNorm:ℝ):=
            by rw [shiftedExponent,Real.rpow_sub hU0,Real.rpow_logb hU0 (ne_of_gt hUone) hjpos]
          have hn:=deleted_physical_slots_norm_initial F.rowData (actualRow u) M H
            (orientedProfile F.reverse (childLogTest W v)) (fun s:selected=>F.profile s)
            U (shiftedExponent F.rowData U F.r j) 0 (orientedFrequency F.reverse 0) bo
            (fun s=>(fun _=>1) s) (fun s:selected=>F.upper s) (fun s:selected=>F.widths s)
            (fun s:selected=>F.external s) hU0 hw (fun s=>hslots s s.property)
            (fun s=>hlarge' s s.property)
          rw [hr] at hn
          exact congrArg (fun x=>x^2) hn
  rw [hdata] at hphys
  let rows:Finset O:=F.rows.image (fun u=>u.val)
  have hsum (f:O→ℝ): ∑u∈rows,f u =∑u∈F.rows,f u.val:=
    Finset.sum_image (fun u _ w _ he=>Subtype.ext he)
  have hrows:∀u∈rows,‖eisEmbedding u‖^2≤U := by
    intro u hu
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
    rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
    exact F.row_norm w hw
  have hpow (b:Bool):((1+‖orientedFrequency b v‖)^ J b)^2≤
      ((1+‖v‖)^ ∑b:Bool,J b)^2 := by
    have hn:‖orientedFrequency b v‖=‖v‖:=by cases b <;> simp [orientedFrequency]
    rw [hn]
    apply pow_le_pow_left₀ (by positivity)
    apply pow_le_pow_right₀ (by simp)
    exact Finset.single_le_sum (fun b _=>Nat.zero_le _) (Finset.mem_univ b)
  have hterm (j:Ideal O)(hj:j∈Tbad):
      ∑u∈F.rows,‖deletedSelectedSource data M H
        (childLogTest (orientedProfile F.reverse W) (orientedFrequency F.reverse v))
        (fun s:selected=>F.profile s) U (shiftedExponent data U F.r j)
        0 0 bo (fun s=>F.upper s) (fun s=>F.widths s)
        (fun s=>F.external s) u.val‖^2 ≤
      (∑b:Bool,C b)*U^(1+εm)*((1+‖v‖)^ ∑b:Bool,J b)^2 := by
    rw [hprof,hups]
    have hh:=hb F.reverse U (hUb F.reverse) (by simpa using hK)
      M H (fun s:selected=>F.widths s) (fun s:selected=>F.external s)
      (fun s=>hell s s.property) (fun s=>hext s s.property) (by
          rwa [show fiberLists F selected= fun s:selected=>livePrimes M H S.W 2 (U^ F.widths s) by
              funext s
              dsimp only [fiberLists]
              rw [hpr s,hup s]] at hdis)
      (fun s=>hlarge s s.property) F.r hr
      (by simpa only [Finset.sum_coe_sort] using hfirst)
      (by simpa only [Finset.sum_coe_sort] using hsecond) j hj rows hrows (orientedFrequency F.reverse v)
    rw [hsum] at hh
    refine hh.trans ?_
    apply mul_le_mul _ (hpow F.reverse) (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
    exact Finset.single_le_sum (fun b _=>(hC b).le) (Finset.mem_univ F.reverse)
  refine hphys.trans ?_
  change (Tbad.card:ℝ)* ∑j∈Tbad,_ ≤_
  calc
    _≤_:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _=(Tbad.card:ℝ)^2*(∑b:Bool,C b)*U^(1+εm)*((1+‖v‖)^ ∑b:Bool,J b)^2:=by
      simp only [Finset.sum_const,nsmul_eq_mul];ring
    _≤_:=by
      show _≤((Tbad.card:ℝ)+1)^2*(∑b:Bool,C b)*U^(1+εm)*((1+‖v‖)^ ∑b:Bool,J b)^2
      gcongr
      simp
