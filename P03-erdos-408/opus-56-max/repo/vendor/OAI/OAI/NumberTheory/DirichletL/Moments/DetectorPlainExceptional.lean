module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainFiberSource
public import OAI.NumberTheory.DirichletL.Moments.DetectorEnergyInitialState
public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceFreeExceptional

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentDetectorPlainExceptional

open HeckeFamily HeckeDyadic HeckeInverseAmplification CenteredMomentDetectorDictionary CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorEnergyInitialState CenteredMomentSourceRow CenteredMomentSourceMass CenteredMomentHeckeColumnWindow CenteredMomentSourceRectangleEnergy CenteredMomentRestrictedSource CenteredMomentRestrictedEnergy CenteredMomentNaturalFixedRaySource ProbeHighRowFamily HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles CenteredMomentPrimeSlot CenteredMomentRowNorm ActualEisensteinCubic

local notation "O"=>HeckeFamily.O

variable {M:Ideal O}{H:Subgroup (O⧸M)ˣ}{Label Slot:Type*}

variable {U a ε tstar T allowance:ℝ}{i:ℕ}

def retainedSourceEnergy (keep:O→Prop)
    (F:Fiber M H Label Slot U a ε tstar T allowance i)
    (η)(selected)(j k)(σ t)(Φ) :=
  sourceRestrictedEnergy keep (finiteColumns (fiberPool F selected))
    (fiberCoefficient F η selected j k σ t) (heightCoeff η 0) Φ U /
    (U^F.m * U^F.m *∏s:selected,U^ F.widths s.val)

variable {Δ:ℝ}{D:Parameters.HighData Δ}

theorem source_batch_plain_retained (S:ProbeFinalAssembly.SourceData D)(η):
    ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀rows:Finset FreeRow,
      (∀u∈rows,Z^(1/100:ℝ)≤rowNorm u)→
      ∀d:ℝ,d≠0→∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch S.modulus ⊤ (Sum Bool (RayQuotient.Characters S.modulus ⊤)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),B.rows⊆rows→
      B.data=sourceMomentData S.modulus ⊤ le_top S.S S.exclusions.prime η→
      B.profile=(fun _ x=>(S.w x:ℂ))→B.widths=(fun s=>D.ell s/d)→
      ∀bin label J K,∀hne:(B.fiberRows bin label J K).Nonempty,
      ∀selected:Finset (Fin D.N),∀j k:ℕ,∀σ t:ℝ,
      let F:=B.fiber bin label J K hne;
      let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label;
      ∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular)
        ((Z^d)^F.m) σ t*polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular)
        ((Z^d)^F.m) σ t*F.physicalProduct selected u‖^2 ≤
        retainedSourceEnergy (initialKeep η₀ (internalQ (sourceFixedIdeal S) η₀))
          F η₀ selected j k σ t radialMajorant :=by
  filter_upwards [show ∀ᶠZ:ℝ in atTop,∀rows:Finset FreeRow, (∀u∈rows,Z^(1/100:ℝ)≤rowNorm u)→ ∀(d a ε tstar T allowance:ℝ)(i:ℕ) (B:Batch S.modulus ⊤ (Sum Bool (RayQuotient.Characters S.modulus ⊤)) (Fin D.N) (Z^d) a ε tstar T allowance i),B.rows⊆rows→ ∀bin label J K,∀hne:(B.fiberRows bin label J K).Nonempty, let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label; (∀u∈(B.fiber bin label J K hne).rows, initialKeep η₀ (internalQ (sourceFixedIdeal S) η₀) u.val) ∧ (B.fiber bin label J K hne).rows.filter (sourceExceptional S η₀) =∅ by
      filter_upwards [show ∀ᶠZ : ℝ in atTop,∀label : Sum Bool (RayQuotient.Characters S.modulus ⊤),∀u : FreeRow, Z^(1/100:ℝ)≤rowNorm u → ¬sourceExceptional S (sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label) u by
          filter_upwards [show ∀ᶠZ : ℝ in atTop,∀label : Sum Bool (RayQuotient.Characters S.modulus ⊤), sourceExceptionalBound S (sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label) <Z^(1/100:ℝ) by
              apply Filter.eventually_all.mpr
              intro label
              exact (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually (eventually_gt_atTop _)] with Z hz
          intro label u hu hex
          have hb : rowNorm u≤(sourceExceptionalBound S
              (sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label):ℝ) := by
            change ((Ideal.span {u.val}).absNorm:ℝ)≤_
            exact_mod_cast by
                apply HeckeExceptionalRows.row_norm_bound _
                  (fun P hP=>UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP))
                apply fixed_inducing_free_support (OAI.SevenEighths.CenteredMomentDetectorDictionary.sourceMomentBase S.modulus ⊤ ⋯ S.S ⋯ η label) (internalQ (sourceFixedIdeal S) (OAI.SevenEighths.CenteredMomentDetectorDictionary.sourceMomentBase S.modulus ⊤ ⋯ S.S ⋯ η label))
                  (internalQ_ne_zero _ (sourceFixedIdeal_ne_zero S) (OAI.SevenEighths.CenteredMomentDetectorDictionary.sourceMomentBase S.modulus ⊤ ⋯ S.S ⋯ η label))
                  (internalQ_ne_top _ (sourceFixedIdeal_ne_top S) (OAI.SevenEighths.CenteredMomentDetectorDictionary.sourceMomentBase S.modulus ⊤ ⋯ S.S ⋯ η label))
                  (inf_le_left.trans (sourceFixedIdeal_le_72 S)) inf_le_right
                  (OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask*OAI.ConcretePrimeRowBridge.idealGenerator 1)
                  (mul_ne_zero OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask_ne_zero (OAI.ConcretePrimeRowBridge.idealGenerator_ne_zero _ one_ne_zero))
                  ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
                  ((dvd_mul_left _ _).trans (dvd_mul_right _ _)) u hex
          grind] with Z hz
      intro rows hrows d a ε tstar T allowance i B hB bin label J K hne η₀
      have hk:∀u∈(B.fiber bin label J K hne).rows,
          initialKeep η₀ (internalQ (sourceFixedIdeal S) η₀) u.val:=by
        intro u hu
        apply (source_keep_iff S η₀ u).mpr
        apply hz label u
        apply hrows u
        apply hB
        simp only [Batch.fiber,HeckeDetectorFiberPartition.toFiber,
          HeckeDetectorFiberPartition.fiber,Finset.mem_filter] at hu
        exact hu.1
      refine ⟨hk,?_⟩
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hu,hex⟩:=Finset.mem_filter.mp hu
      exact ((source_keep_iff S η₀ u).mp (hk u hu)) hex,
    eventually_source_slots_coprime S.modulus ⊤ le_top S.S S.exclusions.prime η
      D.ell (fun s=>(D.slots_bounds s).1) 1 (by norm_num),eventually_gt_atTop 1] with Z hret hcop hZ
  refine ⟨hZ,?_⟩
  intro rows hrows d hd a ε tstar T allowance i B hB hdata hprofile hwidth
    bin label J K hne selected j k σ t F η₀
  have hU:0<Z^d:=by positivity
  rw [show ∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular) ((Z ^ d)^F.m) σ t* polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular) ((Z ^ d)^F.m) σ t* F.physicalProduct selected u‖^2 = ∑u∈F.rows,‖detectorPositiveRow F η₀ selected j k σ t u‖^2 by
      have hdata : F.rowData=momentData η₀ := (by
            change B.data label=momentData η₀
            rw [hdata,sourceMomentData_base])
      have hMm := (show ∏P∈S.S,P ≤Ideal.span {rowMaskElement} by
          apply Ideal.dvd_iff_le.mp
          have hd := Finset.prod_dvd_prod_of_subset CanonicalQuadraticSieve.fixedBadPrimes S.S (fun P=>P) S.exclusions.bad
          have he : ∏P∈CanonicalQuadraticSieve.fixedBadPrimes,P =Ideal.span {rowMaskElement} := by
            change ∏P∈ {Ideal.span {ConcretePrimeRowBridge.goodLambda},Ideal.span {(2:O)}},P =_
            rw [Finset.prod_pair (by
                intro he
                have hh : CanonicalQuadraticSieve.badPrime false=CanonicalQuadraticSieve.badPrime true := he
                have hh := CanonicalQuadraticSieve.badPrime_injective hh
                cases hh)]
            unfold rowMaskElement
            rw [←Ideal.span_singleton_mul_span_singleton]
            ring
          grind)
      have hη : ∀s∈selected,∀J∈primePool S.modulus (⊤) (F.upper s) ((Z ^ d)^ F.widths s), F.profile s ((J.absNorm:ℝ)/ (Z ^ d)^ F.widths s)≠0→IsCoprime J η₀.modulus := (by
        intro s hs I hI hn
        change I∈primePool S.modulus ⊤ (B.upper s) ((Z^d)^ B.widths s) at hI
        change B.profile s (I.absNorm/ (Z^d)^ B.widths s)≠0 at hn
        rw [hwidth] at hI
        rw [hwidth,hprofile] at hn
        exact hcop label s d hd (fun x=>(S.w x)) (B.upper s)
          (by
            intro x hx
            exact (S.support (by simpa using hx)).1.le) I hI hn)
      apply Finset.sum_congr rfl
      intro u hu
      congr 1
      have hc := F.row_coeff u hu
      rw [hdata] at hc
      have he := by
          apply source_plain_pair_norm S.modulus (⊤) η₀ (F.family u F.label)
            ((ProbeHighRowFamily.momentData η₀).character (ProbeHighRowFamily.momentElement u))
            ProbeHighRowFamily.rowMaskElement u.val F.reverse _ hc (dvd_mul_left _ _) hMm
            ((logProfile^[j]) positiveAnnular) ((logProfile^[k]) positiveAnnular) (fun s : selected=>F.profile s.val) (fun s : selected=>F.upper s.val) (fun s : selected=>(Z ^ d)^ F.widths s.val) (fun s : selected=>F.external s.val) ((Z ^ d)^F.m) ((Z ^ d)^F.m) σ t (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hU _) (fun s=>Real.rpow_pos_of_pos hU _) (fun s=>hη s.val s.property)
          intro n
          simpa only [ProbeHighRowFamily.momentData,ProbeHighRowFamily.momentElement,one_mul] using
            (ProbeHighRowFamily.momentData η₀).character_spec (ProbeHighRowFamily.momentElement u) n
      have hprod := Finset.prod_coe_sort selected (fun s=>HeckePrimeRow.canonicalPrimeAmplitude S.modulus (⊤) u.val
        (F.profile s) (F.upper s) ((Z ^ d)^ F.widths s) (F.external s))
      rw [hprod] at he
      simpa only [detectorPositiveRow,Fiber.physicalProduct,HeckeDetectorPhysicalSelection.physical,
        Finset.prod_coe_sort] using he]
  have hΦ := radialMajorant_nonneg
  have hone := radialMajorant_one
  have hkeep := (hret rows hrows d a ε tstar T allowance i B hB bin label J K hne).1
  let Q:=finiteColumns (fiberPool F selected)
  let c:=fun I:supportedColumns Q=>fiberCoefficient F η₀ selected j k σ t I*heightCoeff η₀ 0 I
  let rows:Finset O:=F.rows.image Subtype.val
  have ht:0< (Z ^ d)^F.m * (Z ^ d)^F.m *∏s:selected,(Z ^ d)^ F.widths s.val :=
    by positivity
  have he (u:FreeRow):
      ‖detectorPositiveRow F η₀ selected j k σ t u‖^2=
      ‖rowPolynomial Finset.univ (sourceGenerator Q) c u.val‖^2/
        ((Z ^ d)^F.m * (Z ^ d)^F.m *∏s:selected,(Z ^ d)^ F.widths s.val):=by
    rw [show detectorPositiveRow F η₀ selected j k σ t u= (Real.sqrt ((Z ^ d)^F.m * (Z ^ d)^F.m *∏s:selected,(Z ^ d)^ F.widths s.val):ℂ)⁻¹* ∑I∈finiteColumns (fiberPool F selected),fiberCoefficient F η₀ selected j k σ t I* CenteredMomentHeckeExpansion.rowWeight η₀ OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask 1 u.val 0 I by
        have he:=OAI.SevenEighths.CenteredMomentDetectorPlainSource.positiveSlotRow_eq_complete_source η₀ OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask 1 u.val 0
          (dvd_mul_right _ _) (dvd_mul_left _ _)
          (fun s:selected=>primePool S.modulus (⊤) (F.upper s.val) ((Z ^ d)^ F.widths s.val)) 1
          (fun _=>idealCoeff η₀.inverse) (fun s:selected=>slotWindow F s.val)
          (fun s:selected=>(Z ^ d)^ F.widths s.val) (plainProfile F j σ t) (plainProfile F k σ t)
          (1/4) (9/4) (1/4) (9/4) ((Z ^ d)^F.m) ((Z ^ d)^F.m) (by norm_num) (by norm_num)
          (detector_profile_support F.reverse j σ _) (detector_profile_support F.reverse k σ _)
          (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hU _)
        rw [natural_unit_mask_positive (CenteredMomentNaturalRowSource.naturalRow η₀ u.val u.property.1)] at he
        unfold detectorPositiveRow
        rwa [rowMaskElement_eq_fixed],
      CenteredMomentDivisorRawEnergy.normalized_norm_sq _ ht]
    congr 1
    exact congrArg (fun w : ℂ=>‖w‖^2)
      (height_source_row η₀ 0 Q (fiberCoefficient F η₀ selected j k σ t) u.val).symm
  calc
    _=(∑u∈F.rows,‖rowPolynomial Finset.univ (sourceGenerator Q) c u.val‖^2)/
        ((Z ^ d)^F.m * (Z ^ d)^F.m *∏s:selected,(Z ^ d)^ F.widths s.val):=by
      simp_rw [he]
      rw [Finset.sum_div]
    _=(∑z∈rows,‖rowPolynomial Finset.univ (sourceGenerator Q) c z‖^2)/
        ((Z ^ d)^F.m * (Z ^ d)^F.m *∏s:selected,(Z ^ d)^ F.widths s.val):=by
      rw [Finset.sum_image (fun x _ y _ hxy=>Subtype.val_injective hxy)]
    _≤_:=div_le_div_of_nonneg_right (finite_energy_le_restricted (OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.initialKeep η₀ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.internalQ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal S) η₀)) Finset.univ
          (sourceGenerator Q) (sourceGenerator_supported Q) c radialMajorant (Z ^ d) hU rows
          (by
            grind) (fun z=>hΦ _) (by
            intro z hz
            obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
            rw [hone _ (by
                refine ⟨div_nonneg (sq_nonneg _) hU.le,(div_le_one hU).mpr ?_⟩
                rw [eisEmbedding_norm_sq_eq_absNorm_span]
                exact F.row_norm u hu),Complex.one_re])) ht.le
