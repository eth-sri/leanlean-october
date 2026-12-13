module

public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainSource
public import OAI.NumberTheory.DirichletL.Moments.NaturalFixedRaySourceRayPrime
public import OAI.NumberTheory.DirichletL.Dictionary.InverseMarkedPadding
public import OAI.NumberTheory.DirichletL.Energy.State

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDetectorPlainSlotProfile
open scoped Classical ContDiff ComplexConjugate
variable {Δ:ℝ}{D:Parameters.HighData Δ}

lemma conjugate_source_support (F:ProbeFinalAssembly.SourceData D):
    Function.support (fun x=>conj <| F.W x)⊆Set.Icc (1:ℝ) 2 := fun x hx => F.complex_support <| by simpa using hx

end OAI.SevenEighths.CenteredMomentDetectorPlainSlotProfile

namespace OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource
open scoped Classical SchwartzMap ComplexConjugate
open HeckeFamily HeckeInverseAmplification CenteredMomentDetectorDictionary
open CenteredMomentDetectorPlainSource CenteredMomentSourceMass CenteredMomentUncenteredTerminal
open CenteredMomentNaturalFixedRaySource HeckeDetectorRawFiber HeckeDetectorCoefficientTransfer
open HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles CenteredMomentPrimeSlot
open CenteredMomentSecondHeightFamily
variable {M:HeckeIdeal}{H:Subgroup (HeckeO⧸M)ˣ}{Label Slot:Type*}
variable {U a ε tstar T allowance:ℝ}{i:ℕ}

section
variable (F:Fiber M H Label Slot U a ε tstar T allowance i)

def plainProfile (j:ℕ)(σ t:ℝ):ℝ→ℂ:=
  twistProfile (orientedProfile F.reverse <| (logProfile^[j]) positiveAnnular) σ
    <| orientedFrequency F.reverse t

def slotWindow (s:Slot)(x:ℝ):ℂ:=
  conj <| F.profile s x*(x:ℂ)^(F.external s-1)

def fiberPool (selected:Finset Slot):
    Finset <| CenteredMomentAddedZeroUniform.Tuple selected:=
  completePool (fun s:selected=>primePool M H (F.upper s.val) <| U^F.widths s.val)
    (9/4) (9/4) (U^F.m) <| U^F.m

variable (η:Character) (selected:Finset Slot) (j k:ℕ) (σ t:ℝ)

def fiberCoefficient :HeckeIdeal→ℂ:=
  finiteColumnCoefficient (fiberPool F selected)
    <| uncenteredProfileCoefficient 1 (fun _:selected=>idealCoeff η.inverse)
      (fun s:selected=>slotWindow F s.val) (fun s:selected=>U^F.widths s.val)
      (plainProfile F j σ t) (plainProfile F k σ t) (U^F.m) (U^F.m) 1 1 1

theorem detector_row_eq_source (u:FreeRow)(hU:0<U):
    detectorPositiveRow F η selected j k σ t u=
      (Real.sqrt <| U^F.m*U^F.m*∏s:selected,U^F.widths s.val:ℂ)⁻¹*
      ∑I∈finiteColumns <| fiberPool F selected,fiberCoefficient F η selected j k σ t I*
        CenteredMomentHeckeExpansion.rowWeight η fixedBadMask 1 u.val 0 I:=by
  have he:=positiveSlotRow_eq_complete_source η fixedBadMask 1 u.val 0
    (dvd_mul_right _ _) (dvd_mul_left _ _)
    (fun s =>primePool M H (F.upper s.val) <| U^F.widths s.val) 1
    (fun _:selected=>idealCoeff η.inverse) (slotWindow F ·.val)
    (fun s =>U^F.widths s.val) (plainProfile F j σ t) (plainProfile F k σ t)
    (1/4) (9/4) (1/4) (9/4) (U^F.m) (U^F.m) (by norm_num) (by norm_num)
    (detector_profile_support F.reverse j σ _) (detector_profile_support F.reverse k σ _)
    (Real.rpow_pos_of_pos hU _) <| Real.rpow_pos_of_pos hU _
  rw [natural_unit_mask_positive <| CenteredMomentNaturalRowSource.naturalRow η u.val u.property.1] at he
  unfold detectorPositiveRow
  rw [rowMaskElement_eq_fixed]
  exact he

end

def radialMajorant : 𝒮ℂ:=
  Classical.choose DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant

lemma radialMajorant_compact : HasCompactSupport (radialMajorant:ℝ→ℂ):=
  Classical.choose_spec DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant |>.1

lemma radialMajorant_nonneg (x:ℝ):0≤(radialMajorant x).re:=
  Classical.choose_spec DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant |>.2.1 x

lemma radialMajorant_one (x:ℝ)(hx:x∈Set.Icc (0:ℝ) 1):radialMajorant x=1:=
  Classical.choose_spec DetectorDictionaryInverseRawRealRadial.exists_real_raw_radial_majorant |>.2.2.2 x hx

end OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource

namespace OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState
open scoped Classical SchwartzMap Topology
open Filter HeckeFamily HeckeInverseAmplification CenteredMomentEnergyState
open CenteredMomentSecondHeightFamily CenteredExceptionalProfile
open CenteredMomentNaturalFixedRaySource ConcretePrimeRowBridge
open CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorDictionary
open CenteredMomentFiniteProfileExceptional

section
variable (η:Character) (Q:HeckeIdeal)

def initialKeep (z:HeckeO):Prop:=
  z≠0 ∧ ¬FixedInducingRow η Q (fixedBadMask*idealGenerator 1) 1 z

def initialState (Φ:𝒮ℂ)(bΦ U δ:ℝ)
    (hU:1≤U)(hδ:0≤δ)(hs:Function.support (Φ:ℝ→ℂ)⊆Set.Iic bΦ)
    (hp:∀x,0≤(Φ x).re)(hη:(η.modulus.absNorm:ℝ)≤U^δ):NaturalState U 0 bΦ where
  character:=η
  fixedModulus:=Q
  puncture:=1
  radial := {
    keep := initialKeep η Q
    profile := Φ
    scale := U
    scale_pos := zero_lt_one.trans_le hU
    nonneg := fun z => hp _ }
  rowWidth:=1
  characterWidth:=δ
  base_ge_one:=hU
  row_nonneg:=by norm_num
  character_nonneg:=hδ
  scale_eq:=by simp
  modulus_bound:=hη
  puncture_ne_zero:=one_ne_zero
  puncture_bound:=by simp
  radial_support:=hs
  row_ne_zero:=fun _ h=>h.1
  nonexceptional:=fun _ h=>h.2

end

def detectorProfiles (reverse:Bool)(j k:ℕ)(σ t:ℝ):Profiles (1/4) <| 9/4 where
  profile:=fun n=>detectorSchwartz reverse (if n=0 then j else k) σ t
  support:=by
    intro n x hx
    have he:(detectorSchwartz reverse (if n=0 then j else k) σ t:ℝ→ℂ)=
      HeckeInverseAmplification.twistProfile
        (HeckeDetectorCoefficientTransfer.orientedProfile reverse
          <| (HeckeDetectorRowwisePolynomial.logProfile^[if n=0 then j else k])
            HeckeDetectorDyadicProfiles.positiveAnnular) σ
          (HeckeDetectorCoefficientTransfer.orientedFrequency reverse t):=by
      funext y;exact detectorSchwartz_apply _ _ _ _ _
    rw [he] at hx
    exact detector_profile_support _ _ _ _ hx

theorem radialMajorant_support_bound:
    ∃bΦ:ℝ,0<bΦ ∧ Function.support (radialMajorant:ℝ→ℂ)⊆Set.Iic bΦ:=by
  obtain ⟨b,hb⟩:=radialMajorant_compact.isCompact.bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one <| le_max_left _ _,?_⟩
  intro x hx
  exact hb (subset_tsupport _ hx) |>.trans <| le_max_right _ _

variable {Δ:ℝ}{D:Parameters.HighData Δ}

variable (F:ProbeFinalAssembly.SourceData D) (η:Character)

theorem source_label_modulus_eventually (δ:ℝ)(hδ:0<δ):
    ∀ᶠZ:ℝ in atTop,1<Z ∧
      ∀label:Sum Bool <| RayQuotient.Characters F.modulus ⊤,∀d:ℝ,(1/200:ℝ)≤d→
      (sourceMomentBase F.modulus ⊤ le_top F.S F.exclusions.prime η label |>.modulus.absNorm:ℝ)
        ≤(Z^d)^δ:=by
  have hc:∀ᶠZ:ℝ in atTop,∀label:Sum Bool <| RayQuotient.Characters F.modulus ⊤,
      (sourceMomentBase F.modulus ⊤ le_top F.S F.exclusions.prime η label |>.modulus.absNorm:ℝ)
        ≤Z^(1/200*δ):=by
    apply Filter.eventually_all.mpr
    intro label
    exact tendsto_rpow_atTop (mul_pos (by norm_num) hδ) |>.eventually <| eventually_ge_atTop _
  filter_upwards [hc,eventually_gt_atTop (1:ℝ)] with Z hz hZ
  refine ⟨hZ,?_⟩
  intro label d hd
  apply hz label |>.trans
  rw [←Real.rpow_mul (zero_lt_one.trans hZ).le]
  exact Real.rpow_le_rpow_of_exponent_le hZ.le <| mul_le_mul_of_nonneg_right hd hδ.le

lemma source_keep_iff (u:FreeRow):
    initialKeep η (internalQ (sourceFixedIdeal F) η) u.val↔¬sourceExceptional F η u:=and_iff_right u.property.1

lemma source_fixed_gates :
    internalQ (sourceFixedIdeal F) η≠0 ∧
    internalQ (sourceFixedIdeal F) η≤F.modulus ∧
    internalQ (sourceFixedIdeal F) η≤η.modulus ∧
    internalQ (sourceFixedIdeal F) η≤⟮(72:HeckeO)⟯:=
  ⟨internalQ_ne_zero _ (sourceFixedIdeal_ne_zero F) η,
    inf_le_left.trans <| sourceFixedIdeal_le_modulus F,inf_le_right,
    inf_le_left.trans <| sourceFixedIdeal_le_72 F⟩

end OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState

namespace OAI.SevenEighths.CenteredMomentDetectorPlainExceptional
open scoped Classical SchwartzMap Topology
open Filter HeckeFamily HeckeDyadic HeckeInverseAmplification CenteredMomentDetectorDictionary
open CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorEnergyInitialState
open CenteredMomentSourceRow CenteredMomentSourceMass CenteredMomentHeckeColumnWindow
open CenteredMomentSourceRectangleEnergy CenteredMomentRestrictedSource
open CenteredMomentRestrictedEnergy CenteredMomentNaturalFixedRaySource ProbeHighRowFamily
open HeckeDetectorRawFiber HeckeDetectorBatch HeckeDetectorRowwisePolynomial
open HeckeDetectorDyadicProfiles CenteredMomentPrimeSlot CenteredMomentRowNorm ConcreteTraceCRT
open ActualEisensteinCubic
variable {M:HeckeIdeal}{H:Subgroup (HeckeO⧸M)ˣ}{Label Slot:Type*}
variable {U a ε tstar T allowance:ℝ}{i:ℕ}

section
variable (keep:HeckeO→Prop)

def retainedSourceEnergy (F:Fiber M H Label Slot U a ε tstar T allowance i)
    (η:Character)(selected:Finset Slot)(j k:ℕ)(σ t:ℝ)(Φ:𝒮ℂ):ℝ:=
  sourceRestrictedEnergy keep (finiteColumns <| fiberPool F selected)
    (fiberCoefficient F η selected j k σ t) (heightCoeff η 0) Φ U /
    (U^F.m*U^F.m*∏s:selected,U^F.widths s.val)

theorem retained_positive_energy_le_source (Φ:𝒮ℂ)(hΦ:∀x,0≤(Φ x).re)(hone:∀x∈Set.Icc (0:ℝ) 1,Φ x=1)
    (F:Fiber M H Label Slot U a ε tstar T allowance i)(η:Character)
    (selected:Finset Slot)(j k:ℕ)(σ t:ℝ)(hU:0<U)
    (hkeep:∀u∈F.rows,keep u.val):
    (∑u∈F.rows,‖detectorPositiveRow F η selected j k σ t u‖^2)≤
      retainedSourceEnergy keep F η selected j k σ t Φ:=by
  let Q:=finiteColumns <| fiberPool F selected
  let c:=fun I:supportedColumns Q=>fiberCoefficient F η selected j k σ t I*heightCoeff η 0 I
  let rows :=F.rows.image Subtype.val
  have ht:0<U^F.m*U^F.m*∏s:selected,U^F.widths s.val:=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hU _) <| Real.rpow_pos_of_pos hU _)
      <| Finset.prod_pos fun _ _=>Real.rpow_pos_of_pos hU _
  have he (u:FreeRow):
      ‖detectorPositiveRow F η selected j k σ t u‖^2=
      ‖rowPolynomial Finset.univ (sourceGenerator Q) c u.val‖^2/
        (U^F.m*U^F.m*∏s:selected,U^F.widths s.val):=by
    rw [detector_row_eq_source F η selected j k σ t u hU,
      CenteredMomentDivisorRawEnergy.normalized_norm_sq _ ht]
    congr 1
    exact congrArg (‖·‖^2)
      (height_source_row η 0 Q (fiberCoefficient F η selected j k σ t) u.val).symm
  have hb:=finite_energy_le_restricted keep Finset.univ
    (sourceGenerator Q) (sourceGenerator_supported Q) c Φ U hU rows
    (by
      grind) (fun z=>hΦ _) <| by
      intro z hz
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hz
      rw [hone _ <| by
        refine ⟨div_nonneg (sq_nonneg _) hU.le,div_le_one hU |>.mpr ?_⟩
        rw [eisEmbedding_norm_sq_eq_absNorm_span]
        exact F.row_norm u hu,Complex.one_re]
  calc
    _=(∑u∈F.rows,‖rowPolynomial Finset.univ (sourceGenerator Q) c u.val‖^2)/
        (U^F.m*U^F.m*∏s:selected,U^F.widths s.val):=by
      simp_rw [he]
      rw [Finset.sum_div]
    _ ≤ _ := le_of_eq_of_le (by
      rw [Finset.sum_image fun x _ y _ hxy=>Subtype.val_injective hxy]) <| div_le_div_of_nonneg_right hb ht.le

end
variable {Δ:ℝ}{D:Parameters.HighData Δ}

variable (S:ProbeFinalAssembly.SourceData D) (η:Character)

theorem source_fibers_eventually_retained :
    ∀ᶠZ:ℝ in atTop,∀rows:Finset FreeRow,
      (∀u∈rows,Z ^ᵣ (1/100)≤rowNorm u)→
      ∀(d a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch S.modulus ⊤ (Sum Bool <| RayQuotient.Characters S.modulus ⊤) (Fin D.N)
        (Z^d) a ε tstar T allowance i),B.rows⊆rows→
      ∀bin label J K,∀hne:(B.fiberRows bin label J K).Nonempty,
      let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label;
      (∀u∈(B.fiber bin label J K hne).rows,
        initialKeep η₀ (internalQ (sourceFixedIdeal S) η₀) u.val) ∧
      ((B.fiber bin label J K hne).rows.filter <| sourceExceptional S η₀)=∅:=by
  filter_upwards [eventually_source_no_exceptional S η] with Z hz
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
  exact ((source_keep_iff S η₀ u).mp <| hk u hu) hex

theorem source_batch_plain_retained :
    ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀rows:Finset FreeRow,
      (∀u∈rows,Z ^ᵣ (1/100)≤rowNorm u)→
      ∀d:ℝ,d≠0→∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch S.modulus ⊤ (Sum Bool <| RayQuotient.Characters S.modulus ⊤) (Fin D.N)
        (Z^d) a ε tstar T allowance i),B.rows⊆rows→
      B.data=sourceMomentData S.modulus ⊤ le_top S.S S.exclusions.prime η→
      B.profile=(fun _ x=>(S.w x:ℂ))→B.widths=(D.ell ·/d)→
      ∀bin label J K,∀hne:B.fiberRows bin label J K |>.Nonempty,
      ∀selected:Finset <| Fin D.N,∀j k:ℕ,∀σ t:ℝ,
      let F:=B.fiber bin label J K hne;
      let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label;
      (∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular)
        ((Z^d)^F.m) σ t*polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular)
        ((Z^d)^F.m) σ t*F.physicalProduct selected u‖^2)≤
        retainedSourceEnergy (initialKeep η₀ <| internalQ (sourceFixedIdeal S) η₀)
          F η₀ selected j k σ t radialMajorant:=by
  filter_upwards [source_fibers_eventually_retained S η,
    eventually_source_slots_coprime S.modulus ⊤ le_top S.S S.exclusions.prime η
      D.ell (fun s=>D.slots_bounds s |>.1) 1 (by norm_num),eventually_gt_atTop (1:ℝ)] with Z hret hcop hZ
  refine ⟨hZ,?_⟩
  intro rows hrows d hd a ε tstar T allowance i B hB hdata hprofile hwidth
    bin label J K hne selected j k σ t F η₀
  have hU:0<Z^d:=Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _
  have hdataF:F.rowData=momentData η₀:=by
    change B.data label=momentData η₀
    rw [hdata,sourceMomentData_base]
  have hη:∀s∈selected,∀I∈primePool S.modulus ⊤ (F.upper s) <| (Z^d)^F.widths s,
      F.profile s (𝒩 I/(Z^d)^F.widths s)≠0→IsCoprime I η₀.modulus:=by
    intro s hs I hI hn
    change I∈primePool S.modulus ⊤ (B.upper s) ((Z^d)^B.widths s) at hI
    change B.profile s (𝒩 I/(Z^d)^B.widths s)≠0 at hn
    rw [hwidth] at hI
    rw [hwidth,hprofile] at hn
    exact hcop label s d hd (fun x=>(S.w x:ℂ)) (B.upper s)
      (by
        intro x hx
        exact S.support (by simpa using hx) |>.1.le) I hI hn
  rw [fiber_plain_energy_eq F η₀ hdataF (source_product_le_rowMask S.S S.exclusions.bad) hU selected j k σ t hη]
  exact retained_positive_energy_le_source _ radialMajorant radialMajorant_nonneg radialMajorant_one
    F η₀ selected j k σ t hU (hret rows hrows d a ε tstar T allowance i B hB bin label J K hne).1

end OAI.SevenEighths.CenteredMomentDetectorPlainExceptional

namespace OAI.SevenEighths.CenteredMomentDetectorPlainProfileControl
open scoped Classical
open CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorDictionary
open CenteredMomentFiniteProfileExceptional

variable (S:Finset (ℕ×ℕ))

theorem paired_control :
    ∃J:ℕ,∃C:ℝ,0<C ∧ ∀reverse:Bool,∀j k:ℕ,j+k≤2 →
      ∀σ∈Set.Icc (0:ℝ) 1,∀t:ℝ,
      (detectorProfiles reverse j k σ t).control S ^2≤C*(1+‖t‖)^J:=by
  obtain ⟨J,C,hC,h⟩:=detectorSchwartz_uniform S
  refine ⟨4*J,C^4,by positivity,?_⟩
  intro reverse j k hjk σ hσ t
  have hj:=h reverse j (by omega) σ hσ t
  have hp:(detectorProfiles reverse j k σ t).control S≤(C*(1+‖t‖)^J)^2:=by
    simpa only [detectorProfiles,Profiles.control,sourceControl,Fin.zero_eta,ite_true,
      show ¬((1:Fin 2)=0) by decide,ite_false,pow_two] using
      mul_le_mul hj (h reverse k (by omega) σ hσ t) (sourceControl_nonneg S <| detectorSchwartz reverse k σ t) <| by positivity
  exact le_of_le_of_eq (pow_le_pow_left₀ (Profiles.control_nonneg _ _) hp 2) <| by
      ring

theorem source_height_factor :
    ∃J:ℕ,∃C:ℝ,0<C ∧ ∀degree:ℕ,∀reverse:Bool,∀j k:ℕ,j+k≤2 →
      ∀σ∈Set.Icc (0:ℝ) 1,∀height t:ℝ,0≤height → |t|≤height →
      (detectorProfiles reverse j k σ t).control S ^2*(1+|(0:ℝ)|+height)^degree
        ≤C*(1+height)^(J+degree):=by
  obtain ⟨J,C,hC,h⟩:=paired_control S
  refine ⟨J,C,hC,?_⟩
  intro degree reverse j k hjk σ hσ height t hh ht
  have hb:(detectorProfiles reverse j k σ t).control S ^2≤C*(1+height)^J:=by
    apply h reverse j k hjk σ hσ t |>.trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply pow_le_pow_left₀ <| by positivity
    simpa only [Real.norm_eq_abs] using add_le_add le_rfl ht
  simpa only [abs_zero,add_zero,pow_add,mul_assoc] using
    mul_le_mul_of_nonneg_right hb <| pow_nonneg (by linarith:0≤1+height) degree

end OAI.SevenEighths.CenteredMomentDetectorPlainProfileControl

namespace OAI.SevenEighths.CenteredMomentDetectorPlainStateDictionary
open scoped Classical SchwartzMap
open HeckeFamily HeckeDetectorRawFiber CenteredMomentDetectorPlainExceptional
open CenteredMomentDetectorPlainFiberSource CenteredMomentDetectorPlainSource
open CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorDictionary
open CenteredMomentEnergyState CenteredMomentInductionEnergy CenteredMomentRetainedEnergy
open CenteredMomentSecondHeightFamily ConcretePrimeRowBridge
variable {M:HeckeIdeal}{H:Subgroup (HeckeO⧸M)ˣ}{Label Slot:Type*}
variable {U a ε tstar T allowance:ℝ}{i:ℕ}

lemma plainProfile_eq_detectorSchwartz
    (F:Fiber M H Label Slot U a ε tstar T allowance i)(j:ℕ)(σ t:ℝ):
    plainProfile F j σ t=(detectorSchwartz F.reverse j σ t:ℝ→ℂ):=by
  funext x
  exact detectorSchwartz_apply F.reverse j σ t x |>.symm

variable (keep:HeckeO→Prop) (F:Fiber M H Label Slot U a ε tstar T allowance i) (η:Character)

theorem retainedSourceEnergy_eq_energy (selected:Finset Slot)(j k:ℕ)(σ t:ℝ)(Φ:𝒮ℂ)(hU:0<U):
    retainedSourceEnergy keep F η selected j k σ t Φ=
      energy η (fixedBadMask*idealGenerator 1) 1 0
        (plainProfile F j σ t) (plainProfile F k σ t)
        (fun s:selected=>CenteredMomentPrimeSlot.primePool M H (F.upper s.val) <| U^F.widths s.val)
        (fun (s:selected) I=>idealCoeff η.inverse I*slotWindow F s.val (𝒩 I/U^F.widths s.val))
        (fun s:selected=>U^F.widths s.val) (U^F.m) (U^F.m) keep Φ U:=(positive_energy_eq_complete_source η 0 keep
    (fun s =>CenteredMomentPrimeSlot.primePool M H (F.upper s.val) <| U^F.widths s.val) 1
    (fun _:selected=>idealCoeff η.inverse) (slotWindow F ·.val)
    (fun s =>U^F.widths s.val) (fun _=>Real.rpow_pos_of_pos hU _)
    (plainProfile F j σ t) (plainProfile F k σ t)
    (1/4) (9/4) (1/4) (9/4) (U^F.m) (U^F.m) (by norm_num) (by norm_num)
    (detector_profile_support F.reverse j σ _) (detector_profile_support F.reverse k σ _)
    (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hU _) Φ U).symm

theorem retainedSourceEnergy_empty_eq_plainEnergy (Q:HeckeIdeal)(Φ:𝒮ℂ)(bΦ δ:ℝ)
    (hU:1≤U)(hδ:0≤δ)(hs:Function.support (Φ:ℝ→ℂ)⊆Set.Iic bΦ)
    (hp:∀x,0≤(Φ x).re)(hη:(η.modulus.absNorm:ℝ)≤U^δ)
    (j k:ℕ)(σ t:ℝ):
    retainedSourceEnergy (initialKeep η Q) F η ∅ j k σ t Φ=
      (initialState η Q Φ bΦ U δ hU hδ hs hp hη).plainEnergy
        (detectorProfiles F.reverse j k σ t) 0 (U^F.m) (U^F.m):=by
  rw [retainedSourceEnergy_eq_energy _ _ _ _ _ _ _ _ _ <| zero_lt_one.trans_le hU]
  simp only [plainProfile_eq_detectorSchwartz]
  rfl

end OAI.SevenEighths.CenteredMomentDetectorPlainStateDictionary
