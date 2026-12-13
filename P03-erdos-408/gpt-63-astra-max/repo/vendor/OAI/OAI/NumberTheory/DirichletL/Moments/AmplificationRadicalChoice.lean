module

public import OAI.NumberTheory.DirichletL.Moments.CommonRadiusSaving

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentAmplificationRadicalFamily
open scoped Classical SchwartzMap
open HeckeFamily HeckeRowClosure CanonicalQuadraticSieve CanonicalRowCompletion
open ConcretePrimeRowBridge CompletedGauss RayFourExpansion CenteredMomentRadicalFamily
open CenteredMomentFirstFamily CenteredMomentAmplificationFamily
open CenteredMomentAmplificationFamilyEnergy CenteredMomentAmplificationActiveFamily
open CenteredMomentAmplificationActiveFactor CenteredMomentAmplificationShortening
open CenteredMomentAmplificationSourceDomain CenteredMomentHeckeExpansion
open CenteredMomentHeckeColumnWindow CenteredMomentChildRows CenteredMomentSourceRow
open CenteredMomentOriginalChildEnergy CenteredMomentSecondChildProfile
open CenteredMomentAmplificationGlobal CenteredMomentAmplificationErrorEnergy
open CenteredMomentAmplificationChildEnergy CenteredMomentAmplificationErrorPool
open CenteredMomentSourceLiveColumn CenteredMomentAmplificationLiveMask
open CenteredMomentSourceProfileMass CenteredMomentSourceMass CenteredMomentCommonAllocationSum
open CenteredMomentFirstAmplificationChoice CenteredMomentSectorLocalization
open CenteredMomentAmplificationEligibility

local instance {ι : Type*} : DecidableEq (ι ⊕ Fin 2) := Classical.decEq _

section
variable (η:Character)

section
variable (m p:Eis)

def radicalBound (k:ℕ):ℕ :=
  η.modulus.absNorm*⟮m⟯.absNorm*⟮(72:Eis)⟯.absNorm*
    (if k=0 then 1 else ⟮p⟯.absNorm)

theorem radicalBound_error_power (hp:p≠0)(Z:ℝ)(hZ:1<Z)
    (n:ℕ)(hn:n=0∨n=5∨n=6):
    (radicalBound η m p <| errorMovingExponent n:ℝ)=
      ((η.modulus.absNorm:ℝ)*⟮m⟯.absNorm*⟮(72:Eis)⟯.absNorm)*
        Z^(errorMoving p Z <| n+1):=by
  have hpow:=Real.rpow_logb (zero_lt_one.trans hZ) (ne_of_gt hZ) <| normValue_pos p hp
  rcases hn with rfl|rfl|rfl <;>
    norm_num only [radicalBound,errorMovingExponent,errorMoving,Nat.cast_mul,
      Nat.cast_one,Real.rpow_zero,mul_one]
  all_goals simp only [ite_false,ite_true,Nat.one_ne_zero,eq_self,
    Nat.cast_one,Real.rpow_zero,mul_one]
  all_goals rw [hpow]; rfl

theorem exists_radical_row (hm:m≠0)
    (hs:Supported ⟮p⟯)(hmLam:goodLambda∣m)(hm2:(2:Eis)∣m)(k:ℕ):
    ∃τ:Character,τ.modulus.absNorm≤radicalBound η m p k ∧
      ∀n:Eis,elementCoeff τ n=rowTwist (elementHom η) m 1 (p^(2*k)) n:=by
  by_cases hk:k=0
  · obtain ⟨τ,hN,hτ⟩:=exists_supported_row_presentation η m 1 hm
      CenteredMomentAddedZero.supported_one_element hmLam hm2
    refine ⟨τ,?_,?_⟩
    · simp [radicalBound,hk,hN]
    · simpa [hk] using hτ
  · obtain ⟨τ,hM,hN,hτ⟩:=exists_radical_row_presentation η m hm hmLam hm2
      (fun _:Fin 1=>p) (fun _=>hs) (fun _=>2*k)
      fun _=>Nat.mul_pos (by omega) <| Nat.pos_of_ne_zero hk
    refine ⟨τ,?_,?_⟩
    · simpa [radicalBound,hk] using hN
    · simpa using hτ

end

theorem exists_radical_height (χ:RayCharacter)(m p:Eis)(hm:m≠0)
    (hs:Supported ⟮p⟯)(hmLam:goodLambda∣m)(hm2:(2:Eis)∣m)(k:ℕ):
    ∃τ:Character,τ.modulus.absNorm≤radicalBound (childCharacter η χ) m p k ∧
      ∀I:EisIdeal,Supported I→∀t:ℝ,
        heightCoeff τ t I=rowWeight η m 1 1 t I*idealRowHom (p^(2*k)) I*
          rayCharacter χ (primaryGenerator I):=by
  obtain ⟨τ,hN,hτ⟩:=exists_radical_row (childCharacter η χ) m p hm hs hmLam hm2 k
  refine ⟨τ,hN,?_⟩
  intro I hI t
  have he:=idealCoeff_eq_row (childCharacter η χ) τ m 1 (p^(2*k)) hτ I
  simp only [one_pow,mul_one] at he
  change idealCoeff τ I*(Ideal.absNorm I:ℂ)^(Complex.I*t)=
    idealCoeff η I*idealRowHom (m^6*(1*1)) I*(Ideal.absNorm I:ℂ)^(Complex.I*t)*
      idealRowHom (p^(2*k)) I*rayCharacter χ (primaryGenerator I)
  rw [he,child_ideal_primary η χ I hI,idealRowHom_argument_mul]
  ring

variable (m p:Eis) (hm:m≠0) (hp:Prime p) (hs:Supported ⟮p⟯) (hpp:goodLambda^2∣p-1)
  (hmLam:goodLambda∣m) (hm2:(2:Eis)∣m)
include hm hs hpp hmLam hm2

theorem exists_radical_family (k:ℕ):
    ∃τ:RayCharacter→Character,
      (∀χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p k) ∧
      ∀I:EisIdeal,Supported I→∀t:ℝ,
        rowWeight η m 1 1 t I*residualCharacter p k (primaryGenerator I)=
          ∑χ:RayCharacter,phaseCoeff (amplificationPhase p k) χ*heightCoeff (τ χ) t I:=by
  choose τ hN hτ using fun χ:RayCharacter=>exists_radical_height η χ m p hm hs hmLam hm2 k
  refine ⟨τ,hN,?_⟩
  intro I hI t
  have hn:=supported_primaryGenerator_ne_zero I hI
  have hgen:Supported ⟮primaryGenerator I⟯:=by
    rw [primary_span_supported I hI];exact hI
  rw [residualCharacter_moving p _ k hs hgen hpp (primaryGenerator_spec I hn).2,
    primary_span_supported I hI,amplificationPhase_expansion p _ k hgen]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  rw [hτ χ I hI t]
  ring

theorem exists_actual_error_family (n:ℕ)(hn:n=0∨n=5∨n=6):
    ∃τ:RayCharacter→Character,
      (∀χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p (errorMovingExponent n)) ∧
      ∀(S:EisIdeals)(C:EisIdeal),C≠0→∀(β:EisIdeal→ℂ)(t:ℝ)
        (W:𝒮ℂ)(K:ℝ),0<K→
      (∀z:Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re)→
      (sourceGaussEnergy (residualColumns S p hp <| n+1)
        (fun I=>β (C*I)*rowWeight η m 1 1 t (C*I))
        (fun I=>residualCharacter p (n+1) <| primaryGenerator I) W K).re≤
        16*∑χ:RayCharacter,
          (sourceGaussEnergy (residualColumns S p hp <| n+1)
            (fun I=>β <| C*I) (heightCoeff (τ χ) t) W K).re:=by
  obtain ⟨τ,hN,hτ⟩:=exists_radical_family η m p hm hs hpp hmLam hm2 <| errorMovingExponent n
  refine ⟨τ,hN,?_⟩
  intro S C hC β t W K hK hW
  rw [actual_error_energy_active S p hp hs n hn]
  apply amplification_family_energy <;> assumption

end

variable {ι : Type*} [Fintype ι] (η : Character) (m p : Eis) (hm : m≠0) (hp : Prime p)
  [⟮p⟯.IsMaximal] (hPid : Prime ⟮p⟯) (hs : Supported ⟮p⟯)
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯)≠2)
  (hpp : goodLambda^2 ∣ p-1) (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m) (n : ℕ)
  (hn : n=0 ∨ n=5 ∨ n=6)
include hm hp hPid hs hg hc hpp hmLam hm2 hn

theorem original_errors_to_children :
    ∃ τ : RayCharacter → Character,
      (∀ χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p (errorMovingExponent n)) ∧
      ∀ (S : (ι ⊕ Fin 2) → EisIdeals),
      (∀ i,∀ I∈S i,I≠0) → (∀ i,∀ I∈S <| Sum.inl i,Prime I) →
      (∀ i,∀ I∈S <| Sum.inl i,I≠0 ∧ IsCoprime ⟮p⟯ I) →
      ∀ (R s : EisIdeal),IsCoprime s (⟮p⟯^(n+1)) →
      ∀ (ν : ι → EisIdeal → ℂ) (Wslot : ι → ℝ → ℂ) (P : ι → ℝ)
        (W₁ W₂ : ℝ → ℂ) (X₁ X₂ Y₁ Y₂ : ℝ) (B₁ B₂ : EisIdeal) (t T : ℝ),0<T →
      ∀ (rows : Finset Eis),(∀ h∈rows,¬p∣h) →
      ∀ (W : 𝒮ℂ) (K : ℝ),0<K →
      (∀ z : Eis,0≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) →
      (∀ z∈rows,1≤(W <| ‖ConcreteTraceCRT.eisEmbedding z‖^2/K).re) →
      let β := finiteColumnCoefficient (Fintype.piFinset S)
        <| profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s
      let C := ⟮p⟯^(n+1)
      (∑ h∈rows,‖amplificationError Finset.univ
        (sourceGenerator <| finiteColumns <| Fintype.piFinset S)
        (sourceGenerator_supported <| finiteColumns <| Fintype.piFinset S)
        (fun I : supportedColumns <| finiteColumns <| Fintype.piFinset S =>
          (Real.sqrt T:ℂ)⁻¹*(β I*rowWeight η m 1 1 t I))
        (fun I => multiplicity p <| sourceGenerator (finiteColumns <| Fintype.piFinset S) I) p (n+1) h‖^2)≤
        16*(n+2:ℝ)*localErrorCost p n *
          ((∑ χ : RayCharacter,∑ B : actualAllocations S C,
            (sourceGaussEnergy
              (finiteColumns <| liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
              (finiteColumnCoefficient
                (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
                <| maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂)
              (heightCoeff (τ χ) t) W K).re) /
            (T/𝒩 ⟮p⟯^(n+1))) := by
  obtain ⟨τ,hN,hτ⟩ := exists_actual_error_family η m p hm hp hs hpp hmLam hm2 n hn
  refine ⟨τ,hN,?_⟩
  intro S hS hprime hslot R s hsc ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ t T hT rows hrows W K hK hW hmajor
  dsimp only
  let β := finiteColumnCoefficient (Fintype.piFinset S)
    <| profileCoefficient R ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ s
  let S₀ := finiteColumns <| Fintype.piFinset S
  let C := ⟮p⟯^(n+1)
  let Q := residualColumns S₀ p hp <| n+1
  let T' := T/𝒩 ⟮p⟯^(n+1)
  have hC : C≠0 := pow_ne_zero _ hs.1
  have ht : 0<T' := by
    apply div_pos hT
    apply pow_pos
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr hs.1
  have he := finite_original_error_energy S₀ (fun I => β I*rowWeight η m 1 1 t I)
    p hp hs hg hc hpp n hn T hT rows hrows W K hK hW hmajor
  have hf := hτ S₀ C hC β t W K hK hW
  have hb (χ : RayCharacter) :
      (sourceGaussEnergy Q (fun I => β <| C*I) (heightCoeff (τ χ) t) W K).re≤
        (n+2:ℝ)*∑ B : actualAllocations S C,
          (sourceGaussEnergy
            (finiteColumns <| liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
            (finiteColumnCoefficient
              (liveBox S B (allocation_data S C B (Finset.mem_filter.mp B.property).1).1)
              <| maskedLiveProfile B C R s ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂)
            (heightCoeff (τ χ) t) W K).re := by
    have hpool := residual_energy_eq_punctured S₀ β (heightCoeff (τ χ) t) p hp hs hpp (n+1) (by omega) W K
    change _≤_
    rw [hpool]
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      actual_amplification_child_energy S hS hprime ⟮p⟯ R s hPid hs (n+1)
        hslot hsc ν Wslot P W₁ W₂ X₁ X₂ Y₁ Y₂ B₁ B₂ (heightCoeff (τ χ) t) W K hK hW
  apply he.trans
  apply mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hf.trans <| mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hb χ) <| by norm_num) ht.le)
    (localErrorCost_nonneg p n) |>.trans_eq
  rw [←Finset.mul_sum]
  ring

theorem exists_original_error_ball_family :
    ∃ τ : RayCharacter → Character,
      (∀ χ,(τ χ).modulus.absNorm≤radicalBound (childCharacter η χ) m p (errorMovingExponent n)) ∧
      ∀ (D : OriginalData ι),
        (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S <| Sum.inl i,Prime I) →
        (∀ i,∀ I∈D.S <| Sum.inl i,IsCoprime ⟮p⟯ I) →
        ∀ (t T Z sigma D0 cLog : ℝ),0<T → 1<Z → 0≤sigma → ∀ (j : ℤ),
        (∑ h∈dyadRows j |>.filter (eligible D.R D.s · p),
          ‖amplificationError Finset.univ (sourceGenerator D.columns)
            (sourceGenerator_supported D.columns) (D.coefficient η m t T)
            (fun I => multiplicity p <| sourceGenerator D.columns I) p (n+1) h‖^2)≤
          D.childEnergy τ p n t T
            (Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (n+1))) := by
  obtain ⟨τ,hN,hτ⟩ := original_errors_to_children (ι:=ι) η m p hm hp hPid hs hg hc hpp hmLam hm2 n hn
  refine ⟨τ,hN,?_⟩
  intro D hS hprime hslot t T Z sigma D0 cLog hT hZ hsigma j
  have hK : 0<Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (n+1)) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hZ) _
  by_cases he : (dyadRows j |>.filter (eligible D.R D.s · p)).Nonempty
  · obtain ⟨h,hh⟩ := he
    have hfull := hτ D.S hS hprime (fun i I hI => ⟨hS _ _ hI,hslot i I hI⟩) D.R D.s (eligible_coprime_divisor D.R D.s h p hPid (Finset.mem_filter.mp hh).2 |>.pow_right (n:=n+1))
      D.nu D.slot D.lengths D.W₁ D.W₂ D.X₁ D.X₂ D.Y₁ D.Y₂ D.B₁ D.B₂ t T hT
      (dyadRows j |>.filter (eligible D.R D.s · p))
      (fun h hh => eligible_not_dvd_row D.R D.s h p (Finset.mem_filter.mp hh).2)
      ballProfile _ hK (fun _ => ballProfile_nonneg _)
      fun h hh => dyad_ball_majorant Z hZ j _
        (hsigma.trans (errorGain_bounds D0 cLog sigma Z p (n+1) hsigma).1)
        h (Finset.mem_filter.mp hh).1
    exact hfull
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty]
    exact D.childEnergy_nonneg τ p n t T _ hT.le hK

end OAI.SevenEighths.CenteredMomentAmplificationRadicalFamily

namespace OAI.SevenEighths.CenteredMomentAmplificationRadicalChoice
open scoped Classical ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge RayFourExpansion
open CenteredMomentFirstAmplificationChoice CenteredMomentAmplificationRadicalFamily
open CenteredMomentAmplifiedRetainedRadius CenteredMomentAmplificationActiveFactor
open CenteredMomentPrimePool CenteredMomentPrimeElements CenteredMomentAmplificationEligibility
open CenteredMomentAmplificationEnergy CenteredMomentGaussEnergy CenteredMomentSourceRow
open CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentChildRows

variable {ι : Type*} [Fintype ι]

theorem exists_pool_error_families
    (P : EisIdeals) (hP : ∀Q∈P,Prime Q) (hbad : ∀Q∈P,Q∉fixedBadPrimes)
    (η : Character) (m : Eis) (hm : m≠0) (hmLam : goodLambda∣m) (hm2 : (2:Eis)∣m) :
    ∃ τ : elementPool P → Fin 3 → RayCharacter → Character,
      (∀ (p : elementPool P) i χ,(τ p i χ).modulus.absNorm≤
        radicalBound (childCharacter η χ) m p.val (errorMovingExponent <| errorIndex i)) ∧
      ∀ (D : OriginalData ι),
        (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S <| Sum.inl i,Prime I) →
        (∀ p∈elementPool P,∀ i,∀ I∈D.S <| Sum.inl i,IsCoprime ⟮p⟯ I) →
        ∀ (t T Z sigma D0 cLog : ℝ),0<T → 1<Z → 0≤sigma → ∀ (j : ℤ),
        (∑p∈elementPool P,∑h∈dyadRows j |>.filter (eligible D.R D.s · p),
          errorEnergy Finset.univ (sourceGenerator D.columns) (sourceGenerator_supported D.columns)
            (D.coefficient η m t T) h p)≤
        ∑p : elementPool P,∑i : Fin 3,D.childEnergy (τ p i) p (errorIndex i) t T
          (Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (errorIndex i+1))) := by
  have hf (p : elementPool P) (i : Fin 3) := by
    have hd := elementPool_data P hP hbad p p.property
    have hPid := hP _ hd.2.1
    letI : ⟮p.val⟯.IsMaximal :=
      Ideal.isPrime_of_prime hPid |>.isMaximal hPid.ne_zero
    exact CenteredMomentAmplificationRadicalFamily.exists_original_error_ball_family (ι:=ι) η m p hm hd.1 hPid hd.2.2.2.1
      hd.2.2.2.2.1 hd.2.2.2.2.2 hd.2.2.1 hmLam hm2 (errorIndex i) <| errorIndex_cases i
  choose τ hτ using hf
  refine ⟨τ,fun p i => hτ p i |>.1,?_⟩
  intro D hS hprime hslot t T Z sigma D0 cLog hT hZ hsigma j
  rw [←Finset.sum_coe_sort <| elementPool P]
  apply Finset.sum_le_sum
  intro p hp
  have h0 := hτ p 0 |>.2 D hS hprime (hslot p p.property) t T Z sigma D0 cLog hT hZ hsigma j
  have h5 := hτ p 1 |>.2 D hS hprime (hslot p p.property) t T Z sigma D0 cLog hT hZ hsigma j
  simpa only [errorEnergy,Finset.sum_add_distrib,Fin.sum_univ_three,
    show errorIndex 0=0 from rfl,show errorIndex 1=5 from rfl,show errorIndex 2=6 from rfl,Nat.reduceAdd] using
    add_le_add (add_le_add h0 h5) <| hτ p 2 |>.2 D hS hprime (hslot p p.property) t T Z sigma D0 cLog hT hZ hsigma j

variable (M : EisIdeal) [NeZero M] (H : Subgroup (Eis ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)
  (Sbad : EisIdeals) (hbad : fixedBadPrimes⊆Sbad)
include hH hbad

section
variable (sigma loss BR Bs Mmax b eta : ℝ) (hsigma : 0<sigma) (hloss : 0<loss) (hM : 0≤Mmax)
  (hb : 0≤b) (hgap : eta<sigma/6)
include hsigma hloss hM hb hgap

theorem eventually_original_source_amplification :
    ∀ᶠ Z : ℝ in atTop, 1<Z ∧
      let P := primePool M H Sbad (1/2) 1 <| Z^(sigma/3)
      P.Nonempty ∧ Z^(sigma/3-loss)≤(P.card:ℝ) ∧
      ∀ (η : Character) (m : Eis),m≠0 → goodLambda∣m → (2:Eis)∣m →
      ∃ τ : elementPool P → Fin 3 → RayCharacter → Character,
        (∀ (p : elementPool P) i χ,(τ p i χ).modulus.absNorm≤
          radicalBound (childCharacter η χ) m p.val (errorMovingExponent <| errorIndex i)) ∧
        ∀ (D : OriginalData ι),
          (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S <| Sum.inl i,Prime I) →
          (∀ i,∀ I∈D.S <| Sum.inl i,D.slot i (𝒩 I/D.lengths i)≠0) →
          (∀ i,Function.support (D.slot i)⊆Set.Iic b) →
          ∀ (z : ι→ℝ),(∀i,z i≤eta) → (∀i,D.lengths i=Z^z i) →
          D.R≠0 → D.s≠0 → 𝒩 D.R≤Z^BR → 𝒩 D.s≤Z^Bs →
          ∀ (t T D0 cLog : ℝ),0<T → ∀ (j : ℤ),Real.logb Z (dyadicScale j)≤Mmax →
          (∑' h : Eis,dyadicWeight j (normValue h)*
            ‖gaussPolynomial Finset.univ (sourceGenerator D.columns)
              (sourceGenerator_supported D.columns) (D.coefficient η m t T) h‖^2)≤
            8/(P.card:ℝ)*
              ((Mmax+2*sigma)/(sigma/6)*
                (gaussEnergy Finset.univ (sourceGenerator D.columns)
                  (sourceGenerator_supported D.columns) (D.coefficient η m t T) ballProfile
                  <| Z^(Real.logb Z (dyadicScale j)+mainGain D0 cLog sigma)).re+
                ∑p : elementPool P,∑i : Fin 3,D.childEnergy (τ p i) p (errorIndex i) t T
                  (Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (errorIndex i+1)))) := by
  filter_upwards [eventually_dyadic_amplification M H hH Sbad hbad sigma loss BR Bs Mmax b eta
    hsigma hloss hM hgap] with Z hz
  obtain ⟨hZ,hP,hcard,hsep,hdata,hamp⟩ := hz
  refine ⟨hZ,hP,hcard,?_⟩
  intro η m hm hmLam hm2
  obtain ⟨τ,hN,herr⟩ := exists_pool_error_families (ι:=ι) _
    (fun Q hQ => hdata Q hQ |>.1) (fun Q hQ => hdata Q hQ |>.2.1) η m hm hmLam hm2
  refine ⟨τ,hN,?_⟩
  intro D hS hprime hslot hsupp z hz hlen hR0 hs0 hR hs t T D0 cLog hT j hK
  have hcop (p : Eis) (hp : p∈elementPool (primePool M H Sbad (1/2) 1 <| Z^(sigma/3))) :
      ∀i,∀I∈D.S <| Sum.inl i,IsCoprime ⟮p⟯ I := by
    have hd := elementPool_data _ (fun Q hQ => hdata Q hQ |>.1)
      (fun Q hQ => hdata Q hQ |>.2.1) p hp
    exact original_slot_coprime D Z sigma b eta hZ.le hb hsep z hz hlen hsupp hslot hprime
      ⟮p⟯ (hdata _ hd.2.1).1 (hdata _ hd.2.1).2.2.1
  have he := herr D hS hprime hcop t T Z sigma D0 cLog hT hZ hsigma.le j
  apply hamp Finset.univ (sourceGenerator D.columns) (sourceGenerator_supported D.columns)
    (D.coefficient η m t T) D.R D.s hR0 hs0 hR hs j hK D0 cLog |>.trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl he) <| by positivity

theorem eventually_original_amplification :
    ∀ᶠ Z : ℝ in atTop, 1<Z ∧
      let P := primePool M H Sbad (1/2) 1 <| Z^(sigma/3)
      P.Nonempty ∧ Z^(sigma/3-loss)≤(P.card:ℝ) ∧
      ∀ (η : Character) (m : Eis),m≠0 → goodLambda∣m → (2:Eis)∣m →
      ∃ τ : elementPool P → Fin 3 → RayCharacter → Character,
        (∀ (p : elementPool P) i χ,(τ p i χ).modulus.absNorm≤
          radicalBound (childCharacter η χ) m p.val (errorMovingExponent <| errorIndex i)) ∧
        ∀ (D : OriginalData ι),
          (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S <| Sum.inl i,Prime I) →
          (∀ i,Function.support (D.slot i)⊆Set.Iic b) →
          ∀ (z : ι→ℝ),(∀i,z i≤eta) → (∀i,D.lengths i=Z^z i) →
          D.R≠0 → D.s≠0 → 𝒩 D.R≤Z^BR → 𝒩 D.s≤Z^Bs →
          ∀ (t T D0 cLog : ℝ),0<T → ∀ (j : ℤ),Real.logb Z (dyadicScale j)≤Mmax →
          (∑' h : Eis,dyadicWeight j (normValue h)*
            ‖gaussPolynomial Finset.univ (sourceGenerator D.columns)
              (sourceGenerator_supported D.columns) (D.coefficient η m t T) h‖^2)≤
            8/(P.card:ℝ)*
              ((Mmax+2*sigma)/(sigma/6)*
                (gaussEnergy Finset.univ (sourceGenerator D.columns)
                  (sourceGenerator_supported D.columns) (D.coefficient η m t T) ballProfile
                  <| Z^(Real.logb Z (dyadicScale j)+mainGain D0 cLog sigma)).re+
                ∑p : elementPool P,∑i : Fin 3,D.active.childEnergy (τ p i) p (errorIndex i) t T
                  (Z^(Real.logb Z (dyadicScale j)+errorGain D0 cLog sigma Z p (errorIndex i+1)))) := by
  filter_upwards [eventually_original_source_amplification (ι:=ι) M H hH Sbad hbad
    sigma loss BR Bs Mmax b eta hsigma hloss hM hb hgap] with Z hz
  obtain ⟨hZ,hP,hcard,hfam⟩ := hz
  refine ⟨hZ,hP,hcard,?_⟩
  intro η m hm hmLam hm2
  obtain ⟨τ,hN,henergy⟩ := hfam η m hm hmLam hm2
  refine ⟨τ,hN,?_⟩
  intro D hS hprime hsupp z hz hlen hR0 hs0 hR hs t T D0 cLog hT j hK
  simpa only [D.active_gaussPolynomial,D.active_gaussEnergy] using (henergy D.active (fun i I hI => hS i I <| D.active_subset i hI)
    (fun i I hI => hprime i I <| D.active_subset _ hI) D.active_slot hsupp z hz hlen
    hR0 hs0 hR hs t T D0 cLog hT j hK)

end

theorem eventually_original_amplification_common
    (sigma loss BR Bs Mmax b eta Csec xi reserve : ℝ)
    (hsigma : 0<sigma) (hloss : 0<loss) (hM : 0≤Mmax) (hb : 0≤b) (hgap : eta<sigma/6)
    (hC : 1≤Csec) (hxi : 0≤xi) (hreserve : 0<reserve) :
    ∀ᶠ Z : ℝ in atTop, 1<Z ∧
      let P := primePool M H Sbad (1/2) 1 <| Z^(sigma/3)
      P.Nonempty ∧ Z^(sigma/3-loss)≤(P.card:ℝ) ∧
      ∀ (η : Character) (m : Eis),m≠0 → ConcretePrimeRowBridge.goodLambda∣m → (2:Eis)∣m →
      ∃ τ : elementPool P → Fin 3 → RayFourExpansion.RayCharacter → Character,
        (∀ (p : elementPool P) i χ,(τ p i χ).modulus.absNorm≤
          radicalBound (childCharacter η χ) m p.val (errorMovingExponent <| errorIndex i)) ∧
        ∀ (D : OriginalData ι),
          (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S <| Sum.inl i,Prime I) →
          (∀ i,Function.support (D.slot i)⊆Set.Iic b) →
          ∀ (z : ι→ℝ),(∀i,z i≤eta) → (∀i,D.lengths i=Z^z i) →
          D.R≠0 → D.s≠0 → 𝒩 D.R≤Z^BR → 𝒩 D.s≤Z^Bs →
          ∀ (t T d cLog : ℝ),0<T →
          ∀ (I J E : EisIdeal),E≠0 → ∀ (K X Tsec : ℝ),0<K → 0<X →
          Tsec≤Csec*firstNominalScale I J E K X →
          ∀ (j : ℤ),Retained (frequencyRadius Tsec Z xi) j →
          Real.logb Z (dyadicScale j)≤Mmax →
          (∑' h : Eis,dyadicWeight j (normValue h)*
            ‖gaussPolynomial Finset.univ (sourceGenerator D.columns)
              (sourceGenerator_supported D.columns) (D.coefficient η m t T) h‖^2)≤
            8/(P.card:ℝ)*
              ((Mmax+2*sigma)/(sigma/6)*
                (gaussEnergy Finset.univ (sourceGenerator D.columns)
                  (sourceGenerator_supported D.columns) (D.coefficient η m t T) ballProfile
                  <| mainCommonRadius Z d (nominalLog I J E K X Z) cLog sigma
                    (frequencyLoss Z Csec xi) reserve).re+
                ∑p : elementPool P,∑i : Fin 3,D.active.childEnergy (τ p i) p (errorIndex i) t T
                  (errorCommonRadius Z d (nominalLog I J E K X Z) cLog sigma
                    (frequencyLoss Z Csec xi) reserve p <| errorIndex i+1)) := by
  filter_upwards [eventually_original_amplification (ι:=ι) M H hH Sbad hbad
    sigma loss BR Bs Mmax b eta hsigma hloss hM hb hgap,
    eventually_support_reserve reserve hreserve] with Z hz hsupport
  obtain ⟨hZ,hP,hcard,hfam⟩ := hz
  refine ⟨hZ,hP,hcard,?_⟩
  intro η m hm hmLam hm2
  obtain ⟨τ,hN,henergy⟩ := hfam η m hm hmLam hm2
  refine ⟨τ,hN,?_⟩
  intro D hS hprime hsupp z hz hlen hR0 hs0 hR hs t T d cLog hT
    I J E hE K X Tsec hK hX hsec j hj hMdyad
  let K0 := nominalLog I J E K X Z
  let kdyad := Real.logb Z <| dyadicScale j
  have henclose :=
    retained_nominal_upper I J E hE K X Z Csec Tsec xi hK hX hZ
      (zero_lt_one.trans_le hC) hsec j hj
  have hδ := frequencyLoss_nonneg Z Csec xi hZ hC hxi
  apply henergy D hS hprime hsupp z hz hlen hR0 hs0 hR hs t T
    (d+K0-kdyad) cLog hT j hMdyad |>.trans
  apply mul_le_mul_of_nonneg_left _ <| by positivity
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ <| by positivity
    exact main_energy_common _ _ _ _ Z d K0 kdyad cLog sigma _ reserve hZ hδ henclose hsupport.2
  · apply Finset.sum_le_sum
    intro p _
    apply Finset.sum_le_sum
    intro i _
    exact child_energy_common D.active (τ p i) p (errorIndex i) t T Z d K0 kdyad cLog sigma
      _ reserve hT.le hZ hδ henclose hsupport.2

end OAI.SevenEighths.CenteredMomentAmplificationRadicalChoice
