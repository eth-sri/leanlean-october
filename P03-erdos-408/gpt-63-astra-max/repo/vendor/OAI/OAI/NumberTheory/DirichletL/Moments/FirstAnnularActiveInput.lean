module

public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularMajorant
public import OAI.NumberTheory.DirichletL.Moments.AmplificationRadicalChoice
public import OAI.NumberTheory.DirichletL.Moments.AmplificationChildSourceCaps

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentFirstAnnularEnergy
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve CenteredMomentGaussEnergy
open CenteredMomentFirstAnnularMajorant CenteredMomentSectorLocalization
open CenteredMomentSmoothedWindowEnergy
variable {α:Type*}

variable (S:Finset α) (a:α→HeckeO) (ha:∀i,Supported ⟮a i⟯) (c:α→ℂ)

lemma dyadic_summable (j:ℤ):Summable fun z:HeckeO=>dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2:=by
  simpa only [CenteredMomentEnergyProfiles.annulusTemplate_apply,Complex.ofReal_re,
    dyadicWeight,normValue_eq_embedding,mul_comm] using gaussEnergy_hasSum_re S a ha c CenteredMomentEnergyProfiles.annulusTemplate.profile
      (dyadicScale j) (dyadicScale_pos j) |>.summable

variable (H:ℝ) (hH:0<H)
include hH

lemma weighted_summable :
    Summable fun z:HeckeO=>‖gaussPolynomial S a ha c z‖^2*(profile <| normValue z/H).re:=by
  simpa only [normValue_eq_embedding] using gaussEnergy_hasSum_re S a ha c profile H hH |>.summable

theorem energy_partition :
    (gaussEnergy S a ha c profile H).re=
      ∑j∈bands H,∑'z:HeckeO,dyadicWeight j (normValue z)*
        (‖gaussPolynomial S a ha c z‖^2*(profile <| normValue z/H).re):=by
  have hj (j:ℤ):Summable fun z:HeckeO=>dyadicWeight j (normValue z)*
      (‖gaussPolynomial S a ha c z‖^2*(profile <| normValue z/H).re):=by
    apply weighted_summable S a ha c H hH |>.of_nonneg_of_le
    · intro z
      exact mul_nonneg (dyadicWeight_bounds j _).1 <| mul_nonneg (sq_nonneg _) <| profile_nonneg _
    · intro z
      exact mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) <| profile_nonneg _) (dyadicWeight_bounds j _).2
  have he (z:HeckeO):‖gaussPolynomial S a ha c z‖^2*(profile <| normValue z/H).re=
      ∑j∈bands H,dyadicWeight j (normValue z)*
        (‖gaussPolynomial S a ha c z‖^2*(profile <| normValue z/H).re):=by
    rw [←Finset.sum_mul]
    trans ‖gaussPolynomial S a ha c z‖^2*
          ((∑j∈bands H,dyadicWeight j (normValue z))*(profile <| normValue z/H).re)
    · rw [←weighted_partition H (normValue z) hH]
    · ring
  rw [←gaussEnergy_hasSum_re S a ha c profile H hH |>.tsum_eq]
  simp_rw [←normValue_eq_embedding]
  exact Eq.trans (tsum_congr he)
    <| Summable.tsum_finsetSum fun j _=>hj j

theorem energy_le_dyadic :
    (gaussEnergy S a ha c profile H).re≤
      ∑j∈bands H,∑'z:HeckeO,dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2:=by
  rw [energy_partition S a ha c H hH]
  apply Finset.sum_le_sum
  intro j hj
  have hs:=dyadic_summable S a ha c j
  have hdom (z:HeckeO):dyadicWeight j (normValue z)*
      (‖gaussPolynomial S a ha c z‖^2*(profile <| normValue z/H).re)≤
      dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2:=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) <| profile_le_one _)
      (dyadicWeight_bounds j _).1
  have hl :=
    hs.of_nonneg_of_le (fun z=>mul_nonneg (dyadicWeight_bounds j _).1
      <| mul_nonneg (sq_nonneg _) <| profile_nonneg _) hdom
  exact hl.tsum_le_tsum hdom hs

end OAI.SevenEighths.CenteredMomentFirstAnnularEnergy

namespace OAI.SevenEighths.CenteredMomentFirstAnnularGeometry
open scoped Classical
open CenteredMomentSectorLocalization CenteredMomentFirstAnnularMajorant
open CenteredMomentFirstAnnularEnergy CenteredMomentGaussEnergy CanonicalQuadraticSieve

lemma retained_of_scale_le (j:ℤ)(R:ℝ)(h:dyadicScale j≤R):Retained R j:=by
  refine ⟨dyadicScale j/2, div_pos (dyadicScale_pos j) <| by norm_num, by linarith [dyadicScale_pos j], ?_⟩
  apply subset_closure
  change dyadicWeight j (dyadicScale j/2)≠0
  rw [dyadicWeight,show dyadicScale j/2/dyadicScale j=(1/2:ℝ) by
    field_simp [ne_of_gt <| dyadicScale_pos j],annulus,cutoff_one _ <| by norm_num]
  norm_num [cutoff_zero]

lemma bands_retained (H R:ℝ)(hH:0<H)(hR:8*H≤R)(j:ℤ)(hj:j∈bands H):
    Retained R j:=retained_of_scale_le j R <| bands_scale H hH j hj |>.2.trans hR

lemma bands_log_cap (H Z A:ℝ)(hH:0<H)(hZ:1<Z)(hcap:8*H≤Z^A)
    (j:ℤ)(hj:j∈bands H):Real.logb Z (dyadicScale j)≤A:=by
  have he:Real.logb Z (Z^A)=A:=Real.logb_rpow (by positivity) <| ne_of_gt hZ
  rw [←he]
  exact Real.logb_le_logb_of_le hZ (dyadicScale_pos j) <| bands_scale H hH j hj |>.2.trans hcap

lemma bands_nonempty (H:ℝ)(hH:0<H):bands H |>.Nonempty:=by
  by_contra hn
  have hp:=weighted_partition H (H/2) hH
  rw [show H/2/H=(1/2:ℝ) by field_simp,profile_one _ (by norm_num) <| by norm_num,Finset.not_nonempty_iff_eq_empty.mp hn] at hp
  norm_num at hp

variable {α:Type*} (S:Finset α) (a:α→HeckeO) (ha:∀i,Supported ⟮a i⟯) (c:α→ℂ) (H B:ℝ)
  (hH:0<H)
include hH

theorem common_bound (hB:0≤B)
    (hb:∀j∈bands H,(∑' z : HeckeO, dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2)≤B):
    (gaussEnergy S a ha c profile H).re≤7*B:=by
  apply energy_le_dyadic S a ha c H hH |>.trans
  exact le_trans (Finset.sum_le_sum hb) <| le_of_eq_of_le (by simp) <| mul_le_mul_of_nonneg_right (bands_card H hH) hB

theorem common_bound_auto
    (hb:∀j∈bands H,(∑' z : HeckeO, dyadicWeight j (normValue z)*‖gaussPolynomial S a ha c z‖^2)≤B):
    (gaussEnergy S a ha c profile H).re≤7*B:=by
  obtain ⟨j,hj⟩:=bands_nonempty H hH
  have hB :=tsum_nonneg (fun z=>mul_nonneg (dyadicWeight_bounds j _).1 <| sq_nonneg _) |>.trans <| hb j hj
  apply common_bound <;> assumption

end OAI.SevenEighths.CenteredMomentFirstAnnularGeometry

namespace OAI.SevenEighths.CenteredMomentFirstAnnularAmplification
open scoped Classical ContDiff
open Filter HeckeFamily CanonicalQuadraticSieve CenteredMomentFirstAmplificationChoice
open CenteredMomentAmplificationRadicalFamily CenteredMomentAmplifiedRetainedRadius
open CenteredMomentAmplificationActiveFactor CenteredMomentPrimePool CenteredMomentPrimeElements
open CenteredMomentGaussEnergy CenteredMomentSourceRow CenteredMomentSectorLocalization
open CenteredMomentFirstScale CenteredMomentChildRows

theorem eventually_annular_amplification_common {ι : Type*} [Fintype ι]
    (M : EisIdeal) [NeZero M] (H : Subgroup (Eis ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M≤H)
    (Sbad : EisIdeals) (hbad : fixedBadPrimes⊆Sbad)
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
          ∀ (H0 : ℝ),0<H0 → H0≤4*frequencyRadius Tsec Z xi →
          8*H0≤Z^Mmax →
          (gaussEnergy Finset.univ (sourceGenerator D.columns)
            (sourceGenerator_supported D.columns) (D.coefficient η m t T)
            CenteredMomentFirstAnnularMajorant.profile H0).re≤
            56/(P.card:ℝ)*
              ((Mmax+2*sigma)/(sigma/6)*
                (gaussEnergy Finset.univ (sourceGenerator D.columns)
                  (sourceGenerator_supported D.columns) (D.coefficient η m t T) ballProfile
                  <| mainCommonRadius Z d (nominalLog I J E K X Z) cLog sigma
                    (frequencyLoss Z (32*Csec) xi) reserve).re+
                ∑p : elementPool P,∑i : Fin 3,D.active.childEnergy (τ p i) p (errorIndex i) t T
                  (errorCommonRadius Z d (nominalLog I J E K X Z) cLog sigma
                    (frequencyLoss Z (32*Csec) xi) reserve p <| errorIndex i+1)) := by
  filter_upwards [CenteredMomentAmplificationRadicalChoice.eventually_original_amplification_common
    (ι:=ι) M H hH Sbad hbad sigma loss BR Bs Mmax b eta (32*Csec) xi reserve
    hsigma hloss hM hb hgap (by linarith) hxi hreserve] with Z hz
  obtain ⟨hZ,hP,hcard,hfam⟩:=hz
  refine ⟨hZ,hP,hcard,?_⟩
  intro η m hm hmLam hm2
  obtain ⟨τ,hN,henergy⟩:=hfam η m hm hmLam hm2
  refine ⟨τ,hN,?_⟩
  intro D hS hprime hsupp z hz hlen hR0 hs0 hR hs t T d cLog hT
    I J E hE K X Tsec hK hX hsec H0 hH0 houter hcap
  have hsec' :32*Tsec≤32*Csec*firstNominalScale I J E K X:=by nlinarith
  have hbnd:=CenteredMomentFirstAnnularGeometry.common_bound_auto Finset.univ
    (sourceGenerator D.columns) (sourceGenerator_supported D.columns)
    (D.coefficient η m t T) H0 _ hH0 fun j hj=>
      henergy D hS hprime hsupp z hz hlen hR0 hs0 hR hs t T d cLog hT
        I J E hE K X (32*Tsec) hK hX hsec' j
        (CenteredMomentFirstAnnularGeometry.bands_retained H0 _ hH0 (by
          unfold frequencyRadius at houter ⊢
          nlinarith) j hj)
        <| CenteredMomentFirstAnnularGeometry.bands_log_cap H0 Z Mmax hH0 hZ hcap j hj
  convert hbnd using 1 ; ring

end OAI.SevenEighths.CenteredMomentFirstAnnularAmplification

namespace OAI.SevenEighths.CenteredMomentFirstAnnularInput
open scoped Classical SchwartzMap
open CenteredMomentGaussEnergy CenteredMomentAmplificationChildInput
open CenteredMomentFirstAmplificationChoice CenteredMomentOriginalChildEnergy
open CenteredMomentSecondHeightFamily CenteredMomentHeckeColumnWindow
open CenteredMomentGaussNormalization CenteredMomentCommonRadialData CenteredMomentSourceRow
variable {ι:Type*}[Fintype ι]

variable (s:Input ι)

theorem normalized_input_coefficient (R seed:HeckeIdeal)
    (W:𝒮ℂ)(H:ℝ):
    (gaussEnergy Finset.univ (sourceGenerator (original s R seed).columns)
      (sourceGenerator_supported (original s R seed).columns)
      (original s R seed |>.coefficient s.η fixedBadMask s.t <| volume s) W H).re=
      normalizedGaussSource s R seed W H:=by
  unfold OriginalData.coefficient normalizedGaussSource sourceGaussEnergy
  rw [show (fun I:supportedColumns (original s R seed).columns=>
      (Real.sqrt <| volume s:ℂ)⁻¹*((original s R seed).beta I*
        CenteredMomentHeckeExpansion.rowWeight s.η fixedBadMask 1 1 s.t I))=
      (fun I:supportedColumns (original s R seed).columns=>(Real.sqrt <| volume s:ℂ)⁻¹*
        ((original s R seed).beta I*heightCoeff s.η s.t I)) by
    funext I
    rw [←heightCoeff_eq_fixed_rowWeight s.η s.t I (Finset.mem_filter.mp I.property).2]]
  exact gaussEnergy_central _ _ _ _ (volume s) (volume_pos s) W H

def activeInput :Input ι:={s with
  slots:=fun i=>s.slots i |>.filter fun I=>s.W i (𝒩 I/s.P i)≠0
  prime:=fun i I hI=>s.prime i I (Finset.mem_filter.mp hI).1
  coefficient_bound:=fun i I hI=>s.coefficient_bound i I (Finset.mem_filter.mp hI).1}

lemma original_active (R seed:HeckeIdeal):
    original (activeInput s) R seed=(original s R seed).active:=by
  unfold original OriginalData.active
  congr 1
  funext j
  cases j <;> rfl

lemma active_volume :volume (activeInput s)=volume s:=rfl

end OAI.SevenEighths.CenteredMomentFirstAnnularInput
