module

public import OAI.NumberTheory.DirichletL.Moments.FirstAnnularGeometry
public import OAI.NumberTheory.DirichletL.Moments.AmplificationRadicalChoice

public section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentFirstAnnularAmplification

open HeckeFamily CanonicalQuadraticSieve ConcretePrimeRowBridge CenteredMomentFirstAmplificationChoice CenteredMomentAmplificationRadicalFamily CenteredMomentAmplifiedRetainedRadius CenteredMomentAmplificationActiveFactor CenteredMomentPrimePool CenteredMomentPrimeElements CenteredMomentGaussEnergy CenteredMomentSourceRow CenteredMomentSectorLocalization CenteredMomentFirstScale CenteredMomentChildRows

local notation "O"=>ActualEisensteinCubic.O

theorem eventually_annular_amplification_common {ι } [Fintype ι]
    (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)
    (hH : RayOrthogonality.globalUnits M≤H)
    (Sbad : Finset (Ideal O)) (hbad : fixedBadPrimes⊆Sbad)
    (sigma loss BR Bs Mmax b eta Csec xi reserve : ℝ)
    (hsigma : 0<sigma) (hloss : 0<loss) (hM : 0≤Mmax) (hb : 0≤b) (hgap : eta<sigma/6)
    (hC : 1≤Csec) (hxi : 0≤xi) (hreserve : 0<reserve) :
    ∀ᶠ Z : ℝ in atTop, 1<Z ∧
      let P := primePool M H Sbad (1/2) 1 (Z^(sigma/3))
      P.Nonempty ∧ Z^(sigma/3-loss)≤ P.card ∧
      ∀ (η : Character) (m : O),m≠0 → ConcretePrimeRowBridge.goodLambda∣m → 2 ∣m →
      ∃ τ : elementPool P → Fin 3 → RayFourExpansion.RayCharacter → Character,
        (∀ (p : elementPool P) i χ,(τ p i χ).modulus.absNorm≤
          radicalBound (childCharacter η χ) m p.val (errorMovingExponent (errorIndex i))) ∧
        ∀ (D : OriginalData ι),
          (∀ i,∀ I∈D.S i,I≠0) → (∀ i,∀ I∈D.S (Sum.inl i),Prime I) →
          (∀ i,Function.support (D.slot i)⊆Set.Iic b) →
          ∀ (z : ι→ℝ),(∀i,z i≤eta) → (∀i,D.lengths i=Z^ z i) →
          D.R≠0 → D.s≠0 → Ideal.absNorm D.R ≤Z^BR → Ideal.absNorm D.s ≤Z^Bs →
          ∀ (t T d cLog : ℝ),0<T →
          ∀ (I J E : Ideal O),E≠0 → ∀ (K X Tsec : ℝ),0<K → 0<X →
          Tsec≤Csec*firstNominalScale I J E K X →
          ∀ (H0 : ℝ),0<H0 → H0≤4*frequencyRadius Tsec Z xi →
          8*H0≤Z^Mmax →
          (gaussEnergy Finset.univ (sourceGenerator D.columns)
            (sourceGenerator_supported D.columns) (D.coefficient η m t T)
            CenteredMomentFirstAnnularMajorant.profile H0).re≤
            56/ P.card *
              ((Mmax+2*sigma)/(sigma/6) *
                (gaussEnergy Finset.univ (sourceGenerator D.columns)
                  (sourceGenerator_supported D.columns) (D.coefficient η m t T) ballProfile
                  (mainCommonRadius Z d (nominalLog I J E K X Z) cLog sigma
                    (frequencyLoss Z (32*Csec) xi) reserve)).re+
                ∑p : elementPool P,∑i : Fin 3,D.active.childEnergy (τ p i) p (errorIndex i) t T
                  (errorCommonRadius Z d (nominalLog I J E K X Z) cLog sigma
                    (frequencyLoss Z (32*Csec) xi) reserve p (errorIndex i+1))) := by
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
  have hsec' :32*Tsec≤ 32*Csec *firstNominalScale I J E K X:=by nlinarith
  have hbnd:=CenteredMomentFirstAnnularGeometry.common_bound_auto Finset.univ
    (sourceGenerator D.columns) (sourceGenerator_supported D.columns)
    (D.coefficient η m t T) H0 _ hH0 (fun j hj=>
      henergy D hS hprime hsupp z hz hlen hR0 hs0 hR hs t T d cLog hT
        I J E hE K X _ hK hX hsec' j
        (show Retained (OAI.SevenEighths.CenteredMomentSectorLocalization.frequencyRadius (32 * Tsec) Z xi) j by
            have hR : 8*H0≤ OAI.SevenEighths.CenteredMomentSectorLocalization.frequencyRadius (32 * Tsec) Z xi := (by
                  unfold frequencyRadius at houter ⊢
                  nlinarith)
            have h := ((OAI.SevenEighths.CenteredMomentFirstAnnularMajorant.bands_scale H0 hH0 j hj).2.trans hR)
            refine ⟨dyadicScale j/2, by exact div_pos (dyadicScale_pos j) (by norm_num), by linarith [dyadicScale_pos j], ?_⟩
            apply subset_closure
            change dyadicWeight j (dyadicScale j/2)≠0
            rw [dyadicWeight,show dyadicScale j/2 /dyadicScale j= 1/2 by field_simp [ne_of_gt (dyadicScale_pos j)],annulus,cutoff_one _ (by norm_num)]
            norm_num [cutoff_zero])
        (CenteredMomentFirstAnnularGeometry.bands_log_cap H0 Z Mmax hH0 hZ hcap j hj))
  convert hbnd using 1 ; ring
