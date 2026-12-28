module

public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorSource

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentRayMaskedFloor

open HeckeFamily HeckeZeroSupremum QuadraticInitialBound ConcreteTraceCRT CenteredMomentNaturalFixedRaySource CenteredMomentNaturalRowSource CenteredMomentAllocatedNaturalRadial CenteredMomentPrimeSlot CenteredMomentSecondHeightFamily CenteredExceptionalProfile

open CenteredMomentRadialEligibleEnergy (Radial)

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem natural_masked_positive_floor {α } [Fintype α] [DecidableEq α] (W) (a b) (ha : 0<a)
    (hWs : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (a₀ b₀ ε : ℝ) (ha₀ : 0<a₀) (hb₀ : 0≤b₀) (hε : 0<ε)
    (L Lslot loss lo hi κ bΦ) (hL : 0≤L) (hbΦ : 0≤bΦ) (hLs : 0≤Lslot) (hloss : 0<loss)
    (hbeta : 51/100 ≤beta) (hκ : 2*beta-1≤κ) :
    ∃degree : ℕ,∃S : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧
    ∀η₀ : Character,∀ᶠZ : ℝ in atTop,
    ∀(θ : α→RayQuotient.Characters M H)(w σ v : α→ℝ)(t T : ℝ),
      (∀i,0≤w i) → (∀i,w i≤Lslot) →
      (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤T → (∀i,|v i|≤T) →
    ∀(η : Character)(Q : Ideal O)(r : Radial)(R : Ideal O),R≠0 → Q≤M →
      (∀z,r.keep z→z≠0) →
      (∀z,r.keep z→¬FixedInducingRow η (internalQ Q η₀) (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 z) →
      Function.support r.profile ⊆Set.Iic bΦ →
    ∀(m q ρ : ℝ),0≤m → 0≤q → m+q≤ρ → ρ≤L → r.scale=Z^m →
      η.modulus.absNorm ≤Z^q →
    ∀(W₁ W₂ : 𝓢(ℝ,ℂ)),Function.support W₁ ⊆Set.Icc a₀ b₀ →
      Function.support W₂ ⊆Set.Icc a₀ b₀ →
    ∀X₁ X₂ : ℝ,0<X₁ → 0<X₂ →
      CenteredMomentInductionEnergy.energy η (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 t
        W₁ W₂ (fun i=>primePool M H b (Z^ w i))
        (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
          HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I)
        (fun i=>Z^ w i) X₁ X₂ r.keep r.profile r.scale ≤
      C* R.radical.absNorm ^ε*diagonalControl r.profile*bΦ^4*
        (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ *
         S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*
         (1+|t|+T)^degree*Z^(m+4*ρ+loss+κ* ∑i,w i) := by
  obtain ⟨J,S,C,hC,hbound⟩ := show ∃degree : ℕ,∃S : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop, ∀(θ : α→RayQuotient.Characters M H)(w σ v : α→ℝ)(t T : ℝ), (∀i,0≤w i) → (∀i,w i≤Lslot) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤T → (∀i,|v i|≤T) → ∀(η : Character)(Q : Ideal O)(r : Radial)(Qbound : ℝ)(R : Ideal O),R≠0 → Q≤M → 0≤Qbound → (∀z,r.keep z→z≠0) → (∀z,r.keep z→¬FixedInducingRow η (internalQ Q η₀) (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 z) → (∀z,r.keep z→((naturalCharacter η z).modulus.absNorm:ℝ)≤Z^(L+1)) → (∀z,r.keep z→((naturalCharacter η z).modulus.absNorm:ℝ)≤Qbound) → ∀(W₁ W₂ : 𝓢(ℝ,ℂ)),Function.support (W₁:ℝ→ℂ)⊆Set.Icc a₀ b₀ → Function.support (W₂:ℝ→ℂ)⊆Set.Icc a₀ b₀ → ∀X₁ X₂ : ℝ,0<X₁ → 0<X₂ → CenteredMomentInductionEnergy.energy η (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 t W₁ W₂ (fun i=>primePool M H b (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i=>Z^ w i) X₁ X₂ r.keep r.profile r.scale ≤ C*(R.radical.absNorm:ℝ)^ε*diagonalControl r.profile*max 1 r.scale* (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*Qbound^4* (1+|t|+T)^degree*Z^(loss+κ* ∑i,w i) by
      obtain ⟨J,S,C,hC,hbound⟩ := masked_natural_pair_slots M H hH (Finset.univ : Finset α)
        W a b ha hWs hW a₀ b₀ ε ha₀ hb₀ hε (L+1) Lslot loss lo hi κ (by linarith) hLs hloss hbeta hκ
      obtain ⟨n,T₀,Ct,hCt,ht⟩ :=
        CenteredMomentFiniteProfileExceptional.normPowerProfile_source_control a₀ b₀ ha₀ S
      refine ⟨4*n+J,T₀,C*Ct^4,by positivity,?_⟩
      intro η₀
      filter_upwards [hbound η₀,eventually_gt_atTop (0:ℝ)] with Z hZ hZ0
      intro θ w σ v t T hw hwL hσlo hσhi hT hv η Q r Qbound R hR hQM hQbound hz hex hmod hQ
        W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂
      have hexbase (z : O) (hk : r.keep z) :
          ¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z := by
        intro hh
        apply hex z hk
        exact (CenteredMomentFixedRowMask.fixedInducingRow_mul_mask_iff η (internalQ Q η₀)
          fixedBadMask (ConcretePrimeRowBridge.idealGenerator R) 1 z fixedBadMask_ne_zero
          (ConcretePrimeRowBridge.idealGenerator_ne_zero R hR) one_ne_zero (hz z hk)
          (dvd_mul_right _ _) (dvd_mul_left _ _)).mpr hh
      let V₁ := CenteredMomentLattice.normPowerProfile W₁ a₀ b₀ ha₀ hs₁ (W₁.smooth ⊤) t
      let V₂ := CenteredMomentLattice.normPowerProfile W₂ a₀ b₀ ha₀ hs₂ (W₂.smooth ⊤) t
      rw [show CenteredMomentInductionEnergy.energy η (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 t W₁ W₂ (fun i=>primePool M H b (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i=>Z^ w i) X₁ X₂ r.keep r.profile r.scale = OAI.SevenEighths.CenteredMomentOriginalRadialComparison.radialEnergy (fun z=>OAI.SevenEighths.HeckeDyadic.polynomial (excluded (naturalCharacter η z) R) false V₁ X₁ 0 0* OAI.SevenEighths.HeckeDyadic.polynomial (excluded (naturalCharacter η z) R) false V₂ X₂ 0 0* ∏i,OAI.SevenEighths.CenteredMomentCommonMaskExpansion.naturalSlot (excluded (naturalCharacter η z) R) (primePool M H b (Z^ w i)) (OAI.SevenEighths.CenteredMomentCommonMaskEnergy.heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t) (Z^ w i)) r.keep r.profile r.scale by
          unfold CenteredMomentInductionEnergy.energy OAI.SevenEighths.CenteredMomentOriginalRadialComparison.radialEnergy
          apply tsum_congr
          intro z
          by_cases hk : r.keep z
          · simp only [hk,ite_true]
            rw [OAI.SevenEighths.CenteredMomentCommonMaskEnergy.original_positive_normalized (naturalRow η z (hz z hk)) R hR W₁ W₂
              a₀ b₀ a₀ b₀ ha₀ ha₀ hs₁ hs₂ (W₁.smooth ⊤) (W₂.smooth ⊤)
              _ _ _ (fun i=>Real.rpow_pos_of_pos hZ0 _) t X₁ X₂ hX₁ hX₂, norm_mul,norm_mul,OAI.SevenEighths.CenteredMomentCommonMaskEnergy.positive_height_phase_norm X₁ t hX₁,
              OAI.SevenEighths.CenteredMomentCommonMaskEnergy.positive_height_phase_norm X₂ t hX₂,one_mul,one_mul,naturalCharacter_eq η z (hz z hk)]
          · simp only [hk,ite_false]]
      apply (hZ θ w σ v t T (fun i _=>hw i) (fun i _=>hwL i)
            (fun i _=>hσlo i) (fun i _=>hσhi i) hT (fun i _=>hv i)
            η Q r Qbound R hR hQM hQbound hz hexbase hmod hQ V₁ V₂ ((CenteredMomentTwist.normPowerProfile_support W₁ a₀ b₀ ha₀ hs₁ (W₁.smooth ⊤) t).trans hs₁) ((CenteredMomentTwist.normPowerProfile_support W₂ a₀ b₀ ha₀ hs₂ (W₂.smooth ⊤) t).trans hs₂) X₁ X₂ hX₁ hX₂).trans
      have hprod : (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V₁ *
          S.sup (schwartzSeminormFamily ℝ ℝ ℂ) V₂)^2 ≤
          Ct^4*(T₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁*
            T₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2 *(1+|t|+T)^(4*n) := by
        calc
          _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
                (mul_le_mul (ht W₁ hs₁ t) (ht W₂ hs₂ t) (apply_nonneg _ _) (by positivity)) 2
          _ = Ct^4*(T₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁*
            T₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2 *(1+‖t‖)^(4*n) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (show (1+‖t‖)^(4*n)≤(1+|t|+T)^(4*n) by
              apply pow_le_pow_left₀ (by positivity)
              rw [Real.norm_eq_abs]
              linarith) (by positivity)
      have hd := diagonalControl_nonneg r.profile
      calc
        _ ≤ C*R.radical.absNorm^ε*diagonalControl r.profile*max 1 r.scale*
          (Ct^4*(T₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁*
            T₀.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2 *(1+|t|+T)^(4*n))*Qbound^4*
          (1+|t|+T)^J*Z^(loss+κ* ∑i,w i) := by gcongr
        _ = _ := by ring
  let Fc : ℝ := fixedConductorFactor
  have hFc : 0<Fc := by
    unfold Fc fixedConductorFactor
    norm_cast
    apply Nat.mul_pos
    · exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr fixedBadMask_ne_zero))
    simp
  refine ⟨J,S,C*Fc^4,by positivity,?_⟩
  intro η₀
  filter_upwards [hbound η₀,eventually_ge_atTop (Fc*bΦ),eventually_ge_atTop 1] with Z hZ hconst hZ1
  intro θ w σ v t T hw hwL hσlo hσhi hT hv η Q r R hR hQM hz hex hsΦ
    m q ρ hm hq hρ hρL hscale hη W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂
  have hZ0 := zero_lt_one.trans_le hZ1
  let r' : Radial := {r with keep := fun z=>r.keep z ∧ r.profile (‖eisEmbedding z‖^2/r.scale)≠0}
  have hmod (z : O) (hk : r'.keep z) :
      (naturalCharacter η z).modulus.absNorm ≤Fc*bΦ*Z^ρ := by
    have hn := hz z hk.1
    rw [naturalCharacter_eq η z hn]
    apply ((naturalRow η z hn).modulus_power_bound Z q m bΦ hZ0 hbΦ hη (by
            rw [←ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span,←hscale]
            exact (div_le_iff₀ r.scale_pos).mp (hsΦ hk.2))).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hFc.le hbΦ)
    exact Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith)
  have hcap (z : O) (hk : r'.keep z) :
      (naturalCharacter η z).modulus.absNorm ≤Z^(L+1) := by
    apply (hmod z hk).trans
    calc
      _ ≤ _ := mul_le_mul hconst (Real.rpow_le_rpow_of_exponent_le hZ1 hρL)
        (Real.rpow_nonneg hZ0.le _) hZ0.le
      _ = _ := by rw [Real.rpow_add hZ0,Real.rpow_one]; ring
  have he := hZ θ w σ v t T hw hwL hσlo hσhi hT hv η Q r'
    _ R hR hQM (by positivity) (fun z hk=>hz z hk.1)
    (fun z hk=>hex z hk.1) hcap hmod W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂
  rw [show CenteredMomentInductionEnergy.energy η (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 t W₁ W₂ (fun i=>primePool M H b (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i=>Z^ w i) X₁ X₂ r'.keep r'.profile r'.scale = CenteredMomentInductionEnergy.energy η (fixedBadMask*ConcretePrimeRowBridge.idealGenerator R) 1 t W₁ W₂ (fun i=>primePool M H b (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i=>Z^ w i) X₁ X₂ r.keep r.profile r.scale by
      unfold CenteredMomentInductionEnergy.energy
      apply tsum_congr
      intro z
      by_cases hk : r.keep z
      · by_cases hp : r.profile (‖eisEmbedding z‖^2/r.scale)=0
        · simp [r',hk,hp]
        · simp [r',hk,hp]
      · simp [r',hk]] at he
  dsimp only [r'] at he
  rw [hscale,max_eq_right (Real.one_le_rpow hZ1 hm)] at he
  rw [hscale]
  apply he.trans_eq
  calc
    _ = C*Fc^4*R.radical.absNorm^ε*diagonalControl r.profile*bΦ^4*
      (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*
      (1+|t|+T)^J *(Z^m*(Z^ρ)^4*Z^(loss+κ* ∑i,w i)) := by ring
    _ = _ := by rw [show Z^m*(Z^ρ)^4*Z^(loss+κ* ∑i,w i)=Z^(m+4*ρ+loss+κ* ∑i,w i) by
        rw [←Real.rpow_natCast,←Real.rpow_mul hZ0.le,←Real.rpow_add hZ0,←Real.rpow_add hZ0]
        ring]
