module

public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorNatural
public import OAI.NumberTheory.DirichletL.Moments.RayMaskedFloorCoefficients
public import OAI.NumberTheory.DirichletL.Moments.PlainPositiveEnergy
public import OAI.NumberTheory.DirichletL.Moments.AllocatedNaturalRadial

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentRayMaskedFloor

open HeckeFamily HeckeDyadic HeckeZeroSupremum QuadraticInitialBound CenteredMomentNaturalFixedRaySource CenteredMomentNaturalRowSource CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy CenteredMomentAllocatedNaturalSource CenteredMomentAllocatedNaturalRadial CenteredMomentPrimeSlot CenteredMomentOriginalRadialComparison CenteredMomentSecondHeightFamily CenteredExceptionalProfile

open CenteredMomentRadialEligibleEnergy (Radial)

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance : Finite (O⧸M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O⧸M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem masked_natural_pair_slots {α } [DecidableEq α]
    (F) (W) (a b) (ha : 0<a)
    (hWs : Function.support W⊆Set.Icc a b) (hW : ContDiff ℝ ∞ W)
    (a₀ b₀ ε : ℝ) (ha₀ : 0<a₀) (hb₀ : 0≤b₀) (hε : 0<ε)
    (Lmod Lslot loss lo hi κ : ℝ) (hLm : 0≤Lmod) (hLs : 0≤Lslot) (hloss : 0<loss)
    (hbeta : 51/100 ≤beta) (hκ : 2*beta-1≤κ) :
    ∃degree : ℕ,∃S : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧
    ∀η₀ : Character,∀ᶠZ : ℝ in atTop,
    ∀(θ : α→RayQuotient.Characters M H)(w σ v : α→ℝ)(t T : ℝ),
      (∀i∈F,0≤w i) → (∀i∈F,w i≤Lslot) →
      (∀i∈F,lo≤σ i) → (∀i∈F,σ i≤hi) → 0≤T → (∀i∈F,|v i|≤T) →
    ∀(η : Character)(Q : Ideal O)(r : Radial)(Qbound : ℝ)(R : Ideal O),R≠0 → Q≤M → 0≤Qbound →
      (∀z,r.keep z→z≠0) →
      (∀z,r.keep z→¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z) →
      (∀z,r.keep z→ (naturalCharacter η z).modulus.absNorm ≤Z^Lmod) →
      (∀z,r.keep z→ (naturalCharacter η z).modulus.absNorm ≤Qbound) →
    ∀(W₁ W₂ : 𝓢(ℝ,ℂ)),Function.support W₁ ⊆Set.Icc a₀ b₀ →
      Function.support W₂ ⊆Set.Icc a₀ b₀ →
    ∀X₁ X₂ : ℝ,0<X₁ → 0<X₂ →
      radialEnergy (fun z=>polynomial (excluded (naturalCharacter η z) R) false W₁ X₁ 0 0*
        polynomial (excluded (naturalCharacter η z) R) false W₂ X₂ 0 0*
        ∏i∈F,naturalSlot (excluded (naturalCharacter η z) R) (primePool M H b (Z^ w i))
          (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
            HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t) (Z^ w i))
        r.keep r.profile r.scale ≤
      C* R.radical.absNorm ^ε*diagonalControl r.profile*max 1 r.scale*
        (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ *
         S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*Qbound^4*
         (1+|t|+T)^degree*Z^(loss+κ* ∑i∈F,w i) := by
  obtain ⟨J,S,C,hC,hbound⟩ := show ∃degree : ℕ,∃S : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop, ∀(θ : α→RayQuotient.Characters M H)(w σ v : α→ℝ)(t T : ℝ), (∀i∈F,0≤w i) → (∀i∈F,w i≤Lslot) → (∀i∈F,lo≤σ i) → (∀i∈F,σ i≤hi) → 0≤T → (∀i∈F,|v i|≤T) → ∀(η : Character)(Q : Ideal O)(r : Radial)(Qbound : ℝ),Q≤M → 0≤Qbound → (∀z,r.keep z→z≠0) → (∀z,r.keep z→¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z) → (∀z,r.keep z→((naturalCharacter η z).modulus.absNorm:ℝ)≤Z^Lmod) → (∀z,r.keep z→((naturalCharacter η z).modulus.absNorm:ℝ)≤Qbound) → ∀(W₁ W₂ : 𝓢(ℝ,ℂ)),Function.support (W₁:ℝ→ℂ)⊆Set.Icc a₀ b₀ → Function.support (W₂:ℝ→ℂ)⊆Set.Icc a₀ b₀ → ∀X₁ X₂ : ℝ,0<X₁ → 0<X₂ → ∀A : Finset α,A⊆F → radialEnergy (fun z=>polynomial (naturalCharacter η z) false W₁ X₁ 0 0* polynomial (naturalCharacter η z) false W₂ X₂ 0 0* ∏i∈A,naturalSlot (naturalCharacter η z) (primePool M H b (Z^ w i)) (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t) (Z^ w i)) r.keep r.profile r.scale ≤ C*diagonalControl r.profile*max 1 r.scale* (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ * S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*Qbound^4* (1+|t|+T)^degree*Z^(loss+κ* ∑i∈F,w i) by
      obtain ⟨J,Cs,hCs,hslot⟩ := show ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop, ∀(θ : α→RayQuotient.Characters M H)(w σ v : α→ℝ)(t T : ℝ), (∀i∈F,0≤w i) → (∀i∈F,w i≤Lslot) → (∀i∈F,lo≤σ i) → (∀i∈F,σ i≤hi) → 0≤T → (∀i∈F,|v i|≤T) → ∀(η : Character)(z : OAI.SevenEighths.HeckeFamily.O),z≠0 → ∀N : NaturalRow η z, (N.character.modulus.absNorm:ℝ)≤Z^Lmod → ∀Q : Ideal OAI.SevenEighths.HeckeFamily.O,Q≤M → ¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z → ∀A : Finset α,A⊆F → ‖∏i∈A,naturalSlot N.character (primePool M H b (Z^ w i)) (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t) (Z^ w i)‖^2 ≤ C*(1+|t|+T)^degree*Z^(loss+κ* ∑i∈F,w i) by
          let el : ℝ := loss/(F.card+1)
          have hel : 0<el := by positivity
          obtain ⟨J,C,hC,hbound⟩ := show ∃degree : ℕ,∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop, ∀θ : RayQuotient.Characters M H, ∀P : ℝ,1≤P → P≤Z^Lslot → ∀η : Character,∀z : OAI.SevenEighths.HeckeFamily.O,z≠0 → ∀F : NaturalRow η z,(F.character.modulus.absNorm:ℝ)≤Z^Lmod → ∀Q : Ideal OAI.SevenEighths.HeckeFamily.O,Q≤M → ¬FixedInducingRow η (internalQ Q η₀) fixedBadMask 1 z → ∀σ t v : ℝ,lo≤σ → σ≤hi → ‖OAI.SevenEighths.CenteredMomentWholeSlotDeletion.normalizedSlot η fixedBadMask 1 z (primePool M H b P) (fun I=>idealCoeff (relativeCharacter M H hH η₀ θ) I* HeckePrimeAnnular.annularWeight W P σ v I) t P‖^2≤ C*(1+|t|+|v|)^degree*Z^el*P^κ by
              obtain ⟨degree,C,hC,hbound⟩:=natural_character_slot_bound M H hH W a b ha hWs hW
                Lmod Lslot el lo hi κ hLm hLs hel hbeta hκ
              refine ⟨degree,C,hC,?_⟩
              intro η₀
              filter_upwards [Filter.eventually_all.mpr (fun θ : RayQuotient.Characters M H=>
                    hbound (relativeCharacter M H hH η₀ θ))] with Z hz
              intro θ P hP hPcap η z hz0 F hcond Q hQM hex σ t v hσ hσhi
              exact hz θ P hP hPcap η z hz0 F hcond _
                (inf_le_left.trans hQM)
                (relativeCharacter_fixedQ M H hH η₀ θ (internalQ Q η₀) (inf_le_left.trans hQM) inf_le_right)
                hex σ t v hσ hσhi
          let C₀ := max 1 C
          have hC₀ : 1≤C₀ := le_max_left _ _
          refine ⟨J*F.card,C₀^F.card,pow_pos (zero_lt_one.trans_le hC₀) _,?_⟩
          intro η₀
          filter_upwards [hbound η₀,eventually_gt_atTop (1:ℝ)] with Z hz hZ
          intro θ w σ v t T hw hwL hσlo hσhi hT hv η z hz0 N hmod Q hQM hex A hAF
          have hZ0 := zero_lt_one.trans hZ
          have hslot (i : α) (hi : i∈A) :
              ‖naturalSlot N.character (primePool M H b (Z^ w i))
                (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
                  HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t) (Z^ w i)‖^2 ≤
              C₀*(1+|t|+T)^J *Z^(el+κ*w i) := by
            rw [natural_slot_eq N]
            apply (hz (θ i) (Z^ w i) (Real.one_le_rpow hZ.le (hw i (hAF hi)))
                  (Real.rpow_le_rpow_of_exponent_le hZ.le (hwL i (hAF hi))) η z hz0 N hmod Q hQM hex
                  (σ i) t (v i) (hσlo i (hAF hi)) (hσhi i (hAF hi))).trans
            rw [←Real.rpow_mul hZ0.le]
            calc
              _ ≤ C₀*(1+|t|+T)^J *Z^el*Z^(w i*κ) := by
                gcongr
                · exact le_max_right 1 C
                · exact hv i (hAF hi)
              _ = _ := by rw [mul_assoc,←Real.rpow_add hZ0]; ring
          rw [norm_prod,←Finset.prod_pow]
          apply (Finset.prod_le_prod₀ (fun i _=>sq_nonneg _) hslot).trans
          rw [Finset.prod_mul_distrib,Finset.prod_const,←Real.rpow_sum_of_pos hZ0]
          apply (mul_le_mul (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ (by linarith [abs_nonneg t]))) (Finset.card_le_card hAF))
            (Real.rpow_le_rpow_of_exponent_le hZ.le (show ∑i∈A,(el+κ*w i) ≤loss+κ* ∑i∈F,w i by
                rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
                have he : A.card*el≤loss := by
                  calc
                    _ ≤ _ := mul_le_mul_of_nonneg_right (show (A.card:ℝ)≤F.card+1 by exact_mod_cast (Finset.card_le_card hAF).trans (Nat.le_succ _)) hel.le
                    _ = _ := by dsimp [el]; field_simp
                nlinarith [Finset.sum_le_sum_of_subset_of_nonneg hAF (fun i hi _=>hw i hi)])) (by positivity) (by positivity)).trans_eq
          ring
      obtain ⟨S,Cp,hCp,hplain⟩ := OAI.SevenEighths.CenteredMomentPlainPositiveScale.global_positive_scale a₀ b₀ ha₀
      refine ⟨J,S,Cp^4*3^8*Cs,by positivity,?_⟩
      intro η₀
      filter_upwards [hslot η₀,eventually_gt_atTop 0] with Z hZ hZ0
      intro θ w σ v t T hw hwL hσlo hσhi hT hv η Q r Qbound hQM hQbound hz hex hmod hQ
        W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂ A hAF
      let E := Cs*(1+|t|+T)^J*Z^(loss+κ* ∑i∈F,w i)
      have hE : 0≤E := by positivity
      let B₁ := S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁
      let B₂ := S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂
      have hB₁ : 0≤B₁ := apply_nonneg _ _
      let B := Cp^2*(B₁*B₂)*Qbound^2*3^4*Real.sqrt E
      have hpoint (z : O) (hkeep : r.keep z) :
          ‖polynomial (naturalCharacter η z) false W₁ X₁ 0 0*
            polynomial (naturalCharacter η z) false W₂ X₂ 0 0*
            ∏i∈A,naturalSlot (naturalCharacter η z) (primePool M H b (Z^ w i))
              (heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
                HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t) (Z^ w i)‖≤B := by
        have hn := hz z hkeep
        have heq := naturalCharacter_eq η z hn
        have hnon : (naturalCharacter η z).residue≠1 := by
          rw [heq]
          exact CenteredMomentNonprincipalGate.actual_row_nonprincipal η
            (naturalRow η z hn).character (internalQ Q η₀) fixedBadMask 1 z
            (by simpa  using (naturalRow η z hn).element) (hex z hkeep)
        have hs := hZ θ w σ v t T hw hwL hσlo hσhi hT hv η z hn (naturalRow η z hn)
          (by simpa only [heq] using hmod z hkeep) Q hQM (hex z hkeep) A hAF
        rw [←heq] at hs
        rw [norm_mul,norm_mul]
        apply (mul_le_mul (mul_le_mul (by
            have he := hplain W₁ hs₁ _ hnon X₁ 0 hX₁
            apply he.trans
            simpa  using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hQ z hkeep) (mul_nonneg hCp.le hB₁)) (by norm_num)) (by
            have he := hplain W₂ hs₂ _ hnon X₂ 0 hX₂
            apply he.trans
            simpa  using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hQ z hkeep) (mul_nonneg hCp.le (apply_nonneg _ _))) (by norm_num)) (norm_nonneg _) (by positivity))
          ((Real.le_sqrt (norm_nonneg _) hE).mpr hs) (norm_nonneg _) (by positivity)).trans_eq
        ring
      apply (OAI.SevenEighths.CenteredMomentPlainGlobalEnergy.radial_bound_on_keep _ r B (by positivity) hpoint).trans_eq
      rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hE]
      ring
  obtain ⟨B,hB,hcoeff⟩ := slot_coefficient_bounds W a b lo hi ha hWs hW.continuous
  obtain ⟨Cd,hCd,hdelete⟩ := CenteredMomentCommonMaskRadialEnergy.actual_radial_shared_energy
    F (fun _=>b) (fun _=>B) (fun _ _=>hB.le) ε hε
  refine ⟨J,S,Cd*C,mul_pos hCd hC,?_⟩
  intro η₀
  filter_upwards [hbound η₀,eventually_gt_atTop 0] with Z hZ hZ0
  intro θ w σ v t T hw hwL hσlo hσhi hT hv η Q r Qbound R hR hQM hQbound hz hex hmod hQ
    W₁ W₂ hs₁ hs₂ X₁ X₂ hX₁ hX₂
  let E := C*diagonalControl r.profile*max 1 r.scale*
    (S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₁ *
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) W₂)^2*Qbound^4*
      (1+|t|+T)^J*Z^(loss+κ* ∑i∈F,w i)
  have hd := diagonalControl_nonneg r.profile
  have hp (i : α) (hi : i∈F) (I : Ideal O) (hI : I∈primePool M H b (Z^ w i)) : Prime I :=
    (Finset.mem_filter.mp hI).2.1
  have hc (i : α) (hi : i∈F) (I : Ideal O) (hI : I∈primePool M H b (Z^ w i)) :=
    hcoeff (relativeCharacter M H hH η₀ (θ i)) (Z^ w i) (σ i) (v i) t
      (Real.rpow_pos_of_pos hZ0 _) (hσlo i hi) (hσhi i hi) I (hp i hi I hI).ne_zero
  have he := hdelete (CompletedGauss.primeSupport R) (support_prime R) (naturalCharacter η)
    W₁ W₂ X₁ X₂ a₀ b₀ a₀ b₀ _
    (fun i=>heightCoefficient (fun I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I*
      HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) t)
    (fun i=>Z^ w i) r.keep r.profile r.scale E hX₁ hX₂ hb₀ hb₀ hs₁ hs₂ hp
    (fun _ _=>Real.rpow_pos_of_pos hZ0 _) (fun i hi I hI=>(hc i hi I hI).1)
    (fun i hi I hI=>(hc i hi I hI).2) r.scale_pos r.nonneg (by positivity) ?_
  · rw [primeSupport_product_radical R hR] at he
    exact he.trans_eq (by ring)
  · intro D₁ hD₁ D₂ hD₂ A hA
    have hn (D : Finset (Ideal O)) (hD : D∈(CompletedGauss.primeSupport R).powerset) :
        0<(Ideal.absNorm (∏I∈D,I):ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Finset.prod_ne_zero_iff.mpr (fun I hi=>(support_prime R I (Finset.mem_powerset.mp hD hi)).ne_zero)))
    exact hZ θ w σ v t T hw hwL hσlo hσhi hT hv η Q r Qbound hQM hQbound hz hex hmod hQ
      W₁ W₂ hs₁ hs₂ _ _ (div_pos hX₁ (hn D₁ hD₁)) (div_pos hX₂ (hn D₂ hD₂))
      _ Finset.sdiff_subset
