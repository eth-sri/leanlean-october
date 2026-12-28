module

public import OAI.NumberTheory.DirichletL.Energy.FirstGaussianProfileWeights
public import OAI.NumberTheory.DirichletL.Energy.WidthSchedule
public import OAI.NumberTheory.DirichletL.Energy.Bands

public section

namespace OAI

open Filter

open scoped ContDiff

namespace SevenEighths.CenteredMomentEnergyWidthFloor

open HeckeFamily CenteredMomentEnergyState CenteredMomentEnergyBands CenteredMomentEnergyWidthSchedule CenteredMomentNaturalFixedRaySource QuadraticInitialBound

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

variable (M:Ideal O)[NeZero M]

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

theorem actual_joint_floor (Mcap B κ ε)(hMcap:0≤Mcap)(hB:0≤B)
    (hκ0:0≤κ)(hε:0<ε)
    (W)(aslot bslot)(haslot:0<aslot)
    (hWs:Function.support W⊆Set.Icc aslot bslot)(hW:ContDiff ℝ ∞ W)
    (a b bΦ Bmask L lo hi)(ha:0<a)(hb:0≤b)(hbΦ:0<bΦ)(hmask:0≤Bmask)
    (hbeta: 51/100 ≤HeckeZeroSupremum.beta)(hκ:2*HeckeZeroSupremum.beta-1≤κ):
    ∃degree,∃S,∃Czero Cpositive,0<Czero ∧ 0<Cpositive ∧
      ∀η₀,∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Q,Q≤M→
        ZeroAt (internalQ Q η₀) a b bΦ Bmask L (width Mcap B ε 0)
          (loss Mcap B ε 0) Z degree S Czero ∧
        PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L (mesh Mcap B κ ε) lo hi
          (width Mcap B ε 0) (loss Mcap B ε 0) κ Z η₀ Q degree S Cpositive :=by
  have hs:=bounds Mcap B κ ε hMcap hB hκ0 hε
  have hr:=hs.2.2.2.1
  obtain ⟨Jzero,Szero,Czero,hCzero,hzero⟩:=show ∃degree:ℕ,∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀Q:Ideal HeckeFamily.O,ZeroBound Q a b bΦ Bmask (reserve Mcap B ε /16) (reserve Mcap B ε) degree S C 1 by
      let e:ℝ:= reserve Mcap B ε /(4*(Bmask+1))
      have he:0<e:=by positivity
      have hbudget:e*Bmask+4*(reserve Mcap B ε /16)≤ reserve Mcap B ε :=by
        have hcost:e*Bmask≤ reserve Mcap B ε /4:=by
          have hid:e*(Bmask+1)= reserve Mcap B ε /4:=by grind
          linarith
        linarith
      obtain ⟨degree,S,C,hC,hfloor⟩:=OAI.SevenEighths.CenteredMomentNaturalMaskedFloor.natural_masked_floor a b e ha hb he
      refine ⟨degree,S,C*bΦ^4,mul_pos hC (pow_pos hbΦ _),?_⟩
      intro Q Z hZ₀ s hQ hs p t X₁ X₂ hX₁ hX₂
      have hZ:=s.base_ge_one
      have hZ0 := zero_lt_one.trans_le hZ
      have hrad: s.puncture.radical.absNorm^e≤Z^(Bmask*e):=by
        rw [Real.rpow_mul hZ0.le]
        exact Real.rpow_le_rpow (by positivity) s.radical_bound he.le
      rw [s.plainEnergy_eq_zero]
      apply (hfloor (p.profile 0) (p.profile 1) (p.support 0) (p.support 1)
            s.character s.fixedModulus s.puncture s.radial bΦ s.puncture_ne_zero hbΦ.le
            s.radial_support s.row_ne_zero s.nonexceptional Z s.rowWidth s.characterWidth
            _ t X₁ X₂ hZ s.row_nonneg s.character_nonneg s.scale_eq hs hX₁ hX₂ s.modulus_bound).trans
      have hd:=diagonalControl_nonneg s.radial.profile
      change C*s.puncture.radical.absNorm^e*bΦ^4*diagonalControl s.radial.profile*
        p.control S ^2*(1+‖t‖)^degree*Z^(s.width+4*(reserve Mcap B ε /16))≤_
      calc
        _≤C*Z^(Bmask*e)*bΦ^4*diagonalControl s.radial.profile*
          p.control S ^2*(1+‖t‖)^degree*Z^(s.width+4*(reserve Mcap B ε /16)):=by gcongr
        _= C*bΦ^4*diagonalControl s.radial.profile* p.control S ^2*(1+‖t‖)^degree *
          (Z^(Bmask*e)*Z^(s.width+4*(reserve Mcap B ε /16))):=by ring
        _≤_:=mul_le_mul_of_nonneg_left (by
            rw [←Real.rpow_add hZ0]
            apply Real.rpow_le_rpow_of_exponent_le hZ
            linarith) (by positivity)
  obtain ⟨Jpositive,Spositive,Cpositive,hCpositive,hpositive⟩:=show ∃degree:ℕ,∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀η₀:Character,∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Q:Ideal O,Q≤M→ PositiveAt (α:=α) M H hH W bslot a b bΦ Bmask L (mesh Mcap B κ ε) lo hi (reserve Mcap B ε /16) (reserve Mcap B ε) κ Z η₀ Q degree S C by
      have hs (T:Finset α):=show ∃degree : ℕ,∃S : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀η₀ : Character,∀ᶠZ : ℝ in atTop, ∀(θ : T→RayQuotient.Characters M H)(w σ v : T→ℝ)(t T : ℝ), (∀i,0≤w i) → (∀i,w i≤ mesh Mcap B κ ε) → (∀i,lo≤σ i) → (∀i,σ i≤hi) → 0≤T → (∀i,|v i|≤T) → ∀(Q : Ideal O),Q≤M → ∀s : NaturalState Z Bmask bΦ, s.fixedModulus=internalQ Q η₀ → s.width≤ reserve Mcap B ε /16 → 6*κ* ∑i,w i ≤s.width → ∀p : OAI.SevenEighths.CenteredMomentFiniteProfileExceptional.Profiles a b,∀X₁ X₂ : ℝ,0<X₁ → 0<X₂ → OAI.SevenEighths.CenteredMomentInductionEnergy.energy s.character s.mask 1 t (p.profile 0) (p.profile 1) (fun i=>OAI.SevenEighths.CenteredMomentPrimeSlot.primePool M H bslot (Z^ w i)) (fun i I=>idealCoeff (relativeCharacter M H hH η₀ (θ i)) I* HeckePrimeAnnular.annularWeight W (Z^ w i) (σ i) (v i) I) (fun i=>Z^ w i) X₁ X₂ s.radial.keep s.radial.profile s.radial.scale ≤ C*diagonalControl s.radial.profile* p.control S ^2*(1+|t|+T)^degree*Z^(s.width+ reserve Mcap B ε) by
          let e : ℝ := reserve Mcap B ε /(4*(Bmask+1))
          have he : 0<e := by positivity
          have hcost : Bmask*e≤ reserve Mcap B ε /4 := by
            have hid : e*(Bmask+1)= reserve Mcap B ε /4 := by grind
            linarith
          obtain ⟨J,S,C,hC,hfloor⟩ := OAI.SevenEighths.CenteredMomentRayMaskedFloor.natural_masked_positive_floor (α:=T) M H hH W aslot bslot haslot hWs hW
            a b e ha hb he (reserve Mcap B ε /16) (mesh Mcap B κ ε) (reserve Mcap B ε /4) lo hi κ bΦ (by positivity) hbΦ.le hs.2.2.2.2.1.le
            (by positivity) hbeta hκ
          refine ⟨J,S,C*bΦ^4,mul_pos hC (pow_pos hbΦ _),?_⟩
          intro η₀
          filter_upwards [hfloor η₀] with Z hZ
          intro θ w σ v t T hw hwL hσlo hσhi hT hv Q hQM s hQ hs hslots p X₁ X₂ hX₁ hX₂
          have hZ1 := s.base_ge_one
          have hZ0 := zero_lt_one.trans_le hZ1
          have hrad : (s.puncture.radical.absNorm:ℝ)^e≤Z^(Bmask*e) := by
            rw [Real.rpow_mul hZ0.le]
            exact Real.rpow_le_rpow (by positivity) s.radical_bound he.le
          have hex (z : O) (hz : s.radial.keep z) :
              ¬CenteredExceptionalProfile.FixedInducingRow s.character (internalQ Q η₀)
                (OAI.SevenEighths.CenteredMomentSecondHeightFamily.fixedBadMask*ConcretePrimeRowBridge.idealGenerator s.puncture) 1 z := by
            rw [←hQ]
            exact s.nonexceptional z hz
          have hwidth : s.rowWidth≤s.width := by dsimp [NaturalState.width]; linarith [s.character_nonneg]
          have hbudget : Bmask*e+(s.rowWidth+4*(reserve Mcap B ε /16)+ reserve Mcap B ε /4+κ* ∑i,w i)≤s.width+ reserve Mcap B ε := by
            linarith
          have hpow : Z^(Bmask*e)*Z^(s.rowWidth+4*(reserve Mcap B ε /16)+ reserve Mcap B ε /4+κ* ∑i,w i)≤Z^(s.width+ reserve Mcap B ε) := by
            rw [←Real.rpow_add hZ0]
            gcongr
          have hd := diagonalControl_nonneg s.radial.profile
          apply (hZ θ w σ v t T hw hwL hσlo hσhi hT hv s.character Q s.radial s.puncture
                s.puncture_ne_zero hQM s.row_ne_zero hex s.radial_support s.rowWidth s.characterWidth
                (reserve Mcap B ε /16) s.row_nonneg s.character_nonneg hs le_rfl s.scale_eq s.modulus_bound
                (p.profile 0) (p.profile 1) (p.support 0) (p.support 1) X₁ X₂ hX₁ hX₂).trans
          change C*s.puncture.radical.absNorm^e*diagonalControl s.radial.profile*bΦ^4*
            p.control S ^2*(1+|t|+T)^J*Z^(s.rowWidth+4*(reserve Mcap B ε /16)+ reserve Mcap B ε /4+κ* ∑i,w i)≤_
          calc
            _ ≤ C*Z^(Bmask*e)*diagonalControl s.radial.profile*bΦ^4*
              p.control S ^2*(1+|t|+T)^J*Z^(s.rowWidth+4*(reserve Mcap B ε /16)+ reserve Mcap B ε /4+κ* ∑i,w i) := by gcongr
            _ = C*bΦ^4*diagonalControl s.radial.profile* p.control S ^2*(1+|t|+T)^J *
              (Z^(Bmask*e)*Z^(s.rowWidth+4*(reserve Mcap B ε /16)+ reserve Mcap B ε /4+κ* ∑i,w i)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
      choose J S C hC hbound using hs
      let S₀:Finset (ℕ×ℕ):=Finset.univ.biUnion S
      let C₀:ℝ:=1+∑T:Finset α,C T
      have hC₀:0<C₀:=by
        have hh:=Finset.sum_nonneg (fun T (_:T∈Finset.univ)=>(hC T).le)
        positivity
      refine ⟨∑T:Finset α,J T,S₀,C₀,hC₀,?_⟩
      intro η₀
      filter_upwards [Filter.eventually_all.mpr (fun T=>hbound T η₀),eventually_gt_atTop 1] with Z hZ hZ1
      refine ⟨hZ1,?_⟩
      intro Q hQM T θ w σ v t height hw hwL hσlo hσhi hheight hv s hQ hs p X₁ X₂ hX₁ hX₂ hcap₁ hcap₂ hcapacity
      have hsub:S T⊆S₀:=by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_univ _,hx⟩
      have hpc:p.control (S T)≤p.control S₀:=by
        unfold OAI.SevenEighths.CenteredMomentFiniteProfileExceptional.Profiles.control
        exact mul_le_mul (Seminorm.le_def.mp (Finset.sup_mono hsub) (p.profile 0))
          (Seminorm.le_def.mp (Finset.sup_mono hsub) (p.profile 1))
          (OAI.SevenEighths.CenteredMomentFiniteProfileExceptional.sourceControl_nonneg _ _) (OAI.SevenEighths.CenteredMomentFiniteProfileExceptional.sourceControl_nonneg _ _)
      have hc:C T≤C₀:=by
        linarith [Finset.single_le_sum (fun T _=>(hC T).le) (Finset.mem_univ T)]
      have hpow:(1+|t|+height)^ J T ≤(1+|t|+height)^ ∑T:Finset α,J T :=
        pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ T))
      have hd:=diagonalControl_nonneg s.radial.profile
      have hpt:=p.control_nonneg (S T)
      apply (hZ T θ w σ v t height hw hwL hσlo hσhi hheight hv Q hQM s hQ hs (by linarith [length_nonneg Z X₁ hZ1,length_nonneg Z X₂ hZ1]) p X₁ X₂ hX₁ hX₂).trans
      gcongr
  refine ⟨Jzero+Jpositive,Szero∪Spositive,Czero,Cpositive,hCzero,hCpositive,?_⟩
  intro η₀
  filter_upwards [hpositive η₀] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Q hQM
  rw [width_zero,loss_zero]
  constructor
  · intro s hQ hwidth p t X₁ X₂ hX₁ hX₂ _ _
    have hp:=OAI.SevenEighths.CenteredMomentEnergyFirstGaussianProfileWeights.control_mono p (Finset.subset_union_left (s₁:=Szero) (s₂:=Spositive))
    have hpn:=p.control_nonneg Szero
    have hd:=diagonalControl_nonneg s.radial.profile
    have ht:(1+‖t‖)^Jzero≤(1+‖t‖)^(Jzero+Jpositive):=
      pow_le_pow_right₀ (by simp) (Nat.le_add_right _ _)
    apply (hzero _ Z hZ.1.le s hQ hwidth p t X₁ X₂ hX₁ hX₂).trans
    gcongr
    exact Real.rpow_nonneg (zero_le_one.trans hZ.1.le) _
  · intro T θ w σ v t height hw hwL hσlo hσhi hheight hv s hQ hwidth
      p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcap
    have hp:=OAI.SevenEighths.CenteredMomentEnergyFirstGaussianProfileWeights.control_mono p (Finset.subset_union_right (s₁:=Szero) (s₂:=Spositive))
    have hpn:=p.control_nonneg Spositive
    have hd:=diagonalControl_nonneg s.radial.profile
    have ht:(1+|t|+height)^Jpositive≤(1+|t|+height)^(Jzero+Jpositive):=
      pow_le_pow_right₀ (by linarith [abs_nonneg t]) (Nat.le_add_left _ _)
    apply (hZ.2 Q hQM T θ w σ v t height hw hwL hσlo hσhi hheight hv
          s hQ hwidth p X₁ X₂ hX₁ hX₂ hc₁ hc₂ hcap).trans
    gcongr
    exact Real.rpow_nonneg (zero_le_one.trans hZ.1.le) _
