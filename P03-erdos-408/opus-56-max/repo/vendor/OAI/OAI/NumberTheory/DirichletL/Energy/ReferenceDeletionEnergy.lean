module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceWeightedEnergy
public import OAI.NumberTheory.DirichletL.Energy.ReferenceDeletionBudget

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyReferenceDeletionEnergy

open HeckeDyadic ConcreteTraceCRT CenteredMomentEnergyState CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceSource CenteredMomentEnergyReferenceWeightedEnergy CenteredMomentAllocatedNaturalRadial CenteredMomentNaturalRowSource CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy CenteredMomentOriginalRadialComparison CenteredMomentRadialPolynomialEnergy CenteredMomentCommonMaskRadialEnergy CenteredMomentInductionEnergy

local notation "O"=>HeckeFamily.O

variable {α:Type*}[Fintype α][DecidableEq α]

theorem original_energy_weighted_deletion (bslot M:α→ℝ)(hM:∀i,0≤M i)
    (ε:ℝ)(hε:0<ε):
    ∃C:ℝ,0<C ∧ ∀(Z Bmask bΦ a b:ℝ)(s:NaturalState Z Bmask bΦ)
      (W₁ W₂:𝓢(ℝ,ℂ)),0<a → 0≤b →
      Function.support W₁ ⊆Set.Icc a b →
      Function.support W₂ ⊆Set.Icc a b →
      ∀(pool:α→Finset (Ideal O))(β:α→Ideal O→ℂ)(P:α→ℝ)
        (t X₁ X₂ E p:ℝ),
      (∀i,∀I∈pool i,Prime I) → (∀i,0<P i) →
      (∀i,∀I∈pool i,‖β i I‖≤M i) →
      (∀i,∀I∈pool i,β i I≠0 → I.absNorm ≤bslot i*P i) →
      0<X₁ → 0<X₂ → 0≤E → p≤1 →
      (∀D₁∈(CompletedGauss.primeSupport s.puncture).powerset,
       ∀D₂∈(CompletedGauss.primeSupport s.puncture).powerset,
       ∀J∈(Finset.univ:Finset α).powerset,
        radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false W₁
          (X₁/ (∏I∈D₁,I).absNorm) 0 t *
          polynomial (naturalCharacter s.character z) false W₂
          (X₂/ (∏I∈D₂,I).absNorm) 0 t *
          ∏i∈Finset.univ\J,naturalSlot (naturalCharacter s.character z) (pool i)
            (heightCoefficient (β i) t) (P i))
          (effectiveState s).radial.keep s.radial.profile s.radial.scale
            ≤E* (∏I∈D₂,I).absNorm ^p) →
      energy s.character s.mask 1 t W₁ W₂ pool β P X₁ X₂
        s.radial.keep s.radial.profile s.radial.scale ≤C* s.puncture.radical.absNorm ^ε*E :=by
  obtain ⟨C,hC,hmass⟩:=CenteredMomentEnergyReferenceDeletionBudget.weighted_uniform_mass_subpower
    Finset.univ bslot M (fun i _=>hM i) (ε/2) (by positivity)
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro Z Bmask bΦ a b s W₁ W₂ ha hb hs₁ hs₂ pool β P t X₁ X₂ E p hp hP hβ hs hX₁ hX₂ hE hple hchildren
  let R:=CompletedGauss.primeSupport s.puncture
  have hR := support_prime s.puncture
  let κ:={D:Finset (Ideal O)//D∈R.powerset}×
    {D:Finset (Ideal O)//D∈R.powerset}×{J:Finset α//J∈Finset.univ.powerset}
  let cf(z:O)(j:κ):=signedCoefficient (naturalCharacter s.character z) R j.1.val j.2.1.val j.2.2.val
    pool (fun i=>heightCoefficient (β i) t) P
  let f(z:O)(j:κ):=polynomial (naturalCharacter s.character z) false W₁
    (X₁/ (∏I∈j.1.val,I).absNorm) 0 t *
    polynomial (naturalCharacter s.character z) false W₂
    (X₂/ (∏I∈j.2.1.val,I).absNorm) 0 t *
    ∏i∈Finset.univ\j.2.2.val,naturalSlot (naturalCharacter s.character z) (pool i)
      (heightCoefficient (β i) t) (P i)
  let ρ(j:κ):=uniformMajorant R j.1.val j.2.1.val j.2.2.val bslot M
  let q(j:κ):=((∏I∈j.2.1.val,I).absNorm:ℝ)^(p/2)
  have hρ(j:κ):0≤ρ j:=uniformMajorant_nonneg _ _ _ _ _ _ (fun i _=>hM i)
  have hq(j:κ):0≤q j:=by positivity
  have hn(D:Finset (Ideal O))(hD:D∈R.powerset):0<((∏I∈D,I).absNorm:ℝ):=by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      (Finset.prod_ne_zero_iff.mpr (fun I hi=>(hR I (Finset.mem_powerset.mp hD hi)).ne_zero)))
  have hcf(z:O)(j:κ):‖cf z j‖≤ρ j:=by
    apply signedCoefficient_uniform _ R hR _ _ (Finset.mem_powerset.mp j.1.property)
      (Finset.mem_powerset.mp j.2.1.property) _ pool (fun i=>heightCoefficient (β i) t) P bslot M
      (fun i _=>hp i) (fun i _=>hP i) (fun i _=>hM i)
    · intro i _ I hI
      rw [heightCoefficient_norm _ _ _ (hp i I hI).ne_zero]
      exact hβ i I hI
    · intro i _ I hI hnz
      exact hs i I hI (left_ne_zero_of_mul hnz)
  have hsum(j:κ):Summable (fun z:O=>if (effectiveState s).radial.keep z then
      ‖f z j‖^2*(s.radial.profile (‖eisEmbedding z‖^2/s.radial.scale)).re else 0):=by
    obtain ⟨B,hB,hbound⟩:=slots_bounded (Finset.univ\j.2.2.val) pool (fun i=>heightCoefficient (β i) t) P
    exact pair_radial_summable (naturalCharacter s.character)
      (fun z=>∏i∈Finset.univ\j.2.2.val,naturalSlot (naturalCharacter s.character z) (pool i)
        (heightCoefficient (β i) t) (P i)) (fun _=>t) (fun _=>t) W₁ W₂ a b a b
      (X₁/((∏I∈j.1.val,I).absNorm:ℝ)) (X₂/((∏I∈j.2.1.val,I).absNorm:ℝ)) B hb hb
      (div_pos hX₁ (hn _ j.1.property)) (div_pos hX₂ (hn _ j.2.1.property)) hs₁ hs₂
      (fun z=>hbound _) (effectiveState s).radial.keep s.radial.profile s.radial.scale s.radial.scale_pos
  have hchild(j:κ):radialEnergy (fun z=>f z j) (effectiveState s).radial.keep
      s.radial.profile s.radial.scale≤E* q j ^2:=by
    have hpow: q j ^2= (∏I∈j.2.1.val,I).absNorm ^p:=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      norm_num
    nlinarith [hchildren j.1.val j.1.property j.2.1.val j.2.1.property j.2.2.val j.2.2.property]
  have he:=show radialEnergy (fun z=>∑j,cf z j*f z j) ((effectiveState s).radial.keep) s.radial.profile s.radial.scale≤(∑j,ρ j*q j)^2*E by
      have hΦ := s.radial.nonneg
      unfold radialEnergy
      apply Real.tsum_le_of_sum_le (fun z=>by split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl)
      intro rows
      let S:=rows.filter ((effectiveState s).radial.keep)
      let w(z:S):ℂ:=(Real.sqrt ((s.radial.profile (‖eisEmbedding z‖^2/s.radial.scale)).re):ℂ)
      have hh:=finite_weighted_energy _ (fun z:S=>fun j=>f z j*w z) ρ q hρ hq
        (fun z=>(fun z _=>hcf z) z (Finset.mem_filter.mp z.property).2) E hE ?_
      · have hsum(z:S): ∑j,cf z j*(f z j*w z) =(∑j,cf z j*f z j)*w z:=by
          rw [Finset.sum_mul];grind
        simp_rw [hsum] at hh
        rwa [CenteredMomentOriginalRadialComparison.finite_weighted rows ((effectiveState s).radial.keep) (fun z=>∑j,cf z j*f z j) s.radial.profile s.radial.scale hΦ] at hh
      · intro j
        rw [CenteredMomentOriginalRadialComparison.finite_weighted rows ((effectiveState s).radial.keep) (fun z=>f z j) s.radial.profile s.radial.scale hΦ]
        exact ((hsum j).sum_le_tsum rows (fun z _=>by
          split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl)).trans (hchild j)
  have hid(z:O): ∑j:κ,cf z j*f z j =signedCommonSource s W₁ W₂ pool β P t X₁ X₂ z:=
    triple_sum R.powerset R.powerset Finset.univ.powerset
      (fun D₁ D₂ J=>signedCoefficient (naturalCharacter s.character z) R D₁ D₂ J
        pool (fun i=>heightCoefficient (β i) t) P *
        (polynomial (naturalCharacter s.character z) false W₁ (X₁/ (∏I∈D₁,I).absNorm) 0 t *
         polynomial (naturalCharacter s.character z) false W₂ (X₂/ (∏I∈D₂,I).absNorm) 0 t *
         ∏i∈Finset.univ\J,naturalSlot (naturalCharacter s.character z) (pool i) (heightCoefficient (β i) t) (P i)))
  simp_rw [hid] at he
  rw [← show energy s.character s.mask 1 t W₁ W₂ pool β P X₁ X₂ s.radial.keep s.radial.profile s.radial.scale= radialEnergy (signedCommonSource s W₁ W₂ pool β P t X₁ X₂) (effectiveState s).radial.keep s.radial.profile s.radial.scale by
      change _=radialEnergy _ (effectiveRadial s.radial).keep _ _
      rw [radialEnergy_effective]
      unfold energy radialEnergy
      apply tsum_congr
      intro z
      by_cases hz:s.radial.keep z
      · rw [show OAI.SevenEighths.CenteredMomentRetainedEnergy.positiveSlotRow s.character s.mask 1 z W₁ W₂ pool β P t X₁ X₂= (X₁:ℂ)^(Complex.I*t)*(X₂:ℂ)^(Complex.I*t) * signedCommonSource s W₁ W₂ pool β P t X₁ X₂ z by
          have hz := (s.row_ne_zero z hz)
          have hh:=original_positive_deletion s.character z hz s.puncture s.puncture_ne_zero
            W₁ W₂ a b a b ha ha hs₁ hs₂ (W₁.smooth ⊤) (W₂.smooth ⊤)
            pool hp β P hP t X₁ X₂ hX₁ hX₂
          simp only [CenteredMomentNaturalMaskedFloor.twist_polynomial _ W₁ a b ha hs₁ t,
            CenteredMomentNaturalMaskedFloor.twist_polynomial _ W₂ a b ha hs₂ t] at hh
          simpa only [NaturalState.mask,signedCommonSource,naturalCharacter_eq s.character z hz] using hh,norm_mul,norm_mul,
          positive_height_phase_norm X₁ t hX₁,positive_height_phase_norm X₂ t hX₂,one_mul,one_mul]
      grind] at he
  exact he.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun j _=>mul_nonneg (hρ j) (hq j))) (by
        exact (triple_sum R.powerset R.powerset Finset.univ.powerset
          (fun D₁ D₂ J=>uniformMajorant R D₁ D₂ J bslot M* (∏I∈D₂,I).absNorm ^(p/2))).trans_le
          (hmass R hR _ (by linarith))) 2) hE).trans_eq
    (by rw [mul_pow,show (((∏I∈R,I).absNorm:ℝ)^(ε/2))^2=s.puncture.radical.absNorm^ε by
        rw [CenteredMomentAllocatedNaturalSource.primeSupport_product_radical s.puncture s.puncture_ne_zero, ←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        norm_num]))
