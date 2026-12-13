module

public import OAI.NumberTheory.DirichletL.Energy.ReferenceDivisors
public import OAI.NumberTheory.DirichletL.Energy.ReferenceDeletionBudget

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceSource
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic CenteredMomentEnergyState CenteredMomentEnergyReferenceState
open CenteredMomentAllocatedNaturalRadial CenteredMomentOriginalRadialComparison
open CenteredMomentCommonMaskExpansion CenteredMomentCommonMaskEnergy CenteredMomentInductionEnergy
open CenteredMomentRetainedEnergy
variable {α:Type*}[Fintype α][DecidableEq α]

def signedCommonSource {Z Bmask bΦ:ℝ}(s:NaturalState Z Bmask bΦ)
    (W₁ W₂:ℝ→ℂ)(pool:α→HeckeIdeals)(β:α→HeckeIdeal→ℂ)(P:α→ℝ)
    (t X₁ X₂:ℝ)(z:HeckeO):ℂ:=
  let χ:=naturalCharacter s.character z
  let R:=CompletedGauss.primeSupport s.puncture
  ∑D₁∈R.powerset,∑D₂∈R.powerset,∑J∈(Finset.univ:Finset α).powerset,
    signedCoefficient χ R D₁ D₂ J pool (fun i=>heightCoefficient (β i) t) P *
      (polynomial χ false W₁ (X₁/𝒩 (∏I∈D₁,I)) 0 t *
       polynomial χ false W₂ (X₂/𝒩 (∏I∈D₂,I)) 0 t *
       ∏i∈Finset.univ\J,naturalSlot χ (pool i) (heightCoefficient (β i) t) (P i))

variable {Z Bmask bΦ a b:ℝ} (s:NaturalState Z Bmask bΦ) (W₁ W₂:𝒮ℂ) (ha:0<a)
  (hs₁:Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b) (hs₂:Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b)
  (pool:α→HeckeIdeals) (hp:∀i,∀I∈pool i,Prime I) (β:α→HeckeIdeal→ℂ) (P:α→ℝ) (hP:∀i,0<P i)
  (t X₁ X₂:ℝ) (hX₁:0<X₁) (hX₂:0<X₂)
include ha hs₁ hs₂ hp hP hX₁ hX₂

lemma original_row_eq_signed (z:HeckeO)(hz:z≠0):
    positiveSlotRow s.character s.mask 1 z W₁ W₂ pool β P t X₁ X₂=
      (X₁:ℂ)^(Complex.I*t)*(X₂:ℂ)^(Complex.I*t)*
        signedCommonSource s W₁ W₂ pool β P t X₁ X₂ z:=by
  have hh:=original_positive_deletion s.character z hz s.puncture s.puncture_ne_zero
    W₁ W₂ a b a b ha ha hs₁ hs₂ (W₁.smooth ⊤) (W₂.smooth ⊤)
    pool hp β P hP t X₁ X₂ hX₁ hX₂
  simp only [CenteredMomentNaturalMaskedFloor.twist_polynomial _ W₁ a b ha hs₁ t,
    CenteredMomentNaturalMaskedFloor.twist_polynomial _ W₂ a b ha hs₂ t] at hh
  simpa only [NaturalState.mask,signedCommonSource,naturalCharacter_eq s.character z hz] using hh

theorem original_energy_eq_signed :
    energy s.character s.mask 1 t W₁ W₂ pool β P X₁ X₂
      s.radial.keep s.radial.profile s.radial.scale=
    radialEnergy (signedCommonSource s W₁ W₂ pool β P t X₁ X₂)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale:=by
  change _=radialEnergy _ (effectiveRadial s.radial).keep _ _
  rw [radialEnergy_effective]
  unfold energy radialEnergy
  apply tsum_congr
  intro z
  by_cases hz:s.radial.keep z
  · simp only [ite_eq_left hz]
    rw [original_row_eq_signed s W₁ W₂ ha hs₁ hs₂ pool hp β P hP t X₁ X₂ hX₁ hX₂
      z <| s.row_ne_zero z hz,norm_mul,norm_mul,
      positive_height_phase_norm X₁ t hX₁,positive_height_phase_norm X₂ t hX₂,one_mul,one_mul]
  · simp only [ite_eq_right hz]

end OAI.SevenEighths.CenteredMomentEnergyReferenceSource

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceWeightedEnergy
open scoped Classical SchwartzMap
open HeckeFamily ConcreteTraceCRT CenteredMomentOriginalRadialComparison

lemma finite_weighted_energy {ι κ:Type*}[Fintype ι][Fintype κ]
    (a f:ι→κ→ℂ)(ρ q:κ→ℝ)(hρ:∀j,0≤ρ j)(hq:∀j,0≤q j)
    (ha:∀i j,‖a i j‖≤ρ j)(E:ℝ)(hE:0≤E)
    (hf:∀j,∑i,‖f i j‖^2≤E*q j^2):
    (∑i,‖∑j,a i j*f i j‖^2)≤(∑j,ρ j*q j)^2*E:=by
  have hb(j:κ):(∑i,‖a i j*f i j‖^2)≤(ρ j*q j*Real.sqrt E)^2:=le_trans
      (le_of_le_of_eq
        (Finset.sum_le_sum fun i _=>by
        rw [norm_mul,mul_pow]
        bound)
        (Finset.mul_sum _ _ _).symm)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_left (hf j) <| sq_nonneg _) <| by grind
  simpa only [tsum_fintype,←Finset.sum_mul,mul_pow,Real.sq_sqrt hE] using CompletedGauss.finite_tsum_energy_bound (fun j i=>a i j*f i j)
    (fun j=>ρ j*q j*Real.sqrt E) (fun j=>mul_nonneg (mul_nonneg (hρ j) <| hq j) <| Real.sqrt_nonneg E)
    (summable_of_hasFiniteSupport <| Set.toFinite _) hb |>.2

theorem radial_weighted_energy {κ:Type*}[Fintype κ]
    (a f:HeckeO→κ→ℂ)(ρ q:κ→ℝ)(hρ:∀j,0≤ρ j)(hq:∀j,0≤q j)
    (keep:HeckeO→Prop)(Φ:𝒮ℂ)(K E:ℝ)
    (hΦ:∀z,0≤(Φ <| ‖eisEmbedding z‖^2/K).re)
    (ha:∀z,keep z→∀j,‖a z j‖≤ρ j)(hE:0≤E)
    (hs:∀j,Summable fun z:HeckeO=>if keep z then ‖f z j‖^2*(Φ <| ‖eisEmbedding z‖^2/K).re else 0)
    (hf:∀j,radialEnergy (f · j) keep Φ K≤E*(q j)^2):
    radialEnergy (fun z=>∑j,a z j*f z j) keep Φ K≤(∑j,ρ j*q j)^2*E:=by
  unfold radialEnergy
  apply Real.tsum_le_of_sum_le fun z=>by split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl
  intro rows
  let S:=rows.filter keep
  let w(z:S):ℂ:=(Real.sqrt ((Φ (‖eisEmbedding z‖^2/K)).re):ℂ)
  have hh:=finite_weighted_energy (fun z:S=>a z) (fun z:S=>fun j=>f z j*w z) ρ q hρ hq
    (fun z=>ha z (Finset.mem_filter.mp z.property).2) E hE ?_
  · have hsum(z:S):(∑j,a z j*(f z j*w z))=(∑j,a z j*f z j)*w z:=by
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
    simp_rw [hsum] at hh
    rw [CenteredMomentOriginalRadialComparison.finite_weighted rows keep (fun z=>∑j,a z j*f z j) Φ K hΦ] at hh
    exact hh
  · intro j
    rw [CenteredMomentOriginalRadialComparison.finite_weighted rows keep (f · j) Φ K hΦ]
    exact ((hs j).sum_le_tsum rows (fun z _=>by
      split_ifs;exact mul_nonneg (sq_nonneg _) <| hΦ z;exact le_rfl)).trans <| hf j

end OAI.SevenEighths.CenteredMomentEnergyReferenceWeightedEnergy

namespace OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionEnergy
open scoped Classical SchwartzMap
open HeckeFamily HeckeDyadic ConcreteTraceCRT CenteredMomentEnergyState
open CenteredMomentEnergyReferenceState CenteredMomentEnergyReferenceSource
open CenteredMomentEnergyReferenceWeightedEnergy CenteredMomentAllocatedNaturalRadial
open CenteredMomentNaturalRowSource CenteredMomentCommonMaskExpansion
open CenteredMomentCommonMaskEnergy CenteredMomentOriginalRadialComparison
open CenteredMomentRadialPolynomialEnergy CenteredMomentCommonMaskRadialEnergy
open CenteredMomentInductionEnergy
variable {α:Type*}[Fintype α][DecidableEq α]

theorem original_energy_weighted_deletion (bslot M:α→ℝ)(hM:∀i,0≤M i)
    (ε:ℝ)(hε:0<ε):
    ∃C:ℝ,0<C ∧ ∀(Z Bmask bΦ a b:ℝ)(s:NaturalState Z Bmask bΦ)
      (W₁ W₂:𝒮ℂ),0<a → 0≤b →
      Function.support (W₁:ℝ→ℂ)⊆Set.Icc a b →
      Function.support (W₂:ℝ→ℂ)⊆Set.Icc a b →
      ∀(pool:α→HeckeIdeals)(β:α→HeckeIdeal→ℂ)(P:α→ℝ)
        (t X₁ X₂ E p:ℝ),
      (∀i,∀I∈pool i,Prime I) → (∀i,0<P i) →
      (∀i,∀I∈pool i,‖β i I‖≤M i) →
      (∀i,∀I∈pool i,β i I≠0 → 𝒩 I≤bslot i*P i) →
      0<X₁ → 0<X₂ → 0≤E → p≤1 →
      (∀D₁∈CompletedGauss.primeSupport s.puncture |>.powerset,
       ∀D₂∈CompletedGauss.primeSupport s.puncture |>.powerset,
       ∀J∈(Finset.univ:Finset α).powerset,
        radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false W₁
          (X₁/𝒩 (∏I∈D₁,I)) 0 t *
          polynomial (naturalCharacter s.character z) false W₂
          (X₂/𝒩 (∏I∈D₂,I)) 0 t *
          ∏i∈Finset.univ\J,naturalSlot (naturalCharacter s.character z) (pool i)
            (heightCoefficient (β i) t) (P i))
          (effectiveState s).radial.keep s.radial.profile s.radial.scale
            ≤E*𝒩 (∏I∈D₂,I)^p) →
      energy s.character s.mask 1 t W₁ W₂ pool β P X₁ X₂
        s.radial.keep s.radial.profile s.radial.scale ≤C*(s.puncture.radical.absNorm:ℝ)^ε*E:=by
  obtain ⟨C,hC,hmass⟩:=CenteredMomentEnergyReferenceDeletionBudget.weighted_uniform_mass_subpower
    (Finset.univ:Finset α) bslot M (fun i _=>hM i) (ε/2) <| by positivity
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro Z Bmask bΦ a b s W₁ W₂ ha hb hs₁ hs₂ pool β P t X₁ X₂ E p hp hP hβ hs hX₁ hX₂ hE hple hchildren
  let R:=CompletedGauss.primeSupport s.puncture
  have hR :=support_prime s.puncture
  let κ:={D:HeckeIdeals//D∈R.powerset}×
    {D:HeckeIdeals//D∈R.powerset}×{J:Finset α//J∈(Finset.univ:Finset α).powerset}
  let cf(z:HeckeO)(j:κ):=signedCoefficient (naturalCharacter s.character z) R j.1.val j.2.1.val j.2.2.val
    pool (fun i=>heightCoefficient (β i) t) P
  let f(z:HeckeO)(j:κ):=polynomial (naturalCharacter s.character z) false W₁
    (X₁/𝒩 (∏I∈j.1.val,I)) 0 t *
    polynomial (naturalCharacter s.character z) false W₂
    (X₂/𝒩 (∏I∈j.2.1.val,I)) 0 t *
    ∏i∈Finset.univ\j.2.2.val,naturalSlot (naturalCharacter s.character z) (pool i)
      (heightCoefficient (β i) t) (P i)
  let ρ(j:κ):=uniformMajorant R j.1.val j.2.1.val j.2.2.val bslot M
  let q(j:κ):=𝒩 (∏I∈j.2.1.val,I)^(p/2)
  have hρ(j:κ):0≤ρ j:=uniformMajorant_nonneg _ _ _ _ _ _ fun i _=>hM i
  have hq(j:κ):0≤q j:=Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hn(D:HeckeIdeals)(hD:D∈R.powerset):0<𝒩 (∏I∈D,I):=by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Finset.prod_ne_zero_iff.mpr fun I hi=>hR I (Finset.mem_powerset.mp hD hi) |>.ne_zero
  have hcf(z:HeckeO)(j:κ):‖cf z j‖≤ρ j:=by
    apply signedCoefficient_uniform _ R hR _ _ (Finset.mem_powerset.mp j.1.property)
      (Finset.mem_powerset.mp j.2.1.property) _ pool (fun i=>heightCoefficient (β i) t) P bslot M
      (fun i _=>hp i) (fun i _=>hP i) fun i _=>hM i
    · intro i _ I hI
      rw [heightCoefficient_norm _ _ _ (hp i I hI).ne_zero]
      exact hβ i I hI
    · intro i _ I hI hnz
      exact hs i I hI <| left_ne_zero_of_mul hnz
  have hsum(j:κ):Summable fun z:HeckeO=>if effectiveState s |>.radial.keep z then
      ‖f z j‖^2*(s.radial.profile <| ‖eisEmbedding z‖^2/s.radial.scale).re else 0:=by
    obtain ⟨B,hB,hbound⟩:=slots_bounded (Finset.univ\j.2.2.val) pool (fun i=>heightCoefficient (β i) t) P
    exact pair_radial_summable (naturalCharacter s.character)
      (fun z=>∏i∈Finset.univ\j.2.2.val,naturalSlot (naturalCharacter s.character z) (pool i)
        (heightCoefficient (β i) t) (P i)) (fun _=>t) (fun _=>t) W₁ W₂ a b a b
      (X₁/𝒩 (∏I∈j.1.val,I)) (X₂/𝒩 (∏I∈j.2.1.val,I)) B hb hb
      (div_pos hX₁ <| hn _ j.1.property) (div_pos hX₂ <| hn _ j.2.1.property) hs₁ hs₂
      (fun z=>hbound _) (effectiveState s).radial.keep s.radial.profile s.radial.scale s.radial.scale_pos
  have hchild(j:κ):radialEnergy (f · j) (effectiveState s).radial.keep
      s.radial.profile s.radial.scale≤E*q j^2:=by
    have hh:=hchildren j.1.val j.1.property j.2.1.val j.2.1.property j.2.2.val j.2.2.property
    rw [show q j^2=𝒩 (∏I∈j.2.1.val,I)^p by
      dsimp only [q]
      rw [←Real.rpow_natCast,←Real.rpow_mul <| Nat.cast_nonneg _]
      congr 1
      norm_num]
    exact hh
  have he:=radial_weighted_energy cf f ρ q hρ hq (effectiveState s).radial.keep s.radial.profile
    s.radial.scale E s.radial.nonneg (fun z _=>hcf z) hE hsum hchild
  have hid(z:HeckeO):(∑j:κ,cf z j*f z j)=signedCommonSource s W₁ W₂ pool β P t X₁ X₂ z:=
    triple_sum R.powerset R.powerset (Finset.univ:Finset α).powerset
      fun D₁ D₂ J=>signedCoefficient (naturalCharacter s.character z) R D₁ D₂ J
        pool (fun i=>heightCoefficient (β i) t) P *
        (polynomial (naturalCharacter s.character z) false W₁ (X₁/𝒩 (∏I∈D₁,I)) 0 t *
         polynomial (naturalCharacter s.character z) false W₂ (X₂/𝒩 (∏I∈D₂,I)) 0 t *
         ∏i∈Finset.univ\J,naturalSlot (naturalCharacter s.character z) (pool i) (heightCoefficient (β i) t) (P i))
  simp_rw [hid] at he
  rw [←original_energy_eq_signed s W₁ W₂ ha hs₁ hs₂ pool hp β P hP t X₁ X₂ hX₁ hX₂] at he
  have hm :=triple_sum R.powerset R.powerset (Finset.univ:Finset α).powerset
      (fun D₁ D₂ J=>uniformMajorant R D₁ D₂ J bslot M*𝒩 (∏I∈D₂,I)^(p/2)) |>.trans_le
      <| hmass R hR (p/2) <| by linarith
  have hr:(𝒩 (∏I∈R,I)^(ε/2))^2=(s.puncture.radical.absNorm:ℝ)^ε:=by
    rw [CenteredMomentAllocatedNaturalSource.primeSupport_product_radical s.puncture s.puncture_ne_zero, ←Real.rpow_natCast,←Real.rpow_mul <| Nat.cast_nonneg _]
    congr 1
    norm_num
  exact he.trans <| mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun j _=>mul_nonneg (hρ j) <| hq j) hm 2) hE |>.trans_eq
    <| by rw [mul_pow,hr]

end OAI.SevenEighths.CenteredMomentEnergyReferenceDeletionEnergy
