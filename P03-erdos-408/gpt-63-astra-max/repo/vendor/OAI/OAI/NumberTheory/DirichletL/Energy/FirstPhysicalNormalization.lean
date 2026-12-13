module

public import OAI.NumberTheory.DirichletL.Moments.FirstReferenceEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyFirstColumnPairing
open scoped Classical
open HeckeFamily CanonicalQuadraticSieve RayFourExpansion CenteredMomentCommonRadialData
open CenteredMomentOriginalCommonHarmonic CenteredMomentFirstReferenceEnergy
open CenteredMomentFirstPhysicalSource CenteredMomentCanonicalFirst
open CenteredMomentAmplificationChildInput CenteredMomentFirstMixedAllowance
open CenteredMomentSectorLocalization CenteredMomentFirstNonexceptionalWeightSum
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma fixed_pair_moduli (η:Character)(C D:HeckeIdeal)(hC:Supported C)
    (E:Finset <| CommonIndex C D)(χ:RayCharacter):
    (fixedPair η C D hC E χ χ).left.modulus=(fixedPair η C D hC E 1 1).left.modulus ∧
    (fixedPair η C D hC E χ χ).right.modulus=(fixedPair η C D hC E 1 1).right.modulus:=by
  constructor
  · rw [fixedPair η C D hC E χ χ |>.left_modulus,
      fixedPair η C D hC E 1 1 |>.left_modulus]
  · rw [fixedPair η C D hC E χ χ |>.right_modulus,
      fixedPair η C D hC E 1 1 |>.right_modulus]

lemma reference_sum (ref seed front Z:ℝ)(loss:Fin 4→ℝ)(v:ℝ)(J:ℕ):
    ref/seed*(front*∑j:Fin 4,Z^loss j)*(1+|v|)^(2*J)=
      (∑j:Fin 4,ref*(front*Z^loss j))/seed*(1+‖v‖)^(2*J):=by
  rw [Real.norm_eq_abs]
  simp only [←Finset.mul_sum]
  ring

omit [DecidableEq ι] in
theorem column_bounds_of_reference_sums
    (s:Input ι)(R seed:HeckeIdeal)(Z:ℝ)(Jleft Jright:ℕ)
    (frontLeft frontRight:ℝ)(lossLeft lossRight:Fin 4→ℝ)
    (p:Labels s R seed)(E:Finset <| CommonIndex p.val.1 p.val.2)(n:Fin 4→ℤ)
    (hleft:∀L:HeckeIdeal,𝒩 L≤sourceRadius s/𝒩 p.val.2→
      Squarefree L→∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy (original s R seed) p.val.1 (supported s R seed p).1
        (fixedPair s.η p.val.1 p.val.2 (supported s R seed p).1 E χ χ).left v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re≤
        (fixedPair s.η p.val.1 p.val.2 (supported s R seed p).1 E χ χ |>.left.modulus.absNorm:ℝ)*
            (CenteredMomentExceptionalAmplitudePair.volume s.toData/𝒩 p.val.1)^2*Z^allowance p.val.1 p.val.2 Z/𝒩 L*
          (frontLeft*∑j:Fin 4,Z^lossLeft j)*(1+|v|)^(2*Jleft))
    (hright:∀L:HeckeIdeal,𝒩 L≤sourceRadius s/𝒩 p.val.2→
      Squarefree L→∀χ:RayCharacter,∀v:ℝ,
      (commonEnergy (original s R seed) p.val.2 (supported s R seed p).2
        (fixedPair s.η p.val.1 p.val.2 (supported s R seed p).1 E χ χ).right v L
        CenteredMomentFirstAnnularMajorant.profile <| dyadicScale <| n 1).re≤
        (fixedPair s.η p.val.1 p.val.2 (supported s R seed p).1 E χ χ |>.right.modulus.absNorm:ℝ)*
            (CenteredMomentExceptionalAmplitudePair.volume s.toData/𝒩 p.val.2)^2*Z^allowance p.val.2 p.val.1 Z/𝒩 L*
          (frontRight*∑j:Fin 4,Z^lossRight j)*(1+|v|)^(2*Jright)):
    ColumnBounds s R seed Z Jleft Jright
      (fun j=>frontLeft*Z^lossLeft j) (fun j=>frontRight*Z^lossRight j) p E n:=by
  constructor
  · intro L _ hcap hL χ v
    have hh:=hleft L hcap hL χ v
    rw [fixed_pair_moduli s.η p.val.1 p.val.2 (supported s R seed p).1 E χ |>.1] at hh
    exact hh.trans_eq <| reference_sum _ _ _ _ _ _ _
  · intro L _ hcap hL χ v
    have hh:=hright L hcap hL χ v
    rw [fixed_pair_moduli s.η p.val.1 p.val.2 (supported s R seed p).1 E χ |>.2] at hh
    exact hh.trans_eq <| reference_sum _ _ _ _ _ _ _

end OAI.SevenEighths.CenteredMomentEnergyFirstColumnPairing

namespace OAI.SevenEighths.CenteredMomentEnergyFirstPhysicalNormalization
open scoped Classical SchwartzMap
open HeckeFamily CenteredMomentCommonRadialData CenteredMomentFirstReferenceEnergy
open CenteredMomentSecondWindowBudget CenteredMomentFirstPhysicalSource

section
variable (J₁ J₂ : ℕ)

lemma window_pair_le (t L R H : ℝ) (hH : 0 ≤ H)
    (hL : L ≤ H) (hR : R ≤ H) :
    windowBudget J₁ t L * windowBudget J₂ t R ≤
      H * heightEnvelope t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := by
  have hs : Real.sqrt L * Real.sqrt R ≤ H := le_of_le_of_eq (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR)
          (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _) <| Real.mul_self_sqrt hH
  convert (mul_le_mul_of_nonneg_right hs
    <| show 0 ≤ heightEnvelope t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
      exact mul_nonneg (mul_nonneg (pow_nonneg (heightEnvelope_pos t).le _)
        <| profileMoment_nonneg _) <| profileMoment_nonneg _) using 1 <;> simp only [windowBudget, pow_add] <;> ring

theorem pairedBudget_le_cap (t H : ℝ) (EL ER : Fin 4 → ℝ)
    (hH : 0 ≤ H) (hL : ∀ i, EL i ≤ H) (hR : ∀ j, ER j ≤ H) :
    pairedBudget J₁ J₂ t EL ER ≤
      16 * H * heightEnvelope t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := by
  have hh : pairedBudget J₁ J₂ t EL ER ≤
      ∑ _i : Fin 4, ∑ _j : Fin 4,
        H * heightEnvelope t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      window_pair_le J₁ J₂ t (EL i) (ER j) H hH (hL i) <| hR j
  apply hh.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem pairedBudget_le_powers (t Z F Mdecl M₀ ell : ℝ)
    (lossL lossR EL ER : Fin 4 → ℝ) (hZ : 1 ≤ Z) (hF : 0 ≤ F)
    (hL : ∀ i, EL i ≤ F * Z ^ (Mdecl - M₀ + lossL i))
    (hR : ∀ j, ER j ≤ F * Z ^ (Mdecl - M₀ + lossR j))
    (hellL : ∀ i, lossL i ≤ ell) (hellR : ∀ j, lossR j ≤ ell) :
    pairedBudget J₁ J₂ t EL ER ≤
      16 * F * Z ^ (Mdecl - M₀ + ell) * heightEnvelope t ^ (J₁ + J₂) *
        profileMoment J₁ * profileMoment J₂ := by
  simpa only [mul_assoc] using (pairedBudget_le_cap J₁ J₂ t (F * Z ^ (Mdecl - M₀ + ell)) EL ER
    (mul_nonneg hF <| Real.rpow_nonneg (by linarith) _)
    (fun i => hL i |>.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ <| by linarith [hellL i]) hF)
    fun j => hR j |>.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hZ <| by linarith [hellR j]) hF)

end

theorem physical_power_identity (Z K q Mdecl ell : ℝ) (hZ : 1 < Z)
    (hK : 0 < K) (hq : 0 < q) :
    K * q * Z ^ (Mdecl - (Real.logb Z K + Real.logb Z q) + ell) =
      Z ^ (Mdecl + ell) := by
  have hz := zero_lt_one.trans hZ
  rw [show K * q = Z ^ (Real.logb Z K + Real.logb Z q) by
    rw [Real.rpow_add hz, Real.rpow_logb hz hZ.ne' hK, Real.rpow_logb hz hZ.ne' hq], ← Real.rpow_add hz]
  congr 1
  ring

lemma character_power_identity (η : Character) (Z K Mdecl ell : ℝ)
    (hZ : 1 < Z) (hK : 0 < K) :
    K * (η.modulus.absNorm : ℝ) *
      Z ^ (Mdecl - (Real.logb Z K + Real.logb Z (η.modulus.absNorm : ℝ)) + ell) =
      Z ^ (Mdecl + ell) := by
  apply physical_power_identity Z K _ Mdecl ell hZ hK
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr η.modulus_ne_bot

lemma heightEnvelope_le (t : ℝ) :
    heightEnvelope t ≤ (1 + 2 * Real.pi) ^ 2 * (1 + ‖t‖) := by
  unfold heightEnvelope
  nlinarith [norm_nonneg t, Real.pi_pos, mul_nonneg (norm_nonneg t) Real.pi_pos.le]

lemma heightEnvelope_pow_le (J : ℕ) (t : ℝ) :
    heightEnvelope t ^ J ≤ (1 + 2 * Real.pi) ^ (2 * J) * (1 + ‖t‖) ^ J := by
  simpa only [mul_pow, ← pow_mul] using (pow_le_pow_left₀ (heightEnvelope_pos t).le (heightEnvelope_le t) J)

def normalizationConstant (lowerProduct : ℝ) : ℝ :=
  16 * (Real.exp (Real.log 4) / lowerProduct) * fixedPresentationCost

lemma normalizationConstant_pos (lowerProduct : ℝ) (hlower : 0 < lowerProduct) :
    0 < normalizationConstant lowerProduct := by
  exact mul_pos (mul_pos (by norm_num) <| div_pos (Real.exp_pos _) hlower)
    fixedPresentationCost_pos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable (lowerProduct : ℝ)

omit [DecidableEq ι] in
theorem sourceFactor_pairedBudget_le (hlower : 0 < lowerProduct)
    (s : Input ι) (a₁ a₂ K Z F Mdecl ell : ℝ) (J₁ J₂ : ℕ)
    (lossL lossR EL ER : Fin 4 → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hK : 0 < K) (hZ : 1 < Z) (hF : 0 ≤ F)
    (hsupport : lowerProduct ≤ (∏ i, s.lo i) * a₁ * a₂)
    (hL : ∀ i, EL i ≤ F * Z ^
      (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + lossL i))
    (hR : ∀ j, ER j ≤ F * Z ^
      (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + lossR j))
    (hellL : ∀ i, lossL i ≤ ell) (hellR : ∀ j, lossR j ≤ ell) :
    sourceFactor s a₁ a₂ K * pairedBudget J₁ J₂ s.t EL ER ≤
      normalizationConstant lowerProduct * F * Z ^ (Mdecl + ell) *
        heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := by
  have hbudget := pairedBudget_le_powers J₁ J₂ s.t Z F Mdecl
    (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) ell
    lossL lossR EL ER hZ.le hF hL hR hellL hellR
  have hsource := sourceFactor_nonneg s a₁ a₂ K ha₁ ha₂ hK
  have hden := div_le_div_of_nonneg_left (Real.exp_pos <| Real.log 4).le hlower hsupport
  have hmass : 0 ≤ (s.η.modulus.absNorm : ℝ) := Nat.cast_nonneg _
  have hpresent := fixedPresentationCost_pos.le
  have hbound := mul_le_mul_of_nonneg_left hbudget hsource |>.trans
    <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hden hpresent) hK.le) hmass)
      <| show 0 ≤ 16 * F * Z ^
          (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + ell) *
          heightEnvelope s.t ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ by
        have hp₁ := profileMoment_nonneg J₁
        have hp₂ := profileMoment_nonneg J₂
        have hh := heightEnvelope_pos s.t |>.le
        positivity
  apply hbound.trans_eq
  dsimp [normalizationConstant]
  have hid := character_power_identity s.η Z K Mdecl ell hZ hK
  grind

def polynomialConstant (J₁ J₂ : ℕ) : ℝ :=
  normalizationConstant lowerProduct * (1 + 2 * Real.pi) ^ (2 * (J₁ + J₂))

lemma polynomialConstant_pos (J₁ J₂ : ℕ)
    (hlower : 0 < lowerProduct) : 0 < polynomialConstant lowerProduct J₁ J₂ := mul_pos (normalizationConstant_pos lowerProduct hlower) <| pow_pos (by positivity) _

omit [DecidableEq ι] in
theorem sourceFactor_pairedBudget_polynomial (hlower : 0 < lowerProduct)
    (s : Input ι) (a₁ a₂ K Z F Mdecl ell : ℝ) (J₁ J₂ : ℕ)
    (lossL lossR EL ER : Fin 4 → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hK : 0 < K) (hZ : 1 < Z) (hF : 0 ≤ F)
    (hsupport : lowerProduct ≤ (∏ i, s.lo i) * a₁ * a₂)
    (hL : ∀ i, EL i ≤ F * Z ^
      (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + lossL i))
    (hR : ∀ j, ER j ≤ F * Z ^
      (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + lossR j))
    (hellL : ∀ i, lossL i ≤ ell) (hellR : ∀ j, lossR j ≤ ell) :
    sourceFactor s a₁ a₂ K * pairedBudget J₁ J₂ s.t EL ER ≤
      polynomialConstant lowerProduct J₁ J₂ * F * Z ^ (Mdecl + ell) *
        (1 + ‖s.t‖) ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := by
  have hh := sourceFactor_pairedBudget_le lowerProduct hlower s a₁ a₂ K Z F Mdecl ell
    J₁ J₂ lossL lossR EL ER ha₁ ha₂ hK hZ hF hsupport hL hR hellL hellR
  have hm₁ := profileMoment_nonneg J₁
  have hm₂ := profileMoment_nonneg J₂
  have hconst := normalizationConstant_pos lowerProduct hlower |>.le
  apply hh.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (heightEnvelope_pow_le (J₁ + J₂) s.t)
          <| by positivity) hm₁) hm₂) <| by unfold polynomialConstant; ring

end
open Filter CenteredMomentFirstSourceReduction CenteredMomentFirstReferenceSource
open CenteredMomentFirstNonexceptionalWeightSum

theorem actual_physical_mass_of_columnBounds (W : 𝒮ℂ) (J₁ J₂ : ℕ)
    (hi : ι → ℝ) (b₁ b₂ B ξ ε lowerProduct : ℝ)
    (hB : 0 ≤ B) (hξ : 0 ≤ ξ) (hε : 0 < ε) (hlower : 0 < lowerProduct) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ s : Input ι, ∀ R seed : HeckeIdeal,
      Squarefree seed → seed ≠ 0 → (∀ i, |s.hi i| ≤ hi i) → |s.b₁| ≤ b₁ → |s.b₂| ≤ b₂ →
      ∀ a₁ a₂ K : ℝ, 0 < a₁ → 0 < a₂ → 0 < K →
      lowerProduct ≤ (∏ i, s.lo i) * a₁ * a₂ →
      (∀ x, s.W₁ x ≠ 0 → a₁ ≤ x) → (∀ x, s.W₂ x ≠ 0 → a₂ ≤ x) →
      CenteredMomentExceptionalAmplitudePair.volume s.toData ≤ Z ^ B → K⁻¹ ≤ Z ^ B →
      ∀ (F Mdecl ell : ℝ) (lossL lossR EL ER : Fin 4 → ℝ), 0 ≤ F →
      (∀ i, 0 ≤ EL i) → (∀ j, 0 ≤ ER j) →
      (∀ i, EL i ≤ F * Z ^
        (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + lossL i)) →
      (∀ j, ER j ≤ F * Z ^
        (Mdecl - (Real.logb Z K + Real.logb Z (s.η.modulus.absNorm : ℝ)) + lossR j)) →
      (∀ i, lossL i ≤ ell) → (∀ j, lossR j ≤ ell) →
      (∀ p : Labels s R seed, ∀ E ∈ CenteredMomentFirstDiscardedEnergy.inactiveSubsets p.val.1 p.val.2,
        ∀ n : SourceBlocks s R seed K Z ξ p E,
        originalBlock s R seed W K Z ξ p E n ≠ 0 →
          ColumnBounds s R seed Z J₁ J₂ EL ER p E (fun i => n i |>.val)) →
      physicalMass s R seed CenteredMomentSecondHeightFamily.fixedBadMask 1 W K Z ξ /
          CenteredMomentExceptionalAmplitudePair.volume s.toData ≤
        C * F * Z ^ (Mdecl + ell + ε) / 𝒩 seed *
          (1 + ‖s.t‖) ^ (J₁ + J₂) * profileMoment J₁ * profileMoment J₂ := by
  obtain ⟨Cb, hCb, hbound⟩ := actual_physical_mass W J₁ J₂ hi b₁ b₂ B ξ ε hB hξ hε
  refine ⟨Cb * polynomialConstant lowerProduct J₁ J₂,
    mul_pos hCb <| polynomialConstant_pos lowerProduct J₁ J₂ hlower, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with Z hbound hZ
  intro s R seed hseed hseed₀ hhi hb₁ hb₂ a₁ a₂ K ha₁ ha₂ hK hsupport hs₁ hs₂ hV hKi
    F Mdecl ell lossL lossR EL ER hF hEL hER hL hR heL heR hcols
  have hphysical := hbound s R seed hseed hseed₀ hhi hb₁ hb₂ a₁ a₂ K ha₁ ha₂ hK
    hs₁ hs₂ hV hKi EL ER hEL hER hcols
  have hnormal := sourceFactor_pairedBudget_polynomial lowerProduct hlower s a₁ a₂ K Z
    F Mdecl ell J₁ J₂ lossL lossR EL ER ha₁ ha₂ hK hZ hF hsupport hL hR heL heR
  have hz := zero_lt_one.trans hZ
  calc
    _ ≤ Cb * Z ^ ε / 𝒩 seed *
        (sourceFactor s a₁ a₂ K * pairedBudget J₁ J₂ s.t EL ER) :=
      le_of_le_of_eq hphysical <| by ring
    _ ≤ _ :=
      le_of_le_of_eq (mul_le_mul_of_nonneg_left hnormal <| by positivity) <| by
      rw [show Z ^ (Mdecl + ell + ε) = Z ^ (Mdecl + ell) * Z ^ ε from
        Real.rpow_add hz (Mdecl + ell) ε]
      ring

end OAI.SevenEighths.CenteredMomentEnergyFirstPhysicalNormalization
