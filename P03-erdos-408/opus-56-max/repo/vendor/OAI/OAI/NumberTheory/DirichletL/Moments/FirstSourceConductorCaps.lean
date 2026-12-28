module

public import OAI.NumberTheory.DirichletL.Moments.FirstPhysicalSourceFixedFamily
public import OAI.NumberTheory.DirichletL.Moments.AmplificationRadicalFamily
public import OAI.NumberTheory.DirichletL.Moments.SecondRadicalBudget

@[expose] public noncomputable section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentFirstSourceConductorCaps

open ActualEisensteinCubic ConcreteTraceCRT HeckeFamily CanonicalQuadraticSieve RayFourExpansion CenteredMomentFirstPhysicalSource CenteredMomentFirstCanonicalFamily CenteredMomentCanonicalFirst CenteredMomentCompleteCommon CenteredMomentAmplificationRadicalFamily CenteredMomentChildRows CenteredMomentSecondHeightFamily

local notation "O"=>ActualEisensteinCubic.O

lemma divisor_norm_le (I C : Ideal O) (hC : C≠0) (h : I∣C) :
    (I.absNorm:ℝ)≤C.absNorm := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hC))
    (map_dvd Ideal.absNorm h)

theorem fixed_pair_caps (η : Character) (C D : Ideal O) (hC : Supported C)
    (E) (ξ₁ ξ₂)
    (F : FixedPair η C D hC E ξ₁ ξ₂) :
    (F.left.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*(C.absNorm:ℝ)^2 ∧
    (F.right.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*(C.absNorm:ℝ)^2 := by
  have h:=show ‖eisEmbedding (primeSubsetGenerator (fun P:CommonIndex C D=>P.val) E)‖^2≤C.absNorm ∧ ‖eisEmbedding (activeConductor C D)‖^2≤C.absNorm by
      rw [eisEmbedding_norm_sq_eq_absNorm_span,eisEmbedding_norm_sq_eq_absNorm_span]
      exact ⟨divisor_norm_le _ C hC.1 ((subsetGenerator_span_dvd C D E).trans (commonPart_dvd C D hC.1)),
        divisor_norm_le _ C hC.1 ((activeConductor_span_dvd C D).trans (commonPart_dvd C D hC.1))⟩
  have hb : fixedPresentationCost*η.modulus.absNorm*
      ‖eisEmbedding (primeSubsetGenerator (fun P=>P.val) E)‖^2*
      ‖eisEmbedding (activeConductor C D)‖^2≤
      fixedPresentationCost*η.modulus.absNorm*C.absNorm^2 := by
    nlinarith [mul_le_mul h.1 h.2 (sq_nonneg _) (Nat.cast_nonneg C.absNorm),
      mul_nonneg fixedPresentationCost_pos.le (Nat.cast_nonneg η.modulus.absNorm)]
  exact ⟨F.conductor_caps.1.trans hb,F.conductor_caps.2.trans hb⟩

def rayCost  := (Ideal.span {(12:O)}).absNorm*fixedPresentationCost

lemma rayCost_nonneg : 0≤rayCost :=
  mul_nonneg (Nat.cast_nonneg _) fixedPresentationCost_pos.le

theorem eventually_caps (ε) (hε : 0<ε) :
    ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀η:Character,∀(C D:Ideal O)(hC:Supported C),
    ∀(E:Finset (CommonIndex C D))(ξ₁ ξ₂:RayCharacter)(F:FixedPair η C D hC E ξ₁ ξ₂),
    ∀q B:ℝ, η.modulus.absNorm ≤Z^q→ C.absNorm ≤Z^B→
    F.left.modulus.absNorm ≤Z^(q+2*B+ε) ∧
    F.right.modulus.absNorm ≤Z^(q+2*B+ε) ∧
    ∀(ρ υ:Character), ρ=F.left∨ρ=F.right →∀(χ:RayCharacter)(p:O),p≠0→
    ∀(k:ℕ)(r:ℝ),υ.modulus.absNorm≤radicalBound (childCharacter ρ χ) fixedBadMask p k→
    (Ideal.span {p}).absNorm ≤Z^r→ υ.modulus.absNorm ≤Z^(q+2*B+r+ε) := by
  filter_upwards [(Filter.tendsto_atTop.1 (tendsto_rpow_atTop hε))
        (max fixedPresentationCost (rayCost*fixedPresentationCost)),eventually_gt_atTop 1] with Z hconst hZ
  refine ⟨hZ,?_⟩
  intro η C D hC E ξ₁ ξ₂ F q B hη hCcap
  have hz := zero_lt_one.trans hZ
  have hm:=fixed_pair_caps η C D hC E ξ₁ ξ₂ F
  have hb : fixedPresentationCost*η.modulus.absNorm*C.absNorm^2≤Z^(q+2*B+ε) := by
    calc
      _≤Z^ε*Z^q*(Z^B)^2 := by
        gcongr
        grind
      _=_ := by rw [←Real.rpow_natCast,←Real.rpow_mul hz.le,←Real.rpow_add hz,←Real.rpow_add hz];ring
  refine ⟨hm.1.trans hb,hm.2.trans hb,?_⟩
  intro ρ υ hρ χ p hp k r hυ hP
  apply (show (υ.modulus.absNorm:ℝ)≤ rayCost*fixedPresentationCost * (η.modulus.absNorm:ℝ)*(C.absNorm:ℝ)^2*(Ideal.span {p}).absNorm by
      have hf:=fixed_pair_caps η C D hC E ξ₁ ξ₂ F
      apply (show (υ.modulus.absNorm:ℝ)≤rayCost*(ρ.modulus.absNorm:ℝ)*(Ideal.span {p}).absNorm by
          have hP : (1:ℕ)≤(Ideal.span {p}).absNorm := Nat.one_le_iff_ne_zero.mpr
            (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr hp))
          have ht : (if k=0 then 1 else (Ideal.span {p}).absNorm)≤(Ideal.span {p}).absNorm := by
            grind
          have hr:=CenteredMomentSecondRadicalBudget.child_modulus_bound ρ χ
          have hn : υ.modulus.absNorm≤
              ρ.modulus.absNorm*(Ideal.span {(12:O)}).absNorm *
              (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*(Ideal.span {p}).absNorm := by
            apply hυ.trans
            unfold radicalBound
            gcongr
          convert show (υ.modulus.absNorm:ℝ)≤ ρ.modulus.absNorm*(Ideal.span {(12:O)}).absNorm * (Ideal.span {fixedBadMask}).absNorm*(Ideal.span {(72:O)}).absNorm*(Ideal.span {p}).absNorm by exact_mod_cast hn using 1
          unfold rayCost fixedPresentationCost
          ring).trans
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show (ρ.modulus.absNorm:ℝ)≤fixedPresentationCost*(η.modulus.absNorm:ℝ)*(C.absNorm:ℝ)^2 by grind) rayCost_nonneg)
        (Nat.cast_nonneg (Ideal.span {p}).absNorm)
      linarith).trans
  calc
    _≤Z^ε*Z^q*(Z^B)^2*Z^r := by
      gcongr
      grind
    _=_ := by rw [←Real.rpow_natCast,←Real.rpow_mul hz.le,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz];ring
