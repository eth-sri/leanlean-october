module

public import OAI.NumberTheory.DirichletL.Hecke.Euler

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDirichlet

open HeckeFamily

variable {q : ℕ}

def modulus (q : ℕ)  := Ideal.span {(q : O)}

theorem quotient_modulus_zero : (q : O ⧸ modulus q) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (modulus q))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

section
variable (χ : DirichletCharacter ℂ q)

def residue : MulChar (O ⧸ modulus q) ℂ where
  toFun x := Quotient.liftOn' x (InitialMeanSquare.normCharacter χ) (by
    intro a b hab
    exact CanonicalCoefficientClass.normCharacter_factorsModulo χ a b
      ((modulus q).quotientRel_def.mp hab))
  map_one' := (InitialMeanSquare.normCharacter χ).map_one
  map_mul' x y := by
    refine Quotient.inductionOn₂' x y ?_
    intro a b
    exact (InitialMeanSquare.normCharacter χ).map_mul a b
  map_nonunit' x hx := by
    refine Quotient.inductionOn' x (fun z hz => ?_) hx
    change χ (Ideal.absNorm (Ideal.span {z})) = 0
    apply MulChar.map_nonunit
    exact fun h => hz (by
        have hc := (ZMod.isUnit_iff_coprime _ _).mp h
        have hi : IsCoprime (Ideal.absNorm (Ideal.span {z}) : O ⧸ modulus q) (q : O ⧸ modulus q) := by
          simpa  using hc.isCoprime.map (Int.castRingHom (O ⧸ modulus q))
        rw [quotient_modulus_zero, isCoprime_zero_right] at hi
        obtain ⟨w, hw⟩ := show z ∣ (Ideal.absNorm (Ideal.span {z}) : O) by
            rw [← Int.cast_natCast, show (Ideal.absNorm (Ideal.span {z})) = ShortDraftLatticeCount.q (ActualEisensteinCoordinates.coords z) by
                rw [← ActualEisensteinCubic.qNat_eq_absNorm_span]
                exact Int.toNat_of_nonneg (ShortDraftLatticeCount.qO_nonneg z)]
            exact ⟨_, ActualEisensteinCubic.coordinate_norm_eq_mul_conjO z⟩
        rw [show (Ideal.absNorm (Ideal.span {z})) = Ideal.Quotient.mk (modulus q) z * Ideal.Quotient.mk (modulus q) w by rw [← map_mul, ← hw, map_natCast]] at hi
        exact isUnit_of_mul_isUnit_left hi)

@[simp] theorem residue_mk (z : O) :
    residue χ (Ideal.Quotient.mk (modulus q) z) = χ (Ideal.absNorm (Ideal.span {z})) := rfl

end

variable [NeZero q]

def character (χ : DirichletCharacter ℂ q) : Character :=
  Character.ofResidue (modulus q) (by
      simpa only [modulus, ne_eq, Ideal.span_singleton_eq_bot] using
        (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : O) ≠ 0)) (residue χ) (by
      intro u
      rw [residue_mk, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top]
      simp)

variable (χ : DirichletCharacter ℂ q)

@[simp] theorem elementCoeff_character (z : O) :
    elementCoeff (character χ) z = χ (Ideal.absNorm (Ideal.span {z})) := rfl

theorem moebius_idealCoeff_character (I) :
    UniqueFactorizationMonoid.moebius I * idealCoeff (character χ) I =
      ShortDraftHeckeBridge.baseChangeWeight χ I := by
  by_cases hI : I = 0
  · subst I
    unfold ShortDraftHeckeBridge.baseChangeWeight
    rw [UniqueFactorizationMonoid.moebius_zero]
    simp
  · rw [show idealCoeff (character χ) I = χ (Ideal.absNorm I) by
      rw [← ConcretePrimeRowBridge.span_idealGenerator I, idealCoeff_span _ (ConcretePrimeRowBridge.idealGenerator_ne_zero I hI),
        elementCoeff_character, ConcretePrimeRowBridge.span_idealGenerator]]
    rfl

variable {s : ℂ}

theorem inverseSeries_eq_pairInverse_LSeries (hs : 1 < s.re) :
    IdealEuler.inverseSeries (idealCoeff (character χ)) s =
      LSeries (ShortDraftHeckeBridge.pairInverseCoeff χ (ShortDraftHeckeBridge.baseChangeChar χ)) s := by
  rw [IdealEuler.inverseSeries]
  have ht (I : Ideal O) : UniqueFactorizationMonoid.moebius I *
      IdealEuler.weighted (idealCoeff (character χ)) s I =
      ShortDraftHeckeBridge.baseChangeWeight χ I * CubicEisenstein.fullIdealWeight s I := by
    change UniqueFactorizationMonoid.moebius I *
      (idealCoeff (character χ) I * CubicEisenstein.fullIdealWeight s I) = _
    rw [← mul_assoc, moebius_idealCoeff_character]
  simp_rw [ht]
  rw [SmoothMobiusCorrection.idealDirichlet_eq_LSeries _
    (ConcretePrimeRowBridge.baseChangeWeight_norm_le_one χ) s hs]
  exact ShortDraftHeckeBridge.normFiber_LSeries_eq_pair_inverse χ
    (ShortDraftHeckeBridge.baseChangeChar χ) _
    (ShortDraftHeckeBridge.normFiberCoeff_baseChange_eq_pairInverseCoeff χ) s

theorem LFunction_eq_dirichlet_product (h0 : s ≠ 0) (h1 : s ≠ 1) :
    LFunction (character χ) s = χ.LFunction s *
      (ShortDraftHeckeBridge.baseChangeChar χ).LFunction s := by
  let U : Set ℂ := {0,1}ᶜ
  have hU := (Set.toFinite ({0,1} : Set ℂ)).isClosed.isOpen_compl
  have hpc : IsPreconnected U :=
    ((Set.toFinite ({0,1} : Set ℂ)).countable.isConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  have hmem : s ∈ U := by grind
  have htwo : (2 : ℂ) ∈ U := by grind
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := LFunction (character χ))
    (g := fun z => χ.LFunction z * (ShortDraftHeckeBridge.baseChangeChar χ).LFunction z)
    _ _ hpc htwo _ hmem
  · apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : z ≠ 0 ∧ z ≠ 1 := by grind
    exact (LFunction_differentiableAt _ hz'.1 (Or.inl hz'.2)).differentiableWithinAt
  · apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz' : z ≠ 1 := by grind
    exact ((χ.differentiableAt_LFunction z (Or.inl hz')).mul
      ((ShortDraftHeckeBridge.baseChangeChar χ).differentiableAt_LFunction z
        (Or.inl hz'))).differentiableWithinAt
  · filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds
      (by norm_num)] with z hz
    have hH := show IdealEuler.inverseSeries (idealCoeff (character χ)) z * LFunction (character χ) z = 1 by
        rw [LFunction_eq_series (character χ) hz]
        exact IdealEuler.inverseSeries_mul_series (idealCoeff (character χ)) (idealCoeff_norm_le_one (character χ)) z hz
    have hD := ShortDraftHeckeBridge.pair_inverse_euler_identity χ
      (ShortDraftHeckeBridge.baseChangeChar χ) z hz
    grind [inverseSeries_eq_pairInverse_LSeries]
