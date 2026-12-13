module

public import OAI.NumberTheory.DirichletL.Detector.SpectralPoisson

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical
open scoped Classical ContDiff
open MeasureTheory ActualEisensteinCubic ProbeRow CanonicalQuadraticSieve

lemma finiteSupport_verticalIntegral {α : Type*} (c : α → ℂ)
    (hc : Function.support c |>.Finite) (F : α → ℂ → ℂ) (σ : ℝ)
    (hF : ∀ a, Integrable fun y : ℝ => F a <| (σ:ℂ)+y*Complex.I) :
    verticalIntegral σ (∑' a, c a * F a ·) =
      ∑' a, c a * verticalIntegral σ (F a) := by
  have hz (a : α) (ha : a∉hc.toFinset) : c a=0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using ha
  have he (t : ℂ) : (∑' a, c a*F a t) = ∑ a∈hc.toFinset, c a*F a t :=
    tsum_eq_sum fun a ha => by rw [hz a ha, zero_mul]
  rw [tsum_eq_sum (s := hc.toFinset) fun a ha => by rw [hz a ha, zero_mul]]
  unfold verticalIntegral
  simp_rw [he]
  rw [integral_finsetSum _ fun a ha => hF a |>.const_mul <| c a, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_const_mul]
  ring

theorem inner_mellin_poisson (η : HeckeFamily.Character) (C : CalibrationData)
    (D : EisIdeal) (s : Eis) (hs : Supported ⟮s⟯)
    (W : ℝ → ℂ) (hWc : HasCompactSupport W) (hWs : ContDiff ℝ ∞ W)
    (K Z : ℝ) (hK : 0<K) (hZ : 0<Z) :
    (∑' m : Eis, C.residueMonoid m * (Real.sqrt <| elementNorm s:ℂ)⁻¹ *
      sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K) *
      verticalIntegral 4 (fun t => (Z:ℂ)^t * Complex.exp (t^2) *
        spectralRow C.excluded D (rowCoefficient η C.Xi s hs m) t)) =
    verticalIntegral 4 (fun t => (Real.sqrt <| elementNorm s:ℂ)⁻¹ *
      ((Z:ℂ)^t * Complex.exp (t^2)) *
        ∑' p : EisIdeal × EisIdeal, transformedSpectralTerm η C C.excluded D s hs W K t p.1 p.2) := by
  let c (m : Eis) := C.residueMonoid m * (Real.sqrt <| elementNorm s:ℂ)⁻¹ *
    sexticGauss s (supportedElement_ne_zero s hs) (-m) * W (elementNorm m/K)
  have hc : Function.support c |>.Finite := by
    apply elementWindow_finite_support W hWc K hK |>.subset
    intro m hm hz
    exact hm <| by simp only [c, hz, mul_zero]
  rw [← finiteSupport_verticalIntegral c hc
    (fun m t => (Z:ℂ)^t * Complex.exp (t^2) *
      spectralRow C.excluded D (rowCoefficient η C.Xi s hs m) t) 4
    (physicalRow_integrable η C D s hs · Z hZ)]
  unfold verticalIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  dsimp only
  norm_num only [Complex.ofReal_ofNat]
  rw [← physical_spectral_poisson η C C.excluded D s hs W hWc hWs K hK _ <| by simp,
    ← tsum_mul_left]
  apply tsum_congr
  intro m
  ring

open CompletedGauss

variable (η : HeckeFamily.Character) (C : CalibrationData) (D : EisIdeal) (W₀ W₁ : ℝ → ℂ)

def poissonPhysicalProbe (X Y Z : ℝ) : ℂ :=
  (Y:ℂ)⁻¹ * ∑' s : {I : EisIdeal // Supported I},
    if ∀ p∈C.excluded, ¬p∣s.val then
      let a := primaryGenerator s.val
      let has := supported_span_primaryGenerator_iff s.val |>.mpr s.property
      let q_s : ℝ := Ideal.absNorm s.val
      W₁ (q_s/Y) * CanonicalRowCompletion.idealRowHom C.generator s.val /
        (C.tau*C.residueMonoid a*(Real.sqrt <| elementNorm C.generator*q_s*X:ℂ)) *
      verticalIntegral 4 (fun t => (Real.sqrt q_s:ℂ)⁻¹*((Z:ℂ)^t*Complex.exp (t^2)) *
        ∑' p : EisIdeal × EisIdeal, transformedSpectralTerm η C C.excluded D a has W₀
          (elementNorm C.generator*q_s*X) t p.1 p.2)
    else 0

theorem markedPhysicalProbe_eq_poisson (hWc : HasCompactSupport W₀)
    (hWs : ContDiff ℝ ∞ W₀) (X Y Z : ℝ) (hX : 0<X) (hZ : 0<Z) :
    markedPhysicalProbe η C D W₀ W₁ X Y Z = poissonPhysicalProbe η C D W₀ W₁ X Y Z := by
  unfold markedPhysicalProbe poissonPhysicalProbe
  congr 1
  apply tsum_congr
  intro s
  split_ifs with h
  · dsimp only
    congr 1
    have ha := supported_primaryGenerator_ne_zero s.val s.property
    have has := supported_span_primaryGenerator_iff s.val |>.mpr s.property
    have hn : elementNorm (primaryGenerator s.val) = 𝒩 s.val := by
      unfold elementNorm
      rw [primaryGenerator_spec s.val ha |>.1]
    have hb : 0<elementNorm C.generator := by
      unfold elementNorm
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
        <| Ideal.span_singleton_eq_bot.not.mpr C.generator_ne_zero
    have hs : 0<𝒩 s.val := by
      exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr s.property.1
    simpa only [hn] using inner_mellin_poisson η C D (primaryGenerator s.val) has
      W₀ hWc hWs (elementNorm C.generator*𝒩 s.val*X) Z (mul_pos (mul_pos hb hs) hX) hZ
  · rfl

end OAI.SevenEighths.ProbePhysical
