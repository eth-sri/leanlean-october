module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part07
public import NearlyMinimax.Part12
public import NearlyMinimax.Part13
public import NearlyMinimax.Part14
public import NearlyMinimax.Part15
public import NearlyMinimax.Part16
public import NearlyMinimax.Part19
public import NearlyMinimax.Part20
public import NearlyMinimax.Part21

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax
/-- The exact bounded-differences coefficient for the actual torus labels. -/
def highHistoryMassParameter (d k : ℕ) (a b : ℝ) :=
  k^d * ((2 / k)^d * (b-a))^2 / 8

theorem highHistoryMassParameter_pos (d k a b) (hk : 0 < k) (hab : a < b) :
    0 < highHistoryMassParameter d k a b := by
  unfold highHistoryMassParameter
  positivity

section ActualPacket
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
  (d k F m r D q : ℕ) [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (dependent : HighWindowLabels d k → HighWindowLabels d k → Prop)
  (σ : Measure Z) [IsFiniteMeasure σ] (a b C δ : ℝ)
  (A : Z → HighFrameIndex d F → HighFrameIndex d F → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
  (ha : 0 < a) (hab : a < b) (hr : 1 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
  (radius width : ℝ) (hR : 0 < radius) (ha1 : a + radius ≤ 1) (hb1 : 1 + radius ≤ b)
  (hW : b - a ≤ width) (hδW : δ * width ≤ radius / 2)
  (B : HighWindowLabels d k → Z → Covariate d → Fin r → ℝ)
  (hmB : ∀ j l, Measurable (fun zx : Z × Covariate d => B j zx.1 zx.2 l))
  (hB : ∀ j ζ x l, |B j ζ x l| ≤ 1)
  (initial : HighRawState d k F) (hinit : ∀ x, initial.1 x = 1)

include hA hcost hpos ha hab hr hδ0 hδ1 hR ha1 hb1 hW hδW hmB hB hinit

end ActualPacket

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- An annihilated bounded observable has the same expectation throughout the closed source interval. -/
theorem historyMarkedPrior_invariant_observable (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T B) (hT : 0 ≤ T) (hB : 0 ≤ B)
     [MeasurableSpace E] [StandardBorelSpace E]
    (π) [IsProbabilityMeasure π] (a) (ha : Measurable a)
    (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (F : HistoryMarked dependent E → ℝ) (hF : Measurable F)
    (M) (hM : 0 ≤ M) (hFbound : ∀ h, |F h| ≤ M)
    (hkill : ∀ j h, ∫ e, F (historyMarkedAppend dependent hsymm j (h, e)) * a e ∂π = 0)
    (t) (ht : t ∈ Icc 0 T) :
    ∫ h, F h ∂historyMarkedPrior dependent Δ t π a = ∫ h, F h ∂historyMarkedReference dependent Δ π := by
  let μ := historyMarkedReference dependent Δ π
  let := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  let f := historyMarkedExpectation dependent (historyReferenceRho Δ) μ a F
  have hs : ∀ u ∈ Icc 0 T, u * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2) := fun u hu => (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hB)
      (historyReferenceRho_pos Δ).le).trans hsmall
  have hAC :=
    historyMarkedExpectation_absolutelyContinuous dependent hrefl hsymm Δ hlabels
      _ T B (historyReferenceRho_pos Δ) hT hB μ a ha habound hsmall F hF M hM hFbound
  have hn0 : ∀ᵐ u : ℝ, u ≠ 0 := by rw [ae_iff]; simp
  have hnT : ∀ᵐ u : ℝ, u ≠ T := by rw [ae_iff]; simp
  obtain ⟨C, hC⟩ := hAC.const_of_ae_hasDerivAt_zero (by
    filter_upwards [hn0, hnT] with u hu0 huT hu
    rw [uIcc_of_le hT] at hu
    have hd := historyMarkedExpectation_weak_transport dependent hrefl hsymm Δ hΔ hlabels
      T B u (by grind) (by grind) hB
      π a ha habound hsmall F hF M hM hFbound
    rwa [(by
      let : IsProbabilityMeasure (historyMarkedReference dependent Δ π) := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
      apply Finset.sum_eq_zero
      intro j hj
      let G := fun p =>
        F (historyMarkedAppend dependent hsymm j p) * a p.2 *
          historyMarkedDensity dependent (historyReferenceRho Δ) u a p.1
      have hG : Measurable G :=
        ((hF.comp (historyMarkedAppend_measurable dependent hsymm j)).mul (ha.comp measurable_snd)).mul
          ((historyMarkedDensity_measurable dependent _ u a ha).comp measurable_fst)
      rw [integral_prod G (by
        apply Integrable.of_bound hG.aestronglyMeasurable _
        apply Eventually.of_forall
        intro p
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hb := historyMarkedDensity_bounds dependent hrefl hsymm Δ hlabels
          _ u B (historyReferenceRho_pos Δ) hu.1 hB a habound (by grind) p.1
        have hp :=
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ Fintype.card J).trans hb.1
        rw [abs_of_nonneg hp]
        exact mul_le_mul (mul_le_mul (hFbound _) (habound _) (abs_nonneg _) hM) hb.2 hp (by positivity))]
      have hin : ∀ h, ∫ e, G (h, e) ∂π = 0 := by
        intro h
        dsimp [G]
        rw [integral_mul_const, hkill j h, zero_mul]
      simp_all : historyMarkedGeneratorExpectation dependent hsymm (historyReferenceRho Δ) u
      (historyMarkedReference dependent Δ π) π a F = 0)] at hd)
  have hft : f t = f 0 := (hC t (by simp_all)).trans
    (hC 0 (by simp)).symm
  rw [historyMarkedPrior_integral_eq_expectation dependent hrefl hsymm Δ hlabels
    t B ht.1 hB π a ha habound (by grind) F]
  change f t = _
  rw [hft]
  simp [f, μ, historyMarkedExpectation]
end

section
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- Actual weak transport and local signed annihilation prove equality of pushforward laws.
The hypothesis is the local packet integral for indicators; law invariance is the conclusion. -/
theorem historyMarkedPrior_invariant_law (dependent : J → J → Prop)
    (hrefl : ∀ j, dependent j j) (hsymm Δ) (hΔ : 1 ≤ Δ) (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ)
    (T B) (hT : 0 ≤ T) (hB : 0 ≤ B)
     [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace X]
    (π) [IsProbabilityMeasure π] (a) (ha : Measurable a)
    (hcenter : ∫ e, a e ∂π = 0) (habound : ∀ e, |a e| ≤ B)
    (hsmall : T * B / historyReferenceRho Δ ≤ 1 / (2 + 8 * Δ ^ 2))
    (f : HistoryMarked dependent E → X) (hf : Measurable f)
    (hkill : ∀ j h S, MeasurableSet S →
      ∫ e, S.indicator (fun _ => 1)
        (f (historyMarkedAppend dependent hsymm j (h, e))) * a e ∂π = 0)
    (t) (ht : t ∈ Icc 0 T) :
    Measure.map f (historyMarkedPrior dependent Δ t π a) =
      Measure.map f (historyMarkedReference dependent Δ π) := by
  let := historyMarkedPrior_probability dependent hrefl hsymm Δ hΔ hlabels t B ht.1 hB π a (Integrable.of_bound ha.aestronglyMeasurable B
    (Eventually.of_forall fun e => by simp_all)) hcenter habound ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hB) (historyReferenceRho_pos Δ).le).trans hsmall)
  let := historyMarkedReference_probability dependent hrefl hsymm Δ hΔ hlabels π
  ext S hS
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).1
  let F := (f ⁻¹' S).indicator fun _ => (1 : ℝ)
  have he := historyMarkedPrior_invariant_observable dependent hrefl hsymm Δ hΔ hlabels T B hT hB
    π a ha habound hsmall F ((measurable_const : Measurable fun _ => (1 : ℝ)).indicator (hf hS)) 1 (by norm_num) (by
    intro h
    by_cases hh : f h ∈ S <;> simp [F, hh]) (by
    have hFi : ∀ h : HistoryMarked dependent E, F h = S.indicator (fun _ => 1) (f h) := by
      intro h
      rfl
    simp_all) t ht
  change ∫ h, (f ⁻¹' S).indicator 1 h
    ∂historyMarkedPrior dependent Δ t π a =
      ∫ h, (f ⁻¹' S).indicator 1 h
        ∂historyMarkedReference dependent Δ π at he
  rwa [integral_indicator_one (hf hS), integral_indicator_one (hf hS)] at he
end

section
attribute [local instance] Classical.propDecidable
section
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
end

end

theorem highNeighbor_dependency_card (d k) [NeZero k] (j) :
    (dependentLabelFinset (fun i j => j ∈ highNeighborLabels d k i) j).card ≤ 3^d := by
  classical
  have he : dependentLabelFinset (fun i j => j ∈ highNeighborLabels d k i) j =
      highNeighborLabels d k j := by
    simp [dependentLabelFinset]
  exact he ▸ highNeighborLabels_card_le d k j

/-- The true tilted exceptional mass probability is determined by the genuine mass law. -/
theorem massPowerTilt_abs_event_eq_of_massLaw [MeasurableSpace Ω]
    (μ ν) (m : Ω → ℝ) (hm : Measurable m) (n)
    (hlaw : μ.map m = ν.map m) (ε) :
    (massPowerTilt μ m n).real {ω | ε < |m ω - 1|} =
      (massPowerTilt ν m n).real {ω | ε < |m ω - 1|} := by
  have hS : MeasurableSet {z : ℝ | ε < |z - 1|} :=
    by measurability
  have he := congrArg (fun μ' => μ' {z : ℝ | ε < |z - 1|})
    (massPowerTilt_massLaw_eq μ ν m hm n hlaw)
  rw [Measure.map_apply hm hS, Measure.map_apply hm hS] at he
  exact congrArg ENNReal.toReal he

section ActualMassLaw
variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
  (d k F m r D q : ℕ) [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (σ : Measure Z) [IsFiniteMeasure σ] (a b C δ : ℝ)
  (A : Z → HighFrameIndex d F → HighFrameIndex d F → ℝ)
  (hA : ∀ i j, Measurable (fun ζ => A ζ i j))
  (hcost : Integrable (separatedMatrixCost A) σ)
  (hpos : 0 < highPacketMarkMass σ a b m r D q C A)
  (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (B : HighWindowLabels d k → Z → Covariate d → Fin r → ℝ)
  (hmB : ∀ j l, Measurable (fun zx : Z × Covariate d => B j zx.1 zx.2 l))
  (initial : HighRawState d k F) (hi : Measurable initial.1)
  (T : ℝ) (hT : 0 ≤ T)
  (hsmall : T * (highPacketMarkMass σ a b m r D q C A / δ) / historyReferenceRho (3^d) ≤
    1 / (2 + 8 * ((3^d : ℕ) : ℝ)^2))

include hA hcost hpos hδ hδ1 hmB hi hT hsmall

variable (ha : 0 < a) (hab : a < b) (hr : 1 ≤ r) (hδlt : δ < 1)
  (radius width : ℝ) (hR : 0 < radius) (ha1 : a + radius ≤ 1) (hb1 : 1 + radius ≤ b)
  (hW : b - a ≤ width) (hδW : δ * width ≤ radius / 2)
  (hB : ∀ j ζ x l, |B j ζ x l| ≤ 1) (hinit : ∀ x, initial.1 x = 1)

include ha hab hr hδlt hR ha1 hb1 hW hδW hB hinit

end ActualMassLaw

section
attribute [local instance] Classical.propDecidable
section
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (R : HighUnionRowData d k F I E)
  {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
include G

theorem highUnionSourceMass_reference_mean_one :
    ∫ h, highUnionSourceMass C R h
      ∂historyMarkedReference _ (3^d)
        (highUnionLaw R (highCenterMix C)) = 1 := by
  letI := highUnionSourceLaw_probability C R G
  apply historyMarkedReference_mean_one _
    (highNeighborLabels_self_mem d k) (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    _ (by grind) (highNeighbor_dependency_card d k)
    _ _
    (highUnionSourceMass_measurable C R G) C.densityUpper _
    (highUnionSourceMass_fiber_mean_one C R G)
  intro h
  have hp := highUnionSourceMass_interval C R G h
  have hM0 : 0 < M := by
    have := (highCenterResolution_guards C M G.resolution).1
    linarith
  rw [abs_of_nonneg (by linarith [hp.1, C.densityLower_pos, one_div_pos.mpr hM0])]
  linarith [hp.2, one_div_pos.mpr hM0]

theorem highUnionSourceMass_reference_mgf (hk : 2 ≤ k) (u) :
    ∫ h, Real.exp (u * (highUnionSourceMass C R h-1))
      ∂historyMarkedReference _ (3^d)
        (highUnionLaw R (highCenterMix C)) ≤
      Real.exp (highHistoryMassParameter d k C.densityLower C.densityUpper * u^2) := by
  letI := highUnionSourceLaw_probability C R G
  have hm := highUnionSourceMass_measurable C R G
  have hBound : ∀ h, |highUnionSourceMass C R h| ≤ C.densityUpper := by
    intro h
    have hp := highUnionSourceMass_interval C R G h
    have hM0 : 0 < M := by
      have := (highCenterResolution_guards C M G.resolution).1
      linarith
    rw [abs_of_nonneg (by linarith [hp.1, C.densityLower_pos, one_div_pos.mpr hM0])]
    linarith [hp.2, one_div_pos.mpr hM0]
  have hgap : 0 ≤ C.densityUpper-C.densityLower := by
    linarith [C.densityLower_lt_one, C.one_lt_densityUpper]
  convert historyMarkedReference_mass_mgf _
    (highNeighborLabels_self_mem d k) (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h)
    _ (by grind) (highNeighbor_dependency_card d k)
    _ _ hm C.densityUpper
    _ (by positivity)
    hBound (highUnionSourceMass_fiber_mean_one C R G)
    (fun g j marks marks' hMarks => highUnionSourceMass_block_oscillation C R G hk g marks marks' j hMarks) u using 1
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  unfold highHistoryMassParameter
  ring

end

section Generic
variable {d k F : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k F I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)
    (hpos : ∀ i, 0 < R.rowMass i)
include G hpos

theorem highUnionSourceActivation_bound (e) :
    |highUnionActivation R (highCenterMix C) e| ≤
      highRowTotalMass R.rowMass / highCenterMix C :=
  highCenteredRowUnionActivation_bound R.rowMass hpos G.total_positive R.rowActivation
    G.activation_bound _ (highCenterMix_mem C).1 e

theorem highUnionSourceActivation_centered :
    ∫ e, highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C) = 0 := by
  letI := G.row_probability
  exact highUnionActivation_centered R G.mass_nonneg G.activation_measurable
    (fun i => Integrable.of_bound (G.activation_measurable i).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun e => G.activation_bound i e))
    G.activation_centered _ (highCenterMix_mem C).1 (highCenterMix_mem C).2.le

/-- The actual complete tagged union, with its one corrective branch,
produces a genuine probability source path under the source positivity budget. -/
theorem highUnionSourcePrior_probability (T) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass R.rowMass / highCenterMix C) / historyReferenceRho (3^d) ≤
      1 / (2 + 8 * (3^d : ℕ)^2)) (t) (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (historyMarkedPrior (fun i j => j ∈ highNeighborLabels d k i) (3^d) t
      (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))) := by
  letI := highUnionSourceLaw_probability C R G
  have hm := highUnionActivation_measurable R G.activation_measurable (highCenterMix C)
  have hB :=
    div_nonneg G.total_positive.le (highCenterMix_mem C).1.le
  exact historyMarkedPrior_probability _ (highNeighborLabels_self_mem d k)
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) _
    (by grind) (highNeighbor_dependency_card d k)
    t _ ht.1 hB _ _ (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall fun e => highUnionSourceActivation_bound C R G hpos e)) (highUnionSourceActivation_centered C R G hpos)
    (highUnionSourceActivation_bound C R G hpos) ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 hB)
      (historyReferenceRho_pos _).le).trans hsmall)

/-- Structural response-summed packet annihilation implies the true
complete-union canonical mass pushforward is constant in time. -/
theorem highUnionSourceMass_prior_law_of_append_annihilation (T) (hT : 0 ≤ T)
    (hsmall : T * (highRowTotalMass R.rowMass / highCenterMix C) / historyReferenceRho (3^d) ≤
      1 / (2 + 8 * (3^d : ℕ)^2))
    (hkill : ∀ j h S, MeasurableSet S →
      ∫ e, S.indicator (fun _ => 1)
        (highUnionSourceMass C R (historyMarkedAppend
          _
          (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e))) *
        highUnionActivation R (highCenterMix C) e ∂highUnionLaw R (highCenterMix C) = 0)
    (t) (ht : t ∈ Icc 0 T) :
    Measure.map (highUnionSourceMass C R)
      (historyMarkedPrior _ (3^d) t
        (highUnionLaw R (highCenterMix C)) (highUnionActivation R (highCenterMix C))) =
    Measure.map (highUnionSourceMass C R)
      (historyMarkedReference _ (3^d)
        (highUnionLaw R (highCenterMix C))) := by
  letI := highUnionSourceLaw_probability C R G
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  exact historyMarkedPrior_invariant_law _ (highNeighborLabels_self_mem d k)
    _ _
    (by grind) (highNeighbor_dependency_card d k)
    T _ hT (div_nonneg G.total_positive.le (highCenterMix_mem C).1.le)
    _ _
    (highUnionActivation_measurable R G.activation_measurable _)
    (highUnionSourceActivation_centered C R G hpos) (highUnionSourceActivation_bound C R G hpos)
    hsmall _ (highUnionSourceMass_measurable C R G) hkill t ht

end Generic

section ActualFinePair
variable {d k D M q : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (Cfr T₀ N : ℝ)
    (hD : 3 ≤ D) (hq : 1 ≤ q) (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
    (hCfr : 1 ≤ Cfr) (hT₀ : 0 < T₀) (hTN : T₀ < N)
include hD hq hM hCfr hT₀ hTN

end ActualFinePair

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
    [NeZero k] [LinearOrder (HighWindowLabels d k)]
    (C : ModelConstants d) (R : HighUnionRowData d k D I E)
    {M Cfr : ℝ} (G : HighUnionSourceGuards C M Cfr R)

/-- The actual density after appending the mark at the given window. -/
def highUnionSourceResetDensity (j)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E))
    (e x) :=
  highUnionSourceDensity C R (historyMarkedAppend
    _
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) x

/-- The actual reset coefficient vector at the selected window. -/
def highUnionSourceResetCoefficient (j h e) :=
  highUnionResponseReset R e ((highUnionSourceState C R h).2 j)

include G in
theorem highUnionSourceDensity_coarse_interval
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E))
    (x : Covariate d) : C.densityLower ≤ highUnionSourceDensity C R h x ∧
      highUnionSourceDensity C R h x ≤ C.densityUpper := by
  have hb := highUnionSourceDensity_interval C R G h x
  have hM : 0 < M := by linarith [(highCenterResolution_guards C M G.resolution).1]
  constructor <;> linarith [hb.1,hb.2,one_div_pos.mpr hM]

include G in
theorem highUnionSourceResetDensity_measurable (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E)) :
    Measurable (Function.uncurry (highUnionSourceResetDensity C R j h)) := by
  letI : StandardBorelSpace (HighUnionMark E) := highUnionMark_standardBorel
  exact (highUnionSourceDensity_joint_measurable C R G).comp (((historyMarkedAppend_measurable
    _
    (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

include G in
theorem highUnionSourceResetDensity_abs_le (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E))
    (e : HighUnionMark E) (x : Covariate d) :
    |highUnionSourceResetDensity C R j h e x| ≤ C.densityUpper := by
  have hb := highUnionSourceDensity_coarse_interval C R G
    (historyMarkedAppend _
      (fun {_ _} h => highNeighborLabels_symmetric d k _ _ h) j (h,e)) x
  rw [highUnionSourceResetDensity,abs_of_nonneg (C.densityLower_pos.le.trans hb.1)]
  linarith

include G in
theorem highUnionSourceResetCoefficient_measurable (j : HighWindowLabels d k)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E))
    (γ : HighFrameIndex d D) :
    Measurable (fun e => highUnionSourceResetCoefficient C R j h e γ) := (measurable_const.sub (highUnionResponseTime_measurable R G.time_measurable)).mul
    measurable_const |>.add ((highUnionResponseTime_measurable R G.time_measurable).mul
      (highUnionResponseVector_measurable R G.vector_measurable γ))

theorem highUnionSourceResetDensity_outside (j h e x) (hx : x ∉ highTorusPatch d k j) :
    highUnionSourceResetDensity C R j h e x = highUnionSourceDensity C R h x :=
  highUnionSourceDensity_append_of_not_mem R C j h e x hx
end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
def highMarkedLocalScoreNumerator [Fintype ι] [MeasurableSpace E]
    (π activation a V η)
    (p : Fin n → ℝ) (pReset) (cReset : E → ι → ℝ)
    (g w φ c) (y : Fin n → Fin 3) :=
  highMarkedResponseAction π activation a V η pReset cReset g w φ y -
    η^2*(∏ u, p u)*∑ u, w u^2*highResponseVarianceTerm a V η g w φ c y u

section Complete
variable {d k D M q n : ℕ} [NeZero d] [NeZero k] [LinearOrder (HighWindowLabels d k)]
  (C : ModelConstants d) (hD : 3 ≤ D) (hq : 1 ≤ q)
  (hM : highCenterResolutionThreshold C ≤ (M : ℝ))
  (Cfr lam ℓ N μ : ℝ) (hCfr : 1 ≤ Cfr) (hℓ : 0 < ℓ) (hℓN : ℓ < N)

local notation "R" => completeSourceRows C k D M q Cfr lam ℓ N μ
include hD hq hM hCfr hℓ hℓN

theorem completeSourceNumerator_all_count_exponential_bound (hn : 1 ≤ n)
    (j h a V η ρ) (ha : 0 < a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hηρ : η ≤ ρ/2)
    (x : Fin n → Covariate d) (g w φ)
    (hg : ∀ u, |g u| ≤ ρ/2) (hw : ∀ u, |w u| ≤ 1)
    (hφ : ∀ v : HighFrameIndex d D → ℝ, ∑ γ, |v γ| ≤ Cfr⁻¹ →
      ∀ u, |∑ γ, φ u γ*v γ| ≤ 1)
    (hp : ∀ f, |f| ≤ ρ → ∀ y, 0 ≤ ternaryMass a f V y) (y) :
    |highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun u => highUnionSourceDensity C R h (x u))
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w φ ((highUnionSourceState C R h).2 j) y| ≤
      highSeparatedScoreExponentialConstant a ρ C.densityUpper 1 1^n *
        η^2*(highRowTotalMass (R).rowMass+1) := by
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
  let c := (highUnionSourceState C R h).2 j
  let B := highRowTotalMass (R).rowMass
  have hc := highUnionSourceState_coefficient_ball C R G h j
  have hpCurrent (u) (b) : 0 ≤ ternaryMass a (coefficientRegression η g w φ c u) V b := by
    apply hp _
    change |g u+η*w u*∑ γ, φ u γ*c γ| ≤ ρ
    have hh : |η*w u*∑ γ, φ u γ*c γ| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hη]
      have ht := mul_le_mul (hw u) (hφ c hc u) (abs_nonneg _) (by simp)
      nlinarith
    grind
  have hIncoming (u) : |highUnionSourceDensity C R h (x u)| ≤ C.densityUpper := by
    have hi := highUnionSourceDensity_coarse_interval C R G h (x u)
    rw [abs_of_nonneg (C.densityLower_pos.le.trans hi.1)]
    linarith
  have haction : |highMarkedResponseAction (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η
    (fun e u => highUnionSourceResetDensity C R j h e (x u))
    (highUnionSourceResetCoefficient C R j h) g w φ y| ≤
    C.densityUpper^n*highSeparatedDerivativeBudget a ρ*n^2*η^2*
      highRowTotalMass (R).rowMass := by
    let ad := C.densityLower+1/M
    let bd := C.densityUpper-1/M
    let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ hCfr hℓ hℓN
    have hCf : 0 < Cfr := by linarith
    obtain ⟨had,hadbd⟩ := high_source_interval_numeric C _ hM
    have hpos := sourceRowMass_positive_actual d k D M q hD hq ad bd had hadbd Cfr hCf
      lam ℓ N μ hℓ hℓN
    letI : StandardBorelSpace (HighUnionMark (SourceRowMark d D M q ad bd Cfr lam ℓ N μ)) :=
      highUnionMark_standardBorel
    let c := (highUnionSourceState C R h).2 j
    have hc : ∑ γ, |c γ| ≤ Cfr⁻¹ := highUnionSourceState_coefficient_ball C R G h j
    let β₀ : HighFrameIndex d D := ⟨fun _ => 0,by simp⟩
    let r₀ : HighResponseMarkIndex _ q := ((β₀,β₀),(false,false),0)
    let reset : (i : SourceRowIndex d D M q ad bd Cfr lam ℓ N μ) →
        SourceRowDensityMark d D M q ad bd Cfr lam ℓ N μ i → Fin n → ℝ :=
      fun i z u => highUnionSourceResetDensity C R j h
        (Sum.inl ⟨i,sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i z⟩) (x u)
    have hresetMeas (i) (u) : Measurable (fun z => reset i z u) := by
      exact (highUnionSourceResetDensity_measurable C R G j h).comp
        (((measurable_inl.comp ((rowSigmaMk_measurable i).comp
          (sourceRowDensityLift_measurable d D M q ad bd Cfr lam ℓ N μ r₀ i))).prodMk measurable_const))
    have hresetBound (i) (z) (u) : |reset i z u| ≤ C.densityUpper :=
      highUnionSourceResetDensity_abs_le C R G j h _ _
    have hirrel (i) (e : SourceRowMark d D M q ad bd Cfr lam ℓ N μ i) (u) :
        highUnionSourceResetDensity C R j h (Sum.inl ⟨i,e⟩) (x u) =
        reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e) u := by
      unfold reset
      unfold highUnionSourceResetDensity
      unfold highUnionSourceDensity
      change (highUnionSourceState C R _).1 (x u) = (highUnionSourceState C R _).1 (x u)
      rw [highUnionSourceState_append,highUnionSourceState_append]
      change (if x u ∈ highTorusPatch d k j then (R).rowSlope j i e (x u)*_+(R).rowIntercept i e else _) =
        (if x u ∈ highTorusPatch d k j then (R).rowSlope j i
          (sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i
            (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e)) (x u)*_+
          (R).rowIntercept i (sourceRowDensityLift d D M q ad bd Cfr lam ℓ N μ r₀ i
            (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e)) else _)
      unfold completeSourceRows
      rw [sourceRow_density_projection_slope d k D M q ad bd Cfr lam ℓ N μ r₀ j i e _,
        sourceRow_density_projection_intercept d k D M q ad bd Cfr lam ℓ N μ r₀ i e]
    let O := fun e => (∏ u, highUnionSourceResetDensity C R j h e (x u))*
      highResponseProduct a V η g w φ (highUnionSourceResetCoefficient C R j h e) y
    have hmO : Measurable O := (Finset.measurable_fun_prod _ (fun u _ =>
      (highUnionSourceResetDensity_measurable C R G j h).comp
        (measurable_id.prodMk measurable_const))).mul
          (highMarkedResponseProduct_measurable a V η _
            (highUnionSourceResetCoefficient_measurable C R G j h) g w φ y)
    have hOb (e) : ‖O e‖ ≤ C.densityUpper^n := by
      have hcReset := highUnionResponseReset_ball R Cfr hCf G.vector_ball G.time_interval e c hc
      have hResponse : |highResponseProduct a V η g w φ (highUnionResponseReset R e c) y| ≤ 1 := by
        apply highMarkedResponseProduct_abs_le_one a V η ha.ne' g w φ (highUnionResponseReset R e c)
        intro u b
        apply hp _
        change |g u+η*w u*∑ γ, φ u γ*(highUnionResponseReset R e c) γ| ≤ ρ
        have hh : |η*w u*∑ γ, φ u γ*(highUnionResponseReset R e c) γ| ≤ η := by
          rw [abs_mul,abs_mul,abs_of_nonneg hη]
          have ht := mul_le_mul (hw u) (hφ (highUnionResponseReset R e c) hcReset u) (abs_nonneg _) (by simp)
          nlinarith
        grind
      change |(∏ u, highUnionSourceResetDensity C R j h e (x u))*highResponseProduct a V η g w φ _ y| ≤ _
      rw [abs_mul]
      exact (mul_le_mul (finite_density_product_abs_bound _ C.densityUpper (lt_trans zero_lt_one C.one_lt_densityUpper).le
        (fun u => highUnionSourceResetDensity_abs_le C R G j h e (x u))) hResponse
          (abs_nonneg _) (pow_nonneg (lt_trans zero_lt_one C.one_lt_densityUpper).le _)).trans_eq (mul_one _)
    have he : highMarkedResponseAction (highUnionLaw R (highCenterMix C))
        (highUnionActivation R (highCenterMix C)) a V η
        (fun e u => highUnionSourceResetDensity C R j h e (x u))
        (highUnionSourceResetCoefficient C R j h) g w φ y =
        ∑ i, highMarkedResponseAction ((R).rowLaw i) ((R).rowActivation i) a V η
          (fun e => reset i (sourceRowDensityProj d D M q ad bd Cfr lam ℓ N μ i e))
          (fun e => coefficientReset c ((R).rowVector i e) ((R).rowTime i e)) g w φ y := by
      unfold highMarkedResponseAction
      simp_rw [mul_assoc]
      rw [highUnionSource_bounded_action C R G hpos O hmO (C.densityUpper^n) hOb]
      simp [O, hirrel, highUnionSourceResetCoefficient, highUnionResponseReset, highUnionResponseVector, highUnionResponseTime, c]
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum fun i _ =>
      sourceRow_reference_all_count_bound d k D M q hn ad bd Cfr lam ℓ N μ a V η ρ C.densityUpper
        hCf ha hη hρ hηρ (lt_trans zero_lt_one C.one_lt_densityUpper).le hpos i _ (hresetMeas i) (hresetBound i)
        g w φ c hc hg hw hφ hp y).trans_eq (Finset.mul_sum _ _ _).symm
  have hcorrection := high_response_variance_correction_abs_bound hn a V η C.densityUpper
    ha (lt_trans zero_lt_one C.one_lt_densityUpper).le (fun u => highUnionSourceDensity C R h (x u)) g w φ c
    hw hIncoming hpCurrent y
  have hraw : |highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
      (highUnionActivation R (highCenterMix C)) a V η
      (fun u => highUnionSourceDensity C R h (x u))
      (fun e u => highUnionSourceResetDensity C R j h e (x u))
      (highUnionSourceResetCoefficient C R j h) g w φ c y| ≤
      C.densityUpper^n*(highSeparatedDerivativeBudget a ρ*B+1/a^2)*(n : ℝ)^2*η^2 := by
    grind [highMarkedLocalScoreNumerator]
  apply hraw.trans
  simpa using highSeparated_score_budget_absorb n hn a ρ C.densityUpper
    1 1 η B (lt_trans zero_lt_one C.one_lt_densityUpper).le (by norm_num) (by norm_num) G.total_positive.le

end Complete
end

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem completeSourceNumerator_original_field_bound [NeZero d]
    (C) (Q : LowSmoothnessTernaryConstants C) :
    ∃ Cfr0 η0, 1 ≤ Cfr0 ∧ 0 < η0 ∧
      ∀ k D M q n : ℕ, ∀ (_ : NeZero k), ∀ (_ : LinearOrder (HighWindowLabels d k)),
      4 ≤ k → 3 ≤ D → 1 ≤ q → 1 ≤ n →
      highCenterResolutionThreshold C ≤ M →
      ∀ Cfr lam ℓ N μ cf, Cfr0 ≤ Cfr → 0 < ℓ → ℓ < N → 0 ≤ cf →
      cf*(k : ℝ)^(-C.smoothness) ≤ η0 →
      ∀ V, |V-Q.v| ≤ Q.ρ →
      ∀ j,
      ∀ h,
      ∀ x : Fin n → Covariate d, ∀ y,
      let R := completeSourceRows C k D M q Cfr lam ℓ N μ
      let η := cf*k^(-C.smoothness)
      let c := (highUnionSourceState C R h).2
      |highMarkedLocalScoreNumerator (highUnionLaw R (highCenterMix C))
        (highUnionActivation R (highCenterMix C)) Q.a V η
        (fun u => highUnionSourceDensity C R h (x u))
        (fun e u => highUnionSourceResetDensity C R j h e (x u))
        (highUnionSourceResetCoefficient C R j h)
        (fun u => highLocalFieldWithout d k D η c j (x u))
        (fun u => highPeriodicTensor d k j (x u))
        (fun u => highLocalFrameFeature k j (x u)) (c j) y| ≤
        highSeparatedScoreExponentialConstant Q.a Q.ρ C.densityUpper 1 1^n*
          η^2*(highRowTotalMass R.rowMass+1) := by
  obtain ⟨Cfr0,hfr0,hfield⟩ := highFrameField_original_model_bounds C
  use Cfr0,Q.ρ/(2*(2^d+1)),hfr0,div_pos Q.ρ_pos (by positivity)
  intro k D M q n hk0 horder hk hD hq hn hM Cfr lam ℓ N μ cf hfr hℓ hℓN hcf hη V hV j h x y
  let R := completeSourceRows C k D M q Cfr lam ℓ N μ
  let G := completeSourceRows_guards C k D M q hD hq hM Cfr lam ℓ N μ (hfr0.trans hfr) hℓ hℓN
  let c := (highUnionSourceState C R h).2
  let η := cf*k^(-C.smoothness)
  let g := fun u => highLocalFieldWithout d k D η c j (x u)
  let w := fun u => highPeriodicTensor d k j (x u)
  let φ : Fin n → HighFrameIndex d D → ℝ := fun u => highLocalFrameFeature k j (x u)
  have hηn : 0 ≤ η := by positivity
  have hamp : (2^d+1)*η ≤ Q.ρ/2 := by
    have ht := (le_div_iff₀ (by positivity)).mp hη
    nlinarith
  have hP (l) : frameCoefficientL1 (highFramePolynomial (c l)) ≤ Cfr0⁻¹ := by
    apply (highFramePolynomial_coefficientL1_le _).trans
    exact (highUnionSourceState_coefficient_ball C R G h l).trans
      (by gcongr)
  have hF := (hfield k hk0 hk cf hcf _ hP).1
  have hw (u) : |w u| ≤ 1 := by
    exact abs_of_nonneg (highPeriodicTensor_nonneg d k j _) ▸ highPeriodicTensor_le_one d k (by omega) j _
  have hφ (v : HighFrameIndex d D → ℝ) hv (u) :=
    highLocalFrameFeature_ball_abs_le_one k j (x u) Cfr (hfr0.trans hfr) v hv
  have hg (u) : |g u| ≤ Q.ρ/2 := by
    have hh : |η*w u*∑ γ, φ u γ*c j γ| ≤ η := by
      rw [abs_mul,abs_mul,abs_of_nonneg hηn]
      have ht := mul_le_mul (hw u) (hφ (c j) (highUnionSourceState_coefficient_ball C R G h j) u) (abs_nonneg _) (by simp)
      nlinarith
    have hd := highFrameField_local_decomposition d k D hk η c j (x u)
    grind
  exact completeSourceNumerator_all_count_exponential_bound C hD hq hM Cfr lam ℓ N μ
    (hfr0.trans hfr) hℓ hℓN hn j h Q.a V η Q.ρ Q.a_pos hηn Q.ρ_pos.le (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]) x g w φ
    hg hw hφ (fun f hf z => Q.c_pos.le.trans ((Q.legal f V hf hV).2.2.1 z)) y
end

section
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

theorem high_marked_local_score_ratio (π activation a V η p pReset)
    (cReset : E → ι → ℝ) (g w φ c) (y : Fin n → Fin 3) (hpd : ∀ i, p i ≠ 0)
    (hp : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b) :
    highMarkedLocalScore π activation a V η p pReset cReset g w φ c y =
      ∫ z, activation z * (∏ i, pReset z i / p i) *
        ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
          ternaryMass a (coefficientRegression η g w φ c i) V (y i) ∂π -
      η ^ 2 * ∑ i, w i ^ 2 * (ternaryVarianceDerivative a (y i) /
        ternaryMass a (coefficientRegression η g w φ c i) V (y i)) := by
  have hpP : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr (by grind)
  unfold highMarkedLocalScore highMarkedResponseAction
  rw [sub_div, ← integral_div]
  have hfirst : (fun z => activation z * (∏ i, pReset z i) *
      highResponseProduct a V η g w φ (cReset z) y /
        ((∏ i, p i) * highResponseProduct a V η g w φ c y)) =
      fun z => activation z * (∏ i, pReset z i / p i) *
        ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
          ternaryMass a (coefficientRegression η g w φ c i) V (y i) := by
    funext z
    simp
    unfold highResponseProduct
    ring
  rw [hfirst]
  congr 1
  calc
    _ = η ^ 2 * ((∑ i, w i ^ 2 * highResponseVarianceTerm a V η g w φ c y i) /
        highResponseProduct a V η g w φ c y) := by grind
    _ = _ := by
      simp_rw [Finset.sum_div, mul_div_assoc,
        high_response_variance_ratio a V η g w φ c y _ (by grind)]

end

end

section
attribute [local instance] Classical.propDecidable

section
variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

def highMarkedResponseMass (a V η) (g w : α → ℝ) (φ : α → ι → ℝ)
    (c : ι → ℝ) (x y) :=
  ternaryMass a (g x + η * w x * ∑ γ, φ x γ * c γ) V y

def highMarkedSampleNumerator (r π activation a V η) (p : α → ℝ) (pReset : E → α → ℝ) (cReset g w φ) (c : ι → ℝ)
    (x) (y : Fin r → Fin 3) :=
  highMarkedResponseAction π activation a V η (fun z => pReset z ∘ x) cReset
    (g ∘ x) (w ∘ x) (φ ∘ x) y - η ^ 2 * (∏ i, p (x i)) *
      ∑ i, w (x i) ^ 2 * highResponseVarianceTerm a V η (g ∘ x) (w ∘ x) (φ ∘ x) c y i

def highMarkedSampleConditionalEnergy (r π activation a V η p pReset) (cReset : E → ι → ℝ)
    (g w φ c) (x : Fin r → α) :=
  selectedConditionalScoreEnergy p (highMarkedResponseMass a V η g w φ c)
    (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x

theorem high_marked_sample_score_eq_ratio (r π activation a V η p pReset) (cReset : E → ι → ℝ)
    (g w φ c) (x : Fin r → α) (y) :
    highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
      (g ∘ x) (w ∘ x) (φ ∘ x) c y =
    highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y /
      selectedRawLikelihood p (highMarkedResponseMass a V η g w φ c) x y := rfl

theorem high_marked_sample_energy_integral (r π activation a V η ha p pReset) (cReset : E → ι → ℝ)
    (g w φ c) (x : Fin r → α)
    (hp : ∀ z y, 0 < highMarkedResponseMass a V η g w φ c z y) :
    ∫ y, highMarkedLocalScore π activation a V η (p ∘ x) (fun z => pReset z ∘ x) cReset
      (g ∘ x) (w ∘ x) (φ ∘ x) c y ^ 2
      ∂Measure.pi (fun i => ternaryIndexMeasure a
        (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V ha fun y => (hp _ y).le) =
    highMarkedSampleConditionalEnergy r π activation a V η p pReset cReset g w φ c x := by
  rw [ternary_index_product_integral]
  apply Finset.sum_congr (by grind)
  intro y hy
  rfl

def selectedDesignEnumeration (S : Finset (Fin n)) :=
  (S.orderIsoOfFin rfl).toEquiv

def selectedDesignEmbedding (S : Finset (Fin n)) :=
  (S.orderEmbOfFin rfl).toEmbedding

theorem selected_design_embedding_map (S : Finset (Fin n)) :
    Finset.univ.map (selectedDesignEmbedding S) = S := Finset.map_orderEmbOfFin_univ S rfl

theorem high_marked_design_raw_factorial_series (ν) [IsProbabilityMeasure ν]
    (n A) (hA : MeasurableSet A) (m pMinus cMass)
    (hpMinus : 0 < pMinus) (hcMass : 0 < cMass) (hm : pMinus ≤ m)
    (π activation a V η) (ha : a ≠ 0)
    (p) (hpMeas : Measurable p) (pReset) (cReset : E → ι → ℝ)
    (g w) (φ : α → ι → ℝ) (c)
    (hqMeas : ∀ y, Measurable fun x => highMarkedResponseMass a V η g w φ c x y)
    (hprob : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (p x / m)))
    (hpd : ∀ x, pMinus ≤ p x)
    (hp : ∀ x y, cMass ≤ highMarkedResponseMass a V η g w φ c x y)
    (hw : ∀ x, x ∉ A → w x = 0) (hReset : ∀ e x, x ∉ A → pReset e x = p x)
    (hRMeas : ∀ r y, Measurable fun x => highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y)
    (hRaw : ∀ r, Integrable (selectedRawSquareEnergy
      (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c))
        (Measure.pi fun _ => ν.restrict A)) :
    Integrable (highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c)
      (Measure.pi fun _ => ν.withDensity fun x => ENNReal.ofReal (p x / m)) ∧
    ∫ x, highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c x
      ∂Measure.pi (fun _ => ν.withDensity fun x => ENNReal.ofReal (p x / m)) ≤
      ∑ r ∈ Finset.range (n + 1),
        (n * highFixedScoreDenominator pMinus cMass) ^ r / r.factorial *
          ∫ x, selectedRawSquareEnergy
            (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x
              ∂Measure.pi fun _ => ν.restrict A := by
  let μ := ν.withDensity fun x => ENNReal.ofReal (p x / m)
  let F r := highMarkedSampleConditionalEnergy r π activation a V η p pReset cReset g w φ c
  let H (S : Finset (Fin n)) z := F S.card (z ∘ selectedDesignEnumeration S)
  let J r := ∫ x, selectedRawSquareEnergy
    (highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c) x
      ∂Measure.pi fun _ => ν.restrict A
  have hp0 x : p x ≠ 0 := by grind
  have hq0 x y : 0 < highMarkedResponseMass a V η g w φ c x y := by grind
  have hFI r := normalized_selected_score_energy_integrable_bound ν A hA m pMinus cMass
    hpMinus hcMass hm p hpMeas _ hqMeas
    _ (hRMeas r) hprob
    (by grind) (by grind) (hRaw r)
  have hHI S : Integrable (H S) _ :=
    finite_pi_reindex_integrable (μ.restrict A) (selectedDesignEnumeration S).symm _ (hFI S.card).1
  have high_marked_sample_energy_cell_selected (S x) (hx : x ∈ designMembershipCell n A S) : highMarkedSampleConditionalEnergy n π activation a V η p pReset cReset g w φ c x =
    highMarkedSampleConditionalEnergy S.card π activation a V η p pReset cReset g w φ c
      (x ∘ selectedDesignEmbedding S) := by
    have hmem := design_membership_cell_iff n A S x |>.mp hx
    have hwo i (hi : i ∉ Finset.univ.map (selectedDesignEmbedding S)) : w (x i) = 0 := by
      grind [selected_design_embedding_map]
    have hro e i (hi : i ∉ Finset.univ.map (selectedDesignEmbedding S)) :
        pReset e (x i) = p (x i) := by
      grind [selected_design_embedding_map]
    have high_marked_selected_response_energy (e : Fin S.card ↪ Fin n) (p : Fin n → ℝ) (pReset : E → Fin n → ℝ) (g w : Fin n → ℝ) (φ : Fin n → ι → ℝ) (hp0 : ∀ i, p i ≠ 0) (hq0 : ∀ i b, 0 < ternaryMass a (coefficientRegression η g w φ c i) V b) (hw : ∀ i, i ∉ Finset.univ.map e → w i = 0) (hReset : ∀ z i, i ∉ Finset.univ.map e → pReset z i = p i) : (∫ y, highMarkedLocalScore π activation a V η p pReset cReset g w φ c y ^ 2
      ∂Measure.pi (fun i => ternaryIndexMeasure a (coefficientRegression η g w φ c i) V ha
        (fun b => (hq0 i b).le))) =
    ∫ y, highMarkedLocalScore π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
      cReset (g ∘ e) (w ∘ e) (φ ∘ e) c y ^ 2
      ∂Measure.pi (fun l => ternaryIndexMeasure a
        (coefficientRegression η (g ∘ e) (w ∘ e) (φ ∘ e) c l) V ha (fun b => (hq0 (e l) b).le)) := by
      let μ i := ternaryIndexMeasure a _ V ha
        fun b => (hq0 i b).le
      have hpres : MeasurePreserving (fun y : (Fin n) → (Fin 3) => fun l => y (e l))
        (Measure.pi μ) (Measure.pi (fun l => μ (e l))) := by
        have hc : iIndepFun _ (Measure.pi μ) :=
          iIndepFun_pi (X := fun _ => id) (by fun_prop)
        have hs := iIndepFun.precomp e.injective hc
        use by fun_prop
        simpa [(measurePreserving_eval μ _).map_eq] using (iIndepFun_iff_map_fun_eq_pi_map
          fun l => (measurable_pi_apply _).aemeasurable).mp hs
      let H := fun y =>
        highMarkedLocalScore π activation a V η (p ∘ e) (fun z => pReset z ∘ e)
          cReset (g ∘ e) (w ∘ e) (φ ∘ e) c y ^ 2
      calc
        _ = _ := by
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro y
          exact congrArg (fun z => z ^ 2)
            ((by
              rw [high_marked_local_score_ratio π activation a V η p pReset cReset g w φ c y hp0 hq0,
                high_marked_local_score_ratio π activation a V η _ _
                  cReset (g ∘ e) (w ∘ e) (φ ∘ e) c _ (by grind)
                  fun l b => hq0 _ b]
              have hprod z :
                  (∏ i, pReset z i / p i) *
                      ∏ i, ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
                        ternaryMass a (coefficientRegression η g w φ c i) V (y i) =
                  (∏ l : Fin S.card, pReset z (e l) / p (e l)) *
                      ∏ l : Fin S.card, ternaryMass a (coefficientRegression η g w φ (cReset z) (e l)) V (y (e l)) /
                        ternaryMass a (coefficientRegression η g w φ c (e l)) V (y (e l)) := by
                have finite_product_split_embedding (F : Fin n → ℝ) : ∏ i : Fin n, F i =
                  (∏ i ∈ Finset.univ \ Finset.univ.map e, F i) * ∏ l : Fin S.card, F (e l) := by
                  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.map e))]
                  simp
                rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
                  finite_product_split_embedding]
                have ho : ∏ i ∈ Finset.univ \ Finset.univ.map e,
                    pReset z i / p i *
                      (ternaryMass a (coefficientRegression η g w φ (cReset z) i) V (y i) /
                        ternaryMass a (coefficientRegression η g w φ c i) V (y i)) = 1 := by
                  apply Finset.prod_eq_one
                  grind [coefficientRegression]
                grind
              have hsum : ∑ i, w i ^ 2 * (ternaryVarianceDerivative a (y i) /
                  ternaryMass a (coefficientRegression η g w φ c i) V (y i)) =
                  ∑ l : Fin S.card, w (e l) ^ 2 * (ternaryVarianceDerivative a (y (e l)) /
                    ternaryMass a (coefficientRegression η g w φ c (e l)) V (y (e l))) := by
                have finite_sum_split_embedding (F : Fin n → ℝ) : ∑ i : Fin n, F i =
                  ∑ i ∈ Finset.univ \ Finset.univ.map e, F i + ∑ l : Fin S.card, F (e l) := by simp
                rw [finite_sum_split_embedding]
                have ho : ∑ i ∈ Finset.univ \ Finset.univ.map e,
                    w i ^ 2 * (ternaryVarianceDerivative a (y i) /
                      ternaryMass a (coefficientRegression η g w φ c i) V (y i)) = 0 := by
                  apply Finset.sum_eq_zero
                  grind
                linarith
              simp_rw [mul_assoc, hprod, hsum]
              rfl))
        _ = _ :=
          (integral_map hpres.measurable.aemeasurable (measurable_of_countable H).aestronglyMeasurable).symm.trans
            (congrArg (fun M => ∫ y, H y ∂M) hpres.map_eq)
        _ = _ := rfl
    have he := high_marked_selected_response_energy _
      (p ∘ x) (fun z => pReset z ∘ x) (g ∘ x) (w ∘ x) (φ ∘ x)
      (by grind) (fun i y => hq0 _ y) hwo hro
    rw [high_marked_sample_energy_integral n π activation a V η ha p pReset cReset g w φ c x hq0] at he
    have hs := high_marked_sample_energy_integral S.card π activation a V η ha p pReset cReset
      g w φ c (x ∘ selectedDesignEmbedding S) hq0
    simpa using he.trans hs
  have hEq S x hx :
      F n x = H S fun i => x i.val :=
    high_marked_sample_energy_cell_selected S x hx
  have hFn : Integrable (F n) (Measure.pi fun _ => μ) :=
    by
      have hcover : ⋃ S : Finset _, designMembershipCell n A S = univ := by
        apply Set.eq_univ_of_forall
        intro x
        apply Set.mem_iUnion.mpr
        use Finset.univ.filter fun i => x i ∈ A
        rw [design_membership_cell_iff]
        simp
      have hi : IntegrableOn (F n) (⋃ S : Finset _, designMembershipCell n A S)
          (Measure.pi fun _ => μ) := by
        apply integrableOn_finite_iUnion.mpr
        intro S
        apply ((by
          rw [IntegrableOn, designMembershipCell, Measure.restrict_pi_pi]
          have hs := measurePreserving_piEquivPiSubtypeProd
            (fun i => μ.restrict (if i ∈ S then A else Aᶜ)) fun i => i ∈ S
          have hι : Subtype.fintype (fun i => i ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
          rw [hι] at hs
          have hin : (fun i => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
              fun _ : S => μ.restrict A := by
            simp
          have hout : (fun i => μ.restrict (if i.val ∈ S then A else Aᶜ)) =
              fun _ : {i : Fin n // i ∉ S} => μ.restrict Aᶜ := by
            grind
          rw [hin, hout] at hs
          have hh := hs.integrable_comp_of_integrable ((hHI S).comp_fst _)
          measurability : IntegrableOn (fun x => (H S) fun i => x i.val)
          (designMembershipCell n A S) (Measure.pi fun _ => μ))).congr
        filter_upwards [ae_restrict_mem (design_membership_cell_measurable n A hA S)] with x hx
        grind
      measurability
  use hFn
  apply iid_local_energy_le_factorial_spatial_series μ n A hA _ hFn H hHI
    (fun S z => (Finset.sum_nonneg fun y _ => mul_nonneg (Finset.prod_nonneg (by grind)) (sq_nonneg _))) (by grind)
    _ (high_fixed_score_denominator_pos hpMinus hcMass).le J
    fun r => integral_nonneg fun x => Finset.sum_nonneg fun y _ => sq_nonneg _
  intro S
  have he : ∫ z, F S.card (z ∘ selectedDesignEnumeration S) ∂Measure.pi _ =
      ∫ z, F S.card z ∂Measure.pi _ :=
    finite_pi_reindex_integral (μ.restrict A) (selectedDesignEnumeration S).symm _
  have hs := (hFI S.card).2
  simp at hs
  change ∫ z, F S.card z ∂Measure.pi (fun _ => μ.restrict A) ≤
    highFixedScoreDenominator pMinus cMass ^ S.card * J S.card at hs
  linarith

end

end

section
variable {α ι E : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] [MeasurableSpace E]

theorem highMarkedResponseMass_measurable (a V η g w)
    (hg : Measurable g) (hw : Measurable w) (φ : α → ι → ℝ)
    (hφ : ∀ γ, Measurable fun x => φ x γ) (c y) :
    Measurable fun x => highMarkedResponseMass a V η g w φ c x y := by
  apply ternaryMass_measurable_comp
  fun_prop

theorem highMarkedSampleNumerator_measurable (r π) [SFinite π]
    (activation) (hAct : Measurable activation) (a V η p) (hp : Measurable p) (pReset)
    (hpReset : Measurable (Function.uncurry pReset)) (cReset : E → ι → ℝ)
    (hcReset : ∀ γ, Measurable fun e => cReset e γ)
    (g w) (hg : Measurable g) (hw : Measurable w)
    (φ : α → ι → ℝ) (hφ : ∀ γ, Measurable fun x => φ x γ)
    (c y) :
    Measurable fun x => highMarkedSampleNumerator r π activation a V η p pReset cReset g w φ c x y := by
  have hreg i : Measurable fun z : E × (Fin r → α) =>
      coefficientRegression η (g ∘ z.2) (w ∘ z.2) (φ ∘ z.2) (cReset z.1) i := by
    unfold coefficientRegression
    fun_prop
  have hproduct : Measurable fun z : E × (Fin r → α) =>
      highResponseProduct a V η _ _ _ _ y :=
    Finset.measurable_prod _ fun i _ => ternaryMass_measurable_comp a V _ (hreg i) _
  have hMarked : Measurable fun z : E × (Fin r → α) =>
      activation z.1 * (∏ i, pReset z.1 (z.2 i)) *
        highResponseProduct a V η (g ∘ z.2) (w ∘ z.2) (φ ∘ z.2) (cReset z.1) y :=
    by fun_prop
  have hq i : Measurable fun x =>
      ternaryMass a (coefficientRegression η (g ∘ x) (w ∘ x) (φ ∘ x) c i) V _ :=
    (highMarkedResponseMass_measurable a V η g w hg hw φ hφ c (y i)).comp (measurable_pi_apply i)
  have hvar i : Measurable fun x =>
      highResponseVarianceTerm a V η (g ∘ x) (w ∘ x) (φ ∘ x) c y i := by
    unfold highResponseVarianceTerm
    fun_prop
  exact (hMarked.stronglyMeasurable.integral_prod_left'.measurable).sub (by fun_prop)

end

theorem absolutelyContinuous_path_separation_le {δ r V₀ Vδ : ℝ}
    (hδ : 0 ≤ δ) (hAC : AbsolutelyContinuousOnInterval m 0 δ)
    (hscore : IntervalIntegrable score volume 0 δ)
    (hbound : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → |deriv m t| ≤ r * score t)
    (hfirst : |m 0 - V₀| ≤ r) (hlast : |m δ - Vδ| ≤ r) :
    |Vδ - V₀| ≤ (2 + ∫ t in 0..δ, score t) * r := by
  have hchange : |m δ - m 0| ≤ r * ∫ t in 0..δ, score t := by
    rw [← hAC.integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul]
    apply show ‖∫ t in 0..δ, deriv m t‖ ≤ _ from
      intervalIntegral.norm_integral_le_of_norm_le hδ ?_ (hscore.const_mul r)
    filter_upwards [hbound] with t ht hmem
    exact ht (by grind)
  grind

theorem probability_absolutelyContinuous_score_path_risk_lower_bound
     [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) (T) (R : ℝ → Ω → ℝ) (V : ℝ → ℝ)
    (δ r risk D ε) (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (hprob : ∀ t ∈ Icc 0 δ, IsProbabilityMeasure (P t))
    (hT : ∀ t ∈ Icc 0 δ, MemLp T 2 (P t))
    (hR : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → MemLp (R t) 2 (P t))
    (hcenter : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → ∫ x, R t x ∂P t = 0)
    (hAC : AbsolutelyContinuousOnInterval (fun t => ∫ x, T x ∂P t) 0 δ)
    (hderiv : ∀ᵐ t ∂volume, t ∈ Icc 0 δ →
      HasDerivAt (fun u => ∫ x, T x ∂P u) (∫ x, T x * R t x ∂P t) t)
    (hrisk : ∀ t ∈ Icc 0 δ, ∫ x, (T x - V t) ^ 2 ∂P t ≤ r ^ 2)
    (hscoreInt : IntervalIntegrable
      (fun t => Real.sqrt (∫ x, R t x ^ 2 ∂P t)) volume 0 δ)
    (hriskEq : r ^ 2 = risk + D ^ 2 * ε) :
    (V δ - V 0) ^ 2 /
      (2 + ∫ t in 0..δ, Real.sqrt (∫ x, R t x ^ 2 ∂P t)) ^ 2
      - D ^ 2 * ε ≤ risk := by
  simpa using
    path_risk_lower_bound (intervalIntegral.integral_nonneg_of_forall hδ (by simp)) hr (by simp) ((by
      apply absolutelyContinuous_path_separation_le hδ hAC hscoreInt
      · filter_upwards [hR, hcenter, hderiv] with t hRt hct hdt ht
        let _ := hprob t ht
        have probability_score_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (R V) (hT : MemLp T 2 μ) (hR : MemLp R 2 μ) (hcenter : ∫ x, R x ∂μ = 0) (hrisk : ∫ x, (T x - V) ^ 2 ∂μ ≤ r ^ 2) : |∫ x, T x * R x ∂μ| ≤ r * Real.sqrt (∫ x, R x ^ 2 ∂μ) := by
          have hTRInt : Integrable (fun x => T x * R x) μ := hT.integrable_mul hR
          have hid : ∫ x, (T x - V) * R x ∂μ = ∫ x, T x * R x ∂μ := by
            simp_rw [sub_mul]
            rw [integral_sub hTRInt ((hR.const_mul V).integrable (by norm_num)), integral_const_mul, hcenter, mul_zero, sub_zero]
          have hcs := integral_cauchy_schwarz μ (fun x => T x - V) R
            (hT.sub (memLp_const V)) hR
          rw [hid] at hcs
          exact hcs.trans (mul_le_mul_of_nonneg_right
            (Real.sqrt_le_iff.mpr (by tauto)) (Real.sqrt_nonneg _))
        exact (hdt ht).deriv ▸ probability_score_bound _ _ (V t)
          (by tauto) (hRt ht) (hct ht) (by grind)
      · let _ := hprob 0 ⟨le_rfl, hδ⟩
        exact probability_mean_error_le _ T _ r
          (by grind) hr (hrisk 0 ⟨le_rfl, hδ⟩)
      · let _ := hprob δ ⟨hδ, le_rfl⟩
        exact probability_mean_error_le _ T _ r
          (by grind) hr (hrisk δ ⟨hδ, le_rfl⟩) : |V δ - V 0| ≤
      (2 + ∫ t in 0..δ, Real.sqrt (∫ x, R t x ^ 2 ∂P t)) * r)) hriskEq

theorem probability_kernel_integral [MeasurableSpace Α] [MeasurableSpace Ω]
    (μ : Measure Α) [IsProbabilityMeasure μ] (K : Kernel Α Ω) [IsMarkovKernel K]
    (f : Ω → ℝ) (hf : Integrable f (K ∘ₘ μ)) :
    ∫ x, f x ∂K ∘ₘ μ = ∫ a, ∫ x, f x ∂K a ∂μ := by
  have h := Kernel.integral_comp (κ := Kernel.const Unit μ) (a := ())
    (f := f) (by fun_prop)
  simp_all

theorem boundedEstimator_worstCaseRisk_finite (C : ModelConstants d)
    (T : BoundedEstimator C n) : worstCaseRisk C T.val < ∞ := by
  have hb : worstCaseRisk C T.val ≤
      ENNReal.ofReal _ :=
    iSup_le fun θ => (by
      let _ := sampleLaw_isProbability C θ.val θ.property n
      have hV := admissible_variance_effective_interval C θ.val θ.property
      change θ.val.variance ∈ Icc C.varianceLower (effectiveVarianceUpper C) at hV
      have hp : ∀ z, (T.val.val z - θ.val.variance) ^ 2 ≤
          (effectiveVarianceUpper C - C.varianceLower) ^ 2 := by
        intro z
        have habs : |T.val.val z - θ.val.variance| ≤ effectiveVarianceUpper C - C.varianceLower := by
          grind
        nlinarith [sq_abs (T.val.val z - θ.val.variance), abs_nonneg (T.val.val z - θ.val.variance)]
      exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hp z)).trans_eq (by simp) : meanSquaredRisk T.val θ.val ≤
      ENNReal.ofReal ((effectiveVarianceUpper C - C.varianceLower) ^ 2))
  exact hb.trans_lt ENNReal.ofReal_lt_top

theorem paper_score_to_risk [MeasurableSpace Α]
    (C) (σ : ℝ → Measure Α)
    (L : ℝ → Kernel Α _)
    (θ : ℝ → Α → RegressionParameter d) (V : ℝ → ℝ)
    (R : ℝ → (Fin n → Observation d) → ℝ) (δ ε) (hδ : 0 ≤ δ)
    (hσ : ∀ t ∈ Icc 0 δ, IsProbabilityMeasure (σ t))
    (hLprob : ∀ t ∈ Icc 0 δ, IsMarkovKernel (L t))
    (hL : ∀ t ∈ Icc 0 δ, ∀ a, L t a = sampleLaw (θ t a) n)
    (hVθ : ∀ t ∈ Icc 0 δ, ∀ a, (θ t a).variance = V t)
    (hV : ∀ t ∈ Icc 0 δ, V t ∈ Icc C.varianceLower (effectiveVarianceUpper C))
    (bad : ℝ → Set Α) (hbad : ∀ t ∈ Icc 0 δ, MeasurableSet (bad t))
    (hlegal : ∀ t ∈ Icc 0 δ, ∀ a ∉ bad t, Admissible C (θ t a))
    (hmass : ∀ t ∈ Icc 0 δ, (σ t).real (bad t) ≤ ε)
    (hR : ∀ᵐ t ∂volume, t ∈ Icc 0 δ → MemLp (R t) 2 (L t ∘ₘ σ t))
    (hcenter : ∀ᵐ t ∂volume, t ∈ Icc 0 δ →
      ∫ x, R t x ∂L t ∘ₘ σ t = 0)
    (hAC : ∀ T : BoundedEstimator C n, AbsolutelyContinuousOnInterval
      (fun t => ∫ x, T.val.val x ∂L t ∘ₘ σ t) 0 δ)
    (hderiv : ∀ T : BoundedEstimator C n, ∀ᵐ t ∂volume, t ∈ Icc 0 δ →
      HasDerivAt (fun u => ∫ x, T.val.val x ∂L u ∘ₘ σ u)
        (∫ x, T.val.val x * R t x ∂L t ∘ₘ σ t) t)
    (hscoreInt : IntervalIntegrable
      (fun t => Real.sqrt (∫ x, R t x ^ 2 ∂L t ∘ₘ σ t)) volume 0 δ) :
    ENNReal.ofReal ((V δ - V 0) ^ 2 /
      (2 + ∫ t in 0..δ, Real.sqrt (∫ x, R t x ^ 2 ∂L t ∘ₘ σ t)) ^ 2
      - (effectiveVarianceUpper C - C.varianceLower) ^ 2 * ε) ≤ minimaxRisk C n := by
  have hε := measureReal_nonneg.trans (hmass 0 ⟨le_rfl, hδ⟩)
  let P t := L t ∘ₘ σ t
  have hprob t (ht : t ∈ Icc 0 δ) : IsProbabilityMeasure (P t) := by
    let _ := hσ t ht
    let _ := hLprob t ht
    infer_instance
  rw [minimaxRisk_eq_inf_bounded]
  apply le_iInf
  intro T
  let risk := worstCaseRisk C T.val
  let D := effectiveVarianceUpper C - C.varianceLower
  let r := Real.sqrt (risk.toReal + D ^ 2 * ε)
  have hrEq : r ^ 2 = risk.toReal + D ^ 2 * ε :=
    Real.sq_sqrt (by positivity)
  have hTrisk t (ht : t ∈ Icc 0 δ) :
      ∫ x, (T.val.val x - V t) ^ 2 ∂P t ≤ r ^ 2 := by
    let _ := hσ t ht
    let _ := hLprob t ht
    have boundedEstimator_mixture_risk_le_of_exceptional_set (θ : Α → RegressionParameter d) (hL : ∀ a, (L t) a = sampleLaw (θ a) n) (hVθ : ∀ a, (θ a).variance = (V t)) (hlegal : ∀ a ∉ (bad t), Admissible C (θ a)) : ∫ x, (T.val.val x - (V t)) ^ 2 ∂(L t) ∘ₘ (σ t) ≤
      (worstCaseRisk C T.val).toReal + (effectiveVarianceUpper C - C.varianceLower) ^ 2 * ε := by
      let D := effectiveVarianceUpper C - C.varianceLower
      let f x := (T.val.val x - (V t)) ^ 2
      have hfmeas : Measurable f := by
        measurability
      have hf0 x : 0 ≤ f x := sq_nonneg _
      have hcap x := by
        have hh : |T.val.val x - (V t)| ≤ D := by
          grind
        simpa using (sq_le_sq₀ (abs_nonneg _) (by grind)).mpr hh
      have hfi (μ : Measure (Fin n → Observation d)) [IsProbabilityMeasure μ] : Integrable f μ := by
        apply (integrable_const _).mono' hfmeas.aestronglyMeasurable
        exact Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
          exact hcap x
      let e a := ∫ x, f x ∂(L t) a
      have hemeas : Measurable e := hfmeas.stronglyMeasurable.integral_kernel.measurable
      have he0 a : 0 ≤ e a := integral_nonneg hf0
      have hecap a := by
        simpa using integral_mono (hfi ((L t) a)) (by fun_prop) hcap
      have hei : Integrable e (σ t) := by
        apply (integrable_const _).mono' hemeas.aestronglyMeasurable
        exact Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs, abs_of_nonneg (he0 a)]
          exact hecap a
      have hgood a (ha : Admissible C _) := by
        have heq : ENNReal.ofReal (e a) = meanSquaredRisk T.val (θ a) := by
          rw [meanSquaredRisk, ← hL a, hVθ a]
          exact ofReal_integral_eq_lintegral_ofReal (by fun_prop)
            (Filter.Eventually.of_forall hf0)
        have meanSquaredRisk_le_worstCaseRisk (θ) (hθ : Admissible C θ) : meanSquaredRisk T.val θ ≤ worstCaseRisk C T.val := le_iSup (fun θ : {θ : RegressionParameter d // Admissible C θ} =>
            meanSquaredRisk T.val θ.val) ⟨θ, hθ⟩
        have h := ENNReal.toReal_mono (boundedEstimator_worstCaseRisk_finite C T).ne
          (meanSquaredRisk_le_worstCaseRisk _ ha)
        rwa [← heq, ENNReal.toReal_ofReal (he0 a)] at h
      exact probability_kernel_integral (σ t) (L t) f (by fun_prop) ▸ probability_mixture_exceptional_risk_bound (σ t) e (bad t) (hbad t ht)
        _ D ε hei ENNReal.toReal_nonneg
        (by simp_all)
        (Filter.Eventually.of_forall fun a _ => hecap a) (hmass t ht)
    exact hrEq ▸ boundedEstimator_mixture_risk_le_of_exceptional_set _
      (by grind) (hVθ t ht) (hlegal t ht)
  have hT t (ht : t ∈ Icc 0 δ) : MemLp T.val.val 2 (P t) := by
    let _ := hprob t ht
    apply MemLp.of_bound T.val.property.aestronglyMeasurable (effectiveVarianceUpper C)
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (C.varianceLower_pos.le.trans (by grind))]
    grind
  have hlower := probability_absolutelyContinuous_score_path_risk_lower_bound
    P T.val.val R V δ r risk.toReal D ε hδ (Real.sqrt_nonneg _) hprob hT hR hcenter (hAC T)
    (hderiv T) hTrisk hscoreInt hrEq
  simpa [risk, ENNReal.ofReal_toReal
    (boundedEstimator_worstCaseRisk_finite C T).ne] using ENNReal.ofReal_le_ofReal hlower

def localScorePathLength (c B I : ℝ) := c / (1 + B + I)

theorem localScorePathLength_energy_le (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hI : 0 ≤ I) : localScorePathLength c B I * I ≤ c := by
  rw [localScorePathLength, div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

theorem score_cost_numeric (hc : 0 < c)
    (hB : 0 ≤ B) (hI : 0 ≤ I) (hscore0 : 0 ≤ score)
    (hscore : score ≤ localScorePathLength c B I * I) :
    c ^ 2 / (3 * (2 + c) ^ 2) * η ^ 4 / (1 + B ^ 2 + I ^ 2) ≤
      η ^ 4 * localScorePathLength c B I ^ 2 / (2 + score) ^ 2 := by
  have hsc := hscore.trans (localScorePathLength_energy_le hc.le hB hI)
  have hprod : (2 + score) ^ 2 * (1 + B + I) ^ 2 ≤
      3 * (2 + c) ^ 2 * (1 + B ^ 2 + I ^ 2) := by
    calc
      _ ≤ _ :=
        by gcongr
      _ ≤ (2 + c) ^ 2 * (3 * (1 + B ^ 2 + I ^ 2)) :=
        mul_le_mul_of_nonneg_left ((by nlinarith [sq_nonneg (1 - I), sq_nonneg (B - I)])) (sq_nonneg _)
      _ = _ := by ring
  have hfrac : c ^ 2 * η ^ 4 /
      (3 * (2 + c) ^ 2 * (1 + B ^ 2 + I ^ 2)) ≤
      c ^ 2 * η ^ 4 / ((2 + score) ^ 2 * (1 + B + I) ^ 2) := by
    gcongr
  calc
    _ = _ := by
      grind
    _ ≤ _ := hfrac
    _ = _ := by
      unfold localScorePathLength
      field_simp <;> ring

def poissonCountWeight (x : ℝ) (k) := x ^ k / k.factorial

theorem poissonCountWeight_nonneg (hx : 0 ≤ x) (k) :
    0 ≤ poissonCountWeight x k := by unfold poissonCountWeight; positivity

theorem poissonCountWeight_summable (x) : Summable (poissonCountWeight x) :=
  Real.summable_pow_div_factorial x

theorem poissonCountWeight_add_le (hx : 0 ≤ x) (a j) :
    poissonCountWeight x (a + j) ≤ poissonCountWeight x a * poissonCountWeight x j := by
  have hf : a.factorial * j.factorial ≤ ((a + j).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a j)
  simpa [poissonCountWeight, pow_add, div_mul_div_comm] using div_le_div_of_nonneg_left (pow_nonneg hx (a + j))
    (by positivity) hf

theorem polynomial_count_factor_le (k r : ℕ) :
    k ^ r ≤ ((2 : ℝ) ^ r) ^ k := by
  have hk : k ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k).le
  simpa [← pow_mul, Nat.mul_comm] using pow_le_pow_left₀ (Nat.cast_nonneg k) hk r

theorem poissonCountWeight_mono (hx : 0 ≤ x) (hxy : x ≤ y) (k) :
    poissonCountWeight x k ≤ poissonCountWeight y k := div_le_div_of_nonneg_right (by gcongr) (Nat.cast_nonneg _)

theorem finite_poissonCountWeight_tail_le (hx : 0 ≤ x) (a J) :
    ∑ j ∈ Finset.range J, poissonCountWeight x (a + j) ≤
      Real.exp x * poissonCountWeight x a := (((poissonCountWeight_summable x).comp_injective fun _ _ h => Nat.add_left_cancel h).sum_le_tsum _ fun j _ => poissonCountWeight_nonneg hx _).trans
    (((((poissonCountWeight_summable x).comp_injective fun _ _ h => Nat.add_left_cancel h).tsum_le_tsum (poissonCountWeight_add_le hx a) ((poissonCountWeight_summable x).mul_left _)).trans_eq (by
        rw [tsum_mul_left, (by
        simpa [poissonCountWeight, Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq : ∑' k, poissonCountWeight x k = Real.exp x), mul_comm])))

def aliasTailConstant (A Csharp C L) :=
  1 + A * Real.exp (Csharp * C) + Csharp * C * Real.exp L

theorem aliasTailConstant_ge_one
    (hA : 0 ≤ A) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C) :
    1 ≤ aliasTailConstant A Csharp C L := by
  unfold aliasTailConstant
  have h1 : 0 ≤ A * Real.exp (Csharp * C) := by positivity
  have h2 : 0 ≤ Csharp * C * Real.exp L := by positivity
  linarith

theorem poissonCountWeight_exp_absorption (hx : 0 ≤ x) (hL : 0 ≤ L) (M : ℕ) :
    Real.exp (L * M) * poissonCountWeight x (M + 1) ≤
      poissonCountWeight (x * Real.exp L) (M + 1) := by
  have he : Real.exp (L * M) ≤ Real.exp (L * (M + 1)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h := mul_le_mul_of_nonneg_right he (poissonCountWeight_nonneg hx (M + 1))
  have heq : Real.exp (L * (M + 1)) = Real.exp L ^ (M + 1) := by
    rw [← Real.exp_nat_mul]
    grind
  rw [heq] at h
  simpa [poissonCountWeight, mul_pow, div_eq_mul_inv, mul_assoc, mul_left_comm] using h

/-- Actual count energies may be supplied only on the finite selected tail.
The fixed constant is chosen before M and the number of counted terms. -/
theorem finite_alias_energy_tail_le
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hCs : 0 ≤ Csharp) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hmu : 0 ≤ mu) (hmu1 : mu ≤ 1)
    (M J) (R : ℕ → ℝ)
    (hR : ∀ j ∈ Finset.range J, R (M + 1 + j) ≤
      A * P * Real.exp (L * M) * C ^ (M + 1 + j)) :
    ∑ j ∈ Finset.range J, poissonCountWeight (Csharp * mu) (M + 1 + j) * R (M + 1 + j) ≤
      aliasTailConstant A Csharp C L * P *
        poissonCountWeight (aliasTailConstant A Csharp C L * mu) (M + 1) := by
  let K := aliasTailConstant A Csharp C L
  have hK1 : 1 ≤ K := aliasTailConstant_ge_one hA hCs hC
  have hb j (hj : j ∈ Finset.range J) :
      poissonCountWeight (Csharp * mu) (M + 1 + j) * R (M + 1 + j) ≤
      A * P * Real.exp (L * M) * poissonCountWeight (Csharp * C * mu) (M + 1 + j) := by
    convert mul_le_mul_of_nonneg_left (hR j hj)
      (poissonCountWeight_nonneg (mul_nonneg hCs hmu) (M + 1 + j)) using 1 <;> unfold poissonCountWeight <;> rw [mul_pow] <;> ring
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  have ht := finite_poissonCountWeight_tail_le (by positivity : 0 ≤ Csharp * C * mu) (M + 1) J
  have hexp : Real.exp (Csharp * C * mu) ≤ Real.exp (Csharp * C) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hCs hC])
  have hbase : Csharp * C * Real.exp L * mu ≤ K * mu :=
    mul_le_mul_of_nonneg_right ((by
      unfold aliasTailConstant
      have h : 0 ≤ A * Real.exp (Csharp * C) := by positivity
      linarith : Csharp * C * Real.exp L ≤ aliasTailConstant A Csharp C L)) hmu
  calc
    _ ≤ _ := hs.trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ A * P * Real.exp (L * M)))
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp (poissonCountWeight_nonneg (by positivity) _)) (by positivity)
    _ = _ := by ring
    _ ≤ A * Real.exp (Csharp * C) * P *
        poissonCountWeight _ _ :=
      mul_le_mul_of_nonneg_left (poissonCountWeight_exp_absorption (by positivity) hL M) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul
        (mul_le_mul_of_nonneg_right ((by
          unfold aliasTailConstant
          have h : 0 ≤ Csharp * C * Real.exp L := by positivity
          linarith)) hP)
        (poissonCountWeight_mono (by positivity) (by linarith) _)
        (poissonCountWeight_nonneg (by positivity) _)
        (by positivity)
    _ = _ := rfl

section
attribute [local instance] Classical.propDecidable

section
attribute [local irreducible] highUnionSourceDensity highUnionSourceState historyMarkedAppend
theorem crude_raw_square_energy_pointwise (Chi η B)
    (hChi : 0 ≤ Chi) (hB : 0 ≤ B)
    (R)
    (hcap : ∀ x y, |R x y| ≤ Chi^n*η^2*(B+1)) (x : Fin n → Covariate d) :
    selectedRawSquareEnergy R x ≤ (3*Chi^2)^n*η^4*(B+1)^2 := by
  have hp (y) : R x y ^ 2 ≤ Chi^(2*n)*η^4*(B+1)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcap x y)
    simp at hh
    convert hh using 1 <;> (try rw [mul_pow,mul_pow,←pow_mul]) <;> ring
  have he : selectedRawSquareEnergy R x = ∑ y : Fin n → Fin 3, R x y ^ 2 := by
    apply Finset.sum_congr (by grind)
    simp
  calc
    _ = _ := he
    _ ≤ ∑ _y : Fin n → Fin 3, Chi^(2*n)*η^4*(B+1)^2 :=
      Finset.sum_le_sum (by grind)
    _ = _ := by
      simp
      ring

section Marked
variable {d k D : ℕ} {I : Type*} [Fintype I] {E : I → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  [NeZero k] [LinearOrder (HighWindowLabels d k)]

def highUnionSourceMarkedNumerator (C R n a V η j)
    (h : HistoryMarked (fun i j => j ∈ highNeighborLabels d k i) (HighUnionMark E))
    (x y) :=
  highMarkedSampleNumerator n (highUnionLaw R (highCenterMix C))
    (highUnionActivation R (highCenterMix C)) a V η
    (highUnionSourceDensity C R h) (highUnionSourceResetDensity C R j h)
    (highUnionSourceResetCoefficient C R j h)
    (highLocalFieldWithout d k D η (highUnionSourceState C R h).2 j)
    (highPeriodicTensor d k j) (fun x => highLocalFrameFeature k j x)
    ((highUnionSourceState C R h).2 j) x y

end Marked
end

def completeSourceGeometryEnvelope (D M R q : ℕ)
    (aD bD c0 ell N mu C a rho eta Chi Bl : ℝ) : (n : ℕ) → (Fin n → Covariate d) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | 2, U => finePairCountTwoGeometryEnvelope (bD-(M : ℝ)⁻¹) a rho eta N U
  | n+3, U => if n+3 ≤ D then
      completeSourceHigherGeometryEnvelope (D := D) aD bD c0 ell N mu M R q C a rho eta U
    else (3*Chi^2)^(n+3)*eta^4*(Bl+1)^2

theorem completeSourceGeometryEnvelope_nonneg (D M R q aD bD c0 ell N mu C a rho eta Chi Bl n) (U : Fin n → Covariate d) :
    0 ≤ completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl n U := by
  rcases n with _|_|_|n
  · rfl
  · rfl
  · have finePairCountTwoGeometryEnvelope_nonneg : 0 ≤ finePairCountTwoGeometryEnvelope (bD - (↑M)⁻¹) a rho eta N U := by unfold finePairCountTwoGeometryEnvelope; positivity
    exact finePairCountTwoGeometryEnvelope_nonneg
  · try simp [completeSourceGeometryEnvelope]
    split_ifs
    · exact completeSourceHigherGeometryEnvelope_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _
    positivity

theorem completeSourceGeometryEnvelope_integrable [NeZero d] (hd : 5 ≤ d)
    (D M R q aD bD c0 ell N mu C a rho eta Chi Bl)
    (hell : 1 ≤ ell) (hN : ell ≤ N) (n) :
    Integrable (completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl n)
      (fullSpatialPatchDesign d n) := by
  rcases n with _|_|_|n
  · fun_prop
  · exact integrable_zero _ _ _
  · exact (finePairCountTwoGeometryEnvelope_integrable_and_le (by omega) _ _ _ _
      (by linarith)).1
  · change Integrable (fun U => if n+3 ≤ D then
      completeSourceHigherGeometryEnvelope aD bD c0 ell N mu M R q C a rho eta U
      else (3*Chi^2)^(n+3)*eta^4*(Bl+1)^2) (fullSpatialPatchDesign d (n+3))
    split_ifs
    · exact completeSourceHigherGeometryEnvelope_integrable hd (by omega) _ _ _ _ _ _ _ _ _ _ _ _ _ hell hN
    fun_prop

theorem completeSourceGeometryEnvelope_exterior_integral (D M R q n aD bD c0 ell N mu C a rho eta Chi Bl) (hn : D < n+3) :
    ∫ U, completeSourceGeometryEnvelope D M R q aD bD c0 ell N mu C a rho eta Chi Bl _ U
      ∂fullSpatialPatchDesign d (n+3) =
      (3*2^d*Chi^2)^(n+3)*eta^4*(Bl+1)^2 := by
  have fullSpatialPatchDesign_real_univ (n) : (fullSpatialPatchDesign d n).real univ = 2^(d*n) := by
    simp only [fullSpatialPatchDesign, measureReal_def, Measure.pi_univ,
      Measure.restrict_apply_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow]
    change volume.real _^n = _
    rw [spatialPatchBox_real_volume, pow_mul]
  simp [completeSourceGeometryEnvelope, if_neg (not_le.mpr hn), fullSpatialPatchDesign_real_univ]
  ring

end
end NearlyMinimax
