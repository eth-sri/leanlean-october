/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Lateral.ReflectionJointLaw
public import DOZZ.Brownian.Reflection.LastCut
public import DOZZ.Brownian.Williams.Disintegration
public import DOZZ.Correlations.Continuity.CutoffContinuity
public import DOZZ.ShiftEquations.TwoPole.Expansion

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped _root_.ENNReal _root_.NNReal

/-!
# One reflection witness for every charge on the supplied space

This is `exists_reflectionData_family`, in the Williams form. A source lateral projection carries a
radial path `A` whose two halves are independent standard Brownian motions, and `A` is independent
of the lateral measure. For a drift `ν > 0`, the path of a Brownian half after the global maximum of
its drifted version has the negative conditioned entrance law (Williams' decomposition). Taking a
measurable version of this post-maximum map and applying it to both halves of `A` gives two
independent conditioned paths, each a measurable function of `A`, hence jointly independent of the
lateral measure. One pair `(B, Z)` thus carries the reflection data of every charge `α < Q` at once,
with `Z` the given projection.
-/

/-- Williams: the post-maximum path of a Brownian path law has the negative conditioned law. -/
theorem map_brownianPostMaximumPath_eq (P : Measure BrownianPath)
    (hB : IsBrownianReal (fun t p => p t) P) (ν : ℝ) (hν : 0 < ν)
    (Q : Measure BrownianPath) (hQ : IsNegativeConditionedBrownianLaw ν Q) :
    P.map (brownianPostMaximumPath ν) = Q := by
  have brownian_williams_maximum_disintegration :
      AEMeasurable (driftedBrownianMaximum ν) P ∧
        AEMeasurable (brownianPreMaximumSegment ν) P ∧
        AEMeasurable (brownianPostMaximumPath ν) P ∧
        (∀ m : ℝ, 0 < m → AEMeasurable (positiveDriftFirstHitSegment ν m) P) ∧
        ∀ (F : ℝ × StoppedBrownianPath → ℝ≥0∞) (G : BrownianPath → ℝ≥0∞),
          Measurable F → Measurable G →
            (AEMeasurable (fun m =>
              ∫⁻ u, F (m, u) ∂P.map (positiveDriftFirstHitSegment ν m))
                (brownianMaximumReferenceLaw ν) ∧
            ∫⁻ p, F (driftedBrownianMaximum ν p, brownianPreMaximumSegment ν p) *
              G (brownianPostMaximumPath ν p) ∂P =
            ∫⁻ m,
              (∫⁻ u, F (m, u) ∂P.map (positiveDriftFirstHitSegment ν m)) *
                (∫⁻ q, G q ∂Q) ∂brownianMaximumReferenceLaw ν) := by
    refine ⟨aemeasurable_driftedBrownianMaximum P hB ν hν,
      aemeasurable_brownianPreMaximumSegment P hB ν hν,
      aemeasurable_brownianPostMaximumPath P hB ν hν,
      fun m _ => (measurable_positiveDriftFirstHitSegment ν m).aemeasurable,?_⟩
    intro F G hF hG
    exact ⟨aemeasurable_positiveFirstHit_kernel P hB ν F hF,
      brownianPath_williams_measurable_lintegral P hB ν hν Q hQ F hF G hG⟩
  have _ := isProbabilityMeasure_brownianWilliamsPrefixLaw P hB ν hν
  have _ := hQ.2.1
  obtain ⟨hM, hPre, hPost, -⟩ :=
    brownian_williams_maximum_disintegration
  have hj := congrArg (fun μ => μ.map Prod.snd)
    (brownianPath_williams_joint_map P hB ν hν Q hQ)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
    ((hM.prodMk hPre).prodMk hPost), Measure.map_snd_prod, measure_univ, one_smul] at hj
  exact hj

/-- **The reflection witness** (Williams form). A source lateral projection with its lateral law
carries reflection data for every charge below `Q`, all with the same lateral measure. -/
theorem exists_reflectionData_family {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (γ : ℝ) (M : Ω → Measure ℂ) (Z : Ω → Measure ℝ)
    (hSLP : IsSourceLateralProjection P X γ M Z) (hZ : IsLateralGMCOf P γ Z) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath,
      ∀ α : ℝ, α < Q γ → IsReflectionData P γ α (B α) Z := by
  obtain ⟨-, -, A, -, hAm, -, hBp, hBn, hInd, -, hAL, hZeq⟩ := hSLP
  have hWp :=
    continuous_radialPositiveHalf.measurable.comp_aemeasurable hAm
  have hWn :=
    continuous_radialNegativeHalf.measurable.comp_aemeasurable hAm
  have hLp := radialPositiveHalf_map_isBrownian P A hAm hBp
  have hLn := radialNegativeHalf_map_isBrownian P A hAm hBn
  have key : ∀ ν : ℝ, ∃ g : BrownianPath → BrownianPath, Measurable g ∧
      (0 < ν → IsNegativeConditionedBrownianLaw ν
        ((P.map fun ω => radialPositiveHalf (A ω)).map g)) := by
    intro ν
    by_cases hν : 0 < ν
    · obtain ⟨Qν, hQν, -⟩ := (existsUnique_negativeConditionedBrownianLaw_of_exists ν
      (exists_negativeConditionedBrownianLaw_of_wiener ν hν.le))
      have hae := aemeasurable_brownianPostMaximumPath _ hLp ν hν
      refine ⟨hae.mk _, hae.measurable_mk, fun _ => ?_⟩
      rw [Measure.map_congr hae.ae_eq_mk.symm,
        map_brownianPostMaximumPath_eq _ hLp ν hν Qν hQν]
      exact hQν
    · exact ⟨id, measurable_id, (absurd · hν)⟩
  choose g hgm hg using key
  refine ⟨fun α ω => (g (Q γ - α) (radialPositiveHalf (A ω)),
    g (Q γ - α) (radialNegativeHalf (A ω))), fun α hα => ?_⟩
  have hν := sub_pos.mpr hα
  refine ⟨⟨⟨(hgm _).comp_aemeasurable hWp, ?_⟩, ⟨(hgm _).comp_aemeasurable hWn, ?_⟩, ?_⟩,
    hZ, ?_⟩
  · erw [← AEMeasurable.map_map_of_aemeasurable (hgm _).aemeasurable hWp]
    exact hg _ hν
  · erw [← AEMeasurable.map_map_of_aemeasurable (hgm _).aemeasurable hWn, brownianPath_measure_unique _ _ hLn hLp]
    exact hg _ hν
  · exact (radialHalves_indepFun P A hInd).comp (hgm _) (hgm _)
  · exact (hAL.comp (((hgm _).comp continuous_radialPositiveHalf.measurable).prodMk
      ((hgm _).comp continuous_radialNegativeHalf.measurable)) measurable_id).congr (ae_of_all _ fun _ => rfl)
      (hZeq.mono fun _ h => h.symm)

/-!
# The reflection endpoint at `Q`

The endpoint conjunct of `reflection_endpoint_and_gamma_continuity` ([KRV, §10.6]): along any
reflection witness family on the physical interval, the unit-volume moment tends to `1` and the full
coefficient to `-1` as `α ↑ Q`. The moment limit is the zero-drift small-power limit with exponent
`2ν/γ`, reparameterized by `ν = Q - α`; the lateral measure is almost surely nonzero by its unit
inverse moments.
-/

/-- The unit-volume reflection moment tends to one as `α ↑ Q`. -/
theorem reflectionBarR_tendsto_one_Q {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (hγ : 0 < γ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) :
    Tendsto (fun α : ℝ => reflectionBarR P γ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 1) := by
  have hν₁ : 0 < Q γ - γ / 2 := by rw [show Q γ - γ / 2 = 2 / γ by unfold Q; ring]; positivity
  have hdata : ∀ ν : ℝ, 0 < ν → ν < Q γ - γ / 2 →
      IsReflectionData P γ (Q γ - ν) (B (Q γ - ν)) Z := fun ν hν hν₁ =>
    hData _ (by linarith) (by linarith)
  have hZ := (hdata _ (half_pos hν₁) (half_lt_self hν₁)).2.1
  have hMoment := twoSidedReflectionMass_rpow_tendsto_one_of_ne_zero P γ (Q γ - γ / 2) hγ hν₁ Z
    (fun ν => B (Q γ - ν))
    (fun ν hν hν₁' => by simpa using (hdata ν hν hν₁').1) hZ
    (fun ν hν hν₁' => (hdata ν hν hν₁').2.2) (lateralGMC_ne_zero_ae P γ Z hZ) _ (by
      have hc : Continuous (2 * · / γ) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds))
    (fun ν hν => (div_pos (mul_pos two_pos hν) hγ).le)
  have hEq : (fun α : ℝ => reflectionBarR P γ α (B α) Z) =
      (fun α => (∫⁻ ω, ENNReal.rpow (twoSidedReflectionMass γ
        (B (Q γ - (Q γ - α))) Z ω) (2 * (Q γ - α) / γ) ∂P).toReal) := by
    funext α
    simp [reflectionBarR, reflectionExponent]
  exact hEq ▸ hMoment.comp (by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (Q γ - ·) (Q γ) := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sub_pos.mpr hα)

/-- **The endpoint conjunct of `reflection_endpoint_and_gamma_continuity`**: along any physical
witness family, `R̄ → 1` and `R → -1` as `α ↑ Q`. -/
theorem reflection_endpoint_limits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ μ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hμ : 0 < μ)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hData : ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (B α) Z) :
    Tendsto (fun α : ℝ => reflectionBarR P γ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 1) ∧
      Tendsto (fun α : ℝ => reflectionR P γ μ α (B α) Z) (𝓝[<] (Q γ)) (𝓝 (-1)) :=
  ⟨reflectionBarR_tendsto_one_Q P γ hγ B Z hData, reflectionR_tendsto_Q P γ μ hγ hγ2 hμ B Z hData⟩

/-!
# Joint continuity of the unit-volume structure constant

Through the finite frame `(0, 2, -2)` the structure constant is a continuous positive multiple of
the finite-position unit-volume moment, which is jointly continuous in `(γ, α)` on compact subsets
of the strict extended domain (`unitVolumeNPoint_jointly_continuous_parameters`). This is the last
conjunct of `DOZZ.reflection_endpoint_and_gamma_continuity`.
-/

/-- The three charges of the extended domain satisfy the `N`-point extended bounds. -/
theorem extendedSeibergN_of_extendedSeiberg3 {γ α₁ α₂ α₃ : ℝ}
    (h : ExtendedSeiberg3 γ α₁ α₂ α₃) : ExtendedSeibergN γ ![α₁, α₂, α₃] := by
  obtain ⟨h1, h2, h3, hs⟩ := h
  have hsN : -nPointSExp γ ![α₁, α₂, α₃] = -sExp γ α₁ α₂ α₃ := by
    unfold nPointSExp sExp
    simp [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  · rw [hsN]
    grind
  · intro i
    rw [hsN]
    fin_cases i
    · exact lt_of_lt_of_le hs ((min_le_right _ _).trans (min_le_left _ _))
    · exact lt_of_lt_of_le hs ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    · exact lt_of_lt_of_le hs ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))

theorem distinct_pole_frame : ∀ i j : Fin 3, i ≠ j →
    (![0, 2, -2] : Fin 3 → ℂ) i ≠ (![0, 2, -2]) j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | (simp_all; done) | norm_num

theorem nPointCoulombPrefactor_pole_frame_pos (α : Fin 3 → ℝ) :
    0 < nPointCoulombPrefactor α ![0, 2, -2] := by
  unfold nPointCoulombPrefactor
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split_ifs with hij
  · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
      (distinct_pole_frame i j (ne_of_lt hij)))) _
  · exact one_pos

theorem continuous_nPointCoulombPrefactor_pole_frame :
    Continuous (nPointCoulombPrefactor · ![0, 2, -2]) := by
  unfold nPointCoulombPrefactor
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs with hij
  · exact continuous_const.rpow ((continuous_apply i).mul (continuous_apply j)).neg
      fun _ => Or.inl (norm_pos_iff.mpr (sub_ne_zero.mpr (distinct_pole_frame i j (ne_of_lt hij)))).ne'
  · exact continuous_const

theorem vec_three_eta (α : Fin 3 → ℝ) : (![α 0, α 1, α 2]) = α := by
  funext i
  fin_cases i <;> rfl

/-- **Joint continuity of the unit-volume structure constant** (last conjunct of
`DOZZ.reflection_endpoint_and_gamma_continuity`). -/
theorem continuousOn_unitVolumeStructureConstant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ) (hX : IsEquatorGFF P X)
    (hM : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ))
    (K : Set (ℝ × (Fin 3 → ℝ))) (hK : IsCompact K)
    (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ ExtendedSeiberg3 q.1 (q.2 0) (q.2 1) (q.2 2)) :
    ContinuousOn (fun q => unitVolumeStructureConstant P (M q.1) q.1 (q.2 0) (q.2 1) (q.2 2))
      K := by
  have hcont := unitVolumeNPoint_jointly_continuous_parameters (N := 3) le_rfl P X M
    ![0, 2, -2] distinct_pole_frame K hK (fun q hq => ⟨(hKdom q hq).1, (hKdom q hq).2.1, by
      exact (vec_three_eta q.2).symm ▸ extendedSeibergN_of_extendedSeiberg3 (hKdom q hq).2.2⟩) hX
    (fun q hq => hM _ (hKdom q hq).1 (hKdom q hq).2.1)
  have hγne : ∀ q ∈ K, q.1 ≠ 0 := fun q hq => (hKdom q hq).1.ne'
  have hfst : ContinuousOn Prod.fst K := continuous_fst.continuousOn
  have hQc : ContinuousOn (Q ·.1) K := by
    exact (continuousOn_const.div hfst hγne).add (hfst.div_const _)
  have hsum : Continuous fun q : ℝ × (Fin 3 → ℝ) => q.2 0 + q.2 1 + q.2 2 := by fun_prop
  have hsc : ContinuousOn (fun q => sExp q.1 (q.2 0) (q.2 1) (q.2 2)) K := by
    exact (hsum.continuousOn.sub (continuousOn_const.mul hQc)).div hfst hγne
  have hpre : Continuous fun q : ℝ × (Fin 3 → ℝ) => q.1 * (q.2 1 + q.2 2) := by fun_prop
  have hexp :=
    hpre.continuousOn.mul hsc.neg
  refine (((continuousOn_const.rpow hexp fun _ _ => Or.inl two_ne_zero).div
    (continuous_nPointCoulombPrefactor_pole_frame.comp continuous_snd).continuousOn
    fun q _ => (nPointCoulombPrefactor_pole_frame_pos q.2).ne').mul hcont).congr fun q hq => ?_
  have h := unitVolumeStructureConstant_eq_nPoint P X hX q.1 (hKdom q hq).1 (hKdom q hq).2.1
    (M q.1) (hM q.1 (hKdom q hq).1 (hKdom q hq).2.1) (q.2 0) (q.2 1) (q.2 2)
  rw [vec_three_eta] at h
  exact h

/-!
# Continuity in `γ` of the reflection coefficients from the `R̄` representation

On the physical domain `0 < γ < 2`, `γ/2 < α < Q`, the four `l`-function arguments of the
coefficient of [KRV, (formulaforbarR)] (erratum K29, see docs/ERRATA-AND-DEVIATIONS.md) lie in
`(-1, 0)` or `(0, 1)`, away from all poles and zeros of `l(x) = Γ(x)/Γ(1-x)`, so the coefficient is
jointly continuous and nonvanishing. Given the representation `R̄(α) = coefficient · C̄(α, γ, α)`
for every `γ`, the witness independence of `R̄` and the joint continuity of `C̄` give the joint
continuity of `R̄`, and of `R` off its Gamma poles.
-/

/-- The physical reflection domain. -/
def reflectionDomain : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1}

/-- `l` is continuous and nonzero at points `x` with `x` and `1 - x` off the Gamma poles. -/
theorem continuousAt_lFun {x : ℂ} (h1 : ∀ m : ℕ, x ≠ -m) (h2 : ∀ m : ℕ, 1 - x ≠ -m) :
    ContinuousAt lFun x := by
  exact (Complex.differentiableAt_Gamma x h1).continuousAt.div ((Complex.differentiableAt_Gamma _ h2).continuousAt.comp
    (continuous_const.sub continuous_id).continuousAt) (Complex.Gamma_ne_zero h2)

theorem lFun_ne_zero {x : ℂ} (h1 : ∀ m : ℕ, x ≠ -m) (h2 : ∀ m : ℕ, 1 - x ≠ -m) :
    lFun x ≠ 0 :=
  div_ne_zero (Complex.Gamma_ne_zero h1) (Complex.Gamma_ne_zero h2)

/-- A real point strictly between two consecutive integers is off every pole. -/
theorem ofReal_ne_neg_nat_of_mem {r : ℝ} (h : (-1 < r ∧ r < 0) ∨ (0 < r ∧ r < 1) ∨
    (1 < r ∧ r < 2)) : ∀ m : ℕ, (r : ℂ) ≠ -m := by
  intro m hm
  have hr : r = -m := by exact_mod_cast hm
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hr] at h1 h2
    rcases Nat.lt_or_ge m 1 with hm1 | hm1
    · interval_cases m
      norm_num at h2
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
  · linarith
  · linarith

/-- The `l`-arguments of the coefficient at real points of the domain. -/
theorem lFun_arguments_mem {γ α : ℝ} (hq : (γ, α) ∈ reflectionDomain) :
    (-1 < γ / 2 * α - γ ^ 2 / 4 - 1 ∧ γ / 2 * α - γ ^ 2 / 4 - 1 < 0) ∧
      (0 < 1 + γ / 2 * (α - Q γ) ∧ 1 + γ / 2 * (α - Q γ) < 1) ∧
      (-1 < -(γ ^ 2) / 4 ∧ -(γ ^ 2) / 4 < 0) ∧ (0 < γ ^ 2 / 4 ∧ γ ^ 2 / 4 < 1) := by
  obtain ⟨hγ, hγ2, hα1, hα2⟩ := hq
  have hQ : γ / 2 * Q γ = 1 + γ ^ 2 / 4 := by
    rw [Q]
    field_simp
    ring
  have hγsq : γ ^ 2 < 4 := by
    have := pow_lt_pow_left₀ hγ2 hγ.le two_ne_zero
    linarith only [this]
  have h1 := mul_lt_mul_of_pos_left hα1 (by positivity)
  have h2 := mul_lt_mul_of_pos_left hα2 (by positivity)
  have hγsq0 := pow_pos hγ 2
  refine ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by positivity, by linarith⟩⟩

/-- Composition of `l` with a continuous map through an admissible real value. -/
theorem continuousAt_lFun_comp {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hf : ContinuousAt f q) {r : ℝ}
    (hr : f q = r) (hr1 : (-1 < r ∧ r < 0) ∨ (0 < r ∧ r < 1)) :
    ContinuousAt (fun p => lFun (f p)) q ∧ lFun (f q) ≠ 0 := by
  have h1 := hr ▸ ofReal_ne_neg_nat_of_mem (by tauto)
  have h2 : ∀ m : ℕ, 1 - f q ≠ -m := by
    rw [hr, show (1 : ℂ) - r = ((1 - r : ℝ) : ℂ) by push_cast; ring]
    refine ofReal_ne_neg_nat_of_mem ?_
    rcases hr1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  exact ⟨(continuousAt_lFun h1 h2).comp hf, lFun_ne_zero h1 h2⟩

/-- **The `formulaforbarR` coefficient is continuous on the physical domain.** -/
theorem continuousOn_rbarCoefficient :
    ContinuousOn (fun q => rbarCoefficient q.1 (q.2 : ℂ)) reflectionDomain := by
  intro q hq
  apply ContinuousAt.continuousWithinAt
  obtain ⟨ha, hb, hc, hd⟩ := lFun_arguments_mem hq
  have hγ0 := hq.1.ne'
  have hc1 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  have cA := continuousAt_lFun_comp
    (show Continuous (fun p => (p.1 : ℂ) / 2 * (p.2 : ℂ) - (p.1 : ℂ) ^ 2 / 4 - 1) from
      (((hc1.div_const 2).mul (Complex.continuous_ofReal.comp continuous_snd)).sub ((hc1.pow 2).div_const 4)).sub continuous_const).continuousAt
    (r := q.1 / 2 * q.2 - q.1 ^ 2 / 4 - 1) (by push_cast; ring) (Or.inl ha)
  have cB := continuousAt_lFun_comp (f := fun p =>
      1 + p.1 / 2 * (p.2 - Q p.1)) (by
        have : ContinuousAt (fun p : ℝ × ℝ => Q p.1) q := (continuousAt_const.div continuous_fst.continuousAt hγ0).add
            (continuous_fst.continuousAt.div_const _)
        exact continuousAt_const.add ((Complex.continuous_ofReal.comp continuous_fst).continuousAt
          |>.div_const _ |>.mul ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.sub
          (Complex.continuous_ofReal.continuousAt.comp this))))
    (r := 1 + q.1 / 2 * (q.2 - Q q.1)) (by push_cast; ring) (Or.inr hb)
  have cC := continuousAt_lFun_comp (f := fun p : ℝ × ℝ => -((p.1 : ℂ) ^ 2) / 4)
    (show Continuous (fun p : ℝ × ℝ => -((p.1 : ℂ) ^ 2) / 4) from
      (hc1.pow 2).neg.div_const 4).continuousAt
    (r := -(q.1 ^ 2) / 4) (by push_cast; ring) (Or.inl hc)
  have cD := continuousAt_lFun_comp
    (show Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) ^ 2 / 4) from (hc1.pow 2).div_const 4).continuousAt
    (r := q.1 ^ 2 / 4) (by push_cast; ring) (Or.inr hd)
  exact ((continuousAt_const.div (Complex.continuous_ofReal.comp continuous_fst).continuousAt
    (Complex.ofReal_ne_zero.mpr hγ0)).mul cA.1).div ((cB.1.mul cC.1).mul cD.1) (mul_ne_zero (mul_ne_zero cB.2 cC.2) cD.2)

/-- The charges `(α, γ, α)` of the `R̄` representation lie in the extended domain. -/
theorem extendedSeiberg3_reflection {γ α : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) (hα1 : γ / 2 < α)
    (hα2 : α < Q γ) : ExtendedSeiberg3 γ α γ α := by
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  refine ⟨hα2, (by
    rw [hQ]
    have : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ (by norm_num) hγ]
      exact mul_self_lt_mul_self hγ.le hγ2
    linarith), hα2, ?_⟩
  conv_lhs => equals (2 * Q γ - 2 * α - γ) / γ =>
    unfold sExp
    ring
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
  · rw [div_lt_div_iff₀ hγ (by positivity), hQ]
    field_simp
    nlinarith
  · grind
  · rw [div_lt_iff₀ hγ]
    conv_rhs => equals 2 * (Q γ - γ) => field_simp
    linarith
  · grind

/-- **The `R̄` representation gives `R̄ = Re(coefficient) · C̄(α, γ, α)`** for any reflection
data. -/
theorem reflectionBarR_eq_coefficient_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ)
    (hM : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ))
    (hBarRRepresentation : ∀ (γ : ℝ) (Mγ : Ω → Measure ℂ) (_ : 0 < γ) (_ : γ < 2) (_ : IsGMCOf P X γ Mγ)
      (I : Set ℝ) (_ : IsCompact I) (_ : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ Mγ Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V : Set ℂ, IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f (α : ℂ) = (unitVolumeStructureConstant P Mγ γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
              ∀ α ∈ I, rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                (reflectionBarR P γ α (B α) Z : ℂ))
    {γ α : ℝ} (hq : (γ, α) ∈ reflectionDomain) (B : Ω → BrownianPath × BrownianPath)
    (Z : Ω → Measure ℝ) (hData : IsReflectionData P γ α B Z) :
    reflectionBarR P γ α B Z =
      (rbarCoefficient γ (α : ℂ) * (unitVolumeStructureConstant P (M γ) γ α γ α : ℂ)).re := by
  obtain ⟨hγ, hγ2, hα1, hα2⟩ := hq
  obtain ⟨B', Z', -, hRD', V, -, -, f, -, hf, -, hcoef⟩ := hBarRRepresentation γ _ hγ hγ2 (hM γ hγ hγ2)
    {α} isCompact_singleton (by
      grind)
  have hc := hcoef α rfl
  rw [hf α rfl] at hc
  rw [hc, Complex.ofReal_re]
  exact reflectionBarR_eq_of_isReflectionData P P γ α B Z _ Z' hData (hRD' α rfl)

/-!
# Endpoint limits and continuity in `γ` from the `R̄` representation

The reflection witnesses for all `γ` come from the lateral decomposition and the Williams
post-maximum witness family; the endpoint limits are `reflection_endpoint_limits`; the joint
continuity of `C̄` is `continuousOn_unitVolumeStructureConstant` (from
`DOZZ.unitVolumeNPoint_jointly_continuous_parameters`); the joint continuity of `R̄` and `R` follows
from the representation `R̄ = coefficient · C̄(α, γ, α)`, which enters as the hypothesis `hBarRRepresentation` (the
conclusion of `DOZZ.reflectionBarR_holomorphic_representation` at the given field, for every `γ` and
chaos).
-/

/-- **Endpoint limits and continuity in `γ` from the `R̄` representation.** -/
theorem reflection_endpoint_and_gamma_continuity_of_representation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → Distr) (M : ℝ → Ω → Measure ℂ) (hX : IsEquatorGFF P X)
    (μ : ℝ) (hμ : 0 < μ)
    (hM : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ))
    (hBarRRepresentation : ∀ (γ : ℝ) (Mγ : Ω → Measure ℂ) (_ : 0 < γ) (_ : γ < 2) (_ : IsGMCOf P X γ Mγ)
      (I : Set ℝ) (_ : IsCompact I) (_ : ∀ α ∈ I, γ / 2 < α ∧ α < Q γ),
      ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ Mγ Z ∧ (∀ α ∈ I, IsReflectionData P γ α (B α) Z) ∧
          ∃ V : Set ℂ, IsOpen V ∧ (∀ α ∈ I, (α : ℂ) ∈ V) ∧
            ∃ f : ℂ → ℂ, DifferentiableOn ℂ f V ∧
              (∀ α ∈ I, f (α : ℂ) = (unitVolumeStructureConstant P Mγ γ α γ α : ℂ)) ∧
              DifferentiableOn ℂ (fun z => rbarCoefficient γ z * f z) V ∧
              ∀ α ∈ I, rbarCoefficient γ (α : ℂ) * f (α : ℂ) =
                (reflectionBarR P γ α (B α) Z : ℂ)) :
    ∃ B : ℝ → ℝ → Ω →
        BrownianPath × BrownianPath,
      ∃ Z : ℝ → Ω → Measure ℝ,
        (∀ γ, 0 < γ → γ < 2 →
          IsSourceLateralProjection P X γ (M γ) (Z γ) ∧
            ∀ α, γ / 2 < α → α < Q γ →
              IsReflectionData P γ α (B γ α) (Z γ)) ∧
          (∀ γ, 0 < γ → γ < 2 →
            Tendsto (fun α : ℝ =>
              reflectionBarR P γ α (B γ α) (Z γ))
              (𝓝[<] (Q γ)) (𝓝 1) ∧
            Tendsto (fun α : ℝ =>
              reflectionR P γ μ α (B γ α) (Z γ))
              (𝓝[<] (Q γ)) (𝓝 (-1))) ∧
          (∀ K : Set (ℝ × ℝ), IsCompact K →
            (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) →
              ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K ∧
                ((∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
                  ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K)) ∧
          ∀ K : Set (ℝ × (Fin 3 → ℝ)), IsCompact K →
            (∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧
              ExtendedSeiberg3 q.1 (q.2 0) (q.2 1) (q.2 2)) →
              ContinuousOn (fun q => unitVolumeStructureConstant P (M q.1) q.1
                (q.2 0) (q.2 1) (q.2 2)) K := by
  /- **Joint continuity of `R̄`, and of `R` off its Gamma poles** (third conjunct of
`DOZZ.reflection_endpoint_and_gamma_continuity`), from the `R̄` representation. -/
  have continuousOn_reflection_of_representation (B : ℝ → ℝ → Ω → BrownianPath × BrownianPath)
      (Z : ℝ → Ω → Measure ℝ)
      (hData : ∀ γ, 0 < γ → γ < 2 → ∀ α, γ / 2 < α → α < Q γ →
        IsReflectionData P γ α (B γ α) (Z γ)) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
      (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ q.1 / 2 < q.2 ∧ q.2 < Q q.1) :
      ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K ∧
        ((∀ q ∈ K, ReflectionPoleFree q.1 q.2) →
          ContinuousOn (fun q => reflectionR P q.1 μ q.2 (B q.1 q.2) (Z q.1)) K) := by
    set ι : ℝ × ℝ → ℝ × (Fin 3 → ℝ) := fun q => (q.1, ![q.2, q.1, q.2]) with hι
    have hιc : Continuous ι := by
      refine continuous_fst.prodMk (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_snd
      · exact continuous_fst
      · exact continuous_snd
    have hR : ContinuousOn (fun q => reflectionBarR P q.1 q.2 (B q.1 q.2) (Z q.1)) K := by
      refine (Complex.continuous_re.comp_continuousOn ((continuousOn_rbarCoefficient.mono hKdom).mul
        (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_unitVolumeStructureConstant P X M hX hM (ι '' K) (hK.image hιc)
          (by
            rintro _ ⟨q, hq, rfl⟩
            obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
            refine ⟨hγ, hγ2, ?_⟩
            exact extendedSeiberg3_reflection hγ hγ2 hα1 hα2)).comp hιc.continuousOn (mapsTo_image ι K))))).congr fun q hq => ?_
      obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
      exact reflectionBarR_eq_coefficient_mul P X M hM hBarRRepresentation (hKdom q hq) _ _
        (hData _ hγ hγ2 _ hα1 hα2)
    refine ⟨hR, fun hpole => ?_⟩
    have hp : ContinuousOn (fun q => reflectionExponent q.1 q.2) K := by
      unfold reflectionExponent Q
      have hγne : ∀ q ∈ K, q.1 ≠ 0 := fun q hq => (hKdom q hq).1.ne'
      exact (continuousOn_const.mul (((continuousOn_const.div continuous_fst.continuousOn hγne).add
        (continuous_fst.continuousOn.div_const _)).sub continuous_snd.continuousOn)).div
        continuous_fst.continuousOn hγne
    have hΓc : ContinuousOn Real.Gamma {x : ℝ | ∀ m : ℕ, x ≠ -m} := fun x hx =>
      (Real.differentiableAt_Gamma hx).continuousAt.continuousWithinAt
    have hnp : ∀ q ∈ K, ∀ m : ℕ, -reflectionExponent q.1 q.2 ≠ -m := by
      intro q hq m hm
      obtain ⟨hγ, hγ2, hα1, hα2⟩ := hKdom q hq
      have hp0 : 0 < reflectionExponent q.1 q.2 := div_pos (by linarith) hγ
      have hm' : reflectionExponent q.1 q.2 = m := by linarith
      rcases m with _ | n
      · simp only [Nat.cast_zero] at hm'
        linarith
      · exact hpole q hq n (by rw [hm'])
    have hΓ :=
      hΓc.comp hp.neg hnp
    have hμp :=
      continuousOn_const.rpow hp fun _ _ => Or.inl hμ.ne'
    unfold reflectionR
    fun_prop
  have hW : ∀ γ : ℝ, ∃ BZ : (ℝ → Ω → BrownianPath × BrownianPath) × (Ω → Measure ℝ),
      0 < γ → γ < 2 → IsSourceLateralProjection P X γ (M γ) BZ.2 ∧
        ∀ α, γ / 2 < α → α < Q γ → IsReflectionData P γ α (BZ.1 α) BZ.2 := by
    intro γ
    by_cases h : 0 < γ ∧ γ < 2
    · obtain ⟨A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL, hLat⟩ :=
        equatorGFF_lateral_GMC_decomposition P X _ γ h.1 h.2 hX (hM γ h.1 h.2)
      have hSLP : IsSourceLateralProjection P X γ (M γ)
          (fun ω => lateralProjectedGMC γ (A ω) (M γ ω)) :=
        ⟨hX, hM γ h.1 h.2, A, hXcA, hAm, hA0, hBf, hBb, hInd, hLm, hIndL,
          Eventually.of_forall fun _ => rfl⟩
      obtain ⟨B, hB⟩ := exists_reflectionData_family P X γ _ _ hSLP hLat
      exact ⟨(B, fun ω => lateralProjectedGMC γ (A ω) (M γ ω)),
        fun _ _ => ⟨hSLP, fun α _ hα => hB α hα⟩⟩
    · exact ⟨(fun _ _ => (0, 0), fun _ => 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose BZ hBZ using hW
  have hData : ∀ γ, 0 < γ → γ < 2 → ∀ α, γ / 2 < α → α < Q γ →
      IsReflectionData P γ α ((BZ γ).1 α) (BZ γ).2 :=
    fun γ h1 h2 => (hBZ γ h1 h2).2
  refine ⟨fun γ => (BZ γ).1, fun γ => (BZ γ).2, hBZ,
    fun γ h1 h2 => reflection_endpoint_limits P γ μ h1 h2 hμ _ _ (hData γ h1 h2),
    fun K hK hKdom => continuousOn_reflection_of_representation
      (fun γ => (BZ γ).1) (fun γ => (BZ γ).2) hData K hK hKdom,
    fun K hK hKdom => continuousOn_unitVolumeStructureConstant P X M hX hM K hK hKdom⟩

end DOZZ.Proofs
