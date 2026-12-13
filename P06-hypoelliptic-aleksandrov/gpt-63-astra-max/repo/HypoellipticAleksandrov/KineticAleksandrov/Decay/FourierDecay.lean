module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.BlockInterior
public import HypoellipticAleksandrov.KineticAleksandrov.Green.SlabFourierOccupation
public import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Radius

/-! # Exact authorized conditional inputs for Section 3 iteration

The evolution input is the terminal evolution statement with its structural predicates.
The unit-block input is the unit-block estimate of the companion paper, Proposition 3.9,
including all binder data.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open Set MeasureTheory HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ProbabilityTheory MatrixOrder

/-- The terminal evolution statement (companion paper, Proposition 2.1). -/
def IterationEvolutionStatement : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n)
    (lam Lam m L_b : ℝ)
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ L_b)
    (Ω : Set (PDE.Vec n))
    (γ : ℝ → PDE.Vec n)
    (B : FullKineticCoefficient n)
    (b : PDE.Vec n → PDE.Vec n)
    (hΩ : IsAdmissibleEvolutionDomain Ω)
    (hγ : IsContinuousPiecewiseC1 γ)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_symm : IsSymmetricFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
    (hb_smooth : IsSmoothDrift b)
    (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
    (hb_coercive : HasUnitDirectionDriftCoercivity m b),
    ∃ P : TerminalOperatorFamily Ω γ,
      ∃ K : MovingFiberKernel Ω γ,
        (∀ (τ : ℝ) (F : BoundedBorel (EvolutionAmbientState n)),
          IsSmoothCompactTerminalDatum Ω γ τ F →
            ∃ u : KineticPoint n → ℝ,
              IsClassicalTerminalSolution Ω γ B b τ F u ∧
              (∀ (σ : ℝ) (hστ : σ ≤ τ)
                  (p : EvolutionState Ω γ σ),
                u ⟨σ, p.1.1, p.1.2⟩ =
                  P σ τ hστ (terminalStateDatum F) p) ∧
              (∀ v : KineticPoint n → ℝ,
                IsClassicalTerminalSolution Ω γ B b τ F v →
                  EqOn v u (evolutionPastClosedCylinder Ω γ τ))) ∧
        (∀ (σ : ℝ),
          P σ σ le_rfl =
            (LinearMap.id :
              BoundedBorel (EvolutionState Ω γ σ) →ₗ[ℝ]
                BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          0 ≤ f → 0 ≤ P σ τ hστ f) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ),
          P σ τ hστ (1 : BoundedBorel (EvolutionState Ω γ τ)) ≤
            (1 : BoundedBorel (EvolutionState Ω γ σ))) ∧
        (∀ (σ r τ : ℝ) (hσr : σ ≤ r) (hrτ : r ≤ τ),
          P σ τ (hσr.trans hrτ) =
            (P σ r hσr).comp (P r τ hrτ)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ)
            (f : BoundedBorel (EvolutionState Ω γ τ)),
          P σ τ hστ f p =
            ∫ q, f q ∂(K.fiberKernel
              (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
              σ τ hστ p)) ∧
        (∀ q : EvolutionQuery Ω γ,
          (K.master q).restrict (evolutionStateSet Ω γ q.1.2.1) =
            K.master q) ∧
        (∀ q : EvolutionQuery Ω γ, K.master q Set.univ ≤ 1) ∧
        (∀ (E : Set (EvolutionAmbientState n))
            (hE : MeasurableSet E),
          Measurable (fun q : EvolutionQuery Ω γ => K.master q E)) ∧
        (∀ (σ τ : ℝ) (hστ : σ ≤ τ)
            (p : EvolutionState Ω γ σ),
          K.fiberKernel
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ)
            σ τ hστ p Set.univ ≤ 1) ∧
        MovingFiberKernel.HasEndpoint K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        MovingFiberKernel.HasComposition K
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) ∧
        (∀ (hBz : ∀ (σ : ℝ) (y z z' : PDE.Vec n), B σ y z = B σ y z'),
          IsTranslationCovariantEvolution Ω γ
            (measurableSet_of_isAdmissibleEvolutionDomain hΩ) K) ∧
        IsDomainMonotoneEvolution Ω γ B b K ∧
        HasParabolicMarginalBundle Ω γ
          (measurableSet_of_isAdmissibleEvolutionDomain hΩ) B K

/-- The unit-frequency block statement in case W (`D = ℝ^d`), Proposition 3.9.
It is `UnitBlockStatement` restricted to the whole-space domain. -/
def UnitBlockStatementW (d : ℕ) (hd : 1 ≤ d)
    (lam Lam m Lb : ℝ) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hm : 0 < m) (hmLb : m ≤ Lb) : Prop :=
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ (D : Set (PDE.Vec d)) (B : CoefficientField d) (b : PDE.Vec d → PDE.Vec d),
        SourceSetting lam Lam m Lb D B b → D = univ →
      ∀ (hD : MeasurableSet D) (S : TerminalOperatorFamily D stationary)
        (K : MovingFiberKernel D stationary),
        RealizesTerminalEvolution D stationary hD (zIndependentCoefficient B) b S K →
        IsDomainMonotoneEvolution D stationary (zIndependentCoefficient B) b K →
        HasParabolicMarginalBundle D stationary hD (zIndependentCoefficient B) K →
        IsTranslationCovariantEvolution D stationary hD K →
      ∀ (ξ : PDE.Vec d), PDE.vecNormSq ξ = 1 →
      ∀ (σ : ℝ) (v : PDE.Vec d) (hv : v ∈ movingDomain D stationary σ)
        (hL : σ ≤ σ + L) (ν : ComplexMeasure (PDE.Vec d)),
        IsFourierProjection K (movingQuery σ (σ + L) hL v 0 hv) ξ ν → TV ν ≤ 1 - δ

/-! # Euclidean frequency normalization for kinetic blocks -/

section
variable {d : ℕ} {ξ : PDE.Vec d} (hξ : ξ ≠ 0)
include hξ

/-- A nonzero Euclidean frequency has strictly positive Euclidean norm. -/
theorem frequency_norm_pos :
    0 < PDE.vecEuclideanNorm ξ :=
  lt_of_le_of_ne (PDE.vecEuclideanNorm_nonneg ξ)
    (Ne.symm (fun h => hξ (PDE.vecEuclideanNorm_eq_zero_iff.mp h)))

/-- The source radius gives the required block duration and a unit rescaled frequency. -/
theorem frequency_radius_identities :
    let r := PDE.vecEuclideanNorm ξ ^ (-(1 / 3 : ℝ))
    0 < r ∧ r ^ 2 = PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ)) ∧
      PDE.vecNormSq (r ^ 3 • ξ) = 1 := by
  let N := PDE.vecEuclideanNorm ξ
  have hN : 0 < N := frequency_norm_pos hξ
  have h2 : (N ^ (-(1 / 3 : ℝ))) ^ 2 = N ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num
  have h3 : (N ^ (-(1 / 3 : ℝ))) ^ 3 = N⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    norm_num [Real.rpow_neg_one]
  refine ⟨Real.rpow_pos_of_pos hN _, h2, ?_⟩
  rw [← PDE.vecEuclideanNorm_sq, PDE.vecEuclideanNorm_smul, h3,
    abs_of_pos (inv_pos.mpr hN)]
  rw [inv_mul_cancel₀ hN.ne']
  norm_num

end

/-! # Transfer of the evolution clauses to an arbitrary realizing kernel -/

/-- The authorized evolution premise supplies all structural clauses on the given kernel. -/
theorem iteration_evolution_clauses (hEvol : IterationEvolutionStatement)
    {d} (hd : 1 ≤ d) {lam Lam} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    B (hB : IsSectionTwoCoefficient lam Lam B)
    S
    K
    (hreal : RealizesTerminalEvolution (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) S K) :
    IsDomainMonotoneEvolution (wholeSpace d) stationary
      (zIndependentCoefficient B) (identityDrift d) K ∧
    HasParabolicMarginalBundle (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) K ∧
    IsTranslationCovariantEvolution (wholeSpace d) stationary MeasurableSet.univ K := by
  obtain ⟨hBs, hBy, hBell⟩ := sectionTwoCoefficient_fullBounds lam Lam B hB
  obtain ⟨P, K₀, hclass, hendpointP, hpos, hcontract, hcompP, hint,
    hsupp, hmass, hmeas, hfiber, hend, hcomp, hcov, hmono, hmargin⟩ :=
    hEvol d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl
      (wholeSpace d) stationary (zIndependentCoefficient B) (identityDrift d)
      (wholeSpace_admissible d) (zeroCurve_piecewiseC1 d) hBs hBy hBell
      (identityDrift_smooth d) (identityDrift_bounds d).1 (identityDrift_bounds d).2
  have hr₀ : RealizesTerminalEvolution (wholeSpace d) stationary MeasurableSet.univ
      (zIndependentCoefficient B) (identityDrift d) P K₀ :=
    ⟨hclass, hint, hend, hcomp⟩
  have hK := (terminalEvolution_unique (wholeSpace d) stationary (wholeSpace_admissible d)
    (zIndependentCoefficient B) (identityDrift d) S P K K₀ hreal hr₀).2
  subst K₀
  exact ⟨hmono, hmargin, hcov (fun _ _ _ _ => rfl)⟩

open HypoellipticAleksandrov.KineticAleksandrov.Scaling

/-! # Nonzero-frequency blocks, conditional on the exact unit-block theorem -/

open scoped ENNReal

/-! # Natural block iteration of the Fourier composition bound -/

/-- A characterized Fourier measure at a whole-space query is the canonical Fourier kernel. -/
theorem iteration_projection_eq {d}
    K σ τ hστ
    v ξ (q : EvolutionQuery (wholeSpace d) stationary)
    (hq : q.1 = (σ, τ, v, 0)) ν
    (hν : IsFourierProjection K q ξ ν) : ν = fourierKernel K σ τ hστ ξ v := by
  have he : q = wholeSpaceQuery σ τ hστ v 0 := Subtype.ext hq
  subst q
  apply VectorMeasure.ext
  intro E hE
  exact (hν E hE).trans (fourierKernel_spec K σ τ hστ ξ v E hE).symm

/-- Each full block contributes its contraction; the leftover interval contributes at most one. -/
theorem fourier_natural_block_iteration {d}
    K
    (hcomp : K.HasComposition MeasurableSet.univ)
    (hcov : IsTranslationCovariantEvolution (wholeSpace d) stationary MeasurableSet.univ K)
    ξ {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hstep : ∀ s v,
      totalVariationNorm (fourierKernel K s (s + T) (le_add_of_nonneg_right hT.le) ξ v) ≤
        ENNReal.ofReal c) (k : ℕ) σ τ hστ
    (hk : k * T ≤ τ - σ) v :
    totalVariationNorm (fourierKernel K σ τ hστ ξ v) ≤ ENNReal.ofReal c ^ k := by
  induction k generalizing σ τ v with
  | zero => exact fourierKernel_totalVariation_le_one K σ τ hστ ξ v
  | succ k ih =>
    let r := σ + T
    have hσr : σ ≤ r := le_add_of_nonneg_right hT.le
    have hrτ : r ≤ τ := by
      have hn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [Nat.cast_succ] at hk
      nlinarith only [hk, hT, hn]
    have htail :=
      iSup_le (ih r τ hrτ (by
        rw [Nat.cast_succ] at hk
        linarith only [hk]))
    calc
      _ ≤ totalVariationNorm (fourierKernel K σ r hσr ξ v) *
          ⨆ w : PDE.Vec d, totalVariationNorm (fourierKernel K r τ hrτ ξ w) :=
        fourierKernel_totalVariation_composition K hcomp hcov σ r τ hσr hrτ ξ v
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal c ^ k := mul_le_mul' (hstep σ v) htail
      _ = ENNReal.ofReal c ^ (k + 1) := by rw [pow_succ, mul_comm]

/-! # Source frequency iteration, including the short-interval remainder -/

/-- The full frequency iteration, conditional on the unit-block estimate and the terminal evolution
statement. -/
theorem fourier_decay_frequency_iteration_of_unitBlock d hd
    lam Lam hlam hlamLam
    (hEvol : IterationEvolutionStatement)
    (hblock : UnitBlockStatementW d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl) :
    ∃ L δ, 0 < L ∧ 0 < δ ∧ δ < 1 ∧
      ∀ B, IsSectionTwoCoefficient lam Lam B →
      ∀ S K,
        RealizesTerminalEvolution univ stationary MeasurableSet.univ
          (zIndependentCoefficient B) id S K →
      ∀ ξ, ξ ≠ 0 → ∀ σ τ, σ < τ →
      ∀ (v : PDE.Vec d) (q : EvolutionQuery univ stationary), q.1 = (σ, τ, v, 0) →
      ∀ ν, IsFourierProjection K q ξ ν →
        let x := (τ - σ) * PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ) / L
        let k := Nat.floor x
        TV ν ≤ (1 - δ) ^ k ∧ (1 - δ) ^ k ≤ (1 - δ) ^ (x - 1) ∧
          (1 - δ) ^ (x - 1) = (1 - δ)⁻¹ *
            Real.exp (-(-Real.log (1 - δ) / L) * (τ - σ) *
              PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
  obtain ⟨L, δ, hL, hδ, hδ1, hunit⟩ := hblock
  have hsteps : ∀ B, IsSectionTwoCoefficient lam Lam B → ∀ S K, RealizesTerminalEvolution univ stationary MeasurableSet.univ (zIndependentCoefficient B) id S K → ∀ ξ, ξ ≠ 0 → ∀ s v (q : EvolutionQuery (univ : Set (PDE.Vec d)) stationary), q.1 = (s, s + L * (PDE.vecEuclideanNorm ξ) ^ (-(2 / 3 : ℝ)), v, 0) → ∀ ν, IsFourierProjection K q ξ ν → TV ν ≤ 1 - δ := by
    intro B hB S K hreal ξ hξ s v q hq ν hν
    obtain ⟨hr, hr2, hrunit⟩ := frequency_radius_identities hξ
    let r : {r : ℝ // 0 < r} := ⟨PDE.vecEuclideanNorm ξ ^ (-(1 / 3 : ℝ)), hr⟩
    let hm :=
      KineticAffineScaling.mapsDomain_wholeSpace (KineticAffineScaling.ofRadius s v 0 (identityDrift d) r)
    let K' := KineticAffineScaling.pushKernel hm K
    let S' := fiberOperator K' MeasurableSet.univ
    have hB' := scaledCoefficient_sectionTwo lam Lam B hB s v r
    have hreal' :=
      realizes_ofRadius_wholeSpace s v 0 r hreal
    obtain ⟨hmono', hmargin', hcov'⟩ := iteration_evolution_clauses hEvol hd hlam hlamLam
      (scaledCoefficient B s v r) hB' S' K' hreal'
    let q' :=
      wholeSpaceQuery 0 L hL.le (0 : PDE.Vec d) 0
    let ν' := fourierKernel K' 0 L hL.le (r.1 ^ 3 • ξ) 0
    have hν' : IsFourierProjection K' q' (r.1 ^ 3 • ξ) ν' :=
      fourierKernel_spec K' 0 L hL.le _ 0
    have hv' : (0 : PDE.Vec d) ∈ movingDomain univ stationary 0 := by
      change _ ∈ movingDomain (wholeSpace d) (fun _ => 0) 0
      rw [movingDomain_wholeSpace]; exact mem_univ _
    have hL0 : 0 ≤ 0 + L := by positivity
    have hq' : movingQuery 0 (0 + L) hL0 0 0 hv' = q' := by
      apply Subtype.ext
      simp
      rfl
    have hunit' := hunit univ (scaledCoefficient B s v r) id
      ⟨hB', identityDrift_smooth d, zero_lt_one, le_rfl, identityDrift_bounds d,
        Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩ rfl MeasurableSet.univ
      S' K' hreal' hmono' hmargin' hcov' (r.1 ^ 3 • ξ) hrunit
      0 0 hv' hL0 ν' (by
        rw [hq']
        exact hν')
    have hquery : KineticAffineScaling.queryMap hm q' = q := by
      apply Subtype.ext
      rw [hq]
      change (s + r.1 ^ 2 * 0, s + r.1 ^ 2 * L,
        v + r.1 • (0 : PDE.Vec d), 0 +
          (r.1 ^ 2 * 0) • identityDrift d v + r.1 ^ 3 • (0 : PDE.Vec d)) = _
      simp only [mul_zero, add_zero, smul_zero, zero_smul]
      rw [hr2, mul_comm]
    have hνmap := hν
    rw [← hquery] at hνmap
    change (totalVariationNorm ν).toReal ≤ _
    rw [(realizes_ofRadius_fourier_tv s v 0 r hreal hreal' q' ξ ν ν'
      hνmap hν').2]
    exact hunit'
  refine ⟨L, δ, hL, hδ, hδ1, ?_⟩
  intro B hB S K hreal ξ hξ σ τ hστ v q hq ν hν
  have hN := frequency_norm_pos hξ
  let N := PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ)
  have hNp : 0 < N := Real.rpow_pos_of_pos hN _
  let T := L * PDE.vecEuclideanNorm ξ ^ (-(2 / 3 : ℝ))
  have hTdef : T = L / N := by
    dsimp [T, N]
    rw [Real.rpow_neg hN.le]
    rfl
  have hT : 0 < T := by bound
  have ha := sub_pos.mpr hδ1
  let x := (τ - σ) * N / L
  have hxT : x * T = τ - σ := by
    rw [hTdef]
    dsimp [x]
    field_simp
  have hn := fourier_natural_block_iteration K hreal.2.2.2 (iteration_evolution_clauses hEvol hd hlam hlamLam B hB S K hreal).2.2 ξ hT ha.le (by
    intro s w
    have hst : s ≤ s + T := le_add_of_nonneg_right hT.le
    have hs := (hsteps B hB S K hreal ξ hξ) s w (wholeSpaceQuery s (s + T) hst w 0) rfl _ (fourierKernel_spec K s (s + T) hst ξ w)
    have hf :=
      ne_of_lt ((fourierKernel_totalVariation_le_one K s (s + T) hst ξ w).trans_lt
        ENNReal.one_lt_top)
    calc
      _ = ENNReal.ofReal (TV (fourierKernel K s (s + T) hst ξ w)) :=
        (ENNReal.ofReal_toReal hf).symm
      _ ≤ ENNReal.ofReal (1 - δ) := ENNReal.ofReal_le_ofReal hs)
    (Nat.floor x) σ τ hστ.le (by
      rw [← hxT]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le (div_pos (mul_pos (sub_pos.mpr hστ) hNp) hL).le) hT.le) v
  have hr := ENNReal.toReal_mono (by simp) hn
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le] at hr
  rw [iteration_projection_eq K σ τ hστ.le v ξ q hq ν hν]
  exact ⟨hr, decay_floor_power ha (by linarith only [hδ]),
    decay_power_exponential ha hL (τ - σ) N⟩

/-! # Whole-space Fourier decay from the exact source predecessors

Constants precede every coefficient and supplied realization. The consumer headline
returns the Green family proposition, with only the unit-block estimate and the terminal
evolution statement as hypotheses.
-/

/-- Source case W exponential decay for every characterized Fourier projection. -/
theorem fourier_decay_whole_space_of_unitBlock d hd
    lam Lam hlam hlamLam
    (hEvol : IterationEvolutionStatement)
    (hblock : UnitBlockStatementW d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl) :
    ∃ C c, 0 < C ∧ 0 < c ∧
      ∀ B, IsSectionTwoCoefficient lam Lam B →
      ∀ S K,
        RealizesTerminalEvolution univ stationary MeasurableSet.univ
          (zIndependentCoefficient B) id S K →
      ∀ σ τ, σ < τ →
      ∀ (v ξ : PDE.Vec d) (q : EvolutionQuery univ stationary), q.1 = (σ, τ, v, 0) →
      ∀ ν, IsFourierProjection K q ξ ν →
        TV ν ≤ C * Real.exp (-c * (τ - σ) * PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ)) := by
  obtain ⟨L, δ, hL, hδ, hδ1, hiter⟩ :=
    fourier_decay_frequency_iteration_of_unitBlock d hd lam Lam hlam hlamLam hEvol hblock
  obtain ⟨hC1, hc⟩ := decay_constants hδ hδ1 hL
  refine ⟨(1 - δ)⁻¹, -Real.log (1 - δ) / L, lt_of_lt_of_le zero_lt_one hC1, hc, ?_⟩
  intro B hB S K hreal σ τ hστ v ξ q hq ν hν
  by_cases hξ : ξ = 0
  · subst ξ
    rw [iteration_projection_eq K σ τ hστ.le v 0 q hq ν hν]
    simp [PDE.vecEuclideanNorm_eq_zero_iff.mpr rfl, Real.zero_rpow, mul_zero, Real.exp_zero,
      mul_one]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      (fourierKernel_totalVariation_le_one K σ τ hστ.le 0 v)).trans hC1
  · obtain ⟨h1, h2, h3⟩ := hiter B hB S K hreal ξ hξ σ τ hστ v q hq ν hν
    linarith

/-- The Green family, conditional on the unit-block estimate and the terminal evolution statement.
-/
theorem fourierDecayFamily_of_unitBlock d hd
    lam Lam hlam hlamLam
    (hEvol : IterationEvolutionStatement)
    (hblock : UnitBlockStatementW d hd lam Lam 1 1 hlam hlamLam zero_lt_one le_rfl) :
    HypoellipticAleksandrov.KineticAleksandrov.Green.FourierDecayFamily d lam Lam := by
  obtain ⟨C, c, hC, hc, hdecay⟩ :=
    fourier_decay_whole_space_of_unitBlock d hd lam Lam hlam hlamLam hEvol hblock
  refine ⟨C, c, hC, hc, ?_⟩
  intro B hB S K hreal σ τ hστ v ξ
  have ht := hdecay B hB S K hreal σ τ hστ v ξ
    (wholeSpaceQuery σ τ hστ.le v 0) rfl _ (fourierKernel_spec K σ τ hστ.le ξ v)
  have hf :=
    ne_of_lt ((fourierKernel_totalVariation_le_one K σ τ hστ.le ξ v).trans_lt
      ENNReal.one_lt_top)
  calc
    _ = ENNReal.ofReal (TV (fourierKernel K σ τ hστ.le ξ v)) :=
      (ENNReal.ofReal_toReal hf).symm
    _ ≤ ENNReal.ofReal (C * Real.exp
        (-c * (τ - σ) * PDE.vecEuclideanNorm ξ ^ (2 / 3 : ℝ))) :=
      ENNReal.ofReal_le_ofReal ht
    _ = _ := by congr 3; ring

end HypoellipticAleksandrov.KineticAleksandrov.Decay
