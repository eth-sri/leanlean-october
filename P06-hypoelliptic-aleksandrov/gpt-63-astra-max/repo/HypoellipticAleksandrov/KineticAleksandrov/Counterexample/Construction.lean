module

public import HypoellipticAleksandrov.KineticAleksandrov.Counterexample.SourceNorm

/-! # Autonomous counterexamples for all p below 4d -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open MeasureTheory Filter Counterexample
open scoped MatrixOrder Topology

/-- Autonomous counterexamples for every finite exponent below `4d`, with fixed shared
ellipticity bounds and cylinder, constructed internally in both coefficient classes. -/
theorem kinetic_aleksandrov_autonomous_counterexample
    (d : ℕ) (hd : 1 ≤ d) p (hp : 1 ≤ p) (hpd : p < 4 * (d : ℝ)) :
    ∃ lam Lam : ℝ, ∃ P₀, ∃ R,
      0 < lam ∧ lam ≤ Lam ∧ 0 < R ∧
      ((∃ A : (PDE.Vec d × PDE.Vec d) → PDE.Mat d,
        ∃ U : ℕ → KineticPoint d → ℝ,
          (∀ i k, Measurable (fun z => A z i k)) ∧
          (∀ z, lam • 1 ≤ A z ∧ A z ≤ Lam • 1) ∧
          (∀ j, ContDiff ℝ (⊤ : ℕ∞)
            (fun q =>
              U j ((KineticPoint.equivProd d).symm q))) ∧
          (∀ j P, 0 ≤ U j P) ∧
          (∀ j P, P ∈ initialFullLateralBoundary P₀ R → U j P = 0) ∧
          (∀ j, ∃ P ∈ backwardCylinder P₀ R, (1 / 4) ≤ U j P) ∧
          Tendsto (fun j => eLpNorm
            (fun P => max (backwardOperator (fun _t x v => A (x, v)) (U j) P) 0)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
            atTop (nhds 0)) ∧
       (∃ A : ℕ → (PDE.Vec d × PDE.Vec d) → PDE.Mat d,
        ∃ U : ℕ → KineticPoint d → ℝ,
          (∀ j i k, ContDiff ℝ (⊤ : ℕ∞) (fun z => A j z i k)) ∧
          (∀ j z, lam • 1 ≤ A j z ∧
            A j z ≤ Lam • 1) ∧
          (∀ j, ContDiff ℝ (⊤ : ℕ∞)
            (fun q =>
              U j ((KineticPoint.equivProd d).symm q))) ∧
          (∀ j P, 0 ≤ U j P) ∧
          (∀ j P, P ∈ initialFullLateralBoundary P₀ R → U j P = 0) ∧
          (∀ j, ∃ P ∈ backwardCylinder P₀ R, (1 / 4) ≤ U j P) ∧
          Tendsto (fun j => eLpNorm
            (fun P => max (backwardOperator (fun _t x v => A j (x, v)) (U j) P) 0)
            (ENNReal.ofReal p) (volume.restrict (backwardCylinder P₀ R)))
            atTop (nhds 0))) := by
  have hp0 := zero_lt_one.trans_le hp
  have hr : 1 < 4 * (d : ℝ) / p := (lt_div_iff₀ hp0).mpr (by simpa)
  obtain ⟨α, h, ha1⟩ := exists_between (show max 0 (2 - 4 * (d : ℝ) / p) < 1 from
    max_lt zero_lt_one (by linarith))
  obtain ⟨ha, ha'⟩ := max_lt_iff.mp h
  obtain ⟨P⟩ := profile_exists d ha ha1
  let r := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hpos (j) : 0 < r j := by unfold r; positivity
  have hle (j) : r j ≤ 1 := (div_le_iff₀ (by positivity : 0 < (j:ℝ) + 1)).mpr (by simp)
  have hdcy := P.decay p ha ha1 hp0 (by linarith) r hpos hle tendsto_one_div_add_atTop_nhds_zero_nat
  let U := fun j => test (P.value (r j))
  have hs j := test_smooth (P.value_smooth (r j))
  have hn (j z) : 0 ≤ U j z := theta_nonneg _
  have hz j := P.vanishes ha (hpos j) (hle j)
  have hi (j) : ∃ z ∈ backwardCylinder (center d) 1, 1 / 4 ≤ U j z := by
    refine ⟨⟨3/4,0,0⟩, ?_, ?_⟩
    · norm_num [backwardCylinder, center, relativePosition, PDE.euclideanBall,
        PDE.euclideanSqDist, PDE.vecNormSq, PDE.vecDot]
    · change 1 / 4 ≤ theta (3 / 4 - P.value (r j) 0)
      simpa using theta_height
  exact ⟨P.l, P.L, center d, 1, P.pos, P.le, zero_lt_one,
    ⟨P.field, U, P.field_measurable, P.elliptic (r := 1) (.inl rfl),
      hs, hn, hz, hi, hdcy _ (fun _ => .inl rfl)⟩,
    ⟨fun j => P.fieldAt (r j), U, fun j => P.fieldAt_smooth (r j),
      fun j => P.elliptic (r := r j) (.inr rfl), hs, hn, hz, hi, hdcy _ (fun _ => .inr rfl)⟩⟩

end HypoellipticAleksandrov.KineticAleksandrov
