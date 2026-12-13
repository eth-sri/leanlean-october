module
public import HypoellipticAleksandrov.Parabolic.Interior.Dual
public import HypoellipticAleksandrov.Parabolic.Interior.Kato

/-! # Interior solution between two barriers

Take the load on the range of the formal adjoint, solve by transposition,
then apply the sum-of-squares theorem to the resulting distributional solution.
-/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior
open Set Filter MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {d : ℕ} {A : CoefficientField d} {b : ℝ → PDE.Vec d → PDE.Vec d}
    {p q F : TimeVelocity d → ℝ} {U K : Set (TimeVelocity d)} {M lam : ℝ}

private def tests (U : Set (TimeVelocity d)) : Submodule ℝ (TimeVelocity d → ℝ) where
  carrier := {f | Test U f}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := by
    intro f g hf hg
    change Test U f at hf
    change Test U g at hg
    exact ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact,
      (tsupport_add f g).trans (union_subset hf.sub hg.sub)⟩
  smul_mem' := by
    intro c f hf
    change Test U f at hf
    change Test U (fun z => c * f z)
    simpa only [mul_comm c] using hf.mul (contDiff_const (c := c))

theorem solution_between_barriers (hU : IsOpen U) (hK : IsCompact K) (hUK : U ⊆ K)
    (hl : 0 < lam) (hlo : HasLowerEllipticity lam A)
    (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFM : ∀ z ∈ U, |F z| ≤ M)
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hp0 : ∀ z ∈ U, 0 ≤ p z) (hq0 : ∀ z ∈ U, 0 ≤ q z)
    (hLp : ∀ z ∈ U, scalarParabolicOperator A b p z ≤ -M)
    (hLq : ∀ z ∈ U, scalarParabolicOperator A b q z ≤ -M) :
    ∃ w, IsScalarC12On w U ∧ EqOn (scalarParabolicOperator A b w) F U ∧
      ∀ z ∈ U, |w z| ≤ 2 * min (p z) (q z) := by
  let μ := (volume : Measure (TimeVelocity d)).restrict U
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hUK) hK.measure_lt_top⟩
  have ht (φ : tests U) : Test U φ := φ.property
  have hj (φ : tests U) : MemLp (adj A b φ) 2 μ := by
    have h := (ht φ).adjTest hA hb
    exact h.smooth.continuous.memLp_of_hasCompactSupport h.compact
  let T : tests U →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := fun φ => (hj φ).toLp _
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [(hj (f+g)).coeFn_toLp, (hj f).coeFn_toLp, (hj g).coeFn_toLp,
        Lp.coeFn_add ((hj f).toLp _) ((hj g).toLp _)] with z ha hf hg hfg
      rw [ha, hfg, Pi.add_apply, hf, hg, adj_form hA hb (ht _).smooth,
        adj_form hA hb (ht _).smooth, adj_form hA hb (ht _).smooth]
      exact form_add (ht f).smooth (ht g).smooth _ _ _ _ _
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [(hj (c • f)).coeFn_toLp, (hj f).coeFn_toLp,
        Lp.coeFn_smul c ((hj f).toLp _)] with z ha hf hs
      rw [ha, RingHom.id_apply, hs, Pi.smul_apply, hf, adj_form hA hb (ht _).smooth,
        adj_form hA hb (ht _).smooth]
      exact form_const_mul (ht f).smooth _ _ _ _ _ c }
  let load : tests U →ₗ[ℝ] ℝ := {
    toFun := fun φ => ∫ z in U, F z * φ.val z
    map_add' := by
      intro f g
      simp only [Submodule.coe_add, Pi.add_apply, mul_add]
      exact integral_add ((ht f).pair hF.continuous.continuousOn)
        ((ht g).pair hF.continuous.continuousOn)
    map_smul' := by
      intro c f
      simp [mul_left_comm _ c, integral_const_mul] }
  let B := fun z => 2 * min (p z) (q z)
  have hB : Continuous B := continuous_const.mul (hp.continuous.min hq.continuous)
  have hmem : MemLp B 2 μ := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hB.continuousOn
    apply MemLp.of_bound hB.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz using hC z (hUK hz)
  have hn : 0 ≤ᵐ[μ] B := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact mul_nonneg (by norm_num) (le_min (hp0 z hz) (hq0 z hz))
  obtain ⟨u, hi, hu, he⟩ := solve_dominated hmem hn T load (fun φ =>
    (weighted_bound hU hK hUK hA (fun z => (hlo.posDef hl _ _).posSemidef) hb
      hF.continuous hFM hp hq hp0 hq0 hLp hLq (ht φ)).trans_eq (by
        apply integral_congr_ae
        filter_upwards [(hj φ).coeFn_toLp] with z hz
        exact congrArg (fun r => B z * |r|) hz.symm))
  have hw : Weak U A b F u := by
    intro φ hs hk hsub
    let ψ : tests U := ⟨φ, hs, hk, hsub⟩
    exact (integral_congr_ae (EventuallyEq.rfl.mul (hj ψ).coeFn_toLp.symm)).trans (he ψ)
  obtain ⟨w, hew, hs, heq⟩ := hw.classical hU hl hlo hA hb hF hi
  refine ⟨w, hs, heq, ?_⟩
  have hm : (fun z => max |w z| (B z)) =ᵐ[μ] B := by
    filter_upwards [hew, hu] with z hz hb using max_eq_right (hz ▸ hb)
  have h := Measure.eqOn_open_of_ae_eq hm hU (hs.continuousOn.abs.sup hB.continuousOn)
    hB.continuousOn
  exact fun z hz => max_eq_right_iff.mp (h hz)

end HypoellipticAleksandrov.Parabolic.Interior
