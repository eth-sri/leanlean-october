module

public import AnalyticESC.Main.LocalDimension

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology MeasureTheory
open Challenge (realComp RapaportHyp RapaportMeasureStatement RapaportSetStatement IsProbVec)

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

private theorem natProj_eq_realMap (ω : ℕ → Fin N) :
    Φ.natProj ω = Φ.realMap (ω 0) (Φ.natProj fun j => ω (j + 1)) := by
  rw [Φ.natProj_eq_comp_prefix ω 1]; simp [realMap]

private theorem realComp_realMap (w : List (Fin N)) {x : ℝ} (hx : (x : ℂ) ∈ nbhd ε) :
    realComp Φ.realMap w x = (Φ.comp w x).re := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show Φ.realMap i (realComp Φ.realMap w x) = (Φ.f i (Φ.comp w x)).re
    rw [ih, realMap, show ((Φ.comp w x).re : ℂ) = Φ.comp w x from Complex.ext rfl (by simp [Φ.im_comp_ofReal w hx])]

private theorem abs_deriv_realComp_realMap (w : List (Fin N)) {x : ℝ} (hx : (x : ℂ) ∈ nbhd ε) :
    |deriv (realComp Φ.realMap w) x| = ‖deriv (Φ.comp w) x‖ := by
  have heq : realComp Φ.realMap w =ᶠ[𝓝 x] fun t : ℝ => (Φ.comp w t).re :=
    Filter.Eventually.mono ((isOpen_setOf_ofReal_mem (isOpen_nbhd ε)).mem_nhds hx) fun _ ht => Φ.realComp_realMap w ht
  rw [heq.deriv_eq, (hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (subset_closure hx))).deriv]
  exact Complex.abs_re_eq_norm.2 (Φ.im_deriv_comp_ofReal w hx)

private theorem abs_deriv_realMap (i : Fin N) {x : ℝ} (hx : (x : ℂ) ∈ nbhd ε) :
    |deriv (Φ.realMap i) x| = ‖deriv (Φ.f i) x‖ := by
  simpa [Challenge.realComp, comp_cons, comp_nil] using Φ.abs_deriv_realComp_realMap [i] hx

theorem neg_log_cmax_le_lyapunov (hN : 0 < N) {p : Fin N → ℝ} (hp : IsProbVec p)
    {μ : Measure ℝ} (hμ : Φ.IsSelfConformal p μ) : -Real.log Φ.cmax ≤ Φ.lyapunov p μ := by
  obtain ⟨hμ1, hμ2, -⟩ := hμ
  change -Real.log Φ.cmax ≤ -∑ i, p i * ∫ x, Real.log |deriv (Φ.realMap i) x| ∂μ
  rw [neg_le_neg_iff]
  have hint_le : ∀ i, ∫ x, Real.log |deriv (Φ.realMap i) x| ∂μ ≤ Real.log Φ.cmax := fun i => by
    have hb : ∀ᵐ x ∂μ, Real.log Φ.cmin ≤ Real.log |deriv (Φ.realMap i) x| ∧ Real.log |deriv (Φ.realMap i) x| ≤ Real.log Φ.cmax :=
      (ae_iff.2 hμ2).mono fun x hx => by
        rw [Φ.abs_deriv_realMap i (Φ.mem hx)]
        exact ⟨Real.log_le_log (Φ.cmin_pos hN) (Φ.cmin_le_norm_deriv i (Φ.cl hx)),
          Real.log_le_log ((Φ.cmin_pos hN).trans_le (Φ.cmin_le_norm_deriv i (Φ.cl hx))) (Φ.norm_deriv_le_cmax i (Φ.cl hx))⟩
    have hint : Integrable (fun x => Real.log |deriv (Φ.realMap i) x|) μ :=
      Integrable.of_bound (measurable_deriv (Φ.realMap i)).abs.log.aestronglyMeasurable (-Real.log Φ.cmin)
        (hb.mono fun _ hx => by
          rw [Real.norm_eq_abs, abs_le]
          have hneg := Real.log_neg ((Φ.cmin_pos hN).trans_le (Φ.cmin_le_cmax hN)) Φ.cmax_lt_one
          exact ⟨by linarith, by linarith⟩)
    exact (integral_mono_ae hint (integrable_const _) (hb.mono fun _ hx => hx.2)).trans_eq (by simp)
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hint_le i) (hp.1 i).le).trans_eq (by rw [← Finset.sum_mul, hp.2, one_mul])

theorem theorem_1_6 (hM : RapaportMeasureStatement) (hS : RapaportSetStatement) (hN : 0 < N)
    (hnd : ¬ ∃ x, Φ.attractor = {x}) (hesc : Φ.ESC) : Challenge.DimEquality Φ.f := by
  have hφ : RapaportHyp Φ.realMap :=
    ⟨fun i x hx => (Φ.inClass i).re_mem_I x hx,
     fun i x hx => ((Φ.differentiableOn_f i).analyticOnNhd (isOpen_nbhd _) _ (Φ.nbhd_subset_two (Φ.mem hx))).re_ofReal,
     fun i x hx => by rw [Φ.abs_deriv_realMap i (Φ.mem hx)]; exact norm_pos_iff.2 ((Φ.inClass i).deriv_ne_zero _ (Φ.cl hx)),
     fun i x hx => by rw [Φ.abs_deriv_realMap i (Φ.mem hx)]; exact (Φ.inClass i).norm_deriv_lt_one _ (Φ.cl hx),
     fun h => hnd ((Φ.exists_attractor_eq_singleton_iff hN).2 h),
     by obtain ⟨c, hc, hfreq⟩ := hesc
        refine ⟨c, hc, hfreq.mono fun n hn u v huv => ?_⟩
        rw [show (⨆ x : I, |realComp Φ.realMap (List.ofFn u) x - realComp Φ.realMap (List.ofFn v) x|) = Φ.supDist (List.ofFn u) (List.ofFn v) from
          iSup_congr fun x => by
            rw [Φ.realComp_realMap _ (Φ.mem x.2), Φ.realComp_realMap _ (Φ.mem x.2), ← Complex.sub_re,
              Complex.abs_re_eq_norm.2 (by simp [Φ.im_comp_ofReal _ (Φ.mem x.2)])]]
        exact hn u v huv⟩
  have hinv : Φ.attractor = ⋃ i, Φ.realMap i '' Φ.attractor := Set.ext fun x => by
    simp only [mem_iUnion, mem_image]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω 0, _, ⟨_, rfl⟩, (Φ.natProj_eq_realMap ω).symm.trans h⟩,
      fun ⟨i, _, ⟨ω, rfl⟩, h⟩ => ⟨fun | 0 => i | j + 1 => ω j, (Φ.natProj_eq_realMap _).trans h⟩⟩
  obtain ⟨s, -, hs⟩ := Φ.exists_pressure_zero hN
  have hps : Tendsto (fun n : ℕ => Real.log (∑ v : Fin n → Fin N, (⨆ x : I, |deriv (realComp Φ.realMap (List.ofFn v)) x|) ^ s) / n) atTop (𝓝 0) :=
    ((hs s).2 rfl).congr fun n => by
      congr 2; rw [Φ.pressureSum_eq]
      exact Finset.sum_congr rfl fun v _ => by
        congr 1; exact iSup_congr fun x => (Φ.abs_deriv_realComp_realMap _ (Φ.mem x.2)).symm
  refine ⟨⟨s, fun t => (positive_length_tendsto_iff (fun n => Real.log (Φ.pressureSum t n))).trans (hs t),
      hS Φ.realMap hφ Φ.attractor ⟨_, mem_range_self fun _ => ⟨0, hN⟩⟩ (isCompact_range Φ.continuous_natProj) Φ.attractor_subset_I hinv s
        ((positive_length_tendsto_iff _).2 hps)⟩,
    fun p hp μ hμ hχ => hM Φ.realMap hφ p hp.1 hp.2 μ hμ.1 hμ.2.1 hμ.2.2 hχ⟩

end IFS

end AnalyticESC
