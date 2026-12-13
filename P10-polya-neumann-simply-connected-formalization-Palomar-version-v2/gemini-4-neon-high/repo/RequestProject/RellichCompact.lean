module

public import RequestProject.MollifierEstimate

/-!
# Rellich compactness from a covering by shiftable pieces
-/

@[expose] public section

open MeasureTheory Filter Topology Metric Set

noncomputable section

namespace PolyaNeumann

lemma mollify_eq_flip (ρ : ℂ → ℝ) (U : ℂ → ℂ) (x : ℂ) :
    mollify ρ U x = ∫ t, ρ (x - t) • U t := by
  rw [mollify, convolution_def]; simp only [ContinuousLinearMap.lsmul_apply]
  rw [← integral_sub_left_eq_self (fun t => ρ t • U (x - t)) (μ := volume) x]; simp

/-- **Rellich compactness from a cover by shiftable pieces.** -/
theorem rellich_of_cover {Ω : Set ℂ} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {m : ℕ}
    (W : Fin m → Set ℂ) (hWo : ∀ j, IsOpen (W j)) (hWΩ : ∀ j, W j ⊆ Ω)
    (hcov : Ω ⊆ ⋃ j, W j)
    (hshift : ∀ η > 0, ∀ j, ∃ a : ℂ, ∃ r > 0, ‖a‖ + r ≤ η ∧
      ∀ t ∈ W j, ∀ z ∈ closedBall a r, ∀ s ∈ Icc (0 : ℝ) 1, t - s • z ∈ Ω)
    (u : ℕ → L2 Ω) (g : ℕ → Fin 2 → L2 Ω) (hg : ∀ n, IsWeakGradient Ω (u n) (g n)) (C : ℝ)
    (hu : ∀ n, ‖u n‖ ≤ C) (hgC : ∀ n i, ‖g n i‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : L2 Ω, Tendsto (u ∘ φ) atTop (𝓝 v) := by
  classical
  have hΩm := hΩ.measurableSet; have hΩf : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  haveI : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩf
  set K := closure Ω
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have hKcl : IsClosed K := isClosed_closure; have hΩK : Ω ⊆ K := subset_closure
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hu 0)
  -- Partition `Q j = W j \ ⋃_{i < j} W i`
  let Q (j : Fin m) : Set ℂ := W j \ ⋃ (i : Fin m) (_ : i < j), W i
  have hQm (j : Fin m) : MeasurableSet (Q j) := (hWo j).measurableSet.diff (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (hWo i).measurableSet)
  have hQsum (h : ℂ → ℂ) {x : ℂ} (hx : x ∈ ⋃ j, W j) : ∑ j, (Q j).indicator h x = h x := by
    have hne : (Finset.univ.filter fun j => x ∈ W j).Nonempty := by obtain ⟨j, hj⟩ := mem_iUnion.mp hx; exact ⟨j, by simp [hj]⟩
    set j0 := (Finset.univ.filter fun j => x ∈ W j).min' hne
    have hj0 : x ∈ Q j0 := ⟨by simpa using Finset.min'_mem _ hne, by
      simp only [mem_iUnion, not_exists]; intro i hi hxi; exact absurd hi (not_lt.mpr (Finset.min'_le _ i (by simp [hxi])))⟩
    rw [Finset.sum_eq_single j0]
    · simp [hj0]
    · intro i _ hij; have : x ∉ Q i := fun hi => hij (by rcases lt_trichotomy i j0 with h | h | h; exacts [absurd (mem_iUnion₂.mpr ⟨i, h, hi.1⟩) hj0.2, h, absurd (mem_iUnion₂.mpr ⟨j0, h, hj0.1⟩) hi.2])
      simp [this]
    · simp
  -- Continuous map `(f_j) ↦ ∑_j 1_{Q_j} f_j` into `L²(Ω)`
  let extB (f : BoundedContinuousFunction K ℂ) (x : ℂ) : ℂ := if h : x ∈ K then f ⟨x, h⟩ else 0
  have hextB_le (f : BoundedContinuousFunction K ℂ) (x : ℂ) : ‖extB f x‖ ≤ ‖f‖ := by dsimp [extB]; split_ifs; exacts [f.norm_coe_le_norm _, by simp]
  have hmemP (f : Fin m → BoundedContinuousFunction K ℂ) : MemLp (fun x => ∑ j, (Q j).indicator (extB (f j)) x) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ fun j _ => by
      have hc : ContinuousOn (extB (f j)) K := by
        rw [continuousOn_iff_continuous_domRestrict]
        rw [show K.domRestrict (extB (f j)) = f j by ext ⟨x, hx⟩; simp [Set.domRestrict_apply, extB, hx]]; exact (f j).continuous
      exact MemLp.of_bound (((hc.aestronglyMeasurable hKcl.measurableSet).mono_measure (Measure.restrict_mono hΩK le_rfl)).indicator (hQm j)) ‖f j‖
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ Q j
          · simp only [hx, indicator_of_mem]; exact hextB_le _ _
          · simp [hx])
  let pMap (f : Fin m → BoundedContinuousFunction K ℂ) : L2 Ω := (hmemP f).toLp _
  have hpMapC : Continuous pMap := by
    set κ : NNReal := ⟨(volume Ω).toReal ^ (1 / 2 : ℝ) * m, by positivity⟩
    refine (LipschitzWith.of_dist_le_mul (K := κ) fun f f' => ?_).continuous
    rw [dist_eq_norm, show pMap f - pMap f' = ((hmemP f).sub (hmemP f')).toLp _ from (MemLp.toLp_sub _ _).symm, Lp.norm_toLp]
    have hb : ∀ x, ‖(∑ j, (Q j).indicator (extB (f j)) x) - ∑ j, (Q j).indicator (extB (f' j)) x‖ ≤ m * dist f f' := fun x => by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin m => dist f f') fun j _ => ?_).trans_eq (by simp))
      by_cases hx : x ∈ Q j
      · simp only [hx, indicator_of_mem, show extB (f j) x - extB (f' j) x = extB (f j - f' j) x by dsimp only [extB]; split_ifs <;> [rfl; simp]]
        exact (hextB_le _ _).trans (by rw [← dist_eq_norm]; exact dist_le_pi_dist f f' j)
      · simp [hx, dist_nonneg]
    have h1 := eLpNorm_le_of_ae_bound (μ := volume.restrict Ω) (p := 2) ((hmemP f).sub (hmemP f')).aestronglyMeasurable (Eventually.of_forall hb)
    rw [Measure.restrict_apply_univ] at h1
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩf) ENNReal.ofReal_ne_top) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow,
      show (κ : ℝ) = (volume Ω).toReal ^ (1 / 2 : ℝ) * m from rfl]; simp; ring
  -- L¹ bound for `U n = extZero Ω (u n)`
  set U : ℕ → ℂ → ℂ := fun n => extZero Ω (u n)
  have hU1 (n : ℕ) : Integrable (U n) ∧ ∫ t, ‖U n t‖ ≤ (volume Ω).toReal ^ (1 / 2 : ℝ) * ‖u n‖ := by
    have hu1 : Integrable (fun x => u n x) (volume.restrict Ω) := (Lp.memLp (u n)).integrable one_le_two
    refine ⟨(integrable_indicator_iff hΩm).mpr hu1, ?_⟩
    rw [show ∫ t, ‖U n t‖ = ∫ t in Ω, ‖u n t‖ by rw [← integral_indicator hΩm]; congr 1; ext t; by_cases ht : t ∈ Ω <;> simp [U, extZero, ht]]
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω) (p := 1) (q := 2) (by norm_num) (Lp.memLp (u n)).aestronglyMeasurable
    rw [Measure.restrict_apply_univ, (memLp_one_iff_integrable.mpr hu1).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at h1
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp (u n)).eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩf)) h1
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h2
    norm_num at h2
    have h3 : (eLpNorm (fun x => (u n : ℂ → ℂ) x) 2 (volume.restrict Ω)).toReal = ‖u n‖ := (Lp.norm_def (u n)).symm
    rw [h3] at h2; linarith
  -- Total boundedness of `range u` by compact mollified approximations
  have htb : TotallyBounded (range u) := Metric.totallyBounded_iff.mpr fun ε hε => by
    set η := (ε / 3) / ((m + 1) * (2 * C + 1)); have hη : 0 < η := by positivity
    choose a r hr hηj hseg using hshift η hη
    let bump (j : Fin m) : ContDiffBump (a j) := ⟨r j / 2, r j, by linarith [hr j], by linarith [hr j]⟩
    let ρ (j : Fin m) := (bump j).normed volume
    have hρd (j : Fin m) : ContDiff ℝ (⊤ : ℕ∞) (ρ j) := (bump j).contDiff_normed
    set I0 := (volume Ω).toReal ^ (1 / 2 : ℝ) * C
    have hUI (n : ℕ) : ∫ t, ‖U n t‖ ≤ I0 := (hU1 n).2.trans (mul_le_mul_of_nonneg_left (hu n) (by positivity))
    have hmc (j : Fin m) (n : ℕ) : Continuous (mollify (ρ j) (U n)) :=
      (bump j).hasCompactSupport_normed.continuous_convolution_left _ (hρd j).continuous (hU1 n).1.locallyIntegrable
    let F (n : ℕ) (j : Fin m) : BoundedContinuousFunction K ℂ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => mollify (ρ j) (U n) x, (hmc j n).comp continuous_subtype_val⟩
    have hA : IsCompact (Set.pi univ fun j => closure (range fun n => F n j)) := isCompact_univ_pi fun j => by
      obtain ⟨M, hM⟩ := (bump j).hasCompactSupport_normed.exists_bound_of_continuous (hρd j).continuous
      obtain ⟨L, hL⟩ := (hρd j).lipschitzWith_of_hasCompactSupport (bump j).hasCompactSupport_normed (by simp)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
      refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 (M * I0)) (isCompact_closedBall 0 _) (range fun n => F n j)
        (by rintro _ x ⟨n, rfl⟩; simp only [mem_closedBall, dist_zero_right]; change ‖mollify (ρ j) (U n) x‖ ≤ M * I0
            rw [mollify_eq_flip]; exact ((norm_integral_le_of_norm_le ((hU1 n).1.norm.const_mul M)
              (Eventually.of_forall fun t => by rw [norm_smul]; gcongr; exact hM _)).trans_eq (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left (hUI n) hM0))
        (Metric.equicontinuous_of_continuity_modulus (fun d => L * I0 * d) (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (L * I0)) _ <| by
          rintro x y ⟨_, n, rfl⟩; rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
          change ‖mollify (ρ j) (U n) x - mollify (ρ j) (U n) y‖ ≤ L * I0 * ‖(x : ℂ) - y‖
          rw [mollify_eq_flip, mollify_eq_flip]
          have hi (z : ℂ) : Integrable (fun t => ρ j (z - t) • U n t) :=
            ((hU1 n).1.norm.const_mul M).mono' (((hρd j).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul (hU1 n).1.aestronglyMeasurable)
              (Eventually.of_forall fun t => by rw [norm_smul]; gcongr; exact hM _)
          rw [← integral_sub (hi x) (hi y)]
          refine ((norm_integral_le_of_norm_le ((hU1 n).1.norm.const_mul _) (Eventually.of_forall fun t => by
            rw [← sub_smul, norm_smul]; gcongr; simpa [dist_eq_norm] using hL.dist_le_mul ((x : ℂ) - t) ((y : ℂ) - t))).trans_eq
            (show _ = (L : ℝ) * (∫ t, ‖U n t‖) * ‖(x : ℂ) - y‖ by rw [integral_const_mul]; ring)).trans ?_
          have hUI' := hUI n; gcongr)
    obtain ⟨t, ht, htS⟩ := Metric.totallyBounded_iff.mp (hA.image hpMapC).totallyBounded (ε / 3) (by positivity)
    refine ⟨t, ht, ?_⟩; rintro _ ⟨n, rfl⟩
    have hdist : dist (u n) (pMap (F n)) ≤ ε / 3 := by
      let D (j : Fin m) := (Q j).indicator fun x => U n x - mollify (ρ j) (U n) x
      have hest (j : Fin m) : eLpNorm (D j) 2 volume ≤ ENNReal.ofReal (η * (2 * C)) := by
        have hR : ∀ z ∈ tsupport (ρ j), ‖z‖ ≤ η := fun z hz => by
          rw [(bump j).tsupport_normed_eq, mem_closedBall, dist_eq_norm] at hz; linarith [norm_sub_norm_le z (a j), hηj j]
        obtain ⟨hmem, hle⟩ := l2norm_indicator_sub_mollify_le hΩ (hg n) (hWo j) (hb.subset (hWΩ j)) (hρd j).continuous
          (bump j).hasCompactSupport_normed (fun z => (bump j).nonneg_normed z) (bump j).integral_normed hη.le hR
          (fun t ht z hz s hs => hseg j t ht z (by rwa [(bump j).tsupport_normed_eq] at hz) s hs)
        calc eLpNorm (D j) 2 volume ≤ eLpNorm ((W j).indicator fun x => U n x - mollify (ρ j) (U n) x) 2 volume :=
              eLpNorm_mono (((hU1 n).1.aestronglyMeasurable.sub (hmc j n).aestronglyMeasurable).indicator (hQm j)) fun x => by
                by_cases hx : x ∈ Q j
                · simp [D, hx, hx.1]
                · simp [D, hx]
          _ = ENNReal.ofReal (l2norm ((W j).indicator fun x => U n x - mollify (ρ j) (U n) x)) := (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
          _ ≤ ENNReal.ofReal (η * (2 * C)) := ENNReal.ofReal_le_ofReal (hle.trans (by gcongr; linarith [hgC n 0, hgC n 1]))
      have hae : (fun x => (u n - pMap (F n) : L2 Ω) x) =ᵐ[volume.restrict Ω] ∑ j, D j := by
        filter_upwards [Lp.coeFn_sub (u n) (pMap (F n)), (hmemP (F n)).coeFn_toLp, ae_restrict_mem hΩm] with x h1 h2 hx
        rw [h1, Pi.sub_apply, h2, Finset.sum_apply, show u n x = U n x by simp [U, extZero, hx]]
        conv_lhs => rw [← hQsum (U n) (hcov hx)]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by by_cases hxq : x ∈ Q j <;> simp [D, hxq, extB, hΩK hx, F]
      rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae]
      have hsum : eLpNorm (∑ j, D j) 2 (volume.restrict Ω) ≤ ENNReal.ofReal (m * (η * (2 * C))) :=
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ((eLpNorm_sum_le (by norm_num)).trans
          ((Finset.sum_le_sum (g := fun _ : Fin m => ENNReal.ofReal (η * (2 * C))) fun j _ => hest j).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)])))
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans ?_
      rw [ENNReal.toReal_ofReal (by positivity)]
      have : (m : ℝ) * (2 * C) ≤ (m + 1) * (2 * C + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc (m : ℝ) * (η * (2 * C)) = η * (m * (2 * C)) := by ring
        _ ≤ η * ((m + 1) * (2 * C + 1)) := by gcongr
        _ = ε / 3 := by dsimp [η]; field_simp
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (htS ⟨F n, fun j _ => subset_closure ⟨n, rfl⟩, rfl⟩)
    exact mem_iUnion₂.mpr ⟨z, hz, by rw [mem_ball] at hyz ⊢; linarith [dist_triangle (u n) (pMap (F n)) z]⟩
  obtain ⟨v, -, φ, hφ, hlim⟩ := (htb.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq (x := u) fun n => subset_closure ⟨n, rfl⟩
  exact ⟨φ, hφ, v, hlim⟩

end PolyaNeumann

end
