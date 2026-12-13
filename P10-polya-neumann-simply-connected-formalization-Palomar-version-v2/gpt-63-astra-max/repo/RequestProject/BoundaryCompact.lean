module
public import RequestProject.BoundaryPairing
public import RequestProject.Rellich

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace Interval

local notation "L" => (2 * π)
local notation "r" => (Real.sqrt 2 : ℂ)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)
local notation "σ" => volume.restrict (Ioc (0 : ℝ) L)

variable {Ω : Set ℂ} {γ : ℝ → ℂ}

lemma tendsto_of_norm_sq_zero {X : Type*} [SeminormedAddCommGroup X] {x : ℕ → X} {a : X}
    (h : Tendsto (fun n => ‖x n - a‖ ^ 2) atTop (𝓝 0)) : Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp h

theorem trace_mult (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : NeumannH1 Ω, ‖h1BoundaryTrace hb hL hγ u‖ ^ 2 ≤
      C * (‖h1Value Ω u‖ * ‖u‖) := by
  obtain ⟨C, hC, h⟩ := trace_sq_le hb hL hγ
  refine ⟨C, hC, fun u => (dense_smooth Ω).induction_on u
    (isClosed_le (by fun_prop) (by fun_prop)) (fun f => ?_)⟩
  rw [h1BoundaryTrace_smooth]; exact h f

/-- Simultaneous compactness in the interior and at the boundary. -/
theorem compact_h1_trace (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (x : ℕ → NeumannH1 Ω) {M : ℝ} (hx : ∀ n, ‖x n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : NeumannH1 Ω,
      (∀ z, Tendsto (fun n => ⟪z, x (φ n)⟫_ℂ) atTop (𝓝 ⟪z, u⟫_ℂ)) ∧
      Tendsto (fun n => h1Value Ω (x (φ n))) atTop (𝓝 (h1Value Ω u)) ∧
      Tendsto (fun n => h1BoundaryTrace hb hL hγ (x (φ n))) atTop (𝓝 (h1BoundaryTrace hb hL hγ u)) := by
  obtain ⟨φ,hφ,u,hu⟩ := exists_weak_subseq x M hx
  have h := rellich hb hL (x := x ∘ φ) (fun n => hx _) hu
  refine ⟨φ,hφ,u,hu,h,tendsto_of_norm_sq_zero ?_⟩
  obtain ⟨C, hC, hc⟩ := trace_mult hb hL hγ
  have ht : Tendsto (fun n => C * (‖h1Value Ω (x (φ n)) - h1Value Ω u‖ * (M + ‖u‖))) atTop (𝓝 0) := by
    simpa using (((h.sub_const (h1Value Ω u)).norm.mul_const (M + ‖u‖)).const_mul C)
  refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) ht
  rw [← map_sub, ← map_sub]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (hx _) le_rfl)) (norm_nonneg _)) hC)

lemma boundary_dominated {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (hF : ∀ n, IsDirDensity (F n)) (hf : IsDirDensity f) {B : ℝ}
    (hb : ∀ n, ∀ t ∈ J, ‖F n t‖ ≤ B)
    (hc : ∀ t ∈ J, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  apply tendsto_of_norm_sq_zero
  simp_rw [← MemLp.toLp_sub, norm_sq_toLp_eq_integral]
  conv_rhs => rw [show (0:ℝ) = ∫ _ : ℝ, (0:ℝ) ∂σ by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (B + B)^2)
    (fun n => (((hF n).sub hf).integrable_norm_pow (by decide : 2 ≠ 0)).aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hx := Ioc_subset_Icc_self ht
    have := le_of_tendsto (hc _ hx).norm (Eventually.of_forall (fun i => hb i t hx))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hb n _ hx) this)) 2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Pi.sub_apply, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      (((hc t (Ioc_subset_Icc_self ht)).sub_const (f t)).norm.pow 2)

lemma Lip.slope {f : ℝ → ℂ} (hf : Lip f) {M : ℝ} (hm : ∀ᵐ t, t ∈ J → ‖deriv f t‖ ≤ M)
    {s t} (hs : s ∈ J) (ht : t ∈ J) : dist (f s) (f t) ≤ M * dist s t := by
  rw [dist_eq_norm, ← hf.ftc ht hs, Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hm] with x hx hx' using hx (uIcc_subset_Icc ht hs (uIoc_subset_uIcc hx'))

open BoundedContinuousFunction in
theorem compact_lip {f : ℕ → ℝ → ℂ} (hf : ∀ n, Lip (f n)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n, ∀ t ∈ J, ‖f n t‖ ≤ M) (hd : ∀ n, ∀ᵐ t, t ∈ J → ‖deriv (f n) t‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g, ∃ hg : Lip g,
      (∀ t ∈ J, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t))) ∧
      Tendsto (fun n => (hf (φ n)).vec) atTop (𝓝 hg.vec) := by
  let F (n : ℕ) : BoundedContinuousFunction J ℂ :=
    mkOfCompact ⟨_, continuousOn_iff_continuous_restrict.mp (hf n).cont⟩
  have hcomp : IsCompact (closure (range F)) := by
    refine arzela_ascoli (Metric.closedBall 0 M) (isCompact_closedBall 0 M) (range F) ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]; exact hb n _ x.2
    · refine Metric.equicontinuous_of_continuity_modulus (fun d => M * d) ?_ _ ?_
      · simpa using (tendsto_id (x := 𝓝 (0:ℝ))).const_mul M
      · rintro x y ⟨_, n, rfl⟩
        exact (hf n).slope (hd n) x.2 y.2
  obtain ⟨G, -, φ, hφ, ht⟩ := hcomp.isSeqCompact (fun n => subset_closure (mem_range_self (f := F) n))
  let g t := G (projIcc 0 L Real.two_pi_pos.le t)
  have hc : ∀ t ∈ J, Tendsto (fun n => f (φ n) t) atTop (𝓝 (g t)) := by
    intro t h
    unfold g; rw [projIcc_of_mem _ h]
    exact (tendsto_iff_tendstoUniformly.mp ht).tendsto_at ⟨t,h⟩
  have hg : Lip g := by
    refine ⟨⟨M,hM⟩, LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
      le_of_tendsto ((hc s hs).dist (hc t ht)) (Eventually.of_forall fun n => ?_)⟩
    exact (hf _).slope (hd (φ n)) hs ht
  exact ⟨φ, hφ, g, hg, hc, boundary_dominated (fun n => (hf (φ n)).mem) hg.mem
    (fun n => hb (φ n)) hc⟩

lemma herglotz_scale (k : ℝ) (a) (j) (z : ℂ) :
    herglotzCoeff k a j z = herglotzCoeff 1 a j (k * z) := by
  have he : planeWave k z = planeWave 1 (k * z) := by
    ext φ
    unfold planeWave
    congr 1
    rw [mul_assoc, Complex.re_ofReal_mul]; push_cast; ring
  simp only [herglotzCoeff, he]

lemma continuous_herglotzConormal_freq {a} (ha : IsDirDensity a) (γ) (t : ℝ) :
    Continuous (fun k : ℝ => herglotzConormal k a γ t) := by
  have hc (j) : Continuous (fun k : ℝ => herglotzCoeff k a j (γ t)) := by
    conv => arg 1; ext k; rw [herglotz_scale k]
    exact (continuous_herglotzCoeff ha.intervalIntegrable 1 j).comp
      (Complex.continuous_ofReal.mul continuous_const)
  simp only [herglotzConormal_eq ha.intervalIntegrable]
  exact (Complex.continuous_ofReal.div_const _).mul
    ((continuous_const.mul (hc _)).sub (continuous_const.mul (hc _)))

/-- The boundary values annihilating conormal data at a single energy. -/
def Compatible (hγ : IsBoundaryParam Ω γ) (e : ℝ) (b : BoundaryL2) : Prop :=
  ∀ a (ha : IsDirDensity a), ⟪herglotzConormalL2 hγ ha (Real.sqrt e), b⟫_ℂ = 0

lemma compatible_limit (hγ : IsBoundaryParam Ω γ) {e R : ℝ} {E : ℕ → ℝ}
    {W : ℕ → ℝ → Op} (hw : ∀ n, IsTransport γ (E n) (W n)) (v : ℕ → Ell2)
    (hE : Tendsto E atTop (𝓝 e)) (hk : ∀ n, Real.sqrt (E n) ≤ R)
    (hd : Tendsto (fun n => W n L (v n) - v n) atTop (𝓝 0)) {b}
    (hb : Tendsto (fun n => observations (hw n) (v n)) atTop (𝓝 b)) :
    Compatible hγ e b := by
  intro a ha
  obtain ⟨K, hK⟩ := hγ.lipschitz
  have hg : Tendsto (fun n => herglotzConormalL2 hγ ha (Real.sqrt (E n))) atTop
      (𝓝 (herglotzConormalL2 hγ ha (Real.sqrt e))) := by
    refine boundary_dominated _ _ (B := R * (L⁻¹ * arcNorm a) * K) (fun n t _ => ?_)
      (fun t _ => ((continuous_herglotzConormal_freq ha γ t).tendsto _).comp hE.sqrt)
    refine (norm_herglotzConormal ha _ hK t).trans ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk n)
      (mul_nonneg (by positivity) (arcNorm_nonneg a))) K.coe_nonneg
  have ht := hg.inner (𝕜 := ℂ) hb
  simp_rw [obs_pairing] at ht
  refine tendsto_nhds_unique ht ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (show Tendsto
    (fun n => Real.sqrt (L⁻¹ * ∫ t in (0:ℝ)..L, ‖a t‖^2) * ‖W n L (v n) - v n‖) atTop (𝓝 0) by
    simpa only [norm_zero,mul_zero] using hd.norm.const_mul (Real.sqrt (L⁻¹ * ∫ t in (0:ℝ)..L, ‖a t‖^2)))
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (herglotzVec_bound ha _ _) (norm_nonneg _))

end PolyaNeumann
end
