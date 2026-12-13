module

public import RequestProject.BoundaryTrial

/-!
# Local rank estimate without a smoothness or nonresonance hypothesis

Argue by compactness at an arbitrary fixed energy `e`. Normalize the matched
waves in H¹. Only their values and traces, and the Lipschitz **difference**
of traces, have to converge strongly. The near-fixed observations converge
to a compatible trace, hence lie in the Neumann trace space at `e` in the
limit. Orthogonality forces zero. The bounds on the difference then force
both Cauchy data of the limiting wave to vanish, contradicting the energy.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace Interval
local notation "L" => (2 * π)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)

variable {Ω : Set ℂ} {γ : ℝ → ℂ} (hb : Bornology.IsBounded Ω)
  (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ)
local notation "Tr" => h1BoundaryTrace hb hL hγ

def PerpAt (e : ℝ) (b : BoundaryL2) : Prop :=
  ∀ v, h1HelmholtzForm Ω e v = 0 → ⟪Tr v, b⟫_ℂ = 0

open Trial

variable {hb hL hγ} {e R C : ℝ} {s : ℕ → Trial hγ} {u : NeumannH1 Ω}

private lemma limit_trace_zero (he : 0 ≤ e) (hC : 0 ≤ C) (hR : 0 < R)
    (hfit : ∀ n, (s n).Fit hb hL C) (hk : ∀ n, Real.sqrt (s n).E ≤ R)
    (hne : ∀ n, ‖(s n).u hb‖ = 1) (hop : ∀ n, PerpAt hb hL hγ e (s n).b)
    (hE : Tendsto (fun n => (s n).E) atTop (𝓝 e))
    (hd : Tendsto (fun n => (s n).d) atTop (𝓝 0))
    (ht : Tendsto (fun n => Tr ((s n).u hb)) atTop (𝓝 (Tr u)))
    (h0 : e = 0 → h1HelmholtzForm Ω e u = 0) : Tr u = 0 := by
  let M := C * ‖Tr‖
  have hm : 0 ≤ M := by unfold M; positivity
  have hM (n) : C * ‖Tr ((s n).u hb)‖ ≤ M := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    simpa only [hne, mul_one] using (Tr).le_opNorm ((s n).u hb)
  have hD n : ∀ᵐ t, t ∈ J → ‖deriv (s n).x t‖ ≤ Real.sqrt (s n).E * M :=
    (hfit n).hd.mono fun _ h ht => (h ht).trans (mul_le_mul_of_nonneg_left (hM n) (by positivity))
  obtain ⟨φ, hφ, X, hx, hpt, hvec⟩ := compact_lip (fun n => (s n).lip)
    (M := M + R*M) (by positivity) (fun n t h => ((hfit n).hx t h).trans
      ((hM n).trans (le_add_of_nonneg_right (by positivity)))) (fun n => (hD n).mono fun t h h' =>
        (h h').trans (le_add_of_nonneg_of_le hm (mul_le_mul_of_nonneg_right (hk n) hm)))
  let B := Tr u - hx.vec
  have hB : Tendsto (fun n => (s (φ n)).b) atTop (𝓝 B) := by
    simp_rw [Trial.b_eq _ hb hL]; exact (ht.comp hφ.tendsto_atTop).sub hvec
  have hstart : X 0 = 0 := by
    have := hpt 0 ⟨le_rfl, Real.two_pi_pos.le⟩
    simp only [x_zero] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have lift : ∃ v, h1HelmholtzForm Ω e v = 0 ∧ Tr v = B := by
    rcases he.eq_or_lt with he|he
    · have hz : hx.vec = 0 := by
        apply Lp.ext
        filter_upwards [hx.mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 L)),
          ae_restrict_mem measurableSet_Ioc] with t hv hz ht
        rw [Lip.vec, hv, hz]
        have ht' := Ioc_subset_Icc_self ht
        have hi := le_of_tendsto_of_tendsto
          ((hpt t ht').dist (hpt 0 ⟨le_rfl, Real.two_pi_pos.le⟩))
          ((((hE.sqrt.comp hφ.tendsto_atTop).mul_const M)).mul_const (dist t 0))
          (Eventually.of_forall fun n => (s _).lip.slope (hD (φ n)) ht' ⟨le_rfl, Real.two_pi_pos.le⟩)
        simpa [← he, hstart] using hi
      exact ⟨u, h0 he.symm, by simp [B,hz]⟩
    have hper : X L = X 0 := by
      rw [hstart]
      have hi := le_of_tendsto_of_tendsto (hpt L ⟨Real.two_pi_pos.le, le_rfl⟩).norm
        (hd.comp hφ.tendsto_atTop).norm (Eventually.of_forall fun n => (s (φ n)).x_end)
      simpa using hi
    obtain ⟨y,hy⟩ := lift_lip hb hL hγ hx hper
    have hc : Compatible hγ e B :=
      compatible_limit hγ (fun n => (s (φ n)).hW) (fun n => (s (φ n)).v)
        (hE.comp hφ.tendsto_atTop) (fun n => hk _) (hd.comp hφ.tendsto_atTop) hB
    rw [show B = Tr (u-y) by rw [map_sub, hy] ] at hc ⊢
    exact compatible_lift hb hL hγ he _ hc
  obtain ⟨v,hv,hvB⟩ := lift
  have hb0 : B = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    have hi := (tendsto_const_nhds (x := Tr v)).inner (𝕜 := ℂ) hB
    simp_rw [fun n => hop (φ n) v hv, hvB] at hi
    exact tendsto_nhds_unique hi tendsto_const_nhds
  have hz : hx.vec = 0 := by
    apply Lp.ext
    filter_upwards [hx.mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 L)),
      ae_restrict_mem measurableSet_Ioc] with t hv hz ht
    rw [Lip.vec, hv, hz]
    have ht' := Ioc_subset_Icc_self ht
    have hi := le_of_tendsto_of_tendsto (hpt t ht').norm (hB.norm.const_mul C)
      (Eventually.of_forall fun n => (hfit (φ n)).hx' t ht')
    simpa [hb0] using hi
  exact (sub_eq_zero.mp hb0).trans hz

private lemma limit_kernel (hfit : ∀ n, (s n).Fit hb hL C)
    (hE : Tendsto (fun n => (s n).E) atTop (𝓝 e))
    (hw : ∀ z, Tendsto (fun n => ⟪z, (s n).u hb⟫_ℂ) atTop (𝓝 ⟪z, u⟫_ℂ))
    (hi : Tendsto (fun n => h1Value Ω ((s n).u hb)) atTop (𝓝 (h1Value Ω u)))
    (ht : Tendsto (fun n => Tr ((s n).u hb)) atTop (𝓝 0)) :
    h1HelmholtzForm Ω e u = 0 := by
  apply ext_inner_left ℂ; intro z
  refine (dense_smooth Ω).induction_on z
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (fun f => ?_)
  let v := smoothTraceH1 Ω f
  have ha : Tendsto (fun n => ⟪v, h1HelmholtzForm Ω (s n).E ((s n).u hb)⟫_ℂ) atTop
      (𝓝 ⟪v, h1HelmholtzForm Ω e u⟫_ℂ) := by
    have hm := (tendsto_const_nhds (x := h1Value Ω v)).inner (𝕜 := ℂ) hi
    have h := ((hw v).sub hm).sub (((Complex.continuous_ofReal.tendsto _).comp hE).mul hm)
    simp only [Function.comp_apply, h1_inner Ω v, add_sub_cancel_left] at h
    simp only [h1HelmholtzForm_inner]; exact h
  have hlim := ((hE.sqrt.mul (ht.norm.const_mul C)).mul_const
    (arcNorm (fun t => f (γ t)))).add ((ht.norm.const_mul arcSize).const_mul
      ((lip_test hγ f).choose : ℝ))
  have hzero := le_of_tendsto_of_tendsto ha.norm hlim (Eventually.of_forall fun n => (hfit n).test f)
  rw [inner_zero_right]
  simpa [v] using hzero

private lemma zero_energy_kernel (h1 : 1 ≤ mass hb hL hγ C e u) (hn : ‖u‖ ≤ 1) (he : e = 0) :
    h1HelmholtzForm Ω e u = 0 := by
  subst e
  simp only [mass, Real.sqrt_zero, zero_mul, add_zero, one_mul] at h1
  have h := h1_norm_sq Ω u
  rw [Fin.sum_univ_two] at h
  have hg (i : Fin 2) : h1Gradient Ω i u = 0 := by
    apply norm_eq_zero.mp
    fin_cases i <;> nlinarith! [sq_nonneg ‖h1Gradient Ω 0 u‖, sq_nonneg ‖h1Gradient Ω 1 u‖,
      norm_nonneg u]
  apply ext_inner_left ℂ; intro v
  rw [h1HelmholtzForm_inner]; simp [hg]

private lemma no_limit (he : 0 ≤ e) (hC : 0 ≤ C) (hR : 0 < R)
    (hfit : ∀ n, (s n).Fit hb hL C) (hk : ∀ n, Real.sqrt (s n).E ≤ R)
    (hne : ∀ n, ‖(s n).u hb‖ = 1) (hop : ∀ n, PerpAt hb hL hγ e (s n).b)
    (hE : Tendsto (fun n => (s n).E) atTop (𝓝 e))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h1 : ∀ n, 1 ≤ mass hb hL hγ C (s n).E ((s n).u hb))
    (h2 : ∀ n, ‖(s n).d‖ ^ 2 ≤ ε n * mass hb hL hγ C (s n).E ((s n).u hb)) : False := by
  obtain ⟨φ,hφ,u,hw,hi,ht⟩ := compact_h1_trace hb hL hγ (fun n => (s n).u hb) (M := 1)
    (fun n => (hne n).le)
  have hE' := hE.comp hφ.tendsto_atTop
  have hmass : Tendsto (fun n => mass hb hL hγ C (s (φ n)).E ((s (φ n)).u hb)) atTop
      (𝓝 (mass hb hL hγ C e u)) :=
    ((hE'.const_add 1).mul (hi.norm.pow 2)).add ((hE'.sqrt.mul (ht.norm.const_mul C)).mul
      (((ht.norm.const_mul C).mul_const L).add (ht.norm.const_mul arcSize)))
  have hm := ge_of_tendsto hmass (Eventually.of_forall fun n => h1 (φ n))
  have hn : ‖u‖ ≤ 1 := weak_norm_one (fun _ => (hne _).le) hw
  have hd : Tendsto (fun n => (s (φ n)).d) atTop (𝓝 0) := by
    apply tendsto_of_norm_sq_zero
    simp only [sub_zero]
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => h2 (φ n)) ?_
    simpa using ((hε.comp hφ.tendsto_atTop).mul hmass)
  have hf := fun n => hfit (φ n)
  have hz := limit_trace_zero (s := s ∘ φ) he hC hR hf (fun n => hk _) (fun n => hne _)
    (fun n => hop _) hE' hd ht (zero_energy_kernel hm hn)
  rw [hz] at ht
  have hu := limit_kernel (s := s ∘ φ) hf hE' hw hi ht
  have hu0 := kernel_trace_zero hb hL hγ he hu hz
  norm_num [mass, hu0] at hm

private lemma normalize {t : Trial hγ} (hf : t.Fit hb hL C) {ε : ℝ} (hε : 0 < ε)
    (hop : PerpAt hb hL hγ e t.b) (h : ‖t.d‖ ^ 2 < ε * -t.flux) :
    ∃ y : Trial hγ, y.E = t.E ∧ ‖y.u hb‖ = 1 ∧ PerpAt hb hL hγ e y.b ∧
      ‖y.d‖ ^ 2 < ε * -y.flux := by
  have hu : t.u hb ≠ 0 := by
    intro hu
    have hi := hf.energy
    simp [mass, hu] at hi
    exact (not_lt.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos hε.le (neg_nonpos.mpr hi))
      (sq_nonneg _))) h
  let c := (‖t.u hb‖⁻¹ : ℂ)
  have hc : ‖c‖ = ‖t.u hb‖⁻¹ := by
    unfold c; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨t.scale c, rfl, ?_, ?_, ?_⟩
  · rw [t.u_scale hb hL.1.1, norm_smul, hc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · intro v hv
    rw [b_scale, inner_smul_right, hop v hv, mul_zero]
  · rw [d_scale, norm_smul, mul_pow, flux_scale, ← mul_neg, mul_left_comm ε]
    exact mul_lt_mul_of_pos_left h (by rw [hc]; positivity)

/-- A uniform quadratic estimate near `e`, including the resonance itself. -/
theorem local_flux (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (he : 0 ≤ e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {E} {W : ℝ → Op}, 0 ≤ E → |E - e| < δ → ∀ hW : IsTransport γ E W,
      ∀ v, PerpAt hb hL hγ e (observations hW v) →
        δ * -(⟪v, W L v⟫_ℂ).im ≤ ‖W L v - v‖ ^ 2 := by
  by_contra! h
  let R := Real.sqrt (e+1)
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C, hC, hfit⟩ := fit_uniform hb hL hγ hR
  have fail (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
      ∃ t : Trial hγ, |t.E - e| < ε ∧ Real.sqrt t.E ≤ R ∧ ‖t.u hb‖ = 1 ∧
        PerpAt hb hL hγ e t.b ∧ ‖t.d‖ ^ 2 < ε * -t.flux := by
    obtain ⟨E,W,hE,hd,hW,v,hv,hi⟩ := h ε hε
    obtain ⟨a,ha,hm⟩ := exists_match (Real.sqrt E) (γ 0) v
    let t : Trial hγ := ⟨E,W,v,a,hE,hW,ha,hm⟩
    have hk : Real.sqrt E ≤ R := Real.sqrt_le_sqrt (by linarith [(abs_lt.mp hd).2])
    obtain ⟨y,hy,hn,ho,hf⟩ := normalize (hfit t hk) hε hv hi
    exact ⟨y, hy.symm ▸ hd, hy.symm ▸ hk, hn, ho, hf⟩
  let ε n := 1 / ((n:ℕ) + (1:ℝ))
  have hε : ∀ n, 0 < ε n := fun n => by unfold ε; positivity
  choose s hs hk hn ho hi using fun n => fail (ε n) (hε n) (by unfold ε; rw [div_le_one (by positivity)]; simp)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hE : Tendsto (fun n => (s n).E) atTop (𝓝 e) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hs n).le) ht
  have h1 (n) := (hfit _ (hk n)).energy
  simp only [hn, one_pow] at h1
  refine no_limit he hC hR (fun n => hfit _ (hk n)) hk hn ho hE ht (fun n => ?_) (fun n => ?_)
  · have := (mul_pos_iff_of_pos_left (hε n)).mp ((sq_nonneg _).trans_lt (hi n))
    linarith [h1 n]
  · exact (hi n).le.trans (mul_le_mul_of_nonneg_left (by linarith [h1 n]) (hε n).le)

end PolyaNeumann
end
