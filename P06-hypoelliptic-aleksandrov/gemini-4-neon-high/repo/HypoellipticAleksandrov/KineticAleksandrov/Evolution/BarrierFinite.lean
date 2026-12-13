module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Algebra.Support

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Filter HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set
open scoped MatrixOrder Topology

variable {n : ℕ}

section
variable {c : Vec n} {r₀ dstar : ℝ} (hd : 0 < dstar) (hdr : dstar < r₀)
include hd hdr

/-- Inset comparison on the collar region of `[α, t₂]`, `t₁ < α < t₂`. -/
theorem collar_piece_inset {γ : ℝ → Vec n} (hγ : Continuous γ) {Lγ : ℝ} (hLγ : 0 ≤ Lγ)
    (hγL : ∀ s t, vecEuclideanNorm (γ s - γ t) ≤ Lγ * |s - t|)
    {t₁ t₂ α : ℝ} (hα : t₁ < α)
    (hdiff : ∀ σ ∈ Ioo t₁ t₂, DifferentiableAt ℝ γ σ)
    {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : Vec n → Vec n}
    (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FB : ℝ} (hFB : 0 ≤ FB) {v : KineticPoint n → ℝ}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂, v p ≤ M)
    (hcont : ContinuousOn v (movingClosedSlab (euclideanBall c r₀) γ t₁ t₂))
    (hreg : ∀ p ∈ movingActiveSlab (euclideanBall c r₀) γ t₁ t₂, IsSliceRegularAt v p)
    (hop : ∀ p ∈ movingActiveSlab (euclideanBall c r₀) γ t₁ t₂,
      0 ≤ viscousTransportedOperator B b ε v p)
    (hlat : ∀ p ∈ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂,
      p.position ∈ frontier (movingDomain (euclideanBall c r₀) γ p.time) → v p ≤ 0)
    (hFBle : ∀ p ∈ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂, v p ≤ FB)
    (htop : ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, p.time = t₂ →
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) :
    ∀ p ∈ collarClosed c r₀ dstar γ α t₂, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  have hΩo := isOpen_euclideanBall c r₀
  have hκ : 0 < collarKappa Lγ lam := div_pos (by linarith) hlam
  have hc0 :=
    div_nonneg hFB (barrierW_pos hκ hd).le
  have hr₀ : 0 ≤ r₀ := by linarith
  have hKsub : collarClosed c r₀ dstar γ α t₂ ⊆ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂ :=
    fun p hp => ⟨hα.le.trans hp.1.1, hp.1.2.1, hp.1.2.2⟩
  have hDsub : collarActive c r₀ dstar γ α t₂ ⊆ movingActiveSlab (euclideanBall c r₀) γ t₁ t₂ :=
    fun p hp => ⟨hα.le.trans hp.1.1, hp.1.2.1, hp.1.2.2⟩
  have hGnn : ∀ p ∈ collarClosed c r₀ dstar γ α t₂,
      0 ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
    intro p hp
    exact mul_nonneg hc0 (collarBarrier_nonneg hκ hr₀
      (vecNormSq_le_of_mem_closure_movingDomain hp.1.2.2))
  have hmdiff : ∀ p ∈ collarActive c r₀ dstar γ α t₂,
      DifferentiableAt ℝ (fun t => γ t + c) p.time := fun p hp =>
    (hdiff _ ⟨hα.trans_le hp.1.1, hp.1.2.1⟩).add_const c
  have hSpos : ∀ p ∈ collarActive c r₀ dstar γ α t₂,
      0 < vecNormSq (p.position - ((fun t => γ t + c) p.time)) := fun p hp =>
    lt_of_le_of_lt (sq_nonneg _) hp.2
  have hGreg : ∀ p ∈ collarActive c r₀ dstar γ α t₂,
      IsSliceRegularAt (collarSupersolution c r₀ dstar Lγ lam FB γ) p := fun p hp =>
    (isSliceRegularAt_collarBarrier (collarKappa Lγ lam) r₀ (hmdiff p hp) (hSpos p hp)).const_mul _
  have key := le_zero_of_viscous_nonneg_growth (B := B) (b := b) (ε := ε) (Lam := Lam) (Lb := Lb)
    (K := collarClosed c r₀ dstar γ α t₂) (D := collarActive c r₀ dstar γ α t₂)
    (u := fun q => v q - collarSupersolution c r₀ dstar Lγ lam FB γ q) (a := α) (T := t₂)
    hε0 hε1 (fun σ y z => (hB σ y z).2) hb
    ((isClosed_movingClosedSlab hγ α t₂).inter
      (isClosed_le continuous_const (continuous_centreSq c hγ)))
    (fun p hp => ⟨hp.1.1, hp.1.2.1⟩)
    ?hfut ?hcont ?hbdd ?hreg ?hpsd ?hsub ?hbdry
  · intro p hp
    have : v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0 := key p hp
    linarith
  case hfut =>
    intro p hp
    obtain ⟨⟨hat, htb, hpm⟩, hpS⟩ := hp
    have h1 := eventually_future_mem_movingClosedSlab hΩo hγ (a := α) (b := t₂)
      (p := p) ⟨hat, htb, hpm⟩
    have h2 :=
      (isOpen_lt continuous_const (continuous_centreSq c hγ)).mem_nhds hpS
    filter_upwards [h1, h2] with q hq1 hq2 hqt
    exact ⟨hq1 hqt, hq2.le⟩
  case hcont =>
    exact (hcont.mono hKsub).sub
      (continuous_collarSupersolution c r₀ dstar Lγ lam FB hγ).continuousOn
  case hbdd =>
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun p hp => ?_⟩
    have h1 := hM p (hKsub hp)
    have h2 := hGnn p hp
    show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ M
    linarith
  case hreg =>
    intro p hp
    exact (hreg p (hDsub hp)).sub (hGreg p hp)
  case hpsd =>
    intro p _
    exact posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _
  case hsub =>
    intro p hp
    have hr := hreg p (hDsub hp)
    have hG := hGreg p hp
    rw [viscousTransportedOperator_sub hr hG]
    have hpt : p.time ∈ Ioo t₁ t₂ := ⟨hα.trans_le hp.1.1, hp.1.2.1⟩
    have hm' :=
      (hdiff _ hpt).hasDerivAt.add_const c
    have hmnorm : vecEuclideanNorm (deriv γ p.time) ≤ Lγ :=
      vecEuclideanNorm_le_of_hasDerivAt_lipschitz hLγ (hdiff _ hpt).hasDerivAt hγL
    have hκlam : collarKappa Lγ lam * lam = 1 + Lγ := div_mul_cancel₀ _ hlam.ne'
    have hBlam : lam • (1 : Mat n) ≤ B p.time p.position p.velocity := (hB _ _ _).1
    have hLcb := viscousTransportedOperator_collarBarrier_nonpos (b := b) ε hκ hlam.le hκlam r₀
      hm' hmnorm (hSpos p hp) hBlam
    have e : viscousTransportedOperator B b ε (collarSupersolution c r₀ dstar Lγ lam FB γ) p =
        FB / barrierW (collarKappa Lγ lam) dstar *
          viscousTransportedOperator B b ε
            (collarBarrier (collarKappa Lγ lam) r₀ (fun t => γ t + c)) p :=
      viscousTransportedOperator_const_mul _
        (isSliceRegularAt_collarBarrier (collarKappa Lγ lam) r₀ (hmdiff p hp) (hSpos p hp))
    have hLG : viscousTransportedOperator B b ε
        (collarSupersolution c r₀ dstar Lγ lam FB γ) p ≤ 0 := by
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos hc0 hLcb
    have := hop p (hDsub hp)
    linarith
  case hbdry =>
    intro p hpK hpD
    by_cases hact : p ∈ movingActiveSlab (euclideanBall c r₀) γ α t₂
    · have hS : centreSq c γ p = (r₀ - dstar) ^ 2 :=
        le_antisymm (not_lt.mp (fun h => hpD ⟨hact, h⟩)) hpK.2
      have h1 := collarSupersolution_inner (Lγ := Lγ) (lam := lam) (FB := FB) hdr hκ hd hS
      have h2 := hFBle p (hKsub hpK)
      show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0
      linarith
    · rcases mem_boundary_of_movingClosedSlab hΩo hpK.1 hact with h | h
      · have h1 := htop p ⟨⟨hα.le.trans hpK.1.1, hpK.1.2.1, hpK.1.2.2⟩, hpK.2⟩ h
        show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0
        linarith
      · have h1 := hlat p (hKsub hpK) h
        have h2 := hGnn p hpK
        show v p - collarSupersolution c r₀ dstar Lγ lam FB γ p ≤ 0
        linarith

/-- Collar comparison on the whole closed piece `[t₁, t₂]`. -/
theorem collar_piece {γ : ℝ → Vec n} (hγ : Continuous γ) {Lγ : ℝ} (hLγ : 0 ≤ Lγ)
    (hγL : ∀ s t, vecEuclideanNorm (γ s - γ t) ≤ Lγ * |s - t|)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hdiff : ∀ σ ∈ Ioo t₁ t₂, DifferentiableAt ℝ γ σ)
    {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : Vec n → Vec n}
    (hb : HasEuclideanLipschitzDrift Lb b) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {FB : ℝ} (hFB : 0 ≤ FB) {v : KineticPoint n → ℝ}
    (hbdd : ∃ M, ∀ p ∈ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂, v p ≤ M)
    (hcont : ContinuousOn v (movingClosedSlab (euclideanBall c r₀) γ t₁ t₂))
    (hreg : ∀ p ∈ movingActiveSlab (euclideanBall c r₀) γ t₁ t₂, IsSliceRegularAt v p)
    (hop : ∀ p ∈ movingActiveSlab (euclideanBall c r₀) γ t₁ t₂,
      0 ≤ viscousTransportedOperator B b ε v p)
    (hlat : ∀ p ∈ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂,
      p.position ∈ frontier (movingDomain (euclideanBall c r₀) γ p.time) → v p ≤ 0)
    (hFBle : ∀ p ∈ movingClosedSlab (euclideanBall c r₀) γ t₁ t₂, v p ≤ FB)
    (htop : ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, p.time = t₂ →
      v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p) :
    ∀ p ∈ collarClosed c r₀ dstar γ t₁ t₂, v p ≤ collarSupersolution c r₀ dstar Lγ lam FB γ p := by
  intro p hp
  have inset := fun α (hα : t₁ < α) => collar_piece_inset hd hdr hγ hLγ hγL hα hdiff hlam hB hb
    hε0 hε1 hFB hbdd hcont hreg hop hlat hFBle htop
  by_cases h2 : p.time = t₂
  · exact htop p hp h2
  by_cases h1 : t₁ < p.time
  · exact inset p.time h1 p ⟨⟨le_rfl, hp.1.2.1, hp.1.2.2⟩, hp.2⟩
  have hpt := le_antisymm (not_lt.mp h1) hp.1.1
  -- limit from later times along the translated curve
  let q : ℝ → KineticPoint n := fun α => ⟨α, p.position + γ α - γ t₁, p.velocity⟩
  have hqc : Continuous q :=
    KineticPoint.continuous_mk continuous_id ((continuous_const.add hγ).sub continuous_const)
      continuous_const
  have hq1 : q t₁ = p := by
    ext
    · exact hpt.symm
    · simp [q]
    · rfl
  have hqslab : ∀ᶠ α in 𝓝[>] t₁, q α ∈ collarClosed c r₀ dstar γ α t₂ := by
    filter_upwards [Ioo_mem_nhdsGT ht] with α hα
    refine ⟨⟨le_rfl, hα.2.le, ?_⟩, ?_⟩
    · rw [mem_closure_movingDomain_iff]
      have := mem_closure_movingDomain_iff.mp hp.1.2.2
      rw [hpt] at this
      have e : (p.position + γ α - γ t₁) - γ α = p.position - γ t₁ := by abel
      show (p.position + γ α - γ t₁) - γ α ∈ closure (euclideanBall c r₀)
      rw [e]
      exact this
    · have e : (q α).position - (γ (q α).time + c) = p.position - (γ p.time + c) := by
        show p.position + γ α - γ t₁ - (γ α + c) = _
        rw [hpt]
        abel
      have := hp.2
      show (r₀ - dstar) ^ 2 ≤ vecNormSq ((q α).position - (γ (q α).time + c))
      rw [e]
      exact this
  have hle : ∀ᶠ α in 𝓝[>] t₁, v (q α) ≤ collarSupersolution c r₀ dstar Lγ lam FB γ (q α) := by
    filter_upwards [Ioo_mem_nhdsGT ht, hqslab] with α hα hα'
    exact inset α hα.1 _ hα'
  have hpslab := hp.1
  have htend : Tendsto q (𝓝[>] t₁)
      (𝓝[movingClosedSlab (euclideanBall c r₀) γ t₁ t₂] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := (hqc.tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Ioi t₁))
      rwa [hq1] at this
    · filter_upwards [Ioo_mem_nhdsGT ht, hqslab] with α hα hα'
      exact ⟨hα.1.le, hα.2.le, hα'.1.2.2⟩
  have hv := (hcont p hpslab).tendsto.comp htend
  have hG : Tendsto (fun α => collarSupersolution c r₀ dstar Lγ lam FB γ (q α)) (𝓝[>] t₁)
      (𝓝 (collarSupersolution c r₀ dstar Lγ lam FB γ p)) := by
    have hGc := (continuous_collarSupersolution c r₀ dstar Lγ lam FB hγ).comp hqc
    have := (hGc.tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Ioi t₁))
    simp only [Function.comp_apply, hq1] at this
    exact this
  exact le_of_tendsto_of_tendsto hv hG hle

end

/-- Monotonicity of the closed moving slab in its time interval. -/
theorem movingClosedSlab_mono {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    movingClosedSlab Ω γ a' b' ⊆ movingClosedSlab Ω γ a b :=
  fun _ hp => ⟨ha.trans hp.1, hp.2.1.trans hb, hp.2.2⟩

/-- Monotonicity of the active moving slab in its time interval. -/
theorem movingActiveSlab_mono {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {a a' b b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    movingActiveSlab Ω γ a' b' ⊆ movingActiveSlab Ω γ a b :=
  fun _ hp => ⟨ha.trans hp.1, hp.2.1.trans_le hb, hp.2.2⟩

/-- In the collar, the terminal datum vanishes (the support of `F` is at distance at least
`2 d_*` from the terminal boundary). -/
theorem terminalDatum_eq_zero_of_collar {c : Vec n} {r₀ dstar : ℝ} (hd : 0 < dstar)
    (hdr : dstar < r₀) {γ : ℝ → Vec n} {τ : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hsupp : ∀ q ∈ tsupport (F : EvolutionAmbientState n → ℝ),
      2 * dstar ≤ r₀ - vecEuclideanNorm (q.1 - (γ τ + c)))
    {p : KineticPoint n} (hpt : p.time = τ) (hS : (r₀ - dstar) ^ 2 ≤ centreSq c γ p) :
    F (p.position, p.velocity) = 0 := by
  by_contra hne
  have hmem :=
    subset_tsupport _ (Function.mem_support.mpr hne)
  have h1 := hsupp _ hmem
  have h2 : r₀ - dstar ≤ vecEuclideanNorm (p.position - (γ τ + c)) := by
    unfold vecEuclideanNorm
    have h3 : (r₀ - dstar) ^ 2 ≤ vecNormSq (p.position - (γ τ + c)) := by
      rwa [← hpt]
    calc r₀ - dstar = Real.sqrt ((r₀ - dstar) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt h3
  simp only at h1
  linarith

/-- The profile `w` is strictly increasing. -/
theorem barrierW_strictMono {κ : ℝ} (hκ : 0 < κ) {s t : ℝ} (h : s < t) :
    barrierW κ s < barrierW κ t := by
  unfold barrierW
  have : Real.exp (-κ * t) < Real.exp (-κ * s) := Real.exp_lt_exp.mpr (by nlinarith)
  exact div_lt_div_of_pos_right (by linarith) hκ

/-- Order reflection for the profile `w`. -/
theorem le_of_barrierW_le {κ : ℝ} (hκ : 0 < κ) {s t : ℝ} (h : barrierW κ s ≤ barrierW κ t) :
    s ≤ t := by
  by_contra hst
  exact absurd (barrierW_strictMono hκ (not_le.mp hst)) (not_lt.mpr h)

/-- The `σ`-independent extension `F(y, z)` of a smooth terminal datum is slice regular. -/
theorem isSliceRegularAt_terminalDatum {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (p : KineticPoint n) :
    IsSliceRegularAt (fun q : KineticPoint n => F (q.position, q.velocity)) p := by
  have h2 :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  refine ⟨?_, ?_, ?_⟩
  · exact differentiableAt_const (F (p.position, p.velocity))
  · have : ContDiff ℝ 2 (fun y : Vec n => F (y, p.velocity)) :=
      h2.comp (contDiff_id.prodMk contDiff_const)
    exact this.contDiffAt
  · have : ContDiff ℝ 2 (fun z : Vec n => F (p.position, z)) :=
      h2.comp (contDiff_const.prodMk contDiff_id)
    exact this.contDiffAt

/-- Derivative of `x ↦ c x w` in the direction `v`, for a differentiable `c`. -/
theorem fderiv_clm_apply_const_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → E →L[ℝ] F} {x : E}
    (hc : DifferentiableAt ℝ c x) (w v : E) :
    fderiv ℝ (fun y => c y w) x v = fderiv ℝ c x v w := by
  have := (hc.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  rw [this]
  simp

/-- The Hessian of the restriction of `F` along an affine embedding with derivative `J`. -/
theorem sliceHessian_comp_embed {F : Vec n × Vec n → ℝ} (hF : ContDiff ℝ 2 F)
    {ι : Vec n → Vec n × Vec n} (hιc : ContDiff ℝ 2 ι)
    {J : Vec n →L[ℝ] Vec n × Vec n} (hι : ∀ x, HasFDerivAt ι J x)
    (x : Vec n) (i j : Fin n) :
    sliceHessian (fun x' => F (ι x')) x i j =
      fderiv ℝ (fderiv ℝ F) (ι x) (J (basisVec i)) (J (basisVec j)) := by
  have hg : ContDiffAt ℝ 2 (fun x' => F (ι x')) x := (hF.comp hιc).contDiffAt
  rw [sliceHessian_apply_eq_sndFDeriv hg]
  have hFd : ∀ w, DifferentiableAt ℝ F w := fun w => hF.differentiable (by norm_num) w
  have hfd : ∀ x', fderiv ℝ (fun x' => F (ι x')) x' = (fderiv ℝ F (ι x')).comp J := fun x' =>
    ((hFd (ι x')).hasFDerivAt.comp x' (hι x')).fderiv
  have hgd : DifferentiableAt ℝ (fderiv ℝ (fun x' => F (ι x'))) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := fderiv_clm_apply_const_eval hgd (basisVec j) (basisVec i)
  rw [← h1]
  have hfun : (fun y => fderiv ℝ (fun x' => F (ι x')) y (basisVec j)) =
      fun y => fderiv ℝ F (ι y) (J (basisVec j)) := by
    funext y
    rw [hfd y]
    rfl
  rw [hfun]
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F) (ι x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (ι x))
  have hh : HasFDerivAt (fun w => fderiv ℝ F w (J (basisVec j)))
      (fderiv ℝ (fun w => fderiv ℝ F w (J (basisVec j))) (ι x)) (ι x) :=
    (hF1.clm_apply (differentiableAt_const _)).hasFDerivAt
  have hcomp := hh.comp x (hι x)
  have := hcomp.fderiv
  rw [show (fun y => fderiv ℝ F (ι y) (J (basisVec j))) =
      (fun w => fderiv ℝ F w (J (basisVec j))) ∘ ι from rfl, this]
  simp
  rw [fderiv_clm_apply_const_eval hF1]

/-- Entries of a matrix with `0 ≤ A ≤ Λ I` are bounded by `Λ`. -/
theorem abs_apply_le_of_loewner {A : Mat n} {Lam : ℝ} (h0 : A.PosSemidef)
    (h1 : (Lam • (1 : Mat n) - A).PosSemidef) (i j : Fin n) : |A i j| ≤ Lam := by
  have hsymm : ∀ k l, A k l = A l k := fun k l => by
    simpa using (h0.isHermitian.apply l k)
  have hdiag : ∀ k, 0 ≤ A k k ∧ A k k ≤ Lam := by
    intro k
    have a0 := h0.dotProduct_mulVec_nonneg (basisVec k)
    have a1 := h1.dotProduct_mulVec_nonneg (basisVec k)
    simp [dotProduct, Matrix.mulVec, basisVec_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply] at a0 a1
    constructor <;> linarith
  have hpm : ∀ s : ℝ, 0 ≤ A i i + s ^ 2 * A j j + 2 * s * A i j := by
    intro s
    have h := h0.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j s)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add,
      add_dotProduct, single_dotProduct, Pi.smul_apply, Matrix.col_apply,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    rw [hsymm j i] at h
    nlinarith [h]
  have hii := hdiag i
  have hjj := hdiag j
  rw [abs_le]
  constructor
  · have := hpm 1
    nlinarith
  · have := hpm (-1)
    nlinarith

section
variable (i : Fin n)

/-- Coordinate basis vectors have sup-norm at most one. -/
theorem norm_basisVec_le : ‖(basisVec i : Vec n)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  rw [Real.norm_eq_abs, basisVec_apply]
  split_ifs <;> simp

/-- The embedded basis vector `(e_i, 0)` has norm at most one. -/
theorem norm_inl_basisVec_le :
    ‖((basisVec i : Vec n), (0 : Vec n))‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (norm_basisVec_le i) (by simp)

/-- The embedded basis vector `(0, e_i)` has norm at most one. -/
theorem norm_inr_basisVec_le :
    ‖((0 : Vec n), (basisVec i : Vec n))‖ ≤ 1 := by
  rw [Prod.norm_def]
  exact max_le (by simp) (norm_basisVec_le i)

end

/-- The derivative of the embedding `y ↦ (y, z)`. -/
theorem hasFDerivAt_embedLeft (z y : Vec n) :
    HasFDerivAt (fun y' : Vec n => (y', z))
      ((ContinuousLinearMap.id ℝ (Vec n)).prod (0 : Vec n →L[ℝ] Vec n)) y :=
  (hasFDerivAt_id y).prodMk (hasFDerivAt_const z y)

/-- The derivative of the embedding `z ↦ (y, z)`. -/
theorem hasFDerivAt_embedRight (y z : Vec n) :
    HasFDerivAt (fun z' : Vec n => (y, z'))
      ((0 : Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.id ℝ (Vec n))) z :=
  (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)

section
variable {F : Vec n × Vec n → ℝ} (hF : ContDiff ℝ 2 F) {K2 : ℝ} (hK2 : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K2) (y z : Vec n) (i j : Fin n)
include hF hK2

/-- Entries of the `y`-Hessian are bounded by the second derivative bound. -/
theorem abs_sliceHessian_position_le :
    |sliceHessian (fun y' => F (y', z)) y i j| ≤ K2 := by
  have hιc : ContDiff ℝ 2 (fun y' : Vec n => (y', z)) := contDiff_id.prodMk contDiff_const
  rw [sliceHessian_comp_embed hF hιc (fun x => hasFDerivAt_embedLeft z x) y i j]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  have h := (fderiv ℝ (fderiv ℝ F) (y, z)).le_opNorm₂
    ((basisVec i : Vec n), (0 : Vec n))
    ((basisVec j : Vec n), (0 : Vec n))
  rw [Real.norm_eq_abs] at h
  have h1 := norm_inl_basisVec_le i
  have h2 := norm_inl_basisVec_le j
  have h3 := hK2 (y, z)
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ F) (y, z)‖ := ContinuousLinearMap.opNorm_nonneg _
  have h5 : 0 ≤ K2 := h4.trans h3
  calc _ ≤ _ := h
    _ ≤ K2 * 1 * 1 := by
      gcongr
    _ = K2 := by ring

/-- Entries of the `z`-Hessian are bounded by the second derivative bound. -/
theorem abs_sliceHessian_velocity_le :
    |sliceHessian (fun z' => F (y, z')) z i j| ≤ K2 := by
  have hιc : ContDiff ℝ 2 (fun z' : Vec n => (y, z')) := contDiff_const.prodMk contDiff_id
  rw [sliceHessian_comp_embed hF hιc (fun x => hasFDerivAt_embedRight y x) z i j]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  have h := (fderiv ℝ (fderiv ℝ F) (y, z)).le_opNorm₂
    ((0 : Vec n), (basisVec i : Vec n))
    ((0 : Vec n), (basisVec j : Vec n))
  rw [Real.norm_eq_abs] at h
  have h1 := norm_inr_basisVec_le i
  have h2 := norm_inr_basisVec_le j
  have h3 := hK2 (y, z)
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ F) (y, z)‖ := ContinuousLinearMap.opNorm_nonneg _
  have h5 : 0 ≤ K2 := h4.trans h3
  calc _ ≤ _ := h
    _ ≤ K2 * 1 * 1 := by
      gcongr
    _ = K2 := by ring

end

section
variable {F : Vec n × Vec n → ℝ} (hF : ContDiff ℝ 1 F)
include hF

/-- The `z`-gradient is the partial Fréchet derivative. -/
theorem classicalGradient_velocity_eq (y z : Vec n) (j : Fin n) :
    classicalGradient (fun z' => F (y, z')) z j =
      fderiv ℝ F (y, z) ((0 : Vec n), (basisVec j : Vec n)) := by
  have hd : DifferentiableAt ℝ F (y, z) := hF.differentiable (by norm_num) _
  have h1 := (hd.hasFDerivAt.comp z (hasFDerivAt_embedRight y z)).fderiv
  rw [classicalGradient_apply]
  have e : fderiv ℝ (fun z' => F (y, z')) z = (fderiv ℝ F (y, z)).comp
      ((0 : Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.id ℝ (Vec n))) := h1
  rw [e, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply]

/-- The `z`-gradient is bounded by the first derivative bound. -/
theorem abs_classicalGradient_velocity_le {K1 : ℝ} (hK1 : ∀ x, ‖fderiv ℝ F x‖ ≤ K1)
    (y z : Vec n) (j : Fin n) :
    |classicalGradient (fun z' => F (y, z')) z j| ≤ K1 := by
  have hd : DifferentiableAt ℝ F (y, z) := hF.differentiable (by norm_num) _
  have h1 := (hd.hasFDerivAt.comp z (hasFDerivAt_embedRight y z)).fderiv
  rw [classicalGradient_apply]
  have e : fderiv ℝ (fun z' => F (y, z')) z = (fderiv ℝ F (y, z)).comp
      ((0 : Vec n →L[ℝ] Vec n).prod (ContinuousLinearMap.id ℝ (Vec n))) := h1
  rw [e, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    zero_apply]
  have h := (fderiv ℝ F (y, z)).le_opNorm ((0 : Vec n), (basisVec j : Vec n))
  rw [Real.norm_eq_abs] at h
  have h2 := norm_inr_basisVec_le j
  have h3 := hK1 (y, z)
  have h4 : 0 ≤ ‖fderiv ℝ F (y, z)‖ := ContinuousLinearMap.opNorm_nonneg _
  have h5 : 0 ≤ K1 := h4.trans h3
  calc _ ≤ _ := h
    _ ≤ K1 * 1 := by gcongr
    _ = K1 := by ring

end

/-- `M_F = sup_ε ‖L_ε F‖_∞` is finite for a smooth compactly supported `F`, for coefficients
with Loewner bounds and a Lipschitz drift. -/
theorem exists_terminalGenerator_bound {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hcs : HasCompactSupport (F : EvolutionAmbientState n → ℝ))
    {lam Lam : ℝ} (hlam : 0 < lam) {B : FullKineticCoefficient n}
    (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ} {b : Vec n → Vec n}
    (hb : HasEuclideanLipschitzDrift Lb b) :
    ∃ M : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ p : KineticPoint n,
      |viscousTransportedOperator B b ε (fun q => F (q.position, q.velocity)) p| ≤ M := by
  have hF2 :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hF1 :=
    hF.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨K1, hK1⟩ : ∃ K1, ∀ x, ‖fderiv ℝ (F : EvolutionAmbientState n → ℝ) x‖ ≤ K1 :=
    (hF.continuous_fderiv (by simp)).bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨K2, hK2⟩ : ∃ K2, ∀ x, ‖fderiv ℝ (fderiv ℝ (F : EvolutionAmbientState n → ℝ)) x‖ ≤ K2 :=
    ((hF.fderiv_right (m := 1) (by simp)).continuous_fderiv
      one_ne_zero).bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  have hK1nn := (ContinuousLinearMap.opNorm_nonneg _).trans (hK1 0)
  have hK2nn := (ContinuousLinearMap.opNorm_nonneg _).trans (hK2 0)
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.exists_norm_le
  set R' := max R 0 with hR'
  have hR'nn : 0 ≤ R' := le_max_right _ _
  set b0 := vecEuclideanNorm (b 0) with hb0
  set Bb := b0 + |Lb| * (Real.sqrt n * R') with hBb
  have hb0nn : 0 ≤ b0 := vecEuclideanNorm_nonneg _
  have hBbnn : 0 ≤ Bb := by positivity
  refine ⟨(n : ℝ) ^ 2 * |Lam| * K2 + n * Bb * K1 + n * K2, fun ε hε0 hε1 p => ?_⟩
  set Fe : KineticPoint n → ℝ := fun q => F (q.position, q.velocity) with hFe
  have htime : kineticTimeDerivative Fe p = 0 := by
    unfold kineticTimeDerivative
    simp [hFe]
  have hApsd : (B p.time p.position p.velocity).PosSemidef :=
    posSemidef_of_hasEverywhereLoewnerBounds hlam.le hB _ _ _
  have hAup : (Lam • (1 : Mat n) - B p.time p.position p.velocity).PosSemidef :=
    Matrix.le_iff.mp (hB _ _ _).2
  have hAent : ∀ i j, |B p.time p.position p.velocity i j| ≤ |Lam| := fun i j =>
    (abs_apply_le_of_loewner hApsd hAup i j).trans (le_abs_self _)
  have hH : ∀ i j, |diffusedHessian Fe p i j| ≤ K2 := by
    intro i j
    rw [diffusedHessian_eq_sliceHessian]
    exact abs_sliceHessian_position_le hF2 hK2 _ _ i j
  have hHz : ∀ i j, |kineticVelocityHessian Fe p i j| ≤ K2 := by
    intro i j
    rw [kineticVelocityHessian_eq_sliceHessian]
    exact abs_sliceHessian_velocity_le hF2 hK2 _ _ i j
  have hc2 : |matrixContraction (B p.time p.position p.velocity) (diffusedHessian Fe p)| ≤
      (n : ℝ) ^ 2 * |Lam| * K2 := by
    unfold matrixContraction
    calc |∑ i, ∑ j, B p.time p.position p.velocity i j * diffusedHessian Fe p i j|
        ≤ ∑ i, |∑ j, B p.time p.position p.velocity i j * diffusedHessian Fe p i j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |Lam| * K2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
          rw [abs_mul]
          exact mul_le_mul (hAent i j) (hH i j) (abs_nonneg _) (abs_nonneg _)
      _ = (n : ℝ) ^ 2 * |Lam| * K2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hlap : |∑ i, kineticVelocityHessian Fe p i i| ≤ n * K2 := by
    calc |∑ i, kineticVelocityHessian Fe p i i| ≤ ∑ i, |kineticVelocityHessian Fe p i i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, K2 := Finset.sum_le_sum (fun i _ => hHz i i)
      _ = n * K2 := by simp
  have hdrift : |vecDot (b p.position) (kineticVelocityGradient Fe p)| ≤ n * Bb * K1 := by
    have hg : ∀ j, |kineticVelocityGradient Fe p j| ≤ K1 := fun j =>
      abs_classicalGradient_velocity_le hF1 hK1 _ _ j
    by_cases hmem : (p.position, p.velocity) ∈ tsupport (F : EvolutionAmbientState n → ℝ)
    · have hy : ‖p.position‖ ≤ R' := (norm_fst_le _).trans ((hR _ hmem).trans (le_max_left _ _))
      have hyE :=
        (vecEuclideanNorm_le_sqrt_natCast_mul_norm _).trans
          (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
      have hbj : ∀ j, |b p.position j| ≤ Bb := by
        intro j
        calc |b p.position j| ≤ vecEuclideanNorm (b p.position) :=
              abs_apply_le_vecEuclideanNorm _ _
          _ ≤ b0 + |Lb| * vecEuclideanNorm p.position :=
              vecEuclideanNorm_le_of_lipschitz hb _
          _ ≤ Bb := by
              rw [hBb]
              have := mul_le_mul_of_nonneg_left hyE (abs_nonneg Lb)
              linarith
      unfold vecDot
      calc |∑ j, b p.position j * kineticVelocityGradient Fe p j|
          ≤ ∑ j, |b p.position j * kineticVelocityGradient Fe p j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, Bb * K1 := Finset.sum_le_sum (fun j _ => by
            rw [abs_mul]
            exact mul_le_mul (hbj j) (hg j) (abs_nonneg _) hBbnn)
        _ = n * Bb * K1 := by simp; ring
    · have hz : fderiv ℝ (F : EvolutionAmbientState n → ℝ) (p.position, p.velocity) = 0 := by
        by_contra hne
        exact hmem (support_fderiv_subset ℝ (Function.mem_support.mpr hne))
      have hg0 : ∀ j, kineticVelocityGradient Fe p j = 0 := by
        intro j
        show classicalGradient (fun z' => F (p.position, z')) p.velocity j = 0
        rw [classicalGradient_velocity_eq hF1, hz]
        simp
      unfold vecDot
      simp only [hg0, mul_zero, Finset.sum_const_zero, abs_zero]
      positivity
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply, htime]
  simp only [fullKineticCoefficientAt_apply, zero_add]
  have h1 := abs_le.mp hc2
  have h2 := abs_le.mp hdrift
  have h3 := abs_le.mp hlap
  have h4 : |ε * ∑ i, kineticVelocityHessian Fe p i i| ≤ n * K2 := by
    rw [abs_mul, abs_of_nonneg hε0]
    have : (0 : ℝ) ≤ n * K2 := by positivity
    calc ε * |∑ i, kineticVelocityHessian Fe p i i| ≤ 1 * (n * K2) :=
          mul_le_mul hε1 hlap (abs_nonneg _) zero_le_one
      _ = n * K2 := one_mul _
  have h5 := abs_le.mp h4
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]

end HypoellipticAleksandrov.KineticAleksandrov
