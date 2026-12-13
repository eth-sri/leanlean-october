module

public import RequestProject.BallZarnescu
public import RequestProject.Rellich
public import RequestProject.Approximation
public import RequestProject.WeakCompact
public import RequestProject.BiLipschitz
public import RequestProject.BZCoef
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

@[expose] public section

open scoped ComplexConjugate
open MeasureTheory Filter Topology

noncomputable section

namespace PolyaNeumann

private abbrev μΩ (Ω : Set ℂ) := volume.restrict Ω
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

private def coefSesq (M : Mat2) (ξ η : Fin 2 → ℂ) : ℂ :=
  ∑ i, ∑ k, (M i k : ℂ) * inner ℂ (ξ i) (η k)

private def gradForm (Ω : Set ℂ) (M : ℂ → Mat2) (g : Fin 2 → L2 Ω) : ℝ :=
  (∫ w in Ω, coefSesq (M w) (fun i => (g i : ℂ → ℂ) w) (fun i => (g i : ℂ → ℂ) w)).re

private lemma integral_norm_sq_eq {μ : Measure ℂ} (u : Lp ℂ 2 μ) :
    ∫ w, ‖(u : ℂ → ℂ) w‖ ^ 2 ∂μ = ‖u‖ ^ 2 := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) u u)
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner u u)] at h
  simp_rw [inner_self_eq_norm_sq] at h
  exact h.symm

private lemma integrable_coefSesq {Ω : Set ℂ} {M : ℂ → Mat2} {C : ℝ}
    (hMm : ∀ i k, AEStronglyMeasurable (fun w => M w i k) (μΩ Ω))
    (hMb : ∀ᵐ w ∂(μΩ Ω), ∀ i k, |M w i k| ≤ C) (g h : Fin 2 → L2 Ω) :
    Integrable (fun w => coefSesq (M w) (fun i => (g i : ℂ → ℂ) w) (fun i => (h i : ℂ → ℂ) w))
      (μΩ Ω) :=
  integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ =>
    (L2.integrable_inner (g i) (h k)).bdd_mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hMm i k))
      (hMb.mono fun _ hw => by simpa [Complex.norm_real] using hw i k)

private def gradSesq {Ω : Set ℂ} {M : ℂ → Mat2} {C : ℝ}
    (hMm : ∀ i k, AEStronglyMeasurable (fun w => M w i k) (μΩ Ω))
    (hMb : ∀ᵐ w ∂(μΩ Ω), ∀ i k, |M w i k| ≤ C) :
    (Fin 2 → L2 Ω) →ₗ⋆[ℂ] (Fin 2 → L2 Ω) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g h => ∫ w in Ω, coefSesq (M w) (fun i => (g i : ℂ → ℂ) w) (fun i => (h i : ℂ → ℂ) w))
    (fun g₁ g₂ h => by
      rw [← integral_add (integrable_coefSesq hMm hMb _ _) (integrable_coefSesq hMm hMb _ _)]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_add (g₁ i) (g₂ i)] with w hw
      simp only [coefSesq, Pi.add_apply, hw, inner_add_left, mul_add, Finset.sum_add_distrib])
    (fun c g h => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_smul c (g i)] with w hw
      simp only [coefSesq, hw, Pi.smul_apply, inner_smul_left, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring)
    (fun g h₁ h₂ => by
      rw [← integral_add (integrable_coefSesq hMm hMb _ _) (integrable_coefSesq hMm hMb _ _)]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_add (h₁ i) (h₂ i)] with w hw
      simp only [coefSesq, Pi.add_apply, hw, inner_add_right, mul_add, Finset.sum_add_distrib])
    (fun c g h => by
      rw [smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_smul c (h i)] with w hw
      simp only [coefSesq, hw, Pi.smul_apply, inner_smul_right, Finset.mul_sum, RingHom.id_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring)

private lemma bzChainRule_of_bilip {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ ≃ₜ ℂ} {K : NNReal} (hK : 0 < K)
    (hf : LipschitzOnWith K f Ω) (hg : LipschitzOnWith K f.symm (f '' Ω))
    (v : L2 (f '' Ω)) (u : L2 Ω) (hu : (u : ℂ → ℂ) =ᵐ[μΩ Ω] fun x => (v : ℂ → ℂ) (f x)) :
    (v ∈ H1 (f '' Ω) ↔ u ∈ H1 Ω) ∧ ∀ g : Fin 2 → L2 Ω, IsWeakGradient Ω u g →
      neumannEnergy (f '' Ω) v = ENNReal.ofReal (gradForm Ω (fun w => bzCoef (fderiv ℝ f w)) g) := by
  have hΩ' := f.isOpenMap Ω hΩ
  have hback : u ∈ H1 Ω → v ∈ H1 (f '' Ω) := fun ⟨g, hg'⟩ => by
    have hv : (v : ℂ → ℂ) =ᵐ[μΩ (f '' Ω)] fun y => (u : ℂ → ℂ) (f.symm y) :=
      ((quasiMeasurePreserving_symm_restrict hf).ae_eq hu).mono fun y hy => by simpa using hy.symm
    exact (exists_isWeakGradient_comp_bilip (f := f.symm) (Ω := f '' Ω)
      (f.symm_image_image Ω) hΩ' hK hg (by simpa using hf) hg' hv).imp fun _ h => h.1
  refine ⟨⟨fun ⟨G, hG⟩ => (exists_isWeakGradient_comp_bilip rfl hΩ hK hf hg hG hu).imp fun _ h => h.1,
    hback⟩, fun g hgu => ?_⟩
  obtain ⟨G, hG⟩ := hback ⟨g, hgu⟩
  obtain ⟨g', hg', hg'eq⟩ := exists_isWeakGradient_comp_bilip rfl hΩ hK hf hg hG hu
  obtain rfl := hgu.unique hΩ hg'
  rw [neumannEnergy_eq_of_isWeakGradient hΩ' hG]
  have hpt : ∀ᵐ w ∂(μΩ Ω),
      coefSesq (bzCoef (fderiv ℝ f w)) (fun i => (g i : ℂ → ℂ) w) (fun i => (g i : ℂ → ℂ) w) =
        |(fderiv ℝ f w).det| • ∑ j, inner ℂ ((G j : ℂ → ℂ) (f w)) ((G j : ℂ → ℂ) (f w)) := by
    filter_upwards [ae_inv_sq_le_abs_det hΩ hf hg, ae_all_iff.2 hg'eq] with w hw hgw
    have hdet : (fderiv ℝ f w).det ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by have := hK; positivity) hw)
    simp only [coefSesq, hgw, chainGrad, sesq_bzCoef_chain _ hdet, inner_self_eq_norm_sq_to_K,
      Complex.real_smul]
    push_cast; rfl
  have hform : gradForm Ω (fun w => bzCoef (fderiv ℝ f w)) g = ∑ j, ‖G j‖ ^ 2 := by
    rw [gradForm, integral_congr_ae hpt, ← integral_image_bilip hΩ hf
      (fun y => ∑ j, inner ℂ ((G j : ℂ → ℂ) y) ((G j : ℂ → ℂ) y)),
      integral_finset_sum _ (fun j _ => L2.integrable_inner (G j) (G j)), Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← L2.inner_def, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
  rw [hform, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]; rfl

private lemma weak_lsc_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℕ → H} {y : H} (hx : ∀ z, Tendsto (fun n => inner ℂ z (x n)) atTop (𝓝 (inner ℂ z y)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ‖y‖ ^ 2 - ε ≤ ‖x n‖ ^ 2 := by
  have h := (Complex.continuous_re.tendsto _).comp (hx y)
  rw [show (inner ℂ y y : ℂ).re = ‖y‖ ^ 2 by rw [inner_self_eq_norm_sq_to_K]; norm_cast] at h
  filter_upwards [h.eventually (lt_mem_nhds (by linarith : ‖y‖ ^ 2 - ε / 2 < ‖y‖ ^ 2))] with n hn
  simp only [Function.comp_apply] at hn
  have h1 := re_inner_le_norm (𝕜 := ℂ) y (x n)
  have : (inner ℂ y (x n)).re = RCLike.re (inner ℂ y (x n)) := rfl
  nlinarith [sq_nonneg (‖y‖ - ‖x n‖)]

private lemma exists_common_subseq {ι : Type*} [Fintype ι] (P : ι → (ℕ → ℕ) → Prop)
    (hmono : ∀ i (θ θ' : ℕ → ℕ), P i θ → StrictMono θ' → P i (θ ∘ θ'))
    (hex : ∀ i (θ : ℕ → ℕ), StrictMono θ → ∃ θ' : ℕ → ℕ, StrictMono θ' ∧ P i (θ ∘ θ')) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ i, P i θ := by
  classical
  suffices h : ∀ s : Finset ι, ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ i ∈ s, P i θ by
    obtain ⟨θ, hθ, hP⟩ := h Finset.univ; exact ⟨θ, hθ, fun i => hP i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a s _ ih =>
    obtain ⟨θ, hθ, hP⟩ := ih
    obtain ⟨θ', hθ', hP'⟩ := hex a θ hθ
    exact ⟨θ ∘ θ', hθ.comp hθ', fun i hi => (Finset.mem_insert.mp hi).elim
      (fun h => h ▸ hP') (fun hi => hmono i θ θ' (hP i hi) hθ')⟩

private lemma tendsto_weighted_inner {Ω : Set ℂ} (ρ : ℕ → ℂ → ℝ) (C : ℝ)
    (hm : ∀ n, AEStronglyMeasurable (ρ n) (μΩ Ω))
    (hb₀ : ∀ n, ∀ᵐ w ∂(μΩ Ω), |ρ n w| ≤ C)
    (ht : ∀ᵐ w ∂(μΩ Ω), Tendsto (fun n => ρ n w) atTop (𝓝 1))
    {x y : ℕ → L2 Ω} {X Y : L2 Ω} (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y)) :
    Tendsto (fun n => ∫ w in Ω, (ρ n w : ℂ) * inner ℂ ((x n : ℂ → ℂ) w) ((y n : ℂ → ℂ) w))
      atTop (𝓝 (inner ℂ X Y)) := by
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hb : ∀ n, ∀ᵐ w ∂(μΩ Ω), |ρ n w| ≤ C' := fun n => (hb₀ n).mono fun _ h => h.trans (le_max_left _ _)
  have hE : Tendsto (fun n => ∫ w in Ω, (ρ n w : ℂ) * inner ℂ ((X : ℂ → ℂ) w) ((Y : ℂ → ℂ) w))
      atTop (𝓝 (inner ℂ X Y)) := by
    rw [L2.inner_def]
    refine tendsto_integral_of_dominated_convergence
      (fun w => C' * ‖inner ℂ ((X : ℂ → ℂ) w) ((Y : ℂ → ℂ) w)‖)
      (fun n => (integrable_weight_inner (hm n) (hb n) _ _).aestronglyMeasurable)
      ((L2.integrable_inner _ _).norm.const_mul C')
      (fun n => (hb n).mono fun _ hw => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hw (norm_nonneg _))
      (ht.mono fun _ hw => by simpa using ((Complex.continuous_ofReal.tendsto 1).comp hw).mul_const _)
  have hnm : ∀ u v : L2 Ω, Integrable (fun w => ‖(u : ℂ → ℂ) w‖ * ‖(v : ℂ → ℂ) w‖) (μΩ Ω) ∧
      ∫ w in Ω, ‖(u : ℂ → ℂ) w‖ * ‖(v : ℂ → ℂ) w‖ ≤ ‖u‖ * ‖v‖ := fun u v =>
    ⟨(Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm, by
      have h := integral_mul_norm_le_Lp_mul_Lq (μ := μΩ Ω) (f := (u : ℂ → ℂ)) (g := (v : ℂ → ℂ))
        Real.HolderConjugate.two_two (by simpa using Lp.memLp u) (by simpa using Lp.memLp v)
      simp_rw [Real.rpow_two, integral_norm_sq_eq, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (norm_nonneg _)] at h
      exact h⟩
  have hD : Tendsto (fun n => C' * (‖x n - X‖ * ‖y n‖ + ‖X‖ * ‖y n - Y‖)) atTop (𝓝 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hx).mul hy.norm).add
      ((tendsto_const_nhds (x := ‖X‖)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hy))).const_mul C'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa using hD.add (tendsto_iff_norm_sub_tendsto_zero.mp hE))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ w in Ω, (ρ n w : ℂ) * inner ℂ ((X : ℂ → ℂ) w) ((Y : ℂ → ℂ) w)) _).trans
    (add_le_add_left ?_ _)
  rw [← integral_sub (integrable_weight_inner (hm n) (hb n) _ _)
    (integrable_weight_inner (hm n) (hb n) _ _)]
  refine (norm_integral_le_of_norm_le (((hnm (x n - X) (y n)).1.add (hnm X (y n - Y)).1).const_mul C') ?_).trans ?_
  · filter_upwards [hb n, Lp.coeFn_sub (x n) X, Lp.coeFn_sub (y n) Y] with w hw h1 h2
    simp only [Pi.add_apply, h1, h2, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.sub_apply]
    refine mul_le_mul hw ?_ (norm_nonneg _) hC'
    have e : inner ℂ ((x n : ℂ → ℂ) w) ((y n : ℂ → ℂ) w) - inner ℂ ((X : ℂ → ℂ) w) ((Y : ℂ → ℂ) w) =
        inner ℂ ((x n : ℂ → ℂ) w - (X : ℂ → ℂ) w) ((y n : ℂ → ℂ) w) +
        inner ℂ ((X : ℂ → ℂ) w) ((y n : ℂ → ℂ) w - (Y : ℂ → ℂ) w) := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (hnm _ _).1 (hnm _ _).1]
    exact mul_le_mul_of_nonneg_left (add_le_add (hnm _ _).2 (hnm _ _).2) hC'

theorem exists_pullbackForms {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (A : BallZarnescuApprox Ω) :
    ∃ formQ : ℕ → L2 Ω → ℝ,
      (∀ (j n : ℕ) (S : Submodule ℂ (L2 Ω)), Module.finrank ℂ S = j + 1 →
        (S : Set (L2 Ω)) ⊆ H1 Ω → neumannEigenvalue (A.map n '' Ω) j ≤
          ⨆ (u : L2 Ω) (_ : u ∈ S) (_ : ‖u‖ = 1), ENNReal.ofReal (formQ n u /
            weightedMass Ω (fun w => |(fderiv ℝ (A.map n) w).det|) u)) ∧
      (∀ S : Submodule ℂ (L2 Ω), FiniteDimensional ℂ S → (S : Set (L2 Ω)) ⊆ H1 Ω →
        TendstoUniformlyOn formQ (fun u => (neumannEnergy Ω u).toReal) atTop
          ((S : Set (L2 Ω)) ∩ Metric.sphere 0 1)) ∧
      (∀ (j : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∀ lam : ENNReal, lam < ⊤ →
        Tendsto (fun n => neumannEigenvalue (A.map (φ n) '' Ω) j) atTop (𝓝 lam) →
        ∃ u : Fin (j + 1) → L2 Ω, Orthonormal ℂ u ∧ ∀ a : Fin (j + 1) → ℂ,
          neumannEnergy Ω (∑ r, a r • u r) ≤ lam * ENNReal.ofReal (∑ r, ‖a r‖ ^ 2)) := by
  classical
  have hΩ : IsOpen Ω := hL.1.1
  set K : NNReal := max A.lip 1
  have hK : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK' : (0 : ℝ) < K := hK
  have hf : ∀ n, LipschitzOnWith K (A.map n) Ω := fun n =>
    lipschitzOnWith_weaken ((A.lipschitz n).mono subset_closure) (le_max_left _ _)
  have hg : ∀ n, LipschitzOnWith K (A.map n).symm (A.map n '' Ω) := fun n =>
    lipschitzOnWith_weaken ((A.lipschitz_symm n).mono subset_closure) (le_max_left _ _)
  have hnorm : ∀ n, ∀ w ∈ Ω, ‖fderiv ℝ (A.map n) w‖ ≤ K := fun n w hw =>
    norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hw) (hf n)
  set coef : ℕ → ℂ → Mat2 := fun n w => bzCoef (fderiv ℝ (A.map n) w)
  set bound : ℝ := 2 * (K : ℝ) ^ 2 * (K : ℝ) ^ 2
  set ellip : ℝ := min bound⁻¹ ((K : ℝ) ^ 2)⁻¹
  have hellip : 0 < ellip := lt_min (by positivity) (by positivity)
  have hcm : ∀ n i k, AEStronglyMeasurable (fun w => coef n w i k) (μΩ Ω) := fun n i k =>
    ((measurable_bzCoef i k).comp (measurable_fderiv ℝ _)).aestronglyMeasurable
  have hcb : ∀ n, ∀ᵐ w ∂(μΩ Ω), ∀ i k, |coef n w i k| ≤ bound := fun n => by
    filter_upwards [ae_inv_sq_le_abs_det hΩ (hf n) (hg n), ae_restrict_mem hΩ.measurableSet]
      with w hw hwΩ i k
    calc |bzCoef (fderiv ℝ (A.map n) w) i k|
        ≤ 2 * ‖fderiv ℝ (A.map n) w‖ ^ 2 / |(fderiv ℝ (A.map n) w).det| := abs_bzCoef_le _ i k
      _ ≤ 2 * (K : ℝ) ^ 2 / ((K : ℝ) ^ 2)⁻¹ := by gcongr; exact hnorm n w hwΩ
      _ = bound := by dsimp [bound]; field_simp
  have hce : ∀ n, ∀ᵐ w ∂(μΩ Ω), ∀ ξ : Fin 2 → ℂ,
      ellip * ∑ i, ‖ξ i‖ ^ 2 ≤ (coefSesq (coef n w) ξ ξ).re := fun n => by
    filter_upwards [ae_inv_sq_le_abs_det hΩ (hf n) (hg n), ae_restrict_mem hΩ.measurableSet]
      with w hw hwΩ ξ
    set T := fderiv ℝ (A.map n) w
    have hT : T.det ≠ 0 := abs_pos.mp ((by positivity : (0 : ℝ) < ((K : ℝ) ^ 2)⁻¹).trans_le hw)
    have hTK : ‖T‖ ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm n w hwΩ) 2
    have hsum : 0 ≤ ∑ i, ‖ξ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ((K : ℝ) ^ 2)⁻¹ * ∑ i, ‖ξ i‖ ^ 2 ≤ 2 * (K : ℝ) ^ 2 * (coefSesq (bzCoef T) ξ ξ).re :=
      (mul_le_mul_of_nonneg_right hw hsum).trans ((bzCoef_ellip T hT ξ).trans (by
        have := re_sesq_bzCoef_nonneg T ξ; dsimp only [coefSesq] at this ⊢; gcongr))
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hsum).trans ?_
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < bound)]
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) ^ 2)] at h1
    dsimp [bound]; nlinarith
  have hc1 : ∀ n, ∀ w ∈ Ω, w ∉ A.collar n → coef n w = 1 := fun n w _ hwc => by
    have hev : (A.map n : ℂ → ℂ) =ᶠ[𝓝 w] id :=
      Filter.eventually_of_mem ((A.collar_closed n).isOpen_compl.mem_nhds hwc) fun x hx => A.eq_self n x hx
    show bzCoef (fderiv ℝ (A.map n) w) = 1
    rw [hev.fderiv_eq, fderiv_id]; exact bzCoef_id
  set ρ : ℕ → ℂ → ℝ := fun n w => |(fderiv ℝ (A.map n) w).det|
  have hρm : ∀ n, AEStronglyMeasurable (ρ n) (μΩ Ω) := fun n =>
    ((continuous_abs.comp ContinuousLinearMap.continuous_det).measurable.comp
      (measurable_fderiv ℝ _)).aestronglyMeasurable
  have hρb : ∀ n, ∀ᵐ w ∂(μΩ Ω), |ρ n w| ≤ (A.lip : ℝ) ^ 2 := fun n =>
    ae_restrict_of_forall_mem hΩ.measurableSet fun w hw => by
      simpa [ρ] using abs_det_fderiv_le hΩ ((A.lipschitz n).mono subset_closure) hw
  have hρge : ∀ n, ∀ᵐ w ∂(μΩ Ω), ellip ≤ ρ n w := fun n =>
    (ae_inv_sq_le_abs_det hΩ (hf n) (hg n)).mono fun _ hw => (min_le_right _ _).trans hw
  have hρt : ∀ {ψ : ℕ → ℕ}, Tendsto ψ atTop atTop →
      ∀ᵐ w ∂(μΩ Ω), Tendsto (fun n => ρ (ψ n) w) atTop (𝓝 1) := fun {ψ} hψ =>
    ae_restrict_of_forall_mem hΩ.measurableSet fun w hw => tendsto_const_nhds.congr' <| by
      filter_upwards [hψ.eventually (A.collar_shrink w hw)] with n hn
      have hloc : (A.map (ψ n) : ℂ → ℂ) =ᶠ[𝓝 w] id :=
        Filter.mem_of_superset ((A.collar_closed _).isOpen_compl.mem_nhds hn) fun x hx => A.eq_self _ x hx
      symm
      rw [show ρ (ψ n) w = |(fderiv ℝ (A.map (ψ n)) w).det| from rfl, hloc.fderiv_eq, fderiv_id,
        ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id, abs_one]
  set pull : ∀ n, L2 (A.map n '' Ω) ≃ₗ[ℂ] L2 Ω := fun n => bilipPull hΩ hK (hf n) (hg n)
  have hpull_inner : ∀ n v w, inner ℂ v w =
      ∫ x in Ω, (ρ n x : ℂ) * inner ℂ ((pull n v : ℂ → ℂ) x) ((pull n w : ℂ → ℂ) x) :=
    fun n v w => inner_eq_integral_bilipPull hΩ hK (hf n) (hg n) v w
  have hchain : ∀ n v, (v ∈ H1 (A.map n '' Ω) ↔ pull n v ∈ H1 Ω) ∧
      ∀ g : Fin 2 → L2 Ω, IsWeakGradient Ω (pull n v) g →
        neumannEnergy (A.map n '' Ω) v = ENNReal.ofReal (gradForm Ω (coef n) g) :=
    fun n v => bzChainRule_of_bilip hΩ hK (hf n) (hg n) v _ (bilipPull_ae hΩ hK (hf n) (hg n) v)
  set formQ : ℕ → L2 Ω → ℝ := fun n u => if h : u ∈ H1 Ω then gradForm Ω (coef n) h.choose else 0
  have hformQ_eq : ∀ n {u : L2 Ω} {g : Fin 2 → L2 Ω}, IsWeakGradient Ω u g →
      formQ n u = gradForm Ω (coef n) g := fun n {u g} hg' => by
    have h : u ∈ H1 Ω := ⟨g, hg'⟩
    simp only [formQ, dif_pos h, h.choose_spec.unique hΩ hg']
  refine ⟨formQ, ?_, ?_, ?_⟩
  · -- Lemma 10.10: min-max
    intro j n S hS hSH
    set e := (pull n).symm
    have hS' : Module.finrank ℂ (S.map (e : L2 Ω →ₗ[ℂ] L2 (A.map n '' Ω))) = j + 1 := by
      rw [LinearEquiv.finrank_map_eq, hS]
    unfold neumannEigenvalue
    refine (iInf₂_le (S.map (e : L2 Ω →ₗ[ℂ] L2 (A.map n '' Ω))) hS').trans
      (iSup₂_le fun v hv => iSup_le fun hv0 => ?_)
    obtain ⟨u, huS, rfl⟩ := Submodule.mem_map.mp hv
    have hpu : pull n (e u) = u := LinearEquiv.apply_symm_apply _ _
    obtain ⟨g, hgu⟩ := hSH huS
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr fun h => hv0 (by simp [h])
    set c : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
    have hc : ‖c‖ = ‖u‖⁻¹ := by simp [c, abs_of_pos (inv_pos.mpr hnu)]
    have hcu : ‖c • u‖ = 1 := by rw [norm_smul, hc, inv_mul_cancel₀ hnu.ne']
    refine le_trans ?_ (le_iSup₂_of_le (c • u) (S.smul_mem c huS) (le_iSup_of_le hcu le_rfl))
    have hwm : weightedMass Ω (ρ n) u = ‖e u‖ ^ 2 := by
      have h := congrArg RCLike.re (hpull_inner n (e u) (e u))
      rw [inner_self_eq_norm_sq, hpu, ← integral_re (integrable_weight_inner (hρm n) (hρb n) _ _)] at h
      rw [h, weightedMass]
      exact integral_congr_ae (Eventually.of_forall fun w => by
        simp only; rw [RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq])
    have hgm : gradForm Ω (coef n) (c • g) = ‖c‖ ^ 2 * gradForm Ω (coef n) g := by
      change (gradSesq (hcm n) (hcb n) (c • g) (c • g)).re = _
      simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
      rw [← mul_assoc, Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]; rfl
    have hwm_s : weightedMass Ω (ρ n) (c • u) = ‖c‖ ^ 2 * weightedMass Ω (ρ n) u := by
      rw [weightedMass, weightedMass, ← integral_const_mul]
      exact integral_congr_ae ((Lp.coeFn_smul c u).mono fun w hw => by
        simp only [hw, Pi.smul_apply, smul_eq_mul, norm_mul]; ring)
    have hq : formQ n (c • u) / weightedMass Ω (ρ n) (c • u) = gradForm Ω (coef n) g / ‖e u‖ ^ 2 := by
      rw [hformQ_eq n (hgu.smul c), hgm, hwm_s, hwm, mul_div_mul_left _ _ (by rw [hc]; positivity)]
    have hev : 0 < ‖e u‖ := norm_pos_iff.mpr hv0
    rw [hq, ENNReal.ofReal_div_of_pos (by positivity), ← (hchain n (e u)).2 g (hpu.symm ▸ hgu),
      rayleigh, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, enorm_eq_nnnorm]
    exact le_rfl
  · -- Lemma 10.11: uniform convergence of formQ
    intro S hS hSH
    have hev : ∀ᵐ w ∂(μΩ Ω), ∀ᶠ n in atTop, coef n w = 1 :=
      ae_restrict_of_forall_mem hΩ.measurableSet fun w hw =>
        (A.collar_shrink w hw).mono fun n hn => hc1 n w hw hn
    have h1m : ∀ i k, AEStronglyMeasurable (fun _ : ℂ => (1 : Mat2) i k) (μΩ Ω) :=
      fun _ _ => aestronglyMeasurable_const
    have h1b : ∀ᵐ w ∂(μΩ Ω), ∀ i k, |(1 : Mat2) i k| ≤ 1 :=
      Eventually.of_forall fun _ i k => by simp only [Matrix.one_apply]; split_ifs <;> simp
    let G : S →ₗ[ℂ] (Fin 2 → L2 Ω) :=
      { toFun := fun u => (hSH u.2).choose
        map_add' := fun u v => (hSH (u + v).2).choose_spec.unique hΩ
          (by simpa using (hSH u.2).choose_spec.add (hSH v.2).choose_spec)
        map_smul' := fun c u => (hSH (c • u).2).choose_spec.unique hΩ
          (by simpa using (hSH u.2).choose_spec.smul c) }
    set Bn : ℕ → S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ := fun n => ((gradSesq (hcm n) (hcb n)).comp G).compl₂ G
    set B : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ := ((gradSesq h1m h1b).comp G).compl₂ G
    set b := Module.finBasis ℂ S
    have hentries : ∀ r s, Tendsto (fun n => Bn n (b r) (b s)) atTop (𝓝 (B (b r) (b s))) := fun r s => by
      set C' := max bound 0
      refine tendsto_integral_of_dominated_convergence
        (fun w => C' * ∑ i, ∑ k, ‖inner ℂ ((G (b r) i : ℂ → ℂ) w) ((G (b s) k : ℂ → ℂ) w)‖)
        (fun n => (integrable_coefSesq (hcm n) (hcb n) _ _).aestronglyMeasurable)
        ((integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ =>
          (L2.integrable_inner _ _).norm).const_mul C')
        (fun n => (hcb n).mono fun w hw => by
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ => ?_)).trans (by simp_rw [Finset.mul_sum]; rfl))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((hw i k).trans (le_max_left _ _)) (norm_nonneg _))
        (hev.mono fun _ hw => tendsto_const_nhds.congr' (hw.mono fun _ hn => by simp [hn]))
    have hU := Complex.uniformContinuous_re.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_sesq_of_basis b Bn B hentries (K := {u : S | ‖u‖ = 1})
        ((Metric.isBounded_closedBall (x := (0 : S)) (r := 1)).subset fun u hu => by
          rw [Set.mem_ofPred_eq] at hu; simp [hu]))
    intro t ht
    filter_upwards [hU t ht] with n hn u ⟨huS, hu1⟩
    have hgu : IsWeakGradient Ω u (G ⟨u, huS⟩) := (hSH huS).choose_spec
    have eq1 : formQ n u = (Bn n ⟨u, huS⟩ ⟨u, huS⟩).re := hformQ_eq n hgu
    have eq2 : (neumannEnergy Ω u).toReal = (B ⟨u, huS⟩ ⟨u, huS⟩).re := by
      rw [neumannEnergy_eq_of_isWeakGradient hΩ hgu, ENNReal.toReal_sum fun _ _ => by simp]
      simp only [ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm]
      change _ = (∫ w in Ω, coefSesq 1 _ _).re
      simp only [coefSesq, Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one,
        Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [integral_finset_sum _ fun i _ => L2.integrable_inner _ _, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← L2.inner_def, norm_sq_eq_re_inner (𝕜 := ℂ)]; rfl
    rw [eq1, eq2]
    exact hn ⟨u, huS⟩ (by simpa using hu1)
  · -- Lemma 10.13: compactness of almost-minimizers
    intro j φ hφ lam hlam h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (Iio_mem_nhds hlam))
    set ψ : ℕ → ℕ := fun n => φ (n + N)
    have hψ : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)
    set bseq : ℕ → ℝ := fun n => (neumannEigenvalue (A.map (ψ n) '' Ω) j).toReal + 1 / ((n : ℝ) + 1)
    have hbB : Tendsto bseq atTop (𝓝 lam.toReal) := by
      have := ((ENNReal.tendsto_toReal hlam.ne).comp
        (h.comp (tendsto_add_atTop_nat N))).add tendsto_one_div_add_atTop_nhds_zero_nat
      rwa [add_zero] at this
    have ham : ∀ n, ∃ (u : Fin (j + 1) → L2 Ω) (G : Fin (j + 1) → Fin 2 → L2 Ω),
        (∀ r, IsWeakGradient Ω (u r) (G r)) ∧
        (∀ r s, ∫ w in Ω, (ρ (ψ n) w : ℂ) * inner ℂ ((u r : ℂ → ℂ) w) ((u s : ℂ → ℂ) w) =
          if r = s then 1 else 0) ∧
        ∀ a : Fin (j + 1) → ℂ, gradForm Ω (coef (ψ n)) (∑ r, a r • G r) ≤
          bseq n * ∑ r, ‖a r‖ ^ 2 := fun n => by
      have hμ : neumannEigenvalue (A.map (ψ n) '' Ω) j ≠ ⊤ := (hN (n + N) (Nat.le_add_left N n)).ne
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨S, hS⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hμ (ENNReal.ofReal_pos.mpr hε).ne')
      obtain ⟨hSj, hsup⟩ := iInf_lt_iff.mp hS
      have := Module.finite_of_finrank_eq_succ hSj
      set ob := (stdOrthonormalBasis ℂ S).reindex (finCongr hSj)
      have hon : Orthonormal ℂ (fun r => (ob r : L2 (A.map (ψ n) '' Ω))) :=
        orthonormal_iff_ite.mpr fun r s => orthonormal_iff_ite.mp ob.orthonormal r s
      have hE : ∀ a : Fin (j + 1) → ℂ, neumannEnergy (A.map (ψ n) '' Ω) (∑ r, a r • (ob r : L2 _)) ≤
          ENNReal.ofReal (bseq n * ∑ r, ‖a r‖ ^ 2) := fun a => by
        set v := ∑ r, a r • (ob r : L2 (A.map (ψ n) '' Ω))
        by_cases hv : v = 0
        · rw [hv]; exact (iInf₂_le 0 isWeakGradient_zero).trans (by simp)
        · have hn : ‖v‖ ^ 2 = ∑ r, ‖a r‖ ^ 2 := by
            rw [@norm_sq_eq_re_inner ℂ, hon.inner_sum]; simp only [Complex.conj_mul', map_sum]
            exact Finset.sum_congr rfl fun _ _ => by norm_cast
          have hr := (le_iSup₂_of_le v (S.sum_mem fun r _ => S.smul_mem _ (ob r).2)
            (le_iSup (fun _ : v ≠ 0 => rayleigh _ v) hv)).trans hsup.le
          rw [rayleigh, ENNReal.div_le_iff (by simpa using hv) (by simp),
            show (‖v‖₊ : ENNReal) ^ 2 = ENNReal.ofReal (∑ r, ‖a r‖ ^ 2) by
              rw [← hn, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, enorm_eq_nnnorm]] at hr
          exact hr.trans_eq (by
            dsimp [bseq]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le,
              ENNReal.ofReal_toReal hμ]; rfl)
      have hH : ∀ r, pull (ψ n) (ob r : L2 _) ∈ H1 Ω := fun r =>
        (hchain (ψ n) _).1.mp (mem_H1_of_neumannEnergy_ne_top <| ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| by
          have := hE (Pi.single r 1)
          simpa only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] using this)
      choose G hG using hH
      refine ⟨fun r => pull (ψ n) (ob r : L2 _), G, hG,
        fun r s => (orthonormal_iff_ite.mp hon r s ▸ (hpull_inner (ψ n) _ _).symm), fun a => ?_⟩
      have hgrad : IsWeakGradient Ω (pull (ψ n) (∑ r, a r • (ob r : L2 _))) (∑ r, a r • G r) := by
        rw [map_sum]; simp_rw [map_smul]; exact IsWeakGradient.sum _ _ _ fun r _ => (hG r).smul (a r)
      have h' := hE a
      rw [(hchain (ψ n) _).2 _ hgrad] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h'
    choose u G hG horth hq using ham
    obtain ⟨Bm, hBm⟩ := hbB.bddAbove_range
    have hub : ∀ n r, ‖u n r‖ ≤ Real.sqrt (1 / ellip) := fun n r => by
      have hm1 : weightedMass Ω (ρ (ψ n)) (u n r) = 1 := by
        have e : ∫ w in Ω, (ρ (ψ n) w : ℂ) * inner ℂ ((u n r : ℂ → ℂ) w) ((u n r : ℂ → ℂ) w) =
            ((weightedMass Ω (ρ (ψ n)) (u n r) : ℝ) : ℂ) := by
          rw [weightedMass, ← integral_complex_ofReal]
          exact integral_congr_ae (Eventually.of_forall fun _ => by
            simp only; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
        have := horth n r r; rw [e, if_pos rfl] at this; exact_mod_cast this
      have hint : Integrable (fun w => ‖(u n r : ℂ → ℂ) w‖ ^ 2) (μΩ Ω) :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      have h1 : ellip * ‖u n r‖ ^ 2 ≤ 1 := by
        rw [← hm1, ← integral_norm_sq_eq, ← integral_const_mul, weightedMass]
        exact integral_mono_ae (hint.const_mul ellip)
          (hint.bdd_mul (hρm _) ((hρb _).mono fun _ hw => by simpa [Real.norm_eq_abs] using hw))
          ((hρge _).mono fun _ hw => mul_le_mul_of_nonneg_right hw (sq_nonneg _))
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hellip).mpr (by nlinarith))
    have hGb : ∀ n r i, ‖G n r i‖ ≤ Real.sqrt (Bm / ellip) := fun n r i => by
      have h1 : gradForm Ω (coef (ψ n)) (G n r) ≤ Bm := by
        have := (hq n (Pi.single r 1)).trans (mul_le_mul_of_nonneg_right (hBm ⟨n, rfl⟩)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have e1 : ∑ s, (Pi.single r (1 : ℂ) : Fin (j + 1) → ℂ) s • G n s = G n r := by
          rw [Finset.sum_eq_single r (fun _ _ h => by simp [h]) (by simp)]; simp
        have e2 : ∑ s, ‖(Pi.single r (1 : ℂ) : Fin (j + 1) → ℂ) s‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single r (fun _ _ h => by simp [h]) (by simp)]; simp
        rwa [e1, e2, mul_one] at this
      have hint : ∀ k, Integrable (fun w => ‖(G n r k : ℂ → ℂ) w‖ ^ 2) (μΩ Ω) := fun k =>
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      have h2 : ellip * ∑ k, ‖G n r k‖ ^ 2 ≤ gradForm Ω (coef (ψ n)) (G n r) := by
        rw [show ellip * ∑ k, ‖G n r k‖ ^ 2 = ∫ w in Ω, ellip * ∑ k, ‖(G n r k : ℂ → ℂ) w‖ ^ 2 by
          rw [integral_const_mul, integral_finset_sum _ fun k _ => hint k]; simp_rw [integral_norm_sq_eq]]
        exact (integral_mono_ae ((integrable_finset_sum _ fun k _ => hint k).const_mul ellip)
          (integrable_coefSesq (hcm _) (hcb _) _ _).re ((hce _).mono fun _ hw => hw _)).trans_eq
          (integral_re (integrable_coefSesq (hcm _) (hcb _) _ _))
      have h3 : ‖G n r i‖ ^ 2 ≤ ∑ k, ‖G n r k‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ‖G n r k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hellip).mpr (by nlinarith))
    set R := max (Real.sqrt (1 / ellip)) (Real.sqrt (Bm / ellip))
    let Pr : Fin (j + 1) ⊕ (Fin (j + 1) × Fin 2) → (ℕ → ℕ) → Prop := fun k θ =>
      Sum.elim (fun r => ∃ V, Tendsto (fun n => u (θ n) r) atTop (𝓝 V))
        (fun ri => ∃ V, ∀ z, Tendsto (fun n => inner ℂ z (G (θ n) ri.1 ri.2)) atTop (𝓝 (inner ℂ z V))) k
    obtain ⟨θ, hθ, hP⟩ := exists_common_subseq Pr
      (fun k θ θ' hk hθ' => match k with
        | .inl _ => hk.imp fun _ hV => hV.comp hθ'.tendsto_atTop
        | .inr _ => hk.imp fun _ hV z => (hV z).comp hθ'.tendsto_atTop)
      (fun k θ _ => match k with
        | .inl r => rellich_compact hb hL (fun n => u (θ n) r) (fun n => G (θ n) r)
            (fun n => hG (θ n) r) R (fun n => (hub _ r).trans (le_max_left _ _))
            (fun n i => (hGb _ r i).trans (le_max_right _ _))
        | .inr ri => exists_weak_subseq (fun n => G (θ n) ri.1 ri.2) R
            (fun n => (hGb _ _ _).trans (le_max_right _ _)))
    choose U hU using fun r => hP (Sum.inl r)
    choose Γ hΓ using fun ri : Fin (j + 1) × Fin 2 => hP (Sum.inr ri)
    have hψθ : Tendsto (fun n => ψ (θ n)) atTop atTop := hψ.comp hθ.tendsto_atTop
    have hUG : ∀ r, IsWeakGradient Ω (U r) (fun i => Γ (r, i)) := fun r φ hφ i => by
      have hmem : ∀ ψ : ℂ → ℂ, Continuous ψ → HasCompactSupport ψ →
          MemLp (fun w => conj (ψ w)) 2 (μΩ Ω) := fun ψ hc hs =>
        ((Complex.continuous_conj.comp hc).memLp_of_hasCompactSupport
          (hs.comp_left (map_zero _))).restrict Ω
      have key : ∀ (ψ : ℂ → ℂ) (hψm : MemLp (fun w => conj (ψ w)) 2 (μΩ Ω)) (H : L2 Ω),
          ∫ w in Ω, H w * ψ w = inner ℂ (hψm.toLp _) H := fun ψ hψm H => by
        rw [L2.inner_def]
        exact integral_congr_ae (hψm.coeFn_toLp.mono fun _ hw => by simp [hw, RCLike.inner_apply])
      have h1 := tendsto_integral_mul (hmem _
        ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hφ.2.1.fderiv ℝ).comp_left (g := fun T : ℂ →L[ℝ] ℂ => T (coordDir i)) rfl)) (hU r)
      have h2 : Tendsto (fun n => -∫ w in Ω, G (θ n) r i w * φ w) atTop
          (𝓝 (-∫ w in Ω, Γ (r, i) w * φ w)) := by
        simp_rw [key φ (hmem _ hφ.1.continuous hφ.2.1)]; exact (hΓ (r, i) _).neg
      exact tendsto_nhds_unique h1 (h2.congr fun n => (hG (θ n) r φ hφ i).symm)
    refine ⟨U, orthonormal_iff_ite.mpr fun r s => tendsto_nhds_unique
      (tendsto_weighted_inner (fun n => ρ (ψ (θ n))) ((A.lip : ℝ) ^ 2)
        (fun n => hρm _) (fun n => hρb _) (hρt hψθ) (hU r) (hU s))
      (by simp_rw [horth]; exact tendsto_const_nhds), fun a => ?_⟩
    set Γa : Fin 2 → L2 Ω := ∑ r, a r • (fun i => Γ (r, i))
    have hV : IsWeakGradient Ω (∑ r, a r • U r) Γa :=
      IsWeakGradient.sum _ _ _ fun r _ => (hUG r).smul (a r)
    have hw : ∀ i z, Tendsto (fun n => inner ℂ z ((∑ r, a r • G (θ n) r) i)) atTop
        (𝓝 (inner ℂ z (Γa i))) := fun i z => by
      simp only [Γa, Finset.sum_apply, Pi.smul_apply, inner_sum, inner_smul_right]
      exact tendsto_finset_sum _ fun r _ => (hΓ (r, i) z).const_mul (a r)
    set cF : ℕ → Set ℂ := fun M => ⋂ m ∈ Set.Ici M, (A.collar m)ᶜ
    have hcFm : ∀ M, MeasurableSet (cF M) := fun M =>
      MeasurableSet.biInter (Set.to_countable _) fun m _ => (A.collar_closed m).measurableSet.compl
    have hlsc : ∑ i, ‖Γa i‖ ^ 2 ≤ lam.toReal * ∑ r, ‖a r‖ ^ 2 := by
      have hF : ∀ M, ∑ i, ∫ w in cF M, ‖(Γa i : ℂ → ℂ) w‖ ^ 2 ∂(μΩ Ω) ≤
          lam.toReal * ∑ r, ‖a r‖ ^ 2 := fun M => le_of_forall_pos_le_add fun ε hε => by
        have hwlsc : ∀ i, ∀ᶠ n in atTop,
            ∫ w in cF M, ‖(Γa i : ℂ → ℂ) w‖ ^ 2 ∂(μΩ Ω) - ε / 2 ≤
              ∫ w in cF M, ‖((∑ r, a r • G (θ n) r) i : ℂ → ℂ) w‖ ^ 2 ∂(μΩ Ω) := fun i => by
          set T := LpToLpRestrictCLM ℂ ℂ ℂ (μΩ Ω) 2 (cF M)
          have hT : ∀ v : L2 Ω, ∫ w in cF M, ‖(v : ℂ → ℂ) w‖ ^ 2 ∂(μΩ Ω) = ‖T v‖ ^ 2 := fun v => by
            rw [← integral_norm_sq_eq (T v)]
            exact integral_congr_ae ((LpToLpRestrictCLM_coeFn ℂ (cF M) v).mono fun _ h => by simp only; rw [h])
          simp_rw [hT]
          refine weak_lsc_norm_sq (fun z => ?_) (by positivity)
          simp_rw [← ContinuousLinearMap.adjoint_inner_left]; exact hw i _
        have h3 : ∀ᶠ n in atTop,
            ∑ i, ∫ w in cF M, ‖(Γa i : ℂ → ℂ) w‖ ^ 2 ∂(μΩ Ω) - ε ≤
              bseq (θ n) * ∑ r, ‖a r‖ ^ 2 := by
          filter_upwards [hwlsc 0, hwlsc 1, hψθ.eventually_ge_atTop M] with n hn0 hn1 hn2
          have hint : ∀ i, Integrable (fun w => ‖((∑ r, a r • G (θ n) r) i : ℂ → ℂ) w‖ ^ 2) (μΩ Ω) :=
            fun i => (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
          have hres : ∑ i, ∫ w in cF M, ‖((∑ r, a r • G (θ n) r) i : ℂ → ℂ) w‖ ^ 2 ∂(μΩ Ω) ≤
              gradForm Ω (coef (ψ (θ n))) (∑ r, a r • G (θ n) r) := by
            rw [← integral_finset_sum _ fun i _ => (hint i).integrableOn, ← integral_indicator (hcFm M), gradForm]
            refine (integral_mono_ae ((integrable_finset_sum _ fun i _ => hint i).indicator (hcFm M))
              (integrable_coefSesq (hcm _) (hcb _) _ _).re ?_).trans_eq
              (integral_re (integrable_coefSesq (hcm _) (hcb _) _ _))
            filter_upwards [hce (ψ (θ n)), ae_restrict_mem hΩ.measurableSet] with w hw' hwΩ
            by_cases hwF : w ∈ cF M
            · rw [Set.indicator_of_mem hwF, hc1 _ w hwΩ ((Set.mem_iInter.mp (Set.mem_iInter.mp hwF _)) hn2)]
              simp only [coefSesq, Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_one,
                Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
                ↓reduceIte, map_sum]
              exact le_of_eq (Finset.sum_congr rfl fun _ _ => (inner_self_eq_norm_sq _).symm)
            · rw [Set.indicator_of_notMem hwF]
              exact (mul_nonneg hellip.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hw' _)
          simp only [Fin.sum_univ_two] at hres ⊢
          linarith [hq (θ n) a]
        linarith [ge_of_tendsto ((hbB.comp hθ.tendsto_atTop).mul_const _) h3]
      refine le_of_tendsto' (tendsto_finset_sum (x := Filter.atTop) _ fun i _ => ?_) hF
      rw [← integral_norm_sq_eq]
      have hmono : Monotone cF := fun _ _ hle _ hw => by
        simp only [cF, Set.mem_iInter] at hw ⊢; exact fun m hm => hw m (hle.trans hm)
      have hlim := tendsto_setIntegral_of_monotone (μ := μΩ Ω) hcFm hmono
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp (Γa i))).integrableOn
      have hU : Ω ⊆ ⋃ M, cF M := fun w hw => by
        obtain ⟨M, hM⟩ := eventually_atTop.mp (A.collar_shrink w hw)
        exact Set.mem_iUnion.mpr ⟨M, by simpa [cF] using hM⟩
      rwa [Measure.restrict_restrict (MeasurableSet.iUnion hcFm),
        Set.inter_eq_self_of_subset_right hU] at hlim
    refine (iInf₂_le Γa hV).trans ((le_of_eq ?_).trans
      ((ENNReal.ofReal_le_ofReal hlsc).trans (le_of_eq ?_)))
    · rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, enorm_eq_nnnorm]
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlam.ne]

end PolyaNeumann

end
