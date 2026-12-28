import GS.Topo
open Set Metric Filter Topology Complex
namespace GS
variable {A W W₂ Y V₂ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] {S : Set A} {x : A}

/-- directions detected by a linear map are detected near a point of strict differentiability -/
theorem lin_inj {F : W → A} {T : W →L[ℝ] A} (hF : HasStrictFDerivAt F T 0) (t : Y →L[ℝ] W) (L : A →L[ℝ] Y) (h : ∀ v, L (T (t v)) = v) :
    ∀ᶠ p : Y × W in 𝓝 0, ∀ c ≥ (0:ℝ), L (F (t p.1 + p.2)) - L (F p.2) + c • p.1 = 0 → p.1 = 0 := by
  have g : Tendsto (fun p : Y × W => (t p.1 + p.2, p.2)) (𝓝 0) (𝓝 (0, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have g := (L.isBigO_comp _ _).trans_isLittleO ((hF.isLittleO.comp_tendsto g).trans_isBigO (.congr_left (t.isBigO_comp Prod.fst _) fun p => (add_sub_cancel_right (t p.1) p.2).symm))
  filter_upwards [g.def (c := 1/2) (by norm_num)] with p hp c hc e
  have e2 : L (F (t p.1 + p.2) - F p.2 - T (t p.1 + p.2 - p.2)) = -((1 + c) • p.1) := by
    rw [map_sub, map_sub, eq_neg_of_add_eq_zero_left e, add_sub_cancel_right, h]
    module
  change ‖L (F (t p.1 + p.2) - F p.2 - T (t p.1 + p.2 - p.2))‖ ≤ _ at hp
  rw [e2, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)] at hp
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg p.1])

theorem key {F : W × W₂ → A} {T : W × W₂ →L[ℝ] A} (hF : HasStrictFDerivAt F T 0) (hc : Continuous F) (F0 : F 0 = x) {σ : V₂ → W₂} (hσ : Continuous σ) (σ0 : σ 0 = 0)
    (hS : ∀ w ν, F (w, σ ν) ∈ S) (ρ : A →ₗ[ℝ] Y) (hs : ∀ M, ∃ w, ρ (T (w, 0)) = ρ M) (E1 : ∀ ν, ρ (F (0, σ ν)) = ρ x) {P : A → V₂} (hP : Continuous P)
    (E2 : ∀ᶠ ν in 𝓝 0, ∀ c ≥ (0:ℝ), P (F (0, σ ν)) + c • ν = 0 → ν = 0) (h1 : ∀ᶠ M in 𝓝[S] x, ρ M = ρ x → P M = 0 → M = x) (hE : EuclideanAtSubset S x) {U : Set (W × W₂)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ M in 𝓝[S] x, ∃ w ν, (w, σ ν) ∈ U ∧ F (w, σ ν) = M ∧ (ρ M = ρ x → w = 0) := by
  let ρ' := ρ.rangeRestrict.toContinuousLinearMap
  obtain ⟨t, ht⟩ : ∃ t : LinearMap.range ρ →ₗ[ℝ] W, (ρ.rangeRestrict ∘ₗ T.toLinearMap ∘ₗ .inl ℝ W W₂) ∘ₗ t = .id := by
    refine LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.2 ?_)
    rintro ⟨_, M, rfl⟩
    obtain ⟨w, h⟩ := hs M
    exact ⟨w, Subtype.ext h⟩
  let t' := t.toContinuousLinearMap
  have hs : Continuous fun p : LinearMap.range ρ × V₂ => (t' p.1, σ p.2) := by fun_prop
  have h0 : (t' (0 : LinearMap.range ρ × V₂).1, σ (0 : LinearMap.range ρ × V₂).2) = 0 := Prod.ext (map_zero t') σ0
  have star : ∀ᶠ p : LinearMap.range ρ × V₂ in 𝓝 0, ∀ c ≥ (0:ℝ), ρ' (F (t' p.1, σ p.2)) - ρ' x + c • p.1 = 0 → p.1 = 0 := by
    have g : Tendsto (fun p : LinearMap.range ρ × V₂ => (p.1, ((0 : W), σ p.2))) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp [σ0])
    filter_upwards [g.eventually (lin_inj hF (.inl ℝ W W₂ ∘L t') ρ' fun v => congr($ht v))] with p hp c hc e
    exact hp c hc (by simpa [show ρ' (F (0, σ p.2)) = ρ' x from Subtype.ext (E1 _)] using e)
  have k := singular (S := S) (s := fun p : LinearMap.range ρ × V₂ => F (t' p.1, σ p.2)) (ρ := fun M => (ρ' M - ρ' x, P M)) (hc.comp hs) (by fun_prop) (fun p => hS _ _) (by rw [h0, F0])
    (h1.mono fun M h h' => h (congrArg Subtype.val (sub_eq_zero.1 (congrArg Prod.fst h'))) (congrArg Prod.snd h')) ?_ hE
  · filter_upwards [k (image_mem_map ((hs.tendsto' _ _ h0).eventually hU |>.and star))]
    rintro _ ⟨p, ⟨h2, h3⟩, rfl⟩
    exact ⟨_, _, h2, rfl, fun h => (congrArg t' (h3 0 le_rfl (by rw [zero_smul, add_zero, sub_eq_zero]; exact Subtype.ext h))).trans (map_zero t')⟩
  · filter_upwards [star, (continuous_snd.tendsto (0 : LinearMap.range ρ × V₂)).eventually E2] with p h2 h3 c hc h
    have a := h2 c hc (congrArg Prod.fst h)
    have h := congrArg Prod.snd h
    refine Prod.ext a (h3 c hc ?_)
    simpa [a] using h

theorem sec_pol (ν : ℂ) : ∃ (z : ℂ) (t : Fin 2 → ℝ), ‖z‖ = 1 ∧ z ^ 2 * ‖ν‖ = ν ∧ sec ν = z • ofReal ∘ t := by
  let z := exp ((arg ν / 2 : ℝ) * I)
  have h1 : ‖z‖ = 1 := norm_exp_ofReal_mul_I _
  have h2 : z ^ 2 * ‖ν‖ = ν := by
    rw [← Complex.exp_nat_mul, mul_comm]
    convert norm_mul_exp_arg_mul_I ν using 3
    push_cast; ring
  have h3 : z * (starRingEnd ℂ) z = 1 := by simp [mul_conj, normSq_eq_norm_sq, h1]
  have h4 := add_conj z
  have h5 := sub_conj z
  push_cast at h4 h5
  refine ⟨z, ![2 * ‖ν‖ * z.re, 2 * ‖ν‖ * z.im], h1, h2, funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp [sec]
    linear_combination -h2 + ‖ν‖ * z * h4 - ‖ν‖ * h3
  · simp [sec]
    linear_combination I * h2 - I * ‖ν‖ * z * h5 - I * ‖ν‖ * h3 - 2 * ‖ν‖ * z * z.im * I_sq

theorem quad {F : W × (Fin 2 → ℂ) → A} {T : W × (Fin 2 → ℂ) →L[ℝ] A} (hF : HasStrictFDerivAt F T 0) (hc : Continuous F) (F0 : F 0 = x)
    (hS : ∀ w (z : ℂ) (t : Fin 2 → ℝ), ‖z‖ = 1 → F (w, z • ofReal ∘ t) ∈ S) (ρ : A →ₗ[ℝ] Y) (hs : ∀ M, ∃ w, ρ (T (w, 0)) = ρ M) (E1 : ∀ (z : ℂ) (t : Fin 2 → ℝ), ‖z‖ = 1 → ρ (F (0, z • ofReal ∘ t)) = ρ x)
    {P : A → ℂ} (hP : Continuous P) (E2 : ∀ (z : ℂ) (t : Fin 2 → ℝ), ‖z‖ = 1 → ∃ r ≥ (0:ℝ), P (F (0, z • ofReal ∘ t)) = z ^ 2 * r) (h1 : ∀ᶠ M in 𝓝[S] x, ρ M = ρ x → P M = 0 → M = x)
    (L : A →ₗ[ℝ] Fin 2 → ℂ) (hL : ∀ w, L (T (0, w)) = w) : ¬EuclideanAtSubset S x := by
  intro hE
  have sc : Continuous sec := continuous_pi (Fin.forall_fin_two.2 ⟨by simp [sec]; fun_prop, by simp [sec]; fun_prop⟩)
  have s0 : sec 0 = 0 := by ext i; fin_cases i <;> simp [sec]
  have J : ∀ᶠ p : (Fin 2 → ℂ) × (Fin 2 → ℂ) in 𝓝 (0, 0), F (0, p.1) = F (0, p.2) → p.1 = p.2 := by
    have g : Tendsto (fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => (p.1 - p.2, ((0 : W), p.2))) (𝓝 (0, 0)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [g.eventually (lin_inj hF (.inr ℝ W _) L.toContinuousLinearMap hL)] with p hp e
    exact sub_eq_zero.1 (hp 0 le_rfl (by simp [e]))
  have ht {f : ℂ → Fin 2 → ℂ} (hf : Continuous f) (h0 : f 0 = 0) (h : ∀ ν, ∃ (z : ℂ) (t : Fin 2 → ℝ), ‖z‖ = 1 ∧ f ν = z • ofReal ∘ t) : Tendsto (fun ν => F (0, f ν)) (𝓝 0) (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (by fun_prop) _ _ (by rw [h0, ← F0]; rfl), .of_forall fun ν => by obtain ⟨z, t, hz, h⟩ := h ν; exact h ▸ hS 0 z t hz⟩
  have s1 ν : ∃ (z : ℂ) (t : Fin 2 → ℝ), ‖z‖ = 1 ∧ sec ν = z • ofReal ∘ t := let ⟨z, t, hz, _, h⟩ := sec_pol ν; ⟨z, t, hz, h⟩
  have E2' : ∀ᶠ ν in 𝓝 0, ∀ c ≥ (0:ℝ), P (F (0, sec ν)) + c • ν = 0 → ν = 0 := by
    filter_upwards [(ht sc s0 s1).eventually h1, (Continuous.tendsto' (sc.prodMk continuous_const) 0 (0, 0) (by rw [s0])).eventually J] with ν a b c hc h
    obtain ⟨z, t, hz, h2, h3⟩ := sec_pol ν
    obtain ⟨r, hr, h4⟩ := E2 z t hz
    rw [← h3] at h4
    have h5 : z ^ 2 * ((r + c * ‖ν‖ : ℝ) : ℂ) = 0 := by
      rw [h4, real_smul] at h
      push_cast
      linear_combination h + c * h2
    have h5 := (mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)))
    norm_cast at h5
    have h5 : r = 0 := by linarith [mul_nonneg hc (norm_nonneg ν)]
    have h6 := b ((a (h3 ▸ E1 z t hz) (by rw [h4, h5]; simp)).trans F0.symm)
    have a0 := congr($h6 0)
    have a1 := congr($h6 1)
    simp [sec] at a0 a1
    linear_combination (a0 - a1) / 2
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 J
  have K := key hF hc F0 sc s0 (fun w ν => by obtain ⟨z, t, hz, -, h⟩ := sec_pol ν; exact h ▸ hS w z t hz) ρ hs (fun ν => by obtain ⟨z, t, hz, -, h⟩ := sec_pol ν; exact h ▸ E1 z t hz) hP E2' h1 hE
    ((continuous_snd.tendsto (0 : W × (Fin 2 → ℂ))).eventually hU)
  let f (ν : ℂ) : Fin 2 → ℂ := ![0, ‖ν‖]
  have fc : Continuous f := continuous_pi (Fin.forall_fin_two.2 ⟨by simp [f]; fun_prop, by simp [f]; fun_prop⟩)
  have f0 : f 0 = 0 := by simp [f]
  have f1 ν : f ν = (1 : ℂ) • ofReal ∘ ![0, ‖ν‖] := by ext i; fin_cases i <;> simp [f]
  obtain ⟨ν, ⟨⟨w, μ, hU', h, h'⟩, hV'⟩, h0⟩ := ((((ht fc f0 fun ν => ⟨1, _, by simp, f1 ν⟩).eventually K).and ((fc.tendsto' _ _ f0).eventually hV)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  cases h' (f1 ν ▸ E1 _ _ (by simp))
  have h6 := hUV (Set.mk_mem_prod hU' hV') h
  have a0 := congr(($h6 0).im)
  have a1 := congr(($h6 1).re)
  simp [sec, f] at a0 a1
  exact h0 (norm_eq_zero.1 (a1.symm.trans a0))
end GS
