module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Compact
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Mathlib.Tactic

/-!
# Fredholm alternative, finite-rank completion (Lemma 7.2) and the fixed complement (Lemma 7.3)

The paper invokes the Fredholm alternative for operators of the form identity plus compact
(External theorem on compact operators). Mathlib does not contain it, so it is proved here from
the Riesz lemma, for an operator `I + C` with `C` compact on a Banach space over `ℝ` or `ℂ`:

* `finiteDimensional_ker_one_add`: `ker (I + C)` is finite-dimensional;
* `injective_iff_surjective_one_add`: `I + C` is injective iff it is surjective
  (both directions via the Riesz chain argument on `ran (I+C)^n` and `ker (I+C)^n`);
* `exists_complement_range_one_add`: there is a subspace of dimension `dim ker (I + C)` meeting
  `ran (I + C)` only in `0` (the half of "index zero" used in the paper).

With these:

* `finite_rank_completion` / `finite_rank_completion_isUnit` (**Lemma 7.2**): on a Hilbert space
  `H = H₀ ⊕ H₀ᗮ`, if `A = I + C` is injective on `H₀`, there is a finite-rank `F : H₀ᗮ → H` with
  `A + F Π₁` invertible;
* `finite_rank_completion_basis` (**Lemma 7.2**, second sentence): given Hilbert bases of `H` and
  `H₀ᗮ`, `F` can be taken as `∑_r ⟪u_r, ·⟫ v_r` with finite basis combinations `u_r`, `v_r`;
* `exists_fixed_complement` (**Lemma 7.3**, abstract form): for a norm-continuous family
  `Ĵ_E : H₀ → H` with `Ĵ_{E₀}` injective and `Ĵ_{E₀} Π₀ + Π₁ − I` compact, there is a fixed
  `R = inclusion + finite rank` such that `𝔅_E = Ĵ_E Π₀ + R Π₁` is invertible near `E₀`, with
  norm-continuous inverse; `exists_fixed_complement_basis` gives `R` with finite basis input and
  output vectors.

In the paper `H₀ = 𝓗_{≤0}`, `H₀ᗮ = 𝓗_+` and `Ĵ_E` is the normalized conormal transmutation; its
compactness property (Lemma 6.13) is a hypothesis here.
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open Filter Topology

section Banach

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A compact operator maps a bounded sequence to one with a convergent subsequence. -/
lemma IsCompactOperator.exists_subseq_tendsto {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    {u : ℕ → X} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ y : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => C (u (φ n))) atTop (𝓝 y) := by
  have hK := hC.isCompact_closure_image_closedBall R
  have hmem : ∀ n, C (u n) ∈ closure (C '' Metric.closedBall 0 R) := fun n =>
    subset_closure ⟨u n, by simpa using hu n, rfl⟩
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact ⟨y, φ, hφ, hlim⟩

/-- A compact operator cannot map a norm-bounded sequence to a sequence with pairwise distances
at least `1/2`. -/
lemma IsCompactOperator.not_separated {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    {u : ℕ → X} (hu : ∀ n, ‖u n‖ ≤ 1) (hsep : ∀ m n, m < n → 1 / 2 ≤ ‖C (u n) - C (u m)‖) :
    False := by
  obtain ⟨y, φ, hφ, hlim⟩ := IsCompactOperator.exists_subseq_tendsto hC hu
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N, hN⟩ := hc (1 / 2) (by norm_num)
  have h1 := hN (N + 1) (by omega)
  rw [dist_eq_norm] at h1
  have := hsep (φ N) (φ (N + 1)) (hφ (by omega))
  linarith

/-- Riesz chain argument, decreasing version. -/
lemma not_strictAnti_chain {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    (R : ℕ → Submodule 𝕜 X) (hcl : ∀ n, IsClosed (R n : Set X))
    (hlt : ∀ n, R (n + 1) < R n) (hmap : ∀ n, ∀ x ∈ R n, x + C x ∈ R (n + 1)) : False := by
  have hanti : Antitone R := antitone_nat_of_succ_le fun n => (hlt n).le
  have hx : ∀ n, ∃ x ∈ R n, ‖x‖ = 1 ∧ ∀ y ∈ R (n + 1), 1 / 2 ≤ ‖x - y‖ := by
    intro n
    obtain ⟨z, hzn, hz⟩ := SetLike.exists_of_lt (hlt n)
    -- Riesz lemma inside the subspace `R n`
    let F : Submodule 𝕜 (R n) := (R (n + 1)).comap (R n).subtype
    have hFc : IsClosed (F : Set (R n)) := (hcl (n + 1)).preimage continuous_subtype_val
    obtain ⟨x, -, hx1, hxF⟩ := riesz_lemma_of_lt_one hFc ⟨⟨z, hzn⟩, hz⟩ (r := 1 / 2) (by norm_num)
    refine ⟨x, x.2, by simpa using hx1, fun y hy => ?_⟩
    have := hxF ⟨y, (hlt n).le hy⟩ hy
    simpa using this
  choose u huR hu1 husep using hx
  refine IsCompactOperator.not_separated hC (u := u) (fun n => (hu1 n).le) fun m n hmn => ?_
  have hmem : (u m + C (u m)) - (u n + C (u n)) + u n ∈ R (m + 1) := by
    refine add_mem (sub_mem (hmap m _ (huR m)) (hanti (show m + 1 ≤ n + 1 by omega)
      (hmap n _ (huR n)))) (hanti (show m + 1 ≤ n by omega) (huR n))
  have := husep m _ hmem
  convert this using 2
  abel

/-- Riesz chain argument, increasing version. -/
lemma not_strictMono_chain {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    (N : ℕ → Submodule 𝕜 X) (hcl : ∀ n, IsClosed (N n : Set X))
    (hlt : ∀ n, N n < N (n + 1)) (hmap : ∀ n, ∀ x ∈ N (n + 1), x + C x ∈ N n) : False := by
  have hmono : Monotone N := monotone_nat_of_le_succ fun n => (hlt n).le
  have hx : ∀ n, ∃ x ∈ N (n + 1), ‖x‖ = 1 ∧ ∀ y ∈ N n, 1 / 2 ≤ ‖x - y‖ := by
    intro n
    obtain ⟨z, hzn, hz⟩ := SetLike.exists_of_lt (hlt n)
    let F : Submodule 𝕜 (N (n + 1)) := (N n).comap (N (n + 1)).subtype
    have hFc : IsClosed (F : Set (N (n + 1))) := (hcl n).preimage continuous_subtype_val
    obtain ⟨x, -, hx1, hxF⟩ := riesz_lemma_of_lt_one hFc ⟨⟨z, hzn⟩, hz⟩ (r := 1 / 2) (by norm_num)
    refine ⟨x, x.2, by simpa using hx1, fun y hy => ?_⟩
    have := hxF ⟨y, (hlt n).le hy⟩ hy
    simpa using this
  choose u huN hu1 husep using hx
  refine IsCompactOperator.not_separated hC (u := u) (fun n => (hu1 n).le) fun m n hmn => ?_
  have hmem : (u n + C (u n)) - (u m + C (u m)) + u m ∈ N n := by
    refine add_mem (sub_mem (hmap n _ (huN n)) (hmono (show m ≤ n by omega)
      (hmap m _ (huN m)))) (hmono (show m + 1 ≤ n by omega) (huN m))
  have := husep n _ hmem
  rw [norm_sub_rev]
  convert this using 2
  abel

section Fredholm

variable [CompleteSpace X]

omit [CompleteSpace X] in
/-- If `I + C` is injective with `C` compact, then `I + C` is bounded below. -/
lemma exists_bound_of_injective_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    (hinj : Function.Injective ⇑((1 : X →L[𝕜] X) + C)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖(1 + C) x‖ := by
  by_contra hne
  push_neg at hne
  have hx : ∀ n : ℕ, ∃ u : X, ‖u‖ = 1 ∧ ‖(1 + C) u‖ < 1 / (n + 1) := by
    intro n
    obtain ⟨x, hx⟩ := hne (1 / (n + 1)) (by positivity)
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    refine ⟨(‖x‖⁻¹ : 𝕜) • x, norm_smul_inv_norm hx0, ?_⟩
    rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    rw [inv_mul_lt_iff₀ hpos]
    linarith
  choose u hu1 hu using hx
  obtain ⟨y, φ, hφ, hlim⟩ := IsCompactOperator.exists_subseq_tendsto hC (fun n => (hu1 n).le)
  have hT : Tendsto (fun n => (1 + C) (u (φ n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hu (φ n)).le) ?_
    have : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact this
  have hu_lim : Tendsto (fun n => u (φ n)) atTop (𝓝 (-y)) := by
    have := hT.sub hlim
    simp only [zero_sub] at this
    refine this.congr fun n => ?_
    simp
  have hTy : (1 + C) (-y) = 0 :=
    tendsto_nhds_unique (((1 + C).continuous.tendsto _).comp hu_lim) hT
  have hy0 : -y = 0 := hinj (by rw [hTy, map_zero])
  have hnorm : Tendsto (fun n => ‖u (φ n)‖) atTop (𝓝 ‖-y‖) := hu_lim.norm
  simp only [hu1, hy0, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

/-- **Fredholm alternative**, injective implies surjective: if `C` is compact and `I + C` is
injective, then `I + C` is surjective. -/
theorem surjective_of_injective_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    (hinj : Function.Injective ⇑((1 : X →L[𝕜] X) + C)) :
    Function.Surjective ⇑((1 : X →L[𝕜] X) + C) := by
  obtain ⟨c, hc, hbound⟩ := exists_bound_of_injective_one_add hC hinj
  set T : X →L[𝕜] X := 1 + C with hTdef
  by_contra hs
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Set.range T := by
    simpa [Function.Surjective, Set.mem_range] using hs
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := by
    refine T.antilipschitz_of_bound fun x => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have := hbound x
    rw [le_inv_mul_iff₀ hc]
    linarith
  have hantin : ∀ n : ℕ, AntilipschitzWith (Real.toNNReal c⁻¹ ^ n) (T ^ n : X →L[𝕜] X) := by
    intro n
    induction n with
    | zero => simpa using AntilipschitzWith.id
    | succ n ih =>
      rw [pow_succ' (Real.toNNReal c⁻¹), pow_succ T, FunLike.coe_mul_eq_comp]
      exact ih.comp hanti
  have hinjn : ∀ n : ℕ, Function.Injective (T ^ n : X →L[𝕜] X) := fun n => (hantin n).injective
  refine not_strictAnti_chain hC (fun n => LinearMap.range ((T ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X))
    (fun n => ?_) (fun n => ?_) (fun n => ?_)
  · rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact (hantin n).isClosed_range (T ^ n).uniformContinuous
  · refine lt_of_le_of_ne ?_ ?_
    · rintro x ⟨z, rfl⟩
      exact ⟨T z, by rw [pow_succ]; rfl⟩
    · intro heq
      have hmem : (T ^ n) y ∈ LinearMap.range ((T ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X) := ⟨y, rfl⟩
      rw [← heq] at hmem
      obtain ⟨z, hz⟩ := hmem
      apply hy
      refine ⟨z, hinjn n ?_⟩
      rw [← hz, pow_succ]
      rfl
  · rintro x ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [pow_succ']
    rfl

omit [CompleteSpace X] in
/-- **Fredholm alternative**, surjective implies injective: if `C` is compact and `I + C` is
surjective, then `I + C` is injective. -/
theorem injective_of_surjective_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    (hsurj : Function.Surjective ⇑((1 : X →L[𝕜] X) + C)) :
    Function.Injective ⇑((1 : X →L[𝕜] X) + C) := by
  set T : X →L[𝕜] X := 1 + C with hTdef
  rw [injective_iff_map_eq_zero]
  by_contra hne
  push_neg at hne
  obtain ⟨x₁, hx₁, hx₁0⟩ := hne
  have hsurjn : ∀ n : ℕ, Function.Surjective (T ^ n : X →L[𝕜] X) := fun n => by
    rw [FunLike.coe_pow_eq_iterate]
    exact hsurj.iterate n
  refine not_strictMono_chain hC (fun n => LinearMap.ker ((T ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X))
    (fun n => (T ^ n).isClosed_ker) (fun n => ?_) (fun n => ?_)
  · refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
      rw [pow_succ', ContinuousLinearMap.mul_apply, hx, map_zero]
    · intro heq
      obtain ⟨z, hz⟩ := hsurjn n x₁
      have hmem : z ∈ LinearMap.ker ((T ^ (n + 1) : X →L[𝕜] X) : X →ₗ[𝕜] X) := by
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        rw [pow_succ', ContinuousLinearMap.mul_apply, hz, hx₁]
      rw [← heq] at hmem
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
      exact hx₁0 (hz ▸ hmem)
  · intro x hx
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    rw [pow_succ, ContinuousLinearMap.mul_apply] at hx
    simpa [hTdef] using hx

/-- **Fredholm alternative**: for compact `C`, `I + C` is injective iff it is surjective. -/
theorem injective_iff_surjective_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C) :
    Function.Injective ⇑((1 : X →L[𝕜] X) + C) ↔ Function.Surjective ⇑((1 : X →L[𝕜] X) + C) :=
  ⟨surjective_of_injective_one_add hC, injective_of_surjective_one_add hC⟩

omit [CompleteSpace X] in
/-- The kernel of `I + C` is finite-dimensional when `C` is compact. -/
theorem finiteDimensional_ker_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C) :
    FiniteDimensional 𝕜 (LinearMap.ker (((1 : X →L[𝕜] X) + C : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  by_contra hfin
  obtain ⟨R, f, -, hfR, hf⟩ := exists_seq_norm_le_one_le_norm_sub hfin
  have hCf : ∀ n, C (f n : X) = -(f n : X) := by
    intro n
    have := (f n).2
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply] at this
    exact eq_neg_of_add_eq_zero_right this
  obtain ⟨y, φ, hφ, hlim⟩ :=
    IsCompactOperator.exists_subseq_tendsto hC (u := fun n => (f n : X)) (R := R)
      (fun n => hfR n)
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨N, hN⟩ := hc 1 one_pos
  have h1 := hN (N + 1) (by omega)
  rw [dist_eq_norm, hCf, hCf, neg_sub_neg, norm_sub_rev] at h1
  have h2 := hf (hφ.injective.ne (show N + 1 ≠ N by omega))
  rw [← Submodule.coe_sub, ← Submodule.coe_norm] at h1
  linarith

end Fredholm

section FiniteRank

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A bounded operator with finite-dimensional range is compact. -/
theorem isCompactOperator_of_finiteDimensional_range (F : X →L[𝕜] Y)
    [FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] Y))] : IsCompactOperator F := by
  set V := LinearMap.range (F : X →ₗ[𝕜] Y)
  let F' : X →L[𝕜] V := F.codRestrict V (fun x => LinearMap.mem_range_self _ x)
  refine ⟨V.subtype '' Metric.closedBall 0 ‖F'‖, (isCompact_closedBall _ _).image
    continuous_subtype_val, ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x hx => ?_
  refine ⟨F' x, ?_, rfl⟩
  rw [mem_closedBall_zero_iff]
  rw [mem_ball_zero_iff] at hx
  calc ‖F' x‖ ≤ ‖F'‖ * ‖x‖ := F'.le_opNorm x
    _ ≤ ‖F'‖ * 1 := mul_le_mul_of_nonneg_left hx.le F'.opNorm_nonneg
    _ = ‖F'‖ := mul_one _

end FiniteRank

section Codim

variable [CompleteSpace X]

end Codim

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bijective bounded operator on a Banach space is a unit of the operator algebra. -/
lemma isUnit_of_bijective (f : H →L[𝕜] H) (hf : Function.Bijective f) : IsUnit f := by
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.2 hf.1)
    (LinearMap.range_eq_top.2 hf.2)
  exact ⟨(ContinuousLinearEquiv.unitsEquiv 𝕜 H).symm e, by ext x; rfl⟩

variable {ι ι₁ : Type*}

end Hilbert

end Banach

end PolyaNeumann
