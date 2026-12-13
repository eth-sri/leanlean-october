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
-/

@[expose] public section

noncomputable section

namespace PolyaNeumann

open Filter Topology

section Banach

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma compact_subseq {C : X →L[𝕜] X} (hC : IsCompactOperator C) {u : ℕ → X} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ y : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => C (u (φ n))) atTop (𝓝 y) := by
  obtain ⟨y, -, φ, hφ, hlim⟩ := (hC.isCompact_closure_image_closedBall R).tendsto_subseq fun n =>
    subset_closure ⟨u n, by simpa using hu n, rfl⟩
  exact ⟨y, φ, hφ, hlim⟩

private lemma compact_not_separated {C : X →L[𝕜] X} (hC : IsCompactOperator C) {u : ℕ → X}
    (hu : ∀ n, ‖u n‖ ≤ 1) (hsep : ∀ m n, m < n → 1 / 2 ≤ ‖C (u n) - C (u m)‖) : False := by
  obtain ⟨_, φ, hφ, hlim⟩ := compact_subseq hC hu
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (1 / 2) (by norm_num)
  have h1 := hN (N + 1) (by omega); rw [dist_eq_norm] at h1
  linarith [hsep (φ N) (φ (N + 1)) (hφ (by omega))]

private lemma riesz_unit {R S : Submodule 𝕜 X} (hSc : IsClosed (S : Set X)) (hlt : S < R) :
    ∃ x ∈ R, ‖x‖ = 1 ∧ ∀ y ∈ S, 1 / 2 ≤ ‖x - y‖ := by
  obtain ⟨z, hzn, hz⟩ := SetLike.exists_of_lt hlt
  have hne : ∃ x : R, x ∉ S.comap R.subtype := ⟨⟨z, hzn⟩, hz⟩
  obtain ⟨x, -, hx1, hxF⟩ := riesz_lemma_of_lt_one (hSc.preimage continuous_subtype_val : IsClosed ((S.comap R.subtype : Submodule 𝕜 R) : Set R))
    hne (r := 1 / 2) (by norm_num)
  exact ⟨x, x.2, by simpa using hx1, fun y hy => by simpa using hxF ⟨y, hlt.le hy⟩ hy⟩

section Fredholm

variable [CompleteSpace X]

omit [CompleteSpace X] in
/-- **Fredholm alternative**, surjective implies injective. -/
theorem injective_of_surjective_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C)
    (hsurj : Function.Surjective ⇑((1 : X →L[𝕜] X) + C)) :
    Function.Injective ⇑((1 : X →L[𝕜] X) + C) := by
  set T : X →L[𝕜] X := 1 + C
  rw [injective_iff_map_eq_zero]; by_contra hne; push_neg at hne; obtain ⟨x₁, hx₁, hx₁0⟩ := hne
  let N : ℕ → Submodule 𝕜 X := fun n => LinearMap.ker ((T ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have hlt (n : ℕ) : N n < N (n + 1) := lt_of_le_of_ne
    (fun x hx => by simp only [N, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢; rw [pow_succ', ContinuousLinearMap.mul_apply, hx, map_zero])
    fun heq => by
      obtain ⟨z, hz⟩ := (by rw [FunLike.coe_pow_eq_iterate]; exact hsurj.iterate n : Function.Surjective (T ^ n : X →L[𝕜] X)) x₁
      have hmem : z ∈ N (n + 1) := by simp only [N, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; rw [pow_succ', ContinuousLinearMap.mul_apply, hz, hx₁]
      rw [← heq] at hmem; exact hx₁0 (hz ▸ hmem)
  have hmono : Monotone N := monotone_nat_of_le_succ fun n => (hlt n).le
  choose u huN hu1 husep using fun n => riesz_unit ((T ^ n).isClosed_ker) (hlt n)
  refine compact_not_separated hC (fun n => (hu1 n).le) fun m n hmn => ?_
  have hmap (k : ℕ) (x : X) (hx : x ∈ N (k + 1)) : x + C x ∈ N k := by
    simp only [N, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢; rw [pow_succ, ContinuousLinearMap.mul_apply] at hx; simpa [T] using hx
  have hmem : (u n + C (u n)) - (u m + C (u m)) + u m ∈ N n :=
    add_mem (sub_mem (hmap n _ (huN n)) (hmono (by omega) (hmap m _ (huN m)))) (hmono (by omega) (huN m))
  rw [norm_sub_rev]; convert husep n _ hmem using 2; abel

/-- **Fredholm alternative**: for compact `C`, `I + C` is injective iff it is surjective. -/
theorem injective_iff_surjective_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C) :
    Function.Injective ⇑((1 : X →L[𝕜] X) + C) ↔ Function.Surjective ⇑((1 : X →L[𝕜] X) + C) := by
  refine ⟨fun hinj => ?_, injective_of_surjective_one_add hC⟩
  have ⟨c, hc, hbound⟩ : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖((1 : X →L[𝕜] X) + C) x‖ := by
    by_contra hne; push_neg at hne
    have hx (n : ℕ) : ∃ u : X, ‖u‖ = 1 ∧ ‖((1 : X →L[𝕜] X) + C) u‖ < 1 / (n + 1) := by
      obtain ⟨x, hx⟩ := hne (1 / (n + 1)) (by positivity)
      have hx0 : x ≠ 0 := by rintro rfl; simp at hx
      refine ⟨(‖x‖⁻¹ : 𝕜) • x, norm_smul_inv_norm hx0, ?_⟩
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_lt_iff₀ (norm_pos_iff.2 hx0)]; linarith
    choose u hu1 hu using hx
    obtain ⟨y, φ, hφ, hlim⟩ := compact_subseq hC fun n => (hu1 n).le
    have hT : Tendsto (fun n => ((1 : X →L[𝕜] X) + C) (u (φ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hu (φ n)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
    have hu_lim : Tendsto (fun n => u (φ n)) atTop (𝓝 (-y)) := by
      have h1 := hT.sub hlim; simp only [zero_sub] at h1; exact h1.congr fun _ => by simp
    have hy0 : -y = 0 := hinj (by rw [tendsto_nhds_unique (((1 + C).continuous.tendsto _).comp hu_lim) hT, map_zero])
    have hnorm : Tendsto (fun n : ℕ => ‖u (φ n)‖) atTop (𝓝 ‖-y‖) := hu_lim.norm
    simp only [hu1, hy0, norm_zero] at hnorm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)
  set T : X →L[𝕜] X := 1 + C; by_contra hs
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Set.range T := by simpa [Function.Surjective, Set.mem_range] using hs
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) T := T.antilipschitz_of_bound fun x => by
    rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ hc]; linarith [hbound x]
  have hantin (n : ℕ) : AntilipschitzWith (Real.toNNReal c⁻¹ ^ n) (T ^ n : X →L[𝕜] X) := by
    induction n with
    | zero => simpa using AntilipschitzWith.id
    | succ n ih => rw [pow_succ' (Real.toNNReal c⁻¹), pow_succ T, FunLike.coe_mul_eq_comp]; exact ih.comp hanti
  let R : ℕ → Submodule 𝕜 X := fun n => LinearMap.range ((T ^ n : X →L[𝕜] X) : X →ₗ[𝕜] X)
  have hlt (n : ℕ) : R (n + 1) < R n := lt_of_le_of_ne (by rintro _ ⟨z, rfl⟩; exact ⟨T z, by rw [pow_succ]; rfl⟩) fun heq => by
    have hmem : (T ^ n) y ∈ R n := ⟨y, rfl⟩; rw [← heq] at hmem; obtain ⟨z, hz⟩ := hmem
    exact hy ⟨z, (hantin n).injective (by rw [← hz, pow_succ]; rfl)⟩
  have hantiR : Antitone R := antitone_nat_of_succ_le fun n => (hlt n).le
  choose u huR hu1 husep using fun n => riesz_unit (by rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]; exact (hantin (n + 1)).isClosed_range (T ^ (n + 1)).uniformContinuous) (hlt n)
  refine compact_not_separated hC (fun n => (hu1 n).le) fun m n hmn => ?_
  have hmap (k : ℕ) (x : X) (hx : x ∈ R k) : x + C x ∈ R (k + 1) := by rcases hx with ⟨z, rfl⟩; exact ⟨z, by rw [pow_succ']; rfl⟩
  have hmem : (u m + C (u m)) - (u n + C (u n)) + u n ∈ R (m + 1) :=
    add_mem (sub_mem (hmap m _ (huR m)) (hantiR (by omega) (hmap n _ (huR n)))) (hantiR (by omega) (huR n))
  convert husep m _ hmem using 2; abel

omit [CompleteSpace X] in
/-- The kernel of `I + C` is finite-dimensional when `C` is compact. -/
theorem finiteDimensional_ker_one_add {C : X →L[𝕜] X} (hC : IsCompactOperator C) :
    FiniteDimensional 𝕜 (LinearMap.ker (((1 : X →L[𝕜] X) + C : X →L[𝕜] X) : X →ₗ[𝕜] X)) := by
  by_contra hfin
  obtain ⟨R, f, -, hfR, hf⟩ := exists_seq_norm_le_one_le_norm_sub hfin
  have hCf (n : ℕ) : C (f n : X) = -(f n : X) := eq_neg_of_add_eq_zero_right (by simpa using (f n).2)
  obtain ⟨_, φ, hφ, hlim⟩ := compact_subseq hC (u := fun n => (f n : X)) hfR
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq 1 one_pos
  have h1 := hN (N + 1) (by omega)
  rw [dist_eq_norm, hCf, hCf, neg_sub_neg, norm_sub_rev, ← Submodule.coe_sub, ← Submodule.coe_norm] at h1
  linarith [hf (hφ.injective.ne (show N + 1 ≠ N by omega))]

end Fredholm

/-- A bounded operator with finite-dimensional range is compact. -/
theorem isCompactOperator_of_finiteDimensional_range {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X →L[𝕜] Y) [FiniteDimensional 𝕜 (LinearMap.range (F : X →ₗ[𝕜] Y))] : IsCompactOperator F := by
  set V := LinearMap.range (F : X →ₗ[𝕜] Y)
  let F' : X →L[𝕜] V := F.codRestrict V fun x => LinearMap.mem_range_self _ x
  refine ⟨V.subtype '' Metric.closedBall 0 ‖F'‖, (isCompact_closedBall _ _).image continuous_subtype_val,
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun x hx => ⟨F' x, ?_, rfl⟩⟩
  rw [mem_closedBall_zero_iff]; rw [mem_ball_zero_iff] at hx
  exact (F'.le_opNorm x).trans (by nlinarith [F'.opNorm_nonneg])

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bijective bounded operator on a Banach space is a unit of the operator algebra. -/
lemma isUnit_of_bijective (f : H →L[𝕜] H) (hf : Function.Bijective f) : IsUnit f :=
  ⟨(ContinuousLinearEquiv.unitsEquiv 𝕜 H).symm (ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.2 hf.1) (LinearMap.range_eq_top.2 hf.2)), by ext x; rfl⟩

/-- **Lemma 7.3**, with finite basis input and output vectors. -/
theorem exists_fixed_complement_basis {ι ι₁ : Type*} (H₀ : Submodule 𝕜 H) [H₀.HasOrthogonalProjection]
    {J : ℝ → (H₀ →L[𝕜] H)} (hJ : Continuous J) {E₀ : ℝ}
    (hcpt : IsCompactOperator (J E₀ ∘L H₀.orthogonalProjection +
      Submodule.subtypeL H₀ᗮ ∘L H₀ᗮ.orthogonalProjection - (1 : H →L[𝕜] H)))
    (hinj : Function.Injective (J E₀))
    (b : HilbertBasis ι 𝕜 H) (b₁ : HilbertBasis ι₁ 𝕜 H₀ᗮ) :
    ∃ (d : ℕ) (u : Fin d → H₀ᗮ) (v : Fin d → H),
      (∀ r, u r ∈ Submodule.span 𝕜 (Set.range b₁)) ∧
      (∀ r, v r ∈ Submodule.span 𝕜 (Set.range b)) ∧
      ∃ U ∈ 𝓝 E₀,
        (∀ E ∈ U, IsUnit (J E ∘L H₀.orthogonalProjection +
          (Submodule.subtypeL H₀ᗮ + ∑ r, InnerProductSpace.rankOne 𝕜 (v r) (u r)) ∘L
            H₀ᗮ.orthogonalProjection)) ∧
        ContinuousOn (fun E => Ring.inverse (J E ∘L H₀.orthogonalProjection +
          (Submodule.subtypeL H₀ᗮ + ∑ r, InnerProductSpace.rankOne 𝕜 (v r) (u r)) ∘L
            H₀ᗮ.orthogonalProjection)) U := by
  set C : H →L[𝕜] H := J E₀ ∘L H₀.orthogonalProjection + Submodule.subtypeL H₀ᗮ ∘L H₀ᗮ.orthogonalProjection - 1
  set A : H →L[𝕜] H := 1 + C
  set P₁ : H →L[𝕜] H₀ᗮ := H₀ᗮ.orthogonalProjection
  set K := LinearMap.ker (A : H →ₗ[𝕜] H)
  set Rg := LinearMap.range (A : H →ₗ[𝕜] H)
  haveI := finiteDimensional_ker_one_add hcpt
  -- `I + C` is injective on `H₀`
  have hinj0 (x : H) (hx : x ∈ H₀) (h0 : x + C x = 0) : x = 0 := by
    have hP₁ : H₀ᗮ.orthogonalProjection x = 0 := (Submodule.orthogonalProjection_eq_zero_iff (K := H₀ᗮ)).2 (Submodule.le_orthogonal_orthogonal H₀ hx)
    have hP₀ : H₀.orthogonalProjection x = ⟨x, hx⟩ := Submodule.orthogonalProjection_mem_subspace_eq_self (K := H₀) ⟨x, hx⟩
    simp only [C, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      hP₁, hP₀, map_zero, add_zero, ContinuousLinearMap.one_apply, add_sub_cancel] at h0
    simpa using congrArg Subtype.val (hinj (h0.trans (map_zero (J E₀)).symm))
  -- Build a `dim K`-dimensional complement `Q` disjoint from `Rg`
  have ⟨Q, hQf, hQk, hQd⟩ : ∃ Q : Submodule 𝕜 H, FiniteDimensional 𝕜 Q ∧ Module.finrank 𝕜 Q = Module.finrank 𝕜 K ∧ Disjoint Q Rg := by
    suffices h : ∀ n ≤ Module.finrank 𝕜 K, ∃ Q : Submodule 𝕜 H, FiniteDimensional 𝕜 Q ∧ Module.finrank 𝕜 Q = n ∧ Disjoint Q Rg from h _ le_rfl
    intro n; induction n with
    | zero => exact fun _ => ⟨⊥, inferInstance, finrank_bot _ _, disjoint_bot_left⟩
    | succ n ih =>
      intro hn; obtain ⟨Q, hQf, hQn, hQd⟩ := ih (by omega)
      by_cases htop : Rg ⊔ Q = ⊤
      · exfalso
        obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
        let eK : K ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 K) → 𝕜) := LinearEquiv.ofFinrankEq _ _ (by simp)
        let eQ : Q ≃ₗ[𝕜] (Fin (Module.finrank 𝕜 Q) → 𝕜) := LinearEquiv.ofFinrankEq _ _ (by simp)
        let L : K →ₗ[𝕜] Q := eQ.symm.toLinearMap ∘ₗ LinearMap.funLeft 𝕜 𝕜 (Fin.castLE (by omega : Module.finrank 𝕜 Q ≤ Module.finrank 𝕜 K)) ∘ₗ eK.toLinearMap
        have hL : Function.Surjective L := by
          simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe]
          exact eQ.symm.surjective.comp ((LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective _)).comp eK.surjective)
        obtain ⟨k₁, hk₁L, hk₁0⟩ : ∃ k₁ ∈ LinearMap.ker L, k₁ ≠ 0 :=
          Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.1 (by have := LinearMap.finrank_range_add_finrank_ker L; have := Submodule.finrank_le (LinearMap.range L); omega))
        let Lc : K →L[𝕜] Q := LinearMap.toContinuousLinearMap L
        let F : H →L[𝕜] H := Q.subtypeL ∘L Lc ∘L P
        haveI : FiniteDimensional 𝕜 (LinearMap.range (F : H →ₗ[𝕜] H)) := Submodule.finiteDimensional_of_le (S₂ := Q) (by rintro _ ⟨x, rfl⟩; exact (Lc (P x)).2)
        have hKA : ∀ k ∈ K, A k = 0 := fun k hk => hk
        have hsurj : Function.Surjective ((1 : H →L[𝕜] H) + (C + F)) := fun h => by
          obtain ⟨_, ⟨x, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : h ∈ Rg ⊔ Q)
          obtain ⟨k₀, hk₀⟩ := hL ⟨q, hq⟩
          refine ⟨x - (P x : H) + (k₀ : H), ?_⟩
          rw [show (1 : H →L[𝕜] H) + (C + F) = A + F from (add_assoc _ _ _).symm, ContinuousLinearMap.add_apply,
            map_add, map_sub, hKA _ (P x).2, hKA _ k₀.2, sub_zero, add_zero]
          have hF : F (x - (P x : H) + (k₀ : H)) = q := by
            simp only [F, ContinuousLinearMap.comp_apply, map_add, map_sub, hP (P x), hP k₀, sub_self, zero_add]; simp [Lc, hk₀]
          rw [hF]; rfl
        have h0 : ((1 : H →L[𝕜] H) + (C + F)) (k₁ : H) = ((1 : H →L[𝕜] H) + (C + F)) 0 := by
          rw [show (1 : H →L[𝕜] H) + (C + F) = A + F from (add_assoc _ _ _).symm, map_zero, ContinuousLinearMap.add_apply, hKA _ k₁.2, zero_add]
          simp only [F, ContinuousLinearMap.comp_apply, hP k₁]; simp [Lc, LinearMap.mem_ker.1 hk₁L]
        exact hk₁0 (Subtype.ext (injective_of_surjective_one_add (hcpt.add (isCompactOperator_of_finiteDimensional_range F)) hsurj h0))
      · obtain ⟨y, hy⟩ : ∃ y, y ∉ Rg ⊔ Q := by by_contra hall; push_neg at hall; exact htop (eq_top_iff.2 fun y _ => hall y)
        have hyQ : y ∉ Q := fun h => hy (Submodule.mem_sup_right h)
        refine ⟨Q ⊔ Submodule.span 𝕜 {y}, inferInstance, ?_, ?_⟩
        · have hinf : Q ⊓ Submodule.span 𝕜 {y} = ⊥ := eq_bot_iff.2 fun z hz => by
            obtain ⟨hzQ, hzy⟩ := Submodule.mem_inf.1 hz; obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hzy
            by_cases ht : t = 0
            · simp [ht]
            · exact absurd ((Submodule.smul_mem_iff Q ht).1 hzQ) hyQ
          have hy0 : y ≠ 0 := fun h => hyQ (h ▸ Q.zero_mem)
          have := Submodule.finrank_sup_add_finrank_inf_eq Q (Submodule.span 𝕜 {y})
          rwa [hinf, finrank_bot, add_zero, finrank_span_singleton hy0, hQn] at this
        · refine Submodule.disjoint_def.2 fun z hz hzR => ?_
          obtain ⟨q, hq, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
          obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
          by_cases ht : t = 0
          · subst ht; simp only [zero_smul, add_zero] at hzR ⊢; exact Submodule.disjoint_def.1 hQd q hq hzR
          · exact absurd (show y ∈ Rg ⊔ Q by rw [show y = t⁻¹ • (q + t • y) - t⁻¹ • q by rw [smul_add, inv_smul_smul₀ ht]; abel]; exact sub_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left hzR)) (Submodule.smul_mem _ _ (Submodule.mem_sup_right hq))) hy
  -- Finite-rank completion `F : H₀ᗮ →L[𝕜] H` making `A + F ∘L P₁` a unit
  have hP₁inj : Function.Injective ((P₁ : H →ₗ[𝕜] H₀ᗮ) ∘ₗ K.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro k hk
    have h0 : (k : H) ∈ H₀ := by have := (Submodule.orthogonalProjection_eq_zero_iff (K := H₀ᗮ)).1 hk; rwa [Submodule.orthogonal_orthogonal] at this
    exact Subtype.ext (hinj0 _ h0 (by simpa [A] using LinearMap.mem_ker.1 k.2))
  set M : Submodule 𝕜 H₀ᗮ := LinearMap.range ((P₁ : H →ₗ[𝕜] H₀ᗮ) ∘ₗ K.subtype)
  let e : M ≃ₗ[𝕜] Q := LinearEquiv.ofFinrankEq _ _ (by rw [LinearMap.finrank_range_of_inj hP₁inj, hQk])
  let Lc : M →L[𝕜] Q := LinearMap.toContinuousLinearMap (e : M →ₗ[𝕜] Q)
  let F : H₀ᗮ →L[𝕜] H := Q.subtypeL ∘L Lc ∘L M.orthogonalProjection
  haveI : FiniteDimensional 𝕜 (LinearMap.range (F : H₀ᗮ →ₗ[𝕜] H)) := Submodule.finiteDimensional_of_le (S₂ := Q) (by rintro _ ⟨_, rfl⟩; exact (Lc _).2)
  haveI : FiniteDimensional 𝕜 (LinearMap.range ((F ∘L P₁ : H →L[𝕜] H) : H →ₗ[𝕜] H)) := Submodule.finiteDimensional_of_le (S₂ := Q) (by rintro _ ⟨_, rfl⟩; exact (Lc _).2)
  have hunitF : IsUnit (A + F ∘L P₁) := by
    have hinj' : Function.Injective ⇑(A + F ∘L P₁) := (injective_iff_map_eq_zero _).2 fun x hx => by
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply] at hx
      have hAx : A x = -F (P₁ x) := eq_neg_of_add_eq_zero_left hx
      have hAx0 : A x = 0 := Submodule.disjoint_def.1 hQd (A x) (hAx ▸ Q.neg_mem (Lc _).2) ⟨x, rfl⟩
      have hPM : P₁ x ∈ M := ⟨⟨x, hAx0⟩, rfl⟩
      have hF0 : F (P₁ x) = 0 := by rw [← neg_eq_zero, ← hAx, hAx0]
      have h2 : e ⟨P₁ x, hPM⟩ = 0 := Subtype.ext (show (e ⟨P₁ x, hPM⟩ : H) = 0 by simpa [F, Lc, Submodule.orthogonalProjection_mem_subspace_eq_self (K := M) ⟨P₁ x, hPM⟩] using hF0)
      have h3 : (⟨P₁ x, hPM⟩ : M) = 0 := by simpa using h2
      have hP0 : P₁ x = 0 := by simpa using congrArg Subtype.val h3
      have h0 : x ∈ H₀ := by have := (Submodule.orthogonalProjection_eq_zero_iff (K := H₀ᗮ)).1 hP0; rwa [Submodule.orthogonal_orthogonal] at this
      exact hinj0 x h0 (by simpa [A] using hAx0)
    refine isUnit_of_bijective _ ⟨hinj', ?_⟩
    rw [show A + F ∘L P₁ = 1 + (C + F ∘L P₁) from add_assoc _ _ _] at hinj' ⊢
    exact (injective_iff_surjective_one_add (hcpt.add (isCompactOperator_of_finiteDimensional_range _))).1 hinj'
  -- Express `F` as a finite sum of rank-one operators and perturb into `span b₁ × span b`
  set V := LinearMap.range (F : H₀ᗮ →ₗ[𝕜] H)
  let eV := stdOrthonormalBasis 𝕜 V
  let u₀ : Fin (Module.finrank 𝕜 V) → H₀ᗮ := fun r => ContinuousLinearMap.adjoint F (eV r)
  let v₀ : Fin (Module.finrank 𝕜 V) → H := fun r => (eV r : H)
  have hFeq : F = ∑ r, InnerProductSpace.rankOne 𝕜 (v₀ r) (u₀ r) := by
    ext z
    have h1 := congrArg Subtype.val (eV.sum_repr' (⟨F z, LinearMap.mem_range_self _ z⟩ : V))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [ContinuousLinearMap.sum_apply]; simp only [InnerProductSpace.rankOne_apply, u₀, v₀, ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [← h1]
    rfl
  let Φ : (Fin (Module.finrank 𝕜 V) → H₀ᗮ) × (Fin (Module.finrank 𝕜 V) → H) → (H →L[𝕜] H) :=
    fun p => A + (∑ r, InnerProductSpace.rankOne 𝕜 (p.2 r) (p.1 r)) ∘L P₁
  have hΦ : Continuous Φ := continuous_const.add (((ContinuousLinearMap.compL 𝕜 H H₀ᗮ H).flip P₁).continuous.comp
    (continuous_finset_sum _ fun r _ => by
      simp only [InnerProductSpace.rankOne_def']
      exact ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := H)).continuous.comp ((continuous_apply r).comp continuous_snd)).clm_comp
        ((innerSL 𝕜 (E := H₀ᗮ)).continuous.comp ((continuous_apply r).comp continuous_fst))))
  have hdense : Dense ((Set.univ.pi fun _ : Fin (Module.finrank 𝕜 V) => (Submodule.span 𝕜 (Set.range b₁) : Set H₀ᗮ)) ×ˢ
      (Set.univ.pi fun _ : Fin (Module.finrank 𝕜 V) => (Submodule.span 𝕜 (Set.range b) : Set H))) :=
    (dense_pi _ fun _ _ => Submodule.dense_iff_topologicalClosure_eq_top.2 b₁.dense_span).prod
      (dense_pi _ fun _ _ => Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span)
  obtain ⟨⟨u, v⟩, hunit', hD⟩ := hdense.inter_open_nonempty _ (Units.isOpen.preimage hΦ) ⟨(u₀, v₀), by simpa [Φ, hFeq] using hunitF⟩
  simp only [Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, SetLike.mem_coe] at hD
  -- Propagate invertibility to a neighbourhood of `E₀`
  let B : ℝ → (H →L[𝕜] H) := fun E => J E ∘L H₀.orthogonalProjection + (Submodule.subtypeL H₀ᗮ + ∑ r, InnerProductSpace.rankOne 𝕜 (v r) (u r)) ∘L P₁
  have hB : Continuous B := (((ContinuousLinearMap.compL 𝕜 H H₀ H).flip H₀.orthogonalProjection).continuous.comp hJ).add continuous_const
  have hBE0 : IsUnit (B E₀) := by
    have : B E₀ = Φ (u, v) := by dsimp [B, Φ, A, C]; simp only [ContinuousLinearMap.add_comp]; abel
    rwa [this]
  refine ⟨_, u, v, hD.1, hD.2, B ⁻¹' {x | IsUnit x}, (Units.isOpen.preimage hB).mem_nhds hBE0, fun _ h => h, fun E hE => ?_⟩
  obtain ⟨w, hw⟩ := hE
  have hc := NormedRing.inverse_continuousAt w; rw [hw] at hc
  exact (hc.comp hB.continuousAt).continuousWithinAt

end Hilbert

end Banach

end PolyaNeumann