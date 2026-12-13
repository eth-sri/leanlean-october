module

public import RequestProject.NeumannOperator
public import RequestProject.NeumannMultiplicity
public import RequestProject.FiniteRankCompletion
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace PolyaNeumann

private structure PosEigFam {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (n : ℕ) where
  vectors : ℕ → H
  values : ℕ → ℝ
  orthogonal : ∀ i < n, ∀ l < n, ⟪vectors i, vectors l⟫_ℂ = if i = l then 1 else 0
  eigenvector : ∀ i < n, T (vectors i) = (values i : ℂ) • vectors i
  positive : ∀ i < n, 0 < values i
  maximal : ∀ i < n, ∀ x, (∀ l < i, ⟪vectors l, x⟫_ℂ = 0) → (⟪T x, x⟫_ℂ).re ≤ values i * ‖x‖ ^ 2

private lemma exists_posEigFam {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hCompact : IsCompactOperator T) (hP : T.IsPositive)
    (hStrict : ∀ x : H, x ≠ 0 → 0 < (⟪T x, x⟫_ℂ).re) (hInfinite : ¬ Module.Finite ℂ H) (n : ℕ) :
    Nonempty (PosEigFam T n) := by
  classical
  have htop {S : H →L[ℂ] H} (hSc : IsCompactOperator S) (hSP : S.IsPositive) (hS0 : S ≠ 0) :
      ∃ x : H, ‖x‖ = 1 ∧ S x = (‖S‖ : ℂ) • x ∧ ∀ y : H, (⟪S y, y⟫_ℂ).re ≤ ‖S‖ * ‖y‖ ^ 2 := by
    have : Nontrivial H := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact hS0 (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)
    obtain ⟨k, hk, hkn⟩ := spectrum.exists_nnnorm_eq_spectralRadius S
    have hkn' : ‖k‖ = ‖S‖ := congrArg NNReal.toReal (ENNReal.coe_inj.mp (hkn.trans hSP.isSelfAdjoint.spectralRadius_eq_nnnorm))
    have hk0 : k ≠ 0 := fun h => hS0 (by rwa [h, norm_zero, eq_comm, norm_eq_zero] at hkn')
    obtain ⟨v, hv0, hv⟩ : ∃ v : H, v ≠ 0 ∧ S v = k • v := by
      let C : H →L[ℂ] H := (-k⁻¹) • S
      by_contra hno; push Not at hno
      have hinj : Function.Injective ⇑((1 : H →L[ℂ] H) + C) := (injective_iff_map_eq_zero _).mpr fun v hv => by
        by_contra hv0
        have h1 : v + (-k⁻¹) • S v = 0 := by simpa [C] using hv
        have h2 : k • (v + (-k⁻¹) • S v) = 0 := by rw [h1, smul_zero]
        rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hk0, neg_one_smul] at h2
        exact hno v hv0 (eq_of_sub_eq_zero (by rw [← h2]; abel)).symm
      have hrel : algebraMap ℂ (H →L[ℂ] H) k - S = k • ((1 : H →L[ℂ] H) + C) := by
        dsimp [C]; rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hk0, neg_one_smul, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
      apply hk; show IsUnit _; rw [hrel, Algebra.smul_def]
      exact ((IsUnit.mk0 k hk0).map (algebraMap ℂ (H →L[ℂ] H))).mul
        (isUnit_of_bijective _ ⟨hinj, (injective_iff_surjective_one_add (hSc.smul _)).mp hinj⟩)
    have hkreal : k = (k.re : ℂ) := hSP.isSelfAdjoint.mem_spectrum_eq_re hk
    have hkpos : 0 ≤ k.re := by
      have hp := hSP.re_inner_nonneg_left v
      rw [hv, inner_smul_left, hkreal, inner_self_eq_norm_sq_to_K] at hp
      exact nonneg_of_mul_nonneg_left (by simpa [RCLike.re_eq_complex_re, pow_two, Complex.mul_re] using hp) (sq_pos_of_pos (norm_pos_iff.mpr hv0))
    have hkeq : k = (‖S‖ : ℂ) := by rw [hkreal] at hkn'; simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hkpos] at hkn'; rw [hkreal, hkn']
    refine ⟨(‖v‖⁻¹ : ℂ) • v, by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)],
      by rw [map_smul, hv, hkeq, smul_comm], fun y => (re_inner_le_norm (𝕜 := ℂ) (S y) y).trans (by calc ‖S y‖ * ‖y‖ ≤ ‖S‖ * ‖y‖ * ‖y‖ := by gcongr; exact S.le_opNorm _
        _ = ‖S‖ * ‖y‖ ^ 2 := by ring)⟩
  induction n with
  | zero => exact ⟨⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp, by simp⟩⟩
  | succ n ih =>
    obtain ⟨f⟩ := ih
    let Q : H →L[ℂ] H := 1 - ∑ l ∈ Finset.range n, (innerSL ℂ (f.vectors l)).smulRight (f.vectors l)
    have hQapp (x : H) : Q x = x - ∑ l ∈ Finset.range n, ⟪f.vectors l, x⟫_ℂ • f.vectors l := by simp [Q]
    have hQorth (x : H) (k : ℕ) (hk : k < n) : ⟪f.vectors k, Q x⟫_ℂ = 0 := by
      rw [hQapp, inner_sub_right, inner_sum]; simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single k (fun l hl hlk => by rw [f.orthogonal k hk l (Finset.mem_range.mp hl), if_neg (Ne.symm hlk), mul_zero])
        (fun h => absurd (Finset.mem_range.mpr hk) h), f.orthogonal k hk k hk]; simp
    have hQfix (x : H) (hx : ∀ l < n, ⟪f.vectors l, x⟫_ℂ = 0) : Q x = x := by
      rw [hQapp, Finset.sum_eq_zero fun l hl => by rw [hx l (Finset.mem_range.mp hl), zero_smul], sub_zero]
    have hTe (x : H) (k : ℕ) (hk : k < n) : ⟪f.vectors k, T (Q x)⟫_ℂ = 0 := by
      rw [← hP.inner_left_eq_inner_right, f.eigenvector k hk, inner_smul_left, hQorth x k hk, mul_zero]
    let T' : H →L[ℂ] H := T.comp Q
    have hTq (x y : H) : ⟪T' x, y⟫_ℂ = ⟪T (Q x), Q y⟫_ℂ := by
      have hperp : ⟪T (Q x), y - Q y⟫_ℂ = 0 := by
        rw [show y - Q y = ∑ l ∈ Finset.range n, ⟪f.vectors l, y⟫_ℂ • f.vectors l by rw [hQapp]; abel, inner_sum]
        exact Finset.sum_eq_zero fun l hl => by rw [inner_smul_right, inner_eq_zero_symm.mpr (hTe x l (Finset.mem_range.mp hl)), mul_zero]
      change ⟪T (Q x), y⟫_ℂ = _; conv_lhs => rw [show y = Q y + (y - Q y) by abel]
      rw [inner_add_right, hperp, add_zero]
    have hP' : T'.IsPositive := ⟨fun x y => by change ⟪T' x, y⟫_ℂ = ⟪x, T' y⟫_ℂ; rw [hTq, hP.inner_left_eq_inner_right, ← inner_conj_symm x (T' y), hTq y x, inner_conj_symm],
      fun x => by change 0 ≤ (⟪T' x, x⟫_ℂ).re; rw [hTq]; exact hP.re_inner_nonneg_left _⟩
    have hT'0 : T' ≠ 0 := fun hz => by
      let coords : H →ₗ[ℂ] (Fin n → ℂ) := { toFun := fun x i => ⟪f.vectors i, x⟫_ℂ, map_add' := fun _ _ => by ext; simp [inner_add_right], map_smul' := fun _ _ => by ext; simp [inner_smul_right] }
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun hker => hInfinite (FiniteDimensional.of_injective coords (LinearMap.ker_eq_bot.mp hker)))
      have hTy0 : T y = 0 := by
        have h := congrFun (congrArg DFunLike.coe hz) y
        simpa [T', hQfix y fun i hi => congrFun (LinearMap.mem_ker.mp hy) ⟨i, hi⟩] using h
      have hs := hStrict y hy0; rw [hTy0, inner_zero_left, Complex.zero_re] at hs; exact lt_irrefl 0 hs
    obtain ⟨x, hx1, hTx, hmax⟩ := htop (hCompact.comp_clm Q) hP' hT'0
    have hM : 0 < ‖T'‖ := norm_pos_iff.mpr hT'0
    have hxperp (k : ℕ) (hk : k < n) : ⟪f.vectors k, x⟫_ℂ = 0 := by
      rw [show x = ((‖T'‖ : ℂ)⁻¹) • T' x by rw [hTx, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul], inner_smul_right]
      change (‖T'‖ : ℂ)⁻¹ * ⟪f.vectors k, T (Q x)⟫_ℂ = 0; rw [hTe x k hk, mul_zero]
    refine ⟨⟨Function.update f.vectors n x, Function.update f.values n ‖T'‖, fun i hi l hl => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi z hz => ?_⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl' | rfl
      · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hl'.ne]; exact f.orthogonal i hi' l hl'
      · rw [Function.update_of_ne hi'.ne, Function.update_self, hxperp i hi', if_neg hi'.ne]
      · rw [Function.update_self, Function.update_of_ne hl'.ne, ← inner_conj_symm, hxperp l hl', map_zero, if_neg hl'.ne']
      · rw [Function.update_self, inner_self_eq_norm_sq_to_K, hx1]; simp
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hi'.ne]; exact f.eigenvector i hi'
      · rw [Function.update_self, Function.update_self]; simpa only [T', ContinuousLinearMap.comp_apply, hQfix x hxperp] using hTx
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [Function.update_of_ne hi'.ne]; exact f.positive i hi'
      · rw [Function.update_self]; exact hM
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [Function.update_of_ne hi'.ne]
        exact f.maximal i hi' z fun l hl => by have h := hz l hl; rwa [Function.update_of_ne (hl.trans hi').ne] at h
      · rw [Function.update_self]
        simpa only [T', ContinuousLinearMap.comp_apply, hQfix z fun l hl => by have h := hz l hl; rwa [Function.update_of_ne hl.ne] at h] using hmax z

theorem neumannEigenvalue_multiplicity_eq {Ω : Set ℂ} (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) {E : ℝ} (hE : 0 ≤ E) :
    (Module.finrank ℂ (neumannEigenspace Ω E) : ℕ∞) =
      {j : ℕ | neumannEigenvalue Ω j = ENNReal.ofReal E}.encard := by
  classical
  refine le_antisymm (finrank_neumannEigenspace_le hb hL hE) ?_
  let S : Set ℕ := {j : ℕ | neumannEigenvalue Ω j = ENNReal.ofReal E}
  have hS : S.Finite := (finite_setOf_neumannEigenvalue_lt hb hL ENNReal.ofReal_ne_top).subset fun j hj => by
    change neumannEigenvalue Ω j = ENNReal.ofReal E at hj
    change neumannEigenvalue Ω j < ENNReal.ofReal (E + 1)
    rw [hj]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hE).mpr (by linarith)
  have : Fintype S := hS.fintype
  obtain ⟨N, hN⟩ := hS.bddAbove
  have hInf : ¬ Module.Finite ℂ (L2 Ω) := fun hF =>
    (neumannEigenvalue_lt_top_of_isOpen hL.1.1 hL.1.2.nonempty (Module.finrank ℂ (L2 Ω))).ne
      (iInf₂_eq_top.mpr fun W hW => (by have := Submodule.finrank_le W; omega : False).elim)
  obtain ⟨f⟩ := exists_posEigFam (neumannResolvent_compact hb hL) (neumannResolvent_isPositive Ω)
    (neumannResolvent_strictPositive hL.1.1) hInf (N + 1)
  have hidx (j : S) : (j : ℕ) < N + 1 := Nat.lt_succ_of_le (hN j.2)
  have hnorm1 {i : ℕ} (hi : i < N + 1) : ‖f.vectors i‖ ^ 2 = 1 := by
    simpa [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re] using congrArg Complex.re (f.orthogonal i hi i hi)
  have hop {i : ℕ} (hi : i < N + 1) : ∃ hd : f.vectors i ∈ (neumannOperator Ω).domain,
      neumannOperator Ω ⟨f.vectors i, hd⟩ = (((f.values i)⁻¹ - 1 : ℝ) : ℂ) • f.vectors i := by
    have hparam : (((f.values i)⁻¹ - 1 : ℝ) : ℂ) + 1 = (f.values i : ℂ)⁻¹ := by push_cast; ring
    exact (neumannOperator_eigen_iff_resolvent hL.1.1 _ (by rw [hparam]; exact inv_ne_zero (by exact_mod_cast (f.positive i hi).ne')) _).mpr
      (by rw [hparam, inv_inv]; exact f.eigenvector i hi)
  have hval_le {i j : ℕ} (hi : i < N + 1) (hj : j < N + 1) (hij : i ≤ j) : f.values j ≤ f.values i := by
    have h := f.maximal i hi (f.vectors j) fun l hl => by rw [f.orthogonal l (hl.trans hi) j hj, if_neg (lt_of_lt_of_le hl hij).ne]
    rw [f.eigenvector j hj, inner_smul_left, f.orthogonal j hj j hj, if_pos rfl, hnorm1 hj] at h; simpa using h
  -- Identify `neumannEigenvalue Ω j = ENNReal.ofReal ((f.values j)⁻¹ - 1)` for every `j < N + 1`
  have heig_eq (j : ℕ) (hj : j < N + 1) : neumannEigenvalue Ω j = ENNReal.ofReal ((f.values j)⁻¹ - 1) := by
    refine le_antisymm ?_ (le_iInf₂ fun W hW => ?_)
    · -- Upper bound from `span {f.vectors 0, ..., f.vectors j}`
      let e : Fin (j + 1) → L2 Ω := fun i => f.vectors i
      let Ev : Fin (j + 1) → ℝ := fun i => (f.values i)⁻¹ - 1
      have he : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun i l => by simpa only [Fin.ext_iff] using f.orthogonal i (by omega) l (by omega)
      choose hd hEigen using fun i : Fin (j + 1) => hop (by omega : (i : ℕ) < N + 1)
      let T : Submodule ℂ (L2 Ω) := Submodule.span ℂ (Set.range e)
      refine (iInf₂_le T (by rw [finrank_span_eq_card he.linearIndependent, Fintype.card_fin])).trans (iSup₂_le fun u hu => iSup_le fun hu0 => ?_)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hu
      let v : (neumannOperator Ω).domain := ∑ i, c i • (⟨e i, hd i⟩ : (neumannOperator Ω).domain)
      have hv : (v : L2 Ω) = u := by simpa only [v, Submodule.coe_sum, Submodule.coe_smul] using hc
      have hAv : neumannOperator Ω v = ∑ i, (c i * (Ev i : ℂ)) • e i := by
        change (neumannOperator Ω).toFun (∑ i, c i • _) = _
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; change c i • neumannOperator Ω ⟨e i, hd i⟩ = _; rw [hEigen i, smul_smul]
      have hquad : (⟪(v : L2 Ω), neumannOperator Ω v⟫_ℂ).re = ∑ i, Ev i * ‖c i‖ ^ 2 := by
        rw [hAv, inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, show ⟪(v : L2 Ω), e i⟫_ℂ = conj (c i) by rw [show (v : L2 Ω) = ∑ i, c i • e i by simp [v]]; exact he.inner_left_fintype c i]
        rw [show (c i * (Ev i : ℂ)) * conj (c i) = ((Ev i * ‖c i‖ ^ 2 : ℝ) : ℂ) by
          rw [show (c i * (Ev i : ℂ)) * conj (c i) = (Ev i : ℂ) * (conj (c i) * c i) by ring, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_mul], Complex.ofReal_re]
      have hnv : ‖(v : L2 Ω)‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
        rw [show (v : L2 Ω) = ∑ i, c i • e i by simp [v]]
        simpa [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, pow_two, Complex.mul_re] using congrArg Complex.re (he.inner_sum c c Finset.univ)
      have hv0 : (v : L2 Ω) ≠ 0 := by rwa [hv]
      obtain ⟨g, hg, hw⟩ := (neumannOperator_weak_representation hL.1.1 (v : L2 Ω) (neumannOperator Ω v)).mp ⟨v.2, rfl⟩
      rw [← hv, rayleigh_eq_ofReal hL.1.1 hv0 hg, show ∑ i, ‖g i‖ ^ 2 = (⟪(v : L2 Ω), neumannOperator Ω v⟫_ℂ).re by simpa [pow_two, Complex.mul_re] using congrArg Complex.re (hw (v : L2 Ω) g hg)]
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hv0))).mpr ?_)
      rw [hquad, hnv, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by
        have h := one_div_le_one_div_of_le (f.positive j hj) (hval_le (by omega : (i : ℕ) < N + 1) hj (Nat.le_of_lt_succ i.2))
        simpa only [Ev, one_div] using sub_le_sub_right h 1) (sq_nonneg _)
    · -- Lower bound via orthogonality to `f.vectors 0, ..., f.vectors (j-1)`
      have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by rw [hW]; omega)
      let coords : W →ₗ[ℂ] (Fin j → ℂ) := { toFun := fun u i => ⟪f.vectors i, (u : L2 Ω)⟫_ℂ, map_add' := fun _ _ => by ext; simp [inner_add_right], map_smul' := fun _ _ => by ext; simp [inner_smul_right] }
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := coords) (by rw [Module.finrank_pi, Fintype.card_fin, hW]; omega))
      have hu0' : (u : L2 Ω) ≠ 0 := fun h => hu0 (Subtype.ext h)
      refine le_trans ?_ (le_iSup₂_of_le (u : L2 Ω) u.2 (le_iSup (fun _ : (u : L2 Ω) ≠ 0 => rayleigh Ω (u : L2 Ω)) hu0'))
      by_cases hR : rayleigh Ω (u : L2 Ω) = ⊤
      · rw [hR]; exact le_top
      obtain ⟨g, hg⟩ : ∃ g, IsWeakGradient Ω (u : L2 Ω) g := by
        by_contra hno
        exact hR (by unfold rayleigh; rw [show neumannEnergy Ω (u : L2 Ω) = ⊤ from iInf₂_eq_top.mpr fun g hg => (hno ⟨g, hg⟩).elim, ENNReal.top_div_of_ne_top (by simp)])
      let v := h1Vector hg; let a := ContinuousLinearMap.adjoint (h1Value Ω) (u : L2 Ω)
      have hU : 0 < ‖(u : L2 Ω)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0')
      have hc : ‖(u : L2 Ω)‖ ^ 2 ≤ ‖v‖ * ‖a‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) v a
        rwa [ContinuousLinearMap.adjoint_inner_right, h1Value_h1Vector, inner_self_eq_norm_sq_to_K,
          ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h
      have ha : ‖a‖ ^ 2 ≤ f.values j * ‖(u : L2 Ω)‖ ^ 2 := by
        have h := f.maximal j hj (u : L2 Ω) fun i hi => congrFun (LinearMap.mem_ker.mp hu) ⟨i, hi⟩
        rw [neumannResolvent_inner, inner_self_eq_norm_sq_to_K] at h; simpa [a, pow_two, Complex.mul_re] using h
      have hUV : ‖(u : L2 Ω)‖ ^ 2 ≤ ‖v‖ ^ 2 * f.values j := le_of_mul_le_mul_right (by
        have h := (by simpa only [mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hc 2 : (‖(u : L2 Ω)‖ ^ 2) ^ 2 ≤ ‖v‖ ^ 2 * ‖a‖ ^ 2).trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
        linarith) hU
      have hV : (f.values j)⁻¹ * ‖(u : L2 Ω)‖ ^ 2 ≤ ‖v‖ ^ 2 := by rw [← div_eq_inv_mul, div_le_iff₀ (f.positive j hj)]; linarith
      have hnorm : ‖v‖ ^ 2 = ‖(u : L2 Ω)‖ ^ 2 + ∑ i, ‖g i‖ ^ 2 := by simpa only [v, h1Value_h1Vector, h1Gradient_h1Vector] using h1_norm_sq Ω v
      rw [rayleigh_eq_ofReal hL.1.1 hu0' hg]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hU).mpr (by rw [hnorm] at hV; nlinarith))
  have hmem (j : S) : f.vectors j ∈ neumannEigenspace Ω E := by
    obtain ⟨hu, hAu⟩ := hop (hidx j)
    have hnn : 0 ≤ (f.values j)⁻¹ - 1 := by
      have h := neumannOperator_nonneg hL.1.1 ⟨f.vectors j, hu⟩
      rw [hAu, inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, hnorm1 (hidx j)] at h
      simpa using h
    have hval : (f.values j)⁻¹ - 1 = E := by
      have h := heig_eq j (hidx j); rw [j.2] at h
      simpa only [ENNReal.toReal_ofReal hE, ENNReal.toReal_ofReal hnn] using congrArg ENNReal.toReal h.symm
    rw [← neumannOperatorEigenspace_eq hL.1.1 E, mem_neumannOperatorEigenspace_iff]
    exact ⟨hu, by simpa only [hval] using hAu⟩
  have hON : Orthonormal ℂ (fun j : S => f.vectors j) := orthonormal_iff_ite.mpr fun i k => by
    simpa only [Subtype.ext_iff] using f.orthogonal i (hidx i) k (hidx k)
  have : FiniteDimensional ℂ (neumannEigenspace Ω E) := finiteDimensional_neumannEigenspace hb hL E
  simpa only [Set.coe_fintypeCard] using ENat.coe_le_coe.mpr ((hON.codRestrict (neumannEigenspace Ω E) hmem).linearIndependent.fintype_card_le_finrank)

end PolyaNeumann

end
