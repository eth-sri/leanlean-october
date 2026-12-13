module

public import RequestProject.AreaTrace
public import RequestProject.SpectralExpansion
public import RequestProject.CutFourier

@[expose] public section

open MeasureTheory Set Filter
open scoped Real Topology ComplexConjugate

noncomputable section

namespace PolyaNeumann

private def traceForm (W : ℝ → Ell2 →L[ℂ] Ell2) (b : ℝ → ℝ) (X : Ell2 →L[ℂ] Ell2) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) *
    (2 * inner ℂ (star (W θ) (basisVec 0)) (X (star (W θ) (basisVec 0))) -
      inner ℂ (star (W θ) (basisVec 1)) (X (star (W θ) (basisVec 1))))

private def tauE (γ : ℝ → ℂ) (Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2) (n : ℕ) (E : ℝ) : ℂ :=
  Complex.I * n * ((1 / 4 : ℂ) * traceForm (Ws E) (areaDensity γ) (monodromy (Ws E) ^ n))

private lemma ii_mul {α : Type*} [NormedRing α] [NormedSpace ℝ α]
    {b : ℝ → α} (hb : AEStronglyMeasurable b volume) {B : ℝ} (hbB : ∀ θ ∈ Icc 0 (2 * π), ‖b θ‖ ≤ B)
    {f : ℝ → α} (hf : ContinuousOn f (Icc 0 (2 * π))) :
    IntervalIntegrable (fun θ => b θ * f θ) volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact Integrable.of_bound (hb.restrict.mul (hf.aestronglyMeasurable measurableSet_Icc)) (B * M)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun θ hθ =>
      (norm_mul_le _ _).trans (mul_le_mul (hbB θ hθ) (hM θ hθ) (norm_nonneg _) ((norm_nonneg _).trans (hbB θ hθ)))))

private lemma monodromy_mem_unitary' {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ) {E : ℝ}
    {W : ℝ → Ell2 →L[ℂ] Ell2} (hW : IsTransport γ E W) : monodromy W ∈ unitary (Ell2 →L[ℂ] Ell2) := by
  rw [monodromy, ← ContinuousLinearMap.star_eq_adjoint]
  exact Unitary.star_mem (transport_mem_unitary hK hW ⟨by positivity, le_rfl⟩)

private lemma hasSum_trace_integral_conj_diagN_mul {W : ℝ → Ell2 →L[ℂ] Ell2}
    (hW : ContinuousOn W (Icc 0 (2 * π))) (hunit : ∀ θ ∈ Icc 0 (2 * π), W θ ∈ unitary (Ell2 →L[ℂ] Ell2))
    {b : ℝ → ℝ} (hb : AEStronglyMeasurable b volume) {B : ℝ} (hbB : ∀ θ ∈ Icc 0 (2 * π), |b θ| ≤ B)
    (X : Ell2 →L[ℂ] Ell2) {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ Ell2) :
    HasSum (fun n => inner ℂ (e n) (((∫ θ in (0 : ℝ)..(2 * π), b θ • (star (W θ) * diagN * W θ)) * X) (e n)))
      (traceForm W b X) := by
  have hint := intervalIntegrable_conj_diagN hW hunit hb hbB
  have hbc : AEStronglyMeasurable (fun θ => (b θ : ℂ)) volume := Complex.continuous_ofReal.comp_aestronglyMeasurable hb
  have hbBc : ∀ θ ∈ Icc 0 (2 * π), ‖(b θ : ℂ)‖ ≤ B := fun θ hθ => by simpa [Real.norm_eq_abs] using hbB θ hθ
  have huc (j : ℕ) : ContinuousOn (fun θ => star (W θ) (basisVec j)) (Icc 0 (2 * π)) := hW.star.clm_apply continuousOn_const
  have hXc (j : ℕ) : ContinuousOn (fun θ => ContinuousLinearMap.adjoint X (star (W θ) (basisVec j))) (Icc 0 (2 * π)) :=
    (ContinuousLinearMap.adjoint X).continuous.comp_continuousOn (huc j)
  have hS (j : ℕ) : HasSum (fun n => ∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) *
      (inner ℂ (ContinuousLinearMap.adjoint X (star (W θ) (basisVec j))) (e n) * inner ℂ (e n) (star (W θ) (basisVec j))))
      (∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) * inner ℂ (star (W θ) (basisVec j)) (X (star (W θ) (basisVec j)))) := by
    have hsub : uIoc 0 (2 * π) ⊆ Icc 0 (2 * π) := by rw [uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
    have : SecondCountableTopologyEither ℝ Ell2 := secondCountableTopologyEither_of_left _ _
    have hparse (v : Ell2) : HasSum (fun n => ‖inner ℂ (e n) v‖ ^ 2) (‖v‖ ^ 2) := by
      have h := Complex.hasSum_re (e.hasSum_inner_mul_inner v v)
      rw [inner_self_eq_norm_sq_to_K] at h
      convert h using 1
      · funext i; rw [← inner_conj_symm (e i) v, RCLike.norm_conj, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · simp [← Complex.ofReal_pow]
    let v := fun θ => ContinuousLinearMap.adjoint X (star (W θ) (basisVec j))
    let w := fun θ => star (W θ) (basisVec j)
    have hgs (θ : ℝ) : HasSum (fun n => |b θ| * ((‖inner ℂ (e n) (v θ)‖ ^ 2 + ‖inner ℂ (e n) (w θ)‖ ^ 2) / 2))
        (|b θ| * ((‖v θ‖ ^ 2 + ‖w θ‖ ^ 2) / 2)) := (((hparse _).add (hparse _)).div_const 2).mul_left _
    have hGi : IntervalIntegrable (fun θ => |b θ| * ((‖v θ‖ ^ 2 + ‖w θ‖ ^ 2) / 2)) volume 0 (2 * π) :=
      ii_mul hb.norm (fun θ hθ => by simpa [Real.norm_eq_abs] using hbB θ hθ) ((((hXc j).norm.pow 2).add ((huc j).norm.pow 2)).div_const 2)
    have hvm : AEStronglyMeasurable v (volume.restrict (uIoc 0 (2 * π))) := ((hXc j).aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hwm : AEStronglyMeasurable w (volume.restrict (uIoc 0 (2 * π))) := ((huc j).aestronglyMeasurable measurableSet_Icc).mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa only [v, w, ContinuousLinearMap.adjoint_inner_left] using intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := fun n θ => (b θ : ℂ) * (inner ℂ (v θ) (e n) * inner ℂ (e n) (w θ)))
      (fun n θ => |b θ| * ((‖inner ℂ (e n) (v θ)‖ ^ 2 + ‖inner ℂ (e n) (w θ)‖ ^ 2) / 2))
      (fun n => hbc.restrict.mul ((hvm.inner aestronglyMeasurable_const).mul (aestronglyMeasurable_const.inner hwm)))
      (fun n => Eventually.of_forall fun θ _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [norm_mul, norm_inner_symm (v θ) (e n)]; nlinarith [sq_nonneg (‖inner ℂ (e n) (v θ)‖ - ‖inner ℂ (e n) (w θ)‖)])
      (Eventually.of_forall fun θ _ => (hgs θ).summable)
      (hGi.congr fun θ _ => (hgs θ).tsum_eq.symm)
      (Eventually.of_forall fun θ _ => (e.hasSum_inner_mul_inner (v θ) (w θ)).mul_left _)
  have hI (j : ℕ) (n : ι) : IntervalIntegrable (fun θ => (b θ : ℂ) * (inner ℂ (ContinuousLinearMap.adjoint X (star (W θ) (basisVec j))) (e n) * inner ℂ (e n) (star (W θ) (basisVec j)))) volume 0 (2 * π) :=
    ii_mul hbc hbBc (((hXc j).inner (continuousOn_const (c := e n))).mul ((continuousOn_const (c := e n)).inner (huc j)))
  have h1 (n : ι) : inner ℂ (e n) (((∫ θ in (0 : ℝ)..(2 * π), b θ • (star (W θ) * diagN * W θ)) * X) (e n)) =
      2 * (∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) * (inner ℂ (ContinuousLinearMap.adjoint X (star (W θ) (basisVec 0))) (e n) * inner ℂ (e n) (star (W θ) (basisVec 0)))) -
      ∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) * (inner ℂ (ContinuousLinearMap.adjoint X (star (W θ) (basisVec 1))) (e n) * inner ℂ (e n) (star (W θ) (basisVec 1))) := by
    let L : (Ell2 →L[ℂ] Ell2) →L[ℂ] ℂ := (innerSL ℂ (e n)).comp (ContinuousLinearMap.apply ℂ Ell2 (X (e n)))
    change L (∫ θ in (0 : ℝ)..(2 * π), b θ • (star (W θ) * diagN * W θ)) = _
    rw [← L.intervalIntegral_comp_comm hint, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hI 0 n).const_mul 2) (hI 1 n)]
    congr 1; funext θ
    have k1 (j : ℕ) : inner ℂ (lp.single 2 j (1 : ℂ)) (W θ (X (e n))) = inner ℂ (ContinuousLinearMap.adjoint X (ContinuousLinearMap.adjoint (W θ) (lp.single 2 j (1 : ℂ)))) (e n) := by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    have k2 (j : ℕ) : inner ℂ (W θ (e n)) (lp.single 2 j (1 : ℂ)) = inner ℂ (e n) (ContinuousLinearMap.adjoint (W θ) (lp.single 2 j (1 : ℂ))) := by
      rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (e n) ((b θ • (star (W θ) * diagN * W θ)) (X (e n))) = _
    rw [ContinuousLinearMap.smul_apply, real_smul_eq_coe_smul_ell2, inner_smul_right, ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    simp only [diagN, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply, inner_sub_right, inner_smul_right, basisVec]
    rw [k1 0, k1 1, k2 0, k2 1]; ring
  simp_rw [h1]
  have hJ (j : ℕ) : IntervalIntegrable (fun θ => (b θ : ℂ) * inner ℂ (star (W θ) (basisVec j)) (X (star (W θ) (basisVec j)))) volume 0 (2 * π) :=
    ii_mul hbc hbBc ((huc j).inner (X.continuous.comp_continuousOn (huc j)))
  have hT : traceForm W b X = 2 * (∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) * inner ℂ (star (W θ) (basisVec 0)) (X (star (W θ) (basisVec 0)))) -
      ∫ θ in (0 : ℝ)..(2 * π), (b θ : ℂ) * inner ℂ (star (W θ) (basisVec 1)) (X (star (W θ) (basisVec 1))) := by
    rw [traceForm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hJ 0).const_mul 2) (hJ 1)]
    congr 1; funext θ; ring
  rw [hT]; exact ((hS 0).mul_left 2).sub (hS 1)

private lemma hasDerivAt_monodromy_pow {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2} (hWs : ∀ E, IsTransport γ E (Ws E))
    {E : ℝ} (hE : 0 < E) (n : ℕ) :
    HasDerivAt (fun E => monodromy (Ws E) ^ n)
      (Complex.I • ∑ j ∈ Finset.range n, monodromy (Ws E) ^ j * curvatureOp γ (Ws E) * monodromy (Ws E) ^ (n - j)) E := by
  induction n with
  | zero => simpa using hasDerivAt_const E (1 : Ell2 →L[ℂ] Ell2)
  | succ n ih =>
    have h := ih.mul (hasDerivAt_monodromy_energy hK hclosed hWs hE)
    rw [show (fun E => monodromy (Ws E) ^ n) * (fun E => monodromy (Ws E)) = fun E => monodromy (Ws E) ^ (n + 1) from funext fun _ => pow_succ _ _] at h
    refine h.congr_deriv (Eq.symm ?_)
    rw [Finset.sum_range_succ, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.sum_mul, Nat.add_sub_cancel_left, pow_one]
    congr 1
    · exact Finset.sum_congr rfl fun j hj => by rw [Nat.sub_add_comm (Finset.mem_range.mp hj).le, pow_succ]; simp only [smul_mul_assoc, mul_assoc]
    · rw [mul_smul_comm, mul_assoc]

private lemma traceBound_deriv_pow {T U : Ell2 →L[ℂ] Ell2} {C : ℝ} (hT : TraceBound T C)
    (hU : U ∈ unitary (Ell2 →L[ℂ] Ell2)) (n : ℕ) :
    TraceBound (Complex.I • ∑ j ∈ Finset.range n, U ^ j * T * U ^ (n - j)) (n * C) := by
  have hs (m : ℕ) (hm : m ≤ n) : TraceBound (∑ j ∈ Finset.range m, U ^ j * T * U ^ (n - j)) (m * C) := by
    induction m with
    | zero => simpa using TraceBound.zero
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      exact (ih (by omega)).add ((hT.unitary_mul (pow_mem hU m)).mul_unitary (pow_mem hU _))
  simpa [Complex.norm_I] using (hs n le_rfl).smul Complex.I

private lemma hasSum_trace_deriv_monodromy_pow {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    {Ws : ℝ → ℝ → Ell2 →L[ℂ] Ell2} (hWs : ∀ E, IsTransport γ E (Ws E)) (E : ℝ) (n : ℕ)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℂ Ell2) :
    HasSum (fun m => inner ℂ (e m) ((Complex.I • ∑ j ∈ Finset.range n,
        monodromy (Ws E) ^ j * curvatureOp γ (Ws E) * monodromy (Ws E) ^ (n - j)) (e m)))
      (tauE γ Ws n E) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π)) (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      HasSum (fun m => inner ℂ (e m) ((monodromy (Ws E) ^ j * curvatureOp γ (Ws E) * monodromy (Ws E) ^ (n - j)) (e m)))
        ((1 / 4 : ℂ) * traceForm (Ws E) (areaDensity γ) (monodromy (Ws E) ^ n)) := by
    let W := Ws E; let U := monodromy W; let V := U ^ j
    have hU := monodromy_mem_unitary' hK (hWs E)
    have hV : V ∈ unitary (Ell2 →L[ℂ] Ell2) := pow_mem hU j
    have hVX : V * U ^ n = U ^ n * V := by dsimp [V]; rw [← pow_add, ← pow_add, add_comm]
    have hpow : U ^ (n - j) = star V * U ^ n := by
      dsimp [V]; rw [← Nat.add_sub_cancel' (Finset.mem_range.mp hj).le, pow_add, ← mul_assoc,
        Unitary.star_mul_self_of_mem hV, one_mul, Nat.add_sub_cancel' (Finset.mem_range.mp hj).le]
    let W' := fun θ => W θ * star V
    have hint := intervalIntegrable_conj_diagN (hWs E).1 (fun _ hθ => transport_mem_unitary hK (hWs E) hθ)
      (areaDensity_aestronglyMeasurable hK.continuous) (fun _ hθ => abs_areaDensity_le hK hR hθ)
    let L : (Ell2 →L[ℂ] Ell2) →L[ℝ] (Ell2 →L[ℂ] Ell2) :=
      (ContinuousLinearMap.mul ℝ (Ell2 →L[ℂ] Ell2) V).comp ((ContinuousLinearMap.mul ℝ (Ell2 →L[ℂ] Ell2)).flip (star V))
    have hconj : V * curvatureOp γ W * U ^ (n - j) = (1 / 4 : ℝ) •
        ((∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ • (star (W' θ) * diagN * W' θ)) * U ^ n) := by
      rw [hpow, curvatureOp, mul_smul_comm, smul_mul_assoc, ← mul_assoc]; congr 2
      rw [mul_assoc V]
      change L (∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ • (star (W θ) * diagN * W θ)) = _
      rw [← L.intervalIntegral_comp_comm hint]
      congr 1; funext θ; change V * ((areaDensity γ θ • (star (W θ) * diagN * W θ)) * star V) = _
      rw [smul_mul_assoc, mul_smul_comm]; congr 1; simp only [W', star_mul, star_star, mul_assoc]
    have hW'c : ContinuousOn W' (Icc 0 (2 * π)) := (hWs E).1.mul continuousOn_const
    have h := (hasSum_trace_integral_conj_diagN_mul hW'c
      (fun _ hθ => Submonoid.mul_mem _ (transport_mem_unitary hK (hWs E) hθ) (Unitary.star_mem hV))
      (areaDensity_aestronglyMeasurable hK.continuous) (fun _ hθ => abs_areaDensity_le hK hR hθ) (U ^ n) e).mul_left ((1 / 4 : ℝ) : ℂ)
    have htf : traceForm W' (areaDensity γ) (U ^ n) = traceForm W (areaDensity γ) (U ^ n) := by
      unfold traceForm; congr 1; funext θ
      have key (u : Ell2) : inner ℂ (star (W' θ) u) ((U ^ n) (star (W' θ) u)) = inner ℂ (star (W θ) u) ((U ^ n) (star (W θ) u)) := by
        simp only [W', star_mul, star_star, ContinuousLinearMap.mul_apply]
        rw [← ContinuousLinearMap.mul_apply (U ^ n) V, ← hVX, ContinuousLinearMap.mul_apply,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← ContinuousLinearMap.mul_apply (star V) V, Unitary.star_mul_self_of_mem hV, ContinuousLinearMap.one_apply]
      rw [key, key]
    rw [htf] at h; push_cast at h; rw [hconj]
    convert h using 2 with m
    rw [ContinuousLinearMap.smul_apply, real_smul_eq_coe_smul_ell2, inner_smul_right]; push_cast; ring
  have h := (hasSum_sum hterm).mul_left Complex.I
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  convert h using 1
  · funext m; rw [ContinuousLinearMap.smul_apply, inner_smul_right, ContinuousLinearMap.sum_apply, inner_sum]
  · rw [tauE]; ring

private lemma hasSum_re_inner_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (hC : IsCompactOperator ⇑(U - 1))
    (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖) (h1 : HasSum (fun n : ℕ => 2 * (a n).re) 1)
    (hz : ∀ p : EigIdx U, HasSum (fun n : ℕ => 2 * (a n * (p.1 : ℂ) ^ n).re) 1) (u : H) :
    HasSum (fun n : ℕ => 2 * (a n * inner ℂ u ((U ^ n) u)).re) (‖u‖ ^ 2) := by
  let w : EigIdx U → ℝ := fun p => ‖inner ℂ (eigVec U p) u‖ ^ 2
  have hws : Summable w := (orthonormal_eigVec hU).inner_products_summable u
  let F : ℕ × EigIdx U → ℝ := fun q => 2 * (a q.1 * ((q.2.1 : ℂ) ^ q.1 - 1)).re * w q.2
  have hFs : Summable F := ((ha.mul_of_nonneg hws (fun _ => norm_nonneg _) (fun _ => by positivity)).mul_left 4).of_norm_bounded fun q => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ w q.2)]
    have h2 : ‖(q.2.1 : ℂ) ^ q.1 - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_pow, norm_eigVal hU, one_pow, norm_one]; norm_num)
    have h1' : |(a q.1 * ((q.2.1 : ℂ) ^ q.1 - 1)).re| ≤ ‖a q.1‖ * 2 :=
      (Complex.abs_re_le_norm _).trans (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    nlinarith [show 0 ≤ w q.2 by positivity]
  have hz0 : ∑' q, F q = 0 := (hasSum_zero.unique (((Equiv.prodComm (EigIdx U) ℕ).hasSum_iff.mpr hFs.hasSum).prod_fiberwise fun p => by
    have h := ((hz p).sub h1).mul_right (w p); simp only [sub_self, zero_mul] at h
    convert h using 2 with n; simp only [F, Function.comp_apply, Equiv.prodComm_apply, Prod.swap, mul_sub, mul_one, Complex.sub_re])).symm
  have h2 := hFs.hasSum.prod_fiberwise fun n => by
    have h := hasSum_inner_pow_sub_one hU hC n u u
    rw [show inner ℂ u ((U ^ n - 1) u) = inner ℂ u ((U ^ n) u) - ((‖u‖ ^ 2 : ℝ) : ℂ) by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl] at h
    convert (Complex.hasSum_re (h.mul_left (a n))).mul_left 2 using 2 with p
    have hprod : inner ℂ (eigVec U p) u * inner ℂ u (eigVec U p) = (w p : ℂ) := by
      rw [← inner_conj_symm u (eigVec U p), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [F]; rw [mul_assoc ((p.1 : ℂ) ^ n - 1), hprod, ← mul_assoc, Complex.re_mul_ofReal]; ring
  rw [hz0] at h2
  have h3 := (h1.mul_right (‖u‖ ^ 2)).add h2; rw [one_mul, add_zero] at h3
  convert h3 using 2 with n; rw [mul_sub, Complex.sub_re, Complex.re_mul_ofReal]; ring

private lemma norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z ^ (n + 1) - 1 = z * (z ^ n - 1) + (z - 1) by ring, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, hz, one_mul]; exact ih) le_rfl)

theorem cutPhaseSum_monodromyAt_sub' {γ : ℝ → ℂ} {K : NNReal} (hK : LipschitzWith K γ)
    (hclosed : γ (2 * π) = γ 0) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 2 * π) (E₁ E₂ : ℝ)
    (h1 : 0 < E₁) (h12 : E₁ ≤ E₂)
    (hcut : ∀ E ∈ Set.Icc E₁ E₂, Complex.exp (ε * Complex.I) ∉ spectrum ℂ (monodromyAt γ E)) :
    cutPhaseSum ε (monodromyAt γ E₂) - cutPhaseSum ε (monodromyAt γ E₁) =
      (E₂ - E₁) * ((1 / 4) * ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ) := by
  -- 1. Uniform cut neighborhood `r > 0`
  obtain ⟨r, hr, hr1, hrE⟩ : ∃ r, 0 < r ∧ r ≤ ‖1 - Complex.exp (ε * Complex.I)‖ ∧
      ∀ E ∈ Icc E₁ E₂, ∀ (z : ℂ) (v : Ell2), v ≠ 0 → monodromyAt γ E v = z • v →
        r ≤ ‖z - Complex.exp (ε * Complex.I)‖ := by
    let w := Complex.exp (ε * Complex.I)
    let G : ℝ × ℂ → Ell2 →L[ℂ] Ell2 := fun q => algebraMap ℂ _ q.2 - monodromyAt γ q.1
    have hGc : ContinuousOn G (Ioi 0 ×ˢ univ) := fun q hq =>
      (((continuous_algebraMap ℂ (Ell2 →L[ℂ] Ell2)).continuousAt.comp continuousAt_snd).sub
        ((continuousAt_monodromyAt hK hclosed hq.1).comp continuousAt_fst)).continuousWithinAt
    obtain ⟨δ, hδ, hδO⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
      (hGc.isOpen_inter_preimage (isOpen_Ioi.prod isOpen_univ) Units.isOpen)
      (by rintro ⟨E, z⟩ ⟨hE, rfl⟩; exact ⟨⟨h1.trans_le hE.1, mem_univ _⟩, spectrum.notMem_iff.mp (hcut E hE)⟩)
    have hw1 : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h.symm
      have h2 : ε = n * (2 * π) := by simpa using congrArg Complex.im hn
      rcases lt_trichotomy n 0 with hn0 | rfl | hn0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
        nlinarith [Real.pi_pos]
      · simp at h2; linarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        nlinarith [Real.pi_pos])
    refine ⟨min δ ‖1 - w‖, lt_min hδ hw1, min_le_right _ _, fun E hE z v hv hUv => (min_le_left _ _).trans (le_of_not_gt fun hlt => ?_)⟩
    have hmem : (E, z) ∈ Metric.thickening δ (Icc E₁ E₂ ×ˢ ({w} : Set ℂ)) :=
      Metric.mem_thickening_iff.mpr ⟨(E, w), ⟨hE, mem_singleton _⟩, by rw [Prod.dist_eq, dist_self, dist_eq_norm]; simpa using hlt⟩
    obtain ⟨u, hu⟩ := (hδO hmem).2
    have h0 : G (E, z) v = 0 := by simp [G, Algebra.algebraMap_eq_smul_one, hUv]
    exact hv (calc v = ((↑u⁻¹ : Ell2 →L[ℂ] Ell2) * ↑u) v := by rw [Units.inv_mul]; rfl
      _ = 0 := by rw [ContinuousLinearMap.mul_apply, hu, h0, map_zero])
  obtain ⟨c, hc, hcF⟩ := exists_cutFourier hε0 hε hr
  choose Ws hWs using fun E => transport_exists_of_lipschitz γ hK E
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * π)) (f := fun θ => γ θ - γ 0) (hK.continuous.sub continuous_const).continuousOn
  let C0 : ℝ := 1 / 4 * ((R * K * 3) * (2 * π))
  let τ₀ : ℝ := (1 / 4) * ∫ θ in (0 : ℝ)..(2 * π), areaDensity γ θ
  let e : HilbertBasis ℕ ℂ Ell2 := default
  let T : ℕ → ℝ → ℂ := fun n E => ∑' p : EigIdx (monodromy (Ws E)), ((p.1 : ℂ) ^ n - 1)
  have hfar (E : ℝ) (hE : E ∈ Icc E₁ E₂) (p : EigIdx (monodromy (Ws E))) :
      ‖(p.1 : ℂ)‖ = 1 ∧ r ≤ ‖(p.1 : ℂ) - Complex.exp (ε * Complex.I)‖ := by
    have hU := monodromy_mem_unitary' hK (hWs E)
    exact ⟨norm_eigVal hU p, hrE E hE _ (eigVec _ p) ((orthonormal_eigVec hU).ne_zero p) (by rw [monodromyAt_eq hK (hWs E)]; exact eigVec_eigen _ p)⟩
  have hE0 (E : ℝ) (hE : E ∈ Icc E₁ E₂) : 0 ≤ E := (h1.trans_le hE.1).le
  -- 2. Per-energy Fourier expansion of the cut phase sum
  have hper (E : ℝ) (hE : E ∈ Icc E₁ E₂) :
      (∀ n : ℕ, HasSum (fun m => inner ℂ (e m) ((monodromy (Ws E) ^ n - 1) (e m))) (T n E)) ∧
      HasSum (fun n : ℕ => 2 * (c n * T n E).re) (cutPhaseSum ε (monodromyAt γ E)) := by
    rw [monodromyAt_eq hK (hWs E)]
    let U := monodromy (Ws E)
    have hU := monodromy_mem_unitary' hK (hWs E)
    have hC := isCompactOperator_monodromy_sub_one hK hclosed (hE0 E hE) (hWs E)
    have hs : Summable (fun p : EigIdx U => ‖(p.1 : ℂ) - 1‖) :=
      (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun _ => (hasSum_fintype _).summable,
        (summable_eigenMult_monodromy hK hclosed (hE0 E hE) (hWs E)).congr fun z => by rw [tsum_fintype]; simp [U, Finset.sum_const, nsmul_eq_mul]⟩
    have hz := norm_eigVal hU
    refine ⟨fun n => hasSum_trace_pow_sub_one hU hC e n (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => norm_pow_sub_one_le (hz p) n) (hs.mul_left _)), ?_⟩
    let F : EigIdx U × ℕ → ℝ := fun q => 2 * (c q.2 * ((q.1.1 : ℂ) ^ q.2 - 1)).re
    have hFs : Summable F := Summable.of_norm_bounded (by simpa only [mul_assoc] using (hs.mul_of_nonneg hc (fun _ => norm_nonneg _) (fun _ => by positivity)).mul_left 2) fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      have h1' := Complex.abs_re_le_norm (c q.2 * ((q.1.1 : ℂ) ^ q.2 - 1)); rw [norm_mul] at h1'
      have h3 := mul_le_mul_of_nonneg_left (norm_pow_sub_one_le (hz q.1) q.2) (norm_nonneg (c q.2)); nlinarith
    have h1' := hFs.hasSum.prod_fiberwise fun p => (hcF _ (hfar E hE p).1 (hfar E hE p).2).1
    have h2' := ((Equiv.prodComm ℕ (EigIdx U)).hasSum_iff.mpr hFs.hasSum).prod_fiberwise fun n => by
      have hpow := (Summable.of_norm_bounded (hs.mul_left (n : ℝ)) fun p => norm_pow_sub_one_le (hz p) n).hasSum
      exact (Complex.hasSum_re (hpow.mul_left (c n))).mul_left 2
    have hcs : cutPhaseSum ε U = ∑' p : EigIdx U, argCut ε p.1 := by
      rw [h1'.summable.tsum_sigma' (fun _ => (hasSum_fintype _).summable), cutPhaseSum]
      congr 1; funext z; rw [tsum_fintype, cutPhaseTerm]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcs, h1'.tsum_eq]; exact h2'
  -- 3. Integrated trace identity for each `n`
  have hint (n : ℕ) : IntervalIntegrable (tauE γ Ws n) volume E₁ E₂ ∧ T n E₂ - T n E₁ = ∫ E in E₁..E₂, tauE γ Ws n E := by
    let D : ℝ → Ell2 →L[ℂ] Ell2 := fun E => Complex.I • ∑ j ∈ Finset.range n, monodromy (Ws E) ^ j * curvatureOp γ (Ws E) * monodromy (Ws E) ^ (n - j)
    have hTB (E : ℝ) : TraceBound (D E) (n * C0) := traceBound_deriv_pow (traceBound_curvatureOp hK hR (hWs E)) (monodromy_mem_unitary' hK (hWs E)) n
    let g : ℕ → ℝ → ℂ := fun m E => inner ℂ (e m) ((monodromy (Ws E) ^ n) (e m))
    let d : ℕ → ℝ → ℂ := fun m E => inner ℂ (e m) (D E (e m))
    have hgd (m : ℕ) (E : ℝ) (hE : 0 < E) : HasDerivAt (g m) (d m E) E :=
      (((innerSL ℂ (e m)).comp (ContinuousLinearMap.apply ℂ Ell2 (e m))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt E
        (hasDerivAt_monodromy_pow hK hclosed hWs hE n)
    have hpart (M : ℕ) (E : ℝ) : ‖∑ m ∈ Finset.range M, d m E‖ ≤ n * C0 := by
      have h := hTB E (Fin M) (fun i => e i) (fun i => e i) (e.orthonormal.comp _ fun _ _ h => Fin.val_injective h) (e.orthonormal.comp _ fun _ _ h => Fin.val_injective h)
      rwa [Fin.sum_univ_eq_sum_range (fun m => d m E)] at h
    have : SecondCountableTopologyEither ℝ ℂ := secondCountableTopologyEither_of_left _ _
    have hdm (m : ℕ) : AEStronglyMeasurable (d m) (volume.restrict (uIoc E₁ E₂)) :=
      (stronglyMeasurable_deriv (g m)).aestronglyMeasurable.congr ((ae_restrict_iff' measurableSet_uIoc).mpr
        (Eventually.of_forall fun E hE => (hgd m E (by rw [uIoc_of_le h12] at hE; exact h1.trans hE.1)).deriv))
    have hdi (m : ℕ) : IntervalIntegrable (d m) volume E₁ E₂ :=
      IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (n : ℝ) * C0)) (hdm m) (Eventually.of_forall fun E => by
        simpa [d] using hTB E Unit (fun _ => e m) (fun _ => e m) (e.orthonormal.comp _ fun _ _ _ => Subsingleton.elim _ _) (e.orthonormal.comp _ fun _ _ _ => Subsingleton.elim _ _))
    have hS (M : ℕ) : ∫ E in E₁..E₂, (∑ m ∈ Finset.range M, d m E) = ∑ m ∈ Finset.range M, (g m E₂ - g m E₁) := by
      rw [intervalIntegral.integral_finset_sum fun m _ => hdi m]
      exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun E hE => hgd m E (by rw [uIcc_of_le h12] at hE; exact h1.trans_le hE.1)) (hdi m)
    have hlimT : Tendsto (fun M => ∑ m ∈ Finset.range M, (g m E₂ - g m E₁)) atTop (𝓝 (T n E₂ - T n E₁)) := by
      convert (((hper E₂ ⟨h12, le_rfl⟩).1 n).sub ((hper E₁ ⟨le_rfl, h12⟩).1 n)).tendsto_sum_nat using 3 with M m
      simp only [g, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_right]; ring
    have hlimS (E : ℝ) (_ : E ∈ uIoc E₁ E₂) : Tendsto (fun M => ∑ m ∈ Finset.range M, d m E) atTop (𝓝 (tauE γ Ws n E)) :=
      (hasSum_trace_deriv_monodromy_pow hK hWs E n e).tendsto_sum_nat
    have hlimI := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (n : ℝ) * C0)
      (Eventually.of_forall fun M => Finset.aestronglyMeasurable_fun_sum _ fun m _ => hdm m)
      (Eventually.of_forall fun M => Eventually.of_forall fun E _ => hpart M E) intervalIntegrable_const (Eventually.of_forall hlimS)
    simp_rw [hS] at hlimI
    exact ⟨IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (n : ℝ) * C0))
      (aestronglyMeasurable_of_tendsto_ae atTop (fun M => Finset.aestronglyMeasurable_fun_sum _ fun m _ => hdm m)
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall hlimS)))
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun E hE => le_of_tendsto' (hlimS E hE).norm (fun M => hpart M E))),
      tendsto_nhds_unique hlimT hlimI⟩
  -- 4. Sum both sides over `n`
  have hL : HasSum (fun n : ℕ => ∫ E in E₁..E₂, 2 * (c n * tauE γ Ws n E).re)
      (cutPhaseSum ε (monodromyAt γ E₂) - cutPhaseSum ε (monodromyAt γ E₁)) := by
    convert (hper E₂ ⟨h12, le_rfl⟩).2.sub (hper E₁ ⟨le_rfl, h12⟩).2 using 1
    funext n
    have h := Complex.reCLM.intervalIntegral_comp_comm ((hint n).1.const_mul (c n))
    simp only [Complex.reCLM_apply] at h
    rw [intervalIntegral.integral_const_mul, h, intervalIntegral.integral_const_mul, ← (hint n).2, mul_sub, Complex.sub_re]; ring
  have hR' : HasSum (fun n : ℕ => ∫ E in E₁..E₂, 2 * (c n * tauE γ Ws n E).re) (∫ _ in E₁..E₂, τ₀) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => 2 * (n * ‖c n‖) * C0)
      (fun n => (continuous_const.mul Complex.continuous_re).comp_aestronglyMeasurable (intervalIntegrable_iff.mp ((hint n).1.const_mul (c n))).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun E _ => ?_) (Eventually.of_forall fun _ _ => (hc.mul_left 2).mul_right C0) intervalIntegrable_const
      (Eventually.of_forall fun E hE => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_two]
      have hnt : ‖tauE γ Ws n E‖ ≤ n * C0 := le_of_tendsto' (hasSum_trace_deriv_monodromy_pow hK hWs E n e).tendsto_sum_nat.norm fun M => by
        have h := (traceBound_deriv_pow (traceBound_curvatureOp hK hR (hWs E)) (monodromy_mem_unitary' hK (hWs E)) n)
          (Fin M) (fun i => e i) (fun i => e i) (e.orthonormal.comp _ fun _ _ h => Fin.val_injective h) (e.orthonormal.comp _ fun _ _ h => Fin.val_injective h)
        rwa [Fin.sum_univ_eq_sum_range (fun m => inner ℂ (e m) ((Complex.I • ∑ j ∈ Finset.range n, monodromy (Ws E) ^ j * curvatureOp γ (Ws E) * monodromy (Ws E) ^ (n - j)) (e m)))] at h
      have h1' := Complex.abs_re_le_norm (c n * tauE γ Ws n E); rw [norm_mul] at h1'
      have h3 := mul_le_mul_of_nonneg_left hnt (norm_nonneg (c n)); nlinarith
    · -- `∑_n 2 Re(c_n tauE n E) = τ₀`
      have hEI : E ∈ Icc E₁ E₂ := by rw [uIoc_of_le h12] at hE; exact Ioc_subset_Icc_self hE
      have hsub : uIoc 0 (2 * π) ⊆ Icc 0 (2 * π) := by rw [uIoc_of_le (by positivity)]; exact Ioc_subset_Icc_self
      let W := Ws E; let U := monodromy W; let b := areaDensity γ
      have hU := monodromy_mem_unitary' hK (hWs E)
      have hC := isCompactOperator_monodromy_sub_one hK hclosed (hE0 E hEI) (hWs E)
      have hb := areaDensity_aestronglyMeasurable hK.continuous
      have hbB : ∀ θ ∈ Icc 0 (2 * π), |b θ| ≤ R * K := fun _ hθ => abs_areaDensity_le hK hR hθ
      let a : ℕ → ℂ := fun n => Complex.I * n * c n
      have has : Summable fun n => ‖a n‖ := hc.congr fun n => by simp [a, norm_mul, Complex.norm_I]
      have h1a : HasSum (fun n : ℕ => 2 * (a n).re) 1 := by simpa [a] using (hcF 1 (by simp) hr1).2
      have hza (p : EigIdx U) : HasSum (fun n : ℕ => 2 * (a n * (p.1 : ℂ) ^ n).re) 1 := (hcF _ (hfar E hEI p).1 (hfar E hEI p).2).2
      let u : ℕ → ℝ → Ell2 := fun j θ => star (W θ) (basisVec j)
      have huc (j : ℕ) : ContinuousOn (u j) (Icc 0 (2 * π)) := (hWs E).1.star.clm_apply continuousOn_const
      have hun (j : ℕ) (θ : ℝ) (hθ : θ ∈ Icc 0 (2 * π)) : ‖u j θ‖ = 1 := by
        dsimp [u]; rw [ContinuousLinearMap.star_eq_adjoint]; exact norm_adjoint_unitary_basisVec (transport_mem_unitary hK (hWs E) hθ) j
      let f : ℕ → ℝ → ℂ := fun n θ => (b θ : ℂ) * (2 * inner ℂ (u 0 θ) ((U ^ n) (u 0 θ)) - inner ℂ (u 1 θ) ((U ^ n) (u 1 θ)))
      have hfi (n : ℕ) : IntervalIntegrable (f n) volume 0 (2 * π) :=
        ii_mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hb) (fun θ hθ => by simpa [Real.norm_eq_abs] using hbB θ hθ)
          ((continuousOn_const.mul ((huc 0).inner ((U ^ n).continuous.comp_continuousOn (huc 0)))).sub ((huc 1).inner ((U ^ n).continuous.comp_continuousOn (huc 1))))
      let G : ℕ → ℝ → ℝ := fun n θ => 2 * (a n * f n θ).re
      have hterm (n : ℕ) : 2 * (c n * tauE γ Ws n E).re = (1 / 4) * ∫ θ in (0 : ℝ)..(2 * π), G n θ := by
        have hGi : ∫ θ in (0 : ℝ)..(2 * π), G n θ = 2 * (a n * traceForm W b (U ^ n)).re := by
          change _ = 2 * (a n * ∫ θ in (0 : ℝ)..(2 * π), f n θ).re
          rw [← intervalIntegral.integral_const_mul, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm ((hfi n).const_mul (a n)), ← intervalIntegral.integral_const_mul]; rfl
        rw [hGi, tauE, show c n * (Complex.I * n * ((1 / 4 : ℂ) * traceForm W b (U ^ n))) = ((1 / 4 : ℝ) : ℂ) * (a n * traceForm W b (U ^ n)) by dsimp [a]; push_cast; ring, Complex.re_ofReal_mul]; ring
      simp_rw [hterm]
      refine HasSum.mul_left _ (intervalIntegral.hasSum_integral_of_dominated_convergence (fun n θ => |b θ| * (6 * ‖a n‖))
        (fun n => (Complex.continuous_re.comp_aestronglyMeasurable (intervalIntegrable_iff.mp ((hfi n).const_mul (a n))).aestronglyMeasurable).const_mul 2)
        (fun n => Eventually.of_forall fun θ hθ => ?_)
        (Eventually.of_forall fun θ _ => ((has.hasSum.mul_left 6).mul_left |b θ|).summable)
        ((ii_mul hb.norm (fun θ hθ => by simpa [Real.norm_eq_abs] using hbB θ hθ) continuousOn_const).congr fun θ _ => ((has.hasSum.mul_left 6).mul_left |b θ|).tsum_eq.symm)
        (Eventually.of_forall fun θ hθ => ?_))
      · have hθ' := hsub hθ
        have hk (j : ℕ) : ‖inner ℂ (u j θ) ((U ^ n) (u j θ))‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by
          rw [hun j θ hθ', one_mul]; exact ((U ^ n).le_opNorm _).trans (by rw [hun j θ hθ', mul_one]; exact norm_le_one_of_mem_unitary (pow_mem hU n)))
        have hf3 : ‖f n θ‖ ≤ |b θ| * 3 := by
          dsimp [f]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_ofNat]; linarith [hk 0, hk 1])) (abs_nonneg _)
        calc ‖G n θ‖ = 2 * |(a n * f n θ).re| := by simp [G, abs_mul]
          _ ≤ 2 * (‖a n‖ * (|b θ| * 3)) := by gcongr; exact (Complex.abs_re_le_norm _).trans ((norm_mul_le _ _).trans (by gcongr))
          _ = |b θ| * (6 * ‖a n‖) := by ring
      · have hθ' := hsub hθ
        have h0 := hasSum_re_inner_pow hU hC a has h1a hza (u 0 θ); rw [hun 0 θ hθ'] at h0
        have h1' := hasSum_re_inner_pow hU hC a has h1a hza (u 1 θ); rw [hun 1 θ hθ'] at h1'
        convert ((h0.mul_left 2).sub h1').mul_left (b θ) using 1
        · funext n; simp only [G, f]
          rw [show a n * ((b θ : ℂ) * (2 * inner ℂ (u 0 θ) ((U ^ n) (u 0 θ)) - inner ℂ (u 1 θ) ((U ^ n) (u 1 θ)))) =
            ((b θ : ℝ) : ℂ) * (2 * (a n * inner ℂ (u 0 θ) ((U ^ n) (u 0 θ))) - a n * inner ℂ (u 1 θ) ((U ^ n) (u 1 θ))) by ring]
          simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im]; ring
        · ring
  rw [hL.unique hR', intervalIntegral.integral_const, smul_eq_mul]

end PolyaNeumann

end
