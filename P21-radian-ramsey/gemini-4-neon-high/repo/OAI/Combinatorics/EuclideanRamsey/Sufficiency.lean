module

public import OAI.Combinatorics.EuclideanRamsey.Model

@[expose] public section

namespace OAI.EuclideanRamsey

noncomputable section

section Smoothing
open Real Filter Topology MeasureTheory Matrix Finset ContinuousLinearMap
open scoped RealInnerProductSpace BigOperators

def spp (t : ℝ) : ℝ := t * expNegInvGlue t
def spp' (t : ℝ) : ℝ := (1 + t⁻¹) * expNegInvGlue t
def spp'' (t : ℝ) : ℝ := t⁻¹ ^ 3 * expNegInvGlue t

lemma spp_deriv (t : ℝ) : HasDerivAt spp (spp' t) t := by
  refine ((hasDerivAt_id t).mul (by simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t)).congr_deriv ?_
  by_cases ht : t = 0
  · simp [spp', ht]
  · simp [spp']; field_simp

lemma spp'_deriv (t : ℝ) : HasDerivAt spp' (spp'' t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 + Polynomial.X) t
  simp at h; exact h.congr_deriv (by simp [spp'']; left; ring)

lemma spp'_bounds (t : ℝ) : 0 ≤ spp' t ∧ spp' t ≤ 1 := by
  by_cases h : 0 < t
  · refine ⟨mul_nonneg (by positivity) (expNegInvGlue.nonneg _), ?_⟩
    rw [spp', expNegInvGlue, ite_eq_right (not_le.mpr h), Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    simpa [add_comm] using Real.add_one_le_exp t⁻¹
  · simp [spp', expNegInvGlue.zero_of_nonpos (not_lt.mp h)]

def hessianB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) :
    E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) x

lemma hessianB_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x v w : E) :
    hessianB f x v w = iteratedFDeriv ℝ 2 f x ![v, w] := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_one_apply]; rfl

lemma hessianB_affine_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} {ψ : E → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (s : ℝ) (L : E →L[ℝ] F) (c : F) (hL : ∀ y, f (L y + c) = s * ψ y) (x v w : E) :
    hessianB f (L x + c) (L v) (L w) = s * hessianB ψ x v w := by
  have hL' y := (L.hasFDerivAt (x := y)).add_const c
  have hG1 : fderiv ℝ (fun y => f (L y + c)) = fun y => (fderiv ℝ f (L y + c)).comp L := funext fun y =>
    ((hf.differentiable (by simp) _).hasFDerivAt.comp y (hL' y)).fderiv
  have hG2 : fderiv ℝ (fun y => s * ψ y) = fun y => s • fderiv ℝ ψ y := funext fun y =>
    ((hψ.differentiable (by simp) _).hasFDerivAt.const_mul s).fderiv
  have hd1 : HasFDerivAt (fun y => (fderiv ℝ f (L y + c)).comp L) _ x :=
    (((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) _).hasFDerivAt.comp x (hL' x)).clm_comp (hasFDerivAt_const L x)
  have hd2 : HasFDerivAt (fun y => s • fderiv ℝ ψ y) _ x :=
    ((hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp) _).hasFDerivAt.const_smul s
  have heq : hessianB (fun y => f (L y + c)) x v w = hessianB (fun y => s * ψ y) x v w := by simp only [hL]
  rw [hessianB, hessianB, hG1, hG2, hd1.fderiv, hd2.fderiv] at heq; simpa [hessianB] using heq

def halfLap (f : Space 2 → ℝ) (x : Space 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 2, hessianB f x (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ i)

def rbump (a : ℝ) (x : Space 2) : ℝ := spp ((√(a + ‖x‖ ^ 2))⁻¹ - 1)

lemma exists_radial_smoothing {η : ℝ} (hη : 0 < η) :
    ∃ f : Space 2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ (∀ x, 0 ≤ f x) ∧
      0 < ∫ x, f x ∧ (∫ x, max (-halfLap f x) 0 * ‖x‖ ^ 2) < η * ∫ x, f x := by
  have hrb {a : ℝ} (ha : 0 < a) : ContDiff ℝ (⊤ : ℕ∞) (rbump a) ∧ HasCompactSupport (rbump a) ∧ (∀ x, 0 ≤ rbump a x) :=
    ⟨(contDiff_id.mul expNegInvGlue.contDiff).comp
        ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun _ => by positivity).inv fun _ => by positivity).sub contDiff_const),
      HasCompactSupport.intro (isCompact_closedBall (0 : Space 2) 1) fun x hx => by
        simp [dist_zero_right] at hx
        rw [rbump, spp, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith)))), mul_zero],
      fun x => by
        by_cases h : (√(a + ‖x‖ ^ 2))⁻¹ - 1 ≤ 0
        · rw [rbump, spp, expNegInvGlue.zero_of_nonpos h, mul_zero]
        · exact mul_nonneg (le_of_not_ge h) (expNegInvGlue.nonneg _)⟩
  have h14 := hrb (by norm_num : (0 : ℝ) < 1 / 4)
  let m := ∫ x, rbump (1 / 4) x
  have hm : 0 < m := h14.1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero h14.2.1 h14.2.2 (x := 0) <| by
    have hp : (0 : ℝ) < (√(1 / 4))⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ (by positivity) |>.mpr (by rw [Real.sqrt_lt' one_pos]; norm_num))
    simpa [rbump, spp] using (mul_pos hp (expNegInvGlue.pos_of_pos hp)).ne'
  let K := 16 * volume.real (Metric.ball (0 : Space 2) 1)
  let ε := min (η * m / (K + 1)) (1 / 2)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε2 := sq_pos_of_pos hε; have hεp := hrb hε2
  have hanti : m ≤ ∫ x, rbump (ε ^ 2) x := integral_mono
    (h14.1.continuous.integrable_of_hasCompactSupport h14.2.1)
    (hεp.1.continuous.integrable_of_hasCompactSupport hεp.2.1) fun x =>
      monotone_of_hasDerivAt_nonneg spp_deriv (fun t => (spp'_bounds t).1)
        (sub_le_sub_right (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith [(min_le_right _ _ : ε ≤ _)]))) 1)
  refine ⟨rbump (ε ^ 2), hεp.1, hεp.2.1, hεp.2.2, hm.trans_le hanti, ?_⟩
  let u (t : ℝ) := (√t)⁻¹ - 1
  let g' t := spp' (u t) * (-(1 / 2 : ℝ) * (t * √t)⁻¹)
  let g'' t := spp'' (u t) * (-(1 / 2 : ℝ) * (t * √t)⁻¹) ^ 2 + spp' (u t) * ((3 / 4 : ℝ) * (t ^ 2 * √t)⁻¹)
  have hu t (ht : 0 < t) : HasDerivAt u (-(1 / 2 : ℝ) * (t * √t)⁻¹) t :=
    (((Real.hasDerivAt_sqrt ht.ne').inv (by positivity)).sub_const 1).congr_deriv (by field_simp; rw [Real.sq_sqrt ht.le])
  have hg t (ht : 0 < t) := (spp_deriv _).comp t (hu t ht)
  have hg' t (ht : 0 < t) : HasDerivAt g' (g'' t) t :=
    (((spp'_deriv _).comp t (hu t ht)).mul
      ((((hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')).inv (by dsimp; positivity)).const_mul (-(1 / 2 : ℝ)))).congr_deriv (by
      dsimp [g'']; field_simp; ring_nf; simp only [Real.sq_sqrt ht.le]; ring)
  have hpt (x : Space 2) : max (-halfLap (rbump (ε ^ 2)) x) 0 * ‖x‖ ^ 2 ≤
      (Metric.closedBall (0 : Space 2) (2 * ε)).indicator (fun _ => 4 * ε⁻¹) x := by
    let t := ε ^ 2 + ‖x‖ ^ 2
    have ht : 0 < t := by positivity
    let q := (1 / 2 : ℝ) * (t ^ 2 * √t)⁻¹ * (‖x‖ ^ 2 - 2 * ε ^ 2)
    have hhl : halfLap (rbump (ε ^ 2)) x =
        2 * spp'' (u t) * (-(1 / 2 : ℝ) * (t * √t)⁻¹) ^ 2 * ‖x‖ ^ 2 + spp' (u t) * q := by
      have hf (y : Space 2) := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add (ε ^ 2)
      have hG : fderiv ℝ (rbump (ε ^ 2)) = fun y => (2 * g' (ε ^ 2 + ‖y‖ ^ 2)) • innerSL ℝ y := funext fun y => by
        rw [show fderiv ℝ (rbump (ε ^ 2)) y = _ from ((hg _ (by positivity)).comp_hasFDerivAt y (hf y)).fderiv]
        ext v; simp [g']; ring
      have hd := (((hg' t ht).comp_hasFDerivAt x (hf x)).const_mul 2).smul (innerSL ℝ (E := Space 2)).hasFDerivAt
      change HasFDerivAt (fun y => (2 * g' (ε ^ 2 + ‖y‖ ^ 2)) • innerSL ℝ y) _ x at hd
      rw [halfLap, hessianB, hG, hd.fderiv]
      simp [innerSL, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_right, g', g'', q, t]; field_simp; ring
    have hneg : max (-halfLap (rbump (ε ^ 2)) x) 0 ≤ max (-q) 0 := by
      have hb := spp'_bounds (u t)
      have h2 : 0 ≤ spp'' (u t) := by
        by_cases h : 0 < u t
        · exact mul_nonneg (by positivity) (expNegInvGlue.nonneg _)
        · simp [spp'', expNegInvGlue.zero_of_nonpos (not_lt.mp h)]
      rw [hhl]; exact max_le (by nlinarith [mul_nonneg h2 (sq_nonneg ((t * √t)⁻¹ * ‖x‖)),
        mul_le_mul_of_nonneg_left (le_max_left (-q) 0) hb.1,
        mul_le_mul_of_nonneg_right hb.2 (le_max_right (-q) 0)]) (le_max_right _ _)
    by_cases hx : x ∈ Metric.closedBall (0 : Space 2) (2 * ε)
    · rw [Set.indicator_of_mem hx]; simp [dist_zero_right] at hx
      have hpow : (t ^ 2 * √t)⁻¹ ≤ (ε ^ 5)⁻¹ := inv_anti₀ (by positivity) <| by
        rw [show ε ^ 5 = (ε ^ 2) ^ 2 * √(ε ^ 2) by rw [Real.sqrt_sq hε.le]; ring]; gcongr <;> simp [t]
      exact (mul_le_mul (b := (ε ^ 5)⁻¹ * ε ^ 2) (d := 4 * ε ^ 2) (hneg.trans (max_le
        (by dsimp [q]; nlinarith [mul_le_mul_of_nonneg_right hpow hε2.le, show 0 ≤ (t ^ 2 * √t)⁻¹ by positivity])
        (by positivity))) (by nlinarith [norm_nonneg x]) (sq_nonneg _) (by positivity)).trans_eq (by field_simp)
    · rw [Set.indicator_of_notMem hx]; simp [dist_zero_right] at hx
      exact mul_nonpos_of_nonpos_of_nonneg (hneg.trans (by simp [show 0 ≤ q from mul_nonneg (by positivity) (by nlinarith)])) (sq_nonneg _)
  have hbound := integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (le_max_right _ _) (sq_nonneg _))
    ((integrableOn_const (μ := volume) measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall) (Eventually.of_forall hpt)
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, Measure.real_def,
    volume.addHaar_closedBall (0 : Space 2) (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, ← Measure.real_def,
    show (2 * ε) ^ 2 * volume.real (Metric.ball (0 : Space 2) 1) * (4 * ε⁻¹) = K * ε by dsimp [K]; field_simp; ring] at hbound
  have := (le_div_iff₀ (by positivity)).mp (min_le_left _ _ : ε ≤ _)
  exact hbound.trans_lt (by nlinarith)

lemma bilinear_matrix_pushforward {k n : ℕ} (B : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) →L[ℝ] ℝ)
    (M : Matrix (Fin k) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    ∑ j, ∑ l, (M * D * M.transpose) j l * B (Pi.single j 1) (Pi.single l 1) =
      ∑ a, ∑ b, D a b * B (fun j => M j a) (fun j => M j b) := by
  have hv (a) : (fun j => M j a) = ∑ j, M j a • Pi.single j (1 : ℝ) := by ext l; simp [Pi.single_apply]
  simp only [hv, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, sum_mul, mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun ⟨j, l, b, a⟩ => (a, b, l, j), fun ⟨a, b, l, j⟩ => (j, l, b, a),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by dsimp; ring

def stencilDifferential {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (b : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ∑ l, C j l * iteratedFDeriv ℝ 2 b x ![Pi.single j 1, Pi.single l 1]

def gradientWeight {k d : ℕ} (U : Matrix (Fin d) (Fin k) ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ a, (∑ j, U a j * x j) ^ 2

theorem compact_smoothing {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) (U : Matrix (Fin 2) (Fin k) ℝ)
    (hC : C.IsSymm) (hU : U * C * U.transpose = 1) {η : ℝ} (hη : 0 < η) :
    ∃ b : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
      0 < ∫ x, b x ∧
      (∫ x, max (-stencilDifferential C b x) 0 * gradientWeight U x) < η * ∫ x, b x := by
  let R := C * U.transpose; let Z := 1 - R * U
  have hUR : U * R = 1 := by simpa [R, ← Matrix.mul_assoc] using hU
  have hUZ : U * Z = 0 := by simp [Z, Matrix.mul_sub, ← Matrix.mul_assoc, hUR]
  have hsplit : C = R * R.transpose + Z * C * Z.transpose := by
    simp [Z, R, hC.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [show U * (C * (U.transpose * (U * C))) = U * C by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]]; abel
  let eH := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
  let u := eH.symm.toLinearMap.comp (Matrix.toLin' U)
  let r := (Matrix.toLin' R).comp eH.toLinearMap
  have hur y : u (r y) = y := by simp [u, r, Matrix.mulVec_mulVec, hUR]
  let V := LinearMap.ker u; let eh := EuclideanSpace.basisFun (Fin 2) ℝ
  have hZv j : (fun l => Z l j) ∈ V := LinearMap.mem_ker.mpr <| by ext a; exact congrFun (congrFun hUZ a) j
  let z : Fin k → V := fun j => ⟨fun l => Z l j, hZv j⟩
  let e : (Fin k → ℝ) ≃L[ℝ] Space 2 × V := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (u x, ⟨x - r (u x), LinearMap.mem_ker.mpr (by simp [hur])⟩)
      invFun := fun v => r v.1 + v.2, left_inv := fun _ => by simp
      right_inv := fun v => Prod.ext (by simp [hur]) (Subtype.ext (by simp [hur, LinearMap.mem_ker.mp v.2.2]))
      map_add' := fun _ _ => by ext <;> simp [map_add]; abel
      map_smul' := fun _ _ => by ext <;> simp [map_smul, smul_sub] }
  have hR j : e (fun l => R l j) = (eh j, 0) := by
    rw [← show r (eh j) = fun l => R l j from funext fun l => by
      simp [r, eH, eh, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]]
    exact Prod.ext (hur _) (Subtype.ext (by simp [e, hur]))
  have hZ j : e (fun l => Z l j) = (0, z j) :=
    Prod.ext (hZv j) (Subtype.ext (by simp [e, z, LinearMap.mem_ker.mp (hZv j)]))
  suffices ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (e : (Fin k → ℝ) ≃L[ℝ] Space 2 × V) (z : Fin k → V),
      (∀ x, (e x).1 = u x) → (∀ j, e (fun l => R l j) = (eh j, 0)) → (∀ j, e (fun l => Z l j) = (0, z j)) →
      ∃ b : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ HasCompactSupport b ∧
        0 < ∫ x, b x ∧ (∫ x, max (-stencilDifferential C b x) 0 * gradientWeight U x) < η * ∫ x, b x from
    this V e z (fun _ => rfl) hR hZ
  intro V _ _ _ e z he1 hR hZ
  let _ := borel V; have _ : BorelSpace V := ⟨rfl⟩
  let μV : Measure V := Measure.addHaar
  obtain ⟨f, hfs, hfc, hfp, hfm, hfsmall⟩ := exists_radial_smoothing (η := η / 2) (by positivity)
  let g : ContDiffBump (0 : V) := ⟨1, 2, by norm_num, by norm_num⟩
  let a := halfLap f
  let bV y := (1 / 2 : ℝ) * ∑ j, ∑ l, C j l * hessianB g y (z j) (z l)
  have hhc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v w : E) :=
    (((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))).clm_apply (continuous_const (y := w))
  have hac : Continuous a := continuous_const.mul (continuous_finsetSum _ fun _ _ => hhc hfs _ _)
  have hak := ((hfc.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun B : Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ => (1 / 2 : ℝ) * ∑ i : Fin 2, B (eh i) (eh i)) (by simp)
  have hbc : Continuous bV := continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => continuous_const.mul (hhc g.contDiff _ _))
  have hbk := ((g.hasCompactSupport.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun B : V →L[ℝ] V →L[ℝ] ℝ => (1 / 2 : ℝ) * ∑ j, ∑ l, C j l * B (z j) (z l)) (by simp)
  have haI : Integrable (fun x => max (-a x) 0 * ‖x‖ ^ 2) volume :=
    (by fun_prop : Continuous fun x => max (-a x) 0 * ‖x‖ ^ 2).integrable_of_hasCompactSupport
      (hak.comp_left (g := fun r : ℝ => max (-r) 0) (by simp)).mul_right
  have hfI : Integrable (fun x => f x * ‖x‖ ^ 2) volume :=
    (by have := hfs.continuous; fun_prop : Continuous fun x => f x * ‖x‖ ^ 2).integrable_of_hasCompactSupport hfc.mul_right
  have hgI := g.continuous.integrable_of_hasCompactSupport (μ := μV) g.hasCompactSupport
  have hbI := hbc.abs.integrable_of_hasCompactSupport (μ := μV) hbk.abs
  let If := ∫ x, f x; let Ig := ∫ y, g y ∂μV
  let K := (∫ x, f x * ‖x‖ ^ 2) * (∫ y, |bV y| ∂μV)
  have hK : 0 ≤ K := mul_nonneg (integral_nonneg fun x => mul_nonneg (hfp x) (sq_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  let t := min ((η / 2) * If * Ig / (K + 1)) 1
  have hgm := g.integral_pos (μ := μV)
  have ht : 0 < t := lt_min (by positivity) zero_lt_one
  have hsmall : t ^ 2 * K < (η / 2) * If * Ig := by
    have := (le_div_iff₀ (by positivity)).mp (min_le_left _ _ : t ≤ _)
    have : t ^ 2 ≤ t := by nlinarith [(min_le_right _ _ : t ≤ _)]
    nlinarith [mul_le_mul_of_nonneg_right this hK]
  let sv := (ContinuousLinearEquiv.refl ℝ (Space 2)).prodCongr (LinearEquiv.smulOfNeZero ℝ V t ht.ne').toContinuousLinearEquiv
  let et := e.trans sv
  let fg (y : Space 2 × V) := f y.1 * g y.2
  let b := fg ∘ et
  have hfgs : ContDiff ℝ (⊤ : ℕ∞) fg := (hfs.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)
  have hprod_k : HasCompactSupport fg := HasCompactSupport.of_support_subset_isCompact (hfc.prod g.hasCompactSupport) fun ⟨x, y⟩ h =>
    ⟨subset_closure fun hx => h (by simp [fg, hx]), subset_closure fun hy => h (by simp [fg, hy])⟩
  let _ := et.isAddHaarMeasure_map volume
  let c : ℝ := (volume.map et).addHaarScalarFactor (volume.prod μV)
  have hc : 0 < c := by exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hch (ψ : Space 2 × V → ℝ) (hψ : Continuous ψ) : (∫ x, ψ (et x)) = c * ∫ y, ψ y ∂volume.prod μV := by
    rw [← integral_map et.continuous.measurable.aemeasurable hψ.aestronglyMeasurable,
      Measure.isAddLeftInvariant_eq_smul (volume.map et) (volume.prod μV)]
    simp [c, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hmass : (∫ x, b x) = c * (If * Ig) := (hch fg hfgs.continuous).trans (by rw [integral_prod_mul])
  have hdiff x : stencilDifferential C b x = g (et x).2 * a (et x).1 + t ^ 2 * f (et x).1 * bV (et x).2 := by
    simp only [stencilDifferential, ← hessianB_eq]
    have hb v w : hessianB b x v w = hessianB fg (et x) (et v) (et w) := by
      simpa using (hessianB_affine_comp hfgs (hfgs.comp et.contDiff) 1 et.toContinuousLinearMap 0 (fun _ => by simp) x v w).symm
    have h1 j : hessianB fg (et x) (eh j, 0) (eh j, 0) = g (et x).2 * hessianB f (et x).1 (eh j) (eh j) := by
      simpa using hessianB_affine_comp hfgs hfs (g (et x).2) (inl ℝ (Space 2) V) (0, (et x).2) (fun _ => by simp [fg, mul_comm]) (et x).1 (eh j) (eh j)
    have h2 j l : hessianB fg (et x) (0, t • z j) (0, t • z l) = t ^ 2 * f (et x).1 * hessianB g (et x).2 (z j) (z l) := by
      have := hessianB_affine_comp hfgs g.contDiff (f (et x).1) (inr ℝ (Space 2) V) ((et x).1, 0) (fun _ => by simp [fg]) (et x).2 (t • z j) (t • z l)
      simp only [inr_apply, Prod.mk_add_mk, add_zero, zero_add] at this
      rw [this]; simp; ring
    conv_lhs => rw [show C = R * (1 : Matrix (Fin 2) (Fin 2) ℝ) * R.transpose + Z * C * Z.transpose by simpa using hsplit]
    simp only [Matrix.add_apply, add_mul, sum_add_distrib]
    rw [bilinear_matrix_pushforward _ R 1, bilinear_matrix_pushforward _ Z C]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, hb,
      show ∀ j, et (fun l => R l j) = (eh j, 0) from fun j => by simp [et, sv, hR],
      show ∀ j, et (fun l => Z l j) = (0, t • z j) from fun j => by simp [et, sv, hZ],
      h1, h2, mul_left_comm (C _ _), ← mul_sum]
    dsimp [a, halfLap, bV]; ring
  let φ (y : Space 2 × V) := max (-(g y.2 * a y.1 + t ^ 2 * f y.1 * bV y.2)) 0 * ‖y.1‖ ^ 2
  have hneg : (∫ x, max (-stencilDifferential C b x) 0 * gradientWeight U x) = c * ∫ y, φ y ∂volume.prod μV := by
    have hw x : gradientWeight U x = ‖(et x).1‖ ^ 2 := by
      rw [show (et x).1 = u x from he1 x]; exact (EuclideanSpace.real_norm_sq_eq (u x)).symm
    simpa only [hdiff, hw] using hch φ (by have := hfs.continuous; have := g.continuous; unfold φ; fun_prop)
  have hbound : (∫ y, φ y ∂volume.prod μV) ≤ (∫ x, max (-a x) 0 * ‖x‖ ^ 2) * Ig + t ^ 2 * K := by
    let Ia := haI.mul_prod hgI; let Ib := (hfI.mul_prod hbI).const_mul (t ^ 2)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (le_max_right _ _) (sq_nonneg _))
      (Ia.add Ib) (Eventually.of_forall fun y => ?_)).trans_eq ?_
    · have := g.nonneg' y.2; have := hfp y.1
      have : max (-(g y.2 * a y.1 + t ^ 2 * f y.1 * bV y.2)) 0 ≤ g y.2 * max (-a y.1) 0 + t ^ 2 * f y.1 * |bV y.2| :=
        max_le (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left (-a y.1) 0) (g.nonneg' y.2),
            mul_le_mul_of_nonneg_left (neg_le_abs (bV y.2)) (by positivity : 0 ≤ t ^ 2 * f y.1)]) (by positivity)
      dsimp only [φ, Pi.add_apply]; nlinarith [sq_nonneg ‖y.1‖]
    · dsimp only [Pi.add_apply]
      rw [integral_add Ia Ib, integral_const_mul, integral_prod_mul (fun x => max (-a x) 0 * ‖x‖ ^ 2) g,
        integral_prod_mul (fun x => f x * ‖x‖ ^ 2) (fun y => |bV y|)]
  refine ⟨b, hfgs.comp et.contDiff, hprod_k.comp_homeomorph et.toHomeomorph, by rw [hmass]; positivity,
    by rw [hneg, hmass]; nlinarith [mul_lt_mul_of_pos_right hfsmall hgm]⟩
end Smoothing

section Paths
open Filter Set Finset
open scoped BigOperators RealInnerProductSpace commutatorElement

def FiniteEuclidean := ℕ →₀ ℝ

namespace FiniteEuclidean

instance : AddCommGroup FiniteEuclidean := inferInstanceAs (AddCommGroup (ℕ →₀ ℝ))
instance : Module ℝ FiniteEuclidean := inferInstanceAs (Module ℝ (ℕ →₀ ℝ))
abbrev coords (x : FiniteEuclidean) : ℕ →₀ ℝ := x
def product (x y : FiniteEuclidean) : ℝ := (coords x).sum fun n r => r * coords y n

instance core : InnerProductSpace.Core ℝ FiniteEuclidean where
  inner := product
  conj_inner_symm x y := by
    change (coords y).sum (fun n r => r * coords x n) = (coords x).sum (fun n r => r * coords y n)
    rw [Finsupp.sum_of_support_subset _ subset_union_right _ (by simp),
      Finsupp.sum_of_support_subset _ subset_union_left _ (by simp)]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  re_inner_nonneg x := sum_nonneg fun _ _ => mul_self_nonneg _
  add_left x y z := Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _
  smul_left x y r := by
    change (r • coords x).sum _ = r * product x y
    rw [Finsupp.sum_smul_index (by simp)]; simp only [product, Finsupp.mul_sum, mul_assoc]
  definite x h := by
    have hs := (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h
    exact Finsupp.ext fun n => if hn : n ∈ (coords x).support then mul_self_eq_zero.mp (hs n hn)
      else Finsupp.notMem_support_iff.mp hn

instance : NormedAddCommGroup FiniteEuclidean := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
instance : InnerProductSpace ℝ FiniteEuclidean := InnerProductSpace.ofCore core.toCore

lemma norm_sq (x : FiniteEuclidean) : ‖x‖ ^ 2 = (coords x).sum fun _ r => r ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; change product x x = _; simp [product, Finsupp.sum, pow_two]

def embed (d : ℕ) : Space d →ₗᵢ[ℝ] FiniteEuclidean where
  toLinearMap := (Finsupp.lmapDomain ℝ ℝ Fin.val).comp
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin d)).symm.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap)
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq, EuclideanSpace.norm_sq_eq]; change (Finsupp.mapDomain Fin.val _).sum _ = _
    rw [Finsupp.sum_mapDomain_index_inj Fin.val_injective, Finsupp.sum_fintype _ _ (by simp)]
    simp [Real.norm_eq_abs, sq_abs]

def shiftMap (f : ℕ → ℕ) (hf : Function.Injective f) : FiniteEuclidean →ₗᵢ[ℝ] FiniteEuclidean where
  toLinearMap := Finsupp.lmapDomain ℝ ℝ f
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq, norm_sq]; exact Finsupp.sum_mapDomain_index_inj hf

def ev := shiftMap (2 * ·) fun _ _ h => by dsimp at h; omega
def od := shiftMap (2 * · + 1) fun _ _ h => by dsimp at h; omega

lemma norm_ev_add_od (x y : FiniteEuclidean) : ‖ev x + od y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have ho : ⟪ev x, od y⟫ = 0 := by
    change ((coords x).mapDomain (2 * ·)).sum (fun n r => r * ((coords y).mapDomain (2 * · + 1)) n) = 0
    rw [Finsupp.sum_mapDomain_index_inj fun _ _ h => by omega]
    exact sum_eq_zero fun n _ => by dsimp only; rw [Finsupp.mapDomain_of_notMem_range (h := fun ⟨m, hm⟩ => by dsimp at hm; omega), mul_zero]
  rw [norm_add_sq_real, ho, ev.norm_map, od.norm_map]; ring

def flatten : List FiniteEuclidean → FiniteEuclidean
  | [] => 0
  | x :: xs => ev x + od (flatten xs)

lemma flatten_append_dist : ∀ (l k l' k' : List FiniteEuclidean),
    l.length = k.length → ‖flatten (l ++ l') - flatten (k ++ k')‖ ^ 2 =
      ‖flatten l - flatten k‖ ^ 2 + ‖flatten l' - flatten k'‖ ^ 2
  | [], [], _, _, _ => by simp [flatten]
  | x :: l, y :: k, l', k', h => by
    have hs (a b c d : FiniteEuclidean) : ‖ev a + od b - (ev c + od d)‖ ^ 2 = ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 := by
      rw [show ev a + od b - (ev c + od d) = ev (a - c) + od (b - d) by simp only [map_sub]; abel, norm_ev_add_od]
    simp only [List.cons_append, flatten, hs, flatten_append_dist l k l' k' (by simpa using h)]; ring

lemma unit_distance_constant {Y : Type*} (r : ℝ) (hr : 0 < r) (f : FiniteEuclidean → Y)
    (hf : ∀ x y, ‖x - y‖ = r → f x = f y) (x y : FiniteEuclidean) : f x = f y := by
  have hsmall x y (hxy : ‖y - x‖ ≤ 2 * r) : f x = f y := by
    classical
    let v := y - x
    obtain ⟨n, hn⟩ := (coords v).support.exists_notMem
    let e : FiniteEuclidean := Finsupp.single n 1
    have he : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq]; simp [e, coords])
    have hv : ⟪v, e⟫ = 0 := by
      rw [real_inner_comm]; change product e v = 0; simp [product, e, coords]; exact Finsupp.notMem_support_iff.mp hn
    let t := Real.sqrt (r ^ 2 - ‖v‖ ^ 2 / 4)
    have ht := Real.sq_sqrt (show 0 ≤ r ^ 2 - ‖v‖ ^ 2 / 4 by nlinarith [norm_nonneg v])
    have hnorm (s : ℝ) (hs : s ^ 2 = 1 / 4) : ‖s • v + t • e‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr.le).mp <| by
      rw [norm_add_sq_real, norm_smul, norm_smul, he, real_inner_smul_left, real_inner_smul_right, hv]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]; nlinarith
    let m := x + (1 / 2 : ℝ) • v + t • e
    exact (hf m x (by convert hnorm (1 / 2) (by norm_num) using 2; dsimp [m]; abel)).symm.trans
      (hf m y (by convert hnorm (-(1 / 2)) (by norm_num) using 2; dsimp [m, v]; module))
  exact ((IsLocallyConstant.iff_exists_open f).mpr fun x =>
    ⟨Metric.ball x (2 * r), Metric.isOpen_ball, Metric.mem_ball_self (by positivity), fun y hy =>
      (hsmall x y (dist_eq_norm y x ▸ Metric.mem_ball.mp hy).le).symm⟩).apply_eq_of_isPreconnected
    isPreconnected_univ (mem_univ x) (mem_univ y)

def truncate (d : ℕ) (x : FiniteEuclidean) : Space d := WithLp.toLp 2 fun i => coords x i

lemma eventually_embed_truncate (x : FiniteEuclidean) :
    ∀ᶠ d : ℕ in atTop, embed (d + 1) (truncate (d + 1) x) = x := by
  filter_upwards [eventually_ge_atTop ((coords x).support.sup id)] with d hd
  refine Finsupp.ext fun n => ?_
  by_cases hn : n < d + 1
  · exact Finsupp.mapDomain_apply_of_injective Fin.val_injective _ (⟨n, hn⟩ : Fin (d + 1))
  · change (Finsupp.mapDomain Fin.val _) n = coords x n
    rw [Finsupp.mapDomain_of_notMem_range (h := fun ⟨i, hi⟩ => hn (hi ▸ i.2))]
    exact (Finsupp.notMem_support_iff.mp fun hm => hn (Nat.lt_succ_of_le ((le_sup (f := id) hm).trans hd))).symm

end FiniteEuclidean

section Algebra
variable {G : Type*} [Group G]

def Derived (N : Subgroup G) : ℕ → Subgroup G
  | 0 => N
  | n + 1 => ⁅Derived N n, Derived N n⁆

instance derived_normal (N : Subgroup G) [N.Normal] (n : ℕ) : (Derived N n).Normal := by
  induction n with | zero => exact inferInstanceAs N.Normal | succ _ _ => exact Subgroup.commutator_normal _ _

def RightFraction {ι : Type*} (M : Submonoid (ι → G)) (z : ι → G) : Prop := ∃ u ∈ M, ∃ v ∈ M, z = u * v⁻¹
def PairInverse {ι : Type*} (M : Submonoid (ι → G)) : Prop :=
  ∀ i j : ι, i ≠ j → ∀ v ∈ M, ∃ b ∈ M, v i * b i = 1 ∧ v j * b j = 1
def PairCoverage {ι : Type*} (M : Submonoid (ι → G)) (N : Subgroup G) : Prop :=
  ∀ i j : ι, i ≠ j → ∀ a ∈ N, ∀ b ∈ N, ∃ z ∈ M, z i = a ∧ z j = b

lemma derived_subset_single (N : Subgroup G) [N.Normal] (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Submonoid (ι → G))
      (_hi : PairInverse M) (_hc : PairCoverage M N),
      Fintype.card ι = n + 2 → ∀ i, ∀ a ∈ Derived N n, RightFraction M (Pi.mulSingle i a) := by
  induction n with
  | zero =>
    intro ι _ _ M _ hc hcard i a ha
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    obtain ⟨z, hz, hzi, hzj⟩ := hc i j hji.symm a ha 1 N.one_mem
    refine ⟨z, hz, 1, M.one_mem, funext fun l => ?_⟩
    by_cases hli : l = i
    · subst l; simpa using hzi.symm
    · have hlj : l = j := by simpa [hli] using (show l ∈ ({i, j} : Finset ι) from eq_univ_of_card {i, j} (by simp [hji.symm, hcard]) ▸ mem_univ l)
      subst l; simpa [Pi.mulSingle_eq_of_ne hli] using hzj.symm
  | succ n ih =>
    intro ι _ _ M hi hc hcard i
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ)
      ((card_insert_le _ _).trans_lt (by simp [hcard]))
    have ⟨hki, hkj⟩ : k ≠ i ∧ k ≠ j := by simpa using hk
    have hmul_pair {z t} (hz : RightFraction M z) (ht : RightFraction M t)
        p q (hpq : p ≠ q) (hs : ∀ l, l ≠ p → l ≠ q → t l = 1) : RightFraction M (z * t) := by
      obtain ⟨u, hu, v, hv, rfl⟩ := hz; obtain ⟨c, hc, d, hd, rfl⟩ := ht
      obtain ⟨b, hb, hp, hq⟩ := hi p q hpq v hv
      have hcomm : Commute (v * b) (c * d⁻¹) := funext fun l => by
        by_cases hlp : l = p; · subst l; simp [hp]
        by_cases hlq : l = q; · subst l; simp [hq]
        · change (v * b) l * (c * d⁻¹) l = (c * d⁻¹) l * (v * b) l; rw [hs l hlp hlq]; simp
      refine ⟨u * b * c, M.mul_mem (M.mul_mem hu hb) hc, (v * b) * d, M.mul_mem (M.mul_mem hv hb) hd, ?_⟩
      rw [show u * v⁻¹ = (u * b) * (v * b)⁻¹ by group, mul_assoc, hcomm.inv_left.eq]; group
    have hinv {z} (hz : RightFraction M z) : RightFraction M z⁻¹ := by
      obtain ⟨u, hu, v, hv, rfl⟩ := hz; exact ⟨v, hv, u, hu, by group⟩
    let S : Subgroup G :=
      { carrier := {g | RightFraction M (Pi.mulSingle i g)}
        one_mem' := ⟨1, M.one_mem, 1, M.one_mem, by simp⟩
        mul_mem' := fun h1 h2 => by
          show RightFraction M _; rw [Pi.mulSingle_mul]
          exact hmul_pair h1 h2 i j hji.symm fun l hli _ => Pi.mulSingle_eq_of_ne hli _
        inv_mem' := fun h => by show RightFraction M _; rw [Pi.mulSingle_inv]; exact hinv h }
    refine fun a ha => ((Subgroup.commutator_le (H₃ := S)).mpr fun a ha b hb => ?_) ha
    have lift j (hji : j ≠ i) a (ha : a ∈ Derived N n) :
        ∃ z, RightFraction M z ∧ z i = a ∧ ∀ l, l ≠ i → l ≠ j → z l = 1 := by
      let κ := {l : ι // ¬ l = j}
      let r : (ι → G) →* (κ → G) := { toFun := (· ∘ Subtype.val), map_one' := rfl, map_mul' := fun _ _ => rfl }
      obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hre⟩ := ih κ (M.map r)
        (by rintro p q hpq _ ⟨v, hv, rfl⟩; obtain ⟨b, hb, hp, hq⟩ := hi p.1 q.1 (mt Subtype.ext hpq) v hv
            exact ⟨r b, ⟨b, hb, rfl⟩, hp, hq⟩)
        (fun p q hpq x hx y hy => by
          obtain ⟨z, hz, hp, hq⟩ := hc p.1 q.1 (mt Subtype.ext hpq) x hx y hy
          exact ⟨r z, ⟨z, hz, rfl⟩, hp, hq⟩) (by rw [Fintype.card_subtype_compl, hcard, Fintype.card_unique]; omega) ⟨i, hji.symm⟩ a ha
      refine ⟨u * v⁻¹, ⟨u, hu, v, hv, rfl⟩, by simpa [r] using (congrFun hre ⟨i, hji.symm⟩).symm, fun l hli hlj => ?_⟩
      simpa [r, Pi.mulSingle_eq_of_ne (show (⟨l, hlj⟩ : κ) ≠ ⟨i, hji.symm⟩ from mt Subtype.mk.inj hli)]
        using (congrFun hre ⟨l, hlj⟩).symm
    obtain ⟨z, hz, hzi, hsz⟩ := lift j hji a ha
    obtain ⟨t, ht, hti, hst⟩ := lift k hki b hb
    have he : z * t * z⁻¹ * t⁻¹ = Pi.mulSingle i ⁅a, b⁆ := funext fun l => by
      by_cases hli : l = i
      · subst l; simp [commutatorElement_def, hzi, hti]
      · by_cases hlj : l = j
        · subst l; simp [hst j hli hkj.symm, Pi.mulSingle_eq_of_ne hli]
        · simp [hsz l hli hlj, Pi.mulSingle_eq_of_ne hli]
    exact show RightFraction M (Pi.mulSingle i ⁅a, b⁆) from he ▸ hmul_pair (hmul_pair (hmul_pair hz ht i k hki.symm hst)
      (hinv hz) i j hji.symm (by simpa only [Pi.inv_apply, inv_eq_one] using hsz))
      (hinv ht) i k hki.symm (by simpa only [Pi.inv_apply, inv_eq_one] using hst)

def freeAugmentation (X : Type*) : FreeGroup X →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

def AugKernel (X : Type*) : Subgroup (FreeGroup X) := (freeAugmentation X).ker
instance (X : Type*) : (AugKernel X).Normal := inferInstanceAs (freeAugmentation X).ker.Normal

lemma letter_difference_mem {X : Type*} (x y : X) : FreeGroup.of x * (FreeGroup.of y)⁻¹ ∈ AugKernel X := by
  change freeAugmentation X _ = 1; simp [freeAugmentation]

end Algebra

abbrev LetterGroup := FreeGroup FiniteEuclidean
abbrev Strings := FreeMonoid FiniteEuclidean

inductive Path {ι : Type*} (a : ι → FiniteEuclidean) : (ι → LetterGroup) → ℝ → Prop
  | diag (g : LetterGroup) : Path a (fun _ => g) 0
  | copy {u : ℝ} (b : ι → FiniteEuclidean) (h : ∀ i j, ‖b i - b j‖ ^ 2 = u * ‖a i - a j‖ ^ 2) :
      Path a (fun i => FreeGroup.of (b i)) u
  | mul {u v lmb μ} : Path a u lmb → Path a v μ → Path a (u * v) (lmb + μ)

structure NormalCost {G : Type*} [Group G] (L : Subgroup G) where
  cost : G → ℝ
  nonneg : ∀ g, 0 ≤ cost g
  one : cost 1 = 0
  inv : ∀ g ∈ L, cost g⁻¹ = cost g
  conj : ∀ g ∈ L, ∀ k, cost (k * g * k⁻¹) = cost g
  mul : ∀ g ∈ L, ∀ h ∈ L, cost (g * h) ≤ cost g + cost h

open FiniteEuclidean in
lemma derived_correction_cost (a : Fin 9 → FiniteEuclidean) (ha : Function.Injective a) :
    ∃ c : NormalCost (Derived (AugKernel FiniteEuclidean) 7),
      ∀ rv : Fin 9 → LetterGroup, (∀ i, rv i ∈ Derived (AugKernel FiniteEuclidean) 7) →
        ∃ (u v : Fin 9 → LetterGroup) (b e : ℕ), Path a u b ∧ Path a v e ∧ rv = u * v⁻¹ ∧ (b + e : ℝ) ≤ ∑ i, c.cost (rv i) := by
  let L := Derived (AugKernel FiniteEuclidean) 7
  have hP1 : Path a 1 (0 : ℕ) := by simpa [Pi.one_def] using Path.diag 1
  let M : Submonoid (Fin 9 → LetterGroup) :=
    { carrier := {u | ∃ n : ℕ, Path a u n}, one_mem' := ⟨0, hP1⟩
      mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, by simpa [Nat.cast_add] using hm.mul hn⟩ }
  have hext (f : Fin 9 → FiniteEuclidean) i j z z' (h : ‖z' - z‖ = ‖f j - f i‖) :
      ∃ b : Fin 9 → FiniteEuclidean, b i = z ∧ b j = z' ∧ ∀ k l, ‖b k - b l‖ = ‖f k - f l‖ := by
    let R := (ℝ ∙ ((f j - f i) - (z' - z)))ᗮ.reflection
    exact ⟨fun k => z + R (f k - f i), by simp,
      by simpa using congrArg (z + ·) (Submodule.reflection_sub h.symm),
      fun k l => by simp only [add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right, LinearIsometryEquiv.norm_map]⟩
  have hinvM : PairInverse M := by
    rintro i j _ u ⟨m, hm⟩
    suffices ∀ {u lmb}, Path a u lmb → ∃ v, Path a v lmb ∧ v i = (u i)⁻¹ ∧ v j = (u j)⁻¹ by
      obtain ⟨v, hv, hi, hj⟩ := this hm
      exact ⟨v, ⟨m, hv⟩, by simp [hi], by simp [hj]⟩
    intro u lmb h; induction h with
    | diag g => exact ⟨_, .diag g⁻¹, rfl, rfl⟩
    | copy b hb =>
      obtain ⟨c, hci, hcj, hc⟩ := hext b i j (b j) (b i) (norm_sub_rev _ _)
      exact ⟨(fun _ => (FreeGroup.of (b i))⁻¹) * (fun k => FreeGroup.of (c k)) * (fun _ => (FreeGroup.of (b j))⁻¹),
        by simpa using ((Path.diag (FreeGroup.of (b i))⁻¹).mul (.copy c fun k l => by rw [hc, hb])).mul (.diag (FreeGroup.of (b j))⁻¹),
        by simp [hci], by simp [hcj]⟩
    | mul _ _ ihu ihv =>
      obtain ⟨u', hu', hui, huj⟩ := ihu; obtain ⟨v', hv', hvi, hvj⟩ := ihv
      exact ⟨v' * u', by rw [add_comm]; exact hv'.mul hu', by simp [hui, hvi], by simp [huj, hvj]⟩
  have hcov : PairCoverage M (AugKernel FiniteEuclidean) := fun i j hij g hg h hh => by
    let ph : (Fin 9 → LetterGroup) →* _ :=
      { toFun := fun u => (u i, u j), map_one' := rfl, map_mul' := fun _ _ => rfl }
    let PG : Subgroup (LetterGroup × LetterGroup) :=
      { toSubmonoid := M.map ph
        inv_mem' := by
          rintro _ ⟨u, hu, rfl⟩; obtain ⟨v, hv, hi, hj⟩ := hinvM i j hij u hu
          exact ⟨v, hv, Prod.ext (eq_inv_of_mul_eq_one_right hi) (eq_inv_of_mul_eq_one_right hj)⟩ }
    have hdiagP (k : LetterGroup) : (k, k) ∈ PG := ⟨_, ⟨0, by simpa using Path.diag k⟩, rfl⟩
    let PL := PG.comap (MonoidHom.inl LetterGroup LetterGroup)
    have _ : PL.Normal := ⟨fun x hx k => by simpa [PL] using PG.mul_mem (PG.mul_mem (hdiagP k) hx) (hdiagP k⁻¹)⟩
    have hconst := unit_distance_constant _ (norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hij (ha e)))
      (fun z => QuotientGroup.mk' PL (FreeGroup.of z)) fun u v huv => QuotientGroup.eq_iff_div_mem.mpr <| by
        obtain ⟨b, hbi, hbj, hb⟩ := hext a i j u v (by simpa only [norm_sub_rev v u, norm_sub_rev (a j) (a i)] using huv)
        simpa [PL, div_eq_mul_inv, MonoidHom.inl_apply] using PG.mul_mem
          (⟨fun k => FreeGroup.of (b k), ⟨1, by simpa using Path.copy (u := 1) b fun k l => by simp [hb]⟩,
            Prod.ext (congrArg FreeGroup.of hbi) (congrArg FreeGroup.of hbj)⟩ : (FreeGroup.of u, FreeGroup.of v) ∈ PG)
          (hdiagP (FreeGroup.of v)⁻¹)
    have hle : AugKernel FiniteEuclidean ≤ PL := by
      have he : QuotientGroup.mk' PL = (zpowersHom _ (QuotientGroup.mk' PL (FreeGroup.of 0))).comp (freeAugmentation FiniteEuclidean) :=
        FreeGroup.ext_hom _ _ fun x => by simpa [freeAugmentation] using hconst x 0
      exact fun x hx => (QuotientGroup.eq_one_iff _).mp (by rw [← QuotientGroup.mk'_apply, he, MonoidHom.comp_apply, hx, map_one])
    obtain ⟨v, hv, hv'⟩ : (g, h) ∈ PG := by
      simpa using PG.mul_mem (hle ((AugKernel FiniteEuclidean).mul_mem hg ((AugKernel FiniteEuclidean).inv_mem hh))) (hdiagP h)
    exact ⟨v, hv, congrArg Prod.fst hv', congrArg Prod.snd hv'⟩
  have hL := derived_subset_single (AugKernel FiniteEuclidean) 7 (Fin 9) M hinvM hcov (Fintype.card_fin 9)
  let BF (z : Fin 9 → LetterGroup) (c : ℕ) : Prop :=
    ∃ (u v : Fin 9 → LetterGroup) (m n : ℕ), Path a u m ∧ Path a v n ∧ z = u * v⁻¹ ∧ m + n ≤ c
  have hB1 : BF 1 0 := ⟨1, 1, 0, 0, hP1, hP1, by simp, le_rfl⟩
  have hBinv {z c} (h : BF z c) : BF z⁻¹ c := by
    obtain ⟨u, v, m, n, hm, hn, rfl, hc⟩ := h; exact ⟨v, u, n, m, hn, hm, by group, by omega⟩
  have hBconj {z c} (h : BF z c) g : BF (fun i => g * z i * g⁻¹) c := by
    obtain ⟨u, v, m, n, hm, hn, rfl, hc⟩ := h
    exact ⟨(fun _ => g) * u, (fun _ => g) * v, m, n, by simpa using (Path.diag g).mul hm,
      by simpa using (Path.diag g).mul hn, funext fun i => by simp only [Pi.mul_apply, Pi.inv_apply]; group, hc⟩
  have hBmul {z c d} (hz : BF z c) i {g} (hg : BF (Pi.mulSingle i g) d) : BF (z * Pi.mulSingle i g) (c + d) := by
    obtain ⟨u, v, m, n, hm, hn, rfl, hc⟩ := hz
    obtain ⟨p, q, k, l, hk, hl, he, hd⟩ := hBconj hg (v i)⁻¹
    refine ⟨u * p, v * q, m + k, n + l, by simpa [Nat.cast_add] using hm.mul hk,
      by simpa [Nat.cast_add] using hn.mul hl, funext fun j => ?_, by omega⟩
    have hj := congrFun he j; by_cases hji : j = i
    · subst j; simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, inv_inv] at hj ⊢
      rw [mul_assoc, show (v i)⁻¹ * g = (v i)⁻¹ * g * v i * (v i)⁻¹ by group, hj]; group
    · simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_of_ne hji, mul_one, inv_inv, inv_mul_cancel] at hj ⊢
      rw [mul_inv_eq_one.mp hj.symm]; group
  let sc (g : LetterGroup) := sInf {c | ∀ i, BF (Pi.mulSingle i g) c}
  have hscB {g} (hg : g ∈ L) i : BF (Pi.mulSingle i g) (sc g) := by
    choose u hu v hv he using fun i => hL i g hg
    choose m hm using hu; choose n hn using hv
    exact Nat.sInf_mem (s := {c | ∀ i, BF (Pi.mulSingle i g) c}) ⟨univ.sup fun j => m j + n j,
      fun j => ⟨u j, v j, m j, n j, hm j, hn j, he j, le_sup (f := fun j => m j + n j) (mem_univ j)⟩⟩ i
  have hsc1 : sc 1 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le fun _ => by simpa using hB1)
  have hscInv {g} (hg : g ∈ L) : sc g⁻¹ = sc g := by
    have hle {x} (hx : x ∈ L) : sc x⁻¹ ≤ sc x := Nat.sInf_le fun i => by rw [Pi.mulSingle_inv]; exact hBinv (hscB hx i)
    exact Nat.le_antisymm (hle hg) (by simpa using hle (L.inv_mem hg))
  have hscConj {g} (hg : g ∈ L) k : sc (k * g * k⁻¹) = sc g := by
    have hle {x} (hx : x ∈ L) y : sc (y * x * y⁻¹) ≤ sc x := Nat.sInf_le fun i => by
      convert hBconj (hscB hx i) y using 1; funext j; by_cases hj : j = i <;> simp [hj]
    exact Nat.le_antisymm (hle hg k) (by simpa [mul_assoc] using hle ((inferInstance : L.Normal).conj_mem g hg k) k⁻¹)
  have hscMul {g h} (hg : g ∈ L) (hh : h ∈ L) : sc (g * h) ≤ sc g + sc h :=
    Nat.sInf_le fun i => by rw [Pi.mulSingle_mul]; exact hBmul (hscB hg i) i (hscB hh i)
  refine ⟨⟨fun x => sc x, fun _ => Nat.cast_nonneg _, by simp [hsc1],
    fun _ hx => congrArg Nat.cast (hscInv hx), fun _ hx k => congrArg Nat.cast (hscConj hx k),
    fun _ hx _ hy => by exact_mod_cast hscMul hx hy⟩, fun rv hrv => ?_⟩
  have hfin (S : Finset (Fin 9)) : BF (fun j => if j ∈ S then rv j else 1) (∑ i ∈ S, sc (rv i)) := by
    induction S using Finset.induction_on with
    | empty => simpa [Pi.one_def] using hB1
    | @insert i S hi ih =>
      rw [sum_insert hi, add_comm]
      convert hBmul ih i (hscB (hrv i) i) using 1
      funext j; by_cases hj : j = i <;> simp [hj, hi]
  obtain ⟨u, v, b, e, hu, hv, he, hbe⟩ := hfin univ
  exact ⟨u, v, b, e, hu, hv, by simpa using he, by exact_mod_cast hbe⟩

section UltraPaths
attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

@[instance_reducible] def ultraMonoid {M : Type*} [Monoid M] : Monoid (Ultrafilter M) where
  toSemigroup := Ultrafilter.semigroup
  one := pure 1
  one_mul U := show (pure 1 : Ultrafilter M) * U = U from
    Ultrafilter.coe_inj.mp (Filter.ext' fun _ => by simp [Ultrafilter.eventually_mul])
  mul_one U := show U * (pure 1 : Ultrafilter M) = U from
    Ultrafilter.coe_inj.mp (Filter.ext' fun _ => by simp [Ultrafilter.eventually_mul])

lemma ultraColor_exists {M κ : Type*} [Finite κ] (U : Ultrafilter M) (c : M → κ) :
    ∃ k, {x | c x = k} ∈ U :=
  Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun x => ⟨c x, rfl⟩)

open FiniteEuclidean in
lemma paths_ramsey (a : Fin 9 → Space 2)
    (hpaths : ∀ n : ℕ, 1 ≤ n → ∃ w lmb μ,
      Path (fun i => embed 2 (a i)) w lmb ∧ Path (fun i => embed 2 (a i)) w μ ∧ 0 < lmb ∧ μ / lmb < 1 / (n : ℝ)) :
    Ramsey a := by
  classical
  let ea i := embed 2 (a i)
  have hmono r (c : FiniteEuclidean → Fin r) : ∃ b : Fin 9 → FiniteEuclidean,
      (∀ i j, ‖b i - b j‖ = ‖ea i - ea j‖) ∧ ∃ k : Fin r, ∀ i, c (b i) = k := by
    let _ := ultraMonoid (M := Strings)
    have hcorner : ∃ (p : Ultrafilter Strings) (Ψ : LetterGroup →ₙ* Ultrafilter Strings),
        ∀ z, Ψ (FreeGroup.of z) = p * pure (FreeMonoid.of z) * p := by
      let S := Ultrafilter Strings
      let ideals : Set (Set S) := {N | IsClosed N ∧ N.Nonempty ∧ ∀ x y, y ∈ N → x * y ∈ N}
      obtain ⟨N, hN⟩ : ∃ N, Minimal (· ∈ ideals) N := zorn_superset _ fun ch hcs hchain =>
        ⟨⋂₀ ch, ⟨isClosed_sInter fun N hN => (hcs hN).1, by
          obtain rfl | hcn := ch.eq_empty_or_nonempty
          · simp
          · have _ : Nonempty ch := hcn.coe_sort
            exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
              (fun A hA B hB => (hchain.total hA hB).elim (fun h => ⟨A, hA, le_rfl, h⟩) fun h => ⟨B, hB, h, le_rfl⟩)
              (fun M hM => (hcs hM).2.1) (fun M hM => (hcs hM).1.isCompact) (fun M hM => (hcs hM).1),
          fun x y hy => mem_sInter.mpr fun M hM => (hcs hM).2.2 x y (mem_sInter.mp hy M hM)⟩,
          fun _ hM => sInter_subset_of_mem hM⟩
      obtain ⟨p, hpN, hp⟩ := exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left N
        hN.prop.2.1 hN.prop.1.isCompact fun x _ y hy => hN.prop.2.2 x y hy
      have hinv (y : S) (hpy : p * y = y) (hyp : y * p = y) : ∃ v : S, p * v = v ∧ v * p = v ∧ v * y = p := by
        have hpr : Set.range (· * y) = N := hN.eq_of_subset
          ⟨(isCompact_range (Ultrafilter.continuous_mul_left y)).isClosed, ⟨_, y, rfl⟩,
            by rintro a _ ⟨b, rfl⟩; exact ⟨a * b, mul_assoc a b y⟩⟩
          (by rintro _ ⟨a, rfl⟩; exact hN.prop.2.2 a y (hyp ▸ hN.prop.2.2 y p hpN))
        obtain ⟨v, hv⟩ := hpr ▸ hpN; dsimp at hv
        exact ⟨p * v * p, by simp only [← mul_assoc, hp], by simp only [mul_assoc, hp], by rw [mul_assoc, mul_assoc, hpy, hv, hp]⟩
      choose iv hiv using hinv
      let C := {x : S // p * x = x ∧ x * p = x}
      let _ : Mul C := ⟨fun x y => ⟨x.1 * y.1, by rw [← mul_assoc, x.2.1], by rw [mul_assoc, y.2.2]⟩⟩
      let _ : One C := ⟨⟨p, hp, hp⟩⟩
      let _ : Inv C := ⟨fun y => ⟨iv y.1 y.2.1 y.2.2, (hiv _ _ _).1, (hiv _ _ _).2.1⟩⟩
      let _ : Group C := Group.ofLeftAxioms (fun _ _ _ => Subtype.ext (mul_assoc _ _ _))
        (fun x => Subtype.ext x.2.1) (fun x => Subtype.ext (hiv _ _ _).2.2)
      let letter z : C := ⟨p * pure (FreeMonoid.of z) * p, by simp [← mul_assoc, hp], by simp [mul_assoc, hp]⟩
      exact ⟨p, { toFun := fun g => (FreeGroup.lift letter g).1, map_mul' := fun _ _ => by simp [map_mul]; rfl },
        fun _ => by simp [letter]⟩
    obtain ⟨β, _, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 9) (Fin r)
    let n := Fintype.card β + 1
    obtain ⟨w, lmb, μ, hp, hm, hlmb, hratio⟩ := hpaths n (by omega)
    have hW : ∃ W, ∀ t : ℕ, 1 ≤ t → t ≤ n → Path ea W (1 / (t : ℝ)) := by
      have hscale {w u} (h : Path ea w u) (c : ℝ) (hc : 0 ≤ c) :
          Path ea (fun i => FreeGroup.map (fun z => Real.sqrt c • z) (w i)) (c * u) := by
        induction h with
        | diag g => simpa using Path.diag (a := ea) (FreeGroup.map (fun z => Real.sqrt c • z) g)
        | copy b hb =>
          simpa using Path.copy (a := ea) (fun i => Real.sqrt c • b i) fun i j => by
            rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc, hb]; ring
        | mul _ _ ihu ihv => simpa [Pi.mul_def, mul_add] using ihu.mul ihv
      let ρ := μ / lmb
      let w₀ i := FreeGroup.map (fun z => (Real.sqrt lmb)⁻¹ • z) (w i)
      have hp₀ : Path ea w₀ 1 := by simpa [w₀, inv_mul_cancel₀ hlmb.ne'] using hscale hp lmb⁻¹ (by positivity)
      have hm₀ : Path ea w₀ ρ := by simpa [w₀, ρ, div_eq_inv_mul] using hscale hm lmb⁻¹ (by positivity)
      have hρ : ρ < 1 := hratio.trans_le (div_le_one_of_le₀ (by simp [n]) (by positivity))
      let v j : ℝ := if j < n then 1 / (j + 1 : ℕ) else ρ
      have hv j (hj : j < n) : v (j + 1) ≤ v j := by
        dsimp [v]; rw [ite_eq_left hj]; split_ifs with hj'
        · gcongr; omega
        · simpa [show j + 1 = n by omega, ρ] using hratio.le
      let cc j := (v j - v (j + 1)) / (1 - ρ)
      let ww j i := FreeGroup.map (fun z => Real.sqrt (cc j) • z) (w₀ i)
      refine ⟨((List.range n).map ww).prod, fun t ht htn => ?_⟩
      let k := t - 1
      let u j := if j < k then cc j * ρ else cc j
      have hprod m (hm' : m ≤ n) : Path ea ((List.range m).map ww).prod (∑ j ∈ range m, u j) := by
        induction m with
        | zero => simpa [Pi.one_def] using Path.diag (a := ea) 1
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, sum_range_succ]
          refine (ih (by omega)).mul ?_
          have hcm := div_nonneg (sub_nonneg.mpr (hv m (by omega))) (by linarith : 0 ≤ 1 - ρ)
          dsimp [u]; split_ifs
          · exact hscale hm₀ (cc m) hcm
          · simpa using hscale hp₀ (cc m) hcm
      have hs : ∑ j ∈ range n, u j = v k := by
        have h1ρ := sub_ne_zero.mpr hρ.ne'
        have hv0 : v 0 = 1 := by simp [v]
        have h1 : ∑ j ∈ range n, cc j = 1 := by
          dsimp [cc]; rw [← sum_div, sum_range_sub', hv0, show v n = ρ by simp [v], div_self h1ρ]
        have h2 : ∑ j ∈ range n, (cc j - u j) = 1 - v k := by
          rw [← sum_subset (range_mono (by omega : k ≤ n)) fun j _ hj => by simp [u, mem_range.not.mp hj],
            sum_congr rfl fun j hj => show cc j - u j = v j - v (j + 1) by simp [u, mem_range.mp hj, cc]; field_simp,
            sum_range_sub', hv0]
        rw [sum_sub_distrib, h1] at h2; linarith
      simpa only [hs, v, ite_eq_left (by omega : k < n), k, Nat.sub_add_cancel ht] using hprod n le_rfl
    obtain ⟨W, hW⟩ := hW
    obtain ⟨p, Ψ, hgen⟩ := hcorner
    let fl x := flatten (FreeMonoid.toList x)
    let Realizes (u : ℝ) (U : Fin 9 → Ultrafilter Strings) : Prop :=
      ∀ B : Fin 9 → Set Strings, (∀ i, B i ∈ U i) → ∃ xs : Fin 9 → Strings,
        (∀ i j, (FreeMonoid.toList (xs i)).length = (FreeMonoid.toList (xs j)).length) ∧
        (∀ i j, ‖fl (xs i) - fl (xs j)‖ ^ 2 = u * ‖ea i - ea j‖ ^ 2) ∧ ∀ i, xs i ∈ B i
    have hR0 U : Realizes 0 (fun _ => U) := fun B hB => by
      obtain ⟨x, hx⟩ := (Filter.eventually_all.mpr hB).exists
      exact ⟨fun _ => x, fun _ _ => rfl, fun _ _ => by simp, hx⟩
    have hRmul {u v U V} (hU : Realizes u U) (hV : Realizes v V) : Realizes (u + v) (fun i => U i * V i) :=
      fun B hB => by
        obtain ⟨xs, hlx, hdx, hx⟩ := hU (fun i => {x | {y | x * y ∈ B i} ∈ V i}) fun i =>
          (Ultrafilter.eventually_mul _ _ _).mp (hB i)
        obtain ⟨ys, hly, hdy, hy⟩ := hV (fun i => {y | xs i * y ∈ B i}) hx
        refine ⟨fun i => xs i * ys i, fun i j => ?_, fun i j => ?_, hy⟩
        · simp [hlx i j, hly i j]
        · simp [fl, flatten_append_dist _ _ _ _ (hlx i j), hdx i j, hdy i j, add_mul]
    have hRpath {w u} (h : Path ea w u) : Realizes u (fun i => Ψ (w i)) := by
      induction h with
      | diag g => exact hR0 (Ψ g)
      | copy b hb =>
        have hcb : Realizes _ (fun i => pure (FreeMonoid.of (b i))) := fun B hB =>
          ⟨fun i => FreeMonoid.of (b i), fun _ _ => rfl, fun i j => by
            simp [fl, flatten, ← map_sub]; exact hb i j, hB⟩
        simpa [hgen] using hRmul (hRmul (hR0 p) hcb) (hR0 p)
      | mul _ _ ihu ihv => simpa using hRmul ihu ihv
    let coloring x := c (fl x)
    let L : List β := univ.toList
    let C (x : β → Fin 9) := (ultraColor_exists (L.map fun j => Ψ (W (x j))).prod coloring).choose
    obtain ⟨line, k, hline⟩ := hHJ C
    let S := (univ : Finset β).filter fun j => line.idxFun j = none
    let t := S.card
    have ht : 1 ≤ t := card_pos.mpr <| by obtain ⟨j, hj⟩ := line.proper; exact ⟨j, by simp [S, hj]⟩
    have hWt := hRpath (hW t ht ((card_le_univ S).trans (Nat.le_succ _)))
    let u j : ℝ := if line.idxFun j = none then 1 / (t : ℝ) else 0
    have hRlist (l : List β) : Realizes (l.map u).sum (fun i => (l.map fun j => Ψ (W (line i j))).prod) := by
      induction l with
      | nil => exact hR0 (pure 1)
      | cons j l ih =>
        cases he : line.idxFun j with
        | none => simpa [u, he, Combinatorics.Line.coe_apply] using hRmul hWt ih
        | some x => simpa [u, he, Combinatorics.Line.coe_apply] using hRmul (hR0 (Ψ (W x))) ih
    have hsum1 : (L.map u).sum = 1 := by simp [L, u, ← sum_filter]; exact mul_inv_cancel₀ (by positivity)
    obtain ⟨xs, _, hdx, hxB⟩ := (hsum1 ▸ hRlist L) (fun _ => {x | coloring x = k}) fun i =>
      hline i ▸ (ultraColor_exists (L.map fun j => Ψ (W (line i j))).prod coloring).choose_spec
    exact ⟨fun i => fl (xs i), fun i j => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using hdx i j), k, hxB⟩
  intro r _; by_contra hbad; push Not at hbad
  choose c hc using fun n => hbad (n + 1) (by omega)
  let U := Ultrafilter.of (atTop : Filter ℕ); let tr n z := truncate (n + 1) z
  let C z := (ultraColor_exists U fun n => c n (tr n z)).choose
  obtain ⟨b, hb, k, hbk⟩ := hmono r C
  obtain ⟨n, hn, hcol⟩ := ((Filter.eventually_all.mpr fun i => (Ultrafilter.of_le atTop) (eventually_embed_truncate (b i))).and
    (Filter.eventually_all.mpr fun i => (ultraColor_exists U fun n => c n (tr n (b i))).choose_spec)).exists
  obtain ⟨i, hi⟩ := hc n (fun i => tr n (b i))
    (fun i j => by simp only [dist_eq_norm]; rw [← (embed (n + 1)).norm_map, map_sub, hn i, hn j, hb]; simp [ea, ← map_sub]) k
  exact hi ((hcol i).trans (hbk i))

end UltraPaths
end Paths

section Averaging
open Finset
open scoped BigOperators commutatorElement
variable {G H X : Type*} [Group G] [Group H] [MulAction H X]

def SameOrbit (x y : X) : Prop := ∃ h : H, h • x = y

def zeroCost (L : Subgroup G) : NormalCost L :=
  ⟨fun _ => 0, fun _ => le_rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => by simp⟩

lemma NormalCost.product_difference {L : Subgroup G} [L.Normal] (c : NormalCost L) {α : Type*}
    (l : List α) (a b : α → G) (h : ∀ j ∈ l, a j * (b j)⁻¹ ∈ L) :
    (l.map a).prod * ((l.map b).prod)⁻¹ ∈ L ∧
    c.cost ((l.map a).prod * ((l.map b).prod)⁻¹) ≤ (l.map fun j => c.cost (a j * (b j)⁻¹)).sum := by
  induction l with
  | nil => simp [c.one, L.one_mem]
  | cons j l ih =>
    obtain ⟨hm, hc⟩ := ih fun k hk => h k (by simp [hk])
    have hj := h j (by simp)
    let z := (l.map a).prod * ((l.map b).prod)⁻¹
    have hz := (inferInstance : L.Normal).conj_mem _ hm (a j)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [show (a j * (l.map a).prod) * (b j * (l.map b).prod)⁻¹ = (a j * z * (a j)⁻¹) * (a j * (b j)⁻¹) by dsimp [z]; group]
    exact ⟨L.mul_mem hz hj, (c.mul _ hz _ hj).trans (by rw [c.conj z hm]; linarith)⟩

def groupList (H : Type*) [Fintype H] : List H := (univ : Finset H).toList

def orbitAverage [Fintype H] (w : X → G) (x : X) : G :=
  ((groupList H).map fun h => w (h • x)).prod

inductive Evolution [Fintype H] : (X → G) → (X → G) → ℕ → Prop
  | refl (w) : Evolution w w 1
  | normalize {w v n} : Evolution w v n → (a : G) → Evolution w (fun x => v x * a) n
  | average {w v n} : Evolution w v n → Evolution w (orbitAverage (H := H) v) (Fintype.card H * n)

lemma Evolution.trans [Fintype H] {w v u : X → G} {m n : ℕ}
    (h : Evolution (H := H) w v m) (h' : Evolution (H := H) v u n) : Evolution (H := H) w u (n * m) := by
  induction h' with
  | refl => simpa using h
  | normalize _ a ih => exact ih.normalize a
  | average _ ih => rw [mul_assoc]; exact ih.average

lemma Evolution.positive [Fintype H] {w v : X → G} {n : ℕ} (h : Evolution (H := H) w v n) : 0 < n := by
  induction h with
  | refl => exact Nat.zero_lt_one
  | normalize _ _ ih => exact ih
  | average _ ih => exact Nat.mul_pos Fintype.card_pos ih

def OrbitBound {L : Subgroup G} (c : NormalCost L) (w : X → G) (b : ℝ) (x : X) : Prop :=
  ∀ y z, SameOrbit (H := H) x y → SameOrbit (H := H) x z → w y * (w z)⁻¹ ∈ L ∧ c.cost (w y * (w z)⁻¹) ≤ b

lemma OrbitBound.evolve [Fintype H] {L : Subgroup G} [L.Normal] {c : NormalCost L} {b : ℝ}
    {w v : X → G} {n : ℕ} {x : X} (h : Evolution (H := H) w v n)
    (hw : OrbitBound (H := H) c w b x) : OrbitBound (H := H) c v (b * n) x := by
  induction h with
  | refl => simpa using hw
  | normalize _ a ih => intro y z hy hz; simpa [mul_assoc] using ih y z hy hz
  | @average v' n' _ ih =>
    intro y z ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    have h' g := ih _ _ ⟨g * g₁, by rw [mul_smul, hg₁]⟩ ⟨g * g₂, by rw [mul_smul, hg₂]⟩
    have hpd := c.product_difference (groupList H) (fun g => v' (g • y)) (fun g => v' (g • z)) fun g _ => (h' g).1
    refine ⟨hpd.1, hpd.2.trans ((List.sum_le_sum fun g _ => (h' g).2).trans_eq ?_)⟩
    simp [List.map_const', groupList, List.sum_replicate, nsmul_eq_mul, mul_left_comm]

lemma finite_group_averaging [Fintype H] [Fintype X] (N : Subgroup G) [N.Normal] (r : ℕ)
    (c : NormalCost (Derived N r)) (letter : X → G) (hletter : ∀ x y, letter x * (letter y)⁻¹ ∈ N)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (w : X → G) (m : ℕ), Evolution (H := H) letter w m ∧ 0 < m ∧
      ∀ x y, SameOrbit (H := H) x y → w x * (w y)⁻¹ ∈ Derived N r ∧ c.cost (w x * (w y)⁻¹) ≤ δ * m := by
  classical
  have evolve_fin w (Good : X → (X → G) → ℕ → Prop)
      (hp : ∀ {v u n k}, Evolution (H := H) v u k → ∀ x, Good x v n → Good x u (k * n))
      (hi : ∀ {v n}, Evolution (H := H) w v n → ∀ x, ∃ u k, Evolution (H := H) v u k ∧ Good x u (k * n)) :
      ∃ v n, Evolution (H := H) w v n ∧ ∀ x, Good x v n := by
    suffices ∀ t : Finset X, ∃ v n, Evolution (H := H) w v n ∧ ∀ x ∈ t, Good x v n from by simpa using this univ
    intro t; induction t using Finset.induction_on with
    | empty => exact ⟨w, 1, .refl _, by simp⟩
    | @insert x t _ ih =>
      obtain ⟨v, n, hev, hv⟩ := ih; obtain ⟨u, k, heu, hu⟩ := hi hev x
      exact ⟨u, k * n, hev.trans heu, fun y hy => (mem_insert.mp hy).elim (· ▸ hu) (hp heu y ∘ hv y)⟩
  have hraise (v : X → G) (x : X) (hv : OrbitBound (H := H) (zeroCost N) v 0 x) :
      ∃ u k, Evolution (H := H) v u k ∧ OrbitBound (H := H) (zeroCost (Derived N r)) u 0 x := by
    clear c
    induction r with
    | zero => exact ⟨v, 1, .refl _, hv⟩
    | succ r ih =>
      obtain ⟨u, k, heu, hu⟩ := ih
      refine ⟨_, _, (heu.normalize (u x)⁻¹).average, fun y z ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨?_, by simp [zeroCost]⟩⟩
      let M := Derived N r; let q := QuotientGroup.mk' ⁅M, M⁆; let d := g₂ * g₁⁻¹
      rw [← div_eq_mul_inv]; apply QuotientGroup.eq_iff_div_mem.mp
      change q (orbitAverage (H := H) (fun a => u a * (u x)⁻¹) y) = q (orbitAverage (H := H) (fun a => u a * (u x)⁻¹) z)
      rw [show z = d • y by rw [← hg₁, ← mul_smul, inv_mul_cancel_right, hg₂]]
      simp only [orbitAverage, map_list_prod, List.map_map, Function.comp_def]
      have hperm : ((groupList H).map (· * d)).Perm (groupList H) :=
        (List.perm_ext_iff_of_nodup ((nodup_toList _).map (mul_left_injective _)) (nodup_toList _)).mpr fun g =>
          by simp; exact ⟨g * d⁻¹, by group⟩
      have hp := hperm.map fun g => q (u (g • y) * (u x)⁻¹)
      simp only [List.map_map, Function.comp_def, mul_smul] at hp
      have hm g' := (hu _ x ⟨g' * d * g₁, by rw [mul_smul, mul_smul, hg₁]⟩ ⟨1, one_smul _ _⟩).1
      refine (hp.prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall fun g₁' g₂' => ?_))).symm
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator (hm g₁') (hm g₂'))
  obtain ⟨v, n, hev, hv⟩ := evolve_fin letter (fun x v _ => OrbitBound (H := H) (zeroCost (Derived N r)) v 0 x)
    (fun he _ hx => by simpa using hx.evolve he) (fun he x => hraise _ x
      (by simpa using (show OrbitBound (H := H) (zeroCost N) letter 0 x from fun _ _ _ _ => ⟨hletter _ _, by simp [zeroCost]⟩).evolve he))
  have hsmall (u : X → G) (x : X) (hu : OrbitBound (H := H) (zeroCost (Derived N r)) u 0 x) :
      ∃ u' k', Evolution (H := H) u u' k' ∧ OrbitBound (H := H) c u' (δ * k') x := by
    let L := Derived N r; let kH := Fintype.card H
    let u₀ y := u y * (u x)⁻¹; let B := ∑ y, c.cost (u₀ y)
    have hB : 0 ≤ B := sum_nonneg fun _ _ => c.nonneg _
    have hstep w B' (hw : ∀ y, SameOrbit (H := H) x y → w y ∈ L ∧ c.cost (w y) ≤ B') y (hxy : SameOrbit (H := H) x y) :
        orbitAverage (H := H) w y * (w x)⁻¹ ∈ L ∧ c.cost (orbitAverage (H := H) w y * (w x)⁻¹) ≤ (kH - 1 : ℝ) * B' := by
      obtain ⟨g, hg⟩ := hxy
      obtain ⟨p, q, he⟩ := List.mem_iff_append.mp (mem_toList.mpr (mem_univ g⁻¹))
      have hg' : g⁻¹ • y = x := by rw [← hg, inv_smul_smul]
      have hpart (l : List H) : (l.map fun h => w (h • y)).prod ∈ L ∧
          c.cost (l.map fun h => w (h • y)).prod ≤ (l.length : ℝ) * B' := by
        have hpd := c.product_difference l (fun h => w (h • y)) (fun _ => 1) fun h _ => by
          simpa using (hw _ ⟨h * g, by rw [mul_smul, hg]⟩).1
        simp only [List.map_const', List.prod_replicate, one_pow, inv_one, mul_one] at hpd
        exact ⟨hpd.1, hpd.2.trans ((List.sum_le_sum fun h _ => (hw _ ⟨h * g, by rw [mul_smul, hg]⟩).2).trans_eq (by simp))⟩
      obtain ⟨ha, hca⟩ := hpart p; obtain ⟨hb', hcb⟩ := hpart q
      have hc := (inferInstance : L.Normal).conj_mem _ hb' (w x)
      rw [show orbitAverage (H := H) w y * (w x)⁻¹ = (p.map fun h => w (h • y)).prod *
          (w x * (q.map fun h => w (h • y)).prod * (w x)⁻¹) by simp [orbitAverage, groupList, he, hg', List.prod_append, mul_assoc]]
      refine ⟨L.mul_mem ha hc, ?_⟩
      have hlen : (kH : ℝ) = p.length + (q.length + 1) := by
        exact_mod_cast (by simpa [kH] using congrArg List.length he)
      have hmul := c.mul _ ha _ hc; rw [c.conj _ hb'] at hmul; rw [hlen]; nlinarith
    have hiter j : ∃ w, Evolution (H := H) u₀ w (kH ^ j) ∧
        ∀ y, SameOrbit (H := H) x y → w y ∈ L ∧ c.cost (w y) ≤ B * (kH - 1 : ℝ) ^ j := by
      induction j with
      | zero => exact ⟨u₀, .refl _, fun y hy =>
          ⟨(hu y x hy ⟨1, one_smul _ _⟩).1, by simpa using single_le_sum (fun z _ => c.nonneg (u₀ z)) (mem_univ y)⟩⟩
      | succ j ih =>
        obtain ⟨w, hew, hw⟩ := ih
        exact ⟨fun y => orbitAverage (H := H) w y * (w x)⁻¹,
          by convert hew.average.normalize (w x)⁻¹ using 1; ring,
          fun y hy => ⟨(hstep w _ hw y hy).1, by convert (hstep w _ hw y hy).2 using 1; ring⟩⟩
    have hh' : (0 : ℝ) < kH := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * B + 1) by positivity)
      (show (kH - 1 : ℝ) / kH < 1 by rw [div_lt_one hh']; linarith)
    have hrate : 2 * (B * (kH - 1 : ℝ) ^ j) ≤ δ * ((kH ^ j : ℕ) : ℝ) := by
      rw [div_pow, div_lt_div_iff₀ (pow_pos hh' j) (by positivity)] at hj
      have : (1 : ℝ) ≤ kH := by exact_mod_cast Fintype.card_pos (α := H)
      have : 0 ≤ (kH - 1 : ℝ) ^ j := pow_nonneg (by linarith) _
      push_cast; nlinarith
    obtain ⟨w, hew, hw⟩ := hiter j
    refine ⟨w, kH ^ j, by simpa using (Evolution.normalize (.refl u) (u x)⁻¹).trans hew, fun y z hy hz =>
      ⟨L.mul_mem (hw y hy).1 (L.inv_mem (hw z hz).1), ?_⟩⟩
    have := c.mul _ (hw y hy).1 _ (L.inv_mem (hw z hz).1); rw [c.inv _ (hw z hz).1] at this
    linarith [(hw y hy).2, (hw z hz).2]
  obtain ⟨w, m, hew, hw⟩ := evolve_fin v (fun x w m => OrbitBound (H := H) c w (δ * m) x)
    (fun he _ hx => by simpa [Nat.cast_mul, mul_assoc, mul_comm] using hx.evolve he)
    (fun he x => by
      obtain ⟨u', k', he', hu'⟩ := hsmall _ x (by simpa using (hv x).evolve he)
      exact ⟨u', k', he', fun y z hy hz => ⟨(hu' y z hy hz).1, (hu' y z hy hz).2.trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_mul_of_pos_right k' he.positive) hδ.le)⟩⟩)
  exact ⟨w, m * n, hev.trans hew, (hev.trans hew).positive, fun x y hxy =>
    ⟨(hw x x y ⟨1, one_smul _ _⟩ hxy).1, (hw x x y ⟨1, one_smul _ _⟩ hxy).2.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_mul_of_pos_right m hev.positive) hδ.le)⟩⟩

end Averaging

section Lattice
open MeasureTheory Filter Matrix Finset AddMonoidAlgebra Ideal
open scoped BigOperators Pointwise Topology

abbrev Lattice (k : ℕ) := Fin k → ℤ
abbrev RationalSpace (k : ℕ) := Fin k → ℚ
abbrev LatticeRing (k : ℕ) := AddMonoidAlgebra ℚ (Lattice k)

def rationalize {k : ℕ} : Lattice k →+ RationalSpace k where
  toFun γ j := (γ j : ℚ)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

def cosetPushforward {k : ℕ} (Λ : AddSubgroup (Lattice k)) (ν : LatticeRing k) :
    (Lattice k ⧸ Λ) →₀ ℚ := Finsupp.mapDomain (QuotientAddGroup.mk' Λ) ν.coeff

def coeffLin {k : ℕ} (g : Lattice k → ℚ) : LatticeRing k →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ g).comp (coeffLinearEquiv ℚ).toLinearMap

@[simp] lemma coeffLin_single {k : ℕ} (g : Lattice k → ℚ) (γ : Lattice k) (q : ℚ) :
    coeffLin g (single γ q) = q * g γ := by simp [coeffLin, Finsupp.linearCombination_apply]

def firstMoment {k : ℕ} (a : Fin k) : LatticeRing k →ₗ[ℚ] ℚ := coeffLin fun γ => γ a
def secondMoment {k : ℕ} (a b : Fin k) : LatticeRing k →ₗ[ℚ] ℚ := coeffLin fun γ => (γ a : ℚ) * γ b

def augmentation {k : ℕ} : LatticeRing k →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (Lattice k) 1
def augmentationIdeal {k : ℕ} : Ideal (LatticeRing k) := RingHom.ker augmentation

lemma coeffLin_mul {k : ℕ} (g : Lattice k → ℚ) (x y : LatticeRing k) :
    coeffLin g (x * y) = ∑ γ ∈ x.coeff.support, ∑ δ ∈ y.coeff.support, x.coeff γ * y.coeff δ * g (γ + δ) := by
  rw [AddMonoidAlgebra.mul_def]; simp [Finsupp.sum, map_sum, coeffLin_single]

lemma coeffLin_apply {k : ℕ} (g : Lattice k → ℚ) (x : LatticeRing k) :
    coeffLin g x = ∑ γ ∈ x.coeff.support, x.coeff γ * g γ := by
  simp [coeffLin, Finsupp.linearCombination_apply, Finsupp.sum]

lemma augmentation_apply {k : ℕ} (x : LatticeRing k) : augmentation x = ∑ γ ∈ x.coeff.support, x.coeff γ := by
  simp [augmentation, AddMonoidAlgebra.lift_apply, Finsupp.sum]

lemma firstMoment_mul {k : ℕ} (x y : LatticeRing k) (a : Fin k) :
    firstMoment a (x * y) = augmentation x * firstMoment a y + firstMoment a x * augmentation y := by
  rw [firstMoment, coeffLin_mul, sum_comm]
  simp only [augmentation_apply, coeffLin_apply, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [Pi.add_apply, Int.cast_add]; ring

lemma secondMoment_mul {k : ℕ} (x y : LatticeRing k) (a b : Fin k) :
    secondMoment a b (x * y) = augmentation x * secondMoment a b y + secondMoment a b x * augmentation y +
      firstMoment a x * firstMoment b y + firstMoment b x * firstMoment a y := by
  rw [secondMoment, coeffLin_mul, sum_comm]
  simp only [firstMoment, augmentation_apply, coeffLin_apply, mul_sum, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [Pi.add_apply, Int.cast_add]; ring

lemma aug_sq_le {k : ℕ} {x : LatticeRing k} (hx : x ∈ (augmentationIdeal : Ideal (LatticeRing k)) ^ 2) :
    augmentation x = 0 ∧ ∀ a, firstMoment a x = 0 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on (C := fun y => augmentation y = 0 ∧ ∀ a, firstMoment a y = 0) hx
    (fun u hu v hv => ⟨by simp [show augmentation u = 0 from hu], fun a =>
      by simp [firstMoment_mul, show augmentation u = 0 from hu, show augmentation v = 0 from hv]⟩)
    fun _ _ ha hb => ⟨by simp [ha.1, hb.1], fun a => by simp [ha.2 a, hb.2 a]⟩

lemma aug_cube_le {k : ℕ} {x : LatticeRing k} (hx : x ∈ (augmentationIdeal : Ideal (LatticeRing k)) ^ 3) :
    augmentation x = 0 ∧ (∀ a, firstMoment a x = 0) ∧ ∀ a b, secondMoment a b x = 0 := by
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on
    (C := fun y => augmentation y = 0 ∧ (∀ a, firstMoment a y = 0) ∧ ∀ a b, secondMoment a b y = 0) hx
    (fun u hu v hv => by
      obtain ⟨hv0, hv1⟩ := aug_sq_le hv
      have hu0 : augmentation u = 0 := hu
      exact ⟨by simp [hu0], fun a => by simp [firstMoment_mul, hu0, hv0],
        fun a b => by simp [secondMoment_mul, hu0, hv0, hv1]⟩)
    fun _ _ ha hb => ⟨by simp [ha.1, hb.1], fun a => by simp [ha.2.1 a, hb.2.1 a],
      fun a b => by simp [ha.2.2 a b, hb.2.2 a b]⟩

lemma nil_exp_decomp {R : Type*} [CommRing R] [Algebra ℚ R] {a : R} (ha : IsNilpotent a) :
    ∃ c : R, IsNilpotent.exp a = 1 + a + a ^ 2 * c := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨∑ i ∈ range n, ((i + 2).factorial : ℚ)⁻¹ • a ^ i, ?_⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right n 2) hn),
    show n + 2 = 2 + n by omega, sum_range_add,
    show ∑ i ∈ range 2, (i.factorial : ℚ)⁻¹ • a ^ i = 1 + a by simp [sum_range_succ]]
  congr 1; simp [mul_sum, pow_add, add_comm 2, mul_comm]

lemma integerize_finsupp {α : Type*} (f : α →₀ ℚ) :
    ∃ (M : ℕ) (z : α →₀ ℤ), 0 < M ∧ ∀ a, (z a : ℚ) = M * f a := by
  classical
  let A : Matrix Unit f.support ℚ := fun _ a => f a
  refine ⟨A.den, f.mapRange (fun q => Int.floor ((A.den : ℚ) * q)) (by simp),
    Nat.pos_of_ne_zero A.den_ne_zero, fun a => ?_⟩
  by_cases ha : a ∈ f.support
  · rw [Finsupp.mapRange_apply, mul_comm,
      ← (div_eq_iff (by exact_mod_cast A.den_ne_zero)).mp (A.num_div_den () ⟨a, ha⟩), Int.floor_intCast]
  · simp [Finsupp.notMem_support_iff.mp ha]

def latticeSample {k : ℕ} (n : ℕ) (γ : Fin k → ℤ) : Fin k → ℝ := fun j => (γ j : ℝ) / n

lemma lattice_riemann {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun n : ℕ => (∑' γ : Fin k → ℤ, f (latticeSample n γ)) / (n : ℝ) ^ k) atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨R, hR, hfR⟩ := hfc.exists_pos_le_norm
  let s := Metric.closedBall (0 : Fin k → ℝ) R
  have hs : Function.support f ⊆ s := fun x hx => by
    simp [s]; by_contra h; exact hx (hfR x (le_of_not_ge h))
  have h := tendsto_tsum_div_pow_atTop_integral s f hf Metric.isBounded_closedBall measurableSet_closedBall
    (measure_mono_null Metric.frontier_closedBall_subset_sphere (volume.addHaar_sphere_of_ne_zero 0 hR.ne'))
  rw [show (∫ x in s, f x) = ∫ x, f x by rw [← integral_indicator measurableSet_closedBall, Set.indicator_eq_self.mpr hs],
    Fintype.card_fin] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : NeZero n := ⟨by omega⟩
  have hnr : (n : ℝ) ≠ 0 := by positivity
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin k)))
  have hmem (γ : Fin k → ℤ) : latticeSample n γ ∈ (n : ℝ)⁻¹ • (L : Set (Fin k → ℝ)) := by
    rw [← Submodule.coe_pointwise_smul]
    exact BoxIntegral.unitPartition.mem_smul_span_iff.mpr fun j => ⟨γ j, by simp [latticeSample, mul_div_cancel₀ _ hnr]⟩
  let e : {γ : Fin k → ℤ // latticeSample n γ ∈ s} ≃ ↑(s ∩ (n : ℝ)⁻¹ • L) :=
    Equiv.ofBijective (fun γ => ⟨latticeSample n γ, γ.2, hmem γ.1⟩)
      ⟨fun _ _ h => Subtype.ext <| funext fun j => by
          exact_mod_cast (div_left_inj' hnr).mp (congrFun (congrArg Subtype.val h) j),
       fun ⟨x, hxs, hxl⟩ => by
        rw [← Submodule.coe_pointwise_smul] at hxl
        choose γ hγ using BoxIntegral.unitPartition.mem_smul_span_iff.mp hxl
        have hγ' : latticeSample n γ = x := funext fun j => by
          dsimp [latticeSample]; rw [show (γ j : ℝ) = n * x j from hγ j, mul_div_cancel_left₀ _ hnr]
        exact ⟨⟨γ, hγ'.symm ▸ hxs⟩, Subtype.ext hγ'⟩⟩
  congr 1; rw [← tsum_subtype_eq_of_support_subset (s := {γ | latticeSample n γ ∈ s}) fun _ hγ => hs hγ]
  exact (e.tsum_eq fun x => f x).symm

section Pipeline
variable {k : ℕ} {a : Fin 9 → Space 2} {w₀ : Fin k → ℝ} {U : Matrix (Fin 2) (Fin k) ℝ}
  {C : Matrix (Fin k) (Fin k) ℚ} (hC : C.IsSymm)
  (hU : U * C.map (Rat.cast : ℚ → ℝ) * U.transpose = 1)
  {φ : Fin 9 → Lattice k →+ ℝ}
  (hφ : ∀ i γ, φ i γ = ∑ j, (γ j : ℝ) * (w₀ j + ∑ α, a i α * U α j))
  (hquot : ∀ i (R : Type) [CommRing R] [Algebra ℚ R] (gi : RationalSpace k →ₗ[ℚ] R),
    (∀ γ ∈ (φ i).ker, gi (rationalize γ) = 0) → ∑ a, ∑ b, C a b • (gi (Pi.single a 1) * gi (Pi.single b 1)) = 0)

include hC hquot in
lemma finite_lattice_identity :
    ∃ ν : LatticeRing k, (∀ i, cosetPushforward (φ i).ker ν = 0) ∧ augmentation ν = 0 ∧
      (∀ a, firstMoment a ν = 0) ∧ ∀ a b, secondMoment a b ν = C a b := by
  classical
  have _ : IsNoetherianRing (LatticeRing k) := Algebra.FiniteType.isNoetherianRing ℚ (LatticeRing k)
  let I := augmentationIdeal (k := k)
  let cosetMap (L : AddSubgroup (Lattice k)) := mapDomainAlgHom ℚ ℚ (QuotientAddGroup.mk' L)
  let J i := RingHom.ker (cosetMap (φ i).ker)
  let f := LinearMap.pi fun i => Algebra.linearMap (LatticeRing k) (LatticeRing k ⧸ J i)
  obtain ⟨m, hm⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range f)
  let N := m + 6; let q := Ideal.Quotient.mk (I ^ N); let M := Ideal.map q I
  have hMN : M ^ N = ⊥ := by rw [← Ideal.map_pow, map_quotient_self]
  have hnil {u} (hu : u ∈ M) : IsNilpotent u := ⟨N, by simpa only [hMN, Ideal.mem_bot] using pow_mem_pow hu N⟩
  have hsub2 {K : Ideal (LatticeRing k ⧸ I ^ N)} {u} (hu : u ∈ K) (hnu : IsNilpotent u) :
      IsNilpotent.exp u - 1 - u ∈ K ^ 2 := by
    obtain ⟨c, hc⟩ := nil_exp_decomp hnu
    convert mul_mem_right c _ (pow_mem_pow hu 2) using 1; rw [hc]; ring
  have hex (a : Fin k) : ∃ u ∈ M, IsNilpotent.exp u = q (AddMonoidAlgebra.single (Pi.single a 1) 1) := by
    let z := q (AddMonoidAlgebra.single (Pi.single a 1) 1) - 1
    have hz : z ∈ M := by
      simpa [z] using Ideal.mem_map_of_mem q
        (show AddMonoidAlgebra.single (Pi.single a 1) (1 : ℚ) - 1 ∈ I by change augmentation _ = 0; simp [augmentation])
    have happrox t : ∃ u ∈ M, 1 + z - IsNilpotent.exp u ∈ M ^ (t + 1) := by
      induction t with
      | zero => exact ⟨0, M.zero_mem, by simpa using hz⟩
      | succ t ih =>
        obtain ⟨u, hu, he⟩ := ih
        let e := 1 + z - IsNilpotent.exp u
        have hei := pow_le_self (by omega) he
        refine ⟨u + e, M.add_mem hu hei, ?_⟩
        rw [IsNilpotent.exp_add_of_commute (Commute.all _ _) (hnil hu) (hnil hei)]
        have hu1 : IsNilpotent.exp u - 1 ∈ M := by
          simpa using M.add_mem (pow_le_self (by omega) (hsub2 hu (hnil hu))) hu
        convert (M ^ (t + 2)).neg_mem ((M ^ (t + 2)).add_mem ((pow_succ' M (t + 1)).symm ▸ mul_mem_mul hu1 he)
          (mul_mem_left _ (IsNilpotent.exp u) (((pow_mul M (t + 1) 2).symm ▸ pow_le_pow_right (by omega) : (M ^ (t + 1)) ^ 2 ≤ _)
            (hsub2 he (hnil hei))))) using 1; ring
    obtain ⟨u, hu, he⟩ := happrox N
    rw [pow_succ M N, hMN, Ideal.bot_mul, Ideal.mem_bot, sub_eq_zero] at he
    exact ⟨u, hu, by simpa [z] using he.symm⟩
  choose x hxM hxexp using hex
  choose l hlI hlq using fun a => (mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp (hxM a)
  let g : RationalSpace k →ₗ[ℚ] (LatticeRing k ⧸ I ^ N) := Fintype.linearCombination ℚ x
  have hgM (γ : Lattice k) : g (rationalize γ) ∈ M := by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun a _ => by simpa [rationalize, Int.cast_smul_eq_zsmul] using zsmul_mem (hxM a) (γ a)
  have hgexp (γ : Lattice k) : IsNilpotent.exp (g (rationalize γ)) = q (single γ 1) := by
    let expHom : Multiplicative M →* _ :=
      { toFun := fun u => IsNilpotent.exp u.toAdd.1, map_one' := IsNilpotent.exp_zero
        map_mul' := fun u v => IsNilpotent.exp_add_of_commute (Commute.all _ _) (hnil u.toAdd.2) (hnil v.toAdd.2) }
    let qHom : Multiplicative (Lattice k) →* _ := q.toMonoidHom.comp (AddMonoidAlgebra.of ℚ (Lattice k))
    have h1 : expHom.toHomUnits (Multiplicative.ofAdd ⟨g (rationalize γ), hgM γ⟩) = qHom.toHomUnits (Multiplicative.ofAdd γ) := by
      have hg' : (⟨g (rationalize γ), hgM γ⟩ : M) = ∑ a, γ a • (⟨x a, hxM a⟩ : M) :=
        Subtype.ext (by simp [g, Fintype.linearCombination_apply, rationalize, Int.cast_smul_eq_zsmul])
      have hγ' : γ = ∑ a, γ a • Pi.single a (1 : ℤ) := by ext b; simp [Pi.single_apply]
      rw [hg', ofAdd_sum, map_prod]; conv_rhs => rw [hγ', ofAdd_sum, map_prod]
      refine prod_congr rfl fun a _ => ?_
      rw [ofAdd_zsmul, ofAdd_zsmul, map_zpow, map_zpow]; congr 1; exact Units.ext (hxexp a)
    exact congrArg Units.val h1
  let Q := (1 / 2 : ℚ) • ∑ a, ∑ b, C a b • (l a * l b)
  have hQmem i : Q ∈ J i ⊔ I ^ (m + 3) := by
    refine sup_le_sup_left (pow_le_pow_right (show m + 3 ≤ N by omega)) (J i) ?_
    let K := J i ⊔ I ^ N
    let ψ := Ideal.Quotient.factorₐ ℚ (le_sup_right : I ^ N ≤ K)
    let gi := ψ.toLinearMap.comp g
    have hquad := hquot i _ gi fun γ hγ => by
      let w := gi (rationalize γ)
      have hnu : IsNilpotent w := (hnil (hgM γ)).map ψ
      obtain ⟨c, hc⟩ := nil_exp_decomp hnu
      have he1 : IsNilpotent.exp w = 1 := by
        change IsNilpotent.exp (ψ (g (rationalize γ))) = 1
        rw [← (hnil (hgM γ)).map_exp ψ, hgexp]
        change Ideal.Quotient.mk K (AddMonoidAlgebra.single γ 1) = 1
        have hsub : AddMonoidAlgebra.single γ (1 : ℚ) - 1 ∈ J i := by
          change cosetMap (φ i).ker (AddMonoidAlgebra.single γ 1 - 1) = 0
          rw [map_sub, map_one, show cosetMap (φ i).ker (AddMonoidAlgebra.single γ 1) = 1 by
            simp [cosetMap, (QuotientAddGroup.eq_zero_iff γ).mpr hγ]; rfl, sub_self]
        simpa [sub_eq_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr (mem_sup_left hsub : _ ∈ K)
      exact (Commute.isNilpotent_mul_right (Commute.all _ c) hnu).isUnit_one_add.mul_right_cancel (by linear_combination he1 - hc)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hli a : Ideal.Quotient.mkₐ ℚ K (l a) = gi (Pi.single a 1) := by
      change ψ (q (l a)) = ψ (g (Pi.single a 1)); rw [hlq]; simp [g]
    change Ideal.Quotient.mkₐ ℚ K Q = 0
    simp only [Q, map_smul, map_sum, map_mul, hli, hquad, smul_zero]
  have hfx : f Q ∈ I ^ (m + 3) • (⊤ : Submodule (LatticeRing k) _) := by
    choose z hz he using fun i => show ∃ z ∈ I ^ (m + 3), Ideal.Quotient.mk (J i) z = Ideal.Quotient.mk (J i) Q from by
      obtain ⟨u, hu, z, hz, he⟩ := Submodule.mem_sup.mp (hQmem i)
      exact ⟨z, hz, by rw [← he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add]⟩
    rw [show f Q = ∑ i, z i • Pi.single i (1 : LatticeRing k ⧸ J i) by
      simp_rw [← Pi.single_smul, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, he]
      exact (Finset.univ_sum_single _).symm]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hz i) Submodule.mem_top
  obtain ⟨z, hz, hfz⟩ : f Q ∈ Submodule.map f (I ^ 3 • (⊤ : Submodule (LatticeRing k) _)) := by
    have hinf : f Q ∈ I ^ (m + 3) • (⊤ : Submodule (LatticeRing k) _) ⊓ LinearMap.range f := ⟨hfx, Q, rfl⟩
    rw [hm (m + 3) (by omega), Nat.add_sub_cancel_left] at hinf
    rw [Submodule.map_smul'', Submodule.map_top]
    exact (smul_mono_right (I ^ 3) inf_le_right : I ^ 3 • _ ≤ I ^ 3 • LinearMap.range f) hinf
  let ν := Q - z
  have hνJ i : ν ∈ J i := Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (by rw [map_sub, hfz, sub_self] : f ν = 0) i)
  have hQν : Q - ν ∈ I ^ 3 := by simpa [ν] using SetLike.mem_coe.mp hz
  have hlm a : augmentation (l a) = 0 := hlI a
  have hlf a b : firstMoment b (l a) = if a = b then 1 else 0 := by
    let w : LatticeRing k := AddMonoidAlgebra.single (Pi.single a 1) 1 - 1
    have hqdiff : q (l a - w) ∈ Ideal.map q (I ^ 2) := by
      rw [Ideal.map_pow, show q (l a - w) = -(IsNilpotent.exp (x a) - 1 - x a) by
        rw [hxexp, map_sub, hlq]; dsimp [w, q]; rw [map_sub, map_one]; ring]
      exact (M ^ 2).neg_mem (hsub2 (hxM a) (hnil (hxM a)))
    obtain ⟨u, hu, hqu⟩ := (mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hqdiff
    have hdiff : l a - w ∈ I ^ 2 := by
      simpa using (I ^ 2).add_mem
        (pow_le_pow_right (by omega) (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hqu, sub_self] : q (l a - w - u) = 0))) hu
    have hj := (aug_sq_le hdiff).2 b; rw [map_sub, sub_eq_zero] at hj
    rw [hj]; simp [w, firstMoment, Pi.single_apply, eq_comm, show (1 : LatticeRing k) = AddMonoidAlgebra.single 0 1 from rfl]
  obtain ⟨he0, he1, he2⟩ := aug_cube_le hQν
  simp only [map_sub, sub_eq_zero] at he0 he1 he2
  refine ⟨ν, fun i => congrArg coeff (hνJ i), by rw [← he0]; simp [Q, hlm],
    fun a => by rw [← he1]; simp [Q, firstMoment_mul, hlm],
    fun a b => by rw [← he2]; simp [Q, secondMoment_mul, hlm, hlf, mul_add, sum_add_distrib, hC.apply a b]; ring⟩

include hC hU hquot in
lemma rational_smoothing {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (μ : LatticeRing k) (ζ : ℚ), 0 < ζ ∧
      (∀ i, cosetPushforward (φ i).ker μ = 0) ∧
      (∀ j l, secondMoment j l μ / (n : ℚ) ^ 2 = ζ * C j l) ∧
      (∑' δ : Lattice k, max (-(μ.coeff δ : ℝ)) 0 * gradientWeight U (latticeSample n δ)) < η * ζ := by
  classical
  obtain ⟨ν, hcos, hzero, hfirst, hsecond⟩ := finite_lattice_identity hC hquot
  let Cr := C.map (Rat.cast : ℚ → ℝ)
  have hC' : Cr.IsSymm := by rw [Matrix.IsSymm, ← Matrix.transpose_map, hC]
  obtain ⟨b, hb, hbc, hbI, hbη⟩ := compact_smoothing Cr U hC' hU hη
  let S := ν.coeff.support; let q γ : ℝ := ν.coeff γ; let v (γ : Lattice k) j : ℝ := γ j
  have hz : ∑ γ ∈ S, q γ = 0 := by simpa [augmentation_apply, q] using congrArg (Rat.cast : ℚ → ℝ) hzero
  have hf j : ∑ γ ∈ S, q γ * v γ j = 0 := by
    simpa [firstMoment, coeffLin_apply, q, v] using congrArg (Rat.cast : ℚ → ℝ) (hfirst j)
  have hs j l : ∑ γ ∈ S, q γ * v γ j * v γ l = Cr j l := by
    simpa [secondMoment, coeffLin_apply, q, v, Cr, mul_assoc] using congrArg (Rat.cast : ℚ → ℝ) (hsecond j l)
  let f x := max (-stencilDifferential Cr b x) 0 * gradientWeight U x
  let g (n : ℕ) x := max (-((n : ℝ) ^ 2 * ∑ γ ∈ S, q γ * b (x + (-(n : ℝ)⁻¹) • v γ))) 0 * gradientWeight U x
  have hc : Continuous f := by
    have := hb.continuous_iteratedFDeriv (m := 2) (by norm_cast); unfold f stencilDifferential gradientWeight; fun_prop
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hbc fun x hx => by
    by_contra h
    exact hx (by simp [f, stencilDifferential, image_eq_zero_of_notMem_tsupport fun hx' => h (tsupport_iteratedFDeriv_subset 2 hx')])
  obtain ⟨r, hr, hbr⟩ := hbc.exists_pos_le_norm
  let V := ∑ γ ∈ S, ‖v γ‖; let R := r + V + 1
  have hV : 0 ≤ V := sum_nonneg fun _ _ => norm_nonneg _
  let sb := Metric.closedBall (0 : Fin k → ℝ) R
  have hgr n (hn : 1 ≤ n) : Function.support (g n) ⊆ sb := fun x hx => by
    by_contra h; rw [Metric.mem_closedBall, dist_zero_right] at h
    apply hx; dsimp only [g]; rw [sum_eq_zero fun γ hγ => ?_]; simp
    have := norm_sub_le (x + (-(n : ℝ)⁻¹) • v γ) ((-(n : ℝ)⁻¹) • v γ)
    simp only [add_sub_cancel_right, norm_smul, norm_neg, norm_inv, Real.norm_natCast] at this
    rw [hbr _ (by nlinarith [single_le_sum (fun γ _ => norm_nonneg (v γ)) hγ,
      inv_le_one_of_one_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n), norm_nonneg (v γ)]), mul_zero]
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_bound_of_continuousOn
    (show Continuous (gradientWeight U) by unfold gradientWeight; fun_prop).continuousOn
  obtain ⟨K₀, hK₀⟩ := (hb.continuous_iteratedFDeriv (m := 3) (by norm_cast)).bounded_above_of_compact_support
    (hbc.iteratedFDeriv 3)
  let K := ∑ γ ∈ S, |q γ| * K₀ * ‖v γ‖ ^ 3
  have hTaylor (t : ℝ) (ht : 0 < t) x :
      |t ^ 2 * (∑ γ ∈ S, q γ * b (x + (-t⁻¹) • v γ)) - stencilDifferential Cr b x| ≤ K / t := by
    have hl : ∑ γ ∈ S, q γ * fderiv ℝ b x (v γ) = 0 := by
      simpa [map_sum] using congrArg (fderiv ℝ b x) (funext fun j => by simpa using hf j : ∑ γ ∈ S, q γ • v γ = 0)
    have hb' : ∑ γ ∈ S, q γ * hessianB b x (v γ) (v γ) =
        ∑ j, ∑ l, Cr j l * hessianB b x (Pi.single j 1) (Pi.single l 1) := by
      have hex γ : v γ = ∑ j, v γ j • Pi.single j (1 : ℝ) := by ext l; simp [Pi.single_apply]
      conv_lhs => arg 2; ext γ; rw [hex γ]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, mul_sum, ← hs, sum_mul]
      rw [sum_comm]; simp_rw [sum_comm (s := S)]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    let h γ := (-t⁻¹) • v γ
    let r γ := b (x + h γ) - b x - fderiv ℝ b x (h γ) - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 b x ![h γ, h γ]
    have hr γ : |r γ| ≤ K₀ * (t⁻¹) ^ 3 * ‖v γ‖ ^ 3 := by
      let F (u : ℝ) := (1 - u) ^ 2 * iteratedFDeriv ℝ 3 b (x + u • h γ) fun _ => h γ
      have htm := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := b) (x := x) (y := h γ)
        fun _ _ => (hb.of_le (by norm_cast)).contDiffAt
      simp [sum_range_succ, Nat.factorial, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply,
        show (fun _ : Fin 2 => h γ) = ![h γ, h γ] by ext i; fin_cases i <;> rfl] at htm
      have hi : |∫ u in (0 : ℝ)..1, F u| ≤ K₀ * (t⁻¹) ^ 3 * ‖v γ‖ ^ 3 :=
        (intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := K₀ * ‖h γ‖ ^ 3) fun u hu => by
          rw [Set.uIoc_of_le zero_le_one] at hu; rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have := ((iteratedFDeriv ℝ 3 b (x + u • h γ)).le_opNorm fun _ => h γ).trans
            (by simpa using mul_le_mul_of_nonneg_right (hK₀ _) (pow_nonneg (norm_nonneg (h γ)) 3))
          nlinarith [norm_nonneg (iteratedFDeriv ℝ 3 b (x + u • h γ) fun _ => h γ), (by nlinarith [hu.1, hu.2] : (1 - u) ^ 2 ≤ 1)]).trans_eq
          (by simp [h, norm_smul, abs_of_pos ht]; ring)
      rw [show r γ = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, F u by dsimp [r, F]; linarith,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [abs_nonneg (∫ u in (0 : ℝ)..1, F u)]
    have hrEq : t ^ 2 * (∑ γ ∈ S, q γ * b (x + h γ)) - stencilDifferential Cr b x =
        t ^ 2 * ∑ γ ∈ S, q γ * r γ := by
      simp only [r, h, mul_sub, sum_sub_distrib, ← hessianB_eq, map_smul, _root_.smul_apply, smul_eq_mul, ← sum_mul, hz, zero_mul, sub_zero]
      simp only [show ∀ γ, q γ * (1 / 2 * ((-t⁻¹) * ((-t⁻¹) * hessianB b x (v γ) (v γ)))) =
          1 / 2 * (t⁻¹) ^ 2 * (q γ * hessianB b x (v γ) (v γ)) by intro; ring,
        mul_left_comm (q _), ← mul_sum, hl, hb', mul_zero, sub_zero]
      unfold stencilDifferential; simp only [← hessianB_eq]; field_simp
    rw [hrEq, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs (fun γ => q γ * r γ) S).trans (sum_le_sum fun γ _ =>
      (abs_mul (q γ) (r γ)).symm ▸ mul_le_mul_of_nonneg_left (hr γ) (abs_nonneg _))) (sq_nonneg t)).trans_eq
      (by dsimp [K]; rw [mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by field_simp)
  let h : ContDiffBump (0 : Fin k → ℝ) := ⟨R, R + 1, by linarith, by linarith⟩
  have hR_lim := (lattice_riemann hc hfc).add
    (((tendsto_const_nhds (x := K * W)).div_atTop tendsto_natCast_atTop_atTop).mul (lattice_riemann h.continuous h.hasCompactSupport))
  rw [zero_mul, add_zero] at hR_lim
  have hZ := lattice_riemann hb.continuous hbc
  obtain ⟨n, hn, hp, heR⟩ := (eventually_ge_atTop 1 |>.and
    ((tendsto_const_nhds.eventually_lt hZ hbI).and (hR_lim.eventually_lt (tendsto_const_nhds.mul hZ) hbη))).exists
  have hnf : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfsup {ψ : (Fin k → ℝ) → ℝ} (hψ : HasCompactSupport ψ) : Function.HasFiniteSupport fun γ => ψ (latticeSample n γ) := by
    have hfin := ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin k)) ((hψ.isCompact.image (continuous_const_smul (n : ℝ))).isBounded)
    refine (hfin.preimage fun _ _ _ _ he => funext fun j => Int.cast_injective (α := ℝ) (congrFun he j)).subset fun γ hγ =>
      ⟨⟨latticeSample n γ, subset_closure hγ, funext fun j => mul_div_cancel₀ _ hnf.ne'⟩,
       ((Pi.basisFun ℝ (Fin k)).mem_span_iff_repr_mem ℤ _).mpr fun j => ⟨γ j, by simp⟩⟩
  have hpt x : g n x ≤ f x + (K * W / n) * h x := by
    by_cases hx : x ∈ sb
    · have hm := (abs_max_sub_max_le_abs (-((n : ℝ) ^ 2 * ∑ γ ∈ S, q γ * b (x + (-(n : ℝ)⁻¹) • v γ)))
        (-stencilDifferential Cr b x) 0).trans (by simpa only [neg_sub_neg, abs_sub_comm] using hTaylor n hnf x)
      have hw : gradientWeight U x ≤ W := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hW x hx)
      have : 0 ≤ gradientWeight U x := sum_nonneg fun _ _ => sq_nonneg _
      rw [h.one_of_mem_closedBall hx, mul_one]; dsimp [g, f]
      nlinarith [le_of_abs_le hm, mul_le_mul_of_nonneg_left hw ((abs_nonneg _).trans hm), show K / n * W = K * W / n by ring]
    · have hg0 : g n x = 0 := not_not.mp fun h0 => hx (hgr n hn h0)
      have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hTaylor 1 one_pos 0)
      have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 (Metric.mem_closedBall_self (by linarith)))
      have : 0 ≤ f x := mul_nonneg (le_max_right _ _) (sum_nonneg fun _ _ => sq_nonneg _)
      have := h.nonneg' x; rw [hg0]; positivity
  have hs_f : Summable _ := summable_of_hasFiniteSupport (hfsup hfc)
  have hs_h : Summable _ := (summable_of_hasFiniteSupport (hfsup h.hasCompactSupport) : Summable _).mul_left (K * W / n)
  have hgn_le := Summable.tsum_le_tsum (fun γ => hpt (latticeSample n γ))
    (summable_of_hasFiniteSupport (hfsup (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) (hgr n hn))))
    (hs_f.add hs_h)
  rw [hs_f.tsum_add hs_h, tsum_mul_left] at hgn_le
  have he := ((div_le_div_of_nonneg_right hgn_le (pow_nonneg hnf.le k)).trans_eq (by ring)).trans_lt heR
  let a γ := b (latticeSample n γ)
  have ha := hfsup hbc
  let conv (d : Lattice k → ℝ) δ := ∑ γ ∈ S, q γ * d (δ - γ)
  let negW d δ := max (-conv d δ) 0 * gradientWeight U (latticeSample n δ)
  have hg_eq δ : g n (latticeSample n δ) = (n : ℝ) ^ 2 * negW a δ := by
    simp only [g, negW, conv, a, show ∀ γ, latticeSample n δ + (-(n : ℝ)⁻¹) • v γ = latticeSample n (δ - γ) from
      fun γ => funext fun j => by simp [latticeSample, v]; ring, ← mul_neg]
    rw [← mul_zero ((n : ℝ) ^ 2), ← mul_max_of_nonneg _ _ (sq_nonneg _), mul_assoc, mul_zero]
  simp only [hg_eq, tsum_mul_left] at he
  have hp' := (div_pos_iff_of_pos_right (pow_pos hnf k)).mp hp
  have hh := (div_lt_div_iff_of_pos_right (pow_pos hnf k)).mp (by simpa only [← mul_div_assoc] using he)
  let E := ha.toFinset
  let ext (d : E → ℝ) γ := if h : γ ∈ E then d ⟨γ, h⟩ else 0
  let ζf (d : E → ℝ) := ∑ γ : E, d γ
  let Nf (d : E → ℝ) := ∑ δ ∈ S + E, negW (ext d) δ
  have hζc : Continuous ζf := by unfold ζf; fun_prop
  have hExt γ : Continuous fun d : E → ℝ => ext d γ := by dsimp [ext]; split_ifs <;> fun_prop
  have hNc : Continuous Nf := by unfold Nf negW conv; fun_prop
  have hNegE d : (∑' δ, negW (ext d) δ) = Nf d :=
    tsum_eq_sum fun δ hδ => by
      have : conv (ext d) δ = 0 := sum_eq_zero fun γ hγ => by
        simp [ext, show δ - γ ∉ E from fun h => hδ (mem_add.mpr ⟨γ, hγ, δ - γ, h, by abel⟩)]
      simp [negW, this]
  have haE : ext (fun γ => a γ) = a := funext fun γ => by
    dsimp [ext]; split_ifs with h; · rfl
    · exact (not_not.mp fun hh => h (ha.mem_toFinset.mpr hh)).symm
  have haSum : (∑' γ, a γ) = ζf (fun γ => a γ) := by
    rw [tsum_eq_sum (s := E) fun γ hγ => not_not.mp fun hh => hγ (ha.mem_toFinset.mpr hh), ← sum_coe_sort]
  obtain ⟨pQ, hpQ0, hpQN⟩ := (DenseRange.piMap fun _ : E => Rat.denseRange_cast).exists_mem_open
    ((isOpen_lt continuous_const hζc).inter (isOpen_lt ((continuous_const (y := (n : ℝ) ^ 2)).mul hNc) ((continuous_const (y := η)).mul hζc)))
    ⟨fun γ => a γ, haSum ▸ hp', by dsimp; rwa [← hNegE (fun γ => a γ), haE, ← haSum]⟩
  let p : LatticeRing k := ∑ γ : E, single γ.1 (pQ γ)
  let pR γ : ℝ := pQ γ
  have hpC γ : (p.coeff γ : ℝ) = ext pR γ := by
    simp only [p, pR, coeff_sum, Finsupp.finsetSum_apply, Rat.cast_sum, ext]
    split_ifs with h
    · rw [sum_eq_single ⟨γ, h⟩ (fun _ _ hne => by simp [mt Subtype.ext hne]) (by simp)]; simp
    · simp [show ∀ β : E, β.1 ≠ γ from fun β he => h (he ▸ β.2)]
  have hpMass : (augmentation p : ℝ) = ζf pR := by simp [p, pR, augmentation, ζf]
  have hconv δ : ((ν * p).coeff δ : ℝ) = conv (ext pR) δ := by
    rw [coeff_mul, Finsupp.sum, Rat.cast_sum]
    refine sum_congr rfl fun γ _ => ?_
    simp only [Finsupp.sum, show ∀ β : Lattice k, γ + β = δ ↔ β = δ - γ from fun _ => eq_sub_iff_add_eq'.symm,
      apply_ite Rat.cast, Rat.cast_zero, sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h
    · simp [hpC, q]
    · simp [← hpC, not_ne_iff.mp h]
  have hp0 : 0 < augmentation p := by exact_mod_cast (show (0 : ℝ) < augmentation p by rw [hpMass]; exact hpQ0)
  let ζ := augmentation p / (n : ℚ) ^ 2
  refine ⟨n, ν * p, ζ, div_pos hp0 (by positivity), fun i => ?_, fun j l => ?_, ?_⟩
  · have he' : mapDomain (QuotientAddGroup.mk' (φ i).ker) ν = 0 := coeff_injective (hcos i)
    change (mapDomain (QuotientAddGroup.mk' (φ i).ker) (ν * p)).coeff = 0; rw [mapDomain_mul, he', zero_mul]; rfl
  · simp [secondMoment_mul, hzero, hfirst, hsecond, ζ]; ring
  · simp only [ζ, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hnf),
      hconv, hpMass]
    rw [mul_comm]; change (n : ℝ) ^ 2 * (∑' δ, negW (ext pR) δ) < _; rwa [hNegE]

include hC hU hφ hquot in
lemma lattice_two_scale {η : ℝ} (hη : 0 < η) :
    ∃ (ℓ : ℕ) (s : ℝ) (f g : Fin 9 → Space ℓ), 0 < s ∧
      (∀ i j, ‖f i - f j‖ ^ 2 = (1 + η) * s * ‖a i - a j‖ ^ 2) ∧
      (∀ i j, ‖g i - g j‖ ^ 2 = η * s * ‖a i - a j‖ ^ 2) ∧
      ∀ i, ∃ σ : Equiv.Perm (Fin ℓ), ∀ x, g i (σ x) = f i x := by
  classical
  obtain ⟨n, μ, ζ, hζQ, hcos, hmom, hneg⟩ := rational_smoothing hC hU hquot hη
  have hζ : (0 : ℝ) < ζ := by exact_mod_cast hζQ
  let v (γ : Lattice k) := ∑ j, latticeSample n γ j * w₀ j
  let gv γ α := ∑ j, U α j * latticeSample n γ j
  let val i γ := v γ + ∑ α, a i α * gv γ α
  have heval i : μ.coeff.mapDomain (val i) = 0 := by
    have h : val i = (fun y => QuotientAddGroup.lift (φ i).ker (φ i) le_rfl y / n) ∘ QuotientAddGroup.mk' (φ i).ker := funext fun γ => by
      change _ = φ i γ / n
      rw [hφ i γ]; simp only [val, v, gv, latticeSample, div_eq_mul_inv, mul_add, add_mul, sum_add_distrib, sum_mul, mul_sum]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [h, Finsupp.mapDomain_comp]
    exact (congrArg (Finsupp.mapDomain _) (hcos i)).trans Finsupp.mapDomain_zero
  have hmoment α β : ∑ γ ∈ μ.coeff.support, (μ.coeff γ : ℝ) * (gv γ α * gv γ β) =
      (ζ : ℝ) * (if α = β then 1 else 0) := by
    have hm j l : ∑ γ ∈ μ.coeff.support, (μ.coeff γ : ℝ) * latticeSample n γ j * latticeSample n γ l = (ζ : ℝ) * C j l := by
      have h := congrArg (Rat.cast : ℚ → ℝ) (hmom j l)
      simp [secondMoment, coeffLin_apply, sum_div] at h
      rw [← h]; exact sum_congr rfl fun _ _ => by simp [latticeSample]; ring
    rw [show (if α = β then (1 : ℝ) else 0) = (U * C.map (Rat.cast : ℚ → ℝ) * U.transpose) α β by rw [hU, Matrix.one_apply]]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, gv, mul_sum, sum_mul]
    rw [sum_comm]; conv_lhs => arg 2; ext l; rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    rw [show (ζ : ℝ) * (U α j * (C j l : ℝ) * U β l) = U α j * U β l * ((ζ : ℝ) * C j l) by ring,
      ← hm j l, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hnegative : ∑ γ ∈ μ.coeff.support, max (-(μ.coeff γ : ℝ)) 0 * ∑ α, (gv γ α) ^ 2 < η * ζ := by
    rwa [tsum_eq_sum (s := μ.coeff.support) fun γ hγ => by simp [Finsupp.notMem_support_iff.mp hγ]] at hneg
  obtain ⟨M, z, hM, hzQ⟩ := integerize_finsupp μ.coeff
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hz x : (z x : ℝ) = M * μ.coeff x := by exact_mod_cast hzQ x
  let pz := z.mapRange Int.toNat (by simp)
  let nz := z.mapRange (fun t => (-t).toNat) (by simp)
  have hpz x : (pz x : ℝ) = max (z x : ℝ) 0 := by exact_mod_cast Int.toNat_eq_max (z x)
  have hnz x : (nz x : ℝ) = max (-(z x : ℝ)) 0 := by exact_mod_cast Int.toNat_eq_max (-(z x))
  have hsub (t : ℝ) : max t 0 - max (-t) 0 = t := by grind
  have hz_sub : z.support ⊆ μ.coeff.support := fun x hx => Finsupp.mem_support_iff.mpr fun h =>
    Finsupp.mem_support_iff.mp hx (Int.cast_injective (α := ℚ) (by simp [hzQ x, h]))
  have hsum_c {c : Lattice k →₀ ℕ} (hc : c.support ⊆ z.support) (h : Lattice k → ℝ) :
      (∑ x : c.toMultiset, h x) = ∑ x ∈ μ.coeff.support, (c x : ℝ) * h x := by
    rw [show (∑ x : c.toMultiset, h x) = (c.toMultiset.map h).sum from Multiset.map_univ c.toMultiset h ▸ rfl,
      Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
      Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => by simp [add_smul]]
    simp only [nsmul_eq_mul, Finsupp.sum]
    exact sum_subset (hc.trans hz_sub) fun x _ hx => by simp [Finsupp.notMem_support_iff.mp hx]
  let pm := pz.toMultiset; let nm := nz.toMultiset
  have heq_map i : pm.map (val i) = nm.map (val i) := by
    simp only [pm, nm, Finsupp.toMultiset_map]; congr 1
    refine Finsupp.mapRange_injective (Nat.cast : ℕ → ℝ) (by simp) Nat.cast_injective (sub_eq_zero.mp ?_)
    rw [← Finsupp.mapDomain_mapRange _ _ _ _ Nat.cast_add, ← Finsupp.mapDomain_mapRange _ _ _ _ Nat.cast_add, ← Finsupp.mapDomain_sub,
      show pz.mapRange (Nat.cast : ℕ → ℝ) (by simp) - nz.mapRange (Nat.cast : ℕ → ℝ) (by simp) =
        (M : ℝ) • μ.coeff.mapRange (Rat.cast : ℚ → ℝ) (by simp) by ext x; simp [hpz, hnz, hsub, hz],
      Finsupp.mapDomain_smul, Finsupp.mapDomain_mapRange _ _ _ _ Rat.cast_add, heval i]; simp
  have hh i : ∃ e : pm ≃ nm, ∀ x : pm, val i (e x) = val i x :=
    ⟨(pm.mapEquiv _).trans ((Multiset.cast (heq_map i)).trans (nm.mapEquiv _).symm), fun x => by
      simpa only [Multiset.mapEquiv_apply, Equiv.trans_apply] using (congrArg Sigma.fst ((nm.mapEquiv _).apply_symm_apply
        (Multiset.cast (heq_map i) (pm.mapEquiv _ x)))).trans (Multiset.mapEquiv_apply pm _ x)⟩
  choose em hem using hh
  let e₀ := em 0; let S := (M : ℝ) * ζ
  let G (h : pm → Lattice k) p q := ∑ x : pm, gv (h x) p * gv (h x) q
  let gp := G (·.1); let gn := G (fun y => (e₀ y).1)
  have hgn p q : gn p q = ∑ x : nm, gv x p * gv x q := e₀.sum_comp fun x : nm => gv x p * gv x q
  have hdiff p q : gp p q - gn p q = if p = q then S else 0 := by
    rw [hgn]; dsimp [gp, G]
    rw [hsum_c Finsupp.support_mapRange (fun y => gv y p * gv y q),
      hsum_c Finsupp.support_mapRange (fun y => gv y p * gv y q), ← sum_sub_distrib,
      show (if p = q then S else 0) = M * ((ζ : ℝ) * if p = q then 1 else 0) by dsimp [S]; split_ifs <;> ring,
      ← hmoment, mul_sum]
    exact sum_congr rfl fun x _ => by rw [← sub_mul, hpz, hnz, hsub, hz]; ring
  have htr : gn 0 0 + gn 1 1 < η * S := by
    rw [hgn, hgn, ← sum_add_distrib,
      show ∑ x : nm, (gv x 0 * gv x 0 + gv x 1 * gv x 1) = ∑ x : nm, ∑ j, (gv x j) ^ 2 by simp [Fin.sum_univ_two, pow_two],
      hsum_c Finsupp.support_mapRange (fun y => ∑ j, (gv y j) ^ 2),
      show ∑ x ∈ μ.coeff.support, (nz x : ℝ) * ∑ j, (gv x j) ^ 2 = M * ∑ x ∈ μ.coeff.support, max (-(μ.coeff x : ℝ)) 0 * ∑ j, (gv x j) ^ 2 by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [hnz, hz, ← mul_neg, ← mul_assoc, mul_max_of_nonneg _ _ hMp.le, mul_zero]]
    exact (mul_lt_mul_of_pos_left hnegative hMp).trans_eq (by dsimp [S]; ring)
  have hs (p : Fin 2) : 0 ≤ gn p p := sum_nonneg fun _ _ => mul_self_nonneg _
  have hcs : gn 0 1 ^ 2 ≤ gn 0 0 * gn 1 1 := by
    simpa [gn, G, pow_two] using sum_mul_sq_le_sq_mul_sq (univ : Finset pm) (fun x => gv (e₀ x) 0) (fun x => gv (e₀ x) 1)
  let r₀ := Real.sqrt (η * S - gn 0 0); let r₁ := -gn 0 1 / r₀; let r₂ := Real.sqrt (η * S - gn 1 1 - r₁ ^ 2)
  have h0 : 0 < η * S - gn 0 0 := by linarith [hs 1]
  have hr₀ := Real.sqrt_pos.mpr h0; have hr₀2 : r₀ ^ 2 = η * S - gn 0 0 := Real.sq_sqrt h0.le
  have hr₁ : r₀ * r₁ = -gn 0 1 := mul_div_cancel₀ _ hr₀.ne'
  have hr₂2 : r₁ ^ 2 + r₂ ^ 2 = η * S - gn 1 1 := by
    have : 0 ≤ η * S - gn 1 1 - r₁ ^ 2 := by
      rw [show r₁ ^ 2 = gn 0 1 ^ 2 / (η * S - gn 0 0) by dsimp [r₁]; rw [div_pow, neg_sq, hr₀2],
        sub_nonneg, div_le_iff₀ h0]; nlinarith [hs 0, hs 1]
    linarith [Real.sq_sqrt this]
  let e := Fintype.equivFin (pm ⊕ Fin 2)
  let tail i (t : Fin 2) := if t = 0 then a i 0 * r₀ + a i 1 * r₁ else a i 1 * r₂
  let mk (h : pm → Lattice k) i : Space (Fintype.card (pm ⊕ Fin 2)) :=
    WithLp.toLp 2 fun x => Sum.elim (fun y => val i (h y)) (tail i) (e.symm x)
  have hdist (h : pm → Lattice k) r (h00 : G h 0 0 + r₀ ^ 2 = r) (h01 : G h 0 1 + r₀ * r₁ = 0)
      (h11 : G h 1 1 + (r₁ ^ 2 + r₂ ^ 2) = r) i j : ‖mk h i - mk h j‖ ^ 2 = r * ‖a i - a j‖ ^ 2 := by
    let d₀ := a i 0 - a j 0; let d₁ := a i 1 - a j 1
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, mk, WithLp.ofLp_sub, Pi.sub_apply]
    rw [e.symm.sum_comp fun t => (Sum.elim (fun y => val i (h y)) (tail i) t - Sum.elim (fun y => val j (h y)) (tail j) t) ^ 2,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hs' : ∑ x : pm, (val i (h x) - val j (h x)) ^ 2 =
        d₀ ^ 2 * G h 0 0 + 2 * d₀ * d₁ * G h 0 1 + d₁ ^ 2 * G h 1 1 := by
      simp only [val, G, Fin.sum_univ_two, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by dsimp [d₀, d₁]; ring
    rw [hs']; simp only [Fin.sum_univ_two, tail, ite_true, Fin.reduceEq, ite_false]
    linear_combination d₀ ^ 2 * h00 + 2 * d₀ * d₁ * h01 + d₁ ^ 2 * h11
  refine ⟨Fintype.card (pm ⊕ Fin 2), S, mk (·.1), mk (fun y => (e₀ y).1), by positivity,
    fun i j => ?_, fun i j => ?_, fun i =>
      ⟨e.symm.trans ((Equiv.sumCongr ((em i).trans e₀.symm) (Equiv.refl _)).trans e), fun x => ?_⟩⟩
  · have h00 := hdiff 0 0; have h01 := hdiff 0 1; have h11 := hdiff 1 1; simp at h00 h01 h11
    exact hdist (·.1) ((1 + η) * S) (by linarith) (by linarith) (by linarith) i j
  · exact hdist (fun y => (e₀ y).1) (η * S) (by linarith) (by linarith) (by linarith) i j
  · simp only [mk, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases e.symm x with
    | inl y => simpa using hem i y
    | inr t => rfl

include hC hU hφ hquot in
theorem lattice_ramsey (ha : Function.Injective a) : Ramsey a := by
  classical
  refine paths_ramsey a fun n hn => ?_
  let η : ℝ := 1 / (4 * n); let δ : ℝ := 1 / (36 * n)
  have hn' : (0 : ℝ) < n := by positivity
  have hη : 0 < η := by positivity
  obtain ⟨ℓ, s, f, g, hs, hf, hg, hperm⟩ := lattice_two_scale hC hU hφ hquot hη
  choose σ hσ using hperm
  let H := Equiv.Perm (Fin ℓ); let X := H × Fin 9
  let _ : MulAction H X :=
    { smul := fun h x => (h * x.1, x.2)
      one_smul := fun _ => Prod.ext (one_mul _) rfl
      mul_smul := fun _ _ _ => Prod.ext (mul_assoc _ _ _) rfl }
  let perm (τ : H) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ
  let emb (h : H) (x : Space ℓ) := (Real.sqrt s)⁻¹ • FiniteEuclidean.embed ℓ (perm h x)
  let z (x : X) := emb x.1 (f x.2)
  let ea i := FiniteEuclidean.embed 2 (a i)
  let N := AugKernel FiniteEuclidean; let L := Derived N 7
  obtain ⟨c, hcf⟩ := derived_correction_cost ea ((FiniteEuclidean.embed 2).injective.comp ha)
  obtain ⟨w', m, hw', hm, hwm⟩ := finite_group_averaging (H := H) N 7 c
    (fun x => FreeGroup.of (z x)) (fun x y => letter_difference_mem (z x) (z y)) δ (by positivity)
  have hpath_of {v m'} (he : Evolution (H := H) (fun x => FreeGroup.of (z x)) v m') :
      ∀ (fv : Fin 9 → X) (u : ℝ), (∀ (h : H) i j, ‖z (h • fv i) - z (h • fv j)‖ ^ 2 = u * ‖ea i - ea j‖ ^ 2) →
      Path ea (fun i => v (fv i)) (u * m') := by
    induction he with
    | refl => intro fv u hfv; simpa using Path.copy (a := ea) _ (by simpa using hfv 1)
    | normalize _ d ih => intro fv u hfv; simpa [Pi.mul_def] using (ih fv u hfv).mul (Path.diag d)
    | @average v n' _ ih =>
      intro fv u hfv
      have aux (l : List H) : Path ea (fun i => (l.map fun h => v (h • fv i)).prod) (u * (l.length * n')) := by
        induction l with
        | nil => simpa using Path.diag (a := ea) 1
        | cons h l ihl =>
          convert (ih (fun i => h • fv i) u fun h' => by simpa [mul_smul] using hfv (h' * h)).mul ihl using 1
          · simp [Pi.mul_def]
          · simp; ring
      simpa [orbitAverage, groupList, Nat.cast_mul] using aux (groupList H)
  have hσ' i : perm (σ i) (f i) = g i := by
    ext j; change f i ((σ i).symm j) = g i j; simpa using (hσ i ((σ i).symm j)).symm
  have hdist h x y : ‖emb h x - emb h y‖ ^ 2 = s⁻¹ * ‖x - y‖ ^ 2 := by
    dsimp [emb]; rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le, ← map_sub]
    simp [← map_sub]
  have hp : Path ea (fun i => w' (1, i)) ((1 + η) * m) := hpath_of hw' (fun i => (1, i)) (1 + η) fun h i j => by
    change ‖emb (h * 1) (f i) - emb (h * 1) (f j)‖ ^ 2 = _
    rw [hdist, hf]; simp [ea, ← map_sub]; field_simp
  have hn_p : Path ea (fun i => w' (σ i, i)) (η * m) := hpath_of hw' (fun i => (σ i, i)) η fun h i j => by
    have hcp r : z (h • (σ r, r)) = emb h (g r) := congrArg ((Real.sqrt s)⁻¹ • FiniteEuclidean.embed ℓ ·) (by rw [← hσ']; ext; rfl)
    rw [hcp i, hcp j, hdist, hg]; simp [ea, ← map_sub]; field_simp
  let Dp i := w' (1, i); let Dm i := w' (σ i, i); let rv := Dp⁻¹ * Dm
  have hrc i : rv i ∈ L ∧ c.cost (rv i) ≤ δ * m := by
    obtain ⟨hmem, hcost⟩ := hwm (1, i) (σ i, i) ⟨σ i, Prod.ext (mul_one _) rfl⟩
    rw [show rv i = (w' (1, i))⁻¹ * (w' (1, i) * (w' (σ i, i))⁻¹)⁻¹ * ((w' (1, i))⁻¹)⁻¹ by dsimp [rv, Dp, Dm]; group]
    exact ⟨(inferInstance : L.Normal).conj_mem _ (L.inv_mem hmem) _,
      by rw [c.conj _ (L.inv_mem hmem), c.inv _ hmem]; exact hcost⟩
  obtain ⟨u, v, b, e, hu, hv, he, hbe⟩ := hcf rv fun i => (hrc i).1
  have heq : Dp * u = Dm * v := by simpa [rv, mul_assoc] using (congrArg (fun t => Dp * t * v) he).symm
  refine ⟨Dp * u, (1 + η) * m + b, η * m + e, hp.mul hu, heq ▸ hn_p.mul hv, by positivity, ?_⟩
  have hle : (e : ℝ) ≤ 9 * (δ * m) := (le_add_of_nonneg_left (Nat.cast_nonneg b)).trans <|
    hbe.trans <| (sum_le_sum fun i _ => (hrc i).2).trans_eq (by simp)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have : (n : ℝ) * η = 1 / 4 := by dsimp [η]; field_simp
  have : (n : ℝ) * (9 * δ) = 1 / 4 := by dsimp [δ]; field_simp; norm_num
  rw [div_lt_div_iff₀ (by positivity) hn']
  nlinarith [mul_le_mul_of_nonneg_left hle hn'.le]

end Pipeline
end Lattice

end

end OAI.EuclideanRamsey
