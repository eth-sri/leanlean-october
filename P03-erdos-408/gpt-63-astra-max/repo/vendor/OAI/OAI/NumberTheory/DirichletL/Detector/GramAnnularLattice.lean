module

public import OAI.NumberTheory.DirichletL.GaussSum.ActiveReindexing

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open CanonicalQuadraticSieve
local notation "SupportedIdeal" => {I : EisIdeal // Supported I}

def gramIdealNorm (I : SupportedIdeal) : ℝ := Ideal.absNorm I.val

lemma gramIdealNorm_pos (I : SupportedIdeal) : 0 < gramIdealNorm I := by
  unfold gramIdealNorm
  exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr I.property.1

section
variable (r : ℝ) (hr : r < -1)
include hr

theorem supportedIdeal_rpow_summable :
    Summable (gramIdealNorm · ^ r) := by
  have hs := CubicEisenstein.fullIdealWeight_summable_norm ((-r:ℝ):ℂ)
    <| by simp only [Complex.ofReal_re]; linarith
  have hinj : Function.Injective fun I : SupportedIdeal => I.val := Subtype.val_injective
  apply hs.comp_injective hinj |>.congr
  intro I
  rw [Function.comp_apply,CubicEisenstein.fullIdealWeight,ite_eq_right I.property.1]
  rw [show (Ideal.absNorm I.val:ℂ) = ((gramIdealNorm I:ℝ):ℂ) by simp [gramIdealNorm],Complex.norm_cpow_eq_rpow_re_of_pos <| gramIdealNorm_pos I]
  simp

theorem supportedIdeal_rpow_finite_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ F : Finset SupportedIdeal,
      (∑ I ∈ F, gramIdealNorm I ^ r) ≤ K := by
  have hs := supportedIdeal_rpow_summable r hr
  let K := 1 + ∑' I : SupportedIdeal, gramIdealNorm I ^ r
  have hn : 0 ≤ ∑' I : SupportedIdeal, gramIdealNorm I ^ r :=
    tsum_nonneg fun I => Real.rpow_nonneg (gramIdealNorm_pos I).le _
  refine ⟨K, by linarith, ?_⟩
  intro F
  exact hs.sum_le_tsum F (fun I _ => Real.rpow_nonneg (gramIdealNorm_pos I).le _) |>.trans
    <| by linarith

end

lemma ideal_sum_min_power_bound (t : ℝ) (ht : 0 < t) (A : ℕ) (θ : ℝ)
    (hθ : 0 ≤ θ) (hA : θ ≤ A) : min 1 (t^A) ≤ t^θ := by
  by_cases h : t ≤ 1
  · apply min_le_right _ _ |>.trans
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht h hA
  · exact min_le_left _ _ |>.trans <| Real.one_le_rpow (le_of_not_ge h) hθ

lemma gram_ideal_term_bound (δ Λ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hΛ : 0 < Λ) (A : ℕ) (hA : 1 ≤ A) (I J : SupportedIdeal) :
    gramIdealNorm I ^ᵣ (-2) * gramIdealNorm J ^ᵣ (-2) *
      min 1 ((gramIdealNorm I*gramIdealNorm J/Λ)^A) ≤
      Λ^(-1+δ) * (gramIdealNorm I^(-1-δ) * gramIdealNorm J^(-1-δ)) := by
  have hi := gramIdealNorm_pos I
  have hj := gramIdealNorm_pos J
  have hm := ideal_sum_min_power_bound (gramIdealNorm I*gramIdealNorm J/Λ)
    (by positivity) A (1-δ) (by linarith) <| by
      have hh : (1:ℝ) ≤ A := by exact_mod_cast hA
      linarith
  apply mul_le_mul_of_nonneg_left hm (by positivity) |>.trans_eq
  rw [Real.div_rpow (by positivity) hΛ.le,Real.mul_rpow hi.le hj.le,
    div_eq_mul_inv,← Real.rpow_neg hΛ.le]
  have hi' : gramIdealNorm I ^ᵣ (-2)*gramIdealNorm I^(1-δ)=gramIdealNorm I^(-1-δ) := by
    rw [←Real.rpow_add hi]
    congr 1
    ring
  have hj' : gramIdealNorm J ^ᵣ (-2)*gramIdealNorm J^(1-δ)=gramIdealNorm J^(-1-δ) := by
    rw [←Real.rpow_add hj]
    congr 1
    ring
  grind

theorem gram_supported_double_sum (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : ℕ), 1 ≤ A → ∀ (Λ : ℝ), 0 < Λ →
      ∀ (F G : Finset SupportedIdeal),
      (∑ I ∈ F, ∑ J ∈ G, gramIdealNorm I ^ᵣ (-2) * gramIdealNorm J ^ᵣ (-2) *
        min 1 ((gramIdealNorm I*gramIdealNorm J/Λ)^A)) ≤ K*Λ^(-1+δ) := by
  obtain ⟨C,hC,hb⟩ := supportedIdeal_rpow_finite_bound (-1-δ) <| by linarith
  refine ⟨C^2, by positivity, ?_⟩
  intro A hA Λ hΛ F G
  have hF := hb F
  have hG := hb G
  calc
    _ ≤ Λ^(-1+δ)*((∑ I ∈ F, gramIdealNorm I^(-1-δ))*
        (∑ J ∈ G, gramIdealNorm J^(-1-δ))) :=
      le_of_le_of_eq (Finset.sum_le_sum fun I _ => Finset.sum_le_sum
        fun J _ => gram_ideal_term_bound δ Λ hδ hδ1 hΛ A hA I J) <| by
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ Λ^(-1+δ)*C^2 := by
      apply mul_le_mul_of_nonneg_left _ <| by positivity
      simpa only [pow_two] using mul_le_mul hF hG (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (gramIdealNorm_pos J).le _) hC.le
    _ = _ := by ring

theorem gram_supported_exceptional_sum (ε : ℝ) (_hε : 0 ≤ ε) (hε1 : ε < 1/6) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F G : Finset SupportedIdeal),
      (∑ I ∈ F, ∑ J ∈ G,
        gramIdealNorm I ^ᵣ (-7/6+ε)*gramIdealNorm J ^ᵣ (-2)) ≤ K := by
  obtain ⟨C,hC,hb⟩ := supportedIdeal_rpow_finite_bound (-7/6+ε) <| by linarith
  obtain ⟨D,hD,hd⟩ := supportedIdeal_rpow_finite_bound (-2) <| by norm_num
  refine ⟨C*D, by positivity, ?_⟩
  intro F G
  rw [← Finset.sum_mul_sum]
  exact mul_le_mul (hb F) (hd G)
    (Finset.sum_nonneg fun J _ => Real.rpow_nonneg (gramIdealNorm_pos J).le _) hC.le

end OAI.SevenEighths.ProbeGramCommon

namespace OAI.ProbeGramLatticeDecay
open scoped Classical FourierTransform SchwartzMap RealInnerProductSpace
open ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson

abbrev Joint := WithLp 2 (ℂ × ℂ)
def point (x y : ℂ) : Joint := WithLp.toLp 2 (x,y)

section
variable (S : Finset (ℕ × ℕ)) (W : 𝓢(Joint, ℂ))

def sourceControl : ℝ :=
  S.sup (schwartzSeminormFamily ℝ Joint ℂ) W

theorem sourceControl_nonneg :
    0 ≤ sourceControl S W := apply_nonneg _ _

end

@[simp] theorem norm_point_sq (x y : ℂ) :
    ‖point x y‖^2 = ‖x‖^2 + ‖y‖^2 := WithLp.prod_norm_sq_eq_of_L2 _

theorem product_decay (W : 𝓢(Joint, ℂ)) (x y : ℂ) :
    (1+‖x‖^2)^2 * (1+‖y‖^2)^2 * ‖W <| point x y‖ ≤
      (2:ℝ)^8 * sourceControl (Finset.Iic (8,0)) W := by
  have hx := WithLp.norm_fst_le ℂ <| point x y
  have hy := WithLp.norm_snd_le ℂ <| point x y
  change ‖x‖ ≤ ‖point x y‖ at hx
  change ‖y‖ ≤ ‖point x y‖ at hy
  have hx2 : 1+‖x‖^2 ≤ (1+‖point x y‖)^2 := by nlinarith [norm_nonneg (point x y), norm_nonneg x, norm_nonneg y]
  have hy2 : 1+‖y‖^2 ≤ (1+‖point x y‖)^2 := by nlinarith [norm_nonneg (point x y), norm_nonneg x, norm_nonneg y]
  have hpow : (1+‖x‖^2)^2 * (1+‖y‖^2)^2 ≤ (1+‖point x y‖)^8 := by
    calc
      _ ≤ ((1+‖point x y‖)^2)^2 * ((1+‖point x y‖)^2)^2 := by gcongr
      _ = _ := by ring
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (8,0)) (k := 8) (n := 0) le_rfl le_rfl W <| point x y
  simp only [norm_iteratedFDeriv_zero] at h
  exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _) |>.trans h

section
variable (N : ℝ) (m : Eis × Eis)

def physicalPoint : Joint :=
  point (eisEmbedding m.1 / (Real.sqrt N : ℂ))
    <| eisEmbedding m.2 / (Real.sqrt N : ℂ)

theorem physicalPoint_eq_smul :
    physicalPoint N m = (Real.sqrt N)⁻¹ • point (eisEmbedding m.1) (eisEmbedding m.2) := by
  apply WithLp.ofLp_injective
  simp [physicalPoint, point, div_eq_mul_inv, Algebra.smul_def, mul_comm]

end

theorem physical_summable (W : 𝓢(Joint, ℂ)) (N : ℝ) (hN : 0 < N) :
    Summable fun m : Eis × Eis => ‖W <| physicalPoint N m‖ := by
  let g := fun m => ((1+N⁻¹*‖eisEmbedding m‖^2)^2)⁻¹
  have hg := scaled_eisenstein_cauchy_summable _ <| inv_pos.mpr hN
  have hp := hg.mul_of_nonneg hg (fun _ => by positivity)
    fun _ => by positivity
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ <| hp.mul_left <| (2:ℝ)^8 * sourceControl (Finset.Iic (8,0)) W
  intro m
  have hb := product_decay W (eisEmbedding m.1 / (Real.sqrt N : ℂ))
    <| eisEmbedding m.2 / (Real.sqrt N : ℂ)
  have hnorm (m : Eis) : ‖eisEmbedding m / (Real.sqrt N : ℂ)‖^2 = N⁻¹*‖eisEmbedding m‖^2 := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hN.le]
    ring
  simp only [hnorm] at hb
  change ‖W <| physicalPoint N m‖ ≤ (2:ℝ)^8 * sourceControl (Finset.Iic (8,0)) W * (g m.1*g m.2)
  dsimp only [g]
  rw [ ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ <| by positivity]
  simpa only [physicalPoint, mul_comm] using hb

theorem physical_lattice_bound :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(Joint, ℂ)) (N : ℝ), 1 ≤ N →
        (∑' m : Eis × Eis, ‖W <| physicalPoint N m‖) ≤ C * sourceControl S W * N^2 := by
  refine ⟨Finset.Iic (8,0), (2:ℝ)^8 * (4*(1+Real.pi)^2)^2, by positivity, ?_⟩
  intro W N hN
  have hNp := lt_of_lt_of_le zero_lt_one hN
  let g := fun m => ((1+N⁻¹*‖eisEmbedding m‖^2)^2)⁻¹
  have hg := scaled_eisenstein_cauchy_summable _ <| inv_pos.mpr hNp
  have hp := hg.mul_of_nonneg hg (fun _ => by positivity)
    fun _ => by positivity
  have hpoint (m : Eis × Eis) : ‖W <| physicalPoint N m‖ ≤
      (2:ℝ)^8*sourceControl (Finset.Iic (8,0)) W * (g m.1*g m.2) := by
    have hb := product_decay W (eisEmbedding m.1 / (Real.sqrt N : ℂ))
      <| eisEmbedding m.2 / (Real.sqrt N : ℂ)
    have hn (m : Eis) : ‖eisEmbedding m / (Real.sqrt N : ℂ)‖^2 = N⁻¹*‖eisEmbedding m‖^2 := by
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hNp.le]
      ring
    simp only [hn] at hb
    dsimp only [g]
    rw [ ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ <| by positivity]
    simpa only [physicalPoint, mul_comm] using hb
  have hmass : (∑' m : Eis, g m) ≤ 4*(1+Real.pi)^2*N := by
    have hh := mul_le_mul_of_nonneg_left (scaled_eisenstein_cauchy_small N⁻¹ (inv_pos.mpr hNp) <| inv_le_one₀ hNp |>.mpr hN) hNp.le
    simpa only [g, ← mul_assoc, mul_inv_cancel₀ hNp.ne', one_mul, mul_comm] using hh
  calc
    _ ≤ (2:ℝ)^8*sourceControl (Finset.Iic (8,0)) W*(∑' m : Eis, g m)^2 :=
      le_of_le_of_eq (physical_summable W N hNp |>.tsum_le_tsum hpoint <| hp.mul_left _) <| by
      rw [tsum_mul_left, ← hg.tsum_mul_tsum hg hp, pow_two]
    _ ≤ (2:ℝ)^8*sourceControl (Finset.Iic (8,0)) W*(4*(1+Real.pi)^2*N)^2 := by
      apply mul_le_mul_of_nonneg_left _ <| mul_nonneg (by positivity) <| sourceControl_nonneg _ _
      gcongr
    _ = _ := by ring

abbrev DualIndex := (ℤ × ℤ) × ℤ × ℤ

section
variable (p : DualIndex)

def dualPoint : Joint :=
  point (explicitDualFrequency 1 p.1) <| explicitDualFrequency 1 p.2

def dualRow : Fin 2 → Eis :=
  ![dualFrequencyEquiv p.1, dualFrequencyEquiv p.2]

def dualCoordinates : Fin 2 × Fin 2 → ℤ :=
  CubicEisenstein.rowCoordinates <| dualRow p

end

theorem dualCoordinates_injective : Function.Injective dualCoordinates := by
  intro p q hp
  have h := CubicEisenstein.rowCoordinates_injective hp
  apply Prod.ext
  · exact dualFrequencyEquiv.injective <| congrFun h 0
  · exact dualFrequencyEquiv.injective <| congrFun h 1

@[simp] theorem dualCoordinates_zero : dualCoordinates 0 = 0 := by
  have hzero : ActualEisensteinCoordinates.coords (0 : Eis) = (0,0) := by
    simpa [ActualEisensteinCoordinates.eval] using ShortDraftLatticeCount.coords_eval 0 0
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [dualCoordinates, CubicEisenstein.rowCoordinates, dualRow,
      dualFrequencyEquiv, ActualEisensteinCoordinates.eval, hzero]

theorem dualCoordinates_norm_le (p : DualIndex) :
    ‖dualCoordinates p‖ ≤ 2 * ‖dualPoint p‖ := by
  have hc := CubicEisenstein.coordinates_norm_bound <| dualRow p
  have hp : ‖fun i => eisEmbedding <| dualRow p i‖ ≤ ‖dualPoint p‖ := by
    apply pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr
    intro i
    have h1 := explicitDualFrequency_norm_sq 1 p.1
    have h2 := explicitDualFrequency_norm_sq 1 p.2
    norm_num only [norm_one, one_pow, div_one] at h1 h2
    have hq := norm_point_sq (explicitDualFrequency 1 p.1) <| explicitDualFrequency 1 p.2
    fin_cases i
    · change ‖eisEmbedding <| dualFrequencyEquiv p.1‖ ≤ ‖dualPoint p‖
      dsimp only [dualPoint]
      nlinarith [sq_nonneg ‖eisEmbedding <| dualFrequencyEquiv p.2‖,
        norm_nonneg (point (explicitDualFrequency 1 p.1) <| explicitDualFrequency 1 p.2),
        norm_nonneg (eisEmbedding <| dualFrequencyEquiv p.1)]
    · change ‖eisEmbedding <| dualFrequencyEquiv p.2‖ ≤ ‖dualPoint p‖
      dsimp only [dualPoint]
      nlinarith [sq_nonneg ‖eisEmbedding <| dualFrequencyEquiv p.1‖,
        norm_nonneg (point (explicitDualFrequency 1 p.1) <| explicitDualFrequency 1 p.2),
        norm_nonneg (eisEmbedding <| dualFrequencyEquiv p.2)]
  exact hc.trans <| mul_le_mul_of_nonneg_left hp <| by norm_num

theorem dualPoint_norm_pos (p : DualIndex) (hp : p ≠ 0) : 0 < ‖dualPoint p‖ := by
  have hh := norm_pos_iff.mpr <| by
    intro h
    exact hp <| dualCoordinates_injective <| h.trans dualCoordinates_zero.symm
  have hb := dualCoordinates_norm_le p
  linarith

theorem dual_power_summable (k : ℝ) (hk : 4 < k) :
    Summable fun p : {p : DualIndex // p ≠ 0} => ‖dualPoint p.val‖ ^ (-k) := by
  apply Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
    <| CubicEisenstein.summable_integer_four_rpow k hk |>.comp_injective
      (dualCoordinates_injective.comp Subtype.val_injective) |>.mul_left <| (2:ℝ)^k
  intro p
  have h := Real.rpow_le_rpow_of_nonpos (half_pos <| norm_pos_iff.mpr <| by
    intro h
    exact p.property <| dualCoordinates_injective <| h.trans dualCoordinates_zero.symm)
    (by have := dualCoordinates_norm_le p.val; linarith : ‖dualCoordinates p.val‖ / 2 ≤ ‖dualPoint p.val‖)
    (by linarith : -k ≤ 0)
  calc
    _ ≤ _ := h
    _ = (2:ℝ)^k * ‖dualCoordinates p.val‖ ^ (-k) := by
      rw [Real.div_rpow (norm_nonneg _) <| by norm_num, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      simp only [div_inv_eq_mul, mul_comm]

section
variable (L : ℝ) (hL : 0 ≤ L) (u : ℂ) (hu : ‖u‖ = 1) (p : DualIndex)

def scaledDualPoint : Joint :=
  point (u*(L:ℂ)*explicitDualFrequency 1 p.1)
    <| u*(L:ℂ)*explicitDualFrequency 1 p.2

include hL hu in
theorem norm_scaledDualPoint : ‖scaledDualPoint L u p‖ = L * ‖dualPoint p‖ := by
  have h1 := norm_point_sq (u*(L:ℂ)*explicitDualFrequency 1 p.1)
    <| u*(L:ℂ)*explicitDualFrequency 1 p.2
  have h2 := norm_point_sq (explicitDualFrequency 1 p.1) <| explicitDualFrequency 1 p.2
  simp only [norm_mul, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL,
    one_mul] at h1
  apply sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hL <| norm_nonneg _) |>.mp
  change ‖point (u*(L:ℂ)*explicitDualFrequency 1 p.1)
    <| u*(L:ℂ)*explicitDualFrequency 1 p.2‖^2 =
      (L*‖point (explicitDualFrequency 1 p.1) <| explicitDualFrequency 1 p.2‖)^2
  simp only [h1, mul_pow, h2]
  ring

end

theorem fourier_seminorm_control (k : ℕ) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧ ∀ W : 𝓢(Joint, ℂ),
      SchwartzMap.seminorm ℝ k 0 (𝓕 W) ≤ C * sourceControl S W := by
  let T : 𝓢(Joint, ℂ) →L[ℝ] 𝓢(Joint, ℂ) := SchwartzMap.fourierTransformCLM ℝ
  let q := SchwartzMap.seminorm ℝ k 0 |>.comp T.toLinearMap
  obtain ⟨S,C,hC,hbound⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ Joint ℂ) q <| schwartz_withSeminorms ℝ Joint ℂ |>.continuous_seminorm (k,0) |>.comp T.continuous
  refine ⟨S,C,?_,?_⟩
  · positivity
  assumption

theorem scaledDual_decay (F : 𝓢(Joint, ℂ)) (k : ℕ) (L : ℝ) (hL : 0 < L)
    (u : ℂ) (hu : ‖u‖ = 1) (p : DualIndex) (hp : p ≠ 0) :
    ‖F <| scaledDualPoint L u p‖ ≤ SchwartzMap.seminorm ℝ k 0 F *
      L^(-(k:ℝ)) * ‖dualPoint p‖^(-(k:ℝ)) := by
  have hn : 0 < ‖scaledDualPoint L u p‖ := by
    rw [norm_scaledDualPoint L hL.le u hu]
    exact mul_pos hL <| dualPoint_norm_pos p hp
  have hh : ‖F <| scaledDualPoint L u p‖ ≤
      SchwartzMap.seminorm ℝ k 0 F * ‖scaledDualPoint L u p‖^(-(k:ℝ)) := by
    rw [Real.rpow_neg hn.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ <| pow_pos hn k]
    simpa only [mul_comm] using (SchwartzMap.norm_pow_mul_le_seminorm ℝ F k <| scaledDualPoint L u p)
  rw [norm_scaledDualPoint L hL.le u hu,
    Real.mul_rpow hL.le <| norm_nonneg _] at hh
  simpa only [mul_assoc] using hh

section
variable (A : ℕ) (hA : 2 < A)
include hA

theorem dual_fourier_summable
    (W : 𝓢(Joint, ℂ)) (L : ℝ) (hL : 0 < L) (u : ℂ) (hu : ‖u‖ = 1) :
    Summable fun p : {p : DualIndex // p ≠ 0} => ‖𝓕 W <| scaledDualPoint L u p.val‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    <| dual_power_summable ((2*A:ℕ):ℝ) (by exact_mod_cast (by omega : 4 < 2*A)) |>.mul_left
      <| SchwartzMap.seminorm ℝ (2*A) 0 (𝓕 W) * L^(-((2*A:ℕ):ℝ))
  intro p
  exact scaledDual_decay (𝓕 W) (2*A) L hL u hu p.val p.property

theorem dual_fourier_lattice_bound :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(Joint, ℂ)) (L : ℝ), 1 ≤ L → ∀ (u : ℂ), ‖u‖ = 1 →
        (∑' p : {p : DualIndex // p ≠ 0}, ‖(𝓕 W) (scaledDualPoint L u p.val)‖) ≤
          C * sourceControl S W * L^(-((2*A:ℕ):ℝ)) := by
  obtain ⟨S,C,hC,hbound⟩ := fourier_seminorm_control (2*A)
  let mass := ∑' p : {p : DualIndex // p ≠ 0}, ‖dualPoint p.val‖^(-((2*A:ℕ):ℝ))
  have hm : 0 ≤ mass := tsum_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨S,C*(mass+1),mul_pos hC (by positivity),?_⟩
  intro W L hL u hu
  have hLp := lt_of_lt_of_le zero_lt_one hL
  have hdim : (4:ℝ) < ((2*A:ℕ):ℝ) := by exact_mod_cast (by omega : 4 < 2*A)
  calc
    _ ≤ ∑' p : {p : DualIndex // p ≠ 0},
        (SchwartzMap.seminorm ℝ (2*A) 0 (𝓕 W) * L^(-((2*A:ℕ):ℝ))) *
          ‖dualPoint p.val‖^(-((2*A:ℕ):ℝ)) :=
      (dual_fourier_summable A hA W L hLp u hu).tsum_le_tsum
        (fun p => scaledDual_decay (𝓕 W) (2*A) L hLp u hu p.val p.property)
        ((dual_power_summable ((2*A:ℕ):ℝ) hdim).mul_left _)
    _ = SchwartzMap.seminorm ℝ (2*A) 0 (𝓕 W) * L^(-((2*A:ℕ):ℝ)) * mass := tsum_mul_left
    _ ≤ (C * sourceControl S W) * L^(-((2*A:ℕ):ℝ)) * (mass+1) := by
      apply mul_le_mul
      · bound
      · linarith
      · exact hm
      · exact mul_nonneg (mul_nonneg hC.le (sourceControl_nonneg S W)) (Real.rpow_nonneg hLp.le _)
    _ = _ := by ring

end

theorem sourceControl_mono {S T : Finset (ℕ × ℕ)} (hST : S ⊆ T)
    (W : 𝓢(Joint, ℂ)) : sourceControl S W ≤ sourceControl T W :=
  Seminorm.le_def.mp (Finset.sup_mono hST) W

end OAI.ProbeGramLatticeDecay

namespace OAI.ProbeGramAnnularLattice
open scoped Classical SchwartzMap RealInnerProductSpace
open ProbeGramLatticeDecay ActualEisensteinCubic ConcreteTraceCRT EisensteinSchwartzPoisson

def AnnularSupport (a b : ℝ) (W : 𝓢(Joint, ℂ)) : Prop :=
  Function.support W ⊆ {z : Joint | a ≤ ‖z.fst‖^2 ∧ ‖z.fst‖^2 ≤ b ∧
    a ≤ ‖z.snd‖^2 ∧ ‖z.snd‖^2 ≤ b}

theorem scaled_embedding_norm_sq (m : Eis) (N : ℝ) (hN : 0 ≤ N) :
    ‖eisEmbedding m / (Real.sqrt N : ℂ)‖^2 = ‖eisEmbedding m‖^2 / N := by
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hN]

theorem physical_sample_eq_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (W : 𝓢(Joint, ℂ)) (hW : AnnularSupport a b W)
    (N : ℝ) (hN : 0 < N) (hsmall : N < b⁻¹) (m : Eis × Eis) :
    W (physicalPoint N m) = 0 := by
  by_contra h
  have hw := hW h
  change a ≤ ‖eisEmbedding m.1 / (Real.sqrt N : ℂ)‖^2 ∧
    ‖eisEmbedding m.1 / (Real.sqrt N : ℂ)‖^2 ≤ b ∧ _ at hw
  have hm : m.1 ≠ 0 := by
    intro hz
    have hh := hw.1
    rw [hz, map_zero, zero_div, norm_zero, zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hh
    linarith
  have hl := one_le_eisenstein_norm_sq m.1 hm
  have hu := hw.2.1
  rw [scaled_embedding_norm_sq m.1 N hN.le, div_le_iff₀ hN] at hu
  have hs : b*N < 1 := by
    simpa only [mul_inv_cancel₀ hb.ne'] using (mul_lt_mul_of_pos_left hsmall hb)
  linarith

def cauchyWeight (m : Eis) : ℝ := ((1+‖eisEmbedding m‖^2)^2)⁻¹

theorem cauchyWeight_summable : Summable cauchyWeight := by
  change Summable fun m => ((1+‖eisEmbedding m‖^2)^2)⁻¹
  simpa using scaled_eisenstein_cauchy_summable 1 zero_lt_one

theorem cauchyWeight_mass_le : (∑' m : Eis, cauchyWeight m) ≤ 4*(1+Real.pi)^2 := by
  simpa only [cauchyWeight, one_mul] using scaled_eisenstein_cauchy_small 1 zero_lt_one le_rfl

section
variable (W : 𝓢(Joint, ℂ)) (N : ℝ) (hN : 0 < N) (hN1 : N ≤ 1)
include hN hN1

theorem physical_subunit_majorant (m : Eis × Eis) :
    ‖W <| physicalPoint N m‖ ≤ (2:ℝ)^8 * sourceControl (Finset.Iic (8,0)) W *
      (cauchyWeight m.1 * cauchyWeight m.2) := by
  have hn (m : Eis) : ‖eisEmbedding m‖^2 ≤ ‖eisEmbedding m / (Real.sqrt N : ℂ)‖^2 := by
    rw [scaled_embedding_norm_sq m N hN.le, le_div_iff₀ hN]
    exact mul_le_of_le_one_right (sq_nonneg _) hN1
  have hd := mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) <| hn m.1) 2)
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) <| hn m.2) 2) (by positivity) <| by positivity
  have hp := mul_le_mul_of_nonneg_right hd (norm_nonneg <| W <| physicalPoint N m) |>.trans
    <| product_decay W (eisEmbedding m.1 / (Real.sqrt N : ℂ))
      <| eisEmbedding m.2 / (Real.sqrt N : ℂ)
  dsimp only [cauchyWeight]
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ <| by positivity]
  simpa only [mul_comm] using hp

theorem physical_subunit_bound :
    (∑' m : Eis × Eis, ‖W <| physicalPoint N m‖) ≤
      (2:ℝ)^8*(4*(1+Real.pi)^2)^2 * sourceControl (Finset.Iic (8,0)) W := by
  have hg := cauchyWeight_summable
  have hp := hg.mul_of_nonneg hg (fun _ => by unfold cauchyWeight; positivity)
    fun _ => by unfold cauchyWeight; positivity
  calc
    _ ≤ (2:ℝ)^8*sourceControl (Finset.Iic (8,0)) W*(∑' m : Eis, cauchyWeight m)^2 :=
      le_of_le_of_eq (physical_summable W N hN |>.tsum_le_tsum (physical_subunit_majorant W N hN hN1)
        <| hp.mul_left _) <| by
      rw [tsum_mul_left, ← hg.tsum_mul_tsum hg hp, pow_two]
    _ ≤ (2:ℝ)^8*sourceControl (Finset.Iic (8,0)) W*(4*(1+Real.pi)^2)^2 := by
      apply mul_le_mul_of_nonneg_left _ <| mul_nonneg (by positivity) <| sourceControl_nonneg _ _
      exact pow_le_pow_left₀ (tsum_nonneg fun _ => by unfold cauchyWeight; positivity)
        cauchyWeight_mass_le 2
    _ = _ := by ring

end

theorem annular_lattice_bound (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(Joint, ℂ)), AnnularSupport a b W → ∀ (N : ℝ), 0 < N →
        (∑' m : Eis × Eis, ‖W <| physicalPoint N m‖) ≤ C * sourceControl S W * N^2 := by
  obtain ⟨S₀,C₀,hC₀,h₀⟩ := physical_lattice_bound
  let K := (2:ℝ)^8*(4*(1+Real.pi)^2)^2
  have hK : 0 < K := by dsimp [K]; positivity
  have hb := ha.trans hab
  refine ⟨S₀ ∪ Finset.Iic (8,0),C₀ + K*b^2,by positivity,?_⟩
  intro W hW N hN
  have hS₀ := sourceControl_mono (S := S₀) (T := S₀ ∪ Finset.Iic (8,0)) Finset.subset_union_left W
  have hS₁ := sourceControl_mono (S := Finset.Iic (8,0))
    (T := S₀ ∪ Finset.Iic (8,0)) Finset.subset_union_right W
  by_cases hN1 : 1 ≤ N
  · apply h₀ W N hN1 |>.trans
    apply mul_le_mul_of_nonneg_right _ <| sq_nonneg _
    exact mul_le_mul (le_add_of_nonneg_right <| by positivity) hS₀
      (sourceControl_nonneg _ _) <| by positivity
  · by_cases hs : N < b⁻¹
    · have hz : (∑' m : Eis × Eis, ‖W <| physicalPoint N m‖) = 0 := Eq.trans (tsum_congr fun m => by
            rw [physical_sample_eq_zero a b ha hb W hW N hN hs m, norm_zero])
          tsum_zero
      rw [hz]
      exact mul_nonneg (mul_nonneg (by positivity) <| sourceControl_nonneg _ _) <| sq_nonneg _
    · have hBN : 1 ≤ b*N := by
        simpa only [mul_inv_cancel₀ hb.ne'] using (mul_le_mul_of_nonneg_left (le_of_not_gt hs) hb.le)
      have hBN2 : 1 ≤ b^2*N^2 := by nlinarith [sq_nonneg (b*N-1)]
      calc
        _ ≤ _ :=
          physical_subunit_bound W N hN <| le_of_not_ge hN1
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left hS₁ hK.le
        _ ≤ K*b^2 * sourceControl (S₀ ∪ Finset.Iic (8,0)) W * N^2 :=
          le_of_le_of_eq (le_mul_of_one_le_right (mul_nonneg hK.le <| sourceControl_nonneg _ _) hBN2) <| by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀.le)
              <| sourceControl_nonneg _ _) <| sq_nonneg _

theorem weighted_summable (W : 𝓢(Joint, ℂ)) (d : Eis × Eis → ℂ) (B : ℝ)
    (hd : ∀ m, ‖d m‖ ≤ B) (N : ℝ) (hN : 0 < N) :
    Summable fun m : Eis × Eis => d m * W (physicalPoint N m) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ <| physical_summable W N hN |>.mul_left B
  intro m
  rw [norm_mul]
  bound

theorem annular_weighted_lattice_bound (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : 𝓢(Joint, ℂ)), AnnularSupport a b W →
      ∀ (d : Eis × Eis → ℂ) (B : ℝ), 0 ≤ B → (∀ m, ‖d m‖ ≤ B) →
      ∀ (N : ℝ), 0 < N →
        Summable (fun m : Eis × Eis => d m * W (physicalPoint N m)) ∧
        ‖∑' m : Eis × Eis, d m * W (physicalPoint N m)‖ ≤ C * sourceControl S W * B * N^2 := by
  obtain ⟨S,C,hC,hbound⟩ := annular_lattice_bound a b ha hab
  refine ⟨S,C,hC,?_⟩
  intro W hW d B hB hd N hN
  refine ⟨weighted_summable W d B hd N hN,?_⟩
  calc
    _ ≤ _ := by
      apply (norm_tsum_le_tsum_norm ((weighted_summable W d B hd N hN).norm)).trans
      apply ((weighted_summable W d B hd N hN).norm).tsum_le_tsum _
        <| (physical_summable W N hN).mul_left B
      intro m
      rw [norm_mul]
      bound
    _ ≤ B * (C * sourceControl S W * N^2) :=
      le_of_eq_of_le tsum_mul_left <| mul_le_mul_of_nonneg_left (hbound W hW N hN) hB
    _ = _ := by ring

end OAI.ProbeGramAnnularLattice
