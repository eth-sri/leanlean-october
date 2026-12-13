module

public import RequestProject.CutPhase

/-! # Comparing two phase sums

On any closed subarc short of a full turn, `t - sin t` is bounded in
absolute value by a constant times `1 - cos t`. Average this scalar
inequality with the squared overlaps of two eigenbases. The resulting
bound only uses the trace of `U* (V - U)`; in particular we will not
need to differentiate an eigenbasis or a logarithm of operators.
-/

@[expose] public section
noncomputable section
open Set
open scoped Real ComplexConjugate InnerProductSpace
namespace PolyaNeumann
local notation "Op" => (Ell2 →L[ℂ] Ell2)
local notation "L" => (2 * π)

variable {U V : Op} {ε δ C : ℝ}

def Gap (ε δ : ℝ) (U : Op) := ∀ i, argCut ε (eigVal U i) ∈ Icc (ε - L) (ε - δ)

private lemma exp_cut {z : ℂ} (hz : ‖z‖ = 1) (ε : ℝ) :
    Complex.exp (argCut ε z * Complex.I) = z := by
  unfold argCut
  split_ifs
  · push_cast; rw [add_mul, Complex.exp_add, exp_argNeg hz, Complex.exp_two_pi_mul_I, mul_one]
  exact exp_argNeg hz

/-- `e^{it}` is within `|t - ε|` of `e^{iε}`. -/
lemma norm_exp_sub_exp_le (t ε : ℝ) :
    ‖Complex.exp (t * Complex.I) - Complex.exp (ε * Complex.I)‖ ≤ |t - ε| := by
  have h : Complex.exp (t * Complex.I) - Complex.exp (ε * Complex.I) =
      Complex.exp (ε * Complex.I) * (Complex.exp (Complex.I * ((t - ε : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t - ε)
  rwa [Real.norm_eq_abs] at this

lemma gap_of_dist (hε : 0 < ε) (hπ : ε < L)
    (h : ∀ z ∈ spectrum ℂ U, δ ≤ ‖z - Complex.exp (ε * Complex.I)‖) (hU : Diagonal U) :
    Gap ε δ U := by
  intro i
  have hm := argNeg_mem (eigVal U i)
  have hh : argCut ε (eigVal U i) ∈ Ico (ε-L) ε := by
    unfold argCut; split_ifs <;> constructor <;> linarith [hm.1,hm.2]
  have hn := norm_exp_sub_exp_le (argCut ε (eigVal U i)) ε
  rw [exp_cut (norm_eigVal _ _),abs_of_neg (sub_neg.mpr hh.2)] at hn
  exact ⟨hh.1,by linarith [(h _ (hU.mem_spectrum i)).trans hn]⟩

def Control (δ C : ℝ) := ∀ x : ℝ, |x| ≤ L - δ → |x - Real.sin x| ≤ C * (1 - Real.cos x)

lemma exists_control (hd : 0 < δ) (hdπ : δ ≤ π) : ∃ C ≥ 0, Control δ C := by
  have hp : 0 < 1 - Real.cos δ := by
    simpa [sub_pos] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hdπ hd
  let C := max π ((L + 1)/(1 - Real.cos δ))
  have hc : π ≤ C := le_max_left _ _
  have h0 := Real.pi_pos.le.trans hc
  have h (x) (hx : 0 ≤ x) (ht : x ≤ L - δ) : |x - Real.sin x| ≤ C * (1 - Real.cos x) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sin_le hx))]
    rcases hx.eq_or_lt with rfl | hx
    · simp
    rcases le_total x π with ha|ha
    · obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hx
        Real.continuous_sin.continuousOn (fun t _ => Real.hasDerivAt_sin t)
      rw [Real.sin_zero,sub_zero,sub_zero,eq_div_iff hx.ne'] at hy'
      have he := Real.cos_le_cos_of_nonneg_of_le_pi hy.1.le ha hy.2.le
      nlinarith [mul_le_mul_of_nonneg_right (ha.trans hc) (sub_nonneg.mpr (Real.cos_le_one x))]
    have he := Real.cos_le_cos_of_nonneg_of_le_pi hd.le (show L - x ≤ π by linarith) (by linarith)
    rw [Real.cos_two_pi_sub] at he
    refine le_trans (b := L + 1) (by linarith [Real.neg_one_le_sin x]) ?_
    exact ((div_le_iff₀ hp).mp (le_max_right _ _)).trans (by gcongr)
  refine ⟨C,h0,fun x hx => ?_⟩
  rcases le_total 0 x with hx'|hx'
  · exact h x hx' ((le_abs_self x).trans hx)
  have he := h (-x) (by linarith) ((neg_le_abs x).trans hx)
  rwa [Real.sin_neg, Real.cos_neg, neg_sub_neg, abs_sub_comm] at he

private def Estimate (C x : ℝ) (z : ℂ) : Prop := |x - z.im| ≤ -C * z.re

private lemma Control.estimate (hc : Control δ C) {x y : ℝ}
    (hx : x ∈ Icc (ε-L) (ε-δ)) (hy : y ∈ Icc (ε-L) (ε-δ)) :
    Estimate C (y - x) (conj (Complex.exp (x*Complex.I)) * Complex.exp (y*Complex.I) - 1) := by
  have he : conj (Complex.exp (x*Complex.I)) * Complex.exp (y*Complex.I) =
      Complex.exp (↑(y-x) * Complex.I) := by
    rw [← Complex.exp_conj,← Complex.exp_add]; congr 1; simp; ring
  rw [Estimate,he,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
  convert hc (y-x) (abs_le.mpr ⟨by linarith [hx.2,hy.1],by linarith [hx.1,hy.2]⟩) using 1
  ring

private lemma Estimate.sum {ι : Type*} {f : ι → ℝ} {g : ι → ℂ} {x z}
    (hf : HasSum f x) (hg : HasSum g z) (h : ∀ i, Estimate C (f i) (g i)) : Estimate C x z := by
  have ha := hf.sub (Complex.hasSum_im hg)
  have hb := (Complex.hasSum_re hg).mul_left (-C)
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (h i)).1) hb.neg ha,
    hasSum_le (fun i => (abs_le.mp (h i)).2) ha hb⟩

lemma Control.summable (hc : Control δ C) (hC : 0 ≤ C) (hδε : δ ≤ ε) (hε : ε < L)
    (h : Gap ε δ U) (hs : Summable fun i => eigVal U i - 1) :
    Summable fun i => argCut ε (eigVal U i) := by
  refine (hs.norm.mul_left (C+1)).of_norm_bounded fun i => ?_
  have he := hc.estimate (show (0:ℝ) ∈ Icc (ε-L) (ε-δ) from ⟨by linarith, by linarith⟩) (h i)
  rw [Estimate,exp_cut (norm_eigVal _ _)] at he
  simp only [sub_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,map_one,one_mul] at he
  rw [Real.norm_eq_abs,add_mul,one_mul]
  have hm := mul_le_mul_of_nonneg_left (neg_le_abs _ |>.trans (Complex.abs_re_le_norm (eigVal U i - 1))) hC
  linarith [abs_sub_abs_le_abs_sub (argCut ε (eigVal U i)) (eigVal U i - 1).im,
    Complex.abs_im_le_norm (eigVal U i - 1)]

/-- Parseval in a Hilbert basis: `∑ᵢ |⟨bᵢ, v⟩|² = ‖v‖²`. -/
lemma hasSum_norm_inner_sq {ι : Type*} (b : HilbertBasis ι ℂ Ell2) (v : Ell2) :
    HasSum (fun i => ‖inner ℂ (b i) v‖ ^ 2) (‖v‖ ^ 2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner v v)
  rw [inner_self_eq_norm_sq_to_K] at h
  convert h using 1
  · funext i
    rw [← inner_conj_symm (b i) v, RCLike.norm_conj, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · simp [← Complex.ofReal_pow]


/-- Weighting a summable sequence by a stochastic matrix and summing
over both indices preserves the sum. -/
private lemma reweight {ι κ : Type} {p : ι → κ → ℝ} {f : ι → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, HasSum (p i) 1) (hf : Summable f) :
    HasSum (fun j => ∑' i, p i j * f i) (∑' i, f i) := by
  have h : Summable (Function.uncurry fun i j => p i j * f i) := by
    apply Summable.of_norm
    simp only [Function.uncurry, norm_mul, Real.norm_of_nonneg (hp _ _)]
    apply (summable_prod_of_nonneg (f := fun x : ι × κ => p x.1 x.2 * ‖f x.1‖)
      (fun x => mul_nonneg (hp _ _) (norm_nonneg _))).mpr
    refine ⟨fun i => ((hs i).mul_right ‖f i‖).summable, ?_⟩
    simpa only [tsum_mul_right,(hs _).tsum_eq,one_mul] using hf.norm
  refine h.prod_symm.prod.hasSum_iff.mpr ?_
  refine h.tsum_comm.trans ?_
  simp [tsum_mul_right,(hs _).tsum_eq]

theorem Control.compare (hc : Control δ C) (hU : Diagonal U) (hV : Diagonal V)
    (hu : Gap ε δ U) (hv : Gap ε δ V)
    (hs : Summable fun i => argCut ε (eigVal U i)) (ht : Summable fun i => argCut ε (eigVal V i))
    {z} (hz : HasSum (fun i => ⟪U (eigVec U i), (V-U) (eigVec U i)⟫_ℂ) z) :
    |cutPhaseSum ε V - cutPhaseSum ε U - z.im| ≤ -C * z.re := by
  let p j i := ‖⟪eigVec U i,eigVec V j⟫_ℂ‖^2
  have h1 j : HasSum (p j) 1 := by
    simpa [p,(eigVec V).orthonormal.1] using hasSum_norm_inner_sq (eigVec U) (eigVec V j)
  refine Estimate.sum ((reweight (fun j i => sq_nonneg _) h1 ht).sub hs.hasSum) hz (fun i => ?_)
  let x := eigVec U i
  have h2 : HasSum (fun j => p j i) 1 := by
    simpa only [p, norm_inner_symm _ (eigVec U i), (eigVec U).orthonormal.1,one_pow] using
      hasSum_norm_inner_sq (eigVec V) (eigVec U i)
  have h3 := ((h2.mul_right (argCut ε (eigVal U i))))
  rw [one_mul] at h3
  have h4 : Summable fun j => p j i * argCut ε (eigVal V j) := by
    refine ht.norm.of_norm_bounded fun j => ?_
    have ht := norm_inner_le_norm (𝕜 := ℂ) (eigVec U i) (eigVec V j)
    rw [(eigVec U).orthonormal.1,(eigVec V).orthonormal.1,one_mul] at ht
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)
  refine Estimate.sum (h4.hasSum.sub h3)
    ((eigVec V).hasSum_inner_mul_inner (U x) ((V-U) x)) (fun j => ?_)
  have he := hc.estimate (hu i) (hv j)
  rw [exp_cut (norm_eigVal _ _),exp_cut (norm_eigVal _ _)] at he
  have ee : ⟪U x,eigVec V j⟫_ℂ * ⟪eigVec V j,(V-U) x⟫_ℂ =
      p j i • (conj (eigVal U i)*eigVal V j - 1) := by
    have hz : conj (eigVal U i) * eigVal U i = 1 := by simp [Complex.conj_mul',norm_eigVal]
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,← ContinuousLinearMap.adjoint_inner_left V,
      ← ContinuousLinearMap.star_eq_adjoint,hV.star_apply,inner_smul_left,Complex.conj_conj]
    unfold x p
    rw [hU.apply,inner_smul_left,inner_smul_right,← inner_conj_symm (eigVec V j),
      Complex.real_smul,Complex.ofReal_pow,← Complex.conj_mul']
    linear_combination -⟪eigVec U i,eigVec V j⟫_ℂ * conj ⟪eigVec U i,eigVec V j⟫_ℂ * hz
  rw [ee,Estimate,Complex.real_smul,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,zero_mul,sub_zero,← mul_sub,← mul_sub,abs_mul,
    abs_of_nonneg (sq_nonneg _),mul_left_comm (-C)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end PolyaNeumann
