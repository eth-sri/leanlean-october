module

public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

namespace OAI.SevenEighths.ThetaProduct
open Filter Asymptotics Set
open scoped Topology

theorem rapid_product_sub (f g : ℝ → ℂ) (a b : ℂ)
    (hf : ∀ r : ℝ, (f · - a) =O[atTop] (· ^ r))
    (hg : ∀ r : ℝ, (g · - b) =O[atTop] (· ^ r))
    (r : ℝ) :
    (fun x => f x * g x - a * b) =O[atTop] (· ^ r) := by
  have hg0 : g =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
    have h := hg 0 |>.add <| by
      simpa using (isBigO_const_one ℝ b (atTop : Filter ℝ))
    simpa using h
  have h₁ := hf r |>.mul hg0
  have h₂ := hg r |>.const_mul_left a
  rw [show (fun x => f x * g x - a * b) =
      fun x => (f x - a) * g x + a * (g x - b) by
    funext x
    ring]
  have h₁' : (fun x => (f x - a) * g x) =O[atTop] (· ^ r) := by
    simpa using h₁
  exact h₁'.add h₂

def product (P Q : WeakFEPair ℂ)
    (hPf : ContinuousOn P.f <| Ioi 0) (hPg : ContinuousOn P.g <| Ioi 0)
    (hQf : ContinuousOn Q.f <| Ioi 0) (hQg : ContinuousOn Q.g <| Ioi 0) :
    WeakFEPair ℂ where
  f := fun x => P.f x * Q.f x
  g := fun x => P.g x * Q.g x
  k := P.k + Q.k
  ε := P.ε * Q.ε
  f₀ := P.f₀ * Q.f₀
  g₀ := P.g₀ * Q.g₀
  hf_int := hPf.mul hQf |>.locallyIntegrableOn measurableSet_Ioi
  hg_int := hPg.mul hQg |>.locallyIntegrableOn measurableSet_Ioi
  hk := add_pos P.hk Q.hk
  hε := mul_ne_zero P.hε Q.hε
  h_feq x hx := by
    rw [P.h_feq x hx, Q.h_feq x hx, Real.rpow_add hx]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  hf_top := rapid_product_sub P.f Q.f P.f₀ Q.f₀ P.hf_top Q.hf_top
  hg_top := rapid_product_sub P.g Q.g P.g₀ Q.g₀ P.hg_top Q.hg_top

theorem rapid_rescale (f : ℝ → ℂ) (a : ℂ)
    (hf : ∀ r : ℝ, (f · - a) =O[atTop] (· ^ r))
    {u : ℝ} (hu : 0 < u) (r : ℝ) :
    (fun x => f (u * x) - a) =O[atTop] (· ^ r) := by
  have h := hf r |>.comp_tendsto <| tendsto_const_mul_atTop_of_pos hu |>.2 tendsto_id
  have heq : (fun x : ℝ => (u * x) ^ r) =ᶠ[atTop]
      (u ^ r * · ^ r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact Real.mul_rpow hu.le hx
  exact h.trans (heq.isBigO.trans ((isBigO_refl (· ^ r) atTop).const_mul_left _))

def rescale (P : WeakFEPair ℂ)
    (hPf : ContinuousOn P.f <| Ioi 0) (hPg : ContinuousOn P.g <| Ioi 0)
    (u : ℝ) (hu : 0 < u) : WeakFEPair ℂ where
  f := fun x => P.f <| u * x
  g := fun x => P.g <| u⁻¹ * x
  k := P.k
  ε := P.ε * (u ^ (-P.k) : ℝ)
  f₀ := P.f₀
  g₀ := P.g₀
  hf_int := hPf.comp (by fun_prop) (fun x hx => mul_pos hu hx) |>.locallyIntegrableOn
    measurableSet_Ioi
  hg_int := hPg.comp (by fun_prop) (fun x hx => mul_pos (inv_pos.mpr hu) hx) |>.locallyIntegrableOn
    measurableSet_Ioi
  hk := P.hk
  hε := mul_ne_zero P.hε <| Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
  h_feq x hx := by
    have heq : u * (1 / x) = 1 / (u⁻¹ * x) := by field_simp
    rw [heq, P.h_feq _ <| mul_pos (inv_pos.mpr hu) hx,
      Real.mul_rpow (inv_pos.mpr hu).le hx.le, Real.inv_rpow hu.le,
      ← Real.rpow_neg hu.le]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  hf_top := rapid_rescale P.f P.f₀ P.hf_top hu
  hg_top := rapid_rescale P.g P.g₀ P.hg_top <| inv_pos.mpr hu

section
variable (a : UnitAddCircle) (u : ℝ) (hu : 0 < u)

def scaledEvenPair : WeakFEPair ℂ :=
  rescale (HurwitzZeta.hurwitzEvenFEPair a)
    (Complex.continuous_ofReal.comp_continuousOn <| HurwitzZeta.continuousOn_evenKernel a)
    (Complex.continuous_ofReal.comp_continuousOn <| HurwitzZeta.continuousOn_cosKernel a) u hu

theorem scaledEvenPair_f_continuous :
    ContinuousOn (scaledEvenPair a u hu).f <| Ioi 0 :=
  Complex.continuous_ofReal.comp_continuousOn
    (HurwitzZeta.continuousOn_evenKernel a) |>.comp (by fun_prop)
      fun x hx => mul_pos hu hx

theorem scaledEvenPair_g_continuous :
    ContinuousOn (scaledEvenPair a u hu).g <| Ioi 0 :=
  Complex.continuous_ofReal.comp_continuousOn
    (HurwitzZeta.continuousOn_cosKernel a) |>.comp (by fun_prop)
      fun x hx => mul_pos (inv_pos.mpr hu) hx

end

section
variable (a b : UnitAddCircle) (u v : ℝ) (hu : 0 < u) (hv : 0 < v)

def rectangularPair :
    WeakFEPair ℂ :=
  product (scaledEvenPair a u hu) (scaledEvenPair b v hv)
    (scaledEvenPair_f_continuous a u hu) (scaledEvenPair_g_continuous a u hu)
    (scaledEvenPair_f_continuous b v hv) <| scaledEvenPair_g_continuous b v hv

@[simp] theorem rectangularPair_k : (rectangularPair a b u v hu hv).k = 1 := by
  norm_num [rectangularPair, scaledEvenPair, rescale, product, HurwitzZeta.hurwitzEvenFEPair]

end

theorem rectangularPair_hasSum (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ × ℤ =>
      (Real.exp <| -Real.pi * (u * (n.1 + a) ^ 2 + v * (n.2 + b) ^ 2) * t : ℂ))
      <| rectangularPair a b u v hu hv |>.f t := by
  have h₁ := HurwitzZeta.hasSum_int_evenKernel a <| mul_pos hu ht
  have h₂ := HurwitzZeta.hasSum_int_evenKernel b <| mul_pos hv ht
  have hprod := h₁.mul h₂ <| h₁.summable.mul_of_nonneg h₂.summable
    (fun _ => Real.exp_pos _ |>.le) fun _ => Real.exp_pos _ |>.le
  have hid (n : ℤ × ℤ) :
      Real.exp (-Real.pi * (u * (n.1 + a) ^ 2 + v * (n.2 + b) ^ 2) * t) =
      Real.exp (-Real.pi * (n.1 + a) ^ 2 * (u * t)) *
        Real.exp (-Real.pi * (n.2 + b) ^ 2 * (v * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hid]
  simpa only [rectangularPair, product, scaledEvenPair, rescale,
    HurwitzZeta.hurwitzEvenFEPair, Function.comp_apply, Complex.ofReal_mul] using
    (Complex.hasSum_ofReal.mpr hprod)

end OAI.SevenEighths.ThetaProduct

namespace OAI.SevenEighths.EisensteinTheta
open ThetaProduct

def normForm (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

def shearEquiv : (ℤ × ℤ × Fin 2) ≃ (Fin 2 × ℤ × ℤ) where
  toFun n := (n.2.2, (n.1 - n.2.1, n.2.1))
  invFun p := (p.2.1 + p.2.2, (p.2.2, p.1))
  left_inv n := by simp
  right_inv p := by simp

def parityEquiv : (ℤ × ℤ) ≃ (Fin 2 × ℤ × ℤ) :=
  Equiv.prodCongr (Equiv.refl ℤ) (Int.divModEquiv 2) |>.trans shearEquiv

def xShift (a b L : ℝ) (e : Fin 2) : ℝ := (2 * a - b - L * e) / (2 * L)
def yShift (b L : ℝ) (e : Fin 2) : ℝ := (b + L * e) / (2 * L)

variable (a b L : ℝ)

theorem normForm_parity (hL : L ≠ 0) (e : Fin 2) (i j : ℤ) :
    normForm (a + L * (i + j)) (b + L * (2 * j + e)) =
      L ^ 2 * (i + xShift a b L e) ^ 2 +
        3 * L ^ 2 * (j + yShift b L e) ^ 2 := by
  unfold normForm xShift yShift
  field_simp
  ring

variable (hL : 0 < L)

def parityPair (e : Fin 2) : WeakFEPair ℂ :=
  rectangularPair (xShift a b L e) (yShift b L e) (L ^ 2) (3 * L ^ 2)
    (sq_pos_of_pos hL) <| mul_pos (by norm_num) <| sq_pos_of_pos hL

theorem cosetTheta_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ × ℤ =>
      (Real.exp <| -Real.pi * normForm (a + L * n.1) (b + L * n.2) * t : ℂ))
      <| ∑ e : Fin 2, (parityPair a b L hL e).f t := by
  let F : Fin 2 × ℤ × ℤ → ℝ := fun p =>
    Real.exp <| -Real.pi * (L ^ 2 * (p.2.1 + xShift a b L p.1) ^ 2 +
      3 * L ^ 2 * (p.2.2 + yShift b L p.1) ^ 2) * t
  have hsum (e : Fin 2) : HasSum (fun n : ℤ × ℤ => (F (e, n) : ℂ))
      <| parityPair a b L hL e |>.f t :=
    rectangularPair_hasSum (xShift a b L e) (yShift b L e) (L ^ 2) (3 * L ^ 2) (sq_pos_of_pos hL)
      (mul_pos (by norm_num) <| sq_pos_of_pos hL) ht
  have hreal (e : Fin 2) : Summable fun n : ℤ × ℤ => F (e, n) :=
    Complex.summable_ofReal.mp (hsum e).summable
  have hF : Summable F :=
    summable_prod_of_nonneg (fun _ => Real.exp_pos _ |>.le) |>.2
      ⟨hreal, hasSum_fintype _ |>.summable⟩
  have hFC := Complex.summable_ofReal.mpr hF
  have hid (p : Fin 2 × ℤ × ℤ) :
      Real.exp (-Real.pi * normForm
        (a + L * (parityEquiv.symm p).1) (b + L * (parityEquiv.symm p).2) * t) = F p := by
    change Real.exp (-Real.pi * normForm
      (a + L * ((p.2.1 + p.2.2 : ℤ) : ℝ))
      (b + L * ((p.2.2 * 2 + (p.1 : ℕ) : ℤ) : ℝ)) * t) = _
    push_cast
    rw [show (p.2.2 : ℝ) * 2 = 2 * p.2.2 from mul_comm _ _,
      normForm_parity a b L hL.ne']
  apply parityEquiv.symm.hasSum_iff.mp
  change HasSum (fun p : Fin 2 × ℤ × ℤ =>
    (Real.exp <| -Real.pi * normForm (a + L * (parityEquiv.symm p).1)
      (b + L * (parityEquiv.symm p).2) * t : ℂ)) _
  simp_rw [hid]
  convert hFC.hasSum using 1
  rw [hFC.tsum_prod, tsum_fintype]
  exact Finset.sum_congr rfl (fun e _ => hsum e |>.tsum_eq) |>.symm

def cosetConstant : ℂ :=
  ∑ e : Fin 2, (parityPair a b L hL e).f₀

theorem parityPair_f₀ (e : Fin 2) :
    (parityPair a b L hL e).f₀ =
      (if (xShift a b L e : UnitAddCircle) = 0 then 1 else 0) *
      (if (yShift b L e : UnitAddCircle) = 0 then 1 else 0) := rfl

theorem cosetConstant_eq
    (ha₀ : 0 ≤ a) (haL : a < L) (hb₀ : 0 ≤ b) (hbL : b < L) :
    cosetConstant a b L hL = if a = 0 ∧ b = 0 then 1 else 0 := by
  have htwo : 0 < 2 * L := by positivity
  have hy1 : yShift b L 1 ∈ Set.Ico (0 : ℝ) 1 := by
    simp only [yShift, Fin.val_one, Nat.cast_one, mul_one, Set.mem_Ico]
    constructor
    · positivity
    · apply div_lt_one htwo |>.2
      linarith
  have hy1pos : 0 < yShift b L 1 := by
    simp only [yShift, Fin.val_one, Nat.cast_one, mul_one]
    exact div_pos (by linarith) htwo
  have hy1ne : (yShift b L 1 : UnitAddCircle) ≠ 0 := by
    intro h
    have := AddCircle.coe_eq_zero_iff_of_mem_Ico hy1 |>.mp h
    linarith
  have hy0iff : (yShift b L 0 : UnitAddCircle) = 0 ↔ b = 0 := by
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by
      simp only [yShift, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, Set.mem_Ico]
      constructor
      · positivity
      · apply div_lt_one htwo |>.2
        linarith)]
    simp [yShift, div_eq_zero_iff, hL.ne']
  rw [cosetConstant, Fin.sum_univ_two, parityPair_f₀, parityPair_f₀,
    ite_eq_right hy1ne, mul_zero, add_zero]
  by_cases hb : b = 0
  · subst b
    rw [ite_eq_left <| hy0iff.mpr rfl, mul_one]
    have hx : xShift a 0 L 0 = a / L := by
      simp only [xShift, sub_zero, Fin.val_zero, Nat.cast_zero, mul_zero]
      field_simp
    have hxiff : (xShift a 0 L 0 : UnitAddCircle) = 0 ↔ a = 0 := by
      rw [hx, AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨div_nonneg ha₀ hL.le, div_lt_one hL |>.2 haL⟩]
      simp [div_eq_zero_iff, hL.ne']
    simp only [hxiff, and_true]
  grind

end OAI.SevenEighths.EisensteinTheta

namespace OAI.SevenEighths.LatticeSummability
open EisensteinTheta

theorem normForm_nonneg (x y : ℝ) : 0 ≤ normForm x y := by
  unfold normForm
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

theorem normForm_eq_zero_iff (x y : ℝ) : normForm x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    unfold normForm at h
    have hx : x ^ 2 = 0 := by
      nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
    grind
  · rintro ⟨rfl, rfl⟩
    simp [normForm]

theorem normForm_ge_half_norm_sq (n : ℤ × ℤ) :
    (1 / 2 : ℝ) * ‖n‖ ^ 2 ≤ normForm n.1 n.2 := by
  rw [Prod.norm_def, ← Int.norm_cast_real, ← Int.norm_cast_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  unfold normForm
  rcases le_total |(n.1 : ℝ)| |(n.2 : ℝ)| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg ((n.1 : ℝ) - n.2), sq_nonneg (n.1 : ℝ)]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg ((n.1 : ℝ) - n.2), sq_nonneg (n.2 : ℝ)]

theorem summable_pair_norm_rpow {k : ℝ} (hk : 2 < k) :
    Summable fun n : ℤ × ℤ => ‖n‖ ^ (-k) := by
  have h := finTwoArrowEquiv ℤ |>.symm.summable_iff.mpr
    <| EisensteinSeries.summable_one_div_norm_rpow hk
  have hn (n : ℤ) : (n.natAbs : ℝ) = ‖n‖ := congrArg (fun x : NNReal => (x : ℝ)) <| NNReal.natCast_natAbs n
  simpa only [finTwoArrowEquiv_symm_apply, Function.comp_def,
    EisensteinSeries.norm_eq_max_natAbs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.norm_def, Nat.cast_max, hn] using h

section
variable {σ : ℝ} (hσ : 1 < σ)
include hσ

theorem summable_normForm_neg_rpow :
    Summable fun n : ℤ × ℤ => normForm n.1 n.2 ^ (-σ) := by
  apply Summable.of_nonneg_of_le
    (fun n => Real.rpow_nonneg (normForm_nonneg _ _) _) _ <| summable_pair_norm_rpow (k := 2 * σ) (by linarith) |>.mul_left
      <| (1 / 2 : ℝ) ^ (-σ)
  intro n
  by_cases hn : n = 0
  · subst n
    simp [normForm, Real.zero_rpow (by linarith : -σ ≠ 0),
      Real.zero_rpow (by linarith : -(2 * σ) ≠ 0)]
  · exact le_of_le_of_eq (Real.rpow_le_rpow_of_nonpos (by positivity) (normForm_ge_half_norm_sq n)
          <| by linarith) <| by
        rw [Real.mul_rpow (by norm_num) <| sq_nonneg _]
        congr 1
        rw [← Real.rpow_two, ← Real.rpow_mul <| norm_nonneg _]
        congr 1
        ring

theorem summable_one_div_normForm_rpow :
    Summable fun n : ℤ × ℤ => 1 / normForm n.1 n.2 ^ σ := by
  simpa only [Real.rpow_neg <| normForm_nonneg _ _, one_div] using
    summable_normForm_neg_rpow hσ

end

theorem summable_weighted_normForm {w : ℤ × ℤ → ℂ} {C σ : ℝ}
    (hw : ∀ n, ‖w n‖ ≤ C) (hσ : 1 < σ) :
    Summable fun n : ℤ × ℤ => ‖w n‖ / normForm n.1 n.2 ^ σ := by
  apply Summable.of_nonneg_of_le (fun n => div_nonneg (norm_nonneg _)
    <| Real.rpow_nonneg (normForm_nonneg _ _) _) _
    <| summable_one_div_normForm_rpow hσ |>.mul_left C
  intro n
  simpa only [mul_one_div] using
    div_le_div_of_nonneg_right (hw n) <| Real.rpow_nonneg (normForm_nonneg _ _) _

end OAI.SevenEighths.LatticeSummability
