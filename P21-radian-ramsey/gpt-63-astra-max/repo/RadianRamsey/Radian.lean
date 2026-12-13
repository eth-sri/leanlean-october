module

public import RadianRamsey.Algebraic

@[expose] public noncomputable section

/-! # Theorem D: the radian nine-gon -/

variable (θ : ℝ)
local notation "Eucl " d:max => EuclideanSpace ℝ (Fin d)
local notation "points" => (fun k => WithLp.toLp 2
  ![Real.cos ((k : ℕ) * θ), Real.sin ((k : ℕ) * θ)])
local notation "Alg" => IsAlgebraic ℚ
local notation "tanHalf" => Real.tan (θ/2)
local notation "algCoords" => Alg (Real.cos θ) ∧ Alg (Real.sin θ)

variable (ht : Transcendental ℚ (Real.tan (θ/2)))

namespace OAI.EuclideanRamsey.Radian

/-- The nine points at angles `0, θ, 2θ, …, 8θ` on the unit circle. -/
def radianConfig : Fin 9 → Space 2 := points

open Complex
local notation "ω" => exp (θ * I)

@[local simp] lemma point k : radianConfig θ k = orthonormalBasisOneI.repr (ω ^ k.val) := by
  apply WithLp.ofLp_injective
  simp [radianConfig,orthonormalBasisOneI_repr_apply,←exp_nat_mul,exp_re,exp_im]

/-! A direct obstruction for consecutive powers. A real coordinate of a copy is an
exponential sum with three frequencies. Squaring it in the *tensor* sense leaves
nine frequencies, still distinguishable when the rotation is transcendental. -/

open TensorProduct Algebra.TensorProduct Finset LinearMap Rows
open scoped RealInnerProductSpace


abbrev T := ℂ ⊗[ℚ] ℂ
abbrev J := Fin 3 × Fin 3

abbrev liftPair (v : Fin 3 → ℂ) (p : J) : T := v p.1 ⊗ₜ v p.2

attribute [local simp] liftPair tmul_mul_tmul

variable {x : ℂ} (hx : Transcendental ℚ x)
include hx

/-- A tensor intertwining two multiplications has finite-dimensional invariant
coefficient space. -/
lemma cancel {y : ℂ} {t : T}
    (h : (x ⊗ₜ 1) * t = (1 ⊗ₜ y) * t) : t = 0 := by
  let b := Module.Free.chooseBasis ℚ ℂ
  obtain ⟨c,rfl⟩ := eq_repr_basis_right b t
  let V := Submodule.span ℚ (Set.range c)
  by_contra ht
  apply hx
  refine (isIntegral_of_smul_mem_submodule V ?_ (Submodule.fg_span c.finite_range) x ?_).isAlgebraic
  · intro; simp_all [V,Submodule.span_eq_bot,Finsupp.sum]
  · apply Submodule.span_le (p := V.comap (mulLeft ℚ x)) |>.mpr
    rintro _ ⟨i,rfl⟩
    change x * c i ∈ V
    have H := congr(equivFinsuppOfBasisRight b $h i)
    simp [Finsupp.sum,mul_sum,Finsupp.finsetSum_apply,Finsupp.single_apply] at H
    split_ifs at H with hz
    · simp [hz]
    rw [H]; exact V.sum_mem fun j _ => V.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))

abbrev freq (x : ℂ) := ![1,x,x⁻¹]

lemma apart {p q : J} (hp : p ≠ q) {t : T}
    (h : liftPair (freq x) p * t = liftPair (freq x) q * t) :
    t = 0 := by
  wlog e : p.1 ≠ q.1 generalizing p q t
  · let σ := Algebra.TensorProduct.comm ℚ ℂ ℂ
    apply σ.injective; rw [map_zero]
    exact this (Prod.swap_injective.ne hp) (by simpa [σ] using congrArg σ h) (by grind)
  have hn i : freq x i ≠ 0 := by fin_cases i <;> simp [freq,hx.ne_zero]
  have hh {i j} (e : i ≠ j) : Transcendental ℚ (freq x i / freq x j) := by
    have := hx.pow Nat.two_pos
    fin_cases i <;> fin_cases j <;>
      simp_all [freq,Transcendental,div_eq_mul_inv,← sq,IsAlgebraic.inv_iff]
  apply cancel (y := freq x q.2 / freq x p.2) (hh e)
  simpa [← mul_assoc,div_eq_inv_mul,hn]
    using congr((freq x q.1)⁻¹ ⊗ₜ[ℚ] (freq x p.2)⁻¹ * $h)

/-- The squared length of the first edge (in each real coordinate) is a sum
of functions of the nine separate entries, independent of the copy. -/
lemma recover (hn : ‖x‖ = 1) :
    ∃ H : Pt → ℝ → ℝ, ∀ u z,
      let f (k : Pt) := u + ⟪z,x^k.val-1⟫
      ∑ k, H k (f k) = (f 0 - f 1)^2 := by
  let a := liftPair (freq x)
  let e := (@finProdFinEquiv 3 3).symm
  let V := (Matrix.vandermonde (a ∘ e)).vecMulLinear.restrictScalars ℚ
  have hV : ker V = ⊥ := by
    refine eq_bot_iff.mpr fun b hb => Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_vecMul_eq_zero ?_ hb
    rw [Matrix.det_vandermonde]
    refine prod_mem fun i _ => prod_mem fun j hj => mem_nonZeroDivisors_iff_left.mpr fun t ht => ?_
    exact apart hx (e.injective.ne (mem_Ioi.mp hj).ne')
      (by simpa [sub_mul,sub_eq_zero,a] using ht)
  let d i := 1 - freq x i
  refine ⟨fun k u => (lmul' ℚ (∑ j, V.leftInverse (Pi.single k ((u:ℂ) ⊗ₜ (u:ℂ))) (e.symm j) * liftPair d j) : ℂ).re, ?_⟩
  intro u z f
  let c := ![(u:ℂ)-z.re,star z/2,z/2]
  have hc k : (f k:ℂ) = ∑ i, c i * freq x i ^ k.val := by
    simp [f,c,inner_sub_right,Complex.inner,-Complex.mul_re,Fin.sum_univ_succ,freq,Complex.inv_eq_conj hn,Complex.re_eq_add_conj]
    ring
  let b := liftPair c
  have hVb : (fun k => (f k:ℂ) ⊗ₜ (f k:ℂ)) = V (b ∘ e) := by
    ext k
    simp [V,Matrix.vecMul,dotProduct]
    rw [e.sum_comp (fun i => b i * a i ^ k.val),Fintype.sum_prod_type,hc,sum_tmul]
    simp [b,a,tmul_sum,tmul_pow]
  have he : (↑(f 0 - f 1) : ℂ) = ∑ i, c i * d i := by
    simp [hc,d,mul_sub,sum_sub_distrib]
  rw [← Complex.re_sum,← map_sum,sum_comm]
  simp only [← map_sum,← sum_mul,← Finset.sum_apply,univ_sum_single,hVb,leftInverse_apply_of_inj hV]
  simp [b,Fintype.sum_prod_type,-Complex.re_sum]
  rw [← sum_mul_sum,← sq,← he]; norm_cast

omit hx

attribute [local aesop safe apply] IsAlgebraic.add IsAlgebraic.mul IsAlgebraic.sub
  IsAlgebraic.inv IsAlgebraic.pow isAlgebraic_one

lemma trig : Alg ω ↔ algCoords := by
  have cast {x : ℝ} : Alg (x:ℂ) ↔ Alg x :=
    isAlgebraic_algebraMap_iff (A := ℂ) RCLike.ofReal_injective
  rw [← cast,← cast,ofReal_cos,ofReal_sin]
  have hI := (isIntegral_I ℚ).isAlgebraic
  have h2 : Alg (2:ℂ) := isAlgebraic_natCast 2
  constructor
  · simp [cos,sin,exp_neg,div_eq_mul_inv]
    aesop
  · rw [exp_mul_I]
    aesop

lemma half : Alg ω ↔ Alg tanHalf := by
  constructor
  · intro h
    have := (trig (θ/2)).mp (IsAlgebraic.of_pow Nat.two_pos
      (by simpa [← exp_nat_mul,← mul_assoc,two_mul] using h))
    rw [Real.tan_eq_sin_div_cos,div_eq_mul_inv]
    aesop
  · intro h
    have s : Alg (Real.sin θ) := by
      rw [Real.sin_eq_two_mul_tan_half_div_one_add_tan_half_sq,div_eq_mul_inv,two_mul]
      aesop
    refine (trig θ).mpr ⟨.of_pow Nat.two_pos ?_,s⟩
    rw [Real.cos_sq']
    aesop

include ht

open Polynomial in
theorem radian_configuration :
    Function.Injective (radianConfig θ) ∧ (∀ k, dist (radianConfig θ k) 0 = 1) ∧
      ¬ Ramsey (radianConfig θ) := by
  have hx := mt (half θ).mp ht
  have hp : Function.Injective (radianConfig θ) := by
    intro i j h
    simp at h
    apply Fin.ext
    simpa using congrArg natDegree (transcendental_iff_injective.mp hx
      (a₁:=X^i.val) (a₂:=X^j.val) (by simp [h]))
  refine ⟨hp, by simp [norm_exp_ofReal_mul_I], ?_⟩
  obtain ⟨H,hH⟩ := recover hx (norm_exp_ofReal_mul_I θ)
  let d := dist (radianConfig θ 0) (radianConfig θ 1)
  have hd : d ≠ 0 := dist_ne_zero.mpr (hp.ne (by decide))
  intro r
  let Color := Pt → ZMod 20
  let e := Fintype.equivFin Color
  obtain ⟨D,_,h⟩ := r (Fintype.card Color) (by simp [Color])
  let c (u : Space D) k := 10 * (∑ j, H k (u j)) / d^2
  obtain ⟨b,hb,_,hk⟩ := h (fun u => e fun k => ⌊c u k⌋)
  let f i := c (b i) i
  let g := c (b 0)
  have hf : ∑ i, f i = 10 := by
    simp [f,c,←sum_div,←mul_sum,div_eq_iff (pow_ne_zero _ hd)]
    rw [sum_comm]
    unfold d; rw [← hb,EuclideanSpace.dist_sq_eq]
    refine sum_congr rfl fun j _ => ?_
    -- Project the coordinate vector onto the span of differences, then
    -- use the same linear combination in ℂ. The Gram matrices are equal.
    let V := Submodule.span ℝ (Set.range fun i => b i - b 0)
    let e := EuclideanSpace.single j (1:ℝ)
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (V.starProjection_apply_mem e)
    let z := ∑ i, v i • (ω ^ i.val - 1)
    have he i : b i j - b 0 j = ⟪z,ω ^ i.val - 1⟫ := by
      have t := V.starProjection_inner_eq_zero e _ (Submodule.subset_span (Set.mem_range_self i))
      rw [inner_sub_left,sub_eq_zero,← hv] at t
      simp only [z,e,sum_inner,real_inner_smul_left,EuclideanSpace.inner_single_left] at t ⊢
      simpa [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
        ← dist_eq_norm,hb _ _] using t
    simpa [↓← he,Real.dist_eq] using hH (b 0 j) z
  have hg : ∑ i, g i = 0 := by
    have H z : ∑ i, H i z = 0 := by simpa using hH z 0
    simp [g,c,←sum_div,←mul_sum,sum_comm,H]
  -- Floor sums of a single color are congruent, but the sums here differ by 10.
  let u (φ : Pt → ℝ) := ∑ i, ⌊φ i⌋
  have hdiv : 20 ∣ u f - u g := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 20).mp
    simp [u]; exact sum_congr rfl fun i _ => congrFun (e.injective ((hk 0).trans (hk i).symm)) i
  have b φ : (u φ:ℝ) ≤ (∑ i, φ i) ∧ (∑ i, φ i) ≤ (u φ:ℝ) + 9 := by
    simp [u]
    exact ⟨sum_le_sum fun _ _ => Int.floor_le _, by
      simpa [sum_add_distrib] using sum_le_sum (s:=univ) fun i _ => (Int.lt_floor_add_one (φ i)).le⟩
  have : 0 < u f - u g ∧ u f - u g < 20 := by
    rify; grind
  omega


theorem radian_not_ramsey :
    ¬ Ramsey (radianConfig θ) := (radian_configuration θ ht).2.2

omit ht
variable (hinj : Function.Injective (radianConfig θ))
include hinj

theorem radian_ramsey_iff_tan :
    Ramsey (radianConfig θ) ↔ Alg tanHalf := by
  refine ⟨not_imp_not.mp (radian_not_ramsey θ), fun ht => ?_⟩
  have hp : Function.Injective (fun k : Pt => ω ^ k.val) := by
    simpa [Function.Injective] using hinj
  exact (Rows.unequal hp ((half θ).mpr ht) (norm_exp_ofReal_mul_I θ) rfl).ramsey
    hp (by simp [congruent_iff_dist_eq])

theorem radian_ramsey_iff :
    Ramsey (radianConfig θ) ↔ algCoords :=
  (radian_ramsey_iff_tan θ hinj).trans ((half θ).symm.trans (trig θ))

end OAI.EuclideanRamsey.Radian

/-! # Theorem D in Mathlib vocabulary

The notation expands to just Mathlib definitions. -/

namespace RadianRamsey
open OAI.EuclideanRamsey Radian

set_option quotPrecheck false in
local notation "copies " a:max => (dsimp% only [Space] CopiesWith _root_.Congruent a)

lemma bridge : Ramsey (radianConfig θ) ↔ copies (radianConfig θ) := by
  simp [Ramsey,OAI.EuclideanRamsey.Congruent,congruent_iff_dist_eq,eq_comm]

include ht in
theorem radian_configuration_mathlib :
    let a : Fin 9 → Eucl 2 := points
    Function.Injective a ∧ (∀ k, a k ∈ Metric.sphere (0 : Eucl 2) 1) ∧
      ¬ copies a := by
  simpa [bridge] using! radian_configuration θ ht

theorem radian_ramsey_iff_mathlib :
    let a : Fin 9 → Eucl 2 := points
    Function.Injective a → (copies a ↔ algCoords) := by
  simpa [bridge] using! radian_ramsey_iff θ

theorem radian_ramsey_iff_tan_mathlib :
    let a : Fin 9 → Eucl 2 := points
    Function.Injective a → (copies a ↔ Alg tanHalf) := by
  simpa [bridge] using! radian_ramsey_iff_tan θ
