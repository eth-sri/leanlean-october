module

public import OAI.NumberTheory.DirichletL.PrimeRows.NormFiberExtraction

@[expose] public noncomputable section

namespace OAI
open MulChar AddChar Filter Asymptotics MeasureTheory
open scoped Topology
open Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open scoped ContDiff

namespace ActualEisensteinCubic

section
open scoped ComplexConjugate

theorem canonicalSextic_conj_as_row_label
    (P : Ideal O) [P.IsMaximal] (hgood : lambda ∉ P) (e : O) :
    star (canonicalSextic P hgood <| Ideal.Quotient.mk P e) =
      canonicalSextic P hgood (Ideal.Quotient.mk P e) *
        (canonicalSextic P hgood <| Ideal.Quotient.mk P e) ^ 4 := by
  let χ := canonicalSextic P hgood
  let x := Ideal.Quotient.mk P e
  have hconj : star (χ x) = (χ x)⁻¹ := by
    by_cases hx : IsUnit x
    · let u := hx.unit
      exact (canonicalSextic_inverse_eq_conj_on_units P hgood u).symm
    · simp_all
  rw [hconj]
  by_cases hx : IsUnit x
  · have h6 : (χ x) ^ 6 = 1 := by
      rw [← MulChar.pow_apply' χ (by decide : 6 ≠ 0),
        canonicalSextic_pow_six P hgood]
      exact MulChar.one_apply hx
    grind
  · have hzero := MulChar.map_nonunit χ hx
    grind

variable {ι : Type*} (P : ι → Ideal O) [∀ i, P i |>.IsMaximal] (hgood : ∀ i, lambda ∉ P i)
  (S : Finset ι)

theorem finiteSquarefreeRow_mul (a b : O) :
    finiteSquarefreeRow P hgood S (a * b) =
      finiteSquarefreeRow P hgood S a * finiteSquarefreeRow P hgood S b := by
  classical
  simp only [finiteSquarefreeRow, map_mul, Finset.prod_mul_distrib]

theorem finiteSquarefreeRow_conj_as_row_label (e : O) :
    star (finiteSquarefreeRow P hgood S e) =
      finiteSquarefreeRow P hgood S e *
        finiteSquarefreeRow P hgood S e ^ 4 := by
  classical
  simp only [finiteSquarefreeRow, star_prod]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  apply canonicalSextic_conj_as_row_label

theorem finiteSquarefreeRow_second_child (d e k J C v : O) :
    star (finiteSquarefreeRow P hgood S e) *
      finiteSquarefreeRow P hgood S d *
      finiteSquarefreeRow P hgood S k *
      (finiteSquarefreeRow P hgood S <| J * C) ^ 4 *
      (finiteSquarefreeRow P hgood S v) ^ 4 =
    finiteSquarefreeRow P hgood S (d * e * k) *
      (finiteSquarefreeRow P hgood S <| J * C * e * v) ^ 4 := by
  rw [finiteSquarefreeRow_conj_as_row_label P hgood S e]
  simp only [finiteSquarefreeRow_mul]
  ring

end

variable {ι : Type*}

section
variable (P : ι → Ideal O)

noncomputable def rowCoprimeMask (S : Finset ι) (u : O) : ℂ := by
  classical
  exact if ∃ i ∈ S, u ∈ P i then 0 else 1

theorem finiteSquarefreeRow_self_pair [∀ i, P i |>.IsMaximal]
    (hgood : ∀ i, (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1 ∉ P i)
    (S : Finset ι) (u : O) :
    star (finiteSquarefreeRow P hgood S u) * finiteSquarefreeRow P hgood S u =
      rowCoprimeMask P S u := by
  classical
  unfold finiteSquarefreeRow rowCoprimeMask
  rw [star_prod, ← Finset.prod_mul_distrib]
  by_cases h : ∃ i ∈ S, u ∈ P i
  · rw [ite_eq_left h]
    obtain ⟨i, hi, hui⟩ := h
    apply Finset.prod_eq_zero hi
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hui, MulChar.map_zero]
    simp
  · rw [ite_eq_right h]
    apply Finset.prod_eq_one
    intro i hi
    rw [MulChar.star_apply', ← MulChar.mul_apply, inv_mul_cancel]
    apply MulChar.one_apply
    exact isUnit_iff_ne_zero.mpr fun hui => h ⟨i, hi, Ideal.Quotient.eq_zero_iff_mem.mp hui⟩

end

variable [DecidableEq ι]

theorem finiteSquarefreeRow_pair_kernel (P : ι → Ideal O) [∀ i, P i |>.IsMaximal]
    (hgood : ∀ i, (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1 ∉ P i)
    (S T : Finset ι) (u : O) :
    star (finiteSquarefreeRow P hgood S u) * finiteSquarefreeRow P hgood T u =
      rowCoprimeMask P (S ∩ T) u *
        star (finiteSquarefreeRow P hgood (S \ T) u) *
        finiteSquarefreeRow P hgood (T \ S) u := by
  have hsplit (A B : Finset ι) :
      finiteSquarefreeRow P hgood A u =
        finiteSquarefreeRow P hgood (A ∩ B) u *
        finiteSquarefreeRow P hgood (A \ B) u := Finset.prod_inter_mul_prod_sdiff A B _ |>.symm
  rw [hsplit S T, hsplit T S, Finset.inter_comm T S, star_mul]
  trans star (finiteSquarefreeRow P hgood (S ∩ T) u) *
          finiteSquarefreeRow P hgood (S ∩ T) u *
        star (finiteSquarefreeRow P hgood (S \ T) u) *
        finiteSquarefreeRow P hgood (T \ S) u
  · ring
  · rw [finiteSquarefreeRow_self_pair]

private theorem mask_powerset (S : Finset ι) (p : ι → Prop) [DecidablePred p] :
    (if ∃ i ∈ S, p i then (0 : ℂ) else 1) =
      ∑ E ∈ S.powerset, (-1 : ℂ) ^ E.card *
        if ∀ i ∈ E, p i then 1 else 0 := by
  have hprod : (if ∃ i ∈ S, p i then (0 : ℂ) else 1) =
      ∏ i ∈ S, (1 - if p i then (1 : ℂ) else 0) := by
    by_cases h : ∃ i ∈ S, p i
    · rw [ite_eq_left h]
      obtain ⟨i, hi, hp⟩ := h
      symm
      apply Finset.prod_eq_zero hi
      simp [hp]
    · simp_all
  rw [hprod, Finset.prod_sub]
  apply Finset.sum_congr rfl
  intro E hE
  simp only [Finset.prod_const_one, mul_one]
  congr 1
  by_cases h : ∀ i ∈ E, p i
  · simp_all
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hp⟩ := h
    apply Finset.prod_eq_zero hi
    simp [hp]

variable (P : ι → Ideal O)

theorem rowCoprimeMask_subsets (S : Finset ι) (u : O) :
    rowCoprimeMask P S u =
      ∑ E ∈ S.powerset, (-1 : ℂ) ^ E.card *
        if ∀ i ∈ E, u ∈ P i then 1 else 0 := by
  classical
  apply mask_powerset

variable [∀ i, P i |>.IsMaximal] (hprime : ∀ i, Prime <| P i) (hinj : Function.Injective P)
  (S : Finset ι)
include hinj

include hprime in
theorem prime_product_moebius :
    (UniqueFactorizationMonoid.moebius <| ∏ i ∈ S, P i : ℂ) =
      (-1 : ℂ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, UniqueFactorizationMonoid.moebius_one, Int.cast_one, Finset.card_empty, pow_zero]
  | @insert i S hi ih =>
    have hcop : IsCoprime (P i) <| ∏ j ∈ S, P j := by
      apply IsCoprime.prod_right
      intro j hj
      apply Ideal.isCoprime_of_isMaximal
      exact hinj.ne <| by grind
    rw [Finset.prod_insert hi, hcop.isRelPrime.moebius_mul,
      hprime i |>.irreducible.moebius_eq, Int.cast_mul, Int.cast_neg,
      Int.cast_one, ih, Finset.card_insert_of_notMem hi, pow_succ]
    ring

theorem mem_prime_product_iff (u : O) :
    u ∈ (∏ i ∈ S, P i) ↔ ∀ i ∈ S, u ∈ P i := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp
  · intro i hi j hj hij
    exact Ideal.isCoprime_of_isMaximal <| hinj.ne hij

end ActualEisensteinCubic

namespace EisensteinSchwartzPoisson
open LineDeriv
open scoped RealInnerProductSpace

abbrev LogPlane := WithLp 2 (ℝ × ℝ)

theorem fourier_prod_eq_iterated (f : LogPlane → ℂ) (hf : Integrable f) (ξ η : ℝ) :
    𝓕 f (WithLp.toLp 2 (ξ, η)) =
      𝓕 (fun x : ℝ => 𝓕 (fun y : ℝ => f <| WithLp.toLp 2 (x, y)) η) ξ := by
  let w := WithLp.toLp 2 (ξ, η)
  let G := fun z => Real.fourierChar (-⟪z, w⟫) • f z
  have hG := Real.fourierIntegral_convergent_iff w |>.mpr hf
  calc
    _ = _ := rfl
    _ = _ :=
      WithLp.volume_preserving_toLp ℝ ℝ |>.integral_comp
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding G |>.symm
    _ = _ := integral_prod _ <| WithLp.volume_preserving_toLp ℝ ℝ |>.integrable_comp_of_integrable hG
    _ = _ := by
      simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          simp only [G, w, WithLp.prod_inner_apply,
            neg_add, Real.fourierChar.map_add_eq_mul, Circle.smul_def, smul_eq_mul,
            Circle.coe_mul, mul_assoc]

def complexPoint (x y : ℝ) : ℂ := ⟨x, y⟩

theorem complexPoint_eq (x y : ℝ) : complexPoint x y = (x : ℂ) + Complex.I * (y : ℂ) := by
  apply Complex.ext <;> simp [complexPoint]

def planeComplexIso : LogPlane ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv := WithLp.linearEquiv 2 ℝ (ℝ × ℝ) |>.trans
    Complex.equivRealProdCLM.toLinearEquiv.symm
  norm_map' z := by
    apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖complexPoint (WithLp.ofLp z).1 (WithLp.ofLp z).2‖ ^ 2 =
      ‖WithLp.ofLp z |>.1‖ ^ 2 + ‖WithLp.ofLp z |>.2‖ ^ 2
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, complexPoint, Real.norm_eq_abs,  sq]

@[simp] theorem planeComplexIso_apply (x y : ℝ) :
    planeComplexIso (WithLp.toLp 2 (x, y)) = complexPoint x y := rfl

theorem horizontal_isometry (η : ℝ) : Isometry (complexPoint · η) := by
  apply Isometry.of_dist_eq
  intro x y
  simp only [dist_eq_norm, show complexPoint x η - complexPoint y η = ((x - y : ℝ) : ℂ) by
    apply Complex.ext <;> simp [complexPoint], Complex.norm_real]

theorem horizontal_temperate (η : ℝ) :
    (complexPoint · η).HasTemperateGrowth := by
  have heq : (complexPoint · η) =
      (Complex.ofRealCLM · + Complex.I * (η : ℂ)) := by
    funext x
    exact complexPoint_eq x η
  rw [heq]
  fun_prop

section
variable (f : SchwartzMap ℂ ℂ)

def horizontalSlice (η : ℝ) : 𝒮ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (horizontal_temperate η)
    (horizontal_isometry η).antilipschitzWith f

section
variable (η x : ℝ)

@[simp] theorem horizontalSlice_apply :
    horizontalSlice f η x = f (complexPoint x η) := rfl

def partialFourier : ℂ :=
  𝓕 (fun y : ℝ => f <| complexPoint x y) η

theorem partialFourier_eq_integral :
    partialFourier f η x =
      ∫ y : ℝ, Real.fourierChar (-inner ℝ y η) • f (complexPoint x y) := rfl

end

def verticalMajorant (y : ℝ) : ℝ :=
  (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f) * (1 + y ^ 2)⁻¹

theorem verticalMajorant_integrable : Integrable <| verticalMajorant f :=
  integrable_inv_one_add_sq.const_mul _

theorem norm_le_verticalMajorant (x y : ℝ) :
    ‖f <| complexPoint x y‖ ≤ verticalMajorant f y := by
  have h0 := SchwartzMap.norm_le_seminorm ℝ f <| complexPoint x y
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 2 <| complexPoint x y
  have hy : y ^ 2 ≤ ‖complexPoint x y‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, complexPoint]
    nlinarith [sq_nonneg x]
  have hym := mul_le_mul_of_nonneg_right hy <| norm_nonneg <| f <| complexPoint x y
  have hden : 0 < 1 + y ^ 2 := by positivity
  rw [verticalMajorant, ← div_eq_mul_inv]
  apply le_div_iff₀ hden |>.mpr
  nlinarith

theorem partialFourier_continuous (η : ℝ) :
    Continuous <| partialFourier f η := by
  change Continuous fun x => ∫ y : ℝ,
    Real.fourierChar (-inner ℝ y η) • f (complexPoint x y)
  apply continuous_of_dominated
    (bound := verticalMajorant f)
  · intro x
    exact (by fun_prop : Continuous (fun y => Real.fourierChar <| -inner ℝ y η)).smul
      (f.continuous.comp <| Complex.equivRealProdCLM.symm.continuous.comp <| continuous_const.prodMk continuous_id) |>.aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun y => by
      simpa using norm_le_verticalMajorant f x y
  · exact verticalMajorant_integrable f
  · exact Eventually.of_forall fun y => by
      exact continuous_const.smul <| f.continuous.comp (horizontal_isometry y).continuous

theorem partialFourier_integrable (η : ℝ) :
    Integrable <| partialFourier f η := by
  let G := fun z => Real.fourierChar (-inner ℝ z.im η) • f z
  have hGp :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable <| f.integrable.norm.mono'
      (by fun_prop : Continuous G).aestronglyMeasurable
      <| Eventually.of_forall fun z => by
        simp only [G, Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
        exact le_rfl
  change Integrable fun x => ∫ y : ℝ,
    Real.fourierChar (-inner ℝ y η) • f (complexPoint x y)
  exact hGp.integral_prod_left

theorem fourier_partialFourier (ξ η : ℝ) :
    𝓕 (partialFourier f η) ξ = 𝓕 (f : ℂ → ℂ) (complexPoint ξ η) := by
  let fp :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ planeComplexIso.toContinuousLinearEquiv f
  have hprod := fourier_prod_eq_iterated (fp : LogPlane → ℂ) fp.integrable ξ η
  have hcoe : (fp : LogPlane → ℂ) = (f : ℂ → ℂ) ∘ planeComplexIso := rfl
  rw [hcoe, Real.fourier_comp_linearIsometry] at hprod
  change 𝓕 (fun x => 𝓕 (fun y => f <| complexPoint x y) η) ξ = _
  exact hprod.symm

def partialFourierSchwartz (η : ℝ) : 𝒮ℂ :=
  𝓕⁻ <| horizontalSlice (𝓕 f) η

theorem partialFourierSchwartz_apply (η x : ℝ) :
    partialFourierSchwartz f η x = partialFourier f η x := by
  have heq : 𝓕 (partialFourier f η) =
      (horizontalSlice (𝓕 f) η : ℝ → ℂ) := by
    funext ξ
    rw [fourier_partialFourier, horizontalSlice_apply]
    exact (congrFun (SchwartzMap.fourier_coe f) (complexPoint ξ η)).symm
  have hi : Integrable <| 𝓕 <| partialFourier f η := by
    rw [heq]
    exact (horizontalSlice (𝓕 f) η).integrable
  change (𝓕⁻ <| horizontalSlice (𝓕 f) η) x = _
  rw [congrFun (SchwartzMap.fourierInv_coe <| horizontalSlice (𝓕 f) η) x, ← heq]
  exact (partialFourier_integrable f η).fourierInv_fourier_eq hi
    (partialFourier_continuous f η).continuousAt

theorem partialFourierSchwartz_coe (η : ℝ) :
    (partialFourierSchwartz f η : ℝ → ℂ) = partialFourier f η :=
  funext <| partialFourierSchwartz_apply f η

end

theorem horizontal_hasFDerivAt (η x : ℝ) :
    HasFDerivAt (complexPoint · η) Complex.ofRealCLM x := by
  have heq : (complexPoint · η) =
      (Complex.ofRealCLM · + Complex.I * (η : ℂ)) := by
    funext y
    exact complexPoint_eq y η
  rw [heq]
  exact Complex.ofRealCLM.hasFDerivAt.add_const _

section
variable (F : SchwartzMap ℂ ℂ) (η : ℝ)

theorem horizontalSlice_lineDerivOp :
    ∂_{(1 : ℝ)} (horizontalSlice F η) = horizontalSlice (∂_{(1 : ℂ)} F) η := by
  apply SchwartzMap.ext
  intro x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, horizontalSlice_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp := F.hasFDerivAt (complexPoint x η) |>.comp x <| horizontal_hasFDerivAt η x
  change fderiv ℝ ((F : ℂ → ℂ) ∘ (complexPoint · η)) x (1 : ℝ) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_one]

theorem horizontalSlice_lineDerivOp_twice :
    ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} <| horizontalSlice F η) =
      horizontalSlice (∂_{(1 : ℂ)} <| ∂_{(1 : ℂ)} F) η := by
  rw [horizontalSlice_lineDerivOp, horizontalSlice_lineDerivOp]

end

theorem summable_int_cauchy_weight :
    Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
  classical
  have hp : Summable fun n : ℤ => 1 / (n : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr <| by norm_num
  rw [← Finset.summable_compl_iff (s := ({0} : Finset ℤ))]
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (hp.subtype (· ∉ ({0} : Finset ℤ)))
  intro n
  have hn : n.val ≠ 0 := by simpa only [Finset.mem_singleton] using n.property
  have hnr : (n.val : ℝ) ≠ 0 := by exact_mod_cast hn
  change (1 + (n.val : ℝ) ^ 2)⁻¹ ≤ 1 / (n.val : ℝ) ^ 2
  simpa only [one_div] using
    one_div_le_one_div_of_le (sq_pos_of_ne_zero hnr) <| show (n.val : ℝ) ^ 2 ≤ 1 + (n.val : ℝ) ^ 2 by linarith

theorem summable_int_cauchy_product :
    Summable fun p : ℤ × ℤ =>
      (1 + (p.1 : ℝ) ^ 2)⁻¹ * (1 + (p.2 : ℝ) ^ 2)⁻¹ :=
  summable_int_cauchy_weight.mul_of_nonneg summable_int_cauchy_weight
    (fun _ => by positivity) fun _ => by positivity

theorem summable_norm_of_cauchy_product (F : ℤ × ℤ → ℂ) (C : ℝ)
    (hF : ∀ p, ‖F p‖ ≤ C *
      ((1 + (p.1 : ℝ) ^ 2)⁻¹ * (1 + (p.2 : ℝ) ^ 2)⁻¹)) :
    Summable (‖F ·‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF
    <| summable_int_cauchy_product.mul_left C

section
variable (F : SchwartzMap ℂ ℂ)

def planeDecayConstant : ℝ :=
  SchwartzMap.seminorm ℝ 0 0 F + SchwartzMap.seminorm ℝ 2 0 F +
    SchwartzMap.seminorm ℝ 4 0 F

theorem plane_schwartz_product_decay (ξ η : ℝ) :
    (1 + ξ ^ 2) * (1 + η ^ 2) * ‖F <| complexPoint ξ η‖ ≤
      planeDecayConstant F := by
  let z := complexPoint ξ η
  have hz : ‖z‖ ^ 2 = ξ ^ 2 + η ^ 2 := by
    rw [Complex.sq_norm]
    simp [z, Complex.normSq_apply, complexPoint, sq]
  have h0 := SchwartzMap.norm_le_seminorm ℝ F z
  have h2 := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 2 z
  have h4 := SchwartzMap.norm_pow_mul_le_seminorm ℝ F 4 z
  have hz4 : ‖z‖ ^ 4 = (ξ ^ 2 + η ^ 2) ^ 2 := Eq.trans (by ring)
      (congrArg (· ^ 2) hz)
  have hxy : ξ ^ 2 * η ^ 2 ≤ ‖z‖ ^ 4 := by
    rw [hz4]
    nlinarith [sq_nonneg (ξ ^ 2), sq_nonneg (η ^ 2),
      mul_nonneg (sq_nonneg ξ) (sq_nonneg η)]
  have hm := mul_le_mul_of_nonneg_right hxy <| norm_nonneg <| F z
  rw [hz] at h2
  unfold planeDecayConstant
  nlinarith

theorem norm_horizontalSlice_le (η ξ : ℝ) :
    ‖horizontalSlice F η ξ‖ ≤
      planeDecayConstant F / (1 + η ^ 2) * (1 + ξ ^ 2)⁻¹ := by
  rw [horizontalSlice_apply, ← div_eq_mul_inv, div_div]
  apply le_div_iff₀ (by positivity : 0 < (1 + η ^ 2) * (1 + ξ ^ 2)) |>.mpr
  nlinarith [plane_schwartz_product_decay F ξ η]

theorem norm_inverse_horizontalSlice_le (η x : ℝ) :
    ‖(𝓕⁻ <| horizontalSlice F η) x‖ ≤
      (planeDecayConstant F / (1 + η ^ 2)) * Real.pi := by
  rw [congrFun (SchwartzMap.fourierInv_coe <| horizontalSlice F η) x,
    Real.fourierInv_eq]
  have h := norm_integral_le_of_norm_le
    (f := fun ξ : ℝ => Real.fourierChar (inner ℝ ξ x) • horizontalSlice F η ξ) (integrable_inv_one_add_sq.const_mul _) <| Eventually.of_forall fun ξ => by
    simpa using norm_horizontalSlice_le F η ξ
  simpa only [integral_const_mul, integral_univ_inv_one_add_sq] using h

end

section
variable (g : 𝒮ℂ) (x : ℝ)

theorem norm_inverse_lineDeriv :
    ‖(𝓕⁻ <| ∂_{(1 : ℝ)} g) x‖ =
      (2 * Real.pi) * |x| * ‖(𝓕⁻ g) x‖ := by
  have ht : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
  have hc : ‖(-(2 * Real.pi * Complex.I) : ℂ)‖ = 2 * Real.pi := by
    simp [ Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [SchwartzMap.fourierInv_lineDerivOp_eq]
  simp only [_root_.smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
    norm_smul, hc]
  simp [RCLike.inner_apply, Real.norm_eq_abs, mul_assoc]

theorem sq_mul_norm_inverse_le_second :
    x ^ 2 * ‖(𝓕⁻ g) x‖ ≤ ‖(𝓕⁻ <| ∂_{(1 : ℝ)} <| ∂_{(1 : ℝ)} g) x‖ := by
  rw [norm_inverse_lineDeriv, norm_inverse_lineDeriv]
  have hp : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  calc
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg x) hp) <| norm_nonneg _
    _ = ((2 * Real.pi) ^ 2 * |x| ^ 2) * ‖(𝓕⁻ g) x‖ := by rw [sq_abs]
    _ = _ := by ring

end

theorem inverse_horizontalSlice_product_decay (F : SchwartzMap ℂ ℂ) (η x : ℝ) :
    ((1 + x ^ 2) * (1 + η ^ 2)) * ‖(𝓕⁻ <| horizontalSlice F η) x‖ ≤
      Real.pi * (planeDecayConstant F +
        planeDecayConstant (∂_{(1 : ℂ)} <| ∂_{(1 : ℂ)} F)) := by
  have h0 := norm_inverse_horizontalSlice_le F η x
  have h2a := sq_mul_norm_inverse_le_second (horizontalSlice F η) x
  rw [horizontalSlice_lineDerivOp_twice] at h2a
  have h2 := h2a.trans
    <| norm_inverse_horizontalSlice_le (∂_{(1 : ℂ)} <| ∂_{(1 : ℂ)} F) η x
  have hden : 0 < 1 + η ^ 2 := by positivity
  have h0' : ‖(𝓕⁻ <| horizontalSlice F η) x‖ * (1 + η ^ 2) ≤
      planeDecayConstant F * Real.pi := by
    apply (le_div_iff₀ hden).mp
    simpa only [div_mul_eq_mul_div] using h0
  have h2' : (x ^ 2 * ‖(𝓕⁻ <| horizontalSlice F η) x‖) * (1 + η ^ 2) ≤
      planeDecayConstant (∂_{(1 : ℂ)} <| ∂_{(1 : ℂ)} F) * Real.pi := by
    apply (le_div_iff₀ hden).mp
    simpa only [div_mul_eq_mul_div] using h2
  nlinarith

section
variable (f : SchwartzMap ℂ ℂ)

def partialFourierDecayConstant : ℝ :=
  Real.pi * (planeDecayConstant (𝓕 f) +
    planeDecayConstant (∂_{(1 : ℂ)} <| ∂_{(1 : ℂ)} <| 𝓕 f))

theorem partialFourier_product_decay (η x : ℝ) :
    (1 + x ^ 2) * (1 + η ^ 2) * ‖partialFourier f η x‖ ≤
      partialFourierDecayConstant f := by
  rw [← partialFourierSchwartz_apply]
  apply inverse_horizontalSlice_product_decay

theorem norm_partialFourier_le (η x : ℝ) :
    ‖partialFourier f η x‖ ≤
      partialFourierDecayConstant f * ((1 + x ^ 2)⁻¹ * (1 + η ^ 2)⁻¹) := by
  rw [← mul_inv, ← div_eq_mul_inv]
  apply le_div_iff₀ (by positivity : 0 < (1 + x ^ 2) * (1 + η ^ 2)) |>.mpr
  nlinarith [partialFourier_product_decay f η x]

theorem partialFourier_gaussian_summable_norm :
    Summable fun p : ℤ × ℤ =>
      ‖partialFourier f (p.2 : ℝ) (p.1 : ℝ)‖ := by
  apply summable_norm_of_cauchy_product
    (fun p => partialFourier f (p.2 : ℝ) (p.1 : ℝ))
    <| partialFourierDecayConstant f
  intro p
  apply norm_partialFourier_le

theorem partialFourier_gaussian_summable :
    Summable fun p : ℤ × ℤ => partialFourier f (p.2 : ℝ) (p.1 : ℝ) :=
  partialFourier_gaussian_summable_norm f |>.of_norm

end

section
variable (f : 𝓢(ℂ, ℂ))

theorem plane_lattice_summable_norm :
    Summable fun p : ℤ × ℤ => ‖f <| complexPoint (p.1 : ℝ) (p.2 : ℝ)‖ := by
  apply summable_norm_of_cauchy_product _ <| planeDecayConstant f
  intro p
  rw [← mul_inv, ← div_eq_mul_inv]
  apply le_div_iff₀ (by positivity :
    0 < (1 + (p.1 : ℝ) ^ 2) * (1 + (p.2 : ℝ) ^ 2)) |>.mpr
  nlinarith [plane_schwartz_product_decay f (p.1 : ℝ) (p.2 : ℝ)]

theorem plane_lattice_summable :
    Summable fun p : ℤ × ℤ => f <| complexPoint (p.1 : ℝ) (p.2 : ℝ) :=
  plane_lattice_summable_norm f |>.of_norm

end

theorem vertical_isometry (x : ℝ) : Isometry <| complexPoint x := by
  apply Isometry.of_dist_eq
  intro y z
  simp only [dist_eq_norm, show complexPoint x y - complexPoint x z =
      Complex.I * ((y - z : ℝ) : ℂ) by
    apply Complex.ext <;> simp [complexPoint], norm_mul, Complex.norm_I, one_mul, Complex.norm_real]

theorem vertical_temperate (x : ℝ) :
    complexPoint x |>.HasTemperateGrowth := by
  have heq : complexPoint x =
      ((x : ℂ) + Complex.I * Complex.ofRealCLM ·) := by
    funext y
    exact complexPoint_eq x y
  rw [heq]
  fun_prop

def verticalSlice (f : 𝓢(ℂ, ℂ)) (x : ℝ) : 𝒮ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (vertical_temperate x)
    (vertical_isometry x).antilipschitzWith f

theorem schwartz_poisson_zero (g : 𝒮ℂ) :
    (∑' n : ℤ, g (n : ℝ)) = ∑' n : ℤ, 𝓕 (g : ℝ → ℂ) (n : ℝ) := by
  simpa [fourier_eval_zero, SchwartzMap.fourier_coe] using g.tsum_eq_tsum_fourier 0

section
variable (f : 𝓢(ℂ, ℂ))

theorem vertical_poisson (x : ℝ) :
    (∑' n : ℤ, f (complexPoint x (n : ℝ))) =
      ∑' n : ℤ, partialFourier f (n : ℝ) x := schwartz_poisson_zero <| verticalSlice f x

private theorem horizontal_poisson (n : ℤ) :
    (∑' m : ℤ, partialFourier f (n : ℝ) (m : ℝ)) =
      ∑' k : ℤ, 𝓕 f (complexPoint (k : ℝ) (n : ℝ)) := by
  simpa only [partialFourierSchwartz_apply, partialFourierSchwartz_coe,
    fourier_partialFourier, SchwartzMap.fourier_coe] using (schwartz_poisson_zero <| partialFourierSchwartz f n)

end

private theorem iterated_poisson_pair_sum
    (f g h : ℤ → ℤ → ℂ)
    (hf : Summable <| Function.uncurry f)
    (hg : Summable <| Function.uncurry g)
    (hh : Summable <| Function.uncurry h)
    (hvertical : ∀ m, (∑' n, f m n) = ∑' n, h m n)
    (hhorizontal : ∀ n, (∑' m, h m n) = ∑' m, g m n) :
    (∑' p : ℤ × ℤ, f p.1 p.2) = ∑' p : ℤ × ℤ, g p.1 p.2 := Eq.trans (Eq.trans hf.tsum_prod <| Eq.trans (tsum_congr hvertical) hh.tsum_comm.symm) <| Eq.trans (tsum_congr hhorizontal) <| Eq.trans hg.tsum_comm hg.tsum_prod.symm

theorem integer_pair_poisson (f : 𝓢(ℂ, ℂ)) :
    (∑' p : ℤ × ℤ, f (complexPoint (p.1 : ℝ) (p.2 : ℝ))) =
      ∑' p : ℤ × ℤ, 𝓕 f (complexPoint (p.1 : ℝ) (p.2 : ℝ)) := iterated_poisson_pair_sum
    (fun m n => f <| complexPoint (m : ℝ) (n : ℝ))
    (fun m n : ℤ => (𝓕 f : 𝓢(ℂ, ℂ)) <| complexPoint (m : ℝ) (n : ℝ))
    (fun m n => partialFourier f (n : ℝ) (m : ℝ))
    (plane_lattice_summable f) (plane_lattice_summable <| 𝓕 f)
    (partialFourier_gaussian_summable f)
    (vertical_poisson f ·) <| horizontal_poisson f

end EisensteinSchwartzPoisson

end OAI
