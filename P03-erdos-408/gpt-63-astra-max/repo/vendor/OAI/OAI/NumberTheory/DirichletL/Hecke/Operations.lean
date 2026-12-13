module

public import OAI.NumberTheory.DirichletL.LatticeSummability
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
public import OAI.NumberTheory.DirichletL.ContinuationShiftedGaussian
public import OAI.NumberTheory.DirichletL.ResidueCharacter

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeTheta
open Set MeasureTheory
open scoped Topology
open EisensteinTheta

theorem locallyIntegrableOn_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) (Ioi 0)) :
    LocallyIntegrableOn (∑ i ∈ s, f i) <| Ioi 0 := Finset.sum_induction f (LocallyIntegrableOn · <| Ioi 0)
    (fun _ _ => LocallyIntegrableOn.add) (locallyIntegrableOn_const 0) hf

def finitePair {ι : Type*} [Fintype ι] (P : ι → WeakFEPair ℂ)
    (hk : ∀ i, (P i).k = 1) (w : ι → ℂ) : WeakFEPair ℂ where
  f := ∑ i, w i • (P i).f
  g := ∑ i, (w i * (P i).ε) • (P i).g
  k := 1
  ε := 1
  f₀ := ∑ i, w i * (P i).f₀
  g₀ := ∑ i, w i * (P i).ε * (P i).g₀
  hf_int := locallyIntegrableOn_sum Finset.univ _
    fun i _ => P i |>.hf_int.smul <| w i
  hg_int := locallyIntegrableOn_sum Finset.univ _
    fun i _ => P i |>.hg_int.smul <| w i * (P i).ε
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [P i |>.h_feq x hx, hk i]
    simp only [smul_eq_mul]
    ring
  hf_top r := by
    have h := Asymptotics.IsBigO.fun_sum (s := Finset.univ)
      fun i _ => P i |>.hf_top r |>.const_mul_left <| w i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      mul_sub] using h
  hg_top r := by
    have h := Asymptotics.IsBigO.fun_sum (s := Finset.univ)
      fun i _ => P i |>.hg_top r |>.const_mul_left <| w i * (P i).ε
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      mul_sub] using h

def regroup (N : ℕ) : ((ℤ × Fin N) × ℤ × Fin N) ≃ ((Fin N × Fin N) × ℤ × ℤ) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun p := ((p.2.1, p.1.1), (p.2.2, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def residueEquiv (N : ℕ) [NeZero N] : (ℤ × ℤ) ≃ ((Fin N × Fin N) × ℤ × ℤ) :=
  Equiv.prodCongr (Int.divModEquiv N) (Int.divModEquiv N) |>.trans <| regroup N

section
variable {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)

def periodicCoeff (n : ℤ × ℤ) : ℂ :=
  w (residueEquiv N n).1

def theta (t : ℝ) : ℂ :=
  ∑' n : ℤ × ℤ, periodicCoeff w n *
    (Real.exp <| -Real.pi * normForm n.1 n.2 * t : ℂ)

def pair : WeakFEPair ℂ :=
  finitePair (fun p : (Fin N × Fin N) × Fin 2 =>
    parityPair p.1.1 p.1.2 N (Nat.cast_pos.mpr <| NeZero.pos N) p.2)
    (fun _ => ThetaProduct.rectangularPair_k ..) fun p => w p.1

@[simp] theorem pair_k :
    (pair w).k = 1 := rfl

section
variable {t : ℝ} (ht : 0 < t)
include ht

theorem theta_hasSum :
    HasSum (fun n : ℤ × ℤ => periodicCoeff w n *
      (Real.exp <| -Real.pi * normForm n.1 n.2 * t : ℂ)) <| (pair w).f t := by
  let hN : 0 < (N : ℝ) := Nat.cast_pos.mpr <| NeZero.pos N
  let F : (Fin N × Fin N) × (ℤ × ℤ) → ℂ := fun p => w p.1 *
    (Real.exp <| -Real.pi * normForm (p.1.1 + (N : ℝ) * p.2.1)
      (p.1.2 + (N : ℝ) * p.2.2) * t : ℂ)
  have hinner (a : Fin N × Fin N) : HasSum (fun n : ℤ × ℤ => F (a,n))
      <| w a * ∑ e : Fin 2, (parityPair a.1 a.2 N hN e).f t :=
    (cosetTheta_hasSum a.1 a.2 N hN ht).mul_left <| w a
  have hF := ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨fun a => (hinner a).summable.norm, (hasSum_fintype _).summable⟩).of_norm
  have hid (p : (Fin N × Fin N) × (ℤ × ℤ)) :
      periodicCoeff w ((residueEquiv N).symm p) *
        (Real.exp <| -Real.pi * normForm (((residueEquiv N).symm p).1)
          (((residueEquiv N).symm p).2) * t : ℂ) = F p := by
    simp only [periodicCoeff, Equiv.apply_symm_apply]
    change w p.1 * (Real.exp <| -Real.pi * normForm
      ((p.2.1 * (N : ℤ) + p.1.1 : ℤ) : ℝ)
      ((p.2.2 * (N : ℤ) + p.1.2 : ℤ) : ℝ) * t : ℂ) = F p
    simp only [F, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    congr 4 ; ring_nf
  apply (residueEquiv N).symm.hasSum_iff.mp
  change HasSum (fun p => periodicCoeff w ((residueEquiv N).symm p) *
    (Real.exp <| -Real.pi * normForm (((residueEquiv N).symm p).1)
      (((residueEquiv N).symm p).2) * t : ℂ)) _
  simp_rw [hid]
  convert hF.hasSum using 1
  rw [hF.tsum_prod, tsum_fintype]
  simp_rw [(hinner _).tsum_eq]
  simp only [pair, finitePair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, Finset.mul_sum]

theorem theta_eq_pair : theta w t = (pair w).f t :=
  theta_hasSum w ht |>.tsum_eq

end

theorem pair_f₀ :
    (pair w).f₀ = w (0, 0) := by
  have hconst (a : Fin N × Fin N) :
      cosetConstant a.1 a.2 N (Nat.cast_pos.mpr <| NeZero.pos N) =
        if a = (0, 0) then 1 else 0 := by
    rw [cosetConstant_eq _ _ _ _ (by positivity) (by simp)
      (by positivity) <| by simp]
    simp only [show (a.1 : ℝ) = 0 ∧ (a.2 : ℝ) = 0 ↔ a = (0, 0) by
      simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_zero, Nat.cast_eq_zero]]
  change (∑ p : (Fin N × Fin N) × Fin 2,
    w p.1 * (parityPair p.1.1 p.1.2 N _ p.2).f₀) = _
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  change (∑ a : Fin N × Fin N, w a * cosetConstant a.1 a.2 N _) = _
  simp_rw [hconst]
  simp

end

def dualScalar (N : ℕ) : ℂ :=
  ((((N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (((3 * (N : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

variable {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)

theorem pair_g₀ :
    (pair w).g₀ = 2 * dualScalar N * ∑ a, w a := by
  simp only [pair, finitePair, parityPair, ThetaProduct.rectangularPair,
    ThetaProduct.product, ThetaProduct.scaledEvenPair, ThetaProduct.rescale,
    HurwitzZeta.hurwitzEvenFEPair, one_mul, mul_one]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum]
  simp only [← Finset.sum_mul, dualScalar]
  ring

theorem pair_g₀_eq_zero
    (hw : ∑ a, w a = 0) : (pair w).g₀ = 0 := by rw [pair_g₀, hw, mul_zero]

def completed : ℂ → ℂ := pair w |>.Λ

theorem completed_differentiableAt
    {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) : DifferentiableAt ℂ (completed w) s :=
  pair w |>.differentiableAt_Λ (Or.inl hs₀) <| Or.inl <| by simpa using hs₁

theorem pair_hasMellin {s : ℂ} (hs : 1 < s.re) :
    HasMellin ((pair w).f · - (pair w).f₀) s <| completed w s :=
  pair w |>.hasMellin <| by simpa using hs

def latticeL (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completed w s

theorem completed_differentiableAt_of_mean_zero (hw : ∑ a, w a = 0) {s : ℂ} (hs₀ : s ≠ 0) :
    DifferentiableAt ℂ (completed w) s :=
  pair w |>.differentiableAt_Λ (Or.inl hs₀) <| Or.inr <| pair_g₀_eq_zero w hw

theorem latticeL_differentiableAt
    {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ ∑ a, w a = 0) :
    DifferentiableAt ℂ (latticeL w) s := by
  have hΛ : DifferentiableAt ℂ (completed w) s := by
    rcases hs₁ with hs₁ | hw
    · exact completed_differentiableAt w hs₀ hs₁
    · exact completed_differentiableAt_of_mean_zero w hw hs₀
  exact (differentiable_id.const_cpow (Or.inl
    <| Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) |>.differentiableAt).mul
      (Complex.differentiable_one_div_Gamma s) |>.mul hΛ

def regularizedCompleted (s : ℂ) : ℂ :=
  (s - 1) * ((pair w).Λ₀ s - s⁻¹ * (pair w).f₀) + (pair w).g₀

section
variable {s : ℂ} (hs₀ : s ≠ 0)
include hs₀

theorem regularizedCompleted_differentiableAt :
    DifferentiableAt ℂ (regularizedCompleted w) s := (differentiableAt_id.sub_const 1 |>.mul
    (pair w |>.differentiable_Λ₀ s |>.sub
      <| differentiableAt_id.inv hs₀ |>.mul_const (pair w).f₀) |>.add_const (pair w).g₀)

theorem regularizedCompleted_eq (hs₁ : s ≠ 1) :
    regularizedCompleted w s = (s - 1) * completed w s := by
  unfold regularizedCompleted completed WeakFEPair.Λ
  simp only [pair_k, Complex.ofReal_one, show (pair w).ε = 1 from rfl,
    smul_eq_mul, one_div]
  field_simp <;> ring

end

def regularizedLatticeL (s : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * regularizedCompleted w s

variable {s : ℂ} (hs₀ : s ≠ 0)
include hs₀

theorem regularizedLatticeL_differentiableAt :
    DifferentiableAt ℂ (regularizedLatticeL w) s := (differentiable_id.const_cpow (Or.inl
    <| Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) |>.differentiableAt).mul
      (Complex.differentiable_one_div_Gamma s) |>.mul
        <| regularizedCompleted_differentiableAt w hs₀

theorem regularizedLatticeL_eq (hs₁ : s ≠ 1) :
    regularizedLatticeL w s = (s - 1) * latticeL w s := by
  unfold regularizedLatticeL latticeL
  rw [regularizedCompleted_eq w hs₀ hs₁]
  ring

end OAI.SevenEighths.HeckeTheta

namespace OAI.SevenEighths.HeckeFamily

abbrev K := CyclotomicField 3 ℚ
abbrev O := NumberField.RingOfIntegers K
instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ
def omega : O := IsCyclotomicExtension.zeta_spec 3 ℚ K |>.toInteger
def coordinateElement (x y : ℤ) : O := (x : O) + (y : O) * omega

structure Character where
  modulus : Ideal O
  modulus_ne_bot : modulus ≠ ⊥
  residue : MulChar (O ⧸ modulus) ℂ
  unit_trivial : ∀ u : Oˣ, residue (Ideal.Quotient.mk modulus (u : O)) = 1
  period : ℕ
  period_pos : 0 < period
  period_mem : (period : O) ∈ modulus

def Character.ofResidue (M : Ideal O) (hM : M ≠ ⊥)
    (χ : MulChar (O ⧸ M) ℂ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) : Character := by
  letI : Finite <| O ⧸ M := Ring.HasFiniteQuotients.finiteQuotient hM
  letI : Fintype <| O ⧸ M := Fintype.ofFinite _
  exact {
    modulus := M
    modulus_ne_bot := hM
    residue := χ
    unit_trivial := hu
    period := Fintype.card <| O ⧸ M
    period_pos := Fintype.card_pos
    period_mem := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      simpa only [map_natCast] using Nat.cast_card_eq_zero <| O ⧸ M }

instance (χ : Character) : NeZero χ.period := ⟨Nat.ne_of_gt χ.period_pos⟩

variable (χ : Character)

def elementCoeff (z : O) : ℂ := χ.residue <| Ideal.Quotient.mk χ.modulus z

def coefficients (a : Fin χ.period × Fin χ.period) : ℂ :=
  elementCoeff χ <| coordinateElement a.1 a.2

@[simp] theorem elementCoeff_one : elementCoeff χ 1 = 1 := by
  simp [elementCoeff]

theorem elementCoeff_mul (z w : O) :
    elementCoeff χ (z * w) = elementCoeff χ z * elementCoeff χ w := by
  simp [elementCoeff, map_mul]

theorem elementCoeff_unit_mul (u : Oˣ) (z : O) :
    elementCoeff χ ((u : O) * z) = elementCoeff χ z := by
  rw [elementCoeff_mul]
  have hu : elementCoeff χ (u : O) = 1 := χ.unit_trivial u
  rw [hu, one_mul]

theorem quotient_period :
    Ideal.Quotient.mk χ.modulus (χ.period : O) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr χ.period_mem

theorem elementCoeff_add_period_mul (z w : O) :
    elementCoeff χ (z + (χ.period : O) * w) = elementCoeff χ z := by
  simp [elementCoeff, map_add, map_mul, quotient_period χ]

theorem periodicCoeff_eq_elementCoeff (n : ℤ × ℤ) :
    HeckeTheta.periodicCoeff (coefficients χ) n =
      elementCoeff χ (coordinateElement n.1 n.2) := by
  obtain ⟨p, rfl⟩ := HeckeTheta.residueEquiv χ.period |>.symm.surjective n
  simp only [HeckeTheta.periodicCoeff, Equiv.apply_symm_apply, coefficients]
  change elementCoeff χ (coordinateElement p.1.1 p.1.2) =
    elementCoeff χ (coordinateElement (p.2.1 * (χ.period : ℤ) + p.1.1)
      <| p.2.2 * (χ.period : ℤ) + p.1.2)
  have heq : coordinateElement (p.2.1 * (χ.period : ℤ) + p.1.1)
      (p.2.2 * (χ.period : ℤ) + p.1.2) =
      coordinateElement p.1.1 p.1.2 + (χ.period : O) *
        ((p.2.1 : O) + (p.2.2 : O) * omega) := by
    unfold coordinateElement
    push_cast
    ring
  rw [heq, elementCoeff_add_period_mul]

def continuedLattice : ℂ → ℂ := HeckeTheta.latticeL <| coefficients χ

theorem continuedLattice_differentiableAt {s : ℂ}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ ∑ a, coefficients χ a = 0) :
    DifferentiableAt ℂ (continuedLattice χ) s :=
  HeckeTheta.latticeL_differentiableAt (coefficients χ) hs₀ hs₁

end OAI.SevenEighths.HeckeFamily

namespace OAI.SevenEighths.HeckeTheta
open EisensteinTheta LatticeSummability

section
variable {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)

@[simp] theorem periodicCoeff_zero :
    periodicCoeff w (0, 0) = w (0, 0) := rfl

theorem norm_periodicCoeff_le
    (n : ℤ × ℤ) : ‖periodicCoeff w n‖ ≤ ∑ a, ‖w a‖ := by
  exact Finset.single_le_sum (fun a _ => norm_nonneg <| w a) <| Finset.mem_univ _

end

private theorem normForm_coordinates_eq_zero (n : ℤ × ℤ) :
    normForm n.1 n.2 = 0 ↔ n = (0, 0) := by
  rw [normForm_eq_zero_iff]
  simp only [Int.cast_eq_zero, Prod.ext_iff]

variable {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)

theorem theta_sub_zero_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ × ℤ => if normForm n.1 n.2 = 0 then 0 else
      periodicCoeff w n * (Real.exp <| -Real.pi * normForm n.1 n.2 * t : ℂ))
      <| (pair w).f t - (pair w).f₀ := by
  have h := theta_hasSum w ht |>.sub <| hasSum_ite_eq (0, 0) <| w (0, 0)
  rw [pair_f₀]
  convert h using 1
  funext n
  simp only [normForm_coordinates_eq_zero]
  by_cases hn : n = (0, 0)
  · subst n
    simp [normForm]
  · simp [hn]

variable {s : ℂ} (hs : 1 < s.re)
include hs

theorem completed_hasSum :
    HasSum (fun n : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
      periodicCoeff w n / (normForm n.1 n.2 : ℂ) ^ s) <| completed w s := by
  have h := hasSum_mellin_pi_mul₀
    (a := periodicCoeff w) (p := fun n : ℤ × ℤ => normForm n.1 n.2)
    (F := fun t => (pair w).f t - (pair w).f₀)
    (fun _ => normForm_nonneg _ _) (by linarith : 0 < s.re)
    (fun _ ht => theta_sub_zero_hasSum w ht) <| summable_weighted_normForm (norm_periodicCoeff_le w) hs
  rwa [pair_hasMellin w hs |>.2] at h

theorem latticeL_hasSum :
    HasSum (fun n : ℤ × ℤ => periodicCoeff w n / (normForm n.1 n.2 : ℂ) ^ s)
      <| latticeL w s := by
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (by linarith : 0 < s.re)
  have hpow : (Real.pi : ℂ) ^ s ≠ 0 := fun h => Complex.ofReal_ne_zero.mpr Real.pi_ne_zero (Complex.cpow_eq_zero_iff _ _ |>.mp h).1
  have h := completed_hasSum w hs |>.mul_left <| (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹
  change HasSum _ <| (Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹ * completed w s
  convert h using 1
  funext n
  rw [Complex.cpow_neg]
  field_simp

end OAI.SevenEighths.HeckeTheta

namespace OAI

namespace SevenEighths.HeckeTheta
open EisensteinTheta

variable {N M : ℕ} [NeZero N] [NeZero M] (w : Fin N × Fin N → ℂ) (v : Fin M × Fin M → ℂ)
  (hcoeff : ∀ n, periodicCoeff w n = periodicCoeff v n) {s : ℂ}
include hcoeff

theorem latticeL_eq_of_coefficients_right (hs : 1 < s.re) : latticeL w s = latticeL v s := by
  have hw := latticeL_hasSum w hs
  simp_rw [hcoeff] at hw
  exact hw.unique <| latticeL_hasSum v hs

theorem latticeL_eq_of_coefficients (hs : 0 < s.re) (hs₁ : s ≠ 1) : latticeL w s = latticeL v s := by
  have hwa : AnalyticOnNhd ℂ (regularizedLatticeL w) {z : ℂ | 0 < z.re} := by
    apply Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0) |>.2
    intro z hz
    exact regularizedLatticeL_differentiableAt w
      (by intro h; simp [h] at hz) |>.differentiableWithinAt
  have hident := Continuation.product_identity_on_halfPlane 0 1
    (regularizedLatticeL w) (fun _ => 1) (regularizedLatticeL v)
    hwa analyticOnNhd_const (by
      apply Complex.analyticOnNhd_iff_differentiableOn (Complex.isOpen_re_gt 0) |>.2
      intro z hz
      exact regularizedLatticeL_differentiableAt v
        (by intro h; simp [h] at hz) |>.differentiableWithinAt) (by
      intro z hz
      have hz' : 1 < z.re := by simpa using hz
      have hz₀ : z ≠ 0 := by intro h; norm_num [h] at hz'
      have hz₁ : z ≠ 1 := by intro h; norm_num [h] at hz'
      simp only [mul_one, regularizedLatticeL_eq w hz₀ hz₁,
        regularizedLatticeL_eq v hz₀ hz₁,
        latticeL_eq_of_coefficients_right w v hcoeff hz']) hs
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs
  simp only [mul_one, regularizedLatticeL_eq w hs₀ hs₁,
    regularizedLatticeL_eq v hs₀ hs₁] at hident
  exact mul_left_cancel₀ (sub_ne_zero.mpr hs₁) hident

end SevenEighths.HeckeTheta

namespace SevenEighths.HeckeFamily
open EisensteinTheta

theorem continuedLattice_hasSum (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℤ × ℤ => elementCoeff χ (coordinateElement n.1 n.2) /
      (normForm n.1 n.2 : ℂ) ^ s) <| continuedLattice χ s := by
  simpa only [periodicCoeff_eq_elementCoeff, continuedLattice] using HeckeTheta.latticeL_hasSum (coefficients χ) hs

theorem continuedLattice_eq_of_elementCoeff_eq (χ ψ : Character)
    (hχψ : ∀ z, elementCoeff χ z = elementCoeff ψ z)
    {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1) :
    continuedLattice χ s = continuedLattice ψ s := by
  apply HeckeTheta.latticeL_eq_of_coefficients (coefficients χ) (coefficients ψ) _ hs hs₁
  intro n
  simp only [periodicCoeff_eq_elementCoeff, hχψ]

end SevenEighths.HeckeFamily

end OAI

namespace OAI.SevenEighths.HeckeFamily

def Character.product (χ ψ : Character) : Character :=
  Character.ofResidue (χ.modulus ⊓ ψ.modulus)
    (Ideal.inf_ne_bot_of_ne_bot χ.modulus_ne_bot ψ.modulus_ne_bot)
    (ResidueCharacter.product χ.modulus ψ.modulus χ.residue ψ.residue)
    <| ResidueCharacter.product_global_units _ _ _ _ χ.unit_trivial ψ.unit_trivial

theorem elementCoeff_product (χ ψ : Character) (z : O) :
    elementCoeff (χ.product ψ) z = elementCoeff χ z * elementCoeff ψ z :=
  ResidueCharacter.product_mk _ _ _ _ z

variable (χ : Character)

def Character.inverse : Character where
  modulus := χ.modulus
  modulus_ne_bot := χ.modulus_ne_bot
  residue := χ.residue⁻¹
  unit_trivial u := by simp [MulChar.inv_apply_eq_inv', χ.unit_trivial]
  period := χ.period
  period_pos := χ.period_pos
  period_mem := χ.period_mem

theorem elementCoeff_inverse (z : O) :
    elementCoeff χ.inverse z = (elementCoeff χ z)⁻¹ := MulChar.inv_apply_eq_inv' _ _

def Character.power (n : ℕ) : Character where
  modulus := χ.modulus
  modulus_ne_bot := χ.modulus_ne_bot
  residue := χ.residue ^ n
  unit_trivial u := by
    let v := Units.map (Ideal.Quotient.mk χ.modulus).toMonoidHom u
    change (χ.residue ^ n) (v : O ⧸ χ.modulus) = 1
    rw [MulChar.pow_apply_coe]
    change χ.residue (Ideal.Quotient.mk χ.modulus u) ^ n = 1
    simp [χ.unit_trivial]
  period := χ.period
  period_pos := χ.period_pos
  period_mem := χ.period_mem

theorem elementCoeff_power_of_unit (n : ℕ) (z : O)
    (hz : IsUnit <| Ideal.Quotient.mk χ.modulus z) :
    elementCoeff (χ.power n) z = elementCoeff χ z ^ n := by
  change (χ.residue ^ n) (Ideal.Quotient.mk χ.modulus z) = _
  obtain ⟨u, hu⟩ := hz
  rw [← hu, MulChar.pow_apply_coe, hu]
  rfl

end OAI.SevenEighths.HeckeFamily

namespace OAI

-- The coefficient ring and ideal indices in the Hecke-family presentation.
scoped notation "HeckeO" => SevenEighths.HeckeFamily.O
scoped notation "HeckeIdeal" => Ideal HeckeO
scoped notation "HeckeIdeals" => Finset HeckeIdeal

end OAI
