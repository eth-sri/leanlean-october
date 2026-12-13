module

public import OAI.NumberTheory.DirichletL.Eisenstein.CoordinateLaplacian
public import OAI.NumberTheory.DirichletL.RowCompletion.PolynomialHeight

@[expose] public noncomputable section

namespace OAI.CanonicalRowCompletion
open MeasureTheory
open scoped Topology
open Finset Complex
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open CompletedGauss hiding O
open ConcretePrimeRowBridge hiding O
open CanonicalQuadraticSieve hiding O
open SecondPassArithmetic hiding O

variable (labels : EisIdeals)

section
variable (P : EisIdeal → ActualEisensteinCubic.O → ℂ) (K : ℝ)

def rowFamilyEnergy : ℝ :=
  (∑ I ∈ labels, nonzeroRowMajorantSum (P I) K).re

theorem rowFamilyEnergy_eq_sum (hK : 0 < K) :
    rowFamilyEnergy labels P K =
      ∑ I ∈ labels, ∑ z ∈ firstFrequencyDisk (2*K) |>.erase 0,
        (rowMajorant <| ‖eisEmbedding z‖^2/K).re * ‖P I z‖^2 := by
  unfold rowFamilyEnergy
  simp only [nonzeroRowMajorantSum_exact_disk _ K hK, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end

theorem rowFamilyEnergy_integral_polynomial (K : ℝ) (hK : 0 < K)
    (b : ℝ → ℂ) (φ : EisIdeal → ActualEisensteinCubic.O → ℝ → ℂ) (d : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hb : Integrable fun t => ‖b t‖*(1+|t|)^d)
    (hφ : ∀ I z, Integrable fun t => b t*φ I z t)
    (hbound : ∀ t, rowFamilyEnergy labels (fun I z => φ I z t) K ≤ E*(1+|t|)^(2*d)) :
    rowFamilyEnergy labels (fun I z => ∫ t : ℝ, b t*φ I z t) K ≤
      E*(∫ t : ℝ, ‖b t‖*(1+|t|)^d)^2 := by
  let R := (firstFrequencyDisk (2*K)).erase 0
  let w := fun z => Real.sqrt ((rowMajorant (‖eisEmbedding z‖^2/K)).re)
  have hw (z : ActualEisensteinCubic.O) : 0 ≤ w z := Real.sqrt_nonneg _
  have hw2 (z : ActualEisensteinCubic.O) : (w z)^2 = (rowMajorant <| ‖eisEmbedding z‖^2/K).re :=
    Real.sq_sqrt <| rowMajorant_nonneg _
  have hsum (P : EisIdeal → ActualEisensteinCubic.O → ℂ) :
      (∑ x : labels × R, ‖(w x.2.val : ℂ)*P x.1.val x.2.val‖^2) = rowFamilyEnergy labels P K := by
    rw [rowFamilyEnergy_eq_sum labels P K hK]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_coe_sort (s := labels)
      (f := fun I : EisIdeal => ∑ z : R, ‖(w z.val : ℂ)*P I z.val‖^2)]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Finset.sum_coe_sort (s := R) (f := fun z : ActualEisensteinCubic.O => ‖(w z : ℂ)*P I z‖^2)]
    apply Finset.sum_congr rfl
    intro z hz
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg <| hw z,mul_pow,hw2]
  let ψ : labels × R → ℝ → ℂ := fun x t => (w x.2.val : ℂ)*φ x.1.val x.2.val t
  have hψ (x : labels × R) : Integrable fun t => b t*ψ x t := by
    convert (hφ x.1.val x.2.val).const_mul (w x.2.val : ℂ) using 1
    funext t
    dsimp only [ψ]
    ring
  have hψbound (t : ℝ) : (∑ x : labels × R, ‖ψ x t‖^2) ≤ E*(1+|t|)^(2*d) := by
    change (∑ x : labels × R, ‖(w x.2.val : ℂ)*φ x.1.val x.2.val t‖^2) ≤ _
    rw [hsum fun I z => φ I z t]
    exact hbound t
  have hi (x : labels × R) :
      (∫ t : ℝ, b t*ψ x t) = (w x.2.val : ℂ)*(∫ t : ℝ, b t*φ x.1.val x.2.val t) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp only [ψ]
    ring
  have hm := finite_integral_energy_polynomial b ψ d E hE hb hψ hψbound
  simp_rw [hi] at hm
  grind

theorem rowFamilyEnergy_const_mul (P : EisIdeal → ActualEisensteinCubic.O → ℂ)
    (K : ℝ) (hK : 0 < K) (c : ℂ) :
    rowFamilyEnergy labels (fun I z => c*P I z) K = ‖c‖^2*rowFamilyEnergy labels P K := by
  simp only [rowFamilyEnergy_eq_sum _ _ K hK, norm_mul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro z hz
  ring

end OAI.CanonicalRowCompletion

namespace OAI.CompletedHeight
open scoped Topology SchwartzMap Classical LSeries.notation ArithmeticFunction.Moebius ContDiff
open Set JointLogSeparation

section
variable (a b : ℝ) (ha : 0 < a)

def fixedLogReturnCLM : 𝒮ℂ →L[ℝ] 𝒮ℂ :=
  SchwartzMap.smulLeftCLM ℂ (positiveCutoff a b ha) |>.comp
    <| SchwartzMap.compCLM ℝ
      (patchedLog_temperate (a/2) (max a b+a/2) <| by linarith)
      <| patchedLog_proper (a/2) (max a b+a/2) <| by linarith

lemma fixedLogReturnCLM_apply (g : 𝒮ℂ) (x : ℝ) :
    fixedLogReturnCLM a b ha g x = positiveCutoff a b ha x •
      g (patchedLog (a/2) (max a b+a/2) (by linarith) x) := by
  rw [fixedLogReturnCLM,ContinuousLinearMap.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply
      <| positiveCutoff a b ha |>.hasCompactSupport.hasTemperateGrowth (positiveCutoff a b ha).contDiff]
  rfl

lemma positiveCutoff_support_bounds (x : ℝ)
    (hx : positiveCutoff a b ha x ≠ 0) : x ∈ Icc (a/2) (max a b+a/2) := by
  have hm : x ∈ Function.support (positiveCutoff a b ha) := hx
  rw [positiveCutoff a b ha |>.support_eq] at hm
  change dist x ((a+max a b)/2) < (max a b-a)/2+a/2 at hm
  rw [Real.dist_eq,abs_lt] at hm
  constructor <;> linarith [hm.1,hm.2]

end

variable (W : ℝ→ℂ) (a b : ℝ) (ha : 0 < a) (hs : Function.support W ⊆ Icc a b)
  (hW : ContDiff ℝ ∞ W)

def uniformTwistedSchwartz (t : ℝ) : 𝒮ℂ :=
  fixedLogReturnCLM a b ha <| frequencyTwist (CubicReflectionKernel.logSchwartz W a b ha hs hW) t

lemma uniformTwistedSchwartz_apply (t x : ℝ) :
    uniformTwistedSchwartz W a b ha hs hW t x = normTwistedSource W t x := by
  rw [uniformTwistedSchwartz,fixedLogReturnCLM_apply,frequencyTwist_apply,
    CubicReflectionKernel.logSchwartz_apply]
  by_cases hc : positiveCutoff a b ha x=0
  · simp only [hc,zero_smul,normTwistedSource,show W x=0 by
        by_contra hx
        have := positiveCutoff_one a b ha x <| hs hx
        exact zero_ne_one <| hc.symm.trans this,mul_zero]
  · have hb := positiveCutoff_support_bounds a b ha x hc
    have hx : 0 < x := by linarith [hb.1]
    rw [patchedLog_eq_log _ _ _ x hb,Real.exp_log hx]
    by_cases hw : W x=0
    · simp only [hw,mul_zero,smul_zero,normTwistedSource]
    · rw [positiveCutoff_one a b ha x <| hs hw,one_smul]
      rfl

end OAI.CompletedHeight
