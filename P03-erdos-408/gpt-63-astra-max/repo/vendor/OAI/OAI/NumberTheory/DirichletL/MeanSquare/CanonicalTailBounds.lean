module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualZeroMode

@[expose] public noncomputable section

namespace OAI.SecondPassArithmetic

section
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open FirstPassCubeLabels
variable {ι:Type*} [DecidableEq ι]
  (p:ι→O) (hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,lambda∉⟮p i⟯)

section
variable (pool:Finset ι) (b:CubeCoordinates ι) (C:Finset ι) (Ψ₁ Ψ₂:O→*ℂ) (m₁ m₂ f:O)
  (H₁ H₂:Finset ι→ℂ) (W:𝒮ℂ) (K:ℝ) (T:Finset ι→Finset O)

def canonicalCubeDualFinite :ℂ:=
  canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f*
    ∑D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
      (UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/(primeProductNorm p D:ℂ)*
      ∑h∈T D |>.erase 0,actualFirstKernel p hp hcop hg (pool\(b.support∪C)) b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
        (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁)
        (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂)
        W (fun _=>1) (fun _=>1) 1 1 K
        (primeSubsetGenerator (spans p) D) h

def canonicalCubeDualTail :ℂ:=
  canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f*
    ∑D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
      (UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/(primeProductNorm p D:ℂ)*
      ∑'h:{h:O // h∉T D},actualFirstKernel p hp hcop hg (pool\(b.support∪C)) b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
        (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁)
        (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂)
        W (fun _=>1) (fun _=>1) 1 1 K
        (primeSubsetGenerator (spans p) D) h.val

end

theorem canonicalCubeBeforePoisson_split
    (hinj:Function.Injective <| spans p)
    (hc:∀i,ringChar (O⧸⟮p i⟯)≠2)
    (pool:Finset ι) (b:CubeCoordinates ι) (C:Finset ι)
    (Ψ₁ Ψ₂:O→*ℂ) (m₁ m₂ f:O) (H₁ H₂:Finset ι→ℂ)
    (W:𝒮ℂ) (K:ℝ) (hK:0<K) (T:Finset ι→Finset O)
    (hT:∀D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,(0:O)∈T D):
    canonicalCubeBeforePoisson p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K=
      canonicalCubeDualZero p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K+
      canonicalCubeDualFinite p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K T+
      canonicalCubeDualTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K T := by
  rw [canonicalCubeBeforePoisson_eq_all_modes p hp hcop hg hinj hc]
  · unfold canonicalCubeDualZero canonicalCubeDualFinite canonicalCubeDualTail
    rw [←mul_add,←mul_add,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply congrArg
    apply Finset.sum_congr rfl
    intro D hD
    rw [actualFirstKernel_truncate p hp hcop hg _ _ _ _ _ _ _ _ _ _ _ _ _ hK _
      (primeSubsetGenerator_ne_zero _ _) <| T D,
      ←Finset.sum_erase_add _ _ <| hT D hD]
    ring
  · exact hK

end
open scoped Topology
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff
open FirstPassCubeLabels

lemma firstTail_inverse_scale_bound (K D U:ℝ) (hK:0<K) (hD:0<D) (hU:D≤U):
    ((min 1 <| K/D)⁻¹)^2≤(1+U/K)^2 := by
  have hU0 :=div_nonneg (hD.le.trans hU) hK.le
  have hi:(min 1 <| K/D)⁻¹≤1+U/K:=by
    by_cases h:1≤K/D
    · grind
    · rw [min_eq_right <| le_of_lt <| lt_of_not_ge h,inv_div]
      exact div_le_div_of_nonneg_right hU hK.le |>.trans <| by linarith
  gcongr

lemma firstTail_scalar_bound (K D E U₁ U₂ lengthScale B G₁ G₂ P H:ℝ) (A:ℕ)
    (hK:0<K) (hD:0<D) (hE:0<E) (hU₁:0<U₁) (hU₂:0<U₂)
    (hL:0≤lengthScale) (hG₁:0≤G₁) (hG₂:0≤G₂) (hP:0≤P) (hH:0≤H)
    (hDb:D≤lengthScale*B^2) (hEb:E≤B^2) (hU₁b:U₁≤lengthScale) (hU₂b:U₂≤lengthScale):
    (128*U₁)*(128*U₂)*(G₁*G₂*K)*
      (P/((min 1 <| K/(D*E*U₁*U₂))^2*(1+H)^A))≤
    (128*lengthScale)^2*(G₁*G₂*K)*P*(1+lengthScale^3*B^4/K)^2/(1+H)^A := by
  have hden:D*E*U₁*U₂≤lengthScale^3*B^4:=le_of_le_of_eq (mul_le_mul
        (mul_le_mul (mul_le_mul hDb hEb hE.le <| mul_nonneg hL <| sq_nonneg _) hU₁b hU₁.le <| by positivity)
        hU₂b hU₂.le <| by positivity) <| by ring
  have hi:=firstTail_inverse_scale_bound K (D*E*U₁*U₂) (lengthScale^3*B^4) hK (by positivity) hden
  have hpref:(128*U₁)*(128*U₂)*(G₁*G₂*K)≤(128*lengthScale)^2*(G₁*G₂*K):=by
    apply mul_le_mul_of_nonneg_right _ <| by positivity
    exact le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left hU₁b <| by norm_num)
        (mul_le_mul_of_nonneg_left hU₂b <| by norm_num) (by positivity) <| by positivity) <| by ring
  calc
    _ = ((128*U₁)*(128*U₂)*(G₁*G₂*K))*P*((min 1 <| K/(D*E*U₁*U₂))⁻¹)^2/(1+H)^A:=by
      ring
    _ ≤ _:=by
      gcongr <;> linarith

variable {ι:Type*} [DecidableEq ι]
  (p:ι→ActualEisensteinCubic.O) (hp:∀i,p i≠0) [MaximalSpans p]
include hp

omit [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma cubeCoordinates_radical_bound (b:CubeCoordinates ι) (B:ℝ) (hB:0≤B)
    (hb₁:‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B)
    (hb₂:‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B):
    primeProductNorm p b.support≤B^2 := by
  have hd:(∏i∈b.support,p i)∣primeProduct p b.support b.leftExponent*primeProduct p b.support b.rightExponent:=by
    rw [←primeProduct_add]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    simpa only [pow_one] using pow_dvd_pow (p i) <| b.support_pos i hi
  have hn:=element_norm_le_of_dvd (mul_ne_zero (primeProduct_ne_zero p hp b.support b.leftExponent)
    <| primeProduct_ne_zero p hp b.support b.rightExponent) hd
  simp only [map_mul,norm_mul,mul_pow] at hn
  exact hn.trans <| by simpa only [pow_two] using mul_le_mul hb₁ hb₂ (sq_nonneg _) hB

omit [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma cubeSourceDivisor_norm_bound (b:CubeCoordinates ι) (C D:Finset ι) (B lengthScale:ℝ)
    (hB:0≤B) (hL:0≤lengthScale) (hCB:Disjoint C b.support)
    (hb₁:‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B)
    (hb₂:‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B)
    (hC:primeProductNorm p C≤lengthScale)
    (hD:D⊆C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit):
    primeProductNorm p D≤lengthScale*B^2 := le_trans
    (primeProductNorm_mono p hp
      <| hD.trans <| Finset.union_subset_union_right <| Finset.filter_subset _ _)
    <| le_of_eq_of_le
      (primeProductNorm_union p _ _ hCB)
      <| mul_le_mul hC (cubeCoordinates_radical_bound p hp b B hB hb₁ hb₂)
      (primeProductNorm_pos p hp _).le hL

lemma cubeSourceDivisors_card
    (hinj:Function.Injective <| spans p)
    (b:CubeCoordinates ι) (C:Finset ι) (B lengthScale:ℝ) (hB:0<B) (hL:0<lengthScale) (hCB:Disjoint C b.support)
    (hb₁:‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B)
    (hb₂:‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B)
    (hC:primeProductNorm p C≤lengthScale):
    ((C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset.card:ℝ)≤128*(lengthScale*B^2) := by
  let M:=C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit
  rw [←show boundedPrimeSupports p M (lengthScale*B^2)=M.powerset by
    apply Finset.filter_eq_self.mpr
    intro D hD
    exact cubeSourceDivisor_norm_bound p hp b C D B lengthScale hB.le hL.le hCB hb₁ hb₂ hC <| Finset.mem_powerset.mp hD]
  exact boundedPrimeSupports_card_positive p hp hinj M _ <| mul_pos hL <| sq_pos_of_pos hB

omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
lemma sourceMobiusDivisor_norm_le_one (D:Finset ι):
    ‖(UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)/(primeProductNorm p D:ℂ)‖≤1 := by
  have hmu : ‖(UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)‖≤1 := by
    unfold UniqueFactorizationMonoid.moebius
    split_ifs <;> simp
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| primeProductNorm_pos p hp D]
  exact div_le_div_of_nonneg_right hmu (primeProductNorm_pos p hp D).le |>.trans
    <| div_le_one (primeProductNorm_pos p hp D) |>.mpr <| primeProductNorm_ge_one p hp D

end OAI.SecondPassArithmetic
