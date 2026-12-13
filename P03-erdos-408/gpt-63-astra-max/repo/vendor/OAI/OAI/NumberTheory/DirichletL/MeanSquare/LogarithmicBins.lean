module

public import OAI.NumberTheory.DirichletL.CubicSieve.CubeBlocks

@[expose] public noncomputable section

namespace OAI
open MeasureTheory
open scoped Topology SchwartzMap
open Finset
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

namespace CubicEisenstein

section
open LineDeriv

abbrev EuclideanL2 := Lp ℂ 2 (volume : Measure EuclideanSpatial)
abbrev EuclideanGradientL2 := PiLp 2 fun _ : Fin 3 => EuclideanL2
abbrev EuclideanDistributions := TemperedDistribution EuclideanSpatial ℂ
def euclideanCoordinateVector (j : Fin 3) : EuclideanSpatial := WithLp.toLp 2 <| Pi.single j 1

def euclideanL2Distribution : EuclideanL2 →L[ℂ] EuclideanDistributions :=
  Lp.toTemperedDistributionCLM ℂ volume 2

lemma euclideanL2Distribution_injective : Function.Injective euclideanL2Distribution := by
  apply LinearMap.ker_eq_bot.mp
  exact Lp.ker_toTemperedDistributionCLM_eq_bot

def euclideanGradientEquations : EuclideanL2 × EuclideanGradientL2 →L[ℂ]
    (Fin 3 → EuclideanDistributions) :=
  ContinuousLinearMap.pi fun j =>
    (lineDerivOpCLM ℂ EuclideanDistributions <| euclideanCoordinateVector j).comp
      (euclideanL2Distribution.comp <| ContinuousLinearMap.fst ℂ EuclideanL2 EuclideanGradientL2)-
    euclideanL2Distribution.comp (PiLp.proj 2 (fun _ : Fin 3 => EuclideanL2) j |>.comp
      <| ContinuousLinearMap.snd ℂ EuclideanL2 EuclideanGradientL2)

def euclideanWeakGradientGraph : Submodule ℂ (EuclideanL2 × EuclideanGradientL2) :=
  euclideanGradientEquations.ker

lemma mem_euclideanWeakGradientGraph (f : EuclideanL2) (g : EuclideanGradientL2) :
    (f,g)∈euclideanWeakGradientGraph ↔ ∀j,
      ∂_{euclideanCoordinateVector j} (euclideanL2Distribution f)=euclideanL2Distribution (g j) := by
  change (fun j => ∂_{euclideanCoordinateVector j} (euclideanL2Distribution f)-
    euclideanL2Distribution (g j))=0 ↔ _
  simp only [funext_iff,Pi.zero_apply,sub_eq_zero]

lemma euclideanWeakGradientGraph_unique (x : EuclideanL2 × EuclideanGradientL2)
    (hx : x∈euclideanWeakGradientGraph) (hzero : x.1=0) : x.2=0 := by
  have hh := mem_euclideanWeakGradientGraph x.1 x.2 |>.mp hx
  apply WithLp.equiv 2 (Fin 3 → EuclideanL2) |>.injective
  funext j
  change x.2 j=(0:EuclideanL2)
  apply euclideanL2Distribution_injective
  simpa only [hzero,map_zero,lineDerivOp_zero,WithLp.ofLp_zero,Pi.zero_apply] using hh j |>.symm

lemma schwartz_mem_euclideanWeakGradientGraph (f : 𝓢(EuclideanSpatial,ℂ)) :
    (f.toLp 2 volume,WithLp.toLp 2 fun j => ∂_{euclideanCoordinateVector j} f |>.toLp 2 volume)∈euclideanWeakGradientGraph := by
  apply mem_euclideanWeakGradientGraph _ _ |>.mpr
  intro j
  dsimp only [euclideanL2Distribution]
  simp only [Lp.toTemperedDistributionCLM_apply,Lp.toTemperedDistribution_toLp_eq]
  apply TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq

end
open scoped LineDeriv

abbrev EuclideanH1Ambient := WithLp 2 (EuclideanL2 × EuclideanGradientL2)

def euclideanH1Submodule : Submodule ℂ EuclideanH1Ambient :=
  euclideanWeakGradientGraph.comap (WithLp.linearEquiv 2 ℂ (EuclideanL2 × EuclideanGradientL2)).toLinearMap

lemma euclideanH1Submodule_isClosed : IsClosed (euclideanH1Submodule : Set EuclideanH1Ambient) := by
  exact euclideanGradientEquations.isClosed_ker.preimage (WithLp.prodContinuousLinearEquiv 2 ℂ EuclideanL2 EuclideanGradientL2).continuous

abbrev EuclideanH1 := euclideanH1Submodule

instance euclideanH1Complete : CompleteSpace EuclideanH1 :=
  euclideanH1Submodule_isClosed.completeSpace_coe

def euclideanH1Embedding : EuclideanH1 →L[ℂ] EuclideanL2 :=
  ContinuousLinearMap.fst ℂ EuclideanL2 EuclideanGradientL2 |>.comp
    <| WithLp.prodContinuousLinearEquiv 2 ℂ EuclideanL2 EuclideanGradientL2 |>.toContinuousLinearMap.comp
      euclideanH1Submodule.subtypeL

def euclideanH1Gradient : EuclideanH1 →L[ℂ] EuclideanGradientL2 :=
  ContinuousLinearMap.snd ℂ EuclideanL2 EuclideanGradientL2 |>.comp
    <| WithLp.prodContinuousLinearEquiv 2 ℂ EuclideanL2 EuclideanGradientL2 |>.toContinuousLinearMap.comp
      euclideanH1Submodule.subtypeL

lemma euclideanH1Embedding_eq_zero (u : EuclideanH1) (hu : euclideanH1Embedding u=0) : u=0 := by
  apply Subtype.ext
  apply WithLp.equiv 2 (EuclideanL2 × EuclideanGradientL2) |>.injective
  apply Prod.ext
  · exact hu
  · exact euclideanWeakGradientGraph_unique u.1.ofLp u.2 hu

lemma euclideanH1Embedding_injective : Function.Injective euclideanH1Embedding := by
  intro u v huv
  apply sub_eq_zero.mp
  apply euclideanH1Embedding_eq_zero
  rw [map_sub,huv,sub_self]

lemma euclideanH1_norm_sq (u : EuclideanH1) :
    ‖u‖^2=‖euclideanH1Embedding u‖^2+‖euclideanH1Gradient u‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 u.1

end CubicEisenstein

namespace InitialMeanSquare
open ConcretePrimeRowBridge FirstCauchyArithmetic

def normCharacter {q : ℕ} (χ : DirichletCharacter ℂ q) : O→*ℂ where
  toFun a := χ <| Ideal.absNorm ⟮a⟯
  map_one' := by simp
  map_mul' a b := by
    rw [←Ideal.span_singleton_mul_span_singleton]
    simp

variable (F : Finset <| Ideal O)

lemma pool_support_product (S : Finset <| primePool F) :
    idealSupport F (∏i∈S,i.val)=S := by
  have hp (i : primePool F) :=
    Ideal.prime_of_isPrime (NeZero.ne i.val) inferInstance
  have hn : (∏i∈S,i.val)≠(0:Ideal O) :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hp i |>.ne_zero
  ext i
  rw [mem_idealSupport_iff,UniqueFactorizationMonoid.mem_normalizedFactors_iff hn]
  simp only [family_prime_dvd_product_iff _ Subtype.val_injective S i,hp,true_and]

theorem sum_selected_ideals (hF : ∀I∈F,Squarefree I)
    (a : Ideal O→ℂ) :
    (∑I∈F,a I)=∑S∈(Finset.univ:Finset (primePool F)).powerset,
      if (∏i∈S,i.val)∈F then a <| ∏i∈S,i.val else 0 := by
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij fun S _ => ∏i∈S,i.val
  · grind
  · intro S hS T hT he
    exact family_product_injective (fun i => i.val) Subtype.val_injective he
  · intro I hI
    refine ⟨idealSupport F I,?_,idealSupport_product_eq F hI <| hF I hI⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr <| Finset.subset_univ _,?_⟩
    rwa [idealSupport_product_eq F hI <| hF I hI]
  · intro S hS
    rfl

def selectedIdealTest (W : ℕ→ℂ) (S : Finset <| primePool F) : ℂ :=
  if (∏i∈S,i.val)∈F then W <| Ideal.absNorm <| ∏i∈S,i.val else 0

end InitialMeanSquare

end OAI

namespace OAI.SecondPassArithmetic
open scoped Topology Classical
open ActualEisensteinCubic ConcreteTraceCRT
open scoped LSeries.notation ArithmeticFunction.Moebius
open Ideal
open scoped ContDiff

section
open FirstPassCubeLabels (bit conductorExponent dilationExponent retained parity evenDouble primeProduct primeProductNorm aLabel dilationLabel jLabel j2Label squarefreeLabel cubeActiveSupport)

theorem local_first_conductor_bound (parityBit e₁ e₂ : Bool) (n : ℕ) (hn : 0<n) :
    (if conductorExponent parityBit e₁ e₂=0 then 0 else 1)+dilationExponent parityBit e₁ e₂+
      bit (retained parityBit e₁ e₂)≤bit e₁+bit e₂+2*n := by
  have h : (if conductorExponent parityBit e₁ e₂=0 then 0 else 1)+dilationExponent parityBit e₁ e₂+
      bit (retained parityBit e₁ e₂)≤bit e₁+bit e₂+2 := by
    cases parityBit <;> cases e₁ <;> cases e₂ <;> decide
  omega

variable {ι : Type*} [DecidableEq ι] (p : ι → O)

omit [DecidableEq ι] in
theorem firstActiveProduct_as_primeProduct (S : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) :
    (∏ i∈cubeActiveSupport S v ε₁ ε₂,p i)=
      primeProduct p S (fun i => if conductorExponent (parity <| v i) (ε₁ i) (ε₂ i)=0 then 0 else 1) := by
  unfold cubeActiveSupport primeProduct
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  simp

variable [MaximalSpans p]

omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
theorem first_conductor_product_dvd (S : Finset ι) (v₁ v₂ : ι → ℕ) (ε₁ ε₂ : ι → Bool)
    (hv : ∀ i∈S,0<v₁ i+v₂ i) :
    (∏ i∈cubeActiveSupport S (fun i => v₁ i+v₂ i) ε₁ ε₂,p i)*
      dilationLabel p S (fun i => v₁ i+v₂ i) ε₁ ε₂*jLabel p S (fun i => v₁ i+v₂ i) ε₁ ε₂ ∣
      aLabel p S ε₁*aLabel p S ε₂*(primeProduct p S v₁*primeProduct p S v₂)^2 := by
  rw [firstActiveProduct_as_primeProduct,← primeProduct_add]
  simp only [dilationLabel,jLabel,aLabel,primeProduct,← Finset.prod_pow,← Finset.prod_mul_distrib,← pow_mul,← pow_add]
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  apply pow_dvd_pow
  simpa only [mul_comm] using local_first_conductor_bound (parity <| v₁ i+v₂ i) (ε₁ i) (ε₂ i) (v₁ i+v₂ i) <| hv i hi

variable (hp : ∀ i,p i≠0)

include hp in
omit [DecidableEq ι] [∀ (i : ι), span {p i} |>.IsMaximal] in
theorem first_conductor_norm_bound (S : Finset ι) (v₁ v₂ : ι → ℕ) (ε₁ ε₂ : ι → Bool)
    (hv : ∀ i∈S,0<v₁ i+v₂ i) (B : ℝ) (hB : 0≤B)
    (hb₁ : ‖eisEmbedding <| primeProduct p S v₁‖^2≤B)
    (hb₂ : ‖eisEmbedding <| primeProduct p S v₂‖^2≤B) :
    ‖eisEmbedding <| ∏ i∈cubeActiveSupport S (fun i => v₁ i+v₂ i) ε₁ ε₂,p i‖^2*
      ‖eisEmbedding <| dilationLabel p S (fun i => v₁ i+v₂ i) ε₁ ε₂‖^2*
      ‖eisEmbedding <| jLabel p S (fun i => v₁ i+v₂ i) ε₁ ε₂‖^2 ≤
    ‖eisEmbedding <| aLabel p S ε₁‖^2*‖eisEmbedding <| aLabel p S ε₂‖^2*B^4 := by
  have h := element_norm_le_of_dvd (by
    apply mul_ne_zero <| mul_ne_zero (primeProduct_ne_zero p hp _ _) <| primeProduct_ne_zero p hp _ _
    exact pow_ne_zero _ <| mul_ne_zero (primeProduct_ne_zero p hp _ _) <| primeProduct_ne_zero p hp _ _) <| first_conductor_product_dvd p S v₁ v₂ ε₁ ε₂ hv
  simp only [map_mul,map_pow,norm_mul,norm_pow,mul_pow] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ <| mul_nonneg (sq_nonneg _) <| sq_nonneg _
  have hs := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) <| sq_nonneg _) (mul_le_mul hb₁ hb₂ (sq_nonneg _) hB) 2
  convert hs using 1 <;> ring

end

section
open FirstPassCubeLabels (primeProductNorm primeProduct aLabel dilationLabel jLabel cubeActiveSupport)

lemma first_row_numeric_bound (an en jn a1 a2 cn dn hn fn ell K B F : ℝ)
    (ha : 0≤an) (he : 0≤en) (hj : 0<jn) (h1 : 0<a1) (h2 : 0<a2) (hc : 0<cn)
    (hd : 0≤dn) (_hh : 0≤hn) (hf : 0≤fn) (hell : 0<ell) (hK : 0<K) (_hB : 0<B) (hF : 0<F)
    (hcon : an*en*jn≤a1*a2*B^4) (hfreq : hn≤ell^2*an*dn/(K*a1*a2*cn^2)) (hlabel : fn≤F) :
    hn*fn^2*en≤ell^2*B^4*F^2*dn/(K*cn^2*jn) := by
  have hratio : an*en/(a1*a2)≤B^4/jn := by
    apply div_le_div_iff₀ (mul_pos h1 h2) hj |>.mpr
    nlinarith [hcon]
  calc
    _ ≤ ell^2*an*dn/(K*a1*a2*cn^2)*F^2*en := by
      gcongr <;> linarith
    _ ≤ ell^2*dn*F^2/(K*cn^2)*(B^4/jn) :=
      le_of_eq_of_le (by
      field_simp) <| mul_le_mul_of_nonneg_left hratio <| by positivity
    _ = _ := by ring

end

end OAI.SecondPassArithmetic
