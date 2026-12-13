module

public import OAI.NumberTheory.DirichletL.Descent.FirstWholeCanonicalTail
public import OAI.NumberTheory.DirichletL.Descent.FirstCommonColumns
public import OAI.NumberTheory.DirichletL.Descent.SecondSourceEncoding

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem canonical_residual_mul_test (b : CubeCoordinates ι) (C : Finset ι) (negative : Bool)
    (Ψ : Eis→*ℂ) (m f : Eis) (H test : Finset ι→ℂ) (N : Finset ι) :
    canonicalCubeResidual p hg b C negative Ψ m f (fun U=>H U*test U) N =
      canonicalCubeResidual p hg b C negative Ψ m f H N *
        test ((if negative then b.rightDivisor else b.leftDivisor)∪C∪N) := by
  simp only [canonicalCubeResidual,originalLabelColumn,multiplicativeCoreColumn]
  ring

theorem actual_first_kernel_window_transport
    (F B : Finset ι) (v : ι→ℕ) (ε₁ ε₂ : ι→Bool)
    (C₁ C₂ A₁ A₂ : Finset ι→ℂ) (V₁ V₂ : ℝ→ℂ)
    (hC₁ : ∀ N∈F.powerset,C₁ N=A₁ N*star (V₁ <| columnLog p 1 N))
    (hC₂ : ∀ N∈F.powerset,C₂ N=A₂ N*V₂ (columnLog p 1 N))
    (W : 𝒮ℂ) (K : ℝ) (d h : Eis) :
    actualFirstKernel p hp hcop hg F B v ε₁ ε₂ C₁ C₂ W (fun _=>1) (fun _=>1) 1 1 K d h =
    ∑ N∈F.powerset,∑ Q∈F.powerset,if Disjoint N Q then
      canonicalPairMode p hp hcop hg N Q B v ε₁ ε₂ A₁ A₂ W V₁ V₂ 1 1 K d h else 0 := by
  unfold actualFirstKernel
  apply Finset.sum_congr rfl
  intro N hN
  apply Finset.sum_congr rfl
  intro Q hQ
  by_cases hd : Disjoint N Q
  · simp only [hd,ite_true,canonicalPairMode,threeGaussRowFactor,hC₁ N hN,hC₂ Q hQ,star_mul,star_star]
    ring
  · simp only [hd,ite_false]

section
variable (hinj : Function.Injective <| spans p)
  (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
  (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool : Finset ι) (b : CubeCoordinates ι)
  (hb : b.Admissible) (C : Finset ι) (hC : Disjoint C b.support) (Ψ₁ Ψ₂ : Eis→*ℂ) (m₁ m₂ f : Eis)
  (H₁ H₂ : Finset ι→ℂ) (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (K : ℝ) (d h : Eis)

include hinj hc hpr hb hC in
theorem canonical_first_kernel_physical :
    let F := pool\(b.support∪C)
    let A₁ := ‖eisEmbedding <| aLabel p b.support b.rightBit‖^2
    let A₂ := ‖eisEmbedding <| aLabel p b.support b.leftBit‖^2
    let B₁ := canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁
    let B₂ := canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂
    (‖eisEmbedding d‖^2:ℂ)⁻¹ * actualFirstKernel p hp hcop hg F b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
      (canonicalCubeResidual p hg b C true Ψ₁ m₁ f fun U=>H₁ U*W₁ (primeProductNorm p U))
      (canonicalCubeResidual p hg b C false Ψ₂ m₂ f fun U=>H₂ U*W₂ (primeProductNorm p U))
      Φ (fun _=>1) (fun _=>1) 1 1 K d h =
    (K:ℂ)*cubeBaseFactor p hp hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit d h *
      firstPhysicalCommonRows p hg F
        (cubeMinusCoefficient p hp hcop hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit B₁ d)
        (cubePlusCoefficient p hp hcop hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit B₂ d)
        (fun x=>star <| W₁ x) W₂ Φ A₁ A₂ (primeProductNorm p C)
        (primeProductNorm p <| cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit) K d h := by
  intro F A₁ A₂ B₁ B₂
  have hdis : Disjoint F <| b.support∪C := by
    apply Finset.disjoint_left.mpr
    intro i hi hi2
    exact Finset.mem_sdiff.mp hi |>.2 hi2
  have hwindow (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (H : Finset ι→ℂ) (W : ℝ→ℂ)
      (N : Finset ι) (hN : N∈F.powerset) :
      canonicalCubeResidual p hg b C negative Ψ m f (fun U=>H U*W (primeProductNorm p U)) N =
      canonicalCubeResidual p hg b C negative Ψ m f H N *
        W (‖eisEmbedding <| aLabel p b.support <| if negative then b.rightBit else b.leftBit‖^2 *
          primeProductNorm p C*Real.exp (columnLog p 1 N)) := by
    rw [canonical_residual_mul_test p hg, cube_whole_column_norm p b hb C N hC
      (hdis.mono_left <| Finset.mem_powerset.mp hN) negative]
    simp only [columnLog,div_one,Real.exp_log <| primeProductNorm_pos p hp N]
  rw [actual_first_kernel_window_transport p hp hcop hg F b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit _ _ B₁ B₂
    (fun y=>star <| W₁ <| A₁*primeProductNorm p C*Real.exp y)
    (fun y=>W₂ <| A₂*primeProductNorm p C*Real.exp y)
    (fun N hN=>by simpa using hwindow true Ψ₁ m₁ H₁ W₁ N hN)
    fun N hN=>hwindow false Ψ₂ m₂ H₂ W₂ N hN]
  exact actual_first_physical_common p hp hcop hg hinj hc hpr F b.support
    (hdis.mono_right Finset.subset_union_left) _ _ _ B₁ B₂
    (fun x=>star <| W₁ x) W₂ Φ A₁ A₂ (primeProductNorm p C) K d h

def firstCubePhysicalMode : ℂ :=
  (K:ℂ)*cubeBaseFactor p hp hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit d h *
    firstPhysicalCommonRows p hg (pool\(b.support∪C))
      (cubeMinusCoefficient p hp hcop hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
        (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁) d)
      (cubePlusCoefficient p hp hcop hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
        (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂) d)
      (fun x=>star <| W₁ x) W₂ Φ
      (‖eisEmbedding <| aLabel p b.support b.rightBit‖^2)
      (‖eisEmbedding <| aLabel p b.support b.leftBit‖^2)
      (primeProductNorm p C)
      (primeProductNorm p <| cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit) K d h

end

variable (hinj : Function.Injective <| spans p)
  (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
  (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool : Finset ι) (b : CubeCoordinates ι)
  (hb : b.Admissible) (C : Finset ι) (hC : Disjoint C b.support) (Ψ₁ Ψ₂ : Eis→*ℂ)
include hinj hc hpr hb hC

theorem canonical_retained_physical (m₁ m₂ f : Eis) (H₁ H₂ : Finset ι→ℂ)
    (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (K : ℝ) (T : Finset ι→Finset Eis) :
    canonicalCubeDualFinite p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f
      (fun U=>H₁ U*W₁ (primeProductNorm p U)) (fun U=>H₂ U*W₂ (primeProductNorm p U)) Φ K T =
    canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ f *
      ∑ D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
        (UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)*
        ∑ h∈T D |>.erase 0,firstCubePhysicalMode p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂
          W₁ W₂ Φ K (primeSubsetGenerator (spans p) D) h := by
  unfold canonicalCubeDualFinite
  apply congrArg
  apply Finset.sum_congr rfl
  intro D hD
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have he := canonical_first_kernel_physical p hp hcop hg hinj hc hpr pool b hb C hC
    Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W₁ W₂ Φ K (primeSubsetGenerator (spans p) D) h
  change (‖eisEmbedding <| primeSubsetGenerator (spans p) D‖^2:ℂ)⁻¹ * _ =
    firstCubePhysicalMode p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W₁ W₂ Φ K _ h at he
  rw [←Complex.ofReal_pow,primeSubsetGenerator_norm_eq_productNorm] at he
  rw [div_eq_mul_inv,mul_assoc,he]

theorem canonical_first_physical_split (m₁ m₂ : Eis) (f : EisIdeal) (hf : f≠0) (H₁ H₂ : Finset ι→ℂ)
    (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (K : ℝ) (hK : 0<K) (R : Finset ι→ℝ)
    (hR : ∀ D,0≤R D) :
    let fgen := ConcretePrimeRowBridge.idealGenerator f
    let H₁' := fun U=>H₁ U*W₁ (primeProductNorm p U)
    let H₂' := fun U=>H₂ U*W₂ (primeProductNorm p U)
    let T := fun D=>childFrequencyBall
      (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit f) <| R D
    canonicalCubeBeforePoisson p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ fgen H₁' H₂' Φ K =
      canonicalCubeDualZero p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ fgen H₁' H₂' Φ K +
      canonicalCubeOuter p hp hcop hg b C Ψ₁ Ψ₂ m₁ m₂ fgen *
        ∑ D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
          (UniqueFactorizationMonoid.moebius <| ∏i∈D,⟮p i⟯:ℂ)*
          ∑ h∈T D |>.erase 0,firstCubePhysicalMode p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ fgen H₁ H₂
            W₁ W₂ Φ K (primeSubsetGenerator (spans p) D) h +
      canonicalCubeDualTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ fgen H₁' H₂' Φ K T := by
  intro fgen H₁' H₂' T
  rw [canonicalCubeBeforePoisson_split p hp hcop hg hinj hc pool b C Ψ₁ Ψ₂ m₁ m₂ fgen H₁' H₂' Φ K hK T]
  · rw [canonical_retained_physical p hp hcop hg hinj hc hpr pool b hb C hC]
  · intro D hD
    apply mem_childFrequencyBall _ (firstPhysicalMultiplier_ne_zero p hp _ _ _ _ _ f hf) _ _ |>.mpr
    simpa using hR D

end

section
open scoped Classical
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseInitialArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι] (p : ι→Eis) (hp : ∀ i,p i≠0)

include hp in
theorem cube_whole_support_norm (b : CubeCoordinates ι) :
    primeProductNorm p b.support≤
      ‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2*
      ‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2 := by
  have hd := cubeRadical_span_dvd_product p b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.support_pos
  have hn := Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr <| primeProduct_ne_zero p hp _ _)
    <| Ideal.absNorm_dvd_absNorm_of_le <| Ideal.dvd_iff_le.mp hd
  have hh : primeProductNorm p b.support≤
      ‖eisEmbedding <| primeProduct p b.support fun i=>b.leftExponent i+b.rightExponent i‖^2 := by
    rw [eisEmbedding_norm_sq_eq_absNorm_span,←show 𝒩 (sourceIdeal p b.support)=primeProductNorm p b.support by
      simpa only [sourceIdeal,primeProductNorm,map_prod] using
        eisEmbedding_norm_sq_eq_absNorm_span (∏i∈b.support,p i) |>.symm]
    exact_mod_cast hn
  simpa only [primeProduct_add,map_mul,norm_mul,mul_pow] using hh

include hp in
theorem cube_whole_support_dyad (b : CubeCoordinates ι) (B : ℝ) (hB : 0≤B)
    (hl : ‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B)
    (hr : ‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B) :
    primeProductNorm p b.support≤B^2 :=
  cube_whole_support_norm p hp b |>.trans <| mul_le_mul hl hr (sq_nonneg _) hB |>.trans_eq (pow_two B).symm

end
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
open ConcretePrimeRowBridge (idealGenerator)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

def reopenedPhysicalSourceSum (pool : Finset ι) (Q : Finset (ι→₀ℕ))
    (labels : EisIdeals) (β : EisIdeal→(ι→₀ℕ)→ℂ)
    (source : CubeCoordinates ι→Finset ι→EisIdeal→ℂ) : ℂ :=
  ∑ b∈reopenedCubeFamily Q,∑ C∈(pool\b.support).powerset,∑ I∈labels,
    reopenedPairCoefficient β b C I*source b C I

def reopenedPhysicalCutoff (b : CubeCoordinates ι) (I : EisIdeal)
    (R : Finset ι→ℝ) (D : Finset ι) : Finset Eis :=
  childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent
    b.leftBit b.rightBit I) <| R D

def reopenedPhysicalRetained (pool : Finset ι) (b : CubeCoordinates ι) (C : Finset ι)
    (Ψ : Eis→*ℂ) (m : Eis) (I : EisIdeal)
    (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ)
    (K : ℝ) (R : Finset ι→ℝ) : ℂ :=
  canonicalCubeOuter p hp hcop hg b C Ψ Ψ m m (idealGenerator I)*
    ∑ D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
      (UniqueFactorizationMonoid.moebius <| ∏ i∈D,⟮p i⟯:ℂ)*
      ∑ h∈reopenedPhysicalCutoff p b I R D |>.erase 0,
        firstCubePhysicalMode p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
          (mark b.rightExponent) (mark b.leftExponent) W W Φ K
          (primeSubsetGenerator (spans p) D) h

theorem original_reopened_physical_split
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (hQ : ∀ v∈Q,v.support⊆pool)
    (labels : EisIdeals) (hlabels : ∀ I∈labels,I≠0)
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis)
    (mark : EisIdeal→(ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ)
    (K : ℝ) (hK : 0<K) (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (hR : ∀ b∈reopenedCubeFamily Q,∀ C∈(pool\b.support).powerset,∀ I∈labels,∀ D,0≤R b C I D) :
    (∑ I∈labels,∑' z:Eis,Φ (‖eisEmbedding z‖^2/K)*
      (‖varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I)
        (fun v U=>mark I v U*W (primeProductNorm p U)) z‖^2:ℝ)) =
    reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      canonicalCubeDualZero p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark I b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark I b.leftExponent U*W (primeProductNorm p U)) Φ K) +
    reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      reopenedPhysicalRetained p hp hcop hg pool b C Ψ m I (mark I) W Φ K <| R b C I) +
    reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      canonicalCubeDualTail p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark I b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark I b.leftExponent U*W (primeProductNorm p U)) Φ K
        <| reopenedPhysicalCutoff p b I <| R b C I) := by
  rw [varying_reopened_smoothed_source p hp hcop hg hinj hpr pool Q hQ labels β Ψ m]
  · unfold varyingCanonicalSourceTotal reopenedPhysicalSourceSum
    simp only [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro C hC
    apply Finset.sum_congr rfl
    intro I hI
    have hCb := Finset.disjoint_left.mpr fun i hi hib=>
        Finset.mem_sdiff.mp (Finset.mem_powerset.mp hC hi) |>.2 hib
    have he := canonical_first_physical_split p hp hcop hg hinj hc hpr pool b
      (reopenedCubeFamily_admissible Q b hb) C hCb Ψ Ψ m m I (hlabels I hI)
      (mark I b.rightExponent) (mark I b.leftExponent) W W Φ K hK (R b C I) <| hR b hb C hC I hI
    dsimp only at he
    rw [he]
    simp only [reopenedPhysicalRetained]
    rw [show reopenedPhysicalCutoff p b I (R b C I) =
      (fun D=>childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent
        b.leftBit b.rightBit I) <| R b C I D) from rfl]
    ring
  · exact hK

theorem rowFamilyEnergy_le_of_full_split (labels : EisIdeals)
    (P : EisIdeal→Eis→ℂ) (K : ℝ) (hK : 0<K) (A B C : ℂ)
    (he : (∑ I∈labels,∑' z:Eis,rowMajorant (‖eisEmbedding z‖^2/K)*(‖P I z‖^2:ℝ))=A+B+C) :
    CanonicalRowCompletion.rowFamilyEnergy labels P K ≤ ‖A‖+‖B‖+‖C‖ := by
  unfold CanonicalRowCompletion.rowFamilyEnergy
  simp only [nonzeroRowMajorantSum_eq_sub _ K hK,Finset.sum_sub_distrib,Complex.sub_re]
  rw [he]
  have hn : 0≤(∑ I∈labels,((‖P I 0‖^2:ℝ):ℂ)).re := by
    simp only [Complex.re_sum,Complex.ofReal_re]
    exact Finset.sum_nonneg fun I hI=>sq_nonneg _
  simp only [Complex.add_re]
  linarith [Complex.re_le_norm A,Complex.re_le_norm B,Complex.re_le_norm C]

theorem original_reopened_physical_energy
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (hQ : ∀ v∈Q,v.support⊆pool)
    (labels : EisIdeals) (hlabels : ∀ I∈labels,I≠0)
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis)
    (mark : EisIdeal→(ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ)
    (K : ℝ) (hK : 0<K) (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (hR : ∀ b∈reopenedCubeFamily Q,∀ C∈(pool\b.support).powerset,∀ I∈labels,∀ D,0≤R b C I D) :
    CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=>
      varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I)
        (fun v U=>mark I v U*W (primeProductNorm p U)) z) K ≤
    ‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
      canonicalCubeDualZero p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark I b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark I b.leftExponent U*W (primeProductNorm p U)) rowMajorant K‖ +
    ‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
      reopenedPhysicalRetained p hp hcop hg pool b C Ψ m I (mark I) W rowMajorant K <| R b C I‖ +
    ‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
      canonicalCubeDualTail p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark I b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark I b.leftExponent U*W (primeProductNorm p U)) rowMajorant K
        <| reopenedPhysicalCutoff p b I <| R b C I‖ := by
  apply rowFamilyEnergy_le_of_full_split labels _ K hK
  apply original_reopened_physical_split <;> assumption

end OAI.SevenEighths.InverseMoment
