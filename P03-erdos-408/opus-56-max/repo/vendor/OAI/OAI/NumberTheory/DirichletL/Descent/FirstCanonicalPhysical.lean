module

public import OAI.NumberTheory.DirichletL.Descent.FirstMarkedColumns
public import OAI.NumberTheory.DirichletL.Descent.FirstPhysicalCommon

public section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open scoped SchwartzMap

open ConcreteTraceCRT (eisEmbedding)

noncomputable section

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀ i,p i≠0) [∀ i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem canonical_residual_mul_test (b) (C) (negative)
    (Ψ : O→*ℂ) (m f : O) (H test : Finset ι→ℂ) (N) :
    canonicalCubeResidual p hg b C negative Ψ m f (fun U=>H U*test U) N =
      canonicalCubeResidual p hg b C negative Ψ m f H N *
        test ((if negative then b.rightDivisor else b.leftDivisor)∪C ∪N) := by
  simp only [canonicalCubeResidual,originalLabelColumn,multiplicativeCoreColumn]
  ring

theorem actual_first_kernel_window_transport
    (F B) (v) (ε₁ ε₂)
    (C₁ C₂ A₁ A₂) (V₁ V₂)
    (hC₁ : ∀ N∈F.powerset,C₁ N=A₁ N*star (V₁ (columnLog p 1 N)))
    (hC₂ : ∀ N∈F.powerset,C₂ N=A₂ N*V₂ (columnLog p 1 N))
    (W) (K) (d h : O) :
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
  grind

theorem canonical_first_kernel_physical
    (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (hc : ∀ i,ringChar (O⧸Ideal.span {p i})≠2)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (pool) (b) (hb : b.Admissible)
    (C) (hC : Disjoint C b.support)
    (Ψ₁ Ψ₂ : O→*ℂ) (m₁ m₂ f : O) (H₁ H₂)
    (W₁ W₂ : ℝ→ℂ) (Φ) (K) (d h : O) :
    let F := pool\(b.support∪C)
    let A₁ := ‖eisEmbedding (aLabel p b.support b.rightBit)‖^2
    let A₂ := ‖eisEmbedding (aLabel p b.support b.leftBit)‖^2
    let B₁ := canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁
    let B₂ := canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂
    (‖eisEmbedding d‖^2:ℂ)⁻¹ * actualFirstKernel p hp hcop hg F b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
      (canonicalCubeResidual p hg b C true Ψ₁ m₁ f (fun U=>H₁ U*W₁ (primeProductNorm p U)))
      (canonicalCubeResidual p hg b C false Ψ₂ m₂ f (fun U=>H₂ U*W₂ (primeProductNorm p U)))
      Φ (fun _=>1) (fun _=>1) 1 1 K d h =
    (K:ℂ)*cubeBaseFactor p hp hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit d h *
      firstPhysicalCommonRows p hg F
        (cubeMinusCoefficient p hp hcop hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit B₁ d)
        (cubePlusCoefficient p hp hcop hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit B₂ d)
        (fun x=>star (W₁ x)) W₂ Φ A₁ A₂ (primeProductNorm p C)
        (primeProductNorm p (cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit)) K d h := by
  intro F A₁ A₂ B₁ B₂
  have hdis : Disjoint F (b.support∪C) := by
    apply Finset.disjoint_left.mpr
    grind
  have hwindow (negative : Bool) (Ψ : O→*ℂ) (m : O) (H : Finset ι→ℂ) (W : ℝ→ℂ)
      (N : Finset ι) (hN : N∈F.powerset) :
      canonicalCubeResidual p hg b C negative Ψ m f (fun U=>H U*W (primeProductNorm p U)) N =
      canonicalCubeResidual p hg b C negative Ψ m f H N *
        W (‖eisEmbedding (aLabel p b.support (if negative then b.rightBit else b.leftBit))‖^2 *
          primeProductNorm p C*Real.exp (columnLog p 1 N)) := by
    rw [canonical_residual_mul_test p hg, cube_whole_column_norm p b hb C N hC
      (hdis.mono_left (Finset.mem_powerset.mp hN)) negative]
    simp only [columnLog,div_one,Real.exp_log (primeProductNorm_pos p hp N)]
  rw [actual_first_kernel_window_transport p hp hcop hg F b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit _ _ B₁ B₂
    (fun y=>star (W₁ (A₁*primeProductNorm p C*Real.exp y)))
    (fun y=>W₂ (A₂*primeProductNorm p C*Real.exp y))
    (fun N hN=>by simpa only [star_star,ite_true,A₁,B₁] using hwindow true Ψ₁ m₁ H₁ W₁ N hN)
    (fun N hN=>by simpa  using hwindow false Ψ₂ m₂ H₂ W₂ N hN)]
  have hFB := (hdis.mono_right Finset.subset_union_left)
  let R := primeProductNorm p (cubeActiveSupport b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit)
  let H := fun N P => firstNormProfile (fun x=>star (W₁ x)) W₂ Φ (fun _ _ => 1) K
    ![A₁,A₂, primeProductNorm p C,‖eisEmbedding d‖^2,R,1,‖eisEmbedding h‖^2,primeProductNorm p N,primeProductNorm p P]
  calc
    _ = K * ∑ N ∈ F.powerset, ∑ P ∈ F.powerset, if Disjoint N P then
        H N P*threeGaussRowFactor p hp hcop hg N P b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit B₁ B₂ d h else 0 := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      apply Finset.sum_congr rfl
      intro P hP
      by_cases hd : Disjoint N P
      · simp only [hd,ite_true]
        simpa only [H,R,mul_assoc] using by
            have hNC : Disjoint N (cubeActiveSupport b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit) :=
              (hFB.mono_left (Finset.mem_powerset.mp hN)).mono_right (Finset.filter_subset _ _)
            have hPC : Disjoint P (cubeActiveSupport b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit) :=
              (hFB.mono_left (Finset.mem_powerset.mp hP)).mono_right (Finset.filter_subset _ _)
            have hs (S : Finset ι) : ‖eisEmbedding (∏ i ∈ S,p i)‖ =
                Real.sqrt (primeProductNorm p S) := by
              simp only [primeProductNorm,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
            unfold canonicalPairMode firstNormProfile
            simp only [columnLog,div_one,Real.exp_log (primeProductNorm_pos p hp _),
              Matrix.cons_val_zero,Fin.isValue,
              Finset.prod_const_one,one_mul,]
            rw [primeProductNorm_union p (N ∪ P) _ (Finset.disjoint_union_left.mpr ⟨hNC,hPC⟩),
              primeProductNorm_union p N P hd, Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hNC,hPC⟩),Finset.prod_union hd]
            simp only [map_mul,norm_mul,hs]
            rw [show K*‖eisEmbedding h‖^2 /
                (‖eisEmbedding d‖^2*(primeProductNorm p N*primeProductNorm p P*
                  primeProductNorm p (cubeActiveSupport b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit))) =
                K*‖eisEmbedding h‖^2 /
                (‖eisEmbedding d‖^2*primeProductNorm p (cubeActiveSupport b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit)*
                  primeProductNorm p N*primeProductNorm p P) from by ring]
            push_cast
            ring_nf
      grind
    _ = _ := by
      rw [actual_first_gauss_coupled_reindex p hp hcop hg hinj hc hpr F b.support hFB, mul_assoc]
      apply congrArg (fun z => K*(cubeBaseFactor p hp hg b.support (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit d h*z))
      unfold firstCoupledRayColumns firstPhysicalCommonRows
      apply Finset.sum_congr rfl
      intro r hr
      apply congrArg (fun z => OAI.RayFourExpansion.crossCoeff r.1 r.2*z)
      apply Finset.sum_congr rfl
      intro D hD
      apply congrArg (fun z => OAI.FirstCauchyArithmetic.supportMobius (fun i => Ideal.span {p i}) D *
        rowCoprimeMask (fun i => Ideal.span {p i}) D h*z)
      apply Finset.sum_congr rfl
      intro U hU
      apply Finset.sum_congr rfl
      intro V hV
      dsimp only [H]
      rw [firstNormProfile_actual_common p hp D U V (Finset.disjoint_of_subset_right
            (Finset.mem_powerset.mp hU) disjoint_sdiff_self_right) (Finset.disjoint_of_subset_right
            (Finset.mem_powerset.mp hV) disjoint_sdiff_self_right)]
      simp only [firstCommonCoefficient,R,mul_assoc]
