module

public import OAI.NumberTheory.DirichletL.Descent.FirstGlobalSourcePhysical
public import OAI.NumberTheory.DirichletL.Descent.ReopenedPhysicalEnergy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open scoped SchwartzMap

open ConcreteTraceCRT (eisEmbedding)

open ConcretePrimeRowBridge (idealGenerator)

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]
  (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]
  (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

def originalRetainedFamily
    (pool) (Q) (labels)
    (β) (Ψ) (m)
    (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ) (K Y)
    (R) (s)  :=
  firstFamilyPhysicalRows p hg
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun k=>k.1) Y) pool
      (fun _ _=>1)
      (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 true Ψ m
        (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (mark x.1.1.rightExponent) x.2)
      (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 false Ψ m
        (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (mark x.1.1.leftExponent) x.2)
      (fun x=>retainedCubeWeight p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m
        (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (firstOriginalWeight p β R x.1) x.2)
      (fun y=>star (W (s 0*s 2*s 5*s 7 *y))) (fun y=>W (s 1*s 2*s 5*s 8 *y)) Φ
      (fun x=>‖eisEmbedding (aLabel p x.1.1.support x.1.1.rightBit)‖^2)
      (fun x=>‖eisEmbedding (aLabel p x.1.1.support x.1.1.leftBit)‖^2)
      (fun x=>primeProductNorm p x.1.2.1)
      (fun x=>primeProductNorm p (cubeActiveSupport x.1.1.support
        (fun i=>x.1.1.leftExponent i+x.1.1.rightExponent i) x.1.1.leftBit x.1.1.rightBit)) K
      (fun x=>primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (fun x=>x.2.2) s

theorem original_global_physical_energy
    (hinj : Function.Injective (fun i=>Ideal.span {p i}))
    (hc : ∀ i,ringChar (O⧸Ideal.span {p i})≠2)
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (pool) (Q) (hQ : ∀v∈Q,v.support⊆pool)
    (labels) (hlabels : ∀I∈labels,I≠0)
    (β) (Ψ) (m)
    (mark) (W) (K Y) (hK : 0<K)
    (R)
    (hR : ∀ b∈reopenedCubeFamily Q,∀ C∈(pool\b.support).powerset,∀ I∈labels,∀ D,0≤R b C I D)
    (hRY : ∀k∈firstOriginalOuter pool Q,∀f∈labels,R k.1 k.2.1 f k.2.2≤Y)
    (s) (hs : ∀i,0<s i) :
    CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=>
      varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I)
        (fun v U=>mark v U*W (primeProductNorm p U)) z) K ≤
    ‖reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      canonicalCubeDualZero p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark b.leftExponent U*W (primeProductNorm p U)) rowMajorant K)‖ +
    K*‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W rowMajorant K Y R s‖ +
    ‖reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      canonicalCubeDualTail p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark b.leftExponent U*W (primeProductNorm p U)) rowMajorant K
        (reopenedPhysicalCutoff p b I (R b C I)))‖ := by
  have he := by
      apply rowFamilyEnergy_le_of_full_split labels _ K hK
      exact original_reopened_physical_split p hp hcop hg hinj hc hpr pool Q hQ labels hlabels
        β Ψ m (fun _=>mark) W rowMajorant K hK R hR
  rw [show reopenedPhysicalSourceSum pool Q labels β (fun b C I=> reopenedPhysicalRetained p hp hcop hg pool b C Ψ m I mark W rowMajorant K (R b C I)) = (K:ℂ)*firstFamilyPhysicalRows p hg (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun k=>k.1) Y) pool (fun _ _=>1) (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 true Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (mark x.1.1.rightExponent) x.2) (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 false Ψ m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (mark x.1.1.leftExponent) x.2) (fun x=>retainedCubeWeight p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (firstOriginalWeight p β R x.1) x.2) (fun y=>star (W (s 0*s 2*s 5*s 7 *y))) (fun y=>W (s 1*s 2*s 5*s 8 *y)) rowMajorant (fun x=>‖eisEmbedding (aLabel p x.1.1.support x.1.1.rightBit)‖^2) (fun x=>‖eisEmbedding (aLabel p x.1.1.support x.1.1.leftBit)‖^2) (fun x=>primeProductNorm p x.1.2.1) (fun x=>primeProductNorm p (cubeActiveSupport x.1.1.support (fun i=>x.1.1.leftExponent i+x.1.1.rightExponent i) x.1.1.leftBit x.1.1.rightBit)) K (fun x=>primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) (fun x=>x.2.2) s by
      rw [show reopenedPhysicalSourceSum pool Q labels β (fun b C I=> reopenedPhysicalRetained p hp hcop hg pool b C Ψ m I mark W rowMajorant K (R b C I)) = ∑x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun k=>k.1) Y, firstOriginalWeight p β R x.1 x.2 * canonicalCubeOuter p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator x.2.1)* firstCubePhysicalMode p hp hcop hg pool x.1.1 x.1.2.1 Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator x.2.1) (mark x.1.1.rightExponent) (mark x.1.1.leftExponent) W W rowMajorant K (primeSubsetGenerator (fun i=>Ideal.span {p i}) x.1.2.2) x.2.2 by
          simp only [firstGlobalRetainedSource,firstOriginalOuter,Finset.sum_sigma,sum_firstRetainedSource]
          unfold reopenedPhysicalSourceSum reopenedPhysicalRetained
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro C hC
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro D hD
          apply Finset.sum_congr rfl
          intro f hf
          rw [show reopenedPhysicalCutoff p b f (R b C f) D=
            childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit f) (R b C f D) from rfl, retained_cutoff_enlargement _ (firstPhysicalMultiplier_ne_zero p hp b.support b.leftExponent b.rightExponent
                  b.leftBit b.rightBit f (hlabels f hf)) _ Y (hRY ⟨b,⟨C,D⟩⟩ ((mem_firstOriginalOuter pool Q _).mpr ⟨hb,hC,hD⟩) f hf)]
          apply Finset.sum_congr rfl
          intro h hh
          simp only [firstOriginalWeight,reopenedPhysicalCutoff]
          ac_rfl]
      have hleft : s 0*s 2*s 5*s 7≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (hs 0)) (ne_of_gt (hs 2))) (ne_of_gt (hs 5))) (ne_of_gt (hs 7))
      have hright : s 1*s 2*s 5*s 8≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt (hs 1)) (ne_of_gt (hs 2))) (ne_of_gt (hs 5))) (ne_of_gt (hs 8))
      simp only [firstFamilyPhysicalRows,Finset.mul_sum,show (fun y=>star (W (s 0*s 2*s 5*s 7 *(y/(s 0*s 2*s 5*s 7)))))=fun y=>star (W y) by
          funext y
          grind,show (fun y=>W (s 1*s 2*s 5*s 8 *(y/(s 1*s 2*s 5*s 8))))=W by
          funext y
          grind]
      apply Finset.sum_congr rfl
      intro x hx
      rw [first_unblocked_physical,firstCubePhysicalMode_fixed_pool p hp hcop hg]
      unfold retainedCubeWeight
      ring] at he
  simpa only [originalRetainedFamily,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK] using he
