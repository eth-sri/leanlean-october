module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileLiveSource
public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileAssembly

@[expose] public noncomputable section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseMomentFirstOriginalProfile

open InverseMoment ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic InverseMomentFirstChildWindows InverseSecondSourceBlocks

local notation "O" => ActualEisensteinCubic.O

variable {ι : Type*} [DecidableEq ι]

variable (p : ι→O) [∀i,(Ideal.span {p i}).IsMaximal]

abbrev JointKey := SourceIndex × ℕ × ℕ

def jointKey (x : OriginalIndex ι) (j : FirstCommonIndex ι) : JointKey :=
  (sourceIndex (originalNorms p) x,dyadIndex (primeProductNorm p j.2.1),
    dyadIndex (InverseFirstGlobalCaps.jNorm p x.1))

def liveJointKeys (S) (pool)
    (term : OriginalIndex ι→FirstCommonIndex ι→ℂ)  :=
  ((S×ˢfirstCommonIndices pool).filter (fun x=>term x.1 x.2≠0)).image
    (fun x=>jointKey p x.1 x.2)

variable (hp : ∀i,p i≠0) (hcop : Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i}))) (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

lemma sourceSummand_zero_of_weight
    (β) (cutoff)
    (Ψ) (m) (mark) (W) (Φ) (K)
    (x) (j) (hx : firstOriginalWeight p β cutoff x.1 x.2=0) :
    sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K x j=0 := by
  simp [sourceSummand,weight,retainedCubeWeight,hx]

variable (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : Finset (Ideal O)) (β : Ideal O→(ι→₀ℕ)→ℂ) (cutoff : CubeCoordinates ι→Finset ι→Ideal O→Finset ι→ℝ) (Ψ : O→*ℂ) (m : O) (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝓢(ℝ,ℂ)) (K Y : ℝ)

lemma joint_cell_eq_refined
    (k) :
    let S := firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y
    let term := sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K
    (∑x∈S,∑j∈firstCommonIndices pool,if jointKey p x j=k then term x j else 0)=
      ∑x∈refinedSource p pool Q labels β cutoff Y k.1 (labelGate p k.2.2),
        ∑j∈firstCommonIndices pool,commonSelector p (fun _=>1) k.2.1 j.2.1*term x j := by
  intro S term
  simp only [refinedSource,sourceCell,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hw : firstOriginalWeight p β cutoff x.1 x.2=0
  · simp [show ∀j,term x j=0 by grind [sourceSummand_zero_of_weight],hw]
  · by_cases hs : sourceIndex (originalNorms p) x=k.1
    · by_cases hj : dyadIndex (InverseFirstGlobalCaps.jNorm p x.1)=k.2.2
      · simp [jointKey,hs,hj,labelGate,hw,Prod.ext_iff,commonSelector,ite_mul]
      · simp [jointKey,hs,hj,labelGate,Prod.ext_iff]
    · simp [jointKey,hs,Prod.ext_iff]

theorem original_retained_joint_partition
    (s) (hs : ∀i,0<s i) :
    let S := firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y
    let term := sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K
    originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff s=
      ∑k∈liveJointKeys p S pool term,
        ∑x∈refinedSource p pool Q labels β cutoff Y k.1 (labelGate p k.2.2),
          ∑j∈firstCommonIndices pool,commonSelector p (fun _=>1) k.2.1 j.2.1*term x j := by
  intro S term
  rw [show originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y cutoff s= ∑x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y, ∑j∈firstCommonIndices pool,sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K x j by
      simp only [originalRetainedFamily,firstFamilyPhysicalRows,firstBlockedPhysicalRows,
        Finset.mul_sum,sourceSummand,weight,coefficient,leftNorm,rightNorm,commonNorm,activeNorm,divisorElement,
        Bool.false_eq_true,ite_true,ite_false,one_mul]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro j hj
      simp only [firstNormProfile,mul_div_cancel₀ _ (ne_of_gt (mul_pos (mul_pos (mul_pos (hs 0) (hs 2)) (hs 5)) (hs 7))),mul_div_cancel₀ _ (ne_of_gt (mul_pos (mul_pos (mul_pos (hs 1) (hs 2)) (hs 5)) (hs 8)))]
      ring,
    show ∑x∈S,∑j∈firstCommonIndices pool,term x j = ∑k∈liveJointKeys p S pool term,∑x∈S,∑j∈firstCommonIndices pool, if jointKey p x j=k then term x j else 0 by
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hz : term x j=0
        · simp [hz]
        · simp [show jointKey p x j∈liveJointKeys p S pool term from Finset.mem_image.mpr ⟨(x,j),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hj⟩,hz⟩,rfl⟩]]
  apply Finset.sum_congr rfl
  intro k hk
  exact joint_cell_eq_refined p hp hcop hg pool Q labels β cutoff Ψ m mark W Φ K Y k
