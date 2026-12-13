module

public import OAI.NumberTheory.DirichletL.Descent.FirstOriginalProfileCells

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentFirstOriginalProfile
open scoped Classical SchwartzMap
open InverseMoment ActualEisensteinCubic SecondPassArithmetic
variable {ι : Type*} [DecidableEq ι]
variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
variable (hcop : CoprimeSpans p)
variable (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

def coefficient (Ψ : Eis→*ℂ) (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ) (negative : Bool)
    (x : OriginalIndex ι) : Finset ι→ℂ :=
  firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 negative Ψ m (divisorElement p x.1)
    (mark <| if negative then x.1.1.rightExponent else x.1.1.leftExponent) x.2

section
variable (β : EisIdeal→(ι→₀ℕ)→ℂ) (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (Ψ : Eis→*ℂ)
  (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ) (K : ℝ) (x : OriginalIndex ι)

def weight : ℂ :=
  retainedCubeWeight p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m
    (divisorElement p x.1) (firstOriginalWeight p β R x.1) x.2

def sourceSummand (j : FirstCommonIndex ι) : ℂ :=
  weight p hp hcop hg β R Ψ m x *
    firstCommonWeight p hg (coefficient p hp hcop hg Ψ m mark true x)
      (coefficient p hp hcop hg Ψ m mark false x) x.2.2 j *
    firstNormProfile (fun y=>star <| W y) W Φ (fun _ _=>1) K
      (firstCommonNorms p (leftNorm p x) (rightNorm p x) (commonNorm p x) (activeNorm p x)
        (divisorElement p x.1) x.2.2 j)

end

theorem original_retained_sum (pool : Finset ι) (Q : Finset (ι→₀ℕ))
    (labels : EisIdeals) (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis)
    (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ) (K Y : ℝ)
    (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ) (s : Fin 9→ℝ) (hs : ∀i,0<s i) :
    originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W Φ K Y R s=
      ∑x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y,
        ∑j∈firstCommonIndices pool,sourceSummand p hp hcop hg β R Ψ m mark W Φ K x j := by
  have hleft := ne_of_gt <| mul_pos (mul_pos (mul_pos (hs 0) <| hs 2) <| hs 5) <| hs 7
  have hright := ne_of_gt <| mul_pos (mul_pos (mul_pos (hs 1) <| hs 2) <| hs 5) <| hs 8
  simp only [originalRetainedFamily,firstFamilyPhysicalRows,firstBlockedPhysicalRows,
    Finset.mul_sum,sourceSummand,weight,coefficient,leftNorm,rightNorm,commonNorm,activeNorm,divisorElement,
    Bool.false_eq_true,ite_true,ite_false,one_mul]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro j hj
  simp only [firstNormProfile,mul_div_cancel₀ _ hleft,mul_div_cancel₀ _ hright]
  ring

end OAI.SevenEighths.InverseMomentFirstOriginalProfile

namespace OAI.SevenEighths.InverseMomentFirstLiveCaps
open scoped Classical SchwartzMap
open InverseMoment InverseMomentFirstOriginalProfile ActualEisensteinCubic FirstPassCubeLabels
open SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)

lemma factor_four_bound (a b c d L:ℝ)(ha:1≤a)(hb:1≤b)(hc:1≤c)(hd:1≤d)
    (h:a*b*c*d≤L): a≤L ∧ b≤L ∧ c≤L ∧ d≤L:=by
  have ha0 :=zero_le_one.trans ha
  have hb0 :=zero_le_one.trans hb
  have hc0 :=zero_le_one.trans hc
  have hd0 :=zero_le_one.trans hd
  have hab :=ha.trans <| le_mul_of_one_le_right ha0 hb
  have ha':a≤a*b*c*d:=le_trans
      (le_mul_of_one_le_right ha0 hb)
      <| le_trans (le_mul_of_one_le_right (mul_nonneg ha0 hb0) hc) <| le_mul_of_one_le_right (mul_nonneg (mul_nonneg ha0 hb0) hc0) hd
  have hb':b≤a*b*c*d:=le_trans
      (le_mul_of_one_le_left hb0 ha)
      <| le_trans (le_mul_of_one_le_right (mul_nonneg ha0 hb0) hc) <| le_mul_of_one_le_right (mul_nonneg (mul_nonneg ha0 hb0) hc0) hd
  have hc':c≤a*b*c*d:=le_trans (le_mul_of_one_le_left hc0 hab) <| le_mul_of_one_le_right (mul_nonneg (mul_nonneg ha0 hb0) hc0) hd
  exact ⟨ha'.trans h,hb'.trans h,hc'.trans h,le_mul_of_one_le_left hd0 (hab.trans <| le_mul_of_one_le_right (mul_nonneg ha0 hb0) hc) |>.trans h⟩

theorem first_profile_live_factors (W:ℝ→ℂ)(Φ:𝒮ℂ)(K L:ℝ)(q:Fin 9→ℝ)
    (hq:∀i,1≤q i)(hW:∀x,W x≠0→x≤L)
    (hn:firstNormProfile (fun y=>star <| W y) W Φ (fun _ _=>1) K q≠0):
    q 0≤L ∧ q 1≤L ∧ q 2≤L ∧ q 5≤L:=by
  have h₁:W (q 0*q 2*q 5*q 7)≠0:=by
    intro h
    apply hn
    simp [firstNormProfile,h]
  have h₂:W (q 1*q 2*q 5*q 8)≠0:=by
    intro h
    apply hn
    simp [firstNormProfile,h]
  have hb₁:=factor_four_bound (q 0) (q 2) (q 5) (q 7) L (hq _) (hq _) (hq _) (hq _) <| hW _ h₁
  have hb₂:=factor_four_bound (q 1) (q 2) (q 5) (q 8) L (hq _) (hq _) (hq _) (hq _) <| hW _ h₂
  grind

variable {ι:Type*}[DecidableEq ι]
    (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
    (hcop:CoprimeSpans p)
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem original_live_profile_caps
    (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)(Y:ℝ)
    (β:EisIdeal→(ι→₀ℕ)→ℂ)(cutoff:CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (Ψ:Eis→*ℂ)(m:Eis)(mark:(ι→₀ℕ)→Finset ι→ℂ)(W:ℝ→ℂ)(Φ:𝒮ℂ)(K L:ℝ)
    (hW:∀y,W y≠0→y≤L)(x:OriginalIndex ι)
    (hx:x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y)
    (j:FirstCommonIndex ι)
    (hn:sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K x j≠0):
    leftNorm p x≤L ∧ rightNorm p x≤L ∧ commonNorm p x≤L ∧ primeProductNorm p j.2.1≤L:=by
  have hq:∀i,1≤firstCommonNorms p (leftNorm p x) (rightNorm p x) (commonNorm p x) (activeNorm p x)
      (divisorElement p x.1) x.2.2 j i:=by
    have hs:=original_source_norms_ge_one p hp pool Q labels Y x hx
    intro i
    fin_cases i
    · exact hs 0
    · exact hs 1
    · exact hs 2
    · exact hs 3
    · exact hs 4
    · exact primeProductNorm_ge_one p hp _
    · exact hs 5
    · exact primeProductNorm_ge_one p hp _
    · exact primeProductNorm_ge_one p hp _
  exact first_profile_live_factors W Φ K L _ hq hW <| by
    intro hz
    exact hn <| by unfold sourceSummand;rw [hz,mul_zero]

end OAI.SevenEighths.InverseMomentFirstLiveCaps
