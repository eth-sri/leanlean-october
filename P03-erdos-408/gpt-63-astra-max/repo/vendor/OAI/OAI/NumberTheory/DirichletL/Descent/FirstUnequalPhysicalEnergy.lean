module

public import OAI.NumberTheory.DirichletL.Descent.FirstWholeCubePriority

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open JointLogSeparation MeasureTheory
variable {ι κ : Type*} [DecidableEq ι]
  (p : ι → Eis) [MaximalSpans p]
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

theorem first_family_integral_of_two_energies (source : Finset κ) (F : Finset ι)
    (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (ω₁ ω₂ : ℝ → ℂ) (A₁ A₂ C R : κ → ℝ) (d h : κ → Eis)
    (s : Fin 9 → ℝ) (density : Frequency × (Fin 9 → ℝ) → ℂ)
    (J : ℕ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hDensity : Integrable fun z : Frequency × (Fin 9 → ℝ) =>
      tripleHeight J z.1*coordinateHeight J z.2*‖density z‖)
    (hleft : ∀ z : Frequency × (Fin 9 → ℝ),
      firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7)
        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) h ≤
        B₁*(tripleHeight J z.1*coordinateHeight J z.2))
    (hright : ∀ z : Frequency × (Fin 9 → ℝ),
      firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8)
        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) h ≤
        B₂*(tripleHeight J z.1*coordinateHeight J z.2)) :
    ‖∫ z : Frequency × (Fin 9 → ℝ),density z *
      firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z‖ ≤
    (Real.sqrt B₁*Real.sqrt B₂)*∫ z : Frequency × (Fin 9 → ℝ),tripleHeight J z.1*coordinateHeight J z.2*‖density z‖ := by
  have hb (z : Frequency × (Fin 9 → ℝ)) :
      ‖firstFamilySeparatedRow p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z‖ ≤
      (Real.sqrt B₁*Real.sqrt B₂)*(tripleHeight J z.1*coordinateHeight J z.2) := by
    apply (first_family_cauchy p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s z).trans
    apply (mul_le_mul (Real.sqrt_le_sqrt <| hleft z) (Real.sqrt_le_sqrt <| hright z)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
    rw [Real.sqrt_mul hB₁,Real.sqrt_mul hB₂]
    trans (Real.sqrt B₁*Real.sqrt B₂)*(Real.sqrt <| tripleHeight J z.1*coordinateHeight J z.2)^2
    · ring
    · rw [Real.sq_sqrt];unfold tripleHeight coordinateHeight;positivity
  exact le_of_le_of_eq (by
      apply norm_integral_le_of_norm_le <| hDensity.const_mul _
      filter_upwards with z
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)).trans_eq <| by ring)
    <| integral_const_mul _ _

open scoped SchwartzMap
open FirstPassCubeLabels

theorem actual_first_family_two_energies (hp : ∀ i,p i ≠ 0)
    (source : Finset κ) (F : Finset ι) (selector C₁ C₂ : κ → Finset ι → ℂ) (w : κ → ℂ)
    (W₁ W₂ ω₁ ω₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (V : Fin 9 → ℝ → ℂ)
    (A₁ A₂ C R : κ → ℝ) (K L : ℝ) (d h : κ → Eis) (s : Fin 9 → ℝ)
    (hpos : ∀ x∈source,0 < A₁ x ∧ 0 < A₂ x ∧ 0 < C x ∧ 0 < R x ∧ d x ≠ 0 ∧ h x ≠ 0)
    (hs : ∀ i,0 < s i) (density : Frequency × (Fin 9 → ℝ) → ℂ) (hDensity : Integrable density)
    (hsep : ∀ y : Fin 9 → ℝ,
      (Real.exp <| -(9/2:ℝ)*L:ℂ)*firstPoissonProfile W₁ W₂ Φ V
        (K*s 6/(s 3*s 4*s 5^2*s 7*s 8)) y =
      ∫ z : Frequency × (Fin 9 → ℝ),density z*
        pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope y z.1 z.2)
    (hω₁ : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      W₁ (A₁ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.1/(s 0*s 2*s 5*s 7)) ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) = 1)
    (hω₂ : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      W₂ (A₂ x*C x*primeProductNorm p j.2.1*primeProductNorm p j.2.2.2/(s 1*s 2*s 5*s 8)) ≠ 0 →
      ω₂ (primeProductNorm p j.2.2.2/s 8) = 1)
    (hcut : ∀ x∈source,∀ j∈firstCommonIndices F,
      selector x j.2.1*firstCommonWeight p hg (C₁ x) (C₂ x) (h x) j ≠ 0 →
      ω₁ (primeProductNorm p j.2.2.1/s 7) ≠ 0 → ω₂ (primeProductNorm p j.2.2.2/s 8) ≠ 0 →
      ∀ i,V i (firstRelativeLog (firstCommonNorms p (A₁ x) (A₂ x) (C x) (R x) (d x) (h x) j) s i) = 1)
    (J : ℕ) (B₁ B₂ : ℝ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hWeighted : Integrable fun z : Frequency × (Fin 9 → ℝ) =>
      tripleHeight J z.1*coordinateHeight J z.2*‖density z‖)
    (hleft : ∀ z : Frequency × (Fin 9 → ℝ),
      firstFamilyEnergy p hg source F selector C₁ w true ω₁ (s 7)
        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7) h ≤
        B₁*(tripleHeight J z.1*coordinateHeight J z.2))
    (hright : ∀ z : Frequency × (Fin 9 → ℝ),
      firstFamilyEnergy p hg source F selector C₂ w false ω₂ (s 8)
        (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8) h ≤
        B₂*(tripleHeight J z.1*coordinateHeight J z.2)) :
    ‖firstFamilyPhysicalRows p hg source F selector C₁ C₂ w W₁ W₂ Φ A₁ A₂ C R K d h s‖ ≤
      Real.exp ((9/2:ℝ)*L)/firstRootScale s*
        (Real.sqrt B₁*Real.sqrt B₂*∫ z : Frequency × (Fin 9 → ℝ),tripleHeight J z.1*coordinateHeight J z.2*‖density z‖) := by
  have he := actual_first_balanced_family p hg hp source F selector C₁ C₂ w
    W₁ W₂ ω₁ ω₂ Φ V A₁ A₂ C R K L d h s hpos hs density hDensity hsep hω₁ hω₂ hcut
  have hb := first_family_integral_of_two_energies p hg source F selector C₁ C₂ w ω₁ ω₂ A₁ A₂ C R d h s
    density J B₁ B₂ hB₁ hB₂ hWeighted hleft hright
  have hn := congrArg norm he
  conv_lhs at hn => rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| Real.exp_pos _]
  conv_rhs at hn => rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos <| firstRootScale_pos s hs]
  have hexp : Real.exp ((9/2:ℝ)*L)*Real.exp (-(9/2:ℝ)*L) = 1 := by
    rw [←Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hn' := congrArg (Real.exp ((9/2:ℝ)*L)*·) hn
  rw [←mul_assoc,hexp,one_mul, ←mul_assoc,←div_eq_mul_inv] at hn'
  rw [hn']
  exact mul_le_mul_of_nonneg_left hb <| by have := firstRootScale_pos s hs; positivity

end

section
open scoped Classical
open SecondPassArithmetic
variable {ι κ:Type*} [DecidableEq ι] [DecidableEq κ]

def firstGlobalRetainedSource (p:ι→Eis) (outer:Finset κ)
    (labels:κ→EisIdeals) (cube:κ→CubeCoordinates ι) (Y:ℝ):
    Finset (Σ _ : κ,EisIdeal×Eis):=
  outer.sigma fun k=>firstRetainedSource p (labels k) (cube k) Y

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
variable {ι : Type*} [DecidableEq ι]

abbrev FirstOriginalOuter (ι : Type*) := Σ _ : CubeCoordinates ι,Σ _ : Finset ι,Finset ι

section
variable (pool : Finset ι) (Q : Finset (ι→₀ℕ))

def firstOriginalOuter : Finset <| FirstOriginalOuter ι :=
  reopenedCubeFamily Q |>.sigma fun b=>(pool\b.support).powerset.sigma
    fun C=>(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset

lemma mem_firstOriginalOuter (k : FirstOriginalOuter ι) :
    k∈firstOriginalOuter pool Q ↔ k.1∈reopenedCubeFamily Q ∧ k.2.1∈(pool\k.1.support).powerset ∧
      k.2.2∈(k.2.1∪cubePrincipalSupport k.1.support k.1.leftExponent k.1.rightExponent k.1.leftBit k.1.rightBit).powerset := by
  simp [firstOriginalOuter]

end

lemma retained_cutoff_enlargement (E : Eis) (hE : E≠0) (R Y : ℝ) (hRY : R≤Y) (f : Eis→ℂ) :
    (∑h∈childFrequencyBall E R |>.erase 0,f h)=
      ∑h∈nonzeroChildFrequencyBall E Y,(if h∈childFrequencyBall E R then (1:ℂ) else 0)*f h := by
  have hsub : (childFrequencyBall E R).erase 0⊆nonzeroChildFrequencyBall E Y := by
    intro h hh
    rcases Finset.mem_erase.mp hh with ⟨hn,hm⟩
    exact Finset.mem_erase.mpr ⟨hn,mem_childFrequencyBall E hE Y h |>.mpr
      <| mem_childFrequencyBall E hE R h |>.mp hm |>.trans hRY⟩
  exact Eq.trans (by
      simp)
    <| Finset.sum_subset hsub <| by
      intro h hh hn
      have hne := Finset.mem_erase.mp hh |>.1
      simp_all

variable (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

section
variable (β : EisIdeal→(ι→₀ℕ)→ℂ) (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
  (k : FirstOriginalOuter ι) (x : EisIdeal×Eis)

def firstOriginalWeight : ℂ :=
  reopenedPairCoefficient β k.1 k.2.1 x.1 *
    (UniqueFactorizationMonoid.moebius <| ∏i∈k.2.2,⟮p i⟯:ℂ) *
    (if x.2∈reopenedPhysicalCutoff p k.1 x.1 (R k.1 k.2.1 x.1) k.2.2 then 1 else 0)

omit [∀ (i : ι), ⟮p i⟯.IsMaximal] in
lemma firstOriginalWeight_norm_le :
    ‖firstOriginalWeight p β R k x‖≤‖reopenedPairCoefficient β k.1 k.2.1 x.1‖ := by
  unfold firstOriginalWeight
  split_ifs
  · simp only [mul_one,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      <| CubicEisenstein.norm_ideal_moebius_le_one _
  · simp

end

theorem original_retained_global_index
    (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals) (hlabels : ∀I∈labels,I≠0)
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis)
    (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ) (K Y : ℝ)
    (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (hRY : ∀k∈firstOriginalOuter pool Q,∀f∈labels,R k.1 k.2.1 f k.2.2≤Y) :
    reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      reopenedPhysicalRetained p hp hcop hg pool b C Ψ m I mark W Φ K <| R b C I) =
    ∑x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y,
      firstOriginalWeight p β R x.1 x.2 *
      canonicalCubeOuter p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator x.2.1)*
      firstCubePhysicalMode p hp hcop hg pool x.1.1 x.1.2.1 Ψ Ψ m m
        (ConcretePrimeRowBridge.idealGenerator x.2.1) (mark x.1.1.rightExponent) (mark x.1.1.leftExponent)
        W W Φ K (primeSubsetGenerator (spans p) x.1.2.2) x.2.2 := by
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
  have hE := firstPhysicalMultiplier_ne_zero p hp b.support b.leftExponent b.rightExponent
    b.leftBit b.rightBit f <| hlabels f hf
  have hRY' := hRY ⟨b,⟨C,D⟩⟩ (mem_firstOriginalOuter pool Q _ |>.mpr ⟨hb,hC,hD⟩) f hf
  rw [show reopenedPhysicalCutoff p b f (R b C f) D=
    childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent b.rightExponent b.leftBit b.rightBit f) (R b C f D) from rfl,
    retained_cutoff_enlargement _ hE _ Y hRY']
  apply Finset.sum_congr rfl
  intro h hh
  simp only [firstOriginalWeight,reopenedPhysicalCutoff]
  ac_rfl

end
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem firstCubePhysicalMode_fixed_pool (pool : Finset ι) (b : CubeCoordinates ι) (C : Finset ι)
    (Ψ₁ Ψ₂ : Eis→*ℂ) (m₁ m₂ d : Eis) (H₁ H₂ : Finset ι→ℂ)
    (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (K : ℝ) (x : EisIdeal×Eis) :
    firstCubePhysicalMode p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
      (ConcretePrimeRowBridge.idealGenerator x.1) H₁ H₂ W₁ W₂ Φ K d x.2=
    (K:ℂ)*cubeBaseFactor p hp hg b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit d x.2 *
      firstPhysicalCommonRows p hg pool
        (firstCanonicalCoefficient p hp hcop hg b C true Ψ₁ m₁ d H₁ x)
        (firstCanonicalCoefficient p hp hcop hg b C false Ψ₂ m₂ d H₂ x)
        (fun y=>star <| W₁ y) W₂ Φ
        (‖eisEmbedding <| aLabel p b.support b.rightBit‖^2)
        (‖eisEmbedding <| aLabel p b.support b.leftBit‖^2)
        (primeProductNorm p C)
        (primeProductNorm p <| cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit) K d x.2 := by
  change _*firstPhysicalCommonRows p hg (pool\(b.support∪C))
      (firstCanonicalCoefficient p hp hcop hg b C true Ψ₁ m₁ d H₁ x)
      (firstCanonicalCoefficient p hp hcop hg b C false Ψ₂ m₂ d H₂ x) _ _ _ _ _ _ _ _ _ _ = _
  apply congrArg fun z =>
    (K : ℂ) * cubeBaseFactor p hp hg b.support
      (fun i => b.leftExponent i + b.rightExponent i) b.leftBit b.rightBit d x.2 * z
  apply firstPhysicalCommonRows_fixed_pool p hg _ pool Finset.sdiff_subset
  · intro U hU hn
    apply firstCanonicalCoefficient_zero_overlap p hp hcop hg
    intro hd
    apply hn
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hU hi,Finset.disjoint_left.mp hd hi⟩
  · intro U hU hn
    apply firstCanonicalCoefficient_zero_overlap p hp hcop hg
    intro hd
    apply hn
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hU hi,Finset.disjoint_left.mp hd hi⟩

theorem original_retained_global_family
    (pool : Finset ι) (Q : Finset (ι→₀ℕ)) (labels : EisIdeals) (hlabels : ∀I∈labels,I≠0)
    (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis)
    (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ) (K Y : ℝ)
    (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
    (hRY : ∀k∈firstOriginalOuter pool Q,∀f∈labels,R k.1 k.2.1 f k.2.2≤Y)
    (s : Fin 9→ℝ) (hs : ∀i,0<s i) :
    reopenedPhysicalSourceSum pool Q labels β (fun b C I=>
      reopenedPhysicalRetained p hp hcop hg pool b C Ψ m I mark W Φ K <| R b C I) =
    (K:ℂ)*firstFamilyPhysicalRows p hg
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (·.1) Y) pool
      (fun _ _=>1)
      (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 true Ψ m
        (primeSubsetGenerator (spans p) x.1.2.2) (mark x.1.1.rightExponent) x.2)
      (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 false Ψ m
        (primeSubsetGenerator (spans p) x.1.2.2) (mark x.1.1.leftExponent) x.2)
      (fun x=>retainedCubeWeight p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m
        (primeSubsetGenerator (spans p) x.1.2.2) (firstOriginalWeight p β R x.1) x.2)
      (fun y=>star <| W <| s 0*s 2*s 5*s 7*y) (fun y=>W <| s 1*s 2*s 5*s 8*y) Φ
      (fun x=>‖eisEmbedding <| aLabel p x.1.1.support x.1.1.rightBit‖^2)
      (fun x=>‖eisEmbedding <| aLabel p x.1.1.support x.1.1.leftBit‖^2)
      (primeProductNorm p ·.1.2.1)
      (fun x=>primeProductNorm p <| cubeActiveSupport x.1.1.support
        (fun i=>x.1.1.leftExponent i+x.1.1.rightExponent i) x.1.1.leftBit x.1.1.rightBit) K
      (primeSubsetGenerator (spans p) ·.1.2.2) (·.2.2) s := by
  rw [original_retained_global_index p hp hcop hg pool Q labels hlabels β Ψ m mark W Φ K Y R hRY]
  have hleft := mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt <| hs 0) <| ne_of_gt <| hs 2) <| ne_of_gt <| hs 5) <| ne_of_gt <| hs 7
  have hright := mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt <| hs 1) <| ne_of_gt <| hs 2) <| ne_of_gt <| hs 5) <| ne_of_gt <| hs 8
  have hw₁ : (fun y=>star <| W <| s 0*s 2*s 5*s 7*(y/(s 0*s 2*s 5*s 7)))=fun y=>star <| W y := by
    funext y
    rw [mul_div_cancel₀ _ hleft]
  simp only [firstFamilyPhysicalRows,Finset.mul_sum,hw₁,show (fun y=>W <| s 1*s 2*s 5*s 8*(y/(s 1*s 2*s 5*s 8)))=W by
    funext y
    rw [mul_div_cancel₀ _ hright]]
  apply Finset.sum_congr rfl
  intro x hx
  rw [first_unblocked_physical,firstCubePhysicalMode_fixed_pool p hp hcop hg]
  unfold retainedCubeWeight
  ring

open ConcretePrimeRowBridge (idealGenerator)

variable (hinj : Function.Injective <| spans p)
  (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)
  (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (pool : Finset ι) (Q : Finset (ι→₀ℕ))
  (hQ : ∀v∈Q,v.support⊆pool) (labels : EisIdeals) (hlabels : ∀I∈labels,I≠0)
  (β : EisIdeal→(ι→₀ℕ)→ℂ) (Ψ : Eis→*ℂ) (m : Eis) (mark : (ι→₀ℕ)→Finset ι→ℂ) (W : ℝ→ℂ) (Φ : 𝒮ℂ)
  (K Y : ℝ) (hK : 0<K) (R : CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→ℝ)
  (hR : ∀ b∈reopenedCubeFamily Q,∀ C∈(pool\b.support).powerset,∀ I∈labels,∀ D,0≤R b C I D)
  (hRY : ∀k∈firstOriginalOuter pool Q,∀f∈labels,R k.1 k.2.1 f k.2.2≤Y) (s : Fin 9→ℝ)

def originalRetainedFamily : ℂ :=
  firstFamilyPhysicalRows p hg
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun k=>k.1) Y) pool
      (fun _ _=>1)
      (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 true Ψ m
        (primeSubsetGenerator (spans p) x.1.2.2) (mark x.1.1.rightExponent) x.2)
      (fun x=>firstCanonicalCoefficient p hp hcop hg x.1.1 x.1.2.1 false Ψ m
        (primeSubsetGenerator (spans p) x.1.2.2) (mark x.1.1.leftExponent) x.2)
      (fun x=>retainedCubeWeight p hp hcop hg x.1.1 x.1.2.1 Ψ Ψ m m
        (primeSubsetGenerator (spans p) x.1.2.2) (firstOriginalWeight p β R x.1) x.2)
      (fun y=>star <| W <| s 0*s 2*s 5*s 7*y) (fun y=>W <| s 1*s 2*s 5*s 8*y) Φ
      (fun x=>‖eisEmbedding <| aLabel p x.1.1.support x.1.1.rightBit‖^2)
      (fun x=>‖eisEmbedding <| aLabel p x.1.1.support x.1.1.leftBit‖^2)
      (fun x=>primeProductNorm p x.1.2.1)
      (fun x=>primeProductNorm p <| cubeActiveSupport x.1.1.support
        (fun i=>x.1.1.leftExponent i+x.1.1.rightExponent i) x.1.1.leftBit x.1.1.rightBit) K
      (fun x=>primeSubsetGenerator (spans p) x.1.2.2) (fun x=>x.2.2) s

include hinj hc hpr hQ hlabels hK hR hRY in
theorem original_global_physical_energy (hs : ∀i,0<s i) :
    CanonicalRowCompletion.rowFamilyEnergy labels (fun I z=>
      varyingReopenedRow p hp hcop hg pool Q (β I) Ψ m (idealGenerator I)
        (fun v U=>mark v U*W (primeProductNorm p U)) z) K ≤
    ‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
      canonicalCubeDualZero p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark b.leftExponent U*W (primeProductNorm p U)) rowMajorant K‖ +
    K*‖originalRetainedFamily p hp hcop hg pool Q labels β Ψ m mark W rowMajorant K Y R s‖ +
    ‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
      canonicalCubeDualTail p hp hcop hg pool b C Ψ Ψ m m (idealGenerator I)
        (fun U=>mark b.rightExponent U*W (primeProductNorm p U))
        (fun U=>mark b.leftExponent U*W (primeProductNorm p U)) rowMajorant K
        <| reopenedPhysicalCutoff p b I <| R b C I‖ := by
  have he := original_reopened_physical_energy p hp hcop hg hinj hc hpr pool Q hQ labels hlabels
    β Ψ m (fun _=>mark) W K hK R hR
  rw [original_retained_global_family p hp hcop hg pool Q labels hlabels β Ψ m mark W rowMajorant K Y R hRY s hs] at he
  simpa only [originalRetainedFamily,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK] using he

end OAI.SevenEighths.InverseMoment
