module

public import OAI.NumberTheory.DirichletL.Descent.PrincipalSelectorMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic EisensteinSchwartzPoisson
open ConcreteTraceCRT (eisEmbedding)

section
variable {ι : Type*} [DecidableEq ι]
  (p : ι→Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
  (hinj : Function.Injective <| spans p)
  (hc : ∀ i,ringChar (Eis⧸⟮p i⟯)≠2)

include hinj hc in
theorem first_variable_zero_common_bound
    (pool : Finset ι) (b : CubeCoordinates ι) (labels : EisIdeals)
    (a : Finset ι→EisIdeal→ℂ) (Ψ₁ Ψ₂ : Eis→*ℂ)
    (hΨ₁ : ∀u,‖Ψ₁ u‖≤1) (hΨ₂ : ∀u,‖Ψ₂ u‖≤1)
    (m₁ m₂ : Eis) (H₁ H₂ : Finset ι→ℂ) (W : 𝒮ℂ)
    (Γ G₁ G₂ L K : ℝ) (hΓ : 0≤Γ) (hG₁ : 0≤G₁) (hG₂ : 0≤G₂) (hL : 0<L)
    (ha : ∀C∈(pool\b.support).powerset,∀I∈labels,‖a C I‖≤Γ)
    (hH₁ : ∀U,‖H₁ U‖≤G₁) (hH₂ : ∀U,‖H₂ U‖≤G₂) (hsupp : ∀U,H₁ U≠0→primeProductNorm p U≤L) :
    ‖∑C∈(pool\b.support).powerset,∑I∈labels,a C I*
      canonicalCubeDualZero p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
        (ConcretePrimeRowBridge.idealGenerator I)
        H₁ H₂ W K‖≤
      if cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit=∅ then
        128*L*(labels.card:ℝ)*(Γ*(G₁*G₂*|K| *‖paperRadialFourier W 0‖)) else 0 := by
  let z (C:Finset ι) (I:EisIdeal):ℂ:=canonicalCubeDualZero p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
    (ConcretePrimeRowBridge.idealGenerator I)
    H₁ H₂ W K
  let Q :=Γ*(G₁*G₂*|K| *‖paperRadialFourier W 0‖)
  have hQ:0≤Q:=by dsimp [Q];positivity
  have heq : (∑C∈(pool\b.support).powerset,∑I∈labels,a C I*z C I)=
      ∑C∈boundedPrimeSupports p (pool\b.support) L,∑I∈labels,a C I*z C I := by
    symm
    apply Finset.sum_subset <| Finset.filter_subset _ _
    intro C hC hnot
    apply Finset.sum_eq_zero
    intro I hI
    have hz : H₁ (b.rightDivisor∪C)=0 := by
      by_contra hh
      exact (fun h=>hnot <| Finset.mem_filter.mpr ⟨hC,h⟩) <| primeProductNorm_mono p hp Finset.subset_union_right |>.trans <| hsupp _ hh
    rw [show z C I=0 by
      dsimp only [z]
      rw [canonicalCubeDualZero_eq_density p hp hcop hg hinj]
      split_ifs <;> simp [hz],mul_zero]
  change ‖∑C∈(pool\b.support).powerset,∑I∈labels,a C I*z C I‖≤_
  rw [heq]
  by_cases hb : cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit=∅
  · rw [ite_eq_left hb]
    have hpnt (C:Finset ι) (hC:C∈boundedPrimeSupports p (pool\b.support) L) (I:EisIdeal) (hI:I∈labels):‖a C I*z C I‖≤Q:=by
      rw [norm_mul]
      have hz:=canonicalCubeDualZero_norm_le p hp hcop hg hinj hc pool b C Ψ₁ Ψ₂ hΨ₁ hΨ₂ m₁ m₂
        (ConcretePrimeRowBridge.idealGenerator I) H₁ H₂ W K
      rw [ite_eq_left hb] at hz
      exact mul_le_mul (ha C (Finset.mem_filter.mp hC).1 I hI) (by
        apply hz.trans
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul (hH₁ _) (hH₂ _) (norm_nonneg _) hG₁) <| abs_nonneg _) <| norm_nonneg _) (norm_nonneg _) hΓ
    exact le_trans
      (le_trans
        (norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun C hC=>norm_sum_le _ _)
        <| Finset.sum_le_sum fun C hC=>Finset.sum_le_sum <| hpnt C hC)
      <| le_of_eq_of_le
        (by simp;ring)
        <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (boundedPrimeSupports_card_positive p hp hinj _ _ hL) <| Nat.cast_nonneg _) hQ
  · rw [ite_eq_right hb]
    have hz (C:Finset ι) (I:EisIdeal):z C I=0:=by
      dsimp [z]
      rw [canonicalCubeDualZero_eq_density p hp hcop hg hinj,ite_eq_right hb]
    simp [*]

end

theorem full_variable_first_zero_bound (ε : ℝ) (hε : 0<ε) :
    ∃C:ℝ,0<C ∧ ∀{ι:Type*} [DecidableEq ι]
      (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯) (_hinj:Function.Injective <| spans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι) (bs:Finset <| CubeCoordinates ι) (labels:EisIdeals)
      (a:CubeCoordinates ι→Finset ι→EisIdeal→ℂ) (Ψ₁ Ψ₂:Eis→*ℂ)
      (m₁ m₂:Eis) (H₁ H₂:CubeCoordinates ι→Finset ι→ℂ) (W:𝒮ℂ) (Γ G₁ G₂ L K B F:ℝ),
      0≤Γ → 0≤G₁ → 0≤G₂ → 0<L → 1≤B → 1≤F →
      (∀u,‖Ψ₁ u‖≤1) → (∀u,‖Ψ₂ u‖≤1) →
      (∀b∈bs,b.Admissible) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B) →
      (∀I∈labels,I≠0) → (∀I∈labels,𝒩 I≤F) →
      (∀b∈bs,∀D∈(pool\b.support).powerset,∀I∈labels,‖a b D I‖≤Γ) →
      (∀b∈bs,∀U,‖H₁ b U‖≤G₁) → (∀b∈bs,∀U,‖H₂ b U‖≤G₂) → (∀b∈bs,∀U,H₁ b U≠0→primeProductNorm p U≤L) →
      ‖∑b∈bs,∑D∈(pool\b.support).powerset,∑I∈labels,a b D I*
        canonicalCubeDualZero p hp hcop hg pool b D Ψ₁ Ψ₂ m₁ m₂
          (ConcretePrimeRowBridge.idealGenerator I)
          (H₁ b) (H₂ b) W K‖≤
      C*B^(1+ε)*L*F*(Γ*(G₁*G₂*|K| *‖paperRadialFourier W 0‖)) := by
  obtain ⟨C,hC,hcount⟩:=cube_coordinates_parity_count ε hε
  refine ⟨C*128*128,by positivity,?_⟩
  intro ι _ p hp _ hcop hg hinj hc pool bs labels a Ψ₁ Ψ₂ m₁ m₂ H₁ H₂ W Γ G₁ G₂ L K B F hΓ hG₁ hG₂ hL hB hF hΨ₁ hΨ₂ hadm hb1 hb2 hI0 hIF ha hH₁ hH₂ hsupp
  let Q:=Γ*(G₁*G₂*|K| *‖paperRadialFourier W 0‖)
  let good:=fun b:CubeCoordinates ι=>cubeActiveSupport b.support (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit=∅
  have hQ:0≤Q:=by dsimp [Q];positivity
  have hlabel :=DescentFiberCost.finite_ideal_count_real labels F hF hI0 hIF
  have hbcount:(bs.filter good |>.card:ℝ)≤C*B^(1+ε):=by
    have h:=hcount p hp hinj (bs.filter good) B 1 hB (by norm_num)
      (fun b hb=>hadm b (Finset.mem_filter.mp hb).1)
      (fun b hb=>hb1 b (Finset.mem_filter.mp hb).1)
      (fun b hb=>hb2 b (Finset.mem_filter.mp hb).1)
      fun b hb=>by
        rw [Finset.mem_filter.mp hb |>.2]
        simp
    simpa only [mul_one] using h
  calc
    _ ≤ ∑b∈bs,if good b then 128*L*(labels.card:ℝ)*Q else 0 :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro b hb
      exact first_variable_zero_common_bound p hp hcop hg hinj hc pool b labels (a b) Ψ₁ Ψ₂ hΨ₁ hΨ₂
        m₁ m₂ (H₁ b) (H₂ b) W Γ G₁ G₂ L K hΓ hG₁ hG₂ hL (ha b hb) (hH₁ b hb) (hH₂ b hb) <| hsupp b hb
    _ = (bs.filter good |>.card:ℝ)*(128*L*(labels.card:ℝ)*Q):=by
      rw [←Finset.sum_filter];simp
    _ ≤ C*B^(1+ε)*(128*L*(128*F)*Q):=by
      apply mul_le_mul hbcount _ (by positivity) <| by positivity
      bound
    _ = _ := by ring

theorem choose_actual_first_tail_order (Mmax Fmax eta tau saving : ℝ)
    (hMm : 0≤Mmax) (hFm : 0≤Fmax) (heta : 0≤eta) (htau : 0<tau) :
    ∃ order : ℕ,∀ {ι : Type*} [DecidableEq ι]
      (p : ι→Eis) (_hp : ∀i,p i≠0) [MaximalSpans p]
      (b : CubeCoordinates ι) (C D : Finset ι),Disjoint C b.support →
      D⊆C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit →
      ∀ (Z M r ell V G₁ G₂ P : ℝ),1≤Z → 0≤M → M≤Mmax → 0≤ell → 0≤V → -eta≤r →
      r+3*ell+V≤Fmax → 0≤G₁ → 0≤G₂ → 0≤P →
      ‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤Z^(ell+eta) →
      ‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤Z^(ell+eta) →
      primeProductNorm p C≤Z^(r+eta) →
      let U₁ := Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support b.rightBit‖^2*primeProductNorm p C)
      let U₂ := Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support b.leftBit‖^2*primeProductNorm p C)
      let active := cubeActiveSupport b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
      let slow := Z^M/(primeProductNorm p D*primeProductNorm p active*U₁*U₂)
      128*U₁*(128*U₂)*(G₁*G₂*Z^M)*(P/(min 1 slow^2*(1+Z^tau)^order))≤
        65536*G₁*G₂*P*Z^(-saving) := by
  obtain ⟨order,he⟩ := choose_first_tail_order (Mmax+Fmax+3*eta) tau saving (by linarith) htau
  refine ⟨order,?_⟩
  intro ι _ p hp _ b C D hCB hD Z M r ell V G₁ G₂ P hZ hM hMmax hell hV hr hwhole hG₁ hG₂ hP h1 h2 hC
  dsimp only
  have hz := zero_lt_one.trans_le hZ
  obtain ⟨hk,hki,hd,ha,hu⟩ := first_source_scalar_caps p hp b C D hCB hD
    Z M Mmax Fmax r ell V eta hZ hM hMmax hFm hell hV heta hr hwhole h1 h2 hC
  have hapos (eps : ι→Bool) : 0<‖eisEmbedding <| aLabel p b.support eps‖^2 :=
    SecondPassIntegration.elementNorm_pos _ <| primeProduct_ne_zero p hp _ _
  exact he Z (Z^M) (primeProductNorm p D)
    (primeProductNorm p <| cubeActiveSupport b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit)
    (Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support b.rightBit‖^2*primeProductNorm p C))
    (Z^(r+eta)/(‖eisEmbedding <| aLabel p b.support b.leftBit‖^2*primeProductNorm p C))
    G₁ G₂ P hZ (Real.rpow_pos_of_pos hz _) (primeProductNorm_pos p hp _) (primeProductNorm_pos p hp _)
    (div_pos (Real.rpow_pos_of_pos hz _) <| mul_pos (hapos _) <| primeProductNorm_pos p hp _)
    (div_pos (Real.rpow_pos_of_pos hz _) <| mul_pos (hapos _) <| primeProductNorm_pos p hp _)
    hG₁ hG₂ hP hk hki hd ha (hu _) <| hu _

theorem full_marked_first_zero_bound (ε : ℝ) (hε : 0<ε) :
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
      (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι) (bs:Finset <| CubeCoordinates ι) (labels:EisIdeals)
      (coeff:CubeCoordinates ι→Finset ι→EisIdeal→ℂ) (Ψ₁ Ψ₂:Eis→*ℂ)
      (m₁ m₂:Eis) (test₁ test₂:CubeCoordinates ι→Finset ι→ℂ)
      (extra₁ extra₂ : CubeCoordinates ι→Finset ι)
      (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
      (W:𝒮ℂ) (Γ G₁ G₂ L K B F:ℝ),
      0≤Γ → 0≤G₁ → 0≤G₂ → 0<L → 1≤B → 1≤F →
      (∀u,‖Ψ₁ u‖≤1) → (∀u,‖Ψ₂ u‖≤1) →
      (∀b∈bs,b.Admissible) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B) →
      (∀I∈labels,I≠0) → (∀I∈labels,𝒩 I≤F) →
      (∀b∈bs,∀D∈(pool\b.support).powerset,∀I∈labels,‖coeff b D I‖≤Γ) →
      (slots:Set σ).PairwiseDisjoint lists → (∀i∈slots,∀k∈lists i,‖a i k‖≤1) →
      (∀b∈bs,extra₁ b⊆b.support) → (∀b∈bs,extra₂ b⊆b.support) →
      (∀b∈bs,∀U,‖test₁ b U‖≤G₁) → (∀b∈bs,∀U,‖test₂ b U‖≤G₂) →
      (∀b∈bs,∀U,test₁ b U≠0→primeProductNorm p U≤L) →
      (∀b∈bs,∀U,test₂ b U≠0→primeProductNorm p U≤L) →
      ‖∑b∈bs,∑D∈(pool\b.support).powerset,∑I∈labels,coeff b D I*
        canonicalCubeDualZero p hp hcop hg pool b D Ψ₁ Ψ₂ m₁ m₂
          (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>primeMark slots lists a (extra₁ b∪U)*test₁ b U)
          (fun U=>primeMark slots lists a (extra₂ b∪U)*test₂ b U) W K‖≤
      C*B^(1+ε)*L*F*Γ*((B^2*L)^ε)^2*(G₁*G₂ * |K| * ‖paperRadialFourier W 0‖) := by
  obtain ⟨Cz,hCz,hzero⟩ := full_variable_first_zero_bound ε hε
  obtain ⟨Cm,hCm,hmark⟩ := whole_cube_marked_test_uniform ε hε
  refine ⟨Cz*Cm^2,by positivity,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc pool bs labels coeff Ψ₁ Ψ₂ m₁ m₂
    test₁ test₂ extra₁ extra₂ slots lists a W Γ G₁ G₂ L K B F
    hΓ hG₁ hG₂ hL hB hF hΨ₁ hΨ₂ hadm hb₁ hb₂ hI0 hIF hcoeff hslots ha
    he₁ he₂ htest₁ htest₂ hs₁ hs₂
  have hextra (extra : CubeCoordinates ι→Finset ι) (he : ∀b∈bs,extra b⊆b.support)
      (b : CubeCoordinates ι) (hb : b∈bs) :=
    primeProductNorm_mono p hp (he b hb) |>.trans <| cube_whole_support_dyad p hp b B (le_trans zero_le_one hB) (hb₁ b hb) <| hb₂ b hb
  have ht₁ (b : CubeCoordinates ι) (hb : b∈bs) :=
    hmark p hp hcop slots lists a hslots ha (extra₁ b) (test₁ b) (B^2) G₁ L
      (sq_nonneg _) hG₁ hL.le (hextra extra₁ he₁ b hb) (htest₁ b hb) <| hs₁ b hb
  have ht₂ (b : CubeCoordinates ι) (hb : b∈bs) :=
    hmark p hp hcop slots lists a hslots ha (extra₂ b) (test₂ b) (B^2) G₂ L
      (sq_nonneg _) hG₂ hL.le (hextra extra₂ he₂ b hb) (htest₂ b hb) <| hs₂ b hb
  have hh := hzero p hp hcop hg hinj hc pool bs labels coeff Ψ₁ Ψ₂ m₁ m₂
    (fun b U=>primeMark slots lists a (extra₁ b∪U)*test₁ b U)
    (fun b U=>primeMark slots lists a (extra₂ b∪U)*test₂ b U) W
    Γ (Cm*(B^2*L)^ε*G₁) (Cm*(B^2*L)^ε*G₂) L K B F
    hΓ (by positivity) (by positivity) hL hB hF hΨ₁ hΨ₂ hadm hb₁ hb₂ hI0 hIF hcoeff ht₁ ht₂
    fun b hb U hU=>hs₁ b hb U (mul_ne_zero_iff.mp hU).2
  exact hh.trans_eq <| by ring

section
variable {ι:Type*} [DecidableEq ι]
  (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (pool:Finset ι) (b:CubeCoordinates ι) (C:Finset ι) (Ψ₁ Ψ₂:Eis→*ℂ) (m₁ m₂ f:Eis)
  (H₁ H₂:Finset ι→ℂ) (W:𝒮ℂ)

def firstLocalPhysicalTail (K:ℝ) (T:Finset ι→Finset Eis) (D:Finset ι):ℂ :=
  ∑'h:{h:Eis // h∉T D},actualFirstKernel p hp hcop hg (pool\(b.support∪C)) b.support
    (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit
    (canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁)
    (canonicalCubeResidual p hg b C false Ψ₂ m₂ f H₂) W (fun _=>1) (fun _=>1) 1 1 K
    (primeSubsetGenerator (spans p) D) h.val

theorem cube_tail_support_test (K L:ℝ) (T:Finset ι→Finset Eis)
    (hs:∀U,H₁ U≠0→primeProductNorm p U≤L) (hC:¬primeProductNorm p C≤L) :
    canonicalCubeDualTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ f H₁ H₂ W K T=0 := by
  have hz (U:Finset ι):H₁ (b.rightDivisor∪C∪U)=0:=by
    by_contra h
    exact hC <| primeProductNorm_mono p hp
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) |>.trans <| hs _ h
  have hcoef (U:Finset ι):canonicalCubeResidual p hg b C true Ψ₁ m₁ f H₁ U=0:=by
    simp only [canonicalCubeResidual,originalLabelColumn,multiplicativeCoreColumn,ite_true,hz,mul_zero,zero_mul]
  simp only [canonicalCubeDualTail,actualFirstKernel,threeGaussRowFactor,hcoef,mul_zero,
    star_zero,zero_mul,ite_self,Finset.sum_const_zero,tsum_zero]

end

variable (ε:ℝ) (hε:0<ε)
include hε

theorem full_first_tail_from_local :
    ∃Ctail:ℝ,0<Ctail ∧ ∀{ι:Type*} [DecidableEq ι]
      (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
      (_hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι) (bs:Finset <| CubeCoordinates ι) (labels:EisIdeals)
      (a:CubeCoordinates ι→Finset ι→EisIdeal→ℂ) (Ψ₁ Ψ₂:Eis→*ℂ) (m₁ m₂:Eis)
      (H₁ H₂:CubeCoordinates ι→Finset ι→ℂ) (W:𝒮ℂ) (K B L F Γ E:ℝ)
      (T:CubeCoordinates ι→Finset ι→EisIdeal→Finset ι→Finset Eis),
      1≤B → 0<L → 1≤F → 0≤Γ → 0≤E →
      (∀u,‖Ψ₁ u‖≤1) → (∀u,‖Ψ₂ u‖≤1) →
      (∀b∈bs,b.Admissible) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤B) →
      (∀b∈bs,‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤B) →
      (∀I∈labels,I≠0) → (∀I∈labels,𝒩 I≤F) →
      (∀b∈bs,∀C∈(pool\b.support).powerset,∀I∈labels,‖a b C I‖≤Γ) →
      (∀b∈bs,∀U,H₁ b U≠0→primeProductNorm p U≤L) →
      (∀b∈bs,∀C∈boundedPrimeSupports p (pool\b.support) L,∀I∈labels,
        ∀D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,
        ‖firstLocalPhysicalTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
          (ConcretePrimeRowBridge.idealGenerator I) (H₁ b) (H₂ b) W K (T b C I) D‖≤E) →
      ‖∑b∈bs,∑C∈(pool\b.support).powerset,∑I∈labels,a b C I*
        canonicalCubeDualTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
          (ConcretePrimeRowBridge.idealGenerator I) (H₁ b) (H₂ b) W K (T b C I)‖≤
        Ctail*B^(4+ε)*L^2*F*Γ*E := by
  obtain ⟨Cb,hCb,hcount⟩:=cube_coordinates_parity_count ε hε
  refine ⟨Cb*128^3,by positivity,?_⟩
  intro ι _ p hp _ hinj hcop hg hc pool bs labels a Ψ₁ Ψ₂ m₁ m₂ H₁ H₂ W K B L F Γ E T
    hB hL hF hΓ hE hΨ₁ hΨ₂ hadm hb₁ hb₂ hI0 hIF ha hs hlocal
  have hBp :=zero_lt_one.trans_le hB
  have hlabel :=DescentFiberCost.finite_ideal_count_real labels F hF hI0 hIF
  have hbcount:(bs.card:ℝ)≤Cb*B^(1+ε)*B:=by
    apply hcount p hp hinj bs B B hB hBp.le hadm hb₁ hb₂
    intro b hb
    have hn:primeProductNorm p (cubeActiveSupport b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit)≤B^2:=
      primeProductNorm_mono p hp (Finset.filter_subset _ _) |>.trans
        <| cube_whole_support_dyad p hp b B hBp.le (hb₁ b hb) <| hb₂ b hb
    change ‖eisEmbedding <| ∏i∈cubeActiveSupport b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit,p i‖^2≤B^2 at hn
    nlinarith [norm_nonneg (eisEmbedding <| ∏i∈cubeActiveSupport b.support
      (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit,p i)]
  let z (b:CubeCoordinates ι) (C:Finset ι) (I:EisIdeal):ℂ:=
    canonicalCubeDualTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
      (ConcretePrimeRowBridge.idealGenerator I) (H₁ b) (H₂ b) W K <| T b C I
  have hblock (b:CubeCoordinates ι) (hb:b∈bs) (C:Finset ι)
      (hC:C∈boundedPrimeSupports p (pool\b.support) L) (I:EisIdeal) (hI:I∈labels):
      ‖z b C I‖≤128*(L*B^2)*E:=by
    have hCB:Disjoint C b.support:=Finset.disjoint_left.mpr fun i hi hib=>
      Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1 hi) |>.2 hib
    dsimp only [z,canonicalCubeDualTail]
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _) (canonicalCubeOuter_norm_le_one p hp hcop hg hc b C
      Ψ₁ Ψ₂ hΨ₁ hΨ₂ m₁ m₂ _) |>.trans
    calc
      _≤∑D∈(C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit).powerset,E:=by
        apply norm_sum_le _ _ |>.trans
        apply Finset.sum_le_sum
        intro D hD
        rw [norm_mul]
        exact mul_le_mul (sourceMobiusDivisor_norm_le_one p hp D)
          (hlocal b hb C hC I hI D hD) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul E
      _ ≤ _ :=
        le_of_eq_of_le (by simp) <| mul_le_mul_of_nonneg_right (cubeSourceDivisors_card p hp hinj b C B L hBp hL hCB
        (hb₁ b hb) (hb₂ b hb) (Finset.mem_filter.mp hC).2) hE
  have hcommon (b:CubeCoordinates ι) (hb:b∈bs):
      ‖∑C∈(pool\b.support).powerset,∑I∈labels,a b C I*z b C I‖≤
      128*L*(128*F)*Γ*(128*(L*B^2)*E):=by
    have heq:(∑C∈(pool\b.support).powerset,∑I∈labels,a b C I*z b C I)=
        ∑C∈boundedPrimeSupports p (pool\b.support) L,∑I∈labels,a b C I*z b C I:=by
      symm
      apply Finset.sum_subset <| Finset.filter_subset _ _
      intro C hC hnot
      apply Finset.sum_eq_zero
      intro I hI
      rw [show z b C I=0 from cube_tail_support_test p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂ _
        (H₁ b) (H₂ b) W K L (T b C I) (hs b hb) (fun h=>hnot <| Finset.mem_filter.mpr ⟨hC,h⟩),mul_zero]
    rw [heq]
    calc
      _≤∑C∈boundedPrimeSupports p (pool\b.support) L,∑I∈labels,Γ*(128*(L*B^2)*E):=by
        apply norm_sum_le _ _ |>.trans
        apply Finset.sum_le_sum
        intro C hC
        apply norm_sum_le _ _ |>.trans
        apply Finset.sum_le_sum
        intro I hI
        rw [norm_mul]
        exact mul_le_mul (ha b hb C (Finset.mem_filter.mp hC).1 I hI) (hblock b hb C hC I hI) (norm_nonneg _) hΓ
      _= (boundedPrimeSupports p (pool\b.support) L |>.card:ℝ)*(labels.card:ℝ)*Γ*(128*(L*B^2)*E):=by simp;ring
    gcongr;apply boundedPrimeSupports_card_positive <;> assumption
  change ‖∑b∈bs,∑C∈(pool\b.support).powerset,∑I∈labels,a b C I*z b C I‖≤_
  calc
    _ ≤ (bs.card:ℝ)*(128*L*(128*F)*Γ*(128*(L*B^2)*E)) :=
      le_of_le_of_eq (norm_sum_le _ _ |>.trans <| Finset.sum_le_sum hcommon) <| by simp
    _≤Cb*B^(1+ε)*B*(128*L*(128*F)*Γ*(128*(L*B^2)*E)):=by gcongr
    _= _:=by
      have he:B^(1+ε)*B*B^2=B^(4+ε):=by
        calc
          _=B^(1+ε)*B ^ᵣ 1*B ^ᵣ 2:=by simp
          _=B^(1+ε+1+2):=by rw [←Real.rpow_add hBp,←Real.rpow_add hBp]
        ring
      trans Cb*128^3*(B^(1+ε)*B*B^2)*L^2*F*Γ*E
      · ring
      · rw [he]

theorem first_whole_cube_rapid_physical_tail
    (Mmax Fmax eta tau saving:ℝ) (hMm:0≤Mmax) (hFm:0≤Fmax)
    (heta:0≤eta) (htau:0<tau) :
    ∃ (s:Finset (ℕ×ℕ)) (Ct Cm:ℝ),0<Ct ∧ 0<Cm ∧
    ∀{ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
      (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
      (_hinj:Function.Injective <| spans p)
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι) (b:CubeCoordinates ι) (C D extra₁ extra₂:Finset ι)
      (f:EisIdeal) (Ψ₁ Ψ₂:Eis→*ℂ) (m₁ m₂:Eis)
      (slots:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ)
      (test₁ test₂:Finset ι→ℂ) (W:𝒮ℂ)
      (E G₁ G₂ Z M r ell V B j:ℝ) (delta:Finset ι→ℝ),
      b.Admissible → Disjoint C b.support →
      D⊆C∪cubePrincipalSupport b.support b.leftExponent b.rightExponent b.leftBit b.rightBit →
      f≠0 → 0≤E → 0≤G₁ → 0≤G₂ → 1≤Z → 0≤M → M≤Mmax →
      0≤ell → 0≤V → -eta≤r → r+3*ell+V≤Fmax →
      primeProductNorm p C≤Z^(r+eta) →
      primeProductNorm p extra₁≤E → primeProductNorm p extra₂≤E →
      (∀u,‖Ψ₁ u‖≤1) → (∀u,‖Ψ₂ u‖≤1) →
      (slots:Set σ).PairwiseDisjoint lists → (∀i∈slots,∀k∈lists i,‖a i k‖≤1) →
      (∀U,‖test₁ U‖≤G₁) → (∀U,‖test₂ U‖≤G₂) →
      (∀U,test₁ U≠0→primeProductNorm p U≤Z^(r+eta)) →
      (∀U,test₂ U≠0→primeProductNorm p U≤Z^(r+eta)) →
      ‖eisEmbedding <| primeProduct p b.support b.leftExponent‖^2≤Z^(ell+eta) →
      ‖eisEmbedding <| primeProduct p b.support b.rightExponent‖^2≤Z^(ell+eta) →
      𝒩 f≤Z^(V+eta) → primeProductNorm p D≤Z^(delta D+eta) →
      Z^(B-eta)≤primeProductNorm p C →
      Z^(j-eta)≤‖eisEmbedding <| jLabel p b.support
        (fun i=>b.leftExponent i+b.rightExponent i) b.leftBit b.rightBit‖^2 →
      ‖firstLocalPhysicalTail p hp hcop hg pool b C Ψ₁ Ψ₂ m₁ m₂
        (ConcretePrimeRowBridge.idealGenerator f)
        (fun U=>primeMark slots lists a (extra₁∪U)*test₁ U)
        (fun U=>primeMark slots lists a (extra₂∪U)*test₂ U) W (Z^M)
        (fun D=>childFrequencyBall (firstPhysicalMultiplier p b.support b.leftExponent
          b.rightExponent b.leftBit b.rightBit f)
          <| Z^(firstPhysicalHeight M r ell V (delta D) B j+12*eta+tau)) D‖≤
      65536*(Cm*(E*Z^(r+eta))^ε*G₁)*(Cm*(E*Z^(r+eta))^ε*G₂)*
        (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)*Z^(-saving) := by
  obtain ⟨order,horder⟩:=choose_actual_first_tail_order Mmax Fmax eta tau saving hMm hFm heta htau
  obtain ⟨s,Ct,Cm,hCt,hCm,htail⟩:=first_whole_cube_canonical_tail ε hε order
  refine ⟨s,Ct,Cm,hCt,hCm,?_⟩
  intro ι σ _ _ p hp _ hinj hcop hg hc pool b C D extra₁ extra₂ f Ψ₁ Ψ₂ m₁ m₂ slots lists a
    test₁ test₂ W E G₁ G₂ Z M r ell V B j delta hb hCB hD hf hE hG₁ hG₂ hZ hM hMmax
    hell hV hr hwhole hC he₁ he₂ hΨ₁ hΨ₂ hslots ha ht₁ ht₂ hs₁ hs₂ hb₁ hb₂ hF hdelta hBlo hj
  have hlocal:=htail p hp hinj hcop hg hc pool b hb C D hCB f hf Ψ₁ Ψ₂ hΨ₁ hΨ₂
    m₁ m₂ extra₁ extra₂ E slots lists a hE he₁ he₂ hslots ha test₁ test₂ W G₁ G₂ Z M r ell V
    (delta D) B j eta tau hG₁ hG₂ (zero_lt_one.trans_le hZ) ht₁ ht₂ hs₁ hs₂ hb₁ hb₂ hF hdelta hBlo hj
  apply hlocal.trans
  exact horder p hp b C D hCB hD Z M r ell V
    (Cm*(E*Z^(r+eta))^ε*G₁) (Cm*(E*Z^(r+eta))^ε*G₂)
    (Ct*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) W)
    hZ hM hMmax hell hV hr hwhole (by positivity) (by positivity) (by positivity) hb₁ hb₂ hC

theorem original_reopened_marked_zero_bound :
    ∃ C:ℝ,0<C ∧ ∀ {ι σ:Type*} [DecidableEq ι] [DecidableEq σ]
      (p:ι→Eis) (hp:∀i,p i≠0) [MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι) (Q:Finset (ι→₀ℕ)) (labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ) (Ψ:Eis→*ℂ) (m:Eis)
      (slots:Finset σ) (lists:σ→Finset ι) (a:σ→ι→ℂ)
      (W:ℝ→ℂ) (Φ:𝒮ℂ) (Γ G L K B F:ℝ),
      0≤Γ → 0≤G → 0<L → 1≤B → 1≤F →
      (∀u,‖Ψ u‖≤1) →
      (∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤B) →
      (∀I∈labels,I≠0) → (∀I∈labels,𝒩 I≤F) →
      (∀I∈labels,∀v∈Q,‖β I v‖≤Γ) →
      (slots:Set σ).PairwiseDisjoint lists → (∀i∈slots,∀k∈lists i,‖a i k‖≤1) →
      (∀U,‖W <| primeProductNorm p U‖≤G) →
      (∀U,W (primeProductNorm p U)≠0→primeProductNorm p U≤L) →
      ‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
        canonicalCubeDualZero p hp hcop hg pool b C Ψ Ψ m m
          (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>primeMark slots lists a (U∪b.rightExponent.support)*W (primeProductNorm p U))
          (fun U=>primeMark slots lists a (U∪b.leftExponent.support)*W (primeProductNorm p U)) Φ K‖≤
      C*B^(1+ε)*L*F*Γ^2*((B^2*L)^ε)^2*(G^2*|K| *‖paperRadialFourier Φ 0‖) := by
  obtain ⟨C,hC,he⟩ := full_marked_first_zero_bound ε hε
  refine ⟨C,hC,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc pool Q labels β Ψ m slots lists a W Φ Γ G L K B F
    hΓ hG hL hB hF hΨ hQ hn hFlabels hβ hslots ha hW hs
  have hb := reopenedCubeFamily_cube_norms p Q B hQ
  have hh := he p hp hcop hg hinj hc pool (reopenedCubeFamily Q) labels
    (reopenedPairCoefficient β) Ψ Ψ m m (fun _ U=>W <| primeProductNorm p U)
    (fun _ U=>W <| primeProductNorm p U)
    (fun b=>b.rightExponent.support) (fun b=>b.leftExponent.support)
    slots lists a Φ (Γ^2) G G L K B F (sq_nonneg _) hG hG hL hB hF hΨ hΨ
    (reopenedCubeFamily_admissible Q) (fun b hb'=> hb b hb' |>.1) (fun b hb'=> hb b hb' |>.2)
    hn hFlabels (fun b hb C hC I hI=>reopenedPairCoefficient_bound Q labels β Γ hΓ hβ b hb C I hI) hslots ha
    (fun _ _=>Finset.subset_union_right) (fun _ _=>Finset.subset_union_left)
    (fun _ _=>hW) (fun _ _=>hW) (fun _ _=>hs) fun _ _=>hs
  simpa only [reopenedPhysicalSourceSum,Finset.union_comm,pow_two] using hh

theorem original_first_zero_physical :
    ∃C:ℝ,0<C ∧ ∀{ι σ:Type*}[DecidableEq ι][DecidableEq σ]
      (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
      (hcop:CoprimeSpans p)
      (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (_hinj:Function.Injective <| spans p)
      (_hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels:EisIdeals)
      (β:EisIdeal→(ι→₀ℕ)→ℂ)(Ψ:Eis→*ℂ)(m:Eis)
      (slots:Finset σ)(lists:σ→Finset ι)(a:σ→ι→ℂ)(W:ℝ→ℂ)(Φ:𝒮ℂ)
      (Z M r ell V eta Γ G:ℝ),1<Z→0≤ell+eta→0≤V+eta→0≤Γ→0≤G→
      (∀u,‖Ψ u‖≤1)→
      (∀v∈Q,‖eisEmbedding <| primeProduct p v.support v‖^2≤Z^(ell+eta))→
      (∀I∈labels,I≠0)→(∀I∈labels,𝒩 I≤Z^(V+eta))→
      (∀I∈labels,∀v∈Q,‖β I v‖≤Γ)→
      (slots:Set σ).PairwiseDisjoint lists→(∀i∈slots,∀k∈lists i,‖a i k‖≤1)→
      (∀U,‖W <| primeProductNorm p U‖≤G)→
      (∀U,W (primeProductNorm p U)≠0→primeProductNorm p U≤Z^(r+eta))→
      Z^(-r-2*ell-V)*‖reopenedPhysicalSourceSum pool Q labels β fun b C I=>
        canonicalCubeDualZero p hp hcop hg pool b C Ψ Ψ m m (ConcretePrimeRowBridge.idealGenerator I)
          (fun U=>primeMark slots lists a (U∪b.rightExponent.support)*W (primeProductNorm p U))
          (fun U=>primeMark slots lists a (U∪b.leftExponent.support)*W (primeProductNorm p U)) Φ <| Z^M‖≤
        C*Γ^2*G^2*‖paperRadialFourier Φ 0‖*Z^(M-ell+3*eta+ε*(5*ell+2*r+7*eta)):=by
  obtain ⟨C,hC,he⟩:=original_reopened_marked_zero_bound ε hε
  refine ⟨C,hC,?_⟩
  intro ι σ _ _ p hp _ hcop hg hinj hc pool Q labels β Ψ m slots lists a W Φ Z M r ell V eta Γ G
    hZ hell hV hΓ hG hΨ hQ hn hlabels hβ hslots ha hW hs
  have hz :=zero_lt_one.trans hZ
  apply mul_le_mul_of_nonneg_left (he p hp hcop hg hinj hc pool Q labels β Ψ m slots lists a W Φ Γ G
    (Z^(r+eta)) (Z^M) (Z^(ell+eta)) (Z^(V+eta)) hΓ hG
    (Real.rpow_pos_of_pos hz _) (Real.one_le_rpow hZ.le hell) (Real.one_le_rpow hZ.le hV)
    hΨ hQ hn hlabels hβ hslots ha hW hs) (Real.rpow_nonneg hz.le _) |>.trans
  apply le_of_eq
  rw [abs_of_pos <| Real.rpow_pos_of_pos hz M]
  have hp2 (x:ℝ):(Z^x)^2=Z^(2*x):=by rw [←Real.rpow_natCast,←Real.rpow_mul hz.le];congr 1;ring
  rw [hp2,←Real.rpow_add hz,←Real.rpow_mul hz.le,←Real.rpow_mul hz.le,hp2]
  calc
    _=C*Γ^2*G^2*‖paperRadialFourier Φ 0‖*
      (Z^(-r-2*ell-V)*Z^((ell+eta)*(1+ε))*Z^(r+eta)*Z^(V+eta)*
        Z^(2*((2*(ell+eta)+(r+eta))*ε))*Z^M):=by ring
    _=_:=by
      rw [←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz,←Real.rpow_add hz]
      congr 2
      ring

end OAI.SevenEighths.InverseMoment
