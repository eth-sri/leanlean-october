module

public import OAI.NumberTheory.DirichletL.Descent.WholePriorityParentBounds
public import OAI.NumberTheory.DirichletL.Descent.GlobalPrioritySource
public import OAI.NumberTheory.DirichletL.Descent.GlobalPrincipalMassPrefactor

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMomentGlobalPriorityTail

section
open scoped Classical SchwartzMap
open InverseMoment InverseFirstPriorityParents InverseMomentWholePriorityParents
open ActualEisensteinCubic SecondPassArithmetic
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}
variable (p : ι→Eis) [MaximalSpans p]
  (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (hp : ∀i,p i≠0) (hinj : Function.Injective <| spans p)
  (extra : CubeCoordinates ι→Finset ι) (pool : Finset ι) (source : Finset <| Source ι Jo)
  (negative : Bool) (Ψ : Eis→*ℂ) (m : Eis) (slots J : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
  (w : Source ι Jo→ℂ) (V : 𝒮ℂ) (X Y : ℝ) (R : Finset ι→Finset ι→ℝ)

lemma tail_forget (y : SecondParentSource ι <| Jo+(J.card+J.card)) :
    priorityTailParent p hg hp hinj extra pool negative Ψ m slots J lists a V X Y R
      (forgetAppended (Jo:=Jo) y)=
    priorityTailParent p hg hp hinj extra pool negative Ψ m slots J lists a V X Y R y := rfl

theorem original_paired_tail :
    (∑y∈wholeAssignedParents p (fun x=>extra x.cube) source negative J lists,
      coefficient p J a w y*priorityTailParent p hg hp hinj extra pool negative Ψ m slots J lists a V X Y R y)=
    ∑x∈source,w x*(‖primeMark J lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2:ℝ)*
      priorityTailParent p hg hp hinj extra pool negative Ψ m slots J lists a V X Y R (parent p x) := by
  rw [wholePaired_parent_sq_sum p (fun x=>extra x.cube) hinj]
  rfl

end
open scoped Classical SchwartzMap
open InverseMoment InverseFirstPriorityParents InverseMomentWholePriorityParents
open InverseMomentGlobalPrincipalMass ActualEisensteinCubic FirstPassCubeLabels
open SecondPassArithmetic RayFourExpansion InverseSecondPrincipalCaller
open InverseWholePriorityRetainedSource
open ConcreteTraceCRT (eisEmbedding)

variable (Jmax : ℕ) (Lcap tau saving : ℝ) (hLcap : 0≤Lcap) (htau : 0<tau)
include hLcap htau

theorem global_parent_tail_rapid :
    ∃(s : Finset (ℕ×ℕ))(C : ℝ),0<C ∧
    ∀{ι σ : Type*}[DecidableEq ι][DecidableEq σ]
      (p : ι→Eis)(hp : ∀i,p i≠0)[MaximalSpans p]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hcop : CoprimeSpans p)
      (_hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (Jo : ℕ),Jo≤Jmax → ∀(extra : CubeCoordinates ι→Finset ι)(pool : Finset ι)
      (source : Finset <| Source ι Jo)(negative : Bool)(Ψ : Eis→*ℂ)(m : Eis)
      (ray : RayCharacter×RayCharacter)(core : FirstCoreIndex)
      (w : Source ι Jo→ℂ)(slots J : Finset σ)(lists : σ→Finset ι)(a : σ→ι→ℂ),
      J⊆slots → (slots:Set σ).PairwiseDisjoint lists →
      (∀i∈slots,∀k∈lists i,‖a i k‖≤1) → (∀u,‖Ψ u‖≤1) → (∀x∈source,‖w x‖≤1) →
      ∀(om : 𝒮ℂ)(lo hi : ℝ)(hlo : 0<lo)(hs : Function.support om⊆Set.Icc lo hi)
      (X M Y Z height : ℝ)(R : Finset ι→Finset ι→ℝ),
      0<X → hi≤Real.exp M → 1≤Z → 0<Y → 1≤X*Real.exp M →
      Y≤Z^Lcap → Y⁻¹≤Z^Lcap → X*Real.exp M≤Z^Lcap →
      (∀x∈source,SourceValid p x) → (∀x∈source,extra x.cube⊆x.cube.support) →
      (∀x∈source,‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤Z^Lcap) →
      (∀x∈source,‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤Z^Lcap) →
      (∀x∈source,‖eisEmbedding <| ∏i∈cubeActiveSupport x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i‖≤Z^Lcap) →
      (∀x∈source,primeProductNorm p x.firstCommon≤Z^Lcap) →
      (∀x∈source,primeProductNorm p x.quotientSupport≤Z^Lcap) →
      (∀x∈source,∀G∈pool.powerset,∀E:G.powerset,
        correlatedSecondRadius p (secondParentDivisor p <| parent p x) G E.val
          (X*Real.exp M) Y (Z^tau)≤R G E.val) →
      ‖∑y∈wholeAssignedParents p (fun x=>extra x.cube) source negative J lists,
        coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) y*
        priorityTailParent p hg hp hinj extra pool negative
          (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
          m slots J lists a (principalWindow om lo hi hlo hs negative height) X Y R y‖≤
      C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
        SchwartzMap.seminorm ℝ 0 0 om^2*Z^(-saving) := by
  obtain ⟨s,Ct,hCt,htail⟩ := priority_tail_parent_uniform Lcap tau (saving+13*Lcap) hLcap htau
  obtain ⟨Cm,hCm,hmark⟩ := finite_primeMark_small_power (1/2) <| by norm_num
  obtain ⟨Cs,hCs,hmass⟩ := original_tail_mass Jmax
  have hCb := coefficientBound_pos
  refine ⟨s,coefficientBound*Cm^2*Ct*Cs,by positivity,?_⟩
  intro ι σ _ _ p hp _ hg hinj hcop hc Jo hJo extra pool source negative Ψ m ray core w slots J lists a
    hJ hslots ha hΨ hw om lo hi hlo hs X M Y Z height R hX hhi hZ hY hscale hy hyi hXcap
    hsource hextra hb₁ hb₂ hactive hcommon hquot hR
  have hz := zero_lt_one.trans_le hZ
  let Ψ₀ := firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core
  let V := principalWindow om lo hi hlo hs negative height
  let Q := s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*SchwartzMap.seminorm ℝ 0 0 om^2
  let T := Ct*Q*Z^(-(saving+13*Lcap))
  have hΨ₀ : ∀u,‖Ψ₀ u‖≤1 := fun u=>firstCoreTwist_norm_le negative _ Ψ core u |>.trans <| hΨ u
  have hout (x : Source ι Jo) (hx : x∈source) :
      ‖globalPriorityOuter p hg negative Ψ m ray core w x‖≤coefficientBound := by
    rw [globalPriorityOuter,norm_mul]
    exact mul_le_mul (hw x hx)
      (priorityOuter_norm p hg x.cube negative Ψ m (fun _=>1) ray core x.quotientSupport
        (by simp) <| hΨ _) (norm_nonneg _) zero_le_one |>.trans_eq <| one_mul _
  have hm (x : Source ι Jo) :
      ‖primeMark J lists a <| wholeExtractedSupport (fun x=>extra x.cube) negative x‖^2≤
        Cm^2*primeProductNorm p (principalSupport extra negative x) := by
    have hh := hmark p hp hcop J lists a
      (fun i hi j hj hij=>hslots (hJ hi) (hJ hj) hij) (fun i hi=>ha i <| hJ hi)
      <| principalSupport extra negative x
    have he : ((primeProductNorm p <| principalSupport extra negative x) ^ᵣ (1/2))^2=
        primeProductNorm p (principalSupport extra negative x) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (primeProductNorm_pos p hp _).le]
      norm_num
    rw [show wholeExtractedSupport (fun x=>extra x.cube) negative x=principalSupport extra negative x by
      simp only [wholeExtractedSupport,extractedSupport,principalSupport,Finset.union_assoc]]
    exact pow_le_pow_left₀ (norm_nonneg _) hh 2 |>.trans_eq <| by rw [mul_pow,he]
  have ht (x : Source ι Jo) (hx : x∈source) :
      ‖priorityTailParent p hg hp hinj extra pool negative Ψ₀ m slots J lists a V X Y R <| parent p x‖≤T := by
    simpa only [T,Q,mul_assoc] using htail p hp hg hinj hcop hc extra pool negative Ψ₀ m slots J lists a
      hslots ha hΨ₀ om lo hi hlo hs X M Y Z height R hX hhi hZ hY hscale hy hyi hXcap
      (parent p x) <| hR x hx
  have hmass₀ := hmass p hp hinj Jo hJo source Z Lcap hZ hLcap hsource hb₁ hb₂ hactive hcommon hquot extra negative hextra
  rw [original_paired_tail p hg hp hinj]
  calc
    _ ≤ ∑x∈source,coefficientBound*(Cm^2*primeProductNorm p (principalSupport extra negative x))*T :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg <| sq_nonneg _]
      exact mul_le_mul (mul_le_mul (hout x hx) (hm x) (sq_nonneg _) coefficientBound_pos.le)
        (ht x hx) (norm_nonneg _)
        <| mul_nonneg hCb.le <| mul_nonneg (sq_nonneg _) (primeProductNorm_pos p hp _).le
    _ ≤ coefficientBound*Cm^2*T*(Cs*Z^(13*Lcap)) :=
      le_of_eq_of_le (by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring) <| mul_le_mul_of_nonneg_left hmass₀ <| by positivity
    _ = _ := by
      have he : Z^(-(saving+13*Lcap))*Z^(13*Lcap)=Z^(-saving) := by
        rw [←Real.rpow_add hz]
        congr 1
        ring
      dsimp only [T,Q]
      trans coefficientBound*Cm^2*Ct*Cs*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
          SchwartzMap.seminorm ℝ 0 0 om^2*(Z^(-(saving+13*Lcap))*Z^(13*Lcap))
      · ring
      · rw [he]

theorem global_parent_tail_aggregate_rapid :
    ∃(s : Finset (ℕ×ℕ))(C : ℝ),0<C ∧
    ∀{ι σ : Type*}[DecidableEq ι][DecidableEq σ]
      (p : ι→Eis)(hp : ∀i,p i≠0)[MaximalSpans p]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hcop : CoprimeSpans p)
      (_hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (Jo : ℕ),Jo≤Jmax → ∀(extra : CubeCoordinates ι→Finset ι)(pool : Finset ι)
      (source : Finset <| Source ι Jo)(negative : Bool)(Ψ : Eis→*ℂ)(m : Eis)
      (w : Source ι Jo→ℂ)(slots : Finset σ)(lists : σ→Finset ι)(a : σ→ι→ℂ),
      (slots:Set σ).PairwiseDisjoint lists →
      (∀i∈slots,∀k∈lists i,‖a i k‖≤1) → (∀u,‖Ψ u‖≤1) → (∀x∈source,‖w x‖≤1) →
      ∀(om : 𝒮ℂ)(lo hi : ℝ)(hlo : 0<lo)(hs : Function.support om⊆Set.Icc lo hi)
      (X M Y Z height : ℝ)(R : Finset ι→Finset ι→ℝ),
      0<X → hi≤Real.exp M → 1≤Z → 0<Y → 1≤X*Real.exp M →
      Y≤Z^Lcap → Y⁻¹≤Z^Lcap → X*Real.exp M≤Z^Lcap →
      (∀x∈source,SourceValid p x) → (∀x∈source,extra x.cube⊆x.cube.support) →
      (∀x∈source,‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤Z^Lcap) →
      (∀x∈source,‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤Z^Lcap) →
      (∀x∈source,‖eisEmbedding <| ∏i∈cubeActiveSupport x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i‖≤Z^Lcap) →
      (∀x∈source,primeProductNorm p x.firstCommon≤Z^Lcap) →
      (∀x∈source,primeProductNorm p x.quotientSupport≤Z^Lcap) →
      (∀x∈source,∀G∈pool.powerset,∀E:G.powerset,
        correlatedSecondRadius p (secondParentDivisor p <| parent p x) G E.val
          (X*Real.exp M) Y (Z^tau)≤R G E.val) →
      32*512*(2:ℝ)^slots.card*
      (∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
        ‖∑y∈wholeAssignedParents p (fun x=>extra x.cube) source negative J lists,
        coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) y*
        priorityTailParent p hg hp hinj extra pool negative
          (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
          m slots J lists a (principalWindow om lo hi hlo hs negative height) X Y R y‖)≤
      C*(4:ℝ)^slots.card*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
        SchwartzMap.seminorm ℝ 0 0 om^2*Z^(-saving) := by
  obtain ⟨s,C,hC,hbound⟩ := global_parent_tail_rapid Jmax Lcap tau saving hLcap htau
  let N := (Fintype.card (RayCharacter×RayCharacter):ℝ)*(Fintype.card FirstCoreIndex:ℝ)
  refine ⟨s,32*512*N*C,by positivity,?_⟩
  intro ι σ _ _ p hp _ hg hinj hcop hc Jo hJo extra pool source negative Ψ m w slots lists a
    hslots ha hΨ hw om lo hi hlo hs X M Y Z height R hX hhi hZ hY hscale hy hyi hXcap
    hsource hextra hb₁ hb₂ hactive hcommon hquot hR
  let B := C*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
    SchwartzMap.seminorm ℝ 0 0 om^2*Z^(-saving)
  have hsum : (∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
      ‖∑y∈wholeAssignedParents p (fun x=>extra x.cube) source negative J lists,
        coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) y*
        priorityTailParent p hg hp hinj extra pool negative
          (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
          m slots J lists a (principalWindow om lo hi hlo hs negative height) X Y R y‖)
      ≤N*(2:ℝ)^slots.card*B := by
    calc
      _ ≤ ∑_ray:RayCharacter×RayCharacter,∑_core:FirstCoreIndex,∑_J∈slots.powerset,B := by
        apply Finset.sum_le_sum
        intro ray hr
        apply Finset.sum_le_sum
        intro core hc₀
        apply Finset.sum_le_sum
        intro J hJ
        exact hbound p hp hg hinj hcop hc Jo hJo extra pool source negative Ψ m ray core w slots J lists a
          (Finset.mem_powerset.mp hJ) hslots ha hΨ hw om lo hi hlo hs X M Y Z height R
          hX hhi hZ hY hscale hy hyi hXcap hsource hextra hb₁ hb₂ hactive hcommon hquot hR
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_powerset,Finset.card_univ,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
        ring
  apply mul_le_mul_of_nonneg_left hsum (by positivity : 0≤32*512*(2:ℝ)^slots.card) |>.trans_eq
  have he : ((2:ℝ)^slots.card)^2=(4:ℝ)^slots.card := by
    rw [←pow_mul,pow_mul']
    norm_num
  dsimp [B]
  trans 32*512*N*C*((2:ℝ)^slots.card)^2*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
      SchwartzMap.seminorm ℝ 0 0 om^2*Z^(-saving)
  · ring
  · rw [he]

theorem global_physical_tail_rapid :
    ∃(s : Finset (ℕ×ℕ))(C : ℝ),0<C ∧
    ∀{ι σ : Type*}[DecidableEq ι][DecidableEq σ]
      (p : ι→Eis)(hp : ∀i,p i≠0)[MaximalSpans p]
      (hg : ∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
      (hinj : Function.Injective <| spans p)
      (_hcop : CoprimeSpans p)
      (_hc : ∀i,ringChar (Eis⧸⟮p i⟯)≠2)
      (Jo : ℕ),Jo≤Jmax → ∀(extra : CubeCoordinates ι→Finset ι)(pool : Finset ι)
      (source : Finset <| Source ι Jo)(negative : Bool)(Ψ : Eis→*ℂ)(m : Eis)
      (w : Source ι Jo→ℂ)(slots : Finset σ)(lists : σ→Finset ι)(a : σ→ι→ℂ),
      (slots:Set σ).PairwiseDisjoint lists →
      (∀i∈slots,∀k∈lists i,‖a i k‖≤1) → (∀u,‖Ψ u‖≤1) → (∀x∈source,‖w x‖≤1) →
      ∀(om : 𝒮ℂ)(lo hi : ℝ)(hlo : 0<lo)(hs : Function.support om⊆Set.Icc lo hi)
      (X M Y Z height kappa eta : ℝ)(R : Finset ι→Finset ι→ℝ),
      kappa+(9/2:ℝ)*eta≤Lcap →
      0<X → hi≤Real.exp M → 1≤Z → 0<Y → 1≤X*Real.exp M →
      Y≤Z^Lcap → Y⁻¹≤Z^Lcap → X*Real.exp M≤Z^Lcap →
      (∀x∈source,SourceValid p x) → (∀x∈source,extra x.cube⊆x.cube.support) →
      (∀x∈source,‖eisEmbedding <| primeProduct p x.cube.support x.cube.leftExponent‖^2≤Z^Lcap) →
      (∀x∈source,‖eisEmbedding <| primeProduct p x.cube.support x.cube.rightExponent‖^2≤Z^Lcap) →
      (∀x∈source,‖eisEmbedding <| ∏i∈cubeActiveSupport x.cube.support
        (fun i=>x.cube.leftExponent i+x.cube.rightExponent i) x.cube.leftBit x.cube.rightBit,p i‖≤Z^Lcap) →
      (∀x∈source,primeProductNorm p x.firstCommon≤Z^Lcap) →
      (∀x∈source,primeProductNorm p x.quotientSupport≤Z^Lcap) →
      (∀x∈source,∀G∈pool.powerset,∀E:G.powerset,
        correlatedSecondRadius p (secondParentDivisor p <| parent p x) G E.val
          (X*Real.exp M) Y (Z^tau)≤R G E.val) →
      Z^kappa*Real.exp ((9/2:ℝ)*(eta*Real.log Z))*(32*512*(2:ℝ)^slots.card*
      (∑ray:RayCharacter×RayCharacter,∑core:FirstCoreIndex,∑J∈slots.powerset,
        ‖∑y∈wholeAssignedParents p (fun x=>extra x.cube) source negative J lists,
        coefficient p J a (globalPriorityOuter p hg negative Ψ m ray core w) y*
        priorityTailParent p hg hp hinj extra pool negative
          (firstCoreTwist negative (if negative then ray.1 else ray.2) Ψ core)
          m slots J lists a (principalWindow om lo hi hlo hs negative height) X Y R y‖))≤
      C*(4:ℝ)^slots.card*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
        SchwartzMap.seminorm ℝ 0 0 om^2*Z^(-saving) := by
  obtain ⟨s,C,hC,hbound⟩ := global_parent_tail_aggregate_rapid Jmax Lcap tau (saving+Lcap) hLcap htau
  refine ⟨s,C,hC,?_⟩
  intro ι σ _ _ p hp _ hg hinj hcop hc Jo hJo extra pool source negative Ψ m w slots lists a
    hslots ha hΨ hw om lo hi hlo hs X M Y Z height kappa eta R hkappa hX hhi hZ hY hscale hy hyi hXcap
    hsource hextra hb₁ hb₂ hactive hcommon hquot hR
  have hz := zero_lt_one.trans_le hZ
  have hh := hbound p hp hg hinj hcop hc Jo hJo extra pool source negative Ψ m w slots lists a
    hslots ha hΨ hw om lo hi hlo hs X M Y Z height R hX hhi hZ hY hscale hy hyi hXcap
    hsource hextra hb₁ hb₂ hactive hcommon hquot hR
  have hP : Z^kappa*Real.exp ((9/2:ℝ)*(eta*Real.log Z))≤Z^Lcap := by
    rw [show Z^kappa*Real.exp ((9/2:ℝ)*(eta*Real.log Z))=Z^(kappa+(9/2:ℝ)*eta) by
      rw [Real.rpow_add hz,Real.rpow_def_of_pos hz <| (9/2:ℝ)*eta]
      congr 2
      ring]
    exact Real.rpow_le_rpow_of_exponent_le hZ hkappa
  apply mul_le_mul_of_nonneg_left hh (by positivity) |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hP <| by positivity) (by
      trans C*(4:ℝ)^slots.card*s.sup (schwartzSeminormFamily ℝ ℝ ℂ) rowMajorant*
          SchwartzMap.seminorm ℝ 0 0 om^2*(Z^Lcap*Z^(-(saving+Lcap)))
      · ring
      · rw [show Z^Lcap*Z^(-(saving+Lcap))=Z^(-saving) by
          rw [←Real.rpow_add hz]
          congr 1
          ring])

end OAI.SevenEighths.InverseMomentGlobalPriorityTail
