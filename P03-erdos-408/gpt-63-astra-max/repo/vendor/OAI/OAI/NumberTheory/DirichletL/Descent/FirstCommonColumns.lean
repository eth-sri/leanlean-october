module

public import OAI.NumberTheory.DirichletL.Descent.SecondPass
public import OAI.NumberTheory.DirichletL.Descent.DensityAssembly

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open SecondPassArithmetic FirstCauchyArithmetic RayFourExpansion
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

theorem firstCoreInputRow_marked_priority
    (F D B A : Finset ι) (v : ι → ℕ) (ε₁ ε₂ : ι → Bool)
    (negative : Bool) (χ : RayCharacter) (Ψ : Eis →* ℂ) (m : Eis)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (H : Finset ι → ℂ) (V : ℝ → ℂ) (y : Finset ι → ℝ)
    (c d : Eis) (r : FirstCoreIndex) (t : ℝ) (z : Eis) :
    firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m
      (fun U => primeMark slots lists a (A ∪ U) * H U) V y c d r t z =
    ∑ J ∈ slots.powerset, primeMark J lists a (A ∪ D) *
      firstCoreInputRow p hg F D B v ε₁ ε₂ negative χ Ψ m
        (fun U => primeMark (slots \ J) (lists · \ (A ∪ D)) a U * H U)
        V y c d r t z := by
  unfold firstCoreInputRow inputConjugateRow supportConjugateSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  have he := primeMark_priority slots lists a (A ∪ D) U
  simp only [primeMark_residual_lists] at he
  have hset : (D ∪ U) \ (A ∪ D) = U \ (A ∪ D) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  simp only [secondInputCoefficient, firstCoreTest, ← Finset.union_assoc]
  rw [he]
  simp only [Finset.sum_mul, Finset.mul_sum, ← primeMark_residual_lists, hset]
  apply Finset.sum_congr rfl
  intro J hJ
  ring

end

section
open scoped Classical
open FourierBridge
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

theorem firstOuterPhase_norm (h : Fin 9 → ℝ) (a : Fin 7 → ℝ) :
    ‖firstOuterPhase h a‖ = 1 := by
  simp [firstOuterPhase,norm_prod,logPhase_norm]

end

section
open scoped Classical
open ActualEisensteinCubic FirstCauchyArithmetic CoprimeMobiusExtension RayFourExpansion
open MixedCrossSeparation

section
variable {ι : Type*} [DecidableEq ι]

theorem first_coprime_coupled_reindex (P : ι → EisIdeal) [∀ i, P i |>.IsMaximal]
    (hprime : ∀ i, Prime <| P i) (hinj : Function.Injective P)
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ P i) (B : Finset ι)
    (C₁ C₂ : Finset ι → ℂ) (H : Finset ι → Finset ι → ℂ) (h : Eis) :
    (∑ S ∈ B.powerset, ∑ T ∈ B.powerset, if Disjoint S T then
      H S T * star (supportMobius P S * C₁ S * star (finiteSquarefreeRow P hg S h)) *
        (supportMobius P T * C₂ T * star (finiteSquarefreeRow P hg T h)) else 0) =
    ∑ D ∈ B.powerset, supportMobius P D * rowCoprimeMask P D h *
      ∑ U ∈ (B \ D).powerset, ∑ V ∈ (B \ D).powerset,
        H (D ∪ U) (D ∪ V) *
          star (supportMobius P U * C₁ (D ∪ U) * star (finiteSquarefreeRow P hg U h)) *
            (supportMobius P V * C₂ (D ∪ V) * star (finiteSquarefreeRow P hg V h)) := by
  rw [double_sum_disjoint_reindexed]
  apply Finset.sum_congr rfl
  intro D hD
  rw [← prime_product_moebius P hprime hinj D]
  change supportMobius P D * _ = _
  rw [mul_assoc]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  have hdU := Finset.disjoint_of_subset_right
    (Finset.mem_powerset.mp hU) disjoint_sdiff_self_right
  have hdV := Finset.disjoint_of_subset_right
    (Finset.mem_powerset.mp hV) disjoint_sdiff_self_right
  have hmu (S T : Finset ι) (hd : Disjoint S T) :
      supportMobius P (S ∪ T) = supportMobius P S * supportMobius P T := by
    simp only [supportMobius,prime_product_moebius P hprime hinj,
      Finset.card_union_of_disjoint hd,pow_add]
  have hrow (S T : Finset ι) (hd : Disjoint S T) :
      finiteSquarefreeRow P hg (S ∪ T) h =
        finiteSquarefreeRow P hg S h * finiteSquarefreeRow P hg T h := Finset.prod_union hd
  rw [hmu D U hdU,hmu D V hdV,hrow D U hdU,hrow D V hdV]
  simp only [star_mul,star_star,star_supportMobius]
  have hm := supportMobius_sq P hprime hinj D
  have hz := finiteSquarefreeRow_self_pair P hg D h
  grind

theorem first_quadratic_coupled_reindex
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
    (hinj : Function.Injective <| spans p)
    (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)
    (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2) (B : Finset ι)
    (C₁ C₂ : Finset ι → ℂ) (H : Finset ι → Finset ι → ℂ) (h : Eis) :
    (∑ S ∈ B.powerset, ∑ T ∈ B.powerset, if Disjoint S T then
      H S T * quadraticCrossPhase p hg S T *
        star (supportMobius (spans p) S * C₁ S * star (finiteSquarefreeRow (spans p) hg S h)) *
        (supportMobius (spans p) T * C₂ T * star (finiteSquarefreeRow (spans p) hg T h)) else 0) =
    ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2 *
      ∑ D ∈ B.powerset, supportMobius (spans p) D * rowCoprimeMask (spans p) D h *
        ∑ U ∈ (B \ D).powerset, ∑ V ∈ (B \ D).powerset,
          H (D ∪ U) (D ∪ V) *
          star (supportMobius (spans p) U *
            (star (supportRay p r.1 <| D ∪ U)*C₁ (D ∪ U)) * star (finiteSquarefreeRow (spans p) hg U h)) *
          (supportMobius (spans p) V *
            (supportRay p r.2 (D ∪ V)*C₂ (D ∪ V)) * star (finiteSquarefreeRow (spans p) hg V h)) := by
  let P := spans p
  have hcop : Pairwise <| Function.onFun IsCoprime P := fun i j hij => Ideal.isCoprime_of_isMaximal <| hinj.ne hij
  have hprime (i : ι) := Ideal.prime_of_isPrime (NeZero.ne <| P i) inferInstance
  let T := fun (r : RayCharacter × RayCharacter) (S V : Finset ι) => if Disjoint S V then
    H S V * star (supportMobius P S * (star (supportRay p r.1 S)*C₁ S) * star (finiteSquarefreeRow P hg S h)) *
      (supportMobius P V * (supportRay p r.2 V*C₂ V) * star (finiteSquarefreeRow P hg V h)) else 0
  have he (S V : Finset ι) :
      (if Disjoint S V then H S V * quadraticCrossPhase p hg S V *
        star (supportMobius P S*C₁ S*star (finiteSquarefreeRow P hg S h)) *
          (supportMobius P V*C₂ V*star (finiteSquarefreeRow P hg V h)) else 0) =
      ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2*T r S V := by
    by_cases hd : Disjoint S V
    · rw [ite_eq_left hd,quadraticCrossPhase_character_expansion p hp hcop hg hc S V hd]
      simp only [Fintype.sum_prod_type,T,ite_eq_left hd,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ hχ
      apply Finset.sum_congr rfl
      intro η hη
      simp only [supportRay,star_mul,star_star]
      ring
    · simp [T,hd]
  calc
    _ = ∑ S ∈ B.powerset, ∑ V ∈ B.powerset,
        ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2*T r S V := by
      apply Finset.sum_congr rfl
      intro S hS
      exact Finset.sum_congr rfl fun V hV => he S V
    _ = ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2 *
        ∑ S ∈ B.powerset, ∑ V ∈ B.powerset, T r S V := by
      simp only [Finset.mul_sum]
      exact Eq.trans (by
          apply Finset.sum_congr rfl
          intro S hS
          exact Finset.sum_comm)
        Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      congr 1
      apply first_coprime_coupled_reindex <;> assumption

end
open scoped SchwartzMap
open FirstPassCubeLabels

theorem firstNormProfile_common_support (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ)
    (A₁ A₂ C D R T H X₁ X₂ K : ℝ) (hT : 0 ≤ T) :
    firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K ![A₁,A₂,C,D,R,1,H,T*X₁,T*X₂] =
      firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K ![A₁,A₂,C,D,R,T,H,X₁,X₂] := by
  have hroot : Real.sqrt (T*X₁)*Real.sqrt (T*X₂) =
      T*Real.sqrt X₁*Real.sqrt X₂ := by
    rw [Real.sqrt_mul hT,Real.sqrt_mul hT]
    trans Real.sqrt T^2*Real.sqrt X₁*Real.sqrt X₂
    · ring
    · rw [Real.sq_sqrt hT]
  unfold firstNormProfile
  simp only [Finset.prod_const_one,one_mul,Matrix.cons_val_zero,
    Fin.isValue,]
  change W₁ (A₁*C*1*(T*X₁))*W₂ (A₂*C*1*(T*X₂))*
      EisensteinSchwartzPoisson.paperRadialFourier Φ (K*H/(D*R*1^2*(T*X₁)*(T*X₂))) /
        ((D:ℂ)*(Real.sqrt R:ℂ)*(1:ℂ)*(Real.sqrt <| T*X₁:ℂ)*(Real.sqrt <| T*X₂:ℂ)) =
    W₁ (A₁*C*T*X₁)*W₂ (A₂*C*T*X₂)*
      EisensteinSchwartzPoisson.paperRadialFourier Φ (K*H/(D*R*T^2*X₁*X₂)) /
        ((D:ℂ)*(Real.sqrt R:ℂ)*(T:ℂ)*(Real.sqrt X₁:ℂ)*(Real.sqrt X₂:ℂ))
  simp only [mul_one,one_pow]
  rw [show A₁*C*(T*X₁) = A₁*C*T*X₁ from by ring,
    show A₂*C*(T*X₂) = A₂*C*T*X₂ from by ring,
    show K*H/(D*R*(T*X₁)*(T*X₂)) = K*H/(D*R*T^2*X₁*X₂) from by ring]
  have hc : (Real.sqrt <| T*X₁:ℂ)*(Real.sqrt <| T*X₂:ℂ) =
      (T:ℂ)*(Real.sqrt X₁:ℂ)*(Real.sqrt X₂:ℂ) := by exact_mod_cast hroot
  grind

theorem firstNormProfile_actual_common {ι : Type*} [DecidableEq ι]
    (p : ι → Eis) (hp : ∀ i, p i ≠ 0) (D U V : Finset ι)
    (hDU : Disjoint D U) (hDV : Disjoint D V)
    (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C E R H K : ℝ) :
    firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
      ![A₁,A₂,C,E,R,1,H,primeProductNorm p (D∪U),primeProductNorm p (D∪V)] =
    firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
      ![A₁,A₂,C,E,R,primeProductNorm p D,H,primeProductNorm p U,primeProductNorm p V] := by
  rw [primeProductNorm_union p D U hDU,primeProductNorm_union p D V hDV]
  exact firstNormProfile_common_support W₁ W₂ Φ A₁ A₂ C E R _ H _ _ K
    (primeProductNorm_pos p hp D).le

variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

def firstCoupledRayColumns (F : Finset ι) (C₁ C₂ : Finset ι → ℂ)
    (H : Finset ι → Finset ι → ℂ) (h : Eis) : ℂ :=
  ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2 *
    ∑ D ∈ F.powerset, supportMobius (spans p) D * rowCoprimeMask (spans p) D h *
      ∑ U ∈ (F \ D).powerset, ∑ V ∈ (F \ D).powerset,
        H (D ∪ U) (D ∪ V) *
        star (supportMobius (spans p) U *
          (star (supportRay p r.1 <| D ∪ U)*C₁ (D ∪ U)) * star (finiteSquarefreeRow (spans p) hg U h)) *
        (supportMobius (spans p) V *
          (supportRay p r.2 (D ∪ V)*C₂ (D ∪ V)) * star (finiteSquarefreeRow (spans p) hg V h))

theorem actual_first_gauss_coupled_reindex
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (F B : Finset ι) (hFB : Disjoint F B)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (C₁ C₂ : Finset ι → ℂ)
    (H : Finset ι → Finset ι → ℂ) (d h : Eis) :
    (∑ N ∈ F.powerset, ∑ P ∈ F.powerset, if Disjoint N P then
      H N P * threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h else 0) =
    cubeBaseFactor p hp hg B v ε₁ ε₂ d h *
      firstCoupledRayColumns p hg F
        (cubeMinusCoefficient p hp hcop hg B v ε₁ ε₂ C₁ d)
        (cubePlusCoefficient p hp hcop hg B v ε₁ ε₂ C₂ d) H h := by
  rw [firstCoupledRayColumns, ← first_quadratic_coupled_reindex p hp hinj hg hc]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N hN
  apply Finset.sum_congr rfl
  intro P hP
  by_cases hd : Disjoint N P
  · simp only [hd,ite_true]
    rw [threeGaussRowFactor_eq_ray_columns p hp hcop hg hc hpr N P B hd
      (hFB.mono_left <| Finset.mem_powerset.mp hN) <| hFB.mono_left <| Finset.mem_powerset.mp hP]
    ring
  · simp [hd]

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels FirstCauchyArithmetic RayFourExpansion
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

def firstCommonCoefficient (C₁ C₂ : Finset ι → ℂ)
    (r : RayCharacter × RayCharacter) (D U V : Finset ι) (h : Eis) : ℂ :=
  star (supportMobius (spans p) U *
    (star (supportRay p r.1 <| D ∪ U)*C₁ (D ∪ U)) *
      star (finiteSquarefreeRow (spans p) hg U h)) *
  (supportMobius (spans p) V *
    (supportRay p r.2 (D ∪ V)*C₂ (D ∪ V)) *
      star (finiteSquarefreeRow (spans p) hg V h))

def firstPhysicalCommonRows (F : Finset ι) (C₁ C₂ : Finset ι → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C R K : ℝ) (d h : Eis) : ℂ :=
  ∑ r : RayCharacter × RayCharacter, crossCoeff r.1 r.2 *
    ∑ D ∈ F.powerset, supportMobius (spans p) D *
      rowCoprimeMask (spans p) D h *
      ∑ U ∈ (F \ D).powerset, ∑ V ∈ (F \ D).powerset,
        firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
          ![A₁,A₂,C,‖eisEmbedding d‖^2,R,primeProductNorm p D,
            ‖eisEmbedding h‖^2,primeProductNorm p U,primeProductNorm p V] *
          firstCommonCoefficient p hg C₁ C₂ r D U V h

theorem actual_first_physical_common
    (hinj : Function.Injective <| spans p)
    (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯) ≠ 2)
    (hpr : ∀ i, ConcretePrimeRowBridge.goodLambda^2 ∣ p i-1)
    (F B : Finset ι) (hFB : Disjoint F B)
    (v : ι → ℕ) (ε₁ ε₂ : ι → Bool) (C₁ C₂ : Finset ι → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C K : ℝ) (d h : Eis) :
    (‖eisEmbedding d‖^2 : ℂ)⁻¹ *
      (∑ N ∈ F.powerset, ∑ P ∈ F.powerset, if Disjoint N P then
        canonicalPairMode p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ Φ
          (fun y => W₁ <| A₁*C*Real.exp y) (fun y => W₂ <| A₂*C*Real.exp y) 1 1 K d h else 0) =
    (K:ℂ) * cubeBaseFactor p hp hg B v ε₁ ε₂ d h *
      firstPhysicalCommonRows p hg F
        (cubeMinusCoefficient p hp hcop hg B v ε₁ ε₂ C₁ d)
        (cubePlusCoefficient p hp hcop hg B v ε₁ ε₂ C₂ d)
        W₁ W₂ Φ A₁ A₂ C (primeProductNorm p <| cubeActiveSupport B v ε₁ ε₂) K d h := by
  let R := primeProductNorm p <| cubeActiveSupport B v ε₁ ε₂
  let H := fun N P : Finset ι => firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K
    ![A₁,A₂,C,‖eisEmbedding d‖^2,R,1,‖eisEmbedding h‖^2,primeProductNorm p N,primeProductNorm p P]
  calc
    _ = (K:ℂ) * (∑ N ∈ F.powerset, ∑ P ∈ F.powerset, if Disjoint N P then
        H N P*threeGaussRowFactor p hp hcop hg N P B v ε₁ ε₂ C₁ C₂ d h else 0) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      apply Finset.sum_congr rfl
      intro P hP
      by_cases hd : Disjoint N P
      · simp only [hd,ite_true]
        simpa only [H,R,mul_assoc] using canonicalPairMode_whole_profile p hp hcop hg
          N P B hd (hFB.mono_left <| Finset.mem_powerset.mp hN)
          (hFB.mono_left <| Finset.mem_powerset.mp hP) v ε₁ ε₂ C₁ C₂ W₁ W₂ Φ A₁ A₂ C K d h
      · simp [hd]
    _ = _ := by
      rw [actual_first_gauss_coupled_reindex p hp hcop hg hinj hc hpr F B hFB, mul_assoc]
      apply congrArg fun z => (K:ℂ)*(cubeBaseFactor p hp hg B v ε₁ ε₂ d h*z)
      unfold firstCoupledRayColumns firstPhysicalCommonRows
      apply Finset.sum_congr rfl
      intro r hr
      apply congrArg (crossCoeff r.1 r.2*·)
      apply Finset.sum_congr rfl
      intro D hD
      apply congrArg fun z => supportMobius (spans p) D *
        rowCoprimeMask (spans p) D h*z
      apply Finset.sum_congr rfl
      intro U hU
      apply Finset.sum_congr rfl
      intro V hV
      have hDU := Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp hU) disjoint_sdiff_self_right
      have hDV := Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp hV) disjoint_sdiff_self_right
      dsimp only [H]
      rw [firstNormProfile_actual_common p hp D U V hDU hDV]
      simp only [firstCommonCoefficient,R,mul_assoc]

end

section
open scoped Classical SchwartzMap
open ActualEisensteinCubic FirstPassCubeLabels FirstCauchyArithmetic RayFourExpansion
open ConcreteTraceCRT (eisEmbedding)

abbrev FirstCommonIndex (ι : Type*) :=
  (RayCharacter × RayCharacter) × (Σ _ : Finset ι, Finset ι × Finset ι)

def firstCommonIndices {ι : Type*} [DecidableEq ι] (F : Finset ι) : Finset <| FirstCommonIndex ι :=
  Finset.univ ×ˢ F.powerset.sigma (fun D => (F\D).powerset ×ˢ (F\D).powerset)

def firstCommonNorms {ι : Type*} (p : ι → Eis) (A₁ A₂ C R : ℝ) (d h : Eis)
    (j : FirstCommonIndex ι) : Fin 9 → ℝ :=
  ![A₁,A₂,C,‖eisEmbedding d‖^2,R,primeProductNorm p j.2.1,
    ‖eisEmbedding h‖^2,primeProductNorm p j.2.2.1,primeProductNorm p j.2.2.2]

variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) [MaximalSpans p]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

def firstCommonWeight (C₁ C₂ : Finset ι → ℂ) (h : Eis) (j : FirstCommonIndex ι) : ℂ :=
  crossCoeff j.1.1 j.1.2 * supportMobius (spans p) j.2.1 *
    rowCoprimeMask (spans p) j.2.1 h *
    firstCommonCoefficient p hg C₁ C₂ j.1 j.2.1 j.2.2.1 j.2.2.2 h

theorem firstPhysicalCommonRows_indexed (F : Finset ι) (C₁ C₂ : Finset ι → ℂ)
    (W₁ W₂ : ℝ → ℂ) (Φ : 𝒮ℂ) (A₁ A₂ C R K : ℝ) (d h : Eis) :
    firstPhysicalCommonRows p hg F C₁ C₂ W₁ W₂ Φ A₁ A₂ C R K d h =
    ∑ j ∈ firstCommonIndices F, firstCommonWeight p hg C₁ C₂ h j *
      firstNormProfile W₁ W₂ Φ (fun _ _ => 1) K (firstCommonNorms p A₁ A₂ C R d h j) := by
  simp only [firstPhysicalCommonRows,firstCommonIndices,Finset.sum_product,Finset.sum_sigma,
    firstCommonWeight,firstCommonNorms,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro D hD
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  ring

end
open scoped Classical
open FirstPassCubeLabels FirstCauchyArithmetic RayFourExpansion JointLogSeparation FourierBridge
open ConcreteTraceCRT (eisEmbedding)
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) [MaximalSpans p]
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

section
variable (F D : Finset ι)

def firstCommonColumn (C : Finset ι → ℂ) (negative : Bool)
    (χ : RayCharacter) (ω : ℝ → ℂ) (X t : ℝ) (h : Eis) : ℂ :=
  supportConjugateSum (spans p) hg (F\D)
    (fun U => (if negative then star <| supportRay p χ <| D∪U else supportRay p χ <| D∪U) *
      C (D∪U) * (if negative then star <| ω (primeProductNorm p U/X)*
        logPhase t (Real.log <| primeProductNorm p U/X) else
        ω (primeProductNorm p U/X)*logPhase t (Real.log <| primeProductNorm p U/X))) h

theorem firstCommonColumn_pair (C₁ C₂ : Finset ι → ℂ)
    (r : RayCharacter × RayCharacter) (ω₁ ω₂ : ℝ → ℂ) (X₁ X₂ t₁ t₂ : ℝ) (h : Eis) :
    (∑ U ∈ (F\D).powerset, ∑ V ∈ (F\D).powerset,
      firstCommonCoefficient p hg C₁ C₂ r D U V h *
        (ω₁ (primeProductNorm p U/X₁)*ω₂ (primeProductNorm p V/X₂)) *
        logPhase t₁ (Real.log <| primeProductNorm p U/X₁) *
        logPhase t₂ (Real.log <| primeProductNorm p V/X₂)) =
    star (firstCommonColumn p hg F D C₁ true r.1 ω₁ X₁ t₁ h) *
      firstCommonColumn p hg F D C₂ false r.2 ω₂ X₂ t₂ h := by
  simp only [firstCommonColumn,supportConjugateSum,star_sum,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  simp only [firstCommonCoefficient,Bool.false_eq_true,ite_false,ite_true,star_mul,star_star]
  ring

end

variable (A₁ A₂ C R : ℝ) (d h : Eis) (D : Finset ι) (s : Fin 9 → ℝ)

def firstCommonOuterLog : Fin 7 → ℝ :=
  ![Real.log (A₁/s 0),Real.log (A₂/s 1),Real.log (C/s 2),Real.log (‖eisEmbedding d‖^2/s 3),
    Real.log (R/s 4),Real.log (primeProductNorm p D/s 5),Real.log (‖eisEmbedding h‖^2/s 6)]

omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem first_common_source_mode
    (j : FirstCommonIndex ι) (z : Frequency × (Fin 9 → ℝ)) :
    pureProfileMode firstLeftSlope firstRightSlope firstKernelSlope
      (firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s) z.1 z.2 =
    firstOuterPhase (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2)
      (firstCommonOuterLog p A₁ A₂ C R d h j.2.1 s) *
    logPhase (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 7)
      (Real.log <| primeProductNorm p j.2.2.1/s 7) *
    logPhase (profileHeight firstLeftSlope firstRightSlope firstKernelSlope z.1 z.2 8)
      (Real.log <| primeProductNorm p j.2.2.2/s 8) := by
  have hy : firstRelativeLog (firstCommonNorms p A₁ A₂ C R d h j) s =
      firstCoordinates (firstCommonOuterLog p A₁ A₂ C R d h j.2.1 s)
        (Real.log <| primeProductNorm p j.2.2.1/s 7)
        (Real.log <| primeProductNorm p j.2.2.2/s 8) := by
    funext i
    fin_cases i <;> rfl
  rw [hy,first_mode_split]

end OAI.SevenEighths.InverseMoment
