module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.GlobalBinLoss

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ActualEisensteinCubic ShortDraftLatticeCount EisensteinEmbedding ConcreteTraceCRT Ideal NumberField Set

open scoped Classical

namespace CubicEisenstein

section

open scoped MatrixGroups

section

local notation "O" => ActualEisensteinCubic.O

def integralRowPair (M : SL(2,O))  :=
  (fun j => M 0 j,fun j => M 1 j)

lemma integralRowPair_injective : Function.Injective integralRowPair := by
  intro M N h
  apply Subtype.ext
  funext i j
  fin_cases i
  · exact congrFun (congrArg Prod.fst h) j
  · exact congrFun (congrArg Prod.snd h) j

lemma matrixFrobenius_integral (M : SL(2,O)) (g) :
    matrixFrobenius (integralComplexMatrix M*g)=
      integralRowEnergy g (integralRowPair M).1+integralRowEnergy g (integralRowPair M).2 := by
  rw [matrixFrobenius,complexMatrixRow_mul,complexMatrixRow_mul]
  rfl

section
variable (g : SL(2,ℂ))

lemma integralRowEnergy_nonneg (v) : 0 ≤ integralRowEnergy g v := by
  unfold integralRowEnergy rowEnergy
  positivity

theorem integral_frobenius_sublevel_finite (C) :
    Set.Finite {M : SL(2,O) | matrixFrobenius (integralComplexMatrix M*g)≤C} := by
  have hs := integralRowEnergy_sublevel_finite g C
  apply (Set.Finite.preimage integralRowPair_injective.injOn (hs.prod hs)).subset
  intro M hM
  grind [matrixFrobenius_integral, integralRowEnergy_nonneg]

end

theorem subgroup_hyperbolic_sublevel_finite (H : Subgroup (SL(2,O)))
    (w : HyperbolicSpace) (C : ℝ) :
    Set.Finite {M : H | hyperbolicFrobenius (integralComplexMatrix (M:SL(2,O)) • w)≤C} := Set.Finite.preimage Subtype.val_injective.injOn (show Set.Finite {M : SL(2,O) | hyperbolicFrobenius (integralComplexMatrix M • w)≤C} by
        induction w using Quotient.inductionOn with | _ g =>
          exact integral_frobenius_sublevel_finite g C)

end

section

open CubicKubota

local notation "O" => ActualEisensteinCubic.O

lemma integralComplexMatrix_injective : Function.Injective integralComplexMatrix := by
  intro M N h
  apply Subtype.ext
  funext i j
  apply eisEmbedding_injective
  exact congrArg (fun A => A i j) h

section
variable (k : SL(2,ℂ)) (hk : k∈compactSubgroup)
include hk

lemma unitary_row_normSq (i) :
    Complex.normSq (k i 0)+Complex.normSq (k i 1)=1 := by
  have he := congrArg (fun A => (A i i).re) (Matrix.mem_unitaryGroup_iff.mp hk)
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.one_apply_eq,
    Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.one_re] at he
  simp only [Complex.normSq_apply]
  nlinarith

lemma unitary_trace_norm_le_two : ‖k 0 0+k 1 1‖≤2 := by
  have h0 := unitary_row_normSq k hk 0
  have h1 := unitary_row_normSq k hk 1
  have ha : ‖k 0 0‖≤1 := by
    rw [Complex.normSq_eq_norm_sq] at h0
    nlinarith [Complex.normSq_nonneg (k 0 1)]
  have hd : ‖k 1 1‖≤1 := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h1
    nlinarith
  exact (norm_add_le _ _).trans (by linarith)

lemma unitary_trace_two_eq_one
    (ht : k 0 0+k 1 1=2) : k=1 := by
  have h0 := unitary_row_normSq k hk 0
  have h1 := unitary_row_normSq k hk 1
  have htR := congrArg Complex.re ht
  norm_num [Complex.add_re] at htR
  have hs : Complex.normSq (k 0 0-1)+Complex.normSq (k 0 1)+
      Complex.normSq (k 1 0)+Complex.normSq (k 1 1-1)=0 := by
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero] at *
    nlinarith
  have ha : k 0 0=1 := sub_eq_zero.mp (Complex.normSq_eq_zero.mp (by
    nlinarith [Complex.normSq_nonneg (k 0 0-1),Complex.normSq_nonneg (k 0 1),
      Complex.normSq_nonneg (k 1 0),Complex.normSq_nonneg (k 1 1-1)]))
  have hb : k 0 1=0 := Complex.normSq_eq_zero.mp (by
    grind)
  have hc : k 1 0=0 := Complex.normSq_eq_zero.mp (by
    grind)
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j <;> simpa using by first | exact ha | exact hb | exact hc | exact show k 1 1=1 by grind

end

variable (M : levelThree)

lemma levelThree_unitary_conjugate_eq_one (g)
    (hk : g⁻¹*complexMatrix M*g∈compactSubgroup) : M=1 := by
  let k := g⁻¹*complexMatrix M*g
  have htr := show (g⁻¹* complexMatrix M *g) 0 0+(g⁻¹* complexMatrix M *g) 1 1=(complexMatrix M) 0 0+(complexMatrix M) 1 1 by
      have ht := Matrix.trace_mul_cycle
        ((g⁻¹:SL(2,ℂ)):Matrix (Fin 2) (Fin 2) ℂ)
        (complexMatrix M :Matrix (Fin 2) (Fin 2) ℂ) (g:Matrix (Fin 2) (Fin 2) ℂ)
      have hi : (g:Matrix (Fin 2) (Fin 2) ℂ)* ((g⁻¹:SL(2,ℂ)):Matrix (Fin 2) (Fin 2) ℂ) =1 :=
        congrArg (fun A : SL(2,ℂ) => (A:Matrix (Fin 2) (Fin 2) ℂ)) (mul_inv_cancel g)
      rw [hi,Matrix.one_mul] at ht
      simpa only [Matrix.SpecialLinearGroup.coe_mul,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two] using ht
  have hnorm : ‖complexMatrix M 0 0+complexMatrix M 1 1-2‖≤4 := by
    have hb := unitary_trace_norm_le_two k hk
    rw [htr] at hb
    have hn := norm_sub_le (complexMatrix M 0 0+complexMatrix M 1 1) (2:ℂ)
    norm_num at hn
    linarith
  obtain ⟨a,ha⟩ := show (9:O)∣ (M:SL(2,O)) 0 0+(M:SL(2,O)) 1 1-2 by
      have ha : (3:O)∣ (M:SL(2,O)) 0 0-1 := by simpa using levelThree_entry M 0 0
      have hd : (3:O)∣ (M:SL(2,O)) 1 1-1 := by simpa using levelThree_entry M 1 1
      have hb : (3:O)∣(M:SL(2,O)) 0 1 := by simpa using levelThree_entry M 0 1
      have hc : (3:O)∣(M:SL(2,O)) 1 0 := by simpa using levelThree_entry M 1 0
      have hdet : (M:SL(2,O)) 0 0*(M:SL(2,O)) 1 1-(M:SL(2,O)) 0 1*(M:SL(2,O)) 1 0=1 := by
        simpa only [Matrix.det_fin_two] using (M:SL(2,O)).property
      have he : (M:SL(2,O)) 0 0+(M:SL(2,O)) 1 1-2=
          (M:SL(2,O)) 0 1*(M:SL(2,O)) 1 0-
            ((M:SL(2,O)) 0 0-1)*((M:SL(2,O)) 1 1-1) := by linear_combination hdet
      rw [he]
      exact dvd_sub (by simpa only [show (3:O)*3=9 by ring] using mul_dvd_mul hb hc) (by simpa only [show (3:O)*3=9 by ring] using mul_dvd_mul ha hd)
  have hmap : complexMatrix M 0 0+complexMatrix M 1 1-2=(9:ℂ)*eisEmbedding a := by
    change eisEmbedding ((M:SL(2,O)) 0 0)+eisEmbedding ((M:SL(2,O)) 1 1)-2=(9:ℂ)*eisEmbedding a
    simpa only [map_add,map_sub,map_ofNat,map_mul] using congrArg eisEmbedding ha
  have hM1 : complexMatrix M=1 := by
    have h := congrArg (fun A => g*A*g⁻¹) (unitary_trace_two_eq_one k hk (by
        rw [htr]
        apply sub_eq_zero.mp
        rw [hmap,show a=0 by
            by_contra hne
            have hn := one_le_normSq_embedding a hne
            rw [Complex.normSq_eq_norm_sq] at hn
            have hn1 : 1≤‖eisEmbedding a‖ := by nlinarith [norm_nonneg (eisEmbedding a)]
            rw [hmap,norm_mul] at hnorm
            norm_num at hnorm
            linarith,map_zero,mul_zero]))
    simpa [k,mul_assoc] using h
  apply Subtype.ext
  apply integralComplexMatrix_injective
  simpa only [map_one,integralComplexMatrix_levelThree] using hM1

theorem levelThree_action_free (w : HyperbolicSpace)
    (hw : complexMatrix M • w=w) : M=1 := by
  induction w using Quotient.inductionOn with | _ g =>
    apply levelThree_unitary_conjugate_eq_one M g
    have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hw.symm)
    simpa only [mul_assoc,smul_eq_mul] using hrel

end

open CubicKubota

local notation "O" => ActualEisensteinCubic.O

section
variable (w : HyperbolicSpace)

def hyperbolicKeyCoordinates : Fin 9 → ℝ :=
  ![hyperbolicFrobenius w,(hyperbolicGram w 0 0).re,(hyperbolicGram w 0 0).im,
    (hyperbolicGram w 0 1).re,(hyperbolicGram w 0 1).im,
    (hyperbolicGram w 1 0).re,(hyperbolicGram w 1 0).im,
    (hyperbolicGram w 1 1).re,(hyperbolicGram w 1 1).im]

def hyperbolicOrderKey  := toLex (hyperbolicKeyCoordinates w)

end

lemma hyperbolicOrderKey_injective : Function.Injective hyperbolicOrderKey := by
  intro w u h
  have hc := congrArg ofLex h
  apply hyperbolicGram_injective
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext
  · exact congrFun hc 1
  · exact congrFun hc 2
  · exact congrFun hc 3
  · exact congrFun hc 4
  · exact congrFun hc 5
  · exact congrFun hc 6
  · exact congrFun hc 7
  · exact congrFun hc 8

lemma hyperbolicOrderKey_lt_of_frobenius {w u }
    (h : hyperbolicFrobenius w<hyperbolicFrobenius u) : hyperbolicOrderKey w<hyperbolicOrderKey u := by
  refine ⟨0,?_,h⟩
  simp

attribute [fun_prop] hyperbolicGram_continuous hyperbolicFrobenius_continuous

lemma hyperbolicKeyCoordinates_continuous (i) :
    Continuous (fun w => hyperbolicKeyCoordinates w i) := by
  fin_cases i <;> simp only [hyperbolicKeyCoordinates] <;> fun_prop

lemma hyperbolicOrderKey_le_measurable {X } [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (f g : X → HyperbolicSpace) (hf : Continuous f) (hg : Continuous g) :
    MeasurableSet {x | hyperbolicOrderKey (f x)≤hyperbolicOrderKey (g x)} := by
  rw [show {x | hyperbolicOrderKey (f x)≤hyperbolicOrderKey (g x)}= {x | hyperbolicOrderKey (g x)<hyperbolicOrderKey (f x)}ᶜ by
      ext x
      change hyperbolicOrderKey (f x)≤hyperbolicOrderKey (g x) ↔ ¬hyperbolicOrderKey (g x)<hyperbolicOrderKey (f x)
      exact ⟨not_lt_of_ge,le_of_not_gt⟩]
  exact (show MeasurableSet {x | hyperbolicOrderKey (g x)<hyperbolicOrderKey (f x)} by
      change MeasurableSet {x | ∃i : Fin 9,(∀j : Fin 9,j < i → hyperbolicKeyCoordinates (g x) j=hyperbolicKeyCoordinates (f x) j) ∧
        hyperbolicKeyCoordinates (g x) i<hyperbolicKeyCoordinates (f x) i}
      simp only [Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
      apply MeasurableSet.iUnion
      intro i
      apply MeasurableSet.inter
      · apply MeasurableSet.iInter
        intro j
        apply MeasurableSet.iInter
        intro hj
        exact (isClosed_eq ((hyperbolicKeyCoordinates_continuous j).comp hg)
          ((hyperbolicKeyCoordinates_continuous j).comp hf)).measurableSet
      · exact measurableSet_lt ((hyperbolicKeyCoordinates_continuous i).comp hg).measurable
          ((hyperbolicKeyCoordinates_continuous i).comp hf).measurable).compl

instance integralSLCountable : Countable (SL(2,O)) := by
  let : Countable O := latticeCoordEquiv.injective.countable
  let : Countable (Matrix (Fin 2) (Fin 2) O) := inferInstanceAs (Countable (Fin 2 → Fin 2 → O))
  exact inferInstanceAs (Countable {A : Matrix (Fin 2) (Fin 2) O // A.det=1})

instance integralSubgroupHyperbolicAction (H : Subgroup (SL(2,O))) : MulAction H HyperbolicSpace :=
  MulAction.compHom HyperbolicSpace (integralComplexMatrix.comp H.subtype)

section
variable (H : Subgroup (SL(2,O)))

lemma integralSubgroup_smul (M : H) (w : HyperbolicSpace) :
    M • w=integralComplexMatrix (M:SL(2,O)) • w := rfl

def hyperbolicFundamentalSet  :=
  {w | ∀M : H,hyperbolicOrderKey w≤hyperbolicOrderKey (M • w)}

lemma hyperbolicFundamentalSet_measurable :
    MeasurableSet (hyperbolicFundamentalSet H) := by
  unfold hyperbolicFundamentalSet
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro M
  exact hyperbolicOrderKey_le_measurable _ _ continuous_id
    (continuous_hyperbolic_action (integralComplexMatrix (M:SL(2,O))))

section
variable (w : HyperbolicSpace)

lemma hyperbolicFundamentalSet_covers :
    ∃M : H,M • w∈hyperbolicFundamentalSet H := by
  obtain ⟨M,hM⟩ := show ∃M : H,∀N : H,hyperbolicOrderKey (M • w)≤hyperbolicOrderKey (N • w) by
      let S : Set H := {M | hyperbolicFrobenius (M • w)≤hyperbolicFrobenius w}
      obtain ⟨M,hM,hmin⟩ := Set.exists_min_image S (fun M => hyperbolicOrderKey (M • w)) (subgroup_hyperbolic_sublevel_finite H w _) ⟨1,by simp [S]⟩
      refine ⟨M,fun N => ?_⟩
      by_cases hN : N∈S
      · grind
      · apply le_of_lt
        apply hyperbolicOrderKey_lt_of_frobenius
        grind
  refine ⟨M,fun N => ?_⟩
  simpa only [mul_smul] using hM (N*M)

lemma hyperbolicFundamentalSet_orbit_unique
    (hw : w∈hyperbolicFundamentalSet H) (M : H)
    (hMw : M • w∈hyperbolicFundamentalSet H) : M • w=w := by
  apply hyperbolicOrderKey_injective
  apply le_antisymm
  · simpa  using hMw M⁻¹
  · exact hw M

end

section
variable (hH : H≤levelThree)
include hH

lemma subgroup_action_free (M : H)
    (w : HyperbolicSpace) (hM : M • w=w) : M=1 := by
  have he := levelThree_action_free ⟨M,hH M.property⟩ w hM
  apply Subtype.ext
  exact congrArg (fun N : levelThree => (N:SL(2,O))) he

theorem hyperbolicFundamentalSet_isFundamentalDomain :
    IsFundamentalDomain H (hyperbolicFundamentalSet H) hyperbolicVolume := by
  apply IsFundamentalDomain.mk' (hyperbolicFundamentalSet_measurable H).nullMeasurableSet
  intro w
  obtain ⟨M,hM⟩ := hyperbolicFundamentalSet_covers H w
  refine ⟨M,hM,fun N hN => ?_⟩
  have hNM : N*M⁻¹=1 := subgroup_action_free H hH _ _ (hyperbolicFundamentalSet_orbit_unique H (M • w) hM (N*M⁻¹) (by
        simpa only [mul_smul,inv_smul_smul] using hN))
  exact mul_inv_eq_one.mp hNM

end

end

lemma globalKubotaKernel_le_levelThree : globalKubotaKernel≤levelThree := by
  intro M hM
  exact ((globalKubotaKernel_mem M).mp hM).choose

theorem globalKubotaKernel_isFundamentalDomain :
    IsFundamentalDomain globalKubotaKernel (hyperbolicFundamentalSet globalKubotaKernel) hyperbolicVolume :=
  hyperbolicFundamentalSet_isFundamentalDomain _ globalKubotaKernel_le_levelThree

end

open CubicKubota

open scoped MatrixGroups

local notation "O" => ActualEisensteinCubic.O

instance integralSubgroupMeasurableAction (H : Subgroup (SL(2,O))) :
    MeasurableConstSMul H HyperbolicSpace :=
  ⟨fun M => (continuous_hyperbolic_action (integralComplexMatrix (M:SL(2,O)))).measurable⟩

instance integralSubgroupVolumeInvariant (H : Subgroup (SL(2,O))) :
    SMulInvariantMeasure H HyperbolicSpace hyperbolicVolume where
  measure_preimage_smul M s hs := by
    have hm := (continuous_hyperbolic_action (integralComplexMatrix (M:SL(2,O)))).measurable
    have he := congrArg (fun ν : Measure HyperbolicSpace => ν s)
      (hyperbolicVolume_invariant (integralComplexMatrix (M:SL(2,O))))
    simpa only [Measure.map_apply hm hs,integralSubgroup_smul] using he

section
variable (H : Subgroup (SL(2,O)))

lemma measurable_integralOrbitProjection :
    Measurable (integralOrbitProjection H) := measurable_quotient_mk' (s := integralOrbitRel H)

def integralQuotientVolume  :=
  Measure.map (integralOrbitProjection H) (hyperbolicVolume.restrict (hyperbolicFundamentalSet H))

lemma quotient_projection_measurePreserving :
    MeasurePreserving (integralOrbitProjection H)
      (hyperbolicVolume.restrict (hyperbolicFundamentalSet H)) (integralQuotientVolume H) :=
  ⟨measurable_integralOrbitProjection H,rfl⟩

theorem integralQuotientVolume_independent (hH : H≤levelThree)
    (D) (hD : IsFundamentalDomain H D hyperbolicVolume) :
    Measure.map (integralOrbitProjection H) (hyperbolicVolume.restrict D)=integralQuotientVolume H := by
  apply Measure.ext
  intro S hS
  have hp := measurable_integralOrbitProjection H
  unfold integralQuotientVolume
  rw [Measure.map_apply hp hS,Measure.map_apply hp hS,Measure.restrict_apply (hp hS),
    Measure.restrict_apply (hp hS)]
  apply hD.measure_set_eq (hyperbolicFundamentalSet_isFundamentalDomain H hH) (hp hS)
  intro M
  ext w
  change integralOrbitProjection H (M • w)∈S ↔ integralOrbitProjection H w∈S
  rw [integralSubgroup_smul,integralOrbitProjection_eq]

lemma integralQuotientVolume_integral
    (f : IntegralOrbitQuotient H → ℂ) (hf : AEStronglyMeasurable f (integralQuotientVolume H)) :
    ∫q,f q∂integralQuotientVolume H =
      ∫w in hyperbolicFundamentalSet H,f (integralOrbitProjection H w)∂hyperbolicVolume :=
  integral_map (measurable_integralOrbitProjection H).aemeasurable hf

end

lemma hyperbolicVolume_ne_zero : hyperbolicVolume≠0 :=
  (Measure.map_ne_zero_iff euclideanToHyperbolic_measurable.aemeasurable).mpr (by
      have hAC : volume.restrict euclideanUpperHalf ≪ hyperbolicEuclideanVolume := by
        apply withDensity_absolutelyContinuous' hyperbolicDensity_measurable.aemeasurable
        filter_upwards [ae_restrict_mem euclideanUpperHalf_measurable] with p hp
        apply ne_of_gt
        apply ENNReal.ofReal_pos.mpr
        exact inv_pos.mpr (pow_pos hp 3)
      intro hz
      have hh : (volume.restrict euclideanUpperHalf) Set.univ=0 := hAC (by rw [hz]; simp)
      simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at hh
      exact ((isOpen_lt continuous_const (by fun_prop)).measure_pos volume ⟨WithLp.toLp 2 ![0,0,1],by norm_num [euclideanUpperHalf]⟩).ne' hh)

abbrev KernelQuotientL2 := Lp ℂ 2 (integralQuotientVolume globalKubotaKernel)

def kernelQuotientEisenstein (s : ℂ) (hs : 2<s.re) :
    IntegralOrbitQuotient globalKubotaKernel → ℂ :=
  Quotient.lift (hyperbolicEisenstein s) (by
    rintro w u ⟨M,hM⟩
    rw [←hM]
    exact (show hyperbolicEisenstein s (M • w)=hyperbolicEisenstein s w by
        obtain ⟨hM,hchar⟩ := (globalKubotaKernel_mem M).mp M.property
        have he := hyperbolicEisenstein_automorphy ⟨M,hM⟩ s hs w
        rwa [hchar,one_mul] at he).symm)

lemma kernelQuotientEisenstein_mk (s) (hs : 2<s.re) (w) :
    kernelQuotientEisenstein s hs (integralOrbitProjection globalKubotaKernel w)=
      hyperbolicEisenstein s w := rfl

variable (a b : ℝ) (s : ℂ)

def kernelQuotientSeed : IntegralOrbitQuotient globalKubotaKernel → ℂ :=
  Quotient.lift (smoothCuspSeed a b s) (by
    rintro w u ⟨M,hM⟩
    rw [←hM]
    exact (show smoothCuspSeed a b s (M • w)=smoothCuspSeed a b s w by
        obtain ⟨hM,hchar⟩ := (globalKubotaKernel_mem M).mp M.property
        have he := smoothCuspSeed_automorphy a b s ⟨M,hM⟩ w
        rwa [hchar,one_mul] at he).symm)

def kernelQuotientDefect : IntegralOrbitQuotient globalKubotaKernel → ℂ :=
  Quotient.lift (smoothCuspSeedDefect a b s) (by
    rintro w u ⟨M,hM⟩
    rw [←hM]
    exact (show smoothCuspSeedDefect a b s (M • w)=smoothCuspSeedDefect a b s w by
        obtain ⟨hM,hchar⟩ := (globalKubotaKernel_mem M).mp M.property
        have he := show smoothCuspSeedDefect a b s (complexMatrix ⟨M,hM⟩ • w)=complexCharacter ⟨M,hM⟩*smoothCuspSeedDefect a b s w from cuspCutoffCorrection_automorphy 1 le_rfl _ ⟨M,hM⟩ w
        rwa [hchar,one_mul] at he).symm)

end CubicEisenstein

namespace CompletedGauss

open IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)

variable (H₀ : ℝ)

section
variable (B : Ideal O)

def largeCubeCoefficient  :=
  if B=⊥ then 0 else ∑ H∈idealDivisors B,
    if H₀ ≤ Ideal.absNorm H then (UniqueFactorizationMonoid.moebius H : ℂ) else 0

theorem largeCubeCoefficient_norm_le :
    ‖largeCubeCoefficient H₀ B‖ ≤ (idealDivisors B).card := by
  by_cases hB : B=⊥
  · simp [hB,largeCubeCoefficient]
  · rw [largeCubeCoefficient,ite_eq_right hB]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ H∈idealDivisors B,(1:ℝ) := by
        apply Finset.sum_le_sum
        intro H hH
        by_cases h : H₀ ≤ (Ideal.absNorm H : ℝ)
        · simp only [ite_eq_left h]
          by_cases hsf : Squarefree H
          · simp [hsf.moebius_eq]
          · simp [UniqueFactorizationMonoid.moebius_of_not_squarefree hsf]
        · simp [h]
      _ = _ := by simp

theorem largeCubeCoefficient_support
    (h : largeCubeCoefficient H₀ B ≠ 0) : B≠⊥ ∧ H₀ ≤ Ideal.absNorm B := by
  have hB : B≠⊥ := fun hb => h (by simp [hb,largeCubeCoefficient])
  refine ⟨hB,?_⟩
  rw [largeCubeCoefficient,ite_eq_right hB] at h
  obtain ⟨H,hH,hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (show H₀ ≤ Ideal.absNorm H by grind).trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_iff_ne_zero.mpr (fun hn => hB (Ideal.absNorm_eq_zero_iff.mp hn))) (map_dvd Ideal.absNorm ((mem_idealDivisors hB).mp hH)))

end

theorem large_cube_convolution (c : Ideal O →* ℂ) (hc0 : c 0=0)
    (f : Ideal O → ℂ)
    (hfinite : (Function.support (fun p : Ideal O × Ideal O =>
      (UniqueFactorizationMonoid.moebius p.1 : ℂ)*c (p.1*p.2)*f (p.1*p.2))).Finite) :
    (∑' H : Ideal O,∑' J : Ideal O,
      if H₀ ≤ (Ideal.absNorm H : ℝ) then
        (UniqueFactorizationMonoid.moebius H : ℂ)*c (H*J)*f (H*J) else 0) =
      ∑' B : Ideal O,largeCubeCoefficient H₀ B*c B*f B := by
  let F : Ideal O × Ideal O → ℂ := fun p =>
    if H₀ ≤ (Ideal.absNorm p.1 : ℝ) then
      (UniqueFactorizationMonoid.moebius p.1 : ℂ)*c (p.1*p.2)*f (p.1*p.2) else 0
  have hF : Summable F := summable_of_hasFiniteSupport (hfinite.subset (by
    intro p hp
    by_contra hn
    have he : UniqueFactorizationMonoid.moebius p.1 *c _*f (p.1*p.2)=0 := not_ne_iff.mp hn
    exact hp (by grind)))
  have hfiber (B : Ideal O) : ∑' p : MulFiber B,F p.val =largeCubeCoefficient H₀ B*c B*f B := by
    by_cases hB : B=0
    · subst B
      simp [show ∀ p : MulFiber 0,F p.val=0 by grind,largeCubeCoefficient]
    · let e := mulFiberDivisorEquiv B hB
      calc
        _ = ∑' p : MulFiber B,
            (if H₀ ≤ (Ideal.absNorm p.val.1 : ℝ) then (UniqueFactorizationMonoid.moebius p.val.1 : ℂ) else 0)*(c B*f B) := by
          apply tsum_congr
          intro p
          dsimp [F]
          rw [p.property]
          split_ifs <;> ring
        _ = _ := by rw [tsum_mul_right,show (∑' p : MulFiber B, if H₀ ≤ (Ideal.absNorm p.val.1 : ℝ) then (UniqueFactorizationMonoid.moebius p.val.1 : ℂ) else 0) = largeCubeCoefficient H₀ B by
            calc
              _ = ∑' H : {H : Ideal O // H∈idealDivisors B},
                  if H₀ ≤ (Ideal.absNorm H.val : ℝ) then (UniqueFactorizationMonoid.moebius H.val : ℂ) else 0 :=
                e.tsum_eq _
              _ = _ := by
                rw [tsum_fintype,largeCubeCoefficient,ite_eq_right (show B≠⊥ from hB)]
                exact (Finset.sum_subtype (idealDivisors B) (fun H => Iff.rfl)
                  (fun H => if H₀ ≤ (Ideal.absNorm H : ℝ) then (UniqueFactorizationMonoid.moebius H : ℂ) else 0)).symm];ring
  have hs := hF.hasSum.tsum_fiberwise (fun p => p.1*p.2)
  change HasSum (fun B => ∑' p : MulFiber B,F p.val) (∑' p,F p) at hs
  simp_rw [hfiber] at hs
  rw [← hF.tsum_prod]
  exact hs.tsum_eq.symm
