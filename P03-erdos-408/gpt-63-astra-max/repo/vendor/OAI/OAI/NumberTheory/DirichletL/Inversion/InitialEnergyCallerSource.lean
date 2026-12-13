module

public import OAI.NumberTheory.DirichletL.Inversion.InitialQuotientGeometry
public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalMeasure

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialEnergyCallerCanonical
open scoped Classical
open CompletedGauss IdealMobiusDivisorSum SevenEighths.InverseMoment
open SevenEighths.InverseInitialClippedColumns
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

section
variable (pool : Finset ι) (Ψ : Eis →* ℂ) (j : Eis) (slots : Finset σ) (lists : σ → Finset ι)
  (a : σ → ι → ℂ) (W : ℝ → ℂ) (X : ℝ)

def child (c : InitialChild) : ℂ :=
  finiteCanonicalMarkedRow p hp hcop hg pool Ψ (j*primaryGenerator c.1)
    (primaryGenerator c.2.1) c.2.2 slots lists a W X

variable (J : ℕ) (T labels : EisIdeals) (rows : Finset Eis) {Z : ℝ} (hZ : 0<Z)
include hZ

omit [DecidableEq σ] in
theorem energy_eq_normalized (F : ℝ) :
    (∑ t ∈ T, (idealDivisors t |>.card:ℝ)^J *
      ∑ f ∈ labels, (idealDivisors f |>.card:ℝ)^(J+1) *
        ∑ k ∈ rows, ‖child p hp hcop hg pool Ψ j slots lists a W X (t,f,k)‖^2) =
    Z^F * ∑ t ∈ T, (idealDivisors t |>.card:ℝ)^J *
      normalizedColumnEnergy p hp hcop hg pool Ψ (j*primaryGenerator t)
        slots lists a labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J+1)) W X Z F := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  change (idealDivisors t |>.card:ℝ)^J *
    columnEnergy p hp hcop hg pool Ψ (j*primaryGenerator t) slots lists a
      labels rows (fun f=>(idealDivisors f |>.card:ℝ)^(J+1)) W X = _
  rw [columnEnergy_normalization p hp hcop hg pool Ψ (j*primaryGenerator t)
    slots lists a labels rows _ W X hZ F]
  ring

omit [DecidableEq σ] in
theorem energy_le_moment (F B : ℝ)
    (hmoment : ∀ t ∈ T,
      normalizedColumnEnergy p hp hcop hg pool Ψ (j*primaryGenerator t)
        slots lists a labels rows (fun f=>((idealDivisors f).card:ℝ)^(J+1)) W X Z F ≤ B) :
    (∑ t ∈ T, ((idealDivisors t).card:ℝ)^J *
      ∑ f ∈ labels, ((idealDivisors f).card:ℝ)^(J+1) *
        ∑ k ∈ rows, ‖child p hp hcop hg pool Ψ j slots lists a W X (t,f,k)‖^2) ≤
    (Z^F * ∑ t ∈ T, ((idealDivisors t).card:ℝ)^J) * B := by
  rw [energy_eq_normalized p hp hcop hg pool Ψ j slots lists a W X J T labels rows hZ F,
    mul_assoc, Finset.sum_mul]
  bound

end

theorem sqrt_pair_mass (M B₁ B₂ : ℝ) (hM : 0≤M) :
    Real.sqrt (M*B₁)*Real.sqrt (M*B₂) = M*(Real.sqrt B₁*Real.sqrt B₂) := by
  rw [Real.sqrt_mul hM,Real.sqrt_mul hM]
  grind

end OAI.SevenEighths.InverseInitialEnergyCallerCanonical

namespace OAI.SevenEighths.InverseInitialEnergyCallerFamily
open scoped Classical
open CompletedGauss FirstPassCubeLabels SecondPassArithmetic SevenEighths.InverseMoment
open SevenEighths.InverseInitialArithmetic
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem common_killed (G E V : Finset ι) (_hE : E⊆G) (j d t : Eis)
    (hd : ⟮d⟯=sourceIdeal p E) (ht : ⟮t⟯=sourceIdeal p (G\E)) :
    ∀ i∈G,j*t*(d*∏ k∈V,p k)∈⟮p i⟯ := by
  intro i hi
  by_cases hiE : i∈E
  · have he : d∈⟮p i⟯ := by
      apply (Ideal.dvd_iff_le.mp <| source_prime_dvd p E i hiE)
      rw [←hd]
      exact Ideal.subset_span <| Set.mem_singleton d
    convert (⟮p i⟯.mul_mem_left (j*t*(∏ k∈V,p k)) he) using 1 ; ring
  · have he : t∈⟮p i⟯ := by
      apply (Ideal.dvd_iff_le.mp <| source_prime_dvd p (G\E) i <| Finset.mem_sdiff.mpr ⟨hi,hiE⟩)
      rw [←ht]
      exact Ideal.subset_span <| Set.mem_singleton t
    convert (⟮p i⟯.mul_mem_left (j*(d*∏ k∈V,p k)) he) using 1 ; ring

theorem marked_child_original_lists (F G E V : Finset ι) (hE : E⊆G)
    (Ψ : Eis →* ℂ) (j d t h : Eis)
    (hd : ⟮d⟯=sourceIdeal p E) (ht : ⟮t⟯=sourceIdeal p (G\E))
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (W : ℝ→ℂ) (X : ℝ) :
    (∑ N∈(F\V).powerset,
      secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        (fun U=>primeMark slots lists a (G∪V∪U)*W (primeProductNorm p (V∪U)/X)) N) =
    ∑ J∈slots.powerset,primeMark J lists a (G∪V)*
      finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        (slots\J) lists a W (X/primeProductNorm p V) := by
  rw [initial_marked_child p hp hcop hg F V G Ψ j t d h slots lists a W X]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [finiteCanonicalMarkedRow_restore_lists p hp hcop hg F G Ψ (j*t)
    (d*∏ i∈V,p i) (d*h) (slots\J) lists a W (X/primeProductNorm p V)
    <| common_killed p G E V hE j d t hd ht]

variable (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (G E V : Finset ι) (hE : E⊆G)
  (d t : Eis) (hd : ⟮d⟯=sourceIdeal p E) (ht : ⟮t⟯=sourceIdeal p (G\E))
include hpr hd ht

omit [DecidableEq σ] in
theorem normalized_child_uniform :
    ∃ u : Eisˣ, d=(u:Eis)*primaryGenerator (sourceIdeal p E) ∧
      ∀ (F : Finset ι) (Ψ : Eis →* ℂ) (j h : Eis)
        (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (W : ℝ→ℂ) (X : ℝ),
      finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*t) (d*∏ i∈V,p i) (d*h)
        slots lists a W X =
      finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*primaryGenerator (sourceIdeal p (G\E)))
        (primaryGenerator <| sourceIdeal p E*sourceIdeal p V)
        (primaryGenerator (sourceIdeal p E)*((u:Eis)^5*h)) slots lists a W X := by
  have hgen : primaryGenerator (sourceIdeal p E)≠0 := by
    rw [sourceIdeal_gen p hp hpr]
    exact Finset.prod_ne_zero_iff.mpr fun i _=>hp i
  obtain ⟨u,hu⟩ := generator_eq_unit_primary (sourceIdeal p E) d hd hgen
  refine ⟨u,hu,?_⟩
  intro F Ψ j h slots lists a W X
  obtain ⟨v,hv,hcol⟩ := initial_poisson_child_normalized p hp hcop hg hpr G E V Ψ j d t h hd ht
  have huv : v=u := by
    apply Units.val_injective
    exact mul_right_cancel₀ hgen <| hv.symm.trans hu
  subst v
  unfold finiteCanonicalMarkedRow fixedChildRow
  apply Finset.sum_congr rfl
  intro N hN
  exact hcol _ N

include hE in
theorem fresh_initial_split_fixed_family :
    ∃ u : Eisˣ, d=(u:Eis)*primaryGenerator (sourceIdeal p E) ∧
      ∀ (F : Finset ι) (Ψ : Eis →* ℂ) (j h : Eis)
        (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (W : ℝ→ℂ) (X : ℝ),
      (∑ N∈(F\V).powerset,
        secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
          (fun U=>primeMark slots lists a (G∪V∪U)*W (primeProductNorm p U/X)) N) =
      ∑ J∈slots.powerset,primeMark J lists a (G∪V)*
        finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*primaryGenerator (sourceIdeal p (G\E)))
          (primaryGenerator <| sourceIdeal p E*sourceIdeal p V)
          (primaryGenerator (sourceIdeal p E)*((u:Eis)^5*h)) (slots\J) lists a W X := by
  obtain ⟨u,hu,hnorm⟩ := normalized_child_uniform p hp hcop hg hpr G E V d t hd ht (σ:=σ)
  refine ⟨u,hu,?_⟩
  intro F Ψ j h slots lists a W X
  have hV := primeProductNorm_pos p hp V |>.ne'
  have hx : primeProductNorm p V*X/primeProductNorm p V=X := by
    field_simp
  have he := marked_child_original_lists p hp hcop hg F G E V hE Ψ j d t h hd ht
    slots lists a W <| primeProductNorm p V*X
  rw [hx] at he
  calc
    _ = ∑ N∈(F\V).powerset,
        secondChildColumn p hp hcop hg Ψ (j*t) (d*∏ i∈V,p i) (d*h)
          (fun U=>primeMark slots lists a (G∪V∪U)*
            W (primeProductNorm p (V∪U)/(primeProductNorm p V*X))) N := by
      apply Finset.sum_congr rfl
      intro N hN
      have hdN := Finset.disjoint_left.mpr fun i hiV hiN => Finset.mem_sdiff.mp (Finset.mem_powerset.mp hN hiN) |>.2 hiV
      simp only [secondChildColumn]
      rw [primeProductNorm_union p V N hdN, mul_div_mul_left _ _ hV]
    _ = _ := by
      grind

end OAI.SevenEighths.InverseInitialEnergyCallerFamily

namespace OAI.SevenEighths.InverseInitialEnergyCallerOpposite
open scoped Classical
open IdealMobiusDivisorSum SevenEighths.InverseMoment

def negativeChild (c : InitialChild) : InitialChild := (c.1,c.2.1,-c.2.2)

theorem energy_neg_rows (T labels : EisIdeals) (rows : Finset Eis)
    (hneg : ∀ k∈rows,-k∈rows) (J : ℕ) (F : InitialChild→ℂ) :
    (∑ t∈T,(idealDivisors t |>.card:ℝ)^J *
      ∑ f∈labels,(idealDivisors f |>.card:ℝ)^(J+1) *
        ∑ k∈rows,‖F <| negativeChild (t,f,k)‖^2) =
    ∑ t∈T,(idealDivisors t |>.card:ℝ)^J *
      ∑ f∈labels,(idealDivisors f |>.card:ℝ)^(J+1) *
        ∑ k∈rows,‖F (t,f,k)‖^2 := by
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  apply Finset.sum_bij fun k _=>-k
  · exact hneg
  · simp
  · grind
  · intro k hk
    rfl

end OAI.SevenEighths.InverseInitialEnergyCallerOpposite

namespace OAI.SevenEighths.InverseInitialEnergyCallerWeights
open scoped Classical
open ActualEisensteinCubic FirstCauchyArithmetic SecondPassArithmetic
open SevenEighths.InverseInitialArithmetic SevenEighths.InverseInitialRayAttachment
open SevenEighths.InverseInitialPhysicalMeasure
variable {ι : Type*} [DecidableEq ι]
  (p : ι → Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem initialColumn_norm_le
    (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯)≠2)
    (Ψ : Eis →* ℂ) (j C d h : Eis) (V : Finset ι) :
    ‖initialColumn p hp hcop hg Ψ j C d h (fun _=>1) V‖ ≤ ‖Ψ <| ∏ i∈V,p i‖ := by
  rw [initialColumn_eq_secondPre]
  apply secondPreColumn_norm_le <;> assumption

variable (hc : ∀ i, ringChar (Eis ⧸ ⟮p i⟯)≠2) (Ψ : Eis →* ℂ) (hΨ : ∀ n, ‖Ψ n‖≤1)
  (j : Eis)
include hΨ

omit hp hcop hg in
omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem initialBeta_norm_le_one (G : Finset ι) : ‖initialBeta p Ψ j G‖≤1 := by
  have hm : ‖rowCoprimeMask (spans p) G j‖≤1 := by
    unfold rowCoprimeMask
    split_ifs <;> norm_num
  have h := mul_le_of_le_one_left (norm_nonneg _) (hΨ <| ∏ i∈G,p i) |>.trans hm
  simp only [initialBeta,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg <| sq_nonneg _,norm_mul]
  nlinarith [mul_nonneg (norm_nonneg <| Ψ <| ∏ i∈G,p i)
    (norm_nonneg <| rowCoprimeMask (spans p) G j)]

include hc in
theorem outerCoefficient_norm_le (x : Point ι) (ρ : SecondRayIndex) :
    ‖outerCoefficient p hp hcop hg Ψ j x ρ‖ ≤ ‖secondRayCoefficient ρ‖ := by
  have hβ := initialBeta_norm_le_one p Ψ hΨ j x.common
  have hμ := QuadraticInitialBound.norm_ideal_moebius_le_one <| sourceIdeal p x.divisor
  have hV : ‖supportMobius (spans p) x.overlap‖≤1 :=
    QuadraticInitialBound.norm_ideal_moebius_le_one _
  have hL := initialColumn_norm_le p hp hcop hg hc (secondRayMinus Ψ ρ)
    j (∏ i∈x.common,p i) (divisor p x) x.frequency x.overlap |>.trans
      <| secondRayMinus_norm_le Ψ ρ _ |>.trans <| hΨ _
  have hR := initialColumn_norm_le p hp hcop hg hc (secondRayPlus Ψ ρ)
    j (∏ i∈x.common,p i) (divisor p x) (-x.frequency) x.overlap |>.trans
      <| secondRayPlus_norm_le Ψ ρ _ |>.trans <| hΨ _
  simp only [outerCoefficient,norm_mul,norm_star]
  calc
    _ ≤ 1*1*1*‖secondRayCoefficient ρ‖*1*1 := by
      gcongr
    _ = _ := by ring

end OAI.SevenEighths.InverseInitialEnergyCallerWeights

namespace OAI.SevenEighths.InverseInitialEnergyCallerModes
open scoped Classical
open CompletedGauss SecondPassArithmetic SevenEighths.InverseMoment
open SevenEighths.InverseInitialArithmetic SevenEighths.InverseInitialPhysicalMeasure
open SevenEighths.InverseInitialKernelBridge SevenEighths.InverseInitialEnergyCallerFamily
open SevenEighths.InverseInitialProfile
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i,p i≠0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem canonicalColumn_marked_sum
    (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (x : Point ι) (hE : x.divisor⊆x.common)
    (F : Finset ι) (Ψ : Eis →* ℂ) (j h : Eis)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (W : ℝ→ℂ) (Z D B v : ℝ) :
    (∑ N∈(F\x.overlap).powerset,
      canonicalColumn p hp hcop hg hpr Ψ j (primeMark slots lists a) x h
        (fun A=>W <| columnRatio p A Z D B v) N) =
      ∑ J∈slots.powerset,primeMark J lists a (x.common∪x.overlap)*
        finiteCanonicalMarkedRow p hp hcop hg F Ψ (j*quotient p x)
          (primaryGenerator <| sourceIdeal p x.divisor*sourceIdeal p x.overlap)
          (primaryGenerator (sourceIdeal p x.divisor)*((unitSector p hp hpr x:Eis)^5*h))
          (slots\J) lists a W (Z^columnCenter D B v) := by
  have hgen (A : Finset ι) : primaryGenerator (sourceIdeal p A)≠0 := by
    rw [sourceIdeal_gen p hp hpr A]
    exact Finset.prod_ne_zero_iff.mpr fun i _=>hp i
  obtain ⟨u,hu,hsplit⟩ := fresh_initial_split_fixed_family p hp hcop hg hpr
    x.common x.divisor x.overlap hE (primaryGenerator <| sourceIdeal p x.divisor)
    (quotient p x) (primaryGenerator_spec _ <| hgen _).1 (primaryGenerator_spec _ <| hgen _).1 (σ:=σ)
  have hu1 : u=1 := by
    apply Units.val_injective
    apply mul_right_cancel₀ <| hgen x.divisor
    simpa only [Units.val_one,one_mul] using hu.symm
  subst u
  have he := hsplit F Ψ j ((unitSector p hp hpr x:Eis)^5*h) slots lists a W
    <| Z^columnCenter D B v
  simp only [Units.val_one,one_pow,one_mul] at he
  convert he using 1
  · simp only [canonicalColumn,primaryGenerator_mul,sourceIdeal_gen p hp hpr x.overlap,
      secondChildColumn,columnRatio_actual,Finset.union_assoc]
  · rfl

def sourcePoint (x : Source (ι:=ι) 0) (N M : Finset ι) : Point ι where
  common := x.common
  divisor := x.divisor
  overlap := x.overlap
  left := N
  right := M
  frequency := x.frequency

omit [DecidableEq ι] [∀ (i : ι), ⟮p i⟯.IsMaximal] in
theorem sourcePoint_outer_phase (x : Source (ι:=ι) 0) (N M : Finset ι)
    (height : Fin 6→ℝ) (Z D B v θ H : ℝ) :
    secondOuterPhase height (relativeLog (coordinates p <| sourcePoint x N M) Z D B v θ H) =
    secondOuterPhase height (relativeLog (coordinates p <| sourcePoint x ∅ ∅) Z D B v θ H) := by
  have hc₀ : coordinates p (sourcePoint x N M) 0=coordinates p (sourcePoint x ∅ ∅) 0 := by
    simp [coordinates,physicalCoordinates,sourcePoint]
  have hc₁ : coordinates p (sourcePoint x N M) 1=coordinates p (sourcePoint x ∅ ∅) 1 := by
    simp [coordinates,physicalCoordinates,sourcePoint]
  have hc₂ : coordinates p (sourcePoint x N M) 2=coordinates p (sourcePoint x ∅ ∅) 2 := by
    simp [coordinates,physicalCoordinates,sourcePoint]
  simp [secondOuterPhase,relativeLog,relativeNorm,secondRelativeNorm,hc₀,hc₁,hc₂,show coordinates p (sourcePoint x N M) 3=coordinates p (sourcePoint x ∅ ∅) 3 by
    simp [coordinates,physicalCoordinates,sourcePoint]]

variable (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)

omit [MaximalSpans p] in
theorem sourcePoint_unitSector (x : Source (ι:=ι) 0) (N M : Finset ι) :
    unitSector p hp hpr (sourcePoint x N M)=unitSector p hp hpr (sourcePoint x ∅ ∅) := rfl

def markedModeColumn
    (F : Finset ι) (Ψ : Eis →* ℂ) (j h : Eis) (x : Source (ι:=ι) 0)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (W : ℝ→ℂ) (Z D B v : ℝ) : ℂ :=
  ∑ J∈slots.powerset,primeMark J lists a (x.common∪x.overlap)*
    finiteCanonicalMarkedRow p hp hcop hg F Ψ
      (j*quotient p (sourcePoint x ∅ ∅))
      (primaryGenerator <| sourceIdeal p x.divisor*sourceIdeal p x.overlap)
      (primaryGenerator (sourceIdeal p x.divisor)*
        ((unitSector p hp hpr <| sourcePoint x ∅ ∅:Eis)^5*h))
      (slots\J) lists a W (Z^columnCenter D B v)

theorem canonicalPairMode_rectangle
    (x : Source (ι:=ι) 0) (hE : x.divisor⊆x.common)
    (F : Finset ι) (Ψ : Eis →* ℂ) (j : Eis)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (ω₁ ω₂ : ℝ→ℂ) (Z D B v θ H : ℝ) (ρ : SecondRayIndex)
    (z : JointLogSeparation.Frequency × (Fin 6→ℝ)) :
    let height := profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2
    (∑ N∈(F\x.overlap).powerset,∑ M∈(F\x.overlap).powerset,
      canonicalPairMode p hp hcop hg hpr Ψ j (primeMark slots lists a) ω₁ ω₂
        Z D B v θ H (sourcePoint x N M) ρ z) =
    outerCoefficient p hp hcop hg Ψ j (sourcePoint x ∅ ∅) ρ *
      secondOuterPhase height (relativeLog (coordinates p <| sourcePoint x ∅ ∅) Z D B v θ H) *
    (star (markedModeColumn p hp hcop hg hpr F (secondRayMinus Ψ ρ) j x.frequency x
        slots lists a (childLogTest ω₁ <| -height 4) Z D B v) *
      markedModeColumn p hp hcop hg hpr F (secondRayPlus Ψ ρ) j (-x.frequency) x
        slots lists a (childLogTest ω₂ <| height 5) Z D B v) := by
  dsimp only
  let x₀ := sourcePoint x ∅ ∅
  have hpoint (N M : Finset ι) :
      canonicalPairMode p hp hcop hg hpr Ψ j (primeMark slots lists a) ω₁ ω₂
        Z D B v θ H (sourcePoint x N M) ρ z =
      outerCoefficient p hp hcop hg Ψ j x₀ ρ *
        secondOuterPhase (profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2)
          (relativeLog (coordinates p x₀) Z D B v θ H) *
      star (canonicalColumn p hp hcop hg hpr (secondRayMinus Ψ ρ) j (primeMark slots lists a) x₀ x.frequency
        (fun A=>childLogTest ω₁ (-profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4)
          <| columnRatio p A Z D B v) N) *
      canonicalColumn p hp hcop hg hpr (secondRayPlus Ψ ρ) j (primeMark slots lists a) x₀ (-x.frequency)
        (fun A=>childLogTest ω₂ (profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5)
          <| columnRatio p A Z D B v) M := by
    unfold InverseInitialPhysicalMeasure.canonicalPairMode
    dsimp only
    rw [sourcePoint_outer_phase p x N M
      (profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2) Z D B v θ H]
    simp only [canonicalColumn]
    simp only [sourcePoint_unitSector p hp hpr x N M]
    simp only [outerCoefficient,sourcePoint,divisor,quotient,x₀]
  simp_rw [hpoint,←Finset.mul_sum]
  rw [←Finset.sum_mul,←Finset.mul_sum,←star_sum]
  have hleft := canonicalColumn_marked_sum p hp hcop hg hpr x₀ hE F (secondRayMinus Ψ ρ) j x.frequency
      slots lists a (childLogTest ω₁ <| -profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 4) Z D B v
  have hright := canonicalColumn_marked_sum p hp hcop hg hpr x₀ hE F (secondRayPlus Ψ ρ) j (-x.frequency)
      slots lists a (childLogTest ω₂ <| profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2 5) Z D B v
  dsimp only [x₀,sourcePoint] at hleft hright ⊢
  rw [hleft,hright]
  simp only [markedModeColumn,sourcePoint]
  ring

end OAI.SevenEighths.InverseInitialEnergyCallerModes

namespace OAI.SevenEighths.InverseInitialEnergyCallerSource
open scoped Classical SchwartzMap
open MeasureTheory JointLogSeparation SecondPassArithmetic SevenEighths.InverseMoment
open SevenEighths.InverseInitialProfile SevenEighths.InverseInitialArithmetic
open SevenEighths.InverseInitialPhysicalMeasure SevenEighths.InverseInitialEnergyCallerModes
variable {ι : Type*} [DecidableEq ι]

def erasePoint (x : Point ι) : Source (ι:=ι) 0 where
  common := x.common
  divisor := x.divisor
  overlap := x.overlap
  frequency := x.frequency
  assigned := Fin.elim0

omit [DecidableEq ι] in
@[simp] theorem erase_sourcePoint (x : Source (ι:=ι) 0) (N M : Finset ι) :
    erasePoint (sourcePoint x N M)=x := by
  apply Source.ext <;> try rfl
  funext i
  exact Fin.elim0 i

omit [DecidableEq ι] in
theorem point_pair_injective (x : Source (ι:=ι) 0) :
    Function.Injective fun q : Finset ι × Finset ι=>sourcePoint x q.1 q.2 := fun q r h => Prod.ext (congrArg Point.left h) <| congrArg Point.right h

section
variable (F : Finset ι)

def rectangle (x : Source (ι:=ι) 0) : Finset <| Point ι :=
  ((F\x.overlap).powerset ×ˢ (F\x.overlap).powerset).image
    fun q=>sourcePoint x q.1 q.2

def pointSource (S : Finset <| Source (ι:=ι) 0) : Finset <| Point ι :=
  S.biUnion <| rectangle F

theorem rectangles_disjoint {x y : Source (ι:=ι) 0} (hne : x≠y) :
    Disjoint (rectangle F x) <| rectangle F y := by
  apply Finset.disjoint_left.mpr
  intro z hz₁ hz₂
  obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hz₁
  obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hz₂
  have he := congrArg erasePoint <| hea.trans heb.symm
  simp only [erase_sourcePoint] at he
  exact hne he

end

theorem pointSource_sum {A : Type*} [AddCommMonoid A]
    (F : Finset ι) (S : Finset <| Source (ι:=ι) 0) (f : Point ι→A) :
    (∑ x∈pointSource F S,f x) =
      ∑ y∈S,∑ N∈(F\y.overlap).powerset,∑ M∈(F\y.overlap).powerset,
        f (sourcePoint y N M) := by
  rw [pointSource,Finset.sum_biUnion fun x hx y hy hne=>rectangles_disjoint F hne]
  apply Finset.sum_congr rfl
  intro y hy
  rw [rectangle,Finset.sum_image fun x _ z _ he=>point_pair_injective y he,Finset.sum_product]

theorem pointSource_valid (F : Finset ι) (S : Finset <| Source (ι:=ι) 0)
    (hdiv : ∀ x∈S,x.divisor⊆x.common)
    (hfreq : ∀ x∈S,x.frequency≠0) : ∀ y∈pointSource F S,Valid y := by
  intro y hy
  obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨⟨N,M⟩,hNM,rfl⟩ := Finset.mem_image.mp hy
  have hd (U : Finset ι) (hU : U∈(F\x.overlap).powerset) : Disjoint x.overlap U := by
    apply Finset.disjoint_left.mpr
    intro i hi hiU
    exact Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hiU) |>.2 hi
  exact ⟨hdiv x hx,hd N (Finset.mem_product.mp hNM).1,
    hd M (Finset.mem_product.mp hNM).2,hfreq x hx⟩

variable {σ : Type*} [DecidableEq σ]
  (p : ι→ActualEisensteinCubic.O) (hp : ∀ i,p i≠0)
  [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

variable (hpr : ∀ i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)

def rowMode
    (F : Finset ι) (Ψ : ActualEisensteinCubic.O →* ℂ) (j : ActualEisensteinCubic.O)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (ω₁ ω₂ : ℝ→ℂ) (Z D B v θ H : ℝ)
    (x : Source (ι:=ι) 0) (ρ : SecondRayIndex)
    (z : JointLogSeparation.Frequency × (Fin 6→ℝ)) : ℂ :=
  let height := profileHeight secondLeftSlope secondRightSlope secondKernelSlope z.1 z.2
  outerCoefficient p hp hcop hg Ψ j (sourcePoint x ∅ ∅) ρ *
    secondOuterPhase height (relativeLog (coordinates p <| sourcePoint x ∅ ∅) Z D B v θ H) *
  (star (markedModeColumn p hp hcop hg hpr F (secondRayMinus Ψ ρ) j x.frequency x
      slots lists a (childLogTest ω₁ <| -height 4) Z D B v) *
    markedModeColumn p hp hcop hg hpr F (secondRayPlus Ψ ρ) j (-x.frequency) x
      slots lists a (childLogTest ω₂ <| height 5) Z D B v)

theorem canonicalBlock_rows (F : Finset ι) (S : Finset <| Source (ι:=ι) 0)
    (hE : ∀ x∈S,x.divisor⊆x.common) (w : Source (ι:=ι) 0→ℂ)
    (Ψ : ActualEisensteinCubic.O →* ℂ) (j : ActualEisensteinCubic.O)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ)
    (ω₁ ω₂ : ℝ→ℂ) (Z D B v θ H : ℝ)
    (z : JointLogSeparation.Frequency × (Fin 6→ℝ)) :
    canonicalBlock p hp hcop hg hpr (pointSource F S) (w ∘ erasePoint) Ψ j
      (primeMark slots lists a) ω₁ ω₂ Z D B v θ H z =
      ∑ x∈S,∑ ρ : SecondRayIndex,w x*rowMode p hp hcop hg hpr F Ψ j
        slots lists a ω₁ ω₂ Z D B v θ H x ρ z := by
  unfold canonicalBlock
  rw [pointSource_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Function.comp_apply,erase_sourcePoint]
  calc
    _ = _ := by
      apply Finset.sum_congr rfl
      intro N hN
      exact Finset.sum_comm
    _ = _ :=
      Eq.trans Finset.sum_comm <| by
      apply Finset.sum_congr rfl
      intro ρ hρ
      simp_rw [←Finset.mul_sum]
      rw [canonicalPairMode_rectangle p hp hcop hg hpr x (hE x hx) F Ψ j
        slots lists a ω₁ ω₂ Z D B v θ H ρ z]
      rfl

theorem physicalBlock_rectangular_common_measure
    (W₁ W₂ : ℝ→ℂ) (Φ : 𝒮ℂ) (V : Fin 6→ℝ→ℂ)
    (g : Fin 6→𝒮ℂ) (g₁ g₂ b₃ : 𝒮ℂ)
    (Z D B v m θ H η c₁ c₂ θ₁ θ₂ : ℝ)
    (hid : PhysicalIdentityAt W₁ W₂ Φ V g g₁ g₂ b₃ Z D B v m θ H η c₁ c₂ θ₁ θ₂)
    (F : Finset ι) (S : Finset <| Source (ι:=ι) 0)
    (hE : ∀ x∈S,x.divisor⊆x.common) (hf : ∀ x∈S,x.frequency≠0)
    (w : Source (ι:=ι) 0→ℂ) (Ψ : ActualEisensteinCubic.O →* ℂ) (j : ActualEisensteinCubic.O)
    (slots : Finset σ) (lists : σ→Finset ι) (a : σ→ι→ℂ) (ω₁ ω₂ : ℝ→ℂ)
    (hsupport : BlockSupport p (pointSource F S) W₁ W₂ ω₁ ω₂ V Z D B v θ H c₁ c₂ θ₁ θ₂) :
    physicalBlock p hp hcop hg (pointSource F S) (w ∘ erasePoint) Ψ j (primeMark slots lists a)
      (clippedSource W₁ c₁ θ₁) (clippedSource W₂ c₂ θ₂) Φ Z D m =
    (Z^(prefactorCenter m D B θ+3*η):ℝ)*
      ∫ z : Frequency × (Fin 6→ℝ),familyDensity g g₁ g₂ b₃ c₁ c₂ θ₁ θ₂ (η*Real.log Z) z *
        (∑ x∈S,∑ ρ : SecondRayIndex,w x*rowMode p hp hcop hg hpr F Ψ j
          slots lists a ω₁ ω₂ Z D B v θ H x ρ z) := by
  rw [physicalBlock_integral p hp hcop hg hpr W₁ W₂ Φ V g g₁ g₂ b₃
    Z D B v m θ H η c₁ c₂ θ₁ θ₂ hid (pointSource F S) (pointSource_valid F S hE hf)
    (w ∘ erasePoint) Ψ j (primeMark slots lists a) ω₁ ω₂
    hsupport.1 hsupport.2.1 hsupport.2.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [canonicalBlock_rows p hp hcop hg hpr F S hE w Ψ j slots lists a ω₁ ω₂ Z D B v θ H z]

end OAI.SevenEighths.InverseInitialEnergyCallerSource
