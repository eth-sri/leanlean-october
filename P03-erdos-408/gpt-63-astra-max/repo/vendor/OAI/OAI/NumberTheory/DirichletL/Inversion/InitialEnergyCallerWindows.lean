module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerReference

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialEnergyCallerGeometry
open scoped Classical
open ActualEisensteinCubic CompletedGauss SecondPassArithmetic InverseMoment
open InverseInitialArithmetic InverseInitialPhysicalMeasure ConcreteTraceCRT
variable {ι:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem outerCoefficient_nonzero_coprime
    (Ψ:Eis→*ℂ)(j:Eis)(x:Point ι)(ρ:SecondRayIndex)
    (hn:outerCoefficient p hp hcop hg Ψ j x ρ≠0) :
    IsCoprime (sourceIdeal p x.overlap) <| sourceIdeal p x.common := by
  apply sourceIdeal_coprime_of_not_mem p
  intro i hi hc
  have hz : rowCoprimeMask (spans p) x.overlap (j*(∏k∈x.common,p k))=0 := by
    simp only [rowCoprimeMask,ite_eq_left <| show ∃i∈x.overlap,j*(∏k∈x.common,p k)∈⟮p i⟯
      from ⟨i,hi,(Ideal.mul_mem_left _ j hc)⟩]
  apply hn
  simp only [outerCoefficient,initialColumn,hz,mul_zero,zero_mul,star_zero]

omit [DecidableEq ι] in
theorem initial_child_label_norm (x:Source (ι:=ι) 0)(u:Eisˣ) :
    𝒩 (initialChild <| toTuple p <| sectorSource u x).2.1=
      (sourceIdeal p x.divisor).absNorm*(sourceIdeal p x.overlap).absNorm := by
  change 𝒩 (sourceIdeal p x.divisor*sourceIdeal p x.overlap)=_
  simp

variable (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
include hpr

include hp in

theorem initial_child_row_norm (x:Source (ι:=ι) 0)(u:Eisˣ) :
    ‖eisEmbedding (initialChild <| toTuple p <| sectorSource u x).2.2‖^2=
      𝒩 (sourceIdeal p x.divisor)*‖eisEmbedding x.frequency‖^2 := by
  change ‖eisEmbedding <| primaryGenerator (sourceIdeal p x.divisor)*((u:Eis)^5*x.frequency)‖^2=_
  have he : primaryGenerator (sourceIdeal p x.divisor)*((u:Eis)^5*x.frequency)=
      ((u^5:Eisˣ):Eis)*(primaryGenerator (sourceIdeal p x.divisor)*x.frequency) := by
    change primaryGenerator (sourceIdeal p x.divisor)*((u:Eis)^5*x.frequency)=
      (u:Eis)^5*(primaryGenerator (sourceIdeal p x.divisor)*x.frequency)
    ring
  rw [he,GaussGeneratorTransport.norm_eisEmbedding_unit_mul,map_mul,norm_mul,mul_pow, eisEmbedding_norm_sq_eq_absNorm_span,sourceIdeal_gen p hp hpr]
  rfl

include hp in
theorem initial_child_row_ball (x:Source (ι:=ι) 0)(u:Eisˣ)(R:ℝ) :
    (initialChild <| toTuple p <| sectorSource u x).2.2∈nonzeroChildFrequencyBall 1 R ↔
    0<𝒩 (sourceIdeal p x.divisor)*‖eisEmbedding x.frequency‖^2 ∧
      𝒩 (sourceIdeal p x.divisor)*‖eisEmbedding x.frequency‖^2≤R := by
  rw [mem_nonzeroChildFrequencyBall 1 one_ne_zero,one_mul,initial_child_row_norm p hp hpr]

include hp in

theorem initial_child_enclosures
    (x:Source (ι:=ι) 0)(u:Eisˣ)(Z θ v H η:ℝ)(hZ:0<Z)
    (hd:𝒩 (sourceIdeal p x.divisor)≤Z^(θ+η))
    (hv:𝒩 (sourceIdeal p x.overlap)≤Z^(v+η))
    (hh:‖eisEmbedding x.frequency‖^2≤Z^(H+η)) :
    𝒩 (initialChild <| toTuple p <| sectorSource u x).2.1≤Z^(θ+v+2*η) ∧
      ‖eisEmbedding (initialChild <| toTuple p <| sectorSource u x).2.2‖^2≤Z^(θ+H+2*η) := by
  rw [initial_child_label_norm p,initial_child_row_norm p hp hpr]
  constructor
  · apply mul_le_mul hd hv (by positivity) (by positivity) |>.trans_eq
    rw [←Real.rpow_add hZ]
    congr 1
    ring
  · apply mul_le_mul hd hh (by positivity) (by positivity) |>.trans_eq
    rw [←Real.rpow_add hZ]
    congr 1
    ring

end OAI.SevenEighths.InverseInitialEnergyCallerGeometry

namespace OAI.SevenEighths.InverseInitialEnergyCallerSourceMask
open scoped Classical SchwartzMap
open InverseMoment InverseInitialArithmetic InverseInitialPhysicalMeasure
open InverseInitialEnergyCallerModes InverseInitialEnergyCallerSource
open InverseInitialEnergyCallerGeometry
variable {ι:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

def coprimeSource (S:Finset <| Source (ι:=ι) 0) : Finset <| Source (ι:=ι) 0 :=
  S.filter fun x=>IsCoprime (sourceIdeal p x.overlap) <| sourceIdeal p x.common

theorem physicalBlock_coprimeSource
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (pool:Finset ι)(S:Finset <| Source (ι:=ι) 0)
    (hdiv:∀x∈S,x.divisor⊆x.common)(hf:∀x∈S,x.frequency≠0)
    (w:Source (ι:=ι) 0→ℂ)(Ψ:Eis→*ℂ)(j:Eis)(H:Finset ι→ℂ)
    (W₁ W₂:ℝ→ℂ)(Φ:𝒮ℂ)(Z D m:ℝ) :
    physicalBlock p hp hcop hg (pointSource pool S) (w∘erasePoint) Ψ j H W₁ W₂ Φ Z D m =
    physicalBlock p hp hcop hg (pointSource pool <| coprimeSource p S) (w∘erasePoint)
      Ψ j H W₁ W₂ Φ Z D m := by
  unfold physicalBlock
  rw [pointSource_sum,pointSource_sum,coprimeSource,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hc:IsCoprime (sourceIdeal p x.overlap) (sourceIdeal p x.common)
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro N hN
    apply Finset.sum_eq_zero
    intro M hM
    apply Finset.sum_eq_zero
    intro ρ hρ
    have hxpoint : sourcePoint x N M∈pointSource pool S := by
      apply Finset.mem_biUnion.mpr
      refine ⟨x,hx,?_⟩
      apply Finset.mem_image.mpr
      exact ⟨(N,M),Finset.mem_product.mpr ⟨hN,hM⟩,rfl⟩
    rw [physicalTerm_extracted p hp hcop hg hpr Ψ j H W₁ W₂ Φ Z D m _ (pointSource_valid pool S hdiv hf _ hxpoint) ρ]
    simp only [show outerCoefficient p hp hcop hg Ψ j (sourcePoint x N M) ρ=0 by
      by_contra hn
      exact hc <| outerCoefficient_nonzero_coprime p hp hcop hg Ψ j (sourcePoint x N M) ρ hn,zero_mul,mul_zero]

include hcop in
theorem retained_child_squarefree
    (S:Finset <| Source (ι:=ι) 0)(hdiv:∀x∈S,x.divisor⊆x.common)
    {x:Source (ι:=ι) 0}(hx:x∈coprimeSource p S)(u:Eisˣ) :
    Squarefree (initialChild <| toTuple p <| sectorSource u x).2.1 := by
  obtain ⟨hxs,hcoprime⟩ := Finset.mem_filter.mp hx
  exact squarefree_mul_iff.mpr ⟨hcoprime.symm.of_isCoprime_of_dvd_left (sourceIdeal_dvd p _ _ <| hdiv x hxs) |>.isRelPrime,sourceIdeal_squarefree p hcop _,
    sourceIdeal_squarefree p hcop _⟩

def childLabels (S:Finset <| Source (ι:=ι) 0) : EisIdeals :=
  coprimeSource p S |>.image fun x=>sourceIdeal p x.divisor*sourceIdeal p x.overlap

omit [DecidableEq ι] in
theorem child_label_mem (S:Finset <| Source (ι:=ι) 0)
    {x:Source (ι:=ι) 0}(hx:x∈coprimeSource p S)(u:Eisˣ) :
    (initialChild <| toTuple p <| sectorSource u x).2.1∈childLabels p S :=
  Finset.mem_image.mpr ⟨x,hx,rfl⟩

end OAI.SevenEighths.InverseInitialEnergyCallerSourceMask

namespace OAI.SevenEighths.InverseInitialEnergyCallerRanges
open scoped Classical
open InverseMoment InverseInitialArithmetic InverseInitialEnergyCallerGeometry
open InverseInitialEnergyCallerSourceMask ConcreteTraceCRT CanonicalQuadraticSieve
variable {ι:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)
include hp hcop hg

variable (hc:∀i,ringChar (Eis⧸⟮p i⟯)≠2)
include hc

omit [DecidableEq ι] in
theorem sourceIdeal_admissible (S:Finset ι) : Admissible <| sourceIdeal p S := by
  refine ⟨sourceIdeal_ne_zero p hp S,sourceIdeal_squarefree p hcop S,?_⟩
  intro P hP
  obtain ⟨hprime,hdiv⟩ := UniqueFactorizationMonoid.mem_normalizedFactors_iff
    (sourceIdeal_ne_zero p hp S) |>.mp hP
  rw [sourceIdeal,FiniteGaussPhase.span_finset_prod] at hdiv
  obtain ⟨i,hi,hPi⟩ := hprime.dvd_finsetProd_iff (spans p) |>.mp hdiv
  rw [prime_dvd_prime_iff_eq hprime (sourcePrime p i).property |>.mp hPi]
  exact ⟨hg i,hc i⟩

theorem retained_label_admissible
    (S:Finset <| Source (ι:=ι) 0)(hdiv:∀x∈S,x.divisor⊆x.common)
    {x:Source (ι:=ι) 0}(hx:x∈coprimeSource p S)(u:Eisˣ) :
    Admissible (initialChild <| toTuple p <| sectorSource u x).2.1 := by
  have hs := supported_mul_iff (sourceIdeal p x.divisor) (sourceIdeal p x.overlap) |>.mpr
    ⟨admissible_supported <| sourceIdeal_admissible p hp hcop hg hc _,
      admissible_supported <| sourceIdeal_admissible p hp hcop hg hc _⟩
  exact ⟨hs.1,retained_child_squarefree p hcop S hdiv hx u,hs.2⟩

theorem childLabels_subset_range
    (_hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (S:Finset <| Source (ι:=ι) 0)(hdiv:∀x∈S,x.divisor⊆x.common)
    (Z θ v η:ℝ)(hZ:0<Z)
    (hd:∀x∈coprimeSource p S,𝒩 (sourceIdeal p x.divisor)≤Z^(θ+η))
    (hv:∀x∈coprimeSource p S,𝒩 (sourceIdeal p x.overlap)≤Z^(v+η)) :
    childLabels p S⊆idealRange (Z^(θ+v+2*η)) := by
  intro f hf
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
  apply mem_idealRange.mpr
  refine ⟨retained_label_admissible p hp hcop hg hc S hdiv hx 1,?_⟩
  change 𝒩 (sourceIdeal p x.divisor*sourceIdeal p x.overlap)≤_
  rw [map_mul,Nat.cast_mul]
  apply mul_le_mul (hd x hx) (hv x hx) (by positivity) (by positivity) |>.trans_eq
  rw [←Real.rpow_add hZ]
  congr 1
  ring

theorem canonical_child_domains
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (S:Finset <| Source (ι:=ι) 0)(hdiv:∀x∈S,x.divisor⊆x.common)
    (hf:∀x∈S,x.frequency≠0)(Z θ v H η:ℝ)(hZ:0<Z)
    (hd:∀x∈coprimeSource p S,𝒩 (sourceIdeal p x.divisor)≤Z^(θ+η))
    (hv:∀x∈coprimeSource p S,𝒩 (sourceIdeal p x.overlap)≤Z^(v+η))
    (hh:∀x∈coprimeSource p S,‖eisEmbedding x.frequency‖^2≤Z^(H+η)) :
    ∀x∈coprimeSource p S,∀u:Eisˣ,
      (initialChild <| toTuple p <| sectorSource u x).2.1∈idealRange (Z^(θ+v+2*η)) ∧
      (initialChild <| toTuple p <| sectorSource u x).2.2∈
        nonzeroChildFrequencyBall 1 (Z^(θ+H+2*η)) := by
  intro x hx u
  refine ⟨childLabels_subset_range p hp hcop hg hc hpr S hdiv Z θ v η hZ hd hv
    <| child_label_mem p S hx u,?_⟩
  rw [initial_child_row_ball p hp hpr]
  refine ⟨mul_pos ?_ <| sq_pos_of_pos <| norm_pos_iff.mpr
    <| eisEmbedding_ne_zero <| hf x (Finset.mem_filter.mp hx).1,?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero fun h=>sourceIdeal_ne_zero p hp x.divisor
      <| Ideal.absNorm_eq_zero_iff.mp h
  · have he := initial_child_enclosures p hp hpr x u Z θ v H η hZ
      (hd x hx) (hv x hx) (hh x hx) |>.2
    rwa [initial_child_row_norm p hp hpr] at he

end OAI.SevenEighths.InverseInitialEnergyCallerRanges

namespace OAI.SevenEighths.InverseInitialEnergyCallerWindows
open scoped Classical SchwartzMap
open InverseMoment InverseInitialArithmetic InverseInitialPhysicalMeasure
open InverseInitialEnergyCallerModes InverseInitialEnergyCallerSource InverseInitialProfile
open InverseInitialClippedColumns InverseInitialKernelBridge
variable {ι:Type*}[DecidableEq ι](p:ι→Eis)

def sourceRelative (x:Source (ι:=ι) 0)(Z D B v θ H:ℝ) : Fin 6→ℝ :=
  relativeNorm (coordinates p <| sourcePoint x ∅ ∅) Z D B v θ H

def windowSource (S:Finset <| Source (ι:=ι) 0)(ψ:Fin 4→ℝ→ℂ)
    (Z D B v θ H:ℝ) : Finset <| Source (ι:=ι) 0 :=
  S.filter fun x=>outerCutoff ψ (sourceRelative p x Z D B v θ H)≠0

omit [DecidableEq ι] in
theorem sourceRelative_four (x:Source (ι:=ι) 0)(N M:Finset ι)
    (Z D B v θ H:ℝ)(i:Fin 4) :
    relativeNorm (coordinates p <| sourcePoint x N M) Z D B v θ H (InverseSecondChildWindows.outerIndex i)=
      sourceRelative p x Z D B v θ H (InverseSecondChildWindows.outerIndex i) := by
  fin_cases i <;> simp only [InverseSecondChildWindows.outerIndex,sourceRelative,relativeNorm,
    coordinates,sourcePoint,physicalCoordinates,secondRelativeNorm,Fin.castLE,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    Matrix.cons_val_zero',Matrix.cons_val_succ']

theorem windowSource_four_nonzero
    (pool:Finset ι)(S:Finset <| Source (ι:=ι) 0)(ψ:Fin 4→ℝ→ℂ)(Z D B v θ H:ℝ)
    {x:Point ι}(hx:x∈pointSource pool (windowSource p S ψ Z D B v θ H))(i:Fin 4) :
    ψ i (relativeNorm (coordinates p x) Z D B v θ H <| InverseSecondChildWindows.outerIndex i)≠0 := by
  obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨⟨N,M⟩,hNM,rfl⟩ := Finset.mem_image.mp hx
  have ho := Finset.mem_filter.mp hs |>.2
  change outerCutoff ψ (sourceRelative p s Z D B v θ H)≠0 at ho
  rw [sourceRelative_four]
  have h := mul_ne_zero_iff.mp ho
  have h' := mul_ne_zero_iff.mp h.1
  have h'' := mul_ne_zero_iff.mp h'.1
  fin_cases i
  · exact h''.1
  · exact h''.2
  · exact h'.2
  · exact h.2

variable (hp:∀i,p i≠0)[MaximalSpans p]
  (hcop:CoprimeSpans p)
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉⟮p i⟯)

theorem physicalBlock_windowSource
    (pool:Finset ι)(S:Finset <| Source (ι:=ι) 0)(ψ:Fin 4→ℝ→ℂ)
    (Z D B v θ H m:ℝ)(w:Source (ι:=ι) 0→ℂ)(Ψ:Eis→*ℂ)(j:Eis)(marks:Finset ι→ℂ)
    (W₁ W₂:ℝ→ℂ)(Φ:𝒮ℂ) :
    physicalBlock p hp hcop hg (pointSource pool S)
      ((fun x=>w x*outerCutoff ψ (sourceRelative p x Z D B v θ H))∘erasePoint)
      Ψ j marks W₁ W₂ Φ Z D m =
    physicalBlock p hp hcop hg (pointSource pool <| windowSource p S ψ Z D B v θ H)
      ((fun x=>w x*outerCutoff ψ (sourceRelative p x Z D B v θ H))∘erasePoint)
      Ψ j marks W₁ W₂ Φ Z D m := by
  unfold physicalBlock
  rw [pointSource_sum,pointSource_sum,windowSource,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases ho:outerCutoff ψ (sourceRelative p x Z D B v θ H)=0
  · simp [*]
  · rw [ite_eq_left ho]

end OAI.SevenEighths.InverseInitialEnergyCallerWindows
