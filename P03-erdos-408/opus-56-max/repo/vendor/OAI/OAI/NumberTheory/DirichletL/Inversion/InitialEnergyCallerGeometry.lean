module

public import OAI.NumberTheory.DirichletL.Inversion.InitialEnergyCallerReference
public import OAI.NumberTheory.DirichletL.Descent.SecondSquarefree
public import OAI.NumberTheory.DirichletL.Descent.ChildCutoff

public section

namespace OAI

open ActualEisensteinCubic CompletedGauss SecondPassArithmetic

open scoped Classical

namespace SevenEighths.InverseInitialEnergyCallerGeometry

open InverseMoment InverseInitialArithmetic InverseInitialPhysicalMeasure ConcreteTraceCRT

variable {ι:Type*}[DecidableEq ι]
  (p:ι→Eis)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
  (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem outerCoefficient_nonzero_coprime
    (Ψ)(j)(x)(ρ)
    (hn:outerCoefficient p hp hcop hg Ψ j x ρ≠0) :
    IsCoprime (sourceIdeal p x.overlap) (sourceIdeal p x.common) := by
  apply sourceIdeal_coprime_of_not_mem p
  intro i hi hc
  have hmc : j* ∏k∈x.common,p k ∈Ideal.span {p i} := Ideal.mul_mem_left _ j hc
  apply hn
  simp only [outerCoefficient,initialColumn,show rowCoprimeMask (fun i=>Ideal.span {p i}) x.overlap (j* ∏k∈x.common,p k)=0 by
      simp only [rowCoprimeMask,ite_eq_left (show ∃i∈x.overlap,j* ∏k∈x.common,p k ∈Ideal.span {p i}
        from ⟨i,hi,hmc⟩)],mul_zero,zero_mul,star_zero]

omit [DecidableEq ι] in
theorem initial_child_label_norm (x:Source (ι:=ι) 0)(u) :
    ((initialChild (toTuple p (sectorSource u x))).2.1.absNorm:ℝ)=
      (sourceIdeal p x.divisor).absNorm*(sourceIdeal p x.overlap).absNorm := by
  change ((sourceIdeal p x.divisor*sourceIdeal p x.overlap).absNorm:ℝ)=_
  simp

variable (hpr : ∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1) (x : Source (ι:=ι) 0) (u : Eisˣ)
include hpr

include hp in

theorem initial_child_row_norm :
    ‖eisEmbedding (initialChild (toTuple p (sectorSource u x))).2.2‖^2=
      (sourceIdeal p x.divisor).absNorm *‖eisEmbedding x.frequency‖^2 := by
  change ‖eisEmbedding (primaryGenerator (sourceIdeal p x.divisor)*(u^5*x.frequency))‖^2=_
  rw [show primaryGenerator (sourceIdeal p x.divisor)*(u^5*x.frequency)= (u^5:Eisˣ)*(primaryGenerator (sourceIdeal p x.divisor)*x.frequency) by
      change primaryGenerator (sourceIdeal p x.divisor)*(u^5*x.frequency)=
        u^5*(primaryGenerator (sourceIdeal p x.divisor)*x.frequency)
      ring,GaussGeneratorTransport.norm_eisEmbedding_unit_mul,map_mul,norm_mul,mul_pow, eisEmbedding_norm_sq_eq_absNorm_span,sourceIdeal_gen p hp hpr]
  rfl

include hp in
theorem initial_child_row_ball(R) :
    (initialChild (toTuple p (sectorSource u x))).2.2∈nonzeroChildFrequencyBall 1 R ↔
    0< (sourceIdeal p x.divisor).absNorm *‖eisEmbedding x.frequency‖^2 ∧
      (sourceIdeal p x.divisor).absNorm *‖eisEmbedding x.frequency‖^2≤R := by
  rw [mem_nonzeroChildFrequencyBall 1 one_ne_zero,one_mul,initial_child_row_norm p hp hpr]

include hp in

theorem initial_child_enclosures(Z θ v H η:ℝ)(hZ:0<Z)
    (hd:((sourceIdeal p x.divisor).absNorm:ℝ)≤Z^(θ+η))
    (hv:((sourceIdeal p x.overlap).absNorm:ℝ)≤Z^(v+η))
    (hh:‖eisEmbedding x.frequency‖^2≤Z^(H+η)) :
    ((initialChild (toTuple p (sectorSource u x))).2.1.absNorm:ℝ)≤Z^(θ+v+2*η) ∧
      ‖eisEmbedding (initialChild (toTuple p (sectorSource u x))).2.2‖^2≤Z^(θ+H+2*η) := by
  rw [initial_child_label_norm p,initial_child_row_norm p hp hpr]
  constructor
  · apply (mul_le_mul hd hv (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_add hZ]
    congr 1
    ring
  · apply (mul_le_mul hd hh (by positivity) (by positivity)).trans_eq
    rw [←Real.rpow_add hZ]
    congr 1
    ring
