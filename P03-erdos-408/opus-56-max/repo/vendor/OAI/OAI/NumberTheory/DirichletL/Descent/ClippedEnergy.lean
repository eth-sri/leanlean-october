module

public import OAI.NumberTheory.DirichletL.Descent.ClippedFourier
public import OAI.NumberTheory.DirichletL.Moments.HeckeWindowEnergy

public section

namespace OAI.SevenEighths.InverseMoment

open InverseInitialClippedColumns CompletedGauss

local notation "O"=>ActualEisensteinCubic.O

variable {ι σ:Type*}[DecidableEq ι]
  (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
  (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem normalized_energy_vector
    (pool)(Ψ)(m)(slots:Finset σ)(lists)(a)
    (labels:Finset (Ideal O))(rows:Finset O)(D)(hD:∀f∈labels,0≤D f)
    (W)(X Z F):
    ∑v:labels×rows,‖(Real.sqrt (D v.1):ℂ)*((Z^(-F/2):ℝ):ℂ)*
      finiteCanonicalMarkedRow p hp hcop hg pool Ψ m (primaryGenerator v.1) v.2 slots lists a W X‖^2 =
    normalizedColumnEnergy p hp hcop hg pool Ψ m slots lists a labels rows D W X Z F :=by
  unfold normalizedColumnEnergy
  rw [Fintype.sum_prod_type,←Finset.sum_coe_sort labels]
  apply Finset.sum_congr rfl
  intro f hf
  rw [←Finset.sum_coe_sort rows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [mul_assoc,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hD f f.property)]
