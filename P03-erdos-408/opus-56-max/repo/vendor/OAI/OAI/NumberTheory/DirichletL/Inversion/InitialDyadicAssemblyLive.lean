module

public import OAI.NumberTheory.DirichletL.Inversion.InitialDyadicAssemblyBounds

@[expose] public noncomputable section

namespace OAI

open SecondPassArithmetic

open scoped SchwartzMap

namespace SevenEighths.InverseInitialDyadicAssembly

open InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialEnergyCallerModes InverseInitialEnergyCallerSource

variable {ι:Type*}[DecidableEq ι](p:ι→Eis)

def cappedSource (S:Finset (Source (ι:=ι) 0))(a b:Fin 4→ℝ)  :=
  S.filter (fun x=>∀i,sourceNorms p x i∈Set.Icc (a i) (b i))

variable (hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
  (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem physicalBlock_live_partition
    (pool)(S:Finset (Source (ι:=ι) 0))(a b)(ha:∀i,0<a i)
    (w:Source (ι:=ι) 0→ℂ)(Ψ)(j)(marks)
    (W₁ W₂)(Φ)(Z D m)(hZ:1<Z)
    (hcap:∀x∈S,∀N∈(pool\x.overlap).powerset,∀M∈(pool\x.overlap).powerset,
      ∀ρ,w x*physicalTerm p hp hcop hg Ψ j marks W₁ W₂ Φ Z D m
        (sourcePoint x N M) ρ≠0→∀i,sourceNorms p x i∈Set.Icc (a i) (b i)) :
    physicalBlock p hp hcop hg (pointSource pool S) (w∘erasePoint) Ψ j marks W₁ W₂ Φ Z D m =
    ∑k:Windows a b,windowBlock p hp hcop hg pool (cappedSource p S a b)
      w Ψ j marks W₁ W₂ Φ Z D m (fun i=>(k i).val) := by
  rw [show physicalBlock p hp hcop hg (pointSource pool S) (w∘erasePoint) Ψ j marks W₁ W₂ Φ Z D m = physicalBlock p hp hcop hg (pointSource pool (cappedSource p S a b)) (w∘erasePoint) Ψ j marks W₁ W₂ Φ Z D m by
      unfold physicalBlock
      rw [pointSource_sum,pointSource_sum,cappedSource,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hb:∀i,sourceNorms p x i∈Set.Icc (a i) (b i)
      · grind
      · rw [ite_eq_right hb]
        apply Finset.sum_eq_zero
        intro N hN
        apply Finset.sum_eq_zero
        intro M hM
        apply Finset.sum_eq_zero
        intro ρ hρ
        simp only [Function.comp_apply,erase_sourcePoint]
        grind]
  rw [physicalBlock_partition p hp hcop hg pool (cappedSource p S a b) a b ha (fun x hx=>(Finset.mem_filter.mp hx).2)]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [source_weight_cutoff p Z D hZ]
  exact OAI.SevenEighths.InverseInitialEnergyCallerWindows.physicalBlock_windowSource p hp hcop hg pool (cappedSource p S a b) cutoff Z D _ _ _ _ m w Ψ j marks W₁ W₂ Φ
