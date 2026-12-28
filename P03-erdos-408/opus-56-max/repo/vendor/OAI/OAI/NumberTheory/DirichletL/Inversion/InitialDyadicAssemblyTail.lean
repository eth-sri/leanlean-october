module

public import OAI.NumberTheory.DirichletL.Inversion.InitialDyadicAssemblyRetained

@[expose] public noncomputable section

namespace OAI

open SecondPassArithmetic

open scoped Classical SchwartzMap

namespace SevenEighths.InverseInitialDyadicAssembly

open InverseInitialArithmetic InverseInitialPhysicalMeasure InverseInitialEnergyCallerSource InverseInitialEnergyCallerWindows CenteredMomentSectorLocalization

section
variable {a b : Fin 4→ℝ} (F : Finset (Windows a b)) (q : Fin 4→ℝ)

def windowMass  :=
  ∑k∈F,∏i:Fin 4,dyadicWeight (k i).val (q i)

theorem windowMass_cast :
    windowMass F q =∑k∈F,weight (fun i=>(k i).val) q := by
  simp only [windowMass,weight,Complex.ofReal_sum,Complex.ofReal_prod]

end

variable {ι:Type*}[DecidableEq ι](p:ι→Eis)
  (hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
  (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem windowBlock_eq_full
    (pool)(S:Finset (Source (ι:=ι) 0))
    (w:Source (ι:=ι) 0→ℂ)(Ψ)(j)(marks)
    (W₁ W₂)(Φ)(Z D m)(hZ:1<Z)(k) :
    windowBlock p hp hcop hg pool S w Ψ j marks W₁ W₂ Φ Z D m k =
      physicalBlock p hp hcop hg (pointSource pool S)
        ((fun x=>w x*weight k (sourceNorms p x))∘erasePoint) Ψ j marks W₁ W₂ Φ Z D m := by
  simp_rw [source_weight_cutoff p Z D hZ]
  exact (physicalBlock_windowSource p hp hcop hg pool S cutoff Z D _ _ _ _ m
    w Ψ j marks W₁ W₂ Φ).symm

omit [DecidableEq ι] [∀ (i : ι), (Ideal.span {p i}).IsMaximal] in
theorem mass_weight_bound
    (a b:Fin 4→ℝ)(F:Finset (Windows a b))(ha:∀i,0<a i)
    (w:Source (ι:=ι) 0→ℂ)(x:Source (ι:=ι) 0)
    (hx:∀i,sourceNorms p x i∈Set.Icc (a i) (b i)) :
    ‖w x*(windowMass F (sourceNorms p x):ℂ)‖≤‖w x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤windowMass F (OAI.SevenEighths.InverseInitialDyadicAssembly.sourceNorms p x) by
          apply Finset.sum_nonneg
          intro k hk
          exact Finset.prod_nonneg (fun i hi=>(dyadicWeight_bounds (k i).val ((OAI.SevenEighths.InverseInitialDyadicAssembly.sourceNorms p x) i)).1))]
        using show windowMass F (OAI.SevenEighths.InverseInitialDyadicAssembly.sourceNorms p x)≤1 by
            rw [← show windowMass (Finset.univ:Finset (Windows a b)) (OAI.SevenEighths.InverseInitialDyadicAssembly.sourceNorms p x)=1 by
                apply Complex.ofReal_injective
                rw [windowMass_cast,Complex.ofReal_one]
                exact weight_partition a b (OAI.SevenEighths.InverseInitialDyadicAssembly.sourceNorms p x) ha hx]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
              (fun k hk hnot=>Finset.prod_nonneg (fun i hi=>(dyadicWeight_bounds (k i).val ((OAI.SevenEighths.InverseInitialDyadicAssembly.sourceNorms p x) i)).1)))

theorem physicalBlock_filter_of_live
    (source)(P)(w)
    (Ψ)(j)(marks)
    (W₁ W₂)(Φ)(Z D m)
    (hP:∀x∈source,∀ρ,
      w x*physicalTerm p hp hcop hg Ψ j marks W₁ W₂ Φ Z D m x ρ≠0→P x) :
    physicalBlock p hp hcop hg source w Ψ j marks W₁ W₂ Φ Z D m =
      physicalBlock p hp hcop hg (source.filter P) w Ψ j marks W₁ W₂ Φ Z D m := by
  unfold physicalBlock
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hh:P x
  · grind
  · rw [ite_eq_right hh]
    apply Finset.sum_eq_zero
    grind

theorem actual_physical_retained_tail
    (hpr:∀i,ConcretePrimeRowBridge.goodLambda^2∣p i-1)
    (pool)(S:Finset (Source (ι:=ι) 0))
    (hdiv:∀x∈S,x.divisor⊆x.common)(hf:∀x∈S,x.frequency≠0)
    (w:Source (ι:=ι) 0→ℂ)(Ψ)(j)(marks)
    (W₁ W₂)(Φ)(Z D m b T L)(hZ:1<Z)
    (hW₁:Function.support W₁⊆Set.Iic b)(hW₂:Function.support W₂⊆Set.Iic b)
    (hT:∀x∈S,sourceNorms p x 3≤T) :
    physicalBlock p hp hcop hg (pointSource pool S) (w∘erasePoint) Ψ j marks W₁ W₂ Φ Z D m =
    ∑k∈retainedWindows (fun _=>1) (physicalCaps b Z D T) Z D m L,
      windowBlock p hp hcop hg pool (cappedSource p S (fun _=>1) (physicalCaps b Z D T))
        w Ψ j marks W₁ W₂ Φ Z D m (fun i=>(k i).val) +
    physicalBlock p hp hcop hg
      (pointSource pool (cappedSource p S (fun _=>1) (physicalCaps b Z D T)))
      ((fun x=>w x* windowMass (tailWindows (fun _=>1) (physicalCaps b Z D T) Z D m L)
        (sourceNorms p x))∘erasePoint) Ψ j marks W₁ W₂ Φ Z D m := by
  rw [physicalBlock_live_partition p hp hcop hg pool S (fun _=>1) (physicalCaps b Z D T)
      (by simp) w Ψ j marks W₁ W₂ Φ Z D m hZ
      (by
          intro x hx N hN M hM ρ hn
          have hc:=InverseInitialRetainedSupport.live_ideal_caps p hp hcop hg hpr Ψ j marks W₁ W₂ Φ
            Z D m b (by linarith) hW₁ hW₂ (OAI.SevenEighths.InverseInitialEnergyCallerModes.sourcePoint x N M) (pointSource_valid pool S hdiv hf _ (by
                    apply Finset.mem_biUnion.mpr
                    refine ⟨x,hx,?_⟩
                    exact Finset.mem_image.mpr ⟨(N,M),Finset.mem_product.mpr ⟨hN,hM⟩,rfl⟩)) ρ (mul_ne_zero_iff.mp hn).2
          intro i
          refine ⟨sourceNorms_one_le p hp x (hf x hx) i,?_⟩
          fin_cases i
          · change sourceNorms p x 0≤b*Z^D
            rw [sourceNorms_fresh p x N M 0]
            exact hc.1
          · change sourceNorms p x 1≤b*Z^D
            rw [sourceNorms_fresh p x N M 1]
            exact hc.2.1
          · change sourceNorms p x 2≤b*Z^D
            rw [sourceNorms_fresh p x N M 2]
            exact hc.2.2.1
          · exact hT x hx), window_sum_split (fun _=>1) (physicalCaps b Z D T) Z D m L]
  congr 1
  simp_rw [windowBlock_eq_full p hp hcop hg pool (OAI.SevenEighths.InverseInitialDyadicAssembly.cappedSource p S (fun x => 1) (OAI.SevenEighths.InverseInitialDyadicAssembly.physicalCaps b Z D T)) w Ψ j marks W₁ W₂ Φ Z D m hZ]
  unfold physicalBlock
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ hρ
  simp only [Function.comp_apply]
  rw [←Finset.sum_mul,←Finset.mul_sum,←windowMass_cast]
