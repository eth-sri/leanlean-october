module

public import OAI.NumberTheory.DirichletL.Descent.FirstLiveCaps
public import OAI.NumberTheory.DirichletL.Inversion.FirstGlobalCaps

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseMomentFirstLiveCaps

open InverseMoment InverseMomentFirstOriginalProfile ActualEisensteinCubic FirstPassCubeLabels SecondPassArithmetic

open ConcreteTraceCRT (eisEmbedding)

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[DecidableEq ι]
    (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})

theorem original_live_norm_caps
    (pool)(Q:Finset (ι→₀ℕ))(labels)(Y)
    (β)(cutoff)
    (Ψ)(m)(mark)(W)(Φ)(K L B:ℝ)
    (hB:0≤B)(hQ:∀v∈Q,‖eisEmbedding (primeProduct p v.support v)‖^2≤B)
    (hlabels:∀I∈labels,I≠0)(hW:∀y,W y≠0→y≤L)(x:OriginalIndex ι)
    (hx:x∈firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun o=>o.1) Y)
    (j)
    (hn:sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K x j≠0):
    (∀i,originalNorms p x i≤(![L,L,L,L*B^2,B^2,Y]:Fin 6→ℝ) i) ∧
      primeProductNorm p j.2.1≤L ∧ InverseFirstGlobalCaps.jNorm p x.1≤B^2 :=by
  obtain ⟨ha₁,ha₂,hcommon,hquot⟩:=first_profile_live_factors W Φ K L _ (by
        have hs:=original_source_norms_ge_one p hp pool Q labels Y x hx
        intro i
        fin_cases i
        · exact hs 0
        · exact hs 1
        · exact hs 2
        · exact hs 3
        · exact hs 4
        · exact primeProductNorm_ge_one p hp _
        · exact hs 5
        · exact primeProductNorm_ge_one p hp _
        · exact primeProductNorm_ge_one p hp _) hW (show firstNormProfile (fun y=>star (W y)) W Φ (fun _ _=>1) K (firstCommonNorms p (leftNorm p x) (rightNorm p x) (commonNorm p x) (activeNorm p x) (divisorElement p x.1) x.2.2 j)≠0 by
        intro hz
        exact hn (by unfold sourceSummand;grind))
  obtain ⟨ho,hfreq⟩:=Finset.mem_sigma.mp hx
  obtain ⟨hb,hC,hD⟩:=(mem_firstOriginalOuter pool Q x.1).mp ho
  obtain ⟨hf,hrow⟩:=(mem_firstRetainedSource p labels x.1.1 Y x.2).mp hfreq
  have hcube:=reopenedCubeFamily_cube_norms p Q B hQ x.1.1 hb
  have hsup:=cube_whole_support_dyad p hp x.1.1 B hB hcube.1 hcube.2
  have hE:=firstPhysicalMultiplier_ne_zero p hp x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
    x.1.1.leftBit x.1.1.rightBit x.2.1 (hlabels _ hf)
  refine ⟨?_,hquot,by
      have hnorm:=element_norm_le_of_dvd
        (mul_ne_zero (primeProduct_ne_zero p hp _ _) (primeProduct_ne_zero p hp _ _)) (jLabel_dvd_cube_product p x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
              x.1.1.leftBit x.1.1.rightBit x.1.1.support_pos)
      simp only [map_mul,norm_mul,mul_pow] at hnorm
      exact hnorm.trans ((mul_le_mul hcube.1 hcube.2 (sq_nonneg _) hB).trans_eq (pow_two B).symm)⟩
  intro i
  fin_cases i
  · exact ha₁
  · exact ha₂
  · exact hcommon
  · simpa [originalNorms,InverseMomentFirstChildWindows.sourceNorms,divisorElement,
      primeSubsetGenerator_norm_eq_productNorm] using by
          calc
            _≤_:=
              primeProductNorm_mono p hp (Finset.mem_powerset.mp hD)
            _≤_:=by
              apply (primeProductNorm_union_le_mul p hp _ _).trans
              exact mul_le_mul_of_nonneg_left (primeProductNorm_mono p hp (Finset.filter_subset _ _))
                (primeProductNorm_pos p hp _).le
            _≤_:=mul_le_mul hcommon hsup (primeProductNorm_pos p hp _).le
              ((primeProductNorm_pos p hp _).le.trans hcommon)
  · exact (primeProductNorm_mono p hp (Finset.filter_subset _ _)).trans hsup
  · exact (element_norm_le_of_dvd (mul_ne_zero hE ((Finset.mem_erase.mp hrow).1)) (dvd_mul_left x.2.2 _)).trans (((mem_nonzeroChildFrequencyBall _ hE Y x.2.2).mp hrow).2)
