module

public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicLiveRadius

public section

namespace OAI

open scoped Classical SchwartzMap

namespace SevenEighths.InverseMoment

open ActualEisensteinCubic SecondPassArithmetic InverseMomentFirstOriginalProfile

local notation "O"=>ActualEisensteinCubic.O

theorem first_live_cell_radius_one {ι:Type}[DecidableEq ι]
    (p:ι→O)(hp:∀i,p i≠0)[∀i,(Ideal.span {p i}).IsMaximal]
    (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
    (hg:∀i,ConcretePrimeRowBridge.goodLambda∉Ideal.span {p i})
    (pool:Finset ι)(Q:Finset (ι→₀ℕ))(labels)(Y Z M r ell V eta tau)
    (β:Ideal O→(ι→₀ℕ)→ℂ)(Ψ)(m)(mark:(ι→₀ℕ)→Finset ι→ℂ)(W)(Φ)(K)
    (hlabels:∀I∈labels,I≠0):
    let cutoff:=fun (q:CubeCoordinates ι)(C:Finset ι)(_I:Ideal O)(D:Finset ι)=>firstDyadicRadius p q C D Z M r ell V eta tau;
    ∀k∈liveJointKeys p
      (firstGlobalRetainedSource p (firstOriginalOuter pool Q) (fun _=>labels) (fun x=>x.1) Y) pool
      (sourceSummand p hp hcop hg β cutoff Ψ m mark W Φ K),1≤firstCellRadius Z M r ell V eta tau k.1 k.2.2 :=by
  intro cutoff k hk
  obtain ⟨⟨x,j⟩,hm,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hm,hnon⟩:=Finset.mem_filter.mp hm
  have hx:=(Finset.mem_product.mp hm).1
  obtain ⟨ho,hf⟩:=Finset.mem_sigma.mp hx
  obtain ⟨hI,hfreq⟩:=(mem_firstRetainedSource p labels x.1.1 Y x.2).mp hf
  have hE:=firstPhysicalMultiplier_ne_zero p hp x.1.1.support x.1.1.leftExponent x.1.1.rightExponent
    x.1.1.leftBit x.1.1.rightBit x.2.1 (hlabels _ hI)
  rw [←first_dyadic_radius_cell p pool Q _ _ x.1 (by
      rw [refinedOuter_label]
      refine Finset.mem_filter.mpr ⟨?_,rfl⟩
      exact InverseFirstGlobalCaps.sourceCell_outer p pool Q labels Y _ _ (Finset.mem_filter.mpr ⟨hx,rfl⟩))]
  exact (EisensteinSchwartzPoisson.one_le_eisenstein_norm_sq _ (mul_ne_zero hE ((Finset.mem_erase.mp hfreq).1))).trans ((mem_childFrequencyBall _ hE _ _).mp (original_weight_frequency p β cutoff x (by
          intro hh
          exact hnon (sourceSummand_zero_of_weight p hp hcop hg β cutoff Ψ m mark W Φ K x j hh))))
