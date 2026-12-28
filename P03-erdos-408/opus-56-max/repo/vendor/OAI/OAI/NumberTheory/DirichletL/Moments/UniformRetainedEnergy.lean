module

public import OAI.NumberTheory.DirichletL.Moments.UniformReflectionChoices
public import OAI.NumberTheory.DirichletL.Moments.RetainedComparisonEnergy
public import OAI.NumberTheory.DirichletL.Moments.UniformReflectionApproximation

public section

namespace OAI

open scoped Classical SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentUniformRetainedEnergy

open HeckeFamily HeckeDyadic EisensteinSchwartzPoisson CenteredMomentScaleSupremum CenteredMomentRetainedWeightedSource CenteredMomentReflectionWeightedEnergy CenteredMomentReflectedTruncation CenteredMomentOriginalReflectionApproximation CenteredMomentSectorLocalization CenteredMomentUniformReflectionApproximation CenteredMomentReflectedUniformPair CenteredMomentReflectedNormalization

lemma twisted_zero (W) : CompletedHeight.normTwistedSource W 0=W := by
  funext x
  simp [CompletedHeight.normTwistedSource,FourierBridge.logPhase]

lemma normalized_zero (G:𝓢(ℝ,ℂ)) (B) (s) :
    normalizedReflected CenteredMomentReflectedAnnuli.logWindow G B 0 s 0=
      fun x=> annulus x * (1+s)^B *paperRadialFourier G (s*x) := by
  funext x
  simp only [normalizedReflected,heightScale,pow_zero,div_one,twisted_zero,actual_log_window]
  push_cast
  rfl

lemma retained_zero (χ ψ) (G:𝓢(ℝ,ℂ)) (X R) :
    retainedOriginal χ ψ G X R 0=retainedSchwartz χ ψ G X R := by
  unfold retainedOriginal retainedSchwartz
  rw [twisted_zero]

theorem actual_retained_uniform_energy (epsilon : ℝ)
    (hepsilon : 0<epsilon) (B J) (hB : 2≤B) :
    ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀{ι : Type}[Fintype ι],
      ∀(G : ι→𝓢(ℝ,ℂ))(χ ψ : ι→Character)(P : ι→ℂ)(X R ly omega : ι→ℝ)
        (Wshort : ℝ→ℂ)(c d lo hi low high D E Rcap : ℝ),
      (∀i,0<X i) → 0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort →
      lo≤hi → low≤high → (∀i,ly i∈Set.Icc low high) →
      (∀i (u : Index (sourcePrimes (χ i) (ψ i))),
        ∀hY : 0<dualScale (χ i) (ψ i) (X i) u.1.1 u.1.2,
        u.2∈retainedAnnuli (R i) (dualScale (χ i) (ψ i) (X i) u.1.1 u.1.2) hY →
        Real.log (dyadicScale u.2*dualScale (χ i) (ψ i) (X i) u.1.1 u.1.2)∈Set.Icc lo hi) →
      0<D → 0≤E → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤D) → 1≤Rcap →
      (∀i, Ideal.absNorm (∏Q∈sourcePrimes (χ i) (ψ i),Q) ≤Rcap) →
      (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc lo hi,∀y∈Set.Icc low high,
        ∑i,‖polynomial (χ i) false (scaleTest (fun z : ℝ=>(annulus z)) j)
          (Real.exp x) 0 (-2*Real.pi*v)*
          polynomial (χ i) false (scaleTest Wshort k) (Real.exp y) 0 (omega i)*P i‖^2
          ≤E*(1+‖v‖)^(2*J)) →
      ∑i,‖retainedSchwartz (χ i) (ψ i) (G i) (X i) (R i)*
        polynomial (χ i) false Wshort (Real.exp (ly i)) 0 (omega i)*P i‖^2 ≤
        C*Rcap^epsilon*D^2*(1+2*(hi-lo))*(1+2*(high-low))*E := by
  obtain ⟨H,Cp,hCp,hp⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀{ι : Type}[Fintype ι],∀{α : ι→Type}, ∀(G : ι→𝓢(ℝ,ℂ))(χ : ι→Character)(P : ι→ℂ)(s X : ∀i,α i→ℝ)(keep : ∀i,α i→Prop) (ly omega : ι→ℝ)(Wshort : ℝ→ℂ)(c d lo hi low high D E : ℝ), 0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort → lo≤hi → low≤high → (∀i,ly i∈Set.Icc low high) → (∀i u,0<s i u) → (∀i u,keep i u → 0<X i u ∧ Real.log (X i u)∈Set.Icc lo hi) → 0<D → 0≤E → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤D) → (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc lo hi,∀y∈Set.Icc low high, ∑i,‖polynomial (χ i) false (scaleTest (fun z : ℝ=>(annulus z:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)* polynomial (χ i) false (scaleTest Wshort k) (Real.exp y) 0 (omega i)*P i‖^2 ≤E*(1+‖v‖)^(2*J)) → ∀u : ∀i,α i, ∑i,‖if keep i (u i) then polynomial (χ i).inverse false (fun x=>(annulus x:ℂ)*((1+s i (u i))^B:ℂ)*paperRadialFourier (G i) (s i (u i)*x)) (X i (u i)) 0 0* polynomial (χ i) false Wshort (Real.exp (ly i)) 0 (omega i)*P i else 0‖^2 ≤ C*D^2*(1+2*(hi-lo))*(1+2*(high-low))*E by
      obtain ⟨H,C,hC,hb⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀{ι : Type}[Fintype ι], ∀(G : ι→𝓢(ℝ,ℂ))(χ : ι→Character)(P : ι→ℂ) (s lx ly omega : ι→ℝ)(Wshort : ℝ→ℂ)(c d lo hi low high D E : ℝ), 0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort → lo≤hi → low≤high → (∀i,lx i∈Set.Icc lo hi) → (∀i,ly i∈Set.Icc low high) → (∀i,0<s i) → 0<D → 0≤E → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤D) → (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc lo hi,∀y∈Set.Icc low high, ∑i,‖polynomial (χ i) false (scaleTest (fun z : ℝ=>(annulus z:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)* polynomial (χ i) false (scaleTest Wshort k) (Real.exp y) 0 (omega i)*P i‖^2 ≤E*(1+‖v‖)^(2*J)) → ∑i,‖polynomial (χ i).inverse false (fun x=>(annulus x:ℂ)*((1+s i)^B:ℂ)*paperRadialFourier (G i) (s i*x)) (Real.exp (lx i)) 0 0* polynomial (χ i) false Wshort (Real.exp (ly i)) 0 (omega i)*P i‖^2 ≤ C*D^2*(1+2*(hi-lo))*(1+2*(high-low))*E by
          obtain ⟨H,C,hC,hbound⟩:=OAI.SevenEighths.CenteredMomentUniformReflectionProfile.actual_inverse_uniform
            CenteredMomentReflectedAnnuli.logWindow (Real.log 4) (by positivity) (by
                intro y hy
                have hh := CenteredMomentReflectedAnnuli.logWindow_support hy
                grind) (by
                intro y
                exact Complex.conj_ofReal _) B J
          refine ⟨H,C,hC,?_⟩
          intro ι _ G χ P s lx ly omega Wshort c d lo hi low high D E
            hd hshort hshortsmooth hlh hlw hlx hly hspos hD hE hGD henergy
          have hfixed (v : ℝ) :
              ∑i,‖polynomial (χ i) false
                (CenteredMomentReflectedProfileMeasure.logWindow CenteredMomentReflectedAnnuli.logWindow)
                (Real.exp (lx i)) 0 (-2*Real.pi*v)*
                (polynomial (χ i) false Wshort (Real.exp (ly i)) 0 (omega i)*P i)‖^2 ≤
              (1+2*(hi-lo))*((1+2*(high-low))*E) *((1+‖v‖)^J)^2 := by
            rw [OAI.SevenEighths.CenteredMomentReflectedNormalization.actual_log_window]
            simp only [←mul_assoc]
            apply (CenteredMomentFrequencyScaleSupremum.paired_rowwise_scales Finset.univ
                  χ χ (fun _=>-2*Real.pi*v) omega P (fun z=>(annulus z)) Wshort
                  (1/4) 1 c d (by norm_num) hd OAI.SevenEighths.CenteredMomentOneReflectionScaleEnergy.annulus_complex_support hshort (Complex.ofRealCLM.contDiff.comp annulus_smooth) hshortsmooth
                  lo hi low high (E*(1+‖v‖)^(2*J)) hlh hlw lx ly
                  (fun i _=>hlx i) (fun i _=>hly i) (henergy v)).trans_eq
            ring
          have hh:=hbound G χ _
            s _ hspos (fun i=>Real.exp_pos _) D
            _ hD (mul_nonneg (by linarith) (mul_nonneg (by linarith) hE)) hGD hfixed
          simp only [OAI.SevenEighths.CenteredMomentReflectedNormalization.actual_log_window,←mul_assoc] at hh
          omega
      refine ⟨H,C,hC,?_⟩
      intro ι _ α G χ P s X keep ly omega Wshort c d lo hi low high D E
        hd hshort hshortsmooth hlh hlw hly hspos hgeom hD hE hGD henergy u
      let lx (i : ι) := if keep i (u i) then Real.log (X i (u i)) else lo
      let P' (i : ι) := if keep i (u i) then P i else 0
      have hlx (i : ι) : lx i∈Set.Icc lo hi := by
        dsimp [lx]
        split_ifs with hk
        · exact (hgeom i (u i) hk).2
        · exact ⟨le_rfl,hlh⟩
      have he (v : ℝ) (j k : Fin 2) (x : ℝ) (hx : x∈Set.Icc lo hi)
          (y : ℝ) (hy : y∈Set.Icc low high) :
          ∑i,‖polynomial (χ i) false (scaleTest (fun z=>(annulus z)) j)
            (Real.exp x) 0 (-2*Real.pi*v)*
            polynomial (χ i) false (scaleTest Wshort k) (Real.exp y) 0 (omega i)*P' i‖^2
            ≤E*(1+‖v‖)^(2*J) := by
        apply (Finset.sum_le_sum (fun i _=>?_)).trans (henergy v j k x hx y hy)
        dsimp only [P']
        split_ifs
        · exact le_rfl
        · simp only [mul_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
          exact sq_nonneg _
      convert hb G χ P' (fun i=>s i (u i)) lx ly omega Wshort c d lo hi low high D E
            hd hshort hshortsmooth hlh hlw hlx hly (fun i=>hspos i (u i)) hD hE hGD he using 1
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [lx,P']
      split_ifs with hk
      · rw [Real.exp_log (hgeom i _ hk).1]
      · simp
  obtain ⟨Cw,hCw,hw⟩ := actual_retained_weighted_energy epsilon hepsilon
  refine ⟨H,Cw*Cp,mul_pos hCw hCp,?_⟩
  intro ι _ G χ ψ P X R ly omega Wshort c d lo hi low high D E Rcap
    hX hd hshort hshortsmooth hlh hlw hly hgeom hD hE hGD hRcap hcap henergy
  let α (i : ι) := Index (sourcePrimes (χ i) (ψ i))
  let s (i : ι) (u : α i) := dyadicScale u.2
  let Y (i : ι) (u : α i) := s i u*dualScale (χ i) (ψ i) (X i) u.1.1 u.1.2
  let keep (i : ι) (u : α i) := u.2∈retainedAnnuli (R i)
    (dualScale (χ i) (ψ i) (X i) u.1.1 u.1.2) (dualScale_pos _ _ _ (hX i) _ _)
  let P' (i : ι) := polynomial (χ i) false Wshort (Real.exp (ly i)) 0 (omega i)*P i
  have hselected (u : ∀i,α i) :
      ∑i,‖retainedColumn (χ i) (ψ i) (G i) (X i) (R i) 0 (hX i) B 0 (P' i) (u i)‖^2 ≤
        Cp*D^2*(1+2*(hi-lo))*(1+2*(high-low))*E := by
    simpa only [retainedColumn,P',Y,s,keep,normalized_zero,mul_assoc] using (hp G χ P s Y keep ly omega Wshort c d lo hi low high D E
          hd hshort hshortsmooth hlh hlw hly
          (fun i u=>dyadicScale_pos u.2)
          (fun i u hu=>⟨mul_pos (dyadicScale_pos u.2) (dualScale_pos _ _ _ (hX i) _ _),
            hgeom i u _ hu⟩) hD hE hGD henergy) u
  have hfinal := (hw χ ψ _ X R _ hX _ 0 P' (fun _=>hB)
        0 Rcap _ le_rfl (fun _=>by simp) hRcap hcap hselected).2.2.2
  simp only [retained_zero,P',Nat.mul_zero,pow_zero,mul_one,←mul_assoc] at hfinal
  linarith
