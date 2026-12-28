module

public import OAI.NumberTheory.DirichletL.Moments.UniformOriginalComparison
public import OAI.NumberTheory.DirichletL.Moments.OriginalRadialComparison

public section

namespace OAI

open Filter

open scoped Classical SchwartzMap ContDiff

namespace SevenEighths.CenteredMomentUniformRadialComparison

open HeckeFamily HeckeDyadic ConcreteTraceCRT CenteredMomentScaleSupremum CenteredMomentSectorLocalization CenteredMomentOriginalRadialComparison CenteredMomentRadialPolynomialEnergy

theorem actual_original_radial_comparison (epsilon Cscale xi saving L : ℝ)
     (hepsilon : 0<epsilon) (hscale : 0<Cscale) (hxi : 0<xi)
    (B J) (hB : 2≤B) :
    ∃H : Finset (ℕ×ℕ),∃C D : ℝ,0<C ∧ 0<D ∧ ∀ᶠ Z : ℝ in atTop,1<Z ∧
      ∀(G:O→𝓢(ℝ,ℂ))(χ : O→Character)(P : O→ℂ)(omega : O→ℝ)(keep : O→Prop)
        (Φ : 𝓢(ℝ,ℂ))(K Pbound : ℝ)(Wshort : ℝ→ℂ)(c d M along bshort E Src Rcap : ℝ),
      0<K → (∀z,0≤(Φ (‖eisEmbedding z‖^2/K)).re) → (∀z,‖P z‖≤Pbound) →
      (∀z,keep z → (χ z).residue≠1) →
      0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort →
      M≤L+along → (∀z,keep z → ((χ z).modulus.absNorm:ℝ)≤Cscale*Z^M) →
      0≤E → 0<Src → (∀z,keep z → H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G z)≤Src) → 1≤Rcap →
      (∀z,keep z → ((χ z).modulus.absNorm:ℝ)≤Rcap) →
      (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc 0 (max 0 (M-along+xi)*Real.log Z),
        radialEnergy (fun z=>polynomial (χ z) false (scaleTest (fun y : ℝ=>(annulus y:ℂ)) j)
          (Real.exp x) 0 (-2*Real.pi*v)*
          polynomial (χ z) false (scaleTest Wshort k) (Z^bshort) 0 (omega z)*P z) keep Φ K
          ≤E*(1+‖v‖)^(2*J)) →
      radialEnergy (fun z=>polynomial (χ z) false (G z) (Z^along) 0 0*
        polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) keep Φ K≤
        C*Rcap^epsilon*Src^2*(1+2*(max 0 (M-along+xi)*Real.log Z))*E+
        D*Rcap^(2*epsilon)*Src^2*Z^(-2*saving)*
          radialEnergy (fun z=>polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) keep Φ K := by
  obtain ⟨H,C,D,hC,hD,h⟩:=show ∃H : Finset (ℕ×ℕ),∃C D : ℝ,0<C ∧ 0<D ∧ ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀{ι : Type}[Fintype ι],∀(G : ι→𝓢(ℝ,ℂ))(χ : ι→Character)(P : ι→ℂ)(omega : ι→ℝ) (Wshort : ℝ→ℂ)(c d M along bshort E S Rcap : ℝ), (∀i,(χ i).residue≠1) → 0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort → M≤L+along → (∀i,((χ i).modulus.absNorm:ℝ)≤Cscale*Z^M) → 0≤E → 0<S → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤S) → 1≤Rcap → (∀i,((χ i).modulus.absNorm:ℝ)≤Rcap) → (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc 0 (max 0 (M-along+xi)*Real.log Z), ∑i,‖polynomial (χ i) false (scaleTest (fun z : ℝ=>(annulus z:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)* polynomial (χ i) false (scaleTest Wshort k) (Z^bshort) 0 (omega i)*P i‖^2 ≤E*(1+‖v‖)^(2*J)) → ∑i,‖polynomial (χ i) false (G i) (Z^along) 0 0* polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i‖^2 ≤ C*Rcap^epsilon*S^2*(1+2*(max 0 (M-along+xi)*Real.log Z))*E+ D*Rcap^(2*epsilon)*S^2*Z^(-2*saving)* ∑i,‖polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i‖^2 by
      obtain ⟨H,C,hC,hr⟩ := show ∃H : Finset (ℕ×ℕ),∃C : ℝ,0<C ∧ ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀{ι : Type}[Fintype ι],∀(G : ι→𝓢(ℝ,ℂ))(χ ψ : ι→Character)(P : ι→ℂ)(omega : ι→ℝ) (Wshort : ℝ→ℂ)(c d M along bshort D E Rcap : ℝ), 0≤d → Function.support Wshort⊆Set.Icc c d → ContDiff ℝ ∞ Wshort → (∀i,(ψ i).modulus.absNorm*(OAI.SevenEighths.CenteredMomentNaturalPrimitive.redundantIdeal (χ i).modulus (ψ i).modulus).absNorm≤(χ i).modulus.absNorm) → (∀i,((χ i).modulus.absNorm:ℝ)≤Cscale*Z^M) → 0<D → 0≤E → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤D) → 1≤Rcap → (∀i,((χ i).modulus.absNorm:ℝ)≤Rcap) → (∀v : ℝ,∀j k : Fin 2,∀x∈Set.Icc 0 (max 0 (M-along+xi)*Real.log Z), ∑i,‖polynomial (χ i) false (scaleTest (fun z : ℝ=>(annulus z:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)* polynomial (χ i) false (scaleTest Wshort k) (Z^bshort) 0 (omega i)*P i‖^2 ≤E*(1+‖v‖)^(2*J)) → ∑i,‖OAI.SevenEighths.CenteredMomentUniformReflectionApproximation.retainedSchwartz (χ i) (ψ i) (G i) (Z^along) (Z^(xi/4))* polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i‖^2 ≤ C*Rcap^epsilon*D^2*(1+2*(max 0 (M-along+xi)*Real.log Z))*E by
          obtain ⟨H,C,hC,hb⟩ := OAI.SevenEighths.CenteredMomentUniformRetainedEnergy.actual_retained_uniform_energy epsilon hepsilon B J hB
          refine ⟨H,C,hC,?_⟩
          filter_upwards [OAI.SevenEighths.CenteredMomentReflectedChoiceEnergy.eventually_natural_choice_geometry Cscale xi hscale hxi] with Z hZ
          refine ⟨hZ.1,?_⟩
          intro ι _ G χ ψ P omega Wshort c d M along bshort D E Rcap hd hshort hshortsmooth
            hnatural hmod hD hE hGD hRcap hcap henergy
          have hz : 0<Z := by linarith
          have hlog : 0≤Real.log Z := (Real.log_pos hZ.1).le
          have hexp : Real.exp (bshort*Real.log Z)=Z^bshort := by
            rw [Real.rpow_def_of_pos hz,mul_comm]
          have hgeom (i : ι) (u : OAI.SevenEighths.CenteredMomentReflectionWeightedEnergy.Index (OAI.SevenEighths.CenteredMomentRetainedWeightedSource.sourcePrimes (χ i) (ψ i)))
              (hY : 0<OAI.SevenEighths.CenteredMomentRetainedWeightedSource.dualScale (χ i) (ψ i) (Z^along) u.1.1 u.1.2)
              (hu : u.2∈CenteredMomentReflectedTruncation.retainedAnnuli (Z^(xi/4))
                (OAI.SevenEighths.CenteredMomentRetainedWeightedSource.dualScale (χ i) (ψ i) (Z^along) u.1.1 u.1.2) hY) :
              Real.log (dyadicScale u.2*OAI.SevenEighths.CenteredMomentRetainedWeightedSource.dualScale (χ i) (ψ i) (Z^along) u.1.1 u.1.2)∈
                Set.Icc 0 (max 0 (M-along+xi)*Real.log Z) := by
            have hh := hZ.2 (χ i) (ψ i) M along (hnatural i) (hmod i) u hY hu
            exact ⟨hh.2.1,hh.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog)⟩
          have hrad (i : ι) : (Ideal.absNorm (∏Q∈OAI.SevenEighths.CenteredMomentRetainedWeightedSource.sourcePrimes (χ i) (ψ i),Q):ℝ)≤Rcap :=
            (OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.radical_le_original (χ i) (ψ i) (hnatural i)).trans (hcap i)
          have hh := hb G χ ψ P (fun _=>Z^along) (fun _=>Z^(xi/4)) (fun _=>bshort*Real.log Z) omega
            Wshort c d 0 (max 0 (M-along+xi)*Real.log Z) (bshort*Real.log Z) (bshort*Real.log Z)
            D E Rcap (fun _=>Real.rpow_pos_of_pos hz _) hd hshort hshortsmooth
            (mul_nonneg (le_max_left _ _) hlog) le_rfl (fun _=>⟨le_rfl,le_rfl⟩) hgeom
            hD hE hGD hRcap hrad (by
              intro v j k x hx y hy
              simpa only [le_antisymm hy.2 hy.1,hexp] using henergy v j k x hx)
          simpa only [hexp,sub_zero,sub_self,mul_zero,add_zero,mul_one] using hh
      obtain ⟨H',D,hD,ho⟩ := OAI.SevenEighths.CenteredMomentUniformOriginalEnergy.actual_original_energy_to_retained (xi/2) saving L Cscale epsilon
        (by positivity) hscale hepsilon
      refine ⟨H∪H',2*C,D,by positivity,hD,?_⟩
      filter_upwards [hr] with Z hZ
      refine ⟨hZ.1,?_⟩
      intro ι _ G χ P omega Wshort c d M along bshort E S Rcap hχ hd hshort hshortsmooth
        hML hmod hE hS hGS hRcap hcap henergy
      have hz : 0<Z := by linarith
      have hG1 (i:ι):H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤S :=
        (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) (G i)).trans (hGS i)
      have hG2 (i:ι):H'.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤S :=
        (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_right) (G i)).trans (hGS i)
      obtain ⟨ψ,hψ,horiginal⟩ := ho χ hχ
      let Q (i : ι) := polynomial (χ i) false Wshort (Z^bshort) 0 (omega i)*P i
      have hsource (i : ι) : (χ i).modulus.absNorm ≤Cscale*Z^L*Z^along := by
        have hh := (hmod i).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hZ.1.le hML) hscale.le)
        rw [Real.rpow_add hz] at hh
        linarith
      have he := horiginal G _ Q S Z Rcap hS hZ.1.le hRcap
        (fun _=>Real.rpow_pos_of_pos hz _) hG2 hcap hsource
      rw [show xi/2 /2=xi/4 by ring] at he
      dsimp only [Q] at he
      simp only [←mul_assoc] at he
      convert he.trans (add_le_add (mul_le_mul_of_nonneg_left (hZ.2 G χ ψ P omega Wshort c d M along bshort S E Rcap
                hd hshort hshortsmooth (fun i=>(hψ i).2.2) hmod hS hE hG1 hRcap hcap henergy) (by norm_num)) le_rfl) using 1
      ring
  refine ⟨H,C,D,hC,hD,?_⟩
  filter_upwards [h] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro G χ P omega keep Φ K Pbound Wshort c d M along bshort E Src Rcap hK hΦ hP hχ
    hd hshort hshortsmooth hML hmod hE hSrc hGS hRcap hcap henergy
  have hz : 0<Z:=by linarith
  have hshortsum:=single_radial_summable χ P omega Wshort c d (Z^bshort) Pbound hd
    (Real.rpow_pos_of_pos hz _) hshort hP keep Φ K hK
  unfold radialEnergy
  apply Real.tsum_le_of_sum_le (fun z=>by split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl)
  intro rows
  let S:=rows.filter keep
  let weightedP (z : ↥S) : ℂ:=P z*(Real.sqrt ((Φ (‖eisEmbedding z‖^2/K)).re):ℂ)
  have hmem (z : ↥S) : keep _:=(Finset.mem_filter.mp z.property).2
  have hh:=hZ.2 (fun z:↥S=>G z) (fun z:↥S=>χ z) weightedP (fun z=>omega z)
    Wshort c d M along bshort E Src Rcap (fun z=>hχ z (hmem z)) hd hshort hshortsmooth
    hML (fun z=>hmod z (hmem z)) hE hSrc (fun z=>hGS z (hmem z)) hRcap
    (fun z=>hcap z (hmem z)) ?_
  · simp only [weightedP,←mul_assoc] at hh
    rw [finite_weighted rows keep (fun z=>polynomial (χ z) false (G z) (Z^along) 0 0*polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) Φ K hΦ,
      finite_weighted rows keep (fun z=>polynomial (χ z) false Wshort (Z^bshort) 0 (omega z)*P z) Φ K hΦ] at hh
    apply hh.trans
    apply add_le_add
    · linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hshortsum.sum_le_tsum rows (fun z _=>by split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl)
  · intro v j k x hx
    simp only [weightedP,←mul_assoc]
    rw [finite_weighted rows keep (fun z=>polynomial (χ z) false (scaleTest (fun y=>(annulus y)) j) (Real.exp x) 0 (-2*Real.pi*v)*polynomial (χ z) false (scaleTest Wshort k) (Z^bshort) 0 (omega z)*P z) Φ K hΦ]
    exact ((pair_radial_summable χ P (fun _=>-2*Real.pi*v) omega
          (scaleTest (fun y=>(annulus y)) j) (scaleTest Wshort k)
          (1/4) 1 c d (Real.exp x) (Z^bshort) Pbound (by norm_num) hd
          (Real.exp_pos _) (Real.rpow_pos_of_pos hz _)
          (scaleTest_support _ _ _ CenteredMomentOneReflectionScaleEnergy.annulus_complex_support j)
          (scaleTest_support _ _ _ hshort k) hP keep Φ K hK).sum_le_tsum rows (fun z _=>by split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl)).trans
      (henergy v j k x hx)
