module

public import OAI.NumberTheory.DirichletL.Energy.ZeroReflectionSupport
public import OAI.NumberTheory.DirichletL.Moments.UniformOriginalEnergy
public import OAI.NumberTheory.DirichletL.Energy.ReferenceHomogeneous
public import OAI.NumberTheory.DirichletL.Moments.OriginalReflectionErrorMass

public section

namespace OAI

open Filter

open scoped Classical SchwartzMap

namespace SevenEighths.CenteredMomentEnergyZeroRetainedError

open HeckeFamily HeckeDyadic ConcreteTraceCRT CenteredMomentNaturalPrimitive CenteredMomentUniformReflectionApproximation CenteredMomentEnergyZeroReflectionSupport CenteredMomentOriginalRadialComparison CenteredMomentRadialPolynomialEnergy CenteredMomentEnergyState CenteredMomentEnergyReferenceState CenteredMomentAllocatedNaturalRadial CenteredMomentNaturalRowSource CenteredMomentFiniteProfileExceptional CenteredMomentLattice CenteredMomentEnergyReferenceReflection

theorem radial_original_error (xi saving Cscale epsilon : ℝ)
    (hxi : 0<xi)(hscale : 0<Cscale)(hepsilon : 0<epsilon) :
    ∃H : Finset (ℕ×ℕ),∃C Z₀ : ℝ,0<C ∧ 1<Z₀ ∧
      ∀(G:O→𝓢(ℝ,ℂ))(χ:O→Character)(P:O→ℂ)(omega:O→ℝ)
        (keep:O→Prop)(Φ:𝓢(ℝ,ℂ))(K Pbound:ℝ)(Wshort:ℝ→ℂ)
        (c d Z M along Xshort Src Rcap:ℝ),
      Z₀≤Z → 0<K → (∀z,0≤(Φ (‖eisEmbedding z‖^2/K)).re) →
      (∀z,‖P z‖≤Pbound) → (∀z,keep z → (χ z).residue≠1) →
      0≤d → Function.support Wshort⊆Set.Icc c d → 0<Xshort →
      M+xi<along → 0<Src → 1≤Rcap →
      (∀z,keep z → H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G z)≤Src) →
      (∀z,keep z → ((χ z).modulus.absNorm:ℝ)≤Cscale*Z^M) →
      (∀z,keep z → ((χ z).modulus.absNorm:ℝ)≤Rcap) →
      radialEnergy (fun z=>polynomial (χ z) false (G z) (Z^along) 0 0*
        polynomial (χ z) false Wshort Xshort 0 (omega z)*P z) keep Φ K≤
        C*Rcap^(2*epsilon)*Src^2*Z^(-2*saving)*
          radialEnergy (fun z=>polynomial (χ z) false Wshort Xshort 0 (omega z)*P z) keep Φ K := by
  obtain ⟨H,C,Z₀,hC,hZ₀,hfinite⟩:=show ∃H : Finset (ℕ×ℕ),∃C Z₀ : ℝ,0<C ∧ 1<Z₀ ∧ ∀{ι : Type}[Fintype ι],∀χ : ι→Character,(∀i,(χ i).residue≠1) → ∃ψ : ι→Character, (∀i,FiniteFourier.IsPrimitiveOnIdeals (ψ i).residue ∧ (ψ i).residue≠1 ∧ (ψ i).modulus.absNorm*(redundantIdeal (χ i).modulus (ψ i).modulus).absNorm≤(χ i).modulus.absNorm) ∧ ∀(G : ι→𝓢(ℝ,ℂ))(P : ι→ℂ)(Z M along Src Rcap : ℝ),Z₀≤Z → M+xi<along → 0<Src → 1≤Rcap → (∀i,H.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G i)≤Src) → (∀i,((χ i).modulus.absNorm:ℝ)≤Cscale*Z^M) → (∀i,((χ i).modulus.absNorm:ℝ)≤Rcap) → (∀i,retainedSchwartz (χ i) (ψ i) (G i) (Z^along) (Z^(xi/4))=0) ∧ ∑i,‖polynomial (χ i) false (G i) (Z^along) 0 0*P i‖^2 ≤ C*Rcap^(2*epsilon)*Src^2*Z^(-2*saving)* ∑i,‖P i‖^2 by
      obtain ⟨H,C,hC,happrox⟩:=CenteredMomentUniformOriginalEnergy.actual_original_energy_to_retained
        (xi/2) saving 0 Cscale epsilon (by positivity) hscale hepsilon
      obtain ⟨Z₁,hZ₁⟩:=eventually_atTop.mp (show ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀(χ ψ : Character)(M a : ℝ), ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm → (χ.modulus.absNorm:ℝ)≤Cscale*Z^M → M+xi<a → (∀(D : Finset (Ideal O))(_hD : D∈(redundantSet χ.modulus ψ.modulus).powerset) (H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus)) (hY : 0<naturalDualScale χ ψ (Z^a) D H), OAI.SevenEighths.CenteredMomentReflectedTruncation.retainedAnnuli (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H) hY=∅) ∧ (∀(D : Finset (Ideal O)),D∈(redundantSet χ.modulus ψ.modulus).powerset → ∀(H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus))(η : Character)(F : ℝ→ℂ), OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn η F (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H)=0) ∧ (∀(W : ℝ→ℂ)(t : ℝ),OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.retainedOriginal χ ψ W (Z^a) (Z^(xi/4)) t=0) ∧ ∀G : 𝓢(ℝ,ℂ),retainedSchwartz χ ψ G (Z^a) (Z^(xi/4))=0 by
          filter_upwards [show ∀ᶠ Z : ℝ in atTop,1<Z ∧ ∀(χ ψ : Character)(M a : ℝ), ψ.modulus.absNorm*(redundantIdeal χ.modulus ψ.modulus).absNorm≤χ.modulus.absNorm → (χ.modulus.absNorm:ℝ)≤Cscale*Z^M → ∀(D : Finset (Ideal O))(_hD : D∈(redundantSet χ.modulus ψ.modulus).powerset) (H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus)) (hY : 0<naturalDualScale χ ψ (Z^a) D H)(n : ℤ), n∈OAI.SevenEighths.CenteredMomentReflectedTruncation.retainedAnnuli (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H) hY → 0≤M-a+xi by
              filter_upwards [OAI.SevenEighths.CenteredMomentReflectedChoiceEnergy.eventually_natural_choice_geometry Cscale xi hscale hxi] with Z hZ
              refine ⟨hZ.1,?_⟩
              intro χ ψ M a hcap hmod D hD H hY n hn
              nlinarith [hZ.2 χ ψ M a hcap hmod ((⟨D,hD⟩,H),n) hY hn, Real.log_pos hZ.1]] with Z hZ
          refine ⟨hZ.1,?_⟩
          intro χ ψ M a hcap hmod hfar
          have hempty (D : Finset (Ideal O)) (hD : D∈(redundantSet χ.modulus ψ.modulus).powerset)
              (H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus))
              (hY : 0<naturalDualScale χ ψ (Z^a) D H) :
              OAI.SevenEighths.CenteredMomentReflectedTruncation.retainedAnnuli (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H) hY=∅ := by
            grind
          have hcol (D : Finset (Ideal O)) (hD : D∈(redundantSet χ.modulus ψ.modulus).powerset)
              (H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus)) (η : Character)(F : ℝ→ℂ) :
              OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn η F (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H)=0 := by
            have hy := naturalDualScale_pos χ ψ (Z^a) (Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _) D hD H
            rw [OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn,dite_eq_left hy,hempty D hD H hy]
            simp
          refine ⟨hempty,hcol,?_,?_⟩
          · intro W t
            unfold OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.retainedOriginal
            apply Finset.sum_eq_zero
            intro D hD
            change ∑'H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus),
              OAI.SevenEighths.CenteredMomentReflectionMass.coefficient ψ ψ.inverse (redundantSet χ.modulus ψ.modulus) D H*
              OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn χ.inverse
                (OAI.EisensteinSchwartzPoisson.paperRadialFourier (CompletedHeight.normTwistedSource W t)) (Z^(xi/4))
                (naturalDualScale χ ψ (Z^a) D H) =0
            rw [show (fun H=> OAI.SevenEighths.CenteredMomentReflectionMass.coefficient ψ ψ.inverse (redundantSet χ.modulus ψ.modulus) D H* OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn χ.inverse (OAI.EisensteinSchwartzPoisson.paperRadialFourier (CompletedHeight.normTwistedSource W t)) (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H))=fun _=>0 by grind,tsum_zero]
          · intro G
            unfold retainedSchwartz
            apply Finset.sum_eq_zero
            intro D hD
            change ∑'H : OAI.SevenEighths.CenteredMomentReflectionDeletion.SmoothIdeal (redundantSet χ.modulus ψ.modulus),
              OAI.SevenEighths.CenteredMomentReflectionMass.coefficient ψ ψ.inverse (redundantSet χ.modulus ψ.modulus) D H*
              OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn χ.inverse (OAI.EisensteinSchwartzPoisson.paperRadialFourier G) (Z^(xi/4))
                (naturalDualScale χ ψ (Z^a) D H) =0
            rw [show (fun H=> OAI.SevenEighths.CenteredMomentReflectionMass.coefficient ψ ψ.inverse (redundantSet χ.modulus ψ.modulus) D H* OAI.SevenEighths.CenteredMomentOriginalReflectionApproximation.finiteAnnularColumn χ.inverse (OAI.EisensteinSchwartzPoisson.paperRadialFourier G) (Z^(xi/4)) (naturalDualScale χ ψ (Z^a) D H))=fun _=>0 by grind,tsum_zero])
      refine ⟨H,C,max 2 Z₁,hC,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
      intro ι _ χ hχ
      obtain ⟨ψ,hψ,henergy⟩:=happrox χ hχ
      refine ⟨ψ,hψ,?_⟩
      intro G P Z M along Src Rcap hZ₀ hfar hSrc hR hGS hmod hcap
      have hZ:=hZ₁ Z ((le_max_right _ _).trans hZ₀)
      have hzero(i:ι):retainedSchwartz (χ i) (ψ i) (G i) (Z^along) (Z^(xi/4))=0:=
        (hZ.2 (χ i) (ψ i) M along (hψ i).2.2 (hmod i) hfar).2.2.2 (G i)
      have hsource(i:ι): (χ i).modulus.absNorm ≤Cscale*Z^(0:ℝ)*Z^along:=by
        simp only [Real.rpow_zero,mul_one]
        exact (hmod i).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hZ.1.le (by linarith)) hscale.le)
      have hh:=henergy G _ P Src Z Rcap hSrc hZ.1.le hR
        (fun _=>Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _) hGS hcap hsource
      rw [show xi/2 /2=xi/4 by ring] at hh
      simp only [hzero,zero_mul,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,
        mul_zero,zero_add] at hh
      exact ⟨hzero,hh⟩
  refine ⟨H,C,Z₀,hC,hZ₀,?_⟩
  intro G χ P omega keep Φ K Pbound Wshort c d Z M along Xshort Src Rcap
    hZ hK hΦ hP hχ hd hshort hXshort hfar hSrc hR hGS hmod hcap
  have hz:0<Z:=by linarith
  have hshortsum:=single_radial_summable χ P omega Wshort c d Xshort Pbound hd hXshort
    hshort hP keep Φ K hK
  unfold radialEnergy
  apply Real.tsum_le_of_sum_le (fun z=>by split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl)
  intro rows
  let S:=rows.filter keep
  have hmem(z:↥S):keep (z:O):=(Finset.mem_filter.mp z.property).2
  obtain ⟨ψ,hψ,hf⟩:=hfinite (fun z:↥S=>χ z) (fun z=>hχ z (hmem z))
  let Q(z:↥S):ℂ:=
    polynomial (χ z) false Wshort Xshort 0 (omega z)*P z *
      Real.sqrt ((Φ (‖eisEmbedding z‖^2/K)).re)
  have hh:=(hf _ Q Z M along Src Rcap hZ hfar hSrc hR
    (fun z=>hGS z (hmem z)) (fun z=>hmod z (hmem z)) (fun z=>hcap z (hmem z))).2
  simp only [Q,←mul_assoc] at hh
  rw [finite_weighted rows keep
      (fun z=>polynomial (χ z) false (G z) (Z^along) 0 0*
        polynomial (χ z) false Wshort Xshort 0 (omega z)*P z) Φ K hΦ,
    finite_weighted rows keep
      (fun z=>polynomial (χ z) false Wshort Xshort 0 (omega z)*P z) Φ K hΦ] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (hshortsum.sum_le_tsum rows (fun z _=>by split_ifs;exact mul_nonneg (sq_nonneg _) (hΦ z);exact le_rfl))
    (by positivity))

theorem natural_original_error_mass (a b bΦ epsilon xi saving:ℝ)
    (ha:0<a)(hb:0≤b)(hbΦ:0<bΦ)(hepsilon:0<epsilon)(hxi:0<xi):
    ∃n:ℕ,∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧
      ∀ᶠ Z:ℝ in atTop,1<Z ∧
      ∀(Bmask:ℝ)(state:NaturalState Z Bmask bΦ)(Wlong Wshort:𝓢(ℝ,ℂ)),
      Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b →
      Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b →
      ∀(t omega along Xshort:ℝ),0<Xshort → state.width+xi<along →
      radialEnergy (fun z=>polynomial (naturalCharacter state.character z) false Wlong
          (Z^along) 0 t*polynomial (naturalCharacter state.character z) false Wshort Xshort 0 omega)
        state.radial.keep state.radial.profile state.radial.scale≤
      C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^state.width) ^(2*epsilon)*
        S.sup (schwartzSeminormFamily ℝ ℝ ℂ) Wlong ^2*
        (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) Wshort ^2*(1+‖t‖)^(2*n)*Z^(-2*saving)*
        QuadraticInitialBound.diagonalControl state.radial.profile*max 1 state.radial.scale*Xshort:=by
  obtain ⟨n,S,C,hC,h⟩:=show ∃n:ℕ,∃S:Finset (ℕ×ℕ),∃C:ℝ,0<C ∧ ∀ᶠ Z:ℝ in atTop,1<Z ∧ ∀(Bmask:ℝ)(state:NaturalState Z Bmask bΦ)(Wlong Wshort:𝓢(ℝ,ℂ)), Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b → Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b → ∀(t omega along Xshort:ℝ),0<Xshort → state.width+xi<along → radialEnergy (fun z=>polynomial (naturalCharacter state.character z) false Wlong (Z^along) 0 t*polynomial (naturalCharacter state.character z) false Wshort Xshort 0 omega) (effectiveState state).radial.keep state.radial.profile state.radial.scale≤ C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^state.width) ^(2*epsilon)* S.sup (schwartzSeminormFamily ℝ ℝ ℂ) Wlong ^2*(1+‖t‖)^(2*n)*Z^(-2*saving)* radialEnergy (fun z=>polynomial (naturalCharacter state.character z) false Wshort Xshort 0 omega) (effectiveState state).radial.keep state.radial.profile state.radial.scale by
      obtain ⟨H,C,Z₀,hC,hZ₀,hr⟩:=radial_original_error xi saving
        _ epsilon hxi (mul_pos conductorFactor_pos hbΦ) hepsilon
      obtain ⟨n,T,Ct,hCt,hprofile⟩:=normPowerProfile_source_control a b ha H
      let S:=T∪{(0,0)}
      refine ⟨n,S,C*Ct^2,by positivity,?_⟩
      filter_upwards [eventually_ge_atTop Z₀] with Z hZ
      have hz := hZ₀.trans_le hZ
      refine ⟨hz,?_⟩
      intro Bmask state Wlong Wshort hsLong hsShort t omega along Xshort hXshort hfar
      by_cases hzero:sourceControl S Wlong=0
      · have hw:=sourceControl_zero S (by simp [S]) Wlong hzero
        subst Wlong
        simp [polynomial,summand,radialEnergy]
      let G:=normPowerProfile Wlong a b ha hsLong (Wlong.smooth ⊤) t
      let Src:=Ct* S.sup (schwartzSeminormFamily ℝ ℝ ℂ) Wlong *(1+‖t‖)^n
      have hh:=hr _ (naturalCharacter state.character) (fun _=>1) (fun _=>omega)
        _ state.radial.profile state.radial.scale 1
        Wshort a b Z state.width along Xshort Src
        _ hZ state.radial.scale_pos
        state.radial.nonneg (fun _=>by simp) (effective_character_nonprincipal state)
        hb hsShort hXshort hfar (by positivity) (le_max_left _ _) (fun _ _=>(hprofile Wlong hsLong t).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Seminorm.le_def.mp (Finset.sup_mono Finset.subset_union_left) Wlong) hCt.le) (by positivity)))
        (effective_character_cap state hbΦ.le)
        (fun z hz=>(effective_character_cap state hbΦ.le z hz).trans (le_max_right _ _))
      simp only [show G=normPowerProfile Wlong a b ha hsLong (Wlong.smooth ⊤) t from rfl,CenteredMomentNaturalMaskedFloor.twist_polynomial _ Wlong a b ha hsLong t,mul_one] at hh
      apply hh.trans_eq
      rw [show (1+‖t‖)^(2*n)=((1+‖t‖)^n)^2 by ring]
      ring
  refine ⟨n,S,C*(128*max 1 b)^2,by positivity,?_⟩
  filter_upwards [h] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Bmask state Wlong Wshort hsLong hsShort t omega along Xshort hXshort hfar
  have hh:=hZ.2 Bmask state Wlong Wshort hsLong hsShort t omega along Xshort hXshort hfar
  have he(f:O→ℂ):radialEnergy f (effectiveState state).radial.keep
      state.radial.profile state.radial.scale=
      radialEnergy f state.radial.keep state.radial.profile state.radial.scale:=
    radialEnergy_effective state.radial f
  rw [he,he] at hh
  have hm:=show radialEnergy (fun z=>polynomial ((naturalCharacter state.character) z) false Wshort Xshort 0 ((fun _=>omega) z)) state.radial.keep state.radial.profile state.radial.scale≤ (128*max 1 b)^2* (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) Wshort ^2* QuadraticInitialBound.diagonalControl state.radial.profile*max 1 state.radial.scale*Xshort by
      have hK := state.radial.scale_pos
      let A:=((schwartzSeminormFamily ℝ ℝ ℂ (0,0)) Wshort)
      let V:=(128*max 1 b*A)^2*Xshort
      have hV:0≤V:=by positivity
      have hp(z:O):‖polynomial ((naturalCharacter state.character) z) false Wshort Xshort 0 ((fun _=>omega) z)‖^2≤V:=by
        have hh:=pow_le_pow_left₀ (norm_nonneg _)
          (CenteredMomentOriginalReflectionErrorMass.plain_polynomial_bound ((naturalCharacter state.character) z) Wshort b A Xshort ((fun _=>omega) z)
            (apply_nonneg _ _) hXshort (SchwartzMap.norm_le_seminorm ℝ Wshort) (fun y hy=>(hsShort hy).2)) 2
        simpa only [mul_pow,Real.sq_sqrt hXshort.le,V] using hh
      have hsum:=single_radial_summable (naturalCharacter state.character) (fun _=>1) (fun _=>omega) Wshort a b Xshort 1 hb hXshort hsShort
        (fun _=>by simp) state.radial.keep state.radial.profile state.radial.scale hK
      simp only [mul_one] at hsum
      apply ((show radialEnergy (fun z=>polynomial ((naturalCharacter state.character) z) false Wshort Xshort 0 ((fun _=>omega) z)) state.radial.keep state.radial.profile state.radial.scale≤ (∑'z:O,‖state.radial.profile _‖)*V by
          rw [←tsum_mul_right]
          apply hsum.tsum_le_tsum _ ((CenteredMomentAbsoluteEnergy.radial_norm_summable state.radial.profile state.radial.scale hK).mul_right V)
          intro z
          split_ifs
          · exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _)).trans
              ((mul_le_mul_of_nonneg_right (hp z) (norm_nonneg _)).trans_eq (mul_comm _ _))
          positivity).trans (mul_le_mul_of_nonneg_right
        (CenteredMomentAbsoluteEnergy.radial_weight_lattice_bound_all state.radial.profile state.radial.scale hK) hV)).trans_eq
      ring
  have hz:0<Z:=zero_lt_one.trans hZ.1
  apply (hh.trans (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
  ring
