module

public import OAI.NumberTheory.DirichletL.Energy.ZeroGrowthBounds

public section

namespace OAI

open Filter

open scoped SchwartzMap

namespace SevenEighths.CenteredMomentEnergyZeroGrowthBounded

open CenteredMomentNaturalRowSource HeckeFamily HeckeDyadic QuadraticInitialBound CenteredMomentEnergyState CenteredMomentEnergyZeroGrowth CenteredMomentEnergyZeroReflectionSupport CenteredMomentEnergyReferenceState CenteredMomentFiniteProfileExceptional CenteredMomentOriginalRadialComparison CenteredMomentAllocatedNaturalRadial

local notation "O"=>HeckeFamily.O

open CenteredMomentEnergyZeroGrowthBounds

theorem live_deleted_bounded (a b bΦ epsilon xi defect saving Lreflect:ℝ)
    (ha:0<a)(hlo:a≤1/4)(hhi:1≤b)(hbΦ:0<bΦ)
    (hepsilon:0<epsilon)(hxi:0<xi)(hdefect:0<defect)
    (B)(hB:2≤B)(S):
    ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧
    ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧
    ∀ᶠZ:ℝ in atTop,1<Z ∧
    ∀(Bmask L Mcap loss:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤K→
    ZeroGrowthAt Q a b bΦ Bmask L Mcap loss Z degree S K→0≤Bmask→
    Mcap+Bmask+defect+xi≤L→Mcap+Bmask+defect≤Lreflect→
    ∀s:NaturalState Z Bmask bΦ,s.fixedModulus=Q→s.width≤Mcap→
    ∀Wlong Wshort:𝓢(ℝ,ℂ),Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b→
    Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b→
    ∀t Xshort Xlong:ℝ,0<Xshort→Xshort≤Xlong→Xshort≤Z^L→1≤b*Xlong→
    ∀Dshort Dlong:Finset (Ideal O),
    Dshort∈(CompletedGauss.primeSupport s.puncture).powerset→
    Dlong∈(CompletedGauss.primeSupport s.puncture).powerset→
    let Ns:ℝ:=(∏P∈Dshort,P).absNorm;
    let Nl:ℝ:=(∏P∈Dlong,P).absNorm;
    let along:=Real.logb Z (Xlong/Nl);
    0≤s.width-along+xi→
    let E:=K*diagonalControl s.radial.profile*Dchild* sourceControl T Wshort ^2*
      (1+|t|)^(2*n)*Z^(s.width+loss+defect+xi)*Nl;
    radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wlong (Xlong/Nl) 0 t*
      polynomial (naturalCharacter s.character z) false Wshort (Xshort/Ns) 0 t)
      (effectiveState s).radial.keep s.radial.profile s.radial.scale≤
      C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^epsilon*
        sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*
        (1+2*(L*Real.log Z))*E+
      D* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*epsilon)*
        sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)*
        (schwartzSeminormFamily ℝ ℝ ℂ (0,0)) Wshort ^2*
          diagonalControl s.radial.profile*max 1 s.radial.scale*Z^L :=by
  obtain ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,href⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃Dchild:ℝ,0<Dchild ∧ ∃nlong:ℕ,∃Slong:Finset (ℕ×ℕ),∃C D:ℝ,0<C ∧ 0<D ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀(Bmask L Mcap loss:ℝ)(Q:Ideal O)(degree:ℕ)(K:ℝ),0≤K→ ZeroGrowthAt Q a b bΦ Bmask L Mcap loss Z degree S K→0≤Bmask→ Mcap+Bmask+defect+xi≤L→Mcap+Bmask+defect≤Lreflect→ ∀s:NaturalState Z Bmask bΦ,s.fixedModulus=Q→s.width≤Mcap→ ∀Wlong Wshort:𝓢(ℝ,ℂ),Function.support (Wlong:ℝ→ℂ)⊆Set.Icc a b→ Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b→ ∀t Xshort Xlong:ℝ,0<Xshort→Xshort≤Xlong→Xshort≤Z^L→1≤b*Xlong→ ∀Dshort Dlong:Finset (Ideal O), Dshort∈(CompletedGauss.primeSupport s.puncture).powerset→ Dlong∈(CompletedGauss.primeSupport s.puncture).powerset→ let Ns:ℝ:=(∏P∈Dshort,P).absNorm; let Nl:ℝ:=(∏P∈Dlong,P).absNorm; let along:=Real.logb Z (Xlong/Nl); 0≤s.width-along+xi→ let E:=K*diagonalControl s.radial.profile*Dchild* sourceControl T Wshort ^2* (1+|t|)^(2*n)*Z^(s.width+loss+defect+xi)*Nl; radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wlong (Xlong/Nl) 0 t* polynomial (naturalCharacter s.character z) false Wshort (Xshort/Ns) 0 t) (effectiveState s).radial.keep s.radial.profile s.radial.scale≤ C* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^epsilon* sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)* (1+2*(max 0 (s.width-along+xi)*Real.log Z))*E+ D* max 1 ((fixedConductorFactor:ℝ)*bΦ*Z^s.width) ^(2*epsilon)* sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving)* radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false Wshort (Xshort/Ns) 0 t) (effectiveState s).radial.keep s.radial.profile s.radial.scale by
      obtain ⟨n,T,Dchild,hDc,hchild⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃D:ℝ,0<D ∧ ∀(bΦ Bmask L Mcap loss Z:ℝ)(Q:Ideal O)(degree:ℕ)(C:ℝ),0≤C→ ZeroGrowthAt Q a b bΦ Bmask L Mcap loss Z degree S C→0≤Bmask→ ∀s:NaturalState Z Bmask bΦ,s.fixedModulus=Q→s.width≤Mcap→ ∀(Wshort:𝓢(ℝ,ℂ)),Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b→ ∀xi epsilon Xshort Xlong:ℝ,0≤xi→0≤epsilon→1<Z→ Real.logb Z (max 1 b)≤epsilon→Mcap+Bmask+epsilon+xi≤L→ 0<Xshort→Xshort≤Xlong→Xshort≤Z^L→1≤b*Xlong→ ∀Dshort Dlong:Finset (Ideal O), Dshort∈(CompletedGauss.primeSupport s.puncture).powerset→ Dlong∈(CompletedGauss.primeSupport s.puncture).powerset→ let Nshort:ℝ:=(∏P∈Dshort,P).absNorm; let Nlong:ℝ:=(∏P∈Dlong,P).absNorm; 0≤s.width-Real.logb Z (Xlong/Nlong)+xi→ ∀(j k:Fin 2)(v t x:ℝ), x∈Set.Icc 0 (max 0 (s.width-Real.logb Z (Xlong/Nlong)+xi)*Real.log Z)→ radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest (fun y:ℝ=>(OAI.SevenEighths.CenteredMomentSectorLocalization.annulus y:ℂ)) j) (Real.exp x) 0 (-2*Real.pi*v)* polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest Wshort k) (Xshort/Nshort) 0 t) (effectiveState s).radial.keep s.radial.profile s.radial.scale≤ C*diagonalControl s.radial.profile*D* sourceControl T Wshort ^2* (1+|t|)^(2*n)*Z^(s.width+loss+epsilon+xi)*Nlong *(1+‖v‖)^(2*n) by
          obtain ⟨n,T,D,hD,hu⟩:=show ∃n:ℕ,∃T:Finset (ℕ×ℕ),∃D:ℝ,0<D ∧ ∀(bΦ Bmask L Mcap ε Z:ℝ)(Q:Ideal O)(degree:ℕ)(C:ℝ),0≤C → ZeroGrowthAt Q a b bΦ Bmask L Mcap ε Z degree S C → 0≤Bmask → ∀(s:NaturalState Z Bmask bΦ),s.fixedModulus=Q → s.width≤Mcap → ∀(Wshort:𝓢(ℝ,ℂ))(_hsW:Function.support (Wshort:ℝ→ℂ)⊆Set.Icc a b) (j k:Fin 2)(v t X₁ X₂:ℝ),0<X₁ → 0<X₂ → X₁≤Z^L → X₂≤Z^L → radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest (fun y:ℝ=>(OAI.SevenEighths.CenteredMomentSectorLocalization.annulus y:ℂ)) j) X₁ 0 (-2*Real.pi*v)* polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest Wshort k) X₂ 0 t) (effectiveState s).radial.keep s.radial.profile s.radial.scale≤ C*diagonalControl s.radial.profile*D* sourceControl T Wshort ^2* (1+|t|)^(2*n)*Z^(max s.width (OAI.SevenEighths.CenteredMomentEnergyBands.length Z X₁+OAI.SevenEighths.CenteredMomentEnergyBands.length Z X₂)+ε) *(1+‖v‖)^(2*n) by
              obtain ⟨n,T,D,hD,hd⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceLowControl.reflected_child_control a b ha hlo hhi S 0
              refine ⟨n,T,D,hD,?_⟩
              intro bΦ Bmask L Mcap ε Z Q degree C hC hlow hB s hQ hs
                Wshort hsW j k v t X₁ X₂ hX₁ hX₂ hc₁ hc₂
              have hb:=hd Wshort hsW j k v t 0 (le_refl 0)
              simp only [add_zero,zero_add,pow_zero,mul_one] at hb
              have hp:0≤C*diagonalControl s.radial.profile:=mul_nonneg hC (by
                unfold diagonalControl
                positivity)
              linarith [show radialEnergy (fun z=>polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest (fun y:ℝ=>(OAI.SevenEighths.CenteredMomentSectorLocalization.annulus y:ℂ)) j) X₁ 0 (-2*Real.pi*v)* polynomial (naturalCharacter s.character z) false (OAI.SevenEighths.CenteredMomentScaleSupremum.scaleTest Wshort k) X₂ 0 t) (effectiveState s).radial.keep s.radial.profile s.radial.scale≤ C*diagonalControl s.radial.profile* (OAI.SevenEighths.CenteredMomentEnergyReferenceChildProfiles.reflectionProfiles ha hlo hhi Wshort hsW j k v t).control S ^2*Z^(max s.width (OAI.SevenEighths.CenteredMomentEnergyBands.length Z X₁+OAI.SevenEighths.CenteredMomentEnergyBands.length Z X₂)+ε) by
                  have hh:=OAI.SevenEighths.CenteredMomentEnergyZeroGrowthChild.independent_from_growth a b bΦ Bmask L Mcap ε Z Q degree S C hlow hB ha s hQ hs
                    (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).profile j) (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice Wshort k)
                    (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice_support _ _ _ (OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).support j)
                    (OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice_support _ _ _ hsW k) (-2*Real.pi*v) t X₁ X₂ hX₁ hX₂ hc₁ hc₂
                  simpa only [OAI.SevenEighths.CenteredMomentEnergyProfiles.derivativeChoice_apply,show ((OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusSeed a b hlo hhi).profile:ℝ→ℂ)= fun y:ℝ=>(OAI.SevenEighths.CenteredMomentSectorLocalization.annulus y:ℂ) from funext OAI.SevenEighths.CenteredMomentEnergyProfiles.annulusTemplate_apply,OAI.SevenEighths.CenteredMomentEnergyReferenceChildProfiles.reflectionProfiles] using hh, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp) (show 0≤Z^(max s.width (OAI.SevenEighths.CenteredMomentEnergyBands.length Z X₁+OAI.SevenEighths.CenteredMomentEnergyBands.length Z X₂)+ε) from (Real.rpow_pos_of_pos (zero_lt_one.trans_le s.base_ge_one) _).le)]
          refine ⟨n,T,D,hD,?_⟩
          intro bΦ Bmask L Mcap loss Z Q degree C hC hgrowth hB s hQ hs Wshort hsW
            xi epsilon Xshort Xlong hxi he hZ hdef hL hshort hlong hshortcap hsupport Dshort Dlong hDs hDl
          dsimp only
          intro hlive j k v t x hx
          obtain ⟨hNs,hNscap⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors.divisor_norm s Dshort hDs
          obtain ⟨hNl,hNlcap⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors.divisor_norm s Dlong hDl
          have hpS:0<((∏P∈Dshort,P).absNorm:ℝ):=zero_lt_one.trans_le hNs
          have hlogN:Real.logb Z ((∏P∈Dlong,P).absNorm)≤Bmask:=
            (Real.logb_le_iff_le_rpow hZ (zero_lt_one.trans_le hNl)).mpr hNlcap
          have hlen:=live_deleted_growth Z b s.width xi Xshort Xlong _ _ hZ (by linarith)
            s.width_nonneg hshort hlong hNs hNl hsupport hlive x hx
          have hn:=OAI.SevenEighths.CenteredMomentEnergyBands.length_nonneg Z (Xshort/ (∏P∈Dshort,P).absNorm) hZ
          have hh:=hu bΦ Bmask L Mcap loss Z Q degree C hC hgrowth hB s hQ hs Wshort hsW
            j k v t _ _
            (Real.exp_pos _) (div_pos hshort hpS) (show Real.exp x≤Z^L from (Real.logb_le_iff_le_rpow hZ (Real.exp_pos _)).mp ((show Real.logb Z (Real.exp x)≤OAI.SevenEighths.CenteredMomentEnergyBands.length Z (Real.exp x) by
                    rw [OAI.SevenEighths.CenteredMomentEnergyReferenceLowBranchGeometry.length_eq_max_log Z _ hZ (Real.exp_pos _)]
                    simp).trans (by linarith))) ((div_le_self hshort.le hNs).trans hshortcap)
          apply hh.trans
          have hbnd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
              have hg:=live_deleted_growth Z b s.width xi Xshort Xlong (↑(Ideal.absNorm (∏ P ∈ Dshort, P))) (↑(Ideal.absNorm (∏ P ∈ Dlong, P)))
                hZ (by linarith) s.width_nonneg hshort hlong hNs hNl hsupport hlive x hx
              have hN:=Real.logb_nonneg hZ hNl
              have hemax:max s.width (OAI.SevenEighths.CenteredMomentEnergyBands.length Z (Real.exp x)+OAI.SevenEighths.CenteredMomentEnergyBands.length Z (Xshort/ ↑(Ideal.absNorm (∏ P ∈ Dshort, P))))≤
                  s.width+Real.logb Z (↑(Ideal.absNorm (∏ P ∈ Dlong, P)))+epsilon+xi:=by grind
              apply (Real.rpow_le_rpow_of_exponent_le hZ.le (show max s.width (OAI.SevenEighths.CenteredMomentEnergyBands.length Z (Real.exp x)+OAI.SevenEighths.CenteredMomentEnergyBands.length Z (Xshort/ ↑(Ideal.absNorm (∏ P ∈ Dshort, P))))+loss≤s.width+Real.logb Z (↑(Ideal.absNorm (∏ P ∈ Dlong, P)))+epsilon+xi+loss by linarith)).trans_eq
              rw [show s.width+Real.logb Z (↑(Ideal.absNorm (∏ P ∈ Dlong, P)))+epsilon+xi+loss=
                Real.logb Z (↑(Ideal.absNorm (∏ P ∈ Dlong, P)))+(s.width+loss+epsilon+xi) by ring,
                Real.rpow_add (zero_lt_one.trans hZ),
                Real.rpow_logb (zero_lt_one.trans hZ) hZ.ne' (zero_lt_one.trans_le hNl)]) (show 0≤C*diagonalControl s.radial.profile*D* sourceControl T Wshort ^2*(1+|t|)^(2*n) by
              have hd:=diagonalControl_nonneg s.radial.profile
              positivity))
            (show 0≤(1+‖v‖)^(2*n) by positivity)
          grind
      obtain ⟨nlong,Slong,C,D,hC,hD,href⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceHomogeneous.natural_reference_reflection_homogeneous
        a b bΦ epsilon xi saving Lreflect ha (by linarith) hbΦ hepsilon hxi B n hB
      refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D,hC,hD,?_⟩
      filter_upwards [href,eventually_endpoint_defect b defect hdefect] with Z hZ hendpoint
      refine ⟨hZ.1,?_⟩
      intro Bmask L Mcap loss Q degree K hK hgrowth hBmask hL hLreflect
        s hQ hs Wlong Wshort hsLong hsShort t Xshort Xlong hshort hlong hshortcap hsupport Dshort Dlong hDs hDl
      dsimp only
      intro hlive
      have hz:=zero_lt_one.trans hZ.1
      obtain ⟨hNs,hNscap⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors.divisor_norm s Dshort hDs
      obtain ⟨hNl,hNlcap⟩:=OAI.SevenEighths.CenteredMomentEnergyReferenceDivisors.divisor_norm s Dlong hDl
      have hpL:=zero_lt_one.trans_le hNl
      have hxl:=hshort.trans_le hlong
      have hlogs:=deleted_short_length Z b Xlong Xlong 1 hZ.1 (by linarith) hxl le_rfl le_rfl hsupport
      simp only [div_one] at hlogs
      have hn:=OAI.SevenEighths.CenteredMomentEnergyBands.length_nonneg Z Xlong hZ.1
      have hlogN:Real.logb Z ((∏P∈Dlong,P).absNorm)≤Bmask:=
        (Real.logb_le_iff_le_rpow hZ.1 hpL).mpr hNlcap
      let E:=K*diagonalControl s.radial.profile*Dchild* sourceControl T Wshort ^2*
          (1+|t|)^(2*n)*Z^(s.width+loss+defect+xi)* (∏P∈Dlong,P).absNorm
      have hh:=hZ.2 Bmask s Wlong Wshort hsLong hsShort (Fin 0) ∅
        (fun _=>∅) (fun _ _=>0) (fun _=>1) t
        (Real.logb Z (Xlong/ (∏P∈Dlong,P).absNorm))
        (Real.logb Z (Xshort/ (∏P∈Dshort,P).absNorm)) E (by
            rw [Real.logb_div hxl.ne' hpL.ne']
            linarith)
      simp only [Finset.prod_empty,mul_one,Real.rpow_logb hz hZ.1.ne' (div_pos hxl hpL),Real.rpow_logb hz hZ.1.ne' (div_pos hshort (zero_lt_one.trans_le hNs))] at hh
      apply hh
      · have hd:=diagonalControl_nonneg s.radial.profile
        positivity
      · intro v j k x hx
        exact hchild bΦ Bmask L Mcap loss Z Q degree K hK hgrowth hBmask s hQ hs Wshort hsShort
          xi defect Xshort Xlong hxi.le hdefect.le hZ.1 hendpoint.2 hL
          hshort hlong hshortcap hsupport Dshort Dlong hDs hDl hlive j k v t x hx
  obtain ⟨Cshort,hCs,hshortmass⟩:=actual_deleted_short_mass b
  refine ⟨n,T,Dchild,hDc,nlong,Slong,C,D*Cshort,hC,mul_pos hD hCs,?_⟩
  filter_upwards [href,eventually_endpoint_defect b defect hdefect] with Z hZ hendpoint
  refine ⟨hZ.1,?_⟩
  intro Bmask L Mcap loss Q degree K hK hgrowth hBmask hL hLreflect
    s hQ hs Wlong Wshort hsLong hsShort t Xshort Xlong hshort hlong hshortcap hsupport Dshort Dlong hDs hDl
  dsimp only
  intro hlive
  have hh:=hZ.2 Bmask L Mcap loss Q degree K hK hgrowth hBmask hL hLreflect
    s hQ hs Wlong Wshort hsLong hsShort t Xshort Xlong hshort hlong hshortcap hsupport Dshort Dlong hDs hDl hlive
  have hL0:0≤L:=by linarith [s.width_nonneg]
  have hw:=actual_window_cap Z b Bmask bΦ Mcap defect xi L Xlong hZ.1 (by linarith)
    (hshort.trans_le hlong) hsupport hendpoint.2 hL hL0 s hs Dlong hDl
  have hlog:0≤Real.log Z:=(Real.log_pos hZ.1).le
  have hwindow:1+2*(max 0 (s.width-Real.logb Z (Xlong/ (∏P∈Dlong,P).absNorm)+xi)*Real.log Z)
      ≤1+2*(L*Real.log Z):=by nlinarith
  have hd:=diagonalControl_nonneg s.radial.profile
  have hN:0≤ (∏P∈Dlong,P).absNorm :=Nat.cast_nonneg _
  have hZ0:0<Z:=zero_lt_one.trans hZ.1
  apply hh.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left hwindow (by positivity)
    · positivity
  · convert mul_le_mul_of_nonneg_left (hshortmass Z Bmask bΦ L s Wshort (fun x hx=>(hsShort hx).2)
              t Xshort hshort hshortcap Dshort hDs)
            (show 0≤D* max 1 (fixedConductorFactor*bΦ*Z^s.width) ^(2*epsilon)*
              sourceControl Slong Wlong ^2*(1+‖t‖)^(2*nlong)*Z^(-2*saving) by positivity) using 1 ; ring
