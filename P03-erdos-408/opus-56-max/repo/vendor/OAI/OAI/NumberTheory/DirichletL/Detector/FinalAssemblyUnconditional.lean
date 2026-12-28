module

public import OAI.NumberTheory.DirichletL.Energy.CertifiedExistence
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblyCertifiedBands
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainSlotProfile

public section

namespace OAI

open scoped ComplexConjugate

namespace SevenEighths.ProbeFinalAssemblyUnconditional

open ProbeFinalAssemblyCertifiedBands CenteredMomentEnergyCertifiedExistence CenteredMomentDetectorPlainMomentParameters

theorem detector_certified_bands:DetectorCertifiedBands:=by
  intro hβ D _hfine F bΦ hbΦ
  have hp:=fixed_parameters D
  apply terminal_certificate (α:=Fin D.N) F.modulus ⊤ le_top
    (fun x=>conj (F.W x)) 1 2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2
      (kappaPlain D) (stageError D)
  · norm_num
  · intro x hx
    exact F.complex_support (by simpa using hx)
  · exact Complex.conjCLE.contDiff.comp (F.W.smooth ⊤)
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact hbΦ
  · norm_num
  · norm_num
  · exact hp.2.2.2.2.1.le
  · exact hp.2.2.1
  · linarith
  · unfold kappaPlain
    linarith

theorem dirichlet_nonzero (q:ℕ)(hq:q≠0)(χ:DirichletCharacter ℂ q)(s:ℂ)
    (hs:(7/8:ℝ)<s.re)(hexc:¬(χ=1 ∧ s=1)):
    letI:NeZero q:=⟨hq⟩
    DirichletCharacter.LFunction χ s≠0:=
  OAI.SevenEighths.ProbeFinalAssembly.dirichlet_of_chosen_moments (by
        intro hβ
        obtain ⟨mesh,hmesh,hmom⟩:=(show OAI.SevenEighths.ProbeFinalAssembly.FineMomentInput by
            intro hβ
            let Δ:=HeckeZeroSupremum.beta-7/8
            have hΔ:0<Δ:=by positivity
            refine ⟨detectorMesh Δ,fun t ht=>detectorMesh_pos hΔ ht,?_⟩
            intro D hfine F counts
            obtain ⟨hp,hz⟩:=show OAI.SevenEighths.ProbeDetectorPlainMarkedFineField.PositiveFineSourceInput F (detectorMesh (OAI.SevenEighths.HeckeZeroSupremum.beta - 7 / 8) D.t) ∧ ∃degree:ℕ,∃control:Finset (ℕ×ℕ),∀η₀:OAI.SevenEighths.HeckeFamily.Character,∃A:ℝ,0<A ∧ ∀ᶠU:ℝ in Filter.atTop, OAI.SevenEighths.CenteredMomentEnergyBands.ZeroAt (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.internalQ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal F) η₀) (1/4) (9/4) OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper 0 1 2 (D.t/4) U degree control A by
                have hp:=fixed_parameters D
                have ht (bΦ:ℝ)(hbΦ:0<bΦ):=
                  OAI.SevenEighths.CenteredMomentEnergyCappedWidthInduction.certified_terminal F.modulus ⊤ le_top (fun x=>conj (F.W x))
                    2 (1/4) (9/4) bΦ 0 1 (33/50) (33/50) 2 (kappaPlain D) (stageError D)
                    (by norm_num) (by norm_num) hp.2.2.2.2.2.le hp.2.2.1 ((detector_certified_bands hβ D hfine F) bΦ hbΦ)
                have hactual (bΦ:ℝ)(hbΦ:0<bΦ):
                    ∃degree:ℕ,∃control:Finset (ℕ×ℕ),∀η₀:OAI.SevenEighths.HeckeFamily.Character,
                    ∃Czero Cpositive:ℝ,0<Czero ∧ 0<Cpositive ∧ ∀ᶠU:ℝ in Filter.atTop,
                    OAI.SevenEighths.CenteredMomentEnergyBands.ZeroAt (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.internalQ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal F) η₀) (1/4) (9/4) bΦ 0 1 2
                      (stageError D) U degree control Czero ∧
                    OAI.SevenEighths.CenteredMomentEnergyBands.PositiveAt (α:=Fin D.N) F.modulus ⊤ le_top (fun x=>conj (F.W x))
                      2 (1/4) (9/4) bΦ 0 1 (detectorMesh (OAI.SevenEighths.HeckeZeroSupremum.beta - 7 / 8) D.t) (33/50) (33/50) 2
                      (stageError D) (kappaPlain D) U η₀ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal F) degree control Cpositive:=by
                  obtain ⟨degree,control,hbound⟩:=ht bΦ hbΦ
                  refine ⟨degree,control,?_⟩
                  intro η₀
                  obtain ⟨Cz,Cp,hCz,hCp,hbound⟩:=hbound η₀ _
                    (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal_le_modulus F) (OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.source_fixed_gates F η₀).1
                    (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.internalQ_ne_top _ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal_ne_top F) η₀) (OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.source_fixed_gates F η₀).2.2.2
                  exact ⟨Cz,Cp,hCz,hCp,hbound.mono (fun U detector_certified_bands=>⟨detector_certified_bands.2.1,detector_certified_bands.2.2⟩)⟩
                constructor
                · intro bΦ hbΦ
                  obtain ⟨degree,control,detector_certified_bands⟩:=hactual bΦ hbΦ
                  refine ⟨degree,control,?_⟩
                  intro η₀
                  obtain ⟨Cz,Cp,hCz,hCp,detector_certified_bands⟩:=detector_certified_bands η₀
                  exact ⟨Cp,hCp,detector_certified_bands.mono (fun U detector_certified_bands=>detector_certified_bands.2)⟩
                · obtain ⟨degree,control,detector_certified_bands⟩:=hactual OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper_spec.1
                  refine ⟨degree,control,?_⟩
                  intro η₀
                  obtain ⟨Cz,Cp,hCz,hCp,detector_certified_bands⟩:=detector_certified_bands η₀
                  exact ⟨Cz,hCz,detector_certified_bands.mono (fun U detector_certified_bands=>detector_certified_bands.1)⟩
            obtain ⟨Ji,hi⟩:=ProbeDetectorInverseFields.source_batch_inverse_fields F.modulus ⊤ le_top F counts
            obtain ⟨Jm,hm⟩:=OAI.SevenEighths.ProbeDetectorPlainMarkedFineField.source_batch_plain_marked_fine F (OAI.SevenEighths.ProbeFinalAssemblyCertifiedBands.detectorMesh Δ D.t) (detectorMesh_pos hΔ D.t_pos) hfine hp
            obtain ⟨Ju,hu⟩:=show ∃Jheight:ℕ,∀η:OAI.SevenEighths.HeckeFamily.Character,∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in Filter.atTop,1<Z ∧ ∀rows:Finset OAI.SevenEighths.HeckeInverseAmplification.FreeRow, (∀u∈rows,Z^(1/100:ℝ)≤OAI.SevenEighths.ProbeHighRowFamily.rowNorm u)→ ∀d:ℝ,(1/200:ℝ)≤d→∀(a tstar T heightAllowance:ℝ)(i:ℕ) (B:OAI.SevenEighths.HeckeDetectorBatch.Batch F.modulus ⊤ (Sum Bool (RayQuotient.Characters F.modulus ⊤)) (Fin D.N) (Z^d) a D.ε tstar T heightAllowance i),B.rows⊆rows→ B.data=OAI.SevenEighths.ProbeHighRowFamily.sourceMomentData F.modulus ⊤ le_top F.S F.exclusions.prime η→ B.profile=(fun _ x=>(F.w x:ℂ))→B.widths=(fun s=>D.ell s/d)→ ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty, ∀height:ℝ,0≤height→∀j k:ℕ,j+k≤2→ ∀σ∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height, let F:=B.fiber bin label left right hne; let value:=∑u∈F.rows,‖OAI.SevenEighths.HeckeDyadic.polynomial (F.family u F.label) false ((OAI.SevenEighths.HeckeDetectorRowwisePolynomial.logProfile^[j]) OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular) ((Z^d)^F.m) σ t*OAI.SevenEighths.HeckeDyadic.polynomial (F.family u F.label) false ((OAI.SevenEighths.HeckeDetectorRowwisePolynomial.logProfile^[k]) OAI.SevenEighths.HeckeDetectorDyadicProfiles.positiveAnnular) ((Z^d)^F.m) σ t‖^2; value≤C*(1+height)^Jheight*(Z^d)^(max 1 (2*F.m)+D.t) ∧ value≤C*(1+height)^Jheight*max (Z^d) (((Z^d)^F.m)^2)*(Z^d)^D.t by
                obtain ⟨degree,control,hz⟩:=hz
                obtain ⟨Jheight,Cp,hCp,hprofiles⟩:=OAI.SevenEighths.CenteredMomentDetectorPlainProfileControl.paired_control control
                refine ⟨Jheight,?_⟩
                intro η
                let :Fintype (Sum Bool (RayQuotient.Characters F.modulus ⊤)):=Fintype.ofFinite _
                let η₀:=fun label=>OAI.SevenEighths.CenteredMomentDetectorDictionary.sourceMomentBase F.modulus ⊤ le_top F.S F.exclusions.prime η label
                let Q:=fun label=>OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.internalQ (OAI.SevenEighths.CenteredMomentNaturalFixedRaySource.sourceFixedIdeal F) (η₀ label)
                choose A hA hz using fun label=>hz (η₀ label)
                let Amax:ℝ:=1+∑label,A label
                have hsum:0≤∑label,A label:=Finset.sum_nonneg (fun j _=>(hA j).le)
                have hAmax:0<Amax:=by positivity
                have hA_bound (label):A label≤Amax:=by
                  linarith [Finset.single_le_sum (fun j (_:j∈Finset.univ)=>(hA j).le) (Finset.mem_univ label)]
                let C:=Amax*(1+OAI.QuadraticInitialBound.diagonalControl OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant)*Cp
                have hdiag:0≤OAI.QuadraticInitialBound.diagonalControl OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant:=OAI.QuadraticInitialBound.diagonalControl_nonneg _
                have hC:0<C:=by positivity
                have hC_bound (label):A label*OAI.QuadraticInitialBound.diagonalControl OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant*Cp≤C:=by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul (hA_bound label) (by linarith) hdiag hAmax.le) hCp.le
                have hscales:∀ᶠZ:ℝ in Filter.atTop,∀label,∀d:ℝ,(1/200:ℝ)≤d→
                    OAI.SevenEighths.CenteredMomentEnergyBands.ZeroAt (Q label) (1/4) (9/4) OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper 0 1 2 (stageError D)
                      (Z^d) degree control (A label):=by
                  apply Filter.eventually_all.mpr
                  intro label
                  obtain ⟨U₀,hU₀⟩:=Filter.eventually_atTop.mp (hz label)
                  filter_upwards [HeckeDetectorDyadicGeometry.uniform_scale_threshold (1/200) U₀ (by norm_num)]
                    with Z hz
                  intro d hd
                  exact hU₀ (Z^d) (hz d hd)
                refine ⟨C,hC,?_⟩
                filter_upwards [OAI.SevenEighths.CenteredMomentDetectorPlainExceptional.source_batch_plain_retained F η, OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.source_label_modulus_eventually F η (delta D) (fixed_parameters D).1,hscales]
                  with Z hret hmod hscales
                refine ⟨hret.1,?_⟩
                intro rows hrows d hd a tstar T heightAllowance i B hB hdata hprofile hwidth
                  bin label left right hne height hheight j k hjk σ hσ t ht F value
                have hU:1<Z^d:=source_base_gt_one D Z d hret.1 hd
                have hnorm:‖t‖≤height:=by simpa only [Real.norm_eq_abs] using abs_le.mpr ht
                have hp:(OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.detectorProfiles F.reverse j k σ t).control control ^2≤Cp*(1+height)^Jheight:=by
                  apply (hprofiles F.reverse j k hjk σ hσ t).trans
                  gcongr
                have hcompare:value≤OAI.SevenEighths.CenteredMomentDetectorPlainExceptional.retainedSourceEnergy (OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.initialKeep (η₀ label) (Q label))
                    F (η₀ label) ∅ j k σ t OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant:=by
                  simpa only [OAI.SevenEighths.HeckeDetectorRawFiber.Fiber.physicalProduct,Finset.prod_empty,mul_one] using
                    hret.2 rows hrows d (by linarith) a D.ε tstar T heightAllowance i B hB hdata hprofile hwidth
                      bin label left right hne ∅ j k σ t
                have hb:=show OAI.SevenEighths.CenteredMomentDetectorPlainExceptional.retainedSourceEnergy (OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.initialKeep (η₀ label) (Q label)) F (η₀ label) ∅ j k σ t OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant ≤ A label *OAI.QuadraticInitialBound.diagonalControl OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant*(OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.detectorProfiles F.reverse j k σ t).control control ^2* (Z ^ d)^(max 1 (2*F.m)+delta D+stageError D) by
                    have hη := (hmod.2 label d hd)
                    let s:=OAI.SevenEighths.CenteredMomentDetectorPlainUnmarkedState.state F (η₀ label) (Q label) OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper (delta D) hU.le
                      (fixed_parameters D).1.le OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper_spec.2 OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant_nonneg hη
                    have hs:=unmarked_state_admission D F (η₀ label) (Q label) OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper hU
                      OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper_spec.2 OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant_nonneg hη
                    have hscale:1≤(Z ^ d)^F.m ∧ (Z ^ d)^F.m≤ Z ^ d :=by grind
                    have hz:=(hscales label d hd) s rfl hs.2.2.2.2.2.2.2.2.1 (OAI.SevenEighths.CenteredMomentDetectorEnergyInitialState.detectorProfiles F.reverse j k σ t) 0 ((Z ^ d)^F.m) ((Z ^ d)^F.m)
                      (zero_lt_one.trans_le hscale.1) (zero_lt_one.trans_le hscale.1)
                      (by simpa only [Real.rpow_one] using hscale.2)
                      (by simpa only [Real.rpow_one] using hscale.2)
                    rw [OAI.SevenEighths.CenteredMomentDetectorPlainUnmarkedState.actual_source_eq F (η₀ label) (Q label) OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper (delta D) hU.le
                      (fixed_parameters D).1.le OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.radialSupportUpper_spec.2 OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant_nonneg hη j k σ t]
                    simpa only [show s.width=max 1 (2*F.m)+delta D from hs.2.2.2.2.2.2.1,show s.radial.profile=OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant from rfl,norm_zero,add_zero,one_pow,mul_one] using hz
                have hpow:(Z^d)^(max 1 (2*F.m)+delta D+stageError D)≤
                    (Z^d)^(max 1 (2*F.m)+D.t):=
                  Real.rpow_le_rpow_of_exponent_le hU.le (by linarith [(fixed_parameters D).2.2.2.1])
                have hfinal:value≤C*(1+height)^Jheight*(Z^d)^(max 1 (2*F.m)+D.t):=by
                  apply hcompare.trans (hb.trans ?_)
                  calc
                    _≤ A label*OAI.QuadraticInitialBound.diagonalControl OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant*(Cp*(1+height)^Jheight) *
                        (Z^d)^(max 1 (2*F.m)+D.t):=by
                      apply mul_le_mul
                      · exact mul_le_mul_of_nonneg_left hp (mul_nonneg (hA label).le hdiag)
                      · exact hpow
                      · positivity
                      · exact mul_nonneg (mul_nonneg (hA label).le hdiag)
                          (mul_nonneg hCp.le (by positivity))
                    _= A label*OAI.QuadraticInitialBound.diagonalControl OAI.SevenEighths.CenteredMomentDetectorPlainFiberSource.radialMajorant*Cp *(1+height)^Jheight*
                        (Z^d)^(max 1 (2*F.m)+D.t):=by ring
                    _≤_:=mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hC_bound label) (by positivity)) (by positivity)
                refine ⟨hfinal,?_⟩
                simpa only [OAI.SevenEighths.ProbeDetectorPlainUnmarkedField.unmarked_power_eq _ _ _ hU.le,mul_assoc] using hfinal
            refine ⟨(Ji+Jm+Ju:ℕ),by positivity,?_⟩
            intro η
            obtain ⟨Ci,hCi,hi⟩:=hi η
            obtain ⟨Cm,hCm,hm⟩:=hm η
            obtain ⟨Cu,hCu,hu⟩:=hu η
            refine ⟨Ci+Cm+Cu,by positivity,?_⟩
            intro τ hτ hτ1
            filter_upwards [hi,hm,hu] with Z hi hm hu
            have hZ:0<Z:=zero_lt_one.trans hi.1
            let height:ℝ:=Z^(2*τ)
            have hh:0≤height:=Real.rpow_nonneg hZ.le _
            have hbase:1≤1+height:=by linarith
            have hCi':Ci*(1+height)^Ji≤(Ci+Cm+Cu)*(1+height)^(Ji+Jm+Ju):=by
              apply mul_le_mul (by linarith) (pow_le_pow_right₀ hbase (by omega)) (by positivity) (by positivity)
            simp only [Real.rpow_natCast]
            intro rows d a hd hdmax ha hamax hrows i z hz hzim q B hB hdata hreverse hslots hwidth
              hprofile hupper hexternal hslotMesh hbinWidth hfamily bin label left right hne
            have hrows' := fun u hu=>(hrows u hu).2.1
            have hext:∀s,(B.external s).re=17/50:=by intro s;rwa [hexternal]
            have hinv:=hi.2 d hd a D.ε _ _ _ i B hdata hprofile hupper hwidth hext
              bin label left right hne height hh
            have hunmarked:=hu.2 rows hrows' d hd a _ _ _ i B hB hdata hprofile hwidth
              bin label left right hne height hh
            have hU:0≤Z^d:=Real.rpow_nonneg hZ.le _
            constructor
            · intro n hn σ hσ t ht
              exact ⟨OAI.SevenEighths.ProbeFinalAssembly.rawMoment_mono_constant (hinv.1 n hn σ hσ t ht).1 hCi',
                OAI.SevenEighths.ProbeFinalAssembly.rawMoment_mono_constant (hinv.1 n hn σ hσ t ht).2 hCi'⟩
            · intro selected hselected hfirst hsecond n hn σ hσ t ht
              exact (hinv.2 selected hselected hfirst hsecond n hn σ hσ t ht).trans
                (mul_le_mul_of_nonneg_right hCi' (Real.rpow_nonneg hU _))
            · intro selected hselected hcap j k hjk σ hσ t ht
              exact ((hm.2 rows hrows' d hd a _ _ _ i B hB hdata hprofile hwidth
                    (fun s=>by rw [hupper]) hext bin label left right hne height hh (by
                        intro s
                        rwa [hexternal])) selected hselected hcap j k hjk σ hσ t ht).trans
                (mul_le_mul_of_nonneg_right (by apply mul_le_mul (by linarith) (pow_le_pow_right₀ hbase (by omega)) (by positivity) (by positivity)) (Real.rpow_nonneg hU _))
            · intro j k hjk σ hσ t ht
              exact (hunmarked j k hjk σ hσ t ht).1.trans
                (mul_le_mul_of_nonneg_right (by apply mul_le_mul (by linarith) (pow_le_pow_right₀ hbase (by omega)) (by positivity) (by positivity)) (Real.rpow_nonneg hU _))) hβ
        obtain ⟨D,hD⟩:=OAI.SevenEighths.Parameters.exists_high_data_fine (HeckeZeroSupremum.beta-7/8) (by linarith) mesh hmesh
        obtain ⟨F⟩:=OAI.SevenEighths.ProbeFinalAssembly.exists_source_data D
        obtain ⟨counts⟩:=OAI.SevenEighths.ProbeFinalAssembly.exists_count_parameters F.modulus ⊤ le_top F.S F.w F.smooth F.compact
            F.positive_support (fun x=>(F.bounded x).1) F.nonzero 1 2 1 (by norm_num) (by norm_num)
            (by norm_num) F.support (fun x=>(F.bounded x).2) D.t D.t_pos
        exact ⟨D,F,counts,hmom D hD F counts⟩) q hq χ s hs hexc
