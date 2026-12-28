module

public import OAI.NumberTheory.DirichletL.ParametersHighDataFine
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainMomentParameters
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainRelativeClass
public import OAI.NumberTheory.DirichletL.Moments.DetectorPlainProfileControl
public import OAI.NumberTheory.DirichletL.Hecke.DetectorDyadicGeometry

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped ComplexConjugate

namespace SevenEighths.ProbeDetectorPlainMarkedFineField

open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeDetectorBatch HeckeDetectorRowwisePolynomial HeckeDetectorDyadicProfiles ProbeHighRowFamily ProbeFinalAssembly QuadraticInitialBound CenteredMomentDetectorDictionary CenteredMomentEnergyBands CenteredMomentDetectorEnergyInitialState CenteredMomentDetectorPlainMarkedState CenteredMomentDetectorPlainMomentParameters CenteredMomentNaturalFixedRaySource CenteredMomentDetectorPlainFiberSource

variable {Δ : ℝ} {D : Parameters.HighData Δ} (S : SourceData D) (mesh : ℝ)

def PositiveFineSourceInput :=
  ∀bΦ,0<bΦ→∃degree,∃seminorms,
    ∀η₀,∃C,0<C ∧ ∀ᶠU:ℝ in atTop,
      PositiveAt (α:=Fin D.N) S.modulus ⊤ le_top (fun x=>conj (S.W x))
        2 (1/4) (9/4) bΦ 0 1 mesh (33/50) (33/50) 2 (stageError D)
        (kappaPlain D) U η₀ (sourceFixedIdeal S) degree seminorms C

theorem source_batch_plain_marked_fine(hmesh:0<mesh)(hfine:∀j,D.ell j≤mesh/200)
    (henergy:PositiveFineSourceInput S mesh):
    ∃J:ℕ,∀η:Character,∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,
    1<Z ∧ ∀rows:Finset FreeRow,(∀u∈rows,Z^(1/100:ℝ)≤rowNorm u)→
    ∀d:ℝ, 1/200 ≤d→∀(a tstar T allowance:ℝ)(i:ℕ)
    (B:Batch S.modulus ⊤ (Sum Bool (RayQuotient.Characters S.modulus ⊤)) (Fin D.N)
      (Z^d) a D.ε tstar T allowance i),B.rows⊆rows→
    B.data=sourceMomentData S.modulus ⊤ le_top S.S S.exclusions.prime η→
    B.profile=(fun _ x=>(S.w x:ℂ))→B.widths=(fun s=>D.ell s/d)→
    (∀s,B.upper s=2)→(∀s,(B.external s).re=17/50)→
    ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty,
    ∀height:ℝ,0≤height→(∀s,|(B.external s).im|≤height)→
    let F:=B.fiber bin label left right hne;
    ∀selected:Finset (Fin D.N),selected⊆F.slots→
      2*F.m+6*(3/4+2*Δ)* ∑s∈selected,F.widths s ≤1→
    ∀j k:ℕ,j+k≤2→∀σ∈Set.Icc 0 1,∀t∈Set.Icc (-height) height,
      ∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular)
        ((Z^d)^F.m) σ t*polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular)
        ((Z^d)^F.m) σ t*F.physicalProduct selected u‖^2 ≤
        C*(1+height)^J *(Z^d)^(1+D.t) :=by
  obtain ⟨bΦ,hbΦ,hsource⟩:=show ∃bΦ:ℝ,0<bΦ ∧ ∀η:Character,∀δ:ℝ,0<δ→ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀rows:Finset FreeRow, (∀u∈rows,Z^(1/100:ℝ)≤rowNorm u)→ ∀d:ℝ,(1/200:ℝ)≤d→∀(a ε tstar T allowance:ℝ)(i:ℕ) (B:Batch S.modulus ⊤ (Sum Bool (RayQuotient.Characters S.modulus ⊤)) (Fin D.N) (Z^d) a ε tstar T allowance i),B.rows⊆rows→ B.data=sourceMomentData S.modulus ⊤ le_top S.S S.exclusions.prime η→ B.profile=(fun _ x=>(S.w x:ℂ))→B.widths=(fun s=>D.ell s/d)→ (∀s,B.upper s=2)→(∀s,(B.external s).re=17/50)→ ∀bin label J K,∀hne:(B.fiberRows bin label J K).Nonempty, ∀selected:Finset (Fin D.N),selected⊆B.slots→ let F:=B.fiber bin label J K hne; 2*F.m+6*(3/4+2*Δ)* ∑s∈selected,F.widths s ≤1→ let η₀:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η label; ∃state:OAI.SevenEighths.CenteredMomentEnergyState.NaturalState (Z^d) 0 bΦ, state.character=η₀ ∧ state.fixedModulus=internalQ (sourceFixedIdeal S) η₀ ∧ state.puncture=1 ∧ state.radial.profile=radialMajorant ∧ state.radial.scale=Z^d ∧ state.radial.keep=initialKeep η₀ (internalQ (sourceFixedIdeal S) η₀) ∧ state.width=1+δ ∧ length (Z^d) ((Z^d)^F.m)+length (Z^d) ((Z^d)^F.m)+ 6*(3/4+2*Δ)* ∑s:selected,F.widths s.val ≤state.width ∧ (∀s:selected,0<F.widths s.val ∧ F.widths s.val≤F.mesh) ∧ ∀j k:ℕ,∀σ t:ℝ, ∑u∈F.rows,‖polynomial (F.family u F.label) false ((logProfile^[j]) positiveAnnular) ((Z^d)^F.m) σ t*polynomial (F.family u F.label) false ((logProfile^[k]) positiveAnnular) ((Z^d)^F.m) σ t*F.physicalProduct selected u‖^2 ≤ OAI.SevenEighths.CenteredMomentInductionEnergy.energy state.character state.mask 1 0 ((detectorProfiles F.reverse j k σ t).profile 0) ((detectorProfiles F.reverse j k σ t).profile 1) (fun s:selected=>CenteredMomentPrimeSlot.primePool S.modulus ⊤ 2 ((Z^d)^ F.widths s.val)) (fun (s:selected) I=>idealCoeff η₀.inverse I* OAI.SevenEighths.HeckePrimeAnnular.annularWeight (fun x=>conj (S.W x)) ((Z^d)^ F.widths s.val) (33/50) (-(F.external s.val).im) I) (fun s:selected=>(Z^d)^ F.widths s.val) ((Z^d)^F.m) ((Z^d)^F.m) state.radial.keep state.radial.profile state.radial.scale by
      obtain ⟨bΦ,hbΦ,hs⟩:=radialMajorant_support_bound
      refine ⟨bΦ,hbΦ,?_⟩
      intro η δ hδ
      filter_upwards [source_label_modulus_eventually S η δ hδ,OAI.SevenEighths.CenteredMomentDetectorPlainExceptional.source_batch_plain_retained S η] with Z hz hr
      refine ⟨hz.1,?_⟩
      intro rows hrows d hd a ε tstar T allowance i B hB hdata hprofile hwidth hupper hreal
        bin label J K hne selected hselected F hcap η₀
      have hdpos:0<d:=by linarith
      have hU := Real.one_lt_rpow hz.1 hdpos
      have hη := hz.2 label d hd
      let state:=initialState η₀ (internalQ (sourceFixedIdeal S) η₀) radialMajorant bΦ
        (Z^d) δ hU.le hδ.le hs radialMajorant_nonneg hη
      refine ⟨state,rfl,rfl,rfl,rfl,rfl,rfl,rfl, show length (Z ^ d) ((Z ^ d)^F.m)+length (Z ^ d) ((Z ^ d)^F.m)+6*(3 / 4 + 2 * Δ)* ∑s:selected,F.widths s.val ≤1+δ by
          rw [plain_length_eq F hU,Finset.sum_coe_sort]
          linarith,?_,?_⟩
      · intro s
        exact ⟨F.widths_pos s.val (hselected s.property),F.widths_mesh s.val (hselected s.property)⟩
      · intro j k σ t
        have he:=retained_eq_initial_energy S F (show ∀s x,F.profile s x=S.W x by
            intro s x
            change B.profile s x=S.W x
            rw [hprofile,S.complex_eq]) hupper η₀ (internalQ (sourceFixedIdeal S) η₀) selected
          (fun s _=>hreal s) radialMajorant bΦ δ hU.le hδ.le hs radialMajorant_nonneg hη j k σ t
        exact (hr.2 rows hrows d hdpos.ne' a ε tstar T allowance i B hB hdata hprofile hwidth
              bin label J K hne selected j k σ t).trans_eq he
  obtain ⟨degree,seminorms,henergy⟩:=henergy bΦ hbΦ
  obtain ⟨J,Cprofile,hCprofile,hprofile⟩:=
    CenteredMomentDetectorPlainProfileControl.source_height_factor seminorms
  refine ⟨J+degree,?_⟩
  intro η
  let data:=sourceMomentBase S.modulus ⊤ le_top S.S S.exclusions.prime η
  choose C hC hbound using fun label=>henergy (data label)
  choose U₀ hU₀ using fun label=>Filter.eventually_atTop.mp (hbound label)
  let Csum:ℝ:=1+∑label,C label
  have hCsum:0<Csum:=by
    have h:=Finset.sum_nonneg (fun label (_:label∈Finset.univ)=>(hC label).le)
    positivity
  have hClabel (label):C label≤Csum:=by
    have h:=Finset.single_le_sum (fun label (_:label∈Finset.univ)=>(hC label).le)
      (Finset.mem_univ label)
    linarith
  have hscale:∀ᶠZ:ℝ in atTop,∀label,∀d:ℝ,(1/200:ℝ)≤d→U₀ label≤Z^d:=by
    apply Filter.eventually_all.mpr
    intro label
    exact HeckeDetectorDyadicGeometry.uniform_scale_threshold (1/200) (U₀ label) (by norm_num)
  let Cfinal:=Csum*(1+diagonalControl radialMajorant)*Cprofile
  have hdiag:0≤diagonalControl radialMajorant:=diagonalControl_nonneg _
  refine ⟨Cfinal,by positivity,?_⟩
  filter_upwards [hsource η (delta D) (fixed_parameters D).1,hscale] with Z hs hscale
  refine ⟨hs.1,?_⟩
  intro rows hrows d hd a tstar T allowance i B hB hdata hprof hwidth hupper hreal
    bin label left right hne height hheight hexternal F selected hselected hcap j k hjk σ hσ t ht
  have hU := source_base_gt_one D Z d hs.1 hd
  obtain ⟨state,hchar,hQ,hpuncture,hΦ,hK,hkeep,hwidthstate,hcapacity,hwidths,hrow⟩:=
    hs.2 rows hrows d hd a D.ε tstar T allowance i B hB hdata hprof hwidth hupper hreal
      bin label left right hne selected hselected hcap
  have hf:=actual_fiber_lengths D F hU
  have hw (s:selected):0≤F.widths s.val:=(hwidths s).1.le
  have hwcap (s:selected):F.widths s.val≤mesh:=by
    change B.widths s.val≤mesh
    rw [hwidth]
    exact (show 0<D.ell s.val/d ∧ D.ell s.val/d≤(fun _=>mesh) D.t by
        have hd0:0<d:=by linarith
        refine ⟨div_pos (D.slots_bounds s.val).1 hd0,(div_le_iff₀ hd0).mpr ?_⟩
        nlinarith [hfine s.val]).2
  calc
    _≤_:=hrow j k σ t
    _≤_:=by
      exact (CenteredMomentDetectorPlainRelativeClass.energy_eq S.modulus ⊤ le_top
            state.character (data label) (fun _=>1) state.mask 1
            ((detectorProfiles F.reverse j k σ t).profile 0)
            ((detectorProfiles F.reverse j k σ t).profile 1)
            (fun _=>2) (fun s:selected=>(Z^d)^ F.widths s.val)
            (fun s I=>HeckePrimeAnnular.annularWeight (fun x=>conj (S.W x))
              ((Z^d)^ F.widths s.val) (33/50) (-(F.external s.val).im) I)
            0 ((Z^d)^F.m) ((Z^d)^F.m) state.radial.keep state.radial.profile state.radial.scale).le.trans (hU₀ label _ (hscale label d hd) selected (fun _=>1)
                  _ (fun _=>(33/50)) (fun s=>-(F.external s.val).im)
                  0 height hw hwcap (fun _=>le_rfl) (fun _=>le_rfl) hheight
                  (fun s=>by change |-(B.external s.val).im|≤height; simpa  using hexternal s.val)
                  state hQ (by
                      rw [hwidthstate]
                      exact (width_bands D F.m hf.2.2.1).2.1) (detectorProfiles F.reverse j k σ t) _ _
                  (Real.rpow_pos_of_pos (zero_lt_one.trans hU) _) (Real.rpow_pos_of_pos (zero_lt_one.trans hU) _)
                  (by simpa  using hf.2.2.2.2.1)
                  (by simpa  using hf.2.2.2.2.1) hcapacity)
    _≤ Cfinal*(1+height)^(J+degree) *(Z^d)^(1+D.t):=by
      rw [hΦ]
      calc
        _= C label*diagonalControl radialMajorant *
          ((detectorProfiles F.reverse j k σ t).control seminorms ^2*
            (1+|0|+height)^degree)*(Z^d)^(state.width+stageError D):=by ring
        _≤ Csum*(1+diagonalControl radialMajorant) *
          (Cprofile*(1+height)^(J+degree))*(Z^d)^(1+D.t):=by
          apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le hU.le (show state.width+stageError D≤1+D.t by
                  rw [hwidthstate]
                  linarith [(fixed_parameters D).2.2.2.1])) (Real.rpow_nonneg (zero_lt_one.trans hU).le _) (by positivity)
          apply mul_le_mul _ (hprofile degree F.reverse j k hjk σ hσ height t hheight (abs_le.mpr ht)) (by positivity) (by positivity)
          exact mul_le_mul (hClabel label) (by linarith) hdiag hCsum.le
        _=_:=by ring
