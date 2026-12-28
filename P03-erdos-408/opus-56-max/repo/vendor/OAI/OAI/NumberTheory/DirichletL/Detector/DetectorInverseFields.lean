module

public import OAI.NumberTheory.DirichletL.Detector.DetectorInverseRawField
public import OAI.NumberTheory.DirichletL.Detector.DetectorInverseMarkedField

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeDetectorInverseFields

open HeckeFamily HeckeDyadic HeckeInverseAmplification HeckeDetectorBatch HeckeDetectorCoefficientTransfer ProbeHighRowFamily ProbeFinalAssembly Filter

variable (M:Ideal O)[NeZero M]

local instance:Finite (O⧸M):=Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H:Subgroup (O⧸M)ˣ)(hH:RayOrthogonality.globalUnits M≤H)

private lemma raw_mono (data)(W)(c κ A B)
    (hAB:A≤B)(h:RawMoment data W c κ A):RawMoment data W c κ B :=by
  intro X D hX hD hcap rows hrows
  apply (h X D hX hD hcap rows hrows).trans
  gcongr

theorem source_batch_inverse_fields {Δ }{D:Parameters.HighData Δ}
    (S:SourceData D)(counts:CountParameters M H D.t):
    ∃J:ℕ,∀η:Character,∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,
    1<Z ∧ ∀d:ℝ,(1/200:ℝ)≤d →
    ∀(a ε tstar T allowance:ℝ)(i:ℕ)
      (B:Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin D.N)
        (Z^d) a ε tstar T allowance i),
      B.data=sourceMomentData M H hH S.S S.exclusions.prime η →
      B.profile=(fun _ x=>(S.w x:ℂ)) → B.upper=(fun _=>2) →
      B.widths=(fun s=>D.ell s/d) → (∀s,(B.external s).re=17/50) →
    ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty,
    ∀height:ℝ,0≤height →
    let F:=B.fiber bin label left right hne;
    (∀n:ℕ,n≤2 → ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height,
      let W:=twistProfile (logTest (orientedProfile F.reverse F.inverseProfile) n) s t;
      RawMoment F.rowData W (if 2*a-1≤5/6 then counts.cB else counts.cH)
        (if 2*a-1≤5/6 then counts.kB else counts.kH) (C*(1+height)^J) ∧
      RawMoment F.rowData (scaleProfile W) (if 2*a-1≤5/6 then counts.cB else counts.cH)
        (if 2*a-1≤5/6 then counts.kB else counts.kH) (C*(1+height)^J)) ∧
    ∀selected:Finset (Fin D.N),selected⊆F.slots →
      F.r+2* ∑s∈selected,F.widths s <1 → 2*F.r+8* ∑s∈selected,F.widths s <3 →
      ∀n:ℕ,n≤2 → ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height,
        ∑u∈F.rows,‖polynomial (F.family u F.label) true
          ((HeckeDetectorRowwisePolynomial.logProfile^[n]) F.inverseProfile)
          ((Z^d)^F.r) s t*F.physicalProduct selected u‖^2 ≤
          C*(1+height)^J *(Z^d)^(1+D.t) := by
  obtain ⟨Jr,hr⟩ := ProbeDetectorInverseRawField.source_batch_inverse_raw
    M H hH S.S S.exclusions.prime D.t counts
  obtain ⟨Jm,hm⟩ := show ∃J:ℕ,∀η:Character,∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop, 1<Z ∧ ∀d:ℝ,(1/200:ℝ)≤d → ∀(a ε tstar T allowance:ℝ)(i:ℕ) (B:Batch M H (Sum Bool (RayQuotient.Characters M H)) (Fin D.N) (Z^d) a ε tstar T allowance i), B.data=sourceMomentData M H hH S.S S.exclusions.prime η → B.profile=(fun _ x=>(S.w x:ℂ)) → B.upper=(fun _=>2) → B.widths=(fun s=>D.ell s/d) → (∀s,(B.external s).re=17/50) → ∀bin label left right,∀hne:(B.fiberRows bin label left right).Nonempty, ∀height:ℝ,0≤height → let F:=B.fiber bin label left right hne; ∀selected:Finset (Fin D.N),selected⊆F.slots → F.r+2* ∑s∈selected,F.widths s <1 → 2*F.r+8* ∑s∈selected,F.widths s <3 → ∀n:ℕ,n≤2 → ∀s∈Set.Icc (0:ℝ) 1,∀t∈Set.Icc (-height) height, ∑u∈F.rows,‖polynomial (F.family u F.label) true ((HeckeDetectorRowwisePolynomial.logProfile^[n]) F.inverseProfile) ((Z^d)^F.r) s t*F.physicalProduct selected u‖^2 ≤ C*(1+height)^J *(Z^d)^(1+D.t) by
      obtain ⟨Jref,hreference⟩:=OAI.SevenEighths.DetectorDictionaryInverseMarkedReference.fiber_reference_energy S OAI.SevenEighths.DetectorDictionaryInverseClippedUniform.referenceWindow (1/18) (13/4)
        (by norm_num) (by norm_num)
        (fun x hx=>OAI.SevenEighths.DetectorDictionaryInverseClippedUniform.referenceWindow_support (subset_tsupport _ hx)) (OAI.SevenEighths.DetectorDictionaryInverseClippedUniform.referenceWindow.smooth ⊤)
        D.t D.t_pos D.N
      obtain ⟨J,Cfourier,hCfourier,hfourier⟩:=DetectorDictionaryInverseMarkedUniform.fiber_inverse_height_uniform Jref
      refine ⟨J,?_⟩
      intro η
      let data:=sourceMomentData M H hH S.S S.exclusions.prime η
      choose C U₀ hC hU₀ hb using fun label=>hreference (data label)
      let Csum:ℝ:=1+∑label,C label
      have hCsum:0<Csum:=by
        have hh:=Finset.sum_nonneg (fun label (_:label∈Finset.univ)=>(hC label).le)
        positivity
      have hClabel (label):C label≤Csum:=by
        linarith [Finset.single_le_sum (fun label (_:label∈Finset.univ)=>(hC label).le) (Finset.mem_univ label)]
      have hscale:∀ᶠZ:ℝ in atTop,∀label,∀d:ℝ,(1/200:ℝ)≤d → U₀ label≤Z^d := by
        apply Filter.eventually_all.mpr
        intro label
        exact HeckeDetectorDyadicGeometry.uniform_scale_threshold (1/200) (U₀ label) (by norm_num)
      refine ⟨Cfourier*Csum,mul_pos hCfourier hCsum,?_⟩
      filter_upwards [eventually_gt_atTop (1:ℝ),hscale,
        OAI.SevenEighths.DetectorDictionaryInverseMarkedReference.deleted_large_eventually data D.ell (fun s=>(D.slots_bounds s).1),
        sourceMoment_fiber_prime_geometry_eventually M H hH S η D.t D.t_pos] with Z hZ hscale hlarge hgeom
      refine ⟨hZ,?_⟩
      intro d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz bin label left right hne
        height hheight F selected hselected hfirst hsecond n hn s hs t ht
      have hd0:0<d:=by linarith
      have hUone:1<Z^d:=Real.one_lt_rpow hZ hd0
      have hUp:0<Z^d:=zero_lt_one.trans hUone
      have hprofile:B.profile= fun _=>(S.W:ℝ→ℂ) := by
        rw [hprofile0]
        funext j x
        exact (S.complex_eq x).symm
      have hfd:F.rowData=data label:=by change B.data label=data label;rw [hdata]
      have hfp (j):F.profile j=S.W:=by change B.profile j=S.W;rw [hprofile]
      have hfu (j):F.upper j=2:=by change B.upper j=2;rw [hupper]
      have hfw (j):F.widths j=D.ell j/d:=by change B.widths j=_;rw [hwidths]
      have hfe (j):(F.external j).re≤1:=by change (B.external j).re≤1;rw [hz j];norm_num
      have hdis:((Finset.univ:Finset selected):Set selected).PairwiseDisjoint (OAI.SevenEighths.DetectorDictionaryInverseMarkedReference.fiberLists F selected) := by
        intro j hj k hk hjk
        exact (hgeom.2 d hd a ε tstar T allowance i B hdata hprofile0 hupper hwidths hz
          bin label left right hne).1 j k (fun he=>hjk (Subtype.ext he))
      have href (v:ℝ):
          ∑u∈F.rows,‖polynomial (F.family u F.label) true (OAI.SevenEighths.InverseMoment.childLogTest OAI.SevenEighths.DetectorDictionaryInverseClippedUniform.referenceWindow v)
            ((Z^d)^F.r) 0 0*F.physicalProduct selected u‖^2 ≤
          Csum*(Z^d)^(1+D.t) *(1+‖v‖)^(2*Jref) := by
        rw [show 2*Jref=Jref*2 by omega,pow_mul]

        apply (hb label (Z^d) (hscale label d hd) M H F selected hfd
              (by simpa using Finset.card_le_univ selected) (fun j _=>hfp j) (fun j _=>hfu j)
              (fun j hj=>(F.widths_pos j (hselected hj)).le) (fun j _=>hfe j) hdis (by
                  intro j hj
                  rw [hfw]
                  exact hlarge.2 d hd0 label j) (Real.logb_nonneg hUone (one_le_pow₀ (by norm_num : (1:ℝ)≤2))) hfirst hsecond v).trans
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (hClabel label) (Real.rpow_nonneg hUp.le _)
      linarith [hfourier F selected hUp (Csum*(Z^d)^(1+D.t)) (by positivity) href n hn s hs height t hheight ht]
  refine ⟨Jr+Jm,?_⟩
  intro η
  obtain ⟨Cr,hCr,hr⟩ := hr η
  obtain ⟨Cm,hCm,hm⟩ := hm η
  refine ⟨Cr+Cm,add_pos hCr hCm,?_⟩
  filter_upwards [hm] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro d hd a ε tstar T allowance i B hdata hprofile hupper hwidths hex
    bin label left right hne height hheight F
  have hU:0<Z^d := Real.rpow_pos_of_pos (zero_lt_one.trans hZ.1) _
  have hscale:1≤1+height := by linarith
  have hraw:Cr*(1+height)^Jr≤(Cr+Cm)*(1+height)^(Jr+Jm) := by
    apply mul_le_mul
    · linarith
    · exact pow_le_pow_right₀ hscale (Nat.le_add_right _ _)
    · positivity
    · positivity
  constructor
  · intro n hn s hs t ht
    have hh:=hr hU B hdata bin label left right hne height hheight n hn s hs t ht
    exact ⟨raw_mono _ _ _ _ _ _ hraw hh.1,raw_mono _ _ _ _ _ _ hraw hh.2⟩
  · intro selected hselected hfirst hsecond n hn s hs t ht
    exact (hZ.2 d hd a ε tstar T allowance i B hdata hprofile hupper hwidths hex
          bin label left right hne height hheight selected hselected hfirst hsecond n hn s hs t ht).trans (mul_le_mul_of_nonneg_right (by
        apply mul_le_mul
        · linarith
        · exact pow_le_pow_right₀ hscale (Nat.le_add_left _ _)
        · positivity
        · positivity) (Real.rpow_nonneg hU.le _))
