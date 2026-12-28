module

public import OAI.NumberTheory.DirichletL.PrimeRows.NonfloorClass
public import OAI.NumberTheory.DirichletL.Detector.FinalAssemblySourceCount

@[expose] public noncomputable section

namespace OAI

open Filter Set

open scoped ContDiff

namespace SevenEighths.ProbeFinalAssembly

open ProbeHighRowFamily HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary ProbeRaySlots HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤H)

theorem actual_nonfloor_class_from_raw_moments (N n) (e eps c b A R dmin dmax rmin τ ε κ cost mesh margin loss)
    (he : 0<e) (he1 : e<1/1000) (heps : 0<eps) (hc : 0<c) (hcb : c≤b) (hA : 0≤A)
    (hR : 0≤R) (hdmin : 0<dmin) (hdmax : 0≤dmax) (hdRange : dmin≤dmax) (hrmin : 0<rmin)
    (hτ : 0<τ) (hε : 0<ε) (hκ : 0<κ) (hcost : 0≤cost) (hmesh : 0<mesh)
    (hbudget : 8*e*R+κ≤ε) (hgap : ε<rmin*mesh) (hmargin : 0<margin)
    (hheight : 2*τ<dmin*cost) (hloss : τ*(2+4*eps)<loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ell j) (hellhi : ∀j,ell j≤dmin*R)
    (W)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hWB : ∀j t,‖W j t‖≤A)
    (hellsum : ∑j,ell j=1/6)
    (hdtop : dmax≤37/42) (hε1 : ε≤1/1000) (hκ1 : κ≤1)
    (hτzero : τ<dmin/2) (hτheight : 4*τ<dmin*cost)
    (hwbudget : 12*e*(22 +2)+8*κ+2*cost≤ε/2)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀y,0≤φ y) (hφne : φ≠0)
    (a₀ b₀ B₀) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀) (hB₀ : 0<B₀)
    (hφs : Function.support φ⊆Ioo a₀ b₀) (hφB : ∀y,φ y≤B₀)
    (εm Δ ν logCost heightCost momentCost)
    (hεm : 0<εm) (hΔ : 0≤Δ) (hΔ1 : Δ≤1/8) (hν : 0<ν)
    (hlog : 0<logCost) (hMomentHeight : τ<heightCost) (counts : CountParameters M H εm) :
    ∃C : ℝ,0<C ∧
    ∀η : Character,∀ᶠZ : ℝ in atTop,
      ∀d : ℝ,dmin≤d → d≤dmax → ∀(v a C0 : ℝ),0≤v → 51/100<a → a≤1 → 0≤C0 →
      ∀rows : Finset FreeRow,
      (∀u∈rows,u.val≠1 ∧ Z^(1/100:ℝ)≤rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val≠0 ∧ rowNorm u≤Z^(d-margin)) →
      (∀u∈rows,Z^v≤rowNorm u ∧ rowNorm u≤2*Z^v) →
      ∀i : ℕ,i≤n →
      (∀u∈rows,detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3*(i+1:ℕ)*Z^τ)<a+2*e) →
      (∀u∈rows,a≤detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        ((3*i:ℕ)*Z^τ)) →
      let Y : Fin N→ℝ := fun j=>Z^ ell j
      let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=>pool (RayQuotient.identityClass M H) S c b (Y j)
      ∀t : HeightSpace, (|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ →
      let z : ℂ := (17/50:ℂ)+t.1.2*Complex.I
      SourceMomentsAt M H hH S hS.prime η rows ell W Z d a ε τ dmax b R mesh i z Δ
        (if 2*a-1≤5/6 then counts.cB else counts.cH) (if 2*a-1≤5/6 then counts.kB else counts.kH)
        (C0*Z^momentCost) (Z^heightCost) εm →
      let Q := physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (fun j=>ell j/d) (fun _=>z) (Z^d)
      ∀bin : BinLabel (Finset.univ : Finset (Fin N)) ((2*a-1)/2) mesh,
      let rows' := amplitudeRows rows Finset.univ (Z^d) ((2*a-1)/2) mesh hmesh (fun j=>ell j/d) Q bin
      let q := classMean Finset.univ ((2*a-1)/2) mesh (fun j=>ell j/d) bin
      rows'.Nonempty → 0≤q ∧ q≤(2*a-1)/2 ∧
      ‖cubeArithmeticSum S hS hmax η rows' T (nonfloorPoolOutside M H S N c b Y) W Y a e t‖≤
        C*C0*(η.modulus.absNorm:ℝ)^(2*eps)*
          Z^(logCost+heightCost+momentCost+
            d*adaptiveRowExponent (2*a-1) q Δ ε εm R ν+
            v*(a-1/2+12*e+eps*(N+8)-17/50)+loss-2/75+q/6+mesh/6) := by
  have hdmax0 : 0<dmax := hdmin.trans_le hdRange
  obtain ⟨K,hK,hcount⟩ :=
    show ∃K : ℝ,0<K ∧ ∀ᶠZ : ℝ in atTop, ∀d : ℝ,dmin≤d → d≤dmax → ∀(a ε Δ ν C q : ℝ) (i : ℕ),i≤n → 51/100<a → a≤1 → 0≤ε → ε≤1/1000 → 0≤Δ → Δ≤1/8 → 0<ν → 0≤C → ∀{Slot : Type} (B : OAI.SevenEighths.HeckeDetectorBatch.Batch M H (Sum Bool (RayQuotient.Characters M H)) Slot (Z^d) a ε (OAI.SevenEighths.HeckeDetectorAdaptiveCutoff.cutoff (2*a-1) q) (Z^τ) ((Z^d)^(τ/(2*dmax))) i), B.slots.card≤N → B.binWidth=mesh → B.rows.Nonempty → (∀u∈B.rows,rowMean B.slots (Z^d) ((2*a-1)/2) B.binWidth B.widths (physical M H (fun u : FreeRow=>u.val) B.profile B.upper B.widths B.external (Z^d)) u=q) → (∀bin j J K,∀hne : (B.fiberRows bin j J K).Nonempty, OAI.SevenEighths.HeckeDetectorRawFiber.Moments (B.fiber bin j J K hne) Δ (if 2*a-1≤5/6 then counts.cB else counts.cH) (if 2*a-1≤5/6 then counts.kB else counts.kH) (C*Z^momentCost) (Z^heightCost) εm) → (B.rows.card:ℝ)≤K*C*Z^(logCost+heightCost+momentCost)*(Z^d)^ adaptiveRowExponent (2*a-1) q Δ ε εm B.mesh ν by
        obtain ⟨KB,hKB,hbalanced⟩ := show ∃K : ℝ,0<K ∧ ∀ᶠZ : ℝ in atTop, ∀d : ℝ,dmin≤d → d≤dmax → ∀(a ε Δ ν C q : ℝ) (i : ℕ),i≤n → 51/100<a → 2*a-1≤5/6 → a≤1 → 0≤ε → ε≤1/1000 → 0≤Δ → Δ≤1/8 → 0<ν → 0≤C → ∀{Slot : Type} (B : OAI.SevenEighths.HeckeDetectorBatch.Batch M H (Sum Bool (RayQuotient.Characters M H)) Slot (Z^d) a ε (OAI.SevenEighths.HeckeDetectorAdaptiveCutoff.cutoff (2*a-1) q) (Z^τ) ((Z^d)^(τ/(2*dmax))) i), B.slots.card≤N → B.binWidth=mesh → B.rows.Nonempty → (∀u∈B.rows,rowMean B.slots (Z^d) ((2*a-1)/2) B.binWidth B.widths (physical M H (fun u : FreeRow=>u.val) B.profile B.upper B.widths B.external (Z^d)) u=q) → (∀bin j J K,∀hne : (B.fiberRows bin j J K).Nonempty, OAI.SevenEighths.HeckeDetectorRawFiber.Moments (B.fiber bin j J K hne) Δ counts.cB counts.kB (C*Z^momentCost) (Z^heightCost) εm) → (B.rows.card:ℝ)≤K*C*Z^(logCost+heightCost+momentCost)*(Z^d)^(Endpoint.balancedRowCount (2*a-1) (1/2-q/(2*a-1))+Δ/4+159*ε+εm+B.mesh+7*ν) by
            obtain ⟨K₀,hK₀,hcount⟩ := counts.balanced
            obtain ⟨K,hK,hpref⟩ := source_count_prefactor_eventually (Label:=(Sum Bool (RayQuotient.Characters M H)))
              N dmin dmax logCost heightCost momentCost mesh K₀ hdmin hdmax0 hlog (by linarith) hmesh
            refine ⟨K,hK,?_⟩
            filter_upwards [eventually_all_rpow_ge hcount dmin hdmin,hpref,
              source_count_frequency_eventually n dmax τ heightCost hdmax0 hτ hMomentHeight,
              eventually_all_rpow_ge (eventually_gt_atTop 1) dmin hdmin,
              eventually_ge_atTop 1] with Z hcount hpref hfreq hU hZ
            intro d hd hd' a ε Δ ν C q i hi ha haδ ha' hε hε' hΔ hΔ' hν hC Slot B hslots hbin hne hq hmom
            apply (hcount d hd a ε _ _ Δ ν
                  _ _ q i (hU d hd) ha haδ hε hε' hΔ hΔ' hν (by positivity)
                  (by positivity) (hfreq d hd' i hi) B hne hq hmom).trans
            exact mul_le_mul_of_nonneg_right
              (hpref d hd hd' C a ε _ _ _ i
                hC ha' B hslots hbin) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
        obtain ⟨KH,hKH,hhigh⟩ := show ∃K : ℝ,0<K ∧ ∀ᶠZ : ℝ in atTop, ∀d : ℝ,dmin≤d → d≤dmax → ∀(a ε Δ C q : ℝ) (i : ℕ),i≤n → 5/6<2*a-1 → a≤1 → 0≤ε → ε≤1/1000 → 0≤C → ∀{Slot : Type} (B : OAI.SevenEighths.HeckeDetectorBatch.Batch M H (Sum Bool (RayQuotient.Characters M H)) Slot (Z^d) a ε (OAI.SevenEighths.HeckeDetectorAdaptiveCutoff.cutoff (2*a-1) q) (Z^τ) ((Z^d)^(τ/(2*dmax))) i), B.slots.card≤N → B.binWidth=mesh → (∀bin j J K,∀hne : (B.fiberRows bin j J K).Nonempty, OAI.SevenEighths.HeckeDetectorRawFiber.Moments (B.fiber bin j J K hne) Δ counts.cH counts.kH (C*Z^momentCost) (Z^heightCost) εm) → (B.rows.card:ℝ)≤K*C*Z^(logCost+heightCost+momentCost)*(Z^d)^(1-(2*a-1)+78*ε+εm) by
            obtain ⟨K₀,hK₀,hcount⟩ := counts.high
            obtain ⟨K,hK,hpref⟩ := source_count_prefactor_eventually (Label:=(Sum Bool (RayQuotient.Characters M H)))
              N dmin dmax logCost heightCost momentCost mesh K₀ hdmin hdmax0 hlog (by linarith) hmesh
            refine ⟨K,hK,?_⟩
            filter_upwards [eventually_all_rpow_ge hcount dmin hdmin,hpref,
              source_count_frequency_eventually n dmax τ heightCost hdmax0 hτ hMomentHeight,
              eventually_all_rpow_ge (eventually_gt_atTop 1) dmin hdmin,
              eventually_ge_atTop 1] with Z hcount hpref hfreq hU hZ
            intro d hd hd' a ε Δ C q i hi ha ha' hε hε' hC Slot B hslots hbin hmom
            apply (hcount d hd a ε _ _ Δ
                  _ _ q i (hU d hd) ha ha' hε hε' (by positivity)
                  (by positivity) (hfreq d hd' i hi) B hmom).trans
            exact mul_le_mul_of_nonneg_right
              (hpref d hd hd' C a ε _ _ _ i
                hC ha' B hslots hbin) (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _)
        refine ⟨max KB KH,lt_of_lt_of_le hKB (le_max_left _ _),?_⟩
        filter_upwards [hbalanced,hhigh,eventually_ge_atTop 1] with Z hmesh hMomentHeight hZ
        intro d hd hd' a ε Δ ν C q i hi ha ha' hε hε' hΔ hΔ' hν hC Slot B hslots hbin hne hq hmom
        by_cases hδ : 2*a-1≤5/6
        · simp only [ite_eq_left hδ] at hmom
          simp only [adaptiveRowExponent,ite_eq_left hδ]
          exact (hmesh d hd hd' a ε Δ ν C q i hi ha hδ ha' hε hε' hΔ hΔ' hν hC B hslots hbin hne hq hmom).trans (by gcongr;simp)
        · simp only [ite_eq_right hδ] at hmom
          simp only [adaptiveRowExponent,ite_eq_right hδ]
          exact (hMomentHeight d hd hd' a ε Δ C q i hi (lt_of_not_ge hδ) ha' hε hε' hC B hslots hbin hmom).trans (by gcongr;simp)
  obtain ⟨C,hC,hphysical⟩ := actual_class_cube_arithmetic M H hH N n e eps c b A R dmin dmax rmin τ ε κ cost mesh (1/100) margin loss
    he he1 heps hc hcb hA hR hdmin hdmax hdRange hrmin hτ hε hκ hcost hmesh (by norm_num)
    hbudget hgap hmargin hheight hloss S hS hfirst hmax ell hell hello hellhi W hWs hW hWB hellsum
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro η
  have hbatches := actual_source_amplitude_batches M H hH S hS hmax η
    dmin dmax τ ε e κ cost margin R mesh n hdmin hdRange hdtop hτ hτzero hτheight
    hε he he1 hκ hκ1 hcost hmargin hR hmesh hwbudget
  filter_upwards [hphysical η,hcount,hbatches,eventually_gt_atTop (1:ℝ)] with Z hphysical hcount hbatch hZ
  intro d hd hd' v a C0 hv ha ha' hC0 rows hrows hnorm i hi hnext hcurrent
  dsimp only
  intro t ht hmom bin hne
  have hZp : 0<Z := zero_lt_one.trans hZ
  have hd0 : 0<d := hdmin.trans_le hd
  let z : ℂ := (17/50:ℂ)+t.1.2*Complex.I
  let Q := physical M H (fun u : FreeRow=>u.val) W (fun _=>b) (fun j=>ell j/d) (fun _=>z) (Z^d)
  let rows' := amplitudeRows rows Finset.univ (Z^d) ((2*a-1)/2) mesh hmesh (fun j=>ell j/d) Q bin
  let q := classMean Finset.univ ((2*a-1)/2) mesh (fun j=>ell j/d) bin
  have hsub : rows'⊆rows := Finset.filter_subset _ _
  have hband : rows⊆rowBand (Z^(1/100:ℝ)) (2*Z^v+1) := by
    intro u hu
    exact mem_rowBand.mpr ⟨(hrows u hu).1,(hrows u hu).2.1,by linarith [(hnorm u hu).2]⟩
  have hellpos (j : Fin N) : 0<ell j := (mul_pos hdmax0 hrmin).trans_le (hello j)
  obtain ⟨B,hBr,hBd,hRev,hSlots,hWidths,hW',hUpper,hExternal,hMesh,hBin,hFam,hMean⟩ :=
    hbatch d hd hd' _ rows (hne.mono hsub) hband (fun u hu=>(hrows u hu).2.2.1)
      (fun u hu=>(hrows u hu).2.2.2) a i hi ha ha' hnext hcurrent
      N ell hellpos hellhi hellsum W _ _ bin hne
  have hcard := hcount d hd hd' a ε Δ ν C0 q i hi ha ha' hε.le hε1 hΔ hΔ1 hν hC0 B
    (by rw [hSlots];simp) hBin (hBr.symm ▸ hne) hMean (hmom q B (hBr ▸ hsub) hBd hRev hSlots hWidths hW' hUpper hExternal hMesh hBin (by
            intro u hu j
            exact hFam u (hBr ▸ hu) j))
  rw [hBr,hMesh] at hcard
  have hqb := show 0≤classMean Finset.univ ((2*a-1)/2) mesh (fun j=>ell j/d) bin ∧ classMean Finset.univ ((2*a-1)/2) mesh (fun j=>ell j/d) bin≤(2*a-1)/2 by
      obtain ⟨u,hu⟩ := hne
      rw [←rowMean_eq rows Finset.univ (Z^d) _ mesh hmesh (fun j=>ell j/d) Q bin u hu]
      apply weightedMean_bounds Finset.univ (fun j=>ell j/d) _ (2*a-1) (fun j _=>div_nonneg (hellpos j).le hd0.le) (by rw [source_slot_length_sum Finset.univ ell d hellsum];positivity)
      intro s hs
      exact HeckePrimeAmplitudeBins.amplitude_bounds _ _ _ _ (by linarith)
  refine ⟨hqb.1,hqb.2,?_⟩
  apply (hphysical d hd hd' v a q _
        _ hv ha.le ha' (by positivity) rows'
        (fun u hu=>hrows u (hsub hu)) (fun u hu=>hnorm u (hsub hu)) hcard i hi
        (fun u hu=>hnext u (hsub hu)) t ht
        (fun u hu=>source_amplitude_class_mean M H ell W Z d b a mesh z hZp hd0.ne' hmesh rows bin u hu)).trans_eq
  rw [show logCost+heightCost+momentCost+
      d*adaptiveRowExponent (2*a-1) q Δ ε εm R ν+
      v*(a-1/2+12*e+eps*(N+8)-17/50)+loss-2/75+q/6+mesh/6=
      logCost+heightCost+momentCost +(d*adaptiveRowExponent (2*a-1) q Δ ε εm R ν+
      v*(a-1/2+12*e+eps*(N+8)-17/50)+loss-2/75+q/6+mesh/6) by ring,
    Real.rpow_add hZp (logCost+heightCost+momentCost)]
  ring
