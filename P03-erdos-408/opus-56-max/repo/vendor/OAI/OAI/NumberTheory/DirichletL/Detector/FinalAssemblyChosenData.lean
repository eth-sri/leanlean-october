module

public import OAI.NumberTheory.DirichletL.Detector.FinalAssembly
public import OAI.NumberTheory.DirichletL.ParametersHighDataFine

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.ProbeFinalAssembly

open HeckeFamily Parameters PrincipalSignalComparison

def ChosenMomentInput :=
  ∀_hβ: 7/8 <HeckeZeroSupremum.beta,
    ∃D:HighData (HeckeZeroSupremum.beta-7/8),∃F:SourceData D,
    ∃counts:CountParameters F.modulus ⊤ D.t,
    ∃J:ℝ,0≤J ∧ ∀η:Character,∃C:ℝ,0<C ∧
      ∀τ:ℝ,0<τ→τ≤1→∀ᶠZ:ℝ in atTop,
        SourceMomentBound F counts η Z τ (C*(1+Z^(2*τ))^J) (Z^(2*τ))

def FineMomentInput :=
  ∀_hβ: 7/8 <HeckeZeroSupremum.beta,
    ∃mesh:ℝ→ℝ,(∀t:ℝ,0<t→0<mesh t) ∧
    ∀D:HighData (HeckeZeroSupremum.beta-7/8),(∀j,D.ell j≤mesh D.t/200)→
    ∀F:SourceData D,∀counts:CountParameters F.modulus ⊤ D.t,
    ∃J:ℝ,0≤J ∧ ∀η:Character,∃C:ℝ,0<C ∧
      ∀τ:ℝ,0<τ→τ≤1→∀ᶠZ:ℝ in atTop,
        SourceMomentBound F counts η Z τ (C*(1+Z^(2*τ))^J) (Z^(2*τ))

theorem dirichlet_of_chosen_moments (hmom : ChosenMomentInput) (q : ℕ) (hq : q≠0)
    (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : (7/8:ℝ)<s.re)
    (hexc : ¬(χ=1 ∧ s=1)) :
    letI : NeZero q := ⟨hq⟩
    DirichletCharacter.LFunction χ s≠0 :=
  by
      have h := show HeckeCommonProbe.UniformCommonProbe by
          intro hβ
          obtain ⟨D,F,counts,J,hJ,hmom⟩:=hmom hβ
          obtain ⟨τ,hτ,hτd,hτcost,hτt,hτ2,hτeps,hsource⟩ := show ∃τ:ℝ,0<τ ∧ τ<(1/200:ℝ)/2 ∧ 4*τ< 1/200 *D.cost ∧ τ<D.t ∧ 2*τ≤D.t ∧ τ*(2+4*D.eps)<D.t ∧ ∀η:Character,∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop, SourceMomentBound F counts η Z τ (C*Z^D.t) (Z^(2*τ)) by
              obtain ⟨τ,hτ,hτd,hτcost,hτt,hτJ,hτeps⟩:=D.height_choice J hJ
              refine ⟨τ,hτ,hτd,hτcost,hτt,by nlinarith,hτeps,?_⟩
              intro η
              obtain ⟨C,hC,hmom⟩:=hmom η
              refine ⟨C*2^J,by positivity,?_⟩
              filter_upwards [hmom τ hτ (by linarith),eventually_ge_atTop 1] with Z hb hZ
              exact hb.mono_constant (by linarith)
                (by
                    have hZp := zero_lt_one.trans_le hZ
                    have hscale : 1≤Z^(2*τ) := Real.one_le_rpow hZ (by positivity)
                    calc
                      _≤C*(2*Z^(2*τ))^J := by gcongr;linarith
                      _= C*2^J *Z^(2*τ*J) := by
                        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hZp.le _),←Real.rpow_mul hZp.le]
                        ring
                      _≤_ := by
                        apply mul_le_mul_of_nonneg_left _ (by positivity)
                        exact Real.rpow_le_rpow_of_exponent_le hZ (by nlinarith))
          obtain ⟨C,hC,hhigh⟩ := show ∃C : ℝ,0<C ∧ ∀η : Character,∃Ct : ℝ,0<Ct ∧ ∀ᶠZ : ℝ in atTop, ∀C0 : ℝ,0≤C0 → SourceMomentBound F counts η Z τ (C0*Z^D.t) (Z^(2*τ)) → ‖F.probe η Z-HeckeSignal.signal (η.excludePrimes F.S F.exclusions.prime) (sourceCorrection η F.S) (-11/16) Z‖≤ (Ct+C*C0*(η.modulus.absNorm:ℝ)^(2*D.eps))*Z^(HeckeZeroSupremum.beta-11/16-D.sigma) by
              let : NeZero (∏P∈F.S,P) := ⟨OAI.SevenEighths.ProbePhysical.fixedPrimeProduct_ne_zero F.S F.exclusions.prime⟩
              have ht := D.t_pos
              have ht1 := D.t_small
              have hconductor : (13/16:ℝ)+D.t+2*D.t≤7/8 := by linarith
              obtain ⟨n,hn,C,hC,hbound⟩ := actual_high_probe_from_raw_moments F.modulus ⊤ le_top D.N
                D.e D.eps 1 2 1 D.t (1/200) (7/8) D.rmin τ D.ε D.κ D.cost D.t D.t D.t
                D.e_pos D.e_small D.eps_pos (by norm_num) (by norm_num) (by norm_num)
                ht.le (by norm_num) (by norm_num) (by norm_num) D.rmin_pos hτ D.epsilon_pos D.kappa_pos
                D.cost_pos.le ht D.phase_budget D.epsilon_gap ht (by linarith) hτeps
                F.S F.exclusions F.first F.maximal D.ell D.slots_injective
                (fun j=>(D.slots_bounds j).2.1) (fun j=>(D.slots_bounds j).2.2)
                (fun _=>F.w) (fun _=>F.support) (fun _=>F.smooth) (fun _=>F.bounded)
                (fun _=>F.compact) (fun _=>F.nonzero) D.slots_sum
                (by norm_num) D.epsilon_small D.kappa_small hτd hτcost (by nlinarith [D.detector_budget])
                F.w F.smooth F.compact F.positive_support (fun y=>(F.bounded y).1) F.nonzero
                1 2 1 (by norm_num) (by norm_num) (by norm_num) F.support (fun y=>(F.bounded y).2)
                D.t D.t D.t (2*τ) D.t ht ht ht (by linarith)
                D.t (2*D.t) D.t ht (by linarith) (by positivity) D.count_budget (by nlinarith [D.central_budget])
                F.W F.W 1 2 1 2 (by norm_num) (by norm_num) F.complex_support F.complex_support
                F.real F.real F.nonnegative F.nonnegative F.complex_nonzero F.complex_nonzero
                (D.t/8) (by positivity) (D.t/8) (by positivity) (by norm_num) hconductor (by linarith) hβ.le
                D.sigma D.sigma_pos D.geometric_budget D.principal_budget D.window_budget D.floor_budget D.high_saving counts
              refine ⟨C,hC,?_⟩
              intro η
              obtain ⟨Ct,hCt,hb⟩ := hbound η
              refine ⟨Ct,hCt,?_⟩
              filter_upwards [hb,OAI.SevenEighths.ProbeHighRowFamily.sourceDyad_geometry_eventually (1/200) (7/8) D.t (13/16+D.t)
                (by norm_num) (by norm_num) ht hconductor,
                HeckeDyadic.constant_absorbed_eventually (3*(n:ℝ)+1) τ hτ,
                eventually_gt_atTop (1:ℝ)] with Z hb hgeo hnheight hZ
              intro C0 hC0 hmom
              obtain ⟨hnorm,idx,grid,hlabels,hbins,hray,hestimate⟩ := hb
              apply hestimate C0 hC0
              intro k hk i hi j hj
              dsimp only
              intro hne t htheight
              let rows := OAI.SevenEighths.ProbeHighRowFamily.supportedNonfloorRows F.S F.maximal (OAI.SevenEighths.ProbeHighRowFamily.rowBand (Z^(1/100:ℝ)) (Z^((13/16:ℝ)+D.t))) grid
              let rows' := OAI.SevenEighths.ProbeHighRowFamily.cubeBinRows (rows∩OAI.SevenEighths.ProbeHighRowFamily.dyadicRows 1 k) idx grid i j
              have hsub : rows'⊆rows∩OAI.SevenEighths.ProbeHighRowFamily.dyadicRows 1 k := Finset.filter_subset _ _
              have hsubr : rows'⊆rows := hsub.trans Finset.inter_subset_left
              have hrows : ∀u∈rows,u.val≠1 ∧ Z^(1/100:ℝ)≤OAI.SevenEighths.ProbeHighRowFamily.rowNorm u ∧ OAI.SevenEighths.ProbeHighRowFamily.rowNorm u≤Z^(13/16+D.t) := by
                intro u hu
                have hh := OAI.SevenEighths.ProbeHighRowFamily.mem_rowBand.mp ((OAI.SevenEighths.ProbeHighRowFamily.mem_supportedNonfloorRows F.S F.maximal _ grid u).mp hu).1
                exact ⟨hh.1,hh.2.1,hh.2.2.le⟩
              have hg := hgeo rows hrows k (hne.mono hsub)
              obtain ⟨u,hu⟩ := hne
              have huj := ((OAI.SevenEighths.ProbeHighRowFamily.mem_cubeBinRows _ idx grid i j u).mp hu).2.2
              have hjne : j≠0 := huj ▸ ((OAI.SevenEighths.ProbeHighRowFamily.mem_supportedNonfloorRows F.S F.maximal _ grid u).mp (hsubr hu)).2.2
              have hi' : i≤n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
              apply hmom rows' _ _ hg.2.2.1 hg.2.2.2.1 (by
                  have hjp : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero hjne
                  nlinarith [D.e_pos]) (by simpa only [huj] using (hbins u).2.1) (by
                  intro v hv
                  exact ⟨(hrows v (hsubr hv)).1,(hrows v (hsubr hv)).2.1,
                    ((OAI.SevenEighths.ProbeHighRowFamily.mem_supportedNonfloorRows F.S F.maximal _ grid v).mp (hsubr hv)).2.1,hg.2.2.2.2.2 v (hsub hv)⟩) i
                _
              · simp
              · simpa using htheight.2.trans (by
                  calc
                    _≤_ := by push_cast;gcongr
                    _≤_ := mul_le_mul_of_nonneg_right hnheight (by positivity)
                    _=_ := by rw [←Real.rpow_add (zero_lt_one.trans hZ)];ring)
          let loss := (HeckeZeroSupremum.beta-7/8)/2
          have hloss : 0<loss := by positivity
          refine ⟨loss,D.sigma,hloss,by grind,D.sigma_pos,?_⟩
          intro η hprimitive
          obtain ⟨hmask,hH,hHbound⟩ := show (∀I,idealCoeff (η.excludePrimes F.S F.exclusions.prime) I= if IsCoprime I (η.excludePrimes F.S F.exclusions.prime).modulus then idealCoeff η I else 0) ∧ AnalyticOnNhd ℂ (sourceCorrection η F.S) {s : ℂ|7/8<s.re} ∧ ∀s : ℂ,7/8<s.re→‖sourceCorrection η F.S s-1‖≤1/2 from ⟨excludePrimes_mask η F.S F.exclusions.prime,
              (sourceCorrection_differentiable η F.S F.exclusions).analyticOnNhd (Complex.isOpen_re_gt _),
              sourceCorrection_bound η F.S F.exclusions⟩
          refine ⟨η.excludePrimes F.S F.exclusions.prime,sourceCorrection η F.S,F.probe η,
            hmask,hH,hHbound,F.probe_low loss hloss η,?_⟩
          obtain ⟨Ct,hCt,hhigh⟩ := hhigh η
          obtain ⟨Cm,hCm,hsource⟩ := hsource η
          apply isBigO_rpow_of_eventual_norm_bound
          refine ⟨Ct+C*Cm*η.modulus.absNorm^(2*D.eps),by positivity,?_⟩
          filter_upwards [hhigh,hsource] with Z hh hs
          grind
      let : NeZero q := ⟨hq⟩
      by_cases hge : 1 ≤ s.re
      · exact χ.LFunction_ne_zero_of_one_le_re (not_and_or.mp hexc) hge
      have hs1 : s ≠ 1 := by intro h; simp [h] at hge
      have h := (fun χ s hs hpole => OAI.SevenEighths.HeckeZeroSupremum.LFunction_ne_zero_of_beta_lt χ ((show OAI.SevenEighths.HeckeZeroSupremum.beta ≤ 7/8 by
              by_contra hn
              obtain ⟨ω, σ, hω0, hω, hσ, hcontract⟩ := h (lt_of_not_ge hn)
              have hboundary := Supremum.continuation_boundary_gt (β := OAI.SevenEighths.HeckeZeroSupremum.beta) (σ := σ) hω0
              obtain ⟨η, ρ, hp, hhalf, _, hpole, hz, hnear⟩ :=
                HeckePrimitiveSupremum.exists_primitive_zero_near_beta (Supremum.continuationMargin_pos hω hσ) (by linarith)
              obtain ⟨χ, H, J, hmask, hH, hb, hJ, herr⟩ := hcontract η hp
              have hχpole : ρ ≠ 1 ∨ χ.residue ≠ 1 := by
                rcases hpole with h1 | hη
                · exact Or.inl h1
                · exact Or.inr (fun hc => hη ((HeckeFiniteDeletion.principal_iff_of_mask χ η hmask).mp hc))
              apply (HeckeSignal.nonzero_of_probe_bounds χ H J OAI.SevenEighths.HeckeZeroSupremum.beta ω σ (-11/16)
                OAI.SevenEighths.HeckeZeroSupremum.beta_le_one hω0 hω hσ hH hb ?_ ?_ hnear hχpole) (by
                    rw [HeckeFiniteDeletion.LFunction_eq_of_mask_nonpole χ η hmask (by linarith) hχpole,
                      hz, zero_mul])
              · grind
              grind).trans_lt hs) hpole) (OAI.SevenEighths.HeckeDirichlet.character χ) s hs (Or.inl hs1)
      rw [OAI.SevenEighths.HeckeDirichlet.LFunction_eq_dirichlet_product χ (by
          intro h
          norm_num [h] at hs) hs1] at h
      exact (mul_ne_zero_iff.mp h).1
