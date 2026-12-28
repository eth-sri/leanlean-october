module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalRankExistenceInduction
public import OAI.NumberTheory.DirichletL.Inversion.CanonicalReferenceThreshold

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMoment

theorem canonical_marked_energy_exists
    (Mcap Fcap c eps)(hM:0≤Mcap)(hF:0≤Fcap)(hc:0<c)(heps:0<eps)
    (K)(W:𝓢(ℝ,ℂ))(lo hi)(hlo:0<lo)(hhi:0≤hi)
    (hsW:Function.support W ⊆Set.Icc lo hi):
    CanonicalEnergyExists Mcap Fcap c eps (Fcap+1) K W :=
  by
      obtain ⟨n,cutoff,eta,hn,hpos,hcut,heta,heta1,hetad,hcutL,hcutc,hetac,hrow,hcap,hmargin0,hmargin,hloss0,hloss⟩:=
        show ∃(n:ℕ)(cutoff eta:ℝ),n=actualDepth Mcap (cutoff/2) ∧ 0<n ∧ 0<cutoff ∧ 0<eta ∧ eta≤1 ∧ eta≤cutoff/32 ∧ cutoff≤Fcap+1 ∧ cutoff≤c/200 ∧ eta≤c/100000 ∧ Mcap≤rankRowCap n cutoff ∧ Fcap≤rankTotalCap n (Fcap+1) eta ∧ c/2≤rankMargin n c eta ∧ rankMargin n c eta≤c ∧ 0≤rankLoss n eta ∧ rankLoss n eta<eps by
            obtain ⟨cutoff,eta,hcut,heta,heta1,hetacut,hcutL,hcutc,hetac,hn,hrow,hall⟩:=
              show ∃cutoff eta:ℝ,0<cutoff ∧ 0<eta ∧ eta≤1 ∧ eta≤cutoff/32 ∧ cutoff≤Fcap+1 ∧ cutoff≤c/200 ∧ eta≤c/100000 ∧ let n:=actualDepth Mcap (cutoff/2); 0<n ∧ Mcap≤rankRowCap n cutoff ∧ ∀k:ℕ,k≤n→Fcap≤rankTotalCap k (Fcap+1) eta ∧ c/2≤rankMargin k c eta ∧ rankMargin k c eta≤c ∧ 0≤rankLoss k eta ∧ rankLoss k eta≤eps/4 by
                  let csmall:=min c 1
                  have hcc:csmall≤c:=min_le_left _ _
                  have hc1:csmall≤1:=min_le_right _ _
                  obtain ⟨cutoff,eta,hcut,heta,heta1,hetacut,hcutc,hetac,hbudgets⟩:=
                    show ∃cutoff eta:ℝ,0<cutoff ∧ 0<eta ∧ eta≤1 ∧ eta≤cutoff/32 ∧ cutoff≤ csmall/2 /200 ∧ eta≤ csmall/2 /100000 ∧ let depth:=actualDepth Mcap (cutoff/2); (depth:ℝ)*7*eta≤csmall/2 ∧ (depth:ℝ)*15*eta≤1 ∧ (depth:ℝ)*100*eta≤eps/4 by
                        let cutoff:=csmall/1000
                        let depth:=actualDepth Mcap (cutoff/2)
                        let D:ℝ:=depth+1
                        let eta:=min 1 (min (cutoff/32) (min (csmall/200000) (min (csmall/(28*D)) (min (1/(30*D)) (eps/(800*D))))))
                        have he:0<eta:=by positivity
                        have he1:eta≤1:=min_le_left _ _
                        have he2:eta≤cutoff/32:=by grind
                        have he3:eta≤csmall/200000:=by grind
                        have he4:eta≤csmall/(28*D):=by grind
                        have he5:eta≤1/(30*D):=by grind
                        have he6:eta≤eps/(800*D):=by grind
                        refine ⟨cutoff,eta,by positivity,he,he1,he2,by grind,by linarith,?_⟩
                        have h4:eta*(28*D)≤csmall:=(le_div_iff₀ (by positivity)).mp he4
                        have h5:eta*(30*D)≤1:=(le_div_iff₀ (by positivity)).mp he5
                        have h6:eta*(800*D)≤eps:=(le_div_iff₀ (by positivity)).mp he6
                        grind
                  refine ⟨cutoff,eta,hcut,heta,heta1,hetacut,by linarith,by linarith,by linarith,?_⟩
                  dsimp only
                  refine ⟨by exact Nat.succ_pos _,by
                      unfold rankRowCap actualDepth
                      push_cast
                      nlinarith [(div_le_iff₀ (by positivity)).mp (Nat.le_ceil (2*Mcap/(3*(cutoff/2))))],?_⟩
                  intro k hk
                  have hmono:=mul_le_mul_of_nonneg_right (show k≤(actualDepth Mcap (cutoff/2):ℝ) by exact_mod_cast hk) heta.le
                  have hkE:0≤k*eta:=mul_nonneg (Nat.cast_nonneg _) heta.le
                  rcases hbudgets with ⟨hmargin,hsize,hloss⟩
                  unfold rankTotalCap rankMargin rankLoss
                  grind
            have htop:=hall _ le_rfl
            refine ⟨actualDepth Mcap (cutoff/2),cutoff,eta,rfl,hn,hcut,heta,heta1,hetacut,
              hcutL,hcutc,hetac,hrow,htop.1,htop.2.1,htop.2.2.1,htop.2.2.2.1,?_⟩
            linarith [htop.2.2.2.2]
      have h : RankEnergyExists n (Fcap+1) c cutoff eta K W := rank_energy_exists_all_of_references (by
          intro lo hi hlo hhi
          obtain ⟨Vlog,Alog,hA,hAe,hcompact,hsupport,hbox,hone,hzero⟩:=
            show ∃ Vlog : SchwartzMap ℝ ℂ, ∃ Alog : ℝ, 0 < Alog ∧ Alog = CanonicalCubeSeparation.columnWindowRadius lo hi + 1 ∧ HasCompactSupport Vlog ∧ tsupport Vlog ⊆ Set.Icc (-Alog) Alog ∧ (∀ x, Vlog x ≠ 0 → |x| ≤ Alog) ∧ (∀ x, |x| ≤ CanonicalCubeSeparation.columnWindowRadius lo hi → Vlog x = 1) ∧ Vlog 0 = 1 by
                obtain ⟨v, hvc, hvs, hvone, hvbox, hvzero⟩ :=
                  FourierBridge.exists_complex_smooth_cutoff
                    (CanonicalCubeSeparation.columnWindowRadius lo hi)
                    (CanonicalCubeSeparation.columnWindowRadius_nonneg lo hi)
                let Vlog : SchwartzMap ℝ ℂ := hvc.toSchwartzMap hvs
                refine ⟨Vlog, CanonicalCubeSeparation.columnWindowRadius lo hi + 1,
                  by linarith [CanonicalCubeSeparation.columnWindowRadius_nonneg lo hi],
                  rfl, hvc, hvbox, ?_, hvone, hvzero⟩
                intro x hx
                exact abs_le.mpr (hvbox (subset_tsupport v hx))
          exact ⟨Vlog,Alog,hbox,hone⟩) (by
          intro eta heta hi Alog window
          let R : ℝ := 2 + |hi| + |Alog| + |window|
          have hR : 1 ≤ R := by
            linarith [abs_nonneg hi, abs_nonneg Alog, abs_nonneg window]
          refine ⟨2 + Real.exp (R / eta), by linarith [Real.exp_pos (R / eta)], ?_⟩
          intro Z hZ
          have hZtwo : 2 ≤ Z := by linarith [Real.exp_pos (R / eta)]
          have hZpos : 0 < Z := by linarith
          have hlog := Real.log_le_log (Real.exp_pos (R / eta)) (by linarith)
          rw [Real.log_exp] at hlog
          have hRlog : R ≤ Real.log Z * eta := (div_le_iff₀ heta).mp hlog
          have hpow : Real.exp R ≤ Z ^ eta := by
            rw [Real.rpow_def_of_pos hZpos]
            exact Real.exp_le_exp.mpr hRlog
          have hexp : Real.exp 1 ≤ Z ^ eta :=
            (Real.exp_le_exp.mpr hR).trans hpow
          refine ⟨hZtwo, (by linarith [Real.add_one_le_exp 1] : 2 ≤ Real.exp 1).trans
            hexp, hexp, by nlinarith, (show hi ≤ R by grind).trans ((by linarith [Real.add_one_le_exp R] : R ≤ Real.exp R).trans hpow), ?_, ?_⟩
          · apply (Real.exp_le_exp.mpr ?_).trans hpow
            grind
          · apply (Real.exp_le_exp.mpr ?_).trans hpow
            grind) _ c cutoff eta K
              (by linarith) hc hcut hcutL hcutc heta heta1 hetac hetad n W lo hi hlo hhi hsW
      obtain ⟨degree,B,hB,h⟩:=h
      refine ⟨degree,B,hB,?_⟩
      intro q hq
      obtain ⟨C,Z₀,hC,hZ₀,h⟩:=h q hq
      refine ⟨C,Z₀,hC,hZ₀,?_⟩
      intro Z hZ D hD σ _ slots hslots lists H a hdis hH hP ha z hz hprod base hb hp
      have hmom:=h Z hZ D hD slots hslots lists H a hdis hH hP ha z hz hprod base hb hp
      let F:=InitialMeanSquare.outsideSquarefreeIdeals (OAI.CanonicalRowCompletion.reflectionExcludedPrimes q) D
      have hFa:=InitialMeanSquare.outsideSquarefree_admissible (OAI.CanonicalRowCompletion.reflectionExcludedPrimes q) D (OAI.CanonicalRowCompletion.reflectionExcludedPrimes_bad q)
      let:∀i:OAI.ConcretePrimeRowBridge.primePool F,(Ideal.span {OAI.CanonicalQuadraticSieve.poolPrimary F i}).IsMaximal:=fun i=>by rw [OAI.CanonicalQuadraticSieve.poolPrimary_span F hFa i];infer_instance
      apply canonical_rank_loss_le (OAI.CanonicalQuadraticSieve.poolPrimary F) (OAI.CanonicalQuadraticSieve.poolPrimary_ne_zero F hFa) (OAI.CanonicalQuadraticSieve.poolPrimary_coprime F hFa)
        (OAI.CanonicalQuadraticSieve.poolPrimary_good F hFa) Finset.univ base slots lists a W Z Mcap Fcap z c (rankLoss n eta) eps C K degree
        (by linarith) hC.le hloss.le
      exact canonical_rank_restrict (OAI.CanonicalQuadraticSieve.poolPrimary F) (OAI.CanonicalQuadraticSieve.poolPrimary_ne_zero F hFa) (OAI.CanonicalQuadraticSieve.poolPrimary_coprime F hFa)
        (OAI.CanonicalQuadraticSieve.poolPrimary_good F hFa) Finset.univ base slots lists a W Z Mcap (rankRowCap n cutoff)
        Fcap (rankTotalCap n (Fcap+1) eta) z c (rankMargin n c eta) (rankLoss n eta) C K degree hrow hcap hmargin hmom
