/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Coupling.SkeletonDensity
public import DOZZ.Brownian.Barrier.GaussianTilting

/-! # Radial endpoint profiles for entire finite histories -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology Classical

namespace DOZZ.Proofs

/-- The spherical average of the longitudinal exponential, with its continuous zero value. -/
noncomputable def radialAngularFactor (a r : ℝ) : ℝ :=
  if a * r = 0 then 1 else Real.sinh (a * r) / (a * r)

/-- At zero tilt every direction has likelihood one. -/
theorem radialAngularFactor_zero (r : ℝ) : radialAngularFactor 0 r = 1 := by
  simp only [radialAngularFactor, zero_mul, ite_true]

/-- For a nonzero tilt and positive radius the angular average is the literal sinh quotient. -/
theorem radialAngularFactor_of_ne_zero (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    radialAngularFactor a r = Real.sinh (a * r) / (a * r) := by
  simp only [radialAngularFactor, mul_ne_zero ha hr, ite_false]

/-- The terminal radial likelihood for the drifted norm skeleton. -/
noncomputable def radialTerminalLikelihood (a t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a ^ 2 * t / 2)) * ENNReal.ofReal (radialAngularFactor a r)

/-- The terminal radial likelihood is measurable on the whole real state carrier. -/
theorem measurable_radialTerminalLikelihood (a t : ℝ) : Measurable (radialTerminalLikelihood a t) :=
  measurable_const.mul
    (Measurable.ite (measurableSet_eq_fun (measurable_const.mul measurable_id) measurable_const)
      measurable_const (((measurable_const.mul measurable_id).sinh).div (measurable_const.mul measurable_id))).ennreal_ofReal

/-- The full drifted radial product test has the averaged terminal likelihood. -/
theorem rogersPitman_radial_product_terminal_likelihood (n : ℕ) (a : ℝ)
    (times : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → ℝ → ℝ≥0∞)
    (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ V, (∏ i, f i ‖rogersPitmanVectorAt a V (times i)‖) ∂wienerTripleMeasure) =
    ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
      radialTerminalLikelihood a (times (Fin.last n)) ‖wienerVectorEval (times (Fin.last n)) V‖
        ∂wienerTripleMeasure := by
  have hmAng : Measurable (radialAngularFactor a) :=
    Measurable.ite (measurableSet_eq_fun (measurable_const.mul measurable_id) measurable_const)
      measurable_const (((measurable_const.mul measurable_id).sinh).div (measurable_const.mul measurable_id))
  have hmProd {m : ℕ} (ts : Fin m → ℝ≥0) (fs : Fin m → ℝ → ℝ≥0∞) (hfs : ∀ i, Measurable (fs i)) :
      Measurable (fun V : BrownianTriple => ∏ i, fs i ‖wienerVectorEval (ts i) V‖) :=
    Finset.measurable_prod Finset.univ fun i _ => (hfs i).comp (measurable_wienerVectorEval (ts i)).norm
  -- Step 1: Finite-horizon Gaussian tilt of the Wiener triple
  let drift (V : BrownianTriple) : BrownianTriple := fun i => if i = 0 then driftedBrownianPath a (V i) else V i
  have hmDrift : Measurable drift := measurable_pi_iff.mpr fun i => by
    dsimp only [drift]; split_ifs
    · exact continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))
    · exact measurable_pi_apply i
  have hT : times (Fin.last n) ≠ 0 := (hpos _).ne'
  set T := times (Fin.last n)
  have htilt : (∫⁻ V, (∏ i, f i ‖rogersPitmanVectorAt a V (times i)‖) ∂wienerTripleMeasure) =
      ∫⁻ V, brownianGaussianLikelihood a T (V 0 T) * (∏ i, f i ‖wienerVectorEval (times i) V‖) ∂wienerTripleMeasure := by
    let F : BrownianTriple → ℝ≥0∞ := fun V => ∏ i, f i ‖wienerVectorEval (times i) V‖
    have hF : Measurable F := hmProd times f hf
    have hstopF (V : BrownianTriple) : F (wienerTripleStop T V) = F V := by
      simpa [F, wienerRadialSamples] using congrArg (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i))
        (wienerRadialSamples_stop times V fun i => hmono.monotone (Fin.le_last i))
    have hdriftF (V : BrownianTriple) : F (drift V) = ∏ i, f i ‖rogersPitmanVectorAt a V (times i)‖ := by
      refine Finset.prod_congr rfl fun i _ => congrArg (f i) (congrArg norm ?_)
      apply WithLp.ofLp_injective 2; funext j
      dsimp only [wienerVectorEval, drift, rogersPitmanVectorAt]
      split_ifs <;> simp only [driftedBrownianPath, ContinuousMap.coe_mk, add_zero]
    simp_rw [← hdriftF, ← hstopF]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => BrownianPath) 0
    have he := measurePreserving_piFinSuccAbove (α := fun _ : Fin 3 => BrownianPath) (fun _ : Fin 3 => wienerPathMeasure) 0
    have hmL := hF.comp ((measurable_wienerTripleStop T).comp hmDrift)
    have hmR : Measurable (fun V : BrownianTriple => brownianGaussianLikelihood a T (V 0 T) * F (wienerTripleStop T V)) :=
      ((measurable_brownianGaussianLikelihood a T).comp ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply 0))).mul
        (hF.comp (measurable_wienerTripleStop T))
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun V => F (wienerTripleStop T (drift V))),
      ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun V => brownianGaussianLikelihood a T (V 0 T) * F (wienerTripleStop T V)),
      lintegral_prod_symm _ (show Measurable (fun p => F (wienerTripleStop T (drift (e.symm p)))) from hmL.comp e.symm.measurable).aemeasurable,
      lintegral_prod_symm _ (show Measurable (fun p => brownianGaussianLikelihood a T (e.symm p 0 T) * F (wienerTripleStop T (e.symm p))) from hmR.comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun W => ?_
    let tail := fun i : Fin 2 => stopBrownianPath (W i) T
    have hstop (p : BrownianPath) : wienerTripleStop T (e.symm (p, W)) = e.symm (stopBrownianPath p T, tail) := by
      funext i; refine Fin.cases (by simp [e, wienerTripleStop, tail]) (fun j => by simp [e, wienerTripleStop, tail]) i
    have hdrift (p : BrownianPath) : drift (e.symm (p, W)) = e.symm (driftedBrownianPath a p, W) := by
      funext i; refine Fin.cases (by simp [e, drift]) (fun j => by simp [e, drift]) i
    simp_rw [hdrift, hstop, show ∀ p : BrownianPath, e.symm (p, W) 0 = p from fun p => by simp [e]]
    exact brownianFiniteTilt_stoppedPath_lintegral wienerPathMeasure wienerPathMeasure_isBrownian.toIsPreBrownianReal a T hT
      (fun p => F (e.symm (p, tail))) (hF.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  -- Step 2: Radial endpoint profile induction
  have hprof : ∀ (m : ℕ) (ts : Fin (m + 1) → ℝ≥0) (fs : Fin (m + 1) → ℝ → ℝ≥0∞),
      (∀ i, 0 < ts i) → StrictMono ts → (∀ i, Measurable (fs i)) →
      ∃ u : ℝ → ℝ≥0∞, Measurable u ∧ ∀ (H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞), Measurable H →
        (∫⁻ V, (∏ i, fs i ‖wienerVectorEval (ts i) V‖) * H (wienerVectorEval (ts (Fin.last m)) V) ∂wienerTripleMeasure) =
        ∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ * H z := by
    intro m; induction m with
    | zero =>
      intro ts fs hp _ hfs
      refine ⟨fun r => fs 0 r * (ENNReal.ofReal (radialGaussianConstant (ts 0)) *
          ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * (ts 0 : ℝ))))),
        (hfs 0).mul (measurable_const.mul (by fun_prop)), fun H hH => ?_⟩
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.last_zero]
      have hfu : Measurable (fun z : EuclideanSpace ℝ (Fin 3) => fs 0 ‖z‖ * H z) := ((hfs 0).comp continuous_norm.measurable).mul hH
      rw [← lintegral_map hfu (measurable_wienerVectorEval (ts 0)), (wienerVectorEval_hasLaw (ts 0)).map_eq,
        lintegral_radialGaussianVectorMeasure (ts 0) (hp 0) _ hfu]
      exact lintegral_congr fun z => by change _ = (fs 0 ‖z‖ * _) * H z; ac_rfl
    | succ m ih =>
      intro ts fs hp hmo hfs
      let past := Fin.init ts; let fp := Fin.init fs
      let s := ts (Fin.last m).castSucc; let dt := ts (Fin.last (m + 1)) - s
      have hlt : s < ts (Fin.last (m + 1)) := hmo (Fin.castSucc_lt_last _)
      have hdt : 0 < dt := tsub_pos_iff_lt.mpr hlt
      have hsum : s + dt = ts (Fin.last (m + 1)) := add_tsub_cancel_of_le hlt.le
      obtain ⟨u, hu, hpr⟩ := ih past fp (fun i => hp i.castSucc) (hmo.comp Fin.strictMono_castSucc) (fun i => hfs i.castSucc)
      have haxis : Measurable (radialAxisVector : ℝ → EuclideanSpace ℝ (Fin 3)) :=
        (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => by split_ifs <;> fun_prop)
      refine ⟨fun r => fs (Fin.last (m + 1)) r * radialHeatConvolution dt u (radialAxisVector r),
        (hfs _).mul ((measurable_radialHeatConvolution dt u hu).comp haxis), fun H hH => ?_⟩
      have hmk := wienerVector_deterministic_markov_lintegral s dt
        (fun p : BrownianTriple × EuclideanSpace ℝ (Fin 3) =>
          (∏ i, fp i ‖wienerVectorEval (past i) p.1‖) * (fs (Fin.last (m + 1)) ‖p.2‖ * H p.2))
        (((hmProd past fp fun i => hfs i.castSucc).comp measurable_fst).mul (((hfs _).comp measurable_snd.norm).mul (hH.comp measurable_snd)))
      dsimp only at hmk
      simp_rw [wienerVectorEval_stop_of_le _ _ (fun i => hmo.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))), hsum] at hmk
      rw [show (∫⁻ V, (∏ i, fs i ‖wienerVectorEval (ts i) V‖) * H (wienerVectorEval (ts (Fin.last (m + 1))) V) ∂wienerTripleMeasure) =
          ∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) * (fs (Fin.last (m + 1)) ‖wienerVectorEval (ts (Fin.last (m + 1))) V‖ *
            H (wienerVectorEval (ts (Fin.last (m + 1))) V)) ∂wienerTripleMeasure from
          lintegral_congr fun V => by rw [Fin.prod_univ_castSucc]; exact mul_assoc _ _ _, hmk]
      let K (z : EuclideanSpace ℝ (Fin 3)) := ∫⁻ w, fs (Fin.last (m + 1)) ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure dt
      have hK : Measurable K := Measurable.lintegral_prod_right
        (((hfs _).comp (measurable_fst.add measurable_snd).norm).mul (hH.comp (measurable_fst.add measurable_snd)))
      have hfac : (∫⁻ V, ∫⁻ w, (∏ i, fp i ‖wienerVectorEval (past i) V‖) *
            (fs (Fin.last (m + 1)) ‖wienerVectorEval s V + w‖ * H (wienerVectorEval s V + w)) ∂radialGaussianVectorMeasure dt ∂wienerTripleMeasure) =
          ∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) * K (wienerVectorEval s V) ∂wienerTripleMeasure :=
        lintegral_congr fun V => lintegral_const_mul _ (((hfs _).comp (measurable_const.add measurable_id).norm).mul
          (hH.comp (measurable_const.add measurable_id)))
      rw [hfac, hpr K hK]
      have hfu : Measurable (fun w : EuclideanSpace ℝ (Fin 3) => fs (Fin.last (m + 1)) ‖w‖ * H w) :=
        ((hfs _).comp continuous_norm.measurable).mul hH
      have hinner (z : EuclideanSpace ℝ (Fin 3)) : K z = ∫⁻ w, radialGaussianVectorDensity dt (w - z) * (fs (Fin.last (m + 1)) ‖w‖ * H w) := by
        rw [← lintegral_map hfu (continuous_const.add continuous_id).measurable,
          radialGaussianVectorMeasure_add_map_eq_density z dt hdt,
          lintegral_withDensity_eq_lintegral_mul volume ((measurable_radialGaussianVectorDensity dt).comp (measurable_id.sub_const z)) hfu]; rfl
      simp_rw [hinner]
      calc _ = ∫⁻ z, ∫⁻ w, (u ‖z‖ * radialGaussianVectorDensity dt (w - z)) * (fs (Fin.last (m + 1)) ‖w‖ * H w) :=
              lintegral_congr fun z => by
                rw [← lintegral_const_mul _ (((measurable_radialGaussianVectorDensity dt).comp (measurable_id.sub_const z)).mul hfu)]
                simp only [mul_assoc]
        _ = ∫⁻ w, ∫⁻ z, (u ‖z‖ * radialGaussianVectorDensity dt (w - z)) * (fs (Fin.last (m + 1)) ‖w‖ * H w) :=
              lintegral_lintegral_swap (((hu.comp measurable_fst.norm).mul (measurable_radialGaussianVectorDensity_sub dt)).mul
                (hfu.comp measurable_snd)).aemeasurable
        _ = _ := lintegral_congr fun w => by
              rw [lintegral_mul_const _ ((hu.comp continuous_norm.measurable).mul
                ((measurable_radialGaussianVectorDensity dt).comp (measurable_const.sub measurable_id))),
                show (∫⁻ z, u ‖z‖ * radialGaussianVectorDensity dt (w - z)) = radialHeatConvolution dt u w by
                  simp_rw [mul_comm (u _)]; exact lintegral_radial_heat_density_reverse dt hdt u hu w,
                radialHeatConvolution_eq_of_norm_eq dt hdt u hu w (radialAxisVector ‖w‖)
                  (by rw [norm_radialAxisVector, abs_of_nonneg (norm_nonneg _)])]; ac_rfl
  -- Step 3: Cylindrical angular averaging + combining
  obtain ⟨u, hu, hpr⟩ := hprof n times f hpos hmono hf
  have hang : (∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * ENNReal.ofReal (Real.exp (a * V 0 T)) ∂wienerTripleMeasure) =
      ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval T V‖) ∂wienerTripleMeasure := by
    rw [hpr (fun z => ENNReal.ofReal (Real.exp (a * WithLp.ofLp z 0))) (by fun_prop),
      hpr (fun z => ENNReal.ofReal (radialAngularFactor a ‖z‖)) ((hmAng.comp continuous_norm.measurable).ennreal_ofReal)]
    by_cases ha : a = 0
    · subst a; simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, radialAngularFactor_zero, mul_one]
    · rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp ((hu.comp continuous_norm.measurable).mul (by fun_prop)),
        ← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp ((hu.comp continuous_norm.measurable).mul ((hmAng.comp continuous_norm.measurable).ennreal_ofReal)),
        lintegral_three_radial_exp u hu a ha]
      change _ = ∫⁻ z : Fin 3 → ℝ, (fun r => u r * ENNReal.ofReal (radialAngularFactor a r)) ‖WithLp.toLp 2 z‖
      rw [lintegral_three_radial_zero _ (hu.mul hmAng.ennreal_ofReal)]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hnn : 0 ≤ radialAngularFactor a r := by
        rw [radialAngularFactor_of_ne_zero a r ha hr.ne', div_mul_eq_div_div]
        exact div_nonneg (sinh_div_nonneg_longitudinal a r ha hr.le) hr.le
      dsimp only; rw [mul_assoc, ← ENNReal.ofReal_mul hnn]; congr 2
      rw [radialAngularFactor_of_ne_zero a r ha hr.ne']; field_simp
  let c := ENNReal.ofReal (Real.exp (-a ^ 2 * (T : ℝ) / 2))
  rw [htilt]
  calc _ = c * ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * ENNReal.ofReal (Real.exp (a * V 0 T)) ∂wienerTripleMeasure := by
          rw [← lintegral_const_mul c ((hmProd times f hf).mul
            ((show Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (a * x))) from by fun_prop).comp
              ((ContinuousMap.measurable_eval T).comp (measurable_pi_apply 0))))]
          exact lintegral_congr fun V => by
            dsimp only [brownianGaussianLikelihood, c]
            rw [show a * V 0 T - a ^ 2 * (T : ℝ) / 2 = (-a ^ 2 * (T : ℝ) / 2) + a * V 0 T by ring,
              Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; ac_rfl
    _ = c * ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) * ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval T V‖) ∂wienerTripleMeasure := by rw [hang]
    _ = _ := by
          rw [← lintegral_const_mul c ((hmProd times f hf).mul ((hmAng.comp (measurable_wienerVectorEval T).norm).ennreal_ofReal))]
          exact lintegral_congr fun V => by dsimp only [radialTerminalLikelihood, c]; ac_rfl

end DOZZ.Proofs
