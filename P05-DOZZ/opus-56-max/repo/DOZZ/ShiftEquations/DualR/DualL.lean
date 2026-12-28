module

public import DOZZ.ShiftEquations.TwoPole.Frame
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import DOZZ.GMC.SharpMoments.CutoffConvergence
public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.ShiftEquations.Strip.CoulombBounds
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Complex.RealUpperTail
import DOZZ.Correlations.Continuity.UnitVolume
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
public import DOZZ.ShiftEquations.DualR.Segment
public import DOZZ.Statements.FourPoint.DualCrossingL
public import DOZZ.ShiftEquations.Strip.Representative

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} {γ : ℝ} [MeasurableSpace Ω] {f₁ : ℂ → ℂ} {P : Measure Ω} {f₂ f : ℂ → ℂ}
  {X : Ω → Distr} {f₃ : ℂ → ℂ} (hX : IsEquatorGFF P X) {t : ℂ} {α₂ α : ℝ} (h₁ : AnalyticAt ℂ f₁ t)
  (h₂ : AnalyticAt ℂ f₂ t) (h : AnalyticAt ℂ f t) (h₃ : AnalyticAt ℂ f₃ t)

/-- The general inversion constant `2^{-γ(α₂+α₃) q}`. -/
theorem frame_inversion_constant_gen (α₃ q : ℝ) :
    ENNReal.rpow (∏ k, ENNReal.rpow (ENNReal.ofReal ‖(![2, -2] : Fin 2 → ℂ) k‖)
      (-(γ * (![α₂, α₃] : Fin 2 → ℝ) k))) q =
      ENNReal.ofReal (2 ^ (-(γ * (α₂ + α₃) * q))) := by
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
  rw [show ‖(2 : ℂ)‖ = 2 by simp, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow, ENNReal.rpow_eq_pow,
    ← ENNReal.rpow_add _ _ (by simp) ENNReal.ofReal_ne_top, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos (by norm_num)]
  ring_nf

theorem frame_infSExp_gen (α₁ α₃ : ℝ) :
    -infSExp γ (![α₂, α₃] : Fin 2 → ℝ) α₁ = -sExp γ α₁ α₂ α₃ := by
  unfold infSExp sExp
  grind [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

include hX in
/-- **The structure constant through a finite frame.** -/
theorem unitVolumeStructureConstant_eq_nPoint (hγ : 0 < γ) (hγ2 : γ < 2) {M : Ω → Measure ℂ} (hM : IsGMCOf P X γ M) (α₁ α₃ : ℝ) :
    unitVolumeStructureConstant P M γ α₁ α₂ α₃ =
      2 ^ (γ * (α₂ + α₃) *  -sExp γ α₁ α₂ α₃ ) /
          nPointCoulombPrefactor ![α₁, α₂, α₃] ![0, 2, -2] *
        unitVolumeNPointCorrelation P M γ ![α₁, α₂, α₃] ![0, 2, -2] := by
  have hpref : 0 < nPointCoulombPrefactor ![α₁, α₂, α₃] ![0, 2, -2] := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs with hij
    · refine Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) _
      fin_cases i <;> fin_cases j
      all_goals first | (simp_all; done) | (simp_all; norm_num)
    positivity
  unfold unitVolumeStructureConstant unitVolumeNPointCorrelation
  rw [show nPointSExp γ _ = sExp γ α₁ α₂ α₃ by
      unfold nPointSExp sExp
      rw [Fin.sum_univ_three]
      simp, show ∫⁻ ω, rho γ _ α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P =
      ENNReal.ofReal (2 ^ (γ * (α₂ + α₃) *  -sExp γ α₁ α₂ α₃ )) *
        ∫⁻ ω, ENNReal.rpow _
          _ ∂P by
      rw [show ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) ![α₁, α₂, α₃] ![0, 2, -2] 0) _ ∂P = ENNReal.ofReal _ * ∫⁻ ω, rho γ _ α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P by
          have h1 := coulombMass_inv_moment_cons γ hγ ![α₂, α₃] hX hγ2 hM α₁ 0 ![2, -2] (by simp) (-sExp γ α₁ α₂ α₃)
          rw [frame_inversion_constant_gen, frame_inverse_roots] at h1
          simp_rw [coulombMass_cons_zero] at h1
          -- step 2: translation by `1/2`
          have h2 := coulombMass_affine_moment_inf hγ ![α₂, α₃] hX hγ2 hM α₁ ![1 / 2, -1 / 2] 1 (1 / 2) one_ne_zero
          rw [frame_infSExp_gen, frame_translate_roots, norm_one, Real.one_rpow, ENNReal.ofReal_one,
            one_mul] at h2
          -- step 3: inversion sends `α₃` to infinity
          have h3 := coulombMass_inv_moment_cons γ hγ ![α₂] hX hγ2 hM α₃ α₁ ![1] (by simp) (-sExp γ α₁ α₂ α₃)
          rw [show ENNReal.rpow .. = 1 by simp, one_mul, show (fun k => ((![1] : Fin 1 → ℂ) k)⁻¹) = ![1] by
              funext k
              simp] at h3
          have hswap ω : coulombMass .. =
       coulombMass γ _ (Fin.cons α₃ ![α₂]) (Fin.cons 0 ![1]) α₁ := coulombMass_swap (M ω) γ α₁ α₂ ..
          simp_rw [hswap] at h2
          -- step 4: the structure-constant mass
          have h4 : ∫⁻ ω, rho γ (M ω) α₁ α₂ α₃ ^ (-sExp γ α₁ α₂ α₃) ∂P =
              ∫⁻ ω, ENNReal.rpow (coulombMass γ (M ω) (Fin.cons α₁ ![α₂])
                (Fin.cons 0 ![1]) α₃) (-sExp γ α₁ α₂ α₃) ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [gmc_rho_eq_coulombMass_ae γ hX hγ hγ2 hM α₁ α₂ α₃] with ω hω
            simp_all
          have h0 :  ![α₁, α₂, α₃]  = Fin.cons α₁ _ := rfl
          have h0' : (![0, 2, _] : Fin 3 → ℂ) = Fin.cons 0 ![2, -2] := rfl
          rw [h0, h0', h1, ← h2, h3, ← h4], ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul], ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The three charges of the extended domain satisfy the `N`-point extended bounds. -/
theorem extendedSeibergN_of_extendedSeiberg3 {α₁ α₃ : ℝ} (h : ExtendedSeiberg3 γ α₁ α₂ α₃) : ExtendedSeibergN γ ![α₁, α₂, α₃] := by
  obtain ⟨h1, h2, h3, hs⟩ := h
  have hsN : -nPointSExp γ ![α₁, α₂, α₃] = -sExp γ α₁ α₂ α₃ := by
    unfold nPointSExp sExp
    rw [Fin.sum_univ_three]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · assumption
    · assumption
    assumption
  · grind
  · intro i
    rw [hsN]
    fin_cases i
    · simp_all
    · simp_all
    simp_all

theorem distinct_pole_frame : ∀ i j : Fin 3, i ≠ j →
    (![0, 2, -2] : Fin 3 → ℂ) i ≠ (![0, 2, -2] : Fin 3 → ℂ) j := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | (simp_all; done) | (simp_all; norm_num)

theorem continuous_nPointCoulombPrefactor_pole_frame :
    Continuous fun α : Fin 3 → ℝ => nPointCoulombPrefactor α ![0, 2, -2] := by
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  split_ifs with hij
  · exact continuous_const.rpow (by fun_prop)
      fun _ => Or.inl (norm_pos_iff.mpr (sub_ne_zero.mpr (distinct_pole_frame i j (ne_of_lt hij)))).ne'
  fun_prop

include hX in
/-- **Joint continuity of the unit-volume structure constant** (last conjunct of
`DOZZ.reflection_endpoint_and_gamma_continuity`). -/
theorem continuousOn_unitVolumeStructureConstant {M : ℝ → Ω → Measure ℂ} (hM : ∀ γ, 0 < γ → γ < 2 → IsGMCOf P X γ (M γ)) {K : Set (ℝ × (Fin 3 → ℝ))} (hK : IsCompact K) (hKdom : ∀ q ∈ K, 0 < q.1 ∧ q.1 < 2 ∧ ExtendedSeiberg3 q.1 (q.2 0) (q.2 1) (q.2 2)) :
    ContinuousOn (fun q => unitVolumeStructureConstant P (M q.1) q.1 (q.2 0) (q.2 1) (q.2 2))
      K := by
  have hγne : ∀ q _, _ := fun q hq => (hKdom q hq).1.ne'
  have hQc : ContinuousOn (fun q  => Q q.1) K := by
    unfold Q
    fun_prop
  refine (((continuousOn_const.rpow ((show Continuous fun q  => q.1 * (q.2 1 + q.2 2) by fun_prop).continuousOn.mul (show ContinuousOn (fun q  => sExp q.1 (q.2 0) (q.2 1) (q.2 2)) K by
      unfold sExp
      fun_prop).neg) fun _ _ => Or.inl two_ne_zero).div
             (continuous_nPointCoulombPrefactor_pole_frame.comp continuous_snd).continuousOn
             fun q _ => (show 0 < nPointCoulombPrefactor q.2 _ by
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
      split_ifs with hij
      · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
          (distinct_pole_frame i j (ne_of_lt hij)))) _
      positivity).ne').mul (unitVolumeNPoint_jointly_continuous_parameters (N := 3) hX _ le_rfl M distinct_pole_frame K hK (fun q hq => ⟨(hKdom q hq).1, (hKdom q hq).2.1, by
          rw [← WeierstrassCurve.Jacobian.fin3_def q.2]
          apply extendedSeibergN_of_extendedSeiberg3 <;> grind⟩) fun q hq => hM q.1 (hKdom q hq).1 (hKdom q hq).2.1)).congr fun q hq => ?_
  exact unitVolumeStructureConstant_eq_nPoint (α₂ := q.2 1) hX (hKdom q hq).1 (hKdom q hq).2.1 (hM q.1 (hKdom q hq).1 (hKdom q hq).2.1) _ _

/-- `c - 1` for the dual crossing coefficient. -/
def dualArg₁ (γ : ℝ) (ε : ℂ) : ℂ := 2 * (ε - Q γ) / γ

/-- `c - a - b + 1` for the dual crossing coefficient. -/
def dualArg₂ (γ : ℝ) (α : ℂ) : ℂ := 2 + 4 / (γ : ℂ) ^ 2 - 2 * α / γ

/-- `c - a` for the dual crossing coefficient. -/
def dualArg₃ (γ : ℝ) (ε α α' : ℂ) : ℂ := 1 + 2 / (γ : ℂ) ^ 2 + (ε - α - α') / γ

/-- `c - b` for the dual crossing coefficient. -/
def dualArg₄ (γ : ℝ) (ε α α' : ℂ) : ℂ := -2 / (γ : ℂ) ^ 2 + (ε - α + α') / γ

/-- The complex coefficient of the second dual crossing seed. -/
def dualLC (γ : ℝ) (ε α α' : ℂ) : ℂ :=
  lFun (dualArg₁ γ ε) * lFun (dualArg₂ γ α) /
    (lFun (dualArg₃ γ ε α α') * lFun (dualArg₄ γ ε α α'))

include h

theorem analyticAt_dualArg₁_comp :
    AnalyticAt ℂ (fun s => dualArg₁ γ (f s)) t := by
  unfold dualArg₁
  fun_prop

theorem analyticAt_dualArg₂_comp :
    AnalyticAt ℂ (fun s => dualArg₂ γ (f s)) t := by
  unfold dualArg₂
  fun_prop

omit h

include h₁ h₂ h₃

theorem analyticAt_dualArg₃_comp :
    AnalyticAt ℂ (fun s => dualArg₃ γ (f₁ s) (f₂ s) (f₃ s)) t := by
  unfold dualArg₃
  fun_prop

theorem analyticAt_dualArg₄_comp :
    AnalyticAt ℂ (fun s => dualArg₄ γ (f₁ s) (f₂ s) (f₃ s)) t := by
  unfold dualArg₄
  fun_prop

/-- **The complex coefficient is meromorphic along analytic curves.** -/
theorem meromorphicAt_dualLC_comp :
    MeromorphicAt (fun s => dualLC γ (f₁ s) (f₂ s) (f₃ s)) t := ((meromorphicAt_lFun_comp (analyticAt_dualArg₁_comp h₁)).fun_mul
                                                            (meromorphicAt_lFun_comp (analyticAt_dualArg₂_comp h₂))).fun_div
                                                            ((meromorphicAt_lFun_comp (analyticAt_dualArg₃_comp h₁ h₂ h₃)).fun_mul
                                                              (meromorphicAt_lFun_comp (analyticAt_dualArg₄_comp h₁ h₂ h₃)))

/-- **The complex coefficient is analytic along analytic curves** where `Γ` is analytic at the two
numerator arguments and at one minus the two denominator arguments. -/
theorem analyticAt_dualLC_comp (g₁ : AnalyticAt ℂ Complex.Gamma (dualArg₁ γ (f₁ t))) (g₂ : AnalyticAt ℂ Complex.Gamma (dualArg₂ γ (f₂ t))) (g₃ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₃ γ (f₁ t) (f₂ t) (f₃ t))) (g₄ : AnalyticAt ℂ Complex.Gamma (1 - dualArg₄ γ (f₁ t) (f₂ t) (f₃ t))) :
    AnalyticAt ℂ (fun s => dualLC γ (f₁ s) (f₂ s) (f₃ s)) t := by
  rw [show (fun s => dualLC ..) = fun s =>
      lFun _ * lFun (dualArg₂ ..) *
        (lFun (dualArg₃ ..))⁻¹ *
        (lFun (dualArg₄ ..))⁻¹ by
      funext s
      unfold dualLC
      ring]
  exact (((analyticAt_lFun_comp _ (analyticAt_dualArg₁_comp h₁) g₁).mul
    (analyticAt_lFun_comp _ (analyticAt_dualArg₂_comp h₂) g₂)).mul
    (analyticAt_inv_lFun_comp _ (analyticAt_dualArg₃_comp h₁ h₂ h₃) g₃)).mul
    (analyticAt_inv_lFun_comp _ (analyticAt_dualArg₄_comp h₁ h₂ h₃) g₄)

omit h₁ h₂ h₃

theorem dualArg₂_ofReal :
    dualArg₂ γ α = (2 + 4 / γ ^ 2 - 2 * α / γ : ℝ) := by
  unfold dualArg₂
  simp

theorem one_sub_dualArg₃_ofReal (ε α' : ℝ) :
    1 - dualArg₃ γ ε α α' = (-2 / γ ^ 2 - (ε - α - α') / γ : ℝ) := by
  unfold dualArg₃
  push_cast
  ring

theorem one_sub_dualArg₄_ofReal (ε α' : ℝ) :
    1 - dualArg₄ γ ε α α' = (1 + 2 / γ ^ 2 - (ε - α + α') / γ : ℝ) := by
  unfold dualArg₄
  push_cast
  ring

end DOZZ.Proofs
