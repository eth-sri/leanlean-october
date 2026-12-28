module

public import DOZZ.Correlations.Analytic.StructureConstantHolomorphic
public import DOZZ.FourPoint.BPZ.GammaAnalytic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.Analysis.Complex.CauchyIntegral
public import DOZZ.Statements.Correlations.ComplexifyNCharges
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.FourPoint.ReflectedOuter.ZeroMassRelations
import DOZZ.FourPoint.Reflected.IndependentRegroup
import DOZZ.FourPoint.Fusion.KRVRestrictedFusion
public import DOZZ.Statements.FourPoint.FourPointT

public section

open MeasureTheory Filter Topology Set

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {γ : ℝ}
  {M : Ω → Measure ℂ} {μ : ℝ} (hγ : 0 < γ) {α₂ α₃ α₁ : ℝ} (hX : IsEquatorGFF P X) (hμ : 0 < μ)
  (hα₂ : α₂ < Q γ) (hM : IsGMCOf P X γ M) (hα₃ : α₃ < Q γ)

include hγ hX hμ hM

/-- The structure constant is real-analytic in the first charge on the extended Seiberg domain
with a positive Seiberg exponent. -/
theorem bpz_analyticAt_structureConstant (hγ2 : γ < 2) (h : ExtendedSeiberg3 γ α₁ α₂ α₃) (hs : 0 < sExp γ α₁ α₂ α₃) :
    AnalyticAt ℝ (fun t => structureConstant P M γ μ t α₂ α₃) α₁ := by
  rw [show (fun t => structureConstant ..) = fun t =>
      Real.exp _ * Real.Gamma _ *
        unitVolumeStructureConstant .. by
      funext t
      rw [show ∀ (P : Measure Ω) (M : Ω → Measure ℂ) (γ μ α₁ α₂ α₃ : ℝ), structureConstant P M γ μ α₁ α₂ α₃ = μ ^ (-sExp γ α₁ α₂ α₃) * Real.Gamma (sExp γ α₁ α₂ α₃) * unitVolumeStructureConstant P M γ α₁ α₂ α₃ by
          grind [structureConstant, unitVolumeStructureConstant], Real.rpow_def_of_pos hμ]]
  have haff : AnalyticAt ℝ (fun t => sExp γ t α₂ α₃) α₁ := by
    unfold sExp
    fun_prop
  exact ((analyticAt_rexp.comp (analyticAt_const.mul haff.neg)).mul (AnalyticAt.comp  (f := fun t => sExp ..)
                     (bpz_analyticAt_real_Gamma (by grind)) haff)).mul
    (by
      obtain ⟨V, hVo, hVmem, f, hf, hfeq⟩ :=
        unitVolumeStructureConstant_holomorphic_near_extended_domain hX hγ hγ2 hM
      set e : ℂ →  Fin 3 → ℂ  := fun τ => ![τ, α₂, α₃] with he_def
      have he (t : ℝ) : e t = _ := (show complexifyNCharges ![t, α₂, α₃] = ![(t : ℂ), (α₂ : ℂ), (α₃ : ℂ)] by
                    funext i
                    fin_cases i <;> rfl).symm
      have hediff : Differentiable ℂ e := by
        rw [he_def]
        refine differentiable_pi.mpr fun i => ?_
        fin_cases i
        · simp
        · simp
        simp
      have hmem : (α₁ : ℂ) ∈ e ⁻¹' V := by
        rw [Set.mem_preimage, he]
        exact hVmem _ h
      refine ((Complex.reCLM.analyticAt _).comp ((((hf.comp hediff.differentiableOn fun τ hτ => hτ).analyticAt ((hVo.preimage hediff.continuous).mem_nhds hmem)).restrictScalars ).comp (Complex.ofRealCLM.analyticAt α₁))).congr ?_
      filter_upwards [(show ∀ᶠ t in 𝓝 α₁, ExtendedSeiberg3 γ t α₂ α₃ by
          obtain ⟨h1, h2, h3, h4⟩ := h
          have hm : ContinuousAt (fun t => min (4 / γ ^ 2) (min (2 / γ * (Q γ - t))
              (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃))))) α₁ := by
            fun_prop
          filter_upwards [continuousAt_id.eventually_lt continuousAt_const h1,
            (show ContinuousAt (fun t => -sExp γ t α₂ α₃) α₁ by
              unfold sExp
              fun_prop).eventually_lt hm h4] with t ht1 ht4
          exact ⟨ht1, h2, h3, ht4⟩)] with t ht
      have hval := hfeq ![t, α₂, α₃] ht
      simp_all)

include hα₂ hα₃

omit hX hμ hM in
/-- On the unreflected domain all ten Gamma arguments of the coefficient ratio are positive. -/
theorem bpz_gauss_args_pos {t : ℝ} (hlo : γ / 2 < t) (hhi : t < 2 / γ) (hs : 2 * Q γ + γ / 2 < t + α₂ + α₃) :
    let a := gaussParameterA γ (γ / 2) t α₂ α₃
    let b := gaussParameterB γ (γ / 2) t α₂ α₃
    let c := gaussParameterC γ (γ / 2) t
    0 < c ∧ 0 < 1 - a ∧ 0 < 1 - b ∧ 0 < a - c + 1 ∧ 0 < b - c + 1 ∧ 0 < 2 - c ∧
      0 < c - a ∧ 0 < c - b ∧ 0 < a ∧ 0 < b := by
  intro a b c
  obtain ⟨ha, hb, hc⟩ :=  show gaussParameterA γ (γ / 2) t α₂ α₃ = -(γ / 4) * (Q γ + γ - t - α₂ - α₃) - 1 / 2 ∧ gaussParameterB γ (γ / 2) t α₂ α₃ = -(γ / 4) * (Q γ - t - α₂ + α₃) + 1 / 2 ∧ gaussParameterC .. = 1 - γ / 2 * (Q γ - t) by
      refine ⟨?_, ?_, ?_⟩
      · unfold gaussParameterA; ring
      · unfold gaussParameterB; ring
      rfl 
  have hQ : Q γ = 2 / γ + γ / 2 := rfl
  have hγQ : γ * Q γ = 2 + γ ^ 2 / 2 := by grind
  have ht2 : γ * t < 2 := by
    nlinarith
  have ht1 : γ ^ 2 / 2 < γ * t := by
    nlinarith
  have hα₂γ : γ < α₂ := by
    linarith
  have hα₃γ : γ < α₃ := by
    linarith
  have hsum : γ * (t + α₂ + α₃) > 2 * (γ * Q γ) + γ ^ 2 / 2 := by
    nlinarith
  have hγsq : γ ^ 2 < 4 := by linarith
  simp only [a, b, c, ha, hb, hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hγQ, ht2, ht1, hsum,  mul_lt_mul_of_pos_left hα₂ hγ ,  mul_lt_mul_of_pos_left hα₃ hγ ,  mul_lt_mul_of_pos_left hα₂γ hγ ,  mul_lt_mul_of_pos_left hα₃γ hγ , hγsq, sq_nonneg γ, hγ]

/-- **The shift relation for `γ² < 2`.** -/
theorem bpz_shift_small_gamma {H : ℂ → ℂ → ℂ → ℂ → ℂ} (hH : IsGaussHypergeometricFamily H) (hγsq : γ ^ 2 < 2) (hαlo : γ / 2 < α₁) (hαhi : α₁ < 2 / γ) (hs : 2 * Q γ + γ / 2 < α₁ + α₂ + α₃) (hdiag : ∀ t , γ / 2 < t → t < 2 / γ → 2 * Q γ + γ / 2 < t + α₂ + α₃ →
      ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) t α₂ α₃ z =
        structureConstant P M γ μ (t - γ / 2) α₂ α₃ *
          (‖gaussFMinus H (gaussParameterA γ (γ / 2) t α₂ α₃)
              (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2 +
            gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃)
                (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) *
              ‖gaussFPlus H (gaussParameterA γ (γ / 2) t α₂ α₃)
                (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2)) :
    gaussCoefficientRatio (gaussParameterA γ (γ / 2) α₁ α₂ α₃)
        (gaussParameterB γ (γ / 2) α₁ α₂ α₃) (gaussParameterC γ (γ / 2) α₁) *
          structureConstant P M γ μ (α₁ - γ / 2) α₂ α₃ =
        -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * α₁)).re *
          structureConstant P M γ μ (α₁ + γ / 2) α₂ α₃ := by
  have hγ2 : γ < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two (by linarith)
  set J : Set ℝ := {t | γ / 2 < t ∧ t < 2 / γ ∧ 2 * Q γ + γ / 2 < t + α₂ + α₃} with hJ
  have hL : AnalyticOnNhd ℝ _ J := fun t ht =>
    (show AnalyticAt ℝ (fun t => gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃) (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) * structureConstant P M γ μ (t - γ / 2) α₂ α₃) t by
      have hlo := ht.1
      have hhi := ht.2.1
      have hs := ht.2.2
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        bpz_gauss_args_pos hγ hα₂ hα₃ hlo hhi hs
      have hA : AnalyticAt ℝ (fun t => gaussParameterA γ (γ / 2) t α₂ α₃) t := by
        unfold gaussParameterA
        fun_prop
      have hB : AnalyticAt ℝ (fun t => gaussParameterB γ (γ / 2) t α₂ α₃) t := by
        unfold gaussParameterB
        fun_prop
      have hρ := bpz_analyticAt_gaussCoefficientRatio hA hB (by
          unfold gaussParameterC
          fun_prop) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have hES : ExtendedSeiberg3 γ (t - γ / 2) α₂ α₃ ∧ 0 < sExp γ (t - γ / 2) α₂ α₃ := by
        have hsE : 0 < sExp γ (t - γ / 2) α₂ α₃ := by
          unfold sExp
          bound
        have hmin : 0 < min (4 / γ ^ 2) (min (2 / γ * (Q γ - (t - γ / 2)))
            (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃)))) := by
          bound
        refine ⟨⟨?_, hα₂, hα₃, by linarith⟩, hsE⟩
        linarith
      have hCm := bpz_analyticAt_structureConstant hγ hX hμ hM hγ2 hES.1 hES.2
      fun_prop)
  set lo : ℝ := max (γ / 2 + 1 / γ) (2 * Q γ + γ / 2 - α₂ - α₃) with hlo
  have hlo2 : lo < 2 / γ := by
    refine max_lt ?_ (by linarith)
    rw [show γ / 2 + 1 / γ = (γ * γ + 2) / (2 * γ) by field_simp, show 2 / γ = 4 / (2 * γ) by ring]
    bound
  set t₀ : ℝ := (lo + 2 / γ) / 2 with ht₀
  have hKRV : ∀ t, lo < t → t < 2 / γ → t ∈ J ∧ γ / 2 + 1 / γ < t := by
    grind
  have ht₀mem : lo < t₀ ∧ t₀ < 2 / γ := ⟨by linarith, by linarith⟩
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq (fun t ht =>
   (show AnalyticAt ℝ (fun t => -μ * (planarGaussConstant (γ ^ 2 / 2) (γ * t)).re * structureConstant P M γ μ (t + γ / 2) α₂ α₃) t by
      have hhi := ht.2.1
      have hs := ht.2.2
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      have hγt1 : γ * t / 2 < 1 := by
        have := mul_lt_mul_of_pos_left hhi hγ
        grind
      have hγt0 : γ ^ 2 / 4 < γ * t / 2 := by
        nlinarith
      have hpos : 0 < γ ^ 2 / 4 := by positivity
      -- the three arguments of `lFun` are not integers
      have harg1 (n : ℤ) : γ * t / 2 ≠ n := by
        intro hn
        have h0 : (0 : ℝ) < n := by linarith
        have h1 : (n : ℝ) < 1 := by linarith
        have : (0 : ℤ) < n := by exact_mod_cast h0
        have : n < (1 : ℤ) := by exact_mod_cast h1
        omega
      have harg2 (n : ℤ) : -(γ ^ 2 / 2) / 2 ≠ n := by
        intro hn
        have h0 : (-1 : ℝ) < n := by linarith
        have h1 : (n : ℝ) < 0 := by linarith
        have : (-1 : ℤ) < n := by exact_mod_cast h0
        have : n < (0 : ℤ) := by exact_mod_cast h1
        omega
      have harg3 (n : ℤ) : 2 - γ * t / 2 + γ ^ 2 / 2 / 2 ≠ n := by
        intro hn
        have h0 : (1 : ℝ) < n := by linarith
        have h1 : (n : ℝ) < 2 := by linarith
        have : (1 : ℤ) < n := by exact_mod_cast h0
        have : n < (2 : ℤ) := by exact_mod_cast h1
        omega
      have hPGC := bpz_analyticAt_re_planarGaussConstant (k := fun _ => γ ^ 2 / 2)
        (β := fun t => γ * t) (x₀ := t) analyticAt_const (by fun_prop)
        (by assumption) (by assumption)
        (by assumption)
      have hES : ExtendedSeiberg3 γ (t + γ / 2) α₂ α₃ ∧ 0 < sExp γ (t + γ / 2) α₂ α₃ := by
        have hsE : 0 < sExp γ (t + γ / 2) α₂ α₃ := by
          unfold sExp
          bound
        have hmin : 0 < min (4 / γ ^ 2) (min (2 / γ * (Q γ - (t + γ / 2)))
            (min (2 / γ * (Q γ - α₂)) (2 / γ * (Q γ - α₃)))) := by
          bound
        refine ⟨⟨?_, hα₂, hα₃, by linarith⟩, hsE⟩
        linarith
      have hCp := bpz_analyticAt_structureConstant hγ hX hμ hM hγ2 hES.1 hES.2
      fun_prop)) (by
      have hord : J.OrdConnected := ⟨fun x hx y hy z hz =>
        ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2.1, by grind⟩⟩
      exact hord.isPreconnected) (hKRV t₀ ht₀mem.1 ht₀mem.2).1 (by
      filter_upwards [Ioo_mem_nhds ht₀mem.1 ht₀mem.2] with t ht
      obtain ⟨htJ, htK⟩ := hKRV t ht.1 ht.2
      have hs : 2 * Q γ + γ / 2 < t + α₂ + α₃ := htJ.2.2
      have hdiag : ∀ z ∈ gaussCutPlane, fourPointT P M γ μ (-(γ / 2)) t α₂ α₃ z = structureConstant P M γ μ (t - γ / 2) α₂ α₃ * (‖gaussFMinus H (gaussParameterA γ (γ / 2) t α₂ α₃) (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2 + gaussCoefficientRatio (gaussParameterA γ (γ / 2) t α₂ α₃) (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) * ‖gaussFPlus H (gaussParameterA γ (γ / 2) t α₂ α₃) (gaussParameterB γ (γ / 2) t α₂ α₃) (gaussParameterC γ (γ / 2) t) z‖ ^ 2) := (hdiag t htJ.1 htJ.2.1 htJ.2.2)
      set a := gaussParameterA γ _ t α₂ α₃ with ha
      set b := gaussParameterB γ _ t α₂ α₃ with hb
      set c := gaussParameterC γ _ t with hc
      set ρ := gaussCoefficientRatio a b c with hρ
      set Cm := structureConstant P M γ μ _ α₂ α₃ with hCm
      set B := -μ * (planarGaussConstant _ _).re *
        structureConstant P M γ μ _ α₂ α₃ with hB
      set κ := γ * (Q γ - t) with hκ
      have hQ : Q γ = 2 / γ + γ / 2 := rfl
      obtain ⟨hc0, hc1⟩ := bpz_gaussParameterC_half_mem _ hγ _ (by linarith) htJ.2.1
      have h2c  := bpz_gaussParameterC_half γ t
      -- the functions near zero
      set φ : ℝ → ℝ := fun t => Complex.normSq (H a b c (t : ℂ)) with hφ
      set ψ : ℝ → ℝ := fun t => Complex.normSq (H ((a : ℂ) - c + 1) ((b : ℂ) - c + 1)
        (2 - (c : ℂ)) (t : ℂ)) with hψ
      have hcφ : ∀ n : ℕ, (c : ℂ) ≠ _ := bpz_ne_neg_nat_of_pos hc0
      have hcψ : ∀ n : ℕ, (2 - (c : ℂ)) ≠ -(n : ℂ) := by
        have h := bpz_ne_neg_nat_of_pos (c := 2 - c) (by linarith)
        simp_all
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      have hφ0 : φ 0 = 1 := by
        simp [hφ, bpzHG_eq_one_at_zero hcφ hH]
      have hψ0 : ψ 0 = 1 := by
        simp [hψ, bpzHG_eq_one_at_zero hcψ hH]
      obtain ⟨r, hr, hrlim⟩ := DOZZ.Proofs.gammaHalf_KRV_restricted_fusion hX hγ t α₂ hM α₃ hα₂ hα₃ hγsq hμ htK htJ.2.1 hs
      -- the identity along `(0, 1)`
      have key t : 0 < t → t < 1 →
          ρ * Cm * ψ t = B + r t / t ^ κ - Cm * ((φ t - φ 0) / t ^ κ) := by
        intro ht0 ht1
        have h2 := hr (t : ℂ)
        rw [neg_div] at h2
        rw [hdiag _ (by tauto)] at h2
        grind [bpzHG_norm_sq_eq_normSq, bpzHG_normSq_gaussFMinus, bpzHG_normSq_gaussFPlus, Complex.norm_real, Real.norm_of_nonneg, Real.rpow_pos_of_pos]
      -- limits along `t ↓ 0`
      have hlimL : Tendsto (fun t => ρ * Cm * ψ t) (𝓝[>] 0) (𝓝 (ρ * Cm)) := by
        have : Tendsto ψ (𝓝[>] 0) (𝓝 1) := by
          rw [← hψ0]
          exact ((bpzHG_contDiffOn_normSq hcψ hH).continuousOn.continuousAt hmem).tendsto.mono_left nhdsWithin_le_nhds
        simpa using this.const_mul _
      have hlimR : Tendsto (fun t : ℝ => B + r t / t ^ κ - Cm * ((φ t - φ 0) / t ^ κ)) _
          _ :=
        (tendsto_const_nhds.add (by
          have hof : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (nhdsWithin (0 : ℂ) {z  | z ≠ 0}) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
            · have : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) :=
                Complex.continuous_ofReal.tendsto 0
              rw [Complex.ofReal_zero] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
              exact Complex.ofReal_ne_zero.mpr ht.ne'
          refine (hrlim.comp hof).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp [Real.norm_of_nonneg ht.le, hκ])).sub ((bpz_tendsto_sub_div_rpow (by
          have h : γ * t > γ * (γ / 2 + 1 / γ) := mul_lt_mul_of_pos_left htK hγ
          have e : γ * (γ / 2 + 1 / γ) = γ ^ 2 / 2 + 1 := by field_simp
          have e2 : κ = 2 + γ ^ 2 / 2 - γ * t := by grind
          linarith) (((bpzHG_contDiffOn_normSq hcφ hH).differentiableOn (by norm_num)).differentiableAt hmem)).const_mul Cm)
      rw [add_zero, mul_zero, sub_zero] at hlimR
      exact tendsto_nhds_unique (hlimL.congr' (by
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
          exact key t ht.1 ht.2)) hlimR)
  grind

end DOZZ.Proofs
