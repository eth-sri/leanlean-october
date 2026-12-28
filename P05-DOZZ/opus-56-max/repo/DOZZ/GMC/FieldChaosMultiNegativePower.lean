module
public import DOZZ.GMC.FieldChaosConvexPower

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Complex.ComplexPolydisc
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import DOZZ.GMC.FieldChaosNegativePower

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {ΩX α ΩY S κ : Type*} [MeasurableSpace ΩX] [MeasurableSpace α] [MeasurableSpace ΩY]
  [MeasurableSpace S] [Fintype κ] {PX : Measure ΩX} {PY : Measure ΩY} {Φ : ΩX → S → ℝ}
  {Ψ : ΩY → S → ℝ} (hΦ : DOZZ.IsCenteredGaussianField PX Φ)
  (hΨ : DOZZ.IsCenteredGaussianField PY Ψ) (ν : Measure S) (h : κ → S → ℝ≥0)
  (hh : ∀ k, Measurable (h k)) (hhb : ∀ k, ∃ c : ℝ≥0, ∀ x, h k x ≤ c) (t : κ → ℝ) (γ : ℝ)

theorem lintegral_fin_pi_prod {n : ℕ} {μ : Fin n → Measure α} {f : Fin n → α → ℝ≥0∞} (hμ : ∀ i, SigmaFinite (μ i)) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin n → α, ∏ i, f i (x i) ∂Measure.pi μ =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      let μTail : Fin n → Measure α := fun i => μ i.succ
      let fTail : Fin n → α → ℝ≥0∞ := fun i => f i.succ
      have hμTail i : SigmaFinite (μTail i) := hμ i.succ
      have hfTail i : Measurable (fTail i) := hf i.succ
      have hform z :
          (∏ i : Fin _, f i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm z i)) =
            f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i) := by
        rw [Fin.prod_univ_succ]
        rfl
      calc
        _ = _ := Eq.trans (by
              symm
              exact (measurePreserving_piFinSuccAbove μ 0).symm.lintegral_comp
                (by fun_prop)) (Eq.trans (by
apply lintegral_congr_ae
exact ae_of_all _ hform) (lintegral_prod
(fun z : α × (Fin n → α) => f 0 z.1 * ∏ i : Fin n, f i.succ (z.2 i))
(show Measurable (fun z : α × (Fin n → α) =>
          f 0 z.1 * ∏ i, f i.succ (z.2 i)) by fun_prop).aemeasurable))
        _ = ∫⁻ x, f 0 x * (∏ i : Fin n, ∫⁻ y, f i.succ y ∂μ i.succ) ∂μ 0 := by
              apply lintegral_congr_ae
              exact ae_of_all _ fun x => by
                change ∫⁻ y, f 0 x * ∏ i : _, f i.succ (y i)
                    ∂Measure.pi μTail = _
                rw [lintegral_const_mul _ (by fun_prop)]
                congr 1
                exact ih hμTail hfTail
        _ = (∫⁻ x, f 0 x ∂μ 0) *
              ∏ i : Fin n, ∫⁻ y, f i.succ y ∂μ i.succ := by
              rw [lintegral_mul_const _ (hf 0)]
        _ = _ := by
              rw [Fin.prod_univ_succ]

/-- The integral of a product of coordinatewise nonnegative functions over a finite product
measure factors into the product of the coordinate integrals. -/
theorem lintegral_pi_prod (μ : κ → Measure α) (f : κ → α → ℝ≥0∞) (hμ : ∀ i, SigmaFinite (μ i)) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : κ → α, ∏ i, f i (x i) ∂Measure.pi μ =
      ∏ i, ∫⁻ y, f i y ∂μ i := by
  classical
  let e  := (Fintype.equivFin κ).symm
  have hμ' i  := hμ (e i)
  have hf' i  := hf (e i)
  let pe := MeasurableEquiv.piCongrLeft (fun _  => α) e
  have hprod x :
       ∏ i : κ, f i (pe x i)  = ∏ i : Fin _, f (e i) (x i) := by
    calc
      _ =
          ∏ i : Fin (Fintype.card κ), f (e i) (pe x (e i)) := by
            symm
            exact Equiv.prod_comp e fun i => f i ..
      _ = _ := by
            simp [pe, MeasurableEquiv.piCongrLeft_apply_apply]
  exact (((measurePreserving_piCongrLeft  ..).lintegral_comp (by fun_prop)).symm.trans (by
apply lintegral_congr_ae
exact ae_of_all _ hprod)).trans ((lintegral_fin_pi_prod hμ' hf').trans (Equiv.prod_comp e fun i => ∫⁻ y, f i y ∂μ i))

include hh

/-- A finite weighted sum of continuum chaos masses is one chaos mass with the weights summed
pointwise. -/
theorem fieldChaosMass_weighted_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Φ : Ω → S → ℝ} (hΦ : DOZZ.IsCenteredGaussianField P Φ) (ω : Ω) :
    DOZZ.fieldChaosMass P Φ ν
        (fun x => ∑ k, Real.toNNReal (t k) * h k x) γ ω =
      ∑ k, ENNReal.ofReal (t k) * DOZZ.fieldChaosMass P Φ ν (h k) γ ω := by
  classical
  let wick (x : S) := ENNReal.ofReal (Real.exp
(γ * Φ ω x - γ ^ 2 / 2 * ∫ ω', Φ ω' x ^ 2 ∂P))
  have hvar : Measurable  fun x => ∫ ω', Φ ω' x ^ 2 ∂P  := by
    simpa [DOZZ.gaussianVariance, DOZZ.gaussianCovariance, pow_two] using
      centeredGaussianField_variance_measurable Φ hΦ
  have hsection : Measurable (Φ ω) := hΦ.1.comp (measurable_const.prodMk measurable_id)
  have hkernel x :
      ENNReal.ofNNReal ((fun x => ∑ k, Real.toNNReal (t k) * h k x) x) * wick x =
        ∑ k, ENNReal.ofReal (t k) *
          (ENNReal.ofNNReal (h k x) * wick x) := by
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
    ring
  have hweightWickMeas k : Measurable
       fun x => ENNReal.ofNNReal (h k x) * wick x  := by
    fun_prop
  calc
    _ = ∫⁻ x, ∑ k, ENNReal.ofReal (t k) *
          (ENNReal.ofNNReal (h k x) * wick x) ∂ν := by
            unfold DOZZ.fieldChaosMass
            grind
    _ = ∑ k, ∫⁻ x, ENNReal.ofReal (t k) *
          (ENNReal.ofNNReal (h k x) * wick x) ∂ν := by
            apply lintegral_finsetSum' Finset.univ
            fun_prop
    _ = _ := by
            aesop

include hΦ hΨ hhb

/-- The sum of several block masses has the single-field Laplace comparison whenever the
individual blocks do. -/
theorem kahane_field_multi_block_laplace [Nonempty S] {ν : FiniteMeasure S} (hν : ν ≠ 0) (ht : ∀ k, 0 ≤ t k) (hposX hposY : ∀ k, 0 < ∫ x, (h k x : ℝ) ∂ν.normalize) (hcov : ∀ᵐ xy ∂(ν : Measure S).prod ν,
      ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤
        ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY) (hdiag : ∀ᵐ x ∂(ν : Measure S),
      ∫ ω, Φ ω x ^ 2 ∂PX ≤
        ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k, t k *
      (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω).toReal)) ∂PX ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k, t k *
        (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω).toReal)) ∂PY := by
  classical
  let hsum (x : S) := ∑ k, Real.toNNReal (t k) * h k x
  have hmassX ω  :=
    fieldChaosMass_weighted_sum ν h hh t γ hΦ ω
  have hmassY ω  :=
    fieldChaosMass_weighted_sum ν h hh t γ hΨ ω
  have hmassFiniteX k : ∀ᵐ ω ∂PX,
      DOZZ.fieldChaosMass PX Φ ν (h k) γ ω ≠ ∞ := by
    filter_upwards [ fieldChaosMass_eq_ofReal_modified_toReal_ae Φ ν hΦ hν _ (hh k) (hhb k) γ (hposX k) ] with ω hω
    rw [hω]
    simp
  have hmassFiniteY k : ∀ᵐ ω ∂PY,
      DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω ≠ ∞ := by
    filter_upwards [ fieldChaosMass_eq_ofReal_modified_toReal_ae Ψ ν hΨ hν _ (hh k) (hhb k) γ (hposY k) ] with ω hω
    rw [hω]
    simp
  have hmassXtoReal : ∀ᵐ ω ∂PX,
      (DOZZ.fieldChaosMass PX Φ ν hsum γ ω).toReal =
        ∑ k, t k * (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω).toReal := by
    filter_upwards [ae_all_iff.2 hmassFiniteX] with ω hω
    rw [hmassX ω, ENNReal.toReal_sum]
    · simp_all
    grind [ENNReal.mul_ne_top, ENNReal.ofReal_ne_top]
  have hmassYtoReal : ∀ᵐ ω ∂PY,
      (DOZZ.fieldChaosMass PY Ψ ν hsum γ ω).toReal =
        ∑ k, t k * (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω).toReal := by
    filter_upwards [ae_all_iff.2 hmassFiniteY] with ω hω
    rw [hmassY ω, ENNReal.toReal_sum]
    · simp_all
    grind [ENNReal.mul_ne_top, ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
          (-(DOZZ.fieldChaosMass PX Φ ν hsum γ ω).toReal)) ∂PX := by
            apply lintegral_congr_ae
            filter_upwards [hmassXtoReal] with ω hω
            grind
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp
          (-(DOZZ.fieldChaosMass PY Ψ ν hsum γ ω).toReal)) ∂PY := by
            simpa using  kahane_field_laplace ν hsum (by fun_prop) γ (by
                classical
                choose c hc using hhb
                refine ⟨∑ k, Real.toNNReal (t k) * c k, ?_⟩
                bound) hΦ hΨ hcov hdiag 1 
    _ = _ := by
          apply lintegral_congr_ae
          filter_upwards [hmassYtoReal] with ω hω
          grind

/-- The continuum multiblock negative-power comparison follows by taking the Mellin transform of
the joint Laplace comparison for positive linear combinations of block masses. -/
theorem kahane_field_multi_negative_power [IsFiniteMeasure ν] {q : κ → ℝ} (hq : ∀ k, 0 ≤ q k) (hcov : ∀ᵐ xy ∂ν.prod ν,
      ∫ ω, Φ ω xy.1 * Φ ω xy.2 ∂PX ≤ ∫ ω, Ψ ω xy.1 * Ψ ω xy.2 ∂PY) (hdiag : ∀ᵐ x ∂ν,
      ∫ ω, Φ ω x ^ 2 ∂PX ≤ ∫ ω, Ψ ω x ^ 2 ∂PY) :
    ∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k) ∂PX ≤
      ∫⁻ ω, ∏ k, ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k) ∂PY := by
  classical
  let p : κ → Prop := fun k => 0 < q k
  let K := {k : κ // p k}
  let zX : ΩX → κ → ℝ≥0∞ := fun ω k =>
    ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k) γ ω) (-q k)
  let zY : ΩY → κ → ℝ≥0∞ := fun ω k =>
    ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω) (-q k)
  have hPXprob  := (hΦ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  have hPYprob  := (hΨ.2 0 fun i : Fin 0 => Fin.elim0 i).1
  change ∫⁻ ω, ∏ k, zX ω k ∂PX ≤ ∫⁻ ω, ∏ k, zY ω k ∂PY
  by_cases hνzero : ν = 0
  · by_cases hK : Nonempty K
    · have hmassX (ω : ΩX) (k : κ) :
          DOZZ.fieldChaosMass PX Φ ν (h k) γ ω = 0 := by
        simp [DOZZ.fieldChaosMass, hνzero]
      have hmassY (ω : ΩY) (k : κ) :
          DOZZ.fieldChaosMass PY Ψ ν (h k) γ ω = 0 := by
        simp [DOZZ.fieldChaosMass, hνzero]
      aesop
    · have hqzero (k : κ) : q k = 0 := by
        by_contra hne
        exact hK ⟨k, lt_of_le_of_ne (hq k) (Ne.symm hne)⟩
      aesop
  · let νf : FiniteMeasure S := ⟨ν, inferInstance⟩
    have hνf : νf ≠ 0 := by
      intro hzero
      apply hνzero
      exact congrArg (fun μ : FiniteMeasure S => (μ : Measure S)) hzero
    have hνeq : (νf : Measure S) = ν := rfl
    have hS : Nonempty S := by
      obtain ⟨x, _⟩ := nonempty_of_measure_ne_zero (Measure.measure_univ_ne_zero.mpr hνzero)
      exact ⟨x⟩
    let  := hS
    let ρ : Measure S := νf.normalize
    let α : κ → ℝ := fun k => ∫ x, (h k x : ℝ) ∂ρ
    have hαnonneg (k : κ) : 0 ≤ α k := by
      positivity
    by_cases hK : Nonempty K
    · let zKX : ΩX → K → ℝ≥0∞ := fun ω k =>
        ENNReal.rpow (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω) (-q k.val)
      let zKY : ΩY → K → ℝ≥0∞ := fun ω k =>
        ENNReal.rpow (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω) (-q k.val)
      have hzXinactive (ω : ΩX) (k : {k : κ // ¬ p k}) : zX ω k.val = 1 := by
        simp [zX, le_antisymm (le_of_not_gt k.property) (hq k.val)]
      have hzYinactive (ω : ΩY) (k : {k : κ // ¬ p k}) : zY ω k.val = 1 := by
        simp [zY, le_antisymm (le_of_not_gt k.property) (hq k.val)]
      have hprodX ω : ∏ k, zX ω k = ∏ k : K, zKX ω k := by
        calc
          (∏ k : κ, zX ω k) =
              (∏ k : K, zX ω k.val) * ∏ k : {k : κ // ¬ p k}, zX ω k.val :=
                (Fintype.prod_subtype_mul_prod_subtype p (zX ω)).symm
          _ = ∏ k : K, zX ω k.val := by simp [hzXinactive]
          _ = ∏ k : K, zKX ω k := by
                rfl
      have hprodY ω : ∏ k, zY ω k = ∏ k : K, zKY ω k := by
        calc
          (∏ k : κ, zY ω k) =
              (∏ k : K, zY ω k.val) * ∏ k : {k : κ // ¬ p k}, zY ω k.val :=
                (Fintype.prod_subtype_mul_prod_subtype p (zY ω)).symm
          _ = ∏ k : K, zY ω k.val := by simp [hzYinactive]
          _ = ∏ k : K, zKY ω k := by
                rfl
      by_cases hweights : ∀ k : K, 0 < α k.val
      · let MX : ΩX → K → ℝ≥0∞ := fun ω k =>
          DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω
        let MY : ΩY → K → ℝ≥0∞ := fun ω k =>
          DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω
        let mX : ΩX → K → ℝ := fun ω k =>
          if (MX ω k).toReal = 0 then 1 else (MX ω k).toReal
        let mY : ΩY → K → ℝ := fun ω k =>
          if (MY ω k).toReal = 0 then 1 else (MY ω k).toReal
        have hmXpos ω k : 0 < mX ω k := by
          dsimp [mX]
          split_ifs with hz
          · norm_num
          positivity
        have hmYpos ω k : 0 < mY ω k := by
          dsimp [mY]
          split_ifs with hz
          · norm_num
          positivity
        have hmassEqX k : ∀ᵐ ω ∂PX, MX ω k = ENNReal.ofReal (mX ω k) := by
          change ∀ᵐ ω ∂PX,
            DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω = ENNReal.ofReal
              (if (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω).toReal = 0 then 1 else
                (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω).toReal)
          exact fieldChaosMass_eq_ofReal_modified_toReal_ae Φ νf hΦ hνf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hweights k)
        have hmassEqY k : ∀ᵐ ω ∂PY, MY ω k = ENNReal.ofReal (mY ω k) := by
          change ∀ᵐ ω ∂PY,
            DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω = ENNReal.ofReal
              (if (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω).toReal = 0 then 1 else
                (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω).toReal)
          exact fieldChaosMass_eq_ofReal_modified_toReal_ae Ψ νf hΨ hνf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hweights k)
        have htoRealX k : ∀ᵐ ω ∂PX, (MX ω k).toReal = mX ω k := by
          filter_upwards [hmassEqX k] with ω hω
          grind [ENNReal.toReal_ofReal]
        have htoRealY k : ∀ᵐ ω ∂PY, (MY ω k).toReal = mY ω k := by
          filter_upwards [hmassEqY k] with ω hω
          grind [ENNReal.toReal_ofReal]
        let nuPos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
        let νK : K → Measure ℝ := fun _ => nuPos
        let T  := Measure.pi νK
        let c : K → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / Real.Gamma (q k.val))
        let C  := ∏ k : K, c k
        let fX : ΩX → (K → ℝ) → ℝ≥0∞ := fun ω t =>
          ∏ k : K, ENNReal.ofReal
            (t k ^ (q k.val - 1) * Real.exp (-(mX ω k * t k)))
        let fY : ΩY → (K → ℝ) → ℝ≥0∞ := fun ω t =>
          ∏ k : K, ENNReal.ofReal
            (t k ^ (q k.val - 1) * Real.exp (-(mY ω k * t k)))
        have hmXmass k : Measurable (fun ω => MX ω k) := centeredGaussianField_fieldChaosMass_measurable Φ hΦ (h k.val) (hh k.val) γ νf
        have hmYmass k : Measurable (fun ω => MY ω k) := centeredGaussianField_fieldChaosMass_measurable Ψ hΨ (h k.val) (hh k.val) γ νf
        have hmX k : Measurable (fun ω => mX ω k) := Measurable.ite
                                                       (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const (by fun_prop)
        have hmY k : Measurable (fun ω => mY ω k) := Measurable.ite
                                                       (measurableSet_eq_fun (by fun_prop) measurable_const) measurable_const (by fun_prop)
        have hmXprod : AEMeasurable (Function.uncurry fX) (PX.prod T) := by
          apply Finset.aemeasurable_fun_prod Finset.univ
          intro k hk
          exact ((show Measurable
              (fun z : ΩX × (K → ℝ) => z.2 k ^ (q k.val - 1)) by fun_prop).aemeasurable.mul (by fun_prop)).ennreal_ofReal
        have hmYprod : AEMeasurable (Function.uncurry fY) (PY.prod T) := by
          apply Finset.aemeasurable_fun_prod Finset.univ
          intro k hk
          exact ((show Measurable
              (fun z : ΩY × (K → ℝ) => z.2 k ^ (q k.val - 1)) by fun_prop).aemeasurable.mul (by fun_prop)).ennreal_ofReal
        have hscalarX ω k :
            ENNReal.rpow (ENNReal.ofReal (mX ω k)) (-q k.val) =
              c k * ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (q k.val - 1) *
                  Real.exp (-(mX ω k * t))) ∂volume := by
          change ENNReal.ofReal (mX ω k) ^ (-q k.val) = _
          grind [ENNReal.ofReal_rpow_of_pos, ofReal_rpow_neg_eq_mellin_lintegral]
        have hscalarY ω k :
            ENNReal.rpow (ENNReal.ofReal (mY ω k)) (-q k.val) =
              c k * ∫⁻ t in Ioi (0 : ℝ),
                ENNReal.ofReal (t ^ (q k.val - 1) *
                  Real.exp (-(mY ω k * t))) ∂volume := by
          change ENNReal.ofReal (mY ω k) ^ (-q k.val) = _
          grind [ENNReal.ofReal_rpow_of_pos, ofReal_rpow_neg_eq_mellin_lintegral]
        have hpiX ω : ∫⁻ t, fX ω t ∂T =
            ∏ k : K, ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ (q k.val - 1) *
                Real.exp (-(mX ω k * s))) ∂volume := by
          simpa [T, nuPos, νK, fX] using (lintegral_pi_prod νK
                                  (fun k s => ENNReal.ofReal (s ^ (q k.val - 1) *
                                    Real.exp (-(mX ω k * s))))
                                  (fun k => by infer_instance) fun k => by fun_prop)
        have hpiY ω : ∫⁻ t, fY ω t ∂T =
            ∏ k : K, ∫⁻ s in Ioi (0 : ℝ),
              ENNReal.ofReal (s ^ (q k.val - 1) *
                Real.exp (-(mY ω k * s))) ∂volume := by
          simpa [T, nuPos, νK, fY] using (lintegral_pi_prod νK
                                  (fun k s => ENNReal.ofReal (s ^ (q k.val - 1) *
                                    Real.exp (-(mY ω k * s))))
                                  (fun k => by infer_instance) fun k => by fun_prop)
        have hcoordPos k : ∀ᵐ t ∂T, 0 < t k := by
          rw [ae_iff]
          have hnull : nuPos (Iic (0 : ℝ)) = 0 := by
            change (volume.restrict (Ioi (0 : ℝ))) (Iic (0 : ℝ)) = 0
            rw [Measure.restrict_apply measurableSet_Iic, Set.inter_comm, Ioi_inter_Iic]
            simp
          simpa [Function.eval, Set.preimage, Set.mem_Iic] using
            (Measure.pi_eval_preimage_null νK hnull)
        have hinner t (ht : ∀ k : K, 0 < t k) :
            ∫⁻ ω, fX ω t ∂PX ≤ ∫⁻ ω, fY ω t ∂PY := by
          have hsumX : ∀ᵐ ω ∂PX,
              ∑ k : K, t k * (MX ω k).toReal = ∑ k : K, t k * mX ω k := by
            filter_upwards [ae_all_iff.2 htoRealX] with ω hω
            apply Finset.sum_congr rfl
            intro k hk
            rw [hω k]
          have hsumY : ∀ᵐ ω ∂PY,
              ∑ k : K, t k * (MY ω k).toReal = ∑ k : K, t k * mY ω k := by
            filter_upwards [ae_all_iff.2 htoRealY] with ω hω
            apply Finset.sum_congr rfl
            intro k hk
            rw [hω k]
          have hLapM :
              ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k : K, t k * mX ω k)) ∂PX ≤
                ∫⁻ ω, ENNReal.ofReal (Real.exp (-∑ k : K, t k * mY ω k)) ∂PY := by
            calc
              _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
                    (-∑ k : K, t k * (MX ω k).toReal)) ∂PX := by
                    apply lintegral_congr_ae
                    filter_upwards [hsumX] with ω hω
                    rw [hω]
              _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp
                    (-∑ k : K, t k * (MY ω k).toReal)) ∂PY := by
                    simpa only [MX, MY, hνeq] using (kahane_field_multi_block_laplace hΦ hΨ (fun k => h k.val) (fun k => hh k.val) (fun k => hhb k.val) t γ hνf (fun k => (ht k).le) (fun k => by simpa [α, ρ] using hweights k) (fun k => by simpa [α, ρ] using hweights k) hcov hdiag)
              _ = ∫⁻ ω, ENNReal.ofReal (Real.exp
                    (-∑ k : K, t k * mY ω k)) ∂PY := by
                    apply lintegral_congr_ae
                    filter_upwards [hsumY] with ω hω
                    rw [hω]
          have hkernelX ω : fX ω t =
              ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
                ENNReal.ofReal (Real.exp (-∑ k : K, t k * mX ω k)) := by
            change (∏ k : K, ENNReal.ofReal
              (t k ^ (q k.val - 1) * Real.exp (-(mX ω k * t k)))) = _
            calc
              _ = ∏ k : K, (ENNReal.ofReal (t k ^ (q k.val - 1)) *
                    ENNReal.ofReal (Real.exp (-(mX ω k * t k)))) := by
                      grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
              _ = _ := Finset.prod_mul_distrib.trans (by
                    rw [← ENNReal.ofReal_prod_of_nonneg
                      fun k hk => Real.rpow_nonneg (le_of_lt (ht k)) _,
                      ← ENNReal.ofReal_prod_of_nonneg
                        fun k hk => Real.exp_nonneg (-(mX ω k * t k)), show (∏ k : K, Real.exp (-(mX ω k * t k))) =
                Real.exp (-∑ k : K, t k * mX ω k) by
                        grind [Real.exp_sum, Finset.sum_neg_distrib]])
          have hkernelY ω : fY ω t =
              ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
                ENNReal.ofReal (Real.exp (-∑ k : K, t k * mY ω k)) := by
            change (∏ k : K, ENNReal.ofReal
              (t k ^ (q k.val - 1) * Real.exp (-(mY ω k * t k)))) = _
            calc
              _ = ∏ k : K, (ENNReal.ofReal (t k ^ (q k.val - 1)) *
                    ENNReal.ofReal (Real.exp (-(mY ω k * t k)))) := by
                      grind [ENNReal.ofReal_mul, Real.rpow_nonneg]
              _ = _ := Finset.prod_mul_distrib.trans (by
                    rw [← ENNReal.ofReal_prod_of_nonneg
                      fun k hk => Real.rpow_nonneg (le_of_lt (ht k)) _,
                      ← ENNReal.ofReal_prod_of_nonneg
                        (fun k hk => Real.exp_nonneg (-(mY ω k * t k))), show (∏ k : K, Real.exp (-(mY ω k * t k))) =
                Real.exp (-∑ k : K, t k * mY ω k) by
                        grind [Real.exp_sum, Finset.sum_neg_distrib]])
          rw [show (fun ω : ΩX => fX ω t) = fun ω =>
              ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
                ENNReal.ofReal (Real.exp (-∑ k : K, t k * mX ω k)) by
                  funext ω
                  exact hkernelX ω,
            show (fun ω : ΩY => fY ω t) = fun ω =>
              ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) *
                ENNReal.ofReal (Real.exp (-∑ k : K, t k * mY ω k)) by
                  funext ω
                  exact hkernelY ω]
          have hcoeff : ENNReal.ofReal (∏ k : K, t k ^ (q k.val - 1)) ≠ ∞ :=
            ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' _ _ hcoeff, lintegral_const_mul' _ _ hcoeff]
          gcongr
        have houter :
            ∫⁻ t, ∫⁻ ω, fX ω t ∂PX ∂T ≤
              ∫⁻ t, ∫⁻ ω, fY ω t ∂PY ∂T := by
          apply lintegral_mono_ae
          filter_upwards [(ae_all_iff.2 hcoordPos)] with t ht
          exact hinner t ht
        have hactive :
            ∫⁻ ω, ∏ k : K, zKX ω k ∂PX ≤ ∫⁻ ω, ∏ k : K, zKY ω k ∂PY := by
          calc
            _ = C * ∫⁻ t, ∫⁻ ω, fX ω t ∂PX ∂T := (by
              calc
                _ = ∫⁻ ω, C * (∫⁻ t, fX ω t ∂T) ∂PX := lintegral_congr_ae (by
                  filter_upwards [ae_all_iff.2 hmassEqX] with ω hω
                  calc
                    (∏ k : K, ENNReal.rpow (MX ω k) (-q k.val)) =
                        ∏ k : K, c k * ∫⁻ t in Ioi (0 : ℝ),
                          ENNReal.ofReal (t ^ (q k.val - 1) *
                            Real.exp (-(mX ω k * t))) ∂volume := by
                            apply Finset.prod_congr rfl
                            intro k hk
                            rw [hω k]
                            exact hscalarX ω k
                    _ = C * ∏ k : K, ∫⁻ t in Ioi (0 : ℝ),
                          ENNReal.ofReal (t ^ (q k.val - 1) *
                            Real.exp (-(mX ω k * t))) ∂volume := by
                            simp [C, Finset.prod_mul_distrib]
                    _ = C * ∫⁻ t, fX ω t ∂T := by rw [← hpiX ω])
                _ = C * ∫⁻ ω, ∫⁻ t, fX ω t ∂T ∂PX := lintegral_const_mul'' C hmXprod.lintegral_prod_right
                _ = C * ∫⁻ t, ∫⁻ ω, fX ω t ∂PX ∂T := by
                  congr 1
                  exact lintegral_lintegral_swap hmXprod)
            _ ≤ C * ∫⁻ t, ∫⁻ ω, fY ω t ∂PY ∂T := by gcongr
            _ = _ := (show ∫⁻ ω, ∏ k : K, ENNReal.rpow (MY ω k) (-q k.val) ∂PY =
              C * ∫⁻ t, ∫⁻ ω, fY ω t ∂PY ∂T by
              calc
                _ = C * ∫⁻ ω, ∫⁻ t, fY ω t ∂T ∂PY := Eq.trans (by
                      apply lintegral_congr_ae
                      exact by
                          filter_upwards [ae_all_iff.2 hmassEqY] with ω hω
                          calc
                            (∏ k : K, ENNReal.rpow (MY ω k) (-q k.val)) =
                                ∏ k : K, c k * ∫⁻ t in Ioi (0 : ℝ),
                                  ENNReal.ofReal (t ^ (q k.val - 1) *
                                    Real.exp (-(mY ω k * t))) ∂volume := by
                                    apply Finset.prod_congr rfl
                                    intro k hk
                                    rw [hω k]
                                    exact hscalarY ω k
                            _ = C * ∏ k : K, ∫⁻ t in Ioi (0 : ℝ),
                                  ENNReal.ofReal (t ^ (q k.val - 1) *
                                    Real.exp (-(mY ω k * t))) ∂volume := by
                                    simp [C, Finset.prod_mul_distrib]
                            _ = C * ∫⁻ t, fY ω t ∂T := by rw [← hpiY ω]) (lintegral_const_mul'' C hmYprod.lintegral_prod_right)
                _ = C * ∫⁻ t, ∫⁻ ω, fY ω t ∂PY ∂T := by
                  congr 1
                  exact lintegral_lintegral_swap hmYprod).symm
        simp_all
      · obtain ⟨kbad, hkbad⟩ := not_forall.mp hweights
        have hzeroWeight  := le_antisymm (not_lt.mp hkbad) (hαnonneg kbad.val)
        have hzeroX ω :
            DOZZ.fieldChaosMass PX Φ ν (h kbad.val) γ ω = 0 := by
          simpa [νf] using centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral (P := PX) Φ νf (h kbad.val) (hh kbad.val) (hhb kbad.val) γ (by simpa [α, ρ] using hzeroWeight) ω
        have hzeroY ω :
            DOZZ.fieldChaosMass PY Ψ ν (h kbad.val) γ ω = 0 := by
          simpa [νf] using centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral (P := PY) Ψ νf (h kbad.val) (hh kbad.val) (hhb kbad.val) γ (by simpa [α, ρ] using hzeroWeight) ω
        have hfactorTopX ω : zKX ω kbad = ∞ := by
          change ENNReal.rpow
            (DOZZ.fieldChaosMass PX Φ ν (h kbad.val) γ ω) (-q kbad.val) = ∞
          rw [hzeroX ω]
          exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr kbad.property)
        have hfactorTopY ω : zKY ω kbad = ∞ := by
          change ENNReal.rpow
            (DOZZ.fieldChaosMass PY Ψ ν (h kbad.val) γ ω) (-q kbad.val) = ∞
          rw [hzeroY ω]
          exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr kbad.property)
        have hfactorNeZeroX k : ∀ᵐ ω ∂PX, zKX ω k ≠ 0 := by
          by_cases hα0 : α k.val = 0
          · filter_upwards with ω
            change ENNReal.rpow
              (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω) (-q k.val) ≠ 0
            rw [(show ∀ ω, DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω = 0 by
                intro ω
                simpa only [hνeq] using centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral (P := PX) Φ νf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hα0) ω) ω]
            have hrpow : ENNReal.rpow (0 : ℝ≥0∞) (-q k.val) = ∞ :=
              ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr k.property)
            rw [hrpow]
            exact ENNReal.top_ne_zero
          · have hαpos : 0 < α k.val := lt_of_le_of_ne (hαnonneg k.val) (Ne.symm hα0)
            filter_upwards [(centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral Φ νf hΦ hνf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hαpos)), (fieldChaosMass_eq_ofReal_modified_toReal_ae Φ νf hΦ hνf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hαpos))] with ω hpω hfω
            exact (ENNReal.rpow_pos (by simpa only [hνeq] using hpω) (by
                rw [show DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω =
                    ENNReal.ofReal
                      (if (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω).toReal = 0 then 1 else
                        (DOZZ.fieldChaosMass PX Φ ν (h k.val) γ ω).toReal) by simpa only [hνeq] using hfω]
                exact ENNReal.ofReal_ne_top)).ne'
        have hfactorNeZeroY k : ∀ᵐ ω ∂PY, zKY ω k ≠ 0 := by
          by_cases hα0 : α k.val = 0
          · filter_upwards with ω
            change ENNReal.rpow
              (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω) (-q k.val) ≠ 0
            rw [(show ∀ ω, DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω = 0 by
                intro ω
                simpa only [hνeq] using centeredGaussianField_fieldChaosMass_eq_zero_of_zero_weight_integral (P := PY) Ψ νf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hα0) ω) ω]
            have hrpow : ENNReal.rpow (0 : ℝ≥0∞) (-q k.val) = ∞ :=
              ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr k.property)
            rw [hrpow]
            exact ENNReal.top_ne_zero
          · have hαpos : 0 < α k.val := lt_of_le_of_ne (hαnonneg k.val) (Ne.symm hα0)
            filter_upwards [(centeredGaussianField_fieldChaosMass_pos_ae_of_pos_weight_integral Ψ νf hΨ hνf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hαpos)), (fieldChaosMass_eq_ofReal_modified_toReal_ae Ψ νf hΨ hνf (h k.val) (hh k.val) (hhb k.val) γ (by simpa [α, ρ] using hαpos))] with ω hpω hfω
            exact (ENNReal.rpow_pos (by simpa only [hνeq] using hpω) (by
                rw [show DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω =
                    ENNReal.ofReal
                      (if (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω).toReal = 0 then 1 else
                        (DOZZ.fieldChaosMass PY Ψ ν (h k.val) γ ω).toReal) by simpa only [hνeq] using hfω]
                exact ENNReal.ofReal_ne_top)).ne'
        have hprodTopX : ∀ᵐ ω ∂PX, ∏ k : K, zKX ω k = ∞ := by
          filter_upwards [ae_all_iff.2 hfactorNeZeroX] with ω hω
          exact WithTop.prod_eq_top (Finset.mem_univ kbad) (hfactorTopX ω)
            fun k hk => hω k
        have hprodTopY : ∀ᵐ ω ∂PY, ∏ k : K, zKY ω k = ∞ := by
          filter_upwards [ae_all_iff.2 hfactorNeZeroY] with ω hω
          exact WithTop.prod_eq_top (Finset.mem_univ kbad) (hfactorTopY ω)
            fun k hk => hω k
        rw [show ∫⁻ ω, ∏ k, zX ω k ∂PX = ∞ by
            calc
              _ = ∫⁻ _ω , (∞ : ℝ≥0∞) ∂PX := by
                apply lintegral_congr_ae
                filter_upwards [hprodTopX] with ω hω
                rw [hprodX ω, hω]
              _ = ∞ := by simp [hPXprob.measure_univ], show ∫⁻ ω, ∏ k, zY ω k ∂PY = ∞ by
            calc
              _ = ∫⁻ _ω , (∞ : ℝ≥0∞) ∂PY := by
                apply lintegral_congr_ae
                filter_upwards [hprodTopY] with ω hω
                rw [hprodY ω, hω]
              _ = ∞ := by simp [hPYprob.measure_univ]]
    · have hqzero k : q k = 0 := by
        by_contra hne
        exact hK ⟨k, lt_of_le_of_ne (hq k) (Ne.symm hne)⟩
      simp [zX, zY, hqzero, hPXprob.measure_univ, hPYprob.measure_univ]

end DOZZ.Proofs
