module

public import DOZZ.FourPoint.BPZ.MomentLimitA
import DOZZ.FourPoint.BPZ.WardDefs
import DOZZ.FourPoint.Reflected.FreezingInput
public import DOZZ.FourPoint.Reflected.LateralCutoffCovariance
public import DOZZ.FourPoint.BPZ.SoftLimitC
public import DOZZ.FourPoint.Fusion.RootOnlyMass
public import DOZZ.FourPoint.BPZ.SoftUniform

@[expose] public noncomputable section

section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace DOZZ.Proofs

attribute [local instance low] bpzNormedAddCommGroupBilin bpzNormedSpaceBilin

/-- The first moment field `−s I^{−s−1} DI`, with `I` the softened mass of `w` and `DI` the first
derivative mass of `v`. -/
def bpzMomField1 (a s ε : ℝ) (w v : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℝ :=
  (-s * bpzSoftMassReal a ε w m z ^ (-s - 1)) • bpzSoftMassDeriv a ε v m z

/-- The second moment field `s(s+1) I^{−s−2} DI ⊗ DI − s I^{−s−1} D²I`. -/
def bpzMomField2 (a s ε : ℝ) (w v : ℂ → ℝ) (m : Measure ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (s * (s + 1) * bpzSoftMassReal a ε w m z ^ (-s - 2)) •
      (bpzSoftMassDeriv a ε v m z).smulRight (bpzSoftMassDeriv a ε v m z) +
    (-s * bpzSoftMassReal a ε w m z ^ (-s - 1)) • bpzSoftMassDeriv2 a ε v m z

theorem bpz_stronglyMeasurable_momField1 {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) (a s ε : ℝ) {w v : ℂ → ℝ} (hw : Measurable w) (hv : Measurable v)
    (z : ℂ) : StronglyMeasurable  fun ω => bpzMomField1 a s ε w v (M ω) z  := by
  unfold bpzMomField1
  have hI := (bpz_measurable_softMassReal a ε hw z).comp hMm
  have hD := (bpz_stronglyMeasurable_softMassDeriv a ε hv z).comp_measurable hMm
  fun_prop

theorem bpz_stronglyMeasurable_momField2 {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure ℂ}
    (hMm : Measurable M) (a s ε : ℝ) {w v : ℂ → ℝ} (hw : Measurable w) (hv : Measurable v)
    (z : ℂ) : StronglyMeasurable  fun ω => bpzMomField2 a s ε w v (M ω) z  := by
  unfold bpzMomField2
  have hI := (bpz_measurable_softMassReal a ε hw z).comp hMm
  have hD2 := (bpz_stronglyMeasurable_softMassDeriv2 a ε hv z).comp_measurable hMm
  have hS : StronglyMeasurable  fun ω =>
      (bpzSoftMassDeriv a ε v _ z).smulRight (bpzSoftMassDeriv a ε v _ z)  :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ _).continuous₂.comp
       (continuous_id.prodMk continuous_id)).comp_stronglyMeasurable ((bpz_stronglyMeasurable_softMassDeriv a ε hv z).comp_measurable hMm)
  fun_prop

/-- Expectation bounds for the first moment field and its far part. -/
theorem bpz_momField1_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ z : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) {Y : Ω → ℝ} (hYint : Integrable (fun ω => Y ω ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, M ω {z} = 0 ∧ 0 < Y ω ∧ Y ω ≤ bpzSoftMassReal a ε w (M ω) z ∧
      Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) (M ω))
    (hnear : ∀ᵐ ω ∂P, Integrable
      (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) (M ω))
    {B : ℝ} (hBint : Integrable (fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω) P)
    (hB : ∫ ω, bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω ∂P ≤ B) :
    Integrable (fun ω => bpzMomField1 a s ε w w (M ω) z) P ∧
      Integrable (fun ω => bpzMomField1 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z) P ∧
      ∫ ω, ‖bpzMomField1 a s ε w w (M ω) z - bpzMomField1 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ∂P ≤ s * (2 * a) * B ∧
      ∀ᵐ ω ∂P, ‖bpzMomField1 a s ε w (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ≤
        s * (4 * a / r) * Y ω ^ (-s) := by
  set far : ℂ → ℝ := fun x => if r ≤ ‖x - z₀‖ then w x else 0 with hfar
  set N : Ω → ℝ := fun ω => bpzSoftMassReal .. ^ (-(s + 1)) *
    ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω with hN
  have hF := bpz_stronglyMeasurable_momField1 hMm a s ε hw hw z
  have hG := bpz_stronglyMeasurable_momField1 hMm a s ε hw (bpz_measurable_farPart hw z₀ r) z
  have hpath : ∀ᵐ ω ∂P, ‖bpzMomField1 a s ε w far (M ω) z‖ ≤ s * (4 * a / r) * Y ω ^ (-s) ∧
      ‖bpzMomField1 a s ε w w (M ω) z - bpzMomField1 a s ε w far (M ω) z‖ ≤
        s * (2 * a) * N ω := by
    filter_upwards [hgood, hnear] with ω hω hn
    obtain ⟨hzm, hY, hYI, hintz⟩ := hω
    refine ⟨norm_bpzMomentField_le hs hY hYI (by positivity) (norm_bpzSoftMassDeriv_far_le ha hr hz hw0 hintz), ?_⟩
    have hDn := norm_bpzSoftMassDeriv_le_near (ε := ε) ha ha1 (bpz_nearPart_nonneg hw0 z₀ r)
      hzm hn
    have h := bpz_mom1_sub_le hs (hY.trans_le hYI) (bpzSoftMassDeriv_eq_near_add_far  ha ha1 hw hw0 hr hz hzm hintz hn) hDn
    unfold bpzMomField1
    grind
  exact ⟨by
      refine Integrable.mono' ((hBint.const_mul (s * (2 * a))).add
        (hYint.const_mul (s * (4 * a / r)))) hF.aestronglyMeasurable ?_
      filter_upwards [hpath] with ω h
      exact (Eq.trans_le (by simp) (norm_add_le _ _)).trans (add_le_add h.2 h.1), Integrable.mono' (hYint.const_mul _) hG.aestronglyMeasurable
                    (hpath.mono fun ω h => h.1), (integral_mono_ae (Integrable.mono' (hBint.const_mul _) (hF.sub hG).aestronglyMeasurable
                                                                      (hpath.mono fun ω h => h.2)).norm (hBint.const_mul _) (hpath.mono fun ω h => h.2)).trans ((integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left hB (by positivity))), hpath.mono fun ω h => h.1⟩

/-- Expectation bounds for the second moment field and its far part. -/
theorem bpz_momField2_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℂ} (hMm : Measurable M) {a s : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hs : 0 ≤ s)
    {w : ℂ → ℝ} (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {z₀ z : ℂ} {r ε : ℝ} (hr : 0 < r)
    (hz : ‖z - z₀‖ ≤ r / 2) {Y : Ω → ℝ} (hYint : Integrable (fun ω => Y ω ^ (-s)) P)
    (hgood : ∀ᵐ ω ∂P, M ω {z} = 0 ∧ 0 < Y ω ∧ Y ω ≤ bpzSoftMassReal a ε w (M ω) z ∧
      Integrable (fun x => (Complex.normSq (x - z) + ε ^ 2) ^ a * w x) (M ω))
    (hnear1 : ∀ᵐ ω ∂P, Integrable
      (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1)) (M ω))
    (hnear2 : ∀ᵐ ω ∂P, Integrable
      (fun x => (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2)) (M ω))
    {B₁ B₂ : ℝ} (hB1int : Integrable (fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω) P)
    (hB1 : ∫ ω, bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω ∂P ≤ B₁)
    (hB2int : Integrable (fun ω => bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω) P)
    (hB2 : ∫ ω, bpzSoftMassReal a ε w (M ω) z ^ (-(s + 1)) *
      ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω ∂P ≤ B₂) :
    Integrable (fun ω => bpzMomField2 a s ε w w (M ω) z) P ∧
      Integrable (fun ω => bpzMomField2 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z) P ∧
      ∫ ω, ‖bpzMomField2 a s ε w w (M ω) z - bpzMomField2 a s ε w
        (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ∂P ≤
        (4 * a ^ 2 * s * (s + 1) + s * (4 * a * (1 - a) + 2 * a)) * B₂ +
          16 * a ^ 2 * s * (s + 1) / r * B₁ ∧
      ∀ᵐ ω ∂P, ‖bpzMomField2 a s ε w (fun x => if r ≤ ‖x - z₀‖ then w x else 0) (M ω) z‖ ≤
        (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * (4 * a * (1 - a) + 2 * a) / r ^ 2)) *
          Y ω ^ (-s) := by
  set far : ℂ → ℝ := fun x => if r ≤ ‖x - z₀‖ then w x else 0 with hfar
  set K₂ : ℝ := 4 * a * (1 - a) + 2 * a with hK₂
  set N₁ : Ω → ℝ := fun ω => bpzSoftMassReal .. ^ (-(s + 1)) *
    ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω with hN₁
  set N₂ : Ω → ℝ := fun ω => bpzSoftMassReal .. ^ (-(s + 1)) *
    ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω with hN₂
  have hF := bpz_stronglyMeasurable_momField2 hMm a s ε hw hw z
  have hG := bpz_stronglyMeasurable_momField2 hMm a s ε hw (bpz_measurable_farPart hw z₀ r) z
  have hpath : ∀ᵐ ω ∂P, ‖bpzMomField2 a s ε w far (M ω) z‖ ≤
        (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * K₂ / r ^ 2)) * Y ω ^ (-s) ∧
      ‖bpzMomField2 a s ε w w (M ω) z - bpzMomField2 a s ε w far (M ω) z‖ ≤
        (4 * a ^ 2 * s * (s + 1) + s * K₂) * N₂ ω + 16 * a ^ 2 * s * (s + 1) / r * N₁ ω := by
    filter_upwards [hgood, hnear1, hnear2] with ω hω hn1 hn2
    obtain ⟨hzm, hY, hYI, hintz⟩ := hω
    have hDf  :=
      norm_bpzSoftMassDeriv_far_le ha hr hz hw0 hintz
    refine ⟨norm_bpzMomentField2_le hs hY hYI (by positivity) hDf (norm_bpzSoftMassDeriv2_far_le ha ha1 hr hz hw0 hintz), ?_⟩
    obtain ⟨h0int, h0le⟩ :=  show Integrable _ _ ∧ ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) ∂ M ω  ≤ bpzSoftMassReal a ε w _ z by
        have hpt x : (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a) ≤
            (Complex.normSq (x - z) + ε ^ 2) ^ a * w x := by
          have h1 : ‖x - z‖ ^ (2 * a) ≤ (Complex.normSq (x - z) + ε ^ 2) ^ a := by
            grind [Real.rpow_mul, Real.rpow_two, Real.rpow_le_rpow, sq_nonneg, bpzSoft_norm_sq_le_base]
          have h2 : (if ‖x - z₀‖ < r then w x else 0) ≤ w x := by
            grind
          exact (mul_le_mul h2 h1 (by positivity) (hw0 x)).trans_eq (by ring)
        have hnn x : 0 ≤ _ * ‖x - z‖ ^ (2 * a) := mul_nonneg (bpz_nearPart_nonneg hw0 z₀ r x) (by positivity)
        have hint : Integrable (fun x => _ * ‖x - z‖ ^ (2 * a)) _ :=
          Integrable.mono' hintz
            ((bpz_measurable_nearPart hw z₀ r).mul
              ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable
            (Eventually.of_forall fun x => by grind [Real.norm_of_nonneg])
        exact ⟨hint, integral_mono hint hintz hpt⟩ 
    have hCS := bpz_near_cauchySchwarz (bpz_measurable_nearPart hw ..)
      (bpz_nearPart_nonneg hw0 z₀ r) hzm h0int hn2
    set n₁ := ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 1) ∂M ω with hn₁
    set n₂ := ∫ x, (if ‖x - z₀‖ < r then w x else 0) * ‖x - z‖ ^ (2 * a - 2) ∂M ω with hn₂
    have hn₂0 : 0 ≤ n₂ := integral_nonneg fun x =>
      mul_nonneg (bpz_nearPart_nonneg hw0 ..) (Real.rpow_nonneg (norm_nonneg _) _)
    have h := bpz_mom2_sub_le hs (hY.trans_le hYI) (bpzSoftMassDeriv_eq_near_add_far (ε := ε) ha ha1 hw hw0 hr hz hzm hintz hn1) (show bpzSoftMassDeriv2 a ε w (M ω) z = bpzSoftMassDeriv2 .. + bpzSoftMassDeriv2 .. by
        unfold bpzSoftMassDeriv2
        rw [← integral_add (by
            have hv0 :=  bpz_nearPart_nonneg hw0 z₀ r 
            refine Integrable.mono' (hn2.const_mul (4 * a * (1 - a) + 2 * a))
              (bpz_stronglyMeasurable_softDeriv2 a ε z (bpz_measurable_nearPart hw z₀ r)).aestronglyMeasurable ?_
            filter_upwards [bpz_ae_ne_of_atom hzm] with x hx
            rw [norm_smul, Real.norm_of_nonneg (hv0 x)]
            exact (mul_le_mul_of_nonneg_left (norm_bpzSoftDeriv2_le_uniform ha ha1 hx) (hv0 x)).trans_eq (by ring)) (by
            refine Integrable.mono' (hintz.const_mul (4 * (4 * a * (1 - a) + 2 * a) / r ^ 2))
              (bpz_stronglyMeasurable_softDeriv2 a ε z
                (bpz_measurable_farPart hw z₀ r)).aestronglyMeasurable
              (Eventually.of_forall fun x => ?_)
            refine bpz_norm_ite_smul_le (E := ℂ →L[ℝ] ℂ →L[ℝ] ℝ) hw0 (by positivity)
              (Real.rpow_nonneg (bpzSoft_normSq_add_nonneg _) a) fun hx => ?_
            have h := norm_bpzSoftDeriv2_le_far (ε := ε) ha ha1 (half_pos hr)
              (bpzSoft_half_le_norm_sub hz hx)
            have e : (4 * a * (1 - a) + 2 * a) / (r / 2) ^ 2 =
                4 * (4 * a * (1 - a) + 2 * a) / r ^ 2 := by ring
            grind)]
        congr 1
        funext x
        rw [← add_smul]
        grind) (norm_bpzSoftMassDeriv_le_near (ε := ε) ha ha1 (bpz_nearPart_nonneg hw0 z₀ r)
                                      hzm hn1) hDf (by
        calc (2 * a * n₁) ^ 2 = 4 * a ^ 2 * n₁ ^ 2 := by ring
          _ ≤ 4 * a ^ 2 * (bpzSoftMassReal a ε w (M ω) z * n₂) := (mul_le_mul_of_nonneg_left hCS (by positivity)).trans (by gcongr)
          _ = bpzSoftMassReal a ε w (M ω) z * (4 * a ^ 2 * n₂) := by ring) (norm_bpzSoftMassDeriv2_le_near (ε := ε) ha ha1 (bpz_nearPart_nonneg hw0 z₀ r)
                                                 hzm hn2)
    unfold bpzMomField2
    grind
  have hbint : Integrable (fun ω => (4 * a ^ 2 * s * (s + 1) + s * K₂) * _ +
      16 * a ^ 2 * s * (s + 1) / r * _) P :=
    (hB2int.const_mul _).add (hB1int.const_mul _)
  exact ⟨by
      refine Integrable.mono' (hbint.add (hYint.const_mul
        (s * (s + 1) * (4 * a / r) ^ 2 + s * (4 * K₂ / r ^ 2)))) hF.aestronglyMeasurable ?_
      filter_upwards [hpath] with ω h
      exact (Eq.trans_le (by rw [sub_add_cancel]) (norm_add_le _ _)).trans (add_le_add h.2 h.1), Integrable.mono' (hYint.const_mul _) hG.aestronglyMeasurable
                    (hpath.mono fun ω h => h.1), ((integral_mono_ae (Integrable.mono' hbint (hF.sub hG).aestronglyMeasurable (hpath.mono fun ω h => h.2)).norm hbint (hpath.mono fun ω h => h.2)).trans_eq (by
                                         rw [integral_add (hB2int.const_mul _) (hB1int.const_mul _), integral_const_mul,
                                         integral_const_mul])).trans (by gcongr), hpath.mono fun ω h => h.1⟩

end DOZZ.Proofs

end
