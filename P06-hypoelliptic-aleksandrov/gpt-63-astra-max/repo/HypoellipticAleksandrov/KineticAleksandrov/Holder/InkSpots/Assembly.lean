module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.Covering.Leakage

/-! # Dimension-only constants and error absorption for ink spots -/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder.InkSpots

open Set MeasureTheory Covering

/-- Proportional gain from factor-eight kinetic selection. -/
def coveringGain (d : ℕ) : ℝ := ((8 : ℝ)^(4*d+2))⁻¹

/-- A single dimension-only constant absorbs both spatial and delayed leakage shells. -/
def coveringLeakage (d : ℕ) : ℝ :=
  (32+4*(5 : ℝ)^d+4*(d : ℝ))*(volume (unitCylinder d)).toReal

/-- The gain is positive and no larger than one half. -/
theorem coveringGain_bounds d : 0 < coveringGain d ∧ coveringGain d ≤ 1/2 := by
  have hB : 2 ≤ (8 : ℝ)^(4*d+2) := by
    rw [pow_add]
    have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := 4*d)
    norm_num
    nlinarith
  have heq : coveringGain d*(8 : ℝ)^(4*d+2) = 1 := inv_mul_cancel₀ (by positivity)
  exact ⟨inv_pos.mpr (by positivity), by nlinarith⟩

/-- The delayed multiplier is at least one for every positive natural height. -/
theorem delay_multiplier_ge_one {m : ℕ} (hm : 0 < m) :
    1 ≤ (m+1)/(m : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
  linarith

/-- A positive threshold leaves at least half of the multiplicative density factor. -/
theorem density_factor_bounds d {eta} (heta : 0 < eta) (heta1 : eta < 1) :
    1/2 ≤ 1-coveringGain d*eta ∧ 1-coveringGain d*eta ≤ 1 := by
  obtain ⟨hc, hc1⟩ := coveringGain_bounds d
  constructor <;> nlinarith

/-- The two small-height errors fit inside the chosen final leakage constant. -/
theorem absorb_covering_errors {e f V k n a q h s : ℝ}
    (hV : 0 ≤ V) (hk : 0 ≤ k) (hn : 0 ≤ n) (ha : 1/2 ≤ a) (hq : 1 ≤ q)
    (hh : 0 ≤ h) (hs : s ≤ h)
    (he : e ≤ a*q*(f+2*k*V*h)+2*n*V*s) :
    e ≤ q*a*(f+(32+4*k+4*n)*V*h) := by
  have hqa : 1/2 ≤ q*a := by nlinarith
  have hcoef : 0 ≤ (32+4*k+4*n)*V-2*k*V := by nlinarith
  have hcoeff : 2*n*V ≤ 1/2*((32+4*k+4*n)*V-2*k*V) := by nlinarith
  have herr : 2*n*V*s ≤ q*a*(((32+4*k+4*n)*V-2*k*V)*h) := by
    calc
      _ ≤ 2*n*V*h := mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ 1/2*(((32+4*k+4*n)*V-2*k*V)*h) := by
        nlinarith only [mul_le_mul_of_nonneg_right hcoeff hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right hqa (mul_nonneg hcoef hh)
  linarith

/-- When the error height is at least 1/16 the desired upper bound is already unit volume. -/
theorem trivial_large_height {V f C q a h : ℝ} (hV : 0 ≤ V) (hf : 0 ≤ f)
    (hC : 32*V ≤ C) (hq : 1 ≤ q) (ha : 1/2 ≤ a) (hh : 1/16 ≤ h) :
    V ≤ q*a*(f+C*h) := by
  have hqa : 1/2 ≤ q*a := by nlinarith
  have hCh : 2*V ≤ C*h := by nlinarith
  have hnon : 0 ≤ f+C*h := by nlinarith
  have h := mul_le_mul_of_nonneg_right hqa hnon
  nlinarith

/-! # Assembly for small radius cutoffs and small delayed height -/

/-- Small-cutoff ink spots follow from critical density, delayed unions and the two shells. -/
theorem ink_spots_small_cutoff {d} {E F}
    (hE : NullMeasurableSet E volume) (hbounded : Bornology.IsBounded E)
    (hEQ : E ⊆ unitCylinder d) {eta R} (heta : 0 < eta) (heta1 : eta < 1)
    (hR : 0 < R) (hRsmall : R ≤ 1/4) (m : ℕ) (hm : 0 < m)
    (hheight : (m : ℝ)*R^2 ≤ 1)
    (hstack : ∀ P r, 0 < r → backwardCylinder P r ⊆ unitCylinder d →
      (1-eta)*(volume (backwardCylinder P r)).toReal ≤
        (volume (E ∩ backwardCylinder P r)).toReal →
      r < R ∧ forwardStack P r m ⊆ F) :
    (volume E).toReal ≤ ((m+1)/m)*(1-coveringGain d*eta)*
      ((volume (F ∩ unitCylinder d)).toReal+coveringLeakage d*m*R^2) := by
  have hcutoff :=
    fun P r hr hsub hd => (hstack P r hr hsub hd).1
  have hred :
    (volume (E ∩ criticalUnion E eta)).toReal ≤
    (1-eta/8^(4*d+2))*(volume (criticalUnion E eta)).toReal :=
      cylinder_union_density_reduction Prod.fst Prod.snd (criticalParameters E eta) R
        (fun _ hz => hz.1)
        (fun z hz => (hcutoff z.1 z.2 hz.1 hz.2.1 (le_of_eq hz.2.2.symm)).le)
        E hE (ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
          (measure_mono (by
              intro X hX
              obtain ⟨z, hz, hmem⟩ := mem_iUnion₂.mp hX
              exact hz.2.1 hmem))) heta.le (fun _ hz => hz.2.2.le)
  have hEfinite := volume_bounded_ne_top hbounded
  have hsum := congrArg ENNReal.toReal (measure_inter_add_sdiff₀ (μ := volume) E
    (isOpen_criticalUnion E eta).measurableSet.nullMeasurableSet)
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top hEfinite (measure_mono inter_subset_left)) (ne_top_of_le_ne_top hEfinite (measure_mono sdiff_subset))] at hsum
  have he : (volume E).toReal ≤ (1-coveringGain d*eta)*(volume (criticalUnion E eta)).toReal+
      2*(d : ℝ)*(volume (unitCylinder d)).toReal*R^2 := by
    have heq : eta/(8 : ℝ)^(4*d+2) = coveringGain d*eta := by
      rw [coveringGain, div_eq_mul_inv, mul_comm]
    rw [heq] at hred
    have volume_outside_criticalUnion_le :
      (volume (E \ criticalUnion E eta)).toReal ≤
      2*d*(volume (unitCylinder d)).toReal*R^2 := by
      have hf : volume (unitCylinder d \ spatialCore d R) ≠ ⊤ :=
        ne_top_of_le_ne_top (volume_cylinder_pos_ne_top _ zero_lt_one).2
          (measure_mono sdiff_subset)
      refine (ENNReal.toReal_mono hf (measure_mono_ae ?_)).trans
        (by
          have hrad : 0 < 1-2*R^2 := by nlinarith
          have hcore : NullMeasurableSet (spatialCore d R) volume :=
            ((isOpen_lt continuous_const continuous_time).inter
              ((isOpen_lt continuous_time continuous_const).inter
                (((PDE.isOpen_euclideanBall 0 (1-2*R^2)).preimage continuous_position).inter
                  ((PDE.isOpen_euclideanBall 0 1).preimage continuous_velocity)))).measurableSet.nullMeasurableSet
          rw [volume_sdiff_toReal_of_subset hcore
            (spatialCore_subset_unit d hR hRsmall)
            (volume_cylinder_pos_ne_top _ zero_lt_one).2]
          rw [spatialCore, volume_roundBox_toReal d (by norm_num) hrad]
          nlinarith only [mul_le_mul_of_nonneg_right (one_sub_pow_lower d (by positivity : 0 ≤ 2*R^2)
            (by nlinarith : 2*R^2 ≤ 1)) (ENNReal.toReal_nonneg (a := volume (unitCylinder d)))])
      filter_upwards [(ae_restrict_iff'₀ hE).mp (ae_exists_critical_cylinder hE hbounded hEQ heta hR
        (hRsmall.trans (by norm_num : (1 : ℝ)/4 ≤ 1)) hcutoff)] with X hX
      intro hEX
      refine ⟨hEQ hEX.1, ?_⟩
      intro hcore
      obtain ⟨P, r, hr, _, hmem, hPQ, heq⟩ := hX hEX.1 (by
        simpa using (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt
          (by nlinarith : 0 < 1-2*R^2)).mp hcore.2.2.1)
      apply hEX.2
      exact mem_iUnion₂.mpr ⟨(P,r), ⟨hr, hPQ, heq⟩, hmem⟩
    linarith only [hsum, hred, volume_outside_criticalUnion_le]
  have ha := density_factor_bounds d heta heta1
  have he' : (volume E).toReal ≤
      (1-coveringGain d*eta)*(((m : ℝ)+1)/m)*
        ((volume (F ∩ unitCylinder d)).toReal+
          2*(5 : ℝ)^d*(volume (unitCylinder d)).toReal*(m*R^2))+
      2*(d : ℝ)*(volume (unitCylinder d)).toReal*R^2 := by
    nlinarith only [he, mul_le_mul_of_nonneg_left
      (criticalUnion_delay_bound hR (hRsmall.trans (by norm_num)) m hm hheight hstack)
      (by linarith only [ha.1] : 0 ≤ 1-coveringGain d*eta)]
  have hs : R^2 ≤ m*R^2 := by
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [sq_nonneg R]
  simpa [coveringLeakage, mul_assoc] using (absorb_covering_errors
    (ENNReal.toReal_nonneg)
    (by positivity : 0 ≤ (5 : ℝ)^d) (Nat.cast_nonneg d) ha.1 (delay_multiplier_ge_one hm)
    (by positivity : 0 ≤ m*R^2) hs he')

end HypoellipticAleksandrov.KineticAleksandrov.Holder.InkSpots

namespace HypoellipticAleksandrov.KineticAleksandrov.Holder

open Set MeasureTheory Covering InkSpots

/-! # Internally proved kinetic crawling ink spots

The theorem retains the full statement, including every quantifier and both error
and delay factors. Critical cylinders, density reduction, delayed unions and leakage
are all proved internally. No external covering premise is used.
-/

/-- Kinetic crawling ink spots with dimension-only constants and the leakage error. -/
theorem kinetic_crawling_ink_spots_aux d (_hd : 1 ≤ d) :
    ∃ c_d C_d, 0 < c_d ∧ c_d < 1 ∧ 0 < C_d ∧
      ∀ m, 0 < m →
      ∀ eta r₀, 0 < eta → eta < 1 → 0 < r₀ → r₀ < 1 →
      ∀ E F,
        Bornology.IsBounded E → Bornology.IsBounded F →
        NullMeasurableSet E volume → NullMeasurableSet F volume →
        E ⊆ F ∩ backwardCylinder ⟨0, 0, 0⟩ 1 →
        (∀ P r, 0 < r →
          backwardCylinder P r ⊆ backwardCylinder ⟨0, 0, 0⟩ 1 →
          (1 - eta) * (volume (backwardCylinder P r)).toReal ≤
            (volume (E ∩ backwardCylinder P r)).toReal →
          r < r₀ ∧ forwardStack P r m ⊆ F) →
        (volume E).toReal ≤
          ((m + 1) / m) * (1 - c_d * eta) *
            ((volume (F ∩ backwardCylinder (⟨0, 0, 0⟩ : KineticPoint d) 1)).toReal +
              C_d * m * r₀ ^ 2) := by
  obtain ⟨hc, hc1⟩ := coveringGain_bounds d
  obtain ⟨hC, hCV⟩ :
    0 < coveringLeakage d ∧
    32*(volume (unitCylinder d)).toReal ≤ coveringLeakage d := by
    have hV : 0 < (volume (unitCylinder d)).toReal := ENNReal.toReal_pos
      (volume_cylinder_pos_ne_top _ zero_lt_one).1.ne'
      (volume_cylinder_pos_ne_top _ zero_lt_one).2
    have hn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    have hk : 0 ≤ (5 : ℝ)^d := by positivity
    dsimp [coveringLeakage]
    constructor <;> nlinarith
  refine ⟨coveringGain d, coveringLeakage d, hc, by linarith, hC, ?_⟩
  intro m hm eta R heta heta1 hR hR1 E F hEb _hFb hE _hF hEF hstack
  have hEQ : E ⊆ unitCylinder d := fun X hX => (hEF hX).2
  by_cases hsmall : R ≤ 1/4
  · by_cases hheight : m*R^2 ≤ 1
    · exact ink_spots_small_cutoff hE hEb hEQ heta heta1 hR hsmall m hm hheight hstack
    · have hlarge : 1/16 ≤ (m : ℝ)*R^2 := by linarith only [hheight]
      exact (ENNReal.toReal_mono (volume_cylinder_pos_ne_top _ zero_lt_one).2
        (measure_mono hEQ)).trans (by simpa [mul_assoc, unitCylinder] using (trivial_large_height
          (ENNReal.toReal_nonneg (a := volume (unitCylinder d)))
          (ENNReal.toReal_nonneg (a := volume (F ∩ unitCylinder d))) hCV
          (delay_multiplier_ge_one hm) (density_factor_bounds d heta heta1).1 hlarge))
  · have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hlarge : 1/16 ≤ (m : ℝ)*R^2 := by nlinarith
    exact (ENNReal.toReal_mono (volume_cylinder_pos_ne_top _ zero_lt_one).2
      (measure_mono hEQ)).trans (by simpa [mul_assoc, unitCylinder] using (trivial_large_height
        (ENNReal.toReal_nonneg)
        (ENNReal.toReal_nonneg (a := volume (F ∩ unitCylinder d))) hCV
        (delay_multiplier_ge_one hm) (density_factor_bounds d heta heta1).1 hlarge))

end HypoellipticAleksandrov.KineticAleksandrov.Holder
