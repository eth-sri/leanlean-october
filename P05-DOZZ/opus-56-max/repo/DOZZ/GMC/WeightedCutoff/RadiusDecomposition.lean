module

public import DOZZ.GMC.WeightedCutoff.SmallBound
public import DOZZ.GMC.Moments.WeightedCutoffPositiveSubunit
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

theorem exists_compact_cutoff_scale_bounds {Γ : Set ℝ} (hΓ : IsCompact Γ) (hΓpos : ∀ γ ∈ Γ, 0 < γ) {T : Set (ℝ × ℝ)} (hT : IsCompact T) (a b : ℝ) (ha : 0 < a) :
    ∃ L U , 0 < L ∧ 0 < U ∧
      (∀ γ ∈ Γ, ∀ t ∈ T, a ^ weightedCutoffMomentScaleExponent γ t.1 t.2 ≤ U) ∧
       ∀ γ ∈ Γ, ∀ t ∈ T, ∀ R ∈ Set.Icc a b,
        L ≤ R ^ weightedCutoffMomentScaleExponent γ t.1 t.2  := by
  let S  := Γ ×ˢ (T ×ˢ Set.Icc a b)
  have hQ : ContinuousOn (Q) Γ := by
    apply ContinuousOn.add
    · exact continuousOn_const.div continuousOn_id fun γ hγ => (hΓpos γ hγ).ne'
    fun_prop
  have hQS : ContinuousOn (fun u : _ => Q u.1) S :=
    hQ.comp continuousOn_fst fun u hu => hu.1
  let f (u : ℝ × ((ℝ × ℝ) × ℝ)) := u.2.2 ^ weightedCutoffMomentScaleExponent u.1 u.2.1.1 u.2.1.2
  have hf : ContinuousOn f S := by
    dsimp [f, weightedCutoffMomentScaleExponent]
    apply ContinuousOn.rpow
    · fun_prop
    · fun_prop
    grind
  obtain ⟨L, hL, hLower⟩ := (hΓ.prod (hT.prod isCompact_Icc)).exists_forall_le' hf fun u hu =>
                     Real.rpow_pos_of_pos (ha.trans_le hu.2.2.1) _
  let V  := Γ ×ˢ T
  have hV  := hΓ.prod hT
  have hQV : ContinuousOn (fun u : _ => Q u.1) V :=
    hQ.comp continuousOn_fst fun u hu => hu.1
  let g (u : ℝ × (ℝ × ℝ)) := a ^ weightedCutoffMomentScaleExponent u.1 u.2.1 u.2.2
  have hg : ContinuousOn g V := by
    have ha0  := ha.ne'
    fun_prop [weightedCutoffMomentScaleExponent]
  obtain ⟨U, hU, hnorm⟩ := (hV.image_of_continuousOn hg).isBounded.exists_pos_norm_le
  refine ⟨L, U, hL, hU, ?_, ?_⟩
  · intro γ hγ t ht
    have h := hnorm _ ⟨(γ, t), ⟨hγ, ht⟩, rfl⟩
    exact (le_abs_self _).trans (by assumption)
  · intro γ hγ t ht R hR
    exact hLower (γ, t, R) ⟨hγ, ht, hR⟩

theorem ennreal_rpow_add_le_uniform_order_cap {a b : ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (a + b) ^ p ≤ 2 ^ q * (a ^ p + b ^ p) := by
  have htwo : (2 : ℝ≥0∞) ^ p ≤ _ :=
    ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hpq
  rcases le_total a b with hab | hba
  · exact ((ENNReal.rpow_le_rpow (by grind [two_mul, add_comm, add_le_add_right]) hp).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp)).trans (mul_le_mul' htwo (le_add_of_nonneg_left (by positivity)))
  · exact (ENNReal.rpow_le_rpow (by grind [two_mul, add_comm, add_le_add_left]) hp).trans ((ENNReal.mul_rpow_of_nonneg _ _ hp).trans_le (mul_le_mul' htwo (le_add_of_nonneg_right (by positivity))))

end DOZZ.Proofs
