/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.ShiftEquations.Quotient.RemovablePeriodic
public import DOZZ.ShiftEquations.Shift.ShiftGluing
public import DOZZ.ShiftEquations.Strip.CoulombLimit

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Complex Filter _root_.Set Topology

/-! # The dual crossing product and the centered shift coefficient -/

/-- Analytic parameters for the dual crossing with its first charge variable. -/
def dualFirstCase_A (γ : ℝ) (a₂ a₃ z : ℂ) : ℂ :=
  (2 / γ : ℂ) / 2 * (z + a₂ + a₃ - 2 / γ - 2 * Q γ)
def dualFirstCase_B (γ : ℝ) (a₂ a₃ z : ℂ) : ℂ :=
  (2 / γ : ℂ) / 2 * (z + a₂ - a₃ - 2 / γ)
def dualFirstCase_C (γ : ℝ) (z : ℂ) : ℂ := (2 / γ : ℂ) * z - (2 / γ : ℂ) ^ 2
/-- Product of the two distinct dual crossing multipliers. -/
def dualFirstCase_crossingProduct (γ : ℝ) (a₂ a₃ z : ℂ) : ℂ :=
  let A := dualFirstCase_A γ a₂ a₃ z
  let B := dualFirstCase_B γ a₂ a₃ z
  let c := dualFirstCase_C γ z
  let d := dualFirstCase_C γ a₂
  (lFun A * lFun B / (lFun c * lFun (d - 1))) *
    (lFun (d - 1) * lFun (2 - c) / (lFun (d - A) * lFun (d - B)))
/-- The l-function reciprocal identity is valid with the totalized convention of `lFun`. -/
theorem dualFirstCase_lFun_one_sub (z : ℂ) : lFun (1 - z) = (lFun z)⁻¹ := by
  unfold lFun
  simp
/-- Complexification of the literal real Gauss parameters. -/
theorem dualFirstCase_parameters (γ x a₂ a₃ : ℝ) (hγ : γ ≠ 0) :
    dualFirstCase_A γ a₂ a₃ x = gaussParameterA γ (2 / γ) x a₂ a₃ ∧
    dualFirstCase_B γ a₂ a₃ x = gaussParameterB γ (2 / γ) x a₂ a₃ ∧
    dualFirstCase_C γ x = gaussParameterC γ (2 / γ) x ∧
    dualFirstCase_C γ a₂ - 1 =
      (gaussParameterA γ (2 / γ) x a₂ a₃ + gaussParameterB γ (2 / γ) x a₂ a₃ - gaussParameterC γ (2 / γ) x) := by
  have hg := Complex.ofReal_ne_zero.mpr hγ
  unfold dualFirstCase_A dualFirstCase_B dualFirstCase_C gaussParameterA gaussParameterB gaussParameterC Q
  push_cast
  grind
/-- The product is exactly the product of the two coefficients `dualCrossingMultiplier` and
`dualCrossingL` of the dual crossing seeds on the real slice. -/
theorem dualFirstCase_crossingProduct_ofReal (γ x a₂ a₃ : ℝ) (hγ : γ ≠ 0) :
    dualFirstCase_crossingProduct γ a₂ a₃ x =
      (dualCrossingMultiplier γ a₃ x a₂ * dualCrossingL γ a₂ x a₃ : ℝ) := by
  obtain ⟨hA, hB, hc, _hd⟩ := dualFirstCase_parameters γ x a₂ a₃ hγ
  have hab : gaussParameterA γ (2 / γ) x a₂ a₃ + gaussParameterB γ (2 / γ) x a₂ a₃ =
      gaussParameterC γ (2 / γ) x + gaussParameterC γ (2 / γ) a₂ - 1 := by
    unfold gaussParameterA gaussParameterB gaussParameterC Q
    field_simp; ring
  unfold dualFirstCase_crossingProduct dualCrossingMultiplier dualCrossingL
  dsimp only
  rw [hA, hB, hc, (dualFirstCase_parameters γ a₂ x a₃ hγ).2.2.1, show (gaussParameterC γ (2 / γ) a₂ : ℂ) - 1 =
      ((gaussParameterC γ (2 / γ) a₂ - 1 : ℝ) : ℂ) by simp]
  have habc : (gaussParameterA γ (2 / γ) x a₂ a₃ : ℂ) + gaussParameterB γ (2 / γ) x a₂ a₃ =
      gaussParameterC γ (2 / γ) x + gaussParameterC γ (2 / γ) a₂ - 1 := by exact_mod_cast hab
  conv_lhs => rhs; lhs; rhs; rhs; equals ((gaussParameterC γ (2 / γ) a₂ - gaussParameterA γ (2 / γ) x a₂ a₃ -
    gaussParameterB γ (2 / γ) x a₂ a₃ + 1 : ℝ) : ℂ) =>
    push_cast; linear_combination habc
  simp only [← Complex.ofReal_sub, lFun_ofReal, Complex.ofReal_re]
  push_cast
  grind
/-- The crossing product is meromorphic on the whole plane. -/
theorem dualFirstCase_crossingProduct_meromorphic (γ : ℝ) (a₂ a₃ : ℂ) :
    MeromorphicOn (dualFirstCase_crossingProduct γ a₂ a₃) univ := by
  intro z _
  have hA : AnalyticAt ℂ (dualFirstCase_A γ a₂ a₃) z := by unfold dualFirstCase_A; fun_prop
  have hB : AnalyticAt ℂ (dualFirstCase_B γ a₂ a₃) z := by unfold dualFirstCase_B; fun_prop
  have hc : AnalyticAt ℂ (dualFirstCase_C γ) z := by unfold dualFirstCase_C; fun_prop
  exact ((meromorphicAt_lFun_comp hA).fun_mul (meromorphicAt_lFun_comp hB)).fun_div
    ((meromorphicAt_lFun_comp hc).fun_mul analyticAt_const.meromorphicAt) |>.fun_mul
    ((analyticAt_const.meromorphicAt.fun_mul (meromorphicAt_lFun_comp (analyticAt_const.sub hc))).fun_div
      ((meromorphicAt_lFun_comp (analyticAt_const.sub hA)).fun_mul
        (meromorphicAt_lFun_comp (analyticAt_const.sub hB))))

/-! # Cancellation of the two dual crossing coefficients -/

/-- The algebraic cancellation retains the literal centered shift coefficient. -/
theorem dualFirstCase_coefficient_product (γ : ℝ) (a₂ a₃ z : ℂ) (hγ : γ ≠ 0)
    (hA : lFun (dualFirstCase_A γ a₂ a₃ z) ≠ 0)
    (hB : lFun (dualFirstCase_B γ a₂ a₃ z) ≠ 0)
    (hc : lFun (dualFirstCase_C γ z) ≠ 0)
    (hd : lFun (dualFirstCase_C γ a₂ - 1) ≠ 0)
    (hD : lFun ((2 / γ) / 2 * (z - a₂ + a₃ - 2 / γ)) ≠ 0)
    (hE : lFun ((2 / γ) / 2 * (-z + a₂ + a₃ - 2 / γ)) ≠ 0) :
    dualFirstCase_crossingProduct γ a₂ a₃ z * shiftCoeffA γ (2 / γ) z a₂ a₃ =
      lFun (-(4 / γ ^ 2 : ℝ)) * lFun (2 * z / γ) *
        lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * z / γ) := by
  have hg := Complex.ofReal_ne_zero.mpr hγ
  let χ : ℂ := 2 / γ
  let D := χ / 2 * (z - a₂ + a₃ - χ)
  let E := χ / 2 * (-z + a₂ + a₃ - χ)
  have hda : dualFirstCase_C γ a₂ - dualFirstCase_A γ a₂ a₃ z = 1 - D := by
    unfold dualFirstCase_C dualFirstCase_A D χ Q
    push_cast
    field_simp; ring
  have hdb : dualFirstCase_C γ a₂ - dualFirstCase_B γ a₂ a₃ z = E := by
    unfold dualFirstCase_C dualFirstCase_B E χ
    ring
  have hn : χ ^ 2 = (4 / γ ^ 2 : ℝ) := by dsimp only [χ]; push_cast; field_simp; ring
  have hz : χ * z = 2 * z / γ := by ring
  have hC : 2 - dualFirstCase_C γ z = 2 + χ ^ 2 - χ * z := by unfold dualFirstCase_C χ; ring
  conv_lhs => arg 2; equals lFun (-χ ^ 2) * lFun (χ * z) * lFun (dualFirstCase_C γ z) * lFun E /
    (lFun (dualFirstCase_A γ a₂ a₃ z) * lFun (dualFirstCase_B γ a₂ a₃ z) * lFun D) =>
    unfold shiftCoeffA
    conv_lhs => lhs; rhs; rhs; equals E => dsimp only [E]; ring
    conv_lhs => rhs; lhs; rhs; rhs; equals dualFirstCase_B γ a₂ a₃ z =>
      dsimp only [dualFirstCase_B, χ]
      ring
    conv_lhs => rhs; rhs; rhs; equals D => dsimp only [D]; ring
    rfl
  unfold dualFirstCase_crossingProduct
  simp [hda, hdb, dualFirstCase_lFun_one_sub, hC, ← hn, ← hz]
  grind
/-- The dual seed and reflection/gluing equations give the centered shift without dividing
by the structure constant or by the reflection coefficient. -/
theorem dualFirstCase_scalar_shift (P A K D R B Cm Cp : ℂ) (hD : D ≠ 0) (hK : K ≠ 0)
    (hc : P * A = D) (hs : Cm = P * (-K * R / D) * B) (hg : Cp = R * B) :
    Cp = -(1 / K) * A * Cm := by
  grind
/-- Every nonconstant affine l-factor is nonzero away from a locally finite set. -/
theorem dualFirstCase_affine_lFun (c d : ℂ) (hc : c ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, lFun (c * z + d) ≠ 0 := eventually_affine_lFun_ne_zero hc
/-- The constant crossing factor is finite and nonzero for a near-Q charge. -/
theorem dualFirstCase_fixed_factor_ne_zero {γ a : ℝ} (hγ : 0 < γ)
    (hlo : Q γ - γ / 2 < a) (hhi : a < Q γ) :
    lFun (dualFirstCase_C γ a - 1) ≠ 0 := by
  have hg := Complex.ofReal_ne_zero.mpr hγ.ne'
  conv_lhs => rhs; equals (-(2 / γ) * (Q γ - a) : ℝ) =>
    unfold dualFirstCase_C Q
    push_cast
    field_simp; ring
  apply lFun_ne_zero_of_forall_ne_int
  intro n hn
  have hn' := Complex.ofReal_inj.mp (by assumption)
  have hlt : -(2 / γ) * (Q γ - a) < 0 := by
    linarith only [(mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) hγ) (sub_pos.mpr hhi))]
  have hgt : -1 < -(2 / γ) * (Q γ - a) := by
    have ht : Q γ - a < γ / 2 := by linarith
    have hm := mul_lt_mul_of_pos_left ht (div_pos (by norm_num : (0 : ℝ) < 2) hγ)
    conv at hm => rhs; equals 1 => field_simp
    linarith only [hm]
  rw [hn'] at hlt hgt
  have hnlo : (-1) < n := by exact_mod_cast hgt
  have hnhi : n < 0 := by exact_mod_cast hlt
  omega
/-- The coefficient cancellation is valid codiscretely on the whole plane. -/
theorem dualFirstCase_coefficient_product_codiscrete (γ : ℝ) (a₂ a₃ : ℂ) (hγ : γ ≠ 0)
    (hd : lFun (dualFirstCase_C γ a₂ - 1) ≠ 0) :
    ∀ᶠ z in codiscrete ℂ,
      dualFirstCase_crossingProduct γ a₂ a₃ z * shiftCoeffA γ (2 / γ) z a₂ a₃ =
        lFun (-((4 / γ ^ 2 : ℝ) : ℂ)) * lFun (2 * z / γ) *
          lFun (2 + (4 / γ ^ 2 : ℝ) - 2 * z / γ) := by
  have hg : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  let χ : ℂ := 2 / γ
  have hχ : χ ≠ 0 := div_ne_zero (by norm_num) hg
  have hχh : χ / 2 ≠ 0 := div_ne_zero hχ (by norm_num)
  filter_upwards [(dualFirstCase_affine_lFun (χ / 2) (χ / 2 * (a₂ + a₃ - χ - 2 * Q γ)) hχh), (dualFirstCase_affine_lFun (χ / 2) (χ / 2 * (a₂ - a₃ - χ)) hχh), (dualFirstCase_affine_lFun χ (-χ ^ 2) hχ), (dualFirstCase_affine_lFun (χ / 2) (χ / 2 * (-a₂ + a₃ - χ)) hχh), (dualFirstCase_affine_lFun (-(χ / 2)) (χ / 2 * (a₂ + a₃ - χ)) (neg_ne_zero.mpr hχh))] with z hzA hzB hzc hzD hzE
  refine dualFirstCase_coefficient_product γ a₂ a₃ z hγ ?_ ?_ ?_ hd ?_ ?_
  · convert hzA using 1
    unfold dualFirstCase_A χ
    congr 1
    ring
  · convert hzB using 1
    unfold dualFirstCase_B χ
    congr 1
    ring
  · assumption
  · grind
  · grind

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.Set Topology

/-! # Continuing real dual seeds and preserving common representatives -/

/-- A real interval determines a meromorphic identity on its horizontal strip. -/
theorem dualFirstCase_continue_interval {F G : ℂ → ℂ} {H lo hi : ℝ}
    (hH : 0 < H) (hlohi : lo < hi)
    (hF : MeromorphicOn F (horizontalStrip H)) (hG : MeromorphicOn G (horizontalStrip H))
    (he : ∀ x : ℝ, lo < x → x < hi → F x = G (x : ℂ)) :
    F =ᶠ[codiscreteWithin (horizontalStrip H)] G := by
  apply eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
  intro z hz
  exact (ShiftGluing.meromorphicOn_eventuallyEq_of_frequently hF hG
    (convex_horizontalStrip H).isPreconnected (by
      simpa [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using hH) hz (frequently_eq_of_real_interval ((lo + hi) / 2) ((hi - lo) / 4)
      (by linarith) F G (fun x hx => he x
        (by grind)
        (by grind)))).mono fun _ hw _ => hw
/-- Translations by real numbers preserve meromorphic strip germs. -/
theorem dualFirstCase_meromorphic_translate {F : ℂ → ℂ} {H : ℝ}
    (hF : MeromorphicOn F (horizontalStrip H)) (t : ℝ) :
    MeromorphicOn (fun z => F (z + t)) (horizontalStrip H) := by
  intro z hz
  exact (hF (z + t) ((add_real_mem_horizontalStrip H z t).mpr hz)).comp_analyticAt (g := fun w : ℂ => w + t)
    (analyticAt_id.add analyticAt_const)
/-- Pulling a strip-codiscrete statement back by a real translation preserves its exceptions. -/
theorem dualFirstCase_codiscreteWithin_translate {p : ℂ → Prop} {H : ℝ}
    (hp : ∀ᶠ z in codiscreteWithin (horizontalStrip H), p z) (t : ℝ) :
    ∀ᶠ z in codiscreteWithin (horizontalStrip H), p (z + t) := by
  apply eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mpr
  intro z hz
  filter_upwards [ShiftGluing.eventually_comp_add _ (eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hp
    (z + t) ((add_real_mem_horizontalStrip H z t).mpr hz))] with w hw hws
  exact hw ((add_real_mem_horizontalStrip H w t).mpr hws)
/-- Reflection across a real point preserves meromorphic strip germs. -/
theorem dualFirstCase_meromorphic_reflect {F : ℂ → ℂ} {H : ℝ}
    (hF : MeromorphicOn F (horizontalStrip H)) (t : ℝ) :
    MeromorphicOn (fun z => F (t - z)) (horizontalStrip H) := by
  intro z hz
  exact (hF _ (by
    simpa only [horizontalStrip, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im,
      zero_sub, abs_neg] using hz)).comp_analyticAt (analyticAt_const.sub analyticAt_id)
/-- One common pair supports physical values, reflection identification, gluing and the dual
shift after shrinking the strip and assigning zero to the structure constant outside it. -/
theorem dualFirstCase_common_representative (F R D A : ℂ → ℂ)
    (H b q : ℝ) (hH : 0 < H)
    (hF : MeromorphicOn F (horizontalStrip H)) (hR : MeromorphicOn R (horizontalStrip H))
    (hRD : R =ᶠ[codiscreteWithin (horizontalStrip H)] D)
    (hglue : ∀ᶠ z in codiscreteWithin (horizontalStrip H), F z = R z * F (q - z))
    (hshift : ∀ᶠ z in codiscreteWithin (horizontalStrip H), F (z + b) = A z * F (z - b)) :
    ∃ C S : ℂ → ℂ,
      MeromorphicOn C (horizontalStrip (H / 2)) ∧
      MeromorphicOn S (horizontalStrip (H / 2)) ∧
      EqOn C F (horizontalStrip (H / 2)) ∧
      (∀ z : ℂ, z ∉ horizontalStrip (H / 2) → C z = 0) ∧ EqOn S R (horizontalStrip (H / 2)) ∧
      S =ᶠ[codiscrete ℂ] D ∧
      (∀ᶠ z in codiscrete ℂ, C z = S z * C (q - z)) ∧
      ∀ᶠ z in codiscrete ℂ, C (z + b) = A z * C (z - b) := by
  classical
  let C := fun z => if z ∈ horizontalStrip (H / 2) then F z else 0
  have hCF : EqOn C F (horizontalStrip (H / 2)) := fun z hz => by
    grind
  let S := fun z => if z ∈ horizontalStrip (H / 2) then R z else D z
  have hRS : EqOn R S (horizontalStrip (H / 2)) := fun z hz => by
    grind
  have hsub : horizontalStrip (H / 2) ⊆ horizontalStrip H :=
    fun _ hz => hz.trans (half_lt_self hH)
  have hclosure : closure (horizontalStrip (H / 2)) ⊆ horizontalStrip H := by
    exact fun z hz => (closure_minimal (fun z hz => (show |z.im| < H / 2 from hz).le) (isClosed_le Complex.continuous_im.abs continuous_const) hz).trans_lt (half_lt_self hH)
  refine ⟨C, S, (hF.mono_set hsub).congr hCF.symm (isOpen_horizontalStrip _), (hR.mono_set hsub).congr hRS (isOpen_horizontalStrip _),
    hCF, (fun z hz => by grind), hRS.symm, ?_, ?_, ?_⟩
  · filter_upwards [(codiscreteWithin_restrict_closure (isOpen_horizontalStrip H) hclosure hRD)] with z hz
    grind
  · filter_upwards [(codiscreteWithin_restrict_closure (isOpen_horizontalStrip H) hclosure hglue)] with z hz
    have href : q - z ∈ horizontalStrip (H / 2) ↔ z ∈ horizontalStrip (H / 2) := by
      simp [horizontalStrip, mem_ofPred_eq, Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
    grind
  · filter_upwards [(codiscreteWithin_restrict_closure (isOpen_horizontalStrip H) hclosure hshift)] with z hz
    have hp := add_real_mem_horizontalStrip (H / 2) z b
    have hm : z - b ∈ horizontalStrip (H / 2) ↔ z ∈ horizontalStrip (H / 2) := by
      simpa [sub_eq_add_neg, Complex.ofReal_neg] using add_real_mem_horizontalStrip _ z (-b)
    grind
/-- Any additional homogeneous global shift survives the same zero extension. -/
theorem dualFirstCase_transfer_global_shift (F C A : ℂ → ℂ) (h b : ℝ)
    (hCF : EqOn C F (horizontalStrip h))
    (hCzero : ∀ z : ℂ, z ∉ horizontalStrip h → C z = 0)
    (hshift : ∀ᶠ z in codiscrete ℂ, F (z + b) = A z * F (z - b)) :
    ∀ᶠ z in codiscrete ℂ, C (z + b) = A z * C (z - b) := by
  filter_upwards [hshift] with z hz
  have hp := add_real_mem_horizontalStrip h z b
  have hm : z - b ∈ horizontalStrip h ↔ z ∈ horizontalStrip h := by
    simpa [sub_eq_add_neg, Complex.ofReal_neg] using add_real_mem_horizontalStrip h z (-b)
  grind

/-! # The strict dual fusion window inside the first-case charge box -/

/-- A nonempty interval near Q simultaneously supports the dual fusion and both physical
shifted charges. -/
theorem dualFirstCase_seed_interval (γ e a₂ a₃ : ℝ) (hγ : 0 < γ) (he : e < γ / 4)
    (h₂ : Q γ - e < a₂) (h₃ : Q γ - e < a₃) :
    ∃ lo : ℝ, lo < Q γ ∧ ∀ x : ℝ, lo < x → x < Q γ →
      2 * Q γ + 2 / γ < x + a₂ + a₃ ∧
      (2 * e < x - 2 / γ ∧ x - 2 / γ < Q γ) ∧
      (2 * e < 2 * Q γ - x - 2 / γ ∧ 2 * Q γ - x - 2 / γ < Q γ) := by
  refine ⟨max (max (2 * Q γ + 2 / γ - a₂ - a₃) (2 * e + 2 / γ)) (Q γ - 2 / γ), ?_, ?_⟩
  · apply max_lt
    · apply max_lt
      · unfold Q at *
        linarith
      · unfold Q
        linarith
    · have : 0 < 2 / γ := div_pos (by norm_num) hγ
      linarith
  · intro x hx hxQ
    have hsum := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hlo := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have href := lt_of_le_of_lt (le_max_right _ _) hx
    refine ⟨by linarith, ⟨by linarith, ?_⟩,
      ⟨?_, by linarith⟩⟩
    · linarith
    · linarith
/-- Reflection Gamma poles do not occur in the near-Q seed interval. -/
theorem dualFirstCase_poleFree {γ a : ℝ} (hγ : 0 < γ)
    (hlo : Q γ - γ / 2 < a) : ReflectionPoleFree γ a := by
  intro n hn
  have hp : reflectionExponent γ a < 1 := by
    apply (div_lt_iff₀ hγ).mpr
    linarith only [hlo]
  grind
/-- The full structure constant inherits the permutation symmetry of the unit-volume structure
constant (`unitVolumeStructureConstant_swap12`). -/
theorem dualFirstCase_structure_swap12 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → Distr) (M : Ω → Measure ℂ) (γ μ a b c : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M) :
    structureConstant P M γ μ a b c = structureConstant P M γ μ b a c := by
  rw [residue_structureConstant_eq_unitVolume, residue_structureConstant_eq_unitVolume,
    unitVolumeStructureConstant_swap12 P X M γ a b c hγ hγ2 hX hM]
  unfold sExp; ring

end DOZZ.Proofs

section

/-! # The first-case dual structure shift, independent of the DOZZ roots

The four explicit external inputs are the two dual crossing seeds (`DOZZ.dual_crossing_seed_one`,
`DOZZ.dual_crossing_seed_two`), the common reflected/glued representative of
`DOZZ.structureConstant_reflected_shift_and_gluing`, and the identification of the reflection
coefficient off its Gamma poles. Their complete statements are reproduced as conditional inputs.
-/
open MeasureTheory _root_.ProbabilityTheory Filter Topology _root_.Set
open scoped _root_.ENNReal _root_.NNReal
universe u
namespace DOZZ.Proofs
theorem structureConstant_dual_shift_strip_first_case_joint
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hsmall : η ≤ γ / 4)
    (hseedOne : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        structureConstant P M γ μ (α - 2 / γ) ε α' =
          dualCrossingMultiplier γ α' α ε *
            reflectionR P γ μ ε Bε Z *
              structureConstant P M γ μ α (2 * Q γ - ε - 2 / γ) α')
    (hseedTwo : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε Bα : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        IsReflectionData P γ α Bα Z ∧
        reflectionR P γ μ ε Bε Z *
            structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
          dualCrossingL γ ε α α' *
            reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hG8 : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (_hγ : 0 < γ) (_hγ2 : γ < 2) (_hμ : 0 < μ)
    (_hη : 0 < η ∧ Q γ - 2 * η > γ)
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (_hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (_hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ),
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (α₂ : ℂ) (α₃ : ℂ) *
                    C (z - γ / 2)))
    (hOff : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (γ μ α : ℝ)
    (_hγ : 0 < γ) (_hγ2 : γ < 2) (_hμ : 0 < μ)
    (_hα : γ / 2 < α ∧ α < Q γ) (_hPole : ReflectionPoleFree γ α)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (_hData : IsReflectionData P γ α B Z),
    (reflectionR P γ μ α B Z : ℂ) = reflectionDOZZ γ μ (α : ℂ)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, R z = reflectionDOZZ γ μ z) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C (z + 2 / γ) =
                  -(1 / (Real.pi * dualMu γ μ)) *
                    shiftCoeffA γ (2 / γ) z (α₂ : ℂ) (α₃ : ℂ) *
                      C (z - 2 / γ)) ∧
              ∀ᶠ z in codiscrete ℂ,
                C (z + γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z (α₂ : ℂ) (α₃ : ℂ) *
                    C (z - γ / 2) := by
  /- Shrinking around a fixed pair handles the endpoint eta = gamma/4. -/
  have dualFirstCase_shrink :
      ∃ e : ℝ, 0 < e ∧ e < η ∧ e < γ / 4 ∧ γ < Q γ - 2 * e ∧
        (Q γ - e < α₂ ∧ α₂ < Q γ) ∧ (Q γ - e < α₃ ∧ α₃ < Q γ) := by
    let d := max (Q γ - α₂) (Q γ - α₃)
    have hd : 0 < d := (sub_pos.mpr hα₂.2).trans_le (le_max_left _ _)
    have hdη : d < η := max_lt (by linarith) (by linarith)
    refine ⟨(d + η) / 2, by linarith, by linarith,
      by linarith, by linarith,
      ⟨?_, hα₂.2⟩, ⟨?_, hα₃.2⟩⟩
    · have := le_max_left (Q γ - α₂) (Q γ - α₃)
      linarith
    · have := le_max_right (Q γ - α₂) (Q γ - α₃)
      linarith
  obtain ⟨e, he, heη, hesmall, hewindow, he₂, he₃⟩ :=
    dualFirstCase_shrink
  obtain ⟨B, Z, hZ, hB, H, hH, F, R, hF, hR, hFreal, hRreal, hglue, _hreflected⟩ :=
    hG8 P X M γ μ e hγ hγ2 hμ ⟨he, hewindow⟩ hX hM α₂ α₃ he₂ he₃
  have hχ : 0 < 2 / γ := div_pos (by norm_num) hγ
  have hχb : γ / 2 < 2 / γ := by
    apply (div_lt_div_iff₀ (by norm_num) hγ).mpr
    nlinarith only [hγ, hγ2]
  have hq : Q γ = 2 / γ + γ / 2 := rfl
  have hRD : R =ᶠ[codiscreteWithin (horizontalStrip H)] reflectionDOZZ γ μ := by
    apply dualFirstCase_continue_interval hH (lo := max (γ / 2) (2 / γ)) (hi := Q γ)
    · apply max_lt <;> rw [hq] <;> linarith only [hγ, hχ]
    · exact hR
    · exact (meromorphicOn_reflectionDOZZ γ μ hγ hγ2 hμ).mono_set (subset_univ _)
    · intro x hx hxQ
      have hxb : γ / 2 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxc : Q γ - γ / 2 < x := by rw [hq]; linarith only [lt_of_le_of_lt (le_max_right _ _) hx]
      exact hRreal x hxb hxQ ▸ hOff P γ μ x hγ hγ2 hμ ⟨hxb, hxQ⟩ (dualFirstCase_poleFree hγ hxc) (B x) Z (hB x hxb hxQ)
  obtain ⟨lo, hloQ, hwindow⟩ := dualFirstCase_seed_interval γ e α₂ α₃ hγ hesmall he₂.1 he₃.1
  let a := max lo (2 / γ)
  have haQ : a < Q γ := max_lt hloQ (by linarith)
  have ha₂ : Q γ - γ / 2 < α₂ := by linarith
  have ha₂b : γ / 2 < α₂ := by
    rw [hq] at he₂
    linarith only [he₂.1, hχb, hesmall, hγ]
  have hseed : (fun z : ℂ => F (z + ((-(2 / γ) : ℝ) : ℂ))) =ᶠ[codiscreteWithin (horizontalStrip H)]
      (fun z => dualFirstCase_crossingProduct γ α₂ α₃ z * reflectionDOZZ γ μ z *
        F (((2 * Q γ - 2 / γ : ℝ) : ℂ) - z)) := by
    apply dualFirstCase_continue_interval hH haQ (dualFirstCase_meromorphic_translate hF (-(2 / γ)))
    · exact (((dualFirstCase_crossingProduct_meromorphic γ α₂ α₃).mono_set (subset_univ _)).mul
        ((meromorphicOn_reflectionDOZZ γ μ hγ hγ2 hμ).mono_set (subset_univ _))).mul
          (dualFirstCase_meromorphic_reflect hF _)
    · intro x hx hxQ
      have hxlo : lo < x := lt_of_le_of_lt (le_max_left _ _) hx
      obtain ⟨hs, hminus, href⟩ := hwindow x hxlo hxQ
      have hxc : Q γ - γ / 2 < x := by
        rw [hq]; linarith only [lt_of_le_of_lt (le_max_right _ _) hx]
      have hxb : γ / 2 < x := by linarith
      obtain ⟨B₁, Z₁, _hZ₁, hB₁, hc₁⟩ :=
        hseedOne P M X γ μ x α₂ α₃ hγ hγ2 hμ hxQ he₂.2 he₃.2 hs hX hM
      obtain ⟨B₂, Bx, Z₂, _hZ₂, hB₂, hBx, hc₂⟩ :=
        hseedTwo P M X γ μ x α₂ α₃ hγ hγ2 hμ hxQ he₂.2 he₃.2 hs hX hM
      have hc₁c := congrArg (fun r : ℝ => (r : ℂ)) hc₁
      have hc₂c := congrArg (fun r : ℝ => (r : ℂ)) hc₂
      push_cast at hc₁c hc₂c
      rw [hOff P γ μ α₂ hγ hγ2 hμ ⟨ha₂b, he₂.2⟩ (dualFirstCase_poleFree hγ ha₂) B₁ Z₁ hB₁] at hc₁c
      rw [hOff P γ μ α₂ hγ hγ2 hμ ⟨ha₂b, he₂.2⟩ (dualFirstCase_poleFree hγ ha₂) B₂ Z₂ hB₂,
        hOff P γ μ x hγ hγ2 hμ ⟨hxb, hxQ⟩ (dualFirstCase_poleFree hγ hxc) Bx Z₂ hBx,
        dualFirstCase_structure_swap12 P X M γ μ (2 * Q γ - α₂ - 2 / γ) x α₃ hγ hγ2 hX hM,
        dualFirstCase_structure_swap12 P X M γ μ α₂ (2 * Q γ - x - 2 / γ) α₃ hγ hγ2 hX hM] at hc₂c
      conv_lhs => rhs; equals ((x - 2 / γ : ℝ) : ℂ) => push_cast; ring
      conv_rhs => rhs; rhs; equals ((2 * Q γ - x - 2 / γ : ℝ) : ℂ) => push_cast; ring
      rw [hFreal _ hminus.1 hminus.2, hFreal _ href.1 href.2,
        dualFirstCase_crossingProduct_ofReal γ x α₂ α₃ hγ.ne']
      refine Eq.trans hc₁c ?_
      trans (dualCrossingMultiplier γ α₃ x α₂ : ℂ) *
        (reflectionDOZZ γ μ α₂ * (structureConstant P M γ μ x (2 * Q γ - α₂ - 2 / γ) α₃ : ℂ))
      · ring
      rw [hc₂c]; push_cast; ring
  have hk : ∀ n : ℤ, 4 / γ ^ 2 ≠ n := four_div_sq_ne_int_of_irrational hγirr
  have hK : (Real.pi : ℂ) * dualMu γ μ ≠ 0 := by
    have heq : (Real.pi : ℂ) * dualMu γ μ = reflectionDOZZDualConst γ μ := by
      unfold dualMu reflectionDOZZDualConst
      field_simp
    exact heq ▸ reflectionDOZZDualConst_ne_zero hγ hγ2 hμ hk
  have hcoeff := dualFirstCase_coefficient_product_codiscrete γ (α₂ : ℂ) (α₃ : ℂ) hγ.ne'
    (dualFirstCase_fixed_factor_ne_zero hγ ha₂ he₂.2)
  have hden := reflectionDualShiftDenom_ne_zero hγ hk
  have hshiftR := reflectionDOZZ_shift_binv hγ hγ2 (fun n => by exact_mod_cast hk n) hμ
  have hglueW : ∀ᶠ z in codiscreteWithin (horizontalStrip H), F z = R z * F (2 * Q γ - z) :=
    hglue.filter_mono (codiscreteWithin_le_codiscrete_inf_principal _ |>.trans inf_le_left)
  have hplus := dualFirstCase_codiscreteWithin_translate hglueW (2 / γ)
  have hRDplus := dualFirstCase_codiscreteWithin_translate hRD (2 / γ)
  have hshiftF : ∀ᶠ z in codiscreteWithin (horizontalStrip H),
      F (z + (2 / γ : ℝ)) =
        (-(1 / (Real.pi * dualMu γ μ)) * shiftCoeffA γ (2 / γ) z α₂ α₃) * F (z - (2 / γ : ℝ)) := by
    have hfilter : codiscreteWithin (horizontalStrip H) ≤ codiscrete ℂ :=
      codiscreteWithin_le_codiscrete_inf_principal _ |>.trans inf_le_left
    filter_upwards [hseed, hplus, hRDplus, hcoeff.filter_mono hfilter,
      hden.filter_mono hfilter, hshiftR.filter_mono hfilter] with z hs hg hrd hc hd hr
    rw [hr] at hs
    rw [hrd] at hg
    conv at hs => rhs; rhs; rhs; equals 2 * Q γ - (z + (2 / γ : ℝ)) => push_cast; ring
    conv at hs => rhs; lhs; rhs; lhs; lhs; rhs; equals (Real.pi : ℂ) * dualMu γ μ =>
      unfold dualMu
      field_simp
    simp only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat] at hs hg ⊢
    rw [← sub_eq_add_neg] at hs
    change _ = reflectionDualShiftDenom γ z at hc
    exact dualFirstCase_scalar_shift
      _ _
      _ (reflectionDualShiftDenom γ z)
      _ _
      _ _ hd hK hc
      (by simpa [reflectionDualShiftDenom, Complex.ofReal_div, Complex.ofReal_ofNat] using hs) hg
  have hfirstF : ∀ᶠ z in codiscrete ℂ,
      F (z + γ / 2) = -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ * F (z - γ / 2) := by
    filter_upwards [eventually_codiscrete_comp_add hglue ((γ / 2 : ℝ) : ℂ), _hreflected] with z hg hr
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hg
    rw [hg]
    convert hr using 3
    ring
  obtain ⟨C, S, hC, hS, hCF, hCzero, hSR, hSD, hCg, hCs⟩ :=
    dualFirstCase_common_representative F R (reflectionDOZZ γ μ)
      _
      H (2 / γ) (2 * Q γ) hH hF hR hRD
      (by simpa using hglueW) hshiftF
  refine ⟨B, Z, hZ, hB, H / 2, half_pos hH, C, S, hC, hS, ?_, ?_, hSD, ?_, ?_, ?_⟩
  · intro x hx hxQ
    have hxstrip : (x : ℂ) ∈ horizontalStrip (H / 2) := by
      simpa [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using half_pos hH
    exact hCF hxstrip ▸ hFreal x (by linarith) hxQ
  · intro x hx hxQ
    have hxstrip : (x : ℂ) ∈ horizontalStrip (H / 2) := by
      simpa [horizontalStrip, mem_ofPred_eq, Complex.ofReal_im, abs_zero] using half_pos hH
    exact hSR hxstrip ▸ hRreal x hx hxQ
  · simpa using hCg
  · simpa using hCs
  · have ht := dualFirstCase_transfer_global_shift F C
      (fun z => -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃)
      (H / 2) (γ / 2) hCF hCzero (by simpa using hfirstF)
    simpa using ht

/-- The dual structure shift on the first-case box, with the full physical and common-reflection
clauses. Only the four inputs displayed below remain conditional. -/
theorem structureConstant_dual_shift_strip_first_case
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (hγ : 0 < γ) (hγ2 : γ < 2) (hγirr : Irrational (γ ^ 2)) (hμ : 0 < μ)
    (hη : 0 < η ∧ Q γ - 2 * η > γ)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ)
    (hsmall : η ≤ γ / 4)
    (hseedOne : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        structureConstant P M γ μ (α - 2 / γ) ε α' =
          dualCrossingMultiplier γ α' α ε *
            reflectionR P γ μ ε Bε Z *
              structureConstant P M γ μ α (2 * Q γ - ε - 2 / γ) α')
    (hseedTwo : ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (M : Ω → Measure ℂ) (X : Ω → Distr)
    (γ μ α ε α' : ℝ)
    (_hγ : 0 < γ) (_hγ₂ : γ < 2) (_hμ : 0 < μ)
    (_hα : α < Q γ) (_hε : ε < Q γ) (_hα' : α' < Q γ)
    (_hs : 2 * Q γ + 2 / γ < α + ε + α')
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M),
    ∃ Bε Bα : Ω → BrownianPath × BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
        IsReflectionData P γ ε Bε Z ∧
        IsReflectionData P γ α Bα Z ∧
        reflectionR P γ μ ε Bε Z *
            structureConstant P M γ μ (2 * Q γ - ε - 2 / γ) α α' =
          dualCrossingL γ ε α α' *
            reflectionR P γ μ α Bα Z *
              structureConstant P M γ μ ε (2 * Q γ - α - 2 / γ) α')
    (hG8 : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ μ η : ℝ)
    (_hγ : 0 < γ) (_hγ2 : γ < 2) (_hμ : 0 < μ)
    (_hη : 0 < η ∧ Q γ - 2 * η > γ)
    (_hX : IsEquatorGFF P X) (_hM : IsGMCOf P X γ M)
    (α₂ α₃ : ℝ)
    (_hα₂ : Q γ - η < α₂ ∧ α₂ < Q γ)
    (_hα₃ : Q γ - η < α₃ ∧ α₃ < Q γ),
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α : ℝ, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) =
                  (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              (∀ᶠ z in codiscrete ℂ,
                R (z + γ / 2) * C (2 * Q γ - z - γ / 2) =
                  -(1 / (Real.pi * μ)) * shiftCoeffA γ (γ / 2) z α₂ α₃ *
                    C (z - γ / 2)))
    (hOff : ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (γ μ α : ℝ)
    (_hγ : 0 < γ) (_hγ2 : γ < 2) (_hμ : 0 < μ)
    (_hα : γ / 2 < α ∧ α < Q γ) (_hPole : ReflectionPoleFree γ α)
    (B : Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (_hData : IsReflectionData P γ α B Z),
    (reflectionR P γ μ α B Z : ℂ) = reflectionDOZZ γ μ (α : ℂ)) :
    ∃ B : ℝ → Ω → BrownianPath ×
        BrownianPath,
      ∃ Z : Ω → Measure ℝ,
        IsSourceLateralProjection P X γ M Z ∧
          (∀ α, γ / 2 < α → α < Q γ →
            IsReflectionData P γ α (B α) Z) ∧
            ∃ h : ℝ, 0 < h ∧ ∃ C R : ℂ → ℂ,
              MeromorphicOn C {z | |z.im| < h} ∧
              MeromorphicOn R {z | |z.im| < h} ∧
              (∀ α : ℝ, 2 * η < α → α < Q γ →
                C (α : ℂ) = (structureConstant P M γ μ α α₂ α₃ : ℂ)) ∧
              (∀ α : ℝ, γ / 2 < α → α < Q γ →
                R (α : ℂ) =
                  (reflectionR P γ μ α (B α) Z : ℂ)) ∧
              (∀ᶠ z in codiscrete ℂ, R z = reflectionDOZZ γ μ z) ∧
              (∀ᶠ z in codiscrete ℂ,
                C z = R z * C (2 * Q γ - z)) ∧
              ∀ᶠ z in codiscrete ℂ,
                C (z + 2 / γ) =
                  -(1 / (Real.pi * dualMu γ μ)) *
                    shiftCoeffA γ (2 / γ) z α₂ α₃ *
                      C (z - 2 / γ) := by
  obtain ⟨B, Z, hZ, hB, h, hh, C, R, hC, hR, hCp, hRp, hRD, hg, hs, _hfirst⟩ :=
    structureConstant_dual_shift_strip_first_case_joint P X M γ μ η hγ hγ2 hγirr hμ hη hX hM
      α₂ α₃ hα₂ hα₃ hsmall hseedOne hseedTwo hG8 hOff
  exact ⟨B, Z, hZ, hB, h, hh, C, R, hC, hR, hCp, hRp, hRD, hg, hs⟩
end DOZZ.Proofs

end
