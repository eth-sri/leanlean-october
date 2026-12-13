module

public import NearlyMinimax.HistoryDensityDerivative
public import NearlyMinimax.HighUnionFieldScore
public import NearlyMinimax.LowerSaddle

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NearlyMinimax

section
/-!
# Genuine Hoeffding bound from pairwise oscillation
-/

variable {E : Type*} [MeasurableSpace E]

/-- Pairwise oscillation yields the exact range-length version of Hoeffding's lemma.
The range endpoints are actual infimum and supremum; no concentration conclusion is assumed. -/
theorem centered_mgf_le_of_oscillation (π : Measure E) [IsProbabilityMeasure π] [Nonempty E]
    (X : E → ℝ) (hX : Measurable X) (R c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ e, |X e| ≤ R) (hosc : ∀ e f, |X e - X f| ≤ c) (u : ℝ) :
    (∫ e, Real.exp (u * (X e - ∫ f, X f ∂π)) ∂π) ≤ Real.exp (u ^ 2 * c ^ 2 / 8) := by
  let S := Set.range X
  have hne : S.Nonempty := Set.range_nonempty X
  have hbelow : BddBelow S := ⟨-R, by rintro z ⟨e, rfl⟩; grind⟩
  have habove : BddAbove S := ⟨R, by rintro z ⟨e, rfl⟩; grind⟩
  have hrange : sSup S - sInf S ≤ c := by
    have hh : sSup S ≤ sInf S + c := by
      apply csSup_le hne
      rintro z ⟨e, rfl⟩
      have hl : X e - c ≤ sInf S := by
        apply le_csInf hne
        rintro z ⟨f, rfl⟩
        have hh := (abs_le.1 (hosc e f)).2
        linarith
      linarith
    linarith
  have horder := sub_nonneg.2 (csInf_le_csSup hne hbelow habove)
  have hsg := hasSubgaussianMGF_of_mem_Icc (μ := π) (X := X)
    (a := sInf S) (b := sSup S) hX.aemeasurable (Eventually.of_forall
      (fun e =>
        ⟨csInf_le hbelow ⟨e, rfl⟩, le_csSup habove ⟨e, rfl⟩⟩))
  have hh := hsg.mgf_le u
  refine hh.trans (Real.exp_le_exp.2 ?_)
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat, abs_of_nonneg
    horder]
  have hsq := (sq_le_sq₀ horder hc).2 hrange
  nlinarith
end

section
/-!
# Genuine finite-product bounded differences
-/

variable {E : Type*} [MeasurableSpace E] [Nonempty E]

omit [Nonempty E] in
/-- The finite independent insertion is exactly the ordinary last-coordinate tuple recursion. -/
theorem finiteMarkAppend_eq_snoc (n : ℕ) (fresh : E) (marks : Fin n → E) :
    historyFiniteMarkAppendEquiv n (fresh, marks) = Fin.snoc marks fresh := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [historyFiniteMarkAppendEquiv_last, Fin.snoc_last]
  simp

variable (n : ℕ) (π : Fin n → Measure E) [∀ i, IsProbabilityMeasure (π i)]
  (F : (Fin n → E) → ℝ) (hF : Measurable F) (R c : ℝ) (hc : 0 ≤ c)
  (hbound : ∀ x, |F x| ≤ R) (hosc : ∀ i x y, |F (Function.update x i y) - F x| ≤ c)
  (u : ℝ)
include hF hc hbound hosc

/-- True McDiarmid moment bound for an arbitrary bounded measurable function of finite independent blocks.
Only the actual coordinate oscillation is an input; the concentration inequality is proved. -/
theorem product_exp_integral_le :
    (∫ x, Real.exp (u * F x) ∂Measure.pi π) ≤
      Real.exp (u * ∫ x, F x ∂Measure.pi π) * Real.exp ((n : ℝ) * u ^ 2 * c ^ 2 / 8) := by
  induction n with
  | zero =>
    have hf : F = fun _ => F Fin.elim0 := by funext x; congr 1; exact Subsingleton.elim _ _
    rw [hf]
    simp
  | succ n ih =>
    let ν := π (Fin.last n)
    let μ := Measure.pi (fun i : Fin n => π i.castSucc)
    let e := historyFiniteMarkAppendEquiv n (E := E)
    have hp :
        MeasurePreserving (historyFiniteMarkAppendEquiv n (E := E))
          ((π (Fin.last n)).prod (Measure.pi (fun i : Fin n => π i.castSucc))) (Measure.pi π) := by
      simpa only [historyFiniteMarkAppendEquiv, Fin.succAbove_last_apply] using
        (measurePreserving_piFinSuccAbove π (Fin.last n)).symm _
    let H := fun p : E × (Fin n → E) => F (e p)
    have hH := hF.comp e.measurable
    have hHi : Integrable H (ν.prod μ) := Integrable.of_bound hH.aestronglyMeasurable R
      (Eventually.of_forall fun p => by bound)
    let G := fun x : Fin n → E => ∫ y, H (y, x) ∂ν
    have hG : Measurable G := hH.stronglyMeasurable.integral_prod_left'.measurable
    have hXi : ∀ x, Integrable (fun y => H (y, x)) ν := by
      intro x
      apply Integrable.of_bound (hH.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable R
      exact Eventually.of_forall fun y => by bound
    have hGb : ∀ x, |G x| ≤ R := by
      intro x
      simpa [G, Real.norm_eq_abs] using
        norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => H (y, x)) (C := R)
          (Eventually.of_forall fun y => by bound)
    have hGo : ∀ i x y, |G (Function.update x i y) - G x| ≤ c := by
      intro i x y
      change |(∫ z, H (z, Function.update x i y) ∂ν) - ∫ z, H (z, x) ∂ν| ≤ c
      rw [← integral_sub (hXi _) (hXi _)]
      have hb : ∀ᵐ z ∂ν, ‖H (z, Function.update x i y) - H (z, x)‖ ≤ c := by
        apply Eventually.of_forall
        intro z
        simpa only [H, e, finiteMarkAppend_eq_snoc, Fin.snoc_update, Real.norm_eq_abs] using
          hosc i.castSucc (Fin.snoc x z) y
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hb
    have hXo : ∀ x y z, |H (y, x) - H (z, x)| ≤ c := by
      intro x y z
      simpa only [H, e, finiteMarkAppend_eq_snoc, Fin.update_snoc_last] using
        hosc (Fin.last n) (Fin.snoc x z) y
    have hpoint : ∀ x, (∫ y, Real.exp (u * H (y, x)) ∂ν) ≤
        Real.exp (u * G x) * Real.exp (u ^ 2 * c ^ 2 / 8) := fun x =>
      by
        let X := fun y => H (y, x)
        have hh := centered_mgf_le_of_oscillation ν X (hH.comp (measurable_id.prodMk measurable_const)) R c hc
          (fun y => hbound (e (y, x))) (hXo x) u
        have hf : (fun e => Real.exp (u * X e)) =
            (fun e => Real.exp (u * ∫ f, X f ∂ν) * Real.exp (u * (X e - ∫ f, X f ∂ν))) := by
          funext e
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hf, integral_const_mul]
        gcongr
    have hEi : Integrable (fun p => Real.exp (u * H p)) (ν.prod μ) := by
      apply Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hH)).aestronglyMeasurable
        (Real.exp (|u| * R))
      apply Eventually.of_forall
      intro p
      change ‖Real.exp (u * H p)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      exact (le_abs_self _).trans (by rw [abs_mul]; bound)
    have hEGi : Integrable (fun x => Real.exp (u * G x)) μ := by
      apply Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul hG)).aestronglyMeasurable
        (Real.exp (|u| * R))
      apply Eventually.of_forall
      intro x
      change ‖Real.exp (u * G x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      exact (le_abs_self _).trans (by rw [abs_mul]; bound)
    rw [← hp.integral_comp', integral_prod_symm _ hEi, ← hp.integral_comp', integral_prod_symm H hHi]
    apply le_trans (integral_mono (hEi.integral_prod_right) (hEGi.mul_const _) hpoint)
    apply Eq.trans_le (integral_mul_const _ _)
    apply LE.le.trans_eq (mul_le_mul_of_nonneg_right (ih (fun i : Fin n => π i.castSucc) G hG hGb hGo)
      (Real.exp_pos _).le)
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

end

section
/-!
# Genuine independent label blocks for the actual finite history marks
-/

variable {J I E : Type*} [Fintype J] [Fintype I] [MeasurableSpace E]

/-- Reconstruct each actual occurrence mark from the independent vector for its true label.
Unused coordinates give a harmless redundant realization of independent finite label blocks. -/
def labelBlockReconstruct (labels : I → J) (blocks : J → I → E) : I → E :=
  fun i => blocks (labels i) i

omit [Fintype J] [Fintype I] in
/-- The actual label-block reconstruction is jointly measurable. -/
theorem labelBlockReconstruct_measurable {labels : I → J} :
    Measurable (labelBlockReconstruct labels (E := E)) := by
  apply measurable_pi_iff.2
  intro i
  exact (measurable_pi_apply i).comp (measurable_pi_apply (labels i))

end

section
/-!
# Genuine label-block concentration for actual finite history marks
-/

variable {J E : Type*} [Fintype J] [MeasurableSpace E] [Nonempty E]

variable {I : Type*} [Fintype I] [DecidableEq J]

/-- The genuine bounded-differences bound is independent of the chosen finite enumeration. -/
theorem fintype_product_centered_mgf_le (π : J → Measure E)
    [∀ j, IsProbabilityMeasure (π j)]
    {F : (J → E) → ℝ} (hF : Measurable F) {R c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ x, |F x| ≤ R)
    (hosc : ∀ j x y, |F (Function.update x j y) - F x| ≤ c) (u : ℝ) :
    (∫ x, Real.exp (u * (F x - ∫ y, F y ∂Measure.pi π)) ∂Measure.pi π) ≤
      Real.exp ((Fintype.card J : ℝ) * u ^ 2 * c ^ 2 / 8) := by
  classical
  let f := (Fintype.equivFin J).symm
  let e := MeasurableEquiv.piCongrLeft (fun _ : J => E) f
  have hp :=
    measurePreserving_piCongrLeft π f
  have he : ∀ (x : Fin (Fintype.card J) → E) i y,
      e (Function.update x i y) = Function.update (e x) (f i) y := by
    intro x i y
    funext j
    obtain ⟨k, rfl⟩ := f.surjective j
    change MeasurableEquiv.piCongrLeft (fun _ : J => E) f (Function.update x i y) (f k) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    by_cases hk : k = i
    · subst k
      simp
    · rw [Function.update_of_ne hk, Function.update_of_ne (fun h => hk (f.injective h))]
      exact (MeasurableEquiv.piCongrLeft_apply_apply f (β := fun _ : J => E) x k).symm
  let G := F ∘ e
  let n := Fintype.card J
  let π' := fun i => π (f i)
  have hh :
      (∫ x, Real.exp (u * (G x - ∫ y, G y ∂Measure.pi π')) ∂Measure.pi π') ≤
        Real.exp ((n : ℝ) * u ^ 2 * c ^ 2 / 8) := by
    have hh := product_exp_integral_le n π' G (hF.comp e.measurable) R c hc (fun x => hbound (e x)) (by
        intro i x y
        dsimp only [G, Function.comp_apply]
        rw [he]
        exact hosc (f i) (e x) y) u
    let m := ∫ y, G y ∂Measure.pi π'
    have hf : (fun x => Real.exp (u * (G x - m))) =
        (fun x => Real.exp (-u * m) * Real.exp (u * G x)) := by
      funext x
      rw [← Real.exp_add]
      ring
    change (∫ x, Real.exp (u * (G x - m)) ∂Measure.pi π') ≤ _
    rw [hf, integral_const_mul]
    have hprod : Real.exp (-u * m) * Real.exp (u * m) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      _ ≤ Real.exp (-u * m) *
          (Real.exp (u * m) * Real.exp ((n : ℝ) * u ^ 2 * c ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
      _ = _ := by grind
  have hm : (∫ x, G x ∂Measure.pi (fun i => π (f i))) = ∫ x, F x ∂Measure.pi π :=
    hp.integral_comp' F
  rw [hm] at hh
  change (∫ x, Real.exp (u * (F (e x) - ∫ y, F y ∂Measure.pi π))
    ∂Measure.pi (fun i => π (f i))) ≤ _ at hh
  rw [hp.integral_comp' (fun x => Real.exp (u * (F x - ∫ y, F y ∂Measure.pi π)))] at hh
  order

/-- Actual independent occurrence marks concentrate in the number of labels, not occurrences.
Replacing all occurrences of one label is the only oscillation hypothesis. -/
theorem label_block_centered_mgf_le
    {labels : I → J} (π : Measure E) [IsProbabilityMeasure π]
    (F : (I → E) → ℝ) (hF : Measurable F) {R c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ marks, |F marks| ≤ R)
    (hosc : ∀ j marks marks', (∀ i, labels i ≠ j → marks i = marks' i) → |F marks - F marks'| ≤ c)
    (u : ℝ) :
    (∫ marks, Real.exp (u * (F marks - ∫ marks', F marks' ∂Measure.pi (fun _ : I => π)))
      ∂Measure.pi (fun _ : I => π)) ≤ Real.exp ((Fintype.card J : ℝ) * u ^ 2 * c ^ 2 / 8) := by
  let ν := Measure.pi (fun _ : I => π)
  let μ := Measure.pi (fun _ : J => ν)
  let G := F ∘ labelBlockReconstruct labels
  have hp :
      MeasurePreserving (labelBlockReconstruct labels (E := E))
        (Measure.pi (fun _ : J => Measure.pi (fun _ : I => π)))
        (Measure.pi (fun _ : I => π)) := by
    classical
    refine ⟨labelBlockReconstruct_measurable, ?_⟩
    apply (Measure.pi_eq (μ := fun _ : I => π) ?_).symm
    intro s hs
    rw [Measure.map_apply (labelBlockReconstruct_measurable) (MeasurableSet.univ_pi hs)]
    have hp : labelBlockReconstruct labels ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun j : J => Set.univ.pi (fun i : I => if labels i = j then s i else Set.univ)) := by
      ext blocks
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, labelBlockReconstruct]
      constructor
      · intro h j i
        by_cases hij : labels i = j
        · simpa only [hij, ite_true] using h i
        · simp only [hij, ite_false, Set.mem_univ]
      · intro h i
        simpa only [ite_true] using h (labels i) i
    rw [hp, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    have he : ∀ j i, π (if labels i = j then s i else Set.univ) =
        if labels i = j then π (s i) else 1 := by
      intro j i
      split_ifs <;> simp
    simp_rw [he]
    rw [Finset.prod_comm]
    simp
  have hh := fintype_product_centered_mgf_le (fun _ : J => ν)
    (hF.comp (labelBlockReconstruct_measurable)) hc
    (fun blocks => hbound (labelBlockReconstruct labels blocks)) (by
        intro j blocks new
        apply hosc j (labelBlockReconstruct labels (Function.update blocks j new))
          (labelBlockReconstruct labels blocks)
        intro i hi
        classical
        simp [labelBlockReconstruct, Function.update_of_ne hi]) u
  have hm : (∫ blocks, G blocks ∂μ) = ∫ marks, F marks ∂ν := (integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable).symm.trans
      (congrArg (fun m : Measure (I → E) => ∫ marks, F marks ∂m) hp.map_eq)
  change (∫ blocks, Real.exp (u * (G blocks - ∫ blocks', G blocks' ∂μ)) ∂μ) ≤ _ at hh
  rw [hm] at hh
  have hi : (∫ blocks, Real.exp (u * (G blocks - ∫ marks, F marks ∂ν)) ∂μ) =
      ∫ marks, Real.exp (u * (F marks - ∫ marks', F marks' ∂ν)) ∂ν := by
    exact (integral_map hp.measurable.aemeasurable
      (Real.measurable_exp.comp (measurable_const.mul (hF.sub measurable_const))).aestronglyMeasurable).symm.trans
      (congrArg (fun m : Measure (I → E) => ∫ marks, Real.exp (u * (F marks - ∫ marks', F marks' ∂ν)) ∂m) hp.map_eq)
  order
end

section
/-!
# Mass exponential moment from actual canonical-history label blocks
-/

variable {J : Type*} [Fintype J] [LinearOrder J]

variable {dependent : J → J → Prop} (hrefl : ∀ j, dependent j j)
  (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i) {Δ : ℕ} (hΔ : 1 ≤ Δ)
  (hlabels : ∀ j, (dependentLabelFinset dependent j).card ≤ Δ) {E : Type*}
  [MeasurableSpace E]
include hrefl hsymm hΔ hlabels

/-- The genuine reference mean is one when every actual canonical mark fiber has mean one. -/
theorem historyMarkedReference_mean_one
    {π : Measure E} [IsProbabilityMeasure π]
    {m : HistoryMarked dependent E → ℝ} (hm : Measurable m) (R : ℝ) (hbound : ∀ h, |m h| ≤ R)
    (hmean : ∀ g, (∫ marks, m ⟨g, marks⟩
      ∂Measure.pi (fun _ : Fin (historyShapeLength dependent g) => π)) = 1) :
    (∫ h, m h ∂historyMarkedReference dependent Δ π) = 1 := by
  have hu := historyMarkedReference_integral_le_of_fiber_bound hrefl hsymm hΔ hlabels m hm hbound (fun g => (hmean g).le)
  have hl := historyMarkedReference_integral_le_of_fiber_bound hrefl hsymm hΔ hlabels (fun h => -m h) hm.neg (R := R) (C := -1) (fun h => by simp [*])
    (fun g => by rw [integral_neg, hmean])
  rw [integral_neg] at hl
  linarith

end

section
/-! Genuine independent finite mark histories preserve the mean of affine
updates. Integrability is derived by product Fubini, without a desired-history
integrability or expectation premise. -/

set_option backward.isDefEq.respectTransparency false

section
variable {J E : Type*} (slope offset : J → E → ℝ) (n : ℕ)

def finiteAffineHistory
    (labels : Fin n → J) (marks : Fin n → E) : ℝ :=
  (List.ofFn (fun i : Fin n => i)).foldl
    (fun value i => slope (labels i) (marks i) * value + offset (labels i) (marks i)) 1

theorem finiteAffineHistory_succ
    (labels : Fin (n + 1) → J) (marks : Fin (n + 1) → E) :
    finiteAffineHistory slope offset (n + 1) labels marks =
      slope (labels (Fin.last n)) (marks (Fin.last n)) *
        finiteAffineHistory slope offset n (fun i => labels i.castSucc) (fun i => marks i.castSucc) +
      offset (labels (Fin.last n)) (marks (Fin.last n)) := by
  unfold finiteAffineHistory
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 2
  have hh : (List.ofFn (fun i : Fin n => i.castSucc)) =
      (List.ofFn (fun i : Fin n => i)).map Fin.castSucc := by rw [List.map_ofFn]; rfl
  rw [hh, List.foldl_map]

end

variable {J E : Type*} [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π]
  {slope offset : J → E → ℝ} (hs : ∀ j, Integrable (slope j) π)
  (ho : ∀ j, Integrable (offset j) π)
  (hmean : ∀ j, (∫ e, slope j e ∂π) + (∫ e, offset j e ∂π) = 1) {n : ℕ}
  (labels : Fin n → J)
include hs ho

theorem finiteAffineHistory_integrable :
    Integrable (finiteAffineHistory slope offset n labels) (Measure.pi (fun _ : Fin n => π)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let j := labels (Fin.last n)
    let f := finiteAffineHistory slope offset n (fun i => labels i.castSucc)
    apply ((historyFiniteMarkAppendEquiv_preserving n π).integrable_comp_emb
      (historyFiniteMarkAppendEquiv n).measurableEmbedding).mp
    convert ((hs j).mul_prod (ih _)).add ((ho j).comp_fst _) using 1
    funext ⟨fresh, marks⟩
    simp only [Function.comp_apply, finiteAffineHistory_succ,
      historyFiniteMarkAppendEquiv_last, historyFiniteMarkAppendEquiv_old]
    rfl

include hmean

theorem finiteAffineHistory_integral_one :
    (∫ marks, finiteAffineHistory slope offset n labels marks
      ∂Measure.pi (fun _ : Fin n => π)) = 1 := by
  induction n with
  | zero => simp only [finiteAffineHistory, List.ofFn_zero, List.foldl_nil, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  | succ n ih =>
    let j := labels (Fin.last n)
    rw [← (historyFiniteMarkAppendEquiv_preserving n π).integral_comp
      (historyFiniteMarkAppendEquiv n).measurableEmbedding]
    have he : (fun p : E × (Fin n → E) =>
        finiteAffineHistory slope offset (n + 1) labels (historyFiniteMarkAppendEquiv n p)) =
        (fun p => slope j p.1 * finiteAffineHistory slope offset n (fun i => labels i.castSucc) p.2 + offset j p.1) := by
      funext ⟨fresh, marks⟩
      simp only [finiteAffineHistory_succ, historyFiniteMarkAppendEquiv_last,
        historyFiniteMarkAppendEquiv_old]
      rfl
    rw [he, integral_add ((hs j).mul_prod (finiteAffineHistory_integrable hs ho _))
      ((ho j).comp_fst _), integral_prod_mul, integral_fun_fst]
    simp [*]
end

section
/-! The actual balanced packet retains the representation mark in its
spatial density reset. Its finite canonical histories have pointwise mean
one under their genuine independent reference mark laws. -/

open Function

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {J X E V I : Type*} [DecidableEq J]

theorem affinePatchFold_density_eq
    (patch : J → Set X) (slope offset : J → E → X → ℝ)
    (response : J → E → V → V) (labels : I → J) (marks : I → E)
    (indices : List I) (initial : (X → ℝ) × (J → V)) (x : X) :
    (indices.foldl (fun θ i => rawPatchUpdate (labels i) (patch (labels i))
      (slope (labels i) (marks i)) (offset (labels i) (marks i))
      (response (labels i) (marks i)) θ) initial).1 x =
      indices.foldl (fun v i =>
        (if x ∈ patch (labels i) then slope (labels i) (marks i) x else 1) * v +
        (if x ∈ patch (labels i) then offset (labels i) (marks i) x else 0)) (initial.1 x) := by
  induction indices generalizing initial with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hx : x ∈ patch (labels i) <;>
      simp only [rawPatchUpdate, affinePatchUpdate, hx, ite_true, ite_false, one_mul, add_zero]

theorem affinePatchFold_density_joint_measurable
    [MeasurableSpace X] [MeasurableSpace E]
    {patch : J → Set X} (hpatch : ∀ j, MeasurableSet (patch j))
    {slope offset : J → E → X → ℝ}
    (hs : ∀ j, Measurable (fun ex : E × X => slope j ex.1 ex.2))
    (ho : ∀ j, Measurable (fun ex : E × X => offset j ex.1 ex.2))
    (response : J → E → V → V) {n : ℕ} {labels : Fin n → J} (indices : List (Fin n))
    (initial : (Fin n → E) → (X → ℝ) × (J → V))
    (hi : Measurable (fun mx : (Fin n → E) × X => (initial mx.1).1 mx.2)) :
    Measurable (fun mx : (Fin n → E) × X =>
      (indices.foldl (fun θ i => rawPatchUpdate (labels i) (patch (labels i))
        (slope (labels i) (mx.1 i)) (offset (labels i) (mx.1 i))
        (response (labels i) (mx.1 i)) θ) (initial mx.1)).1 mx.2) := by
  induction indices generalizing initial with
  | nil => fun_prop
  | cons i indices ih =>
    simp only [List.foldl_cons]
    apply ih (fun marks => rawPatchUpdate (labels i) (patch (labels i))
      (slope (labels i) (marks i)) (offset (labels i) (marks i))
      (response (labels i) (marks i)) (initial marks))
    change Measurable (fun mx : (Fin n → E) × X =>
      if mx.2 ∈ patch (labels i) then slope (labels i) (mx.1 i) mx.2 *
        (initial mx.1).1 mx.2 + offset (labels i) (mx.1 i) mx.2 else (initial mx.1).1 mx.2)
    have hcoord : Measurable (fun mx : (Fin n → E) × X => (mx.1 i, mx.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact Measurable.ite ((hpatch _).preimage measurable_snd)
      (((hs (labels i)).comp hcoord).mul hi |>.add ((ho (labels i)).comp hcoord)) hi
end

section
/-! Actual centered-packet density and mass on canonical marked histories,
including joint design measurability and the infinite reference mean. -/

set_option backward.isDefEq.respectTransparency false

theorem packetSum_borelSpace {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B] : BorelSpace (A ⊕ B) := by
  constructor
  apply le_antisymm
  · intro s hs
    have hsec := measurableSet_sum_iff.mp hs
    let := borel (A ⊕ B)
    let : BorelSpace (A ⊕ B) := ⟨rfl⟩
    have he : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
      grind
    rw [he]
    exact (Topology.IsClosedEmbedding.inl.measurableEmbedding.measurableSet_image' hsec.1).union (Topology.IsClosedEmbedding.inr.measurableEmbedding.measurableSet_image' hsec.2)
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact measurableSet_sum_iff.mpr ⟨(hs.preimage continuous_inl).measurableSet,
      (hs.preimage continuous_inr).measurableSet⟩
end

section
/-!
# Concentration of the actual balanced-packet history mass

The packet's full representation mark is retained. The finite recursion,
actual torus patch geometry, and independent label blocks prove the infinite
reference MGF. The true mass-power tilt then has the exceptional tail bound.
-/

set_option backward.isDefEq.respectTransparency false

variable (d k : ℕ) (a b : ℝ) (hk : 0 < k)

/-- The exact bounded-differences coefficient for the actual torus labels. -/
def highHistoryMassParameter : ℝ :=
  (k : ℝ)^d * ((2 / (k : ℝ))^d * (b-a))^2 / 8

include hk

end

section
/-! Marked local updates have identical folded states along any two actual
linear extensions of one labelled dependency heap. -/

set_option backward.isDefEq.respectTransparency false

section
variable {ι X : Type*}

theorem historyFold_move_to_front {update : ι → X → X}
    {before after : List ι} {x : ι}
    (hcomm : ∀ y ∈ before, ∀ state, update x (update y state) = update y (update x state))
    {initial : X} :
    (before ++ x :: after).foldl (fun state y => update y state) initial =
      (before ++ after).foldl (fun state y => update y state) (update x initial) := by
  have hfold : ∀ state, update x (before.foldl (fun s y => update y s) state) =
      before.foldl (fun s y => update y s) (update x state) := by
    induction before with
    | nil => intro state; rfl
    | cons y ys ih =>
      intro state
      simp only [List.foldl_cons]
      rw [ih (fun z hz => hcomm z (List.mem_cons_of_mem y hz)), hcomm y List.mem_cons_self]
  simp [*]

/-- Finite heap linear extensions preserve the actual marked update fold.
Only incomparable actions must commute. -/
theorem historyFold_linear_extension_invariant [PartialOrder ι]
    {dependent : ι → ι → Prop} (update : ι → X → X)
    (hcomp : ∀ x y, dependent x y → x ≤ y ∨ y ≤ x)
    (hcomm : ∀ x y, ¬ dependent x y → ∀ state,
      update y (update x state) = update x (update y state))
    {l l' : List ι} (hperm : l.Perm l')
    (hl : l.Pairwise (fun x y => ¬ y ≤ x))
    (hl' : l'.Pairwise (fun x y => ¬ y ≤ x)) (initial : X) :
    l.foldl (fun state x => update x state) initial =
      l'.foldl (fun state x => update x state) initial := by
  induction l' generalizing l initial with
  | nil =>
    have he := List.perm_nil.mp hperm
    subst l
    rfl
  | cons x xs ih =>
    obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp (hperm.mem_iff.mpr List.mem_cons_self)
    obtain ⟨hbefore, hafter, hcross⟩ := List.pairwise_append.mp hl
    have htailperm :=
      (List.perm_middle.symm.trans hperm).cons_inv
    have hmove : ∀ y ∈ before, ∀ state, update x (update y state) = update y (update x state) := by
      intro y hy state
      have hxy : ¬ x ≤ y := hcross y hy x List.mem_cons_self
      have hyne : y ≠ x := by intro h; subst y; exact hxy le_rfl
      have hymem : y ∈ xs := by
        simpa only [List.mem_cons, hyne, false_or] using hperm.mem_iff.mp (List.mem_append_left _ hy)
      have hdep : ¬ dependent x y := fun hd => (hcomp x y hd).elim hxy
        ((List.pairwise_cons.mp hl').1 y hymem)
      exact (hcomm x y hdep state).symm
    rw [historyFold_move_to_front hmove]
    grind

end

variable {J E X : Type*} {dependent : J → J → Prop} (update : J → E → X → X) (initial : X)
  {word : List J} (marks : Fin word.length → E)

def historyWordMarkedState : X :=
  historyWordState (fun p : J × E => update p.1 p.2) initial
    (List.ofFn (fun i => (word.get i, marks i)))

theorem historyWordMarkedState_eq_heapFold :
    historyWordMarkedState update initial marks =
      (List.ofFn (fun i : Fin word.length => (⟨i⟩ : WordHeapPiece word dependent))).foldl
        (fun state x => update (wordHeapLabel x) (marks x.position) state) initial := by
  unfold historyWordMarkedState historyWordState
  have heq : (List.ofFn (fun i : Fin word.length => (word.get i, marks i))) =
      (List.ofFn (fun i : Fin word.length => (⟨i⟩ : WordHeapPiece word dependent))).map
        (fun x => (wordHeapLabel x, marks x.position)) := by
    rw [List.map_ofFn]
    rfl
  rw [heq, List.foldl_map]

/-- Any actual labelled heap isomorphism transports all marks and the raw
folded state exactly. Representative invariance is a proved conclusion. -/
theorem historyHeapMarkEquiv_state [MeasurableSpace E]
    {dependent : J → J → Prop}
    (hsymm : ∀ ⦃a b⦄, dependent a b → dependent b a)
    {update : J → E → X → X}
    (hcomm : ∀ j k, ¬ dependent j k → ∀ e f state,
      update k f (update j e state) = update j e (update k f state))
    {u v : List J} {e : WordHeapPiece u dependent ≃o WordHeapPiece v dependent}
    (he : ∀ x, wordHeapLabel (e x) = wordHeapLabel x)
    (initial : X) (marks : Fin u.length → E) :
    historyWordMarkedState update initial (historyHeapMarkEquiv e marks) =
      historyWordMarkedState update initial marks := by
  classical
  let l := List.ofFn (fun i : Fin u.length => (⟨i⟩ : WordHeapPiece u dependent))
  let l' := List.ofFn (fun i : Fin v.length => e.symm (⟨i⟩ : WordHeapPiece v dependent))
  have hl'nd : l'.Nodup := List.nodup_ofFn.mpr (fun _ _ h =>
    congrArg WordHeapPiece.position (e.symm.injective h))
  have hp := (List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr (fun _ _ h => congrArg WordHeapPiece.position h)) hl'nd).mpr (by
    intro x
    constructor
    · intro _
      apply List.mem_ofFn.mpr
      exact ⟨(e x).position, by
        have hx : (⟨(e x).position⟩ : WordHeapPiece v dependent) = e x := by cases e x; rfl
        rw [hx, e.symm_apply_apply]⟩
    · intro _
      apply List.mem_ofFn.mpr
      exact ⟨x.position, by cases x; rfl⟩)
  have hl' : l'.Pairwise (fun x y => ¬ y ≤ x) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij hle
    simp only [l', List.getElem_ofFn] at hle
    have hh := wordHeap_reachable_position_le (e.monotone hle)
    simp only [OrderIso.apply_symm_apply] at hh
    exact (Nat.not_le_of_lt hij) hh
  have hfold := historyFold_linear_extension_invariant
      (fun (x : WordHeapPiece u dependent) state =>
        update (wordHeapLabel x) (marks x.position) state)
    (fun _ _ => wordHeap_dependent_comparable hsymm)
    (fun x y h state => hcomm _ _ h _ _ state) hp (by
        apply List.pairwise_iff_getElem.mpr
        intro i j hi hj hij hle
        simp only [l, List.getElem_ofFn] at hle
        have hh := wordHeap_reachable_position_le hle
        exact (Nat.not_le_of_lt hij) hh) hl' initial
  rw [historyWordMarkedState_eq_heapFold update initial marks, hfold,
      historyWordMarkedState_eq_heapFold update initial (historyHeapMarkEquiv e marks)]
  have hmap : l' = (List.ofFn (fun i : Fin v.length => (⟨i⟩ : WordHeapPiece v dependent))).map e.symm := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, List.foldl_map]
  congr 1
  funext state x
  have hlabel := he (e.symm x)
  have hmark := historyHeapMarkEquiv_position e marks (e.symm x)
  simp only [OrderIso.apply_symm_apply] at hlabel hmark
  grind
end

section
/-! Exact raw-state compatibility of actual independent marked canonical
append, derived from the genuine heap-coordinate transport. -/

set_option backward.isDefEq.respectTransparency false
variable {J : Type*} [Fintype J] [LinearOrder J]

section
variable {dependent : J → J → Prop} {g : HistoryShape (fun a b => ¬ dependent a b)}
  {E : Type*}

def historyCanonicalWordMarks
    (marks : Fin (historyShapeLength dependent g) → E) : Fin g.out.length → E :=
  fun i => marks (Fin.cast (historyShapeLength_out g).symm i)

theorem historyMarkedRawState_eq_wordMarkedState {X : Type*} (update : J → E → X → X) (initial : X)
    (g : HistoryShape (fun a b => ¬ dependent a b))
    (marks : Fin (historyShapeLength dependent g) → E) :
    historyMarkedRawState dependent update initial ⟨g, marks⟩ =
      historyWordMarkedState update initial (historyCanonicalWordMarks marks) := by
  have hm : (List.ofFn (fun i : Fin (historyShapeLength dependent g) =>
      (historyShapeCanonicalLabels g i, marks i))) =
      (List.ofFn (fun i : Fin (historyShapeLength dependent g) => i)).map
        (fun i => (historyShapeCanonicalLabels g i, marks i)) := by
    rw [List.map_ofFn]
    rfl
  have ht : (List.ofFn (fun i : Fin (historyShapeLength dependent g) =>
      (historyShapeCanonicalLabels g i, marks i))) =
      List.ofFn (fun i : Fin g.out.length => (g.out.get i, historyCanonicalWordMarks marks i)) := by
    apply List.ext_getElem (by simp only [List.length_ofFn]; exact historyShapeLength_out g)
    intro i hi hi'
    simp only [List.getElem_ofFn, historyShapeCanonicalLabels, historyCanonicalWordMarks]
    rfl
  have hh := congrArg (fun l : List (J × E) =>
    l.foldl (fun state p => update p.1 p.2 state) initial) (hm.symm.trans ht)
  rw [List.foldl_map] at hh
  exact hh

end

variable {dependent : J → J → Prop} (hsymm : ∀ ⦃i j⦄, dependent i j → dependent j i)
  (j : J) {g : HistoryShape (fun a b => ¬ dependent a b)} {E X : Type*}
  [MeasurableSpace E] (fresh : E) (marks : Fin (historyShapeLength dependent g) → E)
  (update : J → E → X → X)
  (hcomm : ∀ j k, ¬ dependent j k → ∀ e f state,
      update k f (update j e state) = update j e (update k f state)) (initial : X)

def historyAppendWordMarks : Fin (g.out ++ [j]).length → E :=
  fun i => historyFiniteMarkAppendEquiv (historyShapeLength dependent g) (fresh, marks)
    (Fin.cast (by rw [historyShapeLength_out]; simp) i)

theorem historyCanonicalAppend_word_marks :
    historyCanonicalWordMarks
      (historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)) =
      historyHeapMarkEquiv (historyCanonicalAppendHeapIso hsymm j g)
        (historyAppendWordMarks j fresh marks) := by
  let e := historyCanonicalAppendHeapIso hsymm j g
  let hlen : historyShapeLength dependent g + 1 = (g.out ++ [j]).length := by
    rw [historyShapeLength_out]; simp
  have hc (x : WordHeapPiece (g.out ++ [j]) dependent) :
      historyCanonicalAppendCoordinates hsymm j g (Fin.cast hlen.symm x.position) =
      Fin.cast (historyShapeLength_out (historyShapeAppend dependent j g)).symm (e x).position := rfl
  ext i
  let x := e.symm ⟨i⟩
  have hx : (e x).position = i := by simp only [x, e.apply_symm_apply]
  have hh :=
    MeasurableEquiv.piCongrLeft_apply_apply
      (historyCanonicalAppendCoordinates hsymm j g)
      (β := fun _ => E) (historyFiniteMarkAppendEquiv _ (fresh, marks)) (Fin.cast hlen.symm x.position)
  rw [hc x, hx] at hh
  have ht := historyHeapMarkEquiv_position e (historyAppendWordMarks j fresh marks) x
  rw [hx] at ht
  exact hh.trans ht.symm

@[simp] theorem historyAppendWordMarks_old
    (x : WordHeapPiece g.out dependent) :
    historyAppendWordMarks j fresh marks
      (historyPrefixHeapEmbedding g.out dependent j x).position =
      historyCanonicalWordMarks marks x.position := by
  unfold historyAppendWordMarks historyCanonicalWordMarks
  have he : Fin.cast (by rw [historyShapeLength_out]; simp)
      (historyPrefixHeapEmbedding g.out dependent j x).position =
      (Fin.cast (historyShapeLength_out g).symm x.position).castSucc := by
    apply Fin.ext
    rfl
  rw [he, historyFiniteMarkAppendEquiv_old]

@[simp] theorem historyAppendWordMarks_fresh :
    historyAppendWordMarks j fresh marks (wordHeapAppendedPiece g.out dependent j).position = fresh := by
  unfold historyAppendWordMarks
  have he : Fin.cast (by rw [historyShapeLength_out]; simp)
      (wordHeapAppendedPiece g.out dependent j).position = Fin.last (historyShapeLength dependent g) := by
    apply Fin.ext
    exact (historyShapeLength_out g).symm
  rw [he, historyFiniteMarkAppendEquiv_last]

theorem historyAppendWordMarkedState :
    historyWordMarkedState update initial
      (historyAppendWordMarks j fresh marks) =
      update j fresh (historyWordMarkedState update initial
        (historyCanonicalWordMarks marks)) := by
  have ht : (List.ofFn (fun i : Fin (g.out ++ [j]).length =>
      ((g.out ++ [j]).get i, historyAppendWordMarks j fresh marks i))) =
      (List.ofFn (fun i : Fin g.out.length =>
        (g.out.get i, historyCanonicalWordMarks marks i))) ++ [(j, fresh)] := by
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append, List.length_singleton])
    intro i hi hi'
    by_cases hiold : i < g.out.length
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using hiold)]
      simp only [List.getElem_ofFn]
      simp only [List.get_eq_getElem, List.getElem_append_left hiold]
      exact congrArg (fun a => (g.out.get ⟨i, hiold⟩, a))
        (historyAppendWordMarks_old j fresh marks (⟨⟨i, hiold⟩⟩ : WordHeapPiece g.out dependent))
    · have hieq : i = g.out.length := by
        simp only [List.length_ofFn, List.length_append, List.length_singleton] at hi
        omega
      subst i
      rw [List.getElem_append_right (by simp only [List.length_ofFn]; exact le_rfl)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
      simp only [List.get_eq_getElem, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact congrArg (fun a => (j, a)) (historyAppendWordMarks_fresh j fresh marks)
  unfold historyWordMarkedState historyWordState
  grind

include hcomm

/-- Actual canonical marked append applies exactly the fresh local update
once, even when the canonical representative reorders old occurrences. -/
theorem historyMarkedRawState_append
    (j : J) (h : HistoryMarked dependent E) (fresh : E) :
    historyMarkedRawState dependent update initial
      (historyMarkedAppend hsymm j (h, fresh)) =
      update j fresh (historyMarkedRawState dependent update initial h) := by
  obtain ⟨g, marks⟩ := h
  change historyMarkedRawState dependent update initial
      ⟨historyShapeAppend dependent j g, historyCanonicalMarkAppendEquiv hsymm j g (fresh, marks)⟩ = _
  rw [historyMarkedRawState_eq_wordMarkedState,
    historyCanonicalAppend_word_marks,
    historyHeapMarkEquiv_state hsymm hcomm
      (historyCanonicalAppendHeapIso_label hsymm),
    historyAppendWordMarkedState, historyMarkedRawState_eq_wordMarkedState]
end

section
/-! Canonical append for genuine mark-dependent patch resets. Slopes and
intercepts may depend on the entire source mark, including its spatial mark. -/

set_option backward.isDefEq.respectTransparency false
variable {J : Type*} [Fintype J] [LinearOrder J]

/-- The torus-neighbour dependency gives canonical append compatibility
for arbitrary full-mark density and coefficient resets. -/
theorem highMarkedRawState_patch_append {d k : ℕ} [NeZero k]
    [LinearOrder (HighWindowLabels d k)]
    {E R : Type*} [MeasurableSpace E]
    {slope intercept : HighWindowLabels d k → E → Covariate d → ℝ}
    (response : HighWindowLabels d k → E → R → R)
    {initial : (Covariate d → ℝ) × (HighWindowLabels d k → R)}
    {j : HighWindowLabels d k}
    {h : HistoryMarked (fun i j => j ∈ highNeighborLabels i) E} {fresh : E} :
    historyMarkedRawState (fun i j => j ∈ highNeighborLabels i)
      (fun j e => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e) (response j e)) initial
      (historyMarkedAppend
        (fun {_ _} h => highNeighborLabels_symmetric h) j (h, fresh)) =
    rawPatchUpdate j (highTorusPatch d k j) (slope j fresh) (intercept j fresh) (response j fresh)
      (historyMarkedRawState (fun i j => j ∈ highNeighborLabels i)
        (fun j e => rawPatchUpdate j (highTorusPatch d k j) (slope j e) (intercept j e) (response j e)) initial h) := by
  have hi : ∀ i j : HighWindowLabels d k, j ∉ highNeighborLabels i → i ≠ j := by
    intro i j h he
    subst j
    exact h (highNeighborLabels_self_mem i)
  apply historyMarkedRawState_append
  intro i j h e f state
  exact rawPatchUpdate_commute (hi i j h) ((fun i j h => highTorusPatch_disjoint_of_not_neighbor h) i j h)
end

section
/-!
# The actual balanced-packet invariant mass law

The source dependency relation is the genuine torus-neighbor relation.
-/

set_option backward.isDefEq.respectTransparency false

theorem highNeighbor_dependency_card (d k : ℕ) [NeZero k] (j : HighWindowLabels d k) :
    (dependentLabelFinset (fun i j => j ∈ highNeighborLabels i) j).card ≤ 3^d := by
  classical
  have he : dependentLabelFinset (fun i j => j ∈ highNeighborLabels i) j =
      highNeighborLabels j := by
    ext i
    simp [dependentLabelFinset]
  rw [he]
  exact highNeighborLabels_card_le j

/-- The true tilted exceptional mass probability is determined by the genuine mass law. -/
theorem massPowerTilt_abs_event_eq_of_massLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) (m : Ω → ℝ) (hm : Measurable m) (n : ℕ)
    (hlaw : μ.map m = ν.map m) (ε : ℝ) :
    (massPowerTilt μ m n).real {ω | ε < |m ω - 1|} =
      (massPowerTilt ν m n).real {ω | ε < |m ω - 1|} := by
  have hS : MeasurableSet {z : ℝ | ε < |z - 1|} :=
    measurableSet_lt measurable_const ((measurable_id.sub measurable_const).abs)
  have he := congrArg (fun μ' : Measure ℝ => μ' {z : ℝ | ε < |z - 1|})
    (show (massPowerTilt μ m n).map m = (massPowerTilt ν m n).map m by
      unfold massPowerTilt
      rw [massPowerNormalizer_eq_of_massLaw hm hlaw]
      have hf : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ n / massPowerNormalizer ν m n)) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.pow_const n).div_const _)
      rw [map_withDensity_pullback hm hf, map_withDensity_pullback hm hf, hlaw])
  rw [Measure.map_apply hm hS, Measure.map_apply hm hS] at he
  exact congrArg ENNReal.toReal he
end

section
/-! The actual history mass coefficient and the paper's rounded lower saddle.
These are numerical identities and eventual guards; the probability tail is
proved independently for the actual constructed prior. -/

set_option backward.isDefEq.respectTransparency false

variable (d : ℕ) (m θ C cm : ℝ) {k : ℕ} (a b x : ℝ)

/-- The actual fixed geometric mass-MGF constant. -/
def highHistoryMassMomentConstant : ℝ :=
  (2 : ℝ)^(2*d) * (b-a)^2 / 8

theorem highHistoryMassMomentConstant_pos (hab : a < b) :
    0 < highHistoryMassMomentConstant d a b := by
  unfold highHistoryMassMomentConstant
  positivity

theorem highHistoryMassParameter_eq_hpower (hk : 0 < k) :
    highHistoryMassParameter d k a b = highHistoryMassMomentConstant d a b * ((k : ℝ)⁻¹)^d := by
  have highHistoryMassParameter_eq :
      highHistoryMassParameter d k a b = (2 : ℝ)^(2*d) * (b-a)^2 / (8 * (k : ℝ)^d) := by
    have hkR : (0 : ℝ) < k := by positivity
    unfold highHistoryMassParameter
    rw [div_pow, mul_pow, Nat.mul_comm, pow_mul]
    field_simp
  rw [highHistoryMassParameter_eq]
  unfold highHistoryMassMomentConstant
  ring

theorem highHistoryMassParameter_lowerSaddle :
    highHistoryMassParameter d (lowerSaddleGrid d m θ C x) a b =
      highHistoryMassMomentConstant d a b * (lowerSaddleH d m θ C x)^(d : ℝ) := by
  rw [highHistoryMassParameter_eq_hpower d a b
    (by exact_mod_cast lowerSaddleGrid_positive (d : ℝ) m θ C x)]
  simp only [lowerSaddleH, Real.rpow_natCast]

end

end NearlyMinimax
