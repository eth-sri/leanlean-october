module

public import PottsDiscontinuity.Bethe.Theorem23Continuation
public import PottsDiscontinuity.Bethe.Theorem23LocalSection

/-! # Compact continuation of analytic implicit roots -/

@[expose] public section

open Set Filter
open scoped Topology

namespace PottsDiscontinuity.Bethe

/-- A compact state region with only interior regular roots has one unique root
at every parameter of an interval if its base fiber is unique. -/
theorem unique_implicit_roots_on_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × E → E} {C : Set E} (hC : IsCompact C) {a b : ℝ}
    (hF : ∀ t ∈ Icc a b, ∀ x ∈ C, AnalyticAt ℝ F (t, x))
    (hregular : ∀ t ∈ Icc a b, ∀ x ∈ C, F (t, x) = 0 →
      x ∈ interior C ∧ ∃ e : E ≃L[ℝ] E,
        (fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) = e)
    (t₀ : Icc a b) (hbase : ∃! x : C, F (t₀.val, x.val) = 0) :
    ∀ t : Icc a b, ∃! x : C, F (t.val, x.val) = 0 := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  apply unique_roots_of_compact_local_sections (fun t  => fun x  => F _ = 0)
    (isClosed_eq (by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ContinuousAt.comp
         
        (hF z.1.val z.1.property z.2.val z.2.property).continuousAt
        (by fun_prop)) continuous_const) _ t₀ hbase
  intro t x hx
  grind [local_section_of_analytic_regular_interior_zero]

/-- Compact analytic continuation, with an open interval extending past the
right endpoint. The root selector is chosen only after every fiber has been
proved unique; local uniqueness identifies it with the analytic IFT branches. -/
theorem exists_analytic_implicit_family_on_open_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ × E → E} {C : Set E} (hC : IsCompact C) {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Icc a b, ∀ x ∈ C, AnalyticAt ℝ F (t, x))
    (hregular : ∀ t ∈ Icc a b, ∀ x ∈ C, F (t, x) = 0 →
      x ∈ interior C ∧ ∃ e : E ≃L[ℝ] E,
        (fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) = (e : E →L[ℝ] E))
    (hbase : ∃! x : C, F (b, x.val) = 0) :
    ∃ b' : ℝ, b < b' ∧ ∃ ψ : ℝ → E,
      AnalyticOnNhd ℝ ψ (Ioo a b') ∧
      (∀ t ∈ Ioo a b', F (t, ψ t) = 0) ∧
      (∀ t ∈ Icc a b, ψ t ∈ C ∧ F (t, ψ t) = 0) := by
  classical
  have hunique := unique_implicit_roots_on_interval hC hF hregular
    (⟨b, by grind⟩ : Icc a b) hbase
  let q : Icc a b → C := fun t => (hunique t).choose
  have hq (t : Icc a b) : F (t.val, (q t).val) = 0 := by grind
  let tb : Icc a b := ⟨b, by grind⟩
  obtain ⟨hbInterior, eb, heb⟩ := hregular b tb.property (q tb).val (q tb).property (hq tb)
  obtain ⟨η, hηbase, hηanalytic, Wb, Vb, hWb, hVb, hWbbase, hVbbase, hηroot, hηunique⟩ :=
    PottsDiscontinuity.AnalyticTools.exists_analytic_implicitFunction_with_local_uniqueness
      (hF b tb.property (q tb).val (q tb).property) (hq tb) eb heb
  have hηC : ∀ᶠ t in 𝓝 b, η t ∈ C := by
    apply hηanalytic.continuousAt.eventually
    rw [hηbase]
    exact mem_interior_iff_mem_nhds.mp hbInterior
  have hηzero : ∀ᶠ t in 𝓝 b, F (t, η t) = 0 := by
    filter_upwards [hVb.mem_nhds hVbbase] with t ht
    grind
  let ψ : ℝ → E := fun t => if ht : t ∈ Icc a b then (q ⟨t, ht⟩).val else η t
  have hψC (t) (ht : t ∈ Icc a b) : ψ t ∈ C ∧ F (t, ψ t) = 0 := by
    grind
  have hηψ : η =ᶠ[𝓝 b] ψ := by
    filter_upwards [hηC, hηzero] with t ht hzero
    by_cases hmem : t ∈ Icc a b
    · have heq : (⟨η t, ht⟩ : C) = q ⟨t, hmem⟩ :=
        (hunique ⟨t, hmem⟩).unique hzero (by grind)
      grind
    grind
  have hψanalyticb : AnalyticAt ℝ ψ b := hηanalytic.congr hηψ
  have hψzerob : ∀ᶠ t in 𝓝 b, F (t, ψ t) = 0 := by
    filter_upwards [hηzero, hηψ] with t ht heq
    grind
  obtain ⟨l, b', hlb, hnear⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hψanalyticb.eventually_analyticAt.and hψzerob)
  have hψanalyticInterior (t) (ht : t ∈ Ioo a b) : AnalyticAt ℝ ψ t := by
    let tt : Icc a b := ⟨t, by grind⟩
    obtain ⟨hinterior, e, he⟩ := hregular t tt.property (q tt).val (q tt).property (hq tt)
    obtain ⟨φ, hφbase, hφanalytic, hφzero⟩ :=
      PottsDiscontinuity.AnalyticTools.exists_analytic_implicitFunction
        (by grind) (hq tt) e he
    have hφC : ∀ᶠ u in 𝓝 t, φ u ∈ C := by
      apply hφanalytic.continuousAt.eventually
      rw [hφbase]
      exact mem_interior_iff_mem_nhds.mp hinterior
    apply hφanalytic.congr
    filter_upwards [hφC, hφzero, isOpen_Ioo.mem_nhds ht] with u hu hzero hIoo
    have hmem : u ∈ Icc a b := by grind
    have heq : (⟨φ u, hu⟩ : C) = q ⟨u, hmem⟩ :=
      (hunique ⟨u, hmem⟩).unique hzero (by grind)
    grind
  refine ⟨b', hlb.2, ψ, ?_, ?_, hψC⟩
  · intro t ht
    by_cases htb : t < b
    · grind
    · exact (hnear ⟨hlb.1.trans_le (le_of_not_gt htb), ht.2⟩).1
  · intro t ht
    by_cases htb : t ≤ b
    · grind
    · exact (hnear ⟨hlb.1.trans (lt_of_not_ge htb), ht.2⟩).2

end PottsDiscontinuity.Bethe
