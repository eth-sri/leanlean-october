module
public import VaughtConjecture.Knight.Terminal
public import VaughtConjecture.Knight.LawfulCapping
public import VaughtConjecture.Knight.CappedLifting
public import VaughtConjecture.Knight.RowFactorization
@[expose] public section
/-!
# The least lawful lift of a stage type

The provisional labelling of a type at a limit stage `α` is the pointwise least lawful labelling
which truncates to it.  It is computed on the row of any top cell of top grade.
-/
set_option autoImplicit false
namespace VaughtConjecture.Knight
open Transform Value ExtOrd SharpWitnessComposition FiniteOrbitEmbedding RowFactorization
  AmalgamationPlan
open Classical in
/-- The finite set of ordinals taken as values by a labelling. -/
noncomputable def ordValues {I} [Fintype I] (v : I → ExtOrd) : Finset Ordinal.{0} :=
  (Finset.univ.filter fun d => ∃ β, v d = ofOrd β).image fun d => ordOf (v d)
theorem mem_ordValues {I} [Fintype I] {v : I → ExtOrd} {β} :
    β ∈ ordValues v ↔ ∃ d, v d = ofOrd β := by
  grind [ordValues, ordOf_ofOrd]
theorem isNonSuccessor_limitPart (δ) : IsNonSuccessor (limitPart δ) :=
  or_iff_not_imp_left.mpr fun h => Ordinal.isSuccLimit_iff.mpr
    ⟨h, Ordinal.isSuccPrelimit_iff_omega0_dvd.mpr ⟨_, rfl⟩⟩
theorem add_le_of_selfVis {α} (hα : limitPart α = α) {x k}
    (h : SelfVis k x) (hx : ofOrd α ≤ x) : ofOrd (α + k) ≤ x := by
  have := evr_mono hx (le_refl k)
  rw [h] at this
  refine le_trans ?_ this
  rcases k.eq_zero_or_pos with rfl | hk
  · aesop
  grind [extVisibilityReplace_of_finitePart_lt, finitePart_limitPart]
theorem exists_nat_of_mem_band {α x} (h : ofOrd α ≤ x)
    (h' : x < ofOrd (α + Ordinal.omega0)) : ∃ k : ℕ, x = ofOrd (α + k) := by
  rcases x.cases with rfl | rfl | ⟨μ, rfl⟩
  · simp_all
  · simp_all
  rw [ofOrd_le_ofOrd] at h
  obtain := Ordinal.lt_omega0.mp ((Ordinal.sub_lt_of_le h).mpr (ofOrd_lt_ofOrd.mp h'))
  grind [Ordinal.add_sub_cancel_of_le]
theorem RespectsSemantics.map {n} {D : SemScheme n} {v}
    (hv : RespectsSemantics D.rows v) {K} (hK : n ≤ K) {ν}
    (hν : BoundedMap K ν) (h : ∀ x, ν x = ⊥ → x = ⊥) : RespectsSemantics D.rows fun d => ν (v d) :=
  have hn (d) := (D.scheme.grade_le_card_scope d).trans
    ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
  have hr := hv.toBelow (Finset.univ, n)
  (map_respects_of_same_bottom_pattern hr hr (by grind) hν (by grind [hν.bot])).toRespects fun d => ⟨Finset.subset_univ _, hn d⟩
/-- A bounded map is determined, up to the cap, by its values on one block. -/
theorem min_eq_ray {K : ℕ} {μ ν ω} (hω : Monotone ω)
    (hμ : limitPart μ = μ) (h : ∀ j ≤ K, ω (ofOrd (μ + j)) = ofOrd (ν + j)) {x}
    (hx : ofOrd μ ≤ x) : min (ω x) (ofOrd (ν + K)) = ray K μ ν x := by
  classical
  have hK {x} (h' : ofOrd _ ≤ x) :=
    min_eq_right ((h K le_rfl).ge.trans (hω h'))
  rcases x.cases with rfl | rfl | ⟨a, rfl⟩
  · simp_all
  · aesop
  have hl := hμ ▸ limitPart_mono (ofOrd_le_ofOrd.mp hx)
  rw [ray_ofOrd, if_neg (not_lt.mpr hl)]
  split_ifs with he
  · rcases le_total _ K with hf | hf
    · rw [min_eq_left hf, show ofOrd a = ofOrd (μ + finitePart a) by
        grind [limitPart_add_finitePart], h _ hf]
      simp_all
    rw [min_eq_right hf]
    exact hK (ofOrd_le_ofOrd.mpr (by
      rw [← limitPart_add_finitePart a, he]; gcongr))
  exact hK (ofOrd_le_ofOrd.mpr ((add_nat_lt_of_lt_limit hμ (limitPart_idem a)
    (by grind) K).le.trans (limitPart_le a)))
namespace StageType
variable {α : Ordinal.{0}} {m n : ℕ}
/-- Lawful labellings at higher stages which truncate to `p`. -/
def lifts (p : S α n) : Set (Cell p.scheme.scheme → ExtOrd) :=
  {v | RespectsSemantics p.scheme.rows v ∧ ∀ d, truncExt α (v d) = p.label d}
noncomputable def provisional (p : S α n) : Cell p.scheme.scheme → ExtOrd := sInf p.lifts
variable {p : S α n} {v w : Cell p.scheme.scheme → ExtOrd} {d : Cell p.scheme.scheme}
theorem lift_eq (hv : v ∈ p.lifts) (hd : p.label d ≠ ⊤) : v d = p.label d := by
  rw [← hv.2] at hd ⊢
  exact (truncExt_id_of_lt (not_le.mp fun h => hd (truncExt_eq_top_iff.mpr h))).symm
theorem le_lift (hv : v ∈ p.lifts) (hd : p.label d = ⊤) : ofOrd α ≤ v d :=
  truncExt_eq_top_iff.mp ((hv.2 d).trans hd)
theorem gradedLe_of_top {c} (hsc : p.scheme.scheme.scope c = Finset.univ)
    (hgr : p.scheme.scheme.grade c = p.topGrade) (hd : p.label d = ⊤) :
    GradedLe (p.scheme.scheme.cell d) (p.scheme.scheme.cell c) :=
  ⟨by simp_all,
    (le_csSup p.topGrades_bddAbove (grade_mem_topGrades hd)).trans hgr.ge⟩
theorem exists_band (hα : Order.IsSuccLimit α) {c : Cell p.scheme.scheme}
    (hsc : p.scheme.scheme.scope c = Finset.univ) (hgr : p.scheme.scheme.grade c = p.topGrade)
    (hc : p.label c = ⊤) :
    ∃ v ∈ p.lifts, (∀ d, v d ≤ ofOrd (α + p.topGrade)) ∧
      (∀ w ∈ p.lifts, ∀ e, p.label e = ⊤ → w e < ofOrd (α + p.topGrade) →
        ∀ d, min (w d) (ofOrd (α + p.topGrade)) = v d) ∧
      ∃ r : p.scheme.scheme.below (p.scheme.scheme.cell c), p.label r.1 = ⊤ ∧
        ∀ L ≤ p.topGrade, ∀ d : p.scheme.scheme.below (p.scheme.scheme.cell c),
          p.label d.1 = ⊤ → ofOrd (α + L) ≤ v d.1 →
            extVisibilityReplace (p.scheme.rows.E c r) p.topGrade L ≤ p.scheme.rows.E c d := by
  classical
  have hαl := limitPart_of_succLimit hα
  generalize hK : p.topGrade = K at *
  have htop {d} (hd : p.label d = ⊤) := gradedLe_of_top hsc (hgr.trans hK.symm) hd
  have chart {w} (hw : RespectsSemantics p.scheme.rows w) : ∃ σ, BoundedMap K σ ∧
      ∀ d, σ (p.scheme.rows.E c d) = min (w d.1) (w c) := by
    obtain ⟨σ, h, -, h'⟩ := exists_bounded_exact_capped_witness (c := ⟨c, GradedLe.refl _⟩)
      (p := fun d : p.scheme.scheme.below (p.scheme.scheme.cell c) => w d.1) (fun d => d.2.2)
      (hw.orderly c).symm (hw.locality c)
    exact ⟨σ, hgr ▸ boundedMap_of_witness h, h'⟩
  obtain ⟨σ, hσ, hσ'⟩ := chart p.respects
  simp only [hc, min_top_right] at hσ'
  obtain ⟨r, hr, hmin⟩ : ∃ r : p.scheme.scheme.below (p.scheme.scheme.cell c), p.label r.1 = ⊤ ∧
      ∀ d : p.scheme.scheme.below _, p.label d.1 = ⊤ → p.scheme.rows.E c r ≤ p.scheme.rows.E c d :=
    Set.exists_min_image {d : p.scheme.scheme.below (p.scheme.scheme.cell c) | p.label d.1 = ⊤} _
      (Set.toFinite _) ⟨⟨c, GradedLe.refl _⟩, hc⟩
  obtain ⟨s, hs⟩ : ∃ s, p.scheme.rows.E c r = ofOrd s := by
    rcases p.scheme.rows_coded c r with h | ⟨i, j, -, h⟩
    · have := (hσ' r).trans hr
      rw [h, hσ.bot] at this
      exact absurd this bot_ne_top
    grind
  obtain ⟨b, hb, -, hbv, hbl⟩ := exists_lawful_cutoff (α := ⟨α, hα⟩) p hα.pos n
  have hbα : ofOrd b < ofOrd α := ofOrd_lt_ofOrd.mpr hb
  let τ x := if σ x < ofOrd α then min (σ x) (ofOrd b) else max (ofOrd b) (ray K (limitPart s) α x)
  have hKn : K ≤ n := hgr ▸ (p.scheme.scheme.grade_le_card_scope c).trans
    (by grind [Fintype.card_fin])
  have hray := boundedMap_of_witness (ray_step K (μ := limitPart s) hαl).normalizedWitness
  have hτ : BoundedMap K τ := by
    refine ⟨by simp [τ, hσ.bot], fun x y h => ?_, fun x k i hk hi => ?_⟩
    · have := hσ.mono h
      dsimp only [τ]
      split_ifs with h₁ h₂ h₂
      · grind
      · simp
      · grind
      · exact max_le_max_left _ (hray.mono h)
    · have hbk := evr_eq_self_of_selfVis (hbv.mono (hk.trans hKn)) i
      have : extVisibilityReplace (σ x) k i < ofOrd α ↔ σ x < ofOrd α :=
        ⟨fun h => not_le.mp fun h' => not_le.mpr h (extVisReplace_ge_of_ge_limit hα h' k i),
          by grind [extVisReplace_lt_of_lt_limit]⟩
      simp only [τ, hσ.comm x k i hk hi, hray.comm x k i hk hi, this]
      grind [evr_min_of_selfVis, extVisibilityReplace_max]
  have hτt {d} (hd : p.label d.1 = ⊤) : τ (p.scheme.rows.E c d) = max (ofOrd b)
      (ray K (limitPart s) α (p.scheme.rows.E c d)) := by
    simp [τ, hσ', hd]
  have hτp {d : p.scheme.scheme.below _} (hd : p.label d.1 ≠ ⊤) :
      τ (p.scheme.rows.E c d) = p.label d.1 := by
    grind
  have hrow := map_respects_of_same_bottom_pattern (p.scheme.consistent c) (p.respects.toBelow _)
    (fun d => d.2.2.trans hgr.le) hτ fun d => by
      by_cases hd : p.label d.1 = ⊤
      · rw [hτt hd, hd]; simp
      grind
  have hfull (d) : GradedLe (p.scheme.scheme.cell d) (Finset.univ, n) := ⟨Finset.subset_univ _,
    (p.scheme.scheme.grade_le_card_scope d).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  obtain ⟨v, hv, hcap, hface⟩ := CoatomBoundaryExtension.lift_of_bountiful p.scheme.bountiful
    (p.scheme.scheme.cell_mem c) (Plan.mem_gradedPlan.mpr
      ⟨p.scheme.scheme.isPlan.domain_mem, (p.scheme.scheme.grade_pos c).trans_le (by omega),
        by simp⟩) (hfull c) _ (fun d => p.label d.1) (ofOrd b) hrow (p.respects.toBelow _) hbv
    fun d => by
      change min (p.label d.1) _ = _
      grind
  have hvp {d} (hd : p.label d ≠ ⊤) : v ⟨d, hfull d⟩ = p.label d :=
    by grind [AmbientGradeCharts.eq_of_cap_below]
  have hle {d : p.scheme.scheme.below _} (hd : p.label d.1 = ⊤) :
      ofOrd (limitPart s) ≤ p.scheme.rows.E c d :=
    (ofOrd_le_ofOrd.mpr (limitPart_le s)).trans (by grind)
  have hvt {d} (hd : p.label d = ⊤) :
      v ⟨d, hfull d⟩ = ray K (limitPart s) α (p.scheme.rows.E c ⟨d, htop hd⟩) := by
    obtain ⟨i, -, hi, -⟩ := ray_of_ge (j := K) (ν := α) (limitPart_idem s) (hle (d := ⟨d, _⟩) hd)
    refine (hface ⟨d, htop hd⟩).trans ((hτt hd).trans (max_eq_right ?_))
    rw [hi]
    exact hbα.le.trans (ofOrd_le_ofOrd.mpr le_self_add)
  have hvK (d) : v ⟨d, hfull d⟩ ≤ ofOrd (α + K) := by
    by_cases hd : p.label d = ⊤
    · grind [ray_le]
    · exact (hvp hd).trans_le (((p.label_bound d).resolve_right hd).le.trans
        (ofOrd_le_ofOrd.mpr le_self_add))
  refine ⟨fun d => v ⟨d, hfull d⟩, ⟨hv.toRespects hfull, fun d => ?_⟩, hvK, fun w hw e he hwe d => ?_,
    r, hr, fun L hL d hd h => ?_⟩
  · by_cases hd : p.label d = ⊤
    · obtain ⟨i, -, hi, -⟩ := ray_of_ge (j := K) (ν := α) (limitPart_idem s) (hle (d := ⟨d, _⟩) hd)
      exact (congrArg _ ((hvt hd).trans hi)).trans
        (by simp [hd.symm])
    grind [truncExt_id_of_bound]
  · by_cases hd : p.label d = ⊤
    · obtain ⟨ω, hω, hω'⟩ := chart hw.1
      have hwc : ofOrd (α + K) ≤ w c :=
        add_le_of_selfVis hαl (hgr ▸ (hw.1.orderly c).symm) (le_lift hw hc)
      have hr' : w r.1 < ofOrd (α + K) := by
        have := (hω' r).symm.trans_le ((hω.mono (hmin ⟨e, htop he⟩ he)).trans_eq (hω' _))
        exact (min_lt_iff.mp ((this.trans (min_le_left _ _)).trans_lt hwe)).resolve_right
          (not_lt.mpr hwc)
      obtain ⟨i, hi⟩ := exists_nat_of_mem_band (le_lift hw hr) (hr'.trans (ofOrd_lt_ofOrd.mpr
        ((add_lt_add_iff_left α).mpr (Ordinal.natCast_lt_omega0 K))))
      have hiK : i < K := by simpa [hi] using hr'
      have hωr : ω (ofOrd s) = ofOrd (α + i) := by
        rw [← hs, hω', hi, min_eq_left (hi ▸ hr'.le.trans hwc)]
      have hf := (read_finitePart hω hωr (by rwa [finitePart_add_nat_of_limit hαl])).1
      have key : ∀ j ≤ K, ω (ofOrd (limitPart s + j)) = ofOrd (α + j) := fun j hj => by
        have := hω.comm (ofOrd s) K j le_rfl hj
        rwa [extVisibilityReplace_of_finitePart_lt hf, hωr, extVisibilityReplace_of_finitePart_lt
          (by rwa [finitePart_add_nat_of_limit hαl]), limitPart_add_nat_of_limit hαl] at this
      refine .trans ?_ ((min_eq_ray hω.mono (limitPart_idem s) key (hle hd)).trans (hvt hd).symm)
      refine .trans ?_ (congrArg (min · _) (hω' _).symm)
      rw [min_assoc, min_eq_right hwc]
    · rw [lift_eq hw hd]
      exact (min_eq_left (((p.label_bound d).resolve_right hd).le.trans
        (ofOrd_le_ofOrd.mpr le_self_add))).trans (hvp hd).symm
  · obtain ⟨i, hi, hi', hd'⟩ := ray_of_ge (j := K) (ν := α) (limitPart_idem s) (hle hd)
    have h := h.trans_eq ((hvt hd).trans hi')
    rw [ofOrd_le_ofOrd, add_le_add_iff_left, Nat.cast_le] at h
    rw [hs]
    by_cases hf : finitePart s < K
    · rw [extVisibilityReplace_of_finitePart_lt hf]
      exact (ofOrd_le_ofOrd.mpr (by gcongr)).trans hd'
    · rw [extVisibilityReplace_of_le_finitePart (not_lt.mp hf), ← hs]
      exact hmin d hd
theorem provisional_eq (hv : v ∈ p.lifts) (hK : ∀ d, v d ≤ ofOrd (α + p.topGrade))
    (h : ∀ w ∈ p.lifts, ∀ e, p.label e = ⊤ → w e < ofOrd (α + p.topGrade) →
      ∀ d, min (w d) (ofOrd (α + p.topGrade)) = v d) : p.provisional = v :=
  IsLeast.csInf_eq ⟨hv, fun w hw d => by
    by_cases p.label d = ⊤
    all_goals grind [lift_eq]⟩
theorem provisional_spec (hα : Order.IsSuccLimit α) (p : S α n) : p.provisional ∈ p.lifts ∧
    (∀ d, p.provisional d ≤ ofOrd (α + p.topGrade)) ∧ ∀ w ∈ p.lifts, ∀ e, p.label e = ⊤ →
      w e < ofOrd (α + p.topGrade) → ∀ d, min (w d) (ofOrd (α + p.topGrade)) = p.provisional d := by
  by_cases h : ∃ d, p.label d = ⊤
  · obtain ⟨d, hd⟩ := h
    obtain ⟨c, hsc, hgr, hc⟩ :=
      Nat.sSup_mem ⟨_, grade_mem_topGrades hd⟩ p.topGrades_bddAbove
    obtain ⟨v, hv, hK, hu, -⟩ := exists_band hα hsc hgr hc
    rw [provisional_eq hv hK hu]
    grind
  push Not at h
  have h' (d) := (p.label_bound d).resolve_right (h d)
  have hv : p.label ∈ p.lifts := ⟨p.respects, by grind [truncExt_id_of_lt]⟩
  have hK (d) := (h' d).le.trans (ofOrd_le_ofOrd.mpr (le_self_add (b := (p.topGrade : Ordinal))))
  rw [provisional_eq hv hK (by grind)]
  grind
theorem exists_marker (hα : Order.IsSuccLimit α) {c}
    (hsc : p.scheme.scheme.scope c = Finset.univ) (hgr : p.scheme.scheme.grade c = p.topGrade)
    (hc : p.label c = ⊤) :
    ∃ r : p.scheme.scheme.below _, p.label r.1 = ⊤ ∧
      ∀ L ≤ p.topGrade, ∀ d : p.scheme.scheme.below _,
        p.label d.1 = ⊤ → ofOrd (α + L) ≤ p.provisional d.1 →
          extVisibilityReplace (p.scheme.rows.E c r) p.topGrade L ≤ p.scheme.rows.E c d := by
  obtain ⟨v, hv, hK, hu, h⟩ := exists_band hα hsc hgr hc
  rwa [provisional_eq]
theorem provisional_le_mapCell (hα : Order.IsSuccLimit α) {q : S α m} {f}
    (h : typeMap f q = some p) (d) :
    p.provisional d ≤ q.provisional (mapCell h d) := by
  obtain ⟨hr, rfl⟩ : ∃ hr, q.restrictFace f hr = p :=
    ⟨visible_of_typeMap_eq_some h, restrictFace_eq_of_typeMap_eq_some h⟩
  have := (provisional_spec hα q).1
  exact (sInf_le ⟨this.1.restrictFace f hr, fun d => this.2 _⟩ : (q.restrictFace f hr).provisional ≤
    fun d => q.provisional _) d
end StageType
end VaughtConjecture.Knight
