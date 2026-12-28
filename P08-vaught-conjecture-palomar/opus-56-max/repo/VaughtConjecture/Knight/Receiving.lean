module
public import VaughtConjecture.Knight.StableLift
public import VaughtConjecture.Knight.GrowthRelativeInput
public import VaughtConjecture.Knight.GrowthCarrierEvaluation
public import VaughtConjecture.Knight.CapReceivingPositive
public import VaughtConjecture.Knight.CofaceSupply
@[expose] public section
/-!
# Receiving one-point extensions

`receive` realizes a one-point semantic extension in a model, reading any actual labelling at a
cover which carries a marker cell and reference cells for the requested blocks.  Applied to the
literal labels it gives finite-cut receiving for every model; applied to the stable values it gives
receiving at the next block for every model with growing top grade.
-/
set_option autoImplicit false
namespace VaughtConjecture.Knight
open TypeTower StageType KnightRealization Value ExtOrd SemSchemeBoundaryInput Filter
universe w
namespace KnightRealization
variable {α : LimitStage} {M : Type w} {W : KnightRealization α M} {n : ℕ} {t : Fin n ↪ M}
  {p : S α.1 n}
theorem receive (hM : W.IsModel) (Λ : W.ActualLabelling) (hn : 0 < n) {P}
    (hvP hP) {v}
    (hv : RespectsSemantics P.rows v)
    (hroot : ∀ d, v (faceMap P p.scheme Fin.castSuccEmb hvP hP d) = Λ.label t p d)
    (C : W.Cover t p) (c)
    (hsc : C.ext.type.scheme.scheme.scope c = Finset.univ) {L} (hnL : n + 1 < L)
    (hLN : L < C.ext.type.scheme.scheme.grade c)
    (a) {γ}
    (hγ : γ = min (extVisibilityReplace (Λ.label C.ext.tuple C.ext.type a.1)
      (C.ext.type.scheme.scheme.grade c) L) (Λ.label C.ext.tuple C.ext.type c)) (hγ₀ : γ ≠ ⊥)
    (htop : ∀ d, Λ.label t p d = ⊤ → ∀ h,
      extVisibilityReplace (C.ext.type.scheme.rows.E c a) (C.ext.type.scheme.scheme.grade c) L ≤
        C.ext.type.scheme.rows.E c ⟨mapCell C.type_eq d, h⟩)
    (hreq : ∀ d β, v d = ofOrd β → finitePart β < L ∧ ofOrd (limitPart β + L) ≤ γ ∧
      ∃ e : C.ext.type.scheme.scheme.below (C.ext.type.scheme.scheme.cell c),
        ∃ j < C.ext.type.scheme.scheme.grade c,
          Λ.label C.ext.tuple C.ext.type e.1 = ofOrd (limitPart β + j) ∧
            ofOrd (limitPart β + j) ≤ Λ.label C.ext.tuple C.ext.type c) :
    ∃ (y : M) (hy : y ∉ Set.range t) (s : S α.1 _), W.eval (snoc t y hy) = some s ∧
      ∃ he : s.scheme = P, ∀ d, (v d ≠ ⊤ →
        Λ.label (snoc t y hy) s (SemScheme.castCell he.symm d) = v d) ∧
          (v d = ⊤ → γ ≤ Λ.label (snoc t y hy) s (SemScheme.castCell he.symm d)) := by
  subst hγ
  obtain ⟨⟨J, u, C, hC⟩, f, rfl, hf⟩ := C
  have hface (d hv hs) : faceMap C.scheme p.scheme f hv hs d = mapCell hf d :=
    faceMap_eq _ _ _ _ _ d
  obtain ⟨X, hsmall, ⟨T⟩, hclass, hread⟩ := GrowthRelativeInput.exists_input C.scheme P p.scheme f
    _ hvP (congrArg scheme (restrictFace_eq_of_typeMap_eq_some hf)) hP hn
    (Λ.lawful hC) hv (fun d => (hroot d).trans
      ((Λ.mapCell hC rfl hf d).symm.trans (by grind))) c hsc
    (by grind) hnL hLN a
    (fun h => by simp_all)
    (by grind ) hreq
  obtain ⟨y, -, hy, s, hs, he, hc⟩ := GrowthCarrierEvaluation.exists_correct_donor C P
    p.scheme f _ _ _ _ X T hsmall Λ hM hC hclass
  exact ⟨y, hy, s, hs, he, fun d => ⟨(hread _ hc).1 d, (hread _ hc).2 d⟩⟩
/-- A cell whose label lies in the block of `β` occurs in all sufficiently large extensions. -/
theorem IsModel.exists_block (hM : W.IsModel) {β} (hβ : β < α.1) :
    ∃ y : W.LabelledExt, ∀ z, y ≤ z → ∃ (e : Cell z.type.scheme.scheme) (j : ℕ),
      z.type.label e = ofOrd (limitPart β + j) := by
  obtain ⟨x⟩ := nonempty_labelledExt hM.covering
  obtain ⟨y, hy, q, ⟨e, he, he'⟩, -, hq⟩ := hM.uniformity x.tuple x.type x.eval_eq _
    (isNonSuccessor_limitPart β) (by grind [limitPart_le])
  obtain ⟨j, hj⟩ := exists_nat_of_mem_band he he'
  exact ⟨⟨_, _, q, hq⟩, fun z ⟨f, _, hf⟩ => ⟨mapCell hf e, j, by grind [label_mapCell]⟩⟩
theorem exists_common (hc : W.IsExactParentConsistent) (hv : W.IsInitialSegmentCovering)
    {ι : Type*} [Finite ι] {Q : ι → W.LabelledExt → Prop} (hQ : ∀ i, ∃ y, ∀ z, y ≤ z → Q i z)
    (x : W.LabelledExt) : ∃ y, x ≤ y ∧ ∀ i, Q i y := by
  have := nonempty_labelledExt hv
  have := labelledExt_isDirectedOrder hc hv
  exact ((eventually_ge_atTop x).and (eventually_all.mpr (by simp_all))).exists
/-- Every model receives one-point extensions up to any cut below its stage. -/
theorem IsModel.finiteCutReceiving (hM : W.IsModel) : FiniteCutReceiving W := by
  classical
  refine FiniteCutReceiving.of_positive hM.nonempty hM.consistent hM.covering
    fun {n} hn t p hp P hP δ hδ hδα => ?_
  obtain ⟨ν, rfl⟩ : ∃ ν : Ordinal.{0}, δ = ofOrd ν := by
    rcases ExtOrd.cases δ with rfl | rfl | h
    all_goals grind
  let Φ := insert ν (ordValues P.label)
  have hν : ν ∈ Φ := by grind
  have hΦ {d β} (h : P.label d = ofOrd β) : β ∈ Φ :=
    Finset.mem_insert_of_mem (mem_ordValues.mpr (by grind))
  have hΦα : ∀ β ∈ Φ, β < α.1 := fun β hβ => by
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · simp_all
    · obtain ⟨d, h⟩ := mem_ordValues.mp hβ
      exact ofOrd_lt_ofOrd.mp (h ▸ (P.label_bound d).resolve_right (by simp_all))
  obtain ⟨β₀, hβ₀, hmax⟩ := Φ.exists_max_image limitPart (by grind)
  let L := max (n + 1) (Φ.sup finitePart) + 1
  have hL {β} (hβ : β ∈ Φ) : finitePart β < L :=
    by grind [Finset.le_sup]
  obtain ⟨y₁, hy₁, h₁⟩ := exists_common hM.consistent hM.covering
    (fun β : Φ => hM.exists_block (hΦα β.1 β.2)) ⟨n, t, p, hp⟩
  choose e j he using h₁
  have hα {β} (hβ : β ∈ Φ) (m : ℕ) : limitPart β + m < α.1 := (add_lt_add_right
    (Ordinal.natCast_lt_omega0 m) _).trans_le (by grind [add_omega0_le_of_lt_isSuccLimit, limitPart_le])
  obtain ⟨y, hy, hk, c, hsc, hgr, hcap⟩ := hM.exists_dominating y₁ (max L (Finset.univ.sup j)) _
    (hα hβ₀)
  have hj (β) : j β < y.arity :=
    ((Finset.le_sup (Finset.mem_univ β)).trans (by omega)).trans_lt hk
  have hw {β} (hβ : β ∈ Φ) {i : ℕ} (hi : i ≤ y.arity) :
      ofOrd (limitPart β + i) < y.type.label c :=
    (ofOrd_le_ofOrd.mpr (add_le_add (by grind) (Nat.cast_le.mpr hi))).trans_lt hcap
  have hLN : L < y.arity := by omega
  obtain ⟨g, hg, hg'⟩ := id hy
  obtain ⟨f, hf, hf'⟩ := hy₁.trans hy
  let ref (β : Φ) : y.type.scheme.scheme.below (y.type.scheme.scheme.cell c) :=
    ⟨mapCell hg' (e β), (Finset.subset_univ _).trans hsc.ge, ((CellScheme.grade_le_card_scope _ _).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))).trans hgr.ge⟩
  have href (β : Φ) : y.type.label (ref β).1 = ofOrd (limitPart β.1 + j β) :=
    by grind [label_mapCell]
  have hγ : ofOrd (limitPart β₀ + L) = min (extVisibilityReplace (y.type.label (ref ⟨β₀, hβ₀⟩).1)
      (y.type.scheme.scheme.grade c) L) (y.type.label c) := by
    grind [extVisibilityReplace_of_finitePart_lt, finitePart_limitPart_add_nat, limitPart_limitPart_add_nat]
  obtain ⟨z, hz, s, hs, he, h⟩ := receive hM W.actualLabelling hn hP.extendsDomain.visible
    hP.extendsDomain.restrict P.respects (FixedHeight.label_faceMap hP _ _) ⟨y, f, hf, hf'⟩ c hsc
    (by omega) (hLN.trans_eq hgr.symm) (ref ⟨β₀, hβ₀⟩) hγ
    (ofOrd_ne_bot _) (fun d hd h => GrowthRelativeInput.marker_le y.type.respects
      (hLN.le.trans hgr.ge) (by
        rw [show y.type.label (mapCell hf' d) = ⊤ from (label_mapCell hf' d).trans hd, min_top_left]
        grind))
    fun d β hd => ⟨by grind, ofOrd_le_ofOrd.mpr (by grind [add_le_add_left]),
      ref ⟨β, hΦ hd⟩, j _, (hj _).trans_eq hgr.symm, href _, (hw (hΦ hd) (hj _).le).le⟩
  refine ⟨z, hz, s, hs, he, fun d => ?_⟩
  obtain ⟨h1, h2⟩ := h (SemScheme.castCell he d)
  by_cases hd : P.label (SemScheme.castCell he d) = ⊤
  · rw [hd, min_top_left]
    refine min_eq_right (le_trans (ofOrd_le_ofOrd.mpr ?_) (h2 hd))
    rw [← limitPart_add_finitePart ν]
    exact add_le_add (hmax ν hν) (Nat.cast_le.mpr (hL hν).le)
  · exact congrArg (min · _) (h1 hd)
/-- The stable values as an actual labelling. -/
noncomputable def stableLabelling (hc : W.IsExactParentConsistent)
    (hv : W.IsInitialSegmentCovering) : W.ActualLabelling where
  label := W.stableValue
  lawful hp := (stableValue_mem_lifts hc hv hp).1
  mapCell := stableValue_mapCell hc hv
/-- Every top label of a hollow realization stays top in the stable lift. -/
def IsHollow (W : KnightRealization α M) : Prop :=
  ∀ (n t ) (p : S α.1 n), W.eval t = some p → ∀ d, p.label d = ⊤ →
    W.stableValue t p d = ⊤
/-- A model with growing top grade receives, in its stable values, every one-point extension of the
stable type whose labels in the top block have a representative. -/
theorem IsModel.receives_stable (hM : W.IsModel) (hg : W.HasTopGradeGrowth) (hn : 0 < n)
    (hp : W.eval t = some p) (q : S α.nextBlock.1 (n + 1))
    (hq : IsCoface (stableType hM.consistent hM.covering hp) q)
    (hh : W.IsHollow → ∀ d, q.label d ≠ ⊤ → q.label d < ofOrd α.1) (b : ℕ) :
    ∃ (y : M) (hy : y ∉ Set.range t) (s : S α.1 (n + 1)), W.eval (snoc t y hy) = some s ∧
      ∃ he : s.scheme = q.scheme, ∀ d, (q.label d ≠ ⊤ →
        W.stableValue (snoc t y hy) s (SemScheme.castCell he.symm d) = q.label d) ∧
          (q.label d = ⊤ →
            ofOrd (α.1 + b) ≤ W.stableValue (snoc t y hy) s (SemScheme.castCell he.symm d)) := by
  have hc := hM.consistent
  have hv := hM.covering
  have hαl := limitPart_of_succLimit α.2
  have hαf : finitePart α.1 = 0 := by grind [finitePart_limitPart]
  have hβ {d β} (h : q.label d = ofOrd β) : β < α.1 + Ordinal.omega0 :=
    ofOrd_lt_ofOrd.mp (h ▸ (q.label_bound d).resolve_right (by simp_all))
  have hβ' {β} (h : β < α.1 + Ordinal.omega0) (h' : α.1 ≤ β) : limitPart β = α.1 := by
    obtain ⟨k, hk⟩ := exists_nat_of_mem_band (ofOrd_le_ofOrd.mpr h') (ofOrd_lt_ofOrd.mpr h)
    simp_all [limitPart_add_nat_of_limit]
  obtain ⟨y₀, hy₀, h₀⟩ := exists_common hc hv (Q := fun (β : ordValues q.label) z =>
      ∃ (e : Cell z.type.scheme.scheme) (j : ℕ),
        W.stableValue z.tuple z.type e = ofOrd (limitPart β.1 + j)) (fun ⟨β, h⟩ => by
    obtain ⟨d, hd⟩ := mem_ordValues.mp h
    rcases lt_or_ge β α.1 with h | h
    · obtain ⟨y, hy⟩ := hM.exists_block h
      refine ⟨y, fun z hz => ?_⟩
      obtain ⟨e, j, he⟩ := hy z hz
      exact ⟨e, j, by grind [stableValue_of_ne_top, z.eval_eq, ofOrd_ne_top]⟩
    · have hn := mt hh fun h' =>
        not_lt.mpr h (ofOrd_lt_ofOrd.mp (by grind [ofOrd_ne_top]))
      simp only [IsHollow, not_forall] at hn
      obtain ⟨k, u, r, hr, e, he, he'⟩ := hn
      obtain ⟨j, hj⟩ := exists_nat_of_mem_band (le_lift (stableValue_mem_lifts hc hv hr) he)
        ((truncExt_bound α.nextBlock.1 _).resolve_right he')
      refine ⟨⟨k, u, r, hr⟩, fun z ⟨f, hf, hf'⟩ => ⟨mapCell hf' e, j, ?_⟩⟩
      rw [stableValue_mapCell hc hv z.eval_eq hf hf' e, hβ' (hβ hd) h]
      assumption) ⟨n, t, p, hp⟩
  choose e j he using h₀
  let L := max (n + 1) (max b ((ordValues q.label).sup finitePart)) + 1
  have hL {β} (h : β ∈ ordValues q.label) : finitePart β < L :=
    by grind [Finset.le_sup]
  obtain ⟨y₁, h₁, hy₁⟩ := hg (max (max L y₀.arity) (Finset.univ.sup j)) y₀
  obtain ⟨C, hC, hs⟩ := exists_sync hc hv hp L y₁
  have hK := lt_of_lt_of_le (by assumption) (LabelledExt.topGrade_mono hC)
  obtain ⟨c, hsc, hgr, hct⟩ : C.ext.type.topGrade ∈ C.ext.type.topGrades := Nat.sSup_mem
    (Set.nonempty_iff_ne_empty.mpr fun h => by simp [topGrade, h] at hK) (topGrades_bddAbove _)
  obtain ⟨r, hr, hm⟩ := exists_marker α.2 hsc hgr hct
  have hw := stableValue_mem_lifts hc hv C.ext.eval_eq
  have hwc : ofOrd (α.1 + C.ext.type.scheme.scheme.grade c) ≤ W.stableValue _ _ c :=
    add_le_of_selfVis hαl (hw.1.orderly c).symm (le_lift hw hct)
  have hLN : L < C.ext.type.scheme.scheme.grade c :=
    by omega
  have hγ : ofOrd (α.1 + L) ≤ min (extVisibilityReplace (W.stableValue C.ext.tuple C.ext.type r.1)
      (C.ext.type.scheme.scheme.grade c) L) (W.stableValue C.ext.tuple C.ext.type c) := by
    refine le_min ?_ ((ofOrd_le_ofOrd.mpr (by gcongr)).trans hwc)
    have := evr_mono (le_lift hw hr) hLN.le
    rwa [extVisibilityReplace_of_finitePart_lt (by omega),
      hαl] at this
  obtain ⟨g, hg₁, hg₂⟩ := hy₁.trans hC
  refine (receive hM (stableLabelling hc hv) hn (visible_of_typeMap_eq_some hq)
    (congrArg scheme (restrictFace_eq_of_typeMap_eq_some hq)) q.respects
    (FixedHeight.label_faceMap hq _ _) C c hsc ((by omega)) hLN r rfl
    (ne_bot_of_le_ne_bot (ofOrd_ne_bot _) hγ) (fun d hd h => ?_) fun d β hd => ?_).imp fun z =>
      Exists.imp fun hz => Exists.imp fun s => And.imp_right (Exists.imp fun he h d => ⟨(h d).1,
        fun hd => (ofOrd_le_ofOrd.mpr (by gcongr; exact by omega)).trans (hγ.trans ((h d).2 hd))⟩)
  · rw [hgr] at hLN ⊢
    refine hm L hLN.le ⟨_, h⟩ ((label_mapCell C.type_eq d).trans ?_) ((hs d).2 hd).le
    rw [← (stableValue_mem_lifts hc hv hp).2 d]
    exact congrArg _ hd
  · have hβm := mem_ordValues.mpr ⟨d, hd⟩
    have hj : j ⟨β, hβm⟩ < C.ext.type.scheme.scheme.grade c :=
      ((Finset.le_sup (Finset.mem_univ _)).trans (le_max_right _ _)).trans_lt (hK.trans_eq hgr.symm)
    have hle : limitPart β ≤ α.1 := (lt_or_ge β α.1).elim ((limitPart_le β).trans ·.le)
      fun h => (hβ' (hβ hd) h).le
    refine ⟨hL hβm, (ofOrd_le_ofOrd.mpr (by gcongr)).trans hγ, ⟨mapCell hg₂ (e ⟨β, hβm⟩),
      (Finset.subset_univ _).trans hsc.ge, ?_⟩, j ⟨β, hβm⟩, hj,
      (stableValue_mapCell hc hv C.ext.eval_eq hg₁ hg₂ _).trans (he _),
      (ofOrd_le_ofOrd.mpr (by gcongr)).trans hwc⟩
    refine (grade_mapCell hg₂ _).le.trans (((CellScheme.grade_le_card_scope _ _).trans
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))).trans ?_)
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans (hK.le.trans hgr.ge)
/-- A hollow model with growing top grade realizes every one-point extension exactly. -/
theorem IsModel.receives_exactly (hM : W.IsModel) (hg : W.HasTopGradeGrowth) (hh : W.IsHollow)
    (hp : W.eval t = some p) (q) (hq : IsCoface p q) :
    ∃ (y : M) (hy : y ∉ Set.range t), W.eval (snoc t y hy) = some q := by
  have hstab {m u } {r : S α.1 m} (hr : W.eval u = some r) (d) :
      W.stableValue u r d = r.label d := by
    by_cases hd : r.label d = ⊤
    · aesop
    exact stableValue_of_ne_top hM.consistent hM.covering hr hd
  obtain := FiniteCutReceiving.exists_of_positive (g := id) hM.nonempty
    hM.consistent hM.covering (fun {n} hn t p hp q hq => by
      let q' : S α.nextBlock.1 _ := ⟨q.scheme, q.label, fun d => (q.label_bound d).imp_left
        (·.trans_le (ofOrd_le_ofOrd.mpr le_self_add)), q.respects⟩
      obtain ⟨y, hy, s, hs, he, h⟩ := hM.receives_stable hg hn hp q' (by
        obtain ⟨hr, rfl⟩ : ∃ hr, q.restrictFace Fin.castSuccEmb hr = p :=
          ⟨visible_of_typeMap_eq_some hq, restrictFace_eq_of_typeMap_eq_some hq⟩
        exact (typeMap_eq_some _ q' hr).trans (congrArg some (StageType.ext rfl
          (heq_of_eq (funext fun d => (hstab hp d).symm)))))
        (fun _ d hd => (q.label_bound d).resolve_right hd) 0
      refine ⟨y, hy, s, hs, he, fun d => ?_⟩
      obtain ⟨h1, h2⟩ := h _
      by_cases hd : q.label (SemScheme.castCell he d) = ⊤
      · refine ((s.label_bound d).resolve_left (not_lt.mpr ?_)).trans hd.symm
        exact (ofOrd_le_ofOrd.mpr le_self_add).trans ((h2 hd).trans_eq (hstab hs d))
      exact (hstab hs d).symm.trans (h1 hd)) t p hp q hq
  grind [eq_of_label]
/-- The stable lift of a non-hollow model with growing top grade is a model. -/
theorem IsModel.stableLift (hM : W.IsModel) (hg : W.HasTopGradeGrowth) (hh : ¬ W.IsHollow) :
    (KnightRealization.stableLift hM.consistent hM.covering).IsModel := by
  refine FiniteCutReceiving.isModel (FiniteCutReceiving.of_positive hM.nonempty
    stableLift_consistent stableLift_covering fun hn t p hp q hq δ hδ hδα => ?_) hM.nonempty
    stableLift_consistent stableLift_covering
  obtain ⟨p, hp', rfl⟩ := stableLift_eval.mp hp
  obtain ⟨b, hb⟩ : ∃ b : ℕ, δ ≤ ofOrd (α.1 + b) := by
    rcases lt_or_ge δ (ofOrd α.1) with h | h
    · exact ⟨0, h.le.trans (by simp)⟩
    exact (exists_nat_of_mem_band h hδα).imp (by grind)
  obtain ⟨y, hy, s, hs, he, h⟩ := hM.receives_stable hg hn hp' q hq (by grind) b
  refine ⟨y, hy, _, stableLift_eval.mpr ⟨s, hs, rfl⟩, he, fun d => ?_⟩
  obtain ⟨h1, h2⟩ := h _
  by_cases hd : q.label (SemScheme.castCell he d) = ⊤
  · exact (min_eq_right (hb.trans (h2 hd))).trans
      ((congrArg (min · δ) hd).trans (min_top_left _)).symm
  exact congrArg (min · δ) (h1 hd)
end KnightRealization
end VaughtConjecture.Knight
