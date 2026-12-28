module
public import VaughtConjecture.Knight.LeastLift
public import VaughtConjecture.Knight.Directedness
public import VaughtConjecture.Knight.FiniteOffset
public import VaughtConjecture.Knight.ReductModel
public import Mathlib.Order.Filter.Finite
@[expose] public section
/-!
# Stable values and the stable lift

The stable value of a cell is the supremum of the provisional values over all covers of its tuple.
The stable values form a lawful lift by one block, and every model one block higher is the stable
lift of its reduct.
-/
set_option autoImplicit false
namespace VaughtConjecture.Knight
open TypeTower Value ExtOrd StageType Filter Transform SharpWitnessComposition
universe w
noncomputable def LimitStage.nextBlock (α : LimitStage) : LimitStage :=
  ⟨α.1 + Ordinal.omega0, Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0⟩
theorem LimitStage.le_nextBlock (α : LimitStage) : α ≤ α.nextBlock :=
  show α.1 ≤ α.1 + Ordinal.omega0 from le_self_add
theorem offset_lt (α) (k : ℕ) : ofOrd (α + k) < ofOrd (α + Ordinal.omega0) :=
  by simp
/-- Everything above the cap `α + K` is sent to the top. -/
theorem boundedMap_jump {α} (hα : limitPart α = α) (K) :
    BoundedMap K fun x => if x ≤ ofOrd (α + K) then x else ⊤ where
  bot := if_pos bot_le
  mono x y h := by
    grind [le_top]
  comm x k i hk hi := by
    have hf : k ≤ finitePart (α + K) := by rwa [finitePart_add_nat_of_limit]
    have : extVisibilityReplace x k i ≤ ofOrd (α + K) ↔ x ≤ ofOrd (α + K) := by
      refine ⟨fun h => not_lt.mp fun h' => not_lt.mpr h ?_,
        extVisibilityReplace_le_of_le_selfVis hi (selfVis_ofOrd_iff.mpr hf)⟩
      rcases x.cases with rfl | rfl | ⟨a, rfl⟩
      all_goals simp_all [visReplace_gt_of_gt]
    aesop
namespace KnightRealization
variable {α : LimitStage} {M : Type w} {R : KnightRealization α M} {m n : ℕ} {t : Fin n ↪ M}
  {p : S α.1 n}
/-- A labelled extension of a tuple with a given type. -/
structure Cover (R : KnightRealization α M) (t p) where
  ext : R.LabelledExt
  emb : Fin n ↪ Fin ext.arity
  tuple_eq : emb.trans ext.tuple = t
  type_eq : typeMap emb ext.type = some p
namespace Cover
instance : Preorder (R.Cover t p) := Preorder.lift ext
noncomputable def value (C : R.Cover t p) (d : Cell p.scheme.scheme) : ExtOrd :=
  C.ext.type.provisional (mapCell C.type_eq d)
theorem mapCell_eq {C : R.Cover t p} {z : R.LabelledExt} {g}
    (hg : g.trans z.tuple = C.ext.tuple) (h : typeMap g z.type = some C.ext.type)
    {e} (he : e.trans z.tuple = t) (h' : typeMap e z.type = some p)
    (d) : mapCell h' d = mapCell h (mapCell C.type_eq d) := by
  obtain : e = C.emb.trans g := by
    ext i
    refine congrArg _ (z.tuple.injective ((DFunLike.congr_fun he i).trans
      ((DFunLike.congr_fun C.tuple_eq i).symm.trans (DFunLike.congr_fun hg _).symm)))
  grind [mapCell_trans]
theorem value_mono (d) : Monotone fun C : R.Cover t p => C.value d := fun C C' ⟨g, hg, h⟩ => (provisional_le_mapCell α.2 h _).trans_eq
    (congrArg _ (mapCell_eq hg h C'.tuple_eq C'.type_eq d).symm)
theorem value_of_ne_top (C : R.Cover t p) {d} (hd : p.label d ≠ ⊤) :
    C.value d = p.label d := by
  rw [← label_mapCell C.type_eq] at hd ⊢
  exact lift_eq (provisional_spec α.2 _).1 hd
theorem value_of_top (C : R.Cover t p) {d} (hd : p.label d = ⊤) :
    ∃ i ≤ C.ext.type.topGrade, C.value d = ofOrd (α.1 + i) := by
  have h := provisional_spec α.2 C.ext.type
  have hK := h.2.1 (mapCell C.type_eq d)
  obtain ⟨i, hi⟩ := exists_nat_of_mem_band (le_lift h.1 (by grind [label_mapCell]))
    (hK.trans_lt (by simp))
  exact ⟨i, by simp_all, hi⟩
theorem respects (C : R.Cover t p) : RespectsSemantics p.scheme.rows C.value := by
  obtain ⟨y, f, hf, h⟩ := C
  obtain ⟨hr, rfl⟩ : ∃ hr, y.type.restrictFace f hr = p :=
    ⟨visible_of_typeMap_eq_some h, restrictFace_eq_of_typeMap_eq_some h⟩
  exact (provisional_spec α.2 y.type).1.1.restrictFace f hr
end Cover
noncomputable def stableValue (R : KnightRealization α M) (t : Fin n ↪ M) (p : S α.1 n)
    (d : Cell p.scheme.scheme) : ExtOrd :=
  truncExt α.nextBlock.1 (⨆ C : R.Cover t p, C.value d)
section
variable (hc : R.IsExactParentConsistent) (hv : R.IsInitialSegmentCovering)
include hc hv
theorem Cover.exists_ge (C y) :
    ∃ C' : R.Cover t p, C ≤ C' ∧ y ≤ C'.ext := by
  obtain ⟨z, h, hy⟩ := directed_labelledExt hc hv C.ext y
  obtain ⟨g, hg, hg'⟩ := id h
  exact ⟨⟨z, C.emb.trans g, by rw [Function.Embedding.trans_assoc, hg, C.tuple_eq],
    by grind [typeMap_trans, C.type_eq]⟩, h, hy⟩
variable (hp : R.eval t = some p)
include hp
/-- Covers far enough out compute all finite stable values and exceed any bound at the others. -/
theorem eventually_sync (K : ℕ) : Nonempty (R.Cover t p) ∧ IsDirectedOrder (R.Cover t p) ∧
    ∀ᶠ C : R.Cover t p in atTop, ∀ d, (R.stableValue t p d ≠ ⊤ → C.value d = R.stableValue t p d) ∧
      (R.stableValue t p d = ⊤ → ofOrd (α.1 + K) < C.value d) := by
  have h₀ : Nonempty (R.Cover t p) := ⟨⟨⟨n, t, p, hp⟩, .refl _, rfl, typeMap_refl p⟩⟩
  refine ⟨h₀, ⟨fun C C' => C.exists_ge hc hv C'.ext⟩, eventually_all.mpr fun d => ?_⟩
  by_cases hd : p.label d = ⊤
  · rcases lt_or_ge _ (ofOrd α.nextBlock.1) with h | h
    · obtain ⟨j, hj⟩ := exists_nat_of_mem_band
        (((ofOrd_le_ofOrd.mpr le_self_add).trans_eq (h₀.some.value_of_top hd).choose_spec.2.symm).trans
          (le_iSup (fun C : R.Cover t p => C.value d) _)) h
      obtain ⟨C, hC⟩ : ⨆ C : R.Cover t p, C.value d ∈ Set.range fun C : R.Cover t p => C.value d :=
        (Set.range_nonempty _).csSup_mem (((Set.finite_Iic j).image fun i : ℕ =>
          ofOrd (α.1 + i)).subset (by
            rintro _ ⟨C, rfl⟩
            obtain ⟨i, -, hi⟩ := C.value_of_top hd
            have := (le_iSup _ C).trans_eq hj
            simp_all))
      filter_upwards [eventually_ge_atTop C] with C' hC'
      have : R.stableValue t p d = ⨆ C : R.Cover t p, C.value d := truncExt_id_of_lt h
      rw [this]
      exact ⟨fun _ => le_antisymm (le_iSup (fun C : R.Cover t p => C.value d) _)
        (hC.ge.trans (Cover.value_mono d hC')), by simp_all⟩
    obtain ⟨C, hC⟩ := exists_lt_of_lt_ciSup ((offset_lt α.1 K).trans_le h)
    filter_upwards [eventually_ge_atTop C] with C' hC'
    exact ⟨absurd (truncExt_eq_top_of_ge h), fun _ =>
      hC.trans_le (Cover.value_mono d hC')⟩
  have : R.stableValue t p d = p.label d := by
    simp [stableValue, Cover.value_of_ne_top _ hd, ciSup_const]
    exact truncExt_id_of_lt (((p.label_bound d).resolve_right hd).trans_le
      (ofOrd_le_ofOrd.mpr le_self_add))
  exact .of_forall fun C => ⟨fun _ => (C.value_of_ne_top hd).trans this.symm,
    by grind⟩
theorem exists_sync (K : ℕ) (y) : ∃ C : R.Cover t p, y ≤ C.ext ∧
    ∀ d, (R.stableValue t p d ≠ ⊤ → C.value d = R.stableValue t p d) ∧
      (R.stableValue t p d = ⊤ → ofOrd (α.1 + K) < C.value d) := by
  obtain ⟨h₀, h₁, h⟩ := eventually_sync hc hv hp K
  obtain ⟨C, -, hC⟩ := h₀.some.exists_ge hc hv y
  exact ((eventually_ge_atTop C).and h).exists.imp fun C' h => ⟨hC.trans h.1, h.2⟩
theorem stableValue_of_ne_top {d} (hd : p.label d ≠ ⊤) :
    R.stableValue t p d = p.label d := by
  obtain ⟨h₀, -⟩ := eventually_sync hc hv hp 0
  simp [stableValue, Cover.value_of_ne_top _ hd, ciSup_const]
  exact truncExt_id_of_lt (((p.label_bound d).resolve_right hd).trans_le
    (ofOrd_le_ofOrd.mpr le_self_add))
theorem stableValue_mem_lifts : R.stableValue t p ∈ p.lifts := by
  have hk (d) : ∃ k : ℕ, R.stableValue t p d ≠ ⊤ → R.stableValue t p d ≤ ofOrd (α.1 + k) := by
    rcases lt_or_ge _ (ofOrd α.1) with h | h
    · exact ⟨0, fun _ => h.le.trans (ofOrd_le_ofOrd.mpr le_self_add)⟩
    by_cases h' : R.stableValue t p d = ⊤
    · simp_all
    · obtain := exists_nat_of_mem_band h
        ((truncExt_bound α.nextBlock.1 _).resolve_right h')
      grind
  choose k hk using hk
  obtain ⟨B, hB⟩ := (Set.finite_range k).bddAbove
  obtain ⟨C, -, hC⟩ := exists_sync hc hv hp (max n B) ⟨n, t, p, hp⟩
  exact ⟨by
    have := C.respects.map (le_max_left n B) (boundedMap_jump (limitPart_of_succLimit α.2) _)
      (by grind)
    refine (funext fun d => ?_ : _ = R.stableValue t p) ▸ this
    obtain ⟨h₁, h₂⟩ := hC d
    by_cases h : R.stableValue t p d = ⊤
    · grind
    refine (if_pos ?_).trans (h₁ h)
    rw [h₁ h]
    exact (hk d h).trans (ofOrd_le_ofOrd.mpr (by
      gcongr; exact (hB (by simp)).trans (by omega))), fun d => by
    by_cases hd : p.label d = ⊤
    · by_cases R.stableValue t p d = ⊤
      · simp_all
      · obtain ⟨i, -, hi⟩ := C.value_of_top hd
        simp_all
    rw [stableValue_of_ne_top hc hv hp hd]
    exact truncExt_id_of_bound (p.label_bound d)⟩
end
theorem stableValue_mapCell (hc : R.IsExactParentConsistent) (hv : R.IsInitialSegmentCovering)
    {u} {q : S α.1 m} (hq : R.eval u = some q) {f}
    (hf : f.trans u = t) (h : typeMap f q = some p) (d) :
    R.stableValue u q (mapCell h d) = R.stableValue t p d := by
  unfold stableValue
  congr 1
  exact le_antisymm (iSup_le fun C => by
    refine le_iSup_of_le ⟨C.ext, f.trans C.emb, ?_, by grind [typeMap_trans, C.type_eq]⟩ (congrArg _ (mapCell_trans C.type_eq h _ d).symm).le
    rw [Function.Embedding.trans_assoc, C.tuple_eq, hf]) (iSup_le fun C => by
    obtain ⟨C', hC, g, hg, hg'⟩ := C.exists_ge hc hv ⟨m, u, q, hq⟩
    refine (Cover.value_mono d hC).trans (le_iSup_of_le ⟨C'.ext, g, hg, hg'⟩
      (congrArg _ (Cover.mapCell_eq (C := ⟨⟨m, u, q, hq⟩, f, hf, h⟩) hg hg' C'.tuple_eq
        C'.type_eq d)).le))
/-- The type with its stable values as labels. -/
noncomputable def stableType (hc : R.IsExactParentConsistent) (hv : R.IsInitialSegmentCovering)
    (hp : R.eval t = some p) : S α.nextBlock.1 n where
  scheme := p.scheme
  label := R.stableValue t p
  label_bound _ := truncExt_bound ..
  respects := (stableValue_mem_lifts hc hv hp).1
noncomputable def stableLift (hc : R.IsExactParentConsistent) (hv : R.IsInitialSegmentCovering) :
    KnightRealization α.nextBlock M where
  eval t := (R.eval t).pmap (fun _ h => stableType hc hv h) fun _ h => h
section
variable {hc : R.IsExactParentConsistent} {hv : R.IsInitialSegmentCovering}
theorem stableLift_eval {q : S α.nextBlock.1 n} : (stableLift hc hv).eval t = some q ↔
    ∃ (p : S α.1 n) (hp : R.eval t = some p), q = stableType hc hv hp :=
  Option.pmap_eq_some_iff.trans ⟨by grind, fun ⟨p, h, h'⟩ => ⟨p, h, h, h'⟩⟩
theorem typeMap_stableType {u} {q : S α.1 m} (hq : R.eval u = some q)
    {f} (hf : f.trans u = t) (h : typeMap f q = some p) (hp : R.eval t = some p) :
    typeMap f (stableType hc hv hq) = some (stableType hc hv hp) := by
  obtain ⟨hr, rfl⟩ : ∃ hr, q.restrictFace f hr = p :=
    ⟨visible_of_typeMap_eq_some h, restrictFace_eq_of_typeMap_eq_some h⟩
  rw [typeMap_eq_some f (stableType hc hv hq) hr]
  exact congrArg some (StageType.ext rfl (heq_of_eq (funext
    (stableValue_mapCell hc hv hq hf h))))
theorem stableLift_consistent : (stableLift hc hv).IsExactParentConsistent := by
  intro m n t q f hq
  obtain ⟨p, hp, rfl⟩ := stableLift_eval.mp hq
  have h := hc t p f hp
  rw [knightTower_pull] at h ⊢
  rcases h' : typeMap f p with _ | p'
  · refine (Option.pmap_eq_none_iff.mpr (h.trans h')).trans (typeMap_eq_none _ _ fun hr => ?_).symm
    exact absurd h' (typeMap_eq_some f p hr ▸ Option.some_ne_none _)
  rw [typeMap_stableType hp rfl h' (h.trans h')]
  exact stableLift_eval.mpr (by grind)
theorem stableLift_covering : (stableLift hc hv).IsInitialSegmentCovering := fun _ t => by
  obtain ⟨k, s, hs, h⟩ := hv t
  exact ⟨k, s, hs, Option.isSome_pmap.trans h⟩
theorem stableLift_reduct : (stableLift hc hv).reduct α.le_nextBlock = R := by
  refine Realization.ext fun {n} t => ?_
  rw [Realization.reduct_eval]
  rcases h : R.eval t with _ | p
  · grind [stableLift]
  rw [stableLift_eval.mpr (by aesop)]
  exact congrArg some (StageType.ext rfl (heq_of_eq (funext
    (stableValue_mem_lifts hc hv h).2)))
end
theorem IsModel.exists_dominating (hM : R.IsModel) (x : R.LabelledExt) (k)
    (γ : ℕ → Ordinal.{0}) (hγ : ∀ m, γ m < α.1) :
    ∃ y, x ≤ y ∧ k < y.arity ∧ ∃ c : Cell y.type.scheme.scheme,
      y.type.scheme.scheme.scope c = Finset.univ ∧ y.type.scheme.scheme.grade c = y.arity ∧
        ofOrd (γ y.arity) < y.type.label c := by
  have := hM.infinite_carrier
  obtain ⟨y, hxy, g, -⟩ :=
    hM.exists_labelledExt_le x (Fin.valEmbedding.trans (Infinite.natEmbedding M))
  obtain ⟨z, hz, q, ⟨c, hgr, hc⟩, hq, hzq⟩ :=
    hM.highGradeDominance y.tuple y.type y.eval_eq _ (hγ _)
  exact ⟨⟨_, _, q, hzq⟩, hxy.trans ⟨Fin.castSuccEmb, by simp, hq⟩,
    Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_embedding g), c, Finset.eq_univ_of_card _
      ((Finset.card_le_univ _).antisymm (by
        simpa [hgr] using q.scheme.scheme.grade_le_card_scope c)), hgr, hc⟩
section Expansion
noncomputable abbrev low (N : KnightRealization α.nextBlock M) : KnightRealization α M := N.reduct α.le_nextBlock
noncomputable abbrev lowType (q : S α.nextBlock.1 n) : S α.1 n := reduceType α.2 α.le_nextBlock q
variable {N : KnightRealization α.nextBlock M} (hN : N.IsModel)
include hN
theorem IsModel.exists_topGrade_gt (x : N.LabelledExt) (k) :
    ∃ y, x ≤ y ∧ k < (lowType y.type).topGrade := by
  obtain ⟨y, hxy, hk, c, -, hgr, hc⟩ := hN.exists_dominating x k _
    fun _ => lt_add_of_pos_right _ Ordinal.omega0_pos
  exact ⟨y, hxy, (hk.trans_eq hgr.symm).trans_le (le_csSup (topGrades_bddAbove _)
    (grade_mem_topGrades (truncExt_eq_top_of_ge hc.le)))⟩
theorem label_eq_stableValue {q : S α.nextBlock.1 n} (hq : N.eval t = some q)
    (d : Cell q.scheme.scheme) :
    N.low.stableValue t (lowType q) d = q.label d := by
  have hc := hN.consistent_reduct α.le_nextBlock
  have hv := hN.covering_reduct α.le_nextBlock
  have hl {k : ℕ} (y : S α.nextBlock.1 k) : y.label ∈ (lowType y).lifts :=
    ⟨y.respects, by aesop⟩
  have hle : ⨆ C : N.low.Cover t (lowType q), C.value d ≤
      q.label d := by
    refine iSup_le ?_
    rintro ⟨⟨k, u, y, hy⟩, f, hf, h⟩
    obtain ⟨y, hy', rfl⟩ := eval_reduct_eq_some _ hy
    have h' : typeMap f y = some q := by
      rw [← hq, ← hf]
      exact (hN.consistent u y f hy').symm
    exact (sInf_le (hl y) _).trans_eq (label_mapCell h' d)
  have key (y : N.LabelledExt) (hy : ⟨n, t, q, hq⟩ ≤ y) (e : Cell y.type.scheme.scheme)
      (he : ofOrd α.1 ≤ y.type.label e)
      (he' : y.type.label e < ofOrd (α.1 + (lowType y.type).topGrade)) :
      min (q.label d) (ofOrd (α.1 + (lowType y.type).topGrade)) ≤
        ⨆ C : N.low.Cover t (lowType q), C.value d := by
    obtain ⟨f, hf, h⟩ := hy
    refine le_iSup_of_le ⟨⟨_, _, _, congrArg (Option.map _) y.eval_eq⟩, f, hf, ?_⟩ (le_of_eq ?_)
    · exact (typeMap_reduceType_comm α.2 _ f y.type).trans (congrArg (Option.map _) h)
    · rw [← label_mapCell h d]
      exact (provisional_spec α.2 _).2.2 _ (hl _) e (truncExt_eq_top_of_ge he) he' _
  by_cases hd : ofOrd α.1 ≤ q.label d
  · rcases q.label_bound d with hd' | hd'
    · obtain ⟨i, hi⟩ := exists_nat_of_mem_band hd hd'
      obtain ⟨y, hy, hK⟩ := hN.exists_topGrade_gt _ i
      have hlt : q.label d < ofOrd (α.1 + (lowType y.type).topGrade) := by
        rw [hi]; exact ofOrd_lt_ofOrd.mpr (by gcongr)
      obtain ⟨f, hf, h⟩ := id hy
      have := key y hy (mapCell h d) (by rwa [label_mapCell]) (by rwa [label_mapCell])
      rw [min_eq_left hlt.le] at this
      rw [← hle.antisymm this] at hd' ⊢
      exact truncExt_id_of_lt hd'
    · rw [hd']
      refine truncExt_eq_top_of_ge (not_lt.mp fun hlt => ?_)
      obtain ⟨z, hz, q₁, ⟨e, he, he'⟩, hq₁, hzq⟩ := hN.uniformity t q hq α.1 (.inr α.2)
        (lt_add_of_pos_right _ Ordinal.omega0_pos)
      obtain ⟨i, hi⟩ := exists_nat_of_mem_band he he'
      have hge (k : ℕ) : ofOrd (α.1 + k) ≤ ⨆ C : N.low.Cover t
          (lowType q), C.value d := by
        obtain ⟨y, hy, hK⟩ := hN.exists_topGrade_gt _ (max i k)
        obtain ⟨f, hf, h⟩ := id hy
        have := key y (LabelledExt.instPreorder.le_trans _ ⟨_, _, q₁, hzq⟩ _
          ⟨Fin.castSuccEmb, by simp, hq₁⟩ hy)
          (mapCell h e) (by rwa [label_mapCell]) (by
            rw [label_mapCell, hi]
            exact ofOrd_lt_ofOrd.mpr (by gcongr; omega))
        rw [hd', min_top_left] at this
        exact (ofOrd_le_ofOrd.mpr (by gcongr; omega)).trans this
      obtain ⟨j, hj⟩ := exists_nat_of_mem_band (by grind) hlt
      have := hge (j + 1)
      simp [hj, -Nat.cast_add] at this
  · have hd := not_le.mp hd
    have h := truncExt_id_of_lt hd
    exact (stableValue_of_ne_top hc hv (by aesop) (h.trans_ne hd.ne_top)).trans h
theorem eq_stableLift : N = stableLift (hN.consistent_reduct α.le_nextBlock)
    (hN.covering_reduct α.le_nextBlock) := by
  refine Realization.ext fun {n} t => ?_
  rcases h : N.eval t with _ | q
  · exact (Option.pmap_eq_none_iff.mpr (congrArg (Option.map _) h)).symm
  · refine (stableLift_eval.mpr ⟨_, congrArg (Option.map _) h, ?_⟩).symm
    exact StageType.ext rfl (heq_of_eq (funext fun d => (label_eq_stableValue hN h d).symm))
end Expansion
theorem eq_of_reduct_eq {N N' : KnightRealization α.nextBlock M} (hN : N.IsModel)
    (hN' : N'.IsModel) (h : N.low = N'.low) : N = N' := by
  rw [eq_stableLift hN, eq_stableLift hN']
  simp only [h]
end KnightRealization
end VaughtConjecture.Knight
