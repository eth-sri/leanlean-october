module

public import VaughtConjecture.Knight.StableValue

@[expose] public section

namespace VaughtConjecture.Knight.KnightRealization

open TypeTower Value ExtOrd StageType Filter

universe w
variable {α : LimitStage} {M : Type w} {R : KnightRealization α M}

abbrev RootedCover (x : R.LabelledExt) := {y : R.LabelledExt // x ≤ y}

namespace RootedCover

variable {x : R.LabelledExt}

instance : Nonempty (RootedCover x) := ⟨⟨x, le_rfl⟩⟩

theorem isDirectedOrder (hcons : R.IsExactParentConsistent) (hcov : R.IsInitialSegmentCovering)
    (x : R.LabelledExt) : IsDirectedOrder (RootedCover x) :=
  ⟨fun y z => let ⟨w, hyw, hzw⟩ := directed_labelledExt hcons hcov y.1 z.1; ⟨⟨w, y.2.trans hyw⟩, hyw, hzw⟩⟩

noncomputable def emb (y : RootedCover x) : Fin x.arity ↪ Fin y.1.arity := y.2.choose
theorem emb_trans (y : RootedCover x) : (emb y).trans y.1.tuple = x.tuple := y.2.choose_spec.1
theorem emb_typeMap (y : RootedCover x) : typeMap (emb y) y.1.type = some x.type := y.2.choose_spec.2

noncomputable def cell (y : RootedCover x) (Xi : Cell x.type.scheme.scheme) : Cell y.1.type.scheme.scheme :=
  mapCell (emb_typeMap y) Xi

theorem cell_eq (y : RootedCover x) {f : Fin x.arity ↪ Fin y.1.arity}
    (hf : typeMap f y.1.type = some x.type) (hft : f.trans y.1.tuple = x.tuple)
    (Xi : Cell x.type.scheme.scheme) : cell y Xi = mapCell hf Xi := by
  have h (g : Fin x.arity ↪ Fin y.1.arity) (hg : typeMap g y.1.type = some x.type) :
      g = f → mapCell hg Xi = mapCell hf Xi := by rintro rfl; rfl
  exact h (emb y) (emb_typeMap y) (LabelledExt.emb_unique (emb_trans y) hft)

theorem label_cell (y : RootedCover x) (Xi : Cell x.type.scheme.scheme) :
    y.1.type.label (cell y Xi) = x.type.label Xi := label_mapCell (emb_typeMap y) Xi

noncomputable def value (y : RootedCover x) (Xi : Cell x.type.scheme.scheme) : ExtOrd :=
  y.1.type.someProvisionalValue (cell y Xi)

private theorem value_mono (Xi : Cell x.type.scheme.scheme) :
    Monotone fun y : RootedCover x => value y Xi := by
  intro y z ⟨g, hgt, hg⟩
  have hpz : typeMap ((emb y).trans g) z.1.type = some x.type := by
    rw [← typeMap_trans (emb y) g z.1.type y.1.type hg]; exact emb_typeMap y
  have hct : cell z Xi = mapCell hg (cell y Xi) :=
    (cell_eq z hpz (by rw [Function.Embedding.trans_assoc, hgt, emb_trans]) Xi).trans
      (mapCell_trans hg (emb_typeMap y) hpz Xi)
  change y.1.type.someProvisionalValue (cell y Xi) ≤ z.1.type.someProvisionalValue (cell z Xi)
  rw [hct]; exact provisional_le_mapCell_of_least α.2 hg (cell y Xi)

section Top
variable (Xi : Cell x.type.scheme.scheme) (htop : x.type.label Xi = ⊤)

include htop in
theorem exists_offset (y : RootedCover x) : ∃ j : ℕ, value y Xi = ofOrd (α.1 + j) :=
  someProvisionalValue_top_form (by rw [label_cell]; exact htop)

noncomputable def offset (y : RootedCover x) : ℕ := (exists_offset Xi htop y).choose

theorem value_eq_offset (y : RootedCover x) : value y Xi = ofOrd (α.1 + offset Xi htop y) :=
  (exists_offset Xi htop y).choose_spec

theorem offset_le_of_value_le {y : RootedCover x} {K : ℕ}
    (h : value y Xi ≤ ofOrd (α.1 + K)) : offset Xi htop y ≤ K :=
  Nat.cast_le.mp (le_of_add_le_add_left (ofOrd_le_ofOrd.mp (value_eq_offset Xi htop y ▸ h)))

theorem offset_mono : Monotone (offset Xi htop) := fun y z h =>
  offset_le_of_value_le Xi htop ((value_mono Xi h).trans_eq (value_eq_offset Xi htop z))

variable (hcons : R.IsExactParentConsistent) (hcov : R.IsInitialSegmentCovering)

include hcons hcov in
private theorem stabilizesTo_of_eventually {k : ℕ} (h : ∀ᶠ y in atTop, offset Xi htop y = k) :
    R.StabilizesTo x.tuple x.type Xi (ofOrd (α.1 + k)) := by
  have := isDirectedOrder hcons hcov x
  rw [stabilizesTo_iff_isDominating hcons hcov x Xi]; intro a
  obtain ⟨i, hi⟩ := eventually_atTop.mp h
  obtain ⟨w, haw, hiw⟩ := directed_labelledExt hcons hcov a i.1
  let w' : RootedCover x := ⟨w, i.2.trans hiw⟩
  have hw : value w' Xi = ofOrd (α.1 + k) := by rw [value_eq_offset Xi htop w', hi w' hiw]
  exact ⟨w, ⟨emb w', emb_trans w', emb_typeMap w', hw ▸ isProvisionalValue_someProvisionalValue _ _⟩, haw⟩

include hcons hcov in
theorem exists_stabilizesTo_of_bddAbove (hb : BddAbove (Set.range (offset Xi htop))) :
    ∃ i : RootedCover x, R.StabilizesTo x.tuple x.type Xi (ofOrd (α.1 + offset Xi htop i)) := by
  have := isDirectedOrder hcons hcov x
  obtain ⟨i, hi⟩ := DirectedNat.eventually_eq_of_bddAbove (offset_mono Xi htop) hb
  exact ⟨i, stabilizesTo_of_eventually Xi htop hcons hcov hi⟩

include hcons hcov in
theorem stableValue_dichotomy :
    (∃ k : ℕ, (∀ᶠ y in atTop, offset Xi htop y = k) ∧
      R.stableValue x.tuple x.type Xi = ofOrd (α.1 + k)) ∨
    (Tendsto (offset Xi htop) atTop atTop ∧ R.stableValue x.tuple x.type Xi = ⊤) := by
  have := isDirectedOrder hcons hcov x
  rcases DirectedNat.eventually_constant_or_tendsto (offset_mono Xi htop) with ⟨k, hk⟩ | ht
  · exact Or.inl ⟨k, hk, stableValue_of_stabilizesTo hcons hcov x.eval_eq
      (ofOrd_lt_ofOrd.mpr ((add_lt_add_iff_left _).mpr (Ordinal.natCast_lt_omega0 k)))
      (stabilizesTo_of_eventually Xi htop hcons hcov hk)⟩
  · refine Or.inr ⟨ht, ?_⟩
    rcases R.hasStableValue_stableValue x.tuple x.type Xi with ⟨-, hs⟩ | ⟨heq, -⟩
    · exfalso
      obtain ⟨m, u, g, f, q, hpq, hu, -, hfu, hval⟩ := hs x.tuple
      let y : RootedCover x := ⟨⟨m, u, q, hu⟩, f, hfu, hpq⟩
      have hδ : R.stableValue x.tuple x.type Xi = ofOrd (α.1 + offset Xi htop y) := by
        rw [← value_eq_offset Xi htop y, isProvisionalValue_iff.mp hval]
        exact congrArg _ (cell_eq y hpq hfu Xi).symm
      obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp ht (offset Xi htop y + 1)
      obtain ⟨m', u', g', f', q', hpq', hu', hgu', hfu', hval'⟩ := hs i.1.tuple
      let z : RootedCover x := ⟨⟨m', u', q', hu'⟩, f', hfu', hpq'⟩
      have hiz : i ≤ z := ⟨g', hgu', by have hc := hcons u' q' g' hu'; rw [hgu', i.1.eval_eq] at hc; exact hc.symm⟩
      have hz : offset Xi htop z = offset Xi htop y :=
        Nat.cast_injective (add_left_cancel (ofOrd_inj.mp ((value_eq_offset Xi htop z).symm.trans
          (by rw [← hδ, isProvisionalValue_iff.mp hval']; exact congrArg _ (cell_eq z hpq' hfu' Xi)))))
      have := hi z hiz; omega
    · exact heq

end Top

theorem eventually_syncValues (hcons : R.IsExactParentConsistent)
    (hcov : R.IsInitialSegmentCovering) (x : R.LabelledExt) (K : ℕ) :
    ∀ᶠ y : RootedCover x in atTop, ∀ Xi : Cell x.type.scheme.scheme,
      (R.stableValue x.tuple x.type Xi ≠ ⊤ → value y Xi = R.stableValue x.tuple x.type Xi) ∧
      (x.type.label Xi = ⊤ → R.stableValue x.tuple x.type Xi = ⊤ → ofOrd (α.1 + K) < value y Xi) := by
  have := isDirectedOrder hcons hcov x
  refine eventually_all.mpr fun Xi => ?_
  by_cases htop : x.type.label Xi = ⊤
  · rcases stableValue_dichotomy Xi htop hcons hcov with ⟨k, hk, hval⟩ | ⟨ht, hsv⟩
    · exact hk.mono fun y hy => ⟨fun _ => by rw [value_eq_offset Xi htop y, hy, hval],
        fun _ hsv => absurd (hval.symm.trans hsv) (ofOrd_ne_top _)⟩
    · exact (ht.eventually (eventually_gt_atTop K)).mono fun y hy =>
        ⟨fun hne => absurd hsv hne, fun _ _ => by
          rw [value_eq_offset Xi htop y, ofOrd_lt_ofOrd]; exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr hy)⟩
  · exact Eventually.of_forall fun y => ⟨fun _ => by
      rw [stableValue_of_ne_top hcons hcov x.eval_eq htop]
      change y.1.type.someProvisionalValue (cell y Xi) = x.type.label Xi
      rw [someProvisionalValue_of_ne_top (by rw [label_cell]; exact htop), label_cell], fun h => absurd h htop⟩

end RootedCover
end VaughtConjecture.Knight.KnightRealization
