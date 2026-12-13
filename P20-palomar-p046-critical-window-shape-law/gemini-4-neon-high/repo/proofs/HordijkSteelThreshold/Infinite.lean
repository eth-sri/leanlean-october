module

public import proofs.HordijkSteelThreshold.Peierls

@[expose] public section

namespace HordijkSteelThreshold
open Classical MeasureTheory ProbabilityTheory unitInterval
open RAF RAF.Polymer RAF.Concrete
open scoped ENNReal

/-! ### Cutoff food count and near-full pool size -/

theorem binaryFood_card_le_cutoff (n L : ℕ) : (binaryFood n L).card ≤ Fintype.card (Molecule L) := by
  let f : ↥(binaryFood n L) → Molecule L := fun x =>
    ⟨⟨x.val.1.val, by have h := (Finset.mem_filter.mp x.property).2; unfold molLength at h; omega⟩, x.val.2⟩
  simpa using Fintype.card_le_of_injective f fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ⟨⟨⟨_, _⟩, _⟩, _⟩ h => by cases h; rfl

def nearFullPoolSize (n m : ℕ) : ℕ := (m - 1) * (Fintype.card (Molecule n) / m)

/-! ### Infinite split environment, reversible generation, and target trials -/

abbrev InfiniteSplitEnvironment := List Bool → Nat → Prop

inductive InfiniteReversibleGenerated (L : ℕ) (field : InfiniteSplitEnvironment) : List Bool → Prop
  | food {w} (hne : w ≠ []) (hL : w.length ≤ L) : InfiniteReversibleGenerated L field w
  | ligate {u v} (hu : InfiniteReversibleGenerated L field u) (hv : InfiniteReversibleGenerated L field v)
      (ho : field (u ++ v) u.length) : InfiniteReversibleGenerated L field (u ++ v)
  | left {u v} (hu : u ≠ []) (hv : v ≠ []) (hp : InfiniteReversibleGenerated L field (u ++ v))
      (ho : field (u ++ v) u.length) : InfiniteReversibleGenerated L field u
  | right {u v} (hu : u ≠ []) (hv : v ≠ []) (hp : InfiniteReversibleGenerated L field (u ++ v))
      (ho : field (u ++ v) u.length) : InfiniteReversibleGenerated L field v

noncomputable def restrictedSplitReactions (N : ℕ) (field : InfiniteSplitEnvironment) : Finset (Reaction N) :=
  Finset.univ.filter fun r => field (moleculeWord (reactionProduct r)) (reactionLeftLength r)

def FiniteReversibleGenerated (N L : ℕ) (field : InfiniteSplitEnvironment) (w : List Bool) : Prop :=
  ∃ x ∈ temporaryReactionClosure L (restrictedSplitReactions N field), moleculeWord x = w

theorem source_append_split {N : ℕ} {field : InfiniteSplitEnvironment} {u v : List Bool}
    (hu : 0 < u.length) (hv : 0 < v.length) (hN : (u ++ v).length ≤ N) (ho : field (u ++ v) u.length) :
    ∃ r ∈ restrictedSplitReactions N field, moleculeWord (reactionLeft r) = u ∧
      moleculeWord (reactionRight r) = v ∧ moleculeWord (reactionProduct r) = u ++ v :=
  let x := sourceWordMolecule (u ++ v) (by simp; omega) hN
  ⟨sourceSplitReaction x u.length hu (by simp [x]; omega),
    mem_uf (by simpa [x] using ho),
    by simp [moleculeWord_reactionLeft, x], by simp [moleculeWord_reactionRight, x], by simp [x]⟩

theorem frg_food {N L : ℕ} {field : InfiniteSplitEnvironment} {w : List Bool}
    (hn : w ≠ []) (hL : w.length ≤ L) (hN : w.length ≤ N) : FiniteReversibleGenerated N L field w :=
  ⟨sourceWordMolecule w (List.length_pos_iff.mpr hn) hN, temporaryReactionClosure_food _ _ (by simpa using hL), sourceWordMolecule_word _ _ _⟩

theorem frg_ligate {N L : ℕ} {field : InfiniteSplitEnvironment} {u v : List Bool}
    (hu : FiniteReversibleGenerated N L field u) (hv : FiniteReversibleGenerated N L field v)
    (ho : field (u ++ v) u.length) (hN : (u ++ v).length ≤ N) : FiniteReversibleGenerated N L field (u ++ v) := by
  obtain ⟨x, hx, hxu⟩ := hu; obtain ⟨y, hy, hyv⟩ := hv
  obtain ⟨r, hrm, hl, hr, hp⟩ := source_append_split (List.length_pos_iff.mpr (hxu ▸ moleculeWord_nonempty x))
    (List.length_pos_iff.mpr (hyv ▸ moleculeWord_nonempty y)) hN ho
  exact ⟨reactionProduct r, temporaryReactionClosure_ligation _ r hrm
    (moleculeWord_injective (hl.trans hxu.symm) ▸ hx) (moleculeWord_injective (hr.trans hyv.symm) ▸ hy), hp⟩

theorem frg_cleave {N L : ℕ} {field : InfiniteSplitEnvironment} {u v : List Bool}
    (hu : u ≠ []) (hv : v ≠ []) (hp : FiniteReversibleGenerated N L field (u ++ v))
    (ho : field (u ++ v) u.length) : FiniteReversibleGenerated N L field u ∧ FiniteReversibleGenerated N L field v := by
  obtain ⟨x, hx, hxp⟩ := hp
  obtain ⟨r, hrm, hl, hr, hpr⟩ := source_append_split (List.length_pos_iff.mpr hu)
    (List.length_pos_iff.mpr hv) (hxp ▸ moleculeWord_cap x) ho
  have hc := temporaryReactionClosure_cleavage _ r hrm (moleculeWord_injective (hpr.trans hxp.symm) ▸ hx)
  exact ⟨⟨_, hc.1, hl⟩, ⟨_, hc.2, hr⟩⟩

theorem finiteReversibleGenerated_length_le {N L : ℕ} {field : InfiniteSplitEnvironment} {w : List Bool}
    (h : FiniteReversibleGenerated N L field w) : w.length ≤ N :=
  let ⟨x, _, he⟩ := h; he ▸ moleculeWord_cap x

theorem finiteReversibleGenerated_mono_cap {N M L : ℕ} {field : InfiniteSplitEnvironment} {w : List Bool}
    (hNM : N ≤ M) (h : FiniteReversibleGenerated N L field w) : FiniteReversibleGenerated M L field w := by
  obtain ⟨x, hx, rfl⟩ := h
  refine temporaryReactionClosure_induction (restrictedSplitReactions N field)
    (fun y => FiniteReversibleGenerated M L field (moleculeWord y))
    (fun y hy => frg_food (moleculeWord_nonempty y) (by rwa [moleculeWord_length]) ((moleculeWord_cap y).trans hNM))
    (fun r hr hl hh => ?_) (fun r hr hp => ?_) x hx
  · have ho := (Finset.mem_filter.mp hr).2; rw [← reaction_words_append r] at ho ⊢
    exact frg_ligate hl hh (by simpa only [moleculeWord_length, molLength_reactionLeft] using ho)
      (by rw [reaction_words_append]; exact (moleculeWord_cap _).trans hNM)
  · have ho := (Finset.mem_filter.mp hr).2; rw [← reaction_words_append r] at ho hp
    exact frg_cleave (moleculeWord_nonempty _) (moleculeWord_nonempty _) hp
      (by simpa only [moleculeWord_length, molLength_reactionLeft] using ho)

theorem finiteReversibleGenerated_to_infinite {N L : ℕ} {field : InfiniteSplitEnvironment} {w : List Bool}
    (h : FiniteReversibleGenerated N L field w) : InfiniteReversibleGenerated L field w := by
  obtain ⟨x, hx, rfl⟩ := h
  refine temporaryReactionClosure_induction (restrictedSplitReactions N field)
    (fun y => InfiniteReversibleGenerated L field (moleculeWord y))
    (fun y hy => .food (moleculeWord_nonempty y) (by rwa [moleculeWord_length]))
    (fun r hr hl hh => ?_) (fun r hr hp => ?_) x hx
  · have ho := (Finset.mem_filter.mp hr).2; rw [← reaction_words_append r] at ho ⊢
    exact .ligate hl hh (by simpa only [moleculeWord_length, molLength_reactionLeft] using ho)
  · have ho := (Finset.mem_filter.mp hr).2; rw [← reaction_words_append r] at ho hp
    have hf : field (moleculeWord (reactionLeft r) ++ moleculeWord (reactionRight r)) (moleculeWord (reactionLeft r)).length := by
      simpa only [moleculeWord_length, molLength_reactionLeft] using ho
    exact ⟨.left (moleculeWord_nonempty _) (moleculeWord_nonempty _) hp hf,
      .right (moleculeWord_nonempty _) (moleculeWord_nonempty _) hp hf⟩

theorem escape_has_bounded_record {L B : ℕ} (hLB : L ≤ B) {field : InfiniteSplitEnvironment}
    (h : ∃ w, B < w.length ∧ InfiniteReversibleGenerated L field w) :
    ∃ v, B < v.length ∧ v.length ≤ 2 * B ∧ FiniteReversibleGenerated v.length L field v := by
  have hgen {w} (hg : InfiniteReversibleGenerated L field w) :
      FiniteReversibleGenerated B L field w ∨
        ∃ v, B < v.length ∧ v.length ≤ 2 * B ∧ FiniteReversibleGenerated v.length L field v := by
    induction hg with
    | food hn hL => exact Or.inl (frg_food hn hL (hL.trans hLB))
    | @ligate u v _ _ ho ihu ihv =>
      rcases ihu with hu | he; swap; exact Or.inr he
      rcases ihv with hv | he; swap; exact Or.inr he
      by_cases hlen : (u ++ v).length ≤ B
      · exact Or.inl (frg_ligate hu hv ho hlen)
      · have := finiteReversibleGenerated_length_le hu; have := finiteReversibleGenerated_length_le hv
        exact Or.inr ⟨u ++ v, by omega, by simp; omega, frg_ligate
          (finiteReversibleGenerated_mono_cap (by omega) hu)
          (finiteReversibleGenerated_mono_cap (by omega) hv) ho le_rfl⟩
    | left hu hv _ ho ih => exact ih.elim (fun h => Or.inl (frg_cleave hu hv h ho).1) Or.inr
    | right hu hv _ ho ih => exact ih.elim (fun h => Or.inl (frg_cleave hu hv h ho).2) Or.inr
  obtain ⟨w, hw, hg⟩ := h
  exact (hgen hg).resolve_left fun hf => by have := finiteReversibleGenerated_length_le hf; omega

/-! ### Measurability, infinite static law, survival, and sprinkling monotonicity -/

noncomputable def literalSplitCoordinate {N : ℕ} (r : Reaction N) : List Bool × ℕ :=
  (moleculeWord (reactionProduct r), reactionLeftLength r)

theorem literalSplitCoordinate_injective (N : ℕ) : Function.Injective (@literalSplitCoordinate N) := by
  rintro ⟨kr, cr, sr⟩ ⟨ks, cs, ss⟩ he
  have hp := moleculeWord_injective (congrArg Prod.fst he); cases hp
  exact congrArg (Sigma.mk kr) (Prod.ext rfl (Fin.ext (by have := congrArg Prod.snd he; simp [literalSplitCoordinate, reactionLeftLength] at this; omega)))

def currySplitField (ω : (List Bool × ℕ) → Prop) : InfiniteSplitEnvironment := fun w k => ω (w, k)

theorem measurable_currySplitField : Measurable currySplitField :=
  Measurable.of_eval fun w => Measurable.of_eval fun k => measurable_pi_apply (w, k)

noncomputable def infiniteSplitPi (a : I) : Measure ((List Bool × ℕ) → Prop) :=
  Measure.infinitePi (fun _ => ambientCoordLaw a)

noncomputable def infiniteStaticMeasure (a : I) : Measure InfiniteSplitEnvironment :=
  (infiniteSplitPi a).map currySplitField

noncomputable instance infiniteSplitPi_probability (a : I) : IsProbabilityMeasure (infiniteSplitPi a) := by
  unfold infiniteSplitPi; infer_instance

noncomputable instance infiniteStaticMeasure_probability (a : I) : IsProbabilityMeasure (infiniteStaticMeasure a) :=
  (Measure.isProbabilityMeasure_map_iff measurable_currySplitField.aemeasurable).2 inferInstance

theorem infiniteSplitPi_pullback {J : Type*} [Fintype J] (f : J → List Bool × ℕ) (hf : Function.Injective f)
    (a : I) (E : Set (J → Prop)) :
    (Measure.pi fun _ : J => ambientCoordLaw a) E = infiniteSplitPi a {ω | (fun j => ω (f j)) ∈ E} := by
  have hmap : (infiniteSplitPi a).map (fun ω j => ω (f j)) = Measure.pi fun _ : J => ambientCoordLaw a := by
    rw [infiniteSplitPi, ((iIndepFun_infinitePi fun _ => measurable_id).precomp hf).map_fun_eq_pi_map
      fun j => (measurable_pi_apply (f j)).aemeasurable]
    simp only [Measure.infinitePi_map_eval]
  rw [← hmap, Measure.map_apply (Measurable.of_eval fun _ => measurable_pi_apply _) (Set.toFinite _).measurableSet]; rfl

def ReversibleUnbounded (L : ℕ) (field : InfiniteSplitEnvironment) : Prop :=
  ∀ K : ℕ, ∃ w, K < w.length ∧ InfiniteReversibleGenerated L field w

noncomputable def staticSurvival (a : I) : ENNReal :=
  infiniteStaticMeasure a {field | ReversibleUnbounded 2 field}

/-! ### Sprinkling and product monotonicity -/

theorem ambientCoordLaw_ext {μ : Measure Prop} [IsProbabilityMeasure μ] {q : I}
    (hf : μ {False} = ambientCoordLaw q {False}) : μ = ambientCoordLaw q := by
  refine Measure.ext_of_singleton fun P => ?_
  by_cases h : P
  · rw [propext (iff_true_intro h), show ({True} : Set Prop) = {False}ᶜ by ext; simp,
      measure_compl (MeasurableSet.singleton _) (measure_ne_top _ _),
      measure_compl (MeasurableSet.singleton _) (measure_ne_top _ _), measure_univ, measure_univ, hf]
  · rw [propext (iff_false_intro h)]; exact hf

theorem product_increasing_mono {J : Type*} [Fintype J] (a c : J → I) (hac : ∀ j, a j ≤ c j)
    (E : (J → Prop) → Prop) (hE : Monotone E) :
    (Measure.pi fun j => ambientCoordLaw (a j)) {ω | E ω} ≤
      (Measure.pi fun j => ambientCoordLaw (c j)) {ω | E ω} := by
  let b j : I := ⟨((c j : ℝ) - a j) / (1 - (a j : ℝ)),
    div_nonneg (sub_nonneg.mpr (hac j)) (sub_nonneg.mpr (a j).2.2),
    (lt_or_eq_of_le (a j).2.2).elim (fun h => (div_le_one (by linarith)).mpr (by linarith [(c j).2.2])) (fun h => by simp [h])⟩
  have hb j : σ (σ (a j) * σ (b j)) = c j := Subtype.ext <| by
    change 1 - (1 - (a j : ℝ)) * (1 - ((c j : ℝ) - a j) / (1 - (a j : ℝ))) = _
    rcases lt_or_eq_of_le (a j).2.2 with h | h
    · have : 1 - (a j : ℝ) ≠ 0 := by linarith
      field_simp; ring
    · have : (a j : ℝ) ≤ c j := hac j; have := (c j).2.2; simp [h]; linarith
  let μ j : Measure (Prop × Prop) := (ambientCoordLaw (a j)).prod (ambientCoordLaw (b j))
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => by dsimp [μ]; infer_instance
  have hleft : (Measure.pi μ).map (fun ω j => (ω j).1) = Measure.pi fun j => ambientCoordLaw (a j) := by
    rw [Measure.pi_map_pi (μ := μ) (f := fun _ (z : Prop × Prop) => z.1) fun _ => measurable_fst.aemeasurable]; simp [μ]
  have hunion : (Measure.pi μ).map (fun ω j => (ω j).1 ∨ (ω j).2) = Measure.pi fun j => ambientCoordLaw (c j) := by
    rw [Measure.pi_map_pi (μ := μ) (f := fun _ (z : Prop × Prop) => z.1 ∨ z.2) fun _ => (measurable_of_finite _).aemeasurable]
    congr 1; funext j
    have : IsProbabilityMeasure ((μ j).map fun p : Prop × Prop => p.1 ∨ p.2) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance
    refine ambientCoordLaw_ext ?_
    rw [map_apply_fin,
      show (fun p : Prop × Prop => p.1 ∨ p.2) ⁻¹' {False} = ({False} : Set Prop) ×ˢ {False} by ext; simp [Prod.ext_iff],
      Measure.prod_prod]
    simp [ambientCoordLaw, ← hb j, ← ENNReal.coe_mul]; rfl
  rw [← hleft, ← hunion, map_apply_fin, map_apply_fin]
  exact measure_mono fun _ hω => hE (fun _ h => Or.inl h) hω

theorem product_decreasing_mono {J : Type*} [Fintype J] (a c : J → I) (hac : ∀ j, a j ≤ c j)
    (E : (J → Prop) → Prop) (hE : Antitone E) :
    (Measure.pi fun j => ambientCoordLaw (c j)) {ω | E ω} ≤
      (Measure.pi fun j => ambientCoordLaw (a j)) {ω | E ω} := by
  have hc (q : J → I) : (Measure.pi fun j => ambientCoordLaw (q j)) {ω | E ω} =
      1 - (Measure.pi fun j => ambientCoordLaw (q j)) {ω | ¬ E ω} := by
    rw [show {ω | E ω} = {ω | ¬ E ω}ᶜ by ext; simp,
      measure_compl (Set.toFinite _).measurableSet (measure_ne_top _ _), measure_univ]
  rw [hc a, hc c]
  exact tsub_le_tsub_left (product_increasing_mono a c hac (fun ω => ¬ E ω) fun _ _ hxy hx hy => hx (hE hxy hy)) 1

/-! ### Escape events, records, and prefix independence -/

def reversibleEscapeEvent (L K : ℕ) : Set InfiniteSplitEnvironment :=
  {field | ∃ w, K + L < w.length ∧ FiniteReversibleGenerated (2 * (K + L)) L field w}

theorem reversibleEscapeEvent_iff (L K : ℕ) (field : InfiniteSplitEnvironment) :
    field ∈ reversibleEscapeEvent L K ↔ ∃ w, K + L < w.length ∧ InfiniteReversibleGenerated L field w :=
  ⟨fun ⟨w, hw, hg⟩ => ⟨w, hw, finiteReversibleGenerated_to_infinite hg⟩, fun h =>
    let ⟨v, hv, hv2, hgv⟩ := escape_has_bounded_record (Nat.le_add_left L K) h
    ⟨v, hv, finiteReversibleGenerated_mono_cap hv2 hgv⟩⟩

theorem measurableSet_reversibleEscapeEvent (L K : ℕ) : MeasurableSet (reversibleEscapeEvent L K) := by
  rw [show reversibleEscapeEvent L K = ⋃ w : List Bool, ⋃ (_ : K + L < w.length),
      {field | FiniteReversibleGenerated (2 * (K + L)) L field w} by ext; simp [reversibleEscapeEvent]]
  refine MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ => ?_
  have hm : Measurable (fun field : InfiniteSplitEnvironment => FiniteReversibleGenerated (2 * (K + L)) L field w) :=
    (measurable_of_finite fun ω : Reaction (2 * (K + L)) → Prop =>
      ∃ x ∈ temporaryReactionClosure L (Finset.univ.filter ω), moleculeWord x = w).comp
      (Measurable.of_eval fun _ => (measurable_pi_apply _).comp (measurable_pi_apply _))
  simpa using (MeasurableSet.singleton True).preimage hm

abbrev SplitField := (List Bool × ℕ) → Prop

def splitPrefixCoordinates (M : ℕ) : Finset (List Bool × ℕ) := (shortBinaryWords M).product (Finset.range (M + 1))

@[simp] theorem mem_splitPrefixCoordinates (M : ℕ) (z : List Bool × ℕ) :
    z ∈ splitPrefixCoordinates M ↔ z.1.length ≤ M ∧ z.2 ≤ M := by
  simp [splitPrefixCoordinates, mem_shortBinaryWords]

end HordijkSteelThreshold
