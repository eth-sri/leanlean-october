module

public import VaughtConjecture.Knight.ChartLanguage
public import VaughtConjecture.Spectrum.Sentence
public import InfinitaryLogic.Lomega1omega.Semantics

@[expose] public section

namespace VaughtConjecture.Knight

open FirstOrder Language Structure TypeTower
open scoped Lomega1omega

universe u w

def omegaStage : LimitStage := ⟨Ordinal.omega0, Ordinal.isSuccLimit_omega0⟩

theorem omegaStage_le (α : LimitStage) : omegaStage ≤ α := Ordinal.omega0_le_of_isSuccLimit α.2

instance countable_S_omega (n : ℕ) : Countable (S Ordinal.omega0 n) :=
  StageType.countable_S Ordinal.card_omega0.le n

def knightLang : Language.{0, 1} := stageLang omegaStage

instance knightLang.isRelational : knightLang.IsRelational := stageLang.isRelational omegaStage

instance knightLang.countable_relations : Countable (Σ l, knightLang.Relations l) :=
  inferInstanceAs (Countable (Σ l, S Ordinal.omega0 l))

abbrev Holds {M : Type w} [knightLang.Structure M] {n : ℕ} (p : S Ordinal.omega0 n)
    (xs : Fin n → M) : Prop := RelMap (L := knightLang) (n := n) p xs

abbrev KnightFormula (n : ℕ) := knightLang.BoundedFormulaω Empty n

noncomputable def cinf {n : ℕ} {ι : Type u} [Countable ι] (φs : ι → KnightFormula n) : KnightFormula n :=
  BoundedFormulaω.einfWith (Encodable.ofCountable ι) φs

noncomputable def csup {n : ℕ} {ι : Type u} [Countable ι] (φs : ι → KnightFormula n) : KnightFormula n :=
  BoundedFormulaω.esupWith (Encodable.ofCountable ι) φs

def atom {m n : ℕ} (p : S Ordinal.omega0 m) (f : Fin m → Fin n) : KnightFormula n :=
  BoundedFormulaω.rel (L := knightLang) (l := m) p fun i => Term.var (Sum.inr (f i))

noncomputable def distinct (n : ℕ) : KnightFormula n :=
  cinf fun ij : {ij : Fin n × Fin n // ij.1 ≠ ij.2} =>
    ∼ω (BoundedFormulaω.equal (Term.var (Sum.inr ij.1.1)) (Term.var (Sum.inr ij.1.2)))

def exsFrom {n : ℕ} : ∀ k : ℕ, KnightFormula (n + k) → KnightFormula n
  | 0, φ => φ
  | k + 1, φ => exsFrom k (BoundedFormulaω.ex φ)

section Realize
variable {M : Type w} [knightLang.Structure M] {n : ℕ} {v : Empty → M} {xs : Fin n → M}

@[simp] private theorem realize_cinf {ι : Type u} [Countable ι] (φs : ι → KnightFormula n) :
    (cinf φs).Realize v xs ↔ ∀ i, (φs i).Realize v xs := BoundedFormulaω.realize_einfWith _ φs

@[simp] private theorem realize_csup {ι : Type u} [Countable ι] (φs : ι → KnightFormula n) :
    (csup φs).Realize v xs ↔ ∃ i, (φs i).Realize v xs := BoundedFormulaω.realize_esupWith _ φs

@[simp] private theorem realize_atom {m : ℕ} (p : S Ordinal.omega0 m) (f : Fin m → Fin n) :
    (atom p f).Realize v xs ↔ Holds p (xs ∘ f) := Iff.rfl

@[simp] private theorem realize_distinct : (distinct n).Realize v xs ↔ Function.Injective xs := by
  simp only [distinct, realize_cinf, BoundedFormulaω.realize_not, BoundedFormulaω.realize_equal,
    Term.realize_var, Sum.elim_inr, Subtype.forall, Prod.forall]
  exact ⟨fun h i j hij => by_contra fun hne => h i j hne hij, fun h i j hne hij => hne (h hij)⟩

private theorem realize_alls (φ : KnightFormula n) :
    BoundedFormulaω.Realize φ.alls v Fin.elim0 ↔ ∀ ys : Fin n → M, φ.Realize v ys :=
  BoundedFormulaInf.realize_alls

@[simp] private theorem realize_exsFrom (k : ℕ) (φ : KnightFormula (n + k)) :
    (exsFrom k φ).Realize v xs ↔ ∃ ys : Fin k → M, φ.Realize v (Fin.append xs ys) := by
  induction k with
  | zero =>
    have heq (ys : Fin 0 → M) : Fin.append xs ys = xs := funext fun i => by rw [Subsingleton.elim ys Fin.elim0, Fin.append_elim0]; rfl
    exact ⟨fun h => ⟨Fin.elim0, (heq _).symm ▸ h⟩, fun ⟨ys, h⟩ => heq ys ▸ h⟩
  | succ k ih =>
    simp only [exsFrom, ih, BoundedFormulaω.realize_ex]
    exact ⟨fun ⟨ys, y, h⟩ => ⟨Fin.snoc ys y, by rwa [Fin.append_snoc]⟩,
      fun ⟨ys, h⟩ => ⟨Fin.init ys, ys (Fin.last k), by rwa [← Fin.append_snoc, Fin.snoc_init_self]⟩⟩

end Realize

abbrev BotPattern {n : ℕ} (D : SemScheme (n + 1)) : Type := D.scheme.below (Finset.univ, n) → Bool

def PatternFamily {n : ℕ} (D : SemScheme (n + 1)) (π : BotPattern D) : Set (S Ordinal.omega0 (n + 1)) :=
  {q | ∃ h : q.scheme = D, ∀ Θ : D.scheme.below (Finset.univ, n),
    q.label (SemScheme.castCell h.symm Θ.1) = ⊥ ↔ π Θ = true}

def IsPatternOf {n : ℕ} (p : S Ordinal.omega0 n) (D : SemScheme (n + 1)) (π : BotPattern D) : Prop :=
  ∃ hD : ExtendsDomain p D, ∃ q' : Cell D.scheme → ExtOrd,
    RespectsSemantics D.rows q' ∧ (∀ d, q' (hD.cellOf d) = p.label d) ∧ ∀ Θ, (q' Θ.1 = ⊥ ↔ π Θ = true)

private theorem bottomPatternFamily_eq_patternFamily {n : ℕ} {D : SemScheme (n + 1)}
    (q' : Cell D.scheme → ExtOrd) (π : BotPattern D) (hπ : ∀ Θ, q' Θ.1 = ⊥ ↔ π Θ = true) :
    BottomPatternFamily (α := Ordinal.omega0) D q' = PatternFamily D π := by
  ext q; simp only [BottomPatternFamily, PatternFamily, Set.mem_ofPred_eq, hπ]

noncomputable def ecClause (Param : ∀ n : ℕ, S Ordinal.omega0 n → Type u) [∀ n p, Countable (Param n p)]
    (U : ∀ (n : ℕ) (p : S Ordinal.omega0 n), Param n p → Set (S Ordinal.omega0 (n + 1))) :
    knightLang.Sentenceω :=
  cinf fun n : ℕ => cinf fun p : S Ordinal.omega0 n =>
    (atom p id ⟹ω cinf fun a : Param n p =>
      csup fun q : {q : S Ordinal.omega0 (n + 1) // q ∈ U n p a ∧ IsCoface p q} =>
        BoundedFormulaω.ex (atom q.1 id)).alls

open Classical in
noncomputable def knightSentence : knightLang.Sentenceω :=
  BoundedFormulaω.ex (⊤ : KnightFormula 1) ⊓
  (cinf fun n : ℕ => cinf fun p : S Ordinal.omega0 n => (atom p id ⟹ω distinct n).alls) ⊓
  (cinf fun n : ℕ => cinf fun p : S Ordinal.omega0 n => cinf fun mf : Σ m : ℕ, Fin m ↪ Fin n =>
    cinf fun q : S Ordinal.omega0 mf.1 =>
      (atom p id ⟹ω (if typeMap mf.2 p = some q then atom q mf.2 else ∼ω (atom q mf.2))).alls) ⊓
  (cinf fun n : ℕ => (distinct n ⟹ω csup fun k : ℕ => exsFrom k (csup fun p : S Ordinal.omega0 (n + k) => atom p id)).alls) ⊓
  ecClause (fun n p => {D : SemScheme (n + 1) // ExtendsDomain p D}) (fun _ _ D => GenSatFamily D.1) ⊓
  ecClause (fun n p => {Dπ : Σ D : SemScheme (n + 1), BotPattern D // IsPatternOf p Dπ.1 Dπ.2})
    (fun _ _ Dπ => PatternFamily Dπ.1.1 Dπ.1.2) ⊓
  ecClause (fun _ _ => {k : ℕ // Value.IsNonSuccessor (k : Ordinal.{0})})
    (fun _ _ k => UniformityFamily (k.1 : Ordinal.{0})) ⊓
  ecClause (fun _ _ => ℕ) (fun _ _ k => HighGradeDominanceFamily (k : Ordinal.{0}))

section Realize
variable (M : Type w) [knightLang.Structure M]

def RelRealizesSome {M : Type w} [knightLang.Structure M] {n : ℕ} (xs : Fin n → M)
    (p : S Ordinal.omega0 n) (U : Set (S Ordinal.omega0 (n + 1))) : Prop :=
  ∃ (y : M) (q : S Ordinal.omega0 (n + 1)), q ∈ U ∧ IsCoface p q ∧ Holds q (Fin.snoc xs y)

structure IsKnightModel : Prop where
  nonempty : Nonempty M
  arity : ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs → Function.Injective xs
  consistent : ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
    ∀ {m : ℕ} (f : Fin m ↪ Fin n) (q : S Ordinal.omega0 m), Holds q (xs ∘ f) ↔ typeMap f p = some q
  covering : ∀ {n : ℕ} (xs : Fin n → M), Function.Injective xs →
    ∃ (k : ℕ) (ys : Fin k → M) (p : S Ordinal.omega0 (n + k)), Holds p (Fin.append xs ys)
  genSat : ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
    ∀ D : SemScheme (n + 1), ExtendsDomain p D → RelRealizesSome xs p (GenSatFamily D)
  bottomPattern : ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
    ∀ (D : SemScheme (n + 1)) (hD : ExtendsDomain p D) (q' : Cell D.scheme → ExtOrd),
      RespectsSemantics D.rows q' → (∀ d, q' (hD.cellOf d) = p.label d) →
      RelRealizesSome xs p (BottomPatternFamily D q')
  uniformity : ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
    ∀ γ : Ordinal.{0}, Value.IsNonSuccessor γ → γ < Ordinal.omega0 → RelRealizesSome xs p (UniformityFamily γ)
  highGradeDominance : ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
    ∀ γ : Ordinal.{0}, γ < Ordinal.omega0 → RelRealizesSome xs p (HighGradeDominanceFamily γ)

private theorem realize_ecClause (Param : ∀ n : ℕ, S Ordinal.omega0 n → Type u) [∀ n p, Countable (Param n p)]
    (U : ∀ (n : ℕ) (p : S Ordinal.omega0 n), Param n p → Set (S Ordinal.omega0 (n + 1))) :
    BoundedFormulaω.Realize (ecClause Param U) (Empty.elim : Empty → M) Fin.elim0 ↔
      ∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
        ∀ a : Param n p, RelRealizesSome xs p (U n p a) := by
  simp only [ecClause, realize_cinf, realize_alls,
    BoundedFormulaω.realize_imp, realize_atom, Function.comp_id, realize_csup, BoundedFormulaω.realize_ex,
    RelRealizesSome]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
    forall_congr' fun _ => ⟨fun ⟨⟨q, hU, hc⟩, y, hy⟩ => ⟨y, q, hU, hc, hy⟩,
      fun ⟨y, q, hU, hc, hy⟩ => ⟨⟨q, hU, hc⟩, y, hy⟩⟩

open Classical in
theorem realize_knightSentence_iff : knightSentence.Realize M ↔ IsKnightModel M := by
  rw [knightSentence, Sentenceω.realize_def]
  simp only [BoundedFormulaω.realize_inf, and_assoc,
    BoundedFormulaω.realize_ex, BoundedFormulaω.realize_top, realize_cinf, realize_alls,
    BoundedFormulaω.realize_imp, realize_atom, Function.comp_id, realize_distinct, Sigma.forall,
    realize_csup, realize_exsFrom, realize_ecClause]
  have hcons :
      (∀ (n : ℕ) (p : S Ordinal.omega0 n) (m : ℕ) (f : Fin m ↪ Fin n) (q : S Ordinal.omega0 m) (xs : Fin n → M),
        Holds p xs → (if typeMap f p = some q then atom q f else ∼ω (atom q f)).Realize Empty.elim xs) ↔
      (∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
        ∀ {m : ℕ} (f : Fin m ↪ Fin n) (q : S Ordinal.omega0 m), Holds q (xs ∘ f) ↔ typeMap f p = some q) := by
    refine ⟨fun h n p xs hp m f q => ?_, fun h n p m f q xs hp => ?_⟩
    · have := h n p m f q xs hp; split_ifs at this with hc
      · exact ⟨fun _ => hc, fun _ => this⟩
      · rw [BoundedFormulaω.realize_not, realize_atom] at this; exact ⟨fun h' => absurd h' this, fun h' => absurd h' hc⟩
    · split_ifs with hc
      · exact (h p xs hp f q).mpr hc
      · rw [BoundedFormulaω.realize_not, realize_atom]; exact fun h' => hc ((h p xs hp f q).mp h')
  have hbp :
      (∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
        ∀ a : {Dπ : Σ D : SemScheme (n + 1), BotPattern D // IsPatternOf p Dπ.1 Dπ.2},
          RelRealizesSome xs p (PatternFamily a.1.1 a.1.2)) ↔
      (∀ {n : ℕ} (p : S Ordinal.omega0 n) (xs : Fin n → M), Holds p xs →
        ∀ (D : SemScheme (n + 1)) (hD : ExtendsDomain p D) (q' : Cell D.scheme → ExtOrd),
          RespectsSemantics D.rows q' → (∀ d, q' (hD.cellOf d) = p.label d) →
          RelRealizesSome xs p (BottomPatternFamily D q')) := by
    refine ⟨fun h n p xs hp D hD q' hq' hext => ?_, fun h n p xs hp ⟨⟨D, π⟩, hD, q', hq', hext, hπ⟩ => ?_⟩
    · classical
      rw [bottomPatternFamily_eq_patternFamily q' (fun Θ => decide (q' Θ.1 = ⊥)) fun _ => decide_eq_true_iff.symm]
      exact h p xs hp ⟨⟨D, _⟩, hD, q', hq', hext, fun _ => decide_eq_true_iff.symm⟩
    · rw [← bottomPatternFamily_eq_patternFamily q' π hπ]; exact h p xs hp D hD q' hq' hext
  rw [hcons, hbp]
  constructor
  · rintro ⟨⟨x, _⟩, har, hco, hcv, hgs, hbp', hun, hhd⟩
    exact ⟨⟨x⟩, @har, @hco, @hcv, fun p xs hp D hD => hgs p xs hp ⟨D, hD⟩, @hbp',
      fun p xs hp γ hγ hlt => let ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt; hk ▸ hun p xs hp ⟨k, hk ▸ hγ⟩,
      fun p xs hp γ hlt => let ⟨k, hk⟩ := Ordinal.lt_omega0.mp hlt; hk ▸ hhd p xs hp k⟩
  · rintro ⟨⟨x⟩, har, hco, hcv, hgs, hbp', hun, hhd⟩
    exact ⟨⟨x, trivial⟩, @har, @hco, @hcv, fun p xs hp D => hgs p xs hp D.1 D.2, @hbp',
      fun p xs hp k => hun p xs hp k.1 k.2 (Ordinal.natCast_lt_omega0 k.1),
      fun p xs hp k => hhd p xs hp k (Ordinal.natCast_lt_omega0 k)⟩

end Realize

section Correspondence
variable (M : Type w) [knightLang.Structure M]

open Classical in
noncomputable def toRealization : KnightRealization omegaStage M where
  eval {n} t := if h : ∃ p : S Ordinal.omega0 n, Holds p ⇑t then some h.choose else none

variable {M}

theorem toRealization_eval_eq_none_iff {n : ℕ} (t : Fin n ↪ M) :
    (toRealization M).eval t = none ↔ ∀ p : S Ordinal.omega0 n, ¬ Holds p ⇑t := by
  dsimp only [toRealization]; split_ifs with h
  · simp only [false_iff, not_forall, not_not]; exact h
  · simpa using h

private theorem toRealization_eval_eq_some_iff
    (hu : ∀ {n : ℕ} {p p' : S Ordinal.omega0 n} {xs : Fin n → M}, Holds p xs → Holds p' xs → p' = p)
    {n : ℕ} (t : Fin n ↪ M) (p : S Ordinal.omega0 n) :
    (toRealization M).eval t = some p ↔ Holds p ⇑t := by
  dsimp only [toRealization]; split_ifs with h
  · exact ⟨fun hp => Option.some.inj hp ▸ h.choose_spec, fun hp => congrArg some (hu hp h.choose_spec)⟩
  · exact ⟨fun hp => hp.elim, fun hp => h ⟨p, hp⟩⟩

theorem IsKnightModel.eval_eq_some_iff (h : IsKnightModel M) {n : ℕ} (t : Fin n ↪ M)
    (p : S Ordinal.omega0 n) : (toRealization M).eval t = some p ↔ Holds p ⇑t :=
  toRealization_eval_eq_some_iff (fun hp hp' => by
    have := (h.consistent _ _ hp (Function.Embedding.refl _) _).mp
      (by simpa only [Function.Embedding.coe_refl, Function.comp_id] using hp')
    rw [typeMap_refl, Option.some.injEq] at this; exact this.symm) t p

private theorem rel_to_realizes (h : IsKnightModel M) {n : ℕ} (t : Fin n ↪ M)
    (p : S Ordinal.omega0 n) {U : Set (S Ordinal.omega0 (n + 1))} (hr : RelRealizesSome ⇑t p U) :
    (toRealization M).RealizesSome t p U := by
  obtain ⟨y, q, hU, hc, hq⟩ := hr
  have hy : y ∉ Set.range t := fun ⟨i, hi⟩ =>
    (Fin.castSucc_lt_last i).ne (h.arity q _ hq (by simp only [Fin.snoc_castSucc, Fin.snoc_last, hi]))
  exact ⟨y, hy, q, hU, hc, (h.eval_eq_some_iff (snoc t y hy) q).mpr hq⟩

theorem IsKnightModel.isModel_toRealization (h : IsKnightModel M) : (toRealization M).IsModel where
  nonempty := h.nonempty
  consistent {m n} t q f hq := by
    change S Ordinal.omega0 n at q
    have hcons := h.consistent q t ((h.eval_eq_some_iff t q).mp hq) f
    change (toRealization M).eval (f.trans t) = typeMap f q
    cases htm : typeMap f q with
    | none =>
      exact (toRealization_eval_eq_none_iff _).mpr fun q' hq' =>
        Option.some_ne_none _ (((hcons q').mp (by rwa [Function.Embedding.coe_trans] at hq')).symm.trans htm)
    | some q' =>
      exact (h.eval_eq_some_iff _ q').mpr (by rw [Function.Embedding.coe_trans]; exact (hcons q').mpr htm)
  covering {n} t := by
    obtain ⟨k, ys, p, hp⟩ := h.covering ⇑t t.injective
    exact ⟨k, ⟨Fin.append t ys, h.arity p _ hp⟩, by ext i; simp,
      Option.ne_none_iff_isSome.mp (mt (toRealization_eval_eq_none_iff _).mp (not_forall.mpr ⟨p, not_not.mpr hp⟩))⟩
  genSat t p hp D hD := rel_to_realizes h t p (h.genSat p ⇑t ((h.eval_eq_some_iff t p).mp hp) D hD)
  bottomPattern t p hp D hD q' hq' hext :=
    rel_to_realizes h t p (h.bottomPattern p ⇑t ((h.eval_eq_some_iff t p).mp hp) D hD q' hq' hext)
  uniformity t p hp γ hγ hlt := rel_to_realizes h t p (h.uniformity p ⇑t ((h.eval_eq_some_iff t p).mp hp) γ hγ hlt)
  highGradeDominance t p hp γ hlt := rel_to_realizes h t p (h.highGradeDominance p ⇑t ((h.eval_eq_some_iff t p).mp hp) γ hlt)

end Correspondence

section StructureOf
variable {M : Type w}

@[instance_reducible] noncomputable def structureOf (R : KnightRealization omegaStage M) :
    knightLang.Structure M := stageStructureOf R

theorem KnightRealization.IsModel.isKnightModel {R : KnightRealization omegaStage M}
    (hR : R.IsModel) : @IsKnightModel M (structureOf R) := by
  let _ : knightLang.Structure M := structureOf R
  have toRel {n : ℕ} {t : Fin n ↪ M} {p : S Ordinal.omega0 n} {U : Set (S Ordinal.omega0 (n + 1))}
      (hr : R.RealizesSome t p U) : @RelRealizesSome M (structureOf R) n ⇑t p U :=
    let ⟨y, hy, q, hU, hc, hq⟩ := hr; ⟨y, q, hU, hc, (snoc t y hy).injective, hq⟩
  refine ⟨hR.nonempty, fun _ _ ⟨h, _⟩ => h, ?_, ?_,
    fun p xs hp D hD => toRel (hR.genSat ⟨xs, hp.1⟩ p hp.2 D hD),
    fun p xs hp D hD q' hq' hext => toRel (hR.bottomPattern ⟨xs, hp.1⟩ p hp.2 D hD q' hq' hext),
    fun p xs hp γ hγ hlt => toRel (hR.uniformity ⟨xs, hp.1⟩ p hp.2 γ hγ hlt),
    fun p xs hp γ hlt => toRel (hR.highGradeDominance ⟨xs, hp.1⟩ p hp.2 γ hlt)⟩
  · rintro n p xs ⟨hinj, hp⟩ m f q
    have hcons : R.eval (f.trans ⟨xs, hinj⟩) = typeMap f p := hR.consistent ⟨xs, hinj⟩ p f hp
    exact ⟨fun ⟨_, hq⟩ => hcons.symm.trans hq, fun hq => ⟨hinj.comp f.injective, hcons.trans hq⟩⟩
  · intro n xs hinj
    obtain ⟨k, s, hs, hsome⟩ := hR.covering ⟨xs, hinj⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨k, fun j => s (Fin.natAdd n j), p, ?_⟩
    have heq : Fin.append xs (fun j => s (Fin.natAdd n j)) = ⇑s := funext fun i =>
      Fin.addCases (fun i => by rw [Fin.append_left]; exact (congrArg (fun g : Fin n ↪ M => g i) hs).symm)
        (fun j => by rw [Fin.append_right]) i
    rw [heq]; exact ⟨s.injective, hp⟩

theorem KnightRealization.IsModel.realize_knightSentence {R : KnightRealization omegaStage M}
    (hR : R.IsModel) : @Sentenceω.Realize knightLang knightSentence M (structureOf R) :=
  (@realize_knightSentence_iff M (structureOf R)).mpr hR.isKnightModel

theorem toRealization_structureOf_eval (R : KnightRealization omegaStage M) {n : ℕ} (t : Fin n ↪ M) :
    (@toRealization M (structureOf R)).eval t = R.eval t := by
  let _ : knightLang.Structure M := structureOf R
  cases hR : R.eval t with
  | none => exact (toRealization_eval_eq_none_iff t).mpr fun p ⟨_, hp⟩ => Option.some_ne_none _ (hR ▸ hp).symm
  | some p =>
    refine (toRealization_eval_eq_some_iff ?_ t p).mpr ⟨t.injective, hR⟩
    rintro n p p' xs ⟨_, hp⟩ ⟨_, hp'⟩; exact Option.some_injective _ (hp'.symm.trans hp)

end StructureOf

section RoundTrip
variable {M : Type w} [knightLang.Structure M]

theorem isModel_toRealization_of_realize (h : knightSentence.Realize M) : (toRealization M).IsModel :=
  ((realize_knightSentence_iff M).mp h).isModel_toRealization

theorem holds_structureOf_toRealization (h : IsKnightModel M) {n : ℕ}
    (p : S Ordinal.omega0 n) (xs : Fin n → M) :
    @Holds M (structureOf (toRealization M)) n p xs ↔ Holds p xs :=
  ⟨fun ⟨_, hp⟩ => (h.eval_eq_some_iff _ p).mp hp,
   fun hp => ⟨h.arity p xs hp, (h.eval_eq_some_iff ⟨xs, h.arity p xs hp⟩ p).mpr hp⟩⟩

theorem hasNoFiniteModels_knightSentence : Spectrum.HasNoFiniteModels knightSentence := fun n =>
  Set.eq_empty_iff_forall_notMem.mpr fun c hc => by
    let : knightLang.Structure (Fin n) := StructureSpaceOn.toStructure c
    have := (isModel_toRealization_of_realize (M := Fin n) hc).infinite_carrier
    exact not_finite (Fin n)

end RoundTrip
end VaughtConjecture.Knight
