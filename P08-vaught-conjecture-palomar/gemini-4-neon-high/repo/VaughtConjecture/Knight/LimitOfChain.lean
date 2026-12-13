module

public import VaughtConjecture.Knight.ReductModel
public import VaughtConjecture.Knight.ModelMap

@[expose] public section

namespace VaughtConjecture.Knight

open Value ExtOrd TypeTower

universe w

namespace StageType

variable {α β γ : Ordinal.{0}} {n : ℕ}

def castLE (h : α ≤ β) (t : S α n) : S β n where
  scheme := t.scheme
  label := t.label
  label_bound d := (t.label_bound d).imp (fun hlt => hlt.trans_le (ofOrd_le_ofOrd.mpr h)) id
  respects := t.respects

private theorem label_congr {t₁ t₂ : S α n} (h : t₁ = t₂) (d : Cell t₁.scheme.scheme) :
    t₁.label d = t₂.label (SemScheme.castCell (congrArg StageType.scheme h) d) := by subst h; rfl

theorem ext_of_scheme_label {t₁ t₂ : S α n} (hs : t₁.scheme = t₂.scheme)
    (hl : ∀ d : Cell t₁.scheme.scheme, t₁.label d = t₂.label (SemScheme.castCell hs d)) : t₁ = t₂ := by
  obtain ⟨X₁, l₁, b₁, r₁⟩ := t₁; obtain ⟨X₂, l₂, b₂, r₂⟩ := t₂
  revert hl; change X₁ = X₂ at hs; subst hs; intro hl
  exact StageType.ext rfl (heq_of_eq (funext hl))

variable {c : ℕ → LimitStage} {p : ∀ i, S (c i).1 n} {hc : Monotone c}

def IsReduceChain (hc : Monotone c) (p : ∀ i, S (c i).1 n) : Prop :=
  ∀ ⦃i j : ℕ⦄ (h : i ≤ j), reduceType (c i).2 (hc h) (p j) = p i

noncomputable def cellAt (hp : IsReduceChain hc p) (i : ℕ) (d : Cell (p 0).scheme.scheme) :
    Cell (p i).scheme.scheme := SemScheme.castCell (congrArg StageType.scheme (hp (Nat.zero_le i))).symm d

open Classical in
noncomputable def stabIndex (hp : IsReduceChain hc p) : ℕ :=
  Finset.univ.sup fun d : Cell (p 0).scheme.scheme =>
    if h : ∃ i, (p i).label (cellAt hp i d) ≠ ⊤ then h.choose else 0

noncomputable def limitOfChain (hp : IsReduceChain hc p) (δ : LimitStage) (hδ : ∀ i, c i ≤ δ) : S δ.1 n :=
  castLE (hδ (stabIndex hp)) (p (stabIndex hp))

private theorem reduceType_limitOfChain (hp : IsReduceChain hc p) (δ : LimitStage) (hδ : ∀ i, c i ≤ δ) (i : ℕ) :
    reduceType (c i).2 (hδ i) (limitOfChain hp δ hδ) = p i := by
  classical
  rcases le_total i (stabIndex hp) with hii | hii
  · exact hp hii
  · have hstab : p i = castLE (hc hii) (p (stabIndex hp)) :=
      ext_of_scheme_label (show (p i).scheme = (p (stabIndex hp)).scheme from congrArg StageType.scheme (hp hii)) fun d => by
        let d₀ := SemScheme.castCell (congrArg StageType.scheme (hp (Nat.zero_le i))) d
        have eq_of_ne {a b : ℕ} (hab : a ≤ b) (ha : (p a).label (cellAt hp a d₀) ≠ ⊤) :
            (p b).label (cellAt hp b d₀) = (p a).label (cellAt hp a d₀) := by
          have h : (p a).label (cellAt hp a d₀) = truncExt (c a).1 ((p b).label (cellAt hp b d₀)) :=
            (label_congr (hp hab) (cellAt hp b d₀)).symm
          have hlt : (p b).label (cellAt hp b d₀) < ofOrd (c a).1 := by
            by_contra hle; exact ha (h.trans (truncExt_eq_top_of_ge (not_lt.mp hle)))
          rw [h, truncExt_id_of_lt hlt]
        change (p i).label (cellAt hp i d₀) = (p (stabIndex hp)).label (cellAt hp (stabIndex hp) d₀)
        by_cases hex : ∃ k, (p k).label (cellAt hp k d₀) ≠ ⊤
        · have hle : hex.choose ≤ stabIndex hp := by
            have := Finset.le_sup (f := fun d : Cell (p 0).scheme.scheme =>
              if h : ∃ k, (p k).label (cellAt hp k d) ≠ ⊤ then h.choose else 0) (Finset.mem_univ d₀)
            rwa [dite_eq_left hex] at this
          exact (eq_of_ne (hle.trans hii) hex.choose_spec).trans (eq_of_ne hle hex.choose_spec).symm
        · push Not at hex; rw [hex i, hex (stabIndex hp)]
    rw [hstab]
    exact StageType.ext rfl (heq_of_eq (funext fun d => truncExt_id_of_bound
      (((p (stabIndex hp)).label_bound d).imp (fun hlt => hlt.trans_le (ofOrd_le_ofOrd.mpr (hc hii))) id)))

private theorem eq_of_forall_reduceType_eq {δ : LimitStage} {q₁ q₂ : S δ.1 n}
    (hδ : ∀ i, c i ≤ δ) (hcof : ∀ γ : Ordinal.{0}, γ < δ.1 → ∃ i, γ < (c i).1)
    (h : ∀ i, reduceType (c i).2 (hδ i) q₁ = reduceType (c i).2 (hδ i) q₂) : q₁ = q₂ := by
  have hs0 := congrArg StageType.scheme (h 0)
  have hs : q₁.scheme = q₂.scheme := hs0
  refine ext_of_scheme_label hs fun d => ?_
  have key {z : ExtOrd} (hz : z < ofOrd δ.1) : ∃ i, z < ofOrd (c i).1 := by
    rcases ExtOrd.cases z with rfl | rfl | ⟨β, rfl⟩
    · exact ⟨0, bot_lt_ofOrd _⟩
    · exact absurd hz (not_lt.mpr le_top)
    · obtain ⟨i, hi⟩ := hcof β (ofOrd_lt_ofOrd.mp hz); exact ⟨i, ofOrd_lt_ofOrd.mpr hi⟩
  have htr (i : ℕ) : truncExt (c i).1 (q₁.label d) = truncExt (c i).1 (q₂.label (SemScheme.castCell hs d)) :=
    label_congr (h i) d
  rcases q₁.label_bound d with hx | hx
  · obtain ⟨i, hi⟩ := key hx; have hxi := htr i; rw [truncExt_id_of_lt hi] at hxi
    rcases lt_or_ge (q₂.label (SemScheme.castCell hs d)) (ofOrd (c i).1) with hyi | hyi
    · rwa [truncExt_id_of_lt hyi] at hxi
    · rw [truncExt_eq_top_of_ge hyi] at hxi; exact absurd (hxi ▸ hi) not_top_lt
  · rcases q₂.label_bound (SemScheme.castCell hs d) with hy | hy
    · obtain ⟨i, hi⟩ := key hy; have hyi := htr i; rw [hx, truncExt_top, truncExt_id_of_lt hi] at hyi; exact hx.trans hyi
    · exact hx.trans hy.symm

end StageType

namespace KnightRealization

variable {M : Type w} {c : ℕ → LimitStage} {hc : Monotone c}

def IsReductChain (hc : Monotone c) (R : ∀ i, KnightRealization (c i) M) : Prop :=
  ∀ ⦃i j : ℕ⦄ (h : i ≤ j), (R j).reduct (hc h) = R i

variable {R : ∀ i, KnightRealization (c i) M}

private theorem eval_eq (hR : IsReductChain hc R) {i j : ℕ} (h : i ≤ j) {n : ℕ} (t : Fin n ↪ M) :
    (R i).eval t = ((R j).eval t).map (reduceType (c i).2 (hc h)) := by rw [← hR h]; rfl

private theorem exists_eval_eq_some_iff (hR : IsReductChain hc R) {n : ℕ} (t : Fin n ↪ M) (i j : ℕ) :
    (∃ q, (R i).eval t = some q) ↔ (∃ q, (R j).eval t = some q) := by
  have down {a b : ℕ} (hab : a ≤ b) : (∃ q, (R b).eval t = some q) → ∃ q, (R a).eval t = some q :=
    fun ⟨q, hq⟩ => ⟨reduceType (c a).2 (hc hab) q, by rw [eval_eq hR hab t, hq]; rfl⟩
  have up {a b : ℕ} (hab : a ≤ b) : (∃ q, (R a).eval t = some q) → ∃ q, (R b).eval t = some q := fun ⟨q, hq⟩ => by
    have heq := eval_eq hR hab t; rw [hq] at heq
    cases hcase : (R b).eval t with
    | none => rw [hcase] at heq; exact absurd heq (Option.some_ne_none q)
    | some r => exact ⟨r, rfl⟩
  exact (le_total i j).elim (fun h => ⟨up h, down h⟩) (fun h => ⟨down h, up h⟩)

theorem isReduceChain_choose (hR : IsReductChain hc R) {n : ℕ} {t : Fin n ↪ M}
    (ht : ∀ i, ∃ q : S (c i).1 n, (R i).eval t = some q) :
    StageType.IsReduceChain hc fun i => (ht i).choose := fun i j hij => by
  have h := eval_eq hR hij t; rw [(ht i).choose_spec, (ht j).choose_spec, Option.map_some] at h
  exact (Option.some_inj.mp h).symm

open Classical in
noncomputable def limitOfChain (hc : Monotone c) (R : ∀ i, KnightRealization (c i) M)
    (hR : IsReductChain hc R) (δ : LimitStage) (hδ : ∀ i, c i ≤ δ) : KnightRealization δ M where
  eval {n} t :=
    if ht : ∀ i, ∃ q : S (c i).1 n, (R i).eval t = some q then
      some (StageType.limitOfChain (isReduceChain_choose hR ht) δ hδ)
    else none

theorem reduct_limitOfChain (hR : IsReductChain hc R) (δ : LimitStage) (hδ : ∀ i, c i ≤ δ) (i : ℕ) :
    (limitOfChain hc R hR δ hδ).reduct (hδ i) = R i := by
  refine Realization.ext fun {n} t => ?_
  rw [Realization.reduct_eval]; dsimp only [limitOfChain]
  split_ifs with ht
  · rw [(ht i).choose_spec]; exact congrArg some (StageType.reduceType_limitOfChain (isReduceChain_choose hR ht) δ hδ i)
  · push Not at ht; obtain ⟨j, hj⟩ := ht
    cases hcase : (R i).eval t with
    | none => rfl
    | some q => exact absurd ((exists_eval_eq_some_iff hR t i j).mp ⟨q, hcase⟩) (not_exists.mpr hj)

theorem IsModel.limitOfChain (hc : Monotone c) {R : ∀ i, KnightRealization (c i) M}
    (hR : IsReductChain hc R) (hmod : ∀ i, (R i).IsModel) (δ : LimitStage)
    (hδ : ∀ i, c i ≤ δ) (hcof : ∀ γ : Ordinal.{0}, γ < δ.1 → ∃ i, γ < (c i).1) :
    IsModel (KnightRealization.limitOfChain hc R hR δ hδ) := by
  have elim_eval {n : ℕ} {t : Fin n ↪ M} {p : S δ.1 n} (hp : (KnightRealization.limitOfChain hc R hR δ hδ).eval t = some p) :
      ∃ ht : ∀ j, ∃ q : S (c j).1 n, (R j).eval t = some q,
        p = StageType.limitOfChain (isReduceChain_choose hR ht) δ hδ := by
    dsimp only [KnightRealization.limitOfChain] at hp; split_ifs at hp with ht
    exact ⟨ht, (Option.some_inj.mp hp).symm⟩
  have hcons : (KnightRealization.limitOfChain hc R hR δ hδ).IsExactParentConsistent := by
    intro m n t q f hq
    obtain ⟨ht, rfl⟩ := elim_eval hq
    set L := StageType.limitOfChain (isReduceChain_choose hR ht) δ hδ
    have hsch (j : ℕ) : L.scheme = (ht j).choose.scheme :=
      congrArg StageType.scheme (StageType.reduceType_limitOfChain (isReduceChain_choose hR ht) δ hδ j)
    change (KnightRealization.limitOfChain hc R hR δ hδ).eval (f.trans t) = typeMap f L
    by_cases hvis : Finset.univ.image f ∈ L.scheme.scheme.plan
    · have hvis_j (j : ℕ) : Finset.univ.image f ∈ (ht j).choose.scheme.scheme.plan := hsch j ▸ hvis
      have htf (j : ℕ) : ∃ q' : S (c j).1 m, (R j).eval (f.trans t) = some q' :=
        ⟨(ht j).choose.restrictFace f (hvis_j j), by rw [(hmod j).consistent t _ f (ht j).choose_spec]; exact typeMap_eq_some f _ (hvis_j j)⟩
      rw [show (KnightRealization.limitOfChain hc R hR δ hδ).eval (f.trans t) =
            some (StageType.limitOfChain (isReduceChain_choose hR htf) δ hδ) from dite_eq_left htf,
          typeMap_eq_some f L hvis]
      refine congrArg some (StageType.eq_of_forall_reduceType_eq hδ hcof fun i => ?_)
      rw [StageType.reduceType_limitOfChain (isReduceChain_choose hR htf) δ hδ i]
      have h1 := typeMap_reduceType_comm (c i).2 (hδ i) f L
      rw [StageType.reduceType_limitOfChain (isReduceChain_choose hR ht) δ hδ i, typeMap_eq_some f L hvis, Option.map_some] at h1
      have h4 : (htf i).choose = (ht i).choose.restrictFace f (hvis_j i) :=
        Option.some_inj.mp (((htf i).choose_spec.symm.trans ((hmod i).consistent t _ f (ht i).choose_spec)).trans
          (typeMap_eq_some f _ (hvis_j i)))
      rw [h4]; exact Option.some_inj.mp ((typeMap_eq_some f _ (hvis_j i)).symm.trans h1)
    · rw [typeMap_eq_none f L hvis]; refine dite_eq_right fun hall => ?_
      obtain ⟨q0, hq0⟩ := hall 0
      have h0 := (hmod 0).consistent t _ f (ht 0).choose_spec; rw [hq0] at h0
      exact hvis ((hsch 0).symm ▸ by_contra fun hno => Option.some_ne_none q0 (h0.trans (typeMap_eq_none f _ hno)))
  have lift {n : ℕ} {t : Fin n ↪ M} {p : S δ.1 n}
      (hpt : (KnightRealization.limitOfChain hc R hR δ hδ).eval t = some p) (i : ℕ)
      {U : Set (S (c i).1 (n + 1))} {U' : Set (S δ.1 (n + 1))}
      (hU : ∀ q' : S δ.1 (n + 1), reduceType (c i).2 (hδ i) q' ∈ U → q' ∈ U')
      (h : (R i).RealizesSome t (reduceType (c i).2 (hδ i) p) U) :
      RealizesSome (KnightRealization.limitOfChain hc R hR δ hδ) t p U' := by
    obtain ⟨y, hy, q, hqU, _, hq⟩ := h
    have hts : ∀ j, ∃ q', (R j).eval (snoc t y hy) = some q' := fun j => (exists_eval_eq_some_iff hR _ i j).mp ⟨q, hq⟩
    have hq' : (KnightRealization.limitOfChain hc R hR δ hδ).eval (snoc t y hy) =
        some (StageType.limitOfChain (isReduceChain_choose hR hts) δ hδ) := dite_eq_left hts
    have hred : reduceType (c i).2 (hδ i) (StageType.limitOfChain (isReduceChain_choose hR hts) δ hδ) = q :=
      (StageType.reduceType_limitOfChain (isReduceChain_choose hR hts) δ hδ i).trans
        (Option.some_inj.mp ((hts i).choose_spec.symm.trans hq))
    exact ⟨y, hy, _, hU _ (hred ▸ hqU), isCoface_of_consistent hcons hpt hq', hq'⟩
  have eval_at {n : ℕ} {t : Fin n ↪ M} {p : S δ.1 n}
      (hpt : (KnightRealization.limitOfChain hc R hR δ hδ).eval t = some p) (i : ℕ) :
      (R i).eval t = some (reduceType (c i).2 (hδ i) p) := by
    have h := congrArg (fun r => r.eval t) (reduct_limitOfChain hR δ hδ i)
    rw [Realization.reduct_eval, hpt] at h; exact h.symm
  refine ⟨(hmod 0).nonempty, hcons, ?_, ?_, ?_, ?_, ?_⟩
  · intro n t; obtain ⟨k, s, hst, hsome⟩ := (hmod 0).covering t
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨k, s, hst, ?_⟩
    rw [show (KnightRealization.limitOfChain hc R hR δ hδ).eval s = _ from
      dite_eq_left fun j => (exists_eval_eq_some_iff hR s 0 j).mp ⟨q, hq⟩]; rfl
  · intro n t p hp' D hD
    exact lift hp' 0 (fun _ h => h) ((hmod 0).genSat t _ (eval_at hp' 0) D ⟨hD.visible, hD.restrict⟩)
  · intro n t p hp' D hD q' hq' hext
    classical
    choose g hg using fun d : Cell p.scheme.scheme =>
      show ∃ i, p.label d = ⊤ ∨ p.label d < ofOrd (c i).1 from by
        rcases p.label_bound d with hlt | htop
        · rcases ExtOrd.cases (p.label d) with hbot | htop' | ⟨β, hβ⟩
          · exact ⟨0, Or.inr (hbot.symm ▸ bot_lt_ofOrd _)⟩
          · exact ⟨0, Or.inl htop'⟩
          · obtain ⟨i, hi⟩ := hcof β (ofOrd_lt_ofOrd.mp (hβ ▸ hlt)); exact ⟨i, Or.inr (hβ.symm ▸ ofOrd_lt_ofOrd.mpr hi)⟩
        · exact ⟨0, Or.inl htop⟩
    let i₀ := Finset.univ.sup g
    have hi₀ (d : Cell p.scheme.scheme) : truncExt (c i₀).1 (p.label d) = p.label d :=
      (hg d).elim (fun h => h.symm ▸ truncExt_top _) fun hlt =>
        truncExt_id_of_lt (hlt.trans_le (ofOrd_le_ofOrd.mpr (hc (Finset.le_sup (Finset.mem_univ d)))))
    refine lift hp' i₀ ?_ ((hmod i₀).bottomPattern t _ (eval_at hp' i₀) D ⟨hD.visible, hD.restrict⟩ q' hq' fun d => by
        change q' _ = truncExt (c i₀).1 (p.label d); rw [hi₀ d]; exact hext d)
    rintro q'' ⟨hsch, hpat⟩; exact ⟨hsch, fun Θ => truncExt_eq_bot_iff.symm.trans (hpat Θ)⟩
  · intro n t p hp' γ hγ hγδ
    obtain ⟨i₁, hi₁⟩ := hcof γ hγδ
    refine lift hp' i₁ ?_ ((hmod i₁).uniformity t _ (eval_at hp' i₁) γ hγ hi₁)
    rintro q'' ⟨Sig, h1, h2⟩
    have h1' : ofOrd γ ≤ truncExt (c i₁).1 (q''.label Sig) := h1
    have h2' : truncExt (c i₁).1 (q''.label Sig) < ofOrd (γ + Ordinal.omega0) := h2
    have hlt : q''.label Sig < ofOrd (c i₁).1 := by
      by_contra hle; exact ne_top_of_lt h2' (truncExt_eq_top_of_ge (not_lt.mp hle))
    exact ⟨Sig, by rwa [truncExt_id_of_lt hlt] at h1', by rwa [truncExt_id_of_lt hlt] at h2'⟩
  · intro n t p hp' γ hγδ
    obtain ⟨i₁, hi₁⟩ := hcof γ hγδ
    refine lift hp' i₁ ?_ ((hmod i₁).highGradeDominance t _ (eval_at hp' i₁) γ hi₁)
    rintro q'' ⟨Sig, hg, hl⟩
    have hl' : ofOrd γ < truncExt (c i₁).1 (q''.label Sig) := hl
    refine ⟨Sig, hg, (lt_or_ge (q''.label Sig) (ofOrd (c i₁).1)).elim
      (fun hlt => by rwa [truncExt_id_of_lt hlt] at hl')
      (fun hge => (ofOrd_lt_ofOrd.mpr hi₁).trans_le hge)⟩

end KnightRealization
end VaughtConjecture.Knight
