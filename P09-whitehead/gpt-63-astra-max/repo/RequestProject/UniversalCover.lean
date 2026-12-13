module

public import RequestProject.Combinatorial

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains.Comb

section
variable {X : Complex2.{u}}

/-! ### The universal cover of a combinatorial two-complex -/
/-! ### The endpoint of an edge path -/

/-- The endpoint of a list of oriented edges read from `a`. -/
@[simp] def endpt (X : Complex2) : X.V → List (X.E × Bool) → X.V
  | a, [] => a
  | _, eb :: t => endpt X (germTgt X.src X.tgt eb) t

theorem endpt_eq_of_isPath {p : List (X.E × Bool)} {a b : X.V}
    (h : IsPath X.src X.tgt p a b) : endpt X a p = b := by
  induction p generalizing a <;> simp_all

theorem endpt_append a p q :
    endpt X a (p ++ q) = endpt X (endpt X a p) q := by
  induction p generalizing a <;> simp_all

/-! ### The vertices of the universal cover -/

variable (X) in
/-- An edge path issued from `x₀`. -/
def PathFrom x₀ :=
  {p : List (X.E × Bool) // IsPath X.src X.tgt p x₀ (endpt X x₀ p)}

variable {x₀ : X.V}

/-- Two paths from `x₀` are equivalent when they are homotopic with fixed endpoints. -/
instance pathFromSetoid X x₀ : Setoid (PathFrom X x₀) where
  r p q := Htpy X x₀ (endpt X x₀ p.1) p.1 q.1
  iseqv := by
    refine ⟨fun p => Htpy.refl _, ?_, ?_⟩
    · intro p q h
      have hq := h.isPath p.2
      have he := endpt_eq_of_isPath hq
      rw [he]
      exact h.symm
    · intro p q r h h'
      have hq := h.isPath p.2
      have he := endpt_eq_of_isPath hq
      rw [he] at h'
      exact h.trans h'

variable (X) in
/-- The vertices of the universal cover: homotopy classes of edge paths from `x₀`. -/
def UV x₀ := Quotient (pathFromSetoid X x₀)

/-- The class of a path from `x₀`. -/
def UV.mk (p : PathFrom X x₀) : UV X x₀ := Quotient.mk _ p

/-- Induction on classes of paths. -/
@[elab_as_elim] theorem UV.ind {motive : UV X x₀ → Prop} (h : ∀ p, motive (UV.mk p)) :
    ∀ c, motive c := Quotient.ind h

theorem UV.sound {p q : PathFrom X x₀} (h : Htpy X x₀ (endpt X x₀ p.1) p.1 q.1) :
    UV.mk p = UV.mk q := Quotient.sound h

/-- The base vertex of the universal cover: the class of the empty path. -/
def UV.base X x₀ : UV X x₀ := UV.mk ⟨[], rfl⟩

/-- The endpoint of (any representative of) a class. -/
def endV (c : UV X x₀) :=
  Quotient.liftOn c (fun p => endpt X x₀ p.1) (by
    intro p q h
    have hq := h.isPath p.2
    exact (endpt_eq_of_isPath hq).symm)

@[simp] theorem endV_mk (p : PathFrom X x₀) : endV (UV.mk p) = endpt X x₀ p.1 := rfl

@[simp] theorem endV_base : endV (UV.base X x₀) = x₀ := rfl

/-! ### Extending a class by an edge -/

theorem endpt_append_single a p eb
    (h : endpt X a p = germSrc X.src X.tgt eb) :
    endpt X a (p ++ [eb]) = germTgt X.src X.tgt eb := by
  simp [endpt_append]

theorem isPath_append_single {p : List (X.E × Bool)} {a : X.V}
    (hp : IsPath X.src X.tgt p a (endpt X a p)) eb
    (h : endpt X a p = germSrc X.src X.tgt eb) :
    IsPath X.src X.tgt (p ++ [eb]) a (endpt X a (p ++ [eb])) := by
  rw [endpt_append_single a p eb h]
  exact isPath_append_iff.mpr ⟨germSrc X.src X.tgt eb, h ▸ hp, isPath_single eb⟩

open Classical in
/-- Appending an oriented edge to a path from `x₀` (the path is left unchanged if the edge
does not start at its endpoint). -/
def extendP (eb : X.E × Bool) (p : PathFrom X x₀) :=
  if h : endpt X x₀ p.1 = germSrc X.src X.tgt eb then ⟨p.1 ++ [eb], isPath_append_single p.2 eb h⟩
  else p

theorem extendP_pos {p : PathFrom X x₀} {eb : X.E × Bool}
    (h : endpt X x₀ p.1 = germSrc X.src X.tgt eb) : (extendP eb p).1 = p.1 ++ [eb] := by
  simp_all [extendP]

theorem extendP_neg {p : PathFrom X x₀} {eb : X.E × Bool}
    (h : ¬ endpt X x₀ p.1 = germSrc X.src X.tgt eb) : (extendP eb p).1 = p.1 := by
  simp_all [extendP]

/-- Appending an oriented edge to a class of paths. -/
def extend (eb : X.E × Bool) (c : UV X x₀) : UV X x₀ :=
  Quotient.map (extendP eb) (by
    intro p q hpq
    have hq := hpq.isPath p.2
    have he := endpt_eq_of_isPath hq
    by_cases h : endpt X x₀ p.1 = germSrc X.src X.tgt eb
    · show Htpy X x₀ (endpt X x₀ (extendP eb p).1) (extendP eb p).1 (extendP eb q).1
      rw [extendP_pos h, extendP_pos (he.trans h), endpt_append_single x₀ p.1 eb h]
      exact Htpy.append_congr (h ▸ p.2) (h ▸ isPath_single eb) hpq (Htpy.refl _)
    · show Htpy X x₀ (endpt X x₀ (extendP eb p).1) (extendP eb p).1 (extendP eb q).1
      rw [extendP_neg h, extendP_neg fun hc => h (he ▸ hc)]
      exact hpq) c

theorem extend_mk (p : PathFrom X x₀) eb :
    extend eb (UV.mk p) = UV.mk (extendP eb p) := rfl

theorem endV_extend {c : UV X x₀} {eb : X.E × Bool} (h : endV c = germSrc X.src X.tgt eb) :
    endV (extend eb c) = germTgt X.src X.tgt eb := by
  induction c using UV.ind <;> simp_all [extend_mk, endV_mk, extendP_pos, endpt_append_single]

/-- Extending by an edge and then by its reverse returns the original class. -/
theorem extend_revGerm {c : UV X x₀} {eb : X.E × Bool} (h : endV c = germSrc X.src X.tgt eb) :
    extend (revGerm eb) (extend eb c) = c := by
  induction c using UV.ind with
  | h p =>
      have h' : endpt X x₀ p.1 = germSrc X.src X.tgt eb := h
      have h1 : endpt X x₀ (extendP eb p).1 = germSrc X.src X.tgt (revGerm eb) := by
        simp_all [extendP_pos, endpt_append_single]
      rw [extend_mk, extend_mk]
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ (extendP (revGerm eb) (extendP eb p)).1)
        (extendP (revGerm eb) (extendP eb p)).1 p.1
      rw [extendP_pos h1, extendP_pos h']
      have hp := h' ▸ p.2
      have hbk : Htpy X (germSrc X.src X.tgt eb) (germSrc X.src X.tgt eb) [eb, revGerm eb] [] := by
        refine Htpy.of_step ⟨?_, rfl, Or.inl ⟨[], [], eb, rfl, rfl⟩⟩
        simp
      have hcongr :=
        Htpy.append_congr hp (by simp) (Htpy.refl _) hbk
      simp_all [endpt_append]

/-- Extending a class by a whole path. -/
def extendList (q : List (X.E × Bool)) (c : UV X x₀) :=
  q.foldl (fun d eb => extend eb d) c

@[simp] theorem extendList_nil (c : UV X x₀) : extendList [] c = c := rfl

@[simp] theorem extendList_cons eb q (c : UV X x₀) :
    extendList (eb :: q) c = extendList q (extend eb c) := rfl

theorem extendList_append q r (c : UV X x₀) :
    extendList (q ++ r) c = extendList r (extendList q c) := by
  induction q generalizing c <;> simp_all

/-- Extending the class of `p` by a path `q` issued from its endpoint gives the class of the
concatenation. -/
theorem extendList_mk : ∀ {q : List (X.E × Bool)} {p r : PathFrom X x₀} {w : X.V},
    IsPath X.src X.tgt q (endpt X x₀ p.1) w → r.1 = p.1 ++ q →
      extendList q (UV.mk p) = UV.mk r := by
  intro q
  induction q with
  | nil =>
      intro p r w _ hr
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ p.1) p.1 r.1
      rw [hr]
      simpa using Htpy.refl p.1
  | cons eb t ih =>
      intro p r w hq hr
      have h' := hq.1
      have hend : endpt X x₀ (extendP eb p).1 = germTgt X.src X.tgt eb := by
        rw [extendP_pos h', endpt_append_single x₀ p.1 eb h']
      rw [extendList_cons, extend_mk]
      refine ih (w := w) ?_ ?_
      · rw [hend]; exact hq.2
      · rw [extendP_pos h', hr]; simp

theorem endV_extendList : ∀ {q : List (X.E × Bool)} {c : UV X x₀} {w : X.V},
    IsPath X.src X.tgt q (endV c) w → endV (extendList q c) = w := by
  intro q
  induction q with
  | nil => simp
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      refine ih ?_
      simp_all [endV_extend]

section
variable (X x₀)

/-! ### The universal cover as a complex -/

/-- The edges of the universal cover: a vertex together with an edge of `X` issued from its
endpoint. -/
def UE := {ce : UV X x₀ × X.E // endV ce.1 = X.src ce.2}

/-- The two-cells of the universal cover: a vertex together with a two-cell of `X` based at
its endpoint. -/
def UF := {cf : UV X x₀ × X.F // endV cf.1 = X.base cf.2}

end

/-- The initial vertex of an edge of the universal cover. -/
def uSrc (ce : UE X x₀) := ce.1.1

/-- The terminal vertex of an edge of the universal cover. -/
def uTgt (ce : UE X x₀) := extend (ce.1.2, true) ce.1.1

/-- The basepoint of a two-cell of the universal cover. -/
def uBase (cf : UF X x₀) := cf.1.1

/-- The lift of an oriented edge at a vertex of the cover. -/
def liftGerm (c : UV X x₀) :
    (eb : X.E × Bool) → endV c = germSrc X.src X.tgt eb → UE X x₀ × Bool
  | (e, true), h => (⟨(c, e), h⟩, true)
  | (e, false), h =>
      (⟨(extend (e, false) c, e), endV_extend h⟩, false)

@[simp] theorem liftGerm_true {c : UV X x₀} {e : X.E}
    h :
    liftGerm c (e, true) h = (⟨(c, e), h⟩, true) := rfl

@[simp] theorem liftGerm_false {c : UV X x₀} {e : X.E}
    h :
    liftGerm c (e, false) h =
      (⟨(extend (e, false) c, e), endV_extend h⟩, false) := rfl

open Classical in
/-- The lift of an edge path at a vertex of the cover. -/
def uLiftPath : List (X.E × Bool) → UV X x₀ → List (UE X x₀ × Bool)
  | [], _ => []
  | eb :: t, c =>
      if h : endV c = germSrc X.src X.tgt eb then
        liftGerm c eb h :: uLiftPath t (extend eb c)
      else []

@[simp] theorem uLiftPath_nil (c : UV X x₀) : uLiftPath [] c = [] := rfl

theorem uLiftPath_cons {eb : X.E × Bool} {t : List (X.E × Bool)} {c : UV X x₀}
    h :
    uLiftPath (eb :: t) c = liftGerm c eb h :: uLiftPath t (extend eb c) := by
  simp_all [uLiftPath]

/-- The attaching path of a two-cell of the universal cover. -/
def uAtt (cf : UF X x₀) :=
  uLiftPath (X.att cf.1.2) cf.1.1

theorem germSrc_liftGerm {c : UV X x₀} {eb : X.E × Bool}
    h :
    germSrc uSrc uTgt (liftGerm c eb h) = c := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      exact extend_revGerm h

theorem germTgt_liftGerm {c : UV X x₀} {eb : X.E × Bool}
    h :
    germTgt uSrc uTgt (liftGerm c eb h) = extend eb c := by
  obtain ⟨e, b⟩ := eb
  cases b <;> rfl

/-- The lift of a path is a path of the cover, from the given vertex to the extended one. -/
theorem isPath_uLiftPath : ∀ q (c : UV X x₀) w,
    IsPath X.src X.tgt q (endV c) w → IsPath uSrc uTgt (uLiftPath q c) c (extendList q c) := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      rw [uLiftPath_cons h, extendList_cons]
      refine ⟨(germSrc_liftGerm h).symm, ?_⟩
      rw [germTgt_liftGerm]
      refine ih (extend eb c) w ?_
      rw [endV_extend h]
      exact hq.2

/-- Extending a class along the attaching loop of a two-cell based at its endpoint returns
the same class: this is exactly the two-cell cancellation. -/
theorem extendList_att {c : UV X x₀} {f : X.F} (h : endV c = X.base f) :
    extendList (X.att f) c = c := by
  induction c using UV.ind with
  | h p =>
      have h' : endpt X x₀ p.1 = X.base f := h
      have hatt := h' ▸ X.att_isLoop f
      have hp :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hatt⟩
      have hend := endpt_eq_of_isPath hp
      refine (extendList_mk (r := ⟨p.1 ++ X.att f, by simp_all⟩) hatt
        rfl).trans ?_
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ (p.1 ++ X.att f)) (p.1 ++ X.att f) p.1
      rw [hend]
      refine Htpy.of_step ⟨hp, h' ▸ p.2, Or.inr ⟨p.1, [], f, ?_, ?_⟩⟩ <;> simp

theorem uAtt_isLoop (cf : UF X x₀) : IsPath uSrc uTgt (uAtt cf) (uBase cf) (uBase cf) := by
  have h := cf.2
  have hatt : IsPath X.src X.tgt (X.att cf.1.2) (endV cf.1.1) (X.base cf.1.2) :=
    h ▸ X.att_isLoop cf.1.2
  have := isPath_uLiftPath (X.att cf.1.2) cf.1.1 (X.base cf.1.2) hatt
  rwa [extendList_att] at this

/-- The lift of a path projects back to the path. -/
theorem map_uLiftPath : ∀ q c w,
    IsPath X.src X.tgt q (endV c) w →
      (uLiftPath q c).map (fun eb => ((eb.1 : UE X x₀).1.2, eb.2)) = q := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      rw [uLiftPath_cons h, List.map_cons, ih (extend eb c) w (by rw [endV_extend h]; exact hq.2)]
      obtain ⟨e, b⟩ := eb
      cases b <;> rfl

section
variable (X x₀)

/-- **The universal cover** of a combinatorial two-complex. -/
def uCover : Complex2 where
  V := UV X x₀
  E := UE X x₀
  F := UF X x₀
  src := uSrc
  tgt := uTgt
  base := uBase
  att := uAtt
  att_isLoop := uAtt_isLoop

/-- The projection of the universal cover to the complex. -/
def univProj : Hom (uCover X x₀) X where
  onV := endV
  onE := fun ce => ce.1.2
  onF := fun cf => cf.1.2
  src_onE := fun ce => ce.2.symm
  tgt_onE := by
    intro ce
    show X.tgt ce.1.2 = endV (extend (ce.1.2, true) ce.1.1)
    have h := ce.2
    simp_all [endV_extend]
  base_onF := fun cf => cf.2.symm
  att_onF := by
    intro cf
    have h := cf.2
    have hatt : IsPath X.src X.tgt (X.att cf.1.2) (endV cf.1.1) (X.base cf.1.2) :=
      h ▸ X.att_isLoop cf.1.2
    exact (map_uLiftPath (X.att cf.1.2) cf.1.1 (X.base cf.1.2) hatt).symm

end

/-! ### The projection is a covering -/

theorem endV_surjective (hX : IsConnected X) : Function.Surjective (endV (x₀ := x₀)) := by
  intro v
  obtain ⟨p, hp⟩ := hX x₀ v
  have he := endpt_eq_of_isPath hp
  exact ⟨UV.mk ⟨p, by simp_all⟩, he⟩

theorem isCovering_univProj (hX : IsConnected X) : IsCovering (univProj X x₀) := by
  refine ⟨endV_surjective hX, ?_, ?_⟩
  · intro c
    constructor
    · rintro ⟨⟨E, b⟩, hE⟩ ⟨⟨E', b'⟩, hE'⟩ heq
      have hpair := congrArg Subtype.val heq
      have hb : b = b' := congrArg Prod.snd hpair
      have he : E.1.2 = E'.1.2 := congrArg Prod.fst hpair
      subst hb
      have hEE : E = E' := by
        cases b with
        | true =>
            have h1 := hE
            have h2 := hE'
            exact Subtype.ext (Prod.ext (h1.trans h2.symm) he)
        | false =>
            have h1 := hE
            have h2 := hE'
            have k1 : E.1.1 = extend (E.1.2, false) c := by
              rw [← h1]
              exact (extend_revGerm (eb := (E.1.2, true)) E.2).symm
            have k2 : E'.1.1 = extend (E'.1.2, false) c := by
              rw [← h2]
              exact (extend_revGerm (eb := (E'.1.2, true)) E'.2).symm
            refine Subtype.ext (Prod.ext ?_ he)
            simp_all
      subst hEE
      rfl
    · rintro ⟨⟨e, b⟩, hb⟩
      cases b with
      | true =>
          have hsrc := hb.symm
          refine ⟨⟨(⟨(c, e), hsrc⟩, true), rfl⟩, ?_⟩
          exact Subtype.ext rfl
      | false =>
          have h := hb.symm
          have hend := endV_extend h
          refine ⟨⟨(⟨(extend (e, false) c, e), hend⟩, false), ?_⟩, ?_⟩
          · exact extend_revGerm h
          · exact Subtype.ext rfl
  · constructor
    · rintro ⟨⟨c, f⟩, h⟩ ⟨⟨c', f'⟩, h'⟩ heq
      have hpair : (f, c) = (f', c') := congrArg Subtype.val heq
      simp_all
    · rintro ⟨⟨f, c⟩, h⟩
      exact ⟨⟨(c, f), h.symm⟩, rfl⟩

theorem isConnected_univCover : IsConnected (uCover X x₀) := by
  -- every vertex is joined to the base vertex
  have key : ∀ c : UV X x₀, ∃ l : List ((uCover X x₀).E × Bool),
      IsPath (uCover X x₀).src (uCover X x₀).tgt l (UV.base X x₀) c := by
    intro c
    induction c using UV.ind with
    | h p =>
        have hp := p.2
        refine ⟨uLiftPath p.1 (UV.base X x₀), ?_⟩
        have hlift := isPath_uLiftPath p.1 (UV.base X x₀) (endpt X x₀ p.1) hp
        have hext : extendList p.1 (UV.base X x₀) = UV.mk p :=
          extendList_mk hp (by simp)
        rwa [hext] at hlift
  intro c d
  obtain ⟨l, hl⟩ := key c
  obtain ⟨m, hm⟩ := key d
  refine ⟨revPath l ++ m, ?_⟩
  exact isPath_append_iff.mpr
    ⟨UV.base X x₀, isPath_revPath hl, hm⟩

/-! ### The cover is simply connected -/

/-- Lifting is additive along concatenation. -/
theorem uLiftPath_append : ∀ l m (c : UV X x₀)
    w, IsPath X.src X.tgt l (endV c) w →
      uLiftPath (l ++ m) c = uLiftPath l c ++ uLiftPath m (extendList l c) := by
  intro l
  induction l with
  | nil => intro m c w _; rfl
  | cons eb t ih =>
      intro m c w hl
      have h := hl.1
      rw [List.cons_append, uLiftPath_cons, uLiftPath_cons h, extendList_cons,
        ih m (extend eb c) w (by rw [endV_extend h]; exact hl.2)]
      rfl

/-- Homotopic paths extend a class in the same way. -/
theorem extendList_htpy {c : UV X x₀} {l l' : List (X.E × Bool)} {w : X.V}
    (hl : IsPath X.src X.tgt l (endV c) w) (h : Htpy X (endV c) w l l') :
    extendList l c = extendList l' c := by
  induction c using UV.ind with
  | h p =>
      have hl' := h.isPath hl
      have hpl :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hl⟩
      have hpl' :=
        isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hl'⟩
      have hend := endpt_eq_of_isPath hpl
      have hend' := endpt_eq_of_isPath hpl'
      rw [extendList_mk (p := p) (r := ⟨p.1 ++ l, by simp_all⟩) hl rfl,
        extendList_mk (p := p) (r := ⟨p.1 ++ l', by simp_all⟩) hl' rfl]
      refine Quotient.sound ?_
      show Htpy X x₀ (endpt X x₀ (p.1 ++ l)) (p.1 ++ l) (p.1 ++ l')
      rw [hend]
      exact Htpy.append_congr p.2 hl (Htpy.refl _) h

/-- Lifting turns an elementary homotopy of the base into a homotopy of the cover. -/
theorem htpy_step_uLiftPath {c : UV X x₀} {l l' : List (X.E × Bool)} {w : X.V}
    (hstep : Step X (endV c) w l l') :
    Htpy (uCover X x₀) c (extendList l c) (uLiftPath l c) (uLiftPath l' c) := by
  obtain ⟨hl, hl', hc⟩ := hstep
  have hext :=
    (extendList_htpy hl (Htpy.of_step ⟨hl, hl', hc⟩)).symm
  have hpath := isPath_uLiftPath l c w hl
  have hpath' : IsPath (uCover X x₀).src (uCover X x₀).tgt (uLiftPath l' c) c
      (extendList l c) := by
    rw [← hext]; exact isPath_uLiftPath l' c w hl'
  rcases hc with ⟨p, q, eb, hleq, hl'eq⟩ | ⟨p, q, f, hleq, hl'eq⟩
  · subst hleq; subst hl'eq
    obtain ⟨b₁, hp, hrest⟩ := isPath_append_iff.mp hl
    have hc₁ := endV_extendList hp
    set c₁ := extendList p c with hc₁def
    have h₁ : endV c₁ = germSrc X.src X.tgt eb := by simp_all
    have h₂ : endV (extend eb c₁) = germSrc X.src X.tgt (revGerm eb) := by
      simp_all [endV_extend]
    have hrev : liftGerm (extend eb c₁) (revGerm eb) h₂
        = revGerm (X := uCover X x₀) (liftGerm c₁ eb h₁) := by
      obtain ⟨e, bb⟩ := eb
      cases bb with
      | true =>
          refine Prod.ext ?_ rfl
          refine Subtype.ext (Prod.ext ?_ rfl)
          exact extend_revGerm h₁
      | false =>
          rfl
    refine Htpy.of_step ⟨hpath, hpath', Or.inl ⟨uLiftPath p c, uLiftPath q c₁,
      liftGerm c₁ eb h₁, ?_, ?_⟩⟩
    · rw [uLiftPath_append p (eb :: revGerm eb :: q) c b₁ hp, ← hc₁def,
        uLiftPath_cons, uLiftPath_cons h₂, hrev, extend_revGerm h₁]
    · simp [uLiftPath_append p q c b₁ hp, hc₁def]
  · subst hleq; subst hl'eq
    by_cases hnil : X.att f = []
    · -- a two-cell with empty attaching path cancels nothing
      simpa [hnil] using Htpy.refl _
    · obtain ⟨g, t, hgt⟩ : ∃ g t, X.att f = g :: t := by
        cases hc : X.att f <;> simp_all
      obtain ⟨b₂, hpa, hq⟩ := isPath_append_iff.mp hl
      obtain ⟨b₁, hp, hatt⟩ := isPath_append_iff.mp hpa
      have hc₁ := endV_extendList hp
      set c₁ := extendList p c with hc₁def
      have hb₁ : b₁ = X.base f := by
        have h1 : b₁ = germSrc X.src X.tgt g := by
          simp_all
        have h2 : X.base f = germSrc X.src X.tgt g := by
          have h := X.att_isLoop f; simp_all
        simp_all
      have hbase : endV c₁ = X.base f := by simp_all
      have hattpath : IsPath X.src X.tgt (X.att f) (endV c₁) (X.base f) := by
        rw [hbase]; exact X.att_isLoop f
      have hpq :=
        isPath_append_iff.mpr ⟨b₁, hp, hc₁ ▸ hattpath⟩
      have hextpa : extendList (p ++ X.att f) c = c₁ := by
        rw [extendList_append, ← hc₁def, extendList_att hbase]
      refine Htpy.of_step ⟨hpath, hpath', Or.inr ⟨uLiftPath p c, uLiftPath q c₁,
        ⟨(c₁, f), hbase⟩, ?_, ?_⟩⟩
      · rw [uLiftPath_append (p ++ X.att f) q c (X.base f) hpq, hextpa,
          uLiftPath_append p (X.att f) c b₁ hp, ← hc₁def]
        rfl
      · simp [uLiftPath_append p q c b₁ hp, hc₁def]

/-- **Lifting is compatible with homotopy**: homotopic paths of the base have homotopic
lifts. -/
theorem htpy_uLiftPath {c : UV X x₀} {q q' : List (X.E × Bool)} {w : X.V}
    (hq : IsPath X.src X.tgt q (endV c) w) (h : Htpy X (endV c) w q q') :
    Htpy (uCover X x₀) c (extendList q c) (uLiftPath q c) (uLiftPath q' c) := by
  induction h with
  | refl => exact Htpy.refl _
  | @tail m m' hstep hlast ih =>
      have hm := Htpy.isPath hstep hq
      have hextm := (extendList_htpy hq hstep).symm
      refine ih.trans ?_
      rcases hlast with hs | hs
      · have := htpy_step_uLiftPath hs
        simp_all
      · have hm' := hs.1
        have hextm' :=
          (extendList_htpy hm' (Htpy.of_step hs)).trans hextm
        have := htpy_step_uLiftPath hs
        simpa [hextm'] using this.symm

/-- **Unique path lifting**: a path of the cover is the lift of its projection. -/
theorem eq_uLiftPath_of_isPath : ∀ L c d,
    IsPath (uCover X x₀).src (uCover X x₀).tgt L c d →
      L = uLiftPath (mapPath (univProj X x₀) L) c := by
  intro L
  induction L with
  | nil => intro c d _; rfl
  | cons Eb T ih =>
      rintro c d ⟨hc, hrest⟩
      obtain ⟨E, b⟩ := Eb
      have hE := E.2
      cases b with
      | true =>
          have hcE : c = E.1.1 := hc
          have h : endV c = germSrc X.src X.tgt (E.1.2, true) := by rw [hcE]; exact hE
          have hlift : liftGerm c (E.1.2, true) h = (E, true) := by
            refine Prod.ext ?_ rfl
            exact Subtype.ext (Prod.ext hcE rfl)
          have hnext : extend (E.1.2, true) c
              = germTgt (uCover X x₀).src (uCover X x₀).tgt (E, true) := by
            show extend (E.1.2, true) c = extend (E.1.2, true) E.1.1
            rw [hcE]
          erw [uLiftPath_cons h, hlift, hnext]
          congr 1
          exact ih _ d hrest
      | false =>
          have hcE : c = extend (E.1.2, true) E.1.1 := hc
          have hEc : extend (E.1.2, false) c = E.1.1 := by
            rw [hcE]
            exact extend_revGerm (eb := (E.1.2, true)) hE
          have h : endV c = germSrc X.src X.tgt (E.1.2, false) := by
            rw [hcE, endV_extend (c := E.1.1) (eb := (E.1.2, true)) hE]
            rfl
          have hlift : liftGerm c (E.1.2, false) h = (E, false) := by
            refine Prod.ext ?_ rfl
            exact Subtype.ext (Prod.ext hEc rfl)
          have hnext := hEc
          erw [uLiftPath_cons h, hlift, hnext]
          congr 1
          exact ih _ d hrest

/-- **The universal cover is simply connected.** -/
theorem simplyConnected_univCover : SimplyConnected (uCover X x₀) := by
  intro c L hL
  -- `L` is the lift of its projection
  set q := mapPath (univProj X x₀) L with hqdef
  have hLq := eq_uLiftPath_of_isPath L c c hL
  have hq : IsPath X.src X.tgt q (endV c) (endV c) := isPath_mapPath (univProj X x₀) hL
  -- the lift of `q` ends where `L` ends, that is at `c`
  have hext : extendList q c = c := by
    have h1 := endpt_eq_of_isPath hL
    have h2 : endpt (uCover X x₀) c L = extendList q c := by
      rw [hLq]
      exact endpt_eq_of_isPath (isPath_uLiftPath q c (endV c) hq)
    grind
  -- hence `q` is null-homotopic downstairs
  have hnull : Htpy X (endV c) (endV c) q [] := by
    induction c using UV.ind with
    | h p =>
        have hv : endV (UV.mk p) = endpt X x₀ p.1 := rfl
        have hpq :=
          isPath_append_iff.mpr ⟨endpt X x₀ p.1, p.2, hq⟩
        have hendpq := endpt_eq_of_isPath hpq
        have hclass : UV.mk ⟨p.1 ++ q, by rw [hendpq]; exact hpq⟩ = UV.mk p := by
          rw [← extendList_mk (p := p) (r := ⟨p.1 ++ q, by rw [hendpq]; exact hpq⟩) hq rfl]
          exact hext
        have h1 : Htpy X x₀ (endpt X x₀ p.1) (p.1 ++ q) p.1 := by
          have := Quotient.exact hclass
          show Htpy X x₀ (endpt X x₀ p.1) (p.1 ++ q) p.1
          have h' : Htpy X x₀ (endpt X x₀ (p.1 ++ q)) (p.1 ++ q) p.1 := this
          rwa [hendpq] at h'
        set v := endpt X x₀ p.1 with hvdef
        have hrp := isPath_revPath p.2
        have hA :=
          Htpy.append_congr hrp hpq (Htpy.refl _) h1
        have hB := htpy_revPath_append p.2
        have hC :=
          Htpy.append_congr (isPath_append_iff.mpr ⟨x₀, hrp, p.2⟩) hq hB (Htpy.refl _)
        have hD : (revPath p.1 ++ p.1) ++ q = revPath p.1 ++ (p.1 ++ q) := by simp
        have hqA : Htpy X v v q (revPath p.1 ++ (p.1 ++ q)) := by
          simpa using hC.symm
        exact (hqA.trans hA).trans hB
  -- and therefore so is `L` upstairs
  have := htpy_uLiftPath hq hnull
  rw [hext] at this
  rw [hLq]
  exact this

/-! ### The deck action -/

/-- Concatenating a loop at `x₀` in front of a path from `x₀`. -/
def deckP (g : Loop X x₀) (p : PathFrom X x₀) : PathFrom X x₀ :=
  ⟨g.1 ++ p.1, by
    have hend : endpt X x₀ (g.1 ++ p.1) = endpt X x₀ p.1 := by
      rw [endpt_append, endpt_eq_of_isPath g.2]
    rw [hend]
    exact isPath_append_iff.mpr ⟨x₀, g.2, p.2⟩⟩

theorem endpt_deckP g (p : PathFrom X x₀) :
    endpt X x₀ (deckP g p).1 = endpt X x₀ p.1 := by
  erw [endpt_append, endpt_eq_of_isPath g.2]

/-- The action of the fundamental group on the vertices of the universal cover. -/
def deckV (γ : Pi1 X x₀) (c : UV X x₀) : UV X x₀ :=
  Quotient.map₂ deckP (by
    intro g g' hg p p' hp
    show Htpy X x₀ (endpt X x₀ (deckP g p).1) (deckP g p).1 (deckP g' p').1
    rw [endpt_deckP]
    exact Htpy.append_congr g.2 p.2 hg hp) γ c

@[simp] theorem endV_deckV γ (c : UV X x₀) : endV (deckV γ c) = endV c := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p => exact endpt_deckP g p

theorem deckV_one c : deckV (1 : Pi1 X x₀) c = c := by
  induction c using UV.ind <;> rfl

theorem deckV_mul γ δ (c : UV X x₀) :
    deckV (γ * δ) c = deckV γ (deckV δ c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction δ using Quotient.ind with
      | _ g' =>
          induction c using UV.ind with
          | h p =>
              refine Quotient.sound ?_
              show Htpy X x₀ (endpt X x₀ ((g.1 ++ g'.1) ++ p.1)) ((g.1 ++ g'.1) ++ p.1)
                (g.1 ++ (g'.1 ++ p.1))
              simpa using
                Htpy.refl
                  ((g.1 ++ g'.1) ++ p.1)

theorem extend_deckV γ eb (c : UV X x₀) :
    extend eb (deckV γ c) = deckV γ (extend eb c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p =>
          have hl : (extendP eb (deckP g p)).1 = (deckP g (extendP eb p)).1 := by
            by_cases h : endpt X x₀ p.1 = germSrc X.src X.tgt eb
            · have h' : endpt X x₀ (deckP g p).1 = germSrc X.src X.tgt eb := by
                simp_all [endpt_deckP]
              rw [extendP_pos h']
              show (g.1 ++ p.1) ++ [eb] = g.1 ++ (extendP eb p).1
              simp_all [extendP_pos]
            · have h' : ¬ endpt X x₀ (deckP g p).1 = germSrc X.src X.tgt eb := by
                simp_all [endpt_deckP]
              rw [extendP_neg h']
              show (deckP g p).1 = g.1 ++ (extendP eb p).1
              rw [extendP_neg h]
              rfl
          refine Quotient.sound ?_
          show Htpy X x₀ (endpt X x₀ (extendP eb (deckP g p)).1) (extendP eb (deckP g p)).1
            (deckP g (extendP eb p)).1
          rw [hl]
          exact Htpy.refl _

/-- The action of the fundamental group on the edges of the universal cover. -/
def deckE (γ : Pi1 X x₀) (E : UE X x₀) : UE X x₀ :=
  ⟨(deckV γ E.1.1, E.1.2), by simpa using E.2⟩

/-- The action of the fundamental group on the two-cells of the universal cover. -/
def deckF (γ : Pi1 X x₀) (F : UF X x₀) : UF X x₀ :=
  ⟨(deckV γ F.1.1, F.1.2), by simpa using F.2⟩

theorem liftGerm_deckV {c : UV X x₀} {eb : X.E × Bool} γ
    h h' :
    liftGerm (deckV γ c) eb h' = (deckE γ (liftGerm c eb h).1, (liftGerm c eb h).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      refine Subtype.ext (Prod.ext ?_ rfl)
      exact extend_deckV γ (e, false) c

theorem uLiftPath_deckV γ : ∀ q (c : UV X x₀) w,
    IsPath X.src X.tgt q (endV c) w →
      uLiftPath q (deckV γ c) = (uLiftPath q c).map fun Eb => (deckE γ Eb.1, Eb.2) := by
  intro q
  induction q with
  | nil => intro c w _; rfl
  | cons eb t ih =>
      intro c w hq
      have h := hq.1
      have h' : endV (deckV γ c) = germSrc X.src X.tgt eb := by rw [endV_deckV]; exact h
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons, liftGerm_deckV,
        extend_deckV,
        ih (extend eb c) w (by rw [endV_extend h]; exact hq.2)]

variable (X x₀) in
/-- The deck action of `π₁(X, x₀)` on the universal cover, by concatenation on the left. -/
def univDeck : DeckAction (uCover X x₀) (Pi1 X x₀) where
  smulV := deckV
  smulE := deckE
  smulF := deckF
  one_smulV := deckV_one
  mul_smulV := deckV_mul
  one_smulE := fun E => Subtype.ext (Prod.ext (deckV_one E.1.1) rfl)
  mul_smulE := fun γ δ E => Subtype.ext (Prod.ext (deckV_mul γ δ E.1.1) rfl)
  one_smulF := fun F => Subtype.ext (Prod.ext (deckV_one F.1.1) rfl)
  mul_smulF := fun γ δ F => Subtype.ext (Prod.ext (deckV_mul γ δ F.1.1) rfl)
  src_smul := fun _ _ => rfl
  tgt_smul := fun γ E => extend_deckV γ (E.1.2, true) E.1.1
  base_smul := fun _ _ => rfl
  att_smul := by
    intro γ F
    show uLiftPath (X.att F.1.2) (deckV γ F.1.1) = _
    have hbase := F.2
    have hatt : IsPath X.src X.tgt (X.att F.1.2) (endV F.1.1) (X.base F.1.2) := by
      rw [hbase]; exact X.att_isLoop F.1.2
    exact uLiftPath_deckV γ (X.att F.1.2) F.1.1 (X.base F.1.2) hatt

/-- **The universal cover is a regular cover with deck group `π₁(X, x₀)`.** -/
theorem isRegular_univProj : IsRegular (univProj X x₀) (univDeck X x₀) := by
  constructor
  · intro γ c
    exact endV_deckV γ c
  · intro c d hcd
    induction c using UV.ind with
    | h p =>
        induction d using UV.ind with
        | h r =>
            have hv : endpt X x₀ p.1 = endpt X x₀ r.1 := hcd
            have hvp : IsPath X.src X.tgt p.1 x₀ (endpt X x₀ r.1) := by grind
            have hrev := isPath_revPath hvp
            have hrp :=
              isPath_append_iff.mpr ⟨endpt X x₀ r.1, r.2, hrev⟩
            refine ⟨Quotient.mk _ ⟨r.1 ++ revPath p.1, hrp⟩, ?_, ?_⟩
            · -- the translate of `p` by this loop is `r`
              refine Quotient.sound ?_
              show Htpy X x₀ (endpt X x₀ ((r.1 ++ revPath p.1) ++ p.1))
                ((r.1 ++ revPath p.1) ++ p.1) r.1
              have hend : endpt X x₀ ((r.1 ++ revPath p.1) ++ p.1) = endpt X x₀ r.1 := by
                rw [endpt_append, endpt_eq_of_isPath hrp]
                exact hv
              rw [hend]
              have hB :=
                htpy_revPath_append hvp
              have hA :=
                Htpy.append_congr r.2 (isPath_append_iff.mpr ⟨x₀, hrev, hvp⟩) (Htpy.refl _) hB
              simp_all
            · -- uniqueness
              rintro γ hγ
              induction γ using Quotient.ind with
              | _ g =>
                  refine Quotient.sound ?_
                  show Htpy X x₀ x₀ g.1 (r.1 ++ revPath p.1)
                  have hg : Htpy X x₀ (endpt X x₀ (g.1 ++ p.1)) (g.1 ++ p.1) r.1 :=
                    Quotient.exact hγ
                  have hgp :=
                    isPath_append_iff.mpr ⟨x₀, g.2, hvp⟩
                  have hend :=
                    endpt_eq_of_isPath hgp
                  rw [hend] at hg
                  -- append `revPath p` on the right
                  have h1 :=
                    Htpy.append_congr hgp hrev hg (Htpy.refl _)
                  have h2 :=
                    Htpy.append_congr g.2 (isPath_append_iff.mpr ⟨endpt X x₀ r.1, hvp, hrev⟩)
                      (Htpy.refl _) (htpy_append_revPath hvp)
                  have hassoc : (g.1 ++ p.1) ++ revPath p.1 = g.1 ++ (p.1 ++ revPath p.1) := by
                    simp
                  rw [hassoc] at h1
                  have h3 : Htpy X x₀ x₀ g.1 (g.1 ++ (p.1 ++ revPath p.1)) := by
                    simpa using h2.symm
                  exact h3.trans h1

end

/-! ### Lifting of edge paths and homotopies along a combinatorial covering -/
/-! ### Endpoints of edge paths -/

theorem isPath_start_eq {V E : Type*} {src tgt : E → V} {l : List (E × Bool)} {a a' b b' : V}
    (h : IsPath src tgt l a b) (h' : IsPath src tgt l a' b') (hl : l ≠ []) : a = a' := by
  cases l <;> simp_all

theorem isPath_endpoint_eq {V E : Type*} {src tgt : E → V} {l : List (E × Bool)} {a b b' : V}
    (h : IsPath src tgt l a b) (h' : IsPath src tgt l a b') : b = b' := by
  induction l generalizing a <;> aesop

section
variable {X Y : Complex2.{u}} {p : Hom X Y}

/-! ### Lifting germs -/

/-- Unique lifting of an oriented edge issued from a vertex of the base. -/
theorem exists_unique_liftGerm (hcov : IsCovering p) a {eb : Y.E × Bool}
    (h : germSrc Y.src Y.tgt eb = p.onV a) :
    ∃! x : X.E × Bool, germSrc X.src X.tgt x = a ∧ (p.onE x.1, x.2) = eb := by
  obtain ⟨hinj, hsurj⟩ := hcov.germ a
  obtain ⟨x, hx⟩ := hsurj ⟨eb, h⟩
  refine ⟨x.1, ⟨x.2, congrArg Subtype.val hx⟩, ?_⟩
  rintro y ⟨hy1, hy2⟩
  have hmap : germMap p a ⟨y, hy1⟩ = germMap p a x := by
    apply Subtype.ext
    rw [hx]
    exact hy2
  grind

/-- Two germs at the same vertex with the same image agree. -/
theorem liftGerm_unique (hcov : IsCovering p) {a : X.V} {x y : X.E × Bool}
    (hx : germSrc X.src X.tgt x = a) (hy : germSrc X.src X.tgt y = a)
    (h : (p.onE x.1, x.2) = (p.onE y.1, y.2)) : x = y := by
  have hs : germSrc Y.src Y.tgt (p.onE x.1, x.2) = p.onV a := by
    simp_all [germSrc_onE]
  obtain ⟨z, -, hz⟩ := exists_unique_liftGerm hcov a hs
  grind

/-- The projection of the reverse of a germ is the reverse of its projection. -/
theorem onE_revGerm (p : Hom X Y) x :
    (p.onE (revGerm x).1, (revGerm x).2)
      = revGerm (p.onE x.1, x.2) := rfl

/-! ### Lifting two-cells -/

/-- Unique lifting of a two-cell with a prescribed lift of its basepoint. -/
theorem exists_unique_liftCell (hcov : IsCovering p) f {v : X.V}
    (hv : Y.base f = p.onV v) : ∃! g : X.F, p.onF g = f ∧ X.base g = v := by
  obtain ⟨hinj, hsurj⟩ := hcov.cell
  obtain ⟨g, hg⟩ := hsurj ⟨(f, v), hv⟩
  have hg' : (p.onF g, X.base g) = (f, v) := congrArg Subtype.val hg
  refine ⟨g, ⟨congrArg Prod.fst hg', congrArg Prod.snd hg'⟩, ?_⟩
  rintro g' ⟨h1, h2⟩
  refine hinj (Subtype.ext ?_)
  show (p.onF g', X.base g') = (p.onF g, X.base g)
  rw [hg', h1, h2]

theorem mapPath_att g : mapPath p (X.att g) = Y.att (p.onF g) := (p.att_onF g).symm

/-! ### Lifting paths -/

/-- **Path lifting**: every edge path of the base issued from `p a` lifts to an edge path
issued from `a`. -/
theorem exists_liftPathAt (hcov : IsCovering p) :
    ∀ l a b, IsPath Y.src Y.tgt l (p.onV a) b →
      ∃ (m : List (X.E × Bool)) (c : X.V), IsPath X.src X.tgt m a c ∧ mapPath p m = l := by
  intro l
  induction l with
  | nil => intro a b _; exact ⟨[], a, rfl, rfl⟩
  | cons eb l ih =>
      intro a b hl
      obtain ⟨ha, hrest⟩ := hl
      obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := exists_unique_liftGerm hcov a ha.symm
      have hstep : p.onV (germTgt X.src X.tgt x) = germTgt Y.src Y.tgt eb := by
        rw [← hx2, germTgt_onE]
      obtain ⟨m, c, hm, hmap⟩ := ih (germTgt X.src X.tgt x) b (by rw [hstep]; exact hrest)
      refine ⟨x :: m, c, ⟨hx1.symm, hm⟩, ?_⟩
      show (p.onE x.1, x.2) :: mapPath p m = eb :: l
      rw [hx2, hmap]

/-- **Uniqueness of lifts**: two lifts of the same edge path with the same initial vertex
coincide. -/
theorem liftPath_unique (hcov : IsCovering p) :
    ∀ m m' a b b', IsPath X.src X.tgt m a b →
      IsPath X.src X.tgt m' a b' → mapPath p m = mapPath p m' → m = m' := by
  intro m
  induction m with
  | nil =>
      intro m' _ _ _ _ _ hmap
      exact (List.map_eq_nil_iff.mp hmap.symm).symm
  | cons x m ih =>
      intro m' a b b' hm hm' hmap
      cases m' with
      | nil => exact absurd hmap (by simp [mapPath])
      | cons y m' =>
          have hxy : (p.onE x.1, x.2) = (p.onE y.1, y.2) := by
            have h := congrArg List.head? hmap
            simpa [mapPath] using h
          have hx := liftGerm_unique hcov hm.1.symm hm'.1.symm hxy
          subst hx
          have htail : mapPath p m = mapPath p m' := by
            have h := congrArg List.tail hmap
            exact h
          rw [ih m' (germTgt X.src X.tgt x) b b' hm.2 hm'.2 htail]

/-- The lift of the attaching path of a two-cell issued from a lift of its basepoint is the
attaching path of the lifted two-cell. -/
theorem eq_att_of_lift (hcov : IsCovering p) {A : List (X.E × Bool)} {v w : X.V} {g : X.F}
    (hA : IsPath X.src X.tgt A v w) (hg : X.base g = v)
    (hmap : mapPath p A = Y.att (p.onF g)) : A = X.att g := by
  refine liftPath_unique hcov A (X.att g) v w (X.base g) hA (hg ▸ X.att_isLoop g) ?_
  rw [hmap, mapPath_att]

/-! ### Lifting elementary cancellations -/

theorem lift_cancels (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l' : List (Y.E × Bool)}
    (hc : Cancels Y (mapPath p m) l') :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l' ∧ Htpy X a c m m' := by
  rcases hc with ⟨P, Q, x, hl, hl'⟩ | ⟨P, Q, f, hl, hl'⟩
  · -- deleting a backtrack
    obtain ⟨M₁, M₂, hsplit, hM₁, hM₂⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨u, M₃, hM₂eq, hu, hM₃⟩ := List.map_eq_cons_iff.mp hM₂
    obtain ⟨w, Q', hM₃eq, hw, hQ'⟩ := List.map_eq_cons_iff.mp hM₃
    subst hM₃eq; subst hM₂eq; subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hQ'' : mapPath p Q' = Q := hQ'
    obtain ⟨v, hP, hu1, hw1, hQpath⟩ :
        ∃ v, IsPath X.src X.tgt M₁ a v ∧ v = germSrc X.src X.tgt u ∧
          germTgt X.src X.tgt u = germSrc X.src X.tgt w ∧
          IsPath X.src X.tgt Q' (germTgt X.src X.tgt w) c := by
      obtain ⟨v, hP, hrest⟩ := isPath_append_iff.mp hm
      exact ⟨v, hP, hrest.1, hrest.2.1, hrest.2.2⟩
    have hwrev : w = revGerm u := by
      refine liftGerm_unique hcov hw1.symm (by rw [germSrc_revGerm]) ?_
      rw [hw, onE_revGerm, ← hu]
    have hQstart : germTgt X.src X.tgt w = v := by
      rw [hwrev, germTgt_revGerm, ← hu1]
    have hpath' :=
      isPath_append_iff.mpr ⟨v, hP, by rw [← hQstart]; exact hQpath⟩
    refine ⟨M₁ ++ Q', hpath', ?_, ?_⟩
    · rw [hl', mapPath_append, hM₁', hQ'']
    · refine Htpy.of_step ⟨hm, hpath', Or.inl ⟨M₁, Q', u, ?_, rfl⟩⟩
      rw [hwrev]
  · -- deleting the attaching path of a two-cell
    obtain ⟨W, Q', hsplit, hW, hQ'⟩ := List.map_eq_append_iff.mp hl
    obtain ⟨M₁, A, hWeq, hM₁, hA⟩ := List.map_eq_append_iff.mp hW
    subst hWeq; subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hA' : mapPath p A = Y.att f := hA
    have hQ'' : mapPath p Q' = Q := hQ'
    obtain ⟨w, hWpath, hQpath⟩ := isPath_append_iff.mp hm
    obtain ⟨v, hM₁path, hApath⟩ := isPath_append_iff.mp hWpath
    rcases eq_or_ne A [] with hA0 | hA0
    · subst hA0
      have hvw := hApath
      subst hvw
      refine ⟨M₁ ++ Q', isPath_append_iff.mpr ⟨v, hM₁path, hQpath⟩, ?_, ?_⟩
      · rw [hl', mapPath_append, hM₁', hQ'']
      · have hmeq : M₁ ++ [] ++ Q' = M₁ ++ Q' := by simp
        rw [hmeq]
        exact Htpy.refl _
    · have hattne : Y.att f ≠ [] := by
        rw [← hA']
        simpa [mapPath] using hA0
      have himg : IsPath Y.src Y.tgt (Y.att f) (p.onV v) (p.onV w) := by
        have h := isPath_mapPath p hApath
        rwa [hA'] at h
      have hbase := isPath_start_eq (Y.att_isLoop f) himg hattne
      obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := exists_unique_liftCell hcov f hbase
      have hAg : A = X.att g := by
        refine eq_att_of_lift hcov hApath hg2 ?_
        rw [hA', hg1]
      have hwv : w = v := by
        have hloop : IsPath X.src X.tgt A v v := by
          rw [hAg]
          exact hg2 ▸ X.att_isLoop g
        exact isPath_endpoint_eq hApath hloop
      subst hwv
      have hpath' :=
        isPath_append_iff.mpr ⟨w, hM₁path, hQpath⟩
      refine ⟨M₁ ++ Q', hpath', ?_, ?_⟩
      · rw [hl', mapPath_append, hM₁', hQ'']
      · refine Htpy.of_step ⟨hm, hpath', Or.inr ⟨M₁, Q', g, ?_, rfl⟩⟩
        rw [hAg]

theorem lift_uncancels (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l : List (Y.E × Bool)}
    (hpath : IsPath Y.src Y.tgt l (p.onV a) (p.onV c))
    (hc : Cancels Y l (mapPath p m)) :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l ∧ Htpy X a c m m' := by
  rcases hc with ⟨P, Q, x, hl, hl'⟩ | ⟨P, Q, f, hl, hl'⟩
  · -- inserting a backtrack
    obtain ⟨M₁, Q', hsplit, hM₁, hQ'⟩ := List.map_eq_append_iff.mp hl'
    subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hQ'' : mapPath p Q' = Q := hQ'
    obtain ⟨v, hM₁path, hQpath⟩ := isPath_append_iff.mp hm
    have hPimg : IsPath Y.src Y.tgt P (p.onV a) (p.onV v) := by
      have h := isPath_mapPath p hM₁path
      rwa [hM₁'] at h
    have hxsrc : germSrc Y.src Y.tgt x = p.onV v := by
      subst hl
      obtain ⟨b₁, hPpath, hrest⟩ := isPath_append_iff.mp hpath
      have hb₁ := isPath_endpoint_eq hPpath hPimg
      rw [← hb₁]
      exact hrest.1.symm
    obtain ⟨u, ⟨hu1, hu2⟩, -⟩ := exists_unique_liftGerm hcov v hxsrc
    have hQstart : germTgt X.src X.tgt (revGerm u) = v := by
      rw [germTgt_revGerm, hu1]
    have hpath' : IsPath X.src X.tgt (M₁ ++ u :: revGerm u :: Q') a c := by
      refine isPath_append_iff.mpr ⟨v, hM₁path, ?_, ?_, ?_⟩
      · exact hu1.symm
      · rw [germSrc_revGerm]
      · rw [hQstart]; exact hQpath
    refine ⟨M₁ ++ u :: revGerm u :: Q', hpath', ?_, ?_⟩
    · have hmid : mapPath p (u :: revGerm u :: Q') = x :: revGerm x :: Q := by
        show (p.onE u.1, u.2) ::
          (p.onE (revGerm u).1, (revGerm u).2) :: mapPath p Q' = _
        rw [hQ'', hu2, onE_revGerm, hu2]
      rw [hl, mapPath_append, hM₁', hmid]
    · refine (Htpy.of_step ⟨hpath', hm, Or.inl ⟨M₁, Q', u, rfl, rfl⟩⟩).symm
  · -- inserting the attaching path of a two-cell
    obtain ⟨M₁, Q', hsplit, hM₁, hQ'⟩ := List.map_eq_append_iff.mp hl'
    subst hsplit
    have hM₁' : mapPath p M₁ = P := hM₁
    have hQ'' : mapPath p Q' = Q := hQ'
    obtain ⟨v, hM₁path, hQpath⟩ := isPath_append_iff.mp hm
    have hPimg : IsPath Y.src Y.tgt P (p.onV a) (p.onV v) := by
      have h := isPath_mapPath p hM₁path
      rwa [hM₁'] at h
    rcases eq_or_ne (Y.att f) [] with hA0 | hA0
    · refine ⟨M₁ ++ Q', hm, ?_, Htpy.refl _⟩
      rw [hl, hA0, mapPath_append, hM₁', hQ'']
      simp
    · have hbase : Y.base f = p.onV v := by
        subst hl
        obtain ⟨b₂, hPA, -⟩ := isPath_append_iff.mp hpath
        obtain ⟨b₁, hPpath, hattpath⟩ := isPath_append_iff.mp hPA
        have hb₁ := isPath_endpoint_eq hPpath hPimg
        rw [← hb₁]
        exact isPath_start_eq (Y.att_isLoop f) hattpath hA0
      obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := exists_unique_liftCell hcov f hbase
      have hgloop := hg2 ▸ X.att_isLoop g
      have hpath' :=
        isPath_append_iff.mpr ⟨v, isPath_append_iff.mpr ⟨v, hM₁path, hgloop⟩, hQpath⟩
      refine ⟨M₁ ++ X.att g ++ Q', hpath', ?_, ?_⟩
      · rw [hl, mapPath_append, mapPath_append, hM₁', hQ'', mapPath_att, hg1]
      · exact (Htpy.of_step ⟨hpath', hm, Or.inr ⟨M₁, Q', g, rfl, rfl⟩⟩).symm

/-! ### Homotopy lifting -/

/-- **Homotopy lifting**: a homotopy of the projection of a lifted path is covered by a
homotopy of the lift, with the same endpoints. -/
theorem lift_htpy (hcov : IsCovering p) {a c : X.V} {m : List (X.E × Bool)}
    (hm : IsPath X.src X.tgt m a c) {l' : List (Y.E × Bool)}
    (h : Htpy Y (p.onV a) (p.onV c) (mapPath p m) l') :
    ∃ m', IsPath X.src X.tgt m' a c ∧ mapPath p m' = l' ∧ Htpy X a c m m' := by
  induction h with
  | refl => exact ⟨m, hm, rfl, Htpy.refl m⟩
  | tail _ hstep ih =>
      obtain ⟨m₁, hm₁, hmap₁, hhtpy₁⟩ := ih
      rcases hstep with hs | hs
      · obtain ⟨m₂, hm₂, hmap₂, hhtpy₂⟩ :=
          lift_cancels hcov hm₁ (by rw [hmap₁]; exact hs.2.2)
        exact ⟨m₂, hm₂, hmap₂, hhtpy₁.trans hhtpy₂⟩
      · obtain ⟨m₂, hm₂, hmap₂, hhtpy₂⟩ :=
          lift_uncancels hcov hm₁ hs.1 (by rw [hmap₁]; exact hs.2.2)
        exact ⟨m₂, hm₂, hmap₂, hhtpy₁.trans hhtpy₂⟩

/-- **A covering is injective on fundamental groups.** -/
theorem pi1Map_injective_of_isCovering (hcov : IsCovering p) a :
    Function.Injective (pi1Map p a) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨q⟩ hq
  have hnull := Quotient.exact hq
  obtain ⟨m', hm', hmap', hhtpy⟩ := lift_htpy hcov q.2 hnull
  have hnil := List.map_eq_nil_iff.mp hmap'
  subst hnil
  exact Quotient.sound hhtpy

end

section
variable {K D L : Complex2.{u}}

/-! ### The cellular pushout `E = K ∪_p L` of Proposition 3.11 -/
/-! ### Transport of edge paths along a map of graphs -/

/-- A map of graphs takes edge paths to edge paths. -/
theorem isPath_map {V E V' E' : Type*} {src tgt : E → V} {src' tgt' : E' → V'}
    (fV : V → V') (fE : E → E') (hs : ∀ e, src' (fE e) = fV (src e))
    (ht : ∀ e, tgt' (fE e) = fV (tgt e)) :
    ∀ {q : List (E × Bool)} {a b : V}, IsPath src tgt q a b →
      IsPath src' tgt' (q.map fun eb => (fE eb.1, eb.2)) (fV a) (fV b) := by
  intro q
  induction q with
  | nil => intro a b h; exact congrArg fV h
  | cons eb q ih =>
      rintro a b ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨e, s⟩ := eb
        cases s <;> simp [germSrc, hs, ht] at h1 ⊢ <;> exact congrArg fV h1
      · obtain ⟨e, s⟩ := eb
        cases s
        · simpa [germTgt, hs, ht] using ih h2
        · simpa [germTgt, hs, ht] using ih h2

/-! ### The cells of `L` off `D` -/

/-- The vertices of `L` which do not come from `D`. -/
def OffV (i : Hom D L) := {v : L.V // ∀ d, i.onV d ≠ v}

/-- The edges of `L` which do not come from `D`. -/
def OffE (i : Hom D L) := {e : L.E // ∀ d, i.onE d ≠ e}

/-- The two-cells of `L` which do not come from `D`. -/
def OffF (i : Hom D L) := {f : L.F // ∀ d, i.onF d ≠ f}

section

open Classical

/-- The vertex map `L → E`: a vertex coming from `D` goes to its image in `K`, any other
vertex survives. -/
def pushV (p : Hom D K) (i : Hom D L) (v : L.V) : K.V ⊕ OffV i :=
  if h : ∃ d, i.onV d = v then Sum.inl (p.onV h.choose) else Sum.inr ⟨v, fun d hd => h ⟨d, hd⟩⟩

/-- The edge map `L → E`. -/
def pushE (p : Hom D K) (i : Hom D L) (e : L.E) : K.E ⊕ OffE i :=
  if h : ∃ d, i.onE d = e then Sum.inl (p.onE h.choose) else Sum.inr ⟨e, fun d hd => h ⟨d, hd⟩⟩

/-- The two-cell map `L → E`. -/
def pushF (p : Hom D K) (i : Hom D L) (f : L.F) : K.F ⊕ OffF i :=
  if h : ∃ d, i.onF d = f then Sum.inl (p.onF h.choose) else Sum.inr ⟨f, fun d hd => h ⟨d, hd⟩⟩

end

theorem pushV_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onV) d :
    pushV p i (i.onV d) = Sum.inl (p.onV d) := by
  have h : ∃ d', i.onV d' = i.onV d := ⟨d, rfl⟩
  rw [pushV, dif_pos h, hi h.choose_spec]

theorem pushE_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onE) d :
    pushE p i (i.onE d) = Sum.inl (p.onE d) := by
  have h : ∃ d', i.onE d' = i.onE d := ⟨d, rfl⟩
  rw [pushE, dif_pos h, hi h.choose_spec]

theorem pushF_of_mem (p : Hom D K) {i : Hom D L} (hi : Function.Injective i.onF) d :
    pushF p i (i.onF d) = Sum.inl (p.onF d) := by
  have h : ∃ d', i.onF d' = i.onF d := ⟨d, rfl⟩
  rw [pushF, dif_pos h, hi h.choose_spec]

theorem pushV_of_off (p : Hom D K) (i : Hom D L) v :
    pushV p i v.1 = Sum.inr v := by
  rw [pushV, dif_neg (by grind)]
  rfl

theorem pushE_of_off (p : Hom D K) (i : Hom D L) e :
    pushE p i e.1 = Sum.inr e := by
  rw [pushE, dif_neg (by grind)]
  rfl

theorem pushF_of_off (p : Hom D K) (i : Hom D L) f :
    pushF p i f.1 = Sum.inr f := by
  rw [pushF, dif_neg (by grind)]
  rfl

section
variable (p : Hom D K) (i : Hom D L) (hiV : Function.Injective i.onV)
  (hiE : Function.Injective i.onE)

/-! ### The pushout complex -/

def psrc : K.E ⊕ OffE i → K.V ⊕ OffV i :=
  Sum.elim (fun e => Sum.inl (K.src e)) fun e => pushV p i (L.src e.1)

def ptgt : K.E ⊕ OffE i → K.V ⊕ OffV i :=
  Sum.elim (fun e => Sum.inl (K.tgt e)) fun e => pushV p i (L.tgt e.1)

section

include hiV hiE

theorem psrc_pushE e : psrc p i (pushE p i e) = pushV p i (L.src e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE d]
    show Sum.inl (K.src (p.onE d)) = _
    simp_all [p.src_onE, i.src_onE, pushV_of_mem]
  · have he : (⟨e, fun d hd => h ⟨d, hd⟩⟩ : OffE i).1 = e := rfl
    rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

theorem ptgt_pushE e : ptgt p i (pushE p i e) = pushV p i (L.tgt e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE d]
    show Sum.inl (K.tgt (p.onE d)) = _
    simp_all [p.tgt_onE, i.tgt_onE, pushV_of_mem]
  · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
    rfl

end

/-- **The cellular pushout `E = K ∪_p L`.**  Its vertices, edges and two-cells are those of
`K` together with those of `L` which do not come from `D`; a cell of `L` coming from `D` is
identified with its image under `p`. -/
def pushoutComplex : Complex2 where
  V := K.V ⊕ OffV i
  E := K.E ⊕ OffE i
  F := K.F ⊕ OffF i
  src := psrc p i
  tgt := ptgt p i
  base := Sum.elim (fun f => Sum.inl (K.base f)) fun f => pushV p i (L.base f.1)
  att := Sum.elim (fun f => (K.att f).map fun eb => (Sum.inl eb.1, eb.2))
    fun f => (L.att f.1).map fun eb => (pushE p i eb.1, eb.2)
  att_isLoop := by
    rintro (f | f)
    · exact isPath_map (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl) (fun _ => rfl)
        (K.att_isLoop f)
    · exact isPath_map (pushV p i) (pushE p i)
        (psrc_pushE p i hiV hiE) (ptgt_pushE p i hiV hiE) (L.att_isLoop f.1)

theorem pushoutComplex_src_pushE e :
    (pushoutComplex p i hiV hiE).src (pushE p i e) = pushV p i (L.src e) :=
  psrc_pushE p i hiV hiE e

theorem pushoutComplex_tgt_pushE e :
    (pushoutComplex p i hiV hiE).tgt (pushE p i e) = pushV p i (L.tgt e) :=
  ptgt_pushE p i hiV hiE e

/-- The inclusion `K ⊆ E`. -/
def pushoutInl : Hom K (pushoutComplex p i hiV hiE) where
  onV := Sum.inl
  onE := Sum.inl
  onF := Sum.inl
  src_onE := fun _ => rfl
  tgt_onE := fun _ => rfl
  base_onF := fun _ => rfl
  att_onF := fun _ => rfl

section

include hiV hiE

theorem att_pushF (hiF : Function.Injective i.onF) f :
    (pushoutComplex p i hiV hiE).att (pushF p i f) =
      (L.att f).map fun eb => (pushE p i eb.1, eb.2) := by
  by_cases h : ∃ d, i.onF d = f
  · obtain ⟨d, rfl⟩ := h
    rw [pushF_of_mem p hiF d]
    show (K.att (p.onF d)).map (fun eb => (Sum.inl eb.1, eb.2)) = _
    simp_all [p.att_onF, i.att_onF, pushE_of_mem]
  · rw [pushF_of_off p i ⟨f, fun d hd => h ⟨d, hd⟩⟩]
    rfl

theorem base_pushF (hiF : Function.Injective i.onF) f :
    (pushoutComplex p i hiV hiE).base (pushF p i f) = pushV p i (L.base f) := by
  by_cases h : ∃ d, i.onF d = f
  · obtain ⟨d, rfl⟩ := h
    rw [pushF_of_mem p hiF d]
    show Sum.inl (K.base (p.onF d)) = _
    simp_all [p.base_onF, i.base_onF, pushV_of_mem]
  · rw [pushF_of_off p i ⟨f, fun d hd => h ⟨d, hd⟩⟩]
    rfl

end

/-- The cellular map `L → E`. -/
def pushoutMap (hiF : Function.Injective i.onF) :
    Hom L (pushoutComplex p i hiV hiE) where
  onV := pushV p i
  onE := pushE p i
  onF := pushF p i
  src_onE := pushoutComplex_src_pushE p i hiV hiE
  tgt_onE := pushoutComplex_tgt_pushE p i hiV hiE
  base_onF := base_pushF p i hiV hiE hiF
  att_onF := att_pushF p i hiV hiE hiF

/-- **The pushout square commutes**: a cell of `D` has the same image in `E` whether it is
pushed into `L` or mapped into `K`. -/
theorem pushout_comm hiF :
    (pushoutMap p i hiV hiE hiF).comp i = (pushoutInl p i hiV hiE).comp p := by
  have hV := pushV_of_mem p hiV
  have hE := pushE_of_mem p hiE
  have hF := pushF_of_mem p hiF
  have : ∀ X Y (f g : Hom X Y), f.onV = g.onV → f.onE = g.onE →
      f.onF = g.onF → f = g := by
    rintro X Y ⟨a, b, c, _, _, _, _⟩ ⟨a', b', c', _, _, _, _⟩ h1 h2 h3
    simp_all
  exact this _ _ _ _ (funext hV) (funext hE) (funext hF)

/-! ### The universal property -/

variable {M : Complex2} in
/-- The map out of the pushout induced by a compatible pair of maps. -/
def pushoutLift (f : Hom K M) (g : Hom L M)
    (hV : ∀ d, g.onV (i.onV d) = f.onV (p.onV d))
    (hE : ∀ d, g.onE (i.onE d) = f.onE (p.onE d)) : Hom (pushoutComplex p i hiV hiE) M := by
  have lV : ∀ v : L.V, Sum.elim f.onV (fun w : OffV i => g.onV w.1) (pushV p i v) = g.onV v := by
    intro v
    by_cases h : ∃ d, i.onV d = v
    · obtain ⟨d, rfl⟩ := h
      rw [pushV_of_mem p hiV d]
      exact (hV d).symm
    · rw [pushV_of_off p i ⟨v, fun d hd => h ⟨d, hd⟩⟩]
      rfl
  have lE : ∀ e : L.E, Sum.elim f.onE (fun w : OffE i => g.onE w.1) (pushE p i e) = g.onE e := by
    intro e
    by_cases h : ∃ d, i.onE d = e
    · obtain ⟨d, rfl⟩ := h
      rw [pushE_of_mem p hiE d]
      exact (hE d).symm
    · rw [pushE_of_off p i ⟨e, fun d hd => h ⟨d, hd⟩⟩]
      rfl
  exact
    { onV := Sum.elim f.onV fun w : OffV i => g.onV w.1
      onE := Sum.elim f.onE fun w : OffE i => g.onE w.1
      onF := Sum.elim f.onF fun w : OffF i => g.onF w.1
      src_onE := by
        rintro (e | e)
        · exact f.src_onE e
        · erw [lV, g.src_onE]
      tgt_onE := by
        rintro (e | e)
        · exact f.tgt_onE e
        · erw [lV, g.tgt_onE]
      base_onF := by
        rintro (c | c)
        · exact f.base_onF c
        · erw [lV, g.base_onF]
      att_onF := by
        rintro (c | c)
        · show M.att (f.onF c) = ((K.att c).map fun eb => (Sum.inl eb.1, eb.2)).map _
          rw [f.att_onF]
          simp
        · show M.att (g.onF c.1) = ((L.att c.1).map fun eb => (pushE p i eb.1, eb.2)).map _
          rw [g.att_onF]
          simp only [List.map_map]
          exact List.map_congr_left fun eb _ => by simp [Function.comp, lE] }

end

section
variable {L' : Complex2.{u}}

/-! ### Finiteness -/
/-! ### Functoriality in the term upstairs -/

theorem functor_hV (p : Hom D K) j j' (k : Hom L L')
    hj'V hj'E
    hj'F (hkj : k.comp j = j') d :
    ((pushoutMap p j' hj'V hj'E hj'F).comp k).onV (j.onV d) =
      (pushoutInl p j' hj'V hj'E).onV (p.onV d) := by
  show pushV p j' (k.onV (j.onV d)) = Sum.inl (p.onV d)
  rw [show k.onV (j.onV d) = j'.onV d from congrFun (congrArg Hom.onV hkj) d,
    pushV_of_mem p hj'V]

theorem functor_hE (p : Hom D K) j j' (k : Hom L L')
    hj'V hj'E
    hj'F (hkj : k.comp j = j') d :
    ((pushoutMap p j' hj'V hj'E hj'F).comp k).onE (j.onE d) =
      (pushoutInl p j' hj'V hj'E).onE (p.onE d) := by
  show pushE p j' (k.onE (j.onE d)) = Sum.inl (p.onE d)
  rw [show k.onE (j.onE d) = j'.onE d from congrFun (congrArg Hom.onE hkj) d,
    pushE_of_mem p hj'E]

/-- The map of pushouts induced by an inclusion `L ⊆ L'` of terms over `D`. -/
def pushoutFunctor (p : Hom D K) (j : Hom D L) (j' : Hom D L') k
    hjV hjE
    hj'V hj'E
    hj'F hkj :=
  pushoutLift p j hjV hjE (pushoutInl p j' hj'V hj'E) ((pushoutMap p j' hj'V hj'E hj'F).comp k)
    (functor_hV p j j' k hj'V hj'E hj'F hkj) (functor_hE p j j' k hj'V hj'E hj'F hkj)

/-- A cell of `L` off `D` stays off `D` in a larger term `L'`. -/
theorem off_map_V {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkV : Function.Injective k.onV) (hkj : k.comp j = j') (w : OffV j) :
    ∀ d, j'.onV d ≠ k.onV w.1 := by
  intro d hd
  refine w.2 d (hkV ?_)
  rw [show k.onV (j.onV d) = j'.onV d from congrFun (congrArg Hom.onV hkj) d, hd]

theorem off_map_E {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkE : Function.Injective k.onE) (hkj : k.comp j = j') (w : OffE j) :
    ∀ d, j'.onE d ≠ k.onE w.1 := by
  intro d hd
  refine w.2 d (hkE ?_)
  rw [show k.onE (j.onE d) = j'.onE d from congrFun (congrArg Hom.onE hkj) d, hd]

theorem off_map_F {j : Hom D L} {j' : Hom D L'} {k : Hom L L'}
    (hkF : Function.Injective k.onF) (hkj : k.comp j = j') (w : OffF j) :
    ∀ d, j'.onF d ≠ k.onF w.1 := by
  intro d hd
  refine w.2 d (hkF ?_)
  rw [show k.onF (j.onF d) = j'.onF d from congrFun (congrArg Hom.onF hkj) d, hd]

end

/-! ### Connectivity -/

/-- **The pushout of connected complexes is connected.** -/
theorem isConnected_pushoutComplex (p : Hom D K) (i : Hom D L)
    hiV hiE
    (hK : IsConnected K) (hL : IsConnected L) (d₀ : D.V) :
    IsConnected (pushoutComplex p i hiV hiE) := by
  set E := pushoutComplex p i hiV hiE
  set b : E.V := Sum.inl (p.onV d₀)
  have key : ∀ x : E.V, (∃ q, IsPath E.src E.tgt q x b) ∧ ∃ q, IsPath E.src E.tgt q b x := by
    rintro (a | w)
    · obtain ⟨q₁, hq₁⟩ := hK a (p.onV d₀)
      obtain ⟨q₂, hq₂⟩ := hK (p.onV d₀) a
      exact ⟨⟨_, isPath_map (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl)
          (fun _ => rfl) hq₁⟩,
        ⟨_, isPath_map (tgt := K.tgt) Sum.inl Sum.inl (fun _ => rfl)
          (fun _ => rfl) hq₂⟩⟩
    · have hw := pushV_of_off p i w
      have hd := pushV_of_mem p hiV d₀
      obtain ⟨q₁, hq₁⟩ := hL w.1 (i.onV d₀)
      obtain ⟨q₂, hq₂⟩ := hL (i.onV d₀) w.1
      have h₁ := isPath_map (pushV p i) (pushE p i)
        (pushoutComplex_src_pushE p i hiV hiE) (pushoutComplex_tgt_pushE p i hiV hiE) hq₁
      have h₂ := isPath_map (pushV p i) (pushE p i)
        (pushoutComplex_src_pushE p i hiV hiE) (pushoutComplex_tgt_pushE p i hiV hiE) hq₂
      rw [hw, hd] at h₁
      rw [hw, hd] at h₂
      exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩
  intro x y
  obtain ⟨⟨q₁, hq₁⟩, -⟩ := key x
  obtain ⟨-, ⟨q₂, hq₂⟩⟩ := key y
  exact ⟨q₁ ++ q₂, hq₁.append hq₂⟩

end

section
variable {X : Complex2.{u}} {a b : X.V} {c : List (X.E × Bool)}

/-! ### Change of base point in the edge-path fundamental group -/

/-- The loop `c · p · c⁻¹` at `a`, for a loop `p` at `b` and a path `c` from `a` to `b`. -/
def conjLoop (hc : IsPath X.src X.tgt c a b) (p : Loop X b) : Loop X a :=
  ⟨c ++ p.1 ++ revPath c,
    isPath_append_iff.mpr ⟨b, isPath_append_iff.mpr ⟨b, hc, p.2⟩, isPath_revPath hc⟩⟩

/-- **Change of base point**: conjugation by a path `c` from `a` to `b` is a homomorphism
`π₁(X, b) →* π₁(X, a)`. -/
def pi1Conj (hc : IsPath X.src X.tgt c a b) : Pi1 X b →* Pi1 X a where
  toFun := Quotient.map (conjLoop hc) fun _ _ h => h.congr_append hc (isPath_revPath hc)
  map_one' := by
    refine Quotient.sound ?_
    show Htpy X a a (c ++ [] ++ revPath c) []
    simpa using htpy_append_revPath hc
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    refine Quotient.sound ?_
    show Htpy X a a (c ++ (p.1 ++ q.1) ++ revPath c)
      ((c ++ p.1 ++ revPath c) ++ (c ++ q.1 ++ revPath c))
    have hcancel := htpy_revPath_append hc
    have hleft := isPath_append_iff.mpr ⟨b, hc, p.2⟩
    have hright :=
      isPath_append_iff.mpr ⟨b, q.2, isPath_revPath hc⟩
    have hmain := hcancel.congr_append hleft hright
    simpa using hmain.symm

/-- Conjugation only depends on the homotopy class of the conjugating path. -/
theorem pi1Conj_congr {c' : List (X.E × Bool)} (hc : IsPath X.src X.tgt c a b)
    (hc' : IsPath X.src X.tgt c' a b) (h : Htpy X a b c c') x :
    pi1Conj hc x = pi1Conj hc' x := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy X a a (c ++ p.1 ++ revPath c) (c' ++ p.1 ++ revPath c')
      have h1 :=
        Htpy.append_congr hc (isPath_append_iff.mpr ⟨b, p.2, isPath_revPath hc⟩) h (Htpy.refl _)
      have h2 :=
        Htpy.append_congr p.2 (isPath_revPath hc) (Htpy.refl _) (htpy_revPath hc h)
      have h3 :=
        Htpy.append_congr (h.isPath hc) (isPath_append_iff.mpr ⟨b, p.2, isPath_revPath hc⟩)
          (Htpy.refl _) h2
      simpa using h1.trans h3

/-- Conjugating twice is conjugating by the concatenated path. -/
theorem pi1Conj_pi1Conj {d : List (X.E × Bool)} {e : X.V} (hc : IsPath X.src X.tgt c a b)
    (hd : IsPath X.src X.tgt d b e) x :
    pi1Conj hc (pi1Conj hd x) = pi1Conj (hc.append hd) x := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy X a a (conjLoop hc (conjLoop hd p)).1 (conjLoop (hc.append hd) p).1
      have hlist : (conjLoop hc (conjLoop hd p)).1 = (conjLoop (hc.append hd) p).1 := by
        simp [conjLoop, revPath_append]
      rw [hlist]
      exact Htpy.refl _

/-- Conjugation is natural: the image of a conjugated class is the class conjugated by the
image of the path. -/
theorem pi1Map_pi1Conj {Y : Complex2} (h : Hom X Y) (hc : IsPath X.src X.tgt c a b)
    x :
    pi1Map h a (pi1Conj hc x) = pi1Conj (isPath_mapPath h hc) (pi1Map h b x) := by
  induction x using Quotient.inductionOn with
  | _ p =>
      refine Quotient.sound ?_
      show Htpy Y (h.onV a) (h.onV a) (mapPath h (conjLoop hc p).1)
        (conjLoop (isPath_mapPath h hc) ⟨mapPath h p.1, isPath_mapPath h p.2⟩).1
      have hrev : mapPath h (revPath c) = revPath (mapPath h c) := by
        simp [mapPath, revPath, revGerm]
      have hlist : mapPath h (conjLoop hc p).1
          = (conjLoop (isPath_mapPath h hc) ⟨mapPath h p.1, isPath_mapPath h p.2⟩).1 := by
        simp [conjLoop, hrev]
      rw [hlist]
      exact Htpy.refl _

end

variable {K : Complex2.{u}} {x y : K.V} {a : List (K.E × Bool)} (ha : IsPath K.src K.tgt a x y)

/-! ### Universal-cover transport along an actual path -/

/-- Prefix the actual path from `x` to `y` to a path starting at `y`. -/
def pathTransportP (p : PathFrom K y) : PathFrom K x :=
  ⟨a ++ p.1, by
    rw [endpt_append, endpt_eq_of_isPath ha]
    exact ha.append p.2⟩

theorem endpt_pathTransportP p :
    endpt K x (pathTransportP ha p).1 = endpt K y p.1 := by
  erw [endpt_append, endpt_eq_of_isPath ha]

/-- Prefixing descends to homotopy classes of paths. -/
def pathTransportV (c : UV K y) : UV K x :=
  Quotient.map (pathTransportP ha) (by
    intro p q hpq
    change Htpy K x (endpt K x (pathTransportP ha p).1)
      (pathTransportP ha p).1 (pathTransportP ha q).1
    rw [endpt_pathTransportP]
    exact Htpy.append_congr ha p.2 (Htpy.refl _) hpq) c

@[simp] theorem endV_pathTransportV c :
    endV (pathTransportV ha c) = endV c := by
  induction c using UV.ind with
  | h p => exact endpt_pathTransportP ha p

/-- Prefixing commutes with extending a path by an edge, including the
convention that an edge with the wrong source leaves a path unchanged. -/
theorem extend_pathTransportV eb c :
    extend eb (pathTransportV ha c) = pathTransportV ha (extend eb c) := by
  induction c using UV.ind with
  | h p =>
      have hl : (extendP eb (pathTransportP ha p)).1 =
          (pathTransportP ha (extendP eb p)).1 := by
        by_cases h : endpt K y p.1 = germSrc K.src K.tgt eb
        · have h' : endpt K x (pathTransportP ha p).1 = germSrc K.src K.tgt eb := by
            simp_all [endpt_pathTransportP]
          rw [extendP_pos h']
          change (a ++ p.1) ++ [eb] = a ++ (extendP eb p).1
          simp_all [extendP_pos]
        · have h' : ¬ endpt K x (pathTransportP ha p).1 = germSrc K.src K.tgt eb := by
            simp_all [endpt_pathTransportP]
          rw [extendP_neg h']
          change a ++ p.1 = a ++ (extendP eb p).1
          rw [extendP_neg h]
      apply UV.sound
      simpa [hl] using Htpy.refl _

/-- Transport an edge by prefixing the path attached to its initial vertex. -/
def pathTransportE (e : UE K y) : UE K x :=
  ⟨(pathTransportV ha e.1.1, e.1.2), by simpa using e.2⟩

/-- Transport a face by prefixing the path attached to its base vertex. -/
def pathTransportF (t : UF K y) : UF K x :=
  ⟨(pathTransportV ha t.1.1, t.1.2), by simpa using t.2⟩

theorem liftGerm_pathTransportV {c : UV K y} {eb : K.E × Bool}
    h
    h' :
    liftGerm (pathTransportV ha c) eb h' =
      (pathTransportE ha (liftGerm c eb h).1, (liftGerm c eb h).2) := by
  obtain ⟨e, b⟩ := eb
  cases b with
  | true => rfl
  | false =>
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      exact Prod.ext (extend_pathTransportV ha (e, false) c) rfl

theorem uLiftPath_pathTransportV :
    ∀ p c z,
      IsPath K.src K.tgt p (endV c) z →
        uLiftPath p (pathTransportV ha c) =
          (uLiftPath p c).map fun eb => (pathTransportE ha eb.1, eb.2) := by
  intro p
  induction p with
  | nil => intro c z _; rfl
  | cons eb p ih =>
      intro c z hp
      have h := hp.1
      have h' : endV (pathTransportV ha c) = germSrc K.src K.tgt eb := by
        rw [endV_pathTransportV]
        exact h
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons,
        liftGerm_pathTransportV, extend_pathTransportV,
        ih (extend eb c) z (by rw [endV_extend h]; exact hp.2)]

/-- The actual cellular change of universal-cover base along `a : x ⟶ y`. -/
def uCoverPathTransport : Hom (uCover K y) (uCover K x) where
  onV := pathTransportV ha
  onE := pathTransportE ha
  onF := pathTransportF ha
  src_onE := fun _ => rfl
  tgt_onE := fun e => extend_pathTransportV ha (e.1.2, true) e.1.1
  base_onF := fun _ => rfl
  att_onF := by
    intro t
    change uLiftPath (K.att t.1.2) (pathTransportV ha t.1.1) = _
    apply uLiftPath_pathTransportV
    rw [t.2]
    exact K.att_isLoop t.1.2

theorem uCoverPathTransport_base :
    (uCoverPathTransport ha).onV (UV.base K y) =
      UV.mk ⟨a, by rw [endpt_eq_of_isPath ha]; exact ha⟩ := by
  change UV.mk (pathTransportP ha ⟨[], rfl⟩) = _
  apply congrArg UV.mk
  exact Subtype.ext (List.append_nil a)

/-- Prefix transport intertwines the deck actions by conjugation along the same path. -/
theorem uCoverPathTransport_deckV γ c :
    (uCoverPathTransport ha).onV (deckV γ c) =
      deckV (pi1Conj ha γ) ((uCoverPathTransport ha).onV c) := by
  induction γ using Quotient.ind with
  | _ g =>
      induction c using UV.ind with
      | h p =>
          apply UV.sound
          change Htpy K x (endpt K x (a ++ (g.1 ++ p.1)))
            (a ++ (g.1 ++ p.1)) ((a ++ g.1 ++ revPath a) ++ (a ++ p.1))
          rw [endpt_append, endpt_eq_of_isPath ha,
            endpt_append, endpt_eq_of_isPath g.2]
          have h := (htpy_revPath_append ha).congr_append (ha.append g.2) p.2
          simpa using h.symm

end FiniteChains.Comb
