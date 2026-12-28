module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFPGood

/-!
# WP-E, the search: completeness (part 1)

The arcs of the region as list places (`arc_index`), closed cyclic intervals unwrapped
(`closedArc_unwrap`), and the count test failing on two keys of one closed arc
(`not_countOK_same_arc`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Programs SweepPrim
open Chazelle.Chain (sideInArc)
open DownHost

variable {reg : ℕ → Set Point} {a b n x y t t' : ℝ}

variable {E : FEnv} {c₀ : Config}

/-- **An arc of the region is an arc record of its list.** -/
theorem arc_index (hE : FGood E c₀)
    (hregs : E.M.NFRegs E.P.sheared E.N reg)
    (h : E.M.IsArc (E.N.F E.M E.P.sheared) (reg E.r) a b) :
    ∃ t, t < (E.N.region E.r).arcs.length ∧ E.M.key E.P.sheared (arcOf E.N E.r t).s = a ∧
      E.M.key E.P.sheared (arcOf E.N E.r t).e = b := by
  obtain ⟨-, -, hArcs, -⟩ := hregs
  obtain ⟨j, hj⟩ := hArcs.2.2.1 E.r hE.hr a b h
  obtain ⟨t, ht, htj⟩ := List.mem_iff_getElem.1 (auto (hArcs.2.2.2 E.r hE.hr j).2)
  refine ⟨t, ht, ?_, ?_⟩ <;>
  grind [arcOf]

/-- **Closed cyclic intervals unwrapped.** -/
theorem closedArc_unwrap (ha : 0 ≤ a ∧ a < n) (hb : 0 ≤ b ∧ b < n)
    (hx : 0 ≤ x ∧ x < n) (hab : a ≠ b) :
    ClosedArc a b x ↔ a ≤ unwrapK n a x ∧ unwrapK n a x ≤ unwrapK n a b := by
  grind [sideInArc, unwrapK, ClosedArc]

/-- **Two distinct keys of one closed arc fail the count test.** -/
theorem not_countOK_same_arc {M : Model} {S : Set (Set Point)} {R : Set Point}
    (hA : M.IsArc S R a b) (hab : a ≠ b) (hx : 0 ≤ x ∧ x < M.W.n) (hy : 0 ≤ y ∧ y < M.W.n)
    (hxy : x ≠ y) (hxA : ClosedArc a b x) (hyA : ClosedArc a b y) : ¬ CountOK M S R x y := by
  obtain ⟨ha0, ha1, hb0, hb1, -, hnc, -⟩ := hA
  obtain ⟨x1⟩ := (auto closedArc_unwrap _ _ hx hab).1 hxA
  obtain ⟨y1⟩ := (auto closedArc_unwrap _ _ hy hab).1 hyA
  have hempty : ∀ k₁ k₂ : ℝ, (0 ≤ k₁ ∧ k₁ < M.W.n) → (0 ≤ k₂ ∧ k₂ < M.W.n) →
      a ≤ unwrapK M.W.n a k₁ → unwrapK M.W.n a k₁ < unwrapK M.W.n a k₂ →
      unwrapK M.W.n a k₂ ≤ unwrapK M.W.n a b → (sideExits M S R k₁ k₂).ncard = 0 := by
    intro k₁ k₂ hk₁ hk₂ h1 h2 h3
    suffices hE0 : sideExits M S R k₁ k₂ = ∅ by rw [hE0, Set.ncard_empty]
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hc, p, t, hat, hin⟩
    exact hnc _ (by grind [unwrapK, sideInArc]) ⟨c, hc.1, p, t, hat, rfl⟩
  grind [CountOK, unwrapK]


/-! ## The setup of completeness -/

/-- The key of the start of arc `t` of the region. -/
noncomputable def aK (E : FEnv) (t : ℕ) : ℝ := E.M.key E.P.sheared (arcOf E.N E.r t).s

/-- The key of the end of arc `t` of the region. -/
noncomputable def bK (E : FEnv) (t : ℕ) : ℝ := E.M.key E.P.sheared (arcOf E.N E.r t).e

/-- **The good chord of a region with too many exits**, its attachments and their arcs. -/
structure GoodSet (E : FEnv) (reg : ℕ → Set Point) (X : WPos) (σ T : ℝ) (po : ℕ) (tq : ℝ)
    (ti tj : ℕ) : Prop where
  hch : (E.N.region E.r).chords ≠ []
  hgc : GoodCand E.M E.P.sheared (E.N.F E.M E.P.sheared) (reg E.r) X σ T
  hXA : E.M.W.SideAttach (chordOf (E.M.pos E.P.sheared X) σ T) X.edge 0
  hOA : E.M.W.SideAttach (chordOf (E.M.pos E.P.sheared X) σ T) po tq
  hne : E.M.W.sidePt X.edge 0 ≠ E.M.W.sidePt po tq
  hVX : VSet E X.edge
  hti : ti < (E.N.region E.r).arcs.length
  htj : tj < (E.N.region E.r).arcs.length
  hXi : ClosedArc (aK E ti) (bK E ti) ((X.edge : ℝ) + 0)
  hXj : ClosedArc (aK E tj) (bK E tj) ((po : ℝ) + tq)
  hij : aK E ti ≠ aK E tj
  hcnt : CountOK E.M (E.N.F E.M E.P.sheared) (reg E.r) ((X.edge : ℝ) + 0) ((po : ℝ) + tq)

theorem key_attach_ne {W : Polygon} {p p' : ℕ} (ht : 0 ≤ t ∧ t < 1) (ht' : 0 ≤ t' ∧ t' < 1)
    (hne : W.sidePt p t ≠ W.sidePt p' t') : p + t ≠ p' + t' := by
  intro h
  have hp : p = p' := by
    have_h1_3
    omega
  grind

/-- **The setup of completeness.** -/
theorem good_set (hE : FGood E c₀)
    (hregs : E.M.NFRegs E.P.sheared E.N reg) (hfull : E.M.FullDegLe E.P.sheared E.D)
    (hdeg : E.D < E.M.deg (E.N.F E.M E.P.sheared) (reg E.r)) :
    ∃ X σ T po tq ti tj, GoodSet E reg X σ T po tq ti tj := by
  have hM := walkAx_of_goodModel hE.hGM
  obtain ⟨hFam, -⟩ := hE.hNF
  have hregs' := hregs
  obtain ⟨hRC, -, hArcs, hRg⟩ := hregs'
  have hr := hE.hr
  have hU := hRC.1 E.r hr
  set S := E.N.F E.M E.P.sheared
  -- the region has an exit chord
  have hch : (E.N.region E.r).chords ≠ [] := by
    intro h0
    have : E.M.deg S (reg E.r) = 0 := by
      unfold Model.deg
      rw [Set.ncard_eq_zero (hs := (auto hFam.1.subset))]
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨r', hr', rfl⟩ htc
      obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.1 hr'
      have hci : E.N.chord i = r' := by
        grind [NF.chord]
      have := ((hRg E.r hr).1 i).2 ⟨hi, by grind⟩
      grind
    omega
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hch
    obtain ⟨hi', -⟩ := ((hRg E.r hr).1 i).1 hi
    exact ⟨_, E.N.chord i, by
        unfold NF.chord
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        grind, rfl⟩
  -- the good chord
  obtain ⟨X, σ, T, hgc, hXA, ⟨po, tq, hOA, hne'⟩, p, hpr, hpos⟩ :=
    auto exists_good' hE.hGM
  obtain ⟨hX0, hXe, hσ, hT, -, -, -, hadm, hsw⟩ := id hgc
  obtain ⟨heS, heR, -⟩ := hsw
  set ex := chordOf (E.M.pos E.P.sheared X) σ T
  obtain ⟨a₁, b₁, hA₁, hX₁⟩ := attach_closedArc hM hFam.2.1 hFam.1 hne hU hadm heS heR hXA
  obtain ⟨a₂, b₂, hA₂, hX₂⟩ := auto attach_closedArc hM hFam.2.1 hFam.1
  obtain ⟨ti, hti, hai, hbi⟩ := arc_index hE hregs hA₁
  obtain ⟨tj, htj, haj, hbj⟩ := auto arc_index
  have hcnt := counts_of_splitsWell hM hFam.2.1 hFam.1 hU hadm hXA hOA hne' hgc.2.2.2.2.2.2.2.2
  refine ⟨X, σ, T, po, tq, ti, tj, ⟨hch, hgc, hXA, hOA, hne', fun C hC => ?_, hti, htj,
    by grind [aK, bK], by grind [aK, bK], ?_,
    hcnt⟩⟩
  · have h1 := hpr C hC
    rw [← show X = ⟨X.edge, 0⟩ by cases X; grind, hpos]
    have h2 := chain_vtx_mem C E.P.sheared h1.1 h1.2
    rw [← hC, pos_eq_sidePt, param_vtx, Chazelle.Chain.sidePt_zero] at h2
    omega
  · intro hab
    unfold aK at hab
    rw [hai, haj] at hab
    subst hab
    -- the two arcs are one record
    have mem : ∀ t, t < (E.N.region E.r).arcs.length →
        (E.N.region E.r).arcs.getD t 0 < E.N.arcs.length ∧
          (E.N.arc ((E.N.region E.r).arcs.getD t 0)).reg = E.r := fun t ht => by
      apply (hArcs.2.2.2 E.r hr _).1
      grind
    obtain ⟨m1, r1⟩ := mem ti hti
    obtain ⟨m2, r2⟩ := mem tj htj
    have hjj := auto hArcs.2.1 _ _ m1 m2 _ (by grind [arcOf])
    have hb : b₁ = b₂ := by grind [arcOf]
    subst hb
    exact auto not_countOK_same_arc hA₁ (by rw [← hai, ← hbi]; exact arc_ne hE hch hti) (by
        have : (X.edge : ℝ) + 1 ≤ E.M.W.n := by exact_mod_cast hXe
        grind) (by
        obtain ⟨hp, ht0, ht1, -⟩ := hOA
        have : (po : ℝ) + 1 ≤ E.M.W.n := by exact_mod_cast hp
        grind)
      (key_attach_ne (by grind) ⟨hOA.2.1, hOA.2.2.1⟩ hne')
