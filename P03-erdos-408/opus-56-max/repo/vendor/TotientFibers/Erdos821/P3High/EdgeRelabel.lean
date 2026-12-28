module

public import Erdos821.P3High.RelabelState
public import Erdos821.S2High.AllowedMass
public import Erdos821.S2High.Majorant

/-! Conditional edge rows: constraining fresh target slots to prescribed values costs one
tilted point mass (times two, for the free-label ban) per slot.  The constrained slots are
filled after stores, promotions and the step are fixed; the coefficient is replaced by its
pattern supremum (the majorant model has the same pattern mass). -/

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3High

open Erdos821.Blueprint.Graph hiding permuteActive

open Erdos821.S2Core Erdos821.S2High Erdos821.P3Lowrank

attribute [local instance] bmsFintype

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (F : FixedData) (P : PrimeGroups) (n : ℕ)

/-- Tilted point mass of a natural value in a big group; zero outside the group. -/
def muHat (g : P.BigGroup) (v)  :=
  if hv : v ∈ P.primes g.val then tiltedMu F P n g.val ⟨v, hv⟩ else 0

theorem muHat_nonneg
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (g) (v) : 0 ≤ muHat F P n g v := by
  unfold muHat
  grind

theorem muHat_of_mem (g)
    (p) : muHat F P n g p.val = tiltedMu F P n g.val p := by
  unfold muHat
  simp

end

section
variable (A : Model F P J m)

section
variable {s : P.MemoryState (J + F.ell)}

def edgeFresh (c : EdgeChoice A s)
    (x : P.BigGroup × Fin (J + F.ell))  :=
  ¬ (A.pattern c.2.2.1).shared x.1.val x.2 ∧ x.2 ∉ c.2.2.2.2.2.1 x.1

def edgeSlotCond
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) (t)
    (c : EdgeChoice A s) (x)  :=
  edgeFresh A c x ∧ ((permuteActive c.2.1 t).2.1 x.1.val x.2).val = vals x

end

/-- Indicator multiplier constraining the fresh slots `Sl` of one edge. -/
def edgeMult (Sl : Finset (P.BigGroup × Fin (J + F.ell)))
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    (s t : P.MemoryState (J + F.ell)) → EdgeChoice A s → ℝ :=
  fun _ t c => if ∀ x ∈ Sl, edgeSlotCond A vals t c x then 1 else 0

end

theorem norm_imaginaryPower (k) (ζ) : ‖imaginaryPower k ζ‖ = 1 := by
  unfold imaginaryPower
  rw [show ζ * Real.log k * Complex.I = (ζ * Real.log k : ℝ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem coefficient_le_sup {ell : ℕ} (ν : Pattern P J ell m) (a b : P.BigLabels (J + ell))
    (u : P.BigAux J) : ‖ν.coefficient a b u‖ ≤ coefficientSup ν := by
  unfold coefficientSup
  exact le_csSup (Set.finite_range _).bddAbove ⟨(a, b, u), rfl⟩

section
variable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)

theorem norm_coef_major :
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ =
      |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s)
        (permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) := by
  have hsup := coefficientSup_nonneg (A.pattern c.2.2.1)
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    change ‖(coefficientSup (A.pattern c.2.2.1) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    change ‖(coefficientSup (A.pattern c.2.2.1) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]

theorem norm_coef_le_major :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ := by
  rw [norm_coef_major]
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _

end

/-- The edge weight apart from its fresh tilted masses. -/
def edgeRest (rho) (ν : Pattern P J F.ell m) (u)
    (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)  :=
  ν.auxMass u * (∏ g : P.BigGroup, P.V g.val ^ (-((tr.2.1 g).card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J ss.1 * smallDamping F J tt.1 *
    rho ^ (∑ g : P.BigGroup, (zeroMemoryIndices (ss.2.2 g)).card +
      ∑ g : P.BigGroup, (zeroMemoryIndices (tt.2.2 g)).card)

variable (A : Model F P J m) (n : ℕ) (rho : ℝ)

section
variable (ν : Pattern P J F.ell m) (u : P.Aux J) (ss tt : P.MemoryState (J + F.ell)) (tr : TransferChoice ss)

theorem rawEdgeWeight_eq :
    rawEdgeWeight A n rho ν u ss tt tr =
      freshBigFactor F n ν tr.2.1 tt.2.1 * edgeRest rho ν u ss tt tr := by
  unfold rawEdgeWeight edgeRest
  ring

theorem rawEdgeWeight_relabel
    (g) (h : Fin (J + F.ell)) (p)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g) :
    rawEdgeWeight A n rho ν u ss (relabelState g h p tt) tr *
        tiltedMu F P n g.val (tt.2.1 g.val h) =
      rawEdgeWeight A n rho ν u ss tt tr * tiltedMu F P n g.val p := by
  rw [rawEdgeWeight_eq, rawEdgeWeight_eq]
  have hR : edgeRest rho ν u ss (relabelState g h p tt) tr = edgeRest rho ν u ss tt tr := rfl
  have hF := show freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) * tiltedMu F P n g.val (tt.2.1 g.val h) = freshBigFactor F n ν tr.2.1 tt.2.1 * tiltedMu F P n g.val p by
      have key := show (∏ x : P.BigGroup × Fin (J + F.ell), if (fun x => ν.shared x.1.val x.2 ∨ x.2 ∈ tr.2.1 x.1) x then (1 : ℝ) else tiltedMu F P n x.1.val (relabelLabels tt.2.1 g h p x.1.val x.2)) * tiltedMu F P n g.val (tt.2.1 g.val h) = (∏ x : P.BigGroup × Fin (J + F.ell), if (fun x => ν.shared x.1.val x.2 ∨ x.2 ∈ tr.2.1 x.1) x then (1 : ℝ) else tiltedMu F P n x.1.val (tt.2.1 x.1.val x.2)) * tiltedMu F P n g.val p by
          let f : P.BigGroup × Fin (J + F.ell) → ℝ := fun x =>
            if (fun x => ν.shared x.1.val x.2 ∨ x.2 ∈ tr.2.1 x.1) x then 1 else tiltedMu F P n x.1.val (tt.2.1 x.1.val x.2)
          have hpt : (fun x =>
              if (fun x => ν.shared x.1.val x.2 ∨ x.2 ∈ tr.2.1 x.1) x then 1 else tiltedMu F P n x.1.val (relabelLabels tt.2.1 g h p x.1.val x.2)) =
              Function.update f (g, h) (tiltedMu F P n g.val p) := by
            funext x
            grind [relabelLabels_self, relabelLabels_of_ne]
          grind [prod_update_mul]
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
      unfold freshBigFactor
      convert key
  change freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
      edgeRest rho ν u ss (relabelState g h p tt) tr * tiltedMu F P n g.val (tt.2.1 g.val h) = _
  grind

end

variable (theta : ℝ) (i : Fin n)

section
variable (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s) (t : P.MemoryState (J + F.ell))

/-- One literal choice term of the majorant absolute edge kernel. -/
def eterm  :=
  if edgeChoiceValid (majorantModel A) .all i s t c then
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ else 0

theorem eterm_nonneg :
    0 ≤ eterm A n rho theta i s c t := by
  unfold eterm
  positivity

end

section
variable (B : ℕ) (v : ℝ) (hv : 0 ≤ v) (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p) (hmassJ : ∀ (g : P.BigGroup) (forb : Finset (P.Prime g.val)), forb.card ≤ J → (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter (fun p => p ∉ forb), tiltedMu F P n g.val p) (s : P.MemoryState (J + F.ell)) (c : EdgeChoice A s)
include hv hμ hmassJ

/-- Constraining one more fresh slot, uniformly in a relabelling-invariant constraint `Q`. -/
theorem edge_single
    (Q : P.MemoryState (J + F.ell) → Prop) (x)
    (hQ : ∀ p t, Q (relabelState x.1 (c.2.1 x.1.val x.2) p t) ↔ Q t) (vx) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val ∧ edgeFresh A c x ∧ ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
        if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0 := by
  have hf0 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      0 ≤ eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    fun t => mul_nonneg (eterm_nonneg _ _ _ _ _ _ _ _) (pow_nonneg hv _)
  have hRHS0 : 0 ≤ 2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
      if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0 :=
    mul_nonneg (mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _)) (Finset.sum_nonneg fun t _ => by
          grind)
  by_cases hfr : edgeFresh A c x
  swap
  · rwa [Finset.sum_eq_zero fun t _ => ite_eq_right (fun h => hfr h.2.1)]
  by_cases hvx : vx ∈ P.primes x.1.val
  swap
  · have hz : ∀ t : BoundedMemoryState P (J + F.ell) B, ¬ (Q t.val ∧ edgeFresh A c x ∧
        ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx) := by
      grind
    rwa [Finset.sum_eq_zero fun t _ => ite_eq_right (hz t)]
  let α : P.Prime x.1.val := ⟨vx, hvx⟩
  let k := c.2.1 x.1.val x.2
  let T := Finset.univ.filter (fun t : BoundedMemoryState P (J + F.ell) B =>
    Q t.val ∧ edgeChoiceValid (majorantModel A) .all i s t.val c ∧ t.val.2.1 x.1.val k = α)
  let S := Finset.univ.filter (fun t : BoundedMemoryState P (J + F.ell) B => Q t.val)
  let forb : Finset (P.Prime x.1.val) :=
    ((A.pattern c.2.2.1).changed x.1.val).image (c.2.2.2.1 x.1.val)
  let Q' := Finset.univ.filter (fun p => p ∉ forb)
  have key := relabel_sum_le
    (fun t =>
      eterm A n rho theta i s c t.val * P.memoryWeight v t.val) T S Q'
    (fun t p => relabelB x.1 k p t) (tiltedMu F P n x.1.val) (tiltedMu F P n x.1.val α) (1 / 2)
    (fun t _ => hf0 t) (fun t _ => hf0 t) (hμ _ _).le (by norm_num) (hmassJ x.1 forb (Finset.card_image_le.trans
          ((Finset.card_le_univ _).trans (Fintype.card_fin J).le)))
    (by
      intro t ht p _
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, (hQ p t.val).mpr ht.2.1⟩)
    (by
      intro t1 ht1 p1 _ t2 ht2 p2 _ he
      have he' : relabelState x.1 k p1 t1.val = relabelState x.1 k p2 t2.val :=
        congrArg Subtype.val he
      refine ⟨?_, by
          have h3 := congrArg (fun z => z.2.1 x.1.val k) he'
          change relabelLabels t1.val.2.1 x.1 k p1 x.1.val k =
            relabelLabels t2.val.2.1 x.1 k p2 x.1.val k at h3
          rwa [relabelLabels_self, relabelLabels_self] at h3⟩
      apply Subtype.ext
      have h1 : t1.val.2.1 x.1.val k = α := by grind
      have h2 : t2.val.2.1 x.1.val k = α := by grind
      calc t1.val = relabelState x.1 k α (relabelState x.1 k p1 t1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState x.1 k α (relabelState x.1 k p2 t2.val) := by grind
        _ = t2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    (by
      intro t ht p hp
      obtain ⟨-, -, hval, hlab⟩ := Finset.mem_filter.1 ht
      have hpf : p ∉ forb := by grind
      have hr := (show edgeChoiceValid (majorantModel A) .all i s (relabelState x.1 (c.2.1 x.1.val x.2) p t.val) c ∧ eterm A n rho theta i s c t.val * tiltedMu F P n x.1.val p = eterm A n rho theta i s c (relabelState x.1 (c.2.1 x.1.val x.2) p t.val) * tiltedMu F P n x.1.val (t.val.2.1 x.1.val (c.2.1 x.1.val x.2)) by
          have hban : ∀ j ∈ (A.pattern c.2.2.1).changed x.1.val, c.2.2.2.1 x.1.val j ≠ p := (by grind)
          have hval' : edgeChoiceValid (majorantModel A) .all i s
              (relabelState x.1 (c.2.1 x.1.val x.2) p t.val) c := by
            refine ⟨?_, trivial⟩
            rw [permuteActive_relabel]
            obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hval.1
            refine ⟨h1, ?_, ?_, ?_, h5, ?_⟩
            · intro g'
              change Function.Injective (relabelLabels (Erdos821.S2Core.permuteActive c.2.1 t.val).2.1 x.1 x.2 p g'.val) ∧
                ∀ i, (Erdos821.S2Core.permuteActive c.2.1 t.val).1 g' (relabelLabels (Erdos821.S2Core.permuteActive c.2.1 t.val).2.1 x.1 x.2 p g'.val i) = 0
              rw [relabelLabels_ne_group _ x.1 x.2 p _ (by
                  intro he
                  have h1' := g'.property
                  have h2' := x.1.property
                  rw [he] at h1'
                  rw [h1'] at h2'
                  exact Bool.false_ne_true h2')]
              exact h2 g'
            · intro g' i hsh'
              change (Erdos821.S2Core.permuteActive c.1 s).2.1 g' i = relabelLabels (Erdos821.S2Core.permuteActive c.2.1 t.val).2.1 x.1 x.2 p g' i
              by_cases hg : g' = x.1.val
              · subst hg
                rw [relabelLabels_ne_slot _ x.1 x.2 p i (fun hi => hfr.1 (hi ▸ hsh'))]
                exact h3 _ i hsh'
              · rw [relabelLabels_ne_group _ x.1 x.2 p g' hg]
                exact h3 g' i hsh'
            · intro g' i hi j
              refine ⟨(h4 g' i hi j).1, ?_⟩
              change c.2.2.2.1 g' i ≠ relabelLabels (Erdos821.S2Core.permuteActive c.2.1 t.val).2.1 x.1 x.2 p g' j
              by_cases hg : g' = x.1.val
              · subst hg
                by_cases hj : j = x.2
                · subst hj
                  rw [relabelLabels_self]
                  exact hban i hi
                · rw [relabelLabels_ne_slot _ x.1 x.2 p j hj]
                  exact (h4 _ i hi j).2
              · rw [relabelLabels_ne_group _ x.1 x.2 p g' hg]
                exact (h4 g' i hi j).2
            · intro g'
              obtain ⟨a1, a2, a3, a4, a5⟩ := h6 g'
              refine ⟨a1, a2, a3, ?_, a5⟩
              intro i
              obtain ⟨b1, b2, b3⟩ := a4 i
              refine ⟨?_, b2, b3⟩
              change _ = relabelLabels (Erdos821.S2Core.permuteActive c.2.1 t.val).2.1 x.1 x.2 p g'.val i.val
              rwa [relabelLabels_of_ne _ x.1 x.2 p g' i.val (by
                  intro he
                  simp only [Prod.mk.injEq] at he
                  obtain ⟨rfl, hih⟩ := he
                  exact hfr.2 (hih ▸ i.property))]
          refine ⟨hval', ?_⟩
          unfold eterm
          rw [ite_eq_left hval, ite_eq_left hval', norm_coef_major, norm_coef_major, permuteActive_relabel]
          have hW' := congrArg abs (rawEdgeWeight_relabel A n rho _ c.2.2.2.1 (permuteActive c.1 s)
                (permuteActive c.2.1 t.val) c.2.2.2.2 x.1 x.2 p hfr.1 hfr.2)
          rw [abs_mul, abs_mul, abs_of_pos (hμ _ _), abs_of_pos (hμ _ _)] at hW'
          change _ * tiltedMu F P n x.1.val (t.val.2.1 x.1.val (c.2.1 x.1.val x.2)) = _ at hW'
          grind).2
      change eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p =
        eterm A n rho theta i s c (relabelState x.1 k p t.val) *
          P.memoryWeight v (relabelState x.1 k p t.val) * tiltedMu F P n x.1.val α
      rw [memoryWeight_relabelState, ← hlab]
      grind)
  rw [show ∑ t : BoundedMemoryState P (J + F.ell) B, (if Q t.val ∧ edgeFresh A c x ∧ ((permuteActive c.2.1 t.val).2.1 x.1.val x.2).val = vx then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) = ∑ t ∈ T, eterm A n rho theta i s c t.val * P.memoryWeight v t.val by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases hval : edgeChoiceValid (majorantModel A) .all i s t.val c
      · by_cases hc : Q t.val ∧ t.val.2.1 x.1.val k = α
        · rw [ite_eq_left ⟨hc.1, hfr, congrArg Subtype.val hc.2⟩, ite_eq_left ⟨hc.1, hval, hc.2⟩]
        · rw [ite_eq_right, ite_eq_right]
          · grind
          · exact fun h => hc ⟨h.1, Subtype.ext h.2.2⟩
      · have hf : eterm A n rho theta i s c t.val = 0 := by
          unfold eterm
          grind
        grind, (Finset.sum_filter _ _).symm, muHat_of_mem F P n x.1 α]
  linarith

/-- All constrained fresh slots of one edge choice. -/
theorem edge_slots
    (vals) :
    ∀ Sl,
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      rw [Finset.sum_congr rfl (fun t _ => (show ∀ t : BoundedMemoryState P (J + F.ell) B, (if ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) = if (∀ x ∈ S, edgeSlotCond A vals t.val c x) ∧ edgeFresh A c y ∧ ((permuteActive c.2.1 t.val).2.1 y.1.val y.2).val = vals y then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0 by
          intro t
          by_cases h1 : ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
          · rw [ite_eq_left h1, ite_eq_left ⟨fun x hx => h1 x (Finset.mem_insert_of_mem hx),
              h1 y (Finset.mem_insert_self y S)⟩]
          · rw [ite_eq_right h1, ite_eq_right]
            rintro ⟨h2, h3⟩
            apply h1
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact h3
            grind) t)]
      have hstep := edge_single A n rho theta i B v hv hμ hmassJ s c
        (fun t => ∀ x ∈ S, edgeSlotCond A vals t c x) y (by
            intro p t
            have hx : ∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x ↔
                edgeSlotCond A vals t c x := by
              intro x hxS
              unfold edgeSlotCond
              rw [permuteActive_relabel]
              change edgeFresh A c x ∧
                  (relabelLabels (permuteActive c.2.1 t).2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
              rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 (by grind)]
            grind) (vals y)
      calc _ ≤ _ := by
            convert hstep
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg two_pos.le (muHat_nonneg F P n hμ _ _))
        _ = _ := by grind

end

theorem absEdge_eq_eterm
    (s t) :
    absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s, eterm A n rho theta i s c t :=
  rfl
