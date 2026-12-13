module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Erdos821.P3High.HistoryPath
public import Erdos821.S2High.Majorant

/-! Constraining one fresh coordinate: an injective relabelling of that coordinate into all
values multiplies the constrained mass by the total value mass. -/

@[expose] public noncomputable section

namespace Erdos821.P3High

section

theorem relabel_sum_le {X Q : Type*} [DecidableEq X] (f : X → ℝ) (T S : Finset X)
    (Q' : Finset Q) (Φ : X → Q → X) (μ : Q → ℝ) (μ0 c : ℝ)
    (hfS : ∀ x ∈ S, 0 ≤ f x) (hfT : ∀ x ∈ T, 0 ≤ f x) (hμ0 : 0 ≤ μ0) (hc : 0 < c)
    (hmass : c ≤ ∑ p ∈ Q', μ p)
    (hmaps : ∀ x ∈ T, ∀ p ∈ Q', Φ x p ∈ S)
    (hinj : ∀ x1 ∈ T, ∀ p1 ∈ Q', ∀ x2 ∈ T, ∀ p2 ∈ Q',
      Φ x1 p1 = Φ x2 p2 → x1 = x2 ∧ p1 = p2)
    (hscale : ∀ x ∈ T, ∀ p ∈ Q', f x * μ p = f (Φ x p) * μ0) :
    ∑ x ∈ T, f x ≤ μ0 / c * ∑ x ∈ S, f x := by
  have hinjOn : Set.InjOn (fun z : X × Q => Φ z.1 z.2) ↑(T ×ˢ Q') := by
    intro z1 hz1 z2 hz2 h
    rw [Finset.coe_product, Set.mem_prod] at hz1 hz2
    have := hinj z1.1 hz1.1 z1.2 hz1.2 z2.1 hz2.1 z2.2 hz2.2 h
    exact Prod.ext this.1 this.2
  have hsub : (T ×ˢ Q').image (fun z : X × Q => Φ z.1 z.2) ⊆ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_product] at hz
    exact hmaps z.1 hz.1 z.2 hz.2
  have key := calc _ ≤ ∑ z ∈ T ×ˢ Q', f z.1 * μ z.2 :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_left hmass (Finset.sum_nonneg hfT)) (by
          rw [Finset.sum_mul_sum, Finset.sum_product])
      _ = ∑ z ∈ T ×ˢ Q', f (Φ z.1 z.2) * μ0 := by
          apply Finset.sum_congr rfl
          intro z hz
          grind
      _ = μ0 * ∑ y ∈ (T ×ˢ Q').image fun z => Φ z.1 z.2, f y := by
          rw [Finset.sum_image hinjOn, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ μ0 * ∑ x ∈ S, f x := by
          apply mul_le_mul_of_nonneg_left _ hμ0
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hfS x hx
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end

/-! Replacing one big active label of a memory state, and its effect on tilted products. -/

section
open Erdos821.Blueprint.Graph hiding permuteActive
open Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

section
variable {M : ℕ}

section
variable (a : P.Labels M) (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val)

/-- Replace the label of big group `g` at slot `h`. -/
def relabelLabels :
    P.Labels M :=
  Function.update a g.val <| Function.update (a g.val) h p

def relabelState (t : P.MemoryState M) : P.MemoryState M :=
  (t.1, relabelLabels t.2.1 g h p, t.2.2)

end

section
variable (a : P.Labels M) (g : P.BigGroup) (h : Fin M)

section
variable (p : P.Prime g.val)

theorem relabelLabels_self : relabelLabels a g h p g.val h = p := by
  simp [relabelLabels]

theorem relabelLabels_ne_group (g' : P.Group) (hg : g' ≠ g.val) :
    relabelLabels a g h p g' = a g' := by
  simp [relabelLabels, Function.update_of_ne hg]

theorem relabelLabels_ne_slot (i : Fin M) (hi : i ≠ h) :
    relabelLabels a g h p g.val i = a g.val i := by
  simp [relabelLabels, Function.update_of_ne hi]

/-- Away from the replaced big slot every label is unchanged. -/
theorem relabelLabels_of_ne (g' : P.BigGroup) (i : Fin M) (hx : (g', i) ≠ (g, h)) :
    relabelLabels a g h p g'.val i = a g'.val i := by
  by_cases hg : g' = g
  · subst hg
    exact relabelLabels_ne_slot a g' h p i fun hi => hx <| by rw [hi]
  · rw [relabelLabels_ne_group a g h p g'.val fun he => hg <| Subtype.ext he]

end

theorem relabelLabels_relabel (p q : P.Prime g.val) :
    relabelLabels (relabelLabels a g h q) g h p = relabelLabels a g h p := by
  funext g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · rw [relabelLabels_ne_slot _ g h p i hi, relabelLabels_ne_slot _ g h q i hi,
        relabelLabels_ne_slot _ g h p i hi]
  · rw [relabelLabels_ne_group _ g h p g' hg, relabelLabels_ne_group _ g h q g' hg,
      relabelLabels_ne_group _ g h p g' hg]

theorem relabelLabels_eq_self :
    relabelLabels a g h (a g.val h) = a := by
  funext g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · rw [relabelLabels_ne_slot _ g h _ i hi]
  · rw [relabelLabels_ne_group _ g h _ g' hg]

end

section
variable (g : P.BigGroup) (h : Fin M) (p q : P.Prime g.val) (t : P.MemoryState M)

theorem relabelState_relabel :
    relabelState g h p (relabelState g h q t) = relabelState g h p t := by
  simp only [relabelState, relabelLabels_relabel]

theorem relabelState_eq_self :
    relabelState g h (t.2.1 g.val h) t = t := by
  simp only [relabelState, relabelLabels_eq_self]

end

theorem memoryWeight_relabelState (v : ℝ) (g : P.BigGroup) (h : Fin M)
    (p : P.Prime g.val) (t : P.MemoryState M) :
    P.memoryWeight v (relabelState g h p t) = P.memoryWeight v t := rfl

end

/-- Relabelling on the bounded state type. -/
def relabelB {M B : ℕ} (g : P.BigGroup) (h : Fin M) (p : P.Prime g.val)
    (t : BoundedMemoryState P M B) : BoundedMemoryState P M B :=
  ⟨relabelState g h p t.val, t.property⟩

/-- Relabelling commutes with the endpoint permutation, moving the slot. -/
theorem permuteActive_relabel {M : ℕ} (τ : P.Permutations M) (g : P.BigGroup) (h : Fin M)
    (p : P.Prime g.val) (t : P.MemoryState M) :
    Erdos821.S2Core.permuteActive τ (relabelState g (τ g.val h) p t) =
      relabelState g h p (Erdos821.S2Core.permuteActive τ t) := by
  simp only [Erdos821.S2Core.permuteActive, relabelState, Prod.mk.injEq, true_and, and_true]
  funext g' i
  show relabelLabels t.2.1 g (τ g.val h) p g' (τ g' i) = relabelLabels (P.act τ t.2.1) g h p g' i
  by_cases hg : g' = g.val
  · subst hg
    by_cases hi : i = h
    · subst hi
      simp only [relabelLabels_self]
    · rw [relabelLabels_ne_slot _ g _ p _ fun he => hi <| τ g.val |>.injective he, relabelLabels_ne_slot _ g h p i hi]
      rfl
  · rw [relabelLabels_ne_group _ g _ p g' hg, relabelLabels_ne_group _ g h p g' hg]
    rfl

theorem prod_update_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (x : ι) (a : ℝ) :
    (∏ y, Function.update f x a y) * f x = (∏ y, f y) * a := by
  rw [Finset.prod_update_of_mem <| Finset.mem_univ x,
    Finset.prod_eq_mul_prod_sdiff_singleton x f fun hx => hx (Finset.mem_univ x) |>.elim]
  ring

/-- A product of tilted label masses over unconditioned big slots scales at the replaced slot. -/
theorem tilted_prod_relabel (F : FixedData) (n : ℕ) {M : ℕ}
    (cond : P.BigGroup × Fin M → Prop) (a : P.Labels M) (g : P.BigGroup) (h : Fin M)
    (p : P.Prime g.val) (hc : ¬ cond (g, h)) :
    (∏ x : P.BigGroup × Fin M,
        if cond x then (1 : ℝ) else tiltedMu F P n x.1.val <| relabelLabels a g h p x.1.val x.2) *
      tiltedMu F P n g.val (a g.val h) =
    (∏ x : P.BigGroup × Fin M,
        if cond x then (1 : ℝ) else tiltedMu F P n x.1.val <| a x.1.val x.2) *
      tiltedMu F P n g.val p := by
  let f := fun x =>
    if cond x then (1 : ℝ) else tiltedMu F P n x.1.val <| a x.1.val x.2
  have hpt : (fun x : P.BigGroup × Fin M =>
      if cond x then (1 : ℝ) else tiltedMu F P n x.1.val <| relabelLabels a g h p x.1.val x.2) =
      Function.update f (g, h) (tiltedMu F P n g.val p) := by
    funext x
    by_cases hx : x = (g, h)
    · subst hx
      simp only [Function.update_self, ite_eq_right hc, relabelLabels_self]
    · rw [Function.update_of_ne hx]
      simp only [f]
      rcases x with ⟨g', i⟩
      rw [relabelLabels_of_ne a g h p g' i hx]
  have hf : f (g, h) = tiltedMu F P n g.val (a g.val h) := ite_eq_right hc
  rw [hpt, ← hf]
  apply prod_update_mul

end

/-! Conditional edge rows: constraining fresh target slots to prescribed values costs one
tilted point mass (times two, for the free-label ban) per slot.  The constrained slots are
filled after stores, promotions and the step are fixed; the coefficient is replaced by its
pattern supremum (the majorant model has the same pattern mass). -/

open Erdos821.Blueprint.Graph hiding permuteActive
open Erdos821.S2Core Erdos821.S2High Erdos821.P3Lowrank
attribute [local instance] Classical.propDecidable
attribute [local instance] bmsFintype
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

/-- Tilted point mass of a natural value in a big group; zero outside the group. -/
def muHat (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.BigGroup) (v : ℕ) : ℝ :=
  if hv : v ∈ P.primes g.val then tiltedMu F P n g.val ⟨v, hv⟩ else 0

theorem muHat_nonneg (F : FixedData) (P : PrimeGroups) (n : ℕ)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (g : P.BigGroup) (v : ℕ) : 0 ≤ muHat F P n g v := by
  unfold muHat
  split_ifs with hv
  · exact hμ g ⟨v, hv⟩ |>.le
  · exact le_rfl

theorem muHat_of_mem (F : FixedData) (P : PrimeGroups) (n : ℕ) (g : P.BigGroup)
    (p : P.Prime g.val) : muHat F P n g p.val = tiltedMu F P n g.val p := by
  unfold muHat
  simp

section
variable (A : Model F P J m)

section
variable {s : P.MemoryState <| J + F.ell} (vals : P.BigGroup × Fin (J + F.ell) → ℕ)
  (t : P.MemoryState <| J + F.ell) (c : EdgeChoice A s) (x : P.BigGroup × Fin (J + F.ell))

def edgeFresh : Prop :=
  ¬ (A.pattern c.2.2.1).shared x.1.val x.2 ∧ x.2 ∉ c.2.2.2.2.2.1 x.1

def edgeSlotCond : Prop :=
  edgeFresh A c x ∧ (Erdos821.S2Core.permuteActive c.2.1 t |>.2.1 x.1.val x.2).val = vals x

end

/-- Indicator multiplier constraining the fresh slots `Sl` of one edge. -/
def edgeMult (Sl : Finset (P.BigGroup × Fin (J + F.ell)))
    (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℝ :=
  fun _ t c => if ∀ x ∈ Sl, edgeSlotCond A vals t c x then 1 else 0

end

theorem norm_imaginaryPower (k : ℕ) (ζ : ℝ) : ‖imaginaryPower k ζ‖ = 1 := by
  unfold imaginaryPower
  rw [show (ζ : ℂ) * (Real.log k : ℂ) * Complex.I = ((ζ * Real.log k : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem coefficient_le_sup {ell : ℕ} (ν : Pattern P J ell m) (a b : P.BigLabels <| J + ell)
    (u : P.BigAux J) : ‖ν.coefficient a b u‖ ≤ coefficientSup ν := by
  exact le_csSup (Set.finite_range _).bddAbove ⟨(a, b, u), rfl⟩

section
variable (A : Model F P J m)

section
variable (n : ℕ) (rho theta : ℝ) (i : Fin n) (s t : P.MemoryState <| J + F.ell)
  (c : EdgeChoice A s)

theorem norm_coef_major :
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ =
      |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s)
        (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) := by
  have hsup := coefficientSup_nonneg <| A.pattern c.2.2.1
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  congr 1
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    change ‖((coefficientSup <| A.pattern c.2.2.1 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    change ‖((coefficientSup <| A.pattern c.2.2.1 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsup]

theorem norm_coef_le_major :
    ‖edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ := by
  rw [norm_coef_major]
  simp only [edgeChoiceCoefficient]
  rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ <| abs_nonneg _
  split_ifs
  · rw [norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _
  · rw [norm_star, norm_mul, norm_imaginaryPower, mul_one]
    exact coefficient_le_sup _ _ _ _

end

/-- Replacing a fresh target label by a label outside the ban keeps the raw edge valid. -/
theorem rawEdgeValid_relabel (ν : Pattern P J F.ell m) (fwd : Bool)
    (u : P.Aux J) (ss tt : P.MemoryState <| J + F.ell) (tr : TransferChoice ss)
    (g : P.BigGroup) (h : Fin <| J + F.ell) (p : P.Prime g.val)
    (hv : rawEdgeValid A ν fwd u ss tt tr) (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g)
    (hban : ∀ i ∈ ν.changed g.val, u g.val i ≠ p) :
    rawEdgeValid A ν fwd u ss (relabelState g h p tt) tr := by
  dsimp only [rawEdgeValid] at hv ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  refine ⟨h1, ?_, ?_, ?_, h5, ?_⟩
  · intro g'
    have hne : g'.val ≠ g.val := by
      intro he
      have h1' := g'.property
      have h2' := g.property
      rw [he] at h1'
      rw [h1'] at h2'
      exact Bool.false_ne_true h2'
    change Function.Injective (relabelLabels tt.2.1 g h p g'.val) ∧
      ∀ i, tt.1 g' (relabelLabels tt.2.1 g h p g'.val i) = 0
    rw [relabelLabels_ne_group _ g h p _ hne]
    exact h2 g'
  · intro g' i hsh'
    change ss.2.1 g' i = relabelLabels tt.2.1 g h p g' i
    by_cases hg : g' = g.val
    · subst hg
      have hi : i ≠ h := fun hi => hsh <| hi ▸ hsh'
      rw [relabelLabels_ne_slot _ g h p i hi]
      exact h3 _ i hsh'
    · rw [relabelLabels_ne_group _ g h p g' hg]
      exact h3 g' i hsh'
  · intro g' i hi j
    refine ⟨h4 g' i hi j |>.1, ?_⟩
    change u g' i ≠ relabelLabels tt.2.1 g h p g' j
    by_cases hg : g' = g.val
    · subst hg
      by_cases hj : j = h
      · subst hj
        rw [relabelLabels_self]
        exact hban i hi
      · rw [relabelLabels_ne_slot _ g h p j hj]
        exact h4 _ i hi j |>.2
    · rw [relabelLabels_ne_group _ g h p g' hg]
      exact h4 g' i hi j |>.2
  · intro g'
    obtain ⟨a1, a2, a3, a4, a5⟩ := h6 g'
    refine ⟨a1, a2, a3, ?_, a5⟩
    intro i
    obtain ⟨b1, b2, b3⟩ := a4 i
    refine ⟨?_, b2, b3⟩
    change _ = relabelLabels tt.2.1 g h p g'.val i.val
    have hx : (g', i.val) ≠ (g, h) := by
      intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hih⟩ := he
      exact hpr <| hih ▸ i.property
    rw [relabelLabels_of_ne _ g h p g' i.val hx]
    exact b1

end

section
variable (A : Model F P J m) (n : ℕ) (rho : ℝ) (ν : Pattern P J F.ell m) (u : P.Aux J)
  (ss tt : P.MemoryState <| J + F.ell) (tr : TransferChoice ss)

/-- The edge weight apart from its fresh tilted masses. -/
def edgeRest : ℝ :=
  ν.auxMass u * (∏ g : P.BigGroup, P.V g.val ^ (-(tr.2.1 g |>.card : ℤ))) *
    smallTargetFactor (P := P) F * smallDamping F J ss.1 * smallDamping F J tt.1 *
    rho ^ ((∑ g : P.BigGroup, (zeroMemoryIndices <| ss.2.2 g).card) +
      (∑ g : P.BigGroup, (zeroMemoryIndices <| tt.2.2 g).card))

theorem rawEdgeWeight_eq :
    rawEdgeWeight A n rho ν u ss tt tr =
      freshBigFactor F n ν tr.2.1 tt.2.1 * edgeRest rho ν u ss tt tr := by
  unfold rawEdgeWeight edgeRest
  ring

end

theorem freshBigFactor_relabel (n : ℕ) (ν : Pattern P J F.ell m)
    (prom : P.BigGroup → Finset (Fin <| J + F.ell)) (a : P.Labels <| J + F.ell)
    (g : P.BigGroup) (h : Fin <| J + F.ell) (p : P.Prime g.val)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ prom g) :
    freshBigFactor F n ν prom (relabelLabels a g h p) * tiltedMu F P n g.val (a g.val h) =
      freshBigFactor F n ν prom a * tiltedMu F P n g.val p := by
  have key := tilted_prod_relabel F n
    (fun x : P.BigGroup × Fin (J + F.ell) => ν.shared x.1.val x.2 ∨ x.2 ∈ prom x.1)
    a g h p <| by simp only [not_or]; exact ⟨hsh, hpr⟩
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type] at key
  unfold freshBigFactor
  convert key

variable (A : Model F P J m) (n : ℕ)

theorem rawEdgeWeight_relabel (rho : ℝ) (ν : Pattern P J F.ell m)
    (u : P.Aux J) (ss tt : P.MemoryState <| J + F.ell) (tr : TransferChoice ss)
    (g : P.BigGroup) (h : Fin <| J + F.ell) (p : P.Prime g.val)
    (hsh : ¬ ν.shared g.val h) (hpr : h ∉ tr.2.1 g) :
    rawEdgeWeight A n rho ν u ss (relabelState g h p tt) tr *
        tiltedMu F P n g.val (tt.2.1 g.val h) =
      rawEdgeWeight A n rho ν u ss tt tr * tiltedMu F P n g.val p := by
  rw [rawEdgeWeight_eq, rawEdgeWeight_eq]
  have hR : edgeRest rho ν u ss (relabelState g h p tt) tr = edgeRest rho ν u ss tt tr := rfl
  have hF := freshBigFactor_relabel n ν tr.2.1 tt.2.1 g h p hsh hpr
  change freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
      edgeRest rho ν u ss (relabelState g h p tt) tr * tiltedMu F P n g.val (tt.2.1 g.val h) = _
  rw [hR]
  calc freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
        edgeRest rho ν u ss tt tr * tiltedMu F P n g.val (tt.2.1 g.val h)
      = freshBigFactor F n ν tr.2.1 (relabelLabels tt.2.1 g h p) *
          tiltedMu F P n g.val (tt.2.1 g.val h) * edgeRest rho ν u ss tt tr := by ring
    _ = freshBigFactor F n ν tr.2.1 tt.2.1 * tiltedMu F P n g.val p *
          edgeRest rho ν u ss tt tr := by rw [hF]
    _ = _ := by ring

variable (rho theta : ℝ) (i : Fin n)

section
variable (s : P.MemoryState <| J + F.ell) (c : EdgeChoice A s) (t : P.MemoryState <| J + F.ell)

/-- One literal choice term of the majorant absolute edge kernel. -/
def eterm : ℝ :=
  if edgeChoiceValid (majorantModel A) .all i s t c then
    ‖edgeChoiceCoefficient (majorantModel A) n rho theta i s t c‖ else 0

theorem eterm_nonneg :
    0 ≤ eterm A n rho theta i s c t := by
  unfold eterm
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

end

theorem eterm_relabel
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (s : P.MemoryState <| J + F.ell) (c : EdgeChoice A s) (t : P.MemoryState <| J + F.ell)
    (x : P.BigGroup × Fin (J + F.ell)) (p : P.Prime x.1.val) (hfr : edgeFresh A c x)
    (hval : edgeChoiceValid (majorantModel A) .all i s t c)
    (hban : ∀ j ∈ A.pattern c.2.2.1 |>.changed x.1.val, c.2.2.2.1 x.1.val j ≠ p) :
    edgeChoiceValid (majorantModel A) .all i s (relabelState x.1 (c.2.1 x.1.val x.2) p t) c ∧
    eterm A n rho theta i s c t * tiltedMu F P n x.1.val p =
      eterm A n rho theta i s c (relabelState x.1 (c.2.1 x.1.val x.2) p t) *
        tiltedMu F P n x.1.val (t.2.1 x.1.val <| c.2.1 x.1.val x.2) := by
  have hval' : edgeChoiceValid (majorantModel A) .all i s
      (relabelState x.1 (c.2.1 x.1.val x.2) p t) c := by
    refine ⟨?_, trivial⟩
    have hv1 := hval.1
    change rawEdgeValid (majorantModel A) (majorantModel A |>.pattern c.2.2.1) (edgeForward i)
      c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s)
      (Erdos821.S2Core.permuteActive c.2.1 <| relabelState x.1 (c.2.1 x.1.val x.2) p t) c.2.2.2.2
    rw [permuteActive_relabel]
    exact rawEdgeValid_relabel _ _ _ _ _ _ _ x.1 x.2 p hv1 hfr.1 hfr.2 hban
  refine ⟨hval', ?_⟩
  unfold eterm
  rw [ite_eq_left hval, ite_eq_left hval', norm_coef_major, norm_coef_major, permuteActive_relabel]
  have hW := rawEdgeWeight_relabel A n rho (A.pattern c.2.2.1) c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s)
    (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 x.1 x.2 p hfr.1 hfr.2
  have hW' := congrArg abs hW
  rw [abs_mul, abs_mul, abs_of_pos <| hμ _ _, abs_of_pos <| hμ _ _] at hW'
  change _ * tiltedMu F P n x.1.val (t.2.1 x.1.val <| c.2.1 x.1.val x.2) = _ at hW'
  calc |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s)
          (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2| * coefficientSup (A.pattern c.2.2.1) *
        tiltedMu F P n x.1.val p
      = |rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s)
          (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2| * tiltedMu F P n x.1.val p *
          coefficientSup (A.pattern c.2.2.1) := by ring
    _ = _ := by rw [← hW']; ring

section
variable (B : ℕ) (v : ℝ) (hv : 0 ≤ v)
  (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
  (hmassJ : ∀ (g : P.BigGroup) (forb : Finset <| P.Prime g.val), forb.card ≤ J →
    (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter fun p => p ∉ forb, tiltedMu F P n g.val p)
  (s : P.MemoryState <| J + F.ell) (c : EdgeChoice A s)
include hv hμ hmassJ

/-- Constraining one more fresh slot, uniformly in a relabelling-invariant constraint `Q`. -/
theorem edge_single
    (Q : P.MemoryState (J + F.ell) → Prop) (x : P.BigGroup × Fin (J + F.ell))
    (hQ : ∀ p t, Q (relabelState x.1 (c.2.1 x.1.val x.2) p t) ↔ Q t) (vx : ℕ) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val ∧ edgeFresh A c x ∧ (Erdos821.S2Core.permuteActive c.2.1 t.val |>.2.1 x.1.val x.2).val = vx
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
  have hf0 : ∀ t : BoundedMemoryState P (J + F.ell) B,
      0 ≤ eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    fun t => mul_nonneg (eterm_nonneg _ _ _ _ _ _ _ _) <| pow_nonneg hv _
  have hR0 : 0 ≤ ∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) :=
    Finset.sum_nonneg fun t _ => by
      split_ifs
      · exact hf0 t
      · exact le_rfl
  have hRHS0 : 0 ≤ 2 * muHat F P n x.1 vx * ∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) :=
    mul_nonneg (mul_nonneg two_pos.le <| muHat_nonneg F P n hμ _ _) hR0
  by_cases hfr : edgeFresh A c x
  swap
  · rw [Finset.sum_eq_zero fun t _ => ite_eq_right fun h => hfr h.2.1]
    exact hRHS0
  by_cases hvx : vx ∈ P.primes x.1.val
  swap
  · have hz : ∀ t : BoundedMemoryState P (J + F.ell) B, ¬ (Q t.val ∧ edgeFresh A c x ∧
        (Erdos821.S2Core.permuteActive c.2.1 t.val |>.2.1 x.1.val x.2).val = vx) := by
      intro t h
      apply hvx
      rw [← h.2.2]
      exact Erdos821.S2Core.permuteActive c.2.1 t.val |>.2.1 x.1.val x.2 |>.property
    rw [Finset.sum_eq_zero fun t _ => ite_eq_right <| hz t]
    exact hRHS0
  let α : P.Prime x.1.val := ⟨vx, hvx⟩
  have hmu : muHat F P n x.1 vx = tiltedMu F P n x.1.val α := muHat_of_mem F P n x.1 α
  let k := c.2.1 x.1.val x.2
  let T := Finset.univ.filter fun t : BoundedMemoryState P (J + F.ell) B =>
    Q t.val ∧ edgeChoiceValid (majorantModel A) .all i s t.val c ∧ t.val.2.1 x.1.val k = α
  let S := Finset.univ.filter fun t : BoundedMemoryState P (J + F.ell) B => Q t.val
  let forb : Finset <| P.Prime x.1.val :=
    A.pattern c.2.2.1 |>.changed x.1.val |>.image <| c.2.2.2.1 x.1.val
  let Q' := Finset.univ.filter fun p : P.Prime x.1.val => p ∉ forb
  have hforb : forb.card ≤ J := Finset.card_image_le.trans
    <| Finset.card_le_univ _ |>.trans (Fintype.card_fin J).le
  have hLHS : (∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val ∧ edgeFresh A c x ∧ (Erdos821.S2Core.permuteActive c.2.1 t.val |>.2.1 x.1.val x.2).val = vx
        then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0)) =
      ∑ t ∈ T, eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases hval : edgeChoiceValid (majorantModel A) .all i s t.val c
    · by_cases hc : Q t.val ∧ t.val.2.1 x.1.val k = α
      · rw [ite_eq_left ⟨hc.1, hfr, congrArg Subtype.val hc.2⟩, ite_eq_left ⟨hc.1, hval, hc.2⟩]
      · rw [ite_eq_right, ite_eq_right]
        · exact fun h => hc ⟨h.1, h.2.2⟩
        · exact fun h => hc ⟨h.1, Subtype.ext h.2.2⟩
    · have hf : eterm A n rho theta i s c t.val = 0 := by
        unfold eterm
        rw [ite_eq_right hval]
      rw [hf, zero_mul]
      split_ifs <;> rfl
  have hS : (∑ t : BoundedMemoryState P (J + F.ell) B,
      (if Q t.val then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0)) =
      ∑ t ∈ S, eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
    Finset.sum_filter _ _ |>.symm
  have key := relabel_sum_le
    (fun t : BoundedMemoryState P (J + F.ell) B =>
      eterm A n rho theta i s c t.val * P.memoryWeight v t.val) T S Q'
    (fun t p => relabelB x.1 k p t) (tiltedMu F P n x.1.val) (tiltedMu F P n x.1.val α) (1 / 2)
    (fun t _ => hf0 t) (fun t _ => hf0 t) (hμ _ _).le (by norm_num) (hmassJ x.1 forb hforb)
    (by
      intro t ht p _
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨Finset.mem_univ _, hQ p t.val |>.mpr ht.2.1⟩)
    (by
      intro t1 ht1 p1 _ t2 ht2 p2 _ he
      have he' : relabelState x.1 k p1 t1.val = relabelState x.1 k p2 t2.val :=
        congrArg Subtype.val he
      have hp : p1 = p2 := by
        have h3 := congrArg (fun z : P.MemoryState <| J + F.ell => z.2.1 x.1.val k) he'
        change relabelLabels t1.val.2.1 x.1 k p1 x.1.val k =
          relabelLabels t2.val.2.1 x.1 k p2 x.1.val k at h3
        rwa [relabelLabels_self, relabelLabels_self] at h3
      refine ⟨?_, hp⟩
      apply Subtype.ext
      have h1 : t1.val.2.1 x.1.val k = α := Finset.mem_filter.1 ht1 |>.2.2.2
      have h2 : t2.val.2.1 x.1.val k = α := Finset.mem_filter.1 ht2 |>.2.2.2
      calc t1.val = relabelState x.1 k α (relabelState x.1 k p1 t1.val) := by
            rw [relabelState_relabel, ← h1, relabelState_eq_self]
        _ = relabelState x.1 k α (relabelState x.1 k p2 t2.val) := by rw [he']
        _ = t2.val := by rw [relabelState_relabel, ← h2, relabelState_eq_self])
    <| by
      intro t ht p hp
      obtain ⟨-, -, hval, hlab⟩ := Finset.mem_filter.1 ht
      have hpf : p ∉ forb := Finset.mem_filter.1 hp |>.2
      have hban : ∀ j ∈ A.pattern c.2.2.1 |>.changed x.1.val, c.2.2.2.1 x.1.val j ≠ p :=
        fun j hj he => hpf <| Finset.mem_image.2 ⟨j, hj, he⟩
      have hr := eterm_relabel A n rho theta i hμ s c t.val x p hfr hval hban |>.2
      change eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p =
        eterm A n rho theta i s c (relabelState x.1 k p t.val) *
          P.memoryWeight v (relabelState x.1 k p t.val) * tiltedMu F P n x.1.val α
      rw [memoryWeight_relabelState, ← hlab]
      calc eterm A n rho theta i s c t.val * P.memoryWeight v t.val * tiltedMu F P n x.1.val p
          = eterm A n rho theta i s c t.val * tiltedMu F P n x.1.val p *
              P.memoryWeight v t.val := by ring
        _ = _ := by rw [hr]; ring
  rw [hLHS, hS, hmu]
  calc _ ≤ tiltedMu F P n x.1.val α / (1 / 2) *
        ∑ t ∈ S, eterm A n rho theta i s c t.val * P.memoryWeight v t.val := key
    _ = _ := by ring

/-- All constrained fresh slots of one edge choice. -/
theorem edge_slots (vals : P.BigGroup × Fin (J + F.ell) → ℕ) :
    ∀ Sl : Finset (P.BigGroup × Fin (J + F.ell)),
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
          then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        eterm A n rho theta i s c t.val * P.memoryWeight v t.val := by
  intro Sl
  induction Sl using Finset.induction_on with
  | empty => simp
  | insert y S hy ih =>
      have hrw : ∀ t : BoundedMemoryState P (J + F.ell) B,
          (if ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
            then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) =
          (if (∀ x ∈ S, edgeSlotCond A vals t.val c x) ∧ edgeFresh A c y ∧
              (Erdos821.S2Core.permuteActive c.2.1 t.val |>.2.1 y.1.val y.2).val = vals y
            then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
        intro t
        by_cases h1 : ∀ x ∈ insert y S, edgeSlotCond A vals t.val c x
        · rw [ite_eq_left h1, ite_eq_left ⟨fun x hx => h1 x <| Finset.mem_insert_of_mem hx,
            h1 y <| Finset.mem_insert_self y S⟩]
        · rw [ite_eq_right h1, ite_eq_right]
          rintro ⟨h2, h3⟩
          apply h1
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h3
          · exact h2 x hx
      rw [Finset.sum_congr rfl fun t _ => hrw t]
      have hQ : ∀ (p : P.Prime y.1.val) (t : P.MemoryState <| J + F.ell),
          (∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x) ↔
            (∀ x ∈ S, edgeSlotCond A vals t c x) := by
        intro p t
        have hx : ∀ x ∈ S, edgeSlotCond A vals (relabelState y.1 (c.2.1 y.1.val y.2) p t) c x ↔
            edgeSlotCond A vals t c x := by
          intro x hxS
          have hne : (x.1, x.2) ≠ (y.1, y.2) := by
            rw [Prod.mk.eta, Prod.mk.eta]
            rintro rfl
            exact hy hxS
          unfold edgeSlotCond
          rw [permuteActive_relabel]
          change edgeFresh A c x ∧
              (relabelLabels (Erdos821.S2Core.permuteActive c.2.1 t).2.1 y.1 y.2 p x.1.val x.2).val = vals x ↔ _
          rw [relabelLabels_of_ne _ y.1 y.2 p x.1 x.2 hne]
        exact ⟨fun h x hxS => hx x hxS |>.mp <| h x hxS, fun h x hxS => hx x hxS |>.mpr <| h x hxS⟩
      have hstep := edge_single A n rho theta i B v hv hμ hmassJ s c
        (fun t => ∀ x ∈ S, edgeSlotCond A vals t c x) y hQ <| vals y
      have hm0 : 0 ≤ 2 * muHat F P n y.1 (vals y) :=
        mul_nonneg two_pos.le <| muHat_nonneg F P n hμ _ _
      calc _ ≤ 2 * muHat F P n y.1 (vals y) * ∑ t : BoundedMemoryState P (J + F.ell) B,
              (if ∀ x ∈ S, edgeSlotCond A vals t.val c x
                then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
            convert hstep
        _ ≤ 2 * muHat F P n y.1 (vals y) * ((∏ x ∈ S, 2 * muHat F P n x.1 (vals x)) *
              ∑ t : BoundedMemoryState P (J + F.ell) B,
                eterm A n rho theta i s c t.val * P.memoryWeight v t.val) :=
            mul_le_mul_of_nonneg_left ih hm0
        _ = _ := by rw [Finset.prod_insert hy]; ring

end

theorem absEdge_eq_eterm (s t : P.MemoryState <| J + F.ell) :
    absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s, eterm A n rho theta i s c t :=
  rfl

/-- The conditional weighted edge row: the constrained slots each cost a tilted point mass. -/
theorem edge_row_constrained (B : ℕ)
    (v : ℝ) (hv : 0 ≤ v)
    (hμ : ∀ (g : P.BigGroup) (p : P.Prime g.val), 0 < tiltedMu F P n g.val p)
    (hmassJ : ∀ (g : P.BigGroup) (forb : Finset <| P.Prime g.val), forb.card ≤ J →
      (1 / 2 : ℝ) ≤ ∑ p ∈ Finset.univ.filter fun p => p ∉ forb, tiltedMu F P n g.val p)
    (Sl : Finset (P.BigGroup × Fin (J + F.ell))) (vals : P.BigGroup × Fin (J + F.ell) → ℕ)
    (s : P.MemoryState <| J + F.ell) :
    ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (edgeMult A Sl vals) s t.val * P.memoryWeight v t.val ≤
      (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
        absoluteMemoryEdgeKernel (majorantModel A) n rho theta i .all s t.val *
          P.memoryWeight v t.val := by
  have hsym := edgeSymmetryFactor_nonneg P <| J + F.ell
  have hw : ∀ t : P.MemoryState <| J + F.ell, 0 ≤ P.memoryWeight v t := fun t => pow_nonneg hv _
  have hle : ∀ t, edgeK A n rho theta i (edgeMult A Sl vals) s t ≤
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        (if ∀ x ∈ Sl, edgeSlotCond A vals t c x then eterm A n rho theta i s c t else 0) := by
    intro t
    unfold edgeK
    apply mul_le_mul_of_nonneg_left _ hsym
    apply Finset.sum_le_sum
    intro c _
    unfold edgeMult
    by_cases hval : edgeChoiceValid A .all i s t c
    · have hval' : edgeChoiceValid (majorantModel A) .all i s t c := hval
      rw [ite_eq_left hval]
      by_cases hS : ∀ x ∈ Sl, edgeSlotCond A vals t c x
      · rw [ite_eq_left hS, ite_eq_left hS, mul_one]
        unfold eterm
        rw [ite_eq_left hval']
        exact norm_coef_le_major A n rho theta i s t c
      · rw [ite_eq_right hS, ite_eq_right hS, mul_zero]
    · rw [ite_eq_right hval]
      split_ifs
      · exact eterm_nonneg _ _ _ _ _ _ _ _
      · exact le_rfl
  calc ∑ t : BoundedMemoryState P (J + F.ell) B,
        edgeK A n rho theta i (edgeMult A Sl vals) s t.val * P.memoryWeight v t.val
      ≤ ∑ t : BoundedMemoryState P (J + F.ell) B,
          (edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
            (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x then eterm A n rho theta i s c t.val
              else 0)) * P.memoryWeight v t.val :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hle t.val) <| hw t.val
    _ = edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
          ∑ t : BoundedMemoryState P (J + F.ell) B,
            (if ∀ x ∈ Sl, edgeSlotCond A vals t.val c x
              then eterm A n rho theta i s c t.val * P.memoryWeight v t.val else 0) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> ring
    _ ≤ edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
          (∏ x ∈ Sl, 2 * muHat F P n x.1 (vals x)) * ∑ t : BoundedMemoryState P (J + F.ell) B,
            eterm A n rho theta i s c t.val * P.memoryWeight v t.val :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ =>
          edge_slots A n rho theta i B v hv hμ hmassJ s c vals Sl) hsym
    _ = _ := by
        simp_rw [absEdge_eq_eterm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro c _
        ring

end Erdos821.P3High
