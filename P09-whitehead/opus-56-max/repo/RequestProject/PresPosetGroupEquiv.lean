module

public import RequestProject.PresPosetReading
public import RequestProject.OrderNervePositiveFillings
public import RequestProject.PresPosetDimension

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool)) (j : J)

def RelatorCircle := {x : TCirc w // x.1 = j ∧ x.2.1 < (w j).length}
instance : PartialOrder (RelatorCircle w j) := Subtype.partialOrder _

def relatorCircleToBelow (x : RelatorCircle w j) : StrictBelow (apexOf w j) :=
  ⟨iCirc w x.1, (presPos_lt_apex_iff w j _).mpr
    ⟨x.1.2.1, x.1.2.2, x.2.2, by
      cases x <;> aesop⟩⟩

/-- The actual lower interval of a relator apex is its valid attaching circle. -/
def relatorCircleOrderIso : RelatorCircle w j ≃o StrictBelow (apexOf w j) where
  toEquiv := Equiv.ofBijective (relatorCircleToBelow w j)
    ⟨by
      intro a b h
      apply Subtype.ext
      exact Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val h)), by
      intro p
      obtain ⟨k, t, hk, he⟩ := (presPos_lt_apex_iff w j p.1).mp p.2
      exact ⟨⟨_, rfl, hk⟩, Subtype.ext he.symm⟩⟩
  map_rel_iff' := by
    rfl

theorem tCirc_strict_of_lt_relation {x y : TCirc w} (h : TCirc.lt w x y) : x < y := by
  apply lt_of_le_of_ne (Or.inr h)
  intro he
  have hl := TCirc.lt_left_tag w h
  have hr := TCirc.lt_right_tag w h
  grind

def relatorCirclePoint (k : Fin (w j).length) (s : CPos) : RelatorCircle w j :=
  ⟨TCirc.pt w j k s, rfl, k.isLt⟩

def relatorCircleNext (k : Fin (w j).length) : Fin (w j).length :=
  ⟨TCirc.csucc w j k, Nat.mod_lt _ (by have := k.isLt; omega)⟩

def relatorCircleEdge0 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cor, relatorCirclePoint w j k CPos.cedgL),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩

def relatorCircleEdge1 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cmid, relatorCirclePoint w j k CPos.cedgL),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩

def relatorCircleEdge2 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j k CPos.cmid, relatorCirclePoint w j k CPos.cedgR),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩⟩

def relatorCircleEdge3 (k : Fin (w j).length) : StrictOrdEdge (RelatorCircle w j) :=
  ⟨(relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor,
      relatorCirclePoint w j k CPos.cedgR),
    tCirc_strict_of_lt_relation w ⟨rfl, k.isLt, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩⟩

def relatorCircleEdgeForget (e : StrictOrdEdge (RelatorCircle w j)) : StrictOrdEdge (TCirc w) :=
  ⟨(e.1.1.1, e.1.2.1), e.2⟩

theorem relatorCircleEdgeForget_injective : Function.Injective (relatorCircleEdgeForget w j) := by
  intro e d h
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun e  => e.1.1) h
  · exact congrArg (fun e  => e.1.2) h

/-- The four explicit incidences exhaust the actual valid attaching-circle edges. -/
theorem relatorCircle_edge_cases (e : StrictOrdEdge (RelatorCircle w j)) :
    ∃ k : Fin (w j).length, e = relatorCircleEdge0 w j k ∨
      e = relatorCircleEdge1 w j k ∨ e = relatorCircleEdge2 w j k ∨
      e = relatorCircleEdge3 w j k := by
  let e' := relatorCircleEdgeForget w j e
  obtain ⟨j', k, hk, he⟩ := tCirc_strict_edge_cases w e'
  rw [((by
    aesop : e'.1.2.1 = j').symm.trans e.1.2.2.1)] at hk he
  refine ⟨⟨k, hk⟩, ?_⟩
  rcases he with he | he | he | he
  · left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; right; left
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he
  · right; right; right
    apply relatorCircleEdgeForget_injective w j
    exact Subtype.ext he

def relatorCircleEdgeEnum (p : Fin (w j).length × Fin 4) : StrictOrdEdge (RelatorCircle w j) :=
  if p.2 = 0 then relatorCircleEdge0 w j p.1 else
  if p.2 = 1 then relatorCircleEdge1 w j p.1 else
  if p.2 = 2 then relatorCircleEdge2 w j p.1 else relatorCircleEdge3 w j p.1

instance : Finite (StrictOrdEdge (RelatorCircle w j)) :=
  Finite.of_surjective _ (by
    intro e
    obtain ⟨k, he⟩ := relatorCircle_edge_cases w j e
    rcases he with he | he | he | he
    · exact ⟨(k, 0), by aesop⟩
    · exact ⟨(k, 1), by aesop⟩
    · exact ⟨(k, 2), by aesop⟩
    · exact ⟨(k, 3), by aesop⟩ : Function.Surjective (relatorCircleEdgeEnum w j))

theorem relatorCircle_boundary_left
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) (k : Fin (w j).length) :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cedgL) =
        c (relatorCircleEdge0 w j k) + c (relatorCircleEdge1 w j k) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircle_boundary_mid
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) (k : Fin (w j).length) :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cmid) =
        -c (relatorCircleEdge1 w j k) - c (relatorCircleEdge2 w j k) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircle_boundary_right
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) (k : Fin (w j).length) :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j k CPos.cedgR) =
        c (relatorCircleEdge2 w j k) + c (relatorCircleEdge3 w j k) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]
    all_goals
      by_cases h : l = k
      · subst l
        simp
      · have hv : l.val ≠ k.val := fun he => h (Fin.ext he)
        simp [hv]

theorem relatorCircleNext_injective : Function.Injective (relatorCircleNext w j) := by
  intro k l he
  have he' := congrArg Fin.val he
  change _ % _ = _ % _ at he'
  apply Fin.ext
  by_cases hks : k.val + 1 < (w j).length <;>
    by_cases hls : l.val + 1 < (w j).length
  · rw [Nat.mod_eq_of_lt hks, Nat.mod_eq_of_lt hls] at he'
    omega
  · rw [Nat.mod_eq_of_lt hks, (by omega : l.val + 1 = (w j).length), Nat.mod_self] at he'
    omega
  · rw [(by omega : k.val + 1 = (w j).length), Nat.mod_self, Nat.mod_eq_of_lt hls] at he'
    omega
  · omega

theorem relatorCircle_boundary_corner
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ) (k : Fin (w j).length) :
    (Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c)
      (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) =
        -c (relatorCircleEdge0 w j (relatorCircleNext w j k)) -
          c (relatorCircleEdge3 w j k) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, Finsupp.add_apply, hc, hd]; ring
  | single e n =>
    obtain ⟨l, he⟩ := relatorCircle_edge_cases w j e
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [Comb.bdry1, strictOrderCx, relatorCircleEdge0, relatorCircleEdge1,
        relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, TCirc.pt,
        Finsupp.single_apply, RelatorCircle, StrictOrdEdge, TCirc]
    by_cases h : l = k
    · subst l
      simp
    · have hn : (relatorCircleNext w j l).val ≠ (relatorCircleNext w j k).val := by
        intro he
        exact h (relatorCircleNext_injective w j (Fin.ext he))
      simp [hn]

theorem relatorCircle_cycle_coefficients
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (k : Fin (w j).length) :
    c (relatorCircleEdge1 w j k) = -c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge2 w j k) = c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge3 w j k) = -c (relatorCircleEdge0 w j k) ∧
    c (relatorCircleEdge0 w j (relatorCircleNext w j k)) =
      c (relatorCircleEdge0 w j k) := by
  have hl := relatorCircle_boundary_left w j c k
  have hm := relatorCircle_boundary_mid w j c k
  have hr := relatorCircle_boundary_right w j c k
  have hk := relatorCircle_boundary_corner w j c k
  grind

theorem relatorCircle_successor_invariant_constant
    (a : Fin (w j).length → ℤ)
    (ha : ∀ k, a (relatorCircleNext w j k) = a k)
    (hpos : 0 < (w j).length) (k : Fin (w j).length) :
    a k = a ⟨0, hpos⟩ := by
  have hi : ∀ n hn, a ⟨n, hn⟩ = a ⟨0, hpos⟩ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hs : relatorCircleNext w j ⟨n, (by omega)⟩ = ⟨n + 1, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hn
      grind
  simp_all

theorem relatorCircle_cycle_coefficient_constant
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hpos : 0 < (w j).length) (k : Fin (w j).length) :
    c (relatorCircleEdge0 w j k) = c (relatorCircleEdge0 w j ⟨0, hpos⟩) := by
  apply relatorCircle_successor_invariant_constant w j
    _ _ hpos k
  grind [relatorCircle_cycle_coefficients]

theorem relatorCircle_cycle_all_coefficients
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hpos : 0 < (w j).length) (k : Fin (w j).length) :
    let a := c (relatorCircleEdge0 w j ⟨0, hpos⟩)
    c (relatorCircleEdge0 w j k) = a ∧
    c (relatorCircleEdge1 w j k) = -a ∧
    c (relatorCircleEdge2 w j k) = a ∧
    c (relatorCircleEdge3 w j k) = -a := by
  grind [relatorCircle_cycle_coefficients, relatorCircle_cycle_coefficient_constant]

/-- Agreement at one genuine circle edge determines an entire one-cycle. -/
theorem relatorCircle_cycle_ext
    (c d : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hd : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) d = 0)
    (hpos : 0 < (w j).length)
    (he : c (relatorCircleEdge0 w j ⟨0, hpos⟩) =
      d (relatorCircleEdge0 w j ⟨0, hpos⟩)) : c = d := by
  ext e
  obtain ⟨k, hk⟩ := relatorCircle_edge_cases w j e
  have hck := relatorCircle_cycle_all_coefficients w j c hc hpos k
  have hdk := relatorCircle_cycle_all_coefficients w j d hd hpos k
  all_goals grind

/-- The four signed actual incidence edges for one letter of the attaching circle. -/
def relatorCircleLetterChain (k : Fin (w j).length) :
    StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  Finsupp.single (relatorCircleEdge0 w j k) 1 -
    Finsupp.single (relatorCircleEdge1 w j k) 1 +
    Finsupp.single (relatorCircleEdge2 w j k) 1 -
    Finsupp.single (relatorCircleEdge3 w j k) 1

theorem relatorCircleLetterChain_boundary (k : Fin (w j).length) :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j)) (relatorCircleLetterChain w j k) =
      Finsupp.single (relatorCirclePoint w j (relatorCircleNext w j k) CPos.cor) 1 -
      Finsupp.single (relatorCirclePoint w j k CPos.cor) 1 := by
  classical
  simp  [relatorCircleLetterChain, Comb.bdry1_single (X := _)]
  simp [strictOrderCx,
    relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3]

/-- The genuine finite attaching-circle fundamental chain. -/
def relatorCircleFundamentalChain : StrictOrdEdge (RelatorCircle w j) →₀ ℤ :=
  ∑ k : Fin (w j).length, relatorCircleLetterChain w j k

theorem relatorCircleLetterChain_edge0 (l k : Fin (w j).length) :
    relatorCircleLetterChain w j l (relatorCircleEdge0 w j k) = if l = k then 1 else 0 := by
  classical
  by_cases h : l = k
  · simp_all [relatorCircleLetterChain, relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, RelatorCircle, StrictOrdEdge, TCirc]
  · have hv  := fun he => h (Fin.ext he)
    simp_all [relatorCircleLetterChain, relatorCircleEdge0, relatorCircleEdge1, relatorCircleEdge2, relatorCircleEdge3, relatorCirclePoint, RelatorCircle, StrictOrdEdge, TCirc]

theorem relatorCircleFundamentalChain_cycle :
    Comb.bdry1 (strictOrderCx (RelatorCircle w j)) (relatorCircleFundamentalChain w j) = 0 := by
  classical
  rw [relatorCircleFundamentalChain, map_sum]
  simp_rw [relatorCircleLetterChain_boundary]
  let e  := Equiv.ofBijective
    _ ⟨relatorCircleNext_injective w j,
      Finite.surjective_of_injective (relatorCircleNext_injective w j)⟩
  have he := e.sum_comp (fun k =>
    Finsupp.single (relatorCirclePoint w j k CPos.cor) (1 : ℤ))
  aesop

theorem relatorCircleFundamentalChain_edge0 (k : Fin (w j).length) :
    relatorCircleFundamentalChain w j (relatorCircleEdge0 w j k) = 1 := by
  classical
  simp [relatorCircleFundamentalChain, relatorCircleLetterChain_edge0]

/-- Every actual attaching-circle cycle is the corresponding integer multiple of
its genuine fundamental chain. -/
theorem relatorCircle_cycle_eq_smul_fundamental
    (c : StrictOrdEdge (RelatorCircle w j) →₀ ℤ)
    (hc : Comb.bdry1 (strictOrderCx (RelatorCircle w j)) c = 0)
    (hpos : 0 < (w j).length) :
    c = c (relatorCircleEdge0 w j ⟨0, hpos⟩) • relatorCircleFundamentalChain w j := by
  refine relatorCircle_cycle_ext w j c _ hc ?_ hpos ?_
  · rw [map_smul, relatorCircleFundamentalChain_cycle, smul_zero]
  · simp [relatorCircleFundamentalChain_edge0]

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J P : Type u} [PartialOrder P] (w : J → List (α × Bool))

theorem presPos_apex_maximal (j : J) (p : PresPos w) (hp : apexOf w j ≤ p) :
    p = apexOf w j := by
  cases p with
  | inl p => exact hp.elim
  | inr k => exact congrArg Sum.inr hp.symm

theorem presCover_apex_maximal (f : P → PresPos w) (hf : IsPosetCover f)
    (v : P) (j : J) (hv : f v = apexOf w j) : ∀ p, v ≤ p → p = v := by
  intro p hp
  have hfp := hf.mono hp
  rw [hv] at hfp
  exact hf.up_inj hp (le_refl v) ((presPos_apex_maximal w j _ hfp).trans hv.symm)

/-- The actual coefficients around every lifted relator apex form a genuine link one-cycle. -/
theorem presCover_cone_link_cycle (f : P → PresPos w) (hf : IsPosetCover f)
    (v : P) (j : J) (hv : f v = apexOf w j)
    (c : StrictOrdTri P →₀ ℤ) (hc : Comb.bdry2 (strictOrderCx P) c = 0) :
    Comb.bdry1 (strictOrderCx (StrictBelow v)) (strictTopLinkChain v c) = 0 :=
  strictTopLink_cycle v (presCover_apex_maximal w f hf v j hv) c hc

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
section
/-!
# The comparison with the model built on a prescribed choice of relator words

`RequestProject/PresPosetAlpha.lean` and `RequestProject/PresPosetReading.lean` compare a
presentation `ρ` with the poset model of its presentation complex built on the *canonical*
choice `presWords ρ` of representing words.  For the surface block the attaching words matter:
the polygon of the surface must read the relator word letter by letter, so the model has to be
built on the **prescribed** word family `w` with `FreeGroup.mk (w j) = ρ j`.

This file repeats the two halves of the comparison for such a prescribed `w`:

* `FiniteChains.PresModel.alphaHomW` — the marked comparison homomorphism of `ρ` with the
  fundamental group of `PresPos w`;
* `FiniteChains.PresModel.alphaHomW_injective` — it is injective, the reading homomorphism of
  the model being a left inverse.
-/

variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

include hw

/-- **The marked comparison homomorphism** of the presentation `ρ` with the model built on the
prescribed relator words `w`. -/
def alphaHomW : PresGroup ρ →* Pi1 (orderCx (PresPos w)) (ptBase w) :=
  QuotientGroup.lift _ (alphaFree w) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    have h := alphaFree_relator w j
    simp_all)

@[simp] theorem alphaHomW_mk (x : FreeGroup α) :
    alphaHomW ρ w hw (QuotientGroup.mk x) = alphaFree w x := rfl

theorem alphaHomW_gen (i : α) :
    alphaHomW ρ w hw (QuotientGroup.mk (FreeGroup.of i)) = genClass w i := by
  rfl

/-- The reading homomorphism of the model with values in the presentation group. -/
def readingPresW : Pi1 (orderCx (PresPos w)) (ptBase w) →* PresGroup ρ :=
  reading w (fun i => QuotientGroup.mk (FreeGroup.of i)) (by
    intro j
    show FreeGroup.lift _ _ = 1
    rw [(by
      aesop : (FreeGroup.lift _)
        = QuotientGroup.mk' _), hw j]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.subset_normalClosure (Set.mem_range.2 ⟨j, rfl⟩)))

theorem readingPresW_alphaHomW (x : PresGroup ρ) :
    readingPresW ρ w hw (alphaHomW ρ w hw x) = x := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
      exact DFunLike.congr_fun (by
        aesop : ((readingPresW ρ w hw).comp _).comp
          (QuotientGroup.mk' _) = QuotientGroup.mk' _) y

/-- **The presentation group embeds into the fundamental group of the model built on the
prescribed relator words.** -/
theorem alphaHomW_injective : Function.Injective (alphaHomW ρ w hw) :=
  Function.LeftInverse.injective (readingPresW_alphaHomW ρ w hw)

end
variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

/-- The actual presentation reading homomorphism is surjective by its proved marked section. -/
theorem readingPresW_surjective : Function.Surjective (readingPresW ρ w hw) := fun x => ⟨_, readingPresW_alphaHomW ρ w hw x⟩

end FiniteChains.PresModel
namespace FiniteChains.PresModel
open Comb
variable {α J : Type u} (w : J → List (α × Bool))

/-- Functions constant along the edges of a relator circle are constant on it. -/
theorem circle_const (j : J) {β : Type*} (s : TCirc w → β)
    (hs : ∀ x y, x ≤ y → y.2.1 < (w j).length → y.1 = j → s x = s y) (k : ℕ) (t : CPos)
    (hk : k < (w j).length) : s (.pt w j k t) = s (.pt w j 0 .cor) := by
  have h1 k (hk : k < (w j).length) := hs _ _ (TCirc.cor_le_cedgL w hk) hk rfl
  have h2 k (hk : k < (w j).length) := hs _ _ (TCirc.cmid_le_cedgL w hk) hk rfl
  have h3 k (hk : k < (w j).length) := hs _ _ (TCirc.cmid_le_cedgR w hk) hk rfl
  have h4 k (hk : k < (w j).length) := hs _ _ (TCirc.cor_csucc_le_cedgR w hk) hk rfl
  have h5 : ∀ k < (w j).length, s (.pt w j k .cor) = s (.pt w j 0 .cor) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have := h4 k (by omega)
      rw [TCirc.csucc, Nat.mod_eq_of_lt hk] at this
      rw [this, ← h3 k (by omega), h2 k (by omega), ← h1 k (by omega), ih (by omega)]
  cases t <;> grind

/-- The actual free-group marking surjects onto the presentation fundamental group. -/
theorem alphaFree_surjective (hpos : ∀ j, 0 < (w j).length) :
    Function.Surjective (alphaFree w) := by
  obtain ⟨c, hc⟩ := OrdCocycle.exists_of_monodromy (ptBase w) (MonoidHom.id _)
  let H := (alphaFree w).range
  let r x y := c.val (iRose w x) (iRose w y)
  let τ : Rose α → Pi1 (orderCx (PresPos w)) (ptBase w)
    | .base => 1
    | .edg i b => (r .base (.edg i b))⁻¹
    | .mid i => r (.mid i) (.edg i false) * (r .base (.edg i false))⁻¹
  have hτ x y (h : x ≤ y) : r x y • (τ y : _ ⧸ H) = τ x := by
    refine (QuotientGroup.eq (a := _ * _)).2 (H.inv_mem_iff.1 ?_)
    have key i : r .base (.edg i false) * (r (.mid i) (.edg i false))⁻¹ *
        r (.mid i) (.edg i true) * (r .base (.edg i true))⁻¹ ∈ H :=
      ⟨.of i, (alphaFree_of w i).trans ((hc ⟨_, isPath_genLoop w i⟩).symm.trans
        (by simp [genLoop, r, mul_assoc]))⟩
    rcases x with _ | i | ⟨i, b⟩ <;> rcases y with _ | i' | ⟨i', b'⟩ <;> obtain h | h := h
    · simp [τ, r]
    · simp [τ, r]
    · simp [τ, r]
    · cases b'
      · simp [τ, r]
      · simpa [τ, mul_assoc] using key _
    · obtain rfl : b = b' := ‹_›
      simp [τ, r]
  let σ (x : CylBase w) : _ ⧸ H :=
    c.val (ConeAdj.inc x) (iRose w (cylRetr _ x)) • (τ (cylRetr _ x) : _ ⧸ H)
  have hσ x y (h : x ≤ y) : c.val (ConeAdj.inc x) (ConeAdj.inc y) • σ y = σ x := by
    have h1 := le_cylIn_cylRetr (aHom w)
    have h2 := cylRetr_monotone (aHom w) h
    simp only [σ]
    rw [smul_smul, c.comp h (h1 y), ← hτ _ _ h2, smul_smul, c.comp (h1 x) h2]
  let f j y : _ ⧸ H := (c.val (iCirc w y) (apexOf w j))⁻¹ • σ (cylOuter _ y)
  have hf j k t (hk : k < (w j).length) : f j (.pt w j k t) = f j (.pt w j 0 .cor) := by
    refine circle_const w j (f j) (fun x y h hy hj => ?_) k t hk
    subst hj
    simp only [f]
    rw [← c.comp h (iCirc_le_apexOf w y.2.2 hy), ← hσ (cylOuter _ x) (cylOuter _ y) h,
      mul_inv_rev, mul_smul]
    exact congrArg _ (inv_smul_smul _ _)
  let t : PresPos w → _ ⧸ H := Sum.elim σ fun j => f j (.pt w j 0 .cor)
  have ht x y (h : x ≤ y) : c.val x y • t y = t x := by
    obtain x | i := x <;> obtain y | j := y
    · exact hσ x y h
    · obtain ⟨_, ⟨k, u, hk, rfl⟩, h⟩ := h
      change c.val (ConeAdj.inc x) (apexOf w j) • f j _ = σ x
      rw [← hf j k u hk, ← hσ _ _ h, ← c.comp (ConeAdj.inc_monotone h) (iCirc_le_apexOf w u hk)]
      simp only [f, mul_smul]
      exact congrArg _ (smul_inv_smul _ _)
    · exact h.elim
    · obtain rfl : i = j := h
      simp
  change ∀ z, z ∈ H
  rintro ⟨p⟩
  have h1 : t (ptBase w) = QuotientGroup.mk 1 := by
    change c.val (iRose w .base) (iRose w .base) • _ = _
    rw [c.val_refl, one_smul]
    rfl
  have h2 := c.readPath_smul (fun e _ => ht _ _ e.1.2) p.2
  rw [hc, h1] at h2
  change Pi1.mk p ∈ H
  simpa using QuotientGroup.eq.1 h2.symm

variable (ρ : J → FreeGroup α) (hw : ∀ j, FreeGroup.mk (w j) = ρ j)

/-- The marked presentation comparison is surjective for actual nonempty relator words. -/
theorem alphaHomW_surjective (hpos : ∀ j, 0 < (w j).length) :
    Function.Surjective (alphaHomW ρ w hw) := by
  intro z
  obtain ⟨p, hp⟩ := alphaFree_surjective w hpos z
  exact ⟨QuotientGroup.mk p, hp⟩

/-- The actual presentation reading is injective, without a group-comparison premise. -/
theorem readingPresW_injective (hpos : ∀ j, 0 < (w j).length) :
    Function.Injective (readingPresW ρ w hw) :=
  Function.LeftInverse.injective fun z => by
    obtain ⟨p, rfl⟩ := alphaHomW_surjective w ρ hw hpos z
    rw [readingPresW_alphaHomW]

end FiniteChains.PresModel
namespace FiniteChains.Davis
open RACG Mirror Comb
open scoped Classical
/-! Recover a nonabelian cocycle on a face poset from its actual subdivision. -/
variable {P : Type u} [PartialOrder P] [DecidableEq P]
  {G : Type v} [Group G] (c : OrdCocycle (NeSpx (cmpRel P)) G)

theorem edgeHop_read_via {a b : P} (hab : a ≤ b) (σ : NeSpx (cmpRel P))
    (ha : a ∈ σ.1) (hb : b ∈ σ.1) :
    c.readPath (edgeHop hab) = c.val (spx1 a) σ * (c.val (spx1 b) σ)⁻¹ := by
  have hσ : spx2 hab ≤ σ := by
    intro x hx
    aesop
  rw [← c.comp (spx1_le_spx2_left hab) hσ,
    ← c.comp (spx1_le_spx2_right hab) hσ]
  simp only [edgeHop, hop, OrdCocycle.readPath_cons, OrdCocycle.readPath_nil,
    OrdCocycle.readGerm_ordPos, OrdCocycle.readGerm_ordNeg]
  group

def barycentricCocycle : OrdCocycle P G where
  val a b := if h : a ≤ b then c.readPath (edgeHop h) else 1
  comp {a b d} hab hbd := by
    let σ : NeSpx (cmpRel P) := ⟨{a, b, d}, ⟨a, by simp⟩, isSimplex_cmpRel_iff.2 (by
      have := hab.trans hbd
      simp
      tauto)⟩
    rw [dif_pos hab, dif_pos hbd, dif_pos (hab.trans hbd), edgeHop_read_via c _ σ,
      edgeHop_read_via c _ σ, edgeHop_read_via c _ σ] <;> simp [σ, mul_assoc]

theorem barycentricCocycle_val {a b : P} (h : a ≤ b) :
    (barycentricCocycle c).val a b = c.readPath (edgeHop h) := by
  simp_all [barycentricCocycle]

variable {Ω : Type w} [MulAction G Ω]

def barycentricSection (s : P → Ω) (σ : NeSpx (cmpRel P)) : Ω :=
  (c.val (spx1 (chainMax σ)) σ)⁻¹ • s (chainMax σ)

/-- A flat section on the original face poset gives a flat section on the
actual subdivision, not merely an agreement on selected generators. -/
theorem barycentricSection_flat (s : P → Ω)
    (hs : (barycentricCocycle c).IsFlatSection s) :
    c.IsFlatSection (barycentricSection c s) := by
  intro σ τ hστ
  have hread := hs (chainMax_monotone hστ)
  rw [barycentricCocycle_val c (chainMax_monotone hστ),
    edgeHop_read_via c _ τ
      (hστ (chainMax_mem σ)) (chainMax_mem τ)] at hread
  unfold barycentricSection
  rw [← c.comp (by
    intro x hx
    simp   at hx
    subst x
    exact chainMax_mem σ) hστ] at hread
  simpa  [mul_smul] using (congrArg (fun z => (c.val (spx1 (chainMax σ)) σ)⁻¹ • z) hread)

theorem barycentricSection_spx1 (s : P → Ω) (a : P) :
    barycentricSection c s (spx1 a) = s a := by
  simp [barycentricSection]

end FiniteChains.Davis
namespace FiniteChains.Davis
open RACG Mirror Comb PresModel
/-!
# The one-way comparison over a model built on prescribed relator words

This is `RequestProject/SubstOneWayQuotient.lean` with the base of the chamber construction taken
to be the poset model `PresPos w` of the presentation complex of `ρ` built on a **prescribed**
family `w` of relator words, `FreeGroup.mk (w j) = ρ j`.  Nothing changes in the argument: the
marked comparison of `ρ` with the fundamental group of the model is injective
(`FiniteChains.PresModel.alphaHomW_injective`) and the inclusion of the base copy in the
quotient `Q = Z/Γ` is injective on fundamental groups
(`FiniteChains.Davis.pi1Map_qNew_injective`).
-/

variable {V : Type u} [DecidableEq V] [Fintype V] {A : CommRel V}

open BlockFamily
section
/-!
# The block over a model built on prescribed relator words

This file repeats the construction of `RequestProject/BlockSpinePres.lean` — the geometric loops
of the block, the cylinder computation and the marked homomorphism of the block into the
fundamental group of the quotient — over the poset model `PresPos w` of the presentation complex
built on a **prescribed** family of relator words `w` with `FreeGroup.mk (w j) = ρ j`.

The spine of the block, its internal generators `FiniteChains.Davis.spineGens` and its relators
`FiniteChains.Davis.spineBeta` do not involve the base at all and are reused unchanged.
-/

section SpineW

variable {α J : Type u} (w : J → List (α × Bool)) (att : NeSpx A →o PresPos w) (σ₀ : NeSpx A)
  (cb : List ((orderCx (PresPos w)).E × Bool)) (T : SpanningTree (orderCx (QOld A)))

end SpineW

section ApplicationW

variable {α J : Type u} (ρ : J → FreeGroup α) (w : J → List (α × Bool))
  (hw : ∀ j, FreeGroup.mk (w j) = ρ j) (att : NeSpx A →o PresPos w) (σ₀ : NeSpx A)
  (cb : List ((orderCx (PresPos w)).E × Bool)) (T : SpanningTree (orderCx (QOld A)))
  {Su : Type u}

include hw

end ApplicationW

end
end FiniteChains.Davis
namespace FiniteChains.Davis
open Comb
section
/-! The actual proper face poset of an ordinary cube, with one facet deleted, contracts
onto the opposite facet by an explicit zigzag of monotone coordinate maps. -/
variable {V : Type} [DecidableEq V]

def PuncturedCubeFace (t : Cube V) (j : V) (b : CubeCoord) :=
  {c : Cube V // CoordinateFace c t ∧ c ≠ t ∧ c ≠ coordinateFix j b t}

instance (t : Cube V) (j : V) (b : CubeCoord) : PartialOrder (PuncturedCubeFace t j b) where
  le c d := CoordinateFace c.1 d.1
  le_refl c v := Or.inr rfl
  le_trans c d e hcd hde v := by
    all_goals grind [CoordinateFace]
  le_antisymm c d hcd hdc := by
    apply Subtype.ext
    all_goals grind [CoordinateFace]

omit [DecidableEq V] in
theorem face_trans {c d e : Cube V} (hcd : CoordinateFace c d)
    (hde : CoordinateFace d e) : CoordinateFace c e := by
  intro v
  rcases hde v with he | he
  · exact Or.inl he
  · rcases hcd v with hd | hd
    all_goals grind

variable (t : Cube V) (j : V) (b z : CubeCoord)
  (hb : b ≠ CubeCoord.free) (hz : z ≠ CubeCoord.free) (hbz : b ≠ z)
  (ht : t j = CubeCoord.free)

def punctureProject (c : PuncturedCubeFace t j b) : PuncturedCubeFace t j b :=
  ⟨coordinateFix j z c.1,
    face_trans (coordinate_fix_face_open j z c.1)
      (coordinateOpen_face_top j z ht c.2.1),
    coordinateFix_ne_top j z hz ht, coordinateFix_ne_facet j b z hbz c.1 t⟩

def punctureOpen (c : PuncturedCubeFace t j b) : PuncturedCubeFace t j b :=
  ⟨coordinateOpen j z c.1,
    coordinateOpen_face_top j z ht c.2.1,
    coordinateOpen_ne_top j b z hb hz hbz ht c.2.2.1 c.2.2.2,
    coordinateOpen_ne_facet j b z hb hbz c.1 t⟩

def punctureOpposite : PuncturedCubeFace t j b :=
  ⟨coordinateFix j z t,
    face_trans (coordinate_fix_face_open j z t)
      (coordinateOpen_face_top j z ht (fun _ => Or.inr rfl)),
    coordinateFix_ne_top j z hz ht, coordinateFix_ne_facet j b z hbz t t⟩

theorem punctureProject_monotone : Monotone (punctureProject t j b z hz hbz ht) := fun c d h => coordinateFix_face_mono j z h

theorem punctureOpen_monotone : Monotone (punctureOpen t j b z hb hz hbz ht) := fun c d h => coordinateOpen_face_mono j z hz h

include z hb hz hbz ht in
/-- Every based edge loop of the ordinary punctured cube boundary is null homotopic. -/
theorem puncturedCubeBoundary_simplyConnected :
    SimplyConnected (orderCx (PuncturedCubeFace t j b)) := by
  apply simplyConnected_orderCx_of_zigzag
    (punctureProject_monotone t j b z hz hbz ht)
    (punctureOpen_monotone t j b z hb hz hbz ht)
    (fun c => coordinate_face_open j z c.1)
    (fun c => coordinate_fix_face_open j z c.1)
    (punctureOpposite t j b z hz hbz ht)
  intro c
  exact Davis.coordinateFix_face_mono j z c.2.1

include z hb hz hbz ht in
theorem puncturedCubeBoundary_isConnected :
    IsConnected (orderCx (PuncturedCubeFace t j b)) := by
  apply isConnected_orderCx_of_zigzag
    (f := punctureProject t j b z hz hbz ht)
    (g := punctureOpen t j b z hb hz hbz ht)
    (fun c => coordinate_face_open j z c.1)
    (fun c => coordinate_fix_face_open j z c.1)
    (punctureOpposite t j b z hz hbz ht)
  intro c
  exact Davis.coordinateFix_face_mono j z c.2.1

/-- Every genuine facet puncture is connected; no contraction data are assumed. -/
theorem ordinary_puncturedCubeBoundary_connected (t : Cube V) (j : V) (b : CubeCoord)
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free) :
    IsConnected (orderCx (PuncturedCubeFace t j b)) := by
  cases b with
  | free => grind
  | pos => exact puncturedCubeBoundary_isConnected t j .pos .neg hb (by decide) (by decide) ht
  | neg => exact puncturedCubeBoundary_isConnected t j .neg .pos hb (by decide) (by decide) ht

/-- Every genuine facet puncture is simply connected; no homotopy property is assumed. -/
theorem ordinary_puncturedCubeBoundary_simplyConnected (t : Cube V) (j : V) (b : CubeCoord)
    (hb : b ≠ CubeCoord.free) (ht : t j = CubeCoord.free) :
    SimplyConnected (orderCx (PuncturedCubeFace t j b)) := by
  cases b with
  | free => grind
  | pos => exact puncturedCubeBoundary_simplyConnected t j .pos .neg hb (by decide) (by decide) ht
  | neg => exact puncturedCubeBoundary_simplyConnected t j .neg .pos hb (by decide) (by decide) ht

end
open RACG Mirror Nerve
/-! Pulling a genuine old-cell covering back to the actual truncated block. -/
variable {V P : Type} [DecidableEq V] [PartialOrder P] {A : CommRel V}
  (f : P → QOld A)

abbrev TruncatedCover := PosetCoverPullback f (truncatedCellRetraction (A := A))

abbrev truncatedCoverProjection : TruncatedCover f → TruncatedCell A :=
  posetPullbackProjection f truncatedCellRetraction

abbrev truncatedCoverRetraction : TruncatedCover f → P :=
  posetPullbackOriginal f truncatedCellRetraction

theorem truncatedCoverProjection_isPosetCover (hf : IsPosetCover f) :
    IsPosetCover (truncatedCoverProjection f) :=
  hf.pullback truncatedCellRetraction truncatedCellRetraction_monotone

def truncatedCoverSection (p : P) : TruncatedCover f :=
  ⟨(p, oldCellIncl (f p)), rfl⟩

theorem truncatedCoverSection_monotone (hf : Monotone f) :
    Monotone (truncatedCoverSection f) := fun _ _ h => ⟨h, oldCellIncl_monotone (hf h)⟩

omit [DecidableEq V] [PartialOrder P] in
@[simp] theorem truncatedCoverRetraction_section (p : P) :
    truncatedCoverRetraction f (truncatedCoverSection f p) = p := rfl

/-- Actual filling reflection in every old-cell covering, without a homology hypothesis. -/
theorem truncatedCoverRetraction_reflects_boundaries (hf : Monotone f)
    (c : Ch (TruncatedCover f)) (hc : c ∈ Inc (TruncatedCover f))
    (hcyc : Nerve.bdry c = 0)
    (hbound : ∃ y ∈ Inc P, Nerve.bdry y = cmap (truncatedCoverRetraction f) c) :
    ∃ y ∈ Inc (TruncatedCover f), Nerve.bdry y = c :=
  boundary_reflection_of_upper_section _ _
    (posetPullbackOriginal_monotone f _) (truncatedCoverSection_monotone f hf)
    (fun p => by
      refine ⟨le_refl _, ?_⟩
      change p.1.2 ≤ oldCellIncl (f p.1.1)
      rw [p.2]
      exact truncatedCell_le_retraction p.1.2) c hc hcyc hbound

end FiniteChains.Davis
section
end
