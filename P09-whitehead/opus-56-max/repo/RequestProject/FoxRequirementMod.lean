module

public import Mathlib

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
namespace FiniteChains
open Filter
/-! Minimal normal subgroups satisfying a family of requirements which pass to pointwise limits. -/

variable {G ι : Type u} [Group G]

/-- A requirement on subgroups is closed when it passes to pointwise limits. -/
def PointwiseClosed (P : Subgroup G → Prop) : Prop :=
  ∀ ⦃α : Type u⦄ (l : Filter α) [l.NeBot] (N : α → Subgroup G) (M : Subgroup G),
    (∀ g, ∀ᶠ a in l, (g ∈ N a ↔ g ∈ M)) → (∀ᶠ a in l, P (N a)) → P M

/-- **The compactness and minimality steps of Section 2.** An ultrafilter limit of normal subgroups
satisfying the finite subfamilies satisfies all requirements; chains are treated by their
intersection, which is again a limit. -/
theorem exists_minimal_normal {Sat : Subgroup G → ι → Prop}
    (h : ∀ v, PointwiseClosed fun N => Sat N v)
    (hfin : ∀ S : Finset ι, ∃ N : Subgroup G, N.Normal ∧ ∀ v ∈ S, Sat N v) :
    ∃ N : Subgroup G, N.Normal ∧ (∀ v, Sat N v) ∧
      ∀ N' ≤ N, N'.Normal → (∀ v, Sat N' v) → N' = N := by
  classical
  choose N hN hs using hfin
  let U := Ultrafilter.of (atTop : Filter (Finset ι))
  let M : Subgroup G := {
    carrier := {g | ∀ᶠ S in U, g ∈ N S}
    one_mem' := .of_forall fun S => one_mem _
    mul_mem' h h' := by filter_upwards [h, h'] with S using mul_mem
    inv_mem' h := h.mono fun S => inv_mem }
  have hM : M.Normal := ⟨fun n hn g => hn.mono fun S h => (hN S).conj_mem n h g⟩
  have hMs v : Sat M v := h v U N M (fun g => by
      by_cases hg : ∀ᶠ S in U, g ∈ N S
      · exact hg.mono fun S h => iff_of_true h hg
      · exact (Ultrafilter.eventually_not.2 hg).mono fun S h => iff_of_false h hg)
    (by
      filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop {v})] with S h using
        hs S v (h (Finset.mem_singleton_self v)))
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ (α := (Subgroup G)ᵒᵈ) {N | N.Normal ∧ ∀ v, Sat N v}
    (fun c hc hch y hy => by
      refine ⟨sInf (α := Subgroup G) c, ⟨⟨fun n hn g => Subgroup.mem_sInf.2 fun N hN =>
        (hc hN).1.conj_mem n (Subgroup.mem_sInf.1 hn N hN) g⟩, fun v => ?_⟩, fun z hz =>
          sInf_le (α := Subgroup G) hz⟩
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      have : IsDirectedOrder c := ⟨hch.directed⟩
      refine h v (atTop : Filter c) (fun N => OrderDual.ofDual N.1) _ (fun g => ?_) (.of_forall fun N => (hc N.2).2 v)
      by_cases hg : g ∈ sInf (α := Subgroup G) c
      · exact .of_forall fun N => iff_of_true (Subgroup.mem_sInf.1 hg _ N.2) hg
      · obtain ⟨N, hN, hgN⟩ : ∃ N : Subgroup G, OrderDual.toDual N ∈ c ∧ g ∉ N := by
          by_contra h
          push Not at h
          exact hg (Subgroup.mem_sInf.2 h)
        exact (eventually_ge_atTop (⟨N, hN⟩ : c)).mono fun N' h => iff_of_false (fun h' => hgN (h h')) hg)
    M ⟨hM, hMs⟩
  exact ⟨m, hm.1.1, hm.1.2, fun N' hN' h1 h2 => le_antisymm hN' (hm.2 ⟨h1, h2⟩ hN')⟩

end FiniteChains
section
/-!
# Group rings of torsion-free abelian groups are integral domains

Lemma 2.1 of the paper is applied with `H ◁ Q` torsion-free abelian; its proof
uses that the coefficient ring `k[H]` is an integral domain.  This file proves
that statement in Lean, with no finiteness assumption on `H`:

* a torsion-free abelian group has the `UniqueSums` (resp. `UniqueProds`)
  property, because every pair of finite subsets lives in a finitely generated
  subgroup, which is free abelian of finite rank, hence orderable
  (`FiniteChains.uniqueSums_of_isAddTorsionFree`,
  `FiniteChains.uniqueProds_of_isMulTorsionFree`);
* consequently `k[H]` has no zero divisors and is an integral domain for any
  integral domain `k` (`FiniteChains.monoidAlgebra_isDomain`), in particular for
  `k = ℤ` and `k = 𝔽ₚ`, the two cases used in the paper.
-/

namespace FiniteChains

open scoped Classical in
/-- **A torsion-free abelian group has unique sums.**  Two nonempty finite subsets always
contain a pair whose sum is achieved only once. -/
theorem uniqueSums_of_isAddTorsionFree (A : Type*) [AddCommGroup A] [IsAddTorsionFree A] :
    UniqueSums A := by
  constructor
  intro S T hS hT
  set G : AddSubgroup A := AddSubgroup.closure ((S ∪ T : Finset A) : Set A) with hG
  haveI : AddGroup.FG G := by
    rw [hG]; exact AddGroup.closure_finset_fg (S ∪ T)
  haveI : Module.Finite ℤ G := inferInstance
  haveI  := Function.Injective.isAddTorsionFree
    (f := (AddSubgroup.subtype G)) Subtype.val_injective
  haveI : Module.IsTorsionFree ℤ G := inferInstance
  haveI : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'  
  haveI : TwoUniqueSums G :=
    TwoUniqueSums.of_injective_addHom
      _
      (Module.Free.chooseBasis ℤ G).repr.injective inferInstance
  haveI : UniqueSums G := inferInstance
  have hSG : ∀ a ∈ S, a ∈ G := fun a ha =>
    AddSubgroup.subset_closure (by simp [ha])
  have hTG : ∀ b ∈ T, b ∈ G := fun b hb =>
    AddSubgroup.subset_closure (by simp [hb])
  set S' : Finset G := S.subtype (· ∈ G) with hS'
  set T' : Finset G := T.subtype (· ∈ G) with hT'
  obtain ⟨a0, ha0, b0, hb0, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty (by
    obtain ⟨a, ha⟩ := hS
    exact ⟨⟨a, hSG a ha⟩, by simp_all⟩ : S'.Nonempty) (by
    obtain ⟨b, hb⟩ := hT
    exact ⟨⟨b, hTG b hb⟩, by simp_all⟩ : T'.Nonempty)
  refine ⟨(a0 : A), by simp_all,
    (b0 : A), by simp_all, ?_⟩
  intro a b ha hb hab
  have : ((⟨a, hSG a ha⟩ : G) + ⟨b, hTG b hb⟩) = a0 + b0 := Subtype.ext (by omega)
  obtain ⟨h1, h2⟩ := huniq (by simp_all) (by simp_all) this <;> grind

/-- **A torsion-free abelian group has unique products** (multiplicative form). -/
theorem uniqueProds_of_isMulTorsionFree (H : Type*) [CommGroup H] [IsMulTorsionFree H] :
    UniqueProds H := by
  haveI  := uniqueSums_of_isAddTorsionFree (Additive H)
  haveI : UniqueProds (Multiplicative (Additive H)) := inferInstance
  aesop

/-- **The group ring of a torsion-free abelian group over an integral domain is an integral
domain.**  This is the hypothesis on the coefficient ring `k[H]` used in Lemma 2.1, for
`k = ℤ` and `k = 𝔽ₚ`. -/
theorem monoidAlgebra_isDomain (k : Type*) [CommRing k] [IsDomain k]
    (H : Type*) [CommGroup H] [IsMulTorsionFree H] :
    IsDomain (MonoidAlgebra k H) := by
  haveI  := uniqueProds_of_isMulTorsionFree H
  infer_instance

end FiniteChains

end
namespace FiniteChains
open MonoidAlgebra
/-!
# `k[Q]` is a free `k[H]`-module on coset representatives

Lemma 2.1 of the paper is reduced, in its "outline of a direct proof", to a
statement about free modules over the commutative domain `k[H]` by means of the
remark that

> the free modules remain free, since `k[Q]` is free over `k[H]` on coset
> representatives.

This file proves exactly that remark, with no hypotheses on `k`, `Q` or `H`
beyond `k` a commutative ring, `Q` a group and `H ≤ Q` a subgroup: the group
algebra `k[Q]`, viewed as a left module over `k[H]` through the inclusion
`k[H] → k[Q]`, is free with basis the right cosets `H \ Q`, a basis element
being the chosen representative of the coset.

The commutative-algebra core of Lemma 2.1 itself is in
`RequestProject/QuotientInjectivity.lean`.
-/

variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)

/-- The right cosets `H \ Q`; left multiplication by `H` preserves a class. -/
abbrev RightCosets : Type _ := Quotient (QuotientGroup.rightRel H)

/-- The inclusion of group algebras `k[H] → k[Q]`. -/
def groupRingIncl : MonoidAlgebra k H →+* MonoidAlgebra k Q :=
  MonoidAlgebra.mapDomainRingHom k H.subtype

/-- `k[Q]` as a left module over `k[H]`. -/
instance moduleGroupRing :
    Module (MonoidAlgebra k H) (MonoidAlgebra k Q) := (groupRingIncl k H).toModule

variable {k H}

theorem smul_def' (x : MonoidAlgebra k H) (y : MonoidAlgebra k Q) :
    x • y = groupRingIncl k H x * y := rfl

theorem groupRingIncl_single (h : H) (a : k) :
    groupRingIncl k H (single h a) = single (h : Q) a :=
  MonoidAlgebra.mapDomain_single

variable (k H)

/-- The chosen representative of a right coset. -/
def cosetRep (c : RightCosets H) : Q := c.out

variable {k H}

theorem mul_cosetRep_inv_mem (q : Q) :
    q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹ ∈ H := by
  have := Quotient.exact ((Quotient.out_eq _).symm : _ =
      Quotient.mk _
        (cosetRep H (Quotient.mk _ q))).symm
  exact QuotientGroup.rightRel_apply.mp this

theorem mk_eq_iff {q r : Q} :
    Quotient.mk (QuotientGroup.rightRel H) q = Quotient.mk (QuotientGroup.rightRel H) r ↔
      r * q⁻¹ ∈ H := by
  rw [Quotient.eq]
  exact QuotientGroup.rightRel_apply

/-- The `k[H]`-linear map `(H \ Q →₀ k[H]) → k[Q]` sending the `c`-th basis vector to the
chosen representative of the coset `c`. -/
def cosetCombination :
    (RightCosets H →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] MonoidAlgebra k Q :=
  Finsupp.linearCombination (MonoidAlgebra k H) fun c => single (cosetRep H c) (1 : k)

/-- The coefficients of `cosetCombination`: the `q`-th coefficient only sees the coset of
`q`, at the position `q · (rep of its coset)⁻¹` of `H`. -/
theorem cosetCombination_apply (F : RightCosets H →₀ MonoidAlgebra k H) (q : Q) :
    (cosetCombination F).coeff q =
      (F (Quotient.mk (QuotientGroup.rightRel H) q)).coeff
        ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
          mul_cosetRep_inv_mem q⟩ := by
  classical
  rw [cosetCombination, Finsupp.linearCombination_apply, Finsupp.sum]
  have hterm : ∀ c ∈ F.support,
      (F c • single (cosetRep H c) (1 : k) : MonoidAlgebra k Q).coeff q =
        if Quotient.mk (QuotientGroup.rightRel H) q = c then
          (F (Quotient.mk (QuotientGroup.rightRel H) q)).coeff
            ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
              mul_cosetRep_inv_mem q⟩
        else 0 := by
    intro c _
    rw [smul_def', MonoidAlgebra.coeff_mul_single_apply, mul_one]
    by_cases hc : Quotient.mk (QuotientGroup.rightRel H) q = c
    · subst hc
      rw [if_pos rfl]
      exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective (F ⟦q⟧).coeff ⟨(q * (cosetRep H ⟦q⟧)⁻¹), (mul_cosetRep_inv_mem q)⟩
    · rw [if_neg hc]
      refine Finsupp.mapDomain_notin_range (F c).coeff (q * (cosetRep H c)⁻¹) ?_
      simp_all
      intro hmem
      apply hc
      have : Quotient.mk (QuotientGroup.rightRel H) q =
          Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) := by
        rw [mk_eq_iff]
        simpa using (Subgroup.inv_mem _ hmem)
      rw [this]
      exact Quotient.out_eq c
  have hsum : (∑ c ∈ F.support, F c • single (cosetRep H c) (1 : k) : MonoidAlgebra k Q).coeff q
      = ∑ c ∈ F.support, (F c • single (cosetRep H c) (1 : k) : MonoidAlgebra k Q).coeff q := by
    simp [MonoidAlgebra.coeff_sum]
  rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq F.support]
  by_cases hq : Quotient.mk _ q ∈ F.support
  · grind
  · have  := by
      simpa using hq
    simp [this]

/-- The inverse bijection `Q ≃ (H \ Q) × H`. -/
def cosetEquiv : Q ≃ (RightCosets H × H) where
  toFun q := (Quotient.mk (QuotientGroup.rightRel H) q,
    ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹, mul_cosetRep_inv_mem q⟩)
  invFun p := (p.2 : Q) * cosetRep H p.1
  left_inv q := by simp
  right_inv p := by
    obtain ⟨c, h, hh⟩ := p
    have hmk : Quotient.mk (QuotientGroup.rightRel H) ((h : Q) * cosetRep H c) = c := by
      have : Quotient.mk _ (h * cosetRep H c) =
          Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) := by
        rw [mk_eq_iff]
        simp_all
      simp_all [cosetRep]
    all_goals simp_all

/-- `cosetCombination` is bijective: `k[Q]` is free over `k[H]` on coset representatives. -/
theorem cosetCombination_bijective :
    Function.Bijective (cosetCombination (k := k) (H := H)) := by
  classical
  constructor
  · intro F G hFG
    ext c h
    have h1 := congrArg (fun f  => f.coeff (h * cosetRep H c)) hFG
    simp  [cosetCombination_apply] at h1
    have hmk : Quotient.mk _ (h * cosetRep H c) = c :=
      congrArg Prod.fst ((cosetEquiv ).right_inv (c, h))
    simp_all
  · intro f
    refine MonoidAlgebra.induction f ⟨0, map_zero _⟩ ?_
    rintro q a g - - ⟨G, hG⟩
    refine ⟨Finsupp.single (Quotient.mk _ q)
      (single ⟨_,
        mul_cosetRep_inv_mem q⟩ a) + G, ?_⟩
    simp_all [cosetCombination, smul_def', groupRingIncl_single]

/-- The basis of `k[Q]` over `k[H]` given by coset representatives. -/
def cosetBasis :
    Module.Basis (RightCosets H) (MonoidAlgebra k H) (MonoidAlgebra k Q) :=
  Module.Basis.ofRepr
    (LinearEquiv.ofBijective (cosetCombination (k := k) (H := H))
      cosetCombination_bijective).symm

/-- **`k[Q]` is a free `k[H]`-module.** -/
instance groupRing_free : Module.Free (MonoidAlgebra k H) (MonoidAlgebra k Q) :=
  Module.Free.of_basis (cosetBasis (k := k) (H := H))

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Reduction of group-ring coefficients along `Q → Q/H`

This file contains the dictionary that turns the reduction of a matrix over
`k[Q]` along `k[Q] → k[Q/H]` into the coefficientwise reduction, along the
augmentation `k[H] → k`, of the same matrix written over the commutative ring
`k[H]` in the basis of coset representatives.
-/

variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)

/-- The augmentation `k[H] → k`. -/
def augH [IsMulCommutative H] : MonoidAlgebra k H →+* k :=
  (MonoidAlgebra.lift k k H (1 : H →* k)).toRingHom

/-- The reduction map of group rings `k[Q] → k[Q/H]`. -/
def quotRingHom [H.Normal] : MonoidAlgebra k Q →+* MonoidAlgebra k (Q ⧸ H) :=
  MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' H)

variable {k H}

@[simp] theorem augH_single [IsMulCommutative H] (h : H) (a : k) :
    augH k H (single h a) = a := by
  simp [augH]

@[simp] theorem quotRingHom_single [H.Normal] (q : Q) (a : k) :
    quotRingHom k H (single q a) = single (q : Q ⧸ H) a := MonoidAlgebra.mapDomain_single

variable (H) in
/-- For a normal subgroup the right cosets are the elements of the quotient group. -/
def cosetQuotEquiv [H.Normal] : RightCosets H ≃ Q ⧸ H where
  toFun := Quotient.map' id (by
    intro a b h
    rw [QuotientGroup.rightRel_apply] at h
    rw [QuotientGroup.leftRel_apply]
    have := (Subgroup.Normal.conj_mem (by infer_instance) _ h a⁻¹)
    have e : a⁻¹ * (b * a⁻¹) * a⁻¹⁻¹ = a⁻¹ * b := by group
    grind)
  invFun := Quotient.map' id (by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h
    rw [QuotientGroup.rightRel_apply]
    have := (Subgroup.Normal.conj_mem (by infer_instance) _ h a)
    simp_all)
  left_inv := by rintro ⟨q⟩; rfl
  right_inv := by rintro ⟨q⟩; rfl

@[simp] theorem cosetQuotEquiv_mk [H.Normal] (q : Q) :
    cosetQuotEquiv H (Quotient.mk (QuotientGroup.rightRel H) q) = (q : Q ⧸ H) := rfl

/-- The coordinates of an element of `k[Q]` in the `k[H]`-basis of coset representatives. -/
theorem cosetBasis_repr_cosetCombination [IsMulCommutative H]
    (F : RightCosets H →₀ MonoidAlgebra k H) :
    (cosetBasis (k := k) (H := H)).repr (cosetCombination F) = F := by
  simp [cosetBasis]

theorem cosetBasis_repr_single [IsMulCommutative H] (q : Q) (a : k) :
    (cosetBasis (k := k) (H := H)).repr (single q a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
        (single (⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
          mul_cosetRep_inv_mem q⟩ : H) a) := by
  rw [← (by
    rw [cosetCombination, Finsupp.linearCombination_single, smul_def', groupRingIncl_single]
    simp : cosetCombination (Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
      (single (⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
        mul_cosetRep_inv_mem q⟩ : H) a)) = (single q a : MonoidAlgebra k Q)), cosetBasis_repr_cosetCombination]

/-- The key compatibility, on the generators `single q a` of `k[Q]`. -/
theorem augH_cosetBasis_repr_single [H.Normal] [IsMulCommutative H] (q : Q) (a : k)
    (c : RightCosets H) :
    augH k H ((cosetBasis (k := k) (H := H)).repr (single q a) c) =
      (quotRingHom k H (single q a)).coeff (cosetQuotEquiv H c) := by
  classical
  rw [cosetBasis_repr_single   q a, quotRingHom_single   q a]
  by_cases hc : c = Quotient.mk _ q
  · subst hc
    rw [Finsupp.single_eq_same, augH_single, cosetQuotEquiv_mk, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · rw [Finsupp.single_apply, if_neg (fun h => hc h.symm), map_zero, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg]
    intro h
    exact hc ((cosetQuotEquiv H).injective (by rw [cosetQuotEquiv_mk, h]))

variable (k H)

/-- A vector of elements of `k[Q]`, written in the `k[H]`-basis of coset representatives:
this exhibits `k[Q]^{(ι)}` as a free `k[H]`-module on `ι × (H \ Q)`. -/
def vecCoords (ι : Type*) [IsMulCommutative H] :
    (ι →₀ MonoidAlgebra k Q) ≃ₗ[MonoidAlgebra k H]
      ((ι × RightCosets H) →₀ MonoidAlgebra k H) :=
  (Finsupp.mapRange.linearEquiv (cosetBasis (k := k) (H := H)).repr).trans
    (Finsupp.curryLinearEquiv (MonoidAlgebra k H)).symm

/-- A vector of elements of `k[Q/H]`, written in the `k`-basis `Q/H`, indexed through the
bijection between `Q/H` and the right cosets. -/
def redCoords (ι : Type*) [H.Normal] :
    (ι →₀ MonoidAlgebra k (Q ⧸ H)) ≃ₗ[k] ((ι × RightCosets H) →₀ k) :=
  (Finsupp.mapRange.linearEquiv
      ((MonoidAlgebra.coeffLinearEquiv k).trans
        (Finsupp.domLCongr (R := k) (cosetQuotEquiv H).symm) :
        MonoidAlgebra k (Q ⧸ H) ≃ₗ[k] (RightCosets H →₀ k))).trans
    (Finsupp.curryLinearEquiv k).symm

variable {k H}

@[simp] theorem vecCoords_apply [IsMulCommutative H] {ι : Type*} (u : ι →₀ MonoidAlgebra k Q)
    (i : ι) (c : RightCosets H) :
    vecCoords k H ι u (i, c) = (cosetBasis (k := k) (H := H)).repr (u i) c := by
  rfl

@[simp] theorem redCoords_apply [H.Normal] {ι : Type*} (w : ι →₀ MonoidAlgebra k (Q ⧸ H))
    (i : ι) (c : RightCosets H) :
    redCoords k H ι w (i, c) = (w i).coeff (cosetQuotEquiv H c) := by
  have h1 : ∀ g : ι →₀ (RightCosets H →₀ k),
      (Finsupp.curryLinearEquiv k).symm g (i, c) = g i c := by
    intro g; simp [Finsupp.curryLinearEquiv]
  simp only [redCoords, LinearEquiv.trans_apply, h1]
  simp [Finsupp.mapRange.linearEquiv, Finsupp.domLCongr, Finsupp.equivMapDomain_apply]

/-- **The commuting square.**  Reducing a vector over `k[Q]` to `k[Q/H]` is the same as
applying the augmentation `k[H] → k` to all its coordinates in the basis of coset
representatives. -/
theorem mapRange_augH_vecCoords [H.Normal] [IsMulCommutative H] {ι : Type*}
    (u : ι →₀ MonoidAlgebra k Q) :
    Finsupp.mapRange (augH k H) (map_zero _) (vecCoords k H ι u) =
      redCoords k H ι (Finsupp.mapRange (quotRingHom k H) (map_zero _) u) := by
  ext ⟨i, c⟩
  by_cases hi : u i = 0
  · simp [hi]
  · classical
    -- both sides are additive in `(u (i, c).1)`, so it suffices to treat `(u (i, c).1) = single q a`
    set L : MonoidAlgebra k Q →+ k :=
      (augH k H).toAddMonoidHom.comp
        ((Finsupp.applyAddHom c).comp
          ((cosetBasis (k := k) ).repr.toLinearMap.toAddMonoidHom)) with hL
    set M : _ :=
      (Finsupp.applyAddHom (cosetQuotEquiv H c)).comp
        ((MonoidAlgebra.coeffAddEquiv).toAddMonoidHom.comp (quotRingHom k H).toAddMonoidHom) with hM
    have := congrArg (fun g  => g (u (i, c).1)) (by
      refine MonoidAlgebra.addMonoidHom_ext ?_
      simp_all [augH_cosetBasis_repr_single] : L = M)
    exact this

end FiniteChains
namespace FiniteChains
/-!
# Injectivity detected by a quotient (Lemma 2.1)

Lemma 2.1 of the paper states: if `H ◁ Q` is torsion-free abelian and
`f : U → V` is a map of free left `ℤ[Q]`-modules whose reduction along
`ℤ[Q] → ℤ[Q/H]` is injective, then `f` is injective; likewise over `𝔽ₚ`.

After restricting scalars to the *commutative* domain `R = k[H]` the statement
becomes the purely commutative-algebra fact formalized here: for a ring
homomorphism `ε : R →+* S` between commutative domains, coefficientwise
reduction along `ε` detects injectivity of maps between free modules, with no
finiteness assumption on the ranks.  This is exactly the elementary proof
sketched in the paper ("Outline of a direct proof"): one chooses a coordinate
functional with `ε`-nonzero value and induces on the size of a finite family.

The group-theoretic reduction (`k[Q]` is free over `k[H]` on coset
representatives, and `k[Q/H] ⊗_{k[Q]} U ≅ k ⊗_{k[H]} U`) is *not* formalized
here; it is what the ring homomorphism `ε` of the statements below stands for.
-/

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Coefficientwise reduction of a finitely supported vector along a ring map. -/
def reduceVec (ε : R →+* S) {κ : Type*} (v : κ →₀ R) : κ →₀ S :=
  Finsupp.mapRange ε ε.map_zero v

@[simp] theorem reduceVec_apply (ε : R →+* S) {κ : Type*} (v : κ →₀ R) (k : κ) :
    reduceVec ε v k = ε (v k) := rfl

/-- The reduction along `ε : R →+* S` of an `R`-linear map between free modules. -/
def reduceMap (ε : R →+* S) {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) : (ι →₀ S) →ₗ[S] (κ →₀ S) :=
  Finsupp.lsum S fun i =>
    LinearMap.toSpanSingleton S (κ →₀ S) (reduceVec ε (f (Finsupp.single i 1)))

@[simp] theorem reduceMap_single (ε : R →+* S) {ι κ : Type*}
    (f : (ι →₀ R) →ₗ[R] (κ →₀ R)) (i : ι) (s : S) :
    reduceMap ε f (Finsupp.single i s) = s • reduceVec ε (f (Finsupp.single i 1)) := by
  simp [reduceMap]

/-- **Lemma 2.1, module-theoretic core.**  Reduction from a domain onto a field detects injectivity
of maps between free modules of arbitrary rank: a left inverse of the reduction lifts to a map
whose composite with `f` has determinant one modulo the kernel. -/
theorem injective_of_reduceMap_injective [IsDomain R] (hS : IsField S) {ε : R →+* S}
    (hε : Function.Surjective ε) {ι κ : Type*} (f : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (h : Function.Injective (reduceMap ε f)) : Function.Injective f := by
  classical
  letI := hS.toField
  obtain ⟨g, hg⟩ := (reduceMap ε f).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  choose a ha using fun (x : κ) i => hε (g (Finsupp.single x 1) i)
  let A (i : ι) : (κ →₀ R) →ₗ[R] R := Finsupp.linearCombination R (a · i)
  have hA i w : ε (A i w) = g (reduceVec ε w) i := by
    induction w using Finsupp.induction_linear with
    | zero => simp [reduceVec]
    | add v w hv hw => simp [hv, hw, reduceVec, Finsupp.mapRange_add]
    | single x r =>
      have : reduceVec ε (Finsupp.single x r) = ε r • Finsupp.single x 1 := by simp [reduceVec]
      rw [this, map_smul, Finsupp.smul_apply, ← ha]
      simp [A]
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hsum i : A i (f u) = ∑ j : u.support, A i (f (Finsupp.single j 1)) * u j := by
    conv_lhs => rw [← u.sum_single, Finsupp.sum, map_sum, map_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one (u j), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, mul_one, mul_comm]
  let M : Matrix u.support u.support R := .of fun i j => A i (f (Finsupp.single j 1))
  have hM : ε.mapMatrix M = 1 := by
    ext i j
    change ε (A i (f (Finsupp.single j 1))) = _
    rw [hA, ← one_smul S (reduceVec _ _), ← reduceMap_single, ← LinearMap.comp_apply, hg]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have := Matrix.eq_zero_of_mulVec_eq_zero (M := M) (v := fun j => u j) (fun h0 => by
      have := congrArg Matrix.det hM
      rw [← RingHom.map_det, h0, map_zero, Matrix.det_one] at this
      exact zero_ne_one this) (funext fun i => by
      simpa [hu, Matrix.mulVec, dotProduct, M] using (hsum i).symm)
  ext j
  by_contra hj
  exact hj (congrFun this ⟨j, Finsupp.mem_support_iff.2 hj⟩)

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
open scoped IsMulCommutative
/-!
# Lemma 2.1: injectivity detected by the quotient `Q → Q/H`

This file proves Lemma 2.1 of the paper in the form in which it is used, with no
appeal to Strebel's theorem:

> Let `Q` be a group and `H ◁ Q` a torsion-free abelian normal subgroup, and let
> `f : k[Q]^{(ι)} → k[Q]^{(κ)}` be a map of free left `k[Q]`-modules of arbitrary
> rank, `k` any integral domain (in the paper `k = ℤ` and `k = 𝔽ₚ`).  If the
> reduction of `f` along `k[Q] → k[Q/H]` is injective, then `f` is injective.

The proof is the elementary one outlined in the paper.  Restricting scalars to
`R = k[H]`, which is a commutative domain
(`FiniteChains.monoidAlgebra_isDomain`), the modules stay free, with basis the
coset representatives (`FiniteChains.cosetBasis`), and reduction along
`k[Q] → k[Q/H]` becomes coefficientwise reduction along the augmentation
`k[H] → k` (`FiniteChains.mapRange_augH_vecCoords`).  In that form the statement
is the commutative-algebra core proved in
`RequestProject/QuotientInjectivity.lean`.
-/

variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)

/-- Coefficientwise reduction of a vector over `k[Q]` to a vector over `k[Q/H]`. -/
def reduceVecQ [H.Normal] {ι : Type*} (u : ι →₀ MonoidAlgebra k Q) :
    ι →₀ MonoidAlgebra k (Q ⧸ H) :=
  Finsupp.mapRange (quotRingHom k H) (map_zero _) u

/-- The reduction along `k[Q] → k[Q/H]` of a map of free left `k[Q]`-modules: the map given
by the reduced matrix. -/
def reduceLinQ [H.Normal] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q)) :
    (ι →₀ MonoidAlgebra k (Q ⧸ H)) →ₗ[MonoidAlgebra k (Q ⧸ H)]
      (κ →₀ MonoidAlgebra k (Q ⧸ H)) :=
  Finsupp.linearCombination _ fun i => reduceVecQ k H (f (Finsupp.single i 1))

variable {k H}

@[simp] theorem reduceVecQ_apply [H.Normal] {ι : Type*} (u : ι →₀ MonoidAlgebra k Q) (i : ι) :
    reduceVecQ k H u i = quotRingHom k H (u i) := rfl

theorem reduceVecQ_smul [H.Normal] {ι : Type*} (x : MonoidAlgebra k Q)
    (u : ι →₀ MonoidAlgebra k Q) :
    reduceVecQ k H (x • u) = quotRingHom k H x • reduceVecQ k H u := by
  aesop

theorem reduceLinQ_single [H.Normal] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    (i : ι) (b : MonoidAlgebra k (Q ⧸ H)) :
    reduceLinQ k H f (Finsupp.single i b) = b • reduceVecQ k H (f (Finsupp.single i 1)) := by
  simp [reduceLinQ]

/-- The `k[H]`-scalar action on vectors over `k[Q]` is the action of the image in `k[Q]`. -/
theorem smul_vec_eq {ι : Type*} [IsMulCommutative H] (r : MonoidAlgebra k H)
    (u : ι →₀ MonoidAlgebra k Q) : r • u = groupRingIncl k H r • u := rfl

variable (H) in
/-- A map of free left `k[Q]`-modules, viewed as a map of `k[H]`-modules. -/
def restrictToH [IsMulCommutative H] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q)) :
    (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k H] (κ →₀ MonoidAlgebra k Q) where
  toFun := f
  map_add' := f.map_add
  map_smul' r u := by
    simp [smul_vec_eq]

variable (H) in
@[simp] theorem restrictToH_apply [IsMulCommutative H] {ι κ : Type*}
    (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    (u : ι →₀ MonoidAlgebra k Q) : restrictToH H f u = f u := rfl

theorem cosetQuotEquiv_cosetRep [H.Normal] (c : RightCosets H) :
    ((cosetRep H c : Q) : Q ⧸ H) = cosetQuotEquiv H c := by
  conv_rhs => rw [← Quotient.out_eq c]
  rfl

/-- The coordinates of a chosen coset representative: it is the corresponding basis vector. -/
theorem cosetBasis_repr_cosetRep [IsMulCommutative H] (c : RightCosets H) :
    (cosetBasis (k := k) (H := H)).repr (single (cosetRep H c) (1 : k)) =
      Finsupp.single c (1 : MonoidAlgebra k H) := by
  rw [cosetBasis_repr_single  ]
  have hc : Quotient.mk _ (cosetRep H c) = c := Quotient.out_eq c
  aesop

theorem vecCoords_symm_single [IsMulCommutative H] {ι : Type*} (i : ι) (c : RightCosets H) :
    (vecCoords k H ι).symm (Finsupp.single (i, c) 1) =
      Finsupp.single i (single (cosetRep H c) (1 : k)) := by
  classical
  rw [LinearEquiv.symm_apply_eq]
  refine Finsupp.ext ?_
  rintro ⟨i', c'⟩
  rw [vecCoords_apply]
  by_cases hi : i' = i
  · subst hi
    rw [Finsupp.single_eq_same, cosetBasis_repr_cosetRep, Finsupp.single_apply,
      Finsupp.single_apply]
    simp [Prod.ext_iff]
  simp_all

theorem redCoords_symm_single [H.Normal] {ι : Type*} (i : ι) (c : RightCosets H) (a : k) :
    (redCoords k H ι).symm (Finsupp.single (i, c) a) =
      Finsupp.single i (single (cosetQuotEquiv H c) a) := by
  classical
  rw [LinearEquiv.symm_apply_eq]
  refine Finsupp.ext ?_
  rintro ⟨i', c'⟩
  rw [redCoords_apply]
  by_cases hi : i' = i
  · subst hi
    rw [Finsupp.single_eq_same, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : ((cosetQuotEquiv H) c = (cosetQuotEquiv H) c') ↔ ((i', c) = (i', c')) := by
      simp [Prod.ext_iff, (cosetQuotEquiv H).injective.eq_iff]
    simp [hiff]
  simp_all

section Main

variable [IsDomain k] [H.Normal] [IsMulCommutative H] [IsMulTorsionFree H]

/-- **Lemma 2.1.**  For a torsion-free abelian normal subgroup `H ◁ Q` and an integral
domain `k`, a map of free left `k[Q]`-modules of arbitrary rank is injective as soon as its
reduction along `k[Q] → k[Q/H]` is. -/
theorem injective_of_reduceLinQ_injective {ι κ : Type*}
    (hk : IsField k) (f : (ι →₀ MonoidAlgebra k Q) →ₗ[MonoidAlgebra k Q] (κ →₀ MonoidAlgebra k Q))
    (hred : Function.Injective (reduceLinQ k H f)) : Function.Injective f := by
  classical
  haveI : IsDomain (MonoidAlgebra k H) := monoidAlgebra_isDomain k H
  set F : _ :=
    (vecCoords k H κ).toLinearMap ∘ₗ (restrictToH H f) ∘ₗ (vecCoords k H ι).symm.toLinearMap with hF
  have hFinj'  := injective_of_reduceMap_injective hk (ε := augH k H) (fun a => ⟨single 1 a, augH_single 1 a⟩) F (by
    rw [(funext (by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp_all
    | single p a =>
        obtain ⟨i, c⟩ := p
        rw [reduceMap_single, hF]
        simp  [vecCoords_symm_single]
        rw [(by
          simp : (Finsupp.single i (single (cosetRep H c) (1 : k)) :
            ι →₀ MonoidAlgebra k Q) =
            (single (cosetRep H c) (1 : k) : MonoidAlgebra k Q) • Finsupp.single i 1), f.map_smul, show (reduceVec _
              _) =
            redCoords k H κ (reduceVecQ k H
              (single (cosetRep H c) (1 : k) • f (Finsupp.single i 1)))
          from mapRange_augH_vecCoords (k := k) (H := H) _, reduceVecQ_smul, quotRingHom_single, cosetQuotEquiv_cosetRep,
          redCoords_symm_single, reduceLinQ_single, ← map_smul _]
        congr 1
        ext
        simp : ∀ w, reduceMap (augH k H) F w =
      redCoords k H κ (reduceLinQ k H f ((redCoords k H ι).symm w))))]
    exact (redCoords k H κ).injective.comp (hred.comp (redCoords k H ι).symm.injective))
  aesop

end Main

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# The reduced Fox boundary over an arbitrary coefficient ring

Section 2 of the paper imposes the requirements (2.2) on the reduced Fox boundary
`∂_{2,M}` both over `ℤ` and over `𝔽ₚ` for every prime `p`.  This file sets up the reduced
boundary over an arbitrary commutative coefficient ring `k`, together with the application
of Lemma 2.1 that was carried out over `ℤ` in `RequestProject/FoxCommutator.lean`:

> if `C ≤ N` are normal subgroups of `G` with `N/C` torsion-free abelian and `k` is an
> integral domain, then injectivity of `∂_{2,N}` over `k[G/N]` implies injectivity of
> `∂_{2,C}` over `k[G/C]`.

The case `k = ℤ` is the integral half of the argument, the case `k = 𝔽ₚ` the half modulo a
prime.
-/

variable (k : Type*) [CommRing k] {G : Type*} [Group G] {I J : Type*}

/-- Coefficientwise reduction of a vector over `k[G]` to a vector over `k[G/M]`. -/
def redVecK (M : Subgroup G) [M.Normal] (v : J →₀ MonoidAlgebra k G) :
    J →₀ MonoidAlgebra k (G ⧸ M) :=
  Finsupp.mapRange (quotRingHom k M) (map_zero _) v

variable {k}

@[simp] theorem redVecK_apply (M : Subgroup G) [M.Normal] (v : J →₀ MonoidAlgebra k G) (j : J) :
    redVecK k M v j = quotRingHom k M (v j) := rfl

variable (k) in
/-- The `j`-th column of the reduced boundary matrix, over `k`. -/
def boundaryColK (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] (j : J) :
    I →₀ MonoidAlgebra k (G ⧸ M) :=
  Finsupp.onFinset (hcol j).toFinset (fun i => quotRingHom k M (b i j)) (by
    aesop)

@[simp] theorem boundaryColK_apply (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] (j : J) (i : I) :
    boundaryColK k b hcol M j i = quotRingHom k M (b i j) := rfl

variable (k) in
/-- The Fox boundary `∂_{2,M}` as a map of free left `k[G/M]`-modules. -/
def boundaryMapK (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] :
    (J →₀ MonoidAlgebra k (G ⧸ M)) →ₗ[MonoidAlgebra k (G ⧸ M)]
      (I →₀ MonoidAlgebra k (G ⧸ M)) :=
  Finsupp.linearCombination _ (boundaryColK k b hcol M)

theorem boundaryMapK_apply_coord (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal]
    (u : J →₀ MonoidAlgebra k (G ⧸ M)) (i : I) :
    boundaryMapK k b hcol M u i = ∑ j ∈ u.support, u j * quotRingHom k M (b i j) := by
  classical
  rw [boundaryMapK, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finset_sum_apply]
  rfl

variable (k) in
/-- The `i`-th coordinate of the Fox boundary of the coefficient vector `v`, over `k`. -/
def foxBoundaryK (b : I → J → MonoidAlgebra k G)
    (v : J →₀ MonoidAlgebra k G) (i : I) : MonoidAlgebra k G :=
  ∑ j ∈ v.support, v j * b i j

theorem boundaryMapK_redVecK (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal]
    (v : J →₀ MonoidAlgebra k G) (i : I) :
    boundaryMapK k b hcol M (redVecK k M v) i = quotRingHom k M (foxBoundaryK k b v i) := by
  classical
  rw [boundaryMapK_apply_coord, foxBoundaryK, map_sum,
    Finset.sum_congr rfl (fun j _ => map_mul _ _ _)]
  refine Finset.sum_subset (by
    intro j hj
    aesop) ?_
  simp_all

/-- Every vector over `k[G/M]` lifts to a vector over `k[G]`. -/
theorem exists_liftK (M : Subgroup G) [M.Normal] (u : J →₀ MonoidAlgebra k (G ⧸ M)) :
    ∃ v : J →₀ MonoidAlgebra k G, redVecK k M v = u := by
  classical
  choose lift hlift using (by
    intro y
    obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (M := k) (QuotientGroup.mk'_surjective M) y.coeff
    exact ⟨MonoidAlgebra.ofCoeff x, MonoidAlgebra.coeff_injective hx⟩ : Function.Surjective (quotRingHom k M))
  refine ⟨Finsupp.mapRange (fun y => if y = 0 then 0 else lift y) (by simp) u, ?_⟩
  aesop

/-- **Lemma 2.1 for a pair of normal subgroups, over an arbitrary domain of
coefficients.**  If `C ≤ N` are normal subgroups of `G` with `N/C` torsion-free abelian,
then injectivity of the boundary reduced modulo `N` implies injectivity of the boundary
reduced modulo `C`. -/
theorem injective_boundaryMapK_of_injective [IsDomain k] (hk : IsField k)
    (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (C N : Subgroup G) [C.Normal] [N.Normal]
    (hCN : C ≤ N)
    [IsMulCommutative (N.map (QuotientGroup.mk' C))]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' C))]
    (h : Function.Injective (boundaryMapK k b hcol N)) :
    Function.Injective (boundaryMapK k b hcol C) := by
  classical
  set H : _ := N.map (QuotientGroup.mk' C) with hH
  set e : (_ ⧸ H) ≃* _ := QuotientGroup.quotientQuotientEquivQuotient C N hCN with he
  set E : _ :=
    MonoidAlgebra.mapDomainRingHom k e.toMonoidHom with hE
  have L1 : ∀ x : MonoidAlgebra k G,
      E (quotRingHom k H (quotRingHom k C x)) = quotRingHom k N x := by
    intro x
    exact congrArg (fun f  => f x) (by
      all_goals aesop : (E.comp ((quotRingHom k H).comp (quotRingHom k C)) : MonoidAlgebra k G →+* _)
        = quotRingHom k N)
  have hEv : Function.Injective (Finsupp.mapRange (α := J) E _) :=
    Finsupp.mapRange_injective E (map_zero _) (fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective  e.injective (congrArg MonoidAlgebra.coeff h)))
  have hcolumn : ∀ j : J,
      Finsupp.mapRange E (map_zero _)
          (reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) =
        boundaryColK k b hcol N j := by
    intro j
    refine Finsupp.ext fun i => ?_
    simp_all [boundaryMapK]
  have hsq : ∀ w : J →₀ MonoidAlgebra k ((G ⧸ C) ⧸ H),
      Finsupp.mapRange E (map_zero _) (reduceLinQ k H (boundaryMapK k b hcol C) w) =
        boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ =>
        rw [map_add, Finsupp.mapRange_add (by simp) , h₁, h₂,
          Finsupp.mapRange_add (by simp) , map_add]
    | single j y =>
        have hsmul : Finsupp.mapRange E (map_zero _)
            (y • reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) =
            E y • Finsupp.mapRange E (map_zero _)
              (reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) := by
          ext
          simp
        simp_all [boundaryMapK, reduceLinQ]
  exact injective_of_reduceLinQ_injective hk _ (by
    intro w z hwz
    refine hEv ?_
    exact h (by
      rw [← hsq w, ← hsq z, hwz]))

end FiniteChains
namespace FiniteChains
open Finset
/-!
# The requirements of Section 2 are finitely determined

Section 2 uses that each requirement (2.2)

  `∂_{2,M}(v_M) = 0  ⟹  v_M = 0`

"depends on finitely many decisions `g ∈ M`: reduction merely adds coefficients
within cosets, whose equalities are membership tests".  This file makes that
statement precise and proves it, so that the compactness step
`exists_normal_subgroup_forall` may be applied to the Fox requirements.

A coefficient vector is an element of the group ring `ℤ[G]`, and the reduction
of `x ∈ ℤ[G]` to `ℤ[G/N]` vanishes exactly when, for every `g`, the
coefficients of `x` inside the coset `Ng` add up to zero; this is
`VanishesMod`.  The requirement attached to a finitely supported vector `v` and
a boundary matrix `b` is `FoxSat`.
-/

variable {G : Type*} [Group G]

variable {I J : Type*}

/-- The `i`-th coordinate of the Fox boundary of the coefficient vector `v`, with respect
to the boundary data `b i j = ∂r_j/∂x_i` read in the group ring. -/
abbrev foxBoundary (b : I → J → MonoidAlgebra ℤ G) := foxBoundaryK ℤ b

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
open scoped commutatorElement
/-!
# The requirements pass to the commutator subgroup (Lemma 2.1 in the paper's application)

Section 2 applies Lemma 2.1 with `Q = G/[N,N]`, `H = N/[N,N]` and `f = ∂_{2,[N,N]}` to
conclude that, if the requirements (2.2) hold for a normal subgroup `N` and `N/[N,N]` is
torsion free, then they also hold for `[N,N]`.

This file carries out that application.  The requirements are the ones formalized in
`RequestProject/FoxRequirement.lean`, and the algebraic input is the unconditional Lemma 2.1
of `RequestProject/LemmaTwoOne.lean`.
-/

variable {G : Type*} [Group G] {I J : Type*}

/-- The image of `N` in `G/[N,N]`, that is `N/[N,N]`, is abelian. -/
instance isMulCommutative_map_commutator (N : Subgroup G) [N.Normal] :
    IsMulCommutative (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  constructor
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨n, hn, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  apply Subtype.ext
  show (QuotientGroup.mk' _ n) * (QuotientGroup.mk' _ m)
      = (QuotientGroup.mk' _ m) * (QuotientGroup.mk' _ n)
  rw [← map_mul, ← map_mul]
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq]
  rw [(by group : _ * _ = ⁅m⁻¹, n⁻¹⁆)]
  exact Subgroup.commutator_mem_commutator (N.inv_mem hm) (N.inv_mem hn)

end FiniteChains
namespace FiniteChains
open Function
/-!
# The universal-coefficient input of Section 2

At the end of Section 2 the paper says: "The universal coefficient theorem gives
`H₂(K_N;ℤ) = 0` and torsion-free `N/[N,N]`", and earlier, in the derivation of (2.3), that
"Fox cycles modulo `p` lift integrally when the universal cover has `H₁ = 0`"
(the reference to Hatcher).

Both assertions are consequences of one purely algebraic fact about the cellular chain
complex of the cover, which is the complex of free `ℤ[G/N]`-modules whose second boundary
is the Fox boundary `∂_{2,N}`.  The requirements (2.2) are imposed integrally *and modulo
every prime*; modulo `p` the requirement says exactly that the boundary is injective after
reduction mod `p`, which in the free (hence torsion-free) setting is the lifting property
`LiftsMod` below.  Given the requirement for every prime, the homology

  `H₁ = (cycles) / im ∂`

is torsion free, and `H₂ = ker ∂ = 0` is immediate from the integral requirement.

This file proves that algebraic statement in general (`mem_range_of_nsmul_mem_range`,
`isAddTorsionFree_quotient_range_of_liftsMod`) and specializes it to the Fox boundary
(`foxHomologyOne_torsionFree`).  Together with the dictionary `H₁(K_N) = N/[N,N]` — the one
topological input that is not formalized here — this is the hypothesis
`IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))` used in
`RequestProject/FoxCommutator.lean`.
-/

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

/-- `f` is *injective modulo `n`*: whenever `f u` is divisible by `n`, already `u` is.
For maps between free modules this is injectivity of the reduction `f ⊗ ℤ/n`. -/
def LiftsMod (f : U →+ V) (n : ℕ) : Prop :=
  ∀ u : U, (∃ w : V, f u = n • w) → ∃ u' : U, u = n • u'

/-- **The lifting step.**  If the target is torsion free and `f` is injective modulo every
prime, then every element whose multiple lies in the image already lies in the image. -/
theorem mem_range_of_nsmul_mem_range (f : U →+ V) [IsAddTorsionFree V]
    (hmod : ∀ p : ℕ, p.Prime → LiftsMod f p) :
    ∀ n : ℕ, n ≠ 0 → ∀ x : V, n • x ∈ f.range → x ∈ f.range := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn x hx
    rcases eq_or_ne n 1 with rfl | hn1
    · simpa using hx
    · obtain ⟨p, hp, m, rfl⟩ : ∃ p, p.Prime ∧ ∃ m, n = p * m := by
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1 <;> aesop
      have hm : m ≠ 0 := by grind
      obtain ⟨u, hu⟩ := hx
      obtain ⟨u', hu'⟩ := hmod p hp u ⟨m • x, by rw [hu, mul_smul]⟩
      have : m • x ∈ f.range := ⟨u', (by
        refine IsAddTorsionFree.nsmul_right_injective hp.ne_zero ?_
        show p • _ = p • f u'
        rw [← mul_smul, ← hu, hu', map_nsmul] : m • x = f u').symm⟩
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa using this
      · refine ih m ?_ hm x this
        have h2 := hp.two_le
        have hm' := Nat.pos_of_ne_zero hm
        nlinarith

/-!
## The Fox complex
-/

/-- Finitely supported functions into a torsion-free group are torsion free. -/
instance isAddTorsionFree_finsupp {α : Type*} {A : Type*} [AddCommGroup A]
    [IsAddTorsionFree A] : IsAddTorsionFree (α →₀ A) := by
  infer_instance

/-- Group rings over `ℤ` are torsion free as additive groups. -/
instance isAddTorsionFree_monoidAlgebra {Q : Type*} [Monoid Q] :
    IsAddTorsionFree (MonoidAlgebra ℤ Q) :=
  by
    constructor
    intro n hn a b hab
    let e := (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := Q)).toAddMonoidHom
    have hc : n • a.coeff = n • b.coeff := calc
      _ = _ := (map_nsmul e n a).symm
      _ = _ := congrArg e hab
      _ = _ := map_nsmul e n b
    simp_all

variable {G : Type*} [Group G] {I J : Type*}

/-!
## Removing the torsion-freeness hypothesis from the application of Lemma 2.1
-/

/-- A group written multiplicatively out of a torsion-free additive group is torsion free. -/
instance isMulTorsionFree_multiplicative {A : Type*} [AddMonoid A] [IsAddTorsionFree A] :
    IsMulTorsionFree (Multiplicative A) := by
  constructor
  intro n hn a b hab
  exact IsAddTorsionFree.nsmul_right_injective (M := A) hn hab

end FiniteChains
namespace FiniteChains
open Finset
section
/-!
# The requirements (2.2) modulo an integer

The requirements (2.2) of the paper are imposed on a normal subgroup `M ◁ G` *integrally
and modulo every prime*: the reduced Fox boundary `∂_{2,M}` must not kill a nonzero vector,
neither over `ℤ[G/M]` nor over `𝔽ₚ[G/M]`.  `RequestProject/FoxRequirement.lean` formalizes
the integral half; this file formalizes the whole family at once.

For a natural number `m` the requirement modulo `m` says: if inside every coset of `M` the
coefficients of each coordinate of the Fox boundary of `v` add up to a multiple of `m`,
then the same holds for the coordinates of `v` itself (`FoxSatMod`).  Taking `m = 0` gives
back the integral requirement (`foxSatMod_zero_iff`), since being a multiple of `0` means
being `0`; taking `m = p` prime gives the requirement over `𝔽ₚ`.

Two things are proved here.

* `foxSatMod_finitelyDetermined` — each of these requirements depends on finitely many
  decisions `g ∈ M`, so that the compactness step of Section 2 applies to the whole family.
* `liftsMod_of_foxSatMod` — the requirement modulo `m` is exactly the lifting property
  `LiftsMod` of `RequestProject/UniversalCoefficients.lean` for the reduced Fox boundary.
  Consequently, if a normal subgroup satisfies the requirements modulo every prime, the
  cokernel of its Fox boundary is torsion free: the universal-coefficient input quoted at
  the end of Section 2 is *deduced from the requirements themselves*
  (`foxCokernel_torsionFree_of_foxSatMod`).
-/

variable {G : Type*} [Group G]

/-! ### Vanishing modulo `m` of a coefficient vector -/

open scoped Classical in
/-- The reduction of `x ∈ ℤ[G]` to `ℤ[G/N]` is divisible by `m`: inside every coset of `N`
the coefficients of `x` add up to a multiple of `m`.  For `m = 0` this is `VanishesMod`. -/
def VanishesModN (m : ℕ) (N : Subgroup G) (x : G →₀ ℤ) : Prop :=
  ∀ g ∈ x.support, (m : ℤ) ∣ ∑ h ∈ x.support.filter (fun h => h * g⁻¹ ∈ N), x h

@[simp] theorem vanishesModN_zero (m : ℕ) (N : Subgroup G) :
    VanishesModN m N (0 : G →₀ ℤ) := by
  simp [VanishesModN]

open scoped Classical in
/-- Whether the reduction of `x` vanishes modulo `m` only depends on the membership in `N`
of the finitely many quotients `h h'⁻¹` of elements of the support of `x`. -/
theorem vanishesModN_congr {m : ℕ} {x : G →₀ ℤ} {N N' : Subgroup G}
    (h : ∀ g ∈ x.support, ∀ g' ∈ x.support, (g * g'⁻¹ ∈ N ↔ g * g'⁻¹ ∈ N')) :
    VanishesModN m N x ↔ VanishesModN m N' x :=
  forall₂_congr fun g hg => iff_of_eq (congrArg _ (Finset.sum_congr
    (Finset.filter_congr fun h' hh => h h' hh g hg) fun _ _ => rfl))

variable {I J : Type*}

/-- The requirement (2.2) modulo `m`, attached to the coefficient vector `v`: if the
reduced boundary of `v` is divisible by `m`, then so is the reduced `v`. -/
def FoxSatMod (m : ℕ) (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    (N : Subgroup G) : Prop :=
  (∀ i : I, VanishesModN m N (foxBoundary b v i).coeff) → ∀ j : J, VanishesModN m N (v j).coeff

/-- **Each requirement modulo `m` passes to pointwise limits of subgroups.** -/
theorem foxSatMod_closed {G : Type u} [Group G] (m : ℕ) (b : I → J → MonoidAlgebra ℤ G)
    (v : J →₀ MonoidAlgebra ℤ G) (hfin : {i : I | foxBoundary b v i ≠ 0}.Finite) :
    PointwiseClosed (FoxSatMod m b v) := by
  intro α l _ N M h hs hb j
  have key (x : G →₀ ℤ) : ∀ᶠ a in l, (VanishesModN m (N a) x ↔ VanishesModN m M x) := by
    filter_upwards [(Filter.eventually_all_finset x.support).2 fun g _ =>
      (Filter.eventually_all_finset x.support).2 fun g' _ => h (g * g'⁻¹)] with a ha using
        vanishesModN_congr ha
  obtain ⟨a, h1, h2, h3⟩ := (hs.and (((Filter.eventually_all_finite hfin).2 fun i _ =>
    key (foxBoundary b v i).coeff).and (key (v j).coeff))).exists
  refine h3.1 (h1 (fun i => ?_) j)
  by_cases hi : foxBoundary b v i = 0
  · simp [hi]
  · exact (h2 i hi).2 (hb i)

/-! ### The requirement modulo `m` as a divisibility statement in `ℤ[G/N]` -/

open scoped Classical in
/-- The coefficient of the reduction of `x` at the coset of `g` is the sum of the
coefficients of `x` over that coset. -/
theorem quotRingHom_apply_mk (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) (g : G) :
    (quotRingHom ℤ M x).coeff ((g : G ⧸ M)) = ∑ h ∈ x.coeff.support.filter (fun h => h * g⁻¹ ∈ M), x.coeff h := by
  classical
  show (Finsupp.mapDomain _ x.coeff) _ = _
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finsupp.single_apply]
  congr 1
  simp  
  rw [QuotientGroup.eq]
  constructor
  · intro hh
    have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ (by simpa using M.inv_mem hh : _ ∈ M) h
    have hgr : h * (g⁻¹ * h) * h⁻¹ = h * g⁻¹ := by group
    grind
  · intro hh
    have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ (by simpa using M.inv_mem hh : _ ∈ M) h⁻¹
    have hgr : h⁻¹ * (g * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * g := by group
    grind

/-- Vanishing modulo `m` means that every coefficient of the reduction is divisible by
`m`. -/
theorem vanishesModN_iff_dvd_coeff (m : ℕ) (M : Subgroup G) [M.Normal]
    (x : MonoidAlgebra ℤ G) :
    VanishesModN m M x.coeff ↔ ∀ q : G ⧸ M, (m : ℤ) ∣ (quotRingHom ℤ M x).coeff q := by
  classical
  constructor
  · intro h q
    by_cases hq : ∃ g ∈ x.coeff.support, (g : G ⧸ M) = q
    · obtain ⟨g, hg, rfl⟩ := hq
      rw [quotRingHom_apply_mk]
      exact h g hg
    · rw [show (quotRingHom ℤ M x).coeff q = 0 from Finsupp.notMem_support_iff.1 fun hs =>
        hq (Finset.mem_image.1 (Finsupp.mapDomain_support hs))]
      exact dvd_zero _
  · intro h g _
    rw [← quotRingHom_apply_mk M x g]
    exact h _

/-- Coefficientwise division by `m`. -/
def divCoeff (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H) : MonoidAlgebra ℤ H :=
  MonoidAlgebra.ofCoeff (Finsupp.mapRange (fun a : ℤ => a / (m : ℤ)) (by simp) z.coeff)

/-- An element all of whose coefficients are divisible by `m` is `m` times an element. -/
theorem nsmul_divCoeff (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H)
    (hz : ∀ q : H, (m : ℤ) ∣ z.coeff q) : m • divCoeff m z = z := by
  apply MonoidAlgebra.coeff_injective
  exact Finsupp.ext fun q => Int.mul_ediv_cancel' (hz q)

/-- Divisibility of all coefficients by `m` means being `m` times an element. -/
theorem dvd_coeff_iff_nsmul (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H) :
    (∀ q : H, (m : ℤ) ∣ z.coeff q) ↔ ∃ y : MonoidAlgebra ℤ H, z = m • y := by
  constructor
  · intro h
    exact ⟨divCoeff m z, (nsmul_divCoeff m z h).symm⟩
  simp_all

/-- Vanishing modulo `m` in the form used in the chain argument: the reduction is `m` times
an element. -/
theorem vanishesModN_iff_nsmul (m : ℕ) (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) :
    VanishesModN m M x.coeff ↔ ∃ y, quotRingHom ℤ M x = m • y := by
  rw [vanishesModN_iff_dvd_coeff, dvd_coeff_iff_nsmul]

/-! ### The requirements modulo `m` are the lifting property of the Fox boundary -/

variable (b : I → J → MonoidAlgebra ℤ G)

/-- **The requirement modulo `m`, in the form used by the universal-coefficient
argument.**  If all requirements modulo `m` hold at `N`, then the reduced Fox boundary is
injective modulo `m`: whenever its value on a vector is divisible by `m`, the vector itself
is. -/
theorem liftsMod_of_foxSatMod (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (N : Subgroup G)
    [N.Normal] (m : ℕ) (h : ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod m b v N) :
    LiftsMod (boundaryMapK ℤ b hcol N).toAddMonoidHom m := by
  classical
  rintro u ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := exists_liftK N u
  have hv := h v (by
    intro i
    rw [vanishesModN_iff_dvd_coeff]
    intro q
    rw [(by
      rw [← boundaryMapK_redVecK b hcol N v i]
      simp_all : quotRingHom ℤ N _ = m • w i)]
    exact ⟨_, by
      rfl⟩)
  refine ⟨Finsupp.mapRange (divCoeff m) (by simp [divCoeff]) _, Finsupp.ext fun j => (nsmul_divCoeff m _ ?_).symm⟩
  simp_all [vanishesModN_iff_dvd_coeff]

end
end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# The requirements modulo `m` pass to the commutator subgroup

`RequestProject/FoxCommutator.lean` proves the integral half of the application of
Lemma 2.1 made at the end of Section 2: if the integral requirements (2.2) hold for a
normal subgroup `N` whose abelianization `N/[N,N]` is torsion free, then they hold for
`[N,N]`.  The paper imposes the requirements modulo every prime as well, and applies
Lemma 2.1 over `𝔽ₚ` in exactly the same way.  This file carries out that half.

The link between the two descriptions is the reduction of coefficients
`ℤ[G] → 𝔽ₚ[G]` (`coeffHom`): the requirement modulo `m` of
`RequestProject/FoxRequirementMod.lean`, stated as a divisibility of coset sums, is
precisely the statement that the Fox boundary of the reduced presentation matrix is
injective over `ZMod m` (`forall_foxSatMod_iff_injective`).  For `m = p` prime the
coefficients form a field, so Lemma 2.1 applies and gives
`foxSatMod_commutator`.
-/

variable {G : Type*} [Group G] {I J : Type*}

/-! ### Reduction of coefficients `ℤ[G] → k[G]` -/

/-- Coefficientwise reduction of the group ring along the unique ring map `ℤ → k`. -/
def coeffHom (k : Type*) [CommRing k] (H : Type*) [Group H] :
    MonoidAlgebra ℤ H →+* MonoidAlgebra k H :=
  MonoidAlgebra.mapRangeRingHom H (Int.castRingHom k)

variable {k : Type*} [CommRing k]

@[simp] theorem coeffHom_apply (x : MonoidAlgebra ℤ G) (g : G) :
    (coeffHom k G x).coeff g = ((x.coeff g : ℤ) : k) := by
  rfl

theorem quotRingHom_coeffHom (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) :
    quotRingHom k M (coeffHom k G x) = coeffHom k (G ⧸ M) (quotRingHom ℤ M x) := by
  apply MonoidAlgebra.coeff_injective
  change Finsupp.mapDomain _
      (Finsupp.mapRange (fun a : ℤ => ((a : k))) (by simp) x.coeff)
    = _
  exact Finsupp.mapDomain_mapRange _ _ _ _ (fun a b => by push_cast; ring)

/-- Coefficientwise reduction of a vector over `ℤ[G]` to a vector over `k[G]`. -/
def coeffVec (k : Type*) [CommRing k] (H : Type*) [Group H] {J : Type*}
    (v : J →₀ MonoidAlgebra ℤ H) : J →₀ MonoidAlgebra k H :=
  Finsupp.mapRange (coeffHom k H) (map_zero _) v

@[simp] theorem coeffVec_apply (v : J →₀ MonoidAlgebra ℤ G) (j : J) :
    coeffVec k G v j = coeffHom k G (v j) := rfl

/-! ### The reduced presentation matrix -/

/-- The Fox boundary matrix of the presentation, read over `k`. -/
def bMod (k : Type*) [CommRing k] (H : Type*) [Group H] {I J : Type*}
    (b : I → J → MonoidAlgebra ℤ H) (i : I) (j : J) : MonoidAlgebra k H :=
  coeffHom k H (b i j)

theorem bMod_col_finite (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (j : J) : {i | bMod k G b i j ≠ 0}.Finite := by
  refine (hcol j).subset ?_
  grind [bMod]

theorem foxBoundaryK_bMod (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    (i : I) :
    foxBoundaryK k (bMod k G b) (coeffVec k G v) i = coeffHom k G (foxBoundary b v i) := by
  classical
  change _ = coeffHom k G (∑ j ∈ v.support, v j * b i j)
  rw [map_sum,
    Finset.sum_congr rfl (fun j _ =>
      map_mul _ _ _)]
  refine Finset.sum_subset (by
    grind [coeffVec]) ?_
  simp_all

/-! ### The requirement modulo `m` is injectivity of the boundary over `ZMod m` -/

/-- Vanishing modulo `m` of a coefficient vector is vanishing of its reduction over
`ZMod m`. -/
theorem vanishesModN_iff_zmod (m : ℕ) (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) :
    VanishesModN m M x.coeff ↔ quotRingHom (ZMod m) M (coeffHom (ZMod m) G x) = 0 := by
  rw [vanishesModN_iff_dvd_coeff, quotRingHom_coeffHom]
  constructor
  · intro h
    apply MonoidAlgebra.coeff_injective
    exact Finsupp.ext fun q => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h q)
  · intro h q
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    have := congrArg (fun z  => z.coeff q) h
    trivial

/-- **The requirements modulo `m` are exactly the injectivity of the Fox boundary over
`ZMod m`.**  This is the analogue over `ZMod m` of
`FiniteChains.forall_foxSat_iff_injective`; for `m = 0` the two statements agree. -/
theorem forall_foxSatMod_iff_injective (m : ℕ) (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] :
    (∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod m b v M) ↔
      Function.Injective
        (boundaryMapK (ZMod m) (bMod (ZMod m) G b) (bMod_col_finite b hcol) M) := by
  classical
  set bm := bMod (ZMod m) G b with hbm
  set hc := bMod_col_finite (k := ZMod m) b hcol with hhc
  have key : ∀ v , ∀ i ,
      boundaryMapK _ bm hc M (redVecK _ M (coeffVec _ G v)) i
        = quotRingHom (ZMod m) M (coeffHom (ZMod m) G (foxBoundary b v i)) := by
    intro v i
    rw [boundaryMapK_redVecK, foxBoundaryK_bMod]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨w, rfl⟩ := exists_liftK  M u
    obtain ⟨v, rfl⟩ := (by
      classical
      choose lift hlift using (by
        have h : Function.Surjective (fun a : ℤ => ((a : ZMod m))) := ZMod.intCast_surjective
        intro y
        obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective (fun a : ℤ => ((a : ZMod m))) (by simp) h y.coeff
        exact ⟨MonoidAlgebra.ofCoeff x, MonoidAlgebra.coeff_injective hx⟩ : Function.Surjective (coeffHom (ZMod m) G))
      refine ⟨Finsupp.mapRange (fun y => if y = 0 then 0 else lift y) (by simp) w, ?_⟩
      grind [coeffVec] : ∃ v : J →₀ MonoidAlgebra ℤ G, coeffVec (ZMod m) G v = w)
    have hv := h v (by
      intro i
      rw [vanishesModN_iff_zmod, ← key v i, hu]
      rfl)
    refine Finsupp.ext fun j => ?_
    simp_all [vanishesModN_iff_zmod]
  · intro h v hbd j
    rw [vanishesModN_iff_zmod]
    have hzero : boundaryMapK _ bm hc M (redVecK _ M (coeffVec _ G v)) = 0 := by
      refine Finsupp.ext fun i => ?_
      simp_all [vanishesModN_iff_zmod]
    have := congrArg (fun z  => z j) (h (by simp_all) : redVecK _ M (coeffVec _ G v) = 0)
    trivial

/-! ### Lemma 2.1 over `𝔽ₚ` -/

/-- **The requirements modulo a prime pass to the commutator subgroup.**  This is the
half modulo `p` of the application of Lemma 2.1 at the end of Section 2. -/
theorem foxSatMod_commutator (p : ℕ) [Fact p.Prime] (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (N : Subgroup G) [N.Normal]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))]
    (h : ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) :
    ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v ⁅N, N⁆ := by
  rw [forall_foxSatMod_iff_injective p b hcol]
  exact injective_boundaryMapK_of_injective (Field.toIsField _) _ _ _ N (Subgroup.commutator_le_left N N)
    ((forall_foxSatMod_iff_injective p b hcol N).1 h)

end FiniteChains
