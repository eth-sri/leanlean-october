module

public import RequestProject.Substitution

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w x
open scoped Classical

namespace FiniteChains

section

open MonoidAlgebra

section

attribute [local instance 0] Classical.propDecidable
variable {G : Type*} [Group G] (H : Subgroup G)

/-- The inclusion `ℤ[H] → ℤ[G]` of group rings. -/
def subRingHom :=
  MonoidAlgebra.mapDomainRingHom ℤ H.subtype

@[simp] theorem subRingHom_single h m :
    subRingHom H (single h m) = single (h : G) m :=
  MonoidAlgebra.mapDomain_single

/-- Restriction of a group-ring element to the subgroup: the coefficients on `H`. -/
def restrictH :=
  (MonoidAlgebra.coeffAddEquiv (M := H)).symm.toAddMonoidHom.comp
    ((Finsupp.comapDomain.addMonoidHom
      Subtype.coe_injective).comp (MonoidAlgebra.coeffAddEquiv (R := ℤ)).toAddMonoidHom)

theorem restrictH_apply x h :
    (restrictH H x).coeff h = x.coeff h := rfl

/-- The `g`-slice of a group-ring element: its coefficients on the left coset `gH`,
translated back to `H`. -/
def slice g :=
  (restrictH H).comp (AddMonoidHom.mulLeft (single g⁻¹ 1))

theorem slice_apply g x h :
    (slice H g x).coeff h = x.coeff (g * h) := by
  show (restrictH H (single g⁻¹ (1 : ℤ) * x)).coeff h = _
  simp [restrictH_apply]

theorem restrictH_single p m :
    restrictH H (single p m) = if hp : p ∈ H then single ⟨p, hp⟩ m else 0 := by
  by_cases hp : p ∈ H
  · rw [dif_pos hp]
    ext h
    simp only [restrictH_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hh : ⟨p, hp⟩ = h
    · subst hh; simp
    · rw [if_neg hh, if_neg fun hc : p = (h : G) => hh (Subtype.ext hc)]
  · rw [dif_neg hp]
    ext h
    simp only [restrictH_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
               MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    have : (h : G) ≠ p := fun hc => hp (hc ▸ h.2)
    simp [this, Ne.symm]

/-- **The slice is right `ℤ[H]`-linear.**  Multiplying on the right by an element of the
subgroup ring does not mix the cosets. -/
theorem slice_mul g x y :
    slice H g (x * subRingHom H y) = slice H g x * y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]
  | single a m =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
      | single b n =>
          have hslice : ∀ (p : G) (c : ℤ),
              slice H g (single p c) = if hp : g⁻¹ * p ∈ H then single ⟨g⁻¹ * p, hp⟩ c else 0 := by
            intro p c
            show restrictH H (single g⁻¹ (1 : ℤ) * single p c) = _
            rw [MonoidAlgebra.single_mul_single, one_mul, restrictH_single]
          rw [subRingHom_single, MonoidAlgebra.single_mul_single, hslice, hslice]
          by_cases hp : g⁻¹ * a ∈ H
          · have hp' : g⁻¹ * (a * b) ∈ H := by
              have : g⁻¹ * (a * b) = (g⁻¹ * a) * b := by group
              rw [this]
              exact H.mul_mem hp b.2
            rw [dif_pos hp, dif_pos hp', MonoidAlgebra.single_mul_single]
            congr 1
            exact Subtype.ext (by simp [mul_assoc])
          · have hp' : ¬ g⁻¹ * (a * (b : G)) ∈ H := by
              intro hc
              apply hp
              have : g⁻¹ * a = (g⁻¹ * (a * (b : G))) * (b : G)⁻¹ := by group
              rw [this]
              exact H.mul_mem hc (H.inv_mem b.2)
            rw [dif_neg hp, dif_neg hp', zero_mul]

/-- The coset piece of `x` at `g`, written as `g` times an element of the subgroup ring. -/
theorem cosetPiece_apply g x p :
    (single g 1 * subRingHom H (slice H g x)).coeff p
      = if (QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk g then x.coeff p else 0 := by
  rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
  by_cases hp : g⁻¹ * p ∈ H
  · have hq :=
      QuotientGroup.eq.2 (by simpa using H.inv_mem hp)
    rw [if_pos hq]
    have : (subRingHom H (slice H g x)).coeff (g⁻¹ * p) = (slice H g x).coeff ⟨g⁻¹ * p, hp⟩ := by
      show Finsupp.mapDomain H.subtype (slice H g x).coeff ((⟨g⁻¹ * p, hp⟩ : H)) = _
      exact Finsupp.mapDomain_apply_of_injective Subtype.coe_injective ..
    rw [this, slice_apply]
    congr 1
    group
  · have hq : ¬ ((QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk g) := fun hc => hp (by simpa using H.inv_mem ((QuotientGroup.eq).1 hc))
    rw [if_neg hq]
    have hnot : ∀ h : H, h ≠ g⁻¹ * p := fun h hc => hp (hc ▸ h.2)
    show Finsupp.mapDomain H.subtype (slice H g x).coeff (g⁻¹ * p) = 0
    exact Finsupp.mapDomain_notin_range _ _ (by rintro ⟨h, hh⟩; exact hnot h hh)

/-- **Coset decomposition.**  Every element of `ℤ[G]` is the sum, over the finitely many
cosets meeting its support, of `g` times an element of `ℤ[H]`. -/
theorem sum_cosetPieces (x : MonoidAlgebra ℤ G) :
    ∑ C ∈ (x.coeff.support.image fun p => (QuotientGroup.mk p : G ⧸ H)),
      single (Quotient.out C) 1 * subRingHom H (slice H (Quotient.out C) x) = x := by
  ext p
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ C ∈ x.coeff.support.image fun q => QuotientGroup.mk q,
      (single (Quotient.out C) 1 * subRingHom H (slice H (Quotient.out C) x)).coeff p
        = if (QuotientGroup.mk p : G ⧸ H) = C then x.coeff p else 0 := by
    intro C _
    rw [cosetPiece_apply]
    congr 1
    simp [Quotient.out_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hp : p ∈ x.coeff.support
  · rw [if_pos (Finset.mem_image_of_mem _ hp)]
  · rw [Finsupp.notMem_support_iff.1 hp]
    simp

/-- The coset decomposition over any finite set of cosets containing those that meet the
support. -/
theorem sum_cosetPieces_of_subset (x : MonoidAlgebra ℤ G) S
    (hS : x.coeff.support.image (fun p => (QuotientGroup.mk p : G ⧸ H)) ⊆ S) :
    ∑ C ∈ S, single (Quotient.out C) 1 * subRingHom H (slice H (Quotient.out C) x) = x := by
  have hvanish : ∀ C ∈ S, C ∉ x.coeff.support.image (fun p => QuotientGroup.mk p) →
      single (Quotient.out C) 1 * subRingHom H (slice H (Quotient.out C) x) = 0 := by
    intro C _ hC
    ext p
    simp only [MonoidAlgebra.coeff_zero]
    rw [cosetPiece_apply]
    by_cases hq : (QuotientGroup.mk p : G ⧸ H) = QuotientGroup.mk (Quotient.out C)
    · rw [if_pos hq]
      by_contra hne
      refine hC (Finset.mem_image.2 ⟨p, Finsupp.mem_support_iff.2 hne, ?_⟩)
      simpa using hq
    · rw [if_neg hq]
      simp
  rw [← Finset.sum_subset hS hvanish]
  exact sum_cosetPieces H x

variable {J : Type*} [Fintype J] {ι : Type*}

/-- The set of cycles of a matrix with entries in the subgroup ring, pushed into `ℤ[G]`. -/
def subgroupCycles (A : ι → J → MonoidAlgebra ℤ H) :=
  {w | ∃ y : J → MonoidAlgebra ℤ H, (∀ i, ∑ j, y j * A i j = 0) ∧
        w = fun j => subRingHom H (y j)}

/-- **Base change of the module of Fox cycles.**  If the Fox matrix has its entries in the
group ring of a subgroup `H ≤ G`, then every cycle over `ℤ[G]` is a `ℤ[G]`-linear
combination of (the images of) cycles over `ℤ[H]`.  This is the generation statement used in
Lemma 3.9 and Proposition 3.11: the second homotopy group of the enlarged complex is
generated over the enlarged group ring by the image of the old one. -/
theorem cycle_mem_span_subgroup_cycles (A : ι → J → MonoidAlgebra ℤ H)
    v (hv : ∀ i, ∑ j, v j * subRingHom H (A i j) = 0) :
    v ∈ Submodule.span (MonoidAlgebra ℤ G) (subgroupCycles H A) := by
  -- the slices of a cycle are cycles over `ℤ[H]`
  have hslice : ∀ g : G, ∀ i, ∑ j, slice H g (v j) * A i j = 0 := by
    intro g i
    have h := congrArg (slice H g) (hv i)
    rw [map_sum, map_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => (slice_mul H g (v j) (A i j)).symm
  -- the finite set of cosets meeting the support of the cycle
  set S : Finset (G ⧸ H) :=
    Finset.univ.biUnion fun j => (v j).coeff.support.image
      fun p => QuotientGroup.mk p with hS
  have hdecomp : v = ∑ C ∈ S, fun j =>
      single (Quotient.out C) 1 * subRingHom H (slice H (Quotient.out C) (v j)) := by
    funext j
    simp only [Finset.sum_apply]
    refine (sum_cosetPieces_of_subset H (v j) S ?_).symm
    exact Finset.subset_biUnion_of_mem
      (fun j => (v j).coeff.support.image fun p => QuotientGroup.mk p)
      (Finset.mem_univ j)
  rw [hdecomp]
  refine Submodule.sum_mem _ fun C _ => ?_
  have hmem : (fun j => subRingHom H (slice H (Quotient.out C) (v j))) ∈ subgroupCycles H A :=
    ⟨fun j => slice H (Quotient.out C) (v j), hslice (Quotient.out C), rfl⟩
  have := Submodule.smul_mem (Submodule.span (MonoidAlgebra ℤ G) (subgroupCycles H A))
    (single (Quotient.out C) 1) (Submodule.subset_span hmem)
  exact this

end

section
variable {G : Type*} [Group G] (H : Subgroup G) {J α ι : Type*}

/-! Exactness after extending a subgroup ring, with finite support in every cell index. -/

/-- Extend the coefficients of each matrix column from the subgroup ring. -/
def fsExtendedBoundary (A : J → α →₀ MonoidAlgebra ℤ H) :
    (J →₀ MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] (α →₀ MonoidAlgebra ℤ G) :=
  Finsupp.linearCombination _ fun j => (A j).mapRange (subRingHom H) (map_zero _)

/-- Taking a coset slice commutes with a boundary whose entries lie in the subgroup ring. -/
theorem fs_slice_extendedBoundary (A : J → α →₀ MonoidAlgebra ℤ H)
    g c :
    (fsExtendedBoundary H A c).mapRange (slice H g) (map_zero _) =
      Finsupp.linearCombination (MonoidAlgebra ℤ H) A
        (c.mapRange (slice H g) (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp_all [map_add, Finsupp.mapRange_add]
  | single j x =>
    simp only [fsExtendedBoundary, Finsupp.linearCombination_single, Finsupp.mapRange_single]
    apply Finsupp.ext
    intro i
    exact slice_mul H g x (A j i)

/-- A finite-support vector has only finitely many occupied subgroup cosets. -/
def fsCosetSupport (c : J →₀ MonoidAlgebra ℤ G) : Finset (G ⧸ H) := c.support.biUnion fun j =>
    (c j).coeff.support.image (fun g => QuotientGroup.mk g)

/-- Reassemble the finitely many coset slices of a chain. -/
theorem fs_sum_cosetSlices (c : J →₀ MonoidAlgebra ℤ G) :
    (∑ C ∈ fsCosetSupport H c,
      (single (Quotient.out C) (1 : ℤ)) •
        (c.mapRange (slice H (Quotient.out C)) (map_zero _)).mapRange
          (subRingHom H) (map_zero _)) = c := by
  apply Finsupp.ext
  intro j
  rw [Finsupp.finset_sum_apply]
  change (∑ C ∈ fsCosetSupport H c, single (Quotient.out C) 1 *
    subRingHom H (slice H (Quotient.out C) (c j))) = c j
  apply sum_cosetPieces_of_subset
  by_cases hj : j ∈ c.support
  · exact Finset.subset_biUnion_of_mem
      (fun j => (c j).coeff.support.image fun g => QuotientGroup.mk g) hj
  · simp_all

/-- Every cycle over the larger group ring is generated by cycles over the subgroup ring,
without a finite-cell restriction. -/
theorem fs_cycle_mem_span_subgroup_cycles
    (A : J → α →₀ MonoidAlgebra ℤ H) c
    (hc : fsExtendedBoundary H A c = 0) :
    c ∈ Submodule.span (MonoidAlgebra ℤ G)
      {v : J →₀ MonoidAlgebra ℤ G | ∃ w : J →₀ MonoidAlgebra ℤ H,
        Finsupp.linearCombination (MonoidAlgebra ℤ H) A w = 0 ∧
        v = w.mapRange (subRingHom H) (map_zero _)} := by
  rw [← fs_sum_cosetSlices H c]
  apply Submodule.sum_mem
  intro C hC
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨c.mapRange (slice H (Quotient.out C)) (map_zero _), ?_, rfl⟩
  rw [← fs_slice_extendedBoundary, hc, Finsupp.mapRange_zero]

end

/-! ### Principal matrix kernels under an injective group-ring extension -/

variable {H : Type u} {G : Type v} [Group H] [Group G] {J : Type w} [Fintype J] {I : Type x} in
/-- Principal generation of matrix cycles survives an injective group-ring extension.
Only the column type is finite.  Multiplication is in the indicated order,
so this applies to noncommutative group rings. -/
theorem principal_cycles_baseChange (f : H →* G) (hf : Function.Injective f)
    (A : I → J → MonoidAlgebra ℤ H) (c : J → MonoidAlgebra ℤ H)
    (hgen : ∀ y : J → MonoidAlgebra ℤ H,
      (∀ i, ∑ j, y j * A i j = 0) →
        ∃ r : MonoidAlgebra ℤ H, ∀ j, y j = r * c j)
    (v : J → MonoidAlgebra ℤ G)
    (hv : ∀ i, ∑ j, v j * MonoidAlgebra.mapDomainRingHom ℤ f (A i j) = 0) :
    ∃ r : MonoidAlgebra ℤ G,
      ∀ j, v j = r * MonoidAlgebra.mapDomainRingHom ℤ f (c j) := by
  let e := MonoidHom.ofInjective hf
  let er :=
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let eri :=
    MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  have hinc z :
      subRingHom f.range (er z) = MonoidAlgebra.mapDomainRingHom ℤ f z := by
    show MonoidAlgebra.mapDomain f.range.subtype (MonoidAlgebra.mapDomain e.toMonoidHom z) =
      MonoidAlgebra.mapDomain f z
    rw [← MonoidAlgebra.mapDomain_comp]
    rfl
  have her_inj : Function.Injective er := MonoidAlgebra.mapDomain_injective e.injective
  have her_eri z : er (eri z) = z := by
    show MonoidAlgebra.mapDomain e.toMonoidHom
      (MonoidAlgebra.mapDomain e.symm.toMonoidHom z) = z
    rw [← MonoidAlgebra.mapDomain_comp]
    have he : e.toMonoidHom ∘
        e.symm.toMonoidHom = id := by
      funext g
      exact e.apply_symm_apply g
    rw [he, MonoidAlgebra.mapDomain_id]
  let Ar := fun i j => er (A i j)
  have hvr : ∀ i, ∑ j, v j * subRingHom f.range (Ar i j) = 0 := by
    intro i
    simpa only [Ar, hinc] using hv i
  have hspan := cycle_mem_span_subgroup_cycles f.range Ar v hvr
  refine Submodule.span_induction
    ?_ ?_ ?_ ?_ hspan
  · rintro z ⟨y, hy, rfl⟩
    have hy' : ∀ i, ∑ j, eri (y j) * A i j = 0 := by
      intro i
      apply her_inj
      rw [map_sum, map_zero]
      rw [← hy]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, her_eri]
    obtain ⟨r, hr⟩ := hgen (fun j => eri (y j)) hy'
    refine ⟨MonoidAlgebra.mapDomainRingHom ℤ f r, fun j => ?_⟩
    calc
      subRingHom f.range (y j) = MonoidAlgebra.mapDomainRingHom ℤ f (eri (y j)) := by
        rw [← hinc, her_eri]
      _ = MonoidAlgebra.mapDomainRingHom ℤ f (r * c j) :=
        congrArg (MonoidAlgebra.mapDomainRingHom ℤ f) (hr j)
      _ = MonoidAlgebra.mapDomainRingHom ℤ f r *
          MonoidAlgebra.mapDomainRingHom ℤ f (c j) := map_mul ..
  · refine ⟨0, fun j => ?_⟩
    simp
  · rintro a b _ _ ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r + s, fun j => ?_⟩
    change a j + b j = (r + s) * MonoidAlgebra.mapDomainRingHom ℤ f (c j)
    rw [hr, hs, add_mul]
  · rintro a z _ ⟨r, hr⟩
    refine ⟨a * r, fun j => ?_⟩
    change a * z j = (a * r) * MonoidAlgebra.mapDomainRingHom ℤ f (c j)
    rw [hr, mul_assoc]

/-! ### Adding one generator and one relator: no new elements of `π₂` -/

variable {k G : Type*} [Ring k] [Group G] in
/-- **`1 - t` is right-regular when `t` has infinite order.**  If `x (1 - t) = 0` then `x` is
invariant under right translation by `t`, so its support is a union of infinite `t`-orbits,
hence empty.  This is the algebraic form of the paper's remark that the associated elements
of the HNN extension have infinite order. -/
theorem mul_one_sub_single_eq_zero {t : G} (ht : ¬ IsOfFinOrder t)
    (x : MonoidAlgebra k G) (hx : x * (1 - single t 1) = 0) : x = 0 := by
  have hstep : ∀ h : G, x.coeff h = x.coeff (h * t⁻¹) := by
    intro h
    have hxt := (sub_eq_zero.mp (by simpa [mul_sub] using hx)).symm
    have h2 := DFunLike.congr_fun (congrArg (fun f : MonoidAlgebra k G => f.coeff) hxt) h
    simpa [MonoidAlgebra.mul_single_apply] using h2.symm
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, x.coeff g ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hne (MonoidAlgebra.coeff_injective (Finsupp.ext hall))
  have key : ∀ n : ℕ, x.coeff (g * (t ^ n)⁻¹) ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ m ih =>
        have hrw : g * (t ^ (m + 1))⁻¹ = g * (t ^ m)⁻¹ * t⁻¹ := by group
        rw [hrw, ← hstep]
        exact ih
  have hsub : Set.range (fun n : ℕ => g * (t ^ n)⁻¹) ⊆ x.coeff.support := by
    rintro _ ⟨n, rfl⟩
    exact Finsupp.mem_support_iff.mpr (key n)
  have hinj : Function.Injective fun n : ℕ => g * (t ^ n)⁻¹ := by
    intro a b hab
    simp only [mul_right_inj, inv_inj] at hab
    exact injective_pow_iff_not_isOfFinOrder.mpr ht hab
  exact (Set.infinite_range_of_injective hinj) (Set.Finite.subset x.coeff.support.finite_toSet hsub)

end

/-! ### The HNN input of Section 3.4 (rule 1) -/

/-- Infinite order is detected by any monoid homomorphism. -/
theorem not_isOfFinOrder_of_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) {x : M}
    (h : ¬ IsOfFinOrder (f x)) : ¬ IsOfFinOrder x := by
  intro hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  exact h (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← map_pow, hxn, map_one]⟩)

/-- A generator of `ℤ` has infinite order. -/
theorem not_isOfFinOrder_ofAdd_one : ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  simp [isOfFinOrder_iff_pow_eq_one]

section
variable {G : Type*} [Group G]

/-- The retraction of `G * ℤ` onto `ℤ` that kills `G`. -/
def killBase : Monoid.Coprod G (Multiplicative ℤ) →* Multiplicative ℤ :=
  Monoid.Coprod.lift 1 (MonoidHom.id _)

@[simp] theorem killBase_inl g :
    killBase (Monoid.Coprod.inl g : Monoid.Coprod G (Multiplicative ℤ)) = 1 := by
  simp [killBase]

@[simp] theorem killBase_inr n :
    killBase (Monoid.Coprod.inr n : Monoid.Coprod G (Multiplicative ℤ)) = n := by
  simp [killBase]

/-- The adjoined free generator `b` of `G * ℤ`. -/
def freeGen : Monoid.Coprod G (Multiplicative ℤ) :=
  Monoid.Coprod.inr (Multiplicative.ofAdd 1)

/-- **`b` has infinite order in `G * ℤ`.** -/
theorem not_isOfFinOrder_freeGen : ¬ IsOfFinOrder (freeGen (G := G)) := by
  refine not_isOfFinOrder_of_map killBase ?_
  exact not_isOfFinOrder_ofAdd_one

/-- **`z·b` has infinite order in `G * ℤ`**, for every `z` in the old group: kill the old
group, and what is left is a generator of `ℤ`. -/
theorem not_isOfFinOrder_mul_freeGen z :
    ¬ IsOfFinOrder (Monoid.Coprod.inl z * freeGen : Monoid.Coprod G (Multiplicative ℤ)) := by
  refine not_isOfFinOrder_of_map killBase ?_
  exact not_isOfFinOrder_ofAdd_one

/-- An element of infinite order generates an infinite cyclic subgroup. -/
def zpowersEquivInt {x : G} (hx : ¬ IsOfFinOrder x) :
    Multiplicative ℤ ≃* Subgroup.zpowers x := by
  refine MulEquiv.ofBijective ((zpowersHom G x).codRestrict (Subgroup.zpowers x)
    fun n => Subgroup.zpow_mem_zpowers x _) ⟨?_, ?_⟩
  · intro a b hab
    have hval :=
      congrArg Subtype.val hab
    exact Multiplicative.toAdd.injective (injective_zpow_iff_not_isOfFinOrder.2 hx hval)
  · rintro ⟨g, n, rfl⟩ <;> simp_all

/-- Two infinite cyclic subgroups are isomorphic. -/
def zpowersEquivZpowers {x y : G} (hx : ¬ IsOfFinOrder x) (hy : ¬ IsOfFinOrder y) :=
  (zpowersEquivInt hx).symm.trans (zpowersEquivInt hy)

/-- The form in which the paper uses it: an HNN extension identifying two infinite cyclic
subgroups contains the old group. -/
theorem hnn_infiniteCyclic_of_injective {x y : G} hx
    hy :
    Function.Injective (HNNExtension.of :
      G →* HNNExtension G (Subgroup.zpowers x) (Subgroup.zpowers y)
        (zpowersEquivZpowers hx hy)) :=
  HNNExtension.of_injective _

/-- **Rule 1 of Section 3.4.**  Adjoin a free generator `b` to `G`, and then a stable letter
conjugating `b` to `z·b`.  The associated subgroups are infinite cyclic, and the old group
`G` still embeds in the result. -/
theorem rule_one_embedding z :
    Function.Injective
      ((HNNExtension.of : Monoid.Coprod G (Multiplicative ℤ) →*
          HNNExtension (Monoid.Coprod G (Multiplicative ℤ))
            (Subgroup.zpowers (freeGen (G := G)))
            (Subgroup.zpowers (Monoid.Coprod.inl z * freeGen))
            (zpowersEquivZpowers not_isOfFinOrder_freeGen
              (not_isOfFinOrder_mul_freeGen z))).comp
        Monoid.Coprod.inl) := (hnn_infiniteCyclic_of_injective ..).comp Monoid.Coprod.inl_injective

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {I J : Type*}

/-! ### The group computation of Lemma 3.1 -/
/-- The commutator `U i = ⁅a i, b i⁆` of the `i`-th added pair of generators. -/

def pairComm (a b : I → G) i := ⁅a i, b i⁆

/-- The cross-commutator relations of `Y_D`: generators with different indices commute. -/
def CrossCommuting (a b : I → G) :=
  ∀ i k : I, i ≠ k →
    Commute (a i) (a k) ∧ Commute (a i) (b k) ∧ Commute (b i) (a k) ∧ Commute (b i) (b k)

/-- The cross-commutators make the elements `U_i` commute. -/
theorem commute_pairComm (a b : I → G) (hab : CrossCommuting a b) i k :
    Commute (pairComm a b i) (pairComm a b k) := by
  by_cases hik : i = k
  · simp_all
  · obtain ⟨haa, hab', hba, hbb⟩ := hab i k hik
    have ha :=
      ((haa.mul_right hab').mul_right haa.inv_right).mul_right hab'.inv_right
    have hb :=
      ((hba.mul_right hbb).mul_right hba.inv_right).mul_right hbb.inv_right
    exact ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left

end

section

open MonoidAlgebra
open scoped commutatorElement IsMulCommutative
variable {I J : Type u}

/-! ### The initial Cockcroft pair `D ⊂ Y_D` of Lemma 3.1 -/

/-- The generators of `Y_D`: the generators `x_i` of `D` (`Sum.inl i`) and the two added
generators `a_i = y_{i,false}`, `b_i = y_{i,true}` (`Sum.inr (i, s)`). -/
abbrev GenY I := I ⊕ (I × Bool)

/-- The index set of the cross-commutators `[y_{i,s}, y_{k,t}]`, one for each pair `i < k`
and each pair of signs. -/
abbrev CrossY I [LinearOrder I] := {p : I × I // p.1 < p.2} × Bool × Bool

/-- The two-cells of `Y_D`: the relators `r_j` of `D`, the new relators `x_i[a_i,b_i]⁻¹`,
and the cross-commutators. -/
abbrev CellY (I J : Type u) [LinearOrder I] := J ⊕ (I ⊕ CrossY I)

/-- The generator `x_i` of `Y_D`. -/
def xGen (i : I) : FreeGroup (GenY I) := FreeGroup.of (Sum.inl i)

/-- The generator `a_i` (`s = false`) or `b_i` (`s = true`) of `Y_D`. -/
def yGen (i : I) (s : Bool) : FreeGroup (GenY I) := FreeGroup.of (Sum.inr (i, s))

variable [LinearOrder I]

/-- The relators of `Y_D`. -/
def relY (r : J → FreeGroup I) : CellY I J → FreeGroup (GenY I)
  | Sum.inl j => FreeGroup.map Sum.inl (r j)
  | Sum.inr (Sum.inl i) => xGen i * ⁅yGen i false, yGen i true⁆⁻¹
  | Sum.inr (Sum.inr (⟨p, _⟩, s, t)) => ⁅yGen p.1 s, yGen p.2 t⁆

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (r : J → FreeGroup I)

/-- The fundamental group `G(Y_D)` of the complex `Y_D`. -/
abbrev GroupY := PresGroup (relY r)

/-- The image of `x_i` in `G(Y_D)`. -/
def xEl (i : I) : GroupY r := QuotientGroup.mk (xGen i)

/-- The image of `a_i`, `b_i` in `G(Y_D)`. -/
def yEl (i : I) (s : Bool) : GroupY r := QuotientGroup.mk (yGen i s)

section

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem mk_relY c : (QuotientGroup.mk (relY r c) : GroupY r) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨c, rfl⟩

/-- The cross-commutators: generators with a smaller and a larger index commute. -/
theorem commute_yEl_of_lt {i k : I} (hik : i < k) s t :
    Commute (yEl r i s) (yEl r k t) := by
  have h : (QuotientGroup.mk (relY r (Sum.inr (Sum.inr (⟨(i, k), hik⟩, s, t)))) : GroupY r) = 1 :=
    mk_relY r _
  exact commutatorElement_eq_one_iff_commute.1 h

/-- The cross-commutators: generators with different indices commute in `G(Y_D)`. -/
theorem commute_yEl_of_ne {i k : I} (hik : i ≠ k) s t :
    Commute (yEl r i s) (yEl r k t) := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact commute_yEl_of_lt r h s t
  · exact (commute_yEl_of_lt r h t s).symm

/-- The relator `x_i[a_i,b_i]⁻¹`: in `G(Y_D)` one has `x_i = [a_i, b_i]`. -/
theorem xEl_eq_commutator i : xEl r i = ⁅yEl r i false, yEl r i true⁆ := by
  have h :=
    mk_relY r (Sum.inr (Sum.inl i))
  exact mul_inv_eq_one.1 h

/-- The homomorphism `π₁(D) → G(Y_D)` induced by the inclusion, on the level of free
groups. -/
theorem lift_xEl w :
    FreeGroup.lift (fun i => xEl r i) w = (QuotientGroup.mk (FreeGroup.map Sum.inl w)) := by
  have h : FreeGroup.lift (fun i => xEl r i)
      = ((QuotientGroup.mk' (relSub (relY r))).comp (FreeGroup.map Sum.inl)) := by
    aesop
  simp_all

end

/-- Surjectivity of the exponent-sum matrix of `D` — part of the acyclicity of `D`. -/
def ExpSurjective := Function.Surjective (Finsupp.linearCombination ℤ (expCol r))

variable {r}

section

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **The elimination step of Lemma 3.1.**  If the exponent-sum matrix of `D` is surjective,
then `[a_i, b_i] = 1` in `G(Y_D)`. -/
theorem commutator_yEl_eq_one (hM : ExpSurjective r) i :
    ⁅yEl r i false, yEl r i true⁆ = 1 := by
  have hab : CrossCommuting (fun i => yEl r i false) fun i => yEl r i true := fun i k hik => ⟨commute_yEl_of_ne r hik false false, commute_yEl_of_ne r hik false true,
      commute_yEl_of_ne r hik true false, commute_yEl_of_ne r hik true true⟩
  have hu :=
    fun i k => commute_pairComm _ _ hab i k
  have hlift : FreeGroup.lift (fun i => ⁅yEl r i false, yEl r i true⁆)
      = FreeGroup.lift fun i => xEl r i := by
    refine congrArg _ (funext fun i => ?_)
    exact (xEl_eq_commutator r i).symm
  have hrel : ∀ j, FreeGroup.lift (fun i => ⁅yEl r i false, yEl r i true⁆) (r j) = 1 := by
    intro j
    rw [hlift, lift_xEl]
    exact mk_relY r (Sum.inl j)
  exact eq_one_of_expCol_surjective _ hu r hrel hM i

/-- **The inclusion `D ⊂ Y_D` kills `π₁(D)`**: every generator `x_i` of `D` becomes trivial
in `G(Y_D)`. -/
theorem xEl_eq_one (hM : ExpSurjective r) i : xEl r i = 1 := by
  simp_all [xEl_eq_commutator, commutator_yEl_eq_one]

end

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- **All added generators commute** in `G(Y_D)`. -/
theorem commute_yEl (hM : ExpSurjective r) i k s t :
    Commute (yEl r i s) (yEl r k t) := by
  by_cases hik : i = k
  · subst hik
    have hc := commutatorElement_eq_one_iff_commute.mp (commutator_yEl_eq_one hM i)
    cases s <;> cases t <;>
      first
        | exact Commute.refl _
        | exact hc
        | exact hc.symm
  · exact commute_yEl_of_ne r hik s t

/-! ### The Fox matrix of `Y_D` -/

/-- The image of the group element `y_{i,s}` in the group ring `ℤ[G(Y_D)]`. -/
def yRing i s :=
  MonoidAlgebra.of ℤ (GroupY r) (yEl r i s)

/-- The Fox derivative of a commutator of two free generators. -/
theorem fox_commutator_free {β : Type*} [DecidableEq β] A B g :
    fox g ⁅FreeGroup.of A, FreeGroup.of B⁆
      = (if g = A then (1 : FreeGroupRing β)
            - grp (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹) else 0)
        + (if g = B then grp (FreeGroup.of A)
            - grp ⁅FreeGroup.of A, FreeGroup.of B⁆ else 0) := by
  rcases eq_or_ne A B with rfl | hAB
  · aesop
  · erw [fox_mul, fox_mul, fox_mul, fox_inv, fox_inv, fox_of, fox_of]
    by_cases hA : g = A <;> by_cases hB : g = B <;>
      simp [hA, hB, hAB, hAB.symm, grp_mul, commutatorElement_def] <;> noncomm_ring

/-- The Fox derivative of a commutator of two free generators, read in a quotient in which
the two images commute. -/
theorem proj_fox_commutator {β : Type*} [DecidableEq β] (Nsub : Subgroup (FreeGroup β))
    [Nsub.Normal] A B g
    (hcomm : Commute (QuotientGroup.mk (FreeGroup.of A) : FreeGroup β ⧸ Nsub)
      (QuotientGroup.mk (FreeGroup.of B))) :
    proj Nsub (fox g ⁅FreeGroup.of A, FreeGroup.of B⁆)
      = (if g = A then 1 - qgrp Nsub (FreeGroup.of B) else 0)
        + (if g = B then qgrp Nsub (FreeGroup.of A) - 1 else 0) := by
  have hconj : (QuotientGroup.mk (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹)
      : FreeGroup β ⧸ Nsub) = QuotientGroup.mk (FreeGroup.of B) := by
    show (QuotientGroup.mk' Nsub) (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹)
      = (QuotientGroup.mk' Nsub) (FreeGroup.of B)
    rw [map_mul, map_mul, map_inv]
    simp only [QuotientGroup.mk'_apply]
    rw [hcomm.eq, mul_inv_cancel_right]
  have hcom1 : (QuotientGroup.mk ⁅FreeGroup.of A, FreeGroup.of B⁆ : FreeGroup β ⧸ Nsub) = 1 := by
    show (QuotientGroup.mk' Nsub) ⁅FreeGroup.of A, FreeGroup.of B⁆ = 1
    rw [map_commutatorElement]
    simp only [QuotientGroup.mk'_apply]
    exact commutatorElement_eq_one_iff_commute.2 hcomm
  have hq1 : qgrp Nsub (FreeGroup.of A * FreeGroup.of B * (FreeGroup.of A)⁻¹)
      = qgrp Nsub (FreeGroup.of B) :=
    congrArg (fun q => MonoidAlgebra.single q 1) hconj
  have hq2 : qgrp Nsub ⁅FreeGroup.of A, FreeGroup.of B⁆ = 1 := by
    unfold qgrp
    rw [hcom1]
    rfl
  rw [fox_commutator_free, map_add, apply_ite (proj Nsub), apply_ite (proj Nsub),
    map_zero, map_sub, map_sub, map_one, proj_grp, proj_grp, proj_grp, hq1, hq2]

section

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem yRing_eq_qgrp i s :
    yRing i s
      = qgrp (relSub (relY r)) (FreeGroup.of (Sum.inr (i, s))) := rfl

/-- In `G(Y_D)` the generators `x_k` are trivial, so they are trivial in the group ring. -/
theorem qgrp_xGen (hM : ExpSurjective r) k :
    qgrp (relSub (relY r)) (FreeGroup.of (Sum.inl k)) = 1 := by
  have h : (QuotientGroup.mk (FreeGroup.of (Sum.inl k) : FreeGroup (GenY I)) : GroupY r) = 1 :=
    xEl_eq_one hM k
  unfold qgrp
  rw [h]
  rfl

/-- The commutator `[a_k, b_k]` is trivial in `G(Y_D)`. -/
theorem qgrp_comm_inv (hM : ExpSurjective r) k :
    qgrp (relSub (relY r)) (⁅(FreeGroup.of (Sum.inr (k, false)) : FreeGroup (GenY I)),
      FreeGroup.of (Sum.inr (k, true))⁆⁻¹) = 1 := by
  have h : (QuotientGroup.mk (⁅(FreeGroup.of (Sum.inr (k, false)) : FreeGroup (GenY I)),
      FreeGroup.of (Sum.inr (k, true))⁆⁻¹) : GroupY r) = 1 := by
    show (QuotientGroup.mk' (relSub (relY r)))
      (⁅(FreeGroup.of (Sum.inr (k, false))),
        FreeGroup.of (Sum.inr (k, true))⁆⁻¹) = 1
    rw [map_inv, map_commutatorElement, inv_eq_one]
    exact commutator_yEl_eq_one hM k
  unfold qgrp
  rw [h]
  rfl

end

section

omit [Fintype I] [Fintype J] [DecidableEq J]

/-- The Fox matrix of `Y_D` at a new generator and an old two-cell vanishes. -/
theorem foxMatrix_inr_inl i s j :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inl j) = 0 := by
  show proj (relSub (relY r)) (fox (Sum.inr (i, s)) (FreeGroup.map Sum.inl (r j))) = 0
  rw [fox_map_of_not_mem_range Sum.inl fun k => by simp, map_zero]

/-- The Fox matrix of `Y_D` at a new generator and a cell `x_k[a_k,b_k]⁻¹`. -/
theorem foxMatrix_inr_mid (hM : ExpSurjective r) i k s :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inl k))
      = if k = i then (if s then -(yRing (r := r) i false - 1) else yRing (r := r) i true - 1) else 0 := by
  show proj (relSub (relY r)) (fox (Sum.inr (i, s))
    ((FreeGroup.of (Sum.inl k)) *
      ⁅FreeGroup.of (Sum.inr (k, false)), FreeGroup.of (Sum.inr (k, true))⁆⁻¹)) = _
  have hx : proj (relSub (relY r))
      (fox (Sum.inr (i, s)) (FreeGroup.of (Sum.inl k))) = 0 := by
    simp
  have hcomm := proj_fox_commutator (relSub (relY r)) (Sum.inr (k, false)) (Sum.inr (k, true))
    (Sum.inr (i, s)) (commute_yEl hM k k false true)
  rw [fox_mul, fox_inv, map_add, map_mul, map_neg, map_mul, hx, zero_add, proj_grp,
    qgrp_xGen hM, one_mul, proj_grp, qgrp_comm_inv hM, one_mul, hcomm]
  rw [← yRing_eq_qgrp, ← yRing_eq_qgrp]
  by_cases hik : k = i
  · subst hik
    cases s <;> simp
  · aesop

/-- The Fox matrix of `Y_D` at a new generator and a cross-commutator. -/
theorem foxMatrix_inr_cross (hM : ExpSurjective r) i s c :
    foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inr c))
      = (if (i, s) = (c.1.1.1, c.2.1) then 1 - yRing (r := r) c.1.1.2 c.2.2 else 0)
        + (if (i, s) = (c.1.1.2, c.2.2) then yRing (r := r) c.1.1.1 c.2.1 - 1 else 0) := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, v⟩ := c
  show proj (relSub (relY r)) (fox (Sum.inr (i, s))
    ⁅(FreeGroup.of (Sum.inr (p, u)) : FreeGroup (GenY I)), FreeGroup.of (Sum.inr (q, v))⁆) = _
  rw [proj_fox_commutator (relSub (relY r)) (Sum.inr (p, u)) (Sum.inr (q, v))
    (Sum.inr (i, s)) (commute_yEl hM p q u v), ← yRing_eq_qgrp, ← yRing_eq_qgrp]
  simp [Prod.ext_iff]

end

variable (r)

/-! ### The evaluation homomorphism -/

/-- The homomorphism of the free group onto `⊕_i (ℤ a_i ⊕ ℤ b_i)` used in Lemma 3.1: the
generators `x_i` go to `0` and the generators `a_i, b_i` to the corresponding basis
vectors. -/
def thetaFree : FreeGroup (GenY I) →* Multiplicative (I × Bool →₀ ℤ) :=
  FreeGroup.lift fun g =>
    match g with
    | Sum.inl _ => 1
    | Sum.inr P => Multiplicative.ofAdd (Finsupp.single P 1)

omit [LinearOrder I] [Fintype I] [DecidableEq I] in
theorem thetaFree_map_inl (w : FreeGroup I) :
    thetaFree (FreeGroup.map Sum.inl w) = 1 := by
  have h : thetaFree.comp (FreeGroup.map (Sum.inl : I → GenY I))
      = 1 := by
    aesop
  exact congrArg (fun f : FreeGroup I →* Multiplicative (I × Bool →₀ ℤ) => f w) h

omit [Fintype J] [DecidableEq J] in
omit [Fintype I] [DecidableEq I] in
theorem thetaFree_relY c : thetaFree (relY r c) = 1 := by
  match c with
  | Sum.inl j => exact thetaFree_map_inl (r j)
  | Sum.inr (Sum.inl i) =>
      show thetaFree ((FreeGroup.of (Sum.inl i)) *
        ⁅FreeGroup.of (Sum.inr (i, false)), FreeGroup.of (Sum.inr (i, true))⁆⁻¹) = 1
      rw [map_mul, map_inv, map_commutatorElement,
        commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)]
      simp [thetaFree, FreeGroup.lift_apply_of]
  | Sum.inr (Sum.inr ⟨⟨(p, q), hpq⟩, u, v⟩) =>
      show thetaFree ⁅(FreeGroup.of (Sum.inr (p, u))),
        FreeGroup.of (Sum.inr (q, v))⁆ = 1
      simpa using commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)

/-- The homomorphism `G(Y_D) → ⊕_i (ℤ a_i ⊕ ℤ b_i)` of Lemma 3.1. -/
def thetaY :=
  QuotientGroup.lift (relSub (relY r)) thetaFree
    (by
      have hsub : relSub (relY r) ≤ thetaFree.ker := by
        refine Subgroup.normalClosure_le_normal ?_
        rintro _ ⟨c, rfl⟩
        exact thetaFree_relY r c
      assumption)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem thetaY_yEl i s :
    Multiplicative.toAdd (thetaY r (yEl r i s)) = Finsupp.single (i, s) 1 := by
  show Multiplicative.toAdd (thetaFree (FreeGroup.of (Sum.inr (i, s))))
    = Finsupp.single (i, s) 1
  simp [thetaFree, FreeGroup.lift_apply_of]

/-- The coordinate functional `ℤ[G(Y_D)] → ℤ` attached to a generator `y_P`: the
composition of `thetaY` with the `P`-th coordinate.  It kills products of two elements of
the augmentation ideal, which is what makes the cycle equations computable. -/
def psiY P :=
  (Finsupp.linearCombination ℤ fun g : GroupY r => (Multiplicative.toAdd (thetaY r g)) P).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

section

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem psiY_single P g n :
    psiY r P (MonoidAlgebra.single g n) = n * (Multiplicative.toAdd (thetaY r g)) P := by
  show Finsupp.linearCombination ℤ
      (fun g : GroupY r => (Multiplicative.toAdd (thetaY r g)) P) (Finsupp.single g n) = _
  simp

/-- **The key computation.**  Evaluating `z · (g - 1)` returns the augmentation of `z`
times the `P`-th coordinate of the image of `g`; in particular products of two elements of
the augmentation ideal are killed. -/
theorem psiY_mul_group_sub_one P g
    z :
    psiY r P (z * (MonoidAlgebra.of ℤ (GroupY r) g - 1))
      = augPres (relY r) z * (Multiplicative.toAdd (thetaY r g)) P := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add z₁ z₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, map_add, add_mul]
  | single h n =>
      have hmul : (MonoidAlgebra.single h n) *
          (MonoidAlgebra.of ℤ (GroupY r) g - 1)
          = MonoidAlgebra.single (h * g) n - MonoidAlgebra.single h n := by
        rw [mul_sub, mul_one]
        congr 1
        erw [MonoidAlgebra.single_mul_single, mul_one]
      rw [hmul, map_sub, psiY_single, psiY_single, augQ_single]
      have hhom : Multiplicative.toAdd (thetaY r (h * g))
          = Multiplicative.toAdd (thetaY r h) + Multiplicative.toAdd (thetaY r g) := by
        rw [map_mul]
        rfl
      rw [hhom]
      simp [mul_add]

end

section

omit [Fintype I] [Fintype J] [DecidableEq J]

theorem psiY_mul_sub_one P Q z :
    psiY r P (z * (yRing (r := r) Q.1 Q.2 - 1)) = augPres (relY r) z * (if Q = P then 1 else 0) := by
  rw [show yRing (r := r) Q.1 Q.2 = MonoidAlgebra.of ℤ (GroupY r) (yEl r Q.1 Q.2) from rfl,
    psiY_mul_group_sub_one, thetaY_yEl]
  simp [Finsupp.single_apply]

theorem psiY_mul_one_sub P Q z :
    psiY r P (z * (1 - yRing (r := r) Q.1 Q.2)) = -(augPres (relY r) z * (if Q = P then 1 else 0)) := by
  have h : z * (1 - yRing (r := r) Q.1 Q.2) = -(z * (yRing (r := r) Q.1 Q.2 - 1)) := by noncomm_ring
  simp_all [psiY_mul_sub_one]

end

/-! ### Lemma 3.1 -/

variable {r} in
omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- The contribution of a cross-commutator cell to the cycle equation at a generator
`y_{i,s}`, evaluated in the coordinate `P`. -/
theorem psiY_cross_term (hM : ExpSurjective r) P i s
    c z :
    psiY r P (z * foxMatrixPres (relY r) (Sum.inr (i, s)) (Sum.inr (Sum.inr c)))
      = (if (i, s) = (c.1.1.1, c.2.1)
            then -(augPres (relY r) z * (if (c.1.1.2, c.2.2) = P then 1 else 0)) else 0)
        + (if (i, s) = (c.1.1.2, c.2.2)
            then augPres (relY r) z * (if (c.1.1.1, c.2.1) = P then 1 else 0) else 0) := by
  rw [foxMatrix_inr_cross hM, mul_add, map_add]
  congr 1
  · by_cases h : (i, s) = (c.1.1.1, c.2.1)
    · rw [if_pos h, if_pos h]
      exact psiY_mul_one_sub r P (c.1.1.2, c.2.2) z
    · rw [if_neg h, if_neg h, mul_zero, map_zero]
  · by_cases h : (i, s) = (c.1.1.2, c.2.2)
    · rw [if_pos h, if_pos h]
      exact psiY_mul_sub_one r P (c.1.1.1, c.2.1) z
    · rw [if_neg h, if_neg h, mul_zero, map_zero]

end

section

open BlockFamily
variable {I J : Type} [LinearOrder I] [DecidableEq I] (r : J → FreeGroup I)

/-! The actual initial presentation `relY` is Cockcroft for an arbitrary
acyclic core. All cycle computations use finite-support chains. The
pointwise Fox and first-order augmentation calculations are those of the
original construction; no finite presentation is substituted for the core. -/

omit [LinearOrder I] in
theorem expSurjective_of_expMatrix_surjective
    (h : Function.Surjective (expMatrix r)) : ExpSurjective r := by
  assumption

/-- A supported cycle can be read through any additive coefficient
functional which detects one cell. -/
theorem fs_boundary_extract {A L : Type} [DecidableEq A]
    ρ (ψ : MonoidAlgebra ℤ (PresGroup ρ) →+ ℤ)
    (a : A) k s
    (hterm : ∀ (j : L) z,
      ψ (z * foxMatrixPres ρ a j) = if j = k then s * augPres ρ z else 0)
    v :
    ψ (coverSecondBoundary (relSub ρ) ρ v a) = s * augPres ρ (v k) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, Finsupp.add_apply, hv, hw, mul_add]
  | single j z =>
      rw [fsCoverSecondBoundary_apply, Finsupp.sum_single_index (zero_mul _), hterm]
      by_cases hj : j = k
      · subst j
        simp
      · simp [hj]

theorem psiY_mid_cross_zero (hM : ExpSurjective r) i
    c z :
    psiY r (i, true)
      (z * foxMatrixPres (relY r) (Sum.inr (i, false)) (Sum.inr (Sum.inr c))) = 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, w⟩ := c
  rw [psiY_cross_term hM]
  grind

theorem psiY_mid_cell (hM : ExpSurjective r) i
    c z :
    psiY r (i, true) (z * foxMatrixPres (relY r) (Sum.inr (i, false)) c) =
      if c = Sum.inr (Sum.inl i) then augPres (relY r) z else 0 := by
  cases c with
  | inl j => simp only [foxMatrix_inr_inl, mul_zero, map_zero, Sum.inl_ne_inr, if_false]
  | inr c =>
    cases c with
    | inl k =>
      by_cases hk : k = i
      · subst k
        rw [foxMatrix_inr_mid hM, if_pos rfl]
        simpa using psiY_mul_sub_one r (i, true) (i, true) z
      · simp [foxMatrix_inr_mid hM, hk]
    | inr c =>
      rw [psiY_mid_cross_zero r hM]
      simp

theorem fs_aug_cycle_mid (hM : ExpSurjective r)
    {v : CellY I J →₀ MonoidAlgebra ℤ (GroupY r)}
    (hv : FSIsFoxCycle (relY r) v) i :
    augPres (relY r) (v (Sum.inr (Sum.inl i))) = 0 := by
  have h := fs_boundary_extract (relY r) (psiY r (i, true)).toAddMonoidHom
    (Sum.inr (i, false)) (Sum.inr (Sum.inl i)) 1
    (by intro c z; simpa using psiY_mid_cell r hM i c z) v
  change coverSecondBoundary _ _ v = 0 at hv
  simp_all

theorem psiY_cross_mid_zero (hM : ExpSurjective r) {p q : I} (hpq : p < q)
    u w k z :
    psiY r (q, w)
      (z * foxMatrixPres (relY r) (Sum.inr (p, u)) (Sum.inr (Sum.inl k))) = 0 := by
  rw [foxMatrix_inr_mid hM]
  by_cases hk : k = p
  · subst k
    have hne b : ((p, b) : I × Bool) ≠ (q, w) :=
      fun h => (ne_of_lt hpq) (congrArg Prod.fst h)
    rw [if_pos rfl]
    cases u
    · change psiY r (q, w) (z * (yRing p true - 1)) = 0
      rw [psiY_mul_sub_one r (q, w) (p, true), if_neg (hne true), mul_zero]
    · change psiY r (q, w) (z * -(yRing p false - 1)) = 0
      rw [mul_neg, map_neg, psiY_mul_sub_one r (q, w) (p, false),
        if_neg (hne false), mul_zero, neg_zero]
  · rw [if_neg hk, mul_zero, map_zero]

theorem psiY_cross_cross_extract (hM : ExpSurjective r)
    c₀ c z :
    psiY r (c₀.1.1.2, c₀.2.2)
      (z * foxMatrixPres (relY r) (Sum.inr (c₀.1.1.1, c₀.2.1))
        (Sum.inr (Sum.inr c))) =
      if c = c₀ then -augPres (relY r) z else 0 := by
  obtain ⟨⟨⟨p, q⟩, hpq⟩, u, w⟩ := c₀
  by_cases hc : c = (⟨(p, q), hpq⟩, u, w)
  · subst c
    have hne : ((p, u) : I × Bool) ≠ (q, w) :=
      fun h => (ne_of_lt hpq) (congrArg Prod.fst h)
    rw [psiY_cross_term hM]
    simp [hne]
  · obtain ⟨⟨⟨p', q'⟩, hpq'⟩, u', w'⟩ := c
    rw [psiY_cross_term hM, if_neg hc]
    grind

theorem psiY_cross_cell (hM : ExpSurjective r) c₀
    c z :
    psiY r (c₀.1.1.2, c₀.2.2)
      (z * foxMatrixPres (relY r) (Sum.inr (c₀.1.1.1, c₀.2.1)) c) =
      if c = Sum.inr (Sum.inr c₀) then -augPres (relY r) z else 0 := by
  cases c with
  | inl j => simp only [foxMatrix_inr_inl, mul_zero, map_zero, Sum.inl_ne_inr, if_false]
  | inr c =>
    cases c with
    | inl k =>
      rw [psiY_cross_mid_zero r hM c₀.1.property]
      simp
    | inr c => simpa using psiY_cross_cross_extract r hM c₀ c z

theorem fs_aug_cycle_cross (hM : ExpSurjective r)
    {v : CellY I J →₀ MonoidAlgebra ℤ (GroupY r)}
    (hv : FSIsFoxCycle (relY r) v) c₀ :
    augPres (relY r) (v (Sum.inr (Sum.inr c₀))) = 0 := by
  have h := fs_boundary_extract (relY r)
    (psiY r (c₀.1.1.2, c₀.2.2)).toAddMonoidHom
    (Sum.inr (c₀.1.1.1, c₀.2.1)) (Sum.inr (Sum.inr c₀)) (-1)
    (by intro c z; simpa using psiY_cross_cell r hM c₀ c z) v
  change coverSecondBoundary _ _ v = 0 at hv
  simp_all

/-- The same concrete initial presentation as in Lemma 3.1, now for any
sets of core generators and core relators. -/
theorem fsIsCockcroft_relY (hMs : ExpSurjective r)
    (hMi : Function.Injective (expMatrix r)) : FSIsCockcroft (relY r) := by
  let extra := fun c => relY r (Sum.inr c)
  have he : corePres r extra = relY r := by
    funext c
    cases c <;> rfl
  have href := corePres_fsAugmentation_reflect r extra hMi
  rw [he] at href
  intro v hv
  apply href v hv
  intro c
  cases c with
  | inl i => exact fs_aug_cycle_mid r hMs hv i
  | inr c => exact fs_aug_cycle_cross r hMs hv c

theorem fsIsCockcroft_relY_of_expMatrix_bijective
    (hM : Function.Bijective (expMatrix r)) : FSIsCockcroft (relY r) :=
  fsIsCockcroft_relY r (expSurjective_of_expMatrix_surjective r hM.2) hM.1

end

section
variable {R S : Type*} [Ring R] [Ring S] {J I : Type*}

/-! The actual B1 chain identity for simultaneous block substitution, with finite
support in every cell index. -/

/-- Extend every finite matrix column along a coefficient ring homomorphism. -/
def fsRingMapBoundary (φ : R →+* S) (A : J → I →₀ R) :=
  Finsupp.linearCombination S fun j => (A j).mapRange φ (map_zero _)

/-- The base-changed boundary commutes with the actual coefficient map. -/
theorem fsRingMapBoundary_mapRange (φ : R →+* S) (A : J → I →₀ R)
    y :
    fsRingMapBoundary φ A (y.mapRange φ (map_zero _)) =
      (Finsupp.linearCombination R A y).mapRange φ (map_zero _) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [fsRingMapBoundary]
  | add y z hy hz =>
      simp_all [Finsupp.mapRange_add, map_add]
  | single j a =>
      ext <;> simp [fsRingMapBoundary]

end

variable {G G' : Type*} [Group G] [Group G'] {J I : Type*} in
/-- For an injective group map, the cycles of the base-changed finite-support
matrix are generated by coefficient images of original-group cycles. -/
theorem fs_cycle_mem_span_groupMap_cycles (f : G →* G') (hf : Function.Injective f)
    (A : J → I →₀ MonoidAlgebra ℤ G) x
    (hx : fsRingMapBoundary (MonoidAlgebra.mapDomainRingHom ℤ f) A x = 0) :
    x ∈ Submodule.span (MonoidAlgebra ℤ G')
      {v : J →₀ MonoidAlgebra ℤ G' | ∃ y : J →₀ MonoidAlgebra ℤ G,
        Finsupp.linearCombination (MonoidAlgebra ℤ G) A y = 0 ∧
        v = y.mapRange (MonoidAlgebra.mapDomainRingHom ℤ f) (map_zero _)} := by
  let H := f.range
  let e : G ≃* H := MonoidHom.ofInjective hf
  let φ :=
    MonoidAlgebra.mapDomainRingHom ℤ e.toMonoidHom
  let ψ :=
    MonoidAlgebra.mapDomainRingHom ℤ e.symm.toMonoidHom
  let θ :=
    MonoidAlgebra.mapDomainRingHom ℤ f
  have hφ : ∀ a, subRingHom H (φ a) = θ a := by
    intro a
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ a) = MonoidAlgebra.mapDomain _ a
    rw [← MonoidAlgebra.mapDomain_comp]
    rfl
  have hφψ : ∀ a, φ (ψ a) = a := by
    intro a
    change MonoidAlgebra.mapDomain _ (MonoidAlgebra.mapDomain _ a) = a
    rw [← MonoidAlgebra.mapDomain_comp]
    have he : e.toMonoidHom ∘ e.symm.toMonoidHom = id := by
      funext g
      exact e.apply_symm_apply g
    rw [he, MonoidAlgebra.mapDomain_id]
  have hφinj : Function.Injective φ := fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective e.injective (congrArg MonoidAlgebra.coeff h))
  let A' :=
    fun j => (A j).mapRange φ (map_zero _)
  have hboundary : fsExtendedBoundary H A' = fsRingMapBoundary θ A := by
    apply Finsupp.lhom_ext
    intro j a
    simp only [fsExtendedBoundary, fsRingMapBoundary, Finsupp.linearCombination_single]
    congr 1
    ext i : 1
    exact hφ (A j i)
  have hx' : fsExtendedBoundary H A' x = 0 := by
    rw [hboundary]
    exact hx
  have hmem := fs_cycle_mem_span_subgroup_cycles H A' x hx'
  refine Submodule.span_mono ?_ hmem
  rintro v ⟨w, hw, rfl⟩
  let y := w.mapRange ψ (map_zero _)
  have hy : y.mapRange φ (map_zero _) = w := by
    ext j : 1
    exact hφψ (w j)
  refine ⟨y, ?_, ?_⟩
  · have hb : (Finsupp.linearCombination (MonoidAlgebra ℤ G) A y).mapRange
        φ (map_zero _) = 0 := by
      rw [← fsRingMapBoundary_mapRange]
      erw [hy]
      exact hw
    apply Finsupp.ext
    intro i
    apply hφinj
    have hi := congrArg (fun z : I →₀ MonoidAlgebra ℤ H => z i) hb
    exact hi
  · apply Finsupp.ext
    intro j
    change subRingHom H (w j) = θ (ψ (w j))
    rw [← hφ, hφψ]

end FiniteChains

namespace FiniteChains.BlockFamily

section
variable {Jr Sx R : Type u} {Mt : Sx → Type u} [Ring R]

/-- The filling of one block, in the actual substituted cell coordinates. -/
def fsSurfaceChain (c : ∀ s, Mt s →₀ R) (s : Sx) : (Jr ⊕ (Σ s, Mt s)) →₀ R :=
  (c s).mapDomain fun m => Sum.inr ⟨s, m⟩

@[simp] theorem fsSurfaceChain_inl (c : ∀ s, Mt s →₀ R) s (j : Jr) :
    fsSurfaceChain c s (Sum.inl j) = 0 := by
  apply Finsupp.mapDomain_notin_range
  simp

@[simp] theorem fsSurfaceChain_inr (c : ∀ s, Mt s →₀ R) s m :
    fsSurfaceChain (Jr := Jr) c s (Sum.inr ⟨s, m⟩) = c s m := by
  apply Finsupp.mapDomain_apply_of_injective
  intro a b h <;> simp_all

theorem fsSurfaceChain_inr_of_ne (c : ∀ s, Mt s →₀ R) {s t : Sx}
    (hst : s ≠ t) m :
    fsSurfaceChain (Jr := Jr) c s (Sum.inr ⟨t, m⟩) = 0 := by
  apply Finsupp.mapDomain_notin_range <;> simp_all

@[simp] theorem fsCellsBase_inr c (y : (Jr ⊕ Sx) →₀ R) s (m : Mt s) :
    fsCellsBase c y (Sum.inr ⟨s, m⟩) = y (Sum.inr s) * c s m := rfl

@[simp] theorem fsCellsBase_single_inl (c : ∀ s, Mt s →₀ R) (j : Jr) :
    fsCellsBase c (Finsupp.single (Sum.inl j) 1) = Finsupp.single (Sum.inl j) 1 := by
  ext k
  cases k with
  | inl i => simp [fsCellsBase_inl, Finsupp.single_apply, Sum.inl.injEq]
  | inr p => obtain ⟨s, m⟩ := p; simp

@[simp] theorem fsCellsBase_single_inr (c : ∀ s, Mt s →₀ R) s :
    fsCellsBase (Jr := Jr) c (Finsupp.single (Sum.inr s) 1) = fsSurfaceChain c s := by
  ext k
  cases k with
  | inl j => simp
  | inr p =>
      obtain ⟨t, m⟩ := p
      by_cases hst : s = t <;> simp_all [fsSurfaceChain_inr_of_ne]

/-- Include old generator chains by extension by zero on the internal ones. -/
def fsOldOneIncl {α Z : Type u} : (α →₀ R) →ₗ[R] ((α ⊕ Z) →₀ R) where
  toFun x := Finsupp.sumElim x 0
  map_add' x y := by ext k; cases k <;> simp
  map_smul' a x := by ext k; cases k <;> simp [Finsupp.sumElim_apply]

@[simp] theorem fsOldOneIncl_inl {α Z : Type u} (x : α →₀ R) i :
    fsOldOneIncl (Z := Z) x (Sum.inl i) = x i := rfl

@[simp] theorem fsOldOneIncl_inr {α Z : Type u} (x : α →₀ R) (z : Z) :
    fsOldOneIncl x (Sum.inr z) = 0 := rfl

theorem fsOldOneIncl_injective {α Z : Type u} :
    Function.Injective (fsOldOneIncl (α := α) (Z := Z) (R := R)) := by
  intro x y h
  ext i
  exact congrArg (fun z : (α ⊕ Z) →₀ R => z (Sum.inl i)) h

end

variable {α Jr Sx : Type u} {Zt Mt : Sx → Type u} [DecidableEq α] [DecidableEq Sx]
  [∀ s, DecidableEq (Zt s)] (ρ : Jr ⊕ Sx → FreeGroup α) (bsub : ∀ s, Mt s → FreeGroup (α ⊕ Zt s))
  (hfill : FilledF ρ bsub)
local notation "R'" => MonoidAlgebra ℤ (PresGroup (substPresF ρ bsub))
local notation "R₀" => MonoidAlgebra ℤ (PresGroup ρ)

/-- The old Fox boundary over the actual substituted group ring. -/
def fsFoxPushBoundary :=
  fsRingMapBoundary (coeffF ρ bsub hfill)
    fun k => coverFoxGradient (relSub ρ) (ρ k)

omit [DecidableEq Sx] [∀ s, DecidableEq (Zt s)] in
@[simp] theorem fsFoxPushBoundary_single k i :
    fsFoxPushBoundary ρ bsub hfill (Finsupp.single k 1) i =
      coeffF ρ bsub hfill (foxMatrixPres ρ i k) := by
  simp only [fsFoxPushBoundary, fsRingMapBoundary, Finsupp.linearCombination_single,
    one_smul, Finsupp.mapRange_apply]
  rfl

/-- B1 in finite-support coordinates: the surface filling has the replaced
polygon's old boundary and zero internal boundary in its own block. -/
structure IsFillingFS (c : ∀ s, Mt s →₀ R') : Prop where
  base : ∀ (s : Sx) (i : α),
    (c s).sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inr ⟨s, m⟩)) =
        coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s))
  internal : ∀ (s : Sx) (z : Zt s),
    (c s).sum (fun m a => a *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩)) = 0

/-- A geometric B1 calculation on each finite block supplies the supported
input without imposing any finiteness on the family or the old presentation. -/
theorem isFillingFS_of_finite_blocks [∀ s, Fintype (Mt s)]
    c
    (hbase : ∀ s i, ∑ m : Mt s, c s m *
      foxMatrixPres (substPresF ρ bsub) (Sum.inl i) (Sum.inr ⟨s, m⟩) =
        coeffF ρ bsub hfill (foxMatrixPres ρ i (Sum.inr s)))
    (hinternal : ∀ s z, ∑ m : Mt s, c s m *
      foxMatrixPres (substPresF ρ bsub) (Sum.inr ⟨s, z⟩) (Sum.inr ⟨s, m⟩) = 0) :
    IsFillingFS ρ bsub hfill c where
  base s i := by
    simp_all [Finsupp.sum_fintype]
  internal s z := by
    simp_all [Finsupp.sum_fintype]

theorem fsSurfaceChain_boundary_apply c s
    i :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
        (fsSurfaceChain c s) i =
      (c s).sum fun m a => a *
        foxMatrixPres (substPresF ρ bsub) i (Sum.inr ⟨s, m⟩) := by
  rw [fsCoverSecondBoundary_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    fun _ _ _ => add_mul ..

/-- B1 extends from every single actual surface filling to the full
simultaneous substitution chain map, without finite index assumptions. -/
theorem fsCellsBase_chainMap c
    (hc : IsFillingFS ρ bsub hfill c) :
    (coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)).comp
        (fsCellsBase c) =
      fsOldOneIncl.comp (fsFoxPushBoundary ρ bsub hfill) := by
  apply Finsupp.lhom_ext
  intro k a
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply]
  cases k with
  | inl j =>
      rw [fsCellsBase_single_inl]
      ext i : 1
      cases i with
      | inl i =>
          rw [fsOldOneIncl_inl, fsFoxPushBoundary_single, fsCoverSecondBoundary_apply]
          simp [foxMatrix_inl_inl ρ bsub hfill]
      | inr p =>
          rw [fsOldOneIncl_inr, fsCoverSecondBoundary_apply]
          simp [foxMatrix_inr_inl]
  | inr s =>
      rw [fsCellsBase_single_inr]
      ext i : 1
      cases i with
      | inl i =>
          rw [fsOldOneIncl_inl, fsFoxPushBoundary_single, fsSurfaceChain_boundary_apply]
          exact hc.base s i
      | inr p =>
          obtain ⟨t, z⟩ := p
          rw [fsOldOneIncl_inr, fsSurfaceChain_boundary_apply]
          by_cases hst : s = t
          · subst t
            exact hc.internal s z
          · simp [foxMatrix_inr_inr_of_ne ρ bsub hst z]

/-- The supported structural map carries the actual old boundary to the
actual new boundary using the existing coefficient homomorphism. -/
theorem fsCellsF_boundary c
    (hc : IsFillingFS ρ bsub hfill c) y :
    coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub)
        (fsCellsF ρ bsub hfill c y) =
      fsOldOneIncl ((coverSecondBoundary (relSub ρ) ρ y).mapRange
        (coeffF ρ bsub hfill) (map_zero _)) := by
  have h := LinearMap.congr_fun (fsCellsBase_chainMap ρ bsub hfill c hc)
    (y.mapRange (coeffF ρ bsub hfill) (map_zero _))
  change _ = fsOldOneIncl (fsFoxPushBoundary ρ bsub hfill
    (y.mapRange (coeffF ρ bsub hfill) (map_zero _))) at h
  rw [fsFoxPushBoundary, fsRingMapBoundary_mapRange] at h
  exact h

/-- Under B1, every cycle preimage constructed by block-local B2 is an
actual cycle for the base-changed old Fox boundary. -/
theorem fsCycle_preimage c
    (hc : IsFillingFS ρ bsub hfill c)
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    x
    (hx : coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x = 0) :
    ∃ y : (Jr ⊕ Sx) →₀ R', fsFoxPushBoundary ρ bsub hfill y = 0 ∧
      fsCellsBase c y = x := by
  obtain ⟨y, hy, _, _⟩ := fsCellsBase_preimage_of_internal_zero ρ bsub c hblock x
    fun s z => congrArg (fun v => v (Sum.inr ⟨s, z⟩)) hx
  refine ⟨y, ?_, hy⟩
  apply fsOldOneIncl_injective (Z := Σ s, Zt s)
  rw [map_zero]
  have h := LinearMap.congr_fun (fsCellsBase_chainMap ρ bsub hfill c hc) y
  simp_all

/-- Full arbitrary-family generation by actual original-group cycles. The
only remaining inputs are the geometric B1 filling, block-local B2, and the
already separately constructed injection of presentation groups. -/
theorem fsGenerates_familySubst c
    (hc : IsFillingFS ρ bsub hfill c)
    (hblock : BlockSurfaceGeneratesFS ρ bsub c)
    (hinj : Function.Injective (substHomF ρ bsub hfill))
    x
    (hx : coverSecondBoundary (relSub (substPresF ρ bsub)) (substPresF ρ bsub) x = 0) :
    x ∈ Submodule.span R'
      {v : (Jr ⊕ (Σ s, Mt s)) →₀ R' | ∃ y : (Jr ⊕ Sx) →₀ R₀,
        coverSecondBoundary (relSub ρ) ρ y = 0 ∧ v = fsCellsF ρ bsub hfill c y} := by
  obtain ⟨y, hy, hxy⟩ := fsCycle_preimage ρ bsub hfill c hc hblock x hx
  have hmem := fs_cycle_mem_span_groupMap_cycles (substHomF ρ bsub hfill) hinj
    (fun k => coverFoxGradient (relSub ρ) (ρ k)) y hy
  rw [← hxy]
  clear hy hxy
  induction hmem using Submodule.span_induction with
  | mem v hv =>
      obtain ⟨a, ha, rfl⟩ := hv
      apply Submodule.subset_span
      exact ⟨a, ha, rfl⟩
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | add v w hv hw hv' hw' =>
      rw [map_add]
      exact Submodule.add_mem _ hv' hw'
  | smul a v hv hv' =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hv'

end FiniteChains.BlockFamily

namespace FiniteChains

open BlockFamily
variable {C S I R : Type u} [Ring R]

/-! The triangular two-chain isomorphism for simultaneous slides over a
fixed core. Both the family and the core may have infinitely many cells.
Each input chain uses finitely many of the finite correction columns. -/

@[simp] theorem fsOldOneIncl_single (c : C) (a : R) :
    fsOldOneIncl (Z := S) (Finsupp.single c a) = Finsupp.single (Sum.inl c) a := by
  ext i
  cases i <;> simp [Finsupp.single_apply]

/-- The off-diagonal correction has values entirely in the retained core. -/
def coreSlideCorrection (lam : S → C →₀ R) :
    ((C ⊕ S) →₀ R) →ₗ[R] ((C ⊕ S) →₀ R) :=
  Finsupp.linearCombination R
    (Sum.elim (fun _ : C => 0) fun s => fsOldOneIncl (lam s))

@[simp] theorem coreSlideCorrection_single_inl (lam : S → C →₀ R) c a :
    coreSlideCorrection lam (Finsupp.single (Sum.inl c) a) = 0 := by
  simp [coreSlideCorrection]

@[simp] theorem coreSlideCorrection_single_inr (lam : S → C →₀ R) s a :
    coreSlideCorrection lam (Finsupp.single (Sum.inr s) a) = a • fsOldOneIncl (lam s) := by
  simp [coreSlideCorrection]

theorem coreSlideCorrection_core (lam : S → C →₀ R) x :
    coreSlideCorrection lam (fsOldOneIncl x) = 0 := by
  induction x using Finsupp.induction_linear <;> simp_all

theorem coreSlideCorrection_square (lam : S → C →₀ R) x :
    coreSlideCorrection lam (coreSlideCorrection lam x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp_all
  | single c a =>
      cases c <;> simp_all [coreSlideCorrection_single_inr, coreSlideCorrection_core]

def coreSlideForward (lam : S → C →₀ R) :=
  LinearMap.id - coreSlideCorrection lam

def coreSlideReverse (lam : S → C →₀ R) :=
  LinearMap.id + coreSlideCorrection lam

@[simp] theorem coreSlideForward_reverse (lam : S → C →₀ R) x :
    coreSlideForward lam (coreSlideReverse lam x) = x := by
  simp [coreSlideForward, coreSlideReverse, coreSlideCorrection_square]

@[simp] theorem coreSlideReverse_forward (lam : S → C →₀ R) x :
    coreSlideReverse lam (coreSlideForward lam x) = x := by
  simp [coreSlideForward, coreSlideReverse, coreSlideCorrection_square]

/-- A column calculation suffices for the simultaneous boundary identity. -/
theorem coreSlide_boundary lam
    (old new : ((C ⊕ S) →₀ R) →ₗ[R] (I →₀ R))
    (hcore : ∀ c, new (Finsupp.single (Sum.inl c) 1) = old (Finsupp.single (Sum.inl c) 1))
    (hextra : ∀ s, new (Finsupp.single (Sum.inr s) 1) =
      old (Finsupp.single (Sum.inr s) 1) + old (fsOldOneIncl (lam s)))
    x : new x = old (coreSlideReverse lam x) := by
  have hm : new = old.comp (coreSlideReverse lam) := by
    apply Finsupp.lhom_ext
    intro k a
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    congr 1
    cases k with
    | inl c => simpa [coreSlideReverse] using hcore c
    | inr s => simpa [coreSlideReverse, map_add] using hextra s
  exact LinearMap.congr_fun hm x

theorem coreSlideForward_aug_zero lam (ε : R →+* ℤ)
    x (hx : ∀ k, ε (x k) = 0) (j : C ⊕ S) :
    ε (coreSlideForward lam x j) = 0 := by
  have hc : ε (coreSlideCorrection lam x j) = 0 := by
    rw [coreSlideCorrection, Finsupp.linearCombination_apply, Finsupp.sum_apply,
      map_finsuppSum]
    apply Finset.sum_eq_zero
    intro k hk
    change ε (x k * _) = 0
    rw [map_mul, hx, zero_mul]
  erw [map_sub, hx, hc, sub_self]

end FiniteChains

namespace FiniteChains.FreePadding

open BlockFamily
variable {A B J : Type} (ρ : J → FreeGroup A) (f : A → B) (hf : Function.Injective f)

/-! Padding a presentation by any set of free generators preserves the
generation equation, including for infinite cell sets. -/

def rel := fun j => FreeGroup.map f (ρ j)

def groupHom : PresGroup ρ →* PresGroup (rel ρ f) :=
  QuotientGroup.map _ _ (FreeGroup.map f) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_normalClosure ⟨j, rfl⟩)

def wordRetraction :=
  FreeGroup.lift fun b => if h : ∃ a, f a = b then FreeGroup.of h.choose else 1

include hf in
theorem wordRetraction_map w :
    wordRetraction f (FreeGroup.map f w) = w := by
  have hmap : (wordRetraction f).comp (FreeGroup.map f) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    have he : ∃ a', f a' = f a := ⟨a, rfl⟩
    grind [MonoidHom.comp_apply, FreeGroup.map.of, wordRetraction, FreeGroup.lift_apply_of, MonoidHom.id_apply]
  exact congrArg (fun h : FreeGroup A →* FreeGroup A => h w) hmap

def groupRetraction : PresGroup (rel ρ f) →* PresGroup ρ :=
  QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (wordRetraction f)) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    change QuotientGroup.mk (wordRetraction f (FreeGroup.map f (ρ j))) = 1
    rw [wordRetraction_map f hf]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩))

include hf in
theorem groupHom_injective : Function.Injective (groupHom ρ f) := by
  apply Function.LeftInverse.injective (g := groupRetraction ρ f hf)
  intro g
  induction g using QuotientGroup.induction_on with
  | H w =>
      change QuotientGroup.mk (wordRetraction f (FreeGroup.map f w)) = QuotientGroup.mk w
      simp_all [wordRetraction_map]

def coefficients := MonoidAlgebra.mapDomainRingHom ℤ (groupHom ρ f)

theorem coefficients_proj x :
    coefficients ρ f (proj (relSub ρ) x) =
      proj (relSub (rel ρ f)) (freeRingMap f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [coefficients]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single w a =>
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (groupHom ρ f)
        (Finsupp.mapDomain (QuotientGroup.mk' (relSub ρ)) (Finsupp.single w a)) =
        Finsupp.mapDomain (QuotientGroup.mk' (relSub (rel ρ f)))
          (Finsupp.mapDomain (FreeGroup.map f) (Finsupp.single w a))
      simp only [Finsupp.mapDomain_single]
      rfl

variable [DecidableEq A] [DecidableEq B]

include hf in
theorem matrix_retained a j :
    foxMatrixPres (rel ρ f) (f a) j = coefficients ρ f (foxMatrixPres ρ a j) := by
  change proj _ (fox (f a) (FreeGroup.map f (ρ j))) = _
  rw [fox_map f hf, ← coefficients_proj]
  rfl

omit [DecidableEq A] in
theorem matrix_fresh b (hb : b ∉ Set.range f) j :
    foxMatrixPres (rel ρ f) b j = 0 := by
  change proj _ (fox b (FreeGroup.map f (ρ j))) = 0
  rw [fox_map_of_not_mem_range f fun a h => hb ⟨a, h.symm⟩, map_zero]

def oldBoundary := fsRingMapBoundary (coefficients ρ f)
  fun j => coverFoxGradient (relSub ρ) (ρ j)

include hf in
theorem boundary_retained
    x a :
    coverSecondBoundary (relSub (rel ρ f)) (rel ρ f) x (f a) = oldBoundary ρ f x a := by
  rw [fsCoverSecondBoundary_apply]
  simp only [oldBoundary, fsRingMapBoundary, Finsupp.linearCombination_apply,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
  apply Finsupp.sum_congr
  intro j hj
  rw [matrix_retained ρ f hf]
  rfl

def structuralMap : PresMorFS ρ (rel ρ f) where
  hom := groupHom ρ f
  cells := fun x => x.mapRange (coefficients ρ f) (map_zero _)
  cells_add := by
    intro x y
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
    exact map_add ..
  cells_smul := by
    intro a x
    ext j : 1
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]
    exact map_mul ..
  cells_cycle := by
    intro x hx
    change coverSecondBoundary _ _ _ = 0
    ext b : 1
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hb
      rw [boundary_retained ρ f hf]
      erw [fsRingMapBoundary_mapRange]
      erw [hx]
      rfl
    · rw [fsCoverSecondBoundary_apply]
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [matrix_fresh ρ f b hb, mul_zero]
  cells_aug := by
    intro x hx j <;> exact (augQ_mapDomain (groupHom ρ f) (x j)).trans (hx j)

theorem structuralMap_generates : FSGenerates (structuralMap ρ f hf) := by
  intro x hx
  have hz : oldBoundary ρ f x = 0 := by
    ext a : 1
    rw [← boundary_retained ρ f hf, hx]
    rfl
  exact fs_cycle_mem_span_groupMap_cycles (groupHom ρ f) (groupHom_injective ρ f hf)
    (fun j => coverFoxGradient (relSub ρ) (ρ j)) x hz

end FiniteChains.FreePadding
