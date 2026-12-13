module

public import Mathlib

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped Classical

namespace FiniteChains

section

open MonoidAlgebra

section
variable (k : Type*) [CommRing k] {Q : Type*} [Group Q] (H : Subgroup Q)

/-! ### `k[Q]` is a free `k[H]`-module on coset representatives -/

/-- The right cosets `H \ Q`; left multiplication by `H` preserves a class. -/
abbrev RightCosets := Quotient (QuotientGroup.rightRel H)

/-- The inclusion of group algebras `k[H] → k[Q]`. -/
def groupRingIncl :=
  MonoidAlgebra.mapDomainRingHom k H.subtype

/-- `k[Q]` as a left module over `k[H]`. -/
instance moduleGroupRing :
    Module (MonoidAlgebra k H) (MonoidAlgebra k Q) := (groupRingIncl k H).toModule

section
variable {k H}

theorem groupRingIncl_apply_mem x q hq :
    (groupRingIncl k H x).coeff q = x.coeff ⟨q, hq⟩ :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x.coeff ⟨q, hq⟩

theorem groupRingIncl_apply_notMem x q (hq : q ∉ H) :
    (groupRingIncl k H x).coeff q = 0 := by
  refine Finsupp.mapDomain_notin_range x.coeff q ?_
  simp_all

theorem smul_def' x y :
    x • y = groupRingIncl k H x * y := rfl

theorem groupRingIncl_single h a :
    groupRingIncl k H (single h a) = single (h : Q) a :=
  MonoidAlgebra.mapDomain_single

variable (k H)

/-- The chosen representative of a right coset. -/
def cosetRep (c : RightCosets H) := c.out

variable {k H}

theorem mul_cosetRep_inv_mem q :
    q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹ ∈ H := by
  have h : (Quotient.mk (QuotientGroup.rightRel H) q) =
      Quotient.mk (QuotientGroup.rightRel H)
        (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q)) :=
    (Quotient.out_eq _).symm
  have := Quotient.exact h.symm
  exact QuotientGroup.rightRel_apply.mp this

theorem mk_eq_iff {q r : Q} :
    Quotient.mk (QuotientGroup.rightRel H) q = Quotient.mk (QuotientGroup.rightRel H) r ↔
      r * q⁻¹ ∈ H := by
  rw [Quotient.eq]
  exact QuotientGroup.rightRel_apply

/-- The `k[H]`-linear map `(H \ Q →₀ k[H]) → k[Q]` sending the `c`-th basis vector to the
chosen representative of the coset `c`. -/
def cosetCombination :=
  Finsupp.linearCombination (MonoidAlgebra k H) fun c => single (cosetRep H c) (1 : k)

/-- The coefficients of `cosetCombination`: the `q`-th coefficient only sees the coset of
`q`, at the position `q · (rep of its coset)⁻¹` of `H`. -/
theorem cosetCombination_apply (F : RightCosets H →₀ MonoidAlgebra k H) q :
    (cosetCombination F).coeff q =
      (F (Quotient.mk (QuotientGroup.rightRel H) q)).coeff
        ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
          mul_cosetRep_inv_mem q⟩ := by
  rw [cosetCombination, Finsupp.linearCombination_apply, Finsupp.sum]
  have hterm : ∀ c ∈ F.support,
      (F c • single (cosetRep H c) (1 : k)).coeff q =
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
      exact groupRingIncl_apply_mem _ _ (mul_cosetRep_inv_mem q)
    · rw [if_neg hc]
      refine groupRingIncl_apply_notMem _ _ ?_
      intro hmem
      apply hc
      have : Quotient.mk (QuotientGroup.rightRel H) q =
          Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) := by
        rw [mk_eq_iff]
        simpa using (Subgroup.inv_mem _ hmem)
      rw [this]
      exact Quotient.out_eq c
  have hsum : (∑ c ∈ F.support, F c • single (cosetRep H c) (1 : k)).coeff q
      = ∑ c ∈ F.support, (F c • single (cosetRep H c) (1 : k)).coeff q := by
    simp [MonoidAlgebra.coeff_sum]
  rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  by_cases hq : Quotient.mk (QuotientGroup.rightRel H) q ∈ F.support
  · rw [if_pos hq]
  · rw [if_neg hq]
    have : F (Quotient.mk (QuotientGroup.rightRel H) q) = 0 := by
      simpa using hq
    simp [this]

/-- The inverse bijection `Q ≃ (H \ Q) × H`. -/
def cosetEquiv : Q ≃ (RightCosets H × H) where
  toFun q := (Quotient.mk (QuotientGroup.rightRel H) q,
    ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹, mul_cosetRep_inv_mem q⟩)
  invFun p := p.2 * cosetRep H p.1
  left_inv q := by simp
  right_inv p := by
    obtain ⟨c, h, hh⟩ := p
    have hmk : Quotient.mk (QuotientGroup.rightRel H) (h * cosetRep H c) = c := by
      have : Quotient.mk (QuotientGroup.rightRel H) (h * cosetRep H c) =
          Quotient.mk (QuotientGroup.rightRel H) (cosetRep H c) := by
        simp_all [mk_eq_iff]
      rw [this]; exact Quotient.out_eq c
    simp_all

/-- `cosetCombination` is bijective: `k[Q]` is free over `k[H]` on coset representatives. -/
theorem cosetCombination_bijective :
    Function.Bijective (cosetCombination (k := k) (H := H)) := by
  constructor
  · intro F G hFG
    ext c h
    have h1 := congrArg (fun f : MonoidAlgebra k Q => f.coeff (h * cosetRep H c)) hFG
    simp only [cosetCombination_apply] at h1
    have hmk : Quotient.mk (QuotientGroup.rightRel H) ((h : Q) * cosetRep H c) = c :=
      congrArg Prod.fst (cosetEquiv.right_inv (c, h))
    simp only [hmk] at h1
    have heq : ⟨(h : Q) * cosetRep H c * (cosetRep H c)⁻¹,
        show (h : Q) * cosetRep H c * (cosetRep H c)⁻¹ ∈ H by
          simpa [hmk] using mul_cosetRep_inv_mem ((h : Q) * cosetRep H c)⟩ = h := by
      ext; simp
    simp only [heq] at h1
    exact h1
  · intro f
    refine MonoidAlgebra.induction f ⟨0, map_zero _⟩ ?_
    rintro q a g - - ⟨G, hG⟩
    refine ⟨Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
      (single ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
        mul_cosetRep_inv_mem q⟩ a) + G, ?_⟩
    rw [map_add, hG, cosetCombination, Finsupp.linearCombination_single, smul_def',
      groupRingIncl_single, MonoidAlgebra.single_mul_single]
    simp

/-- The basis of `k[Q]` over `k[H]` given by coset representatives. -/
def cosetBasis :=
  Module.Basis.ofRepr
    (LinearEquiv.ofBijective (cosetCombination (k := k) (H := H))
      cosetCombination_bijective).symm

end

/-! ### Reduction of group-ring coefficients along `Q → Q/H` -/

/-- The augmentation `k[H] → k`. -/
def augH [IsMulCommutative H] :=
  (MonoidAlgebra.lift k k H 1).toRingHom

/-- The reduction map of group rings `k[Q] → k[Q/H]`. -/
def quotRingHom [H.Normal] :=
  MonoidAlgebra.mapDomainRingHom k (QuotientGroup.mk' H)

variable {k H}

@[simp] theorem augH_single [IsMulCommutative H] h a :
    augH k H (single h a) = a := by
  simp [augH]

@[simp] theorem quotRingHom_single [H.Normal] q a :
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
    simp_all)
  invFun := Quotient.map' id (by
    intro a b h
    rw [QuotientGroup.leftRel_apply] at h
    rw [QuotientGroup.rightRel_apply]
    have := (Subgroup.Normal.conj_mem (by infer_instance) _ h a)
    simpa)
  left_inv := by rintro ⟨q⟩; rfl
  right_inv := by rintro ⟨q⟩; rfl

@[simp] theorem cosetQuotEquiv_mk [H.Normal] q :
    cosetQuotEquiv H (Quotient.mk (QuotientGroup.rightRel H) q) = q := rfl

/-- The coordinates of an element of `k[Q]` in the `k[H]`-basis of coset representatives. -/
theorem cosetBasis_repr_cosetCombination [IsMulCommutative H]
    F :
    (cosetBasis (k := k) (H := H)).repr (cosetCombination F) = F := by
  simp [cosetBasis, cosetCombination]

theorem cosetCombination_single_single [IsMulCommutative H] q a :
    cosetCombination (Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
      (single ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
        mul_cosetRep_inv_mem q⟩ a)) = (single q a : MonoidAlgebra k Q) := by
  simp [cosetCombination, Finsupp.linearCombination_single, smul_def', groupRingIncl_single, MonoidAlgebra.single_mul_single]

theorem cosetBasis_repr_single [IsMulCommutative H] q a :
    (cosetBasis (k := k)).repr (single q a) =
      Finsupp.single (Quotient.mk (QuotientGroup.rightRel H) q)
        (single ⟨q * (cosetRep H (Quotient.mk (QuotientGroup.rightRel H) q))⁻¹,
          mul_cosetRep_inv_mem q⟩ a) := by
  rw [← cosetCombination_single_single (k := k) (H := H) q a, cosetBasis_repr_cosetCombination]

/-- The key compatibility, on the generators `single q a` of `k[Q]`. -/
theorem augH_cosetBasis_repr_single [H.Normal] [IsMulCommutative H] q a
    c :
    augH k H (cosetBasis.repr (single q a) c) =
      (quotRingHom k H (single q a)).coeff (cosetQuotEquiv H c) := by
  rw [cosetBasis_repr_single, quotRingHom_single]
  by_cases hc : c = Quotient.mk (QuotientGroup.rightRel H) q
  · simp_all
  · rw [Finsupp.single_apply, if_neg fun h => hc h.symm, map_zero, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg]
    intro h
    exact hc ((cosetQuotEquiv H).injective (by rw [cosetQuotEquiv_mk, h]))

/-- **The key compatibility.**  Reducing an element of `k[Q]` to `k[Q/H]` amounts to
applying the augmentation `k[H] → k` to each of its coordinates in the basis of coset
representatives. -/
theorem augH_cosetBasis_repr [H.Normal] [IsMulCommutative H] x
    c :
    augH k H (cosetBasis.repr x c) = (quotRingHom k H x).coeff (cosetQuotEquiv H c) := by
  -- both sides are additive in `x`, so it suffices to treat `x = single q a`
  set L : MonoidAlgebra k Q →+ k :=
    (augH k H).toAddMonoidHom.comp
      ((Finsupp.applyAddHom c).comp
        cosetBasis.repr.toLinearMap.toAddMonoidHom) with hL
  set M : MonoidAlgebra k Q →+ k :=
    (Finsupp.applyAddHom (cosetQuotEquiv H c)).comp
      (MonoidAlgebra.coeffAddEquiv.toAddMonoidHom.comp (quotRingHom k H).toAddMonoidHom) with hM
  have hLM : L = M := by
    refine MonoidAlgebra.addMonoidHom_ext ?_
    intro q a
    simp only [hL, hM, AddMonoidHom.coe_comp, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, Finsupp.applyAddHom_apply,
      RingHom.toAddMonoidHom_eq_coe]
    exact augH_cosetBasis_repr_single q a c
  have := congrArg (fun g : MonoidAlgebra k Q →+ k => g x) hLM
  exact this

variable (k H)

/-- A vector of elements of `k[Q]`, written in the `k[H]`-basis of coset representatives:
this exhibits `k[Q]^{(ι)}` as a free `k[H]`-module on `ι × (H \ Q)`. -/
def vecCoords ι [IsMulCommutative H] :
    (ι →₀ MonoidAlgebra k Q) ≃ₗ[MonoidAlgebra k H]
      ((ι × RightCosets H) →₀ MonoidAlgebra k H) :=
  (Finsupp.mapRange.linearEquiv cosetBasis.repr).trans
    (Finsupp.curryLinearEquiv (MonoidAlgebra k H)).symm

/-- A vector of elements of `k[Q/H]`, written in the `k`-basis `Q/H`, indexed through the
bijection between `Q/H` and the right cosets. -/
def redCoords ι [H.Normal] :
    (ι →₀ MonoidAlgebra k (Q ⧸ H)) ≃ₗ[k] ((ι × RightCosets H) →₀ k) :=
  (Finsupp.mapRange.linearEquiv
      ((MonoidAlgebra.coeffLinearEquiv k).trans
        (Finsupp.domLCongr (R := k) (cosetQuotEquiv H).symm))).trans
    (Finsupp.curryLinearEquiv k).symm

variable {k H}

@[simp] theorem vecCoords_apply [IsMulCommutative H] {ι : Type*} u
    i c :
    vecCoords k H ι u (i, c) = cosetBasis.repr (u i) c := rfl

@[simp] theorem redCoords_apply [H.Normal] {ι : Type*} w
    i c :
    redCoords k H ι w (i, c) = (w i).coeff (cosetQuotEquiv H c) := rfl

/-- **The commuting square.**  Reducing a vector over `k[Q]` to `k[Q/H]` is the same as
applying the augmentation `k[H] → k` to all its coordinates in the basis of coset
representatives. -/
theorem mapRange_augH_vecCoords [H.Normal] [IsMulCommutative H] {ι : Type*}
    u :
    Finsupp.mapRange (augH k H) (map_zero _) (vecCoords k H ι u) =
      redCoords k H ι (Finsupp.mapRange (quotRingHom k H) (map_zero _) u) := by
  ext ⟨i, c⟩ <;> · exact augH_cosetBasis_repr (u i) c

end

section
variable {α : Type*} [DecidableEq α]

/-! ### Fox derivatives (Remark 1) -/

/-- The integral group ring of the free group on `α`. -/
abbrev FreeGroupRing α := MonoidAlgebra ℤ (FreeGroup α)

/-- The image of a group element in the group ring. -/
def grp g := MonoidAlgebra.of ℤ (FreeGroup α) g

section

omit [DecidableEq α]

@[simp] theorem grp_one : grp (1 : FreeGroup α) = 1 := map_one _

theorem grp_mul (g h : FreeGroup α) : grp (g * h) = grp g * grp h := map_mul ..

@[simp] theorem grp_mul_grp_inv (g : FreeGroup α) : grp g * grp g⁻¹ = 1 := by
  rw [← grp_mul]; simp

@[simp] theorem grp_inv_mul_grp (g : FreeGroup α) : grp g⁻¹ * grp g = 1 := by
  rw [← grp_mul]; simp

end

/-- The `2 × 2` matrix attached to a generator in the construction of the `i`-th Fox
derivative: `![![x_k, δ_{ik}], ![0, 1]]`, as a unit of the matrix ring. -/
def foxGen (i : α) (k : α) :
    (Matrix (Fin 2) (Fin 2) (FreeGroupRing α))ˣ where
  val := !![grp (FreeGroup.of k), if i = k then 1 else 0; 0, 1]
  inv := !![grp (FreeGroup.of k)⁻¹, -(grp (FreeGroup.of k)⁻¹ * (if i = k then 1 else 0)); 0, 1]
  val_inv := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The homomorphism computing the `i`-th Fox derivative. -/
def foxHom (i : α) :=
  FreeGroup.lift (foxGen i)

/-- The Fox derivative `∂w/∂x_i` as an element of the integral group ring. -/
def fox i (w : FreeGroup α) :=
  (foxHom i w) 0 1

theorem foxHom_entries i w :
    (foxHom i w : Matrix (Fin 2) (Fin 2) (FreeGroupRing α)) 0 0 = grp w ∧
    (foxHom i w) 1 0 = 0 ∧
    (foxHom i w) 1 1 = 1 := by
  induction w <;> simp_all [foxHom, foxGen, FreeGroup.lift_apply_of, Units.inv_mk, Matrix.mul_apply, grp_mul]

@[simp] theorem fox_one i : fox i (1 : FreeGroup α) = 0 := rfl

/-- `∂x_k/∂x_i = δ_{ik}`. -/
@[simp] theorem fox_of (i k : α) : fox i (FreeGroup.of k) = if i = k then 1 else 0 := by
  simp [fox, foxHom, foxGen, FreeGroup.lift_apply_of]

/-- The product rule `∂(uv)/∂x_i = ∂u/∂x_i + u · ∂v/∂x_i`. -/
theorem fox_mul (i : α) u v :
    fox i (u * v) = fox i u + grp u * fox i v := by
  have hmul : (foxHom i (u * v) : Matrix (Fin 2) (Fin 2) (FreeGroupRing α))
      = (foxHom i u) *
        (foxHom i v) := by
    rw [map_mul]; rfl
  obtain ⟨h00, h10, h11⟩ := foxHom_entries i u
  have : fox i (u * v)
      = (foxHom i u) 0 0 * fox i v +
        (foxHom i u) 0 1 *
        (foxHom i v) 1 1 := by
    simp [fox, Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, h00, (foxHom_entries i v).2.2, mul_one, add_comm]
  rfl

theorem fox_inv (i : α) u :
    fox i u⁻¹ = -(grp u⁻¹ * fox i u) := by
  have h : 0 = fox i u + grp u * fox i u⁻¹ := by
    rw [← fox_mul]; simp
  have h' := eq_neg_of_add_eq_zero_right h.symm
  calc fox i u⁻¹ = grp u⁻¹ * (grp u * fox i u⁻¹) := by
        rw [← mul_assoc, grp_inv_mul_grp, one_mul]
    _ = -(grp u⁻¹ * fox i u) := by simp_all

/-- The augmentation `ℤ[F] → ℤ`. -/
def aug :=
  (MonoidAlgebra.lift ℤ ℤ (FreeGroup α) 1).toRingHom

omit [DecidableEq α] in
@[simp] theorem aug_grp (g : FreeGroup α) : aug (grp g) = 1 := by
  simp [aug, grp]

/-- Exponent sum of the generator `i` in a word, as a group homomorphism. -/
def expSum (i : α) :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (if i = k then (1 : ℤ) else 0)

@[simp] theorem expSum_of (i k : α) :
    Multiplicative.toAdd (expSum i (FreeGroup.of k)) = if i = k then 1 else 0 := by
  simp [expSum, FreeGroup.lift_apply_of]

/-- Augmenting the Fox derivative gives the exponent sum: this is the passage from the
Fox boundary of Remark 1 to the exponent-sum matrix `M` of (3.1). -/
theorem aug_fox (i : α) w :
    aug (fox i w) = Multiplicative.toAdd (expSum i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => simp
  | inv_of k h =>
      rw [fox_inv, map_neg, map_mul, aug_grp, one_mul, h, map_inv]
      simp
  | mul u v hu hv => simp [fox_mul, map_mul, hu, hv]

end

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-! ### Naturality of the Fox derivative under an inclusion of generators -/

/-- The ring homomorphism of group rings induced by a map of generating sets. -/
def freeRingMap (f : α → β) :=
  MonoidAlgebra.mapDomainRingHom ℤ (FreeGroup.map f)

omit [DecidableEq α] [DecidableEq β] in
@[simp] theorem freeRingMap_grp (f : α → β) w :
    freeRingMap f (grp w) = grp (FreeGroup.map f w) := MonoidAlgebra.mapDomain_single

/-- **Naturality of the Fox derivative.**  For an injective map of generating sets the
derivative of the image word with respect to the image generator is the image of the
derivative. -/
theorem fox_map (f : α → β) (hf : Function.Injective f) i w :
    fox (f i) (FreeGroup.map f w) = freeRingMap f (fox i w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k => by_cases h : i = k <;> simp [h, hf.eq_iff]
  | inv_of k ih =>
      rw [map_inv, fox_inv, fox_inv, map_neg, map_mul, ih, freeRingMap_grp, map_inv]
  | mul u v hu hv =>
      rw [map_mul, fox_mul, fox_mul, map_add, hu, hv, map_mul, freeRingMap_grp]

omit [DecidableEq α] in
/-- The derivative of an old word with respect to a new generator vanishes. -/
theorem fox_map_of_not_mem_range f {b : β} (hb : ∀ i, b ≠ f i) (w : FreeGroup α) :
    fox b (FreeGroup.map f w) = 0 := by
  induction w <;> simp_all [fox_inv, fox_mul]

end

variable {α : Type*} [DecidableEq α]

/-! ### The Fox derivative as a linear map on the group ring -/

/-- The linear extension `D_i : ℤ[F] → ℤ[F]` of the Fox derivative `∂/∂x_i`. -/
def foxLin (i : α) :=
  (Finsupp.linearCombination ℤ fun g => fox i g).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[simp] theorem foxLin_single (i : α) g n :
    foxLin i (single g n) = n • fox i g :=
  Finsupp.linearCombination_single ℤ n g

omit [DecidableEq α] in
theorem grp_eq_single g : (grp g : FreeGroupRing α) = single g 1 := rfl

@[simp] theorem foxLin_grp (i : α) g : foxLin i (grp g) = fox i g := by
  simp [grp_eq_single, foxLin_single]

section

omit [DecidableEq α]

theorem single_eq_smul_grp g n :
    (single g n : FreeGroupRing α) = n • grp g := by
  simp [grp_eq_single]

@[simp] theorem aug_single g n :
    aug (single g n : FreeGroupRing α) = n := by
  simp [single_eq_smul_grp, aug_grp]

end

/-- The Leibniz rule for the linear extension of the Fox derivative. -/
theorem foxLin_mul (i : α) a b :
    foxLin i (a * b) = aug b • foxLin i a + a * foxLin i b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, map_add, smul_add, add_mul]
      abel
  | single g n =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add b₁ b₂ h₁ h₂ =>
          rw [mul_add, map_add, h₁, h₂, map_add, map_add, add_smul, mul_add]
          abel
      | single h m =>
          rw [MonoidAlgebra.single_mul_single, foxLin_single, foxLin_single, foxLin_single,
            aug_single, fox_mul, single_eq_smul_grp, smul_mul_assoc, smul_smul]
          simp only [smul_add, zsmul_eq_mul, Int.cast_mul, mul_assoc]
          rw [← mul_assoc (m : FreeGroupRing α), (Int.cast_commute m (grp g)).eq, mul_assoc]
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← Int.cast_mul, ← Int.cast_mul, mul_comm]

end

section

open Finset
variable {G : Type*} [Group G]

/-! ### The requirements of Section 2 are finitely determined -/

/-- The reduction of `x ∈ ℤ[G]` to `ℤ[G/N]` is zero: inside every coset of `N` the
coefficients of `x` add up to zero. -/
def VanishesMod (N : Subgroup G) (x : G →₀ ℤ) :=
  ∀ g : G, ∑ h ∈ x.support.filter fun h => h * g⁻¹ ∈ N, x h = 0

variable {I J : Type*}

/-- The `i`-th coordinate of the Fox boundary of the coefficient vector `v`, with respect
to the boundary data `b i j = ∂r_j/∂x_i` read in the group ring. -/
def foxBoundary (b : I → J → MonoidAlgebra ℤ G)
    (v : J →₀ MonoidAlgebra ℤ G) i :=
  ∑ j ∈ v.support, v j * b i j

/-- The requirement (2.2) attached to the coefficient vector `v`: if the reduced boundary
of `v` vanishes, then the reduced `v` vanishes. -/
def FoxSat (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    N :=
  (∀ i : I, VanishesMod N (foxBoundary b v i).coeff) → ∀ j : J, VanishesMod N (v j).coeff

end

section
variable {α : Type*} [DecidableEq α]

/-- The group element read by one oriented letter. -/
def foxWordLetter (p : α × Bool) :=
  if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹

/-- The signed contribution of an oriented generator edge to its Fox coordinate. -/
def foxWordIncidence i (p : α × Bool) :=
  if i = p.1 then (if p.2 then 1 else -grp (FreeGroup.of p.1)⁻¹) else 0

omit [DecidableEq α] in
theorem fox_mk_single_letter (p : α × Bool) :
    FreeGroup.mk [p] = foxWordLetter p := by
  obtain ⟨a, b⟩ := p
  cases b
  · rfl
  · rfl

theorem fox_letter_incidence (i : α) p :
    fox i (foxWordLetter p) = foxWordIncidence i p := by
  obtain ⟨a, b⟩ := p
  cases b <;> by_cases h : i = a <;>
    simp [foxWordLetter, foxWordIncidence, fox_inv, h]

/-- The actual signed edge sum of a word path, starting at the translate `g`.
Negative letters contribute at the terminal generator coordinate. -/
def foxWordPathBoundary (i : α) (g : FreeGroup α) :
    List (α × Bool) → FreeGroupRing α
  | [] => 0
  | p :: l => grp g * foxWordIncidence i p +
      foxWordPathBoundary i (g * foxWordLetter p) l

/-- The signed edge sum equals the translated Fox derivative of the actual word. -/
theorem foxWordPathBoundary_eq (i : α) g l :
    foxWordPathBoundary i g l = grp g * fox i (FreeGroup.mk l) := by
  induction l generalizing g with
  | nil => simp [foxWordPathBoundary, ← FreeGroup.one_eq_mk]
  | cons p l ih =>
    have hm : FreeGroup.mk (p :: l) = foxWordLetter p * FreeGroup.mk l := by
      rw [← fox_mk_single_letter, FreeGroup.mul_mk]
      rfl
    simp_all [foxWordPathBoundary, fox_mul, fox_letter_incidence, grp_mul, mul_add, mul_assoc]

/-- At the identity vertex, the word edge sum is exactly the Fox boundary entry. -/
theorem foxWordPathBoundary_one (i : α) l :
    foxWordPathBoundary i 1 l = fox i (FreeGroup.mk l) := by
  simp [foxWordPathBoundary_eq, grp_one]

/-- The actual Fox word boundary is its finite signed-prefix sum. -/
theorem foxWordPathBoundary_prefix_sum (i : α) g
    l :
    foxWordPathBoundary i g l =
      ∑ k : Fin l.length, grp (g * FreeGroup.mk (l.take k.val)) *
        foxWordIncidence i l[k.val] := by
  induction l generalizing g with
  | nil => simp [foxWordPathBoundary]
  | cons p l ih =>
    rw [foxWordPathBoundary, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, ← FreeGroup.one_eq_mk, mul_one,
      List.getElem_cons_zero, Fin.val_succ, List.take_succ_cons, List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hm : FreeGroup.mk (p :: l.take k.val) =
        foxWordLetter p * FreeGroup.mk (l.take k.val) := by
      rw [← fox_mk_single_letter, FreeGroup.mul_mk]
      rfl
    rw [hm, mul_assoc]

/-- The actual Fox derivative is the finite signed-prefix sum at the identity. -/
theorem fox_mk_prefix_sum (i : α) l :
    fox i (FreeGroup.mk l) =
      ∑ k : Fin l.length, grp (FreeGroup.mk (l.take k.val)) *
        foxWordIncidence i l[k.val] := by
  simpa [foxWordPathBoundary_one] using foxWordPathBoundary_prefix_sum i 1 l

end

/-! ### Group rings of torsion-free abelian groups are integral domains -/

/-- **A torsion-free abelian group has unique sums.**  Two nonempty finite subsets always
contain a pair whose sum is achieved only once. -/
theorem uniqueSums_of_isAddTorsionFree A [AddCommGroup A] [IsAddTorsionFree A] :
    UniqueSums A := by
  constructor
  intro S T hS hT
  -- the finitely generated subgroup containing both finite sets
  set G : AddSubgroup A := AddSubgroup.closure (S ∪ T : Finset A) with hG
  haveI : AddGroup.FG G := by
    rw [hG]; exact AddGroup.closure_finset_fg (S ∪ T)
  haveI : Module.Finite ℤ G := inferInstance
  haveI := Function.Injective.isAddTorsionFree
    (f := AddSubgroup.subtype G) Subtype.val_injective
  haveI : Module.IsTorsionFree ℤ G := inferInstance
  haveI : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'
  haveI :=
    TwoUniqueSums.of_injective_addHom
      (Module.Free.chooseBasis ℤ G).repr.toLinearMap.toAddMonoidHom.toAddHom
      (Module.Free.chooseBasis ℤ G).repr.injective inferInstance
  haveI : UniqueSums G := inferInstance
  -- pull the two finite sets back into the subgroup
  have hSG : ∀ a ∈ S, a ∈ G := fun a ha =>
    AddSubgroup.subset_closure (by simp [ha])
  have hTG : ∀ b ∈ T, b ∈ G := fun b hb =>
    AddSubgroup.subset_closure (by simp [hb])
  set S' : Finset G := S.subtype (· ∈ G) with hS'
  set T' : Finset G := T.subtype (· ∈ G) with hT'
  have hS'ne : S'.Nonempty := by
    obtain ⟨a, ha⟩ := hS
    exact ⟨⟨a, hSG a ha⟩, by simpa [hS', Finset.mem_subtype] using ha⟩
  have hT'ne : T'.Nonempty := by
    obtain ⟨b, hb⟩ := hT
    exact ⟨⟨b, hTG b hb⟩, by simpa [hT', Finset.mem_subtype] using hb⟩
  obtain ⟨a0, ha0, b0, hb0, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty hS'ne hT'ne
  refine ⟨a0, by simpa [hS', Finset.mem_subtype] using ha0,
    b0, by simpa [hT', Finset.mem_subtype] using hb0, ?_⟩
  intro a b ha hb hab
  have ha' : ⟨a, hSG a ha⟩ ∈ S' := by simpa [hS', Finset.mem_subtype] using ha
  have hb' : ⟨b, hTG b hb⟩ ∈ T' := by simpa [hT', Finset.mem_subtype] using hb
  have : ((⟨a, hSG a ha⟩ : G) + ⟨b, hTG b hb⟩) = a0 + b0 := Subtype.ext (by simpa using hab)
  obtain ⟨h1, h2⟩ := huniq ha' hb' this
  exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

/-- **A torsion-free abelian group has unique products** (multiplicative form). -/
theorem uniqueProds_of_isMulTorsionFree H [CommGroup H] [IsMulTorsionFree H] :
    UniqueProds H := by
  haveI : IsAddTorsionFree (Additive H) := inferInstance
  haveI := uniqueSums_of_isAddTorsionFree (Additive H)
  exact UniqueProds.of_injective_mulHom (MulEquiv.multiplicativeAdditive H).symm.toMonoidHom.toMulHom (MulEquiv.multiplicativeAdditive H).symm.injective inferInstance

/-- **The group ring of a torsion-free abelian group over an integral domain is an integral
domain.**  This is the hypothesis on the coefficient ring `k[H]` used in Lemma 2.1, for
`k = ℤ` and `k = 𝔽ₚ`. -/
theorem monoidAlgebra_isDomain k [CommRing k] [IsDomain k]
    H [CommGroup H] [IsMulTorsionFree H] :
    IsDomain (MonoidAlgebra k H) := by
  haveI := uniqueProds_of_isMulTorsionFree H
  infer_instance

section

open Function
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]

/-! ### The universal-coefficient input of Section 2 -/

/-- `f` is *injective modulo `n`*: whenever `f u` is divisible by `n`, already `u` is.
For maps between free modules this is injectivity of the reduction `f ⊗ ℤ/n`. -/
def LiftsMod (f : U →+ V) (n : ℕ) :=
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
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hn1
        obtain ⟨m, rfl⟩ := hdvd
        exact ⟨p, hp, m, rfl⟩
      have hm : m ≠ 0 := by rintro rfl; simp at hn
      have hpos := hp.ne_zero
      obtain ⟨u, hu⟩ := hx
      -- `p` divides `f u`, hence `u`
      obtain ⟨u', hu'⟩ := hmod p hp u ⟨m • x, by rw [hu, mul_smul]⟩
      have hmx : m • x = f u' := by
        refine IsAddTorsionFree.nsmul_right_injective hpos ?_
        show p • (m • x) = p • f u'
        rw [← mul_smul, ← hu, hu', map_nsmul]
      have : m • x ∈ f.range := ⟨u', hmx.symm⟩
      rcases eq_or_ne m 1 with rfl | hm1
      · simpa using this
      · refine ih m ?_ hm x this
        have h2 := hp.two_le
        have hm' := Nat.pos_of_ne_zero hm
        nlinarith

/-! ### The Fox complex -/

/-- Finitely supported functions into a torsion-free group are torsion free. -/
instance isAddTorsionFree_finsupp {α : Type*} {A : Type*} [AddCommGroup A]
    [IsAddTorsionFree A] : IsAddTorsionFree (α →₀ A) := by
  constructor
  intro n hn a b hab <;> simp_all

/-- Group rings over `ℤ` are torsion free as additive groups. -/
instance isAddTorsionFree_monoidAlgebra {Q : Type*} [Monoid Q] :
    IsAddTorsionFree (MonoidAlgebra ℤ Q) :=
  by
    constructor
    intro n hn a b hab
    let e := (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := Q)).toAddMonoidHom
    have hc : n • a.coeff = n • b.coeff := calc
      _ = e (n • a) := (map_nsmul e n a).symm
      _ = e (n • b) := congrArg e hab
      _ = _ := map_nsmul e n b
    simpa using IsAddTorsionFree.nsmul_right_injective hn hc

end

/-! ### The extension steps of rule 1 preserve the Cockcroft property -/

open MonoidAlgebra in
variable {α : Type u} {J : Type u} in
/-- The augmentation is unchanged by pushing coefficients along a homomorphism of groups. -/
theorem augQ_mapDomain {G G' : Type*} [Group G] [Group G'] f
    x :
    (MonoidAlgebra.lift ℤ ℤ G' 1).toRingHom (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = (MonoidAlgebra.lift ℤ ℤ G 1).toRingHom x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g m =>
      simp

end FiniteChains

namespace MonoidAlgebra

variable {R M N P : Type*} [Semiring R]

/-- Composition of coefficient reindexing for the wrapped group algebra. -/
theorem mapDomain_comp f (g : N → P) (x : MonoidAlgebra R M) :
    mapDomain (g ∘ f) x = mapDomain g (mapDomain f x) := by
  apply coeff_injective
  exact Finsupp.mapDomain_comp

@[simp] theorem mapDomain_id (x : MonoidAlgebra R M) : mapDomain id x = x := by
  apply coeff_injective
  exact Finsupp.mapDomain_id

end MonoidAlgebra
