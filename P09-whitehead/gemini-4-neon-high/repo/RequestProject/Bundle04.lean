module

public import RequestProject.Bundle03
public import Mathlib
public import RequestProject.Bundle00
public import RequestProject.Bundle02
public import RequestProject.Bundle01

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v

namespace FiniteChains
section
variable {I : Type u} {H : Type v} [Group H]
def expVecHom : FreeGroup I →* Multiplicative (I →₀ ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))

@[simp] theorem expVecHom_of (i : I) :
    Multiplicative.toAdd (expVecHom (FreeGroup.of i)) = Finsupp.single i (1 : ℤ) := by
  simp [expVecHom, FreeGroup.lift_apply_of]

/-- The column of the exponent-sum matrix belonging to the relator `r j`. -/
def expCol {J : Type*} (r : J → FreeGroup I) (j : J) : I →₀ ℤ :=
  Multiplicative.toAdd (expVecHom (r j))

/-- The two descriptions of the exponent vector of a word agree. -/
theorem expCol_eq_expVec [DecidableEq I] {J : Type*} (r : J → FreeGroup I) j :
    expCol r j = expVec (r j) := by
  have h : ∀ w : FreeGroup I, Multiplicative.toAdd (expVecHom w) = expVec w := by aesop
  exact h (r j)

section Commuting

variable (u : I → H) (hu : ∀ i k, Commute (u i) (u k))

include hu in
theorem commClosure_comm : ∀ x ∈ Set.range u, ∀ y ∈ Set.range u, x * y = y * x := by aesop

end Commuting

/-- **The elimination step.**  Let the elements `u i` of a group commute pairwise, let each
word `r j` map to `1`, and let the exponent vectors of the `r j` span `ℤ^{(I)}`.  Then every
`u i` is trivial. -/
theorem eq_one_of_expCol_surjective {J : Type*} (u : I → H) (hu : ∀ i k, Commute (u i) (u k))
    (r : J → FreeGroup I) (hrel : ∀ j, FreeGroup.lift u (r j) = 1)
    (hsurj : Function.Surjective (Finsupp.linearCombination ℤ (expCol r))) :
    ∀ i, u i = 1 := by
  classical
  set S := Set.range u with hS
  letI : CommGroup (Subgroup.closure S) :=
    Subgroup.closureCommGroupOfComm (k := S) (fun a ha b hb _ => commClosure_comm u hu a ha b hb)
  set U : I → Subgroup.closure S := fun i => ⟨u i, Subgroup.subset_closure ⟨i, rfl⟩⟩ with hU
  -- the additive homomorphism `ℤ^{(I)} → A` sending `e_i` to `U i`
  set g :=
    Finsupp.liftAddHom fun i =>
      zmultiplesHom (Additive (Subgroup.closure S)) (Additive.ofMul (U i)) with hg
  have hg_single : ∀ (i : I) (n : ℤ),
      Additive.toMul (g (Finsupp.single i n)) = U i ^ n := by
    intro i n
    rw [hg, Finsupp.liftAddHom_apply_single]
    rfl
  -- the same map, read multiplicatively
  set Gm : Multiplicative (I →₀ ℤ) →* Subgroup.closure S :=
    { toFun := fun m => Additive.toMul (g (Multiplicative.toAdd m))
      map_one' := by simp
      map_mul' := fun m₁ m₂ => by
        show Additive.toMul (g (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) = _
        rw [map_add]
        rfl } with hGm
  -- a word in pairwise commuting elements only depends on its exponent vector
  have key : Gm.comp expVecHom = FreeGroup.lift U := by aesop
  have hsub : ∀ w, ((FreeGroup.lift U w : Subgroup.closure S) : H)
      = FreeGroup.lift u w := by
    intro w
    have : ((Subgroup.closure S).subtype).comp (FreeGroup.lift U) = FreeGroup.lift u := by aesop
    exact congrArg (fun f => f w) this
  -- hence `g` kills every exponent vector of a relator
  have hcol : ∀ j, g (expCol r j) = 0 := by
    intro j
    have h1 : FreeGroup.lift U (r j) = 1 := by aesop
    have h2 : Gm (expVecHom (r j)) = 1 := by
      rw [← MonoidHom.comp_apply, key, h1]
    have : Additive.toMul (g (expCol r j)) = 1 := h2
    simpa [expCol] using this
  -- and therefore the whole image of the exponent matrix
  have hzero : ∀ c, g (Finsupp.linearCombination ℤ (expCol r) c) = 0 := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [AddMonoidHom.map_zsmul, hcol j, smul_zero]
  intro i
  obtain ⟨c, hc⟩ := hsurj (Finsupp.single i 1)
  have h0 : g (Finsupp.single i (1 : ℤ)) = 0 := by rw [← hc]; exact hzero c
  simp_all
end

section
variable (k : Type*) [CommRing k] {G : Type*} [Group G] {I J : Type*}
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
    intro i hi
    simp only [ne_eq] at hi
    have hb : b i j ≠ 0 := fun h => hi (by rw [h, map_zero])
    simpa using hb)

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
    boundaryMapK k b hcol M u i = ∑ j ∈ u.support, u j * quotRingHom k M (b i j) := by simp [boundaryMapK, Finsupp.linearCombination_apply, Finsupp.sum]

theorem boundaryMapK_single (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] (j : J) :
    boundaryMapK k b hcol M (Finsupp.single j (1 : MonoidAlgebra k (G ⧸ M)))
      = boundaryColK k b hcol M j := by
  rw [boundaryMapK, Finsupp.linearCombination_single, one_smul]

variable (k) in
/-- The `i`-th coordinate of the Fox boundary of the coefficient vector `v`, over `k`. -/
def foxBoundaryK (b : I → J → MonoidAlgebra k G)
    (v : J →₀ MonoidAlgebra k G) (i : I) : MonoidAlgebra k G :=
  ∑ j ∈ v.support, v j * b i j

theorem boundaryMapK_redVecK (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal]
    (v : J →₀ MonoidAlgebra k G) (i : I) :
    boundaryMapK k b hcol M (redVecK k M v) i = quotRingHom k M (foxBoundaryK k b v i) := by
  have hsupp : (redVecK k M v).support ⊆ v.support := by
    intro j hj
    simp at hj ⊢
    intro h
    exact hj (by rw [h, map_zero])
  rw [boundaryMapK_apply_coord, foxBoundaryK, map_sum,
    Finset.sum_congr rfl (fun j (_ : j ∈ v.support) => map_mul (quotRingHom k M) (v j) (b i j))]
  refine Finset.sum_subset hsupp ?_
  simp_all

/-- Reduction of coefficient vectors is surjective. -/
theorem quotRingHomK_surjective (M : Subgroup G) [M.Normal] :
    Function.Surjective (quotRingHom k M) := by
  intro y
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (M := k) (QuotientGroup.mk'_surjective M) y.coeff
  exact ⟨MonoidAlgebra.ofCoeff x, MonoidAlgebra.coeff_injective hx⟩

/-- Every vector over `k[G/M]` lifts to a vector over `k[G]`. -/
theorem exists_liftK (M : Subgroup G) [M.Normal] (u : J →₀ MonoidAlgebra k (G ⧸ M)) :
    ∃ v, redVecK k M v = u := by
  classical
  choose lift hlift using quotRingHomK_surjective (k := k) (G := G) M
  refine ⟨Finsupp.mapRange (fun y => if y = 0 then 0 else lift y) (by simp) u, ?_⟩
  refine Finsupp.ext fun j => ?_
  simp
  grind

/-- **Lemma 2.1 for a pair of normal subgroups, over an arbitrary domain of
coefficients.**  If `C ≤ N` are normal subgroups of `G` with `N/C` torsion-free abelian,
then injectivity of the boundary reduced modulo `N` implies injectivity of the boundary
reduced modulo `C`. -/
theorem injective_boundaryMapK_of_injective [IsDomain k] (b : I → J → MonoidAlgebra k G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (C N : Subgroup G) [C.Normal] [N.Normal]
    (hCN : C ≤ N)
    [IsMulCommutative (N.map (QuotientGroup.mk' C))]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' C))]
    (h : Function.Injective (boundaryMapK k b hcol N)) :
    Function.Injective (boundaryMapK k b hcol C) := by
  set H := N.map (QuotientGroup.mk' C) with hH
  set e := QuotientGroup.quotientQuotientEquivQuotient C N hCN with he
  set E : MonoidAlgebra k ((G ⧸ C) ⧸ H) →+* MonoidAlgebra k (G ⧸ N) :=
    MonoidAlgebra.mapDomainRingHom k e.toMonoidHom with hE
  -- the two reductions of `k[G]` agree
  have L1 : ∀ x,
      E (quotRingHom k H (quotRingHom k C x)) = quotRingHom k N x := by
    intro x
    have key : (E.comp ((quotRingHom k H).comp (quotRingHom k C)) : MonoidAlgebra k G →+* _)
        = quotRingHom k N := by
      apply MonoidAlgebra.ringHom_ext
      · simp_all
      · aesop
    exact congrArg (fun f => f x) key
  have hEinj : Function.Injective E :=
    fun _ _ h => MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective (M := k) e.injective (congrArg MonoidAlgebra.coeff h))
  have hEv : Function.Injective (Finsupp.mapRange (α := J) E (map_zero _)) :=
    Finsupp.mapRange_injective E (map_zero _) hEinj
  -- the columns correspond
  have hcolumn : ∀ j,
      Finsupp.mapRange E (map_zero _)
          (reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) =
        boundaryColK k b hcol N j := by
    intro j
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.mapRange_apply, reduceVecQ_apply, boundaryColK_apply,
      boundaryMapK_single, boundaryColK_apply]
    exact L1 (b i j)
  -- the square: reduction over `k[Q]` corresponds to reduction modulo `N`
  have hsq : ∀ w,
      Finsupp.mapRange E (map_zero _) (reduceLinQ k H (boundaryMapK k b hcol C) w) =
        boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | single j y =>
        have hsmul : Finsupp.mapRange E (map_zero _)
            (y • reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) =
            E y • Finsupp.mapRange E (map_zero _)
              (reduceVecQ k H (boundaryMapK k b hcol C (Finsupp.single j 1))) := by
          refine Finsupp.ext fun i => ?_
          simp
        simp_all [reduceLinQ_single, Finsupp.mapRange_single, boundaryMapK, Finsupp.linearCombination_single]
    | _ => simp_all [map_add, Finsupp.mapRange_add]
  -- the reduced map is injective, so Lemma 2.1 applies
  have hred : Function.Injective (reduceLinQ k H (boundaryMapK k b hcol C)) := by
    intro w z hwz
    refine hEv ?_
    have h1 : boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) w) =
        boundaryMapK k b hcol N (Finsupp.mapRange E (map_zero _) z) := by
      rw [← hsq w, ← hsq z, hwz]
    exact h h1
  exact injective_of_reduceLinQ_injective (boundaryMapK k b hcol C) hred
end

section
variable {V : Type} [Fintype V] [DecidableEq V] [LinearOrder V]
def preferCutFace (p : Cube V × (Cube V ⊕ Finset V)) :
    Cube V × (Cube V ⊕ Finset V) := by
  classical
  exact if p.1 = posCube (freeSet p.1) then (p.1, Sum.inr (freeSet p.1)) else p

def preferCutFaces (lp : List (Cube V × (Cube V ⊕ Finset V))) :=
  lp.map preferCutFace

theorem preferCutFaces_positive_pair {lp : List (Cube V × (Cube V ⊕ Finset V))}
    {p : Cube V × (Cube V ⊕ Finset V)} (hp : p ∈ preferCutFaces lp)
    (hpos : p.1 = posCube (freeSet p.1)) : p.2 = Sum.inr (freeSet p.1) := by
  obtain ⟨r, _, he⟩ := List.mem_map.mp hp
  subst p
  by_cases hr : r.1 = posCube (freeSet r.1)
  · simp [preferCutFace, if_pos hr]
  · have hbad : r.1 = posCube (freeSet r.1) := by
      simpa [Collapse.IsPairCollapse,preferCutFace, if_neg hr] using hpos
    exact False.elim (hr hbad)

theorem preferCutFaces_isPairCollapse {L : ASC V}
    {lp : List (Cube V × (Cube V ⊕ Finset V))} {S : Finset (Cube V)}
    (hS : S ⊆ topCubes L) (h : Collapse.IsPairCollapse (spineInc L) lp S) :
    Collapse.IsPairCollapse (spineInc L) (preferCutFaces lp) S := by
  induction lp generalizing S with
  | nil => exact h
  | cons p lp ih =>
    have ht := mem_topCubes.mp (hS h.1)
    have hrest := ih (fun t ht => hS (Finset.mem_of_mem_erase ht)) h.2.2
    by_cases hp : p.1 = posCube (freeSet p.1)
    · simp [preferCutFaces, List.map_cons, preferCutFace, if_pos hp]
      refine ⟨h.1, ?_, hrest⟩
      change spineInc L (Sum.inr (freeSet p.1)) ∩ S = {p.1}
      rw [spineInc, if_pos ht, ← hp]
      exact Finset.singleton_inter_of_mem h.1
    · simp_all [Collapse.IsPairCollapse, preferCutFaces, List.map_cons, preferCutFace]

/-- The oriented chain certificate is determined by the actual free-face incidences. -/
theorem spine_pair_chainCollapse {L}
    {lp} {S}
    (hS : S ⊆ topCubes L) (h : Collapse.IsPairCollapse (spineInc L) lp S) :
    CollapseChain.IsChainCollapse (cubeBdry (V := V)) lp := by
  apply h.chainCollapse (tops := topCubes L) ?_ ?_ hS
  · intro t ht f htf
    cases f with
    | inl g =>
      by_cases hg : (freeSet g).card = 2
      · rw [spineInc, if_pos hg] at htf
        rcases cubeBdry_inl_eq_unit htf with hh | hh <;> rw [hh] <;> simp
      · simp_all [spineInc]
    | inr σ =>
      by_cases hσ : IsTri L σ
      · rw [spineInc, if_pos hσ, Finset.mem_singleton] at htf
        subst t
        rw [cubeBdry_inr_eq_neg_one hσ.2]
        simp
      · simp_all [spineInc]
  · intro t ht f htf
    cases f with
    | inl g =>
      apply cubeBdry_inl_eq_zero ht
      intro hg
      have hcard : (freeSet g).card = 2 := by
        obtain ⟨j, hj, _, he⟩ := mem_cofaces.mp hg
        have hfree : freeSet t = insert j (freeSet g) := by simp_all [freeSet_update_free]
        have htop := (mem_topCubes.mp ht).2
        rw [hfree, Finset.card_insert_of_notMem (by simpa [mem_freeSet] using hj)] at htop
        omega
      simp_all [spineInc]
    | inr σ =>
      apply cubeBdry_inr_eq_zero
      intro he
      have hσ : IsTri L σ := by simpa [he] using mem_topCubes.mp ht
      simp_all [spineInc]

theorem preferCutFaces_isChainCollapse {L : ASC V}
    {lp : List (Cube V × (Cube V ⊕ Finset V))} {S : Finset (Cube V)}
    (hS : S ⊆ topCubes L) (h : Collapse.IsPairCollapse (spineInc L) lp S) :
    CollapseChain.IsChainCollapse (cubeBdry (V := V)) (preferCutFaces lp) :=
  spine_pair_chainCollapse hS (preferCutFaces_isPairCollapse hS h)
end

end FiniteChains

section
/-!
# The requirements pass to the commutator subgroup (Lemma 2.1 in the paper's application)

Section 2 applies Lemma 2.1 with `Q = G/[N,N]`, `H = N/[N,N]` and `f = ∂_{2,[N,N]}` to
conclude that, if the requirements (2.2) hold for a normal subgroup `N` and `N/[N,N]` is
torsion free, then they also hold for `[N,N]`.

This file carries out that application.  The requirements are the ones formalized in
`RequestProject/FoxRequirement.lean`, and the algebraic input is the unconditional Lemma 2.1
of `RequestProject/LemmaTwoOne.lean`.
-/

open scoped commutatorElement


namespace FiniteChains

open MonoidAlgebra

variable {G : Type*} [Group G] {I J : Type*}

/-- Coefficientwise reduction of a vector over `ℤ[G]` to a vector over `ℤ[G/M]`. -/
def redVec (M : Subgroup G) [M.Normal] (v : J →₀ MonoidAlgebra ℤ G) :
    J →₀ MonoidAlgebra ℤ (G ⧸ M) :=
  redVecK ℤ M v

@[simp] theorem redVec_apply (M : Subgroup G) [M.Normal] (v : J →₀ MonoidAlgebra ℤ G) (j : J) :
    redVec M v j = quotRingHom ℤ M (v j) := rfl



/-- The Fox boundary `∂_{2,M}` as a map of free left `ℤ[G/M]`-modules. -/
def boundaryMap (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] :
    (J →₀ MonoidAlgebra ℤ (G ⧸ M)) →ₗ[MonoidAlgebra ℤ (G ⧸ M)]
      (I →₀ MonoidAlgebra ℤ (G ⧸ M)) :=
  boundaryMapK ℤ b hcol M

theorem boundaryMap_apply_coord (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal]
    (u : J →₀ MonoidAlgebra ℤ (G ⧸ M)) (i : I) :
    boundaryMap b hcol M u i = ∑ j ∈ u.support, u j * quotRingHom ℤ M (b i j) :=
  boundaryMapK_apply_coord b hcol M u i

theorem boundaryMap_redVec (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal]
    (v : J →₀ MonoidAlgebra ℤ G) (i : I) :
    boundaryMap b hcol M (redVec M v) i = quotRingHom ℤ M (foxBoundary b v i) :=
  boundaryMapK_redVecK b hcol M v i

/-- Reduction of `x ∈ ℤ[G]` vanishes exactly when, inside every coset of `M`, the
coefficients of `x` add up to zero. -/
theorem vanishesMod_iff_quotRingHom_eq_zero (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) :
    VanishesMod M x.coeff ↔ quotRingHom ℤ M x = 0 := by
  classical
  have hval : ∀ g : G, (quotRingHom ℤ M x).coeff ((g : G ⧸ M)) =
      ∑ h ∈ x.coeff.support.filter (fun h => h * g⁻¹ ∈ M), x.coeff h := by
    intro g
    show (Finsupp.mapDomain (QuotientGroup.mk' M) x.coeff) (g : G ⧸ M) = _
    rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finsupp.single_apply]
    congr 1
    simp
    rw [QuotientGroup.eq]
    constructor
    · intro hh
      have h1 : g⁻¹ * h ∈ M := by simpa using M.inv_mem hh
      have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ h1 h
      have hgr : h * (g⁻¹ * h) * h⁻¹ = h * g⁻¹ := by group
      rwa [hgr] at h2
    · intro hh
      have h1 : g * h⁻¹ ∈ M := by simpa using M.inv_mem hh
      have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ h1 h⁻¹
      have hgr : h⁻¹ * (g * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * g := by group
      rwa [hgr] at h2
  constructor
  · intro h
    ext q
    induction q using QuotientGroup.induction_on with
    | H g => aesop
  · intro h g
    rw [← hval g, h]
    simp

/-- Every vector over `ℤ[G/M]` lifts to a vector over `ℤ[G]`. -/
theorem exists_lift (M : Subgroup G) [M.Normal] (u : J →₀ MonoidAlgebra ℤ (G ⧸ M)) :
    ∃ v, redVec M v = u := exists_liftK M u

/-- The requirements attached to all coefficient vectors hold at `M` exactly when the
reduced boundary map is injective. -/
theorem forall_foxSat_iff_injective (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] :
    (∀ v, FoxSat b v M) ↔
      Function.Injective (boundaryMap b hcol M) := by
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨v, rfl⟩ := exists_lift M u
    have hbd : ∀ i, VanishesMod M (foxBoundary b v i).coeff := by
      intro i
      rw [vanishesMod_iff_quotRingHom_eq_zero, ← boundaryMap_redVec b hcol M v i, hu]
      rfl
    have hv := h v hbd
    refine Finsupp.ext fun j => ?_
    rw [redVec_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact (vanishesMod_iff_quotRingHom_eq_zero M (v j)).1 (hv j)
  · intro h v hbd j
    rw [vanishesMod_iff_quotRingHom_eq_zero]
    have hu : boundaryMap b hcol M (redVec M v) = 0 := by
      refine Finsupp.ext fun i => ?_
      rw [boundaryMap_redVec, Finsupp.coe_zero, Pi.zero_apply]
      exact (vanishesMod_iff_quotRingHom_eq_zero M _).1 (hbd i)
    have hz : redVec M v = 0 := h (by rw [hu, map_zero])
    have := congrArg (fun w => w j) hz
    simpa using this

/-- The image of `N` in `G/[N,N]`, that is `N/[N,N]`, is abelian. -/
instance isMulCommutative_map_commutator (N : Subgroup G) [N.Normal] :
    IsMulCommutative (N.map (QuotientGroup.mk' ⁅N, N⁆)) := by
  constructor
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨n, hn, rfl⟩ := hx
  obtain ⟨m, hm, rfl⟩ := hy
  apply Subtype.ext
  show (QuotientGroup.mk' ⁅N, N⁆ n) * (QuotientGroup.mk' ⁅N, N⁆ m)
      = (QuotientGroup.mk' ⁅N, N⁆ m) * (QuotientGroup.mk' ⁅N, N⁆ n)
  rw [← map_mul, ← map_mul]
  simp only [QuotientGroup.mk'_apply, QuotientGroup.eq]
  have hgr : (n * m)⁻¹ * (m * n) = ⁅m⁻¹, n⁻¹⁆ := by group
  simp_all [Subgroup.commutator_mem_commutator]

/-- **The requirements pass to the commutator subgroup.**  If every requirement (2.2) holds
for the normal subgroup `N` and `N/[N,N]` is torsion free, then every requirement holds for
`[N,N]`. -/
theorem foxSat_commutator (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (N : Subgroup G) [N.Normal]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))]
    (h : ∀ v, FoxSat b v N) :
    ∀ v, FoxSat b v ⁅N, N⁆ := by
  rw [forall_foxSat_iff_injective b hcol]
  exact injective_boundaryMapK_of_injective b hcol ⁅N, N⁆ N (Subgroup.commutator_le_left N N)
    ((forall_foxSat_iff_injective b hcol N).1 h)

end FiniteChains
end

namespace FiniteChains
section
variable {G : Type u} [Group G] {I J : Type u}
theorem mapDomainRingHom_comp_apply {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : B →* C) x :
    MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) x := by simp

/-! ### The cell-level data of a chain of two-complexes -/

variable (b : I → J → MonoidAlgebra ℤ G)

/-- The cell-level data of a chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` of two-complexes, all of whose
inclusions induce the zero map on `π₂`.  Here `I` indexes the one-cells and `J` the
two-cells of `K`, and `b i j = ∂r_j/∂x_i` is its Fox boundary matrix over `ℤ[G]`,
`G = π₁(K)`. -/
structure ChainInput (n : ℕ) (Fund : ℕ → Type u) [∀ r, Group (Fund r)]
    (Gen Cell : ℕ → Type u) where
  /-- The map `π₁(K) → π₁(X_r)` induced by the inclusion. -/
  phi : ∀ r, G →* Fund r
  /-- The map `π₁(X_r) → π₁(X_{r+1})` induced by the inclusion. -/
  psi : ∀ r, Fund r →* Fund (r + 1)
  /-- The inclusions are compatible. -/
  phi_succ : ∀ r, (psi r).comp (phi r) = phi (r + 1)
  /-- The one-cells of `K` are one-cells of `X_r`. -/
  genIncl : ∀ r, I → Gen r
  /-- The two-cells of `K` are two-cells of `X_r`. -/
  cellIncl : ∀ r, J → Cell r
  cellIncl_injective : ∀ r, Function.Injective (cellIncl r)
  /-- The two-cells of `X_r` are two-cells of `X_{r+1}`. -/
  cellStep : ∀ r, Cell r → Cell (r + 1)
  cellStep_injective : ∀ r, Function.Injective (cellStep r)
  /-- The Fox boundary matrix of `X_r`, over `ℤ[π₁(X_r)]`. -/
  bdry : ∀ r, Gen r → Cell r → MonoidAlgebra ℤ (Fund r)
  /-- On the cells of `K` the boundary matrix of `X_r` is the one of `K`, read in
  `ℤ[π₁(X_r)]`. -/
  bdry_old : ∀ r i j, bdry r (genIncl r i) (cellIncl r j)
      = MonoidAlgebra.mapDomainRingHom ℤ (phi r) (b i j)
  /-- A two-cell of `K` is attached along a word in the one-cells of `K`, so its boundary
  has no component along a new one-cell. -/
  bdry_new : ∀ r (a : Gen r), (∀ i, a ≠ genIncl r i) → ∀ j, bdry r a (cellIncl r j) = 0
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`**, at the level of chains: a cycle of
  the chain complex of the universal cover of `X_r` has zero image in the chain module of
  `X_{r+1}`. -/
  zero_pi2 : ∀ r, r < n → ∀ u : Cell r →₀ MonoidAlgebra ℤ (Fund r),
      (∀ a : Gen r, ∑ c ∈ u.support, u c * bdry r a c = 0) →
      Finsupp.mapDomain (cellStep r)
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (psi r)) (map_zero _) u) = 0

variable {b} {n : ℕ} {Fund : ℕ → Type u} [∀ r, Group (Fund r)] {Gen Cell : ℕ → Type u}

namespace ChainInput

variable (h : ChainInput b n Fund Gen Cell)

/-- A coefficient vector of `K`, pushed to `ℤ[π₁(X_r)]` and extended by zero over the
two-cells of `X_r` that do not come from `K`. -/
def oldVec (r : ℕ) (v : J →₀ MonoidAlgebra ℤ G) :
    Cell r →₀ MonoidAlgebra ℤ (Fund r) :=
  Finsupp.mapDomain (h.cellIncl r)
    (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.phi r)) (map_zero _) v)

theorem oldVec_apply_cellIncl r v j :
    h.oldVec r v (h.cellIncl r j) = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (v j) :=
  Finsupp.mapDomain_apply_of_injective (h.cellIncl_injective r) _ j

theorem oldVec_support_subset r [DecidableEq (Cell r)] v :
    (h.oldVec r v).support ⊆ v.support.image (h.cellIncl r) := by
  refine Finsupp.mapDomain_support.trans ?_
  grind

end ChainInput
end

section
variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
def LiftsMod (f : U →+ V) (n : ℕ) : Prop :=
  ∀ u : U, (∃ w : V, f u = n • w) → ∃ u' : U, u = n • u'

/-- **The lifting step.**  If the target is torsion free and `f` is injective modulo every
prime, then every element whose multiple lies in the image already lies in the image. -/
theorem mem_range_of_nsmul_mem_range (f : U →+ V) [IsAddTorsionFree V]
    (hmod : ∀ p, p.Prime → LiftsMod f p) :
    ∀ n, n ≠ 0 → ∀ x, n • x ∈ f.range → x ∈ f.range := by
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
      have hmx : m • x = f u' := by simp_all [mul_smul, map_nsmul]
      have : m • x ∈ f.range := ⟨u', hmx.symm⟩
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
  constructor
  intro n hn a b hab
  refine Finsupp.ext fun i => ?_
  have := congrArg (fun v : α →₀ A => v i) hab
  simp_all

/-- Group rings over `ℤ` are torsion free as additive groups. -/
instance isAddTorsionFree_monoidAlgebra {Q : Type*} [Monoid Q] :
    IsAddTorsionFree (MonoidAlgebra ℤ Q) :=
  by
    constructor
    intro n hn a b hab
    let e := (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := Q)).toAddMonoidHom
    have hc := calc
      _ = e (n • a) := (map_nsmul e n a).symm
      _ = e (n • b) := congrArg e hab
      _ = _ := map_nsmul e n b
    apply MonoidAlgebra.coeff_injective
    exact IsAddTorsionFree.nsmul_right_injective hn hc

variable {G : Type*} [Group G] {I J : Type*}

/-!
## Removing the torsion-freeness hypothesis from the application of Lemma 2.1
-/
end

section
open Finset
variable {G : Type*} [Group G]
open scoped Classical in
def VanishesModN (m : ℕ) (N : Subgroup G) (x : G →₀ ℤ) : Prop :=
  ∀ g : G, (m : ℤ) ∣ ∑ h ∈ x.support.filter (fun h => h * g⁻¹ ∈ N), x h


theorem vanishesModN_zero_iff N (x : G →₀ ℤ) :
    VanishesModN 0 N x ↔ VanishesMod N x := by simp [VanishesModN, VanishesMod]

/-- Whether the reduction of `x` vanishes modulo `m` only depends on the membership in `N`
of the finitely many quotients `h h'⁻¹` of elements of the support of `x`. -/
theorem vanishesModN_congr {m} {x : G →₀ ℤ} {N N'}
    (h : ∀ g ∈ x.support, ∀ g' ∈ x.support, (g * g'⁻¹ ∈ N ↔ g * g'⁻¹ ∈ N')) :
    VanishesModN m N x ↔ VanishesModN m N' x := by
  classical
  have main : ∀ M M',
      (∀ g ∈ x.support, ∀ g' ∈ x.support, (g * g'⁻¹ ∈ M ↔ g * g'⁻¹ ∈ M')) →
      VanishesModN m M x → VanishesModN m M' x := by
    intro M M' hMM' hM g
    by_cases hempty : (x.support.filter (fun h => h * g⁻¹ ∈ M')).Nonempty
    · obtain ⟨h₀, hh₀⟩ := hempty
      rw [mem_filter] at hh₀
      obtain ⟨hh₀supp, hh₀mem⟩ := hh₀
      have hfilter : x.support.filter (fun h => h * g⁻¹ ∈ M')
          = x.support.filter (fun h => h * h₀⁻¹ ∈ M) := by
        refine filter_congr fun h hh => ?_
        constructor
        · intro hmem
          have : h * h₀⁻¹ ∈ M' := by
            have : h * h₀⁻¹ = (h * g⁻¹) * (h₀ * g⁻¹)⁻¹ := by group
            rw [this]
            exact M'.mul_mem hmem (M'.inv_mem hh₀mem)
          exact (hMM' h hh h₀ hh₀supp).mpr this
        · intro hmem
          have hM' := (hMM' h hh h₀ hh₀supp).mp hmem
          have : h * g⁻¹ = (h * h₀⁻¹) * (h₀ * g⁻¹) := by group
          rw [this]
          exact M'.mul_mem hM' hh₀mem
      rw [hfilter]
      exact hM h₀
    · rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty]
      exact dvd_zero _
  grind

variable {I J : Type*}

/-- The requirement (2.2) modulo `m`, attached to the coefficient vector `v`: if the
reduced boundary of `v` is divisible by `m`, then so is the reduced `v`. -/
def FoxSatMod (m : ℕ) (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    (N : Subgroup G) : Prop :=
  (∀ i : I, VanishesModN m N (foxBoundary b v i).coeff) → ∀ j : J, VanishesModN m N (v j).coeff

/-- For `m = 0` the requirement modulo `m` is the integral requirement. -/
theorem foxSatMod_zero_iff (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    N : FoxSatMod 0 b v N ↔ FoxSat b v N := by
  simp [FoxSatMod, FoxSat, vanishesModN_zero_iff]

/-- **Each requirement modulo `m` depends on finitely many membership decisions.** -/
theorem foxSatMod_finitelyDetermined m (b : I → J → MonoidAlgebra ℤ G)
    (v : J →₀ MonoidAlgebra ℤ G) (hfin : {i : I | foxBoundary b v i ≠ 0}.Finite) :
    ∃ F : Finset G, ∀ N N' : Subgroup G,
      (∀ g ∈ F, (g ∈ N ↔ g ∈ N')) → (FoxSatMod m b v N ↔ FoxSatMod m b v N') := by
  classical
  set S :=
    (v.support.biUnion fun j => (v j).coeff.support) ∪
      (hfin.toFinset.biUnion fun i => (foxBoundary b v i).coeff.support) with hS
  refine ⟨(S ×ˢ S).image (fun p => p.1 * p.2⁻¹), ?_⟩
  intro N N' hagree
  have hpair : ∀ g ∈ S, ∀ g' ∈ S, (g * g'⁻¹ ∈ N ↔ g * g'⁻¹ ∈ N') := by
    intro g hg g' hg'
    exact hagree _ (Finset.mem_image.mpr ⟨(g, g'), Finset.mem_product.mpr ⟨hg, hg'⟩, rfl⟩)
  have hvsupp : ∀ j : J, (v j).coeff.support ⊆ S := by
    intro j g hg
    by_cases hj : j ∈ v.support
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, hg⟩)
    · simp_all
  have hbsupp : ∀ i : I, (foxBoundary b v i).coeff.support ⊆ S := by
    intro i g hg
    by_cases hi : foxBoundary b v i = 0
    · rw [hi] at hg; simp at hg
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, ?_, hg⟩)
      simpa [Set.Finite.mem_toFinset] using hi
  have hv : ∀ j : J, (VanishesModN m N (v j).coeff ↔ VanishesModN m N' (v j).coeff) := fun j =>
    vanishesModN_congr fun g hg g' hg' => hpair g (hvsupp j hg) g' (hvsupp j hg')
  have hb : ∀ i : I,
      (VanishesModN m N (foxBoundary b v i).coeff ↔ VanishesModN m N' (foxBoundary b v i).coeff) :=
    fun i => vanishesModN_congr fun g hg g' hg' => hpair g (hbsupp i hg) g' (hbsupp i hg')
  constructor
  · intro hSat hbdry j
    exact (hv j).mp (hSat (fun i => (hb i).mpr (hbdry i)) j)
  · intro hSat hbdry j
    exact (hv j).mpr (hSat (fun i => (hb i).mp (hbdry i)) j)

/-! ### The requirement modulo `m` as a divisibility statement in `ℤ[G/N]` -/

open scoped Classical in
/-- The coefficient of the reduction of `x` at the coset of `g` is the sum of the
coefficients of `x` over that coset. -/
theorem quotRingHom_apply_mk (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) (g : G) :
    (quotRingHom ℤ M x).coeff ((g : G ⧸ M)) = ∑ h ∈ x.coeff.support.filter (fun h => h * g⁻¹ ∈ M), x.coeff h := by
  show (Finsupp.mapDomain (QuotientGroup.mk' M) x.coeff) (g : G ⧸ M) = _
  rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finsupp.single_apply]
  congr 1
  simp
  rw [QuotientGroup.eq]
  constructor
  · intro hh
    have h1 : g⁻¹ * h ∈ M := by simpa using M.inv_mem hh
    have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ h1 h
    have hgr : h * (g⁻¹ * h) * h⁻¹ = h * g⁻¹ := by group
    rwa [hgr] at h2
  · intro hh
    have h1 : g * h⁻¹ ∈ M := by simpa using M.inv_mem hh
    have h2 := Subgroup.Normal.conj_mem (by infer_instance) _ h1 h⁻¹
    have hgr : h⁻¹ * (g * h⁻¹) * h⁻¹⁻¹ = h⁻¹ * g := by group
    rwa [hgr] at h2

/-- Vanishing modulo `m` means that every coefficient of the reduction is divisible by
`m`. -/
theorem vanishesModN_iff_dvd_coeff (m : ℕ) (M : Subgroup G) [M.Normal]
    (x : MonoidAlgebra ℤ G) :
    VanishesModN m M x.coeff ↔ ∀ q, (m : ℤ) ∣ (quotRingHom ℤ M x).coeff q := by
  constructor
  · intro h q
    induction q using QuotientGroup.induction_on with
    | H g => rw [quotRingHom_apply_mk]; exact h g
  · intro h g
    rw [← quotRingHom_apply_mk M x g]
    exact h _

/-- Coefficientwise division by `m`. -/
def divCoeff (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H) : MonoidAlgebra ℤ H :=
  MonoidAlgebra.ofCoeff (Finsupp.mapRange (fun a => a / (m : ℤ)) (by simp) z.coeff)

/-- An element all of whose coefficients are divisible by `m` is `m` times an element. -/
theorem nsmul_divCoeff (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H)
    (hz : ∀ q, (m : ℤ) ∣ z.coeff q) : m • divCoeff m z = z := by
  apply MonoidAlgebra.coeff_injective
  refine Finsupp.ext fun q => ?_
  show m • (divCoeff m z).coeff q = z.coeff q
  rw [divCoeff, MonoidAlgebra.coeff_ofCoeff, Finsupp.mapRange_apply, nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (hz q)

/-- Divisibility of all coefficients by `m` means being `m` times an element. -/
theorem dvd_coeff_iff_nsmul (m : ℕ) {H : Type*} (z : MonoidAlgebra ℤ H) :
    (∀ q, (m : ℤ) ∣ z.coeff q) ↔ ∃ y, z = m • y := by
  constructor
  · intro h
    exact ⟨divCoeff m z, (nsmul_divCoeff m z h).symm⟩
  · simp_all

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
    [N.Normal] (m : ℕ) (h : ∀ v, FoxSatMod m b v N) :
    LiftsMod (boundaryMap b hcol N).toAddMonoidHom m := by
  rintro u ⟨w, hw⟩
  obtain ⟨v, rfl⟩ := exists_lift N u
  have hbd : ∀ i, VanishesModN m N (foxBoundary b v i).coeff := by
    intro i
    rw [vanishesModN_iff_dvd_coeff]
    intro q
    have hcoord : quotRingHom ℤ N (foxBoundary b v i) = m • w i := by
      rw [← boundaryMap_redVec b hcol N v i]
      have := congrArg (fun z => z i) hw
      simpa using this
    rw [hcoord]
    exact ⟨(w i).coeff q, by
      rw [MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]⟩
  have hv := h v hbd
  refine ⟨Finsupp.mapRange (divCoeff m) (by simp [divCoeff]) (redVec N v), ?_⟩
  refine Finsupp.ext fun j => ?_
  show redVec N v j = m • (Finsupp.mapRange (divCoeff m) _ (redVec N v)) j
  rw [Finsupp.mapRange_apply]
  refine (nsmul_divCoeff m (redVec N v j) ?_).symm
  intro q
  simp_all [redVec_apply, vanishesModN_iff_dvd_coeff]
end

section
variable {G : Type u} [Group G] {I J : Type u}
theorem exists_nsmul_mapDomain_iff {A B : Type*} (psi : A → B) (hpsi : Function.Injective psi)
    (m : ℕ) (z : MonoidAlgebra ℤ A) :
    (∃ y, MonoidAlgebra.mapDomain psi z = m • y) ↔
      ∃ y, z = m • y := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← dvd_coeff_iff_nsmul]
    intro q
    have hq : (MonoidAlgebra.mapDomain psi z).coeff (psi q) = z.coeff q := Finsupp.mapDomain_apply_of_injective hpsi z.coeff q
    refine ⟨y.coeff (psi q), ?_⟩
    rw [← hq, hy, MonoidAlgebra.coeff_smul_apply, nsmul_eq_mul]
  · simp_all

/-- The reduction of `x ∈ ℤ[G]` along a homomorphism `φ` is divisible by `m` exactly when
the reduction of `x` modulo `ker φ` is: the fibres of `φ` are the cosets of `ker φ`. -/
theorem vanishesModN_ker_iff {H : Type*} [Group H] (φ : G →* H) (m : ℕ)
    (x : MonoidAlgebra ℤ G) :
    VanishesModN m φ.ker x.coeff ↔ ∃ y, MonoidAlgebra.mapDomainRingHom ℤ φ x = m • y := by
  have hfact : MonoidAlgebra.mapDomainRingHom ℤ φ x
      = MonoidAlgebra.mapDomain (QuotientGroup.kerLift φ) (quotRingHom ℤ φ.ker x) := by
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain _ x.coeff = Finsupp.mapDomain _ (Finsupp.mapDomain _ x.coeff)
    rw [← Finsupp.mapDomain_comp]
    rfl
  rw [vanishesModN_iff_nsmul, hfact,
    exists_nsmul_mapDomain_iff _ (QuotientGroup.kerLift_injective φ)]

/-! ### The lifting of cycles modulo `m` -/

variable {b : I → J → MonoidAlgebra ℤ G} {n : ℕ} {Fund : ℕ → Type u} [∀ r, Group (Fund r)]
  {Gen Cell : ℕ → Type u}

/-- **The input quoted from Hatcher.**  In the chain complex of the universal cover of
`X_r`, every chain whose boundary is divisible by `m` is congruent modulo `m` to a genuine
cycle. -/
def CycleLiftsMod (h : ChainInput b n Fund Gen Cell) (m : ℕ) : Prop :=
  ∀ r : ℕ, r < n → ∀ u : Cell r →₀ MonoidAlgebra ℤ (Fund r),
    (∀ a : Gen r, ∃ w, ∑ c ∈ u.support, u c * h.bdry r a c = m • w) →
      ∃ u' : Cell r →₀ MonoidAlgebra ℤ (Fund r),
        (∀ a : Gen r, ∑ c ∈ u'.support, u' c * h.bdry r a c = 0) ∧
          ∃ z : Cell r →₀ MonoidAlgebra ℤ (Fund r), u = u' + m • z

namespace ChainInput

variable (h : ChainInput b n Fund Gen Cell)

/-- The additive map induced on chains by the inclusion `X_r ⊂ X_{r+1}`. -/
def stepHom (r : ℕ) :
    (Cell r →₀ MonoidAlgebra ℤ (Fund r)) →+ (Cell (r + 1) →₀ MonoidAlgebra ℤ (Fund (r + 1))) :=
  (Finsupp.mapDomain.addMonoidHom (h.cellStep r)).comp
    (Finsupp.mapRange.addMonoidHom (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)).toAddMonoidHom)

theorem stepHom_apply r u :
    h.stepHom r u =
      Finsupp.mapDomain (h.cellStep r)
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)) (map_zero _) u) := rfl

/-- **The extension by zero of a vector whose reduced boundary vanishes modulo `m` is a
cycle modulo `m`.** -/
theorem oldVec_isCycleMod {r} m v
    (hv : ∀ i, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff) a :
    ∃ w, ∑ c ∈ (h.oldVec r v).support, h.oldVec r v c * h.bdry r a c = m • w := by
  classical
  set u := h.oldVec r v with hu
  have hsub := h.oldVec_support_subset r v
  have hext : ∑ c ∈ u.support, u c * h.bdry r a c
      = ∑ c ∈ v.support.image (h.cellIncl r), u c * h.bdry r a c := by
    refine Finset.sum_subset hsub fun c _ hc => ?_
    rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
  have himg : ∑ c ∈ v.support.image (h.cellIncl r), u c * h.bdry r a c
      = ∑ j ∈ v.support, u (h.cellIncl r j) * h.bdry r a (h.cellIncl r j) :=
    Finset.sum_image fun x _ y _ hxy => h.cellIncl_injective r hxy
  rw [hext, himg]
  by_cases hex : ∃ i, a = h.genIncl r i
  · obtain ⟨i, rfl⟩ := hex
    have hterm : ∀ j ∈ v.support,
        u (h.cellIncl r j) * h.bdry r (h.genIncl r i) (h.cellIncl r j)
          = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (v j * b i j) := by
      intro j _
      rw [hu, h.oldVec_apply_cellIncl, h.bdry_old, ← map_mul]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    have hfox : ∑ j ∈ v.support, v j * b i j = foxBoundary b v i := rfl
    rw [hfox]
    exact (vanishesModN_ker_iff (h.phi r) m _).1 (hv i)
  · push_neg at hex
    refine ⟨0, ?_⟩
    rw [smul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h.bdry_new r a hex j, mul_zero]

/-- **Formula (2.3) modulo `m`.**  If the reduced Fox boundary of `v` vanishes modulo `m`
at stage `r`, then `v` itself vanishes modulo `m` at stage `r + 1`. -/
theorem vanishesModN_succ {r} m (hlift : CycleLiftsMod h m) (hr : r < n)
    (v : J →₀ MonoidAlgebra ℤ G)
    (hv : ∀ i, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff) j :
    ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi (r + 1)) (v j) = m • y := by
  obtain ⟨u', hu'cycle, z, hz⟩ := hlift r hr (h.oldVec r v) (h.oldVec_isCycleMod m v hv)
  have hzero : h.stepHom r u' = 0 := h.zero_pi2 r hr u' hu'cycle
  have hstep : h.stepHom r (h.oldVec r v) = m • h.stepHom r z := by simp_all
  have hcoord := DFunLike.congr_fun hstep (h.cellStep r (h.cellIncl r j))
  rw [stepHom_apply, Finsupp.mapDomain_apply_of_injective (h.cellStep_injective r)] at hcoord
  simp only [Finsupp.mapRange_apply] at hcoord
  rw [h.oldVec_apply_cellIncl, mapDomainRingHom_comp_apply, h.phi_succ] at hcoord
  simp_all

/-- Once a vector has died modulo `m` at some stage, it stays dead at all later stages. -/
theorem vanishesModN_mono {r : ℕ} (m : ℕ) (x : MonoidAlgebra ℤ G)
    (hx : ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) x = m • y) :
    ∀ s, r ≤ s → ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi s) x = m • y := by
  have key : ∀ d, ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi (r + d)) x = m • y := by
    intro d
    induction d with
    | zero => simpa using hx
    | succ d ih =>
        obtain ⟨y, hy⟩ := ih
        have hstep : MonoidAlgebra.mapDomainRingHom ℤ
            ((h.psi (r + d)).comp (h.phi (r + d))) x
            = m • MonoidAlgebra.mapDomain (h.psi (r + d)) y := by
          rw [← mapDomainRingHom_comp_apply, hy]
          exact map_nsmul ((MonoidAlgebra.mapDomainRingHom ℤ (h.psi (r + d))).toAddMonoidHom) m y
        rw [h.phi_succ] at hstep
        exact ⟨_, hstep⟩
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact key d

/-- **Formula (2.3) modulo `m`, in the shape of the hypothesis `chain_subgroups`.**  A
requirement modulo `m` violated at stage `r` holds at every later stage. -/
theorem foxSatMod_of_not_foxSatMod (m : ℕ) (hlift : CycleLiftsMod h m)
    (v : J →₀ MonoidAlgebra ℤ G) (r : ℕ) (hviol : ¬ FoxSatMod m b v (h.phi r).ker) :
    ∀ s, r < s → s ≤ n → FoxSatMod m b v (h.phi s).ker := by
  intro s hrs hsn
  have hbdry : ∀ i, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff := by
    by_contra hcon
    exact hviol fun hb => absurd hb hcon
  have hr := lt_of_lt_of_le hrs hsn
  intro _ j
  have h1 := h.vanishesModN_succ m hlift hr v hbdry j
  exact (vanishesModN_ker_iff (h.phi s) m (v j)).2
    (h.vanishesModN_mono m (v j) h1 s (by omega))

end ChainInput
end

section
variable {G : Type*} [Group G] {I J : Type*}
def coeffHom (k : Type*) [CommRing k] (H : Type*) [Group H] :
    MonoidAlgebra ℤ H →+* MonoidAlgebra k H :=
  MonoidAlgebra.mapRangeRingHom H (Int.castRingHom k)

variable {k : Type*} [CommRing k]

@[simp] theorem coeffHom_apply x g :
    (coeffHom k G x).coeff g = ((x.coeff g : ℤ) : k) := rfl

theorem quotRingHom_coeffHom (M : Subgroup G) [M.Normal] (x : MonoidAlgebra ℤ G) :
    quotRingHom k M (coeffHom k G x) = coeffHom k (G ⧸ M) (quotRingHom ℤ M x) := by
  apply MonoidAlgebra.coeff_injective
  change Finsupp.mapDomain (QuotientGroup.mk' M)
      (Finsupp.mapRange (fun a : ℤ => ((a : k))) (by simp) x.coeff)
    = Finsupp.mapRange (fun a : ℤ => ((a : k))) (by simp)
      (Finsupp.mapDomain (QuotientGroup.mk' M) x.coeff)
  exact Finsupp.mapDomain_mapRange _ _ _ _ (fun a b => by push_cast; ring)

theorem coeffHom_surjective_zmod m :
    Function.Surjective (coeffHom (ZMod m) G) := by
  have h : Function.Surjective (fun a : ℤ => ((a : ZMod m))) := ZMod.intCast_surjective
  intro y
  obtain ⟨x, hx⟩ := Finsupp.mapRange_surjective (fun a : ℤ => ((a : ZMod m))) (by simp) h y.coeff
  exact ⟨MonoidAlgebra.ofCoeff x, MonoidAlgebra.coeff_injective hx⟩

/-- Coefficientwise reduction of a vector over `ℤ[G]` to a vector over `k[G]`. -/
def coeffVec (k : Type*) [CommRing k] (H : Type*) [Group H] {J : Type*}
    (v : J →₀ MonoidAlgebra ℤ H) : J →₀ MonoidAlgebra k H :=
  Finsupp.mapRange (coeffHom k H) (map_zero _) v

@[simp] theorem coeffVec_apply (v : J →₀ MonoidAlgebra ℤ G) j :
    coeffVec k G v j = coeffHom k G (v j) := rfl

/-- Every vector over `ZMod m [G]` comes from a vector over `ℤ[G]`. -/
theorem exists_coeffVec m (w : J →₀ MonoidAlgebra (ZMod m) G) :
    ∃ v, coeffVec (ZMod m) G v = w := by
  classical
  choose lift hlift using coeffHom_surjective_zmod (G := G) m
  refine ⟨Finsupp.mapRange (fun y => if y = 0 then 0 else lift y) (by simp) w, ?_⟩
  refine Finsupp.ext fun j => ?_
  simp
  grind

/-! ### The reduced presentation matrix -/

/-- The Fox boundary matrix of the presentation, read over `k`. -/
def bMod (k : Type*) [CommRing k] (H : Type*) [Group H] {I J : Type*}
    (b : I → J → MonoidAlgebra ℤ H) (i : I) (j : J) : MonoidAlgebra k H :=
  coeffHom k H (b i j)

theorem bMod_col_finite (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) j : {i | bMod k G b i j ≠ 0}.Finite := by
  refine (hcol j).subset ?_
  intro i hi
  simp at hi ⊢
  intro h
  simp_all [bMod]

theorem foxBoundaryK_bMod (b : I → J → MonoidAlgebra ℤ G) (v : J →₀ MonoidAlgebra ℤ G)
    i :
    foxBoundaryK k (bMod k G b) (coeffVec k G v) i = coeffHom k G (foxBoundary b v i) := by
  have hsupp : (coeffVec k G v).support ⊆ v.support := by
    intro j hj
    simp at hj ⊢
    intro h
    exact hj (by rw [h, map_zero])
  rw [foxBoundaryK, foxBoundary, map_sum,
    Finset.sum_congr rfl (fun j (_ : j ∈ v.support) =>
      map_mul (coeffHom k G) (v j) (b i j))]
  refine Finset.sum_subset hsupp ?_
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
    refine Finsupp.ext fun q => ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h q)
  · intro h q
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    have := congrArg (fun z => z.coeff q) h
    simpa using this

/-- **The requirements modulo `m` are exactly the injectivity of the Fox boundary over
`ZMod m`.**  This is the analogue over `ZMod m` of
`FiniteChains.forall_foxSat_iff_injective`; for `m = 0` the two statements agree. -/
theorem forall_foxSatMod_iff_injective (m : ℕ) (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (M : Subgroup G) [M.Normal] :
    (∀ v, FoxSatMod m b v M) ↔
      Function.Injective
        (boundaryMapK (ZMod m) (bMod (ZMod m) G b) (bMod_col_finite b hcol) M) := by
  set bm := bMod (ZMod m) G b with hbm
  set hc := bMod_col_finite (k := ZMod m) b hcol with hhc
  have key : ∀ v, ∀ i,
      boundaryMapK (ZMod m) bm hc M (redVecK (ZMod m) M (coeffVec (ZMod m) G v)) i
        = quotRingHom (ZMod m) M (coeffHom (ZMod m) G (foxBoundary b v i)) := by
    intro v i
    rw [boundaryMapK_redVecK, foxBoundaryK_bMod]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨w, rfl⟩ := exists_liftK (k := ZMod m) M u
    obtain ⟨v, rfl⟩ := exists_coeffVec m w
    have hbd : ∀ i, VanishesModN m M (foxBoundary b v i).coeff := by
      intro i
      rw [vanishesModN_iff_zmod, ← key v i, hu]
      rfl
    have hv := h v hbd
    refine Finsupp.ext fun j => ?_
    rw [redVecK_apply, coeffVec_apply, Finsupp.coe_zero, Pi.zero_apply]
    exact (vanishesModN_iff_zmod m M (v j)).1 (hv j)
  · intro h v hbd j
    rw [vanishesModN_iff_zmod]
    have hzero : boundaryMapK (ZMod m) bm hc M (redVecK (ZMod m) M (coeffVec (ZMod m) G v)) = 0 := by
      refine Finsupp.ext fun i => ?_
      rw [key v i, Finsupp.coe_zero, Pi.zero_apply]
      exact (vanishesModN_iff_zmod m M _).1 (hbd i)
    have hz : redVecK (ZMod m) M (coeffVec (ZMod m) G v) = 0 := h (by rw [hzero, map_zero])
    have := congrArg (fun z => z j) hz
    simpa using this

/-! ### Lemma 2.1 over `𝔽ₚ` -/

/-- **The requirements modulo a prime pass to the commutator subgroup.**  This is the
half modulo `p` of the application of Lemma 2.1 at the end of Section 2. -/
theorem foxSatMod_commutator (p : ℕ) [Fact p.Prime] (b : I → J → MonoidAlgebra ℤ G)
    (hcol : ∀ j, {i | b i j ≠ 0}.Finite) (N : Subgroup G) [N.Normal]
    [IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))]
    (h : ∀ v, FoxSatMod p b v N) :
    ∀ v, FoxSatMod p b v ⁅N, N⁆ := by
  have hle := Subgroup.commutator_le_left N N
  rw [forall_foxSatMod_iff_injective p b hcol]
  exact injective_boundaryMapK_of_injective _ _ ⁅N, N⁆ N hle
    ((forall_foxSatMod_iff_injective p b hcol N).1 h)
end

end FiniteChains

namespace FiniteChains.Comb
section Inverse

/-- The two-sided inverse supplied by `Function.surjInv` for a bijection. -/
theorem surjInv_apply_apply {α β : Type u} {f : α → β} (hf : Function.Bijective f)
    (x : α) : Function.surjInv hf.2 (f x) = x :=
  hf.1 (Function.surjInv_eq hf.2 (f x))

variable {L E : Complex2.{u}} (ι : Hom L E)
variable (hV : Function.Bijective ι.onV) (hE : Function.Bijective ι.onE)
  (hF : Function.Bijective ι.onF)

theorem map_surjInv_map (q : List (L.E × Bool)) :
    ((q.map fun eb => (ι.onE eb.1, eb.2)).map
      fun eb => (Function.surjInv hE.2 eb.1, eb.2)) = q := by
  induction q with
  | nil => rfl
  | cons a t ih => simp_all [surjInv_apply_apply]

/-- The inverse of a cellular map which is bijective on cells. -/
def homInv : Hom E L where
  onV := Function.surjInv hV.2
  onE := Function.surjInv hE.2
  onF := Function.surjInv hF.2
  src_onE := by
    intro e
    obtain ⟨e', rfl⟩ := hE.2 e
    rw [surjInv_apply_apply hE, ι.src_onE, surjInv_apply_apply hV]
  tgt_onE := by
    intro e
    obtain ⟨e', rfl⟩ := hE.2 e
    rw [surjInv_apply_apply hE, ι.tgt_onE, surjInv_apply_apply hV]
  base_onF := by
    intro f
    obtain ⟨f', rfl⟩ := hF.2 f
    rw [surjInv_apply_apply hF, ι.base_onF, surjInv_apply_apply hV]
  att_onF := by
    intro f
    obtain ⟨f', rfl⟩ := hF.2 f
    rw [surjInv_apply_apply hF, ι.att_onF]
    exact (map_surjInv_map ι hE (L.att f')).symm


@[simp] theorem homInv_onE_apply e : ι.onE ((homInv ι hV hE hF).onE e) = e :=
  Function.surjInv_eq hE.2 e

@[simp] theorem homInv_onF_apply f : ι.onF ((homInv ι hV hE hF).onF f) = f :=
  Function.surjInv_eq hF.2 f

@[simp] theorem homInv_onV_comp x : (homInv ι hV hE hF).onV (ι.onV x) = x :=
  surjInv_apply_apply hV x

@[simp] theorem homInv_onE_comp e : (homInv ι hV hE hF).onE (ι.onE e) = e :=
  surjInv_apply_apply hE e

@[simp] theorem homInv_onF_comp f : (homInv ι hV hE hF).onF (ι.onF f) = f :=
  surjInv_apply_apply hF f

theorem mapPath_homInv (q : List (L.E × Bool)) :
    mapPath (homInv ι hV hE hF) (mapPath ι q) = q :=
  map_surjInv_map ι hE q

end Inverse

section
variable {P : Type} [PartialOrder P]
theorem injIn_delete_free_face {C : P → Prop} {f t}
    (ht : C t) (hft : f ≤ t) (hne : t ≠ f)
    (hunique : ∀ x, C x → f ≤ x → x ≠ f → x = t) :
    InjIn C (fun x => C x ∧ x ≠ f) := by
  classical
  let r : {x : P // C x} → P := fun x => if x.1 = f then t else x.1
  have hr : Monotone r := by
    intro x y hxy
    by_cases hx : x.1 = f
    · by_cases hy : y.1 = f
      · grind
      · aesop
    · by_cases hy : y.1 = f
      · have hxf : x.1 ≤ f := hy ▸ hxy
        simpa [r, hx, hy] using hxf.trans hft
      · aesop
  apply injIn_of_monotone_retraction (fun _ h => h.1) r hr
  · grind
  · grind

/-- Deleting a maximal cell reflects homotopies when its remaining boundary is connected
and simply connected. The boundary is the actual strict lower face poset in the stage. -/
theorem injIn_delete_maximal {C : P → Prop} {t}
    (hmax : ∀ x, C x → t ≤ x → x = t)
    (hne : ∃ x, C x ∧ x < t)
    (hconn : ConnectedIn (fun x => C x ∧ x < t))
    (hsc : SimplyConnectedIn (fun x => C x ∧ x < t)) :
    InjIn C (fun x => C x ∧ x ≠ t) := by
  obtain ⟨j, hj⟩ := hne
  apply injIn_union_of_unmixed
    (B := fun x => C x ∧ x ≤ t) (J := fun x => C x ∧ x < t)
    (j0 := j) (hJconn := hconn) (hJsc := hsc) (hj0 := hj)
  · grind
  · intro x
    constructor
    · grind
    · simp_all [lt_of_le_of_ne]
theorem loop_representative_of_monotone_map {C B : P → Prop}
    (hBC : ∀ x, B x → C x) (r : {x : P // C x} → P) (hr : Monotone r)
    (hrB : ∀ x, B (r x)) (hle : ∀ x, x.1 ≤ r x)
    {a} {p} (ha : B a)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) (hC : PathIn C p) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l a a ∧ PathIn B l ∧
      Htpy (orderCx P) a a p l := by
  let aC : {x : P // C x} := ⟨a, hBC a ha⟩
  let l := mapPath (orderCxMap r hr) (liftPathIn p hC)
  have hl :=
    isPath_mapPath (orderCxMap r hr) (isPath_liftPathIn p hC aC.2 aC.2 hp)
  have hlB : PathIn B l := by
    intro e he
    obtain ⟨eb, _, rfl⟩ := List.mem_map.mp he
    exact ⟨hrB eb.1.1.1, hrB eb.1.1.2⟩
  let e := [ordPos (hle aC)]
  let en := [ordNeg (hle aC)]
  have he : IsPath (orderCx P).src (orderCx P).tgt e a (r aC) := isPath_ordPos _
  have hen : IsPath (orderCx P).src (orderCx P).tgt en (r aC) a := isPath_ordNeg _
  have heB : PathIn B e := pathIn_cons ⟨ha, hrB aC⟩ (pathIn_nil B)
  have henB : PathIn B en := pathIn_cons ⟨ha, hrB aC⟩ (pathIn_nil B)
  have hnat := htpy_mapPath_le monotone_subtypeVal hr hle
    (liftPathIn p hC) (isPath_liftPathIn p hC aC.2 aC.2 hp)
  change Htpy (orderCx P) a (r aC)
    (mapPath (subposetHom C) (liftPathIn p hC) ++ e) (e ++ l) at hnat
  rw [mapPath_liftPathIn] at hnat
  have hpush := hnat.congr_append (show IsPath (orderCx P).src (orderCx P).tgt [] a a from rfl) hen
  have hkill := (htpy_ordPos_ordNeg (hle aC)).congr_append hp
    (show IsPath (orderCx P).src (orderCx P).tgt [] a a from rfl)
  refine ⟨e ++ l ++ en, (he.append hl).append hen,
    pathIn_append (pathIn_append heB hlB) henB, ?_⟩
  have hstrip : Htpy (orderCx P) a a p ((p ++ e) ++ en) := by grind [List.append_assoc, hkill.symm]
  simp_all [List.nil_append, hstrip.trans]

/-- Deleting an actual free face preserves representatives of all loops based away from it. -/
theorem loop_representative_delete_free_face {C : P → Prop} {f t a}
    (ht : C t) (hft : f ≤ t) (hne : t ≠ f)
    (hunique : ∀ x, C x → f ≤ x → x ≠ f → x = t)
    {p} (ha : C a ∧ a ≠ f)
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) (hC : PathIn C p) :
    ∃ l, IsPath (orderCx P).src (orderCx P).tgt l a a ∧
      PathIn (fun x => C x ∧ x ≠ f) l ∧ Htpy (orderCx P) a a p l := by
  classical
  let r : {x : P // C x} → P := fun x => if x.1 = f then t else x.1
  have hr : Monotone r := by
    intro x y hxy
    by_cases hx : x.1 = f
    · by_cases hy : y.1 = f
      · grind
      · aesop
    · by_cases hy : y.1 = f
      · have hxf : x.1 ≤ f := hy ▸ hxy
        simpa [r, hx, hy] using hxf.trans hft
      · aesop
  apply loop_representative_of_monotone_map (fun _ h => h.1) r hr ?_ ?_ ha hp hC
  · grind
  · grind

end

section
theorem htpy_of_append_rev_null {X : Complex2.{u}} {a b}
    {p q} (hp : IsPath X.src X.tgt p a b)
    (hq : IsPath X.src X.tgt q a b) (h : Htpy X a a (p ++ revPath q) []) :
    Htpy X a b p q := by
  have hc := (htpy_revPath_append hq).congr_append hp (show IsPath X.src X.tgt [] b b from rfl)
  have hh := h.congr_append (show IsPath X.src X.tgt [] a a from rfl) hq
  have hc' : Htpy X a b ((p ++ revPath q) ++ q) p := by simp_all
  simp_all [hc'.symm.trans]

/-- Every actual path below a fixed apex is homotopic to the two-edge path through that apex. -/
theorem htpy_path_through_upper_bound {P : Type u} [Preorder P]
    (d : P) {a b : P} (ha : a ≤ d) (hb : b ≤ d)
    {p : List ((orderCx P).E × Bool)}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b)
    (hs : PathIn (fun x => x ≤ d) p) :
    Htpy (orderCx P) a b p [ordPos ha, ordNeg hb] := by
  have hq : IsPath (orderCx P).src (orderCx P).tgt [ordPos ha, ordNeg hb] a b :=
    ⟨rfl, rfl, rfl⟩
  have hqs : PathIn (fun x => x ≤ d) [ordPos ha, ordNeg hb] :=
    pathIn_cons ⟨ha, le_refl d⟩ (pathIn_cons ⟨hb, le_refl d⟩ (pathIn_nil _))
  apply htpy_of_append_rev_null hp hq
  exact htpy_nil_of_pathIn_le d ha (hp.append (isPath_revPath hq))
    (pathIn_append hs (pathIn_revPath hqs))
instance cylP_partialOrder {X S : Type u} [PartialOrder X] [PartialOrder S]
    (a : S →o X) : PartialOrder (CylP a) :=
  { (inferInstance : Preorder (CylP a)) with
    le_antisymm := by
      intro p q hpq hqp
      cases p <;> cases q
      · exact congrArg Sum.inl (le_antisymm hpq hqp)
      · exact False.elim hpq
      · exact False.elim hqp
      · exact congrArg Sum.inr (le_antisymm hpq hqp) }

instance coneAdj_partialOrder {P T : Type u} [PartialOrder P] (S : T → P → Prop) :
    PartialOrder (ConeAdj S) :=
  { (inferInstance : Preorder (ConeAdj S)) with
    le_antisymm := by
      intro p q hpq hqp
      cases p <;> cases q
      · exact congrArg Sum.inl (le_antisymm hpq hqp)
      · exact False.elim hqp
      · exact False.elim hpq
      · exact congrArg Sum.inr hpq }

end

section
theorem htpy_nil_of_conjugate {X} {a b}
    {e p} (he : IsPath X.src X.tgt e a b)
    (hp : IsPath X.src X.tgt p a a)
    (h : Htpy X b b (revPath e ++ p ++ e) []) : Htpy X a a p [] := by
  have hc := htpy_append_revPath he
  have hA := hc.congr_append (show IsPath X.src X.tgt [] a a from rfl)
    (hp.append (he.append (isPath_revPath he)))
  have hB := hc.congr_append hp (show IsPath X.src X.tgt [] a a from rfl)
  have hstrip : Htpy X a a (e ++ (revPath e ++ p ++ e) ++ revPath e) p := by
    simpa [List.append_assoc] using hA.trans (by simpa using hB)
  have hstep := h.congr_append he (isPath_revPath he)
  grind [hstep.trans, hstrip.symm.trans]

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Pointwise comparable monotone maps preserve and reflect null homotopy of their images.
The proof uses the connecting edge at the base and cancels it, so fixed bases are unnecessary. -/
theorem htpy_nil_mapPath_le_iff {f g} hf hg
    (hfg : ∀ x, f x ≤ g x) {a} {p}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    Htpy (orderCx Q) (f a) (f a) (mapPath (orderCxMap f hf) p) [] ↔
      Htpy (orderCx Q) (g a) (g a) (mapPath (orderCxMap g hg) p) [] := by
  have hnat := htpy_loop_mapPath_le hf hg hfg hp
  constructor
  · intro h
    have hh := h.congr_append (isPath_ordNeg (hfg a)) (isPath_ordPos (hfg a))
    exact hnat.trans (hh.trans (by simpa using htpy_ordNeg_ordPos (hfg a)))
  · intro h
    apply htpy_nil_of_conjugate (isPath_ordPos (hfg a))
      (isPath_mapPath (orderCxMap f hf) hp)
    simpa [revPath, revGerm, ordPos, ordNeg, Bool.not] using hnat.symm.trans h

/-- An explicit three-step order contraction gives simple connectedness. -/
theorem simplyConnected_orderCx_of_zigzag {f g : P → P}
    (hf : Monotone f) (hg : Monotone g) (hig : ∀ x, x ≤ g x)
    (hfg : ∀ x, f x ≤ g x) d (hfd : ∀ x, f x ≤ d) :
    SimplyConnected (orderCx P) := by
  intro a p hp
  have hc := htpy_nil_mapPath_const d hp
  have hfnil := (htpy_nil_mapPath_le_iff hf monotone_const hfd hp).mpr hc
  have hgnil := (htpy_nil_mapPath_le_iff hf hg hfg hp).mp hfnil
  simpa [mapPath, orderCxMap] using (htpy_nil_mapPath_le_iff monotone_id hg hig hp).mpr hgnil

/-- The same contraction supplies paths to the common point, hence connectedness. -/
theorem isConnected_orderCx_of_zigzag {f g : P → P}
    (hig : ∀ x, x ≤ g x) (hfg : ∀ x, f x ≤ g x)
    d (hfd : ∀ x, f x ≤ d) : IsConnected (orderCx P) := by
  let p (a : P) :=
    [ordPos (hig a), ordNeg (hfg a), ordPos (hfd a)]
  have hp (a : P) : IsPath (orderCx P).src (orderCx P).tgt (p a) a d :=
    ⟨rfl, rfl, rfl, rfl⟩
  intro a b
  exact ⟨p a ++ revPath (p b), (hp a).append (isPath_revPath (hp b))⟩
end

section
variable {P Q : Type u} [Preorder P] [Preorder Q]
theorem orderIso_pi1_surjective (e : P ≃o Q) (a : P) :
    Function.Surjective (pi1Map (orderCxMap e e.monotone) a) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    have hp : IsPath (orderCx P).src (orderCx P).tgt
        (mapPath (orderCxMap e.symm e.symm.monotone) p.val) a a := by
      simpa using
        isPath_mapPath (orderCxMap e.symm e.symm.monotone) p.property
    refine ⟨Pi1.mk ⟨_, hp⟩, Quotient.sound ?_⟩
    change Htpy (orderCx Q) (e a) (e a)
      (mapPath (orderCxMap e e.monotone)
        (mapPath (orderCxMap e.symm e.symm.monotone) p.val)) p.val
    rw [mapPath_comp_eq_self e.symm.monotone e.monotone e.apply_symm_apply]
    exact Htpy.refl _
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
namespace IsPosetCover
variable (hf : IsPosetCover f)
include hf

/-- A comparability interval lifts inside the specified interval upstairs. -/
theorem exists_interval_lift {a b} (hab : a ≤ b) q
    (haq : f a ≤ q) (hqb : q ≤ f b) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f c = q := by
  obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a q haq
  obtain ⟨d, ⟨hcd, hfd⟩, _⟩ := hf.up c (f b) (hfc ▸ hqb)
  have hd := hf.up_inj (hac.trans hcd) hab hfd
  grind

def downTransform (g : Q → Q) (hg : ∀ q, g q ≤ q) (a : P) : P :=
  Classical.choose (hf.down a (g (f a)) (hg (f a)))

theorem downTransform_spec g hg a :
    hf.downTransform g hg a ≤ a ∧ f (hf.downTransform g hg a) = g (f a) :=
  (Classical.choose_spec (hf.down a (g (f a)) (hg (f a)))).1

/-- The canonical downward lift is monotone; uniqueness of interval lifts supplies
the comparison between its values, without any choice-coherence hypothesis. -/
theorem downTransform_monotone g (hmono : Monotone g) hg :
    Monotone (hf.downTransform g hg) := by
  intro a b hab
  have ha := hf.downTransform_spec g hg a
  have hb := hf.downTransform_spec g hg b
  obtain ⟨c, hxc, hcb, hfc⟩ := hf.exists_interval_lift (ha.1.trans hab) (g (f b))
    (ha.2 ▸ hmono (hf.mono hab)) (hg (f b))
  have he := hf.down_inj hcb hb.1 (hfc.trans hb.2.symm)
  exact he ▸ hxc

/-- The lifted transformation lies below the identity, exactly as its original does. -/
theorem downTransform_le g hg a :
    hf.downTransform g hg a ≤ a := (hf.downTransform_spec g hg a).1

end IsPosetCover
end

section
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
def PosetCoverPullback (f : P → Q) (g : R → Q) :=
  {x : P × R // f x.1 = g x.2}

instance (f : P → Q) (g : R → Q) : Preorder (PosetCoverPullback f g) :=
  Subtype.preorder _

instance {P Q R : Type u} [PartialOrder P] [Preorder Q] [PartialOrder R]
    (f : P → Q) (g : R → Q) : PartialOrder (PosetCoverPullback f g) :=
  Subtype.partialOrder _

def posetPullbackProjection (f : P → Q) (g : R → Q) (x : PosetCoverPullback f g) : R := x.1.2

def posetPullbackOriginal (f : P → Q) (g : R → Q) (x : PosetCoverPullback f g) : P := x.1.1

theorem posetPullbackProjection_monotone (f : P → Q) (g : R → Q) :
    Monotone (posetPullbackProjection f g) := fun _ _ h => h.2

theorem posetPullbackOriginal_monotone (f : P → Q) (g : R → Q) :
    Monotone (posetPullbackOriginal f g) := fun _ _ h => h.1

/-- No injectivity assumption on the map used to pull back the covering is needed. -/
theorem IsPosetCover.pullback {f : P → Q} (hf : IsPosetCover f)
    (g : R → Q) (hg : Monotone g) : IsPosetCover (posetPullbackProjection f g) := by
  refine ⟨posetPullbackProjection_monotone f g, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨p, hp⟩ := hf.surj (g r)
    exact ⟨⟨(p, r), hp⟩, rfl⟩
  · intro a r h
    obtain ⟨b, hb, huniq⟩ := hf.up a.1.1 (g r) (a.2 ▸ hg h)
    refine ⟨⟨(b, r), hb.2⟩, ⟨⟨hb.1, h⟩, rfl⟩, ?_⟩
    intro c hc
    apply Subtype.ext
    exact Prod.ext (huniq c.1.1 ⟨hc.1.1, c.2.trans (congrArg g hc.2)⟩) hc.2
  · intro a r h
    obtain ⟨b, hb, huniq⟩ := hf.down a.1.1 (g r) (a.2 ▸ hg h)
    refine ⟨⟨(b, r), hb.2⟩, ⟨⟨hb.1, h⟩, rfl⟩, ?_⟩
    intro c hc
    apply Subtype.ext
    exact Prod.ext (huniq c.1.1 ⟨hc.1.1, c.2.trans (congrArg g hc.2)⟩) hc.2
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] (f : P → Q) (S : Set Q)
def posetCoverRestriction : {p : P // f p ∈ S} → S := fun p => ⟨f p.1, p.2⟩

theorem IsPosetCover.restriction (hf : IsPosetCover f) :
    IsPosetCover (posetCoverRestriction f S) := by
  refine ⟨fun _ _ h => hf.mono h, ?_, ?_, ?_⟩
  · intro q
    obtain ⟨p, hp⟩ := hf.surj q.1
    refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
    rw [hp]
    exact q.2
  · intro a q h
    obtain ⟨b, ⟨hab, hfb⟩, huniq⟩ := hf.up a.1 q.1 h
    have hb : f b ∈ S := by rw [hfb]; exact q.2
    refine ⟨⟨b, hb⟩, ⟨hab, Subtype.ext hfb⟩, ?_⟩
    intro c hc
    exact Subtype.ext (huniq c.1 ⟨hc.1, congrArg Subtype.val hc.2⟩)
  · intro a q h
    obtain ⟨b, ⟨hba, hfb⟩, huniq⟩ := hf.down a.1 q.1 h
    have hb : f b ∈ S := by rw [hfb]; exact q.2
    refine ⟨⟨b, hb⟩, ⟨hba, Subtype.ext hfb⟩, ?_⟩
    intro c hc
    exact Subtype.ext (huniq c.1 ⟨hc.1, congrArg Subtype.val hc.2⟩)
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
namespace IsPosetCover
variable (hf : IsPosetCover f)
include hf

/-- Canonical lift of an upward order homotopy through an actual poset cover. -/
def upTransform (g : Q → Q) (hg : ∀ q, q ≤ g q) (a : P) : P :=
  Classical.choose (hf.up a (g (f a)) (hg (f a)))

theorem upTransform_spec g hg a :
    a ≤ hf.upTransform g hg a ∧ f (hf.upTransform g hg a) = g (f a) :=
  (Classical.choose_spec (hf.up a (g (f a)) (hg (f a)))).1

theorem upTransform_monotone g (hm : Monotone g) hg :
    Monotone (hf.upTransform g hg) := by
  intro a b hab
  obtain ⟨c, hac, hcb, hfc⟩ := hf.exists_interval_lift
    (hab.trans (hf.upTransform_spec g hg b).1) (g (f a)) (hg (f a))
    (by rw [(hf.upTransform_spec g hg b).2]; exact hm (hf.mono hab))
  have hc := hf.up_inj hac
    (hf.upTransform_spec g hg a).1 (hfc.trans (hf.upTransform_spec g hg a).2.symm)
  exact hc ▸ hcb

theorem le_upTransform g hg a :
    a ≤ hf.upTransform g hg a := (hf.upTransform_spec g hg a).1

theorem upTransform_fixed g hg a
    (ha : g (f a) = f a) : hf.upTransform g hg a = a :=
  hf.up_inj (hf.le_upTransform g hg a) (le_refl a)
    ((hf.upTransform_spec g hg a).2.trans ha)

theorem strictMono : StrictMono f := by
  intro a b h
  apply lt_of_le_of_ne (hf.mono h.le)
  intro he
  have hb := hf.up_inj h.le (le_refl a) he.symm
  simp_all

end IsPosetCover
end

section
variable {X : Complex2.{u}} {o a b c : X.V}
def rootedPathLoop r (hr : IsPath X.src X.tgt r o a)
    p (hp : IsPath X.src X.tgt p a b)
    s (hs : IsPath X.src X.tgt s o b) : Loop X o :=
  ⟨r ++ p ++ revPath s, (hr.append hp).append (isPath_revPath hs)⟩

/-- Actual rooted path classes multiply by concatenation; the intermediate root path cancels. -/
theorem rootedPathLoop_append (r : List (X.E × Bool)) (hr : IsPath X.src X.tgt r o a)
    (p : List (X.E × Bool)) (hp : IsPath X.src X.tgt p a b)
    (s : List (X.E × Bool)) (hs : IsPath X.src X.tgt s o b)
    (q : List (X.E × Bool)) (hq : IsPath X.src X.tgt q b c)
    (t : List (X.E × Bool)) (ht : IsPath X.src X.tgt t o c) :
    Pi1.mk (rootedPathLoop r hr (p ++ q) (hp.append hq) t ht) =
      Pi1.mk (rootedPathLoop r hr p hp s hs) *
        Pi1.mk (rootedPathLoop s hs q hq t ht) := by
  apply Quotient.sound
  have h := (htpy_revPath_append hs).congr_append (hr.append hp)
    (hq.append (isPath_revPath ht))
  change Htpy X o o ((r ++ (p ++ q)) ++ revPath t)
    ((r ++ p ++ revPath s) ++ (s ++ q ++ revPath t))
  simpa using h.symm

/-- Closing the empty actual path at a vertex gives the trivial based loop. -/
theorem rootedPathLoop_nil (r : List (X.E × Bool)) (hr : IsPath X.src X.tgt r o a) :
    Pi1.mk (rootedPathLoop r hr [] rfl r hr) = 1 := by
  apply Quotient.sound
  change Htpy X o o _ _
  simpa [rootedPathLoop, List.append_nil] using htpy_append_revPath hr

/-- Close an actual oriented edge by actual paths from the root to its endpoints. -/
def rootedGermLoop (r : X.V → List (X.E × Bool))
    (hr : ∀ v, IsPath X.src X.tgt (r v) o v) (e : X.E × Bool) : Loop X o :=
  rootedPathLoop (r (germSrc X.src X.tgt e)) (hr _) [e] (isPath_single e)
    (r (germTgt X.src X.tgt e)) (hr _)

/-- Every actual rooted path class factors into its actual rooted single-edge classes. -/
theorem rootedPathLoop_eq_prod (r : X.V → List (X.E × Bool))
    (hr : ∀ v, IsPath X.src X.tgt (r v) o v)
    (p : List (X.E × Bool)) (a b : X.V) (hp : IsPath X.src X.tgt p a b) :
    Pi1.mk (rootedPathLoop (r a) (hr a) p hp (r b) (hr b)) =
      (p.map (fun e => Pi1.mk (rootedGermLoop r hr e))).prod := by
  induction p generalizing a with
  | nil =>
    subst b
    exact rootedPathLoop_nil _ _
  | cons e p ih =>
    obtain ⟨he, hp⟩ := hp
    subst a
    have h := rootedPathLoop_append (r (germSrc X.src X.tgt e)) (hr _)
      [e] (isPath_single e) (r (germTgt X.src X.tgt e)) (hr _) p hp (r b) (hr b)
    aesop

/-- Reversing an actual rooted germ inverts its actual loop class. -/
theorem rootedGermLoop_rev (r : X.V → List (X.E × Bool))
    (hr : ∀ v, IsPath X.src X.tgt (r v) o v) e :
    Pi1.mk (rootedGermLoop r hr (revGerm e)) =
      (Pi1.mk (rootedGermLoop r hr e))⁻¹ := by
  apply Quotient.sound
  simp only [rootedGermLoop, rootedPathLoop, germSrc_revGerm, germTgt_revGerm,
    revPath_append, revPath_revPath, revPath_cons, revPath_nil,
    List.nil_append, List.append_assoc]
  exact Htpy.refl _
end

section
variable (P : Type u) [PartialOrder P]
def StrictOrdEdge := {p : P × P // p.1 < p.2}
def StrictOrdTri := {p : P × P × P // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

def strictOrderCx : Complex2.{u} where
  V := P
  E := StrictOrdEdge P
  F := StrictOrdTri P
  src e := e.1.1
  tgt e := e.1.2
  base t := t.1.1
  att t := [((⟨(t.1.1, t.1.2.1), t.2.1⟩ : StrictOrdEdge P), true),
    ((⟨(t.1.2.1, t.1.2.2), t.2.2⟩ : StrictOrdEdge P), true),
    ((⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ : StrictOrdEdge P), false)]
  att_isLoop := fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The inclusion of nondegenerate simplices into the unnormalized cellular model. -/
def strictOrderIncl : Hom (strictOrderCx P) (orderCx P) where
  onV := id
  onE e := ⟨e.1, e.2.le⟩
  onF t := ⟨t.1, t.2.1.le, t.2.2.le⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

instance [Finite P] : Finite (strictOrderCx P).E :=
  inferInstanceAs (Finite {p : P × P // p.1 < p.2})
instance [Finite P] : Finite (strictOrderCx P).F :=
  inferInstanceAs (Finite {p : P × P × P // p.1 < p.2.1 ∧ p.2.1 < p.2.2})

variable {P}

/-- Erase a degenerate germ, retaining each genuine edge with its orientation. -/
def normalizeOrdGerm (e : (orderCx P).E × Bool) :
    List ((strictOrderCx P).E × Bool) := by
  classical
  exact if h : e.1.1.1 = e.1.1.2 then [] else
    [(⟨e.1.1, lt_of_le_of_ne e.1.2 h⟩, e.2)]

def normalizeOrdPath (p : List ((orderCx P).E × Bool)) :
    List ((strictOrderCx P).E × Bool) := p.flatMap normalizeOrdGerm

theorem normalizeOrdGerm_isPath e :
    IsPath (strictOrderCx P).src (strictOrderCx P).tgt (normalizeOrdGerm e)
      (germSrc (orderCx P).src (orderCx P).tgt e)
      (germTgt (orderCx P).src (orderCx P).tgt e) := by
  unfold normalizeOrdGerm
  split_ifs with h
  · obtain ⟨e, b⟩ := e
    cases b with
    | false => exact h.symm
    | true => exact h
  · exact isPath_single _

/-- Normalizing an edge path preserves both endpoints. -/
theorem normalizeOrdPath_isPath {p : List ((orderCx P).E × Bool)} {a b : P}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    IsPath (strictOrderCx P).src (strictOrderCx P).tgt (normalizeOrdPath p) a b := by
  induction p generalizing a with
  | nil => exact hp
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    exact (normalizeOrdGerm_isPath e).append (ih hp)

/-- Removing degenerate simplices preserves connectedness. -/
theorem strictOrderCx_isConnected (h : IsConnected (orderCx P)) :
    IsConnected (strictOrderCx P) := by
  intro a b
  obtain ⟨p, hp⟩ := h a b
  exact ⟨normalizeOrdPath p, normalizeOrdPath_isPath hp⟩

/-- The degenerate loop edge is null-homotopic, by its triangular relation. -/
theorem htpy_ordSelf_nil (a : P) :
    Htpy (orderCx P) a a [ordPos (le_refl a)] [] := by
  let e : Loop (orderCx P) a := ⟨[ordPos (le_refl a)], isPath_ordPos _⟩
  have hmul : Pi1.mk e * Pi1.mk e = Pi1.mk e :=
    Quotient.sound (htpy_orderCx_tri (le_refl a) (le_refl a))
  have hone := (mul_eq_left).mp hmul
  exact Quotient.exact hone

/-- The normalized single-germ path has the same homotopy class in the weak model. -/
theorem normalizeOrdGerm_htpy e :
    Htpy (orderCx P)
      (germSrc (orderCx P).src (orderCx P).tgt e)
      (germTgt (orderCx P).src (orderCx P).tgt e)
      (mapPath (strictOrderIncl P) (normalizeOrdGerm e)) [e] := by
  unfold normalizeOrdGerm
  split_ifs with h
  · obtain ⟨⟨⟨a, b⟩, hab⟩, o⟩ := e
    change a = b at h
    subst b
    cases o with
    | false =>
      have he := htpy_revPath (isPath_ordPos (le_refl a)) (htpy_ordSelf_nil a)
      simpa [mapPath, revPath, revGerm, ordPos, ordNeg, Bool.not, orderCx] using he.symm
    | true => exact (htpy_ordSelf_nil a).symm
  · exact Htpy.refl _

/-- Erasing degenerate edges does not change an edge path's homotopy class. -/
theorem normalizeOrdPath_htpy {p} {a b}
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a b) :
    Htpy (orderCx P) a b (mapPath (strictOrderIncl P) (normalizeOrdPath p)) p := by
  induction p generalizing a with
  | nil => exact Htpy.refl _
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    subst a
    erw [mapPath_append]
    exact Htpy.append_congr
      (isPath_mapPath (strictOrderIncl P) (normalizeOrdGerm_isPath e))
      (isPath_mapPath (strictOrderIncl P) (normalizeOrdPath_isPath hp))
      (normalizeOrdGerm_htpy e) (ih hp)

@[simp] theorem normalizeOrdPath_append (p q : List ((orderCx P).E × Bool)) :
    normalizeOrdPath (p ++ q) = normalizeOrdPath p ++ normalizeOrdPath q := by
  simp [normalizeOrdPath]

theorem normalizeOrdGerm_rev (e : (orderCx P).E × Bool) :
    normalizeOrdGerm (revGerm e) = revPath (normalizeOrdGerm e) := by
  unfold normalizeOrdGerm
  simp [revGerm]
  split_ifs <;> simp [revPath, revGerm]

/-- Each unnormalized triangular relation becomes a genuine triangular relation or a backtrack. -/
theorem normalizeOrdTri_nullhomotopic f :
    Htpy (strictOrderCx P) ((orderCx P).base f) ((orderCx P).base f)
      (normalizeOrdPath ((orderCx P).att f)) [] := by
  obtain ⟨⟨a, b, c⟩, hab, hbc⟩ := f
  by_cases he : a = b
  · subst b
    by_cases hf : a = c
    · simp_all [orderCx, normalizeOrdPath, normalizeOrdGerm, Htpy.refl]
    · have hg : IsPath (strictOrderCx P).src (strictOrderCx P).tgt
          [(⟨(a, c), lt_of_le_of_ne hbc hf⟩, true)] a c := ⟨rfl, rfl⟩
      simpa [orderCx, normalizeOrdPath, normalizeOrdGerm, hf, revPath, revGerm] using
        htpy_append_revPath hg
  · by_cases hf : b = c
    · subst c
      have hg : IsPath (strictOrderCx P).src (strictOrderCx P).tgt
          [(⟨(a, b), lt_of_le_of_ne hab he⟩, true)] a b := ⟨rfl, rfl⟩
      simpa [orderCx, normalizeOrdPath, normalizeOrdGerm, he, revPath, revGerm] using
        htpy_append_revPath hg
    · have hac := (lt_of_le_of_ne hab he |>.trans (lt_of_le_of_ne hbc hf)).ne
      let t : (strictOrderCx P).F := ⟨(a, b, c), lt_of_le_of_ne hab he, lt_of_le_of_ne hbc hf⟩
      have ht : Htpy (strictOrderCx P) a a ((strictOrderCx P).att t) [] :=
        Htpy.of_step ⟨(strictOrderCx P).att_isLoop t, rfl,
          Or.inr ⟨[], [], t, rfl, rfl⟩⟩
      simpa [t, strictOrderCx, orderCx, normalizeOrdPath, normalizeOrdGerm, he, hf, hac] using ht

/-- Normalize an elementary cancellation while retaining its endpoints. -/
theorem normalizeOrdPath_step {a b : P} {l l' : List ((orderCx P).E × Bool)}
    (h : Step (orderCx P) a b l l') :
    Htpy (strictOrderCx P) a b (normalizeOrdPath l) (normalizeOrdPath l') := by
  obtain ⟨hl, _, hc⟩ := h
  rcases hc with ⟨p, q, e, rfl, rfl⟩ | ⟨p, q, f, rfl, rfl⟩
  · obtain ⟨v, hp, hh⟩ := isPath_append_iff.mp hl
    obtain ⟨hv, hr⟩ := hh
    subst v
    have hq : IsPath (orderCx P).src (orderCx P).tgt q
        (germSrc (orderCx P).src (orderCx P).tgt e) b := by
      simpa only [germTgt_revGerm (X := orderCx P)] using hr.2
    have he := htpy_append_revPath (normalizeOrdGerm_isPath e)
    have ht := he.congr_append (normalizeOrdPath_isPath hp) (normalizeOrdPath_isPath hq)
    simpa only [normalizeOrdPath_append, normalizeOrdPath, List.flatMap_append, List.flatMap_cons,
      normalizeOrdGerm_rev, List.append_assoc, List.append_nil] using ht
  · rw [List.append_assoc] at hl
    obtain ⟨v, hp, hh⟩ := isPath_append_iff.mp hl
    have hv := hh.1
    subst v
    have hq := hh.2.2.2
    have ht := (normalizeOrdTri_nullhomotopic f).congr_append
      (normalizeOrdPath_isPath hp) (normalizeOrdPath_isPath hq)
    simpa using ht

/-- Normalization preserves edge-path homotopy. -/
theorem normalizeOrdPath_homotopic {a b : P} {p q : List ((orderCx P).E × Bool)}
    (h : Htpy (orderCx P) a b p q) :
    Htpy (strictOrderCx P) a b (normalizeOrdPath p) (normalizeOrdPath q) := by
  induction h with
  | refl => exact Htpy.refl _
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact ih.trans (normalizeOrdPath_step hs)
    · exact ih.trans (normalizeOrdPath_step hs).symm

/-- Normalization on edge-loop classes. -/
def strictPi1Normalize a : Pi1 (orderCx P) a →* Pi1 (strictOrderCx P) a where
  toFun := Quotient.map (fun p =>
    ⟨normalizeOrdPath p.1, normalizeOrdPath_isPath p.2⟩)
    (fun _ _ h => normalizeOrdPath_homotopic h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    apply Quotient.sound
    change Htpy (strictOrderCx P) _ _ (normalizeOrdPath (p.val ++ q.val))
      (normalizeOrdPath p.val ++ normalizeOrdPath q.val)
    rw [normalizeOrdPath_append]
    exact Htpy.refl _

theorem normalizeOrdGerm_strict (e : (strictOrderCx P).E × Bool) :
    normalizeOrdGerm ((strictOrderIncl P).onE e.1, e.2) = [e] := by
  have hn := e.1.2.ne
  simp [normalizeOrdGerm, strictOrderIncl, hn]

theorem normalizeOrdPath_map_strict p :
    normalizeOrdPath (mapPath (strictOrderIncl P) p) = p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    change normalizeOrdGerm ((strictOrderIncl P).onE e.1, e.2) ++
      normalizeOrdPath (mapPath (strictOrderIncl P) p) = e :: p
    rw [normalizeOrdGerm_strict, ih]
    rfl

/-- The genuine simplicial two-skeleton has exactly the same edge-path fundamental group
as the weak-chain model. No group comparison is supplied as a hypothesis. -/
def strictOrderPi1Equiv a :
    Pi1 (strictOrderCx P) a ≃* Pi1 (orderCx P) a where
  toFun := pi1Map (strictOrderIncl P) a
  invFun := strictPi1Normalize a
  left_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h p =>
      apply Quotient.sound
      change Htpy (strictOrderCx P) a a
        (normalizeOrdPath (mapPath (strictOrderIncl P) p.1)) p.1
      rw [normalizeOrdPath_map_strict]
      exact Htpy.refl _
  right_inv := by
    intro z
    induction z using Quotient.inductionOn with
    | h p => exact Quotient.sound (normalizeOrdPath_htpy p.2)
  map_mul' := (pi1Map (strictOrderIncl P) a).map_mul

section Maps
variable {Q : Type u} [PartialOrder Q]

/-- A strict monotone map induces a cellular map on genuine simplicial two-skeleta. -/
def strictOrderCxMap (f : P → Q) (hf : StrictMono f) :
    Hom (strictOrderCx P) (strictOrderCx Q) where
  onV := f
  onE e := ⟨(f e.1.1, f e.1.2), hf e.2⟩
  onF t := ⟨(f t.1.1, f t.1.2.1, f t.1.2.2), hf t.2.1, hf t.2.2⟩
  src_onE _ := rfl
  tgt_onE _ := rfl
  base_onF _ := rfl
  att_onF _ := rfl

end Maps
end

section
variable {P : Type u} [PartialOrder P]
theorem htpy_ordNegSelf_nil (a : P) :
    Htpy (orderCx P) a a [ordNeg (le_refl a)] [] := by
  have h := htpy_revPath (isPath_ordPos (le_refl a)) (htpy_ordSelf_nil a)
  tauto

/-- Reflexive edge conjugation does not alter the actual based loop class. -/
theorem htpy_reflexive_conjugation {a : P} (p : List ((orderCx P).E × Bool))
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    Htpy (orderCx P) a a ([ordNeg (le_refl a)] ++ p ++ [ordPos (le_refl a)]) p := by
  have h1 := (htpy_ordNegSelf_nil a).congr_append (isPath_nil' a)
    (hp.append (isPath_ordPos (le_refl a)))
  have h2 := (htpy_ordSelf_nil a).congr_append hp (isPath_nil' a)
  have h1' : Htpy (orderCx P) a a
      ([ordNeg (le_refl a)] ++ p ++ [ordPos (le_refl a)]) (p ++ [ordPos (le_refl a)]) := by
    simpa using h1
  grind [le_refl, h1'.trans]

/-- Order-homotopic actual maps agreeing at the basepoint induce homotopic based loops. -/
theorem htpy_loop_mapPath_le_fixed {Q : Type u} [PartialOrder Q]
    {f g} hf hg (hfg : ∀ x, f x ≤ g x)
    {a} (hfix : f a = g a) p
    (hp : IsPath (orderCx P).src (orderCx P).tgt p a a) :
    Htpy (orderCx Q) (f a) (f a) (mapPath (orderCxMap f hf) p)
      (mapPath (orderCxMap g hg) p) := by
  have hn := htpy_loop_mapPath_le hf hg hfg hp
  have he : (⟨(f a, g a), hfg a⟩ : OrdEdge Q) = ⟨(f a, f a), le_refl (f a)⟩ :=
    Subtype.ext (Prod.ext rfl hfix.symm)
  change Htpy (orderCx Q) (g a) (g a) (mapPath (orderCxMap g hg) p)
    ([(⟨(f a, g a), hfg a⟩, false)] ++ mapPath (orderCxMap f hf) p ++
      [(⟨(f a, g a), hfg a⟩, true)]) at hn
  rw [he, ← hfix] at hn
  exact (hn.trans (htpy_reflexive_conjugation _ (isPath_mapPath (orderCxMap f hf) hp))).symm
end

section
variable {X S : Type u} [PartialOrder X] [PartialOrder S] (a : S →o X)
theorem cylinder_loop_retraction x
    p
    (hp : IsPath (orderCx (CylP a)).src (orderCx (CylP a)).tgt p (cylIn a x) (cylIn a x)) :
    Htpy (orderCx (CylP a)) (cylIn a x) (cylIn a x) p
      (mapPath (orderCxMap (cylIn a) (cylIn_monotone a))
        (mapPath (orderCxMap (cylRetr a) (cylRetr_monotone a)) p)) := by
  have h := htpy_loop_mapPath_le_fixed monotone_id (cylCollapse_monotone a)
    (le_cylIn_cylRetr a) (a := cylIn a x) rfl p hp
  simp_all [mapPath, List.map_map, Function.comp_def, orderCxMap, cylCollapse]

/-- The actual base inclusion surjects onto the cylinder fundamental group. -/
theorem cylinder_pi1_surjective x :
    Function.Surjective (pi1Map (orderCxMap (cylIn a) (cylIn_monotone a)) x) := by
  intro z
  induction z using Quotient.inductionOn with
  | h p =>
    refine ⟨Pi1.mk ⟨mapPath (orderCxMap (cylRetr a) (cylRetr_monotone a)) p.val,
      isPath_mapPath (orderCxMap (cylRetr a) (cylRetr_monotone a)) p.property⟩,
      Quotient.sound ?_⟩
    exact (cylinder_loop_retraction a x p.val p.property).symm
end

section
variable (P : Type u) [PartialOrder P]
def UOrder (a : P) := UV (orderCx P) a

variable {P} {a : P}

def uOrderEnd (v : UOrder P a) : P := endV v

def uOrderStep (v : UOrder P a) (q : P) (h : uOrderEnd v ≤ q) :
    UOrder P a := extend (ordPos h) v

theorem uOrderStep_end (v : UOrder P a) (q : P) (h : uOrderEnd v ≤ q) :
    uOrderEnd (uOrderStep v q h) = q := endV_extend rfl

theorem uOrderStep_refl (v : UOrder P a) :
    uOrderStep v (uOrderEnd v) (le_refl _) = v := by
  have h := extendList_htpy (c := (v : UV (orderCx P) a))
    (isPath_ordPos (le_refl (uOrderEnd v))) (htpy_ordSelf_nil (uOrderEnd v))
  tauto

/-- Triangle homotopy makes successive lifted comparabilities compose. -/
theorem uOrderStep_comp (v : UOrder P a) {q r : P} (h : uOrderEnd v ≤ q) (hqr : q ≤ r) :
    uOrderStep (uOrderStep v q h) r ((uOrderStep_end v q h).le.trans hqr) =
      uOrderStep v r (h.trans hqr) := by
  have ht := extendList_htpy (X := orderCx P) (c := (v : UV (orderCx P) a))
    ((isPath_ordPos (P := P) h).append (isPath_ordPos (P := P) hqr))
    (htpy_orderCx_tri (P := P) h hqr)
  have hg : ordPos ((uOrderStep_end v q h).le.trans hqr) = ordPos hqr := by
    apply Prod.ext
    · simp [uOrderStep_end]
    · rfl
  change extend (ordPos ((uOrderStep_end v q h).le.trans hqr))
    (extend (ordPos h) v) = extend (ordPos (h.trans hqr)) v
  simp_all

def UOrderLe (v w : UOrder P a) : Prop :=
  ∃ h : uOrderEnd v ≤ uOrderEnd w, uOrderStep v (uOrderEnd w) h = w

theorem uOrderStep_eq_of_end_eq (v : UOrder P a) (q : P)
    (h : uOrderEnd v ≤ q) (hq : q = uOrderEnd v) : uOrderStep v q h = v := by
  subst q
  exact uOrderStep_refl v

instance uOrderPartialOrder : PartialOrder (UOrder P a) where
  le := UOrderLe
  le_refl v := ⟨le_refl _, uOrderStep_refl v⟩
  le_trans v w z hvw hwz := by
    obtain ⟨hvw, hew⟩ := hvw
    obtain ⟨hwz, hez⟩ := hwz
    refine ⟨hvw.trans hwz, ?_⟩
    have hc := uOrderStep_comp v hvw hwz
    simp only [hew] at hc
    exact hc.symm.trans hez
  le_antisymm v w hvw hwv := by
    obtain ⟨hvw, hew⟩ := hvw
    obtain ⟨hwv, _⟩ := hwv
    have h : uOrderEnd v = uOrderEnd w := le_antisymm hvw hwv
    have he : uOrderStep v (uOrderEnd w) hvw = v :=
      uOrderStep_eq_of_end_eq v _ hvw h.symm
    exact he.symm.trans hew

theorem uOrderEnd_monotone : Monotone (uOrderEnd (P := P) (a := a)) :=
  fun _ _ h => h.1
end

section
variable {P : Type u} [PartialOrder P] {a : P}
theorem uOrderStep_deckV (g : Pi1 (orderCx P) a) (v : UOrder P a) (q : P)
    (h : uOrderEnd v ≤ q) :
    uOrderStep (deckV g v) q (by simpa only [uOrderEnd, endV_deckV] using h) =
      deckV g (uOrderStep v q h) := by
  have he : ordPos (by simpa [uOrderEnd, endV_deckV] using h :
      uOrderEnd (deckV g v) ≤ q) = ordPos h := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (endV_deckV g v) rfl
    · rfl
  unfold uOrderStep
  rw [he, extend_deckV]

/-- The actual deck action preserves the genuine lifted partial order. -/
theorem uOrder_deckV_monotone (g : Pi1 (orderCx P) a) :
    @Monotone (UOrder P a) (UOrder P a)
      (uOrderPartialOrder (P := P) (a := a)).toPreorder
      (uOrderPartialOrder (P := P) (a := a)).toPreorder (deckV g) := by
  intro v z hvz
  obtain ⟨h, he⟩ := hvz
  refine ⟨by simpa only [uOrderEnd, endV_deckV] using h, ?_⟩
  have hs := uOrderStep_deckV g v (uOrderEnd z) h
  simp_all [uOrderEnd, endV_deckV]

/-- Deck transformations are actual order isomorphisms of the path-class cover. -/
def uOrderDeckOrderIso (g : Pi1 (orderCx P) a) : UOrder P a ≃o UOrder P a where
  toFun := deckV g
  invFun := deckV g⁻¹
  left_inv v := by rw [← deckV_mul, inv_mul_cancel, deckV_one]
  right_inv v := by rw [← deckV_mul, mul_inv_cancel, deckV_one]
  map_rel_iff' {v z} := by
    change UOrderLe (deckV g v) (deckV g z) ↔ UOrderLe v z
    constructor
    · intro h
      have hi := uOrder_deckV_monotone g⁻¹ h
      change UOrderLe (deckV g⁻¹ (deckV g v)) (deckV g⁻¹ (deckV g z)) at hi
      simpa only [← deckV_mul, inv_mul_cancel, deckV_one] using hi
    · exact fun h => uOrder_deckV_monotone g h

/-- The deck action on the actual lifted-order type. -/
def uOrderDeck (g : Pi1 (orderCx P) a) (v : UOrder P a) : UOrder P a := deckV g v

theorem uOrderDeck_end (g : Pi1 (orderCx P) a) (v : UOrder P a) :
    uOrderEnd (uOrderDeck g v) = uOrderEnd v := endV_deckV g v
theorem uOrderStep_le (v : UOrder P a) (q : P) (h : uOrderEnd v ≤ q) :
    v ≤ uOrderStep v q h := by
  change UOrderLe _ _
  unfold UOrderLe
  simp only [uOrderStep_end]
  grind



def uOrderBack (v : UOrder P a) (q : P) (h : q ≤ uOrderEnd v) :
    UOrder P a := extend (ordNeg h) v

theorem uOrderBack_end (v : UOrder P a) (q : P) (h : q ≤ uOrderEnd v) :
    uOrderEnd (uOrderBack v q h) = q := endV_extend rfl

theorem uOrderBack_le (v : UOrder P a) (q : P) (h : q ≤ uOrderEnd v) :
    uOrderBack v q h ≤ v := by
  let hb :=
    (uOrderBack_end v q h).le.trans h
  refine ⟨hb, ?_⟩
  have hg : ordPos hb = revGerm (ordNeg h) := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (uOrderBack_end v q h) rfl
    · rfl
  change extend (ordPos hb) (extend (ordNeg h) v) = v
  rw [hg]
  exact extend_revGerm rfl


/-- The endpoint map of actual path classes is a poset covering whenever the base
order complex is connected. -/
theorem uOrderEnd_isPosetCover (hc : IsConnected (orderCx P)) :
    IsPosetCover (uOrderEnd (P := P) (a := a)) where
  mono := uOrderEnd_monotone
  surj := endV_surjective hc
  up := (fun v q h => by
      refine ⟨uOrderStep v q h, ⟨uOrderStep_le v q h, uOrderStep_end v q h⟩, ?_⟩
      intro w hw
      obtain ⟨hle, he⟩ := hw.1
      simp_all)
  down := (fun v q h => by
      refine ⟨uOrderBack v q h, ⟨uOrderBack_le v q h, uOrderBack_end v q h⟩, ?_⟩
      intro w hw
      obtain ⟨hle, he⟩ := hw.1
      have hg : ordNeg hle = ordNeg h := by simp_all
      have hr : extend (ordNeg h) (extend (ordPos hle) w) = w := by
        rw [← hg]
        exact extend_revGerm (eb := ordPos hle) rfl
      have ht := congrArg (extend (ordNeg h)) he
      exact hr.symm.trans ht)

def uOrderEdge (e : OrdEdge (UOrder P a)) : UE (orderCx P) a :=
  ⟨(e.1.1, ⟨(uOrderEnd e.1.1, uOrderEnd e.1.2), uOrderEnd_monotone e.2⟩), rfl⟩

def uOrderFace (t : OrdTri (UOrder P a)) : UF (orderCx P) a :=
  ⟨(t.1.1, ⟨(uOrderEnd t.1.1, uOrderEnd t.1.2.1, uOrderEnd t.1.2.2),
    uOrderEnd_monotone t.2.1, uOrderEnd_monotone t.2.2⟩), rfl⟩

theorem uOrder_up_injective {v w z : UOrder P a} (hw : v ≤ w) (hz : v ≤ z)
    (he : uOrderEnd w = uOrderEnd z) : w = z := by
  obtain ⟨hvw, ew⟩ := hw
  obtain ⟨hvz, ez⟩ := hz
  simp_all

theorem uOrderEdge_injective : Function.Injective (uOrderEdge (P := P) (a := a)) := by
  intro e f h
  have hroot := congrArg (fun g => g.1.1) h
  have hend :=
    congrArg (fun g => g.1.2.1.2) h
  have ht := uOrder_up_injective e.2 (hroot ▸ f.2) hend
  exact Subtype.ext (Prod.ext hroot ht)

theorem uOrderFace_injective : Function.Injective (uOrderFace (P := P) (a := a)) := by
  intro t s h
  have hroot := congrArg (fun g => g.1.1) h
  have hmid :=
    congrArg (fun g => g.1.2.1.2.1) h
  have htop :=
    congrArg (fun g => g.1.2.1.2.2) h
  have hm := uOrder_up_injective t.2.1 (hroot ▸ s.2.1) hmid
  have ht :=
    uOrder_up_injective (t.2.1.trans t.2.2) (hroot ▸ s.2.1.trans s.2.2) htop
  exact Subtype.ext (Prod.ext hroot (Prod.ext hm ht))

theorem uOrderEdge_surjective : Function.Surjective (uOrderEdge (P := P) (a := a)) := by
  rintro ⟨⟨v, e⟩, hv⟩
  have hv' : uOrderEnd (v : UOrder P a) = e.1.1 := hv
  let h : uOrderEnd (v : UOrder P a) ≤ e.1.2 := hv'.le.trans e.2
  let w := uOrderStep (v : UOrder P a) e.1.2 h
  refine ⟨⟨(v, w), uOrderStep_le v _ h⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext hv (uOrderStep_end v _ h))))

theorem uOrderFace_surjective : Function.Surjective (uOrderFace (P := P) (a := a)) := by
  rintro ⟨⟨v, t⟩, hv⟩
  have hv' : uOrderEnd (v : UOrder P a) = t.1.1 := hv
  let h : uOrderEnd (v : UOrder P a) ≤ t.1.2.1 := hv'.le.trans t.2.1
  let w := uOrderStep (v : UOrder P a) t.1.2.1 h
  let h' := (uOrderStep_end v _ h).le.trans t.2.2
  let z := uOrderStep w t.1.2.2 h'
  refine ⟨⟨(v, w, z), uOrderStep_le v _ h, uOrderStep_le w _ h'⟩, ?_⟩
  exact Subtype.ext (Prod.ext rfl (Subtype.ext
    (Prod.ext hv (Prod.ext (uOrderStep_end v _ h) (uOrderStep_end w _ h')))))

end

section
variable {X : Complex2.{u}} {o a b : X.V}
theorem extendList_deckV (g : Pi1 X o) (p : List (X.E × Bool)) (v : UV X o) :
    extendList p (deckV g v) = deckV g (extendList p v) := by
  induction p generalizing v with
  | nil => rfl
  | cons e p ih => simp_all [extendList_cons, extend_deckV]

/-- A loop acting on the base cover vertex is its actual lifted endpoint. -/
theorem deckV_loop_base l :
    deckV (Pi1.mk l) (UV.base X o) = extendList l.1 (UV.base X o) := by
  let r : PathFrom X o := ⟨l.1, by rw [endpt_eq_of_isPath l.2]; exact l.2⟩
  have h : extendList l.1 (UV.base X o) = UV.mk r :=
    extendList_mk (p := ⟨[], rfl⟩) (r := r) l.2 rfl
  rw [h]
  apply Quotient.sound
  change Htpy X o (endpt X o (l.1 ++ [])) (l.1 ++ []) l.1
  simp [List.append_nil]
  exact Htpy.refl _

/-- The endpoint after a path is the translated reference endpoint at its target. -/
theorem extendList_reference_gauge
    {r p s : List (X.E × Bool)}
    (hr : IsPath X.src X.tgt r o a) (hp : IsPath X.src X.tgt p a b)
    (hs : IsPath X.src X.tgt s o b) :
    extendList p (extendList r (UV.base X o)) =
      deckV (Pi1.mk ⟨r ++ p ++ revPath s, (hr.append hp).append (isPath_revPath hs)⟩)
        (extendList s (UV.base X o)) := by
  rw [← extendList_deckV, deckV_loop_base, ← extendList_append, ← extendList_append]
  have h : Htpy X o b (r ++ p) ((r ++ p ++ revPath s) ++ s) := by
    have hc := Htpy.append_congr (hr.append hp)
      ((isPath_revPath hs).append hs) (Htpy.refl (r ++ p)) (htpy_revPath_append hs)
    simpa using hc.symm
  exact extendList_htpy (hr.append hp) h
end

end FiniteChains.Comb

namespace FiniteChains.Comb.IsPosetCover
section
variable {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [Preorder R]
  {f : P → Q} (hf : IsPosetCover f)
def lowerMapLift (a : R → P) (b : R → Q)
    (hab : ∀ x, b x ≤ f (a x)) (x : R) : P :=
  Classical.choose (hf.down (a x) (b x) (hab x))

theorem lowerMapLift_spec (a : R → P) (b : R → Q)
    (hab : ∀ x, b x ≤ f (a x)) x :
    hf.lowerMapLift a b hab x ≤ a x ∧ f (hf.lowerMapLift a b hab x) = b x :=
  (Classical.choose_spec (hf.down (a x) (b x) (hab x))).1

theorem lowerMapLift_monotone (a : R → P) (b : R → Q)
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ x, b x ≤ f (a x)) :
    Monotone (hf.lowerMapLift a b hab) := by
  intro x y hxy
  have hx := hf.lowerMapLift_spec a b hab x
  have hy := hf.lowerMapLift_spec a b hab y
  obtain ⟨c, hxc, hcy, hfc⟩ := hf.exists_interval_lift (hx.1.trans (ha hxy)) (b y)
    (hx.2 ▸ hb hxy) (hab y)
  have he := hf.down_inj hcy hy.1 (hfc.trans hy.2.symm)
  exact he ▸ hxc

def upperMapLift (a : R → P) (b : R → Q)
    (hab : ∀ x, f (a x) ≤ b x) (x : R) : P :=
  Classical.choose (hf.up (a x) (b x) (hab x))

theorem upperMapLift_spec (a : R → P) (b : R → Q)
    (hab : ∀ x, f (a x) ≤ b x) x :
    a x ≤ hf.upperMapLift a b hab x ∧ f (hf.upperMapLift a b hab x) = b x :=
  (Classical.choose_spec (hf.up (a x) (b x) (hab x))).1

theorem upperMapLift_monotone (a : R → P) (b : R → Q)
    (ha : Monotone a) (hb : Monotone b) (hab : ∀ x, f (a x) ≤ b x) :
    Monotone (hf.upperMapLift a b hab) := by
  intro x y hxy
  have hx := hf.upperMapLift_spec a b hab x
  have hy := hf.upperMapLift_spec a b hab y
  obtain ⟨c, hxc, hcy, hfc⟩ := hf.exists_interval_lift ((ha hxy).trans hy.1) (b x)
    (hab x) (hy.2 ▸ hb hxy)
  have he := hf.up_inj hxc hx.1 (hfc.trans hx.2.symm)
  exact he ▸ hcy

/-- A constant endpoint lifts to a map constant on every comparability component. -/
theorem upperMapLift_constant_comparable (a : R → P) (ha : Monotone a)
    b (hab : ∀ x, f (a x) ≤ b) {x y} (hxy : x ≤ y) :
    hf.upperMapLift a (fun _ => b) hab x = hf.upperMapLift a (fun _ => b) hab y := by
  have hx := hf.upperMapLift_spec a (fun _ => b) hab x
  have hy := hf.upperMapLift_spec a (fun _ => b) hab y
  exact hf.up_inj hx.1 ((ha hxy).trans hy.1) (hx.2.trans hy.2.symm)

include hf in
/-- Relabelling the base by an order isomorphism preserves actual interval lifting. -/
theorem postcomp_orderIso {S : Type u} [PartialOrder S] (e : Q ≃o S) :
    IsPosetCover (fun x => e (f x)) := by
  refine ⟨e.monotone.comp hf.mono, e.surjective.comp hf.surj, ?_, ?_⟩
  · intro a q h
    obtain ⟨b, hb, huniq⟩ := hf.up a (e.symm q) (by
      simpa [e.symm_apply_apply] using e.symm.monotone h)
    refine ⟨b, ⟨hb.1, by rw [hb.2, e.apply_symm_apply]⟩, ?_⟩
    intro c hc
    exact huniq c ⟨hc.1, by simpa [e.symm_apply_apply] using congrArg e.symm hc.2⟩
  · intro a q h
    obtain ⟨b, hb, huniq⟩ := hf.down a (e.symm q) (by
      simpa [e.symm_apply_apply] using e.symm.monotone h)
    refine ⟨b, ⟨hb.1, by rw [hb.2, e.apply_symm_apply]⟩, ?_⟩
    intro c hc
    exact huniq c ⟨hc.1, by simpa [e.symm_apply_apply] using congrArg e.symm hc.2⟩
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
variable (hf : IsPosetCover f) (g : Q → Q) (hg : ∀ q, g q ≤ q)
  (b : Q) (hb : ∀ q, g q ≤ b)
def roofTransform (a : P) : P :=
  Classical.choose (hf.up (hf.downTransform g hg a) b
    ((hf.downTransform_spec g hg a).2 ▸ hb (f a)))

theorem roofTransform_spec a :
    hf.downTransform g hg a ≤ hf.roofTransform g hg b hb a ∧
      f (hf.roofTransform g hg b hb a) = b :=
  (Classical.choose_spec (hf.up (hf.downTransform g hg a) b
    ((hf.downTransform_spec g hg a).2 ▸ hb (f a)))).1

/-- Comparable vertices have exactly the same lifted endpoint. -/
theorem roofTransform_comparable_equal (hmono : Monotone g)
    {a a'} (haa' : a ≤ a') :
    hf.roofTransform g hg b hb a = hf.roofTransform g hg b hb a' := by
  have ha := hf.roofTransform_spec g hg b hb a
  have ha' := hf.roofTransform_spec g hg b hb a'
  exact hf.up_inj ha.1
    ((hf.downTransform_monotone g hmono hg haa').trans ha'.1)
    (ha.2.trans ha'.2.symm)

theorem roofTransform_monotone (hmono : Monotone g) :
    Monotone (hf.roofTransform g hg b hb) := by
  intro a a' haa'
  exact le_of_eq (hf.roofTransform_comparable_equal g hg b hb hmono haa')
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
  (hf : IsPosetCover f)
def strictEdgeLiftFrom (e : StrictOrdEdge Q) (v : P) (hv : f v = e.1.1) :
    StrictOrdEdge P := by
  let h : f v ≤ e.1.2 := hv.symm ▸ e.2.le
  let q := Classical.choose (hf.up v e.1.2 h)
  have hq : v ≤ q ∧ f q = e.1.2 := (Classical.choose_spec (hf.up v e.1.2 h)).1
  exact ⟨(v, q), lt_of_le_of_ne hq.1 (by
    intro he
    exact e.2.ne (hv.symm.trans ((congrArg f he).trans hq.2)))⟩

theorem strictEdgeLiftFrom_projection e v hv :
    (strictOrderCxMap f hf.strictMono).onE (hf.strictEdgeLiftFrom e v hv) = e := by
  apply Subtype.ext
  apply Prod.ext hv
  exact (Classical.choose_spec (hf.up v e.1.2 (hv.symm ▸ e.2.le))).1.2

theorem strictEdgeLiftFrom_unique e v hv
    r (hr : (strictOrderCxMap f hf.strictMono).onE r = e)
    (hs : r.1.1 = v) : r = hf.strictEdgeLiftFrom e v hv := by
  apply Subtype.ext
  apply Prod.ext hs
  have hp := congrArg (fun s => s.1.2)
    (hr.trans (hf.strictEdgeLiftFrom_projection e v hv).symm)
  exact hf.up_inj (a := v) (hs ▸ r.2.le) (hf.strictEdgeLiftFrom e v hv).2.le hp

/-- The actual unique lift of a strict edge to a specified actual target vertex. -/
def strictEdgeLiftTo (e : StrictOrdEdge Q) (v : P) (hv : f v = e.1.2) :
    StrictOrdEdge P := by
  let h : e.1.1 ≤ f v := hv.symm ▸ e.2.le
  let q := Classical.choose (hf.down v e.1.1 h)
  have hq : q ≤ v ∧ f q = e.1.1 := (Classical.choose_spec (hf.down v e.1.1 h)).1
  exact ⟨(q, v), lt_of_le_of_ne hq.1 (by
    intro he
    exact e.2.ne (hq.2.symm.trans ((congrArg f he).trans hv)))⟩

theorem strictEdgeLiftTo_projection e v hv :
    (strictOrderCxMap f hf.strictMono).onE (hf.strictEdgeLiftTo e v hv) = e := by
  apply Subtype.ext
  apply Prod.ext
  · exact (Classical.choose_spec (hf.down v e.1.1 (hv.symm ▸ e.2.le))).1.2
  · exact hv

theorem strictEdgeLiftTo_unique e v hv
    r (hr : (strictOrderCxMap f hf.strictMono).onE r = e)
    (ht : r.1.2 = v) : r = hf.strictEdgeLiftTo e v hv := by
  apply Subtype.ext
  apply Prod.ext
  · have hp := congrArg (fun s => s.1.1)
      (hr.trans (hf.strictEdgeLiftTo_projection e v hv).symm)
    exact hf.down_inj (a := v) (ht ▸ r.2.le) (hf.strictEdgeLiftTo e v hv).2.le hp
  · exact ht
end

section
variable {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
  {f : P → Q}
theorem postcompose_orderIso (hf : IsPosetCover f) (e : Q ≃o R) :
    IsPosetCover (fun p => e (f p)) where
  mono := e.monotone.comp hf.mono
  surj := e.surjective.comp hf.surj
  up a r har := by
    have ha : f a ≤ e.symm r := by
      simpa [OrderIso.symm_apply_apply] using e.symm.monotone har
    obtain ⟨b, ⟨hab, hfb⟩, hu⟩ := hf.up a (e.symm r) ha
    refine ⟨b, ⟨hab, by rw [hfb, e.apply_symm_apply]⟩, ?_⟩
    rintro c ⟨hac, hec⟩
    apply hu c
    exact ⟨hac, by simpa [OrderIso.symm_apply_apply] using congrArg e.symm hec⟩
  down a r hra := by
    have ha : e.symm r ≤ f a := by
      simpa [OrderIso.symm_apply_apply] using e.symm.monotone hra
    obtain ⟨b, ⟨hba, hfb⟩, hu⟩ := hf.down a (e.symm r) ha
    refine ⟨b, ⟨hba, by rw [hfb, e.apply_symm_apply]⟩, ?_⟩
    rintro c ⟨hca, hec⟩
    apply hu c
    exact ⟨hca, by simpa [OrderIso.symm_apply_apply] using congrArg e.symm hec⟩
end

section
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q] {f : P → Q}
  (hf : IsPosetCover f)
def strictMap : Hom (strictOrderCx P) (strictOrderCx Q) := strictOrderCxMap f hf.strictMono

theorem strictMap_isCovering : IsCovering hf.strictMap := by
  refine ⟨hf.surj, fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨e, b⟩, he⟩ ⟨⟨e', b'⟩, he'⟩ hEq
    have hb : b = b' := congrArg (fun g => g.1.2) hEq
    subst hb
    have hE : (f e.1.1, f e.1.2) = (f e'.1.1, f e'.1.2) := congrArg (fun g => g.1.1.1) hEq
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    cases b
    · exact Prod.ext (hf.down_inj (a := a) (he ▸ e.2.le) (he' ▸ e'.2.le) (congrArg Prod.fst hE)) (he.trans he'.symm)
    · exact Prod.ext (he.trans he'.symm) (hf.up_inj (a := a) (he ▸ e.2.le) (he' ▸ e'.2.le) (congrArg Prod.snd hE))
  · rintro ⟨⟨d, b⟩, hd⟩
    cases b
    · have hfa : f a = d.1.2 := hd.symm
      obtain ⟨c, ⟨hca, hfc⟩, _⟩ := hf.down a d.1.1 (hfa ▸ d.2.le)
      exact ⟨⟨(⟨(c, a), lt_of_le_of_ne hca fun he => d.2.ne (hfc.symm.trans ((congrArg f he).trans hfa))⟩, false), rfl⟩,
        Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfc hfa)) rfl)⟩
    · have hfa : f a = d.1.1 := hd.symm
      obtain ⟨c, ⟨hac, hfc⟩, _⟩ := hf.up a d.1.2 (hfa ▸ d.2.le)
      exact ⟨⟨(⟨(a, c), lt_of_le_of_ne hac fun he => d.2.ne (hfa.symm.trans ((congrArg f he).trans hfc))⟩, true), rfl⟩,
        Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa hfc)) rfl)⟩
  · rintro t t' hEq
    have hbase : t.1.1 = t'.1.1 := congrArg (fun z => z.1.2) hEq
    have hT : (f t.1.1, f t.1.2.1, f t.1.2.2) = (f t'.1.1, f t'.1.2.1, f t'.1.2.2) := congrArg (fun z => z.1.1.1) hEq
    exact Subtype.ext (Prod.ext hbase (Prod.ext
      (hf.up_inj t.2.1.le (hbase ▸ t'.2.1.le) (congrArg (fun z => z.2.1) hT))
      (hf.up_inj (t.2.1.trans t.2.2).le (hbase ▸ (t'.2.1.trans t'.2.2).le) (congrArg (fun z => z.2.2) hT))))
  · rintro ⟨⟨s, a⟩, hs⟩
    have hfa : f a = s.1.1 := hs.symm
    obtain ⟨b, ⟨hab, hfb⟩, _⟩ := hf.up a s.1.2.1 (hfa ▸ s.2.1.le)
    obtain ⟨c, ⟨hbc, hfc⟩, _⟩ := hf.up b s.1.2.2 (hfb ▸ s.2.2.le)
    exact ⟨⟨(a, b, c), lt_of_le_of_ne hab fun he => s.2.1.ne (hfa.symm.trans ((congrArg f he).trans hfb)),
        lt_of_le_of_ne hbc fun he => s.2.2.ne (hfb.symm.trans ((congrArg f he).trans hfc))⟩,
      Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hfa (Prod.ext hfb hfc))) rfl)⟩
end

end FiniteChains.Comb.IsPosetCover

namespace FiniteChains.Comb
section
variable {P T R : Type u} [PartialOrder P] [PartialOrder R] {S : T → P → Prop}
def coneAdjBaseSet : Set (ConeAdj S) := Set.range (ConeAdj.inc (S := S))

theorem coneAdjBaseSet_down_closed {p q : ConeAdj S}
    (hq : q ∈ coneAdjBaseSet) (hpq : p ≤ q) : p ∈ coneAdjBaseSet := by
  obtain ⟨r, rfl⟩ := hq
  cases p with
  | inl p => exact ⟨p, rfl⟩
  | inr t => exact hpq.elim

def coneAdjBaseOrderIso : coneAdjBaseSet (S := S) ≃o P where
  toFun q := Classical.choose q.2
  invFun p := ⟨ConeAdj.inc p, ⟨p, rfl⟩⟩
  left_inv q := Subtype.ext (Classical.choose_spec q.2)
  right_inv p := Sum.inl.inj (Classical.choose_spec
    (show ConeAdj.inc (S := S) p ∈ coneAdjBaseSet from ⟨p, rfl⟩))
  map_rel_iff' {q r} := by
    have h : ConeAdj.inc (S := S) (Classical.choose q.2) ≤
        ConeAdj.inc (S := S) (Classical.choose r.2) ↔ q.1 ≤ r.1 := by
      rw [Classical.choose_spec q.2, Classical.choose_spec r.2]
    exact h

def coneAdjCoverBaseEnd (f : R → ConeAdj S) :
    {r : R // f r ∈ coneAdjBaseSet} → P :=
  fun r => coneAdjBaseOrderIso ⟨f r.1, r.2⟩

theorem coneAdjCoverBaseEnd_isPosetCover (f : R → ConeAdj S) (hf : IsPosetCover f) :
    IsPosetCover (coneAdjCoverBaseEnd f) :=
  (hf.restriction f coneAdjBaseSet).postcompose_orderIso coneAdjBaseOrderIso

theorem coneAdjCoverBaseEnd_spec (f : R → ConeAdj S)
    (r : {r : R // f r ∈ coneAdjBaseSet}) :
    ConeAdj.inc (coneAdjCoverBaseEnd f r) = f r.1 := Classical.choose_spec r.2
end

end FiniteChains.Comb

namespace FiniteChains.Comb.LocalSystem
section
open CategoryTheory
variable {P : Type u} [PartialOrder P] (F : P ⥤ Type u)
def Cover := Σ p : P, F.obj p

instance coverPartialOrder : PartialOrder (Cover F) where
  le x y := ∃ h : x.1 ≤ y.1, F.map (homOfLE h) x.2 = y.2
  le_refl x := ⟨le_rfl, by simp⟩
  le_trans x y z hxy hyz := by
    obtain ⟨hxy, hfx⟩ := hxy
    obtain ⟨hyz, hfy⟩ := hyz
    refine ⟨hxy.trans hyz, ?_⟩
    have hh := ConcreteCategory.congr_hom (F.map_comp (homOfLE hxy) (homOfLE hyz)) x.2
    change F.map (homOfLE (hxy.trans hyz)) x.2 =
      F.map (homOfLE hyz) (F.map (homOfLE hxy) x.2) at hh
    rw [hh, hfx, hfy]
  le_antisymm x y hxy hyx := by
    rcases x with ⟨p, x⟩
    rcases y with ⟨q, y⟩
    obtain ⟨hpq, hx⟩ := hxy
    obtain ⟨hqp, _⟩ := hyx
    obtain rfl := le_antisymm hpq hqp
    have hxy : x = y := by simpa using hx
    cases hxy
    rfl

def projection : Cover F → P := Sigma.fst

theorem projection_monotone : Monotone (projection F) := fun _ _ h => h.choose

theorem projection_isPosetCover
    (hF : ∀ {p q : P} (h : p ≤ q), Function.Bijective (F.map (homOfLE h)))
    (hne : ∀ p, Nonempty (F.obj p)) : IsPosetCover (projection F) := by
  refine ⟨projection_monotone F, fun p => ⟨⟨p, Classical.choice (hne p)⟩, rfl⟩, ?_, ?_⟩
  · intro x q hxq
    refine ⟨⟨q, F.map (homOfLE hxq) x.2⟩, ⟨⟨hxq, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨r, y⟩ ⟨⟨hxy, hy⟩, hr⟩
    change r = q at hr
    subst r
    exact congrArg (Sigma.mk q) hy.symm
  · intro x q hqx
    obtain ⟨v, hv⟩ := (hF hqx).2 x.2
    refine ⟨⟨q, v⟩, ⟨⟨hqx, hv⟩, rfl⟩, ?_⟩
    rintro ⟨r, y⟩ ⟨⟨hyx, hy⟩, hr⟩
    change r = q at hr
    subst r
    exact congrArg (Sigma.mk q) ((hF hqx).1 (hy.trans hv.symm))
end

end FiniteChains.Comb.LocalSystem

