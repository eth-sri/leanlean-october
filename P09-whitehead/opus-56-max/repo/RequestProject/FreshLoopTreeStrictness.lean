module

public import RequestProject.OrderCocycleExtension
public import RequestProject.GenerationStepFinsupp
public import RequestProject.PresChainTopologicalFinsupp

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
section
end
namespace FiniteChains.Comb
variable (X : Complex2.{u})

/-- Edge chains modulo actual finite face boundaries. -/
abbrev EdgeBoundaryQuotient := _ ⧸ LinearMap.range (bdry2 X)

/-- The chain of a based loop, in the actual cellular boundary quotient. -/
def loopBoundaryClass a :
    Pi1 X a →* Multiplicative (EdgeBoundaryQuotient X) where
  toFun := Quotient.lift (fun p : Loop X a =>
    Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain p.val))) (by
      intro p q h
      apply congrArg Multiplicative.ofAdd
      exact (Submodule.Quotient.eq _).mpr h.exists_boundary)
  map_one' := by
    rfl
  map_mul' g h := by
    induction g using Quotient.inductionOn with
    | h p =>
      induction h using Quotient.inductionOn with
      | h q =>
        change Multiplicative.ofAdd (Submodule.Quotient.mk (pathChain (p.val ++ q.val))) = _
        rw [pathChain_append, Submodule.Quotient.mk_add]
        rfl

/-- A commutator loop has a genuine finite integral face filling. -/
theorem loop_bounds_of_mem_commutator a p
    (hp : Pi1.mk p ∈ commutator (Pi1 X a)) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = pathChain p.val := by
  have hz := Abelianization.commutator_subset_ker (loopBoundaryClass X a) hp
  change Multiplicative.ofAdd _ = 1 at hz
  simp_all

/-- Actual loop fillings give actual finite one-cycle fillings in a connected complex. -/
theorem oneCycle_filling_of_loop_fillings a (hX : IsConnected X)
    (hloop : ∀ p : Loop X a, ∃ d : X.F →₀ ℤ, bdry2 X d = pathChain p.val)
    c (hc : bdry1 X c = 0) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = c := by
  classical
  choose p hp using hX a
  have hface (e : X.E) : ∃ y : X.F →₀ ℤ,
      bdry2 X y = Finsupp.single e 1 + pathChain (p (X.src e)) -
        pathChain (p (X.tgt e)) := by
    let l := p (X.src e) ++ [(e, true)] ++ revPath (p (X.tgt e))
    obtain ⟨y, hy⟩ := hloop ⟨l, ((hp _).append (show IsPath X.src X.tgt [(e, true)] _ _
        from ⟨rfl, rfl⟩)).append (isPath_revPath (hp _))⟩
    refine ⟨y, ?_⟩
    simpa [l, pathChain_append, pathChain_cons, pathChain_revPath,
      sub_eq_add_neg, add_left_comm, add_assoc] using hy
  choose f hf using hface
  let s : (X.V →₀ ℤ) →ₗ[ℤ] _ :=
    Finsupp.linearCombination ℤ fun v => pathChain (p v)
  let t : (X.E →₀ ℤ) →ₗ[ℤ] _ := Finsupp.linearCombination ℤ f
  have hs (v : X.V) : s (Finsupp.single v 1) = pathChain (p v) := by aesop
  have ht (z : X.E →₀ ℤ) : bdry2 X (t z) = z - s (bdry1 X z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add, hz, hw, map_add, map_add]; abel
    | single e n =>
      rw [Finsupp.linearCombination_single, map_smul, hf, bdry1_single,
        map_smul, map_sub, hs, hs, smul_sub, smul_sub]
      simp  [mul_one]
      abel
  exact ⟨t c, by simp_all⟩

/-- Perfect fundamental group kills every actual finite one-cycle. -/
theorem oneCycle_filling_of_perfect_pi1 a (hX : IsConnected X)
    (hperfect : commutator (Pi1 X a) = ⊤)
    c (hc : bdry1 X c = 0) :
    ∃ d : X.F →₀ ℤ, bdry2 X d = c := by
  apply oneCycle_filling_of_loop_fillings X a hX _ c hc
  intro p
  exact loop_bounds_of_mem_commutator X a p (by simp_all)

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# From generation of `π₂` to the vanishing of the arrows of the descended chain

The last paragraph of the proof of Proposition 3.11 reads: *"For subsequent arrows, the square
formed by `Lᵢ → Lᵢ₊₁` and `Eᵢ → Eᵢ₊₁` commutes.  The upper arrow is zero on `π₂` and its
images generate the lower source by (3.5).  Hence every lower arrow is zero on the whole of
`π₂`."*  This file proves exactly that implication in the combinatorial model, so that the
only thing the paper's geometry still has to supply for those arrows is the generation
statement (3.5) itself.

* `FiniteChains.Comb.shiftHom` — **change of base vertex**: a path `q` from `y₀` to `w₀`
  induces a cellular map `Ũ(X, w₀) → Ũ(X, y₀)` of universal covers over `X`, sending the base
  vertex to the class of `q`.  (For a loop this is the deck transformation of
  `RequestProject/CombUniversalCover.lean`.)
* `FiniteChains.Comb.Pi2FromSub` — the spherical classes of `E` **coming from a subcomplex**
  `ι : L → E`: the images of `π₂(L)` under all lifts of `ι` to the universal covers.  As the
  lifts range over all of them, these are exactly the images of the copies of `L̃` inside
  `Ẽ`, i.e. the translates by the deck group of the image of `π₂(L)`.
* `FiniteChains.Comb.zeroPi2_chain_of_generated` — **the implication**: in a commuting square
  `j ∘ ι = ι' ∘ k` with `k` zero on `π₂`, every class of `π₂(E)` in the span of
  `Pi2FromSub ι` is killed by `j`.
* `FiniteChains.Comb.zeroPi2_of_pi2Generated` — consequently, if `π₂(E)` is generated by the
  classes coming from `L`, then `j` is zero on `π₂`.
-/

/-! ### Changing the base vertex of the universal cover -/

section Shift

variable {X : Complex2.{u}} {y₀ w₀ : X.V} {q : List (X.E × Bool)}

/-- Prepending a fixed path to a path issued from its endpoint. -/
def shiftP (hq : IsPath X.src X.tgt q y₀ w₀) (p : PathFrom X w₀) : PathFrom X y₀ :=
  ⟨q ++ p.1, by
    rw [(by
      rw [endpt_append, endpt_eq_of_isPath hq] : endpt X y₀ _ = endpt X w₀ p.1)]
    exact isPath_append_iff.mpr ⟨w₀, hq, p.2⟩⟩

theorem endpt_shiftP (hq : IsPath X.src X.tgt q y₀ w₀) p :
    endpt X y₀ (shiftP hq p).1 = endpt X w₀ p.1 := by
  show endpt X y₀ (q ++ p.1) = endpt X w₀ p.1
  rw [endpt_append, endpt_eq_of_isPath hq]

/-- Changing the base vertex of the universal cover, on vertices. -/
def shiftV (hq : IsPath X.src X.tgt q y₀ w₀) (c : UV X w₀) : UV X y₀ :=
  Quotient.map (shiftP hq) (by
    intro p p' hpp
    show Htpy X y₀ _ _ _
    rw [endpt_shiftP]
    exact Htpy.append_congr hq p.2 (Htpy.refl q) hpp) c

@[simp] theorem shiftV_mk (hq : IsPath X.src X.tgt q y₀ w₀) p :
    shiftV hq (UV.mk p) = UV.mk (shiftP hq p) := rfl

@[simp] theorem endV_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) c :
    endV (shiftV hq c) = endV c := by
  obtain ⟨p⟩ := c
  exact endpt_shiftP hq p

theorem shiftV_base (hq : IsPath X.src X.tgt q y₀ w₀) :
    shiftV hq (UV.base X w₀) = UV.mk ⟨q, by rwa [endpt_eq_of_isPath hq]⟩ := by
  refine congrArg UV.mk (Subtype.ext ?_)
  show q ++ [] = q
  simp

theorem extend_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) eb c :
    extend eb (shiftV hq c) = shiftV hq (extend eb c) := by
  obtain ⟨p⟩ := c
  have hl : (extendP eb (shiftP hq p)).1 = (shiftP hq (extendP eb p)).1 := by
    all_goals grind [shiftP, endpt_shiftP, extendP]
  refine Quotient.sound ?_
  show Htpy X y₀ _ _
    _
  grind [Htpy]

/-- Changing the base vertex of the universal cover, on edges. -/
def shiftE (hq : IsPath X.src X.tgt q y₀ w₀) (E : UE X w₀) : UE X y₀ :=
  ⟨(shiftV hq E.1.1, E.1.2), by grind [endV_shiftV]⟩

/-- Changing the base vertex of the universal cover, on two-cells. -/
def shiftF (hq : IsPath X.src X.tgt q y₀ w₀) (F : UF X w₀) : UF X y₀ :=
  ⟨(shiftV hq F.1.1, F.1.2), by grind [endV_shiftV]⟩

theorem uLiftPath_shiftV (hq : IsPath X.src X.tgt q y₀ w₀) :
    ∀ (l : List (X.E × Bool)) (c : UV X w₀) (v : X.V), IsPath X.src X.tgt l (endV c) v →
      uLiftPath l (shiftV hq c) = (uLiftPath l c).map (fun Eb => (shiftE hq Eb.1, Eb.2)) := by
  intro l
  induction l with
  | nil => simp
  | cons eb t ih =>
      intro c v hl
      have h  := hl.1
      have h' : endV (shiftV hq c) = germSrc X.src X.tgt eb := by simp_all
      rw [uLiftPath_cons h', uLiftPath_cons h, List.map_cons, (by
        obtain ⟨e, b⟩ := eb
        cases b with
        | true => rfl
        | false =>
            refine Prod.ext ?_ rfl
            refine Subtype.ext (Prod.ext ?_ rfl)
            exact extend_shiftV hq (e, false) c : liftGerm (shiftV hq c) eb h' = (shiftE hq (liftGerm c eb h).1, (liftGerm c eb h).2)),
        extend_shiftV hq eb c, ih _ v (by rw [endV_extend h]; exact hl.2)]

/-- **Change of base vertex of the universal cover.**  A path from `y₀` to `w₀` induces a
cellular map `Ũ(X, w₀) → Ũ(X, y₀)` over `X`; it sends the base vertex to the class of the
path.  For a loop this is the deck transformation attached to its class. -/
def shiftHom (hq : IsPath X.src X.tgt q y₀ w₀) :
    Hom (uCover X w₀) (uCover X y₀) where
  onV := shiftV hq
  onE := shiftE hq
  onF := shiftF hq
  src_onE := fun _ => rfl
  tgt_onE := fun E => extend_shiftV hq (E.1.2, true) E.1.1
  base_onF := fun _ => rfl
  att_onF := by
    intro F
    exact uLiftPath_shiftV hq _ F.1.1 _ (by
      rw [F.2]; exact X.att_isLoop F.1.2)

@[simp] theorem onE_shiftHom (hq : IsPath X.src X.tgt q y₀ w₀) (E : UE X w₀) :
    ((shiftHom hq).onE E).1.2 = E.1.2 := rfl

@[simp] theorem onF_shiftHom (hq : IsPath X.src X.tgt q y₀ w₀) (F : UF X w₀) :
    ((shiftHom hq).onF F).1.2 = F.1.2 := rfl

end Shift

/-! ### Spherical classes coming from a subcomplex -/

variable {L L' E E' : Complex2.{u}}

/-- The set of spherical classes of `E` **coming from `L`** along `ι : L → E`: the images of
the two-cycles of the universal cover of `L` under all lifts of `ι` to the universal covers.
Letting the lift vary over all lifts (equivalently, over all copies of `L̃` in `Ẽ`) is what
makes the set closed under the deck group of `Ẽ`. -/
def Pi2FromSub (ι : Hom L E) x₀ : Set ((uCover E x₀).F →₀ ℤ) :=
  {d | ∃ (l₀ : L.V) (φ : Hom _ (uCover E x₀)),
      (∀ v, endV (φ.onV v) = ι.onV (endV v)) ∧
      (∀ e : UE L l₀, (φ.onE e).1.2 = ι.onE e.1.2) ∧
      (∀ f : UF L l₀, (φ.onF f).1.2 = ι.onF f.1.2) ∧
      ∃ z ∈ Pi2 L l₀, d = chain2 φ z}

/-- **The arrows of the descended chain are zero on `π₂` once `π₂` is generated from
upstairs.**  If every spherical class of `E` is a combination of classes coming from `L`, and
the upper arrow `k : L → L'` is zero on `π₂`, then the lower arrow `j : E → E'` is zero on
`π₂`. -/
theorem zeroPi2_of_pi2Generated (ι : Hom L E) (k : Hom L L') (ι' : Hom L' E') (j : Hom E E')
    (hsq : j.comp ι = ι'.comp k) (hconnE' : IsConnected E') (hzero : ZeroPi2 k)
    (hgen : ∀ (x₀ : E.V), ∀ c ∈ Pi2 E x₀, c ∈ Submodule.span ℤ (Pi2FromSub ι x₀)) :
    ZeroPi2 j :=
  fun x₀ c hc => Submodule.span_le.2 (by
      rintro d ⟨l₀, φ, hφV, hφE, hφF, z, hz, rfl⟩
      show chain2 _ _ = 0
      set J : _ := univLift E j x₀
      set A : _ := J.comp φ
      set kappa : _ := univLift L k l₀
      obtain ⟨tp, htp⟩ := Quotient.exists_rep (A.onV (UV.base L l₀))
      have hqpath : IsPath E'.src E'.tgt tp.1 (j.onV x₀) (ι'.onV (k.onV l₀)) := by
        have hend : endpt E' (j.onV x₀) tp.1 = ι'.onV (k.onV l₀) := by
          rw [← (by
        show endV (univLiftV x₀ j _) = _
        rw [endV_univLiftV, hφV]
        exact congrArg (fun h  => h.onV l₀) hsq : endV (A.onV (UV.base L l₀)) = ι'.onV _), ← htp]
          rfl
        grind
      set chi : _ :=
        (shiftHom hqpath).comp (univLift L' ι' _)
      set B : _ := chi.comp kappa
      have hqcov : IsCovering (univProj E' (j.onV x₀)) := isCovering_univProj hconnE'
      have hkz : chain2 kappa z = 0 := hzero l₀ z hz
      have hAB : chain2 A z = chain2 B z :=
        congrArg (fun m => Finsupp.mapDomain m z) (funext (lift_onF_eq hqcov (by
        intro f
        show j.onF _ = _
        rw [hφF f]
        exact congrArg (fun h  => h.onF f.1.2) hsq) (lift_onV_eq hqcov isConnected_univCover (by
        intro e
        show j.onE _ = _
        rw [hφE e]
        exact congrArg (fun h  => h.onE e.1.2) hsq) (by
        show A.onV _ = shiftV hqpath ((univLift L' ι' _).onV
          (kappa.onV (UV.base L l₀)))
        have hk : kappa.onV (UV.base L l₀) = UV.base L' _ := rfl
        have hi : (univLift L' ι' _).onV (UV.base L' _)
            = UV.base E' (ι'.onV (k.onV l₀)) := rfl
        rw [hk, hi, shiftV_base]
        exact htp.symm : _ = B.onV (UV.base L l₀)))))
      have hBz : chain2 B z = chain2 chi (chain2 kappa z) := by
        show Finsupp.mapDomain (chi.onF ∘ kappa.onF) z
          = Finsupp.mapDomain chi.onF (Finsupp.mapDomain kappa.onF z)
        rw [← Finsupp.mapDomain_comp]
      have hAz : chain2 (univLift E j x₀) (chain2 φ z) = chain2 A z := by
        show Finsupp.mapDomain J.onF (Finsupp.mapDomain φ.onF z)
          = Finsupp.mapDomain (J.onF ∘ φ.onF) z
        rw [← Finsupp.mapDomain_comp]
      grind : Pi2FromSub ι x₀ ≤ LinearMap.ker (chain2 (univLift E j x₀))) (hgen x₀ c hc)

/-! ### The arrows of the descended chain -/

section Pushout

variable {D K M : Complex2.{u}}

theorem hom_ext  : ∀ a b : Hom X Y,
    a.onV = b.onV → a.onE = b.onE → a.onF = b.onF → a = b := by
  rintro ⟨a1, a2, a3, p1, p2, p3, p4⟩ ⟨b1, b2, b3, q1, q2, q3, q4⟩ hV hE hF
  grind

/-- The factorization through the pushout restricts to the given map on the term upstairs. -/
theorem pushoutLift_comp_pushoutMap p (i : Hom D L) hiV
    hiE hiF (f : Hom K M) g
    hV
    hE
    (hF : ∀ d, g.onF (i.onF d) = f.onF (p.onF d)) :
    (pushoutLift p i hiV hiE f g hV hE).comp (pushoutMap p i hiV hiE hiF) = g := by
  refine hom_ext _ _ (funext fun v => ?_) (funext fun e => ?_) (funext fun c => ?_)
  · show Sum.elim f.onV _ (pushV p i v) = g.onV v
    by_cases h : ∃ d, i.onV d = v <;> grind [pushV]
  · show Sum.elim f.onE _ (pushE p i e) = g.onE e
    by_cases h : ∃ d, i.onE d = e <;> grind [pushE]
  · show Sum.elim f.onF _ (pushF p i c) = g.onF c
    by_cases h : ∃ d, i.onF d = c <;> grind [pushF]

/-- **The arrows of the descended chain are zero on `π₂`, granted the generation statement
(3.5).**  For the cellular pushouts `E = K ∪_p L ⊆ E' = K ∪_p L'` of Proposition 3.11: if the
second homotopy module of `E` is generated by the classes coming from `L`, and `L → L'` is
zero on `π₂`, then so is `E → E'`. -/
theorem zeroPi2_pushoutFunctor (p : Hom D K) (j : Hom D L) (j' : Hom D L') (k : Hom L L')
    (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
    (hjF : Function.Injective j.onF) (hj'V : Function.Injective j'.onV)
    (hj'E : Function.Injective j'.onE) (hj'F : Function.Injective j'.onF)
    (hkj : k.comp j = j') (hconnE' : IsConnected (pushoutComplex p j' hj'V hj'E))
    (hzero : ZeroPi2 k)
    (hgen : ∀ x₀ : (pushoutComplex p j hjV hjE).V,
      ∀ c ∈ Pi2 (pushoutComplex p j hjV hjE) x₀,
        c ∈ Submodule.span ℤ (Pi2FromSub (pushoutMap p j hjV hjE hjF) x₀)) :
    ZeroPi2 (pushoutFunctor p j j' k hjV hjE hj'V hj'E hj'F hkj) :=
  zeroPi2_of_pi2Generated _ k _ _
    (by
      have hF : ∀ d, ((pushoutMap p j' hj'V hj'E hj'F).comp k).onF (j.onF d)
          = (pushoutInl p j' hj'V hj'E).onF (p.onF d) := by
        intro d
        show pushF p j' _ = Sum.inl _
        rw [show k.onF _ = j'.onF d from congrFun (congrArg Hom.onF hkj) d,
          pushF_of_mem p hj'F]
      grind [pushoutLift_comp_pushoutMap, pushoutFunctor] : (pushoutFunctor p j j' k hjV hjE hj'V hj'E hj'F hkj).comp (pushoutMap p j hjV hjE hjF)
      = (pushoutMap p j' hj'V hj'E hj'F).comp k) hconnE' hzero hgen

end Pushout

/-!
# The copies of `L̃` cover the universal cover of the pushout

Step 2 of the proof of Proposition 3.11 computes `π₂(E)` for the cellular pushout
`E = K ∪_p L` from the short exact sequence of chain complexes

  `0 → ⊕_Λ C_*(D) → (⊕_{Λ/H} C_*(D)) ⊕ (⊕_{Λ/J} C_*(L̃)) → C_*(Ẽ) → 0`.

This file proves the **surjectivity of the right-hand map in degree two** (and in the two
lower degrees) in the combinatorial model, from scratch:

* `FiniteChains.Comb.pi1Trivial_of_simplyConnected` — a cellular map out of a simply connected
  complex kills `π₁`;
* `FiniteChains.Comb.exists_lift_univCover` — **every copy of `L̃` is available**: for a
  cellular map `ι : L → E` and a vertex `c` of `Ẽ` over `ι l₀` there is a lift
  `φ : L̃(l₀) → Ẽ(x₀)` of `ι` to the universal covers which sends the base vertex of `L̃(l₀)`
  to `c`;
* `FiniteChains.Comb.exists_lift_onF_eq` — consequently, if `ι` is onto on two-cells, **every
  two-cell of `Ẽ` lies in a copy of `L̃`**; likewise for edges and vertices;
* `FiniteChains.Comb.span_chainsFromSub_eq_top` — hence the chains of `Ẽ` in degree two are
  spanned by the chains coming from the copies of `L̃`
  (`FiniteChains.Comb.ChainsFromSub`, the degree-two part of the middle term above);
* `FiniteChains.Comb.surjective_onF_of_isCovering`, `surjective_onE_of_isCovering` — a
  combinatorial covering is onto on cells, hence `FiniteChains.Comb.surjective_pushF` etc.:
  the map `L → K ∪_p L` of Proposition 3.11 is onto on cells of every dimension;
* `FiniteChains.Comb.span_chainsFromSub_pushoutMap_eq_top` — the resulting statement for the
  pushout of Proposition 3.11.
-/

/-! ### Maps out of a simply connected complex -/

/-! ### Lifting a cellular map to the universal covers, with a prescribed base image -/

section Lifts

variable {L E : Complex2.{u}}

/-- **Every copy of `L̃` inside `Ẽ` is available.**  Given a cellular map `ι : L → E`, a
vertex `l₀` of `L` and a vertex `c` of the universal cover of `E` lying over `ι l₀`, there is
a lift of `ι` to the universal covers taking the base vertex of `L̃(l₀)` to `c`.  (The
universal cover of `L` is simply connected, so the composite `L̃ → L → E` lifts; a change of
base vertex moves the image of the base point to `c`.) -/
theorem exists_lift_univCover (ι : Hom L E) {x₀ : E.V} (l₀ : L.V) (c : UV E x₀)
    (hc : endV c = ι.onV l₀) :
    ∃ φ : Hom (uCover L l₀) (uCover E x₀),
      (∀ v, endV (φ.onV v) = ι.onV (endV v)) ∧
      (∀ e : UE L l₀, ((φ.onE e).1).2 = ι.onE (e.1.2)) ∧
      (∀ f : UF L l₀, ((φ.onF f).1).2 = ι.onF (f.1.2)) ∧
      φ.onV (UV.base L l₀) = c := by
  classical
  set f : _ := ι.comp (univProj L l₀)
  have htriv  := fun a p hp => mapPath_htpy f (simplyConnected_univCover a p hp)
  set psi : Hom _ (uCover E (ι.onV l₀)) :=
    liftHom  (d₀ := UV.base L l₀) isConnected_univCover htriv
  obtain ⟨tp, htp⟩ := Quotient.exists_rep c
  have hend : endpt E x₀ tp.1 = ι.onV l₀ := by aesop
  have hq : IsPath E.src E.tgt tp.1 x₀ (ι.onV l₀) := by
    grind
  refine ⟨(shiftHom hq).comp psi, ?_, ?_, ?_, ?_⟩
  · intro v
    show endV (shiftV hq (psi.onV v)) = _
    rw [endV_shiftV]
    exact univProj_liftHom_onV  (d₀ := UV.base L l₀) isConnected_univCover htriv v
  · aesop
  · aesop
  · show shiftV hq (psi.onV _) = c
    have h1 : _ = UV.base E (ι.onV l₀) :=
      liftHom_base  (d₀ := UV.base L l₀) isConnected_univCover htriv
    rw [h1, shiftV_base, ← htp]
    rfl

/-! ### The degree-two chains coming from the copies -/

end Lifts

/-! ### Coverings are onto on cells -/

section Covering

variable {D K : Complex2.{u}} {p : Hom D K}

end Covering

/-! ### The map `L → K ∪_p L` of Proposition 3.11 is onto on cells -/

section Pushout

variable {D K L : Complex2.{u}} (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

end Pushout

section
/-!
# Proposition 3.11 for chains given by explicit inclusions

Condition (1) of Theorem A speaks about a chain of **inclusions** `K = E₀ ⊊ E₁ ⊊ ⋯ ⊊ Eₙ`
each of which is zero on `π₂`.  The interface `FiniteChains.combData` renders "the inclusion
is zero on `π₂`" by the stronger condition *every* injective cellular map `Eᵢ → Eᵢ₊₁` is zero
on `π₂`; this is convenient for the implication `(1) ⇒ (2)`, but the descent of
Proposition 3.11 produces one specific inclusion per step and says nothing about the others.
This file works with the faithful, map-carrying form throughout.

* `FiniteChains.Comb.inclFrom` — the inclusion `L₀ ⊆ Lᵢ` of a chain given by explicit maps;
* `FiniteChains.Comb.RelChainW` — a relative chain of Proposition 3.7 **with its
  inclusions**, together with the finiteness bookkeeping needed downstairs;
* `FiniteChains.Comb.RelChainW.desc`, `FiniteChains.Comb.RelChainW.descInc` — the descended
  chain `E₀ = K`, `Eᵢ₊₁ = K ∪_p Lᵢ₊₁` of Proposition 3.11 together with its inclusions, and
  the proofs that these are injective, that the stages are finite and connected;
* `FiniteChains.Comb.RelChainW.zeroPi2_descInc_zero` — **the first arrow is zero on `π₂`**
  (unconditionally);
* `FiniteChains.Comb.Pi2GeneratedByUpstairs` — the generation statement (3.5) of the paper,
  the one remaining input of step 2 of the proof of Proposition 3.11;
* `FiniteChains.Comb.RelChainW.zeroPi2_descInc` — granted (3.5), **all** arrows of the
  descended chain are zero on `π₂`;
* `FiniteChains.Comb.RelChainW.toTopChainDisc` — the descended chain as a chain in the sense
  of `RequestProject/ComponentChain.lean`, whence
* `FiniteChains.Comb.hasAcyclicRegularCover_of_hasMapChains`,
  `FiniteChains.Comb.theoremA_maps` — **Theorem A for finite connected combinatorial
  two-complexes with condition (1) in its faithful form**, from two inputs: the extension
  step of Lemmas 3.1, 3.9, 3.10 (`FiniteChains.Comb.MapStep`) and the generation statement
  (3.5).
-/

/-! ### Chains with explicit inclusions -/

/-- The inclusion of the first term of a chain into its `i`-th term. -/
def inclFrom (c : ℕ → Complex2.{u}) (inc : ∀ i, Hom (c i) (c (i + 1))) :
    ∀ i, Hom (c 0) (c i)
  | 0 => Hom.id _
  | i + 1 => (inc i).comp (inclFrom c inc i)

@[simp] theorem inclFrom_succ c inc
    i : inclFrom c inc _ = (inc i).comp (inclFrom c inc i) := rfl

/-- **A relative chain of Proposition 3.7 carrying its inclusions.**  The chain is indexed by
all of `ℕ` (a chain of length `n` is extended by repeating its last term); the conditions of
Proposition 3.7 are imposed up to the index `n`.  On top of them the structure records what
the descent of Proposition 3.11 needs: the stages are connected, each term has only finitely
many cells off `D`, and each step adds a two-cell. -/
structure RelChainW D (c : ℕ → Complex2.{u}) n where
  /-- The inclusion of one term into the next. -/
  inc : ∀ i, Hom _ _
  incV : ∀ i, Function.Injective (inc i).onV
  incE : ∀ i, Function.Injective (inc i).onE
  incF : ∀ i, Function.Injective (inc i).onF
  /-- The chain starts at the acyclic core `D`. -/
  base : c 0 = D
  /-- Every stage is connected. -/
  conn : ∀ i, IsConnected (c i)
  /-- Every stage is Cockcroft. -/
  cockcroft : ∀ i ≤ n, IsCockcroft (c i)
  /-- Every inclusion is zero on `π₂`. -/
  zero : ∀ i < n, ZeroPi2 (inc i)
  /-- `π₁(D)` dies from the first stage on. -/
  pi1 : ∀ i, 1 ≤ i → i ≤ n → Pi1Trivial (inclFrom c inc i)
  /-- Every stage has only finitely many edges off `D`. -/
  finE : ∀ i, Finite (OffE (inclFrom c inc i))
  /-- Every stage has only finitely many two-cells off `D`. -/
  finF : ∀ i, Finite (OffF (inclFrom c inc i))
  /-- Every step adds a two-cell. -/
  adds : ∀ i < n, Nonempty (OffF (inc i))

namespace RelChainW

variable {D : Complex2.{u}} {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelChainW D c n)

/-! ### The descended chain -/

variable (K : Complex2.{u}) (p : Hom (c 0) K)

/-! ### The induced maps of pushouts are inclusions -/

section Functor

variable {L L' : Complex2.{u}} {D' : Complex2.{u}} (q : Hom D' K) (j : Hom D' L) (j' : Hom D' L')
  (k : Hom L L') (hjV : Function.Injective j.onV) (hjE : Function.Injective j.onE)
  (hj'V : Function.Injective j'.onV) (hj'E : Function.Injective j'.onE)
  (hj'F : Function.Injective j'.onF) (hkj : k.comp j = j')

include hkj in
theorem pushoutFunctor_injV (hkV : Function.Injective k.onV) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onV := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a , F.onV (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w , F.onV (Sum.inr w) = _ :=
    fun w => pushV_of_off q j' ⟨k.onV w.1, off_map_V hkV hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · grind
  · grind
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkV (congrArg Subtype.val (Sum.inr_injective h))))

include hkj in
theorem pushoutFunctor_injE (hkE : Function.Injective k.onE) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onE := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a , F.onE (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w , F.onE (Sum.inr w) = _ :=
    fun w => pushE_of_off q j' ⟨k.onE w.1, off_map_E hkE hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · grind
  · grind
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkE (congrArg Subtype.val (Sum.inr_injective h))))

include hkj in
theorem pushoutFunctor_injF (hkF : Function.Injective k.onF) :
    Function.Injective (pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj).onF := by
  set F := pushoutFunctor q j j' k hjV hjE hj'V hj'E hj'F hkj
  have hinl : ∀ a , F.onF (Sum.inl a) = Sum.inl a := fun _ => rfl
  have hinr : ∀ w , F.onF (Sum.inr w) = _ :=
    fun w => pushF_of_off q j' ⟨k.onF w.1, off_map_F hkF hkj w⟩
  rintro (a | w) (b | w') h
  · grind
  · grind
  · grind
  · rw [hinr, hinr] at h
    exact congrArg Sum.inr (Subtype.ext (hkF (congrArg Subtype.val (Sum.inr_injective h))))

end Functor

/-! ### Finiteness and connectivity of the stages -/

/-! ### The arrows are zero on `π₂` -/

end RelChainW

namespace RelChainW

variable {D : Complex2.{u}} {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelChainW D c n)
variable (K : Complex2.{u}) (p : Hom (c 0) K)

end RelChainW

/-! ### Strictness of the descended chain -/

section Strict

variable {D : Complex2.{u}} {c : ℕ → Complex2.{u}} {n : ℕ} (R : RelChainW D c n)
variable (K : Complex2.{u}) (p : Hom (c 0) K)

end Strict

/-! ### Non-vacuity: the constant chain -/

/-! ### Assembling Theorem A -/

end
end FiniteChains.Comb
namespace FiniteChains.Comb
/-! Change the base vertex in an actual spherical generation statement.
Both directions are genuine universal-cover path transports. Unverified source. -/

variable {X : Complex2.{u}} {x y : X.V} {p : List (X.E × Bool)}

theorem shiftV_reverse_cancel (hp : IsPath X.src X.tgt p x y) v :
    shiftV hp (shiftV (isPath_revPath hp) v) = v := by
  obtain ⟨q⟩ := v
  apply Quotient.sound
  change Htpy X x _
    (p ++ (revPath p ++ q.val)) q.val
  rw [endpt_shiftP, endpt_shiftP]
  have h := Htpy.append_congr (hp.append (isPath_revPath hp)) q.property
    (htpy_append_revPath hp) (Htpy.refl q.val)
  grind

theorem shiftF_reverse_cancel (hp : IsPath X.src X.tgt p x y) f :
    shiftF hp (shiftF (isPath_revPath hp) f) = f :=
  Subtype.ext (Prod.ext (shiftV_reverse_cancel hp f.val.1) rfl)

theorem chain2_shift_reverse_cancel (hp : IsPath X.src X.tgt p x y) (c : UF X x →₀ ℤ) :
    chain2 (shiftHom hp) (chain2 (shiftHom (isPath_revPath hp)) c) = c := by
  change Finsupp.mapDomain (shiftF hp) (Finsupp.mapDomain (shiftF _) c) = c
  rw [← Finsupp.mapDomain_comp, (funext (shiftF_reverse_cancel hp) : shiftF hp ∘ _ = id), Finsupp.mapDomain_id]

theorem pi2Generated_changeBase {L : Complex2.{u}} (f : Hom L X)
    (hp : IsPath X.src X.tgt p x y)
    (hgen : ∀ c : UF X y →₀ ℤ, bdry2 (uCover X y) c = 0 → c ∈ Submodule.span ℤ (Pi2FromSub f y))
    (c : UF X x →₀ ℤ) (hc : bdry2 (uCover X x) c = 0) :
    c ∈ Submodule.span ℤ (Pi2FromSub f x) := by
  let d := chain2 (shiftHom (isPath_revPath hp)) c
  have hm : chain2 (shiftHom hp) d ∈ Submodule.span ℤ (Pi2FromSub f x) := by
    exact (by
      apply Submodule.span_le.mpr
      intro z hz
      exact Submodule.subset_span (by
        obtain ⟨l, φ, hV, hE, hF, z, hz, rfl⟩ := hz
        refine ⟨l, (shiftHom hp).comp φ, ?_, hE, hF, z, hz, ?_⟩
        · intro v
          change endV (shiftV hp _) = _
          simp_all
        · change Finsupp.mapDomain _ (Finsupp.mapDomain φ.onF z) =
            _
          rw [← Finsupp.mapDomain_comp]
          rfl) : _ ≤
        (Submodule.span ℤ _).comap _) (hgen d (by rw [bdry2_chain2, hc, map_zero]))
  grind [chain2_shift_reverse_cancel, uCover]

end FiniteChains.Comb
namespace FiniteChains.Comb
/-!
# The initial pair of Lemma 3.1 as a map-carrying relative chain

`RequestProject/InitialComplex.lean` proves Lemma 3.1 for the complex
`Y_D = ⟨x_i, a_i, b_i | r_j, x_i[a_i,b_i]⁻¹, [y_{i,s}, y_{k,t}]⟩` attached to an acyclic
complex `D` of a finite presentation: `Y_D` is Cockcroft, the inclusion `D ⊂ Y_D` kills
`π₁(D)` and is zero on `π₂`.

The reverse implication of Theorem A uses the extension step in the map-carrying form
`FiniteChains.Comb.RelChainW` of `RequestProject/MapChainDescent.lean`: a relative chain over
`D` together with its inclusions, the Cockcroft property of every stage, the finiteness
bookkeeping and the requirement that each step adds a two-cell.  This file assembles Lemma 3.1
into exactly that shape, giving **the base case, of length one, of the extension step
`FiniteChains.Comb.MapStep`**:

* `FiniteChains.Comb.initialSeq`, `FiniteChains.Comb.initialInclHom`,
  `FiniteChains.Comb.initialInc` — the pair `D ⊂ Y_D` as a sequence of complexes with its
  inclusions;
* `FiniteChains.Comb.initialRelChainW` — that pair as a `RelChainW` of length one;
* `FiniteChains.Comb.nonempty_relChainW_initial_one` — hence, over the presentation complex of
  a finite acyclic presentation with at least one generator, there is a map-carrying relative
  chain of length one;
* `FiniteChains.Comb.isAcyclic_presComplex_of_exp` — a presentation complex whose exponent-sum
  matrix is bijective is acyclic;
* `FiniteChains.Comb.nonempty_strictTopChain_zero_initial` — combining the two with the
  generation statement (3.5) for the identity covering: **condition (1) of Theorem A of length
  one, unconditionally**, for the presentation complex of a finite acyclic presentation with at
  least one generator.
-/

variable {I J : Type u} [LinearOrder I] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (r : J → FreeGroup I)

/-! ### Acyclicity of the presentation complex, read off the exponent-sum matrix -/

omit [LinearOrder I] [Fintype I] [Fintype J] [DecidableEq J] in
theorem bdry2_presComplex_eq_expCol :
    bdry2 (presComplex r) = Finsupp.linearCombination ℤ (expCol r) := by
  refine Finsupp.lhom_ext' fun j => LinearMap.ext_ring ?_
  show bdry2 _ (Finsupp.single j 1)
    = Finsupp.linearCombination ℤ _ (Finsupp.single j 1)
  rw [bdry2_pres_single, Finsupp.linearCombination_single, one_smul]
  rfl

/-! ### The hypotheses are satisfiable -/

end FiniteChains.Comb
namespace FiniteChains.Comb
/-! A fresh loop or a fresh face survives collapse of compatible spanning
trees. Ordinary strictness by a fresh edge alone would not suffice.
 -/

variable {X Y : Complex2.{u}}

def FreshLoopOrFace (h : Hom X Y) : Prop :=
  (∃ e : Y.E, Y.src e = Y.tgt e ∧ e ∉ Set.range h.onE) ∨
    ∃ f : Y.F, f ∉ Set.range h.onF

namespace SpanningTree

theorem height_step_of_isTree (T : SpanningTree X) {e} (he : T.isTree e) :
    T.ht (X.src e) + 1 = T.ht (X.tgt e) ∨
      T.ht (X.tgt e) + 1 = T.ht (X.src e) := by
  obtain ⟨a, ha, hea⟩ := (T.isTree_iff e).mp he
  have hs := T.up_src a ha
  have hh := T.up_ht a ha
  grind [germSrc, germTgt]

theorem nonTree_or_face_fresh {h : Hom X Y} {T : SpanningTree X}
    {U : SpanningTree Y} (ht : ∀ e, U.isTree (h.onE e) ↔ T.isTree e)
    (hp : FreshLoopOrFace h) :
    (∃ a : NonTree U, a ∉ Set.range (nonTreeIncl ht)) ∨
      ∃ f : Y.F, f ∉ Set.range h.onF := by
  rcases hp with ⟨e, hloop, he⟩ | hf
  · left
    refine ⟨⟨e, by
      intro ht
      have hs := U.height_step_of_isTree ht
      grind⟩, ?_⟩
    simp_all [nonTreeIncl]
  grind

end SpanningTree
end FiniteChains.Comb
namespace FiniteChains.Comb
open scoped Classical
section
/-! Exact Fox expansion for a word of actual lifted loops. This is an
identity of edge chains, not merely of homology classes. Unverified source. -/
variable {X : Complex2.{u}} {a : X.V} {I : Type u}
  (N : Subgroup (FreeGroup I)) [N.Normal]
  (p : I → Loop X a) (ψ : FreeGroup I ⧸ N →* Pi1 X a)
  (hψ : ∀ i, ψ (qof N i) = Pi1.mk (p i))

def loopCoefficientVertex (g : FreeGroup I ⧸ N) : UV X a :=
  deckV (ψ g) (UV.base X a)

theorem loopCoefficientVertex_end g :
    endV (loopCoefficientVertex N ψ g) = a := by
  rw [loopCoefficientVertex, endV_deckV, endV_base]

include hψ in
theorem extendList_loopCoefficientVertex i g :
    extendList (p i).1 (loopCoefficientVertex N ψ g) =
      loopCoefficientVertex N ψ (g * qof N i) := by
  rw [loopCoefficientVertex, extendList_deckV, ← deckV_loop_base, ← hψ,
    ← deckV_mul, ← map_mul]
  rfl

include hψ in
theorem extendList_rev_loopCoefficientVertex i g :
    extendList (revPath (p i).1) (loopCoefficientVertex N ψ g) =
      loopCoefficientVertex N ψ (g * (qof N i)⁻¹) := by
  rw [loopCoefficientVertex, extendList_deckV, ← deckV_loop_base ⟨_, isPath_revPath (p i).2⟩]
  change deckV _ (deckV (Pi1.mk _)⁻¹ _) = _
  rw [← hψ, ← map_inv, ← deckV_mul, ← map_mul]
  rfl

include hψ in
theorem lifted_loop_reverse_chain i g :
    pathChain (uLiftPath (revPath (p i).1) (loopCoefficientVertex N ψ g)) =
      -pathChain (uLiftPath (p i).1 (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) := by
  have hp : IsPath X.src X.tgt (p i).1
      (endV (loopCoefficientVertex N ψ (g * (qof N i)⁻¹))) a := by
    grind [loopCoefficientVertex_end]
  have hl := isPath_uLiftPath _ _ a hp
  rw [extendList_loopCoefficientVertex N p ψ hψ, (by group : _ * qof N i = g)] at hl
  have hr := eq_uLiftPath_of_isPath _ _ _ (isPath_revPath hl)
  have hproj : mapPath (univProj X a)
      _ = _ :=
    map_uLiftPath _ _ a hp
  rw [mapPath_revPath, hproj] at hr
  rw [← hr, pathChain_revPath]

def loopCoefficientChainMap : ((FreeGroup I ⧸ N) × I →₀ ℤ) →ₗ[ℤ] UE X a →₀ ℤ :=
  Finsupp.linearCombination ℤ fun x =>
    pathChain (uLiftPath (p x.2).1 (loopCoefficientVertex N ψ x.1))

include hψ in
/-- Replace each formal generator edge by its actual lifted loop. Negative
letters contribute the reverse path at the preceding sheet, exactly as Fox
differentiation requires. -/
theorem loopCoefficientChainMap_liftPath l g :
    loopCoefficientChainMap N p ψ (pathChain (liftPath  l g)) =
      pathChain (uLiftPath (wordPath p l) (loopCoefficientVertex N ψ g)) := by
  induction l generalizing g with
  | nil => rfl
  | cons ib l ih =>
      obtain ⟨i, b⟩ := ib
      cases b with
      | true =>
          rw [liftPath_cons_true, pathChain_cons, wordPath_cons, germLoopPath_pos,
            uLiftPath_append _ _ _ a (by
            grind [loopCoefficientVertex_end]), pathChain_append,
            extendList_loopCoefficientVertex N p ψ hψ, map_add, ih]
          simp [loopCoefficientChainMap]
      | false =>
          rw [liftPath_cons_false, pathChain_cons, wordPath_cons, germLoopPath_neg,
            uLiftPath_append _ _ _ a (by
            rw [loopCoefficientVertex_end]
            exact isPath_revPath (p i).2), pathChain_append,
            extendList_rev_loopCoefficientVertex N p ψ hψ, map_add, ih,
            lifted_loop_reverse_chain N p ψ hψ]
          simp  [loopCoefficientChainMap]

variable [Fintype I] [DecidableEq I]

include hψ in
/-- The full coefficient vector is the projected Fox gradient of the word;
the result keeps each individual translated generator-loop chain. -/
theorem lifted_wordPath_fox l :
    pathChain (uLiftPath (wordPath p l) (UV.base X a)) =
      loopCoefficientChainMap N p ψ
        ((coords N I).symm fun i => proj N (fox i (FreeGroup.mk l))) := by
  have hc := congrArg (coords N I).symm (by
    simpa  [show MonoidAlgebra.single (1 : FreeGroup I ⧸ N) _ = 1 from rfl] using coords_pathChain_liftPath  l (1 : FreeGroup I ⧸ N))
  rw [LinearEquiv.symm_apply_apply] at hc
  rw [← hc, loopCoefficientChainMap_liftPath N p ψ hψ]
  simp  [loopCoefficientVertex, deckV_one]

end
section
/-! The upstairs fundamental group embeds in the actual cellular pushout.
The retraction is read from actual edge labels and path homotopies. Thus
copies used in spherical descent really are universal covers of L.
No van Kampen or factor-injection hypothesis is introduced. Unverified. -/

variable {D K L : Complex2.{u}}

namespace PushoutFundamental
variable (p : Hom D K) (i : Hom D L)
  (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (ht : Pi1Trivial i)

include ht in
/-- The factor map is injective for the genuine cellular pushout. -/
theorem pi1_pushoutMap_injective (hD : IsConnected D) (d₀ : D.V) : Function.Injective
    (pi1Map (pushoutMap p i hiV hiE hiF) (i.onV d₀)) := by
  obtain ⟨w, hw, hD, hl⟩ := (by
    classical
    obtain ⟨w, hw, h⟩ := EdgeLabels.exists_universal (i.onV d₀)
    choose q hq using hD d₀
    let k v := if h : ∃ d, i.onV d = v then EdgeLabels.read w (mapPath i (q h.choose)) else 1
    have hk d : k (i.onV d) = EdgeLabels.read w (mapPath i (q d)) := by
      have h' : ∃ d', i.onV d' = i.onV d := ⟨d, rfl⟩
      simp only [k, h', dite_true]
      rw [hiV h'.choose_spec]
    have ht' p (hp : IsPath D.src D.tgt p d₀ d₀) : EdgeLabels.read w (mapPath i p) = 1 :=
      EdgeLabels.read_htpy w hw (ht d₀ p hp)
    let w' e := k (L.src e) * w e * (k (L.tgt e))⁻¹
    have hr {a b p} (hp : IsPath L.src L.tgt p a b) :
        (k a)⁻¹ * EdgeLabels.read w' p = EdgeLabels.read w p * (k b)⁻¹ :=
      EdgeLabels.read_gauge w w' (fun v => (k v)⁻¹) (fun e _ => by simp [w', mul_assoc]) hp
    refine ⟨w', fun f => ?_, fun e => ?_, fun p => ?_⟩
    · have := hr (L.att_isLoop f)
      rwa [hw, one_mul, mul_eq_left] at this
    · have := ht' _ (((hq _).append (isPath_single (e, true))).append (isPath_revPath (hq _)))
      rw [mapPath_append, mapPath_append, mapPath_revPath, EdgeLabels.read_append,
        EdgeLabels.read_append, EdgeLabels.read_revPath] at this
      simpa [w', i.src_onE, i.tgt_onE, hk, mapPath, EdgeLabels.germ] using this
    · have := hr p.2
      rwa [hk, ht' _ (hq d₀), inv_one, one_mul, mul_one, h] at this : ∃ w : L.E → Pi1 L (i.onV d₀),
    (∀ f, EdgeLabels.read w (L.att f) = 1) ∧ (∀ e, w (i.onE e) = 1) ∧
      ∀ p : Loop L (i.onV d₀), EdgeLabels.read w p.1 = .mk p)
  let r : (pushoutComplex p i hiV hiE).E → Pi1 L (i.onV d₀) := Sum.elim (fun _ => 1) fun e => w e.1
  have h1 : r ∘ (pushoutMap p i hiV hiE hiF).onE = w := funext fun e => by
    by_cases h : ∃ d, i.onE d = e
    · obtain ⟨d, rfl⟩ := h
      simp [r, pushoutMap, pushE_of_mem p hiE, hD]
    · simp [r, pushoutMap, pushE, h]
  have h2 (f) : EdgeLabels.read r ((pushoutComplex p i hiV hiE).att f) = 1 := by
    cases f with
    | inl f =>
      change EdgeLabels.read r (mapPath (pushoutInl p i hiV hiE) (K.att f)) = 1
      rw [EdgeLabels.read_mapPath]
      exact List.prod_eq_one (by simp [EdgeLabels.germ, r, pushoutInl])
    | inr f =>
      change EdgeLabels.read r (mapPath (pushoutMap p i hiV hiE hiF) (L.att f.1)) = 1
      rw [EdgeLabels.read_mapPath, h1, hw]
  refine (injective_iff_map_eq_one _).2 ?_
  rintro ⟨l⟩ h
  refine (hl l).symm.trans (.trans ?_ (EdgeLabels.read_htpy r h2 (Quotient.exact h)))
  exact .trans (by rw [h1]) (EdgeLabels.read_mapPath r (pushoutMap p i hiV hiE hiF) l.1).symm

end PushoutFundamental
end
end FiniteChains.Comb
namespace FiniteChains.Comb.SpanningTree
/-! The actual path-class cover gauge determined by a spanning tree and a cellular map. -/
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)

def mappedTreeReference (a : K.V) : UV Y (f.onV T.root) :=
  extendList (mapPath f (T.treePath a)) (UV.base Y _)

theorem mappedTreeReference_end a :
    endV (mappedTreeReference T f a) = f.onV a :=
  endV_extendList (isPath_mapPath f (T.treePath_isPath a))

/-- The geometric comparison reference paths have exactly the translation read by the tree. -/
theorem mappedTreeReference_path  {p}
    (hp : IsPath K.src K.tgt p a b) :
    extendList (mapPath f p) (mappedTreeReference T f a) =
      deckV (pi1Map f T.root (freeToPi1 T (pathWord T p)))
        (mappedTreeReference T f b) := by
  rw [freeToPi1_pathWord T hp]
  have h := extendList_reference_gauge
    (isPath_mapPath f (T.treePath_isPath a)) (isPath_mapPath f hp)
    (isPath_mapPath f (T.treePath_isPath b))
  have he : mapPath f (conjPath T p a b) =
      mapPath f (T.treePath a) ++ mapPath f p ++ revPath (mapPath f (T.treePath b)) := by
    rw [conjPath, mapPath_append, mapPath_append, mapPath_revPath]
  have hv : pi1Map f T.root (loopOf T hp) =
      Pi1.mk ⟨_,
        ((isPath_mapPath f (T.treePath_isPath a)).append (isPath_mapPath f hp)).append
          (isPath_revPath (isPath_mapPath f (T.treePath_isPath b)))⟩ := by
    apply congrArg Pi1.mk
    grind
  aesop

end FiniteChains.Comb.SpanningTree
namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
section
/-! Exact geometric reference paths for the cover over a receiving group. -/
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (φ : PresGroup (treeRel T) →* G)
  (ψ : G →* Pi1 Y (f.onV T.root))

def receiverVertex (g : G) (a : K.V) : UV Y (f.onV T.root) :=
  deckV (ψ g) (mappedTreeReference T f a)

theorem receiverVertex_end g a :
    endV (receiverVertex T f ψ g a) = f.onV a := by
  rw [receiverVertex, endV_deckV, mappedTreeReference_end]

variable (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))

include hψ in
theorem receiver_word w :
    ψ (φ (QuotientGroup.mk w)) = pi1Map f T.root (SpanningTree.freeToPi1 T w) :=
  DFunLike.congr_fun hψ _

include hψ in
/-- The actual geometric endpoint changes by exactly the received tree word. -/
theorem receiverVertex_path g {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    extendList (mapPath f p) (receiverVertex T f ψ g a) =
      receiverVertex T f ψ (g * wordValue T φ p) b := by
  unfold receiverVertex
  rw [extendList_deckV, mappedTreeReference_path T f hp, map_mul,
    deckV_mul, wordValue, receiver_word T f φ ψ hψ]

def receiverEdge (g : G) (e : K.E) : UE Y (f.onV T.root) :=
  ⟨(receiverVertex T f ψ g (K.src e), f.onE e), by
    rw [receiverVertex_end, f.src_onE]⟩

def receiverFace (g : G) (t : K.F) : UF Y (f.onV T.root) :=
  ⟨(receiverVertex T f ψ g (K.base t), f.onF t), by
    rw [receiverVertex_end, f.base_onF]⟩

end
section
/-! A constructed cellular comparison, including the lifted attaching paths. -/
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (φ : PresGroup (treeRel T) →* G)
  (ψ : G →* Pi1 Y (f.onV T.root))
  (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))

def receiverGerm (e : (G × K.E) × Bool) : UE Y (f.onV T.root) × Bool :=
  (receiverEdge T f ψ e.1.1 e.1.2, e.2)

include hψ in
theorem comparison_liftGerm g e :
    receiverGerm T f ψ (liftGerm T φ g e) =
      Comb.liftGerm (receiverVertex T f ψ g (germSrc K.src K.tgt e))
        (f.onE e.1, e.2) (by rw [receiverVertex_end, germSrc_onE]) := by
  obtain ⟨e, b⟩ := e
  cases b with
  | true => rfl
  | false =>
    have he  := by
      simpa  [mapPath, wordValue_cons] using receiverVertex_path T f φ ψ hψ g (isPath_single  (e, false))
    all_goals aesop

include hψ in
/-- Every actual lifted edge path has the claimed geometric image. -/
theorem comparison_liftPath g {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    (liftPath T φ p g).map (receiverGerm T f ψ) =
      uLiftPath (mapPath f p) (receiverVertex T f ψ g a) := by
  induction p generalizing a g with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨ha, hp⟩ := hp
    have he  := by
      simpa  [mapPath, wordValue_cons] using receiverVertex_path T f φ ψ hψ g (isPath_single  e)
    rw [liftPath_cons]
    grind [uLiftPath, mapPath, comparison_liftGerm]

/-- The comparison is an actual cellular map, not a postulated chain map. -/
def comparison : Hom (cover T φ) (uCover Y (f.onV T.root)) where
  onV x := receiverVertex T f ψ x.1 x.2
  onE x := receiverEdge T f ψ x.1 x.2
  onF x := receiverFace T f ψ x.1 x.2
  src_onE _ := rfl
  tgt_onE x := (by
    simpa  [mapPath, wordValue_cons, receiverEdge, uTgt] using (receiverVertex_path T f φ ψ hψ x.1 (isPath_single  (x.2, true))) : uTgt (receiverEdge T f ψ x.1 x.2) =
      receiverVertex T f ψ (x.1 * germValue T φ (x.2, true)) (K.tgt x.2))
  base_onF _ := rfl
  att_onF x := by
    change uLiftPath (Y.att (f.onF x.2)) _ =
      _
    rw [f.att_onF]
    exact (comparison_liftPath T f φ ψ hψ x.1 (K.att_isLoop x.2)).symm

/-- For the receiving group pi1(Y), the compatibility triangle is an identity.
This gives the genuine comparison without an extra mathematical assumption. -/
def canonicalReceiver : PresGroup (treeRel T) →* Pi1 Y (f.onV T.root) :=
  (pi1Map f T.root).comp (SpanningTree.presToPi1 T)

end
/-! Exact sheet coordinates over each cell when the geometric receiver is
surjective. This applies before substitution to the spine/old-block group
equivalence; no surjectivity of a substituted group map is assumed.
Pending final Lean verification.
-/

variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (ψ : G →* Pi1 Y (f.onV T.root))

theorem receiverVertex_fiber_injective (hψ : Function.Injective ψ) a :
    Function.Injective fun g : G => receiverVertex T f ψ g a := by
  intro g h hgh
  apply hψ
  obtain ⟨d, _, hd⟩ := isRegular_univProj (X := Y) (x₀ := f.onV T.root).simply_transitive
    (mappedTreeReference T f a) (receiverVertex T f ψ g a)
    ((mappedTreeReference_end T f a).trans (receiverVertex_end T f ψ g a).symm)
  exact (hd (ψ g) rfl).trans (hd (ψ h) hgh.symm).symm

/-- The based-face coordinate is also exact, not merely a homology class. -/
theorem receiverFace_fiber_surjective (hψ : Function.Surjective ψ)
    (t : K.F) (v : UF Y (f.onV T.root)) (hv : v.1.2 = f.onF t) :
    ∃ g : G, receiverFace T f ψ g t = v := by
  obtain ⟨g, hg⟩ := (by
    obtain ⟨d, hd, _⟩ := (isRegular_univProj  ).simply_transitive
      _ v.1.1 ((mappedTreeReference_end T f (K.base t)).trans (v.2.trans ((congrArg Y.base hv).trans (f.base_onF t))).symm)
    obtain ⟨g, rfl⟩ := hψ d <;> aesop : ∃ g : G, receiverVertex T f ψ g (K.base t) = v.1.1)
  refine ⟨g, Subtype.ext ?_⟩
  aesop

end FiniteChains.Comb.ReceivedTree
namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
open scoped Classical
/-! Exact marked relative boundaries in the actual receiving-group cover. -/
variable {K : Complex2.{u}} (T : SpanningTree K) {G : Type u} [Group G]
  (φ : PresGroup (treeRel T) →* G) {I : Type u}

/-- The actual sum of the lifted marked paths, before choosing coordinates. -/
def markedChainMap (p : I → List (K.E × Bool)) :
    (G × I →₀ ℤ) →ₗ[ℤ] G × K.E →₀ ℤ :=
  Finsupp.linearCombination ℤ fun x => pathChain (liftPath T φ (p x.2) x.1)

theorem markedChainMap_single p g (i : I) n :
    markedChainMap T φ p (Finsupp.single (g, i) n) =
      n • pathChain (liftPath T φ (p i) g) :=
  Finsupp.linearCombination_single ℤ n (g, i)

/-- A lifted root loop may end on another sheet, but its chain boundary is
supported entirely over the root. No closedness assumption is needed. -/
theorem markedChainMap_boundary_off_root (p : I → Loop K T.root)
    c g v (hv : v ≠ T.root) :
    bdry1 (cover T φ) (markedChainMap T φ (fun i => (p i).1) c) (g, v) = 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
    rw [markedChainMap_single, map_smul,
      bdry1_pathChain_of_isPath (liftPath_isPath T φ (p x.2).2 x.1)]
    simp_all [cover]

variable [Fintype I] [DecidableEq (NonTree T)]

theorem cellCoefficient_markedChainMap p
    (c : G × I →₀ ℤ) z :
    cellCoefficient z.1 (markedChainMap T φ p c) =
      ∑ i, cellCoefficient i c * coefficientMap T φ (fox z (pathWord T (p i))) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp  [hc, hd, add_mul, Finset.sum_add_distrib]
  | single x n =>
    obtain ⟨g, i⟩ := x
    rw [markedChainMap_single, map_smul, cellCoefficient_liftPath,
      ← smul_mul_assoc]
    simp [cellCoefficient_single]

/-- Assemble the full group-ring marked coefficients into genuine edge chains. -/
def markedChain (p : I → Loop K T.root) (γ : I → MonoidAlgebra ℤ G) :
    G × K.E →₀ ℤ :=
  markedChainMap T φ (fun i => (p i).1) ((cellCoordinates I).symm γ)

theorem cellCoefficient_markedChain p
    (γ : I → MonoidAlgebra ℤ G) z :
    cellCoefficient z.1 (markedChain T φ p γ) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1)) := by
  rw [markedChain, cellCoefficient_markedChainMap]
  simp  [cellCoefficient_coordinates_symm]

/-- Equality of the non-tree Fox coordinates of a two-boundary and a marked
chain implies exact equality of the edge chains, including every tree edge. -/
theorem bdry2_eq_markedChain_of_coordinates (p : I → Loop K T.root)
    (γ : I → MonoidAlgebra ℤ G) (c : (G × K.F) →₀ ℤ)
    (hc : ∀ z : NonTree T, cellCoefficient z.1 (bdry2 (cover T φ) c) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1))) :
    bdry2 (cover T φ) c = markedChain T φ p γ := by
  apply edgeChains_eq_of_nonTree_coordinates T φ
  · intro z
    grind [cellCoefficient_markedChain]
  · intro g v hv
    rw [bdry1_bdry2, Finsupp.zero_apply, (show bdry1 (cover T φ) (markedChain T φ p γ) (g, v) = 0 from markedChainMap_boundary_off_root T φ p _ g v hv)]

end FiniteChains.Comb.ReceivedTree
namespace FiniteChains.Comb.ReceivedTree
open SpanningTree
/-! Geometric images of exact marked relative boundaries. -/
variable {K Y : Complex2.{u}} (T : SpanningTree K) (f : Hom K Y)
  {G : Type u} [Group G] (φ : PresGroup (treeRel T) →* G)
  (ψ : G →* Pi1 Y (f.onV T.root))
  (hψ : ψ.comp φ = (pi1Map f T.root).comp (SpanningTree.presToPi1 T))

theorem comparison_pathChain g {a b} {p}
    (hp : IsPath K.src K.tgt p a b) :
    chain1 (comparison T f φ ψ hψ) (pathChain (liftPath T φ p g)) =
      pathChain (uLiftPath (mapPath f p) (receiverVertex T f ψ g a)) := by
  change Finsupp.mapDomain _
    _ = _
  erw [← pathChain_map _]
  exact congrArg pathChain (comparison_liftPath T f φ ψ hψ g hp)

variable {I : Type u}

/-- The translated marked paths in the actual path-class universal cover of Y. -/
def geometricMarkedChainMap (p : I → Loop K T.root) :
    (G × I →₀ ℤ) →ₗ[ℤ] (uCover Y (f.onV T.root)).E →₀ ℤ :=
  Finsupp.linearCombination ℤ fun x => pathChain
    (uLiftPath (mapPath f (p x.2).1) (receiverVertex T f ψ x.1 T.root))

theorem comparison_markedChainMap p (c : G × I →₀ ℤ) :
    chain1 (comparison T f φ ψ hψ) (markedChainMap T φ (fun i => (p i).1) c) =
      geometricMarkedChainMap T f ψ p c := by
  induction c using Finsupp.induction_linear with
  | zero => rfl
  | add c d hc hd => simp_all
  | single x n =>
    erw [markedChainMap_single, map_smul, comparison_pathChain T f φ ψ hψ x.1 (p x.2).2,
      Finsupp.linearCombination_single]

variable [Fintype I] [DecidableEq (NonTree T)]

/-- The coordinate condition alone gives a genuine two-chain with exactly the
specified translated marked boundary in the geometric universal cover. The
receiver compatibility is explicit; injectivity is not inferred from it. -/
theorem comparison_relative_boundary (p : I → Loop K T.root)
    (γ : I → MonoidAlgebra ℤ G) (c : (G × K.F) →₀ ℤ)
    (hc : ∀ z : NonTree T, cellCoefficient z.1 (bdry2 (cover T φ) c) =
      ∑ i, γ i * coefficientMap T φ (fox z (pathWord T (p i).1))) :
    bdry2 (uCover Y (f.onV T.root)) (chain2 (comparison T f φ ψ hψ) c) =
      geometricMarkedChainMap T f ψ p ((cellCoordinates I).symm γ) := by
  erw [fun T f φ ψ hψ c => bdry2_chain2 (comparison T f φ ψ hψ) c, bdry2_eq_markedChain_of_coordinates T φ p γ c hc]
  exact comparison_markedChainMap T f φ ψ hψ p _

end FiniteChains.Comb.ReceivedTree
namespace FiniteChains.Comb
open scoped Classical
section
/-! Exact coefficient recovery from distinct first edges of actual lifted
marking paths. 
-/
theorem pathChain_apply_zero_of_edge_absent  p
    (e : E) (hp : ∀ b ∈ p, b.1 ≠ e) : pathChain p e = 0 := by
  classical
  induction p with
  | nil => simp
  | cons b p ih =>
      rw [pathChain_cons]
      cases b.2 <;> simp_all

variable {X : Complex2.{u}} {a : X.V}

theorem liftedPathChain_apply_zero_of_edge_absent
    v {p} {b}
    (hp : IsPath X.src X.tgt p (endV v) b) (e : UE X a)
    (he : ∀ c ∈ p, c.1 ≠ e.1.2) : pathChain (uLiftPath p v) e = 0 := by
  apply pathChain_apply_zero_of_edge_absent
  intro c hc hce
  have hm : (c.1.1.2, c.2) ∈ p := by
    rw [← map_uLiftPath p v b hp]
    grind
  grind

section Markings
variable {I J : Type u} (b : X.V) (edge : I → X.E)
  (tail : I → List (X.E × Bool))
  (hp : ∀ i, IsPath X.src X.tgt ((edge i, true) :: tail i) b b)
  (v : J → UV X a) (hv : ∀ j, endV (v j) = b)

include hp in
theorem markedFirstEdge_src i : X.src (edge i) = b := (hp i).1.symm

def liftedMarkedFirstEdge (j : J) (i : I) : UE X a :=
  ⟨(v j, edge i), (hv j).trans (markedFirstEdge_src b edge tail hp i).symm⟩

/-- No occurrence later in any marking contributes to the distinguished
lifted first-edge coefficient, regardless of its sheet. -/
theorem liftedMarking_first_coefficient
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i) j k i l :
    pathChain (uLiftPath ((edge l, true) :: tail l) (v k))
      (liftedMarkedFirstEdge b edge tail hp v hv j i) =
        if (k, l) = (j, i) then 1 else 0 := by
  classical
  have hstart : _ = germSrc X.src X.tgt (edge l, true) :=
    (hv k).trans (markedFirstEdge_src b edge tail hp l).symm
  have hzero := liftedPathChain_apply_zero_of_edge_absent _
    (by
    rw [endV_extend hstart]
    simp_all : IsPath X.src X.tgt _ _ b) (liftedMarkedFirstEdge b edge tail hp v hv j i) (ht i l)
  rw [uLiftPath_cons hstart, pathChain_cons]
  simp  
  grind [liftedMarkedFirstEdge]

def liftedMarkingChainMap : (J × I →₀ ℤ) →ₗ[ℤ] UE X a →₀ ℤ :=
  Finsupp.linearCombination ℤ
    fun x => pathChain (uLiftPath ((edge x.2, true) :: tail x.2) (v x.1))

/-- This recovers the original finite coefficient function, with no
augmentation or sum over sheets. -/
theorem liftedMarkingChainMap_coefficient
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i)
    c j i :
    liftedMarkingChainMap edge tail v c (liftedMarkedFirstEdge b edge tail hp v hv j i) =
      c (j, i) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all
  | single x n =>
      rw [liftedMarkingChainMap, Finsupp.linearCombination_single, Finsupp.smul_apply,
        liftedMarking_first_coefficient b edge tail hp v hv he hv' ht]
      by_cases h : x = (j, i) <;> simp [h]

include hp hv in
theorem liftedMarkingChainMap_injective
    (he : Function.Injective edge) (hv' : Function.Injective v)
    (ht : ∀ i k c, c ∈ tail k → c.1 ≠ edge i) :
    Function.Injective (liftedMarkingChainMap edge tail v) := by
  intro c d hcd
  ext x
  have h := congrArg (fun z  =>
    z (liftedMarkedFirstEdge b edge tail hp v hv x.1 x.2)) hcd
  grind [liftedMarkingChainMap_coefficient]

end Markings
end
end FiniteChains.Comb
namespace FiniteChains
open MonoidAlgebra
/-!
# Rule 2 as a structural map with the generation property

Rule 2 of the operation `T` of Lemma 3.9 replaces an extra relator `r*` by
`r⁰ = r* ∏_j r_j^{c_j}`, a product of `r*` with retained core relators.  The paper justifies
the generation equation (3.3) for this rule by the remark that the move is a finite sequence
of slides of the relator disk over core disks, hence a homotopy equivalence relative to `D`.

`RequestProject/SlideGeneration.lean` proves the combinatorial content of that remark: the
slide does not change the normal closure of the relators, and on two-cycles it acts as the
`ℤ[G]`-linear isomorphism `y ↦ (j ↦ y j - y_{j₀} λ j)`.  This file packages the move as a
**structural map** `PresMor` of `RequestProject/GenerationStep.lean` and proves that it
satisfies `FiniteChains.Generates`, so that rule 2 composes with rules 1 and 3.

* `FiniteChains.slideGroupHom` — the (iso)morphism of fundamental groups induced by the
  slide, together with its inverse and the induced isomorphism of group rings;
* `FiniteChains.slideMor` — rule 2 as a structural map;
* `FiniteChains.generates_slideMor` — **equation (3.3) for rule 2**, with no hypothesis
  beyond the defining property of the correcting word and its coefficient vector.
-/

variable {α : Type u} [Fintype α] [DecidableEq α] {J : Type u} [Fintype J] [DecidableEq J]
variable (ρ : J → FreeGroup α) (j₀ : J) (u : FreeGroup α)
  (hu : u ∈ Subgroup.normalClosure (Set.range (coreRel ρ j₀)))

/-! ### The identification of the two fundamental groups -/

/-! ### Rule 2 as a structural map -/

variable (lam : J → MonoidAlgebra ℤ (PresGroup ρ))

/-!
# Lemma 3.9: the structural operation `T`

Lemma 3.9 of the paper states, for the replacement operation `T` of Section 3.4 and for every
presentation `P` containing the fixed core `D`,

  `π₂(T(P)) = ℤ[G(T(P))] · η_{P*} π₂(P)`,                                        (3.3)

and draws from it the two consequences: `T` preserves the Cockcroft property, and `T`
preserves the vanishing of the maps induced on `π₂` by the labelled inclusions.

The operation `T` is a *finite sequence of elementary moves*: for every extra generator `z`
rule 1 performs three moves (freely adjoin `b_z`; adjoin the stable letter `a_z` with the
relator `a_z b_z a_z⁻¹ = z b_z`; eliminate `z` by `z = [a_z,b_z]`), rule 2 slides an extra
relator over retained core relators, and rule 3 substitutes a block for an extra relator.
The proof of the lemma treats each move separately and ends with the words "Composing
proves (3.3)".

This file carries out exactly that scheme.

* `FiniteChains.PresPoint` — a finite presentation, bundled with its finiteness data;
* `FiniteChains.TMove` — **one elementary move of the operation `T`**: the moves of rule 1,
  the slide of rule 2, and the block substitution of rule 3.  The block move carries
  the generation property (B2) of the block as data: (B2) is the one input of Lemma 3.9 which
  the paper takes from Theorem 3.2 (its proof is the cubical geometry of Section 3.3), and it
  is the only hypothesis left in this file.  All the other moves carry no hypothesis beyond
  the elementary facts checked in the paper itself;
* `FiniteChains.TMove.generates` — **equation (3.3) for one move**;
* `FiniteChains.TPath` — a finite sequence of moves, that is, the operation `T` itself, and
  `FiniteChains.TPath.mor` its structural map `η_P`;
* `FiniteChains.TPath.generates` — **equation (3.3) for `T`** ("composing proves (3.3)");
* `FiniteChains.TPath.isCockcroft` — **`T` preserves the Cockcroft property**;
* `FiniteChains.TPath.cells_eq_zero` — **the last paragraph of Lemma 3.9**: for a labelled
  inclusion `j : P ⊂ P'` with `T(j) ∘ η_P = η_{P'} ∘ j`, if `j` is zero on `π₂` then `T(j)`
  is zero on the whole of `π₂(T(P))`.
-/

/-- A finite presentation, bundled with the finiteness data used by the Fox calculus. -/
structure PresPoint : Type (u + 1) where
  /-- The generators. -/
  gens : Type u
  /-- The two-cells, i.e. the relator labels. -/
  cells : Type u
  [fintypeGens : Fintype gens]
  [decEqGens : DecidableEq gens]
  [fintypeCells : Fintype cells]
  [decEqCells : DecidableEq cells]
  /-- The relators. -/
  rel : cells → FreeGroup gens

attribute [instance] PresPoint.fintypeGens PresPoint.decEqGens PresPoint.fintypeCells
  PresPoint.decEqCells

namespace PresPoint

end PresPoint

namespace TMove

end TMove

namespace TPath

end TPath

end FiniteChains
section
/-! Actual sheet separation in the universal cover of the descent pushout.
The map L→K∪D L identifies old vertices, so fundamental-group injection
alone is insufficient; the regular-cover labels supply the missing test.
No universal-cover embedding hypothesis is assumed. Unverified source. -/

noncomputable section
open scoped Classical

namespace FiniteChains.Comb
namespace EdgeLabels
variable {X : Complex2.{u}} {G : Type v} [Group G]

def vertexRead (w : X.E → G) (hw : ∀ f, read w (X.att f) = 1) a : UV X a → G :=
  Quotient.lift _ fun _ _ h => read_htpy w hw h

@[simp] theorem vertexRead_mk (w : X.E → G) hw
    a p : vertexRead w hw a (UV.mk p) = read w p.val := rfl
end EdgeLabels

namespace PushoutSheets
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF)

def potential (v : L.V) : Q := if h : ∃ d, i.onV d = v then
  RegularCoverLabels.sheet p hp a hr h.choose else 1

include hiV in
theorem potential_core d : potential p hp a hr i (i.onV d) =
    RegularCoverLabels.sheet p hp a hr d := by
  have h : ∃ e, i.onV e = i.onV d := ⟨d, rfl⟩
  grind [potential]

def labels : (pushoutComplex p i hiV hiE).E → Q
  | Sum.inl e => RegularCoverLabels.edge p hp a hr e
  | Sum.inr e => (potential p hp a hr i (L.src e.val))⁻¹ * potential p hp a hr i (L.tgt e.val)

include he in
theorem labels_pushE e : labels p hp a hr i hiV hiE (pushE p i e) =
    (potential p hp a hr i (L.src e))⁻¹ * potential p hp a hr i (L.tgt e) := by
  by_cases h : ∃ d, i.onE d = e
  · obtain ⟨d, rfl⟩ := h
    rw [pushE_of_mem p hiE, i.src_onE, i.tgt_onE, potential_core p hp a hr i hiV,
      potential_core p hp a hr i hiV]
    apply RegularCoverLabels.edge_projection <;> assumption
  simp_all [labels, pushE]

include he in
theorem read_pushPath  
    (hl : IsPath L.src L.tgt l v w) :
    EdgeLabels.read (labels p hp a hr i hiV hiE)
      (mapPath (pushoutMap p i hiV hiE hiF) l) =
      (potential p hp a hr i v)⁻¹ * potential p hp a hr i w := by
  rw [EdgeLabels.read_mapPath]
  exact EdgeLabels.read_potential _ _
    (labels_pushE p hp a hr he i hiV hiE) hl

include he hiF in
theorem labels_rel f :
    EdgeLabels.read (labels p hp a hr i hiV hiE) ((pushoutComplex p i hiV hiE).att f) = 1 := by
  cases f with
  | inl f =>
      change EdgeLabels.read _ (mapPath (pushoutInl p i hiV hiE) _) = 1
      rw [EdgeLabels.read_mapPath]
      apply RegularCoverLabels.edge_rel <;> assumption
  | inr f =>
      have h := read_pushPath p hp a hr he i hiV hiE hiF (L.att_isLoop f.val)
      aesop

include hiV in
/-- An old vertex is determined by its projected vertex together with its
actual deck coordinate. Off-core vertices already retain their labels. -/
theorem pushV_potential_injective 
    (hv : pushV p i v = pushV p i w)
    (hs : potential p hp a hr i v = potential p hp a hr i w) : v = w := by
  by_cases hvD : ∃ d, i.onV d = v
  · obtain ⟨d, rfl⟩ := hvD
    rw [pushV_of_mem p hiV] at hv
    by_cases hwD : ∃ e, i.onV e = w
    · obtain ⟨e, rfl⟩ := hwD
      rw [pushV_of_mem p hiV] at hv
      rw [potential_core p hp a hr i hiV, potential_core p hp a hr i hiV] at hs
      exact congrArg i.onV (RegularCoverLabels.sheet_fibre_injective p hp a hr
        (Sum.inl.inj hv) hs)
    · rw [pushV_of_off p i ⟨w, fun e he => hwD ⟨e, he⟩⟩] at hv
      grind
  · rw [pushV_of_off p i ⟨v, fun d hd => hvD ⟨d, hd⟩⟩] at hv
    by_cases hwD : ∃ e, i.onV e = w
    · obtain ⟨e, rfl⟩ := hwD
      rw [pushV_of_mem p hiV] at hv
      grind
    · rw [pushV_of_off p i ⟨w, fun e he => hwD ⟨e, he⟩⟩] at hv
      grind

theorem read_univLift v₀ v :
    EdgeLabels.vertexRead _
      (labels_rel p hp a hr he i hiV hiE hiF) (pushV p i v₀)
      (univLiftV v₀ (pushoutMap p i hiV hiE hiF) v) =
      (potential p hp a hr i v₀)⁻¹ * potential p hp a hr i (endV v) := by
  obtain ⟨l⟩ := v
  exact read_pushPath p hp a hr he i hiV hiE hiF l.property

include hp hr he in
theorem univLift_vertices_injective (hD : IsConnected D)
    (d₀ : D.V) (ht : Pi1Trivial i) :
    Function.Injective (univLiftV (i.onV d₀) (pushoutMap p i hiV hiE hiF)) := by
  intro v w h
  obtain ⟨g, hg, _⟩ := (isRegular_univProj  ).simply_transitive v w (by
    apply pushV_potential_injective p hp a hr i hiV
    · simpa  [pushoutMap] using (congrArg endV h)
    · have hv := congrArg (EdgeLabels.vertexRead _
        (labels_rel p hp a hr he i hiV hiE hiF) (pushV p i (i.onV d₀))) h
      rw [read_univLift p hp a hr he i hiV hiE hiF (i.onV d₀) v,
        read_univLift p hp a hr he i hiV hiE hiF (i.onV d₀) w] at hv
      exact mul_left_cancel hv : endV v = endV w)
  change deckV g v = w at hg
  have hfix : deckV (pi1Map _ _ g)
      (univLiftV _ _ v) =
      univLiftV _ (pushoutMap p i hiV hiE hiF) v := by
    rw [← univLiftV_deckV, hg, h]
  rw [(PushoutFundamental.pi1_pushoutMap_injective p i hiV hiE hiF ht hD d₀
    ((deckV_free _ _ _ hfix).trans (map_one _).symm)), deckV_one] at hg
  exact hg

end PushoutSheets
end FiniteChains.Comb

end
end
namespace FiniteChains.Comb
open scoped Classical
section
/-! Genuine copies of the acyclic cover inside the universal cover of
K∪D L, with explicit supported H1 fillings and H2 vanishing. The same
statements hold after every actual deck translation. Unverified source. -/

section EmbeddedHomology
variable {D X : Complex2.{u}} (f : Hom D X)
  (hV : Function.Injective f.onV) (hE : Function.Injective f.onE)
  (hF : Function.Injective f.onF) (hD : IsAcyclic D)

include hV hE hD in
theorem embedded_one_cycle_filling z
    (hs : ∀ e ∉ Set.range f.onE, z e = 0) (hz : bdry1 X z = 0) :
    ∃ y : X.F →₀ ℤ, (∀ g ∉ Set.range f.onF, y g = 0) ∧ bdry2 X y = z := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_range_mapDomain_iff f.onE hE z).mpr hs
  change bdry1 X (chain1 f c) = 0 at hz
  obtain ⟨d, hd⟩ := hD.h1 c (by
    apply Finsupp.mapDomain_injective hV
    change chain0 f _ = Finsupp.mapDomain f.onV 0
    rw [← bdry1_chain1, hz]
    rfl)
  refine ⟨chain2 f d, ?_, ?_⟩
  · intro g hg
    exact Finsupp.mapDomain_notin_range d g hg
  · rw [bdry2_chain2, hd]
    rfl

include hE hF hD in
theorem embedded_two_cycle_zero z
    (hs : ∀ e ∉ Set.range f.onF, z e = 0) (hz : bdry2 X z = 0) : z = 0 := by
  obtain ⟨c, rfl⟩ := (Finsupp.mem_range_mapDomain_iff f.onF hF z).mpr hs
  change bdry2 X (chain2 f c) = 0 at hz
  have hc0  := hD.h2 ((by
    apply Finsupp.mapDomain_injective hE
    change chain1 f _ = Finsupp.mapDomain f.onE 0
    rw [← bdry2_chain2, hz]
    rfl : bdry2 D c = 0).trans (map_zero _).symm)
  simp_all
end EmbeddedHomology

namespace PushoutOldCover
variable {D K L : Complex2.{u}} {Q : Type v} [Group Q]
  (p : Hom D K) (hp : IsCovering p) (a : DeckAction D Q) (hr : IsRegular p a)
  (he : ∀ q e, p.onE (a.smulE q e) = p.onE e)
  (i : Hom D L) (hiV : Function.Injective i.onV) (hiE : Function.Injective i.onE)
  (hiF : Function.Injective i.onF) (hconn : IsConnected D) (d₀ : D.V) (ht : Pi1Trivial i)

def oldMap : Hom D (pushoutComplex p i hiV hiE) := (pushoutInl p i hiV hiE).comp p

def oldLift : Hom D (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) :=
  liftHom (f := oldMap p i hiV hiE) (d₀ := d₀) hconn
    (by
      change Pi1Trivial ((pushoutInl p i hiV hiE).comp p)
      rw [← pushout_comm p i hiV hiE hiF]
      exact Pi1Trivial.comp_left _ ht)

theorem oldLift_read d :
    EdgeLabels.vertexRead _
      (PushoutSheets.labels_rel p hp a hr he i hiV hiE hiF) _
      ((oldLift p i hiV hiE hiF hconn d₀ ht).onV d) =
      (RegularCoverLabels.sheet p hp a hr d₀)⁻¹ * RegularCoverLabels.sheet p hp a hr d := by
  change EdgeLabels.read _
    (mapPath _ _) = _
  rw [oldMap, ← mapPath_comp, EdgeLabels.read_mapPath]
  exact RegularCoverLabels.read_projected_path p hp a hr he (cPath_isPath hconn d₀ d)

include hp hr he in
theorem oldLift_injective_V : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onV := by
  intro d e h
  have hs := congrArg (EdgeLabels.vertexRead _
    (PushoutSheets.labels_rel p hp a hr he i hiV hiE hiF) _) h
  rw [oldLift_read p hp a hr he i hiV hiE hiF hconn d₀ ht d,
    oldLift_read p hp a hr he i hiV hiE hiF hconn d₀ ht e] at hs
  exact RegularCoverLabels.sheet_fibre_injective p hp a hr (by
    have h' := congrArg endV h
    change endV (liftV _ hconn d₀ d) =
      endV (liftV _ hconn d₀ e) at h'
    rw [endV_liftV, endV_liftV] at h'
    exact Sum.inl.inj h') (mul_left_cancel hs)

include hp hr he in
theorem oldLift_injective_E : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onE := by
  intro e f h
  have hg := liftGerm_unique hp (x := (e, true)) (y := (f, true)) rfl (oldLift_injective_V p hp a hr he i hiV hiE hiF hconn d₀ ht
    (congrArg (fun e  => e.val.1) h)).symm
    (congrArg (fun e => (e, true)) (Sum.inl.inj
    (congrArg (fun e  => e.val.2) h)))
  grind

include hp hr he in
theorem oldLift_injective_F : Function.Injective (oldLift p i hiV hiE hiF hconn d₀ ht).onF := by
  intro e f h
  have hs  := oldLift_injective_V p hp a hr he i hiV hiE hiF hconn d₀ ht
    (congrArg (fun e  => e.val.1) h)
  have hp'  := Sum.inl.inj
    (congrArg (fun e  => e.val.2) h)
  apply hp.cell.1
  aesop

def translatedOldLift (g : Pi1 (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) :
    Hom D (uCover (pushoutComplex p i hiV hiE) (Sum.inl (p.onV d₀))) :=
  ((univDeck _ _).cellHom g).comp (oldLift p i hiV hiE hiF hconn d₀ ht)

end PushoutOldCover
end
end FiniteChains.Comb
