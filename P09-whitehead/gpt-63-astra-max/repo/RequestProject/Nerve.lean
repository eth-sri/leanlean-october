module

public import Mathlib

@[expose] public section

noncomputable section

universe u
open scoped Classical

namespace FiniteChains.Nerve

section

open FreeAbelianGroup

section
variable {P Q : Type u}

/-! ### The chain complex of the nerve of a preorder, and the prism operator -/

/-- The augmented simplicial chains on the nerve: the free abelian group on finite lists.  A
list of length `k+1` is a `k`-simplex, and the empty list is the generator of the augmentation
degree. -/
abbrev Ch P := FreeAbelianGroup (List P)

/-- Two additive maps out of the chains agree as soon as they agree on lists. -/
theorem hom_ext {A : Type*} [AddCommGroup A] {F G : Ch P →+ A}
    (h : ∀ l : List P, F (of l) = G (of l)) : F = G := by
  ext x <;> simp_all

theorem ext_apply {A : Type*} [AddCommGroup A] {F G : Ch P →+ A}
    (h : ∀ l : List P, F (of l) = G (of l)) x : F x = G x := by
  rw [hom_ext h]

/-! ### The basic operators -/

/-- Prepending a fixed element to every list. -/
def consMap (a : P) := lift fun l => of (a :: l)

@[simp] theorem consMap_of (a : P) l : consMap a (of l) = of (a :: l) :=
  lift_apply_of ..

/-- Prepending a fixed list to every list. -/
def consList (pre : List P) := lift fun l => of (pre ++ l)

@[simp] theorem consList_of (pre l : List P) : consList pre (of l) = of (pre ++ l) :=
  lift_apply_of ..

@[simp] theorem consList_nil x : consList ([] : List P) x = x := by
  refine ext_apply (G := AddMonoidHom.id _) ?_ x
  intro l; simp

theorem consList_consMap (pre : List P) a x :
    consList pre (consMap a x) = consList (pre ++ [a]) x := by
  refine ext_apply (F := (consList pre).comp (consMap a)) (G := consList (pre ++ [a])) ?_ x
  intro l; simp

/-- The boundary, on a basis element. -/
def bdryOn : List P → Ch P
  | [] => 0
  | a :: t => of t - consMap a (bdryOn t)

/-- The boundary map of the augmented chain complex of the nerve. -/
def bdry : Ch P →+ Ch P := lift bdryOn

@[simp] theorem bdry_of (l : List P) : bdry (of l) = bdryOn l := lift_apply_of ..

@[simp] theorem bdryOn_nil : bdryOn ([] : List P) = 0 := rfl

theorem bdryOn_cons (a : P) t : bdryOn (a :: t) = of t - consMap a (bdryOn t) := rfl

/-- The boundary of a chain prefixed by one element. -/
theorem bdry_consMap (a : P) x : bdry (consMap a x) = x - consMap a (bdry x) := by
  refine ext_apply (F := bdry.comp (consMap a))
    (G := (AddMonoidHom.id _) - (consMap a).comp bdry) ?_ x
  simp [bdryOn_cons]

/-- `∂ ∘ ∂ = 0`: the chains of the nerve form a complex. -/
theorem bdry_bdry (x : Ch P) : bdry (bdry x) = 0 := by
  refine ext_apply (F := bdry.comp bdry) (G := 0) ?_ x
  intro l
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, bdry_of, AddMonoidHom.zero_apply]
  induction l with
  | nil => simp
  | cons a t ih =>
      simp_all [bdryOn_cons, bdry_of, bdry_consMap]

/-- Pushing chains forward along a map of posets. -/
def cmap (f : P → Q) : Ch P →+ Ch Q := lift fun l => of (l.map f)

@[simp] theorem cmap_of (f : P → Q) l : cmap f (of l) = of (l.map f) :=
  lift_apply_of ..

@[simp] theorem cmap_id (x : Ch P) : cmap id x = x := by
  refine ext_apply (F := cmap id) (G := AddMonoidHom.id _) ?_ x
  intro l; simp

theorem cmap_consMap (f : P → Q) a x :
    cmap f (consMap a x) = consMap (f a) (cmap f x) := by
  refine ext_apply (F := (cmap f).comp (consMap a))
    (G := (consMap (f a)).comp (cmap f)) ?_ x
  intro l; simp

/-- Pushforward is a chain map. -/
theorem cmap_bdry (f : P → Q) (x : Ch P) : cmap f (bdry x) = bdry (cmap f x) := by
  refine ext_apply (F := (cmap f).comp bdry) (G := bdry.comp (cmap f)) ?_ x
  intro l
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, bdry_of, cmap_of]
  induction l with
  | nil => simp
  | cons a t ih =>
      simp_all [bdryOn_cons, cmap_consMap, cmap_of]

/-! ### The prism operator -/

/-- The prism operator `P_{f,g}[σ₀,…,σ_k] = Σ_i (-1)^i [f σ₀,…,f σ_i, g σ_i,…,g σ_k]`, on a
basis element, in its recursive form. -/
def prismOn (f g : P → P) : List P → Ch P
  | [] => 0
  | a :: t => of (f a :: (a :: t).map g) - consMap (f a) (prismOn f g t)

/-- The prism operator of a pair of order maps. -/
def prism (f g : P → P) := lift (prismOn f g)

@[simp] theorem prism_of f g (l : List P) : prism f g (of l) = prismOn f g l :=
  lift_apply_of ..

theorem prismOn_cons f g (a : P) t :
    prismOn f g (a :: t) = of (f a :: (a :: t).map g) - consMap (f a) (prismOn f g t) := rfl

/-- The prism operator on a chain prefixed by one element. -/
theorem prism_consMap f g (a : P) x :
    prism f g (consMap a x) =
      consMap (f a) (consMap (g a) (cmap g x)) - consMap (f a) (prism f g x) := by
  refine ext_apply (F := (prism f g).comp (consMap a))
    (G := ((consMap (f a)).comp ((consMap (g a)).comp (cmap g))) -
      (consMap (f a)).comp (prism f g)) ?_ x
  simp [prismOn_cons]

/-- **The prism identity**: `∂ P_{f,g} + P_{f,g} ∂ = g_* - f_*`.  No hypothesis on `f` and `g`
is needed; monotonicity and `f ≤ g` enter only through the fact that the operator preserves the
increasing chains (`FiniteChains.Nerve.prism_mem_inc`). -/
theorem bdry_prism_add_prism_bdry f g (x : Ch P) :
    bdry (prism f g x) + prism f g (bdry x) = cmap g x - cmap f x := by
  -- the inductive step, for an arbitrary chain
  have key : ∀ a X,
      bdry (prism f g X) + prism f g (bdry X) = cmap g X - cmap f X →
      bdry (prism f g (consMap a X)) + prism f g (bdry (consMap a X)) =
        cmap g (consMap a X) - cmap f (consMap a X) := by
    intro a X hX
    have h1 : bdry (prism f g (consMap a X)) =
        (consMap (g a) (cmap g X) - consMap (f a) (cmap g X) +
            consMap (f a) (consMap (g a) (bdry (cmap g X)))) -
          (prism f g X - consMap (f a) (bdry (prism f g X))) := by
      rw [prism_consMap, map_sub, bdry_consMap,
        bdry_consMap (f a) (prism f g X), bdry_consMap, map_sub]
      abel
    have h2 : prism f g (bdry (consMap a X)) =
        prism f g X - (consMap (f a) (consMap (g a) (bdry (cmap g X))) -
          consMap (f a) (prism f g (bdry X))) := by
      rw [bdry_consMap, map_sub, prism_consMap, cmap_bdry]
    have h3 : consMap (f a) (bdry (prism f g X)) + consMap (f a) (prism f g (bdry X)) =
        consMap (f a) (cmap g X) - consMap (f a) (cmap f X) := by
      rw [← map_add, hX, map_sub]
    have h4 : cmap g (consMap a X) - cmap f (consMap a X) =
        consMap (g a) (cmap g X) - consMap (f a) (cmap f X) := by
      rw [cmap_consMap, cmap_consMap]
    rw [h1, h2, h4]
    linear_combination (norm := abel) h3
  refine ext_apply (F := bdry.comp (prism f g) + (prism f g).comp bdry)
    (G := cmap g - cmap f) ?_ x
  intro l
  simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
    Function.comp_apply]
  induction l with
  | nil => simp [prismOn]
  | cons a t ih =>
      have := key a (of t) ih
      exact this

variable [Preorder P]

/-! ### Increasing chains -/

/-- The simplicial chains of the order complex: the subgroup generated by the weakly increasing
lists (the nondegenerate ones are the simplices of the order complex, the degenerate ones are
the extra basis elements of the unnormalised complex of the nerve). -/
def Inc P [Preorder P] :=
  AddSubgroup.closure {x : Ch P | ∃ l : List P, List.IsChain (· ≤ ·) l ∧ x = of l}

theorem of_mem_inc {l : List P} (hl : List.IsChain (· ≤ ·) l) : of l ∈ Inc P :=
  AddSubgroup.subset_closure ⟨l, hl, rfl⟩

/-- Removing an element from an increasing list leaves an increasing list. -/
theorem isChain_append_of_isChain_append_cons {pre t : List P} {a : P}
    (h : List.IsChain (· ≤ ·) (pre ++ a :: t)) : List.IsChain (· ≤ ·) (pre ++ t) := by
  grind

/-- The boundary of an increasing list, with any increasing prefix adjoined, is an increasing
chain. -/
theorem consList_bdryOn_mem_inc :
    ∀ l pre, List.IsChain (· ≤ ·) (pre ++ l) → consList pre (bdryOn l) ∈ Inc P := by
  intro l
  induction l with
  | nil => intro pre _; simp
  | cons a t ih =>
      intro pre hpre
      rw [bdryOn_cons, map_sub, consList_of, consList_consMap]
      refine AddSubgroup.sub_mem _ ?_ ?_
      · exact of_mem_inc (isChain_append_of_isChain_append_cons hpre)
      · refine ih (pre ++ [a]) ?_
        simpa using hpre

theorem bdryOn_mem_inc {l : List P} (hl : List.IsChain (· ≤ ·) l) : bdryOn l ∈ Inc P := by
  have := consList_bdryOn_mem_inc l [] (by assumption)
  simpa using this

/-- The boundary preserves the increasing chains. -/
theorem bdry_mem_inc {x : Ch P} (hx : x ∈ Inc P) : bdry x ∈ Inc P := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    simpa using bdryOn_mem_inc hl
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp

/-- Pushing forward along a monotone map preserves the increasing chains. -/
theorem cmap_mem_inc {f : P → P} (hf : Monotone f) {x : Ch P} (hx : x ∈ Inc P) :
    cmap f x ∈ Inc P := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩ <;> exact of_mem_inc (List.isChain_map_of_isChain f (fun _ _ h => hf h) hl)
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp

/-- The prism of an increasing list, with any increasing prefix adjoined, is an increasing
chain.  This is where `f ≤ g` is used. -/
theorem consList_prismOn_mem_inc {f g : P → P} (hg : Monotone g)
    (hfg : ∀ p : P, f p ≤ g p) :
    ∀ l pre, List.IsChain (· ≤ ·) l → List.IsChain (· ≤ ·) (pre ++ l.map f) →
      consList pre (prismOn f g l) ∈ Inc P := by
  intro l
  induction l with
  | nil => intro pre _ _; simp [prismOn]
  | cons a t ih =>
      intro pre hl hpre
      rw [prismOn_cons, map_sub, consList_of, consList_consMap]
      refine AddSubgroup.sub_mem _ ?_ ?_
      · refine of_mem_inc ?_
        rw [List.isChain_append] at hpre ⊢
        obtain ⟨hp, hmf, hlast⟩ := hpre
        refine ⟨hp, ?_, ?_⟩
        · rw [List.isChain_cons]
          refine ⟨?_, List.isChain_map_of_isChain g (fun _ _ h => hg h) hl⟩
          intro y hy
          have hya : y = g a := by simpa [eq_comm] using hy
          rw [hya]
          exact hfg a
        · intro x hx y hy
          have hyf : y = f a := by simpa [eq_comm] using hy
          subst hyf
          exact hlast x hx (f a) (by simp)
      · refine ih (pre ++ [f a]) (List.isChain_cons.1 hl).2 ?_
        simpa using hpre

/-- The prism operator preserves the increasing chains. -/
theorem prism_mem_inc {f g : P → P} (hf : Monotone f) (hg : Monotone g) (hfg : ∀ p : P, f p ≤ g p)
    {x : Ch P} (hx : x ∈ Inc P) : prism f g x ∈ Inc P := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [prism_of]
    have := consList_prismOn_mem_inc hg hfg l [] hl (List.isChain_map_of_isChain f (fun _ _ h => hf h) hl)
    simpa using this
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp

variable (ρ : P → P) (d : P)

/-! ### The contraction -/

/-- The contracting homotopy of the source text: `P_{ρ,id} - P_{ρ,c_d}`, corrected by the cone
on `d` which kills the constant map. -/
def contraction :=
  prism ρ id - prism ρ (fun _ => d) + (consMap d).comp (cmap fun _ => d)

section

omit [Preorder P]

/-- **The augmented chain complex of the nerve is contractible.**  The identity is the boundary
of the explicit homotopy. -/
theorem bdry_contraction_add_contraction_bdry x :
    bdry (contraction ρ d x) + contraction ρ d (bdry x) = x := by
  have t1 : bdry (prism ρ id x) + prism ρ id (bdry x) = x - cmap ρ x := by
    have := bdry_prism_add_prism_bdry ρ id x
    simpa using this
  have t2 : bdry (prism ρ (fun _ => d) x) + prism ρ (fun _ => d) (bdry x) =
      cmap (fun _ => d) x - cmap ρ x := bdry_prism_add_prism_bdry _ _ x
  have t3 : bdry (consMap d (cmap (fun _ => d) x)) + consMap d (cmap (fun _ => d) (bdry x)) =
      cmap (fun _ => d) x := by
    rw [bdry_consMap, cmap_bdry]
    abel
  simp only [contraction, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, map_add, map_sub]
  linear_combination (norm := abel) t1 - t2 + t3

/-- The head of a constant list is the constant. -/
theorem eq_of_mem_head?_map_const {l : List P} {y : P}
    (hy : y ∈ (l.map fun _ => d).head?) : y = d := by
  grind

end

/-- Constant lists are increasing. -/
theorem isChain_map_const (l : List P) : List.IsChain (· ≤ ·) (l.map fun _ => d) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.isChain_cons]
      grind

theorem cone_const_mem_inc (x : Ch P) : consMap d (cmap (fun _ => d) x) ∈ Inc P := by
  refine FreeAbelianGroup.induction_on x (by simp) (fun l => ?_) (fun l hl => by
    simp_all) fun u v hu hv => by
    simpa using AddSubgroup.add_mem _ hu hv
  rw [cmap_of, consMap_of]
  refine of_mem_inc ?_
  rw [List.isChain_cons]
  refine ⟨?_, isChain_map_const d l⟩
  grind

/-- The contraction preserves the increasing chains. -/
theorem contraction_mem_inc (hρ : Monotone ρ) (hρle : ∀ p : P, ρ p ≤ p)
    (hρd : ∀ p : P, ρ p ≤ d) {x : Ch P} (hx : x ∈ Inc P) : contraction ρ d x ∈ Inc P := by
  have h1 := prism_mem_inc hρ monotone_id hρle hx
  have h2 :=
    prism_mem_inc hρ monotone_const hρd hx
  have h3 := cone_const_mem_inc d x
  exact AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ h1 h2) h3

/-- **Acyclicity of the order complex**: if `ρ` is monotone with `ρ ≤ id` and `ρ ≤ c_d`, then
every increasing cycle — in every degree, including the augmentation degree — is the boundary of
an increasing chain. -/
theorem exists_bdry_eq_of_cycle (hρ : Monotone ρ) (hρle : ∀ p : P, ρ p ≤ p)
    (hρd : ∀ p : P, ρ p ≤ d) {x : Ch P} (hx : x ∈ Inc P) (hcyc : bdry x = 0) :
    ∃ y ∈ Inc P, bdry y = x := by
  refine ⟨contraction ρ d x, contraction_mem_inc ρ d hρ hρle hρd hx, ?_⟩
  have := bdry_contraction_add_contraction_bdry ρ d x
  simp_all

end

/-! ### Chains supported on a subposet, and the chain-level gluing (Mayer–Vietoris) step -/
/-! ### The support criterion -/

variable {X : Type u} in
/-- **Membership in the subgroup generated by a set of basis elements, read off the support.** -/
theorem mem_closure_image_of_iff S (x : FreeAbelianGroup X) :
    x ∈ AddSubgroup.closure (FreeAbelianGroup.of '' S) ↔ ∀ y ∈ x.support, y ∈ S := by
  constructor
  · intro hx
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · rintro z ⟨l, hl, rfl⟩
      intro y hy
      rw [support_of, Finset.mem_singleton] at hy
      exact hy ▸ hl
    · simp
    · intro u v _ _ hu hv y hy
      rcases Finset.mem_union.1 (support_add u v hy) with h | h
      exacts [hu y h, hv y h]
    · intro u _ hu y hy
      rw [support_neg] at hy
      exact hu y hy
  · intro h
    have key : ∀ f : X →₀ ℤ, (∀ y ∈ f.support, y ∈ S) →
        (equivFinsupp X).symm f ∈ AddSubgroup.closure (FreeAbelianGroup.of '' S) := by
      intro f
      induction f using Finsupp.induction with
      | zero => intro _; simp
      | @single_add a b f ha hb ih =>
          intro hsup
          have hsupport :=
            Finsupp.support_single_add ha hb
          have haS := hsup a (by rw [hsupport]; exact Finset.mem_cons_self _ _)
          have hfS : ∀ y ∈ f.support, y ∈ S := fun y hy => hsup y (by rw [hsupport]; exact Finset.mem_cons_of_mem hy)
          have hsingle : (equivFinsupp X).symm (Finsupp.single a b) = b • FreeAbelianGroup.of a := by
            apply (equivFinsupp X).injective
            simp [equivFinsupp]
          rw [map_add, hsingle]
          refine AddSubgroup.add_mem _ ?_ (ih hfS)
          exact AddSubgroup.zsmul_mem _
            (AddSubgroup.subset_closure (Set.mem_image_of_mem _ haS)) b
    have hx : x = (equivFinsupp X).symm ((equivFinsupp X) x) := by simp
    rw [hx]
    exact key _ h

section
variable {P Q : Type u} [Preorder P]

/-! ### Chains supported on a subposet -/

/-- The admissible increasing lists with all vertices in `A`. -/
def IncLists (A : P → Prop) :=
  {l : List P | List.IsChain (· ≤ ·) l ∧ ∀ a ∈ l, A a}

/-- **The chains supported on the subposet `A`**: the subgroup `C_*(A)` of `ℤ[List P]` generated
by the increasing lists whose vertices all satisfy `A`. -/
def IncOn (A : P → Prop) :=
  AddSubgroup.closure (FreeAbelianGroup.of '' IncLists A)

/-- **The support criterion for `C_*(A)`.** -/
theorem mem_incOn_iff {A : P → Prop} x :
    x ∈ IncOn A ↔ ∀ l ∈ x.support, List.IsChain (· ≤ ·) l ∧ ∀ a ∈ l, A a :=
  mem_closure_image_of_iff _ x

theorem of_mem_incOn {A : P → Prop} {l : List P} (hl : List.IsChain (· ≤ ·) l)
    (hA : ∀ a ∈ l, A a) : FreeAbelianGroup.of l ∈ IncOn A :=
  AddSubgroup.subset_closure ⟨l, ⟨hl, hA⟩, rfl⟩

/-- The support criterion for the full complex of increasing chains. -/
theorem mem_inc_iff x :
    x ∈ Inc P ↔ ∀ l ∈ x.support, List.IsChain (· ≤ ·) l := by
  have hset : {x : Ch P | ∃ l : List P, List.IsChain (· ≤ ·) l ∧ x = FreeAbelianGroup.of l} =
      FreeAbelianGroup.of '' {l : List P | List.IsChain (· ≤ ·) l} := by
    grind
  rw [Inc, hset]
  exact mem_closure_image_of_iff _ x

theorem incOn_le_inc A : IncOn A ≤ Inc P := by
  intro x hx
  rw [mem_inc_iff]
  intro l hl
  exact ((mem_incOn_iff x).1 hx l hl).1

theorem incOn_mono {A B : P → Prop} (h : ∀ p, A p → B p) : IncOn A ≤ IncOn B := by
  intro x hx
  grind [mem_incOn_iff]

theorem incOn_congr {A B : P → Prop} (h : ∀ p, A p ↔ B p) : IncOn A = IncOn B :=
  le_antisymm (incOn_mono fun p hp => (h p).1 hp) (incOn_mono fun p hp => (h p).2 hp)

/-- **`C_*(A) ∩ C_*(B) = C_*(A ∩ B)`.** -/
theorem incOn_inf (A B : P → Prop) :
    IncOn A ⊓ IncOn B = IncOn fun p => A p ∧ B p := by
  ext x
  grind [AddSubgroup.mem_inf, mem_incOn_iff]

/-! ### The boundary preserves `C_*(A)` -/

theorem consList_bdryOn_mem_incOn A :
    ∀ (l pre : List P), List.IsChain (· ≤ ·) (pre ++ l) → (∀ a ∈ pre ++ l, A a) →
      consList pre (bdryOn l) ∈ IncOn A := by
  intro l
  induction l with
  | nil => intro pre _ _; simp
  | cons a t ih =>
      intro pre hchain hall
      rw [bdryOn_cons, map_sub, consList_of, consList_consMap]
      refine AddSubgroup.sub_mem _ ?_ ?_
      · refine of_mem_incOn (isChain_append_of_isChain_append_cons hchain) ?_
        intro b hb
        rcases List.mem_append.1 hb with h | h
        · exact hall b (List.mem_append.2 (Or.inl h))
        · exact hall b (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))
      · refine ih (pre ++ [a]) (by simpa using hchain) ?_
        intro b hb
        simp only [List.append_assoc, List.cons_append, List.nil_append] at hb
        exact hall b (by simpa using hb)

theorem bdryOn_mem_incOn {A : P → Prop} {l : List P} (hl : List.IsChain (· ≤ ·) l)
    (hA : ∀ a ∈ l, A a) : bdryOn l ∈ IncOn A := by
  have := consList_bdryOn_mem_incOn A l [] (by assumption) (by assumption)
  simpa using this

/-- The boundary preserves the chains supported on a subposet. -/
theorem bdry_mem_incOn {A : P → Prop} {x : Ch P} (hx : x ∈ IncOn A) : bdry x ∈ IncOn A := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, ⟨hl, hA⟩, rfl⟩
    simpa using bdryOn_mem_incOn hl hA
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp

/-! ### Unmixedness and the splitting of chains of a union -/

/-- Every increasing list with vertices in the union lies entirely in one of the two pieces.
This is where "unmixedness" of the covering is used: any two vertices of an increasing list are
comparable, so a vertex outside `A` forces every vertex into `B`. -/
theorem forall_mem_or_of_unmixed {A B U : P → Prop}
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    {l : List P} (hl : List.IsChain (· ≤ ·) l) (hlU : ∀ a ∈ l, U a) :
    (∀ a ∈ l, A a) ∨ (∀ a ∈ l, B a) := by
  by_cases hA : ∀ a ∈ l, A a
  · exact Or.inl hA
  · refine Or.inr ?_
    push Not at hA
    obtain ⟨c₀, hc₀l, hc₀⟩ := hA
    have hpair : ∀ x ∈ l, ∀ y ∈ l, x ≤ y ∨ y ≤ x := by
      have hpw : l.Pairwise fun x y : P => x ≤ y ∨ y ≤ x :=
        (List.IsChain.pairwise hl).imp fun h => Or.inl h
      intro x hx y hy
      by_cases hxy : x = y
      · simp_all
      · letI : Std.Symm fun x y : P => x ≤ y ∨ y ≤ x := ⟨fun _ _ h => h.symm⟩
        exact hpw.forall hx hy hxy
    grind

/-- **Splitting a chain of the union.**  The decomposition is defined on the basis: a list goes
into `a` if all its vertices lie in `A`, and into `b` otherwise. -/
theorem exists_split_of_unmixed {A B U : P → Prop}
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    {z : Ch P} (hz : z ∈ IncOn U) :
    ∃ a ∈ IncOn A, ∃ b ∈ IncOn B, z = a + b := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
  · rintro y ⟨l, ⟨hl, hlU⟩, rfl⟩
    rcases forall_mem_or_of_unmixed hmix hl hlU with h | h
    · exact ⟨FreeAbelianGroup.of l, of_mem_incOn hl h, 0, AddSubgroup.zero_mem _, by simp⟩
    · exact ⟨0, AddSubgroup.zero_mem _, FreeAbelianGroup.of l, of_mem_incOn hl h, by simp⟩
  · exact ⟨0, AddSubgroup.zero_mem _, 0, AddSubgroup.zero_mem _, by simp⟩
  · rintro y z _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
    exact ⟨a + a', AddSubgroup.add_mem _ ha ha', b + b', AddSubgroup.add_mem _ hb hb', by abel⟩
  · rintro y _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, AddSubgroup.neg_mem _ ha, -b, AddSubgroup.neg_mem _ hb, by abel⟩

/-! ### The gluing computation -/

/-- Acyclicity of the part of the complex supported on `A`: every cycle supported on `A` is the
boundary of a chain supported on `A`. -/
def AcyclicIn (A : P → Prop) :=
  ∀ x ∈ IncOn A, bdry x = 0 → ∃ y ∈ IncOn A, bdry y = x

theorem acyclicIn_congr {A B : P → Prop} (h : ∀ p, A p ↔ B p) (hA : AcyclicIn A) :
    AcyclicIn B := by
  have hAB := incOn_congr h
  intro x hx hcyc
  obtain ⟨y, hy, hdy⟩ := hA x (by simp_all) hcyc
  exact ⟨y, by simp_all, hdy⟩

/-- **The chain-level gluing step.**  If the two pieces and their intersection have vanishing
homology (in all degrees, in the augmented complex), so does their union. -/
theorem acyclicIn_union_of_unmixed {A B U : P → Prop}
    (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : AcyclicIn A) (hB : AcyclicIn B) (hJ : AcyclicIn fun p => A p ∧ B p) :
    AcyclicIn U := by
  intro z hz hcyc
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_split_of_unmixed hmix hz
  -- `t = ∂a = -∂b` is a cycle supported on the intersection
  have hda := bdry_mem_incOn ha
  have hdb := bdry_mem_incOn hb
  have hsum : bdry a + bdry b = 0 := by rw [← map_add]; exact hcyc
  have hdaB : bdry a ∈ IncOn B := by
    have : bdry a = -bdry b := by linear_combination (norm := abel) hsum
    rw [this]
    exact AddSubgroup.neg_mem _ hdb
  have htJ : bdry a ∈ IncOn fun p => A p ∧ B p := by
    rw [← incOn_inf]
    exact ⟨hda, hdaB⟩
  obtain ⟨u, hu, hdu⟩ := hJ (bdry a) htJ (by simp [bdry_bdry])
  have huA := (incOn_mono fun p hp => hp.1) hu
  have huB := (incOn_mono fun p hp => hp.2) hu
  -- `a - u` and `b + u` are cycles of the two pieces
  obtain ⟨p, hp, hdp⟩ := hA (a - u) (AddSubgroup.sub_mem _ ha huA) (by
    rw [map_sub, hdu, sub_self])
  obtain ⟨q, hq, hdq⟩ := hB (b + u) (AddSubgroup.add_mem _ hb huB) (by
    rw [map_add, hdu]
    linear_combination (norm := abel) hsum)
  refine ⟨p + q, AddSubgroup.add_mem _ ?_ ?_, ?_⟩
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inl hr)) hp
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inr hr)) hq
  · rw [map_add, hdp, hdq]
    abel

variable (A : P → Prop)

/-! ### Transfer between a subposet and the chains supported on it -/

theorem cmap_val_mem_incOn {x : Ch {p : P // A p}} (hx : x ∈ Inc {p : P // A p}) :
    cmap Subtype.val x ∈ IncOn A := by
  refine AddSubgroup.closure_induction
    ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [cmap_of]
    refine of_mem_incOn ?_ ?_
    · exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hl
    · simp_all
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp

theorem exists_preimage_of_mem_incOn {x : Ch P} (hx : x ∈ IncOn A) :
    ∃ x' ∈ Inc {p : P // A p}, cmap Subtype.val x' = x := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, ⟨hl, hA⟩, rfl⟩
    refine ⟨FreeAbelianGroup.of (l.attachWith A hA), of_mem_inc ?_, ?_⟩
    · have hmap : (l.attachWith A hA).map Subtype.val = l := by
        simp
      have : List.IsChain (· ≤ ·) ((l.attachWith A hA).map Subtype.val) := by
        rw [hmap]; exact hl
      exact List.isChain_of_isChain_map (f := (Subtype.val : {p // A p} → P))
        (fun _ _ h => h) this
    · rw [cmap_of]
      simp
  · exact ⟨0, AddSubgroup.zero_mem _, by simp⟩
  · rintro y z _ _ ⟨y', hy', rfl⟩ ⟨z', hz', rfl⟩
    exact ⟨y' + z', AddSubgroup.add_mem _ hy' hz', by simp⟩
  · rintro y _ ⟨y', hy', rfl⟩
    exact ⟨-y', AddSubgroup.neg_mem _ hy', by simp⟩

omit [Preorder P] in
/-- The pushforward along the inclusion of a nonempty subposet is injective: it has the
retraction induced by any retraction of the inclusion of types. -/
theorem cmap_val_injective (hne : ∃ p : P, A p) :
    Function.Injective (cmap (Subtype.val : {p : P // A p} → P)) := by
  obtain ⟨p₀, hp₀⟩ := hne
  set r : P → {p : P // A p} := fun p => if h : A p then ⟨p, h⟩ else ⟨p₀, hp₀⟩ with hr
  have hcomp : ∀ q : {p : P // A p}, r q.1 = q := by
    simp_all
  intro x y hxy
  have h : ∀ z : Ch {p : P // A p}, cmap r (cmap Subtype.val z) = z := by
    intro z
    refine ext_apply (F := (cmap r).comp (cmap (Subtype.val : {p : P // A p} → P)))
      (G := AddMonoidHom.id _) ?_ z
    intro l
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, cmap_of, List.map_map,
      AddMonoidHom.id_apply]
    congr 1
    ext <;> grind
  grind

/-- **Transfer of acyclicity from the subposet to the chains supported on it.** -/
theorem acyclicIn_of_subtype (hne : ∃ p : P, A p)
    (hsub : ∀ x ∈ Inc {p : P // A p}, bdry x = 0 →
      ∃ y ∈ Inc {p : P // A p}, bdry y = x) :
    AcyclicIn A := by
  intro x hx hcyc
  obtain ⟨x', hx', rfl⟩ := exists_preimage_of_mem_incOn A hx
  have hcyc' : bdry x' = 0 := by
    refine cmap_val_injective A hne ?_
    rw [cmap_bdry, hcyc, map_zero]
  obtain ⟨y', hy', hdy'⟩ := hsub x' hx' hcyc'
  exact ⟨cmap Subtype.val y', cmap_val_mem_incOn A hy', by rw [← cmap_bdry, hdy']⟩

end

variable {P : Type u}

/-! Degree projections for the full augmented order-nerve chain complex. -/

/-- Retain precisely the basis lists of length `n`. The augmentation has length zero. -/
def lengthProjection (n : ℕ) : Ch P →+ Ch P := lift (fun l => if l.length = n then of l else 0)

@[simp] theorem lengthProjection_of n (l : List P) :
    lengthProjection n (of l) = if l.length = n then of l else 0 := by
  simp [lengthProjection]

theorem lengthProjection_consMap_succ n a (c : Ch P) :
    lengthProjection (n + 1) (consMap a c) = consMap a (lengthProjection n c) := by
  apply ext_apply (F := (lengthProjection (n + 1)).comp (consMap a))
    (G := (consMap a).comp (lengthProjection n))
  intro l
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, consMap_of, lengthProjection_of,
    List.length_cons, Nat.add_right_cancel_iff]
  split_ifs <;> simp

theorem lengthProjection_consMap_zero (a : P) c :
    lengthProjection 0 (consMap a c) = 0 := by
  apply ext_apply (F := (lengthProjection 0).comp (consMap a)) (G := 0)
  intro l
  simp

/-- Every face in the boundary of a list has length one less than that list. -/
theorem lengthProjection_bdryOn n (l : List P) :
    lengthProjection n (bdryOn l) = if l.length = n + 1 then bdryOn l else 0 := by
  induction l generalizing n with
  | nil => simp [bdryOn]
  | cons a l ih =>
    cases n with
    | zero =>
      simp_all [bdryOn_cons, lengthProjection_of, lengthProjection_consMap_zero, bdryOn]
    | succ n =>
      rw [bdryOn_cons, map_sub, lengthProjection_of, lengthProjection_consMap_succ, ih]
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      split_ifs <;> simp

/-- Degree projection commutes with boundary, with the required degree shift. -/
theorem lengthProjection_bdry (n : ℕ) (c : Ch P) :
    lengthProjection n (bdry c) = bdry (lengthProjection (n + 1) c) := by
  apply ext_apply (F := (lengthProjection n).comp bdry)
    (G := bdry.comp (lengthProjection (n + 1)))
  intro l
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, bdry_of,
    lengthProjection_bdryOn, lengthProjection_of]
  split_ifs <;> simp

@[simp] theorem lengthProjection_idempotent (n : ℕ) (c : Ch P) :
    lengthProjection n (lengthProjection n c) = lengthProjection n c := by
  apply ext_apply (F := (lengthProjection n).comp (lengthProjection n))
    (G := lengthProjection n)
  intro l
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, lengthProjection_of]
  split_ifs with h <;> simp [h]

variable [Preorder P]

/-- Projecting a chain to one degree preserves its support in a subposet. -/
theorem lengthProjection_mem_incOn n {A : P → Prop} {c : Ch P}
    (hc : c ∈ IncOn A) : lengthProjection n c ∈ IncOn A := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [lengthProjection_of]
    split_ifs
    · exact of_mem_incOn hl.1 hl.2
    · exact AddSubgroup.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa using AddSubgroup.add_mem _ hx hy
  | neg x _ hx => simpa

theorem lengthProjection_mem_inc n {c : Ch P} (hc : c ∈ Inc P) :
    lengthProjection n c ∈ Inc P := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [lengthProjection_of]
    split_ifs
    · exact of_mem_inc hl
    · exact AddSubgroup.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa using AddSubgroup.add_mem _ hx hy
  | neg x _ hx => simpa

end

section
variable {P : Type u} [Preorder P]

section
variable {Q : Type u} [Preorder Q]

/-! ### Relative chain gluing: pieces that are acyclic only relative to a fixed subcomplex -/
/-! ### Pushforward along a monotone map -/

omit [Preorder P] [Preorder Q] in
theorem cmap_comp (f : P → Q) {R : Type u} (g : Q → R) (x : Ch P) :
    cmap g (cmap f x) = cmap (g ∘ f) x := by
  refine ext_apply (F := (cmap g).comp (cmap f)) (G := cmap (g ∘ f)) ?_ x
  simp

/-- The image of an increasing chain under a monotone map all of whose values satisfy `B` is
supported on `B`. -/
theorem cmap_mem_incOn_of_maps {f : P → Q} (hf : Monotone f) {B : Q → Prop}
    (hB : ∀ p : P, B (f p)) {x : Ch P} (hx : x ∈ Inc P) : cmap f x ∈ IncOn B := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨l, hl, rfl⟩
    rw [cmap_of]
    refine of_mem_incOn (List.isChain_map_of_isChain f (fun _ _ h => hf h) hl) ?_
    simp_all
  · simp
  · intro y z _ _ hy hz
    simpa using AddSubgroup.add_mem _ hy hz
  · simp

/-- Pushforward along a monotone map of (possibly different) posets preserves increasing
chains. -/
theorem cmap_mem_inc_of_monotone {f : P → Q} (hf : Monotone f) {x : Ch P} (hx : x ∈ Inc P) :
    cmap f x ∈ Inc Q :=
  incOn_le_inc _
    (cmap_mem_incOn_of_maps (B := fun _ : Q => True) hf (fun _ => trivial) hx)

/-- Acyclicity is transported along an order isomorphism of posets. -/
theorem exists_bdry_eq_of_cycle_of_orderIso (e : P ≃o Q)
    (h : ∀ x ∈ Inc Q, bdry x = 0 → ∃ y ∈ Inc Q, bdry y = x) :
    ∀ x ∈ Inc P, bdry x = 0 → ∃ y ∈ Inc P, bdry y = x := by
  intro x hx hcyc
  have hx' := cmap_mem_inc_of_monotone e.monotone hx
  have hcyc' : bdry (cmap e x) = 0 := by rw [← cmap_bdry, hcyc, map_zero]
  obtain ⟨y, hy, hdy⟩ := h _ hx' hcyc'
  refine ⟨cmap e.symm y,
    cmap_mem_inc_of_monotone e.symm.monotone hy, ?_⟩
  rw [← cmap_bdry, hdy, cmap_comp]
  have hcomp : (e.symm ∘ e) = id := by
    funext p
    simp
  rw [hcomp, cmap_id]

/-! ### Relative acyclicity -/

/-- **Acyclicity of `U` relative to `B`**: every increasing cycle supported on `U` differs, by
the boundary of an increasing chain supported on `U`, from an increasing cycle supported on
`B`. -/
def AcyclicRelIn (U B : P → Prop) :=
  ∀ z ∈ IncOn U, bdry z = 0 →
    ∃ c ∈ IncOn B, ∃ y ∈ IncOn U, bdry c = 0 ∧ z = c + bdry y

/-- An acyclic piece is relatively acyclic over any subcomplex. -/
theorem acyclicRelIn_of_acyclicIn {U B : P → Prop} (hU : AcyclicIn U) : AcyclicRelIn U B := by
  intro z hz hcyc
  obtain ⟨y, hy, hdy⟩ := hU z hz hcyc
  exact ⟨0, AddSubgroup.zero_mem _, y, hy, by simp, by simp_all⟩

/-- **A piece that retracts onto part of `Base`, below the identity, is acyclic relative to
`Base`.**  This is the prism homotopy between the identity and the retraction: every cycle of
the piece is its own image under the retraction plus a boundary, and that image is a cycle
supported on `Base`.  It is exactly the situation of a modified chamber, which retracts onto its
copy of the base poset. -/
theorem acyclicRelIn_of_retraction {U Base : P → Prop} (hne : ∃ p : P, U p)
    (ρ : {p : P // U p} → {p : P // U p}) (hmono : Monotone ρ) (hρle : ∀ q, ρ q ≤ q)
    (hbase : ∀ q, Base (ρ q).1) :
    AcyclicRelIn U Base := by
  intro z hz hcyc
  obtain ⟨z', hz', rfl⟩ := exists_preimage_of_mem_incOn U hz
  have hcyc' : bdry z' = 0 := by
    refine cmap_val_injective U hne ?_
    rw [cmap_bdry, hcyc, map_zero]
  have hid :=
    bdry_prism_add_prism_bdry ρ id z'
  rw [hcyc', map_zero, add_zero, cmap_id] at hid
  have hyInc :=
    prism_mem_inc hmono monotone_id hρle hz'
  have hcInc := cmap_mem_inc hmono hz'
  refine ⟨cmap Subtype.val (cmap ρ z'), ?_, cmap Subtype.val (prism ρ id z'),
    cmap_val_mem_incOn U hyInc, ?_, ?_⟩
  · rw [cmap_comp]
    exact cmap_mem_incOn_of_maps
      (f := (Subtype.val : {p : P // U p} → P) ∘ ρ) (fun _ _ h => hmono h)
      (fun q => hbase q) hz'
  · rw [← cmap_bdry, ← cmap_bdry, hcyc', map_zero, map_zero]
  · have h : z' = cmap ρ z' + bdry (prism ρ id z') := by
      rw [hid]
      abel
    rw [← cmap_bdry]
    rw [← map_add, ← h]

end

/-! Relative generation in a specified degree needs intersection fillings only
one degree lower, and does not require augmented acyclicity of disconnected pieces. -/

/-- All homogeneous increasing cycles of list length `n` supported on `U` bound. -/
def FillsDegreeIn (U : P → Prop) n :=
  ∀ z ∈ IncOn U, lengthProjection n z = z → bdry z = 0 →
    ∃ y ∈ IncOn U, bdry y = z

/-- Homogeneous cycles of list length `n` are generated by cycles on `Base`,
modulo genuine full-nerve boundaries supported on `U`. -/
def GeneratesDegreeIn (U Base : P → Prop) n :=
  ∀ z ∈ IncOn U, lengthProjection n z = z → bdry z = 0 →
    ∃ c ∈ IncOn Base, ∃ y ∈ IncOn U, bdry c = 0 ∧ z = c + bdry y

theorem generatesDegreeIn_of_acyclicRelIn {U Base : P → Prop} {n : ℕ}
    (h : AcyclicRelIn U Base) : GeneratesDegreeIn U Base n := fun z hz _ hc => h z hz hc

theorem generatesDegreeIn_of_fillsDegreeIn {U Base : P → Prop} {n : ℕ}
    (h : FillsDegreeIn U n) : GeneratesDegreeIn U Base n := by
  intro z hz hd hc
  obtain ⟨y, hy, hdy⟩ := h z hz hd hc
  exact ⟨0, AddSubgroup.zero_mem _, y, hy, by simp, by simp_all⟩

theorem generatesDegreeIn_union_of_unmixed {A B U Base : P → Prop} {n : ℕ}
    (hU : ∀ p, U p ↔ (A p ∨ B p))
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hA : GeneratesDegreeIn A Base (n + 1))
    (hB : GeneratesDegreeIn B Base (n + 1))
    (hJ : FillsDegreeIn (fun p => A p ∧ B p) n) :
    GeneratesDegreeIn U Base (n + 1) := by
  intro z hz hdeg hcyc
  obtain ⟨a₀, ha₀, b₀, hb₀, hsplit⟩ := exists_split_of_unmixed hmix hz
  let a := lengthProjection (n + 1) a₀
  let b := lengthProjection (n + 1) b₀
  have ha : a ∈ IncOn A := lengthProjection_mem_incOn _ ha₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hb₀
  have had : lengthProjection (n + 1) a = a := lengthProjection_idempotent ..
  have hbd : lengthProjection (n + 1) b = b := lengthProjection_idempotent ..
  have hab : z = a + b := by
    rw [← hdeg, hsplit, map_add]
  have hda := bdry_mem_incOn ha
  have hdb := bdry_mem_incOn hb
  have hsum : bdry a + bdry b = 0 := by rw [← map_add, ← hab]; exact hcyc
  have hdaB : bdry a ∈ IncOn B := by
    have h : bdry a = -bdry b := by linear_combination (norm := abel) hsum
    rw [h]
    exact AddSubgroup.neg_mem _ hdb
  have htJ : bdry a ∈ IncOn fun p => A p ∧ B p := by
    rw [← incOn_inf]
    exact ⟨hda, hdaB⟩
  have hdad : lengthProjection n (bdry a) = bdry a := by
    rw [lengthProjection_bdry, had]
  obtain ⟨u₀, hu₀, hdu₀⟩ := hJ (bdry a) htJ hdad (by simp [bdry_bdry])
  let t := lengthProjection (n + 1) u₀
  have ht : t ∈ IncOn fun p => A p ∧ B p := lengthProjection_mem_incOn _ hu₀
  have htd : lengthProjection (n + 1) t = t := lengthProjection_idempotent ..
  have hdt : bdry t = bdry a := by
    dsimp only [t]
    rw [← lengthProjection_bdry, hdu₀, hdad]
  have htA := incOn_mono (fun _ h => h.1) ht
  have htB := incOn_mono (fun _ h => h.2) ht
  obtain ⟨c₁, hc₁, y₁, hy₁, hdc₁, he₁⟩ := hA (a - t)
    (AddSubgroup.sub_mem _ ha htA) (by rw [map_sub, had, htd])
    (by rw [map_sub, hdt, sub_self])
  obtain ⟨c₂, hc₂, y₂, hy₂, hdc₂, he₂⟩ := hB (b + t)
    (AddSubgroup.add_mem _ hb htB) (by rw [map_add, hbd, htd]) (by
      rw [map_add, hdt]
      linear_combination (norm := abel) hsum)
  refine ⟨c₁ + c₂, AddSubgroup.add_mem _ hc₁ hc₂, y₁ + y₂,
    AddSubgroup.add_mem _ ?_ ?_, ?_, ?_⟩
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inl hr)) hy₁
  · exact incOn_mono (fun r hr => (hU r).2 (Or.inr hr)) hy₂
  · rw [map_add, hdc₁, hdc₂, add_zero]
  · have h : (a - t) + (b + t) = a + b := by abel
    rw [he₁, he₂] at h
    rw [hab, ← h, map_add]
    abel

end

section
variable {P Q : Type u}

/-! Homogeneous positive-degree fillings transfer from an actual induced subposet. -/

theorem lengthProjection_cmap (f : P → Q) n c :
    lengthProjection n (cmap f c) = cmap f (lengthProjection n c) := by
  refine ext_apply
    (F := (lengthProjection n).comp (cmap f))
    (G := (cmap f).comp (lengthProjection n)) ?_ c
  intro l
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, cmap_of, lengthProjection_of,
    List.length_map]
  split_ifs <;> simp

variable [Preorder P]

theorem fillsDegreeIn_of_subtype {A : P → Prop} {n : ℕ} (hne : ∃ p, A p)
    (hfill : ∀ c ∈ Inc {p : P // A p}, lengthProjection n c = c → bdry c = 0 →
      ∃ y ∈ Inc {p : P // A p}, bdry y = c) : FillsDegreeIn A n := by
  intro c hc hd hcyc
  obtain ⟨c', hc', he⟩ := exists_preimage_of_mem_incOn A hc
  have hd' : lengthProjection n c' = c' := by
    apply cmap_val_injective A hne
    rw [← lengthProjection_cmap, he, hd]
  have hcyc' : bdry c' = 0 := by
    apply cmap_val_injective A hne
    rw [cmap_bdry, he, hcyc, map_zero]
  obtain ⟨y, hy, hdy⟩ := hfill c' hc' hd' hcyc'
  exact ⟨cmap Subtype.val y, cmap_val_mem_incOn A hy, by rw [← cmap_bdry, hdy, he]⟩

theorem fillsDegreeIn_congr {A B : P → Prop} {n : ℕ}
    (he : ∀ p, A p ↔ B p) (h : FillsDegreeIn A n) : FillsDegreeIn B n := by
  rw [show B = A from funext fun p => propext (he p).symm]
  exact h

theorem generatesDegreeIn_congr {A B Base : P → Prop} {n : ℕ}
    (he : ∀ p, A p ↔ B p) (h : GeneratesDegreeIn A Base n) :
    GeneratesDegreeIn B Base n := by
  rw [show B = A from funext fun p => propext (he p).symm]
  exact h

end

section
variable {P : Type u}

section
variable [Preorder P]

/-! Reflection of actual fillings under deletion of an acyclic attaching piece. -/

/-- A homogeneous chain in `B` that bounds in `U` already bounds in `B`. -/
def ReflectsBoundsIn (U B : P → Prop) n :=
  ∀ c ∈ IncOn B, lengthProjection n c = c →
    (∃ y ∈ IncOn U, bdry y = c) → ∃ y ∈ IncOn B, bdry y = c

/-- The injectivity half of the chain gluing argument. Only intersection cycles
in the degree of the chain being filled need to bound. -/
theorem reflectsBoundsIn_union_of_unmixed {A B U : P → Prop} {n : ℕ}
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hJ : FillsDegreeIn (fun p => A p ∧ B p) n) : ReflectsBoundsIn U A n := by
  intro c hc hd hbound
  obtain ⟨y, hy, hdy⟩ := hbound
  obtain ⟨a₀, ha₀, b₀, hb₀, hsplit⟩ := exists_split_of_unmixed hmix hy
  let a := lengthProjection (n + 1) a₀
  let b := lengthProjection (n + 1) b₀
  have ha : a ∈ IncOn A := lengthProjection_mem_incOn _ ha₀
  have hb : b ∈ IncOn B := lengthProjection_mem_incOn _ hb₀
  have hsum : bdry a + bdry b = c := by
    rw [← map_add, ← map_add, ← hsplit, ← lengthProjection_bdry, hdy, hd]
  have hdbA : bdry b ∈ IncOn A := by
    have he : bdry b = c - bdry a := by rw [← hsum]; abel
    rw [he]
    exact AddSubgroup.sub_mem _ hc (bdry_mem_incOn ha)
  have hdbJ : bdry b ∈ IncOn fun p => A p ∧ B p := by
    rw [← incOn_inf]
    exact ⟨hdbA, bdry_mem_incOn hb⟩
  have hdbd : lengthProjection n (bdry b) = bdry b := by
    rw [lengthProjection_bdry]
    exact congrArg bdry (lengthProjection_idempotent ..)
  obtain ⟨z, hz, hdz⟩ := hJ (bdry b) hdbJ hdbd (by simp [bdry_bdry])
  refine ⟨a + z, AddSubgroup.add_mem _ ha (incOn_mono (fun _ h => h.1) hz), ?_⟩
  rw [map_add, hdz, hsum]

theorem reflectsBoundsIn_trans {U B C : P → Prop} {n : ℕ}
    (hCB : ∀ p, C p → B p) (hUB : ReflectsBoundsIn U B n)
    (hBC : ReflectsBoundsIn B C n) : ReflectsBoundsIn U C n := fun c hc hd hbound => hBC c hc hd (hUB c (incOn_mono hCB hc) hd hbound)

end

section
variable [PartialOrder P] {C T : P → Prop} (hTC : ∀ p, T p → C p)
  (hmax : ∀ p, T p → ∀ x, C x → p ≤ x → x = p) {n : ℕ}
  (hlink₁ : ∀ v, T v → FillsDegreeIn (fun p => C p ∧ p < v) n)
  (hlink₂ : ∀ v, T v → FillsDegreeIn (fun p => C p ∧ p < v) (n + 1))

/-! Simultaneous deletion of an arbitrary family of maximal cells uses only finite supports. -/

include hTC hmax hlink₁ hlink₂ in
theorem maximalFamily_finite (S : Finset P) (hS : ∀ v ∈ S, T v) :
    GeneratesDegreeIn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S)
      (fun p => C p ∧ ¬ T p) (n + 1) ∧
    ReflectsBoundsIn (fun p => (C p ∧ ¬ T p) ∨ p ∈ S)
      (fun p => C p ∧ ¬ T p) (n + 1) := by
  induction S using Finset.induction_on with
  | empty =>
      constructor
      · intro c hc _ hd
        have hb : c ∈ IncOn fun p => C p ∧ ¬ T p := by simpa using hc
        exact ⟨c, hb, 0, AddSubgroup.zero_mem _, hd, by simp⟩
      · intro c _ _ hb
        simpa using hb
  | @insert v S hvS ih =>
      have hvT := hS v (Finset.mem_insert_self ..)
      have hvC := hTC v hvT
      have hS' := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hprev := ih hS'
      let Prev := fun p => (C p ∧ ¬ T p) ∨ p ∈ S
      let U := fun p => (C p ∧ ¬ T p) ∨ p ∈ insert v S
      let D := fun p => C p ∧ p ≤ v
      have hUC p (hp : U p) : C p := by
        rcases hp with hp | hp
        · exact hp.1
        · exact hTC p (hS p hp)
      have hprev_of_ne p (hp : U p) (hne : p ≠ v) : Prev p := by
        rcases hp with hp | hp
        · exact Or.inl hp
        · exact Or.inr ((Finset.mem_insert.mp hp).resolve_left hne)
      have hbelow p (hpC : C p) (hpv : p < v) : ¬ T p := fun hpT => hpv.ne (hmax p hpT v hvC hpv.le).symm
      have hinter p : (Prev p ∧ D p) ↔ C p ∧ p < v := by
        constructor
        · rintro ⟨hp, hpC, hpv⟩
          refine ⟨hpC, lt_of_le_of_ne hpv ?_⟩
          intro he
          subst p
          exact hp.elim (fun h => h.2 hvT) hvS
        · rintro ⟨hpC, hpv⟩
          exact ⟨Or.inl ⟨hpC, hbelow p hpC hpv⟩, hpC, hpv.le⟩
      have hunion p : U p ↔ Prev p ∨ D p := by
        constructor
        · intro hp
          by_cases he : p = v
          · exact Or.inr ⟨he ▸ hvC, he.le⟩
          · exact Or.inl (hprev_of_ne p hp he)
        · rintro (hp | hp)
          · exact hp.elim Or.inl fun h => Or.inr (Finset.mem_insert_of_mem h)
          · by_cases he : p = v
            · exact Or.inr (Finset.mem_insert.mpr (Or.inl he))
            · exact Or.inl ⟨hp.1, hbelow p hp.1 (lt_of_le_of_ne hp.2 he)⟩
      have hmix : ∀ p r : P, p ≤ r → U p → U r →
          (Prev p ∧ Prev r) ∨ (D p ∧ D r) := by
        intro p r hpr hp hr
        by_cases he : r = v
        · exact Or.inr ⟨⟨hUC p hp, he ▸ hpr⟩, hUC r hr, he.le⟩
        · refine Or.inl ⟨hprev_of_ne p hp ?_, hprev_of_ne r hr he⟩
          intro hpv
          exact he (hmax v hvT r (hUC r hr) (hpv ▸ hpr))
      have hcone : AcyclicIn D := by
        let b : {p : P // D p} := ⟨v, hvC, le_refl _⟩
        apply acyclicIn_of_subtype D ⟨v, hvC, le_refl _⟩
        intro c hc hd
        exact exists_bdry_eq_of_cycle id b monotone_id (fun _ => le_refl _)
          (fun p => p.2.2) hc hd
      constructor
      · exact generatesDegreeIn_union_of_unmixed hunion hmix hprev.1
          (generatesDegreeIn_of_acyclicRelIn (acyclicRelIn_of_acyclicIn hcone))
          (fillsDegreeIn_congr (fun p => (hinter p).symm) (hlink₁ v hvT))
      · exact reflectsBoundsIn_trans (fun _ hp => Or.inl hp)
          (reflectsBoundsIn_union_of_unmixed hmix
            (fillsDegreeIn_congr (fun p => (hinter p).symm) (hlink₂ v hvT))) hprev.2

theorem exists_finite_maximal_support c (hc : c ∈ IncOn C) :
    ∃ S : Finset P, (∀ v ∈ S, T v) ∧ c ∈ IncOn fun p => (C p ∧ ¬ T p) ∨ p ∈ S := by
  let S := (c.support.biUnion fun l => l.toFinset).filter T
  refine ⟨S, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  rw [mem_incOn_iff]
  intro l hl
  obtain ⟨hchain, hsupp⟩ := (mem_incOn_iff c).mp hc l hl
  refine ⟨hchain, ?_⟩
  intro p hp
  by_cases hpT : T p
  · exact Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨l, hl, List.mem_toFinset.mpr hp⟩, hpT⟩)
  · exact Or.inl ⟨hsupp p hp, hpT⟩

include hTC hmax hlink₁ hlink₂ in
/-- Both homology comparisons hold for the whole maximal family. The family,
ambient complex, and cover are not required to be finite. -/
theorem maximalFamily_homology :
    GeneratesDegreeIn C (fun p => C p ∧ ¬ T p) (n + 1) ∧
      ReflectsBoundsIn C (fun p => C p ∧ ¬ T p) (n + 1) := by
  constructor
  · intro c hc hd hcyc
    obtain ⟨S, hS, hcS⟩ := exists_finite_maximal_support c hc
    obtain ⟨d, hdB, y, hy, hdd, he⟩ :=
      (maximalFamily_finite hTC hmax hlink₁ hlink₂ S hS).1 c hcS hd hcyc
    refine ⟨d, hdB, y, incOn_mono ?_ hy, hdd, he⟩
    intro p hp
    exact hp.elim (fun h => h.1) fun h => hTC p (hS p h)
  · intro c hc hd hbound
    obtain ⟨y, hy, hdy⟩ := hbound
    obtain ⟨S, hS, hyS⟩ := exists_finite_maximal_support y hy
    exact (maximalFamily_finite hTC hmax hlink₁ hlink₂ S hS).2 c hc hd ⟨y, hyS, hdy⟩

end

/-! Compose positive-degree generation while retaining finite homogeneous fillings. -/

variable [Preorder P] in
theorem generatesDegreeIn_trans {U B C : P → Prop} {n : ℕ}
    (hBU : ∀ p, B p → U p) (hUB : GeneratesDegreeIn U B (n + 1))
    (hBC : GeneratesDegreeIn B C (n + 1)) : GeneratesDegreeIn U C (n + 1) := by
  intro z hz hd hcyc
  obtain ⟨c, hc, y, hy, hdc, he⟩ := hUB z hz hd hcyc
  let c' := lengthProjection (n + 1) c
  let y' := lengthProjection (n + 2) y
  have hc' : c' ∈ IncOn B := lengthProjection_mem_incOn _ hc
  have hdc' : bdry c' = 0 := by
    rw [← lengthProjection_bdry, hdc, map_zero]
  have he' : z = c' + bdry y' := by
    rw [← hd, he, map_add, lengthProjection_bdry]
  obtain ⟨d, hdC, w, hw, hdd, hec⟩ :=
    hBC c' hc' (lengthProjection_idempotent ..) hdc'
  refine ⟨d, hdC, y' + w, AddSubgroup.add_mem _ (lengthProjection_mem_incOn _ hy)
    (incOn_mono hBU hw), hdd, ?_⟩
  rw [he', hec, map_add]
  abel

end

section
variable {P Q : Type u} [Preorder P]

/-! Both chain comparisons for a genuine monotone upper retraction. -/

theorem cmap_eq_of_eqOn_incOn {B : P → Prop} (f g : P → Q)
    (he : ∀ p, B p → f p = g p) (c : Ch P) (hc : c ∈ IncOn B) : cmap f c = cmap g c := by
  refine AddSubgroup.closure_induction (p := fun z _ => cmap f z = cmap g z)
    ?_ ?_ ?_ ?_ hc
  · rintro z ⟨l, hl, rfl⟩
    rw [cmap_of, cmap_of]
    congr 1
    exact List.map_congr_left (fun p hp => he p (hl.2 p hp))
  · simp
  · simp_all
  · simp

theorem reflectsBoundsIn_of_retraction {U B : P → Prop}
    (hBU : ∀ p, B p → U p) ρ
    (hmono : Monotone ρ) (hbase : ∀ p, B (ρ p).1)
    (hfix : ∀ p : {p : P // U p}, B p.1 → ρ p = p) n :
    ReflectsBoundsIn U B n := by
  let r := fun p => if h : U p then (ρ ⟨p, h⟩).1 else p
  have hr p : r p.1 = (ρ p).1 := by simp [r, p.2]
  have hrfix p (hp : B p) : r p = p := by
    have h := hfix ⟨p, hBU p hp⟩ hp
    simp only [r, dif_pos (hBU p hp)]
    exact congrArg Subtype.val h
  intro c hc _ hbound
  obtain ⟨y, hy, hdy⟩ := hbound
  have hryn : cmap r y ∈ IncOn B := by
    obtain ⟨y', hy', rfl⟩ := exists_preimage_of_mem_incOn U hy
    rw [cmap_comp]
    have he : (r ∘ (Subtype.val : {p : P // U p} → P)) =
        (Subtype.val : {p : P // U p} → P) ∘ ρ := funext hr
    rw [he]
    exact cmap_mem_incOn_of_maps
      (f := (Subtype.val : {p : P // U p} → P) ∘ ρ) (fun _ _ h => hmono h) hbase hy'
  refine ⟨cmap r y, hryn, ?_⟩
  rw [← cmap_bdry, hdy]
  simpa only [cmap_id] using cmap_eq_of_eqOn_incOn r id hrfix c hc

/-- Pushing a cycle up to the retract changes it by a finite prism boundary. -/
theorem acyclicRelIn_of_upper_retraction {U B : P → Prop} (hne : ∃ p : P, U p)
    (ρ : {p : P // U p} → {p : P // U p}) (hmono : Monotone ρ)
    (hle : ∀ p, p ≤ ρ p) (hbase : ∀ p, B (ρ p).1) : AcyclicRelIn U B := by
  intro c hc hcyc
  obtain ⟨c', hc', rfl⟩ := exists_preimage_of_mem_incOn U hc
  have hcyc' : bdry c' = 0 := by
    apply cmap_val_injective U hne
    rw [cmap_bdry, hcyc, map_zero]
  have hp := bdry_prism_add_prism_bdry id ρ c'
  rw [hcyc', map_zero, add_zero, cmap_id] at hp
  have hpi :=
    prism_mem_inc monotone_id hmono hle hc'
  refine ⟨cmap Subtype.val (cmap ρ c'), ?_, -cmap Subtype.val (prism id ρ c'),
    AddSubgroup.neg_mem _ (cmap_val_mem_incOn U hpi), ?_, ?_⟩
  · rw [cmap_comp]
    exact cmap_mem_incOn_of_maps
      (f := (Subtype.val : {p : P // U p} → P) ∘ ρ) (fun _ _ h => hmono h) hbase hc'
  · rw [← cmap_bdry, ← cmap_bdry, hcyc', map_zero, map_zero]
  · rw [map_neg, ← cmap_bdry, hp, map_sub]
    abel

end

/-! Relative chains, whose boundary need only lie in the intersection. -/

variable {P : Type u} [Preorder P] in
/-- Ambient generation and one-degree-lower fillings in the other piece give
actual relative fillings in the first piece. The input is not assumed to be a cycle. -/
theorem relative_filling_intersection_of_ambient {A B U : P → Prop} {n : ℕ}
    (hAU : ∀ p, A p → U p) (hBU : ∀ p, B p → U p)
    (hmix : ∀ a b : P, a ≤ b → U a → U b → (A a ∧ A b) ∨ (B a ∧ B b))
    (hgen : GeneratesDegreeIn U B (n + 1)) (hfill : FillsDegreeIn B n)
    z (hz : z ∈ IncOn A) (hd : lengthProjection (n + 1) z = z)
    (hdz : bdry z ∈ IncOn B) :
    ∃ t ∈ IncOn fun p => A p ∧ B p, lengthProjection (n + 1) t = t ∧
      bdry t = bdry z ∧ ∃ y ∈ IncOn A, lengthProjection (n + 2) y = y ∧
        z = t + bdry y := by
  have hdd : lengthProjection n (bdry z) = bdry z := by
    rw [lengthProjection_bdry, hd]
  obtain ⟨v₀, hv₀, hdv₀⟩ := hfill (bdry z) hdz hdd (bdry_bdry z)
  let v := lengthProjection (n + 1) v₀
  have hv : v ∈ IncOn B := lengthProjection_mem_incOn _ hv₀
  have hvd : lengthProjection (n + 1) v = v := lengthProjection_idempotent ..
  have hdv : bdry v = bdry z := by
    rw [← lengthProjection_bdry, hdv₀, hdd]
  obtain ⟨c, hc, y, hy, _, he⟩ := hgen (z - v)
    (AddSubgroup.sub_mem _ (incOn_mono hAU hz) (incOn_mono hBU hv))
    (by rw [map_sub, hd, hvd]) (by rw [map_sub, hdv, sub_self])
  obtain ⟨a, ha, b, hb, hyab⟩ := exists_split_of_unmixed hmix hy
  let t₀ := z - bdry a
  have htA := AddSubgroup.sub_mem _ hz (bdry_mem_incOn ha)
  have htB : t₀ ∈ IncOn B := by
    have ht : t₀ = v + c + bdry b := by
      rw [hyab, map_add] at he
      dsimp only [t₀]
      linear_combination (norm := abel) he
    rw [ht]
    exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _ hv hc) (bdry_mem_incOn hb)
  have htJ : t₀ ∈ IncOn fun p => A p ∧ B p := by
    rw [← incOn_inf]
    exact ⟨htA, htB⟩
  have hdt : bdry t₀ = bdry z := by simp only [t₀, map_sub, bdry_bdry, sub_zero]
  have he₀ : z = t₀ + bdry a := by dsimp only [t₀]; abel
  refine ⟨lengthProjection (n + 1) t₀, lengthProjection_mem_incOn _ htJ,
    lengthProjection_idempotent .., ?_, lengthProjection (n + 2) a,
    lengthProjection_mem_incOn _ ha, lengthProjection_idempotent .., ?_⟩
  · rw [← lengthProjection_bdry, hdt, hdd]
  · have h := congrArg (lengthProjection (n + 1)) he₀
    rw [hd, map_add, lengthProjection_bdry] at h
    exact h

section
variable {P Q : Type u} [Preorder P] [Preorder Q]

/-! Actual fillings transferred by a lower order homotopy. -/

theorem filling_of_lower_composite r (s : Q → P)
    (hr : Monotone r) (hs : Monotone s) (hle : ∀ p, s (r p) ≤ p) n
    (hfill : ∀ c ∈ Inc Q, lengthProjection n c = c → bdry c = 0 →
      ∃ y ∈ Inc Q, bdry y = c)
    c (hc : c ∈ Inc P) (hd : lengthProjection n c = c)
    (hcyc : bdry c = 0) : ∃ y ∈ Inc P, bdry y = c := by
  obtain ⟨b, hb, hdb⟩ := hfill (cmap r c) (cmap_mem_inc_of_monotone hr hc)
    (by rw [lengthProjection_cmap, hd]) (by rw [← cmap_bdry, hcyc, map_zero])
  have hp := bdry_prism_add_prism_bdry (s ∘ r) id c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s b + prism (s ∘ r) id c,
    AddSubgroup.add_mem _ (cmap_mem_inc_of_monotone hs hb)
      (prism_mem_inc (hs.comp hr) monotone_id hle hc), ?_⟩
  rw [map_add, ← cmap_bdry, hdb, hp, cmap_comp]
  abel

/-! A concrete upper order homotopy reflects fillings along its projection. -/

/-- A filling of the projected cycle pulls back along the section; the prism
corrects it to a filling of the original cycle. -/
theorem boundary_reflection_of_upper_section r s
    (hr : Monotone r) (hs : Monotone s) (hle : ∀ p, p ≤ s (r p))
    c (hc : c ∈ Inc P) (hcyc : bdry c = 0)
    (hbound : ∃ y ∈ Inc Q, bdry y = cmap r c) :
    ∃ y ∈ Inc P, bdry y = c := by
  obtain ⟨y, hy, hdy⟩ := hbound
  have hp := bdry_prism_add_prism_bdry id (s ∘ r) c
  rw [hcyc, map_zero, add_zero, cmap_id] at hp
  refine ⟨cmap s y - prism id (s ∘ r) c,
    AddSubgroup.sub_mem _ (cmap_mem_inc_of_monotone hs hy)
      (prism_mem_inc monotone_id (hs.comp hr) hle hc), ?_⟩
  rw [map_sub, ← cmap_bdry, hdy, cmap_comp, hp]
  abel

end

open FreeAbelianGroup in
/-- The recursive list boundary is the alternating face sum in every degree. -/
theorem bdryOn_ofFn {P : Type*} n (v : Fin (n + 1) → P) :
    bdryOn (List.ofFn v) =
      ∑ i : Fin (n + 1), (-1) ^ i.val •
        of (List.ofFn fun j : Fin n => v (i.succAbove j)) := by
  induction n with
  | zero => simp [List.ofFn_succ, bdryOn]
  | succ n ih =>
    rw [List.ofFn_succ, bdryOn_cons, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
      map_sum, map_zsmul, Fin.val_succ, pow_succ, mul_neg, mul_one]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_smul]
    congr 1
    rw [consMap_of, List.ofFn_succ]
    simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

end FiniteChains.Nerve

namespace FiniteChains.Comb

open CategoryTheory FreeAbelianGroup
open scoped Simplicial
variable {P : Type} [PartialOrder P]

/-- An order-nerve simplex, with all its vertices retained in order. -/
def orderNerveVertexList {n : ℕ} (s : ComposableArrows P n) :=
  List.ofFn s.obj

theorem orderNerveVertexList_chain {n : ℕ} (s : ComposableArrows P n) :
    List.IsChain (· ≤ ·) (orderNerveVertexList s) := by
  rw [orderNerveVertexList, List.isChain_iff_pairwise, List.pairwise_ofFn]
  intro i j hij
  exact s.monotone hij.le

theorem orderNerveVertexList_length {n : ℕ} (s : ComposableArrows P n) :
    (orderNerveVertexList s).length = n + 1 := List.length_ofFn

theorem orderNerveVertexList_injective n :
    Function.Injective (orderNerveVertexList (P := P) (n := n)) := fun s t h => CategoryTheory.Functor.ext (fun i => congrFun (List.ofFn_injective h) i)

/-- Every increasing list of the required length is a genuine Mathlib simplex. -/
def orderNerveOfVertexList n (l : List P)
    (hl : List.IsChain (· ≤ ·) l) (hlen : l.length = n + 1) :=
  (show Monotone fun i : Fin (n + 1) => l[i.val]'(by omega) from by
      intro i j hij
      rcases hij.eq_or_lt with he | he
      · exact le_of_eq (congrArg (fun k : Fin (n + 1) => l[k.val]'(by omega)) he)
      · exact (List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hl))
          i.val j.val (by omega) (by omega) he).functor

theorem orderNerveVertexList_ofVertexList n (l : List P)
    hl hlen :
    orderNerveVertexList (orderNerveOfVertexList n l hl hlen) = l := by
  apply List.ext_getElem
  · simp_all [orderNerveVertexList]
  · intro i hi hj
    simp only [orderNerveVertexList, List.getElem_ofFn]
    rfl

/-- Coefficient-preserving encoding, in arbitrary degree. -/
def orderNerveGradedEncode n :
    (ComposableArrows P n →₀ ℤ) →ₗ[ℤ] Nerve.Ch P :=
  Finsupp.linearCombination ℤ fun s => of (orderNerveVertexList s)

theorem orderNerveGradedEncode_single n (s : ComposableArrows P n) r :
    orderNerveGradedEncode n (Finsupp.single s r) = r • of (orderNerveVertexList s) :=
  Finsupp.linearCombination_single ℤ r s

def orderNerveGradedDecodeList n (l : List P) :
    ComposableArrows P n →₀ ℤ := if h : ∃ s : ComposableArrows P n, orderNerveVertexList s = l
    then Finsupp.single h.choose 1 else 0

def orderNerveGradedDecode n :
    Nerve.Ch P →ₗ[ℤ] (ComposableArrows P n →₀ ℤ) :=
  (lift (orderNerveGradedDecodeList n)).toIntLinearMap

theorem orderNerveGradedDecode_of n (l : List P) :
    orderNerveGradedDecode n (of l) = orderNerveGradedDecodeList n l :=
  lift_apply_of ..

theorem orderNerveGradedDecodeList_vertexList n (s : ComposableArrows P n) :
    orderNerveGradedDecodeList n (orderNerveVertexList s) = Finsupp.single s 1 := by
  have h : ∃ t : ComposableArrows P n, orderNerveVertexList t = orderNerveVertexList s := ⟨s, rfl⟩
  simp [orderNerveGradedDecodeList, dif_pos, orderNerveVertexList_injective n h.choose_spec]

theorem orderNerveGradedDecode_encode n (c : ComposableArrows P n →₀ ℤ) :
    orderNerveGradedDecode n (orderNerveGradedEncode n c) = c := by
  induction c using Finsupp.induction_linear <;> simp_all [orderNerveGradedEncode_single, orderNerveGradedDecode_of, orderNerveGradedDecodeList_vertexList]

theorem orderNerveGradedEncode_injective n :
    Function.Injective (orderNerveGradedEncode (P := P) n) := by
  intro c d h
  simpa only [orderNerveGradedDecode_encode] using congrArg (orderNerveGradedDecode n) h

theorem orderNerveGradedEncode_decode n {c : Nerve.Ch P} (hc : c ∈ Nerve.Inc P) :
    orderNerveGradedEncode n (orderNerveGradedDecode n c) = Nerve.lengthProjection (n + 1) c := by
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [orderNerveGradedDecode_of, Nerve.lengthProjection_of]
    by_cases hlen : l.length = n + 1
    · have he := orderNerveVertexList_ofVertexList n l hl hlen
      rw [if_pos hlen, ← he, orderNerveGradedDecodeList_vertexList,
        orderNerveGradedEncode_single, one_smul]
    · have he : ¬ ∃ s : ComposableArrows P n, orderNerveVertexList s = l := by
        rintro ⟨s, rfl⟩
        exact hlen (orderNerveVertexList_length s)
      rw [if_neg hlen, orderNerveGradedDecodeList, dif_neg he, map_zero]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | neg x _ hx => simp only [map_neg, hx]

end FiniteChains.Comb

namespace FiniteChains.Nerve

/-! A three-leg order contraction supplies actual augmented nerve fillings. -/

variable {P : Type u} [Preorder P] in
theorem exists_bdry_eq_of_cycle_threeLeg r g (d : P)
    (hr : Monotone r) (hg : Monotone g) (hri : ∀ p, r p ≤ p)
    (hrg : ∀ p, r p ≤ g p) (hdg : ∀ p, d ≤ g p)
    c (hc : c ∈ Inc P) (hcyc : bdry c = 0) :
    ∃ y ∈ Inc P, bdry y = c := by
  have h₁ := bdry_prism_add_prism_bdry r id c
  have h₂ := bdry_prism_add_prism_bdry r g c
  have h₃ := bdry_prism_add_prism_bdry (fun _ => d) g c
  rw [hcyc, map_zero, add_zero, cmap_id] at h₁
  rw [hcyc, map_zero, add_zero] at h₂ h₃
  have h₄ : bdry (consMap d (cmap (fun _ => d) c)) = cmap (fun _ => d) c := by
    have he : bdry (consMap d (cmap (fun _ => d) c)) +
        consMap d (cmap (fun _ => d) (bdry c)) = cmap (fun _ => d) c := by
      rw [bdry_consMap, cmap_bdry]
      abel
    simpa only [hcyc, map_zero, add_zero] using he
  refine ⟨prism r id c - prism r g c + prism (fun _ => d) g c +
    consMap d (cmap (fun _ => d) c), ?_, ?_⟩
  · exact AddSubgroup.add_mem _
      (AddSubgroup.add_mem _
        (AddSubgroup.sub_mem _ (prism_mem_inc hr monotone_id hri hc)
          (prism_mem_inc hr hg hrg hc))
        (prism_mem_inc monotone_const hg hdg hc)) (cone_const_mem_inc d c)
  · rw [map_add, map_add, map_sub, h₁, h₂, h₃, h₄]
    abel

end FiniteChains.Nerve
