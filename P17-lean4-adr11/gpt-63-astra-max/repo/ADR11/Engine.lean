module
public import ADR11.Process
public import Mathlib.Data.DFinsupp.BigOperators

/-!
Exact symbolic evaluation on a binary plan. The plan can refine the actual
traces in any way: a missing internal cluster has time zero. A monomial is
just a multiset of clusters (with multiplicity equal to the exponent).
-/
@[expose] public section
noncomputable section
namespace ADR11
open Finset Matrix Real

abbrev Key (L : Type*) := Multiset (Finset L)
abbrev Terms (L : Type*) := Multiset (Key L × ℚ × State L)

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]
  {σ : SpeciesTree X} {s : L → X} {M N : Terms L} {C D : Finset L} {p q : Law L}

def pair (M N : Terms L) : Terms L := M.bind fun a => N.map fun b =>
  (a.1+b.1, a.2.1*b.2.1, a.2.2.1 ∪ b.2.2.1, a.2.2.2 ∪ b.2.2.2)

def grow (C : Finset L) (M : Terms L) : Terms L := M.bind fun a =>
  ((modes #a.2.2.1 a.2.2).filter fun b => C ≠ univ ∨ b.1 = 0).map fun b =>
    (Multiset.replicate b.1 C + a.1, a.2.1*b.2.1, b.2.2)

def SpeciesTree.x (σ : SpeciesTree X) (s : L → X) (A : Finset L) :=
  exp (-σ.time s A)

structure Rep (σ : SpeciesTree X) (s : L → X) (C : Finset L) (M : Terms L) (p : Law L) : Prop where
  ok : ∀ a ∈ M, OK a.2.2 ∧ Bounded C a.2.2.2
  eval : ∀ v, p ⬝ᵥ v = (M.map fun a =>
    (a.2.1 : ℝ) * (a.1.map (σ.x s)).prod * v a.2.2.2).sum

theorem Rep.join (l : Rep σ s C M p) (r : Rep σ s D N q) (d : Disjoint C D) :
    Rep σ s (C ∪ D) (pair M N) (fork p q) := by
  constructor
  · intro t h
    simp [pair,-Prod.exists] at h
    grind [→ l.ok,→ r.ok,OK,Bounded,disjoint_left]
  · intro v
    rw [fork_dot,l.eval]
    simp [r.eval,pair,Multiset.map_bind,Multiset.sum_bind,
      ← Multiset.sum_map_mul_left,mul_comm,mul_left_comm,mul_assoc]

theorem Rep.run (h : Rep σ s C M p) :
    Rep σ s C (grow C M) (p ᵥ* populationKernel (σ.time s) C) := by
  constructor
  · intro t ht
    simp [grow,-Prod.exists] at ht
    grind [→ h.ok,→ OK.support]
  · intro v
    rw [← dotProduct_mulVec,h.eval]
    simp [grow,Multiset.filter_eq_bind,Multiset.map_bind,Multiset.sum_bind,apply_ite]
    congr 1
    refine Multiset.map_congr rfl fun a ha => ?_
    rw [(h.ok _ ha).1.pop,evaluate,← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    by_cases c : C = univ <;> by_cases t : b.1 = 0 <;> simp [c,t,SpeciesTree.x] <;> ring

inductive Plan (L : Type*)
  | tip (i : L)
  | join (l r : Plan L)
  deriving DecidableEq

abbrev internal (A : Finset L) := 2 ≤ #A ∧ A ≠ univ

def SpeciesTree.levels (σ : SpeciesTree X) (s : L → X) :=
  (σ.clusters.image (tr s)).filter internal

namespace Plan

def taxa : Plan L → Finset L
  | tip i => {i}
  | join l r => l.taxa ∪ r.taxa

def nodes : Plan L → Family L
  | tip _ => ∅
  | join l r => insert (l.taxa ∪ r.taxa) (l.nodes ∪ r.nodes)

def run : Plan L → Terms L
  | tip i => grow {i} {(0,1,{{i}},{{i}})}
  | join l r => grow (l.taxa ∪ r.taxa) (pair l.run r.run)

def valid (Z : Family L) : Plan L → Bool
  | tip _ => true
  | join l r => l.valid Z && r.valid Z && decide (
      l.taxa ≠ univ ∧ r.taxa ≠ univ ∧ Disjoint l.taxa r.taxa ∧
      l.taxa.Nonempty ∧ r.taxa.Nonempty ∧
      ∀ A, (internal A → A ∈ Z) → A ⊂ l.taxa ∪ r.taxa → A ⊆ l.taxa ∨ A ⊆ r.taxa)

abbrev check (t : Plan L) := t.taxa = univ ∧ t.valid t.nodes

variable {t : Plan L}

private theorem sound {Z : Family L} (h : σ.levels s ⊆ Z) (w : t.valid Z) :
    ∃ p, Rep σ s t.taxa t.run p ∧ σ.Done s t.taxa p := by
  induction t with
  | tip i =>
    refine ⟨_,Rep.run ?_,σ.advance s (singleton_nonempty i) (σ.tip s i)⟩
    constructor <;> simp [Bounded,taxa,single_dotProduct]
    constructor <;> simp
  | join l r i j =>
    simp [valid] at w
    obtain ⟨⟨u,v⟩,a,b,d,c,f,m⟩ := w
    obtain ⟨p,hp,hc,_⟩ := i u
    obtain ⟨q,hq,hf,_⟩ := j v
    have g := σ.branch s d c f (by grind [SpeciesTree.levels]) (hc a) (hf b)
    exact ⟨_,(hp.join hq d).run,σ.advance s (c.mono subset_union_left) g⟩

end Plan

/-!
Trace weights are lengths extended by zero off the hierarchy. They push
forward by addition, and strictly positive weights detect membership.
`span` adds the two possible orientations of an unrooted split.
-/
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem tr_surj (e : T ≃ L) : Function.Surjective (tr e) :=
  fun B => ⟨tr e.symm B, by ext; simp⟩

namespace SpeciesTree
variable (σ s) (B : Finset L)

theorem time_nonneg : 0 ≤ σ.time s B :=
  sum_nonneg (by grind [layers,→ σ.length_pos])

theorem time_pos : 0 < σ.time s B ↔ ∃ A ∈ σ.clusters.erase univ, tr s A = B := by
  rw [time,sum_pos_iff_of_nonneg (by grind [layers,→ σ.length_pos])]
  grind [layers,→ σ.length_pos]

theorem mem_levels (b : internal B) : B ∈ σ.levels s ↔ 0 < σ.time s B := by
  grind [time_pos,levels,tr_all]

variable {σ s B}

theorem missing {W}
    (h : σ.levels s ⊆ W) (b : internal B) (m : B ∉ W) : σ.time s B = 0 := by
  grind [mem_levels,time_nonneg]

abbrev gap (Z W : Family L) (C : Finset L) := internal C ∧ C ∉ Z ∧ C ∉ W

theorem agree {τ : SpeciesTree X} {Z W} (h : σ.levels s ⊆ Z)
    (k : τ.levels s ⊆ W) {C} (g : gap Z W C) : σ.time s C = τ.time s C := by
  grind [missing]

variable (σ s B)

theorem time_of_surj (h : Function.Surjective s) (A : Finset X) :
    σ.time s (tr s A) = if A ∈ σ.clusters.erase univ then σ.length A else 0 := by
  simp [time,layers,(tr_inj h).eq_iff,sum_filter]

theorem time_id (A : Finset X) :
    σ.time id A = if A ∈ σ.clusters.erase univ then σ.length A else 0 := by
  simp [time,layers,tr,sum_filter]

theorem time_equiv (e : T ≃ L) : σ.time (s ∘ e) (tr e B) = σ.time s B := by
  simp [time,layers,(tr_inj e.surjective).eq_iff]

def span := σ.time s B + σ.time s Bᶜ

@[simp] theorem span_compl : σ.span s Bᶜ = σ.span s B := by simp [span,add_comm]

theorem time_lam {C D} (u : 0 < σ.time s C) (v : 0 < σ.time s D) :
    C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
  grind [time_pos,→ σ.laminar,disjoint_left]

end SpeciesTree

variable (i : L)

def skip : {j : L // ¬j = i} ↪ L := ⟨(·.val),Subtype.val_injective⟩

theorem card_skip {A : Finset L} (h : i ∉ A) : #(tr (skip i) A) = #A := by
  rw [← card_image_of_injective _ (skip i).injective, image_tr]
  intro x hx; exact ⟨⟨x,by grind⟩,rfl⟩

theorem SpeciesTree.time_skip (σ : SpeciesTree X) (s : L → X) {A : Finset L} (h : i ∉ A) :
    σ.time (s ∘ skip i) (tr (skip i) A) = σ.time s A + σ.time s (insert i A) := by
  simp [time,layers,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  simp only [Finset.ext_iff,mem_tr,skip,Function.Embedding.coeFn_mk]
  simp; grind

/-!
Polynomial identities used below are checked by summing rational coefficients
for each occurring monomial. `pack` specializes indeterminates absent in a
plan to 1, i.e., contracts the corresponding edges.
-/
abbrev Poly (L : Type*) := Multiset (Key L × ℚ)

def Poly.val (x : Finset L → ℝ) : Poly L →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun a => (a.2 : ℝ) * (a.1.map x).prod)

namespace Plan
variable {t : Plan L}

/-- Specialize at the plan, collecting like terms. -/
def pack (t : Plan L) (P : Poly L) : Π₀ _ : Key L, ℚ :=
  (P.map fun a => DFinsupp.mk {a.1.filter fun B => internal B → B ∈ t.nodes} fun _ => a.2).sum

theorem correct (h : σ.levels s ⊆ t.nodes) {P Q : Poly L} (d : t.pack P = t.pack Q) :
    Poly.val (σ.x s) P = Poly.val (σ.x s) Q := by
  let l := DFinsupp.sumAddHom fun k : Key L =>
    (AddMonoidHom.mulRight (k.map (σ.x s)).prod).comp (Rat.castHom ℝ).toAddMonoidHom
  have e (B) : (if 2 ≤ #B → B ≠ univ → B ∈ t.nodes then σ.x s B else 1) = σ.x s B := by
    grind [SpeciesTree.x,SpeciesTree.missing,exp_zero]
  simpa [l,pack,Poly.val,map_multiset_sum,DFinsupp.sumAddHom,DFinsupp.sumZeroHom,DFinsupp.mk,
    Trunc.lift_mk,Multiset.filter_eq_bind,Multiset.map_bind,Multiset.prod_bind,apply_ite,e] using congrArg l d

def mark (t : Plan L) (P : Family L → Prop) [DecidablePred P] : Poly L :=
  (t.run.filter fun a => P (unroot a.2.2.2)).map fun a => (a.1,a.2.1)

theorem marked (h : σ.levels s ⊆ t.nodes) (w : t.check)
    (P : Family L → Prop) [DecidablePred P] :
    Poly.val (σ.x s) (t.mark P) = σ.unrootedDist s ⬝ᵥ fun F => if P F then 1 else 0 := by
  obtain ⟨p,r,_,f⟩ := sound h w.2
  change _ = pushF unroot _ ⬝ᵥ _
  rw [push_dot,← f w.1,r.eval]
  simp [Poly.val,mark,Multiset.filter_eq_bind,Multiset.map_bind,Multiset.sum_bind,apply_ite]

end Plan
end ADR11
