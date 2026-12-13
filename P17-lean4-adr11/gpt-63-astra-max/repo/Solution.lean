module
public import ADR11.Small

/-! # Identifying the rooted species tree from unrooted gene trees -/
@[expose] public section
noncomputable section
namespace ADR11
open Finset Matrix Real SpeciesTree
variable {X : Type*} [Fintype X] [DecidableEq X]

section
variable (σ τ : SpeciesTree X)

/-!
For each of the three quartets, let t be the length of that split (zero
if absent), and T the sum over the three splits. Its probability is
`1 - exp(-t) + exp(-T)/3`. Every two plans have a missing split in
common. Thus equal laws imply equal common summands and equal lengths.
-/
namespace Four
variable (s : A → X)

def low :=
  exp (-(σ.span s (side 0) + σ.span s (side 1) + σ.span s (side 2))) / 3

theorem law : ∃ t ∈ plans, σ.levels s ⊆ t.nodes ∧
    (∀ i, σ.unrootedDist s (Q i) = 1 - exp (-σ.span s (side i)) + low σ s) ∧
    ∀ U, σ.unrootedDist s U ≠ 0 → ∃ i, U = Q i := by
  obtain ⟨t,a,b⟩ := covered σ s (filter_subset_filter _ (subset_univ _)) cover4
  obtain ⟨c,d,e⟩ := data t a
  have f (U) := Plan.marked b c (· = U)
  simp [dotProduct] at f
  refine ⟨t,a,b,fun i => ?_,fun U => ?_⟩
  · rw [← f,Plan.correct b (d i)]
    simp [Poly.val,formula,factors,low,span,x,exp_add]
    ring
  · rw [← f]
    contrapose!
    intro h
    apply Multiset.sum_eq_zero
    simp [Plan.mark,-Prod.exists]; grind

private theorem iff_fin : σ.unrootedDist s = τ.unrootedDist s ↔
    ∀ B, #B = 2 → σ.span s B = τ.span s B := by
  obtain ⟨t,a,b,e,m⟩ := law σ s
  obtain ⟨u,c,d,f,n⟩ := law τ s
  constructor
  · intro h
    have j : ∀ t ∈ plans, ∀ u ∈ plans,
        ∃ i, gap t.nodes u.nodes (side i) ∧ gap t.nodes u.nodes (side i)ᶜ := by decide +kernel
    obtain ⟨i,o,p⟩ := j _ a _ c
    have k := congrFun h (Q i)
    rw [e,f,span,span,agree b d o,agree b d p,add_right_inj] at k
    have l (i) := congrFun h (Q i)
    simp [e,f,k] at l
    have y : ∀ B : Finset A, #B = 2 → ∃ i, B = side i ∨ B = (side i)ᶜ := by decide
    grind [span_compl]
  · intro h
    have d : ∀ i, #(side i) = 2 := by decide
    simp [low,fun i => h _ (d i)] at e f
    funext U; grind

end Four

theorem quartets {L : Type*} [Fintype L] [DecidableEq L] (s : L → X) (c : Fintype.card L = 4) :
    σ.unrootedDist s = τ.unrootedDist s ↔ ∀ B, #B = 2 → σ.span s B = τ.span s B := by
  let e := (Fintype.equivFinOfCardEq c).symm
  refine Iff.trans ?_ ((Four.iff_fin σ τ (s ∘ e)).trans ?_)
  · refine ⟨smaller e.toEmbedding,fun h => ?_⟩
    simpa [Function.comp_def] using smaller e.symm.toEmbedding h
  rw [(tr_surj e).forall]
  simp only [card_tr,span,← tr_compl,time_equiv]

namespace Five
variable {σ τ} {s : A → X} (h : σ.unrootedDist s = τ.unrootedDist s)

/-!
Recover the unrooted pentad from the quartets by alternating around an
odd cycle, and put both species trees in the same coordinates.
-/
include h in
theorem spans :
    ∀ a ∈ pairs, σ.span s a = τ.span s a := by
  have edge (a b) (d : joined a b) :
      σ.span s a + σ.span s b = τ.span s a + τ.span s b := by
    obtain ⟨i,n,m,u,v,t,c⟩ := d
    have := (quartets _ _ _ (by simp [A])).mp (smaller (skip i) h) _ c
    grind only [span,time_skip i _ s n,time_skip i _ s m]
  intro a ha
  have := cycle a ha
  grind

include h in
theorem coordinates : ∃ e : A ≃ A,
    σ.levels (s ∘ e) ⊆ candidates ∧ τ.levels (s ∘ e) ⊆ candidates := by
  let P := pairs.filter fun b => 0 < σ.span s b
  obtain ⟨e,_,o⟩ := normal P (mem_powerset.mpr (filter_subset ..)) fun a u b v => by
    simp [P,-compl_le_compl_iff_le] at u v ⊢; grind -ext only [← σ.time_lam s,span]
  have good (ρ : SpeciesTree X) (r : ∀ a ∈ pairs, σ.span s a = ρ.span s a) :
      ρ.levels (s ∘ e) ⊆ candidates := by
    intro C c
    obtain ⟨B,rfl⟩ := tr_surj e C
    have d := (mem_filter.mp c).2
    rw [mem_levels _ _ _ d,time_equiv] at c
    rw [internal,card_tr] at d
    apply o B (mem_univ _) <;> grind [tr_all,pairs,span,time_nonneg,compl_compl]
  exact ⟨e,good _ (fun _ _ => rfl),good _ (spans h)⟩

/-!
The five observed probabilities acquire a common value after correction.
The corrections, apart from a common factor known from the quartets, are

  score i = z² (2 + r⁶)

where r is exp(-time) for the cluster omitting i, and z measures the
triple opposite the species cherry containing i (or 1 for i=2).
Any two plans have a common label with r = z = 1, so the scores agree
pointwise. Equality of r and equality of z now imply one another. We can
propagate along these links starting at the edges absent in both plans.
-/
variable (σ s)

private theorem formula (b : σ.levels s ⊆ candidates) :
    ∃ t ∈ plans, σ.levels s ⊆ t.nodes ∧ ∃ c, ∀ i,
    (σ.unrootedDist s ⬝ᵥ fun T => if event i T then 1 else 0) +
      exp (-(σ.span s ab + σ.span s de)) / 18 * (σ.x s (opp i) ^ 2 * (2 + σ.x s {i}ᶜ ^ 6)) = c := by
  obtain ⟨t,a,k⟩ := covered σ s b cover5
  refine ⟨t,a,k,Poly.val (σ.x s) (corrected t 2),fun i => ?_⟩
  have e := Plan.correct k ((data t a).2 i)
  rw [corrected,map_add,Plan.marked k (data t a).1] at e
  rw [← e]; congr 1
  simp [Poly.val,adjust,span,x,exp_add]
  ring

variable {σ s}

set_option synthInstance.maxSize 2000
include h in
theorem recover (b : σ.levels s ⊆ candidates) (d : τ.levels s ⊆ candidates)
    (B) (c : internal B) : σ.time s B = τ.time s B := by
  have a := spans h ab (by decide)
  have v := spans h de (by decide)
  obtain ⟨t,l,r,z,p⟩ := formula _ _ b
  obtain ⟨u,m,f,e,q⟩ := formula _ _ d
  have j : ∀ t ∈ plans, ∀ u ∈ plans,
      let g := gap t.nodes u.nodes
      (∃ i : A, g {i}ᶜ ∧ g (opp i)) ∧ g {0,3} ∧
        ∀ C ∈ ({ab,de} : Family A), g C ∨ ∃ i : A, opp i = Cᶜ ∧ g {i}ᶜ := by decide +kernel
  obtain ⟨⟨i,o,y⟩,n,k⟩ := j _ l _ m
  have same {C} := agree r f (C:=C)
  simp only [h,a,v] at p q
  have eq : z = e := by simp only [← p i,← q i,x,same o,same y]
  have link (i : A) : σ.time s (opp i) = τ.time s (opp i) ↔ σ.time s {i}ᶜ = τ.time s {i}ᶜ := by
    have g := mul_left_cancel₀ (by positivity) (add_left_cancel ((p i).trans (eq.trans (q i).symm)))
    have w := exp_pos (-(6 * τ.time s {i}ᶜ))
    constructor <;> intro hh <;> simp [x,← exp_nat_mul,hh,mul_eq_mul_right_iff] at g <;> grind
  by_cases w : B ∈ candidates
  · unfold span at a v
    simp at k
    simp [candidates] at w
    clear j p q
    grind -ext (splits := 15) only [opp]
  exact agree b d ⟨c,w,w⟩

end Five

/-!
With more than five labels, delete one at a time. Each deletion identifies
sums of adjacent weights. When at least two labels are left outside B,
one such sum is exactly time(B), by laminarity. The weights just below
the root follow by subtraction. No binarity or injectivity of sampling
is needed.
-/
variable {σ τ} {L : Type*} [Fintype L] [DecidableEq L] {s : L → X}

private theorem times (k : 5 ≤ Fintype.card L) (h : σ.unrootedDist s = τ.unrootedDist s) :
    ∀ B, internal B → σ.time s B = τ.time s B := by
  generalize nn : Fintype.card L = n at *
  induction n,k using Nat.le_induction generalizing L with
  | base =>
    let e := (Fintype.equivFinOfCardEq nn).symm
    have g := smaller e.toEmbedding h
    obtain ⟨f,b,c⟩ := Five.coordinates g
    let u := f.trans e
    intro B d
    rw [← σ.time_equiv s B u,← τ.time_equiv s B u]
    apply Five.recover (smaller f.toEmbedding g) b c
    simpa [internal,← card_lt_iff_ne_univ,card_tr,Fintype.card_congr u] using d
  | succ n kn ih =>
  have edge (B : Finset L) (p : 2 ≤ #B) (q : #B < n) (i) (y : i ∉ B) :
      σ.time s B + σ.time s (insert i B) = τ.time s B + τ.time s (insert i B) := by
    rw [← time_skip i σ s y,← time_skip i τ s y]
    refine ih (smaller (skip i) h) ?_ _ ?_ <;>
      simp [internal,← card_lt_iff_ne_univ,card_skip i y] <;> omega
  have small (B : Finset L) (p : 2 ≤ #B) (q : #B < n) : σ.time s B = τ.time s B := by
    obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (show 1 < #Bᶜ by rw [card_compl]; omega)
    simp at hi hj
    have l (ρ : SpeciesTree X) := ρ.time_lam s (C := insert i B) (D := insert j B)
    have := l σ
    have := l τ
    grind -ext [time_nonneg,disjoint_left,card_pos,Finset.Nonempty]
  rintro B ⟨p,u⟩
  obtain ⟨i,t⟩ : B.Nonempty := by grind [card_pos]
  grind [card_lt_iff_ne_univ B,→ card_erase_of_mem,insert_erase]

/-- Every proper cluster with at least two sampled descendants is
identifiable, including pendant clusters under repeated sampling. -/
theorem identify (k : 5 ≤ Fintype.card L) (hs : Function.Surjective s)
    (h : σ.unrootedDist s = τ.unrootedDist s) : σ.SameRootedMetricTree τ ∧
    ∀ B ∈ σ.clusters, B ≠ univ → 2 ≤ #(tr s B) → σ.length B = τ.length B := by
  have eq (B) (n : B ≠ univ) (p : 2 ≤ #(tr s B)) :=
    times k h (tr s B) ⟨p,fun u => n (tr_inj hs (by simpa))⟩
  simp only [time_of_surj _ _ hs,mem_erase] at eq
  have large (B) := card_image_le (f := s) (s := tr s B)
  simp [image_tr (fun x _ => hs x)] at large
  grind [SameRootedMetricTree,length_pos,card_eq_one,univ_mem,singleton_mem,
    → nonempty_of_mem,→ Finset.Nonempty.card_pos]

end

namespace Challenge
open Four

local notation "P[" σ "," x "]" =>
  unrootedDist σ id U[1,2,3] = 1 - 2 / 3 * exp (-x) ∧
  unrootedDist σ id U[2,1,3] = 1 / 3 * exp (-x) ∧
  unrootedDist σ id U[3,1,2] = 1 / 3 * exp (-x)

private theorem explicit (σ : SpeciesTree (Fin 4)) (x : ℝ)
    (a : σ.span id (side 0) = x) (b : σ.span id (side 1) = 0) (c : σ.span id (side 2) = 0) :
    P[σ,x] := by
  obtain ⟨_,_,_,f,_⟩ := law σ id
  refine ⟨(f 0).trans ?_,(f 1).trans ?_,(f 2).trans ?_⟩ <;> simp [low,a,b,c] <;> ring

theorem fourTaxa_balanced (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = {univ, {0, 1}, {2, 3}, {0}, {1}, {2}, {3}}) :
    P[σ,σ.length {0, 1} + σ.length {2, 3}] := by
  apply explicit <;> simp +decide [span,time_id,hσ,show (side 0)ᶜ = {2,3} by decide]; rfl

theorem fourTaxa_caterpillar (σ : SpeciesTree (Fin 4))
    (hσ : σ.clusters = {univ, {0, 1}, {0, 1, 2}, {0}, {1}, {2}, {3}}) :
    P[σ,σ.length {0, 1}] := by
  apply explicit <;> simp +decide [span,time_id,hσ]; rfl

section
variable (hX : Fintype.card X = 4)

theorem unroot_length [Nonempty X] (σ : SpeciesTree X) (A : Finset X) :
    σ.span id A = σ.unrootedLength A := by
  unfold span time layers unrootedLength
  simp [tr]
  rw [← sum_union (by grind [disjoint_left,compl_ne_self])]
  congr 1; ext; grind

variable (σ τ : SpeciesTree X)
include hX

theorem proposition11_theorem9_four :
    σ.unrootedDist id = τ.unrootedDist id ↔ σ.SameUnrootedMetricTree τ := by
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  rw [quartets σ τ id hX,SameUnrootedMetricTree]
  simp_rw [← unroot_length,span,time_id,mem_erase]
  constructor
  · intro h
    constructor
    · ext A
      grind -ext [compl_compl,→ length_pos,mem_unroot,card_lt_iff_ne_univ A,card_lt_iff_ne_univ Aᶜ,card_compl,card_eq_one,singleton_mem,
        → nonempty_of_mem,→ Finset.Nonempty.card_pos]
    · grind [card_compl]
  · rintro ⟨u,l⟩ A a
    grind [card_compl,mem_unroot]

theorem theorem9_four (_ : σ.IsBinary) (_ : τ.IsBinary) :
    σ.unrootedDist id = τ.unrootedDist id ↔ σ.SameUnrootedMetricTree τ :=
  proposition11_theorem9_four hX σ τ

/-- On a caterpillar the edge above the triple disappears into a pendant
edge on unrooting. Vary just this one length. -/
theorem proposition3 :
    (∀ σ τ : SpeciesTree X, σ.IsBinary → τ.IsBinary →
      σ.unrootedDist id = τ.unrootedDist id → σ.SameUnrootedMetricTree τ) ∧
    ∃ σ τ : SpeciesTree X, σ.IsBinary ∧ τ.IsBinary ∧
      σ.unrootedDist id = τ.unrootedDist id ∧ ¬σ.SameRootedMetricTree τ := by
  refine ⟨fun σ τ _ _ => (proposition11_theorem9_four hX σ τ).mp, ?_⟩
  obtain ⟨p,q,r,s,pq,pr,ps,qr,qs,rs,u⟩ := card_eq_four.mp (card_univ.trans hX)
  let B : Finset X := {q,r,s}
  let H : Family X := {univ,B,{r,s}} ∪ singles univ
  let t (v : ℕ) : SpeciesTree X :=
    { clusters := H
      univ_mem := by simp [H]
      singleton_mem := by simp [H,singles]
      nonempty_of_mem := by simp [H,B,singles,u]
      laminar := by simp [H,B,singles, *]; grind
      length := fun C => if #C = 3 then v+1 else 1
      length_pos := by intros; split <;> positivity }
  have bin (v) : (t v).IsBinary := by
    simp [IsBinary,t,H,B,singles, *]
  refine ⟨t 0,t 1,bin _,bin _,(quartets _ _ id hX).mpr ?_, ?_⟩
  · intro C c
    simp [span,time_id,t,c,card_compl,hX]
  · simp [SameRootedMetricTree,t,H,B,singles, *]; grind

end

section
variable (hX : 5 ≤ Fintype.card X) (σ τ : SpeciesTree X)
include hX

theorem proposition11_theorem9
    (h : σ.unrootedDist id = τ.unrootedDist id) : σ.SameRootedMetricTree τ :=
  (identify hX Function.surjective_id h).1

theorem theorem9 (_ : σ.IsBinary) (_ : τ.IsBinary) :
    σ.unrootedDist id = τ.unrootedDist id → σ.SameRootedMetricTree τ :=
  proposition11_theorem9 hX σ τ

end

variable (ℓ : X → ℕ) (hℓ : ∀ x, 0 < ℓ x)
    (hcond : (4 ≤ Fintype.card X ∧ ∃ x, 2 ≤ ℓ x) ∨
      (Fintype.card X = 3 ∧ ∃ x y, x ≠ y ∧ 2 ≤ ℓ x ∧ 2 ≤ ℓ y))
    (σ τ : SpeciesTree X)
include hℓ hcond

set_option quotPrecheck false in
local notation "Repeated" => unrootedDist σ (Sigma.fst : (Σ x, Fin (ℓ x)) → X) =
    unrootedDist τ Sigma.fst → SameRootedMetricTree σ τ ∧ (∀ x, 2 ≤ ℓ x → length σ {x} = length τ {x})

theorem proposition11_corollary10 : Repeated := by
  intro h
  have k : 5 ≤ Fintype.card (Σ x, Fin (ℓ x)) := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    have c (S : Finset X) := sum_le_sum_of_subset (f := fun x => ℓ x - 1) (subset_univ S)
    simp [sum_tsub_distrib univ (f := ℓ) (g := fun _ => 1) (fun x _ => hℓ x)] at c
    rcases hcond with ⟨_,x,_⟩ | ⟨_,x,y,d,_,_⟩
    · specialize c {x}; simp at c; omega
    · specialize c {x,y}; simp [d] at c; omega
  obtain ⟨a,b⟩ := identify k (fun x => ⟨⟨x,0,hℓ x⟩,rfl⟩) h
  refine ⟨a,fun x u => b {x} (σ.singleton_mem x) ?_ ?_⟩
  · rw [← card_lt_iff_ne_univ,card_singleton]; grind
  exact one_lt_card.mpr ⟨⟨x,0,hℓ x⟩,by simp,⟨x,1,u⟩,by simp,by simp⟩

theorem corollary10 (_ : σ.IsBinary) (_ : τ.IsBinary) : Repeated :=
  proposition11_corollary10 ℓ hℓ hcond σ τ

end Challenge
end ADR11
