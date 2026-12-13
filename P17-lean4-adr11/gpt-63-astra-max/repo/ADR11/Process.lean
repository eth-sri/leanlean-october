module
public import ADR11.Coalescent
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
For independent random forests the cumulative probabilities `Pr(F ⊆ U)`
multiply under union. They determine the law by triangularity. This lets
us work with arbitrary arity without reindexing the space of histories.
-/
@[expose] public section
noncomputable section
namespace ADR11
open Finset Matrix Real Filter
attribute [local grind =] disjoint_left
attribute [local grind] Finset.Nonempty

section
variable {I J : Type*} [Fintype I] [DecidableEq J] (g : I → J) (p : I → ℝ)

def pushF (y : J) := ∑ x, if g x = y then p x else 0

variable [Fintype J]

theorem push_dot (v : J → ℝ) : pushF g p ⬝ᵥ v = p ⬝ᵥ (v ∘ g) := by
  simp [pushF,dotProduct,sum_mul,ite_mul,sum_comm]

theorem push_sum : ∑ y, pushF g p y = ∑ x, p x := by
  simpa [dotProduct] using push_dot g p (fun _ => 1)

end

variable {X : Type*} [Fintype X] [DecidableEq X] {L : Type*} [Fintype L] [DecidableEq L]

def cdf (p : Law L) (U : Family L) := p ⬝ᵥ fun F => if F ⊆ U then 1 else 0

theorem by_cdf {p q : Law L} (h : ∀ U, cdf p U = cdf q U) : p = q := by
  funext F
  induction F using Finset.strongInduction with
  | H F ih =>
  have h := sub_eq_zero.mpr (h F)
  simp [cdf,dotProduct,← sum_filter,← sum_sub_distrib] at h
  rw [sum_eq_single_of_mem F (by simp)] at h <;> grind

def singles (S : Finset L) : Family L := S.image fun i => {i}

abbrev Good (S : Finset L) (F : Family L) := OK (ready F) ∧ Bounded S F ∧ singles S ⊆ F

structure Prob (S : Finset L) (p : Law L) : Prop where
  mass : ∑ F, p F = 1
  pos : ∀ F, 0 ≤ p F
  good : ∀ F, p F ≠ 0 → Good S F

variable {M : Type*} [Fintype M] [DecidableEq M] (e : M ↪ L) (σ : SpeciesTree X) (s : L → X)

namespace SpeciesTree
variable (A : Finset X)

abbrev edge := forestDist σ.clusters σ.length s A
abbrev kids := childClusters σ.clusters A

def enter : Law L := pushF (fun f : σ.kids A → Family L => univ.sup f ∪ sampledForest s A)
    (fun f => ∏ B : σ.kids A, σ.edge s B (f B))

theorem edge_eq : σ.edge s A = σ.enter s A ᵥ* populationKernel σ.length A := by
  funext G
  rw [vecMul_apply,enter,push_dot,edge,forestDist]
  rfl

theorem cdf_enter (U : Family L) : cdf (σ.enter s A) U = if sampledForest s A ⊆ U then
    ∏ B ∈ σ.kids A, cdf (σ.edge s B) U else 0 := by
  unfold cdf enter
  rw [push_dot,← prod_coe_sort]
  simp [dotProduct,mul_ite,Fintype.prod_sum,prod_ite_zero,-univ_eq_attach]
  split <;> simp [union_subset_iff,Finset.sup_le_iff, *]

private theorem entering {f : σ.kids A → Family L}
    (h : ∀ B, Good (tr s B.val) (f B)) : Good (tr s A) (univ.sup f ∪ sampledForest s A) := by
  refine ⟨⟨filter_subset ..,?_,?_,?_⟩,?_,subset_union_right⟩
  · simp [sampledForest]; grind [OK,singleton_nonempty]
  · intro D d
    obtain ⟨R,r,a,b⟩ := exists_le_maximal _ d
    grind [roots]
  · intro D d E g
    by_contra! n
    grind -ext (gen := 12) [OK,roots,sampledForest,Finset.mem_sup,Bounded,childClusters,σ.laminar]
  · simp [Bounded,sampledForest]; grind [childClusters,Bounded]

variable {A}

theorem prob (ha : A ∈ σ.clusters) :
    Prob (tr s A) (σ.enter s A) ∧ Prob (tr s A) (σ.edge s A) := by
  induction A using Finset.strongInduction with
  | H A ih =>
  have c (B : σ.kids A) := (ih B (mem_filter.mp B.2).2.1 (mem_filter.mp B.2).1).2
  have p : Prob (tr s A) (σ.enter s A) := by
    constructor
    · rw [enter,push_sum,← Fintype.prod_sum (fun B : σ.kids A => σ.edge s B)]
      simp [(c _).mass]
    · exact fun F => sum_nonneg fun f _ => ite_nonneg (prod_nonneg fun B _ => (c B).pos _) le_rfl
    · intro F h
      obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero h
      simp only [ite_ne_right_iff,prod_ne_zero_iff,mem_univ,true_implies] at hf
      exact hf.1 ▸ σ.entering s A fun B => (c B).good _ (hf.2 B)
  refine ⟨p,?_⟩
  rw [edge_eq]
  constructor
  · simp only [vecMul_apply_eq_sum]
    rw [sum_comm,← p.mass]
    refine sum_congr rfl fun F _ => ?_
    rw [← mul_sum]
    have a (n) := (p.good F n).1.mass σ.length A
    grind
  · refine fun G => sum_nonneg fun F _ => ?_
    have b (n) := (p.good F n).1.pos _ A (fun z => (σ.length_pos A ha z).le) G
    grind [p.pos,mul_nonneg_iff]
  · intro G h
    obtain ⟨F,_,a⟩ := exists_ne_zero_of_sum_ne_zero h
    have t (i) := (p.good F i).1.post σ.length A (G := G) (p.good F i).2.1
    grind [Prob]

theorem _root_.ADR11.Challenge.unrootedDist_nonneg (T : Family L) : 0 ≤ σ.unrootedDist s T :=
  sum_nonneg fun G _ => ite_nonneg ((σ.prob s σ.univ_mem).2.pos G) le_rfl

theorem _root_.ADR11.Challenge.unrootedDist_sum : ∑ T, σ.unrootedDist s T = 1 :=
  (push_sum unroot (σ.rootedDist s)).trans (σ.prob s σ.univ_mem).2.mass

end SpeciesTree
@[simp] theorem tr_compl (s : L → X) (A : Finset X) : tr s Aᶜ = (tr s A)ᶜ := by ext; simp

theorem mem_unroot {G : Family L} {A : Finset L} :
    A ∈ unroot G ↔ A ∈ G ∧ A ≠ univ ∨ Aᶜ ∈ G ∧ Aᶜ ≠ univ := by
  grind [unroot,compl_compl]


private theorem crop_unroot (F : Family L) :
    (crop e (unroot F)).erase univ = unroot (crop e F) := by
  ext; grind [mem_crop,mem_unroot,nonempty_iff_ne_empty,tr_compl,tr_all,compl_compl,compl_empty,compl_univ]

namespace SpeciesTree

private theorem edge_crop {A} (ha : A ∈ σ.clusters) :
    pushF (crop e) (σ.edge s A) = σ.edge (s ∘ e) A := by
  induction A using Finset.strongInduction with
  | H A ih =>
  have a : pushF (crop e) (σ.enter s A) = σ.enter (s ∘ e) A := by
    refine by_cdf fun U => ?_
    let R := univ.filter fun B : Finset L => (tr e B).Nonempty → tr e B ∈ U
    have key (p : Law L) : cdf (pushF (crop e) p) U = cdf p R := by
      rw [cdf,push_dot,cdf]
      congr 1; ext; simp; grind [mem_crop]
    have k : sampledForest s A ⊆ R ↔ sampledForest (s ∘ e) A ⊆ U := by
      have t (i : M) : tr e {e i} = {i} := by ext; simp
      simp [sampledForest,image_subset_iff,R]
      grind [singleton_nonempty]
    simp only [key,cdf_enter,k]
    congr 1
    exact prod_congr rfl (by grind [childClusters])
  refine dotProduct_eq _ _ fun v => ?_
  simp only [edge_eq,← a,push_dot,← dotProduct_mulVec]
  refine sum_congr rfl fun F _ => ?_
  have l (z) := ((σ.prob s ha).1.good F z).1.lump e σ.length A v
  grind

theorem dist_crop : σ.unrootedDist (s ∘ e) =
    pushF (fun F => (crop e F).erase univ) (σ.unrootedDist s) := by
  change pushF unroot (σ.edge _ univ) = pushF _ (pushF unroot (σ.edge _ univ))
  rw [← σ.edge_crop e s σ.univ_mem]
  refine dotProduct_eq _ _ fun v => ?_
  simp only [push_dot,Function.comp_def,crop_unroot]

theorem smaller {σ τ : SpeciesTree X} {s : L → X} (h : σ.unrootedDist s = τ.unrootedDist s) :
    σ.unrootedDist (s ∘ e) = τ.unrootedDist (s ∘ e) := by rw [dist_crop,dist_crop,h]

end SpeciesTree

/-!
Compressing the recursion onto the sampled labels. `Profile C Z p` says
that p describes the union at a cut, after processing populations Z and
including all singleton labels in C. Along a chain with constant, nonempty
trace C the times add. This works for arbitrary sampling maps; in
particular no extra construction is needed to handle repeated species.
-/
variable {C D : Finset L} {p q : Law L}

theorem Prob.limit (d : Prob C p) (G) : Tendsto (fun t => (p ᵥ* kingmanTransition t) G) atTop
    (nhds ((p ᵥ* kingmanAbsorption) G)) := by
  refine tendsto_finsetSum _ fun F _ => ?_
  by_cases z : p F = 0
  · simp [z]
  exact ((d.good F z).1.limit G).const_mul _

namespace SpeciesTree
variable {A : Finset X} {Z : Family X}

def layers (C : Finset L) := (σ.clusters.erase univ).filter fun A => tr s A = C
def time (C : Finset L) := ∑ A ∈ σ.layers s C, σ.length A

def below (C : Finset L) := σ.clusters.filter fun A => (tr s A).Nonempty ∧ tr s A ⊂ C
def through (C : Finset L) := σ.below s C ∪ σ.layers s C

def Profile (C : Finset L) (Z : Family X) (p : Law L) : Prop :=
  ∀ U, cdf p U = if singles C ⊆ U then ∏ A ∈ roots Z, cdf (σ.edge s A) U else 0

private def desc (A : Finset X) := (active s σ.clusters).filter (· ⊂ A)

private theorem input (w : tr s A = C) (hp : σ.Profile s C (σ.desc s A) p) : p = σ.enter s A := by
  refine by_cdf fun U => ?_
  have r : roots (σ.desc s A) = active s (σ.kids A) := by
    ext; simp [desc,active,kids,childClusters,roots,Finset.Nonempty]; grind
  rw [hp,cdf_enter,r,← w]
  congr 1
  apply prod_filter_of_ne
  intro B b n
  have d := (σ.prob s (mem_filter.mp b).1).2
  contrapose! n
  rw [← d.mass,cdf,dotProduct]
  refine sum_congr rfl fun F _ => ?_
  have := d.good F
  grind [OK,Bounded]

/-- Populations with the same trace can be processed in sequence. -/
private theorem extend (hc : C.Nonempty) (hp : σ.Profile s C (σ.below s C) p)
    (hz : Z ⊆ σ.layers s C)
    (down : ∀ A ∈ Z, ∀ B ∈ σ.layers s C, B ⊂ A → B ∈ Z) :
    let q := p ᵥ* kingmanTransition (∑ A ∈ Z, σ.length A)
    σ.Profile s C (σ.below s C ∪ Z) q ∧ q ᵥ* kingmanAbsorption = p ᵥ* kingmanAbsorption := by
  induction Z using Finset.induction_on_max_value (@card X) with
  | empty => simpa [kingmanTransition] using hp
  | insert A Z a m ih =>
  have h := hz (mem_insert_self A Z)
  simp [layers] at h
  obtain ⟨⟨n,ha⟩,rfl⟩ := h
  have e : σ.below s (tr s A) ∪ Z = σ.desc s A := by
    ext; grind [below,desc,active,σ.laminar,layers,→ card_lt_card]
  obtain ⟨i,l⟩ := ih (by grind) (by grind [→ card_lt_card])
  rw [e] at i
  have eq := σ.input s rfl i
  dsimp only
  have y := σ.edge_eq s A
  simp [populationKernel,n] at y
  rw [sum_insert a,add_comm,trans_add,← vecMul_vecMul,eq,← y]
  have d := σ.prob s ha
  constructor
  · intro U
    rw [union_insert,e,
      show roots (insert A (σ.desc s A)) = {A} by ext; grind [roots,desc],prod_singleton]
    split
    · rfl
    exact sum_eq_zero (by grind [→ d.2.good])
  · rw [← l,eq]
    funext G
    refine tendsto_nhds_unique (d.2.limit G) ?_
    simp_rw [y,vecMul_vecMul,← trans_add]
    exact (d.1.limit G).comp (tendsto_atTop_add_const_left _ _ tendsto_id)

abbrev Done (C : Finset L) (q : Law L) :=
  (C ≠ univ → σ.Profile s C (σ.through s C) q) ∧ (C = univ → q = σ.rootedDist s)

theorem advance (c : C.Nonempty) (g : σ.Profile s C (σ.below s C) p) :
    σ.Done s C (p ᵥ* populationKernel (σ.time s) C) := by
  obtain ⟨i,l⟩ := σ.extend s c g (Z := σ.layers s C) Subset.rfl (by grind)
  dsimp only [populationKernel]
  constructor
  · intro n; simpa [n]
  · rintro rfl
    have e : σ.below s univ ∪ σ.layers s univ = σ.desc s univ := by
      ext; grind [below,layers,desc,active,tr_all]
    rw [e] at i
    have h := σ.input s (tr_all s) i
    change _ = σ.edge s univ
    simp [← l,h,edge_eq,populationKernel]

end SpeciesTree

def fork (p q : Law L) := pushF (fun x : Family L × Family L => x.1 ∪ x.2)
  (fun x => p x.1 * q x.2)

theorem fork_dot (p q : Law L) (v : Law L) :
    fork p q ⬝ᵥ v = p ⬝ᵥ fun F => q ⬝ᵥ fun G => v (F ∪ G) := by
  rw [fork,push_dot]
  simp [dotProduct,Fintype.sum_prod_type,mul_sum,mul_assoc]

private theorem cdf_fork (U : Family L) : cdf (fork p q) U = cdf p U * cdf q U := by
  rw [cdf,fork_dot,cdf,cdf]
  simp [dotProduct,union_subset_iff,ite_and,mul_ite,ite_mul,sum_mul]

namespace SpeciesTree

theorem branch (h : Disjoint C D) (c : C.Nonempty) (d : D.Nonempty)
    (f : ∀ A ∈ σ.clusters, tr s A ⊂ C ∪ D → tr s A ⊆ C ∨ tr s A ⊆ D)
    (a : σ.Profile s C (σ.through s C) p) (b : σ.Profile s D (σ.through s D) q) :
    σ.Profile s (C ∪ D) (σ.below s (C ∪ D)) (fork p q) := by
  have r : roots (σ.below s (C ∪ D)) = roots (σ.through s C) ∪ roots (σ.through s D) := by
    ext; grind -ext [roots,through,below,layers,tr_all]
  intro U
  rw [r,cdf_fork,a,b,prod_union (by grind [roots,through,below,layers])]
  simp [singles,image_union,union_subset_iff]; grind

theorem tip (i : L) : σ.Profile s {i} (σ.below s {i}) (Pi.single {{i}} 1) := by
  intro U
  simp [cdf,single_dotProduct,below,ssubset_singleton_iff,nonempty_iff_ne_empty,roots,singles]

end SpeciesTree
end ADR11
