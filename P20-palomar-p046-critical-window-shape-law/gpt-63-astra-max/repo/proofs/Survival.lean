module
public import proofs.Definitions

@[expose] public section

/-! # Certified survival bounds

We use just one space of independent marks. Both finite catalogues embed
into it. Even for the quotient we do geometry on ordinary words, using
the canonical index only when asking for a mark.

The two main estimates are a **paired-tree bound** (starting with a large
food set, any particular molecule is unlikely to be missing) and a **record
bound** (a surviving sample will rapidly acquire that food set). Neither
needs an enumeration of paths in the infinite reaction network. -/

noncomputable section
namespace RAFCriticalWindowQuantitative
open Classical Finset MeasureTheory ProbabilityTheory unitInterval
  RAF.Concrete RAF.Polymer OverlapCorrectedRAF.Source RAFReactionQuotient
  HordijkSteelThreshold RAFEmergenceApprox.Generic

/-! ## Least reversible closure -/

section
variable {M R : Type*} [DecidableEq M] (Q : ReversibleCRS M R)
  (A : Finset M) {S T : Finset R}

/-- Both sides of a reversible channel must be available together. -/
def balanced r :=
  Q.lhs r ⊆ A ↔ Q.rhs r ⊆ A

variable {Q A} (hf : Q.food ⊆ A) (hb : ∀ r ∈ S, balanced Q A r)

attribute [local simp] revClosureStep RevEnabledLhs RevEnabledRhs biUnion_subset_iff_forall_subset union_subset_iff

theorem step_eq : revClosureStep Q S A = A ↔ ∀ r ∈ S, balanced Q A r := by
  simp [balanced]
  grind

include hf hb in
theorem stages_le k :
    revClosureAt Q S k ⊆ A := by
  induction k <;> simp [revClosureAt, *]
  grind [balanced, Subset.trans]

theorem seed_of_raf {C} (h : IsRevRAF Q C S) : ∃ r ∈ S, RevSeedReaction Q r := by
  by_contra! hn
  have := stages_le (S := S) (Q := Q) Subset.rfl (by grind [balanced,RevSeedReaction])
  grind [RevSeedReaction,RevFoodGenerated,IsRevRAF]

variable (Q S)

theorem increasing : Monotone (revClosureAt Q S) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

variable [Fintype M]

theorem food_le : Q.food ⊆ fullClosure Q S := increasing Q S (Nat.zero_le _)

theorem closed : ∀ r ∈ S, balanced Q (fullClosure Q S) r := by
  have m := increasing Q S
  apply step_eq.mp
  refine (eq_of_subset_of_card_le (m (Nat.le_succ _)) ?_).symm
  refine (Nat.stabilises_of_monotone (card_mono.comp m) (fun _ => card_le_univ _) ?_ (Nat.le_succ _)).le
  exact fun i h => congrArg (card ∘ revClosureStep Q S) (eq_of_subset_of_card_le (m (Nat.le_succ i)) h.ge)

variable {Q S}

include hf hb in
theorem least : fullClosure Q S ⊆ A := stages_le hf hb _

variable (Q) in
theorem close_mono (h : S ⊆ T) : fullClosure Q S ⊆ fullClosure Q T :=
  least (food_le ..) (by grind [closed])

@[simp] theorem in_food {n l} {x : Molecule n} : x ∈ binaryFood n l ↔ molLength x ≤ l := by
  simp [binaryFood]

end

/-! ## Big-endian binary codes and restriction of both latent fields. -/

abbrev W := List Bool
abbrev Key := W × ℕ

namespace Bits

def code : W → ℕ
  | [] => 0
  | b :: t => (if b then 2 ^ t.length else 0) + code t

theorem bound s : code s < 2 ^ s.length := by
  induction s <;> simp [code,pow_succ]; grind

theorem append s t : code (s ++ t) = code s * 2 ^ t.length + code t := by
  induction s <;> simp [code,pow_add]; grind

theorem inj {s t : W} (h : s.length = t.length) (e : code s = code t) : s = t := by
  induction s generalizing t <;> cases t <;> simp_all [code]
  grind [bound]

def coding m : List.Vector Bool m ≃ Word m :=
  Equiv.ofBijective (fun w => ⟨code w.val,by simpa using bound w.val⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      simp [Word,Function.Injective]
      grind [Bits.inj,Subtype.ext])

end Bits
open Bits
variable {n m l j k : ℕ} {f : InfiniteSplitEnvironment} {w u v : W} (x : Molecule n)

def bits := ((coding _).symm x.2).val

@[simp] theorem bits_len : (bits x).length = molLength x :=
  ((coding _).symm x.2).property

@[simp] theorem bits_code : code (bits x) = x.2.val :=
  congrArg Fin.val ((coding _).apply_symm_apply x.2)

theorem bits_spec : 0 < (bits x).length ∧ (bits x).length ≤ n := by
  simp [molLength]

theorem bits_inj : Function.Injective (@bits n) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  grind [molLength,bits_len,bits_code,Fin.heq_ext_iff]

theorem realize (h : 0 < w.length) (hn : w.length ≤ n) : ∃ x : Molecule n, bits x = w :=
  ⟨moleculeOfCode h hn ⟨_,bound w⟩,inj (by simp) (by simp [moleculeOfCode])⟩

theorem split_bits (r : Reaction n) :
    bits (reactionLeft r) ++ bits (reactionRight r) = bits (reactionProduct r) := by
  apply inj
  · simpa using! reaction_length_add r
  simpa [append] using! Nat.div_add_mod' r.2.1.val (2 ^ reactionRightLength r)

variable (hu : 0 < u.length) (hv : 0 < v.length) (hp : (u++v).length ≤ n)

include hu hv hp in
/-- Every nonempty factorization under the cap has a split-position identity. -/
theorem realize_pair : ∃ r : Reaction n,
      bits (reactionLeft r) = u ∧ bits (reactionRight r) = v := by
  obtain ⟨x,hx⟩ := realize (by simp; omega) hp
  have he := congrArg List.length hx
  simp [molLength] at he
  let r : Reaction n := ⟨x.1,x.2,⟨u.length-1,by omega⟩⟩
  exact ⟨r,List.append_inj ((split_bits r).trans hx)
    (by simp [r,reactionLeftLength]; omega)⟩

/-- The latent label before possibly identifying commuting factorizations. -/
def key (p : Molecule n × Molecule n) : Key :=
  (bits p.1 ++ bits p.2, (bits p.1).length)

/-- One interface for both laws, with the instances of the two executable programs. -/
inductive Model | ordered | commuting

variable (d : Model)
namespace Model

abbrev J : Model → ℕ → Type
  | ordered => Reaction
  | commuting => RepositoryChannel

instance (n) : Fintype (d.J n) := by cases d <;> infer_instance
instance (n) : DecidableEq (d.J n) := by cases d <;> infer_instance

def Q n : ReversibleCRS (Molecule n) (d.J n) := match d with
  | ordered => binaryPolymerCRS n 2
  | commuting => repositoryCRS n 2

def proj : Reaction n → d.J n := match d with
  | ordered => id
  | commuting => splitToQuotient

def factors : d.J n → Molecule n × Molecule n := match d with
  | ordered => fun r => (reactionLeft r,reactionRight r)
  | commuting => Subtype.val

def tag : Model → Key → Key
  | ordered => id
  | commuting => canonicalIndex

@[simp] theorem tag_word z : (d.tag z).1 = z.1 := by
  cases d <;> simp [tag, canonicalIndex,apply_ite]

theorem onto : Function.Surjective (d.proj (n := n)) := by
  cases d
  · exact Function.surjective_id
  · rintro ⟨⟨u,v⟩,a,b⟩
    obtain ⟨r,h,g⟩ := realize_pair (bits_spec u).1 (bits_spec v).1 (by simp; exact a)
    exact ⟨r,by simp [proj,splitToQuotient,canonical,splitToOrdered,bits_inj h,bits_inj g,b]⟩

variable (j : d.J n)

def addr := key (d.factors j)

theorem addr_inj : Function.Injective (d.addr (n := n)) := by
  cases d
  · rintro ⟨i,c,k⟩ ⟨j,d,l⟩ a
    simp [addr,factors,key,split_bits,bits_inj.eq_iff,reactionProduct,reactionLeftLength] at a
    grind [Fin.heq_ext_iff]
  · intro x y h
    simp [addr,factors,key,-bits_len] at h
    have := @bits_inj n
    grind [List.append_inj]

@[simp] theorem food (n) : (d.Q n).food = binaryFood n 2 := by cases d <;> rfl

theorem align (p : OrderedChannel n) :
    key (canonical p).val = canonicalIndex (key p.val) := by
  obtain ⟨⟨u,v⟩,h⟩ := p
  simp [canonical,key,canonicalIndex,-bits_len,displayedConcat]
  split_ifs <;> grind only [Bits.inj,Bits.append,bits_len,bits_code,bits_spec,List.length_append]

theorem label (r : Reaction n) :
    d.addr (d.proj r) = d.tag (bits (reactionProduct r), reactionLeftLength r) := by
  cases d <;> simp [addr,proj,factors,tag,splitToQuotient,align] <;> simp [key,splitToOrdered,split_bits]

theorem ends : ∃ z, (d.Q n).lhs j = {(d.factors j).1,(d.factors j).2} ∧
    (d.Q n).rhs j = {z} ∧ bits z = (d.addr j).1 := by
  cases d
  · exact ⟨reactionProduct j,rfl,rfl,(split_bits j).symm⟩
  · refine ⟨_,rfl,rfl,inj ?_ ?_⟩
    · simp [addr,key,factors,concatMolecule]
    · simp [addr,key,factors,append,add_comm]
      rw [Nat.mul_comm]; rfl

/-- Extend a productive history while bounding the lengths of *all* its
endpoints, rather than tracking settlement rounds of the individual channels. -/
theorem history n k S x
    (hx : x ∈ univ.filter fun y => ∃ i, y ∈ revClosureAt (d.Q n) S i)
    (hl : 2^(k+1) < molLength x) :
    ∃ T, ProductiveHistory (d.Q n) S k T ∧ T.card = k ∧ T ⊆ S := by
  let P := d.Q n
  suffices ∃ T, ProductiveHistory P S k T ∧ T.card = k ∧ T ⊆ S ∧
      ∀ r ∈ T, P.lhs r ∪ P.rhs r ⊆ binaryFood n (2^(k+1)) by
    grind only
  induction k with
  | zero => exact ⟨∅,.nil,by simp⟩
  | succ k ih =>
    rw [pow_succ] at hl ⊢
    obtain ⟨T,ht,hc,hs,hb⟩ := ih (by omega)
    have ht' : fullClosure P T ⊆ binaryFood n (2^(k+1)) := by
      apply least
      · simp [P,Finset.subset_iff]
        grind [Nat.le_self_pow]
      · grind only [balanced,union_subset_iff]
    obtain ⟨r,hr,h⟩ : ∃ r ∈ S, ¬balanced P (fullClosure P T) r := by
      by_contra! he
      have H := stages_le (food_le P T) he
      grind [in_food]
    have hn : r ∉ T := by grind [closed]
    refine ⟨_,.step ht hr hn (by simpa [step_eq]),by grind,by grind,?_⟩
    obtain ⟨z,hu,hz,e⟩ := d.ends r
    have := congrArg List.length e
    simp [P,balanced,hu,hz,Finset.subset_iff,addr,key] at this h hb ht' ⊢
    grind only

end Model

/-! ## Finite boxes and escape -/

section
variable (n l f w) {R : Type*} [Fintype R]

/-- Ordered restriction to all splits in a finite box. -/
def marks (r : Reaction n) :=
  f (bits (reactionProduct r)) (reactionLeftLength r)

def active (p : R → Prop) := univ.filter p

@[simp] theorem is_active {p : R → Prop} {r} : r ∈ active p ↔ p r := by
  simp [active]

abbrev box :=
  fullClosure (binaryPolymerCRS n l) (active (marks n f))

/-- Membership, expressed on words so it can be compared across boxes. -/
def Reach :=
  ∃ x ∈ box n l f, bits x = w

def Esc :=
  ∃ w, n < w.length ∧ InfiniteReversibleGenerated 2 f w

end

@[simp] theorem reach_bits {x : Molecule n} : Reach n l f (bits x) ↔ x ∈ box n l f :=
  by simp [Reach,bits_inj.eq_iff]

namespace Reach

theorem food (hw : 0 < w.length) (hn : w.length ≤ n) (hl : w.length ≤ l) : Reach n l f w := by
  obtain ⟨x,rfl⟩ := realize hw hn
  exact reach_bits.mpr (food_le _ _ (by simpa [binaryPolymerCRS] using hl))

include hu hv hp in
theorem join (ho : f (u++v) u.length) :
    Reach n l f (u++v) ↔ Reach n l f u ∧ Reach n l f v := by
  obtain ⟨r,rfl,rfl⟩ := realize_pair hu hv hp
  simp [split_bits] at ho
  simpa [split_bits,balanced,binaryPolymerCRS,insert_subset_iff] using!
    (closed (binaryPolymerCRS n l) (active (marks n f)) r (is_active.mpr ho)).symm

variable (h : Reach n l f w)
include h

theorem lengths : 0 < w.length ∧ w.length ≤ n := by
  grind only [Reach,bits_spec]

/-- Both widening the box and replacing food by derivations are harmless. -/
def extension (n l : ℕ) f w :=
  (∀ m, n ≤ m → Reach m l f w) ∧
  ∀ k, (∀ v : W, 0 < v.length → v.length ≤ l → InfiniteReversibleGenerated k f v) →
       InfiniteReversibleGenerated k f w

theorem extend : extension n l f w := by
  obtain ⟨x,hx,rfl⟩ := h
  suffices box n l f ⊆ active (fun y => extension n l f (bits y)) by simpa using this hx
  apply least
  · simp [extension,binaryPolymerCRS,Finset.subset_iff,-reach_bits]
    grind [bits_spec,bits_len,food]
  · intro r hr
    have he := (bits_spec (reactionProduct r)).2
    simp [marks,balanced,binaryPolymerCRS,insert_subset_iff,← split_bits,extension,-reach_bits] at he hr ⊢
    grind only [bits_spec,bits_len,molLength_reactionLeft,molLength_reactionRight,List.length_append,List.length_pos_iff,join,InfiniteReversibleGenerated]

theorem lift : InfiniteReversibleGenerated l f w :=
  h.extend.2 _ fun _ a => .food (List.length_pos_iff.mp a)

end Reach

/-- The first ligation to cross a threshold uses two previously bounded factors. -/
theorem escape (hn : 2 ≤ n) : Esc n f ↔ ∃ w, n < w.length ∧ Reach (2*n) 2 f w := by
  constructor
  · rintro ⟨w,hw,h⟩
    by_contra! bound
    suffices Reach (2*n) 2 f w from bound w hw this
    clear hw
    induction h <;> grind [Reach.food,Reach.lengths,Reach.join,List.length_pos_iff]
  · grind [Esc,Reach.lift]

namespace Model

variable (ω : SplitField)

def field w k := ω (d.tag (w,k))

def readAt (r : d.J n) := ω (d.addr r)

/-- Pullback commutes with reversible closure, not just with forward reactions. -/
theorem project p :
    fullClosure (d.Q n) (active p) = computedClosure n 2 (active (p ∘ d.proj)) := by
  have eq A : (∀ j ∈ active p, balanced (d.Q n) A j) ↔
      ∀ r ∈ active (p ∘ d.proj), balanced (binaryPolymerCRS n 2) A r := by
    rw [d.onto.forall]
    refine forall_congr' fun r => ?_
    obtain ⟨z,l,h,e⟩ := d.ends (d.proj r)
    rw [label,tag_word] at e
    simp [balanced,binaryPolymerCRS,h,l,bits_inj e]
    cases d <;> simp [factors,proj,splitToQuotient,canonical]
    split <;> simp [splitToOrdered,Finset.pair_comm]
  exact Subset.antisymm
    (least (by rw [food]; exact food_le (binaryPolymerCRS n 2) _) ((eq _).mpr (closed _ _)))
    (least (by grind [binaryPolymerCRS,food,food_le]) ((eq _).mp (closed _ _)))

theorem read_full :
    fullClosure (d.Q n) (active (d.readAt ω)) = box n 2 (d.field ω) := by
  simp [project,Function.comp_def,readAt,label]
  rfl

end Model

/-! ## Independent trials, including adaptive trials -/

variable {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {E : Set Ω} {c : ℝ}

theorem cover (s : Finset α) (B : α → Set Ω) (h : ∀ x ∈ E, ∃ i ∈ s, x ∈ B i)
    (hb : ∀ i ∈ s, μ.real (B i) ≤ c) : μ.real E ≤ s.card * c := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s B).trans ?_)
  · simpa [Set.subset_def] using h
  · simpa [nsmul_eq_mul] using sum_le_card_nsmul s _ _ hb

theorem charge {A : Set Ω} {b} (ha : μ.real A ≤ c) (hb : μ.real (E \ A) ≤ b) :
    μ.real E ≤ c + b :=
  (sub_le_iff_le_add'.mp (le_measureReal_sdiff (by finiteness))).trans (add_le_add ha hb)

variable (a : I) (q : ℚ) (hq : 0 < q) (h0 : 0 ≤ q) (h1 : q ≤ 1)

abbrev chance := (infiniteSplitPi a).real

theorem failure_nonneg (j : ℕ) : 0 ≤ 1-(a:ℝ)^j := (σ (a^j)).2.1

theorem iid : iIndepFun (fun z (ω : SplitField) => ω z) (infiniteSplitPi a) :=
  iIndepFun_infinitePi fun _ => measurable_id

/-- Restriction to either finite channel catalogue gives an iid family. -/
theorem Model.read n B :
    (colLaw (d.J n) a).real B = chance a {ω | d.readAt ω ∈ B} := by
  have m := ((iid a).precomp (d.addr_inj (n := n))).map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)
  simp only [infiniteSplitPi,Measure.infinitePi_map_eval] at m
  rw [colLaw,← m,map_measureReal_apply (by fun_prop) .of_discrete]; rfl

variable (T : Finset Key)

abbrev success : Set SplitField := cylinder T {fun _ => True}

theorem prob_success :
    (infiniteSplitPi a).real (success T) = a^T.card := by
  erw [measureReal_def,Measure.infinitePi_cylinder (fun _ => ambientCoordLaw a) (s := T) .of_discrete]
  simp [Measure.pi_singleton,ambientCoordLaw]

/-- A fresh trial can be chosen as a function of the observed coordinates.
Sum the independence identity over the possible observations. -/
theorem adapt {D E : Set SplitField} (P : Finset Key) (he : chance a E ≤ c)
    (h : ∀ ω ∈ D, ∃ T : Finset Key, T.card ≤ l ∧ Disjoint P T ∧
      ∀ y : SplitField, P.restrict y = P.restrict ω → y ∈ E ∧ (y ∈ D → y ∉ success T)) :
    chance a D ≤ c * (1-a^l) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (failure_nonneg a l))
  let B (i : P → Prop) : Set SplitField := P.restrict ⁻¹' {i}
  have hm i : MeasurableSet (B i) := MeasurableSet.of_discrete.preimage P.measurable_restrict
  have parts (A) : chance a A = ∑ i, chance a (B i ∩ A) := by
    simp_rw [← measureReal_restrict_apply (hm _)]
    rw [sum_measureReal_preimage_singleton _ (fun i _ => hm i)]
    simp
  rw [parts D,parts E,sum_mul]
  apply sum_le_sum
  intro i _
  rcases (B i ∩ D).eq_empty_or_nonempty with e|⟨x,rfl,hD⟩
  · have := failure_nonneg a l; simp [e,chance]; positivity
  obtain ⟨T,ht,hd,g⟩ := h x hD
  erw [Set.inter_eq_left.mpr fun _ e => (g _ e).1]
  refine (measureReal_mono (s₂ := B (P.restrict x) ∩ (success T)ᶜ) ?_).trans ?_
  · unfold B; grind
  have H := ((iid a).indepFun_finset P T hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {P.restrict x} {fun _ => True}ᶜ .of_discrete .of_discrete
  rw [Set.preimage_compl] at H
  erw [measureReal_def,H,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    probReal_compl_eq_one_sub (MeasurableSet.of_discrete.preimage T.measurable_restrict),prob_success]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_of_le_one a.2.1 a.2.2 ht) _) measureReal_nonneg

theorem miss_all (s : Finset α) (T : α → Finset Key) (h : Set.PairwiseDisjoint ↑s T)
    (ht : ∀ i, (T i).card ≤ 2) :
    chance a {ω | ∀ i ∈ s, ω ∉ success (T i)} ≤ (1-a^2)^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [coe_insert,Set.pairwiseDisjoint_insert] at h
    rw [card_insert_of_notMem hi,pow_succ]
    apply adapt a (s.biUnion T) (ih h.1)
    intro x hx
    refine ⟨T i,ht _,?_,?_⟩
    · grind [disjoint_biUnion_left]
    · simp [success,cylinder,Finset.restrict_def,funext_iff] at *; grind

/-! ## Paired binary trees

Bound a discrepancy that, unless there is a local fault, propagates to
both children. This does *not* require independent subtrees: carry an
arbitrary event through the induction, charging only simultaneous faults
on distinct nodes. -/

def occurs (B : W → Set Ω) (F : Finset W) := {x | ∀ u ∈ F, x ∈ B u}

open List in
theorem branch {N} (G B : W → Set Ω) {t : ℝ} (ht : 0 ≤ t) (hs : 4*t ≤ 1)
    (joint : ∀ F, μ.real (occurs B F) ≤ t^F.card)
    (stop : ∀ z x, x ∈ G z → z.length ≤ N)
    (step : ∀ z x, x ∈ G z → x ∉ B z → ∀ b, x ∈ G (b::z)) :
    μ.real (G []) ≤ 2*t := by
  have aux (n) (z : W) (hn : N < z.length+n) E q (hq : 0 ≤ q)
      (H : ∀ F : Finset W, (∀ u ∈ F, z <:+ u) → μ.real (E ∩ occurs B F) ≤ q*t^F.card) :
      μ.real (E ∩ G z) ≤ q*(2*t) := by
    induction n generalizing z E q with
    | zero => simp [show G z = ∅ by grind]; positivity
    | succ n ih =>
      have e : μ.real (E ∩ B z) ≤ q*t := by simpa [occurs] using H {z} (by simp)
      refine (charge e ((measureReal_mono ?_).trans
        (ih (true::z) (by simp; omega) (E ∩ G (false::z)) (q*(2*t)) (by positivity) ?_))).trans ?_
      · grind
      · intro F hF
        rw [Set.inter_right_comm, mul_right_comm]
        apply ih _ (by simp; omega) _ _ (by positivity)
        intro D hD
        have dis : Disjoint F D := by
          rw [Finset.disjoint_left]
          grind [suffix_iff_eq_drop]
        rw [mul_assoc,← pow_add,← card_union_of_disjoint dis]
        simpa [occurs,Set.inter_assoc,or_imp,forall_and,Set.ofPred_and] using
          H (F ∪ D) (by grind only [mem_union,IsSuffix.trans,suffix_cons])
      · nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hq ht)]
  simpa using aux (N+1) [] (by simp) Set.univ 1 zero_le_one (by simpa using joint)

namespace Model

section
variable (n k : ℕ) (s : Bool) (w z : W) (ω : SplitField) (x : W) (i j : ℕ)

/-- Compare z with the word obtained by prepending z and deleting two letters
per level from the right of w. These two words meet halfway. -/
def top := z ++ w.take (w.length-2*z.length-j)

def trim := if s then w.drop j else w.take (w.length-j)

def pos := if s then j else w.length-j

/-- Delete one letter on the left, or two on the right (one at the last step). -/
def step := if s ∨ 2*x.length = w.length+1 then 1 else 2

def parent := trim s x (step s w x)

def decode := x.take (w.length-x.length-j)

/-! Two-mark detours. Assign residues 1,2 mod 5 to left cuts, 3 or 4 and 0
to right cuts. Even after commuting factors the cut lengths and hence the
addresses are unambiguous. -/

def mark := d.tag (w,pos s w j)

def cut := 5*i + if s then 2 else 5

def test : Finset Key :=
  {d.mark s x (cut s i), d.mark s (parent s w x) (cut s i-step s w x)}

def fault := 10*k ≤ x.length ∧ ∀ i < k, ω ∉ success (d.test s w x i)

def node (c : Bool × Bool × Bool) :=
  if c.1 then c.2.1 :: (if c.2.2 then top w z 2 else z) else top w z 0

def logged :=
  decode w (parent s w x) (if s then 2 else step s w x) = z ∧ d.fault k s w ω x

def bad : Set SplitField := {ω | ∃ c, d.logged k c.1 w z ω (node w z c)}

def lit := x.length = 0 ∨ Reach n (10*k-1) (d.field ω) x

def gap : Set SplitField :=
  {ω | 2*z.length < w.length ∧ ¬(d.lit n k ω (top w z 0) ↔ d.lit n k ω z)}

end

variable {ω : SplitField} {C : Finset W}

theorem hop s (hw : 10*k-2 ≤ w.length) (hn : w.length ≤ n)
    (hj : 0 < j) (ht : j ≤ 5*k) (h : ω (d.mark s w j)) :
    Reach n (10*k-1) (d.field ω) w ↔ Reach n (10*k-1) (d.field ω) (trim s w j) := by
  have := List.take_append_drop (pos s w j) w
  grind [trim,mark,field,pos,Reach.join,Reach.food]

theorem parent_len s w x : (parent s w x).length = x.length-step s w x := by
  cases s <;> simp [parent,trim]

theorem flip (hn : u.length ≤ n) s
    (h : ¬(d.lit n k ω u ↔ d.lit n k ω (parent s w u))) : d.fault k s w ω u := by
  have hp := parent_len s w u
  unfold lit at h
  have hw : 10*k ≤ u.length := by grind only [Reach.food]
  refine ⟨hw,?_⟩
  intro i hi hs
  have e : trim s (parent s w u) (cut s i-step s w u) = trim s u (cut s i) := by
    cases s <;> simp [trim,parent,List.take_take] <;> congr 1 <;> grind [cut,step]
  simp [success,funext_iff,-Prod.forall] at hs
  simp [test] at hs
  grind only [hop,cut,step]

theorem mark_inj {s t i j} (he : d.mark s u i = d.mark t v j)
    (hi : 2*i ≤ u.length) (hj : 2*j ≤ v.length) : u = v ∧ i = j := by
  cases d <;> simp [mark,tag,pos,canonicalIndex] at * <;> grind

theorem disjoint_tests {S : C → Bool} {X : C → W}
    (h : ∀ z, d.logged k (S z) w z ω (X z)) :
    Set.PairwiseDisjoint ↑(univ : Finset (C × Fin k)) (fun p : C × Fin k => d.test (S p.1) w (X p.1) p.2) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
  simp [logged,fault,disjoint_left,test] at *
  grind only [parent_len,Subtype.ext,mark_inj,step,cut]

theorem joint k w (C : Finset W) :
    chance a (occurs (d.bad k w) C) ≤ (8*(1-a^2)^k)^C.card := by
  let D (f : C → Bool × Bool × Bool) := {ω | ∀ z : C, d.logged k (f z).1 w z ω (node w z (f z))}
  refine (cover univ D ?_ (c := ((1-a^2)^k)^C.card) ?_).trans (by simp [mul_pow])
  · intro ω hω
    simpa [D] using Classical.skolem.mp fun z : C => (hω z z.2 : ∃ _, _)
  intro f _
  have := failure_nonneg a 2
  rcases (D f).eq_empty_or_nonempty with e|⟨y,hy⟩
  · rw [e,measureReal_empty]; positivity
  have hm := miss_all a _ _ (d.disjoint_tests hy) (fun _ => card_le_two)
  simp [mul_comm,pow_mul] at hm
  refine (measureReal_mono ?_).trans hm
  simp [Set.subset_def,D,logged,fault]; grind

theorem propagate (hn : w.length ≤ n) z ω (h : ω ∈ d.gap n k w z)
    (clean : ω ∉ d.bad k w z) b : ω ∈ d.gap n k w (b::z) := by
  obtain ⟨l,h⟩ := h
  have right : d.lit n k ω (top w z 0) ↔ d.lit n k ω (top w z 2) := by
    have e : parent false w (top w z 0) = top w z 2 := by
      simp [parent,trim,step,top,List.take_append]
      split <;> rw [List.take_of_length_le (by omega),List.take_take] <;> congr 2 <;> omega
    rw [← e]
    by_contra g
    refine clean ⟨(false,true,true),?_,d.flip (by simp [node,top]; omega) false g⟩
    simp [node,e,decode]; simp [top,step]
    apply List.take_left'; grind
  rw [right] at h
  have l' : 2*z.length+2 < w.length := by
    by_contra! a
    simp [top,show w.length-2*z.length-2 = 0 by omega] at h
  have left (j : Bool) : let x := node w z (true,b,j); d.lit n k ω x ↔ d.lit n k ω x.tail := by
    intro x
    by_contra he
    refine clean ⟨(true,b,j),?_,d.flip (by cases j <;> simp [node,top] <;> omega) true he⟩
    cases j <;> simp [node,parent,trim,step,decode,top]
    · omega
    apply List.take_left'; omega
  refine ⟨by simp; omega,fun e => h ?_⟩
  simp [top,Nat.mul_succ] at e
  exact (left true).symm.trans (e.trans (left false))

def rate : Model → ℚ → ℚ
  | ordered => id
  | commuting => (· / 2)

include hq h1 in
theorem valid : 0 < d.rate q ∧ d.rate q ≤ 1 := by
  cases d <;> simp [rate] <;> grind

def seed m :=
  10 * seedIndex (d.rate q) (d.valid q hq h1).1 (d.valid q hq h1).2 m

theorem missing (hm : 0 < m) (ha : rationalParameter q hq.le h1 ≤ a)
    (hw : 0 < w.length) (hn : w.length ≤ n) :
    chance a {ω | ¬Reach n (d.seed q hq h1 m - 1) (d.field ω) w} ≤ 1/m^2 := by
  have v := d.valid q hq h1
  let k := seedIndex (d.rate q) v.1 v.2 m
  have hk : seedTest _ _ k := Nat.find_spec _
  let t : ℝ := (1-a^2)^k
  have h0 := pow_nonneg (failure_nonneg a 2) k
  have price : t ≤ (1-(d.rate q:ℝ)^2)^k := by
    change (q:ℝ) ≤ a at ha
    have := v.1
    have := failure_nonneg a 2
    unfold t
    gcongr; cases d <;> simp [rate] <;> linarith [a.2.1]
  have bound := (Rat.cast_le (K := ℝ)).mpr hk.2
  norm_num [molecularContourConstant] at bound
  have hs : 4*(8*t) ≤ 1 := by nlinarith [mul_nonneg h0 (sq_nonneg (m:ℝ))]
  refine (measureReal_mono (s₂ := d.gap n k w []) ?_).trans
    ((branch (N := w.length) _ _ (by positivity) hs (d.joint a k w) (by grind [gap]) (d.propagate hn)).trans ?_)
  · intro ω h
    simpa [gap,top,lit,seed,k,hw,hw.ne'] using h
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith

/-! Repair without stopping times. Observe the whole deterministic box of
length 2B. Double an escaping word, so every trial is **above** this box.
The bulk bound leaves one letter of slack, paying for this extra reaction. -/

def link (u v : W) := d.tag (u++v,u.length)

/-- Append the target, one letter per mark. -/
theorem chain (hn : u.length + v.length ≤ n) :
    ∃ T : Finset Key, T.card ≤ v.length ∧ (∀ z ∈ T, u.length < z.1.length) ∧
      ∀ ω : SplitField, (∀ z ∈ T, ω z) → Reach n 2 (d.field ω) u → Reach n 2 (d.field ω) (u++v) := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨∅,by simp⟩
  | append_singleton v b ih =>
    simp [← List.append_assoc,-Prod.forall] at hn ⊢
    obtain ⟨T,ht,hb,g⟩ := ih (by omega)
    refine ⟨insert (d.link (u++v) [b]) T,?_⟩
    simp [link,-Prod.forall]
    grind [field,Reach.food,Reach.join,Reach.lengths,card_insert_le]

/-- The deficit event maintains a full box ahead of its threshold. -/
def deficit B v :=
  {ω | Esc B (d.field ω) ∧ ¬Reach (2*B) 2 (d.field ω) v}

/-- Missing a given short word contracts geometrically along the record sequence. -/
theorem repeat_bound (L r) : 2 ≤ recordCap L r ∧
    ∀ v : W, 0 < v.length → v.length ≤ L-1 →
      chance a (d.deficit (recordCap L r) v) ≤ (1-a^(L+1))^r := by
  induction r with
  | zero => simp [recordCap,chance]
  | succ r ih =>
    let B := recordCap L r
    have hb := ih.1
    rw [pow_succ,show recordCap L (r+1) = 2*B+L from rfl]
    refine ⟨by omega,fun v hv hl => ?_⟩
    let P := univ.image fun r : Reaction (2*B) =>
      d.tag (bits (reactionProduct r),reactionLeftLength r)
    apply adapt a P (ih.2 v hv hl)
    rintro ω ⟨esc,hn⟩
    obtain ⟨u,hu,g⟩ := (escape hb (f := d.field ω)).mp (by grind [Esc])
    have := g.lengths
    obtain ⟨T,ht,hp,gen⟩ := d.chain (u := u++u) (v := v) (n := 2*(2*B+L)) (by simp; omega)
    let D := insert (d.link u u) (insert (d.link (u++u) v) T)
    refine ⟨D,?_,?_,?_⟩
    · grind only [card_insert_le]
    · simp [P,D,disjoint_left,link]
      grind [tag_word,bits_spec]
    intro y he
    have eq : Reach (2*B) 2 (d.field ω) = Reach (2*B) 2 (d.field y) := by
      unfold Reach box
      congr! 7
      simp [P,funext_iff,marks,field] at *; grind
    rw [eq] at g
    refine ⟨⟨(escape hb).mpr ⟨u,hu,g⟩,fun f => hn ((eq ▸ f).extend.1 _ (by omega))⟩,?_⟩
    intro hy hopen
    simp [success,funext_iff,D,-Prod.forall] at hopen
    apply hy.2
    have := g.extend.1 (2*(2*B+L)) (by omega)
    grind only [field,link,Reach.join,List.length_append]

end Model

/-! ## Exact evaluation of finite events and power bounds -/

theorem finite_mass [Fintype Ω] [MeasurableSingletonClass Ω] (p : Ω → Prop) :
    μ.real {ω | p ω} = ∑ ω, if p ω then μ.real {ω} else 0 := by
  rw [← sum_filter,sum_measureReal_singleton]; simp

/-- Exact semantics of the executable sum. -/
theorem weigh {J : Type*} [Fintype J] [DecidableEq J]
    b :
    rationalEventProbability J q b =
      (colLaw J (rationalParameter q h0 h1)).real {x | b fun j => decide (x j)} := by
  rw [finite_mass,rationalEventProbability]
  push_cast
  apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.propEquivBool.symm)
  intro v
  simp [Equiv.propEquivBool,measureReal_def,colLaw,Measure.pi_singleton,ENNReal.toReal_prod]
  split
  · push_cast
    apply prod_congr rfl
    intro j _
    cases v j <;> simp [ambientCoordLaw,rationalParameter]
  · norm_num

theorem mol_count (n) : Fintype.card (Molecule n) ≤ 2^(n+1) := by
  simp [Molecule,Word]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^(i+1))]
  simp [pow_succ,← sum_mul,Nat.geomSum_eq]

def far {n} (K : ℕ) (S : Finset (Molecule n)) := ∃ x ∈ S, K < molLength x

theorem esc_iff (hn : 2 ≤ n) (f) : Esc n f ↔ far n (box (2*n) 2 f) := by
  simp [escape hn,Reach,far,and_comm]

namespace Model

def live := infiniteSplitPi a {ω | ReversibleUnbounded 2 (d.field ω)}

def exit K := infiniteSplitPi a {ω | Esc K (d.field ω)}

theorem ordered_live : staticSurvival = ordered.live := by
  ext a
  exact (MeasurableEquiv.curry W ℕ Prop).measurableEmbedding.map_apply _ _

def eval K := rationalEventProbability (d.J (2*(K+2))) q
  (fun x => splitEscapeBool _ (K+2) (x ∘ d.proj))

def acquire n L q := rationalEventProbability (d.J n) q
  (fun x => splitSeedBool n L (x ∘ d.proj))

theorem eval_eq K :
    d.eval q K = (d.exit (rationalParameter q h0 h1) (K+2)).toReal := by
  rw [eval,weigh q h0 h1,d.read]
  unfold exit
  congr 2
  ext ω
  rw [Set.mem_ofPred,esc_iff (by omega),← read_full,project]
  simp [splitEscapeBool,far,active]

def coeff r := (Fintype.card (d.J (sparseWitnessCap r))).choose r

theorem sparse r : (d.live a).toReal ≤ d.coeff r * a^r := by
  rw [coeff,← card_univ,← card_powersetCard]
  apply cover (μ := infiniteSplitPi a) _ (fun T => success (T.image d.addr))
  · intro ω h
    obtain ⟨x,hx,hl⟩ := (esc_iff (n := 2^(r+1)+2) (by simp) _).mp (h _)
    rw [← d.read_full] at hx
    obtain ⟨T,_,ht,hs⟩ := d.history _ r _ x (mem_filter.mpr ⟨mem_univ _,_,hx⟩) (by omega)
    refine ⟨T,mem_powersetCard.mpr ⟨subset_univ _,ht⟩,?_⟩
    simp [success,funext_iff,-Prod.forall]
    erw [Finset.forall_mem_image]
    simpa [Finset.subset_iff] using! hs
  · intro T ht
    rw [prob_success,card_image_of_injective _ d.addr_inj,(mem_powersetCard.mp ht).2]

/-! ## Uniform error and flatness -/

variable (ε : ℚ) (hε : 0 < ε)

def cap :=
  let L := d.seed q hq h1 (precisionIndex ε)
  recordCap L (recordIndex q hq h1 L ε hε)

theorem uniform (a : I) (ha : rationalParameter q hq.le h1 ≤ a) :
    (d.exit a (d.cap q hq h1 ε hε)).toReal ≤ (d.live a).toReal + ε/2 := by
  let m := precisionIndex ε
  let L := d.seed q hq h1 m
  let r := recordIndex q hq h1 L ε hε
  let B := recordCap L r
  have hm : 0 < m := Nat.succ_pos _
  have low : 1/(m:ℝ)^2 ≤ ε/4 := by
    field_simp
    norm_cast
    have := (div_le_iff₀ hε).mp (Nat.le_ceil (4/ε))
    simp [m,precisionIndex]; nlinarith
  have bad : chance a {ω | ∃ x : Molecule (L-1), ω ∈ d.deficit B (bits x)} ≤ ε/4 := by
    refine (cover univ (fun x : Molecule (L-1) => d.deficit B (bits x)) (by simp)
      (fun x _ => (d.repeat_bound a L r).2 _ (bits_spec x).1 (bits_spec x).2)).trans ?_
    rw [card_univ]
    have H : geometricTest _ _ _ r := Nat.find_spec _
    have h := (Rat.cast_le (K := ℝ)).mpr H.2
    push_cast at h
    apply le_trans _ h
    have ht := failure_nonneg a (L+1)
    change (q:ℝ) ≤ a at ha
    gcongr
    exact_mod_cast (mol_count (L-1)).trans (Nat.pow_le_pow_right (by decide) (by omega))
  -- On bounded samples it suffices to test a single word past the bound.
  let A K := {ω | Esc B (d.field ω) ∧ ¬Esc K (d.field ω)}
  have mono : Monotone A := by grind [Monotone,Esc]
  refine charge (μ := infiniteSplitPi a) le_rfl ((measureReal_mono (s₂ := ⋃ K, A K) ?_).trans ?_)
  · simp [Set.subset_def,A,ReversibleUnbounded,Esc,cap,B,L,r,m]
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iUnion_atTop mono)) fun K => ?_
  let w := List.replicate (K+1) true
  have hb := d.missing a q hq h1 hm ha (w := w) (by simp [w]) le_rfl
  refine (charge bad ((measureReal_mono ?_).trans hb)).trans (by linarith)
  rintro ω ⟨⟨h,g⟩,no⟩ gen
  apply g
  refine ⟨w,by simp [w],gen.extend.2 _ ?_⟩
  grind [deficit,realize,Reach.lift]

/-- Both concrete total evaluators have this definition with their own
projection, finite enumeration and effective seed. -/
def total : ℚ × ℚ :=
  if h : q = 0 then (0,0) else
    let e := d.eval q (d.cap q (lt_of_le_of_ne h0 (Ne.symm h)) h1 ε hε - 2)
    (e-ε/2,e)

theorem profile : ProfileGuarantees d.live d.exit d.total d.cap d.coeff := by
  refine ⟨?_,d.uniform,d.sparse,?_⟩
  · intro q h h1 ε he
    dsimp [total]
    split
    · subst q; simpa [rationalParameter,he] using d.sparse (rationalParameter 0 h h1) 1
    · have hp : 0 < q := by grind
      have ha := d.uniform q hp h1 ε he _ le_rfl
      push_cast
      rw [d.eval_eq q h h1,Nat.sub_add_cancel (show 2 ≤ d.cap q hp h1 ε he from (d.repeat_bound 0 _ _).1)]
      exact ⟨by linarith,measureReal_mono (μ := infiniteSplitPi _) fun _ h => h _,by linarith⟩
  · intro r ε he
    refine ⟨ε/(d.coeff (r+1)+1), by positivity, fun x hx hl => ?_⟩
    rw [lt_div_iff₀ (by positivity)] at hl
    have hx' : criticalOpenness x hx ≤ x := by
      simp [criticalOpenness]; linarith [Real.add_one_le_exp (-x)]
    refine (d.sparse (criticalOpenness x hx) (r+1)).trans_lt ?_
    have h0 := (criticalOpenness x hx).2.1
    grw [hx',pow_succ',← mul_assoc]
    gcongr; linarith

/-- Check the coefficient using only a sum of 20 numbers. -/
theorem worked (h : (a:ℝ) ≤ 1/10^20) : (staticSurvival a).toReal < 8/10^26 := by
  have hc : ordered.coeff 2 = 712483666919430 := by
    norm_num [coeff,J,sparseWitnessCap,Reaction,Word,Nat.choose_two_right]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => 2^(i+1)*i)]
    decide
  rw [ordered_live]
  refine (ordered.sparse a 2).trans_lt ?_
  have := a.2.1
  grw [h,hc]
  norm_num

end Model
end RAFCriticalWindowQuantitative
