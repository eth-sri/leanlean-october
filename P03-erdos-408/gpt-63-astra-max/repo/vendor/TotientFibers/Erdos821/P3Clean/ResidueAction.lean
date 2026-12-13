module

public import Erdos821.P3Clean.ControlledKernel

/-! The literal clean mask and the diagonal memory translation. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {F : FixedData} {J m : ℕ}

section
variable {M : ℕ}

def emptyTransfer (s : P.MemoryState M) : TransferChoice s :=
  ⟨fun _ => ∅, ⟨fun _ => ∅,
    fun _ (i : {i : Fin M // i ∈ (∅ : Finset (Fin M))}) =>
      False.elim <| Finset.notMem_empty i.val i.property⟩⟩

theorem clean_transfer_iff {s : P.MemoryState M} (c : TransferChoice s) :
    transferModeAccept .clean c ↔ c = emptyTransfer s := by
  constructor
  · intro h
    rcases c with ⟨B, A, f⟩
    have hB : B = fun _ => ∅ := funext fun g => h g |>.1
    have hA : A = fun _ => ∅ := funext fun g => h g |>.2
    subst B A
    congr 2
    funext g i
    exact False.elim <| Finset.notMem_empty i.val i.property
  · rintro rfl
    exact fun _ => ⟨rfl, rfl⟩

theorem sum_clean_transfer (s : P.MemoryState M)
    (h : TransferChoice s → Prop) (f : TransferChoice s → ℂ) :
    (∑ c : TransferChoice s, if h c ∧ transferModeAccept .clean c then f c else 0) =
      if h <| emptyTransfer s then f <| emptyTransfer s else 0 := by
  classical
  simp_rw [clean_transfer_iff]
  rw [Finset.sum_eq_single <| emptyTransfer s]
  · simp
  · grind
  · simp

end

section
variable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
  (s t : P.MemoryState <| J + F.ell)

def cleanEdgeKernel : ℂ :=
  (edgeSymmetryFactor P <| J + F.ell : ℂ) *
    ∑ π : P.Permutations (J + F.ell), ∑ τ : P.Permutations (J + F.ell),
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        if rawEdgeValid A (A.pattern v) (edgeForward i) u
            (Erdos821.S2Core.permuteActive π s) (Erdos821.S2Core.permuteActive τ t) <| emptyTransfer s then
          edgeChoiceCoefficient A n rho theta i s t ⟨π, τ, v, u, emptyTransfer s⟩
        else 0

theorem memoryEdgeKernel_clean :
    memoryEdgeKernel A n rho theta i .clean (fun _ _ _ => 1) s t =
      cleanEdgeKernel A n rho theta i s t := by
  classical
  unfold memoryEdgeKernel cleanEdgeKernel
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  simp only [edgeChoiceValid, mul_one]
  exact sum_clean_transfer s _ _

end

theorem deleteMemoryIndices_empty {g : P.Group} (z : P.Memory g) :
    deleteMemoryIndices z ∅ = z := by
  classical
  simp only [deleteMemoryIndices, Finset.sdiff_empty]
  rw [← Multiset.map_coe, Finset.coe_toList, Fin.univ_val_map]
  unfold memoryEntry
  have h (l : List <| P.Particle g) (n : ℕ) (hn : l.length = n) :
      List.ofFn (fun i : Fin n => l.get ⟨i.val, by omega⟩) = l := by
    subst n
    exact List.ofFn_get l
  rw [h z.toList z.card <| Multiset.length_toList z, Multiset.coe_toList]

theorem retrievedIndices_empty {M : ℕ} (s : P.MemoryState M) (g : P.BigGroup) :
    retrievedIndices (emptyTransfer s) g = ∅ := by
  classical
  rfl

theorem storedMemory_empty {M : ℕ} {g : P.Group} (a : Fin M → P.Prime g) :
    storedMemory a ∅ = 0 := by simp [storedMemory]

theorem rawEdgeValid_empty (A : Model F P J m) (ν : Pattern P J F.ell m)
    (forward : Bool) (u : P.Aux J) (s t : P.MemoryState <| J + F.ell) :
    rawEdgeValid A ν forward u s t (emptyTransfer s) ↔
      P.smallPhysical s.1 s.2.1 ∧ P.smallPhysical t.1 t.2.1 ∧
      ν.compatible s.2.1 t.2.1 ∧ ν.ban s.2.1 t.2.1 u ∧
      t.1 = translateSmallResidues (edgeDelta A ν forward s.2.1 u) s.1 ∧
      ∀ g : P.BigGroup,
        t.2.2 g = translateMemory (edgeDelta A ν forward s.2.1 u) (s.2.2 g) := by
  classical
  unfold rawEdgeValid
  have hr (g : P.BigGroup) :=
    retrievedIndices_empty s g
  simp only [hr]
  simp [emptyTransfer, storedMemory_empty, deleteMemoryIndices_empty, Function.Injective]

def particleTranslation (delta : ℤ) (g : P.Group) : P.Particle g ≃ P.Particle g where
  toFun := translateParticle delta
  invFun := translateParticle <| -delta
  left_inv := by
    intro z
    rcases z with ⟨p, r⟩
    simp only [translateParticle]
    congr 1
    change r + (delta : ZMod p.val) + ((-delta : ℤ) : ZMod p.val) = r
    simp
  right_inv := by
    intro z
    rcases z with ⟨p, r⟩
    simp only [translateParticle]
    congr 1
    change r + ((-delta : ℤ) : ZMod p.val) + (delta : ZMod p.val) = r
    simp

theorem translateMemory_groupMass (F : FixedData) (n : ℕ) (delta : ℤ)
    (g : P.Group) (z : P.Memory g) :
    P.groupMemoryMass F n g (translateMemory delta z) = P.groupMemoryMass F n g z := by
  classical
  have hinj : Function.Injective <| translateParticle (P := P) delta (g := g) :=
    particleTranslation delta g |>.injective
  unfold PrimeGroups.groupMemoryMass translateMemory
  simp only [Multiset.map_map]
  congr 1
  rw [Multiset.toFinset_map, Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro u _
    rw [Multiset.count_map_eq_count' _ _ hinj]
  · intro a _ b _ h
    exact hinj h

end

/-! Splitting the fixed small labels from the variable big labels. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups}

abbrev SmallLabels (P : PrimeGroups) (M : ℕ) :=
  (g : P.SmallGroup) → Fin M → P.Prime g.val

section
variable {M : ℕ}

def restrictSmall (a : P.Labels M) : SmallLabels P M := fun g => a g.val

variable (a : SmallLabels P M) (b : P.BigLabels M)

def joinLabels : P.Labels M :=
  fun g => if hg : P.big g = true then b ⟨g, hg⟩ else a ⟨g, by
    cases h : P.big g <;> simp_all⟩

theorem joinLabels_small (g : P.SmallGroup) : joinLabels a b g.val = a g := by
  simp [joinLabels, g.property]

theorem joinLabels_big (g : P.BigGroup) : joinLabels a b g.val = b g := by
  simp [joinLabels, g.property]

end

def splitLabels (P : PrimeGroups) (M : ℕ) : P.Labels M ≃ SmallLabels P M × P.BigLabels M where
  toFun a := (restrictSmall a, P.restrictBig a)
  invFun a := joinLabels a.1 a.2
  left_inv := by
    intro a
    funext g
    simp only [joinLabels, restrictSmall, PrimeGroups.restrictBig]
    split_ifs <;> rfl
  right_inv := by
    intro a
    apply Prod.ext
    · funext g
      exact joinLabels_small a.1 a.2 g
    · funext g
      exact joinLabels_big a.1 a.2 g

theorem prod_group_split {R : Type*} [CommMonoid R] (f : P.Group → R) :
    (∏ g : P.Group, f g) =
      (∏ g : P.SmallGroup, f g.val) * ∏ g : P.BigGroup, f g.val := by
  classical
  have h (g : P.Group) : ¬ P.big g = false ↔ P.big g = true := by
    cases P.big g <;> simp
  let e :=
    Equiv.subtypeEquivRight h
  have he : (∏ g : {g : P.Group // ¬ P.big g = false}, f g.val) =
      ∏ g : P.BigGroup, f g.val := Fintype.prod_equiv e _ _ fun _ => rfl
  rw [← Fintype.prod_subtype_mul_prod_subtype (P.big · = false) f, he]

def smallPrefixProduct {M : ℕ} (J : ℕ) (hJM : J ≤ M) (a : SmallLabels P M) : ℕ :=
  ∏ g : P.SmallGroup, ∏ j : Fin J, (a g ⟨j.val, lt_of_lt_of_le j.isLt hJM⟩).val

variable {J ell m : ℕ} (ν : Pattern P J ell m)

theorem D_split (a : P.Labels <| J + ell) (u : P.Aux J) :
    ν.D a u = smallPrefixProduct J (Nat.le_add_right J ell) (restrictSmall a) *
      ν.DBig (P.restrictBig a) (fun g => u g.val) := by
  unfold Pattern.D Pattern.DBig smallPrefixProduct
  rw [prod_group_split]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  simp [ν.small g.val g.property, Pattern.slot, restrictSmall]

variable (a b : P.Labels <| J + ell)

theorem compatible_split :
    ν.compatible a b ↔
      (∀ g : P.SmallGroup, ∀ j : Fin J, a g.val (ν.slot j) = b g.val (ν.slot j)) ∧
        ν.matchesBig (P.restrictBig a) (P.restrictBig b) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro g j
      apply h g.val <| ν.slot j
      exact ⟨j, rfl, by simp [ν.small g.val g.property]⟩
    · intro g i hi
      exact h g.val i hi
  · rintro ⟨hs, hb⟩ g i hi
    by_cases hg : P.big g = true
    · exact hb ⟨g, hg⟩ i hi
    · obtain ⟨j, rfl, _⟩ := hi
      exact hs ⟨g, by cases h : P.big g <;> simp_all⟩ j

theorem ban_split (u : P.Aux J) :
    ν.ban a b u ↔ ∀ g : P.BigGroup, ∀ i ∈ ν.changed g.val,
      ∀ j, u g.val i ≠ a g.val j ∧ u g.val i ≠ b g.val j := by
  constructor
  · intro h g i hi j
    exact h g.val i hi j
  · intro h g i hi j
    by_cases hg : P.big g = true
    · exact h ⟨g, hg⟩ i hi j
    · have hsmall : P.big g = false := by cases hh : P.big g <;> simp_all
      rw [ν.small g hsmall] at hi
      exact False.elim <| Finset.notMem_empty i hi

end

/-! The cutoff leaves a finite memory state space, without choosing ordered representatives. -/

section
open Erdos821.Blueprint.Graph

instance finite_bounded_multiset {α : Type*} [Finite α] (B : ℕ) :
    Finite {z : Multiset α // z.card ≤ B} := by
  let encode (z : {z : Multiset α // z.card ≤ B}) :
      (j : Fin (B + 1)) × Sym α j.val :=
    ⟨⟨z.val.card, Nat.lt_succ_of_le z.property⟩, ⟨z.val, rfl⟩⟩
  apply Finite.of_injective encode
  intro z w h
  apply Subtype.ext
  exact congrArg (fun c : (j : Fin (B + 1)) × Sym α j.val => c.2.val) h

end

/-! Unit character factors can be absorbed into the ideal frequency. -/

section
open Erdos821.Blueprint.Graph

theorem phase_nat_mul (theta : ℝ) (n : ℕ) :
    phase (theta * n) = phase theta ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exists_phase_of_norm_one (z : ℂ) (h : ‖z‖ = 1) :
    ∃ theta : ℝ, phase theta = z := by
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have hpi := ne_of_gt <| mul_pos two_pos Real.pi_pos
  unfold phase
  have hc : (2 : ℂ) * (Real.pi : ℂ) * ((z.arg / (2 * Real.pi) : ℝ) : ℂ) = (z.arg : ℂ) := by
    exact_mod_cast (mul_div_cancel₀ _ hpi)
  rw [hc]
  simpa only [h, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

theorem character_nsmul_phase {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (d : G) :
    ∃ theta : ℝ, ∀ n : ℕ, ψ (n • d) = phase (theta * n) := by
  obtain ⟨theta, ht⟩ := exists_phase_of_norm_one (ψ d) <| ψ.norm_apply d
  refine ⟨theta, ?_⟩
  intro n
  rw [AddChar.map_nsmul_eq_pow, ← ht, phase_nat_mul]

theorem imaginaryPower_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (zeta : ℝ) :
    imaginaryPower (a * b) zeta = imaginaryPower a zeta * imaginaryPower b zeta := by
  unfold imaginaryPower
  rw [Nat.cast_mul, Real.log_mul (by positivity)
    <| by positivity, ← Complex.exp_add]
  congr 1
  push_cast
  ring

end

/-! A finite permutation generates a cyclic residue-translation action. -/

section
variable {V : Type*}

abbrev TranslationCycle (e : Equiv.Perm V) := Additive <| Subgroup.zpowers e

instance translationCycleAddCommGroup (e : Equiv.Perm V) : AddCommGroup <| TranslationCycle e := by
  letI : CommGroup <| Subgroup.zpowers e := IsCyclic.commGroup
  infer_instance

variable (e : Equiv.Perm V)

def cycleAct (r : TranslationCycle e) : V ≃ V := r.toMul.val

def cycleStep : TranslationCycle e :=
  Additive.ofMul ⟨e, Subgroup.mem_zpowers e⟩

theorem cycleAct_add (r d : TranslationCycle e) (v : V) :
    cycleAct e (r + d) v = cycleAct e d (cycleAct e r v) := by
  have h : r + d = d + r := add_comm _ _
  rw [h]
  rfl

theorem cycleAct_step_zsmul (n : ℤ) :
    cycleAct e (n • cycleStep e) = e ^ n := rfl

variable (weight : V → ℝ) (h : ∀ v, weight (e v) = weight v)
include h

theorem weight_perm_zpow (n : ℤ) (v : V) : weight ((e ^ n) v) = weight v := by
  have hp (n : ℕ) (v : V) : weight ((e ^ n) v) = weight v := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ']
      exact h _ |>.trans hn
  have hi (v : V) : weight (e.symm v) = weight v := by
    simpa only [Equiv.apply_symm_apply] using h (e.symm v) |>.symm
  have hpi (n : ℕ) (v : V) : weight ((e.symm ^ n) v) = weight v := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ']
      exact hi _ |>.trans hn
  cases n with
  | ofNat n => exact hp n v
  | negSucc n => exact hpi (n + 1) v

theorem cycleAct_preserves_weight (r : TranslationCycle e) (v : V) :
    weight (cycleAct e r v) = weight v := by
  obtain ⟨n, hn⟩ := r.toMul.property
  change weight (r.toMul.val v) = weight v
  rw [← hn]
  exact weight_perm_zpow e weight h n v

end

/-! Uniform small residues and cutoff multiset memory carry a finite translation action. -/

open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {P : PrimeGroups}

abbrev PendingState (P : PrimeGroups) := P.SmallResidues × ((g : P.BigGroup) → P.Memory g.val)
def pendingSize (s : PendingState P) : ℕ := ∑ g : P.BigGroup, (s.2 g).card
abbrev CutPendingState (P : PrimeGroups) (B : ℕ) := {s : PendingState P // pendingSize s ≤ B}

instance finite_cutPendingState (P : PrimeGroups) (B : ℕ) : Finite <| CutPendingState P B := by
  let encode (s : CutPendingState P B) :
      P.SmallResidues × ((g : P.BigGroup) → {z : P.Memory g.val // z.card ≤ B}) :=
    (s.val.1, fun g => ⟨s.val.2 g, by
      exact (Finset.single_le_sum (fun h _ => Nat.zero_le ((s.val.2 h).card))
        (Finset.mem_univ g)).trans s.property⟩)
  apply Finite.of_injective encode
  intro s t h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun c => c.1) h
  · funext g
    exact congrArg (fun c => (c.2 g).val) h

section
variable (a b : ℤ) {g : P.Group} (z : P.Particle g)

theorem translateParticle_add :
    translateParticle a (translateParticle b z) = translateParticle (a + b) z := by
  rcases z with ⟨p, r⟩
  simp only [translateParticle]
  congr 1
  push_cast
  abel

theorem translateParticle_zero : translateParticle 0 z = z := by
  simp [translateParticle]

end

section
variable (a b : ℤ) {g : P.Group} (z : P.Memory g)

theorem translateMemory_add :
    translateMemory a (translateMemory b z) = translateMemory (a + b) z := by
  simp only [translateMemory, Multiset.map_map]
  congr 1
  funext p
  exact translateParticle_add a b p

theorem translateMemory_zero : translateMemory 0 z = z := by
  unfold translateMemory
  simpa only [translateParticle_zero] using Multiset.map_id' z

end

theorem translateSmallResidues_add (a b : ℤ) (y : P.SmallResidues) :
    translateSmallResidues a (translateSmallResidues b y) = translateSmallResidues (a + b) y := by
  funext g p
  simp only [translateSmallResidues]
  push_cast
  abel

theorem translateSmallResidues_zero (y : P.SmallResidues) : translateSmallResidues 0 y = y := by
  funext g p
  simp [translateSmallResidues]

section
variable (delta : ℤ) (s : PendingState P)

def translatePending : PendingState P :=
  (translateSmallResidues delta s.1, fun g => translateMemory delta <| s.2 g)

theorem translatePending_size :
    pendingSize (translatePending delta s) = pendingSize s := by
  simp only [pendingSize, translatePending, translateMemory_card]

end

theorem translatePending_add (a b : ℤ) (s : PendingState P) :
    translatePending a (translatePending b s) = translatePending (a + b) s := by
  apply Prod.ext
  · apply translateSmallResidues_add
  · funext g
    apply translateMemory_add

theorem translatePending_zero (s : PendingState P) : translatePending 0 s = s := by
  apply Prod.ext
  · exact translateSmallResidues_zero s.1
  · funext g
    apply translateMemory_zero

section
variable (B : ℕ)

def pendingTranslationEquiv (delta : ℤ) : Equiv.Perm <| CutPendingState P B where
  toFun s := ⟨translatePending delta s.val, by simpa only [translatePending_size] using s.property⟩
  invFun s := ⟨translatePending (-delta) s.val, by simpa only [translatePending_size] using s.property⟩
  left_inv := by
    intro s
    apply Subtype.ext
    exact translatePending_add (-delta) delta s.val |>.trans
      <| by simpa only [neg_add_cancel] using translatePending_zero s.val
  right_inv := by
    intro s
    apply Subtype.ext
    exact translatePending_add delta (-delta) s.val |>.trans
      <| by simpa only [add_neg_cancel] using translatePending_zero s.val

theorem pendingTranslationEquiv_add (a b : ℤ) :
    pendingTranslationEquiv (P := P) B (a + b) =
      pendingTranslationEquiv B a * pendingTranslationEquiv B b := by
  apply Equiv.ext
  intro s
  apply Subtype.ext
  exact translatePending_add a b s.val |>.symm

theorem pendingTranslationEquiv_zero :
    pendingTranslationEquiv (P := P) B 0 = 1 := by
  apply Equiv.ext
  intro s
  apply Subtype.ext
  exact translatePending_zero s.val

def pendingTranslationHom : ℤ →+ Additive (Equiv.Perm <| CutPendingState P B) where
  toFun delta := Additive.ofMul <| pendingTranslationEquiv B delta
  map_zero' := congrArg Additive.ofMul <| pendingTranslationEquiv_zero B
  map_add' a b := congrArg Additive.ofMul <| pendingTranslationEquiv_add B a b

theorem pendingTranslationEquiv_zpow (delta : ℤ) :
    pendingTranslationEquiv (P := P) B delta = pendingTranslationEquiv B 1 ^ delta := by
  have hh := congrArg Additive.toMul <| pendingTranslationHom (P := P) B |>.map_zsmul delta 1
  simpa [zsmul_eq_mul, pendingTranslationHom, toMul_zsmul] using hh

end

variable (F : FixedData) (n : ℕ) (delta : ℤ) (s : PendingState P)

def pendingMass : ℝ :=
  (Fintype.card P.SmallResidues : ℝ)⁻¹ *
    ∏ g : P.BigGroup, P.groupMemoryMass F n g.val (s.2 g)

theorem pendingMass_translate :
    pendingMass F n (translatePending delta s) = pendingMass F n s := by
  simp only [pendingMass, translatePending, translateMemory_groupMass]

end Erdos821.P3Clean
