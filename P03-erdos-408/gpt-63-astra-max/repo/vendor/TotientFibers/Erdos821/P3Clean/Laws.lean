module

public import Erdos821.P3Clean.ResidueAction

/-! Equivalence and cutoff-subtype transport for finite-support norms. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph

theorem normBound_equiv {alpha beta : Type*} (mass : alpha → ℝ)
    (K : alpha → alpha → ℂ) (C : ℝ) (e : beta ≃ alpha) (hK : NormBound mass K C) :
    NormBound (fun b => mass <| e b) (fun a b => K (e a) <| e b) C := by
  classical
  intro s t f g
  have h := hK (s.map e.toEmbedding) (t.map e.toEmbedding)
    (fun a => f <| e.symm a) fun b => g <| e.symm b
  simpa using h

theorem normBound_subtype_project {alpha : Type*} (mass : alpha → ℝ)
    (K : alpha → alpha → ℂ) (keep : alpha → Prop) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hK : NormBound (fun a : {a // keep a} => mass a.val) (fun a b => K a.val b.val) C) :
    NormBound mass (projectKernel keep K) C := by
  classical
  intro s t f g
  have h := hK (s.subtype keep) (t.subtype keep) (fun a => f a.val) fun b => g b.val
  rw [Finset.sum_subtype_eq_sum_filter fun a => mass a * ‖f a‖ ^ 2,
    Finset.sum_subtype_eq_sum_filter fun b => mass b * ‖g b‖ ^ 2] at h
  have hform : (∑ a ∈ s.subtype keep, ∑ b ∈ t.subtype keep,
      (mass a.val : ℂ) * star (f a.val) * K a.val b.val * g b.val) =
      ∑ a ∈ s.filter keep, ∑ b ∈ t.filter keep,
        (mass a : ℂ) * star (f a) * K a b * g b := by
    have hi (a : alpha) : (∑ b ∈ t.subtype keep,
        (mass a : ℂ) * star (f a) * K a b.val * g b.val) =
        ∑ b ∈ t.filter keep, (mass a : ℂ) * star (f a) * K a b * g b :=
      Finset.sum_subtype_eq_sum_filter fun b => (mass a : ℂ) * star (f a) * K a b * g b
    simp only [hi]
    exact Finset.sum_subtype_eq_sum_filter
      fun a => ∑ b ∈ t.filter keep, (mass a : ℂ) * star (f a) * K a b * g b
  rw [hform] at h
  have he : (∑ a ∈ s, ∑ b ∈ t,
      (mass a : ℂ) * star (f a) * projectKernel keep K a b * g b) =
      ∑ a ∈ s.filter keep, ∑ b ∈ t.filter keep,
        (mass a : ℂ) * star (f a) * K a b * g b := by
    simp only [Finset.sum_filter, projectKernel]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : keep a
    · grind
    · simp [ha]
  rw [he]
  have hs : (∑ a ∈ s.filter keep, mass a * ‖f a‖ ^ 2) ≤ ∑ a ∈ s, mass a * ‖f a‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun a _ _ => mul_nonneg (hm a) <| sq_nonneg _
  exact h.trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) hC)
    (Real.sqrt_le_sqrt <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun b _ _ => mul_nonneg (hm b) <| sq_nonneg _) (Real.sqrt_nonneg _)
    <| mul_nonneg hC <| Real.sqrt_nonneg _

end

/-! The norm consequence of an exact conditioned bilinear-form identity. -/

section
open Erdos821.Blueprint.Graph

theorem normBound_conditioned_form {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]
    (mass : α → ℝ) (targetMass : β → ℝ) (K : α → α → ℂ)
    (H : δ → β → β → ℂ) (P : δ → (α → ℂ) → β → ℂ) (C S : ℝ)
    (hm : ∀ b, 0 ≤ targetMass b) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hH : ∀ d, NormBound targetMass (H d) C)
    (hP : ∀ f, (∑ d, ∑ b, targetMass b * ‖P d f b‖ ^ 2) ≤
      S * ∑ a, mass a * ‖f a‖ ^ 2)
    (hform : ∀ f g,
      (∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b) =
        ∑ d, ∑ a, ∑ b, (targetMass a : ℂ) * star (P d f a) * H d a b * P d g b) :
    NormBound mass K <| C * S := by
  apply normBound_iff_univ _ _ _ |>.mpr
  intro f g
  rw [hform]
  have h := sum_fibre_forms_bound targetMass H C hm hC hH
    (P · f) (P · g)
  have hbound := h.trans <| mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt <| hP f) hC)
    (Real.sqrt_le_sqrt <| hP g) (Real.sqrt_nonneg _)
    <| mul_nonneg hC <| Real.sqrt_nonneg _
  rw [Real.sqrt_mul hS, Real.sqrt_mul hS] at hbound
  grind

end

/-! Endpoint reindexing and finite convex averaging for the clean symmetrizations. -/

section
open Erdos821.Blueprint.Graph

theorem normBound_relabel {α : Type*} (mass : α → ℝ)
    (K : α → α → ℂ) (C : ℝ) (hK : NormBound mass K C) (e d : α ≃ α)
    (he : ∀ a, mass (e a) = mass a) (hd : ∀ a, mass (d a) = mass a) :
    NormBound mass (fun a b => K (e a) <| d b) C := by
  classical
  intro s t f g
  simpa only [Finset.sum_map, Equiv.toEmbedding_apply,
    e.symm_apply_apply, d.symm_apply_apply, he, hd] using (hK (s.map e.toEmbedding) (t.map d.toEmbedding)
      (fun a => f <| e.symm a) fun b => g <| d.symm b)

theorem normBound_convex_sum {α β : Type*} [Fintype β]
    (mass : α → ℝ) (K : β → α → α → ℂ) (w : β → ℝ) (C : ℝ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hK : ∀ j, NormBound mass (K j) C) :
    NormBound mass (fun a b => ∑ j, (w j : ℂ) * K j a b) C := by
  intro s t f g
  have hform : (∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) *
      (∑ j, (w j : ℂ) * K j a b) * g b) =
      ∑ j, (w j : ℂ) * ∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * K j a b * g b := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext a
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hform]
  calc
    _ ≤ ∑ j, w j * ‖∑ a ∈ s, ∑ b ∈ t,
        (mass a : ℂ) * star (f a) * K j a b * g b‖ :=
      le_of_le_of_eq (norm_sum_le _ _) <| by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| hw _]
    _ ≤ ∑ j, w j * (C * Real.sqrt (∑ a ∈ s, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (∑ b ∈ t, mass b * ‖g b‖ ^ 2)) := by
      bound
    _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]

end

/-! Probability normalization of the original auxiliary laws. -/

section
open Erdos821.Blueprint.Graph
variable {P : PrimeGroups}

section
variable (g : P.Group)

theorem V_pos_of_prime (p : P.Prime g) : 0 < P.V g := by
  unfold PrimeGroups.V
  apply Finset.sum_pos'
  · simp
  · refine ⟨p.val, p.property, ?_⟩
    exact inv_pos.mpr <| by exact_mod_cast P.prime g p.val p.property |>.pos

theorem mu_pos (p : P.Prime g) : 0 < P.mu g p := by
  exact inv_pos.mpr <| mul_pos (V_pos_of_prime g p)
    <| by exact_mod_cast P.prime g p.val p.property |>.pos

theorem mu_sum (hV : P.V g ≠ 0) : (∑ p : P.Prime g, P.mu g p) = 1 := by
  classical
  have hsum : (∑ p : P.Prime g, (p.val : ℝ)⁻¹) = P.V g := by
    symm
    exact Finset.sum_subtype (P.primes g) (fun _ => Iff.rfl) fun p => (p : ℝ)⁻¹
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, hsum, mul_inv_cancel₀ hV]

end

theorem bigAuxMass_sum {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) : (∑ u : P.BigAux J, ν.bigAuxMass u) = 1 := by
  classical
  unfold Pattern.bigAuxMass
  rw [← Fintype.prod_sum fun (g : P.BigGroup) (a : Fin J → P.Prime g.val) =>
    ∏ i, P.mu g.val (a i)]
  simp only [← Fintype.prod_sum]
  simp only [mu_sum _ <| hV _, Finset.prod_const_one]

end

/-! Recover a conditioned bilinear form from an entrywise matrix factorization. -/

section
open Erdos821.Blueprint.Graph

section
variable {α β : Type*} [Fintype α] (B : β → α → ℂ)

def finiteLinearMap (f : α → ℂ) (y : β) : ℂ :=
  ∑ a, B y a * f a

theorem finiteLinearMap_form_entry (mass : β → ℝ) (H : β → β → ℂ)
    (f g : α → ℂ) (y z : β) :
    (mass y : ℂ) * star (finiteLinearMap B f y) * H y z * finiteLinearMap B g z =
      ∑ a, ∑ b, star (f a) * ((mass y : ℂ) * star (B y a) * H y z * B z b) * g b := by
  simp only [finiteLinearMap, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end

variable {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ] (mass : α → ℝ) (targetMass : β → ℝ)
  (K : α → α → ℂ) (H : δ → β → β → ℂ) (B : δ → β → α → ℂ) (C S : ℝ) (hm : ∀ y, 0 ≤ targetMass y)
  (hC : 0 ≤ C) (hS : 0 ≤ S) (hH : ∀ d, NormBound targetMass (H d) C)
  (hB : ∀ f, (∑ d, ∑ y, targetMass y * ‖finiteLinearMap (B d) f y‖ ^ 2) ≤
    S * ∑ a, mass a * ‖f a‖ ^ 2)
  (hentry : ∀ a b, (mass a : ℂ) * K a b =
    ∑ d, ∑ y, ∑ z, (targetMass y : ℂ) * star (B d y a) * H d y z * B d z b)
include hentry

theorem matrixSandwich_form (f g : α → ℂ) :
    (∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b) =
      ∑ d, ∑ y, ∑ z, (targetMass y : ℂ) *
        star (finiteLinearMap (B d) f y) * H d y z * finiteLinearMap (B d) g z := by
  have he (a b : α) : (mass a : ℂ) * star (f a) * K a b * g b =
      ∑ d, ∑ y, ∑ z, star (f a) *
        ((targetMass y : ℂ) * star (B d y a) * H d y z * B d z b) * g b := by
    trans star (f a) * ((mass a : ℂ) * K a b) * g b
    · ring
    · rw [hentry]; simp only [Finset.mul_sum, Finset.sum_mul]
  simp only [he, finiteLinearMap_form_entry]
  calc
    _ =
        ∑ a, ∑ d, ∑ y, ∑ z, ∑ b, star (f a) *
          ((targetMass y : ℂ) * star (B d y a) * H d y z * B d z b) * g b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]

include hm hC hS hH hB in
theorem normBound_matrixSandwich :
    NormBound mass K <| C * S := normBound_conditioned_form mass targetMass K H
    (fun d => finiteLinearMap <| B d) C S hm hC hS hH hB
    <| matrixSandwich_form mass targetMass K H B hentry

end

/-! Active-list permutations preserve the literal memory measure. -/

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
variable {P : PrimeGroups}

theorem smallPhysical_act {M : ℕ} (π : P.Permutations M)
    (y : P.SmallResidues) (a : P.Labels M) :
    P.smallPhysical y (P.act π a) ↔ P.smallPhysical y a := by
  constructor
  · intro h g
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hh : P.act π a g.val (π g.val |>.symm i) =
          P.act π a g.val (π g.val |>.symm j) := by
        simpa only [PrimeGroups.act, Equiv.apply_symm_apply] using hij
      have hi := congrArg (π g.val) <| h g |>.1 hh
      simpa using hi
    · intro i
      obtain ⟨j, rfl⟩ := π g.val |>.surjective i
      exact h g |>.2 j
  · intro h g
    refine ⟨?_, ?_⟩
    · intro i j hij
      exact π g.val |>.injective <| h g |>.1 hij
    · intro i
      exact h g |>.2 <| π g.val i

theorem memoryMass_permuteActive (F : FixedData) (J n : ℕ)
    (π : P.Permutations <| J + F.ell) (s : P.MemoryState <| J + F.ell) :
    P.memoryMass F J n (Erdos821.S2Core.permuteActive π s) = P.memoryMass F J n s := by
  classical
  have ha : (∏ g : P.BigGroup, ∏ i : Fin (J + F.ell),
      tiltedMu F P n g.val (P.act π s.2.1 g.val i)) =
      ∏ g : P.BigGroup, ∏ i : Fin (J + F.ell), tiltedMu F P n g.val (s.2.1 g.val i) := by
    apply Finset.prod_congr rfl
    intro g _
    exact Equiv.prod_comp (π g.val) fun i => tiltedMu F P n g.val <| s.2.1 g.val i
  simp only [PrimeGroups.memoryMass, Erdos821.S2Core.permuteActive, smallPhysical_act, ha]

end

/-! Sparse coefficients for conditioning a finite fibre at each residue state. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

section
variable {X Y D : Type*}

def fibreCoefficient (s : Y → Finset X) (p : X → D) (c : Y → ℂ)
    (d : D) (y : Y) (a : X × Y) : ℂ :=
  if y = a.2 ∧ a.1 ∈ s a.2 ∧ p a.1 = d then c a.2 else 0

theorem finiteLinearMap_fibre [Fintype X] [Fintype Y]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (d : D) (f : X × Y → ℂ) (y : Y) :
    finiteLinearMap (fibreCoefficient s p c d) f y =
      c y * ∑ x ∈ s y |>.filter (p · = d), f (x, y) := by
  classical
  simp only [finiteLinearMap, Fintype.sum_prod_type, fibreCoefficient]
  simp [ite_and, mul_ite, ite_mul, Finset.sum_ite_mem, Finset.mul_sum, Finset.sum_filter]

theorem fibre_entry_sum [Fintype Y] [Fintype D]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (mass : Y → ℝ)
    (H : D → Y → Y → ℂ) (a b : X × Y) :
    (∑ d : D, ∑ y : Y, ∑ z : Y,
      (mass y : ℂ) * star (fibreCoefficient s p c d y a) * H d y z *
        fibreCoefficient s p c d z b) =
      if a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1 then
        (mass a.2 : ℂ) * star (c a.2) * H (p a.1) a.2 b.2 * c b.2 else 0 := by
  classical
  rcases a with ⟨x, y⟩
  rcases b with ⟨w, z⟩
  simp only [fibreCoefficient]
  by_cases hx : x ∈ s y <;> by_cases hw : w ∈ s z <;> by_cases hp : p x = p w
  all_goals simp [hx, hw, hp, apply_ite, ite_and, ite_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', mul_assoc]

end

def fibreMass {X Y : Type*} (s : Y → Finset X) (m : ℝ) (mass : Y → ℝ) (a : X × Y) : ℝ :=
  if a.1 ∈ s a.2 then m * mass a.2 else 0

theorem fibreMass_entry {X Y D : Type*} [Fintype Y] [Fintype D]
    (s : Y → Finset X) (p : X → D) (c : Y → ℂ) (m : ℝ) (mass : Y → ℝ)
    (K : X × Y → X × Y → ℂ) (H : D → Y → Y → ℂ)
    (hentry : ∀ a b, (m : ℂ) * K a b =
      if a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1 then
        star (c a.2) * c b.2 * H (p a.1) a.2 b.2 else 0)
    (a b : X × Y) :
    (fibreMass s m mass a : ℂ) * K a b =
      ∑ d, ∑ y, ∑ z, (mass y : ℂ) * star (fibreCoefficient s p c d y a) *
        H d y z * fibreCoefficient s p c d z b := by
  classical
  rw [fibre_entry_sum]
  by_cases ha : a.1 ∈ s a.2
  · simp only [fibreMass, ite_eq_left ha, Complex.ofReal_mul]
    grind
  · simp [fibreMass, ha]

theorem fibreMass_energy {X Y : Type*} [Fintype X] [Fintype Y]
    (s : Y → Finset X) (m : ℝ) (mass : Y → ℝ) (f : X × Y → ℂ) :
    (∑ a : X × Y, fibreMass s m mass a * ‖f a‖ ^ 2) =
      ∑ y : Y, mass y * (m * ∑ x ∈ s y, ‖f (x, y)‖ ^ 2) := by
  classical
  simp only [Fintype.sum_prod_type, fibreMass]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D] (s : Y → Finset X) (p : X → D)
  (c : Y → ℂ)

theorem fibre_energy_bound (m S : ℝ) (mass : Y → ℝ)
    (hm : ∀ y, 0 ≤ mass y)
    (hper : ∀ y (f : X → ℂ),
      (∑ d : D, ‖c y * ∑ x ∈ s y |>.filter (p · = d), f x‖ ^ 2) ≤
        S * (m * ∑ x ∈ s y, ‖f x‖ ^ 2)) (f : X × Y → ℂ) :
    (∑ d : D, ∑ y : Y, mass y * ‖finiteLinearMap (fibreCoefficient s p c d) f y‖ ^ 2) ≤
      S * ∑ a : X × Y, fibreMass s m mass a * ‖f a‖ ^ 2 := by
  classical
  rw [fibreMass_energy, Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  simp only [finiteLinearMap_fibre]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hper y fun x => f (x, y)) (hm y) |>.trans_eq <| by ring

theorem normBound_fibreSandwich (m : ℝ) (mass : Y → ℝ)
    (K : X × Y → X × Y → ℂ) (H : D → Y → Y → ℂ) (C S : ℝ)
    (hm : ∀ y, 0 ≤ mass y) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hH : ∀ d, NormBound mass (H d) C)
    (hper : ∀ y (f : X → ℂ),
      (∑ d : D, ‖c y * ∑ x ∈ s y |>.filter (p · = d), f x‖ ^ 2) ≤
        S * (m * ∑ x ∈ s y, ‖f x‖ ^ 2))
    (hentry : ∀ a b, (m : ℂ) * K a b =
      if a.1 ∈ s a.2 ∧ b.1 ∈ s b.2 ∧ p a.1 = p b.1 then
        star (c a.2) * c b.2 * H (p a.1) a.2 b.2 else 0) :
    NormBound (fibreMass s m mass) K <| C * S := by
  apply normBound_matrixSandwich _ mass K H (fibreCoefficient s p c) C S hm hC hS hH
  · apply fibre_energy_bound <;> assumption
  · apply fibreMass_entry <;> assumption

end Erdos821.P3Clean
