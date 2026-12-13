module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Erdos821.S2.FullNormTask
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

namespace Erdos821.S2Empty

section

/-- A finite product sum factors into the product of its one-coordinate sums. -/
theorem sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype <| β i] [∀ i, DecidableEq <| β i] {R : Type*} [CommSemiring R]
    (f : ∀ i, β i → R) :
    (∑ x : ∀ i, β i, ∏ i, f i (x i)) = ∏ i, ∑ b, f i b := by
  classical
  calc
    _ = ∑ x ∈ Fintype.piFinset fun i => (Finset.univ : Finset (β i)),
        ∏ i, f i (x i) := rfl
    _ = _ := by
      rw [← Finset.prod_univ_sum (fun i => (Finset.univ : Finset (β i))) f]

/-- Prescribing zero on selected coordinates leaves exactly the unconstrained
complementary coordinates. -/
def zeroCoordinatesEquiv {α : Type*} [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype <| β a] [∀ a, DecidableEq <| β a] [∀ a, Zero <| β a]
    (S : α → Prop) [DecidablePred S] :
    {x : (a : α) → β a // ∀ a, S a → x a = 0} ≃
      (∀ a : {a : α // ¬ S a}, β a.1) where
  toFun x := Equiv.piEquivPiSubtypeProd S β x.1 |>.2
  invFun z := ⟨Equiv.piEquivPiSubtypeProd S β |>.symm ((fun _ => 0), z), by
    intro a ha
    simp [Equiv.piEquivPiSubtypeProd, ha]
  ⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    by_cases ha : S a
    · simp [Equiv.piEquivPiSubtypeProd, ha, x.2 a ha]
    · simp [Equiv.piEquivPiSubtypeProd, ha]
  right_inv z := by
    funext a
    simp [Equiv.piEquivPiSubtypeProd, a.2]

open Erdos821.Blueprint.Graph

theorem sum_zeroCoordinates {α : Type*} [DecidableEq α] [Fintype α]
    {β : α → Type*} [∀ a, Fintype <| β a] [∀ a, DecidableEq <| β a] [∀ a, Zero <| β a]
    (S : α → Prop) [DecidablePred S] :
    (∑ x : (a : α) → β a,
      if ∀ a, S a → x a = 0 then (1 : ℝ) else 0) =
      ∏ a : {a : α // ¬ S a}, (Fintype.card <| β a.1 : ℝ) := by
  classical
  let C : ((a : α) → β a) → Prop := fun x => ∀ a, S a → x a = 0
  have hcard : (Finset.univ.filter C).card = Fintype.card {x : (a : α) → β a // C x} := Fintype.card_of_subtype (Finset.univ.filter C) (by intro x; simp) |>.symm
  calc
    _ = (Finset.univ.filter C |>.card : ℝ) := by simp [C]
    _ = (Fintype.card {x : (a : α) → β a // C x} : ℝ) := by exact_mod_cast hcard
    _ = (Fintype.card ((a : {a : α // ¬ S a}) → β a.1) : ℝ) := by
      exact_mod_cast Fintype.card_congr <| zeroCoordinatesEquiv S
  simp [Fintype.card_pi]

variable (P : PrimeGroups) (g : P.Group) (M : ℕ)

/-- Distinct selected primes impose independent zero-residue conditions. -/
theorem group_zeroAverage_eq
    (a : Fin M → P.Prime g) (ha : Function.Injective a) :
    (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ)⁻¹ *
      (∑ y : (p : P.Prime g) → ZMod p.val,
        if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
      ∏ i : Fin M, (a i |>.val : ℝ)⁻¹ := by
  classical
  let S := fun p => ∃ i, a i = p
  have hcond (y : (p : P.Prime g) → ZMod p.val) :
      (∀ p, S p → y p = 0) ↔ ∀ i, y (a i) = 0 := by
    constructor
    · intro h i
      exact h (a i) ⟨i, rfl⟩
    · intro h p hp
      obtain ⟨i, rfl⟩ := hp
      exact h i
  have hcount' :
      (∑ y : (p : P.Prime g) → ZMod p.val,
        if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
        ∏ p : {p : P.Prime g // ¬ S p},
          (Fintype.card <| ZMod p.val : ℝ) := by
    simpa only [hcond] using (sum_zeroCoordinates (α := P.Prime g)
        (β := fun p => ZMod p.val) S)
  let e : Fin M ≃ {p : P.Prime g // S p} :=
    { toFun := fun i => ⟨a i, (show S (a i) from ⟨i, rfl⟩)⟩
      invFun := fun p => Classical.choose p.property
      left_inv := fun i =>
        ha <| Classical.choose_spec <| show ∃ j, a j = a i from ⟨i, rfl⟩
      right_inv := fun p => by
        apply Subtype.ext
        exact Classical.choose_spec p.property }
  have hsel :
      (∏ p : {p : P.Prime g // S p}, (p.val.val : ℝ)) =
        ∏ i : Fin M, (a i |>.val : ℝ) := by
    symm
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  have hsplit :
      (∏ p : {p : P.Prime g // S p}, (p.val.val : ℝ)) *
        ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) =
          ∏ p : P.Prime g, (p.val : ℝ) := by
    have h := Fintype.prod_subtype_mul_prod_subtype S
      fun p => (Fintype.card <| ZMod p.val : ℝ)
    simpa using h
  have hcard :
      (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ) =
        (∏ i : Fin M, (a i |>.val : ℝ)) *
          ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) := by
    calc
      _ = ∏ p : P.Prime g, (Fintype.card <| ZMod p.val : ℝ) := by simp [Fintype.card_pi]
      _ = ∏ p : P.Prime g, (p.val : ℝ) := by simp
    rw [← hsplit, hsel]
  have hcomp : 0 < ∏ p : {p : P.Prime g // ¬ S p}, (p.val.val : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast P.prime g p.val.val p.val.property |>.pos
  have hlist : 0 < ∏ i : Fin M, (a i |>.val : ℝ) := by
    apply Finset.prod_pos
    intro i hi
    exact_mod_cast P.prime g (a i).val (a i).property |>.pos
  rw [hcount', hcard]
  simp only [ZMod.card]
  rw [Finset.prod_inv_distrib]
  field_simp [hcomp.ne', hlist.ne']

/-- The physical small-label restriction has total normalized mass at most one. -/
theorem local_small_group_mass_le_one (hV : 0 < P.V g) :
    (Fintype.card ((p : P.Prime g) → ZMod p.val) : ℝ)⁻¹ *
      P.V g ^ (-(M : ℤ)) *
        (∑ a : Fin M → P.Prime g, ∑ y : (p : P.Prime g) → ZMod p.val,
          if Function.Injective a ∧ (∀ i, y (a i) = 0) then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let Y := (p : P.Prime g) → ZMod p.val
  let cardY := (Fintype.card Y : ℝ)
  have hcardNat : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have hcard : 0 < cardY := by simpa [cardY] using hcardNat
  have havg (a : Fin M → P.Prime g) (ha : Function.Injective a) :
      ∑ y : Y, (if (∀ i, y (a i) = 0) then (1 : ℝ) else 0) =
        cardY * ∏ i : Fin M, (a i |>.val : ℝ)⁻¹ := by
    have h' : (Fintype.card Y : ℝ)⁻¹ *
        (∑ y : Y, if ∀ i, y (a i) = 0 then (1 : ℝ) else 0) =
          ∏ i : Fin M, (a i |>.val : ℝ)⁻¹ := by
      simpa [Y] using (group_zeroAverage_eq P g M a ha)
    trans (Fintype.card Y : ℝ) *
          ((Fintype.card Y : ℝ)⁻¹ *
            ∑ y : Y, (if (∀ i, y (a i) = 0) then (1 : ℝ) else 0))
    · field_simp [hcard.ne']
    · rw [h']
  have hsum :
      (∑ a : Fin M → P.Prime g, ∑ y : Y,
        if Function.Injective a ∧ (∀ i, y (a i) = 0) then (1 : ℝ) else 0) =
      cardY * ∑ a : Fin M → P.Prime g,
        if Function.Injective a then ∏ i : Fin M, (a i |>.val : ℝ)⁻¹ else 0 := by
    calc
      _ = ∑ a : Fin M → P.Prime g,
          if ha : Function.Injective a then
            ∑ y : Y, if ∀ i, y (a i) = 0 then (1 : ℝ) else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases ha : Function.Injective a <;> simp [ha]
      _ = ∑ a : Fin M → P.Prime g,
          if ha : Function.Injective a then
            cardY * ∏ i : Fin M, (a i |>.val : ℝ)⁻¹
          else 0 := by
        grind
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        simp
  have hVeq : (∑ p : P.Prime g, (p.val : ℝ)⁻¹) = P.V g := by
    change (∑ p : P.primes g, (p : ℝ)⁻¹) = ∑ p ∈ P.primes g, (p : ℝ)⁻¹
    exact Finset.sum_coe_sort (P.primes g) fun p => (p : ℝ)⁻¹
  have hlabels :
      (∑ a : Fin M → P.Prime g,
        if Function.Injective a then ∏ i : Fin M, (a i |>.val : ℝ)⁻¹ else 0) ≤
        P.V g ^ M := by
    calc
      _ ≤ ∑ a : Fin M → P.Prime g, ∏ i : Fin M, (a i |>.val : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : Function.Injective a
        · simp [ha]
        · simp only [ite_eq_right ha]
          positivity
      _ = _ := by
        calc
          _ = ∏ i : Fin M, P.V g := Eq.trans (sum_pi_prod fun (_ : Fin M) (p : P.Prime g) => (p.val : ℝ)⁻¹) <| by
                grind
          _ = _ := by simp
  have hpow : P.V g ^ (-(M : ℤ)) = (P.V g ^ M)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  calc
    _ ≤ P.V g ^ (-(M : ℤ)) * P.V g ^ M :=
      le_of_eq_of_le (by
      grind) <| mul_le_mul_of_nonneg_left hlabels <| by positivity
    _ = 1 := by
      rw [hpow]
      exact inv_mul_cancel₀ <| pow_ne_zero _ hV.ne'

end
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

abbrev SmallLabels (P : PrimeGroups) (M : ℕ) :=
  (g : P.SmallGroup) → Fin M → P.Prime g.val

abbrev SmallLocalResidues (P : PrimeGroups) (g : P.SmallGroup) :=
  (p : P.Prime g.val) → ZMod p.val

def smallLocalGood {P : PrimeGroups} {M : ℕ} (g : P.SmallGroup)
    (y : SmallLocalResidues P g) (a : Fin M → P.Prime g.val) : Prop :=
  Function.Injective a ∧ ∀ i, y (a i) = 0

def piProductEquiv {G : Type*} {A B : G → Type*} :
    ((∀ g : G, A g) × (∀ g : G, B g)) ≃ (∀ g : G, A g × B g) where
  toFun z g := (z.1 g, z.2 g)
  invFun z := (fun g => z g |>.1, fun g => z g |>.2)
  left_inv z := by cases z; rfl
  right_inv z := by funext g; exact Prod.eta <| z g

theorem prod_indicator_forall {G : Type*} [Fintype G] [DecidableEq G]
    (p : G → Prop) [DecidablePred p] :
    (if ∀ g, p g then (1 : ℝ) else 0) = ∏ g, if p g then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∀ g, p g
  · simp [h]
  · obtain ⟨g, hg⟩ := not_forall.mp h
    simp [h, show (∏ g, if p g then (1 : ℝ) else 0) = 0 by
      apply Finset.prod_eq_zero <| Finset.mem_univ g
      simp [hg]]

section
variable (P : PrimeGroups) (M : ℕ)

theorem small_choice_sum_eq_prod :
    (∑ y : P.SmallResidues, ∑ a : SmallLabels P M,
      if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| a g then (1 : ℝ) else 0) =
    ∏ g : P.SmallGroup,
      ∑ a : Fin M → P.Prime g.val, ∑ y : SmallLocalResidues P g,
        if smallLocalGood g y a then (1 : ℝ) else 0 := by
  classical
  let A : P.SmallGroup → Type := fun g => Fin M → P.Prime g.val
  let Y := SmallLocalResidues P
  let e := piProductEquiv (G := P.SmallGroup) (A := Y) (B := A)
  let fPi : ((g : P.SmallGroup) → Y g) × ((g : P.SmallGroup) → A g) → ℝ :=
    fun z => if ∀ g : P.SmallGroup, smallLocalGood g (z.1 g) <| z.2 g then (1 : ℝ) else 0
  let f : P.SmallResidues → SmallLabels P M → ℝ := fun y a =>
    if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| a g then (1 : ℝ) else 0
  have hpair :=
    Fintype.sum_prod_type' f
  calc
    _ = ∑ z : (g : P.SmallGroup) → Y g × A g,
        if ∀ g : P.SmallGroup, smallLocalGood g (z g).1 (z g).2 then (1 : ℝ) else 0 :=
      Eq.trans hpair.symm <| Fintype.sum_equiv e fPi _ <| by intro z; rfl
    _ = ∑ z : (g : P.SmallGroup) → Y g × A g,
        ∏ g : P.SmallGroup,
          if smallLocalGood g (z g).1 (z g).2 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro z _
      exact prod_indicator_forall _
    _ = ∏ g : P.SmallGroup, ∑ z : Y g × A g,
        if smallLocalGood g z.1 z.2 then (1 : ℝ) else 0 := sum_pi_prod fun (g : P.SmallGroup) (z : Y g × A g) =>
        if smallLocalGood g z.1 z.2 then (1 : ℝ) else 0
    _ = _ := by
      apply Finset.prod_congr rfl
      intro g _
      exact Fintype.sum_prod_type_right'
        fun y => fun a : A g =>
          if smallLocalGood g y a then (1 : ℝ) else 0

abbrev BigLabels :=
  (g : P.BigGroup) → Fin M → P.Prime g.val

end

set_option maxHeartbeats 2000000 in
theorem big_label_sum_eq_prod (F : FixedData) (P : PrimeGroups) (n M : ℕ) :
    (∑ a : BigLabels P M,
      ∏ g : P.BigGroup, ∏ j : Fin M, tiltedMu F P n g.val (a g j)) =
      ∏ g : P.BigGroup,
        (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ^ M := by
  classical
  let β : P.BigGroup → Type := fun g => Fin M → P.Prime g.val
  let f : ∀ g : P.BigGroup, β g → ℝ := fun g a =>
    ∏ j : Fin M, tiltedMu F P n g.val (a j)
  calc
    _ = ∏ g : P.BigGroup, ∑ a : Fin M → P.Prime g.val,
        ∏ j : Fin M, tiltedMu F P n g.val (a j) := by
      exact sum_pi_prod (ι := P.BigGroup) (β := β) f
    _ = _ := by
      apply Finset.prod_congr rfl
      intro g _
      exact Eq.trans (sum_pi_prod (ι := Fin M) (β := fun _ => P.Prime g.val)
            fun _ p => tiltedMu F P n g.val p) <| by simp

/-- Bernoulli's lower bound for a power of `1 - e`. -/
theorem one_sub_pow_lower {e : ℝ} (he : e ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * e ≤ (1 - e) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right ih <| sub_nonneg.mpr he
    exact le_trans
      (by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg e)])
      <| le_of_le_of_eq hmul (pow_succ _ _).symm

theorem big_label_product_le_two (P : PrimeGroups) (M : ℕ) (e : ℝ)
    (he1 : e ≤ 1 / 2)
    (hbudget : (M : ℝ) * (Fintype.card P.BigGroup : ℝ) * e ≤ 1 / 2)
    (S : P.BigGroup → ℝ)
    (hS : ∀ g, 0 ≤ S g ∧ S g ≤ (1 - e)⁻¹) :
    ∏ g : P.BigGroup, S g ^ M ≤ 2 := by
  classical
  have hpow :
      (∏ g : P.BigGroup, S g ^ M) ≤
        ((1 - e)⁻¹) ^ (M * Fintype.card P.BigGroup) := by
    calc
      _ ≤ ∏ g : P.BigGroup, ((1 - e)⁻¹) ^ M := by
        apply Finset.prod_le_prod₀
        · intro g _
          exact pow_nonneg (hS g).1 _
        · intro g _
          exact pow_le_pow_left₀ (hS g).1 (hS g).2 _
      _ = _ := by simp [pow_mul]
  let K := M * Fintype.card P.BigGroup
  have hKe : (K : ℝ) * e ≤ 1 / 2 := by
    dsimp [K]
    rw [Nat.cast_mul]
    nlinarith [hbudget]
  have hden : 1 / 2 ≤ (1 - e) ^ K := by nlinarith [(one_sub_pow_lower (by linarith [he1] : e ≤ 1) K), hKe]
  have hinv : ((1 - e)⁻¹) ^ K ≤ 2 := by
    rw [inv_pow]
    apply inv_le_iff_one_le_mul₀ (by linarith) |>.2
    nlinarith [hden]
  apply hpow.trans <;> assumption

open Filter Topology

set_option maxHeartbeats 600000 in
theorem tendsto_log_sq_exp_neg_rpow (F : FixedData) :
    Tendsto (fun x : ℝ => L x ^ (2 : ℕ) * Real.exp (-(L x ^ F.c))) atTop <| 𝓝 0 := by
  have hc : 0 < F.c := lt_trans F.a_pos <| lt_trans F.ab F.bc
  have hpow : Tendsto (fun x : ℝ => L x ^ F.c) atTop atTop :=
    _root_.tendsto_rpow_atTop hc |>.comp Real.tendsto_log_atTop
  have hbase := _root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 / F.c) 1 one_pos
  have hcomp := hbase.comp hpow
  have heq : (fun x : ℝ => L x ^ (2 : ℕ) * Real.exp (-(L x ^ F.c))) =ᶠ[atTop]
      (fun x : ℝ => (L x ^ F.c) ^ (2 / F.c) * Real.exp (-(L x ^ F.c))) := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with x hx
    have hp : L x ^ (2 : ℕ) = (L x ^ F.c) ^ (2 / F.c) := by
      calc
        L x ^ (2 : ℕ) = L x ^ (2 : ℝ) :=
          Real.rpow_natCast (L x) 2 |>.symm
        _ = L x ^ (F.c * (2 / F.c)) := by
          congr 1
          field_simp [hc.ne']
        _ = (L x ^ F.c) ^ (2 / F.c) :=
          Real.rpow_mul hx.le F.c <| 2 / F.c
    rw [hp]
  have hcomp' : Tendsto
      (fun x : ℝ => (L x ^ F.c) ^ (2 / F.c) * Real.exp (-(L x ^ F.c)))
      atTop <| 𝓝 0 := by
    change Tendsto
      (fun x : ℝ => (L x ^ F.c) ^ (2 / F.c) * Real.exp (-1 * L x ^ F.c))
      atTop <| 𝓝 0 at hcomp
    simpa [neg_one_mul] using hcomp
  exact hcomp'.congr' heq.symm

set_option maxHeartbeats 600000 in
theorem eventually_big_deficit_budget (F : FixedData) (M : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ L x ∧ 0 ≤ T x ∧ T x ≤ L x ∧
      (N x : ℝ) + 1 ≤ 5 * L x ∧
      5 * L x ^ (2 : ℕ) * Real.exp (-(L x ^ F.c)) < 1 / 2 ∧
      (M : ℝ) * F.C₀ * T x * ((N x : ℝ) + 1) / Real.exp (L x ^ F.c) ≤ 1 / 2 := by
  have hc : 0 < F.c := lt_trans F.a_pos <| lt_trans F.ab F.bc
  have hdecay := tendsto_log_sq_exp_neg_rpow F
  have hscaled := hdecay.const_mul <| 5 * (M : ℝ) * F.C₀
  have hsmall : ∀ᶠ x : ℝ in atTop,
      5 * (M : ℝ) * F.C₀ * (L x ^ (2 : ℕ) * Real.exp (-(L x ^ F.c))) < 1 / 2 :=
    hscaled.eventually <| Iio_mem_nhds <| by simp
  have hsmallBase : ∀ᶠ x : ℝ in atTop,
      5 * L x ^ (2 : ℕ) * Real.exp (-(L x ^ F.c)) < 1 / 2 := by
    simpa [mul_assoc] using hdecay.const_mul 5 |>.eventually
      <| Iio_mem_nhds (by norm_num : (5 : ℝ) * 0 < 1 / 2)
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ L x :=
    Real.tendsto_log_atTop.eventually <| eventually_ge_atTop 1
  filter_upwards [hsmall, hsmallBase, hLlarge] with x hsmall hsmallBase hL
  have hLpos : 0 < L x := by linarith
  have hTnonneg : 0 ≤ T x := Real.log_nonneg hL
  have hTle : T x ≤ L x := by
    dsimp [T]
    have hh := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hceil : (R x : ℝ) ≤ L x ^ ((52 : ℝ) / 100) + 1 := by
    dsimp [R]
    exact Nat.ceil_lt_add_one (by positivity) |>.le
  have hpowle : L x ^ ((52 : ℝ) / 100) ≤ L x := by
    calc
      _ ≤ L x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL <| by norm_num
      _ = L x := by rw [Real.rpow_one]
  have hN : (N x : ℝ) + 1 ≤ 5 * L x := by
    rw [N]
    push_cast
    nlinarith [hceil, hpowle]
  have hTN : T x * ((N x : ℝ) + 1) ≤ 5 * L x ^ (2 : ℕ) := by
    calc
      _ ≤ L x * ((N x : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hTle <| by positivity
      _ ≤ L x * (5 * L x) :=
        mul_le_mul_of_nonneg_left hN hLpos.le
      _ = 5 * L x ^ (2 : ℕ) := by ring
  have hnum : (M : ℝ) * F.C₀ * T x * ((N x : ℝ) + 1) ≤
      5 * (M : ℝ) * F.C₀ * L x ^ (2 : ℕ) := by
    calc
      _ = (M : ℝ) * F.C₀ * (T x * ((N x : ℝ) + 1)) := by ring
      _ ≤ (M : ℝ) * F.C₀ * (5 * L x ^ 2) :=
        mul_le_mul_of_nonneg_left hTN <| mul_nonneg (Nat.cast_nonneg _) F.C₀_pos.le
      _ = _ := by ring
  refine ⟨hL, hTnonneg, hTle, hN, hsmallBase, ?_⟩
  calc
    _ ≤ 5 * (M : ℝ) * F.C₀ * L x ^ (2 : ℕ) / Real.exp (L x ^ F.c) :=
      div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    _ = 5 * (M : ℝ) * F.C₀ * (L x ^ (2 : ℕ) * Real.exp (-(L x ^ F.c))) := by
      rw [div_eq_mul_inv, Real.exp_neg]
      ring_nf
    _ ≤ 1 / 2 := le_of_lt hsmall

section
variable (P : PrimeGroups) (M : ℕ)

/-- Split a full label family according to the small and big group partition. -/
def labelSplitEquiv :
    P.Labels M ≃ SmallLabels P M × BigLabels P M := by
  classical
  let splitInv : SmallLabels P M × BigLabels P M → P.Labels M := fun z g =>
    if h : P.big g = false then z.1 ⟨g, h⟩ else
      z.2 ⟨g, by
        cases hb : P.big g with
        | false => exact h hb |>.elim
        | true => exact rfl⟩
  refine
    { toFun := fun a => (fun g => a g.val, fun g => a g.val)
      invFun := splitInv
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    funext g
    funext i
    dsimp [splitInv]
    by_cases h : P.big g = false
    · simp [h]
    · cases hb : P.big g <;> simp_all
  · rintro ⟨s, b⟩
    apply Prod.ext
    · funext g
      funext i
      dsimp [splitInv]
      simp [g.property]
    · funext g
      funext i
      dsimp [splitInv]
      simp [g.property]

theorem smallPhysical_split (y : P.SmallResidues)
    (s : SmallLabels P M) (b : BigLabels P M) :
    P.smallPhysical y ((labelSplitEquiv P M).symm (s, b)) ↔
      ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g := by
  classical
  change (∀ g : P.SmallGroup,
      Function.Injective ((labelSplitEquiv P M).symm (s, b) g.val) ∧
        ∀ i, y g ((labelSplitEquiv P M).symm (s, b) g.val i) = 0) ↔ _
  have hfun (g : P.SmallGroup) :
      ((labelSplitEquiv P M).symm (s, b) g.val) = s g := by
    funext i
    simp [labelSplitEquiv, g.property]
  change (∀ g : P.SmallGroup,
      smallLocalGood g (y g)
        <| (labelSplitEquiv P M).symm (s, b) g.val) ↔
    ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g
  grind

end

variable (F : FixedData) (P : PrimeGroups) (n M : ℕ)

def bigLabelWeight (a : BigLabels P M) : ℝ :=
  ∏ g : P.BigGroup, ∏ j : Fin M, tiltedMu F P n g.val (a g j)

theorem full_label_sum_factor (y : P.SmallResidues) :
    (∑ a : P.Labels M,
      if P.smallPhysical y a then
        bigLabelWeight F P n M ((labelSplitEquiv P M a).2) else 0) =
      (∑ s : SmallLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then (1 : ℝ) else 0) *
      ∑ b : BigLabels P M, bigLabelWeight F P n M b := by
  classical
  let E := labelSplitEquiv P M
  have hphys (a : P.Labels M) :
      P.smallPhysical y a ↔
        ∀ g : P.SmallGroup, smallLocalGood g (y g) <| (E a).1 g := by
    have hs := smallPhysical_split P M y (E a).1 (E a).2
    rw [E.symm_apply_apply a] at hs
    exact hs
  calc
    _ = ∑ z : SmallLabels P M × BigLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| z.1 g then
          bigLabelWeight F P n M z.2 else 0 := Fintype.sum_equiv E
        (fun a => if P.smallPhysical y a then bigLabelWeight F P n M (E a).2 else 0)
        (fun z => if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| z.1 g then
          bigLabelWeight F P n M z.2 else 0)
        <| by grind
    _ = ∑ s : SmallLabels P M, ∑ b : BigLabels P M,
        if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then
          bigLabelWeight F P n M b else 0 := Fintype.sum_prod_type'
        fun (s : SmallLabels P M) b => if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then
          bigLabelWeight F P n M b else 0
    _ = _ := by
      calc
        _ = ∑ s : SmallLabels P M,
            if ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g then
              ∑ b : BigLabels P M, bigLabelWeight F P n M b else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : ∀ g : P.SmallGroup, smallLocalGood g (y g) <| s g <;> simp [hs]
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          grind

end Erdos821.S2Empty
