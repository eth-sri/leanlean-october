module

public import Erdos821.Blueprint.Graph
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section
open scoped BigOperators Topology
open Filter
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Core

open Erdos821.Blueprint.Graph

lemma V_pos_of_admissible {F : FixedData} {P : PrimeGroups} {x : ℝ} (hP : P.Admissible F x) (g : P.Group) : 0 < P.V g :=
  lt_of_lt_of_le F.vMin_pos (hP.2.2.2.2.1 g).1

lemma auxMass_pos_of_admissible {F : FixedData} {P : PrimeGroups} {x : ℝ} {J m : ℕ}
    (ν : Pattern P J F.ell m) (u : P.Aux J) (hP : P.Admissible F x) : 0 < ν.auxMass u :=
  Finset.prod_pos fun g _ => Finset.prod_pos fun i _ =>
    inv_pos.mpr (mul_pos (V_pos_of_admissible hP g) (Nat.cast_pos.mpr (P.prime g (u g i).1 (u g i).2).pos))

lemma physicalTargetMass_pos_of_admissible {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) (hP : ∀ g : P.Group, 0 < P.V g) : 0 < ν.physicalTargetMass :=
  Finset.prod_pos fun g _ => zpow_pos (hP g) _

lemma damping_pos {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℤ) : 0 < A.damping n :=
  Real.rpow_pos_of_pos F.q_pos _

def possiblePhysicalPositions {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℤ) : Finset ℤ :=
  Finset.univ.image fun w : Fin A.patternCount × (A.Labels × P.Aux J) => n + A.k * ((A.pattern w.1).D w.2.1 w.2.2 : ℤ)

def possiblePhysicalTargets {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℤ) : Finset A.State :=
  possiblePhysicalPositions A n ×ˢ Finset.univ

def reversePhysicalModel {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) : Model F P J m where
  patternCount := A.patternCount
  pattern v := {
    changed := (A.pattern v).changed
    small := (A.pattern v).small
    bound := (A.pattern v).bound
    coefficient a b u := (A.pattern v).coefficient b a u
    coefficient_aux_ext a b u w huv := (A.pattern v).coefficient_aux_ext b a u w huv
  }
  k := -A.k
  zeta := A.zeta

private lemma physical_act {P : PrimeGroups} {M : ℕ} (π : P.Permutations M) (n : ℤ) (a : P.Labels M)
    (ha : P.physical M n a) : P.physical M n (P.act π a) :=
  fun g => ⟨fun _ _ h => (π g).injective ((ha g).1 h), fun i => (ha g).2 (π g i)⟩

private lemma omegaGroup_ge_of_inj {P : PrimeGroups} {M : ℕ} (g : P.Group) (n : ℤ) (a : Fin M → P.Prime g)
    (ha : Function.Injective a) (hdiv : ∀ i, ((a i).1 : ℤ) ∣ n) : M ≤ P.omegaGroup g n := by
  have hsub : (Finset.univ.image fun i : Fin M => (a i).1) ⊆ (P.primes g).filter (fun p => (p : ℤ) ∣ n) := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact Finset.mem_filter.mpr ⟨(a i).2, hdiv i⟩
  have hcard : (Finset.univ.image fun i : Fin M => (a i).1).card = M := by
    rw [Finset.card_image_of_injective _ fun i j h => ha (Subtype.ext h)]; simp
  exact hcard ▸ Finset.card_le_card hsub

lemma physicalKernel_zero_outside_targets {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n : ℤ) (a : A.Labels) (z' : A.State) (hz' : z' ∉ possiblePhysicalTargets A n) :
    A.physicalKernel true (n, a) z' = 0 := by
  have hpos (π : P.Permutations (J + F.ell)) (v : Fin A.patternCount) (u : P.Aux J) :
      z'.1 ≠ n + A.k * ((A.pattern v).D (P.act π a) u : ℤ) := fun h =>
    hz' (Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(v, (P.act π a, u)), Finset.mem_univ _, h.symm⟩, Finset.mem_univ _⟩)
  simp [Model.physicalKernel, Model.physicalRaw, hpos]

private lemma physicalRaw_reverse_eq {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n n' : ℤ) (a b : A.Labels) :
    A.physicalRaw true (n', b) (n, a) = (reversePhysicalModel A).physicalRaw true (n, a) (n', b) := by
  by_cases h1 : P.physical (J + F.ell) n' b ∧ P.physical (J + F.ell) n a
  · unfold Model.physicalRaw
    rw [ite_eq_left h1, ite_eq_left ⟨h1.2, h1.1⟩]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    let ν := A.pattern v
    have hcomp : ν.compatible b a ↔ ((reversePhysicalModel A).pattern v).compatible a b :=
      ⟨fun h g i hi => (h g i hi).symm, fun h g i hi => (h g i hi).symm⟩
    have hban : ν.ban b a u ↔ ((reversePhysicalModel A).pattern v).ban a b u := by
      dsimp only [ν]; simp [reversePhysicalModel, Pattern.ban, and_comm]
    have hD_compat (hc : ν.compatible b a) : ν.D b u = ν.D a u := by
      refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ ν.changed g
      · simp [hi]
      · simp [hi, hc g (ν.slot i) ⟨i, rfl, hi⟩]
    by_cases hL : ν.compatible b a ∧ ν.ban b a u ∧ n = n' + A.k * (ν.D b u : ℤ)
    · have hD := hD_compat hL.1
      have hR : ((reversePhysicalModel A).pattern v).compatible a b ∧
          ((reversePhysicalModel A).pattern v).ban a b u ∧
          n' = n + (reversePhysicalModel A).k * (((reversePhysicalModel A).pattern v).D a u : ℤ) :=
        ⟨hcomp.mp hL.1, hban.mp hL.2.1, by change n' = n + (-A.k) * (ν.D a u : ℤ); rw [← hD]; linarith [hL.2.2]⟩
      rw [ite_eq_left hL, ite_eq_left hR]
      change ((ν.auxMass u * ν.physicalTargetMass * A.damping n' * A.damping n : ℝ) : ℂ) *
        ((‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.1) * imaginaryPower (ν.D b u) A.zeta‖ : ℝ) : ℂ) =
        ((ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' : ℝ) : ℂ) *
        ((‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.1) * imaginaryPower (ν.D a u) A.zeta‖ : ℝ) : ℂ)
      rw [hD]; ring_nf
    · have hR : ¬ (((reversePhysicalModel A).pattern v).compatible a b ∧
          ((reversePhysicalModel A).pattern v).ban a b u ∧
          n' = n + (reversePhysicalModel A).k * (((reversePhysicalModel A).pattern v).D a u : ℤ)) := by
        rintro ⟨hc, hb, hp⟩
        have hc' := hcomp.mpr hc
        have hD := hD_compat hc'
        exact hL ⟨hc', hban.mpr hb, by change n' = n + (-A.k) * (ν.D a u : ℤ) at hp; rw [hD]; linarith⟩
      rw [ite_eq_right hL, ite_eq_right hR]
  · rw [Model.physicalRaw, ite_eq_right h1, Model.physicalRaw, ite_eq_right fun h => h1 ⟨h.2, h.1⟩]

lemma physicalKernel_reverse_eq {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n n' : ℤ) (a b : A.Labels) :
    A.physicalKernel true (n', b) (n, a) = (reversePhysicalModel A).physicalKernel true (n, a) (n', b) := by
  unfold Model.physicalKernel; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun τ _ => physicalRaw_reverse_eq A n n' (P.act π a) (P.act τ b)

private lemma target_label_count_le {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) (hell : 1 ≤ ell)
    (a : P.Labels (J + ell)) (n₀ n₁ : ℤ) (ha : P.physical (J + ell) n₀ a) :
    Fintype.card {b : P.Labels (J + ell) // P.physical (J + ell) n₁ b ∧ ν.compatible a b} ≤
      ∏ g : P.Group, (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := by
  let Good (g : P.Group) := {b : Fin (J + ell) → P.Prime g //
    Function.Injective b ∧ (∀ i, ((b i).1 : ℤ) ∣ n₁) ∧ (∀ i, ν.shared g i → a g i = b i)}
  let e : {b : P.Labels (J + ell) // P.physical (J + ell) n₁ b ∧ ν.compatible a b} ≃ (∀ g : P.Group, Good g) :=
    { toFun b g := ⟨b.1 g, (b.2.1 g).1, (b.2.1 g).2, b.2.2 g⟩
      invFun b := ⟨fun g => (b g).1, fun g => ⟨(b g).2.1, (b g).2.2.1⟩, fun g => (b g).2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_le_prod fun g _ => ?_
  by_cases hG : Nonempty (Good g)
  · rcases hG with ⟨b₀⟩
    have hM := omegaGroup_ge_of_inj g n₁ b₀.1 b₀.2.1 b₀.2.2.1
    have hslot : Function.Injective ν.slot := fun i j h => Fin.ext (by simpa [Pattern.slot] using congrArg Fin.val h)
    have hchJ : (ν.changed g).card ≤ J := by simpa using Finset.card_le_card (Finset.subset_univ (ν.changed g))
    let free := Finset.univ.filter fun i : Fin (J + ell) => ¬ ν.shared g i
    let shVals := (Finset.univ \ ν.changed g).image fun j => (a g (ν.slot j)).1
    let rem := ((P.primes g).filter fun p : ℕ => (p : ℤ) ∣ n₁) \ shVals
    have hfree_card : free.card ≤ ell + m := by
      have hsub : free ⊆ Finset.univ \ (Finset.univ \ ν.changed g).image ν.slot := fun i hi =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
          rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hi).2 ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hslot,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hle
      have := ν.bound g; omega
    have hshSub : shVals ⊆ (P.primes g).filter fun p => (p : ℤ) ∣ n₁ := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      have hs : ν.shared g (ν.slot j) := ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
      exact Finset.mem_filter.mpr ⟨(a g (ν.slot j)).2, b₀.2.2.2 _ hs ▸ b₀.2.2.1 (ν.slot j)⟩
    have hrem_card : rem.card ≤ P.omegaGroup g n₁ - (J + ell) + (ell + m) := by
      have hcard : rem.card = P.omegaGroup g n₁ - (J - (ν.changed g).card) := by
        dsimp [rem, shVals]
        rw [Finset.card_sdiff_of_subset hshSub, Finset.card_image_of_injective _ fun i j h => hslot ((ha g).1 (Subtype.ext h)),
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; rfl
      have := ν.bound g; omega
    let f : Good g → {i // i ∈ free} → {p // p ∈ rem} := fun b i =>
      ⟨(b.1 i.1).1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(b.1 i.1).2, b.2.2.1 i.1⟩, fun hp => by
        rcases Finset.mem_image.mp hp with ⟨j, hj, hv⟩
        have hs : ν.shared g (ν.slot j) := ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
        have hidx := b.2.1 (Subtype.ext (hv.symm.trans (congrArg Subtype.val (b.2.2.2 _ hs))))
        exact (Finset.mem_filter.mp i.2).2 (hidx ▸ hs)⟩⟩
    have hfinj : Function.Injective f := fun b c hbc => Subtype.ext (funext fun i => by
      by_cases hs : ν.shared g i
      · exact (b.2.2.2 i hs).symm.trans (c.2.2.2 i hs)
      · exact Subtype.ext (congrArg (fun q : {p // p ∈ rem} => q.1) (congrFun hbc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)))
    calc Fintype.card (Good g) ≤ Fintype.card ({i // i ∈ free} → {p // p ∈ rem}) := Fintype.card_le_of_injective f hfinj
      _ = rem.card ^ free.card := by simp
      _ ≤ (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ free.card := Nat.pow_le_pow_left hrem_card _
      _ ≤ (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := Nat.pow_le_pow_right (by omega) hfree_card
  · rw [Fintype.card_eq_zero_iff.mpr ⟨fun b => hG ⟨b⟩⟩]; exact Nat.zero_le _

private lemma physicalKernel_row_bound_of_C {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x) (n : ℤ) (a : P.Labels (J + F.ell))
    (ha : P.physical (J + F.ell) n a) (C : ℝ) (hC : 0 < C)
    (hgb : ∀ (z t : ℕ) (V : ℝ), t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) * F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑' z' : A.State, (A.physicalKernel true (n, a) z').re) ≤ A.patternMass * C ^ P.count := by
  have hV : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_admissible hP g
  have hAux (v : Fin A.patternCount) : (∑ u : P.Aux J, (A.pattern v).auxMass u) = 1 := by
    change (∑ u : ∀ g : P.Group, Fin J → P.Prime g, ∏ g, ∏ i, P.mu g (u g i)) = 1
    rw [← Fintype.prod_sum (fun g : P.Group => fun u : Fin J → P.Prime g => ∏ i, P.mu g (u i))]
    refine Finset.prod_eq_one fun g _ => ?_
    rw [← Fintype.sum_pow]
    have hsum1 : (∑ p : P.Prime g, P.mu g p) = 1 := by
      have hrec : (∑ p : P.Prime g, (p.1 : ℝ)⁻¹) = P.V g := by
        simpa only [PrimeGroups.Prime, PrimeGroups.V, Finset.univ_eq_attach] using
          Finset.sum_attach (P.primes g) fun p : ℕ => (p : ℝ)⁻¹
      calc (∑ p : P.Prime g, (P.V g * (p.1 : ℝ))⁻¹) = (P.V g)⁻¹ * ∑ p : P.Prime g, (p.1 : ℝ)⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [mul_inv]
        _ = 1 := by rw [hrec, inv_mul_cancel₀ (hV g).ne']
    rw [hsum1, one_pow]
  have hraw_row (b0 : P.Labels (J + F.ell)) (hb0 : P.physical (J + F.ell) n b0) :
      (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, b0) z'‖) ≤ A.patternMass * C ^ P.count := by
    let supv (v : Fin A.patternCount) : ℝ :=
      sSup (Set.range fun z : A.BigLabels × A.BigLabels × P.BigAux J => ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)
    have hcsup (v : Fin A.patternCount) (x1 x2 : A.BigLabels) (u : P.BigAux J) :
        ‖(A.pattern v).coefficient x1 x2 u‖ ≤ supv v :=
      le_csSup (Set.finite_range _).bddAbove ⟨(x1, x2, u), rfl⟩
    have hterm_le (z' : A.State) : ‖A.physicalRaw true (n, b0) z'‖ ≤
        ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
          if P.physical (J + F.ell) z'.1 z'.2 ∧ (A.pattern v).compatible b0 z'.2 ∧
              z'.1 = n + A.k * ((A.pattern v).D b0 u : ℤ) then
            ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass * A.damping n * A.damping z'.1) * supv v
          else 0 := by
      by_cases hz' : P.physical (J + F.ell) z'.1 z'.2
      · rw [Model.physicalRaw, ite_eq_left ⟨hb0, hz'⟩]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_))
        have hwpos : 0 < (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass * A.damping n * A.damping z'.1 :=
          mul_pos (mul_pos (mul_pos (auxMass_pos_of_admissible _ _ hP) (physicalTargetMass_pos_of_admissible _ hV))
            (damping_pos A n)) (damping_pos A z'.1)
        dsimp only
        by_cases hc : (A.pattern v).compatible b0 z'.2 ∧ (A.pattern v).ban b0 z'.2 u ∧ z'.1 = n + A.k * ((A.pattern v).D b0 u : ℤ)
        · rw [ite_eq_left hc, ite_eq_left (rfl : true = true), ite_eq_left ⟨hz', hc.1, hc.2.2⟩, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hwpos, abs_of_nonneg (norm_nonneg _), norm_mul,
            show ‖imaginaryPower ((A.pattern v).D b0 u) A.zeta‖ = 1 by
              unfold imaginaryPower; rw [Complex.norm_exp]
              simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, Real.exp_zero], mul_one]
          exact mul_le_mul_of_nonneg_left (hcsup v _ _ _) hwpos.le
        · rw [ite_eq_right hc, norm_zero]
          split_ifs
          · exact mul_nonneg hwpos.le ((norm_nonneg _).trans (hcsup v (P.restrictBig b0) (P.restrictBig b0) fun g => u g.1))
          · exact le_rfl
      · rw [Model.physicalRaw, ite_eq_right fun h => hz' h.2, norm_zero]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by simp [hz']
    have hvu (v : Fin A.patternCount) (u : P.Aux J) :
        (∑ z' ∈ possiblePhysicalTargets A n,
          if P.physical (J + F.ell) z'.1 z'.2 ∧ (A.pattern v).compatible b0 z'.2 ∧
              z'.1 = n + A.k * ((A.pattern v).D b0 u : ℤ) then
            ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass * A.damping n * A.damping z'.1) * supv v
          else 0) ≤ (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count := by
      let ν := A.pattern v; let n' := n + A.k * (ν.D b0 u : ℤ)
      have hn' : n' ∈ possiblePhysicalPositions A n :=
        Finset.mem_image.mpr ⟨(v, (b0, u)), Finset.mem_univ _, rfl⟩
      rw [possiblePhysicalTargets, Finset.sum_product,
        Finset.sum_eq_single n' (fun k _ hk => Finset.sum_eq_zero fun b _ =>
          ite_eq_right fun h => hk h.2.2) (fun h => (h hn').elim)]
      have hsup0 : 0 ≤ supv v := (norm_nonneg _).trans (hcsup v (P.restrictBig b0) (P.restrictBig b0) fun g => u g.1)
      have hsrc0 : 0 ≤ ν.auxMass u * A.damping n := mul_nonneg (auxMass_pos_of_admissible ν u hP).le (damping_pos A n).le
      by_cases hG : Nonempty {b : P.Labels (J + F.ell) // P.physical (J + F.ell) n' b ∧ ν.compatible b0 b}
      · rcases hG with ⟨⟨b1, hb1, _⟩⟩
        have hdamp : A.damping n' = ∏ g : P.Group, F.q ^ (((P.omegaGroup g n' - (J + F.ell) : ℕ) : ℝ) / 2) := by
          have hM (g : P.Group) : J + F.ell ≤ P.omegaGroup g n' := omegaGroup_ge_of_inj g n' (b1 g) (hb1 g).1 (hb1 g).2
          have hexp : ((P.omega n' : ℝ) - ((J + F.ell : ℕ) : ℝ) * (P.count : ℝ)) / 2 =
              ∑ g : P.Group, ((P.omegaGroup g n' - (J + F.ell) : ℕ) : ℝ) / 2 := by
            rw [PrimeGroups.omega, Nat.cast_sum,
              show ((J + F.ell : ℕ) : ℝ) * (P.count : ℝ) = ∑ _g : P.Group, ((J + F.ell : ℕ) : ℝ) by simp; ring,
              ← Finset.sum_sub_distrib, ← Finset.sum_div]
            congr 1; exact Finset.sum_congr rfl fun g _ => (Nat.cast_sub (hM g)).symm
          unfold Model.damping
          rw [show ((J + F.ell : ℝ) * (P.count : ℝ)) = ((J + F.ell : ℕ) : ℝ) * (P.count : ℝ) by push_cast; rfl,
            hexp, Real.rpow_sum_of_pos F.q_pos]
        have hcnt := target_label_count_le ν F.ell_pos b0 n n' hb0
        have hprodC : ν.physicalTargetMass * A.damping n' *
            (∏ g : P.Group, (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m))) ≤ C ^ P.count := by
          rw [Pattern.physicalTargetMass, hdamp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          calc _ ≤ ∏ _g : P.Group, C := Finset.prod_le_prod₀
                (fun g _ => mul_nonneg (mul_nonneg (zpow_pos (hV g) _).le (Real.rpow_nonneg F.q_pos.le _)) (pow_nonneg (Nat.cast_nonneg _) _))
                (fun g _ => by
                  simpa only [mul_assoc, mul_left_comm, mul_comm] using
                    hgb (P.omegaGroup g n' - (J + F.ell)) (ν.t g) (P.V g) (Nat.add_le_add_left (ν.bound g) F.ell) (hP.2.2.2.2.1 g).1)
            _ = C ^ P.count := by simp
        have hsum_eq : (∑ b : P.Labels (J + F.ell),
            if P.physical (J + F.ell) n' b ∧ ν.compatible b0 b ∧ n' = n' then
              (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n') * supv v else 0) =
            (ν.auxMass u * A.damping n * supv v) *
              (ν.physicalTargetMass * A.damping n' *
                (Fintype.card {b : P.Labels (J + F.ell) // P.physical (J + F.ell) n' b ∧ ν.compatible b0 b} : ℝ)) := by
          simp only [and_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]; ring
        rw [hsum_eq]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hsrc0 hsup0)
        refine (mul_le_mul_of_nonneg_left (show (Fintype.card _ : ℝ) ≤ ∏ g : P.Group,
            (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m)) by exact_mod_cast hcnt)
          (mul_nonneg (physicalTargetMass_pos_of_admissible ν hV).le (damping_pos A n').le)).trans hprodC
      · rw [Finset.sum_eq_zero fun b _ => by rw [ite_eq_right fun h => hG ⟨⟨b, h.1, h.2.1⟩⟩]]
        exact mul_nonneg (mul_nonneg hsrc0 hsup0) (pow_nonneg hC.le _)
    have hdamp1 : A.damping n ≤ 1 := by
      have homega : ((J + F.ell) * P.count : ℝ) ≤ (P.omega n : ℝ) := by
        exact_mod_cast (show (J + F.ell) * P.count ≤ ∑ g : P.Group, P.omegaGroup g n from
          (by simp [Nat.mul_comm] : (J + F.ell) * P.count = ∑ _g : P.Group, (J + F.ell)) ▸
            Finset.sum_le_sum fun g _ => omegaGroup_ge_of_inj g n (b0 g) (hb0 g).1 (hb0 g).2)
      exact Real.rpow_le_one F.q_pos.le F.q_lt.le (by linarith)
    calc (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, b0) z'‖)
        ≤ ∑ z' ∈ possiblePhysicalTargets A n, ∑ v : Fin A.patternCount, ∑ u : P.Aux J, _ :=
          Finset.sum_le_sum fun z' _ => hterm_le z'
      _ = ∑ v : Fin A.patternCount, ∑ u : P.Aux J, ∑ z' ∈ possiblePhysicalTargets A n, _ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ v : Fin A.patternCount, ∑ u : P.Aux J, (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun u _ => hvu v u
      _ = A.damping n * C ^ P.count * A.patternMass := by
          have : ∀ v, (∑ u : P.Aux J, (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count) =
              A.damping n * C ^ P.count * supv v := fun v => by
            rw [show (fun u => (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count) =
              fun u => (A.damping n * C ^ P.count * supv v) * (A.pattern v).auxMass u by funext u; ring,
              ← Finset.mul_sum, hAux v, mul_one]
          simp_rw [this, ← Finset.mul_sum]; rfl
      _ ≤ A.patternMass * C ^ P.count := by
          have hm0 : 0 ≤ A.patternMass := Finset.sum_nonneg fun _ _ => Real.sSup_nonneg fun _ ⟨_, hr⟩ => hr ▸ norm_nonneg _
          have hC0 : 0 ≤ C ^ P.count := pow_nonneg hC.le _
          calc A.damping n * C ^ P.count * A.patternMass = A.damping n * (A.patternMass * C ^ P.count) := by ring
            _ ≤ 1 * (A.patternMass * C ^ P.count) := mul_le_mul_of_nonneg_right hdamp1 (mul_nonneg hm0 hC0)
            _ = A.patternMass * C ^ P.count := one_mul _
  let Perm := P.Permutations (J + F.ell)
  have hperm_ne : (Fintype.card Perm : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩).ne'
  rw [tsum_eq_sum (s := possiblePhysicalTargets A n) fun z' hz' => by simp [physicalKernel_zero_outside_targets A n a z' hz']]
  calc (∑ z' ∈ possiblePhysicalTargets A n, (A.physicalKernel true (n, a) z').re)
      ≤ ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalKernel true (n, a) z'‖ :=
        Finset.sum_le_sum fun _ _ => (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ((Fintype.card Perm : ℝ) ^ 2)⁻¹ * ∑ π : Perm, ∑ τ : Perm,
          ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, P.act π a) (z'.1, P.act τ z'.2)‖ := by
        have hstep (z' : A.State) : ‖A.physicalKernel true (n, a) z'‖ ≤
            ((Fintype.card Perm : ℝ) ^ 2)⁻¹ * ∑ π : Perm, ∑ τ : Perm,
              ‖A.physicalRaw true (n, P.act π a) (z'.1, P.act τ z'.2)‖ := by
          rw [Model.physicalKernel, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)) (by positivity)
        calc (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalKernel true (n, a) z'‖)
            ≤ ∑ z' ∈ possiblePhysicalTargets A n, ((Fintype.card Perm : ℝ) ^ 2)⁻¹ *
                ∑ π : Perm, ∑ τ : Perm, ‖A.physicalRaw true (n, P.act π a) (z'.1, P.act τ z'.2)‖ :=
              Finset.sum_le_sum fun z' _ => hstep z'
          _ = ((Fintype.card Perm : ℝ) ^ 2)⁻¹ * ∑ z' ∈ possiblePhysicalTargets A n,
                ∑ π : Perm, ∑ τ : Perm, ‖A.physicalRaw true (n, P.act π a) (z'.1, P.act τ z'.2)‖ := by rw [← Finset.mul_sum]
          _ = _ := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ((Fintype.card Perm : ℝ) ^ 2)⁻¹ * ∑ _π : Perm, ∑ _τ : Perm, (A.patternMass * C ^ P.count) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun τ _ => ?_) (by positivity)
        have hact : (∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, P.act π a) (z'.1, P.act τ z'.2)‖) =
            ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, P.act π a) z'‖ := by
          rw [possiblePhysicalTargets, Finset.sum_product, Finset.sum_product]
          refine Finset.sum_congr rfl fun n' _ => Equiv.sum_comp
            { toFun := P.act τ, invFun := P.act fun g => (τ g).symm
              left_inv b := funext fun g => funext fun i => by simp [PrimeGroups.act]
              right_inv b := funext fun g => funext fun i => by simp [PrimeGroups.act] }
            fun b => ‖A.physicalRaw true (n, P.act π a) (n', b)‖
        rw [hact]
        exact hraw_row (P.act π a) (physical_act π n a ha)
    _ = A.patternMass * C ^ P.count := by simp [sq]; field_simp [hperm_ne]

private lemma damped_bound (q vMin : ℝ) (hq : 0 < q) (hq' : q < 1) (hv : 0 < vMin) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z t : ℕ) (V : ℝ), t ≤ K → vMin ≤ V →
      V ^ (-(t : ℤ)) * ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ C := by
  have hr1 : Real.sqrt q < 1 := by nlinarith only [Real.sq_sqrt hq.le, hq', Real.sqrt_nonneg q]
  have hscaled : Tendsto (fun z : ℕ => ((K : ℝ) + 1) ^ K * ((z : ℝ) ^ K * (Real.sqrt q) ^ z)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_const_mul_const_pow_of_lt_one K (Real.sqrt_nonneg q) hr1)
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1 (hscaled.eventually (Iio_mem_nhds zero_lt_one))
  let Z₀ := max Z 1
  have hterm0 (n : ℕ) : 0 ≤ ((n + K : ℕ) : ℝ) ^ K * (Real.sqrt q) ^ n :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Real.sqrt_nonneg q) _)
  let Cq : ℝ := (∑ z ∈ Finset.range Z₀, ((z + K : ℕ) : ℝ) ^ K * (Real.sqrt q) ^ z) + 1
  have hCq : 0 < Cq := by
    have h0 := Finset.sum_nonneg (s := Finset.range Z₀) fun n _ => hterm0 n
    dsimp only [Cq]; linarith only [h0]
  let Cv : ℝ := (max 1 vMin⁻¹) ^ K
  have hCv : 0 < Cv := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
  refine ⟨Cv * Cq, mul_pos hCv hCq, fun z t V ht hV => ?_⟩
  have hV0 : 0 < V := lt_of_lt_of_le hv hV
  have h1 : V ^ (-(t : ℤ)) ≤ Cv := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hV0.le) ((inv_anti₀ hv hV).trans (le_max_right _ _)) t).trans
      (pow_le_pow_right₀ (le_max_left _ _) ht)
  have h2 : ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ Cq := by
    rw [Real.rpow_div_two_eq_sqrt _ hq.le, Real.rpow_natCast]
    by_cases hz : Z₀ ≤ z
    · have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (le_max_right Z 1).trans hz
      have hp : ((z + K : ℕ) : ℝ) ^ K ≤ ((K : ℝ) + 1) ^ K * (z : ℝ) ^ K := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith only [hz1]) K
      have hlt : ((z + K : ℕ) : ℝ) ^ K * (Real.sqrt q) ^ z < 1 := by
        calc _ ≤ (((K : ℝ) + 1) ^ K * (z : ℝ) ^ K) * (Real.sqrt q) ^ z :=
              mul_le_mul_of_nonneg_right hp (pow_nonneg (Real.sqrt_nonneg q) z)
          _ = ((K : ℝ) + 1) ^ K * ((z : ℝ) ^ K * (Real.sqrt q) ^ z) := by ring
          _ < 1 := hZ z ((le_max_left Z 1).trans hz)
      have hsum0 := Finset.sum_nonneg (s := Finset.range Z₀) fun n _ => hterm0 n
      dsimp only [Cq]; linarith only [hlt, hsum0]
    · have hle := Finset.single_le_sum (s := Finset.range Z₀) (fun n _ => hterm0 n) (Finset.mem_range.mpr (Nat.lt_of_not_ge hz))
      dsimp only [Cq]; linarith only [hle]
  rw [mul_assoc]
  exact mul_le_mul h1 h2 (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hq.le _)) hCv.le

set_option maxHeartbeats 600000 in
theorem physical_schur_proof (F : FixedData) (m : ℕ) (C₁ : ℝ) :
    ∃ Cabs : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups),
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      (∀ z : A.State, ∑' z', (A.physicalKernel true z z').re ≤ (L x) ^ Cabs) ∧
      (∀ z : A.State, ∑' z', (A.physicalKernel true z' z).re ≤ (L x) ^ Cabs) := by
  obtain ⟨C, hC, hgb⟩ := damped_bound F.q F.vMin F.q_pos F.q_lt F.vMin_pos (F.ell + m)
  let Cbar := max 1 C; let E := 2 * F.C₀ * Real.log Cbar; let C₁bar := max C₁ 0
  refine ⟨C₁bar + E + 1, fun J => ⟨Real.exp (Real.exp 1), fun x hx P hP A hmass => ?_⟩⟩
  have hL : 1 ≤ L x := (Real.one_le_exp zero_le_one).trans (by simpa [L] using Real.log_le_log (Real.exp_pos _) hx)
  have hL0 : 0 < L x := lt_of_lt_of_le zero_lt_one hL
  have hcnt : (P.count : ℝ) ≤ 2 * F.C₀ * T x := by
    rcases hP with ⟨_, hsm, _, hbg, _, _⟩
    have hpart : P.smallGroups.card + P.bigGroups.card = P.count := by
      simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun g : P.Group => P.big g = false)
    have hceq : (P.count : ℝ) = (P.smallGroups.card : ℝ) + (P.bigGroups.card : ℝ) := by exact_mod_cast hpart.symm
    linarith only [hsm, hbg, hceq]
  have hbound : A.patternMass * C ^ P.count ≤ (L x) ^ (C₁bar + E + 1) := by
    have hCpow : C ^ P.count ≤ (L x) ^ E := by
      have hCbar1 : 1 ≤ Cbar := le_max_left _ _
      calc C ^ P.count ≤ Cbar ^ P.count := pow_le_pow_left₀ hC.le (le_max_right _ _) _
        _ = Real.exp (Real.log Cbar * (P.count : ℝ)) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hCbar1)]
        _ ≤ Real.exp (E * T x) := Real.exp_le_exp.mpr (by
            have hm := mul_le_mul_of_nonneg_left hcnt (Real.log_nonneg hCbar1)
            dsimp only [E]; linarith only [hm])
        _ = (L x) ^ E := by rw [Real.rpow_def_of_pos hL0]; congr 1; simp [T]; ring
    calc A.patternMass * C ^ P.count ≤ (L x) ^ C₁bar * (L x) ^ E :=
          mul_le_mul (hmass.trans (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))) hCpow
            (pow_nonneg hC.le _) (Real.rpow_nonneg hL0.le _)
      _ = (L x) ^ (C₁bar + E) := (Real.rpow_add hL0 _ _).symm
      _ ≤ (L x) ^ (C₁bar + E + 1) := Real.rpow_le_rpow_of_exponent_le hL (by linarith only)
  have hrev_mass : (reversePhysicalModel A).patternMass = A.patternMass := by
    refine Finset.sum_congr rfl fun v _ => congrArg sSup ?_
    ext r; exact ⟨fun ⟨z, hz⟩ => ⟨(z.2.1, z.1, z.2.2), hz⟩, fun ⟨z, hz⟩ => ⟨(z.2.1, z.1, z.2.2), hz⟩⟩
  have hside (B : Model F P J m) (hBm : B.patternMass = A.patternMass) (z : B.State) :
      ∑' z', (B.physicalKernel true z z').re ≤ (L x) ^ (C₁bar + E + 1) := by
    by_cases hz : P.physical (J + F.ell) z.1 z.2
    · exact (physicalKernel_row_bound_of_C B x hP z.1 z.2 hz C hC hgb).trans (hBm ▸ hbound)
    · have hnot (π : P.Permutations (J + F.ell)) : ¬ P.physical (J + F.ell) z.1 (P.act π z.2) := fun h => by
        have hlab : P.act (fun g => (π g).symm) (P.act π z.2) = z.2 := funext fun g => funext fun i => by simp [PrimeGroups.act]
        exact hz (hlab ▸ physical_act (fun g => (π g).symm) z.1 (P.act π z.2) h)
      have hz0 (z' : B.State) : B.physicalKernel true z z' = 0 := by simp [Model.physicalKernel, Model.physicalRaw, hnot]
      simp [hz0]; exact Real.rpow_nonneg hL0.le _
  refine ⟨hside A rfl, fun ⟨n, a⟩ => ?_⟩
  have heq : (∑' z' : A.State, (A.physicalKernel true z' (n, a)).re) =
      ∑' z' : (reversePhysicalModel A).State, ((reversePhysicalModel A).physicalKernel true (n, a) z').re :=
    tsum_congr fun ⟨n', b⟩ => congrArg Complex.re (physicalKernel_reverse_eq A n n' a b)
  rw [heq]; exact hside (reversePhysicalModel A) hrev_mass (n, a)

end Erdos821.P3Core
