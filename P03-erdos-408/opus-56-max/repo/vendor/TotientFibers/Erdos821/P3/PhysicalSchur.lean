module

public import Erdos821.Blueprint.Graph
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

open Filter

open scoped Topology

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Core

open Erdos821.Blueprint.Graph

lemma omegaGroup_ge_of_physical {P : PrimeGroups} {M } (n)
    (a) (ha : P.physical M n a) (g) :
    M ≤ P.omegaGroup g n := by
  classical
  let S : Finset ℕ := Finset.univ.image fun i => (a g i).val
  calc
    M = S.card := (show S.card = M by
        rw [Finset.card_image_of_injective _ (by
            intro i j hij
            exact (ha g).1 (Subtype.ext hij))]
        simp).symm
    _ ≤ _ :=
      Finset.card_le_card (show S ⊆ (P.primes g).filter (fun p => (p : ℤ) ∣ n) by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.mpr ⟨(a g i).property, (ha g).2 i⟩)
    _ = _ := by rfl

section
variable {F : FixedData} {P : PrimeGroups} {x : ℝ}

section
variable (hP : P.Admissible F x) (g : P.Group)
include hP

lemma V_pos_of_admissible : 0 < P.V g := by
  rcases hP with ⟨_, _, _, _, hV, _⟩
  exact lt_of_lt_of_le F.vMin_pos (hV g).1

lemma V_lower_of_admissible : F.vMin ≤ P.V g := by
  rcases hP with ⟨_, _, _, _, hV, _⟩
  grind

end

lemma auxMass_pos_of_admissible
    {J m } (ν : Pattern P J F.ell m) (u)
    (hP : P.Admissible F x) : 0 < ν.auxMass u := by
  classical
  apply Finset.prod_pos
  intro g hg
  apply Finset.prod_pos
  intro i hi
  exact inv_pos.mpr (mul_pos (V_pos_of_admissible hP g) (by exact_mod_cast (P.prime g (u g i).val (u g i).property).pos))

end

lemma physicalTargetMass_pos_of_admissible {P }
    {J ell m } (ν : Pattern P J ell m) (hP : ∀ g : P.Group, 0 < P.V g) :
    0 < ν.physicalTargetMass := by
  classical
  apply Finset.prod_pos
  intro g hg
  exact zpow_pos (hP g) _

lemma damping_pos {F } {P } {J m }
    (A : Model F P J m) (n) : 0 < A.damping n :=
  Real.rpow_pos_of_pos F.q_pos _

lemma damped_polynomial_factor_bound (q vMin) (hq : 0 < q) (hq' : q < 1)
    (hv : 0 < vMin) (K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z t : ℕ) (V : ℝ), t ≤ K → vMin ≤ V →
      V ^ (-(t : ℤ)) * (z + K : ℕ) ^ K * q ^ ((z : ℝ) / 2) ≤ C := by
  obtain ⟨Cq, hCq, hqbound⟩ := show ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ C by
      let r : ℝ := Real.sqrt q
      have hr0 : 0 ≤ r := Real.sqrt_nonneg q
      have hr1 : r < 1 := by
        dsimp [r]
        have hs := Real.sq_sqrt hq.le
        nlinarith
      have hqpow (z : ℕ) : q ^ ((z : ℝ) / 2) = r ^ z := by
        rw [Real.rpow_div_two_eq_sqrt (z : ℝ) hq.le]
        dsimp [r]
        simp
      let c : ℝ := (K + 1) ^ K
      have hev : ∀ᶠ z : ℕ in atTop, c * (z ^ K * r ^ z) < 1 :=
        (show Tendsto (fun z : ℕ => c * ((z : ℝ) ^ K * r ^ z)) atTop (𝓝 0) by simpa using tendsto_const_nhds.mul (tendsto_pow_const_mul_const_pow_of_lt_one K hr0 hr1)).eventually (Iio_mem_nhds (by norm_num))
      obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1 hev
      let Z₀ := max Z 1
      let C : ℝ := ∑ z ∈ Finset.range Z₀, |((z + K : ℕ) : ℝ) ^ K * r ^ z| + 1
      have hCpos : 0 < C := by
        dsimp [C]
        have hsum : 0 ≤ ∑ z ∈ Finset.range Z₀,
            |((z + K : ℕ) : ℝ) ^ K * r ^ z| := Finset.sum_nonneg fun z hz => abs_nonneg _
        linarith
      refine ⟨C, hCpos, ?_⟩
      intro z
      rw [hqpow z]
      by_cases hz : Z₀ ≤ z
      · have hlt := (show ∀ z : ℕ, Z₀ ≤ z → ((z + K : ℕ) : ℝ) ^ K * r ^ z < 1 by
            intro z hz
            have hz1 : 1 ≤ (z : ℝ) := by
              exact_mod_cast le_trans (le_max_right Z 1) hz
            have hlin : (z : ℝ) + K ≤ (K + 1) * z := by
              nlinarith
            calc
              _ ≤ _ := by
                calc
                  _ ≤ _ :=
                    mul_le_mul_of_nonneg_right (by
                        calc
                          ((z + K : ℕ) : ℝ) ^ K = ((z : ℝ) + (K : ℝ)) ^ K := by norm_cast
                          _ ≤ (((K : ℝ) + 1) * z) ^ K :=
                            pow_le_pow_left₀ (by positivity) hlin K
                          _ = c * (z : ℝ) ^ K := by
                            dsimp [c]
                            rw [mul_pow]) (pow_nonneg hr0 _)
                  _ = _ := by ring
              _ < 1 := hZ z (le_trans (le_max_left Z 1) hz)) z hz
        have hsum : 0 ≤ ∑ n ∈ Finset.range Z₀,
            |(n + K : ℕ) ^ K * r ^ n| := Finset.sum_nonneg fun n hn => abs_nonneg _
        linarith
      · have hsingle : |(z + K : ℕ) ^ K * r ^ z| ≤
            ∑ n ∈ Finset.range Z₀, |(n + K : ℕ) ^ K * r ^ n| := Finset.single_le_sum (s := Finset.range Z₀)
            (f := fun n => |(n + K : ℕ) ^ K * r ^ n|)
            (fun n hn => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hz))
        grind
  let Cv : ℝ := max 1 vMin⁻¹ ^ K
  have hCv : 0 < Cv := by
    positivity
  refine ⟨Cv * Cq, mul_pos hCv hCq, ?_⟩
  intro z t V ht hV
  have hVbound : V ^ (-(t : ℤ)) ≤ Cv := by
    simpa [Cv] using by
        have hInv : V⁻¹ ≤ vMin⁻¹ := by
          gcongr
        calc
          _ = _ := by
            simp
          _ ≤ _ := pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le hv hV).le) (by grind) t
          _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) ht
  have hpoly_nonneg : 0 ≤ ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) := by
    positivity
  have hpoly_bound : ((z + K : ℕ) : ℝ) ^ K * q ^ ((z : ℝ) / 2) ≤ Cq :=
    hqbound z
  nlinarith

lemma sum_reciprocal_primes_subtype (P : PrimeGroups) (g) :
    ∑ p : P.Prime g, (p.val : ℝ)⁻¹ = P.V g := by
  classical
  simpa only [PrimeGroups.Prime, PrimeGroups.V, Finset.univ_eq_attach] using
    Finset.sum_attach (P.primes g) fun p => (p : ℝ)⁻¹

lemma norm_imaginaryPower (n) (ζ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp, show (ζ * Real.log n * Complex.I).re = 0 by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add], Real.exp_zero]

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℤ)

def possiblePhysicalPositions  :=
  Finset.univ.image fun w : Fin A.patternCount × A.Labels × P.Aux J =>
    n + A.k * (A.pattern w.1).D w.2.1 w.2.2

def possiblePhysicalTargets : Finset A.State :=
  (possiblePhysicalPositions A n).product Finset.univ

lemma physicalRaw_zero_outside_targets (a) (z')
    (hz' : z' ∉ possiblePhysicalTargets A n) :
    A.physicalRaw true (n, a) z' = 0 := by
  classical
  have hpos (v : Fin A.patternCount) (u : P.Aux J) :
      z'.1 ≠ n + A.k * (A.pattern v).D a u := by
    intro h
    apply hz'
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨(v, (a, u)), Finset.mem_univ _, h.symm⟩
    grind
  simp [Model.physicalRaw, hpos]

end

section
variable {P : PrimeGroups} {M : ℕ} (π : P.Permutations M)

def labelsActEquiv :
    P.Labels M ≃ P.Labels M where
  toFun := P.act π
  invFun := P.act (fun g => (π g).symm)
  left_inv := by
    intro a
    funext g i
    simp [PrimeGroups.act]
  right_inv := by
    intro a
    funext g i
    simp [PrimeGroups.act]

section
variable (n : ℤ) (a : P.Labels M)

lemma physical_act (ha : P.physical M n a) :
    P.physical M n (P.act π a) := by
  intro g
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact (π g).injective ((ha g).1 (by simpa [PrimeGroups.act] using hij))
  · intro i
    exact (ha g).2 (π g i)

lemma physical_act_iff :
    P.physical M n (P.act π a) ↔ P.physical M n a := by
  constructor
  · intro h
    simpa [show P.act (fun g => (π g).symm) (P.act π a) = a by
        funext g i
        simp [PrimeGroups.act]] using physical_act (fun g => (π g).symm) n _ h
  · exact physical_act π n a

end

end

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℤ)

lemma sum_possibleTargets_act (π)
    (f : A.State → ℝ) :
    ∑ z' ∈ possiblePhysicalTargets A n, f (z'.1, P.act π z'.2) =
      ∑ z' ∈ possiblePhysicalTargets A n, f z' := by
  classical
  change ∑ z' ∈ possiblePhysicalPositions A n ×ˢ Finset.univ,
      f _ =
    ∑ z' ∈ possiblePhysicalPositions A n ×ˢ Finset.univ, f z'
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n' hn'
  exact Equiv.sum_comp (labelsActEquiv π) (fun b => f (n', b))

lemma physicalKernel_zero_outside_targets (a) (z')
    (hz' : z' ∉ possiblePhysicalTargets A n) :
    A.physicalKernel true (n, a) z' = 0 := by
  classical
  have hpos (π : P.Permutations (J + F.ell)) (v : Fin A.patternCount)
      (u : P.Aux J) :
      z'.1 ≠ n + A.k * (A.pattern v).D (P.act π a) u := by
    intro h
    apply hz'
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_image.mpr
      refine ⟨(v, (P.act π a, u)), Finset.mem_univ _, ?_⟩
      exact h.symm
    grind
  simp [Model.physicalKernel, Model.physicalRaw, hpos]

end

lemma tsum_norm_finite_average {α ι } [Fintype ι]
    (S) (c) (K : ι → α → ℂ)
    (hsupp : ∀ i a, a ∉ S → K i a = 0) :
    ∑' a, ‖c * ∑ i, K i a‖ ≤
      ‖c‖ * ∑ i, ∑ a ∈ S, ‖K i a‖ := by
  classical
  rw [tsum_eq_sum (s := S) (by
    intro a ha
    simp [show ∀ i, K i a = 0 by grind])]
  calc
    _ ≤
        _ := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        _ = _ := norm_mul _ _
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
    _ = _ := by rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

lemma coefficient_norm_le_patternSup {F } {P } {J m : ℕ}
    (A : Model F P J m) (v)
    (a b : A.BigLabels) (u) :
    ‖(A.pattern v).coefficient a b u‖ ≤
      sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
        ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) := by
  classical
  let cfun : A.BigLabels × A.BigLabels × P.BigAux J → ℝ := fun z =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖
  exact le_csSup ((Set.finite_range cfun).bddAbove) ⟨(a, b, u), rfl⟩

lemma target_label_count_le {P : PrimeGroups} {J ell m }
    (ν : Pattern P J ell m) (hell : 1 ≤ ell) (a)
    (n₀ n₁) (ha : P.physical (J + ell) n₀ a) :
    Fintype.card {b : P.Labels (J + ell) //
      P.physical (J + ell) n₁ b ∧ ν.compatible a b} ≤
      ∏ g : P.Group, (P.omegaGroup g n₁ - (J + ell) + (ell + m)) ^ (ell + m) := by
  classical
  let Good (g : P.Group) := {b : Fin (J + ell) → P.Prime g //
    Function.Injective b ∧ (∀ i, ((b i).val : ℤ) ∣ n₁) ∧
      ∀ i, ν.shared g i → a g i = b i }
  let AllGood := {b : P.Labels (J + ell) //
    P.physical (J + ell) n₁ b ∧ ν.compatible a b}
  let e : AllGood ≃ ∀ g : P.Group, Good g := {
    toFun := fun b g => ⟨b.1 g, ⟨(b.2.1 g).1, (b.2.1 g).2, b.2.2 g⟩⟩
    invFun := fun b => ⟨fun g => (b g).1, by
      constructor
      · intro g
        grind
      · intro g i hi
        grind⟩
    left_inv := by
      grind
    right_inv := by
      grind
  }
  calc
    _ = _ := show Fintype.card AllGood = ∏ g : P.Group, Fintype.card (Good g) by rw [Fintype.card_congr e, Fintype.card_pi]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro g hg
      classical
      let Good : Type := {b : Fin (J + ell) → P.Prime g //
        Function.Injective b ∧ (∀ i, ((b i).val : ℤ) ∣ n₁) ∧
          ∀ i, ν.shared g i → a g i = b i }
      let freeSlots : Finset (Fin (J + ell)) :=
        Finset.univ.filter (fun i => ¬ ν.shared g i)
      let Free := {i : Fin (J + ell) // i ∈ freeSlots}
      let divisors : Finset ℕ := (P.primes g).filter (fun p => (p : ℤ) ∣ n₁)
      let sharedValues : Finset ℕ :=
        (Finset.univ \ ν.changed g).image fun j => (a g (ν.slot j)).val
      let remaining : Finset ℕ := divisors \ sharedValues
      have hchangedJ : (ν.changed g).card ≤ J := by
        simpa using Finset.card_le_card (Finset.subset_univ (ν.changed g))
      have hsharedValuesCard : sharedValues.card = J - (ν.changed g).card := by
        rw [Finset.card_image_of_injective _ (by
            intro i j hij
            apply show Function.Injective ν.slot by
                intro i j hij
                apply Fin.ext
                simpa [Pattern.slot] using congrArg Fin.val hij
            apply (ha g).1
            exact Subtype.ext hij),
          Finset.card_sdiff_of_subset (Finset.subset_univ (ν.changed g))]
        simp
      by_cases hGood : Nonempty Good
      · let b₀ : Good := Classical.choice hGood
        have hM : J + ell ≤ P.omegaGroup g n₁ :=
          by
              classical
              let S : Finset ℕ := Finset.univ.image fun i => (b₀.1 i).val
              calc
                J + ell = S.card := (show S.card = J + ell by
                    rw [Finset.card_image_of_injective _]
                    · simp
                    · intro i j hij
                      grind).symm
                _ ≤ _ := Finset.card_le_card (by grind)
                _ = _ := rfl
        let targetMap : Good → Free → {p : ℕ // p ∈ remaining} := fun b i =>
          ⟨(b.1 i.1).val, by
            apply Finset.mem_sdiff.mpr
            refine ⟨Finset.mem_filter.mpr ⟨(b.1 i.1).property, b.2.2.1 i.1⟩, ?_⟩
            intro hp
            rcases Finset.mem_image.mp hp with ⟨j, hj, hval⟩
            have hshared : ν.shared g (ν.slot j) := ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
            have hmatch := b.2.2.2 (ν.slot j) hshared
            exact (Finset.mem_filter.mp i.2).2 ((show i.1 = ν.slot j from b.2.1 (by grind)) ▸ hshared)⟩
        exact (Fintype.card_le_of_injective targetMap (by
            intro b c hbc
            apply Subtype.ext
            funext i
            by_cases hshared : ν.shared g i
            · grind
            · let iFree : Free := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hshared⟩⟩
              have hv := congrArg (fun f => f iFree) hbc
              grind)).trans (by
            rw [Fintype.card_fun, show Fintype.card {p : ℕ // p ∈ remaining} = remaining.card by simp]
            calc
              _ ≤
                  _ :=
                Nat.pow_le_pow_left (by
                    rw [show remaining.card = P.omegaGroup g n₁ - (J - (ν.changed g).card) by
                        rw [Finset.card_sdiff_of_subset (by
                            intro p hp
                            rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
                            exact Finset.mem_filter.mpr ⟨(a g _).property,
                              by rw [b₀.2.2.2 (ν.slot j) ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩]; exact b₀.2.2.1 (ν.slot j)⟩), hsharedValuesCard]
                        rfl]
                    have hchangedm : (ν.changed g).card ≤ m := ν.bound g
                    omega) _
              _ ≤ _ :=
                Nat.pow_le_pow_right (by omega) (by
                    rw [show Fintype.card Free = freeSlots.card by simp [Free]]
                    classical
                    let sharedWitnesses : Finset (Fin (J + ell)) :=
                      (Finset.univ \ ν.changed g).image ν.slot
                    let freeSlots : Finset (Fin (J + ell)) :=
                      Finset.univ.filter (fun i => ¬ ν.shared g i)
                    have hshared : ∀ i ∈ sharedWitnesses, ν.shared g i := by
                      intro i hi
                      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
                      exact ⟨j, rfl, (Finset.mem_sdiff.mp hj).2⟩
                    have hfree_card : freeSlots.card ≤ ell + (ν.changed g).card := by
                      calc
                        freeSlots.card ≤ _ := Finset.card_le_card (show freeSlots ⊆ Finset.univ \ sharedWitnesses by grind)
                        _ = J + ell - (J - (ν.changed g).card) := by
                          rw [Finset.card_sdiff_of_subset (Finset.subset_univ sharedWitnesses), show sharedWitnesses.card = J - (ν.changed g).card by
                              rw [Finset.card_image_of_injective _ (by
                                  intro i j hij
                                  apply Fin.ext
                                  simpa [Pattern.slot] using congrArg Fin.val hij),
                                Finset.card_sdiff_of_subset (Finset.subset_univ (ν.changed g))]
                              simp]
                          simp
                        _ = ell + (ν.changed g).card := by
                          have hchangedJ : (ν.changed g).card ≤ J := by
                            simpa using Finset.card_le_card (Finset.subset_univ (ν.changed g))
                          omega
                    linarith [ν.bound g]))
      · have hEmpty : IsEmpty Good := ⟨fun b => hGood ⟨b⟩⟩
        simp

section
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (x : ℝ) (hP : P.Admissible F x)
include x hP

lemma physicalRaw_norm_le_terms
    (z z') (hz : P.physical (J + F.ell) z.1 z.2) :
    ‖A.physicalRaw true z z'‖ ≤
      ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
        if P.physical (J + F.ell) z'.1 z'.2 ∧
            (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
            z'.1 = z.1 + A.k * (A.pattern v).D z.2 u then
          (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
            A.damping z.1 * A.damping z'.1 *
            ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
              (fun g => u g.val)‖
        else 0 := by
  classical
  by_cases hz' : P.physical (J + F.ell) z'.1 z'.2
  · rw [Model.physicalRaw, ite_eq_left ⟨hz, hz'⟩]
    calc
      _ ≤
        _ := by
            calc
              _ ≤ _ := norm_sum_le _ _
              _ ≤ _ := by
                apply Finset.sum_le_sum
                intro v hv
                exact norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v hv
        apply Finset.sum_congr rfl
        intro u hu
        by_cases hcond : (A.pattern v).compatible z.2 z'.2 ∧
            (A.pattern v).ban z.2 z'.2 u ∧ z'.1 = z.1 +
              A.k * (A.pattern v).D z.2 u
        · have hnorm :
              ‖((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                  A.damping z.1 * A.damping (z.1 + A.k *
                    ((A.pattern v).D z.2 u : ℤ)) : ℝ) *
                (‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                  (fun g => u g.val) * imaginaryPower ((A.pattern v).D z.2 u) A.zeta‖ : ℂ)‖ =
              (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                A.damping z.1 * A.damping (z.1 + A.k *
                  ((A.pattern v).D z.2 u : ℤ)) *
                ‖(A.pattern v).coefficient (P.restrictBig z.2) (P.restrictBig z'.2)
                  (fun g => u g.val)‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (mul_pos (mul_pos (mul_pos (auxMass_pos_of_admissible _ u hP)
                    (physicalTargetMass_pos_of_admissible _ (V_pos_of_admissible hP)))
                    (damping_pos A z.1))
                    (damping_pos A _)), abs_of_nonneg (norm_nonneg _)]
            rw [norm_mul, norm_imaginaryPower, mul_one]
          grind
        · simp [hz', hcond]
  · rw [Model.physicalRaw, ite_eq_right (by grind)]
    simp [hz']

lemma raw_transition_target_sum_le
    (n) (a) (ha : P.physical (J + F.ell) n a)
    (v) (u) (C) (hC : 0 < C)
    (hgroupBound : ∀ z t V, t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * (z + (F.ell + m) : ℕ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    (∑ z' ∈ possiblePhysicalTargets A n,
      if P.physical (J + F.ell) z'.1 z'.2 ∧
          (A.pattern v).compatible a z'.2 ∧ (A.pattern v).ban a z'.2 u ∧
          z'.1 = n + A.k * (A.pattern v).D a u then
        (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
          A.damping n * A.damping z'.1 *
          ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig z'.2)
            (fun g => u g.val)‖
      else 0) ≤
      (A.pattern v).auxMass u * A.damping n *
        sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
          ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) * C ^ P.count := by
  classical
  let ν := A.pattern v
  let n' := n + A.k * (ν.D a u : ℤ)
  let good : P.Labels (J + F.ell) → Prop := fun b =>
    P.physical (J + F.ell) n' b ∧ ν.compatible a b
  let coeff : P.Labels (J + F.ell) → ℝ := fun b =>
    ‖ν.coefficient (P.restrictBig a) (P.restrictBig b) (fun g => u g.val)‖
  let csup : ℝ := sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
    ‖ν.coefficient z.1 z.2.1 z.2.2‖))
  let f : A.State → ℝ := fun z' =>
    if P.physical (J + F.ell) z'.1 z'.2 ∧ ν.compatible a z'.2 ∧
        ν.ban a z'.2 u ∧ z'.1 = n' then
      ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping z'.1 *
        ‖ν.coefficient (P.restrictBig a) (P.restrictBig z'.2) (fun g => u g.val)‖
    else 0
  have hpositionSum :
      ∑ z' ∈ possiblePhysicalTargets A n, f z' =
        ∑ b : P.Labels (J + F.ell),
          if good b ∧ ν.ban a b u then
            ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' * coeff b
          else 0 := by
    simpa [f, good, coeff, n', and_assoc] using
      show ∑ z ∈ Erdos821.P3Core.possiblePhysicalTargets A n, f z = ∑ a : A.Labels, f (n', a) by
          have hlabels : ∀ a, (n', a) ∈ Erdos821.P3Core.possiblePhysicalTargets A n := (by
                intro b
                apply Finset.mem_product.mpr
                constructor
                · exact Finset.mem_image.mpr ⟨(v, (a, u)), Finset.mem_univ _, rfl⟩
                grind)
          have hzero : ∀ z ∈ Erdos821.P3Core.possiblePhysicalTargets A n, z.1 ≠ n' → f z = 0 := (by grind)
          classical
          let T : Finset (ℤ × A.Labels) := Finset.univ.image fun a : A.Labels => (n', a)
          calc
            _ = _ := (Finset.sum_subset (show T ⊆ Erdos821.P3Core.possiblePhysicalTargets A n by grind) (by grind)).symm
            _ = ∑ a ∈ Finset.univ, f _ := by
              dsimp [T]
              exact Finset.sum_image (by
                intro a ha b hb hab
                grind)
            _ = ∑ a : A.Labels, f _ := by simp
  have hweight : 0 < ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' :=
    mul_pos (mul_pos (mul_pos (auxMass_pos_of_admissible ν u hP)
      (physicalTargetMass_pos_of_admissible ν (V_pos_of_admissible hP)))
      (damping_pos A n)) (damping_pos A n')
  have hgoodSum : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
      csup *
        ∏ g : P.Group, (P.omegaGroup g n' - (J + F.ell) + (F.ell + m)) ^ (F.ell + m) := by
    simpa [ν] using by
        classical
        let good : P.Labels (J + F.ell) → Prop := fun b =>
          P.physical (J + F.ell) n' b ∧ (A.pattern v).compatible a b
        let coeff : P.Labels (J + F.ell) → ℝ := fun b =>
          ‖(A.pattern v).coefficient (P.restrictBig a) (P.restrictBig b) (fun g => u g.val)‖
        let csup : ℝ := sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
          ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
        have hsum : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
            ∑ b : P.Labels (J + F.ell), if good b then csup else 0 := by
          apply Finset.sum_le_sum
          grind [coefficient_norm_le_patternSup]
        have hconst : (∑ b : P.Labels (J + F.ell), if good b then csup else 0) =
            csup * Fintype.card {b : P.Labels (J + F.ell) // good b} := by
          rw [← Finset.sum_filter]
          simp [Fintype.card_subtype, mul_comm]
        calc
          _ ≤
              csup * Fintype.card {b : P.Labels (J + F.ell) // good b} := by
                grind
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast target_label_count_le (A.pattern v) F.ell_pos a n n' ha) (by
                exact (norm_nonneg _).trans (by simpa [csup] using (coefficient_norm_le_patternSup A v (P.restrictBig a) (P.restrictBig a)
                      (fun g => u g.val))))
  have hbanDrop :
      (∑ b : P.Labels (J + F.ell),
        if good b ∧ ν.ban a b u then
          ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' * coeff b
        else 0) ≤
        ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' *
          ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0 := by
    calc
      _ ≤
        ∑ b : P.Labels (J + F.ell),
          if good b then
            ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' * coeff b
          else 0 := by
          apply Finset.sum_le_sum
          intro b hb
          by_cases hg : good b
          · by_cases hban : ν.ban a b u <;> simp [hg, hban]; positivity
          grind
      _ = ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' *
            ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0 := by
          rw [Finset.mul_sum]
          grind
  have hcoefNonneg : 0 ≤ csup := by
    exact (norm_nonneg _).trans (by simpa [ν, csup] using (coefficient_norm_le_patternSup A v (P.restrictBig a) (P.restrictBig a)
          (fun g => u g.val)))
  have hgoodSum' : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) ≤
      csup * ∏ g : P.Group,
        (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m)) ^ (F.ell + m) : ℕ) : ℝ) := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using hgoodSum
  have hsourceWeightNonneg : 0 ≤ ν.auxMass u * A.damping n :=
    mul_nonneg (auxMass_pos_of_admissible ν u hP).le (damping_pos A n).le
  have htailNonneg : 0 ≤ ν.physicalTargetMass * A.damping n' :=
    by nlinarith
  change ∑ z' ∈ possiblePhysicalTargets A n, f z' ≤
    ν.auxMass u * A.damping n * csup * C ^ P.count
  by_cases hGood : Nonempty {b : P.Labels (J + F.ell) // good b}
  · let b₀ : {b : P.Labels (J + F.ell) // good b} := Classical.choice hGood
    calc
      ∑ z' ∈ possiblePhysicalTargets A n, f z' ≤
          ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' *
            ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0 := by
        linarith
      _ = ν.auxMass u * A.damping n *
          (ν.physicalTargetMass * A.damping n' *
            ∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) := by ring
      _ ≤ ν.auxMass u * A.damping n *
          (ν.physicalTargetMass * A.damping n' *
            (csup * ∏ g : P.Group,
              (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ))) := by
        nlinarith
      _ = _ := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (show ν.physicalTargetMass * A.damping n' * ∏ g : P.Group, (((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) ^ (F.ell + m) : ℕ) : ℝ) ≤ C ^ P.count by
            have hV := (V_lower_of_admissible hP)
            classical
            calc
              _
                = ∏ g : P.Group,
                    P.V g ^ (-(ν.t g : ℤ)) *
                      F.q ^ (((P.omegaGroup g n' - (J + F.ell) : ℕ) : ℝ) / 2) *
                      ((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) := by
                    rw [Pattern.physicalTargetMass, show A.damping n' = ∏ g : P.Group, F.q ^ (((P.omegaGroup g n' - (J + F.ell) : ℕ) : ℝ) / 2) by
                        have hOmega : (P.omega n' : ℝ) = ∑ g : P.Group, (P.omegaGroup g n' : ℝ) := by
                          rw [PrimeGroups.omega, Nat.cast_sum]
                        have hMsum : ((J + F.ell : ℕ) : ℝ) * (P.count : ℝ) =
                            ∑ _g : P.Group, ((J + F.ell : ℕ) : ℝ) := by
                          simp [Nat.cast_add, mul_comm]
                          ring
                        change F.q ^ (((P.omega n' : ℝ) - (J + F.ell) * P.count) / 2) = _
                        rw [show (P.omega n' - (J + F.ell) * P.count) / 2 = ∑ g : P.Group, (P.omegaGroup g n' - (J + F.ell : ℝ)) / 2 by
                            rw [hOmega]
                            rw [show (J + F.ell) * (P.count : ℝ) = ∑ _g : P.Group, (J + (F.ell : ℝ)) by grind, ← Finset.sum_sub_distrib, ← Finset.sum_div], Real.rpow_sum_of_pos F.q_pos]
                        apply Finset.prod_congr rfl
                        intro g hg
                        rw [Nat.cast_sub ((omegaGroup_ge_of_physical n' b₀.1 b₀.2.1) g)]
                        simp,
                      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                    grind
              _ ≤ _ := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using
                  show ∏ g : P.Group, P.V g ^ (-(ν.t g : ℤ)) * ((P.omegaGroup g n' - (J + F.ell) + (F.ell + m) : ℕ) : ℝ) ^ (F.ell + m) * F.q ^ (((P.omegaGroup g n' - (J + F.ell) : ℕ) : ℝ) / 2) ≤ C ^ P.count by
                      classical
                      calc
                        _ ≤
                            ∏ _g : P.Group, C := by
                          apply Finset.prod_le_prod₀
                          · intro g hg
                            exact mul_nonneg
                              (mul_nonneg (zpow_pos (lt_of_lt_of_le F.vMin_pos (hV g)) _).le (pow_nonneg (Nat.cast_nonneg _) _))
                              (Real.rpow_nonneg F.q_pos.le _)
                          intro g hg
                          simpa [Pattern.t] using hgroupBound
                            _ _ _ (show ν.t g ≤ F.ell + m by
                                dsimp [Pattern.t]
                                exact Nat.add_le_add_left (ν.bound g) F.ell) (hV g)
                        _ = _ := by simp) (mul_nonneg hsourceWeightNonneg hcoefNonneg)
      _ = ν.auxMass u * A.damping n *
          csup * C ^ P.count := by ring
  · have hcoeffZero : (∑ b : P.Labels (J + F.ell), if good b then coeff b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      by_cases hg : good b
      · exact (hGood ⟨b, hg⟩).elim
      grind
    have hsumZero : ∑ z' ∈ possiblePhysicalTargets A n, f z' ≤ 0 := by
      nlinarith
    have hright : 0 ≤ ν.auxMass u * A.damping n *
        csup * C ^ P.count := by
      positivity
    exact hsumZero.trans hright

end

def swapPatternCoefficient {P : PrimeGroups} {J ell m : ℕ}
    (ν : Pattern P J ell m) : Pattern P J ell m where
  changed := ν.changed
  small := ν.small
  bound := ν.bound
  coefficient := fun a b u => ν.coefficient b a u
  coefficient_aux_ext := by
    intro a b u v huv
    exact ν.coefficient_aux_ext b a u v huv

def reversePhysicalModel {F } {P } {J m }
    (A : Model F P J m) : Model F P J m where
  patternCount := A.patternCount
  pattern := fun v => swapPatternCoefficient (A.pattern v)
  k := -A.k
  zeta := A.zeta

lemma pattern_D_eq_of_compatible {P } {J ell m }
    (ν : Pattern P J ell m) (a b) (u)
    (hab : ν.compatible a b) : ν.D a u = ν.D b u := by
  classical
  apply Finset.prod_congr rfl
  intro g hg
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hchanged : i ∈ ν.changed g
  · grind
  · simp [hchanged, hab g _ ⟨i, rfl, hchanged⟩]

variable {F : FixedData} {P : PrimeGroups}

section
variable {J m : ℕ} (A : Model F P J m)

lemma reversePhysicalModel_patternMass : (reversePhysicalModel A).patternMass = A.patternMass := by
  classical
  unfold Model.patternMass reversePhysicalModel
  apply Finset.sum_congr rfl
  intro v hv
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨(z.2.1, z.1, z.2.2), ?_⟩
    rfl
  · rintro ⟨z, rfl⟩
    refine ⟨(z.2.1, z.1, z.2.2), ?_⟩
    rfl

section
variable (n n' : ℤ) (a b : A.Labels)

lemma physicalRaw_reverse_eq :
    A.physicalRaw true (n', b) (n, a) =
      (reversePhysicalModel A).physicalRaw true (n, a) (n', b) := by
  classical
  unfold reversePhysicalModel
  by_cases hsrc : P.physical (J + F.ell) n' b
  · by_cases htgt : P.physical (J + F.ell) n a
    · unfold Model.physicalRaw
      rw [ite_eq_left ⟨hsrc, htgt⟩, ite_eq_left ⟨htgt, hsrc⟩]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro u hu
      let ν := A.pattern v
      let νrev := swapPatternCoefficient ν
      have hcompatible : ν.compatible b a ↔ νrev.compatible a b := by
        constructor
        · intro h g i hi
          exact (h g i hi).symm
        · intro h g i hi
          exact (h g i hi).symm
      have hban : ν.ban b a u ↔ νrev.ban a b u := by
        simp [νrev, swapPatternCoefficient, Pattern.ban, and_comm]
      have hDrev : νrev.D a u = ν.D a u := rfl
      have hcond (hD : ν.D b u = ν.D a u) :
          ν.compatible b a ∧ ν.ban b a u ∧ n = n' + A.k * (ν.D b u : ℤ) ↔
            νrev.compatible a b ∧ νrev.ban a b u ∧
              n' = n + -A.k * (νrev.D a u : ℤ) := by
        grind
      by_cases hL : ν.compatible b a ∧ ν.ban b a u ∧
          n = n' + A.k * (ν.D b u : ℤ)
      · have hD := pattern_D_eq_of_compatible ν b a u hL.1
        have hR := (hcond hD).mp hL
        rw [ite_eq_left hL, ite_eq_left hR]
        change
          (ν.auxMass u * ν.physicalTargetMass * A.damping n' * A.damping n : ℝ) *
            (‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.val) *
              imaginaryPower (ν.D b u) A.zeta‖ : ℂ) =
          (ν.auxMass u * ν.physicalTargetMass * A.damping n * A.damping n' : ℝ) *
            ‖ν.coefficient (P.restrictBig b) (P.restrictBig a) (fun g => u g.val) *
              imaginaryPower (ν.D a u) A.zeta‖
        rw [hD]
        ring_nf
      grind [pattern_D_eq_of_compatible]
    · simp [Model.physicalRaw, htgt]
  · simp [Model.physicalRaw, hsrc]

lemma physicalKernel_reverse_eq :
    A.physicalKernel true (n', b) (n, a) =
      (reversePhysicalModel A).physicalKernel true (n, a) (n', b) := by
  classical
  unfold Model.physicalKernel
  congr 1
  rw [Finset.sum_comm]
  grind [physicalRaw_reverse_eq]

end

lemma physicalKernel_row_bound_of_C (x) (hP : P.Admissible F x)
    (n) (a) (ha : P.physical (J + F.ell) n a)
    (C) (hC : 0 < C)
    (hgroupBound : ∀ z t V, t ≤ F.ell + m → F.vMin ≤ V →
      V ^ (-(t : ℤ)) * (z + (F.ell + m) : ℕ) ^ (F.ell + m) *
        F.q ^ ((z : ℝ) / 2) ≤ C) :
    ∑' z' : A.State, (A.physicalKernel true (n, a) z').re ≤
      A.patternMass * C ^ P.count := by
  classical
  let Perm := P.Permutations (J + F.ell)
  let Idx := Perm × Perm
  let c : ℂ := (Fintype.card Perm ^ 2)⁻¹
  let K : Idx → A.State → ℂ := fun q z' =>
    A.physicalRaw true (n, P.act q.1 a) (z'.1, P.act q.2 z'.2)
  have hkEq (z' : A.State) :
      A.physicalKernel true (n, a) z' = c * ∑ q : Idx, K q z' := by
    simp only [Model.physicalKernel]
    dsimp [c, K, Idx, Perm]
    rw [← Fintype.sum_prod_type
      (fun q =>
        A.physicalRaw true (n, P.act q.1 a) (z'.1, P.act q.2 z'.2))]
  have hKzero : ∀ q z', z' ∉ possiblePhysicalTargets A n → K q z' = 0 := by
    intro q z' hz'
    rcases q with ⟨π, τ⟩
    have hact : (z'.1, P.act τ z'.2) ∉ possiblePhysicalTargets A n := by
      intro hmem
      exact (show z'.1 ∉ possiblePhysicalPositions A n by
          intro hmem
          exact hz' (Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩)) (Finset.mem_product.mp hmem).1
    grind [physicalRaw_zero_outside_targets]
  have hpermNonempty : Nonempty Perm := ⟨fun _ => Equiv.refl _⟩
  have hcancel : ‖c‖ * Fintype.card Idx = 1 := by
    rw [norm_inv, norm_pow, Complex.norm_natCast, Fintype.card_prod, Nat.cast_mul]
    field_simp
  have hsumNorm : ∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖ =
      ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalKernel true (n, a) z'‖ :=
    tsum_eq_sum (fun z' hz' => by simp [physicalKernel_zero_outside_targets A n a z' hz'])
  calc
    _ =
        ∑ z' ∈ possiblePhysicalTargets A n, (A.physicalKernel true (n, a) z').re := tsum_eq_sum (fun z' hz' => by simp [physicalKernel_zero_outside_targets A n a z' hz'])
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z' hz'
      exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ = _ := hsumNorm.symm
    _ ≤ _ := by
        calc
          _ ≤
              _ := by
                  calc
                    ∑' z' : A.State, ‖A.physicalKernel true (n, a) z'‖ =
                        ∑' z' : A.State, ‖c * ∑ q : Idx, K q z'‖ := by
                      grind
                    _ ≤ _ :=
                      tsum_norm_finite_average _ c K hKzero
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (by
                calc
                  _ ≤
                      ∑ _q : Idx, A.patternMass * C ^ P.count := by
                    apply Finset.sum_le_sum
                    intro q hq
                    rcases q with ⟨π, τ⟩
                    rw [sum_possibleTargets_act A n τ (fun z' => ‖A.physicalRaw true (n, P.act π a) z'‖)]
                    have ha := (physical_act π n a ha)
                    classical
                    have hV : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_admissible hP g
                    have hAux (v : Fin A.patternCount) :
                        ∑ u : P.Aux J, (A.pattern v).auxMass u = 1 := by
                      simpa [Pattern.auxMass] using by
                          have hV : ∀ g : P.Group, P.V g ≠ 0 := (by grind)
                          classical
                          have hgroup (g : P.Group) :
                              ∑ u : Fin J → P.Prime g, ∏ i, P.mu g (u i) = 1 := by
                            calc
                              ∑ u : Fin J → P.Prime g, ∏ i, P.mu g (u i) =
                                  (∑ p : P.Prime g, P.mu g p) ^ J := (Fintype.sum_pow _ _).symm
                              _ = 1 := by rw [show ∑ p : P.Prime g, P.mu g p = 1 by
                                  classical
                                  change ∑ p : P.Prime g, (P.V g * p.val)⁻¹ = 1
                                  calc
                                    _ =
                                        (P.V g)⁻¹ * ∑ p : P.Prime g, (p.val : ℝ)⁻¹ := by
                                      rw [Finset.mul_sum]
                                      grind
                                    _ = (P.V g)⁻¹ * P.V g := by rw [sum_reciprocal_primes_subtype]
                                    _ = 1 := inv_mul_cancel₀ (hV g)]; simp
                          change ∑ u : ∀ g : P.Group, Fin J → P.Prime g, ∏ g, ∏ i, P.mu g (u g i) = 1
                          rw [← Fintype.prod_sum
                            (fun g : P.Group => fun u : Fin J → P.Prime g => ∏ i, P.mu g (u i))]
                          calc
                            _ =
                                ∏ _g : P.Group, (1 : ℝ) := by
                                  apply Finset.prod_congr rfl
                                  intro g hg
                                  exact hgroup g
                            _ = 1 := by simp
                    let supv : Fin A.patternCount → ℝ := fun v =>
                      sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
                        ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
                    have hsourceDamp : A.damping n ≤ 1 := by
                        have homega : (J + F.ell) * P.count ≤ (P.omega n : ℝ) := by
                          exact_mod_cast by
                              classical
                              calc
                                _ = _ := by simp [Nat.mul_comm]
                                _ ≤ _ :=
                                  Finset.sum_le_sum fun g hg => omegaGroup_ge_of_physical n (P.act π a) ha g
                                _ = _ := rfl
                        have he : 0 ≤ ((P.omega n : ℝ) - (J + F.ell) * P.count) / 2 := by
                          linarith
                        exact Real.rpow_le_one F.q_pos.le F.q_lt.le he
                    have hsourceDampNonneg : 0 ≤ A.damping n := (damping_pos A n).le
                    have hpatternSups : ∑ v : Fin A.patternCount, supv v = A.patternMass := rfl
                    have hpatternNonneg : 0 ≤ A.patternMass := by
                        classical
                        unfold Model.patternMass
                        apply Finset.sum_nonneg
                        intro v hv
                        apply Real.sSup_nonneg
                        grind
                    have hCpow : 0 ≤ C ^ P.count := pow_nonneg hC.le _
                    calc
                      ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, P.act π a) z'‖ ≤
                          ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
                            (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count := by
                                calc
                                  ∑ z' ∈ possiblePhysicalTargets A n, ‖A.physicalRaw true (n, P.act π a) z'‖ ≤
                                      ∑ z' ∈ possiblePhysicalTargets A n, ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
                                        if P.physical (J + F.ell) z'.1 z'.2 ∧
                                            (A.pattern v).compatible (P.act π a) z'.2 ∧ (A.pattern v).ban (P.act π a) z'.2 u ∧
                                            z'.1 = n + A.k * (A.pattern v).D (P.act π a) u then
                                          (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                                            A.damping n * A.damping z'.1 *
                                            ‖(A.pattern v).coefficient (P.restrictBig (P.act π a)) (P.restrictBig z'.2)
                                              (fun g => u g.val)‖
                                        else 0 := by
                                    apply Finset.sum_le_sum
                                    grind [physicalRaw_norm_le_terms]
                                  _ = ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
                                      ∑ z' ∈ possiblePhysicalTargets A n,
                                        if P.physical (J + F.ell) z'.1 z'.2 ∧
                                            (A.pattern v).compatible (P.act π a) z'.2 ∧ (A.pattern v).ban (P.act π a) z'.2 u ∧
                                            z'.1 = n + A.k * (A.pattern v).D (P.act π a) u then
                                          (A.pattern v).auxMass u * (A.pattern v).physicalTargetMass *
                                            A.damping n * A.damping z'.1 *
                                            ‖(A.pattern v).coefficient (P.restrictBig (P.act π a)) (P.restrictBig z'.2)
                                              (fun g => u g.val)‖
                                        else 0 := by
                                    rw [Finset.sum_comm]
                                    apply Finset.sum_congr rfl
                                    intro v hv
                                    rw [Finset.sum_comm]
                                  _ ≤ ∑ v : Fin A.patternCount, ∑ u : P.Aux J,
                                      (A.pattern v).auxMass u * A.damping n *
                                        sSup (Set.range (fun z : A.BigLabels × A.BigLabels × P.BigAux J =>
                                          ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) * C ^ P.count := by
                                    apply Finset.sum_le_sum
                                    intro v hv
                                    apply Finset.sum_le_sum
                                    grind [raw_transition_target_sum_le]
                      _ = A.damping n * C ^ P.count * A.patternMass := by
                        calc
                          _ = ∑ v : Fin A.patternCount, A.damping n * C ^ P.count * supv v := by
                            apply Finset.sum_congr rfl
                            intro v hv
                            calc
                              ∑ u : P.Aux J,
                                  (A.pattern v).auxMass u * A.damping n * supv v * C ^ P.count =
                                  A.damping n * C ^ P.count * supv v *
                                    ∑ u : P.Aux J, (A.pattern v).auxMass u := by
                                calc
                                  _ = ∑ u : P.Aux J, A.damping n * C ^ P.count * supv v *
                                      (A.pattern v).auxMass u := by
                                    grind
                                  _ = _ := by rw [Finset.mul_sum]
                              _ = A.damping n * C ^ P.count * supv v := by
                                grind
                          _ = _ := by
                            rw [← Finset.mul_sum]
                          _ = A.damping n * C ^ P.count * A.patternMass := by grind
                      _ ≤ _ := by
                        calc
                          _ ≤ 1 * C ^ P.count * A.patternMass := by
                            gcongr
                          _ = A.patternMass * C ^ P.count := by ring
                  _ = Fintype.card Idx * (A.patternMass * C ^ P.count) := by simp) (norm_nonneg _)
          _ = _ := by
            grind

end

lemma constant_group_power_le_log_power {x }
    (hP : P.Admissible F x) (hL : 1 ≤ L x) (C) (hC : 0 < C) :
    C ^ P.count ≤ L x ^ (2 * F.C₀ * Real.log (max 1 C)) := by
  let Cbar : ℝ := max 1 C
  have hCbarOne : 1 ≤ Cbar := le_max_left _ _
  have hlogNonneg : 0 ≤ Real.log Cbar := Real.log_nonneg hCbarOne
  have hcount := show (P.count : ℝ) ≤ 2 * F.C₀ * T x by
      classical
      rcases hP with ⟨_, hsmall, _, hbig, _, _⟩
      have hcount : P.count =
          P.smallGroups.card + (P.bigGroups.card : ℝ) := by
        exact_mod_cast (show P.smallGroups.card + P.bigGroups.card = P.count by
            simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using
              Finset.card_filter_add_card_filter_not
                (s := Finset.univ) (fun g => P.big g = false)).symm
      linarith
  have hCpow : C ^ P.count ≤ Cbar ^ P.count :=
    pow_le_pow_left₀ hC.le (le_max_right _ _) _
  calc
    C ^ P.count ≤ Cbar ^ P.count := hCpow
    _ = _ := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hCbarOne)]
    _ ≤ Real.exp (2 * F.C₀ * Real.log Cbar * T x) := Real.exp_le_exp.mpr (by nlinarith)
    _ = L x ^ (2 * F.C₀ * Real.log Cbar) := by
      rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hL)]
      congr 1
      simp [T]
      ring
