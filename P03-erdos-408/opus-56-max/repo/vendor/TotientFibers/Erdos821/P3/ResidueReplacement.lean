module

public import Erdos821.Blueprint.Graph
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public noncomputable section

open Filter Erdos821.Blueprint.Graph

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Core

lemma exp_nat_pow_eq (y) (n : ℕ) :
    Real.exp y ^ n = Real.exp ((n : ℝ) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, Real.exp_add]

lemma factorial_tail_small_of_linear_degree {lambdaTot } (hlambda : 0 ≤ lambdaTot)
    (n : ℕ) (hn : 0 < n)
    (hratio : Real.exp 1 * lambdaTot / n ≤ 1 / 2) :
    lambdaTot ^ n / (n.factorial : ℝ) ≤ (1 / 2) ^ n := by
  calc
    _ ≤
        _ :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (show ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) by
          have hnge : (1 : ℝ) ≤ n := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
          have hfac := (le_div_iff₀ (by positivity)).mp (show 1 ≤ Stirling.stirlingSeq n by
              have hseq0 := by
                  have hlog := Stirling.log_stirlingSeq_bounded_by_constant (n - 1)
                  have hconst : 0 < 1 - 1 / 12 - Real.log 2 / 2 := by
                    have hlog2 : Real.log 2 < 1 := by
                      linarith [Real.log_lt_sub_one_of_pos (show 0 < 2 by norm_num) (show 2 ≠ 1 by norm_num)]
                    nlinarith
                  simpa [Real.exp_log (Stirling.stirlingSeq'_pos (n - 1))] using Real.exp_le_exp.mpr (show 0 ≤ Real.log (Stirling.stirlingSeq (n - 1 + 1)) by linarith)
              grind)
          have hroot : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
            apply Real.one_le_sqrt.mpr
            nlinarith
          nlinarith)
    _ = (Real.exp 1 * lambdaTot / n) ^ n := by
      calc
        _ =
            lambdaTot ^ n / (n ^ n / Real.exp 1 ^ n) := by ring
        _ = Real.exp 1 ^ n * lambdaTot ^ n / n ^ n := by
              grind
        _ = (Real.exp 1 * lambdaTot) ^ n / n ^ n := by ring
        _ = _ := by ring
    _ ≤ (1 / 2) ^ n := by gcongr

lemma card_biUnion_le_sum_card {α β } [DecidableEq β]
    (s : Finset α) (t : α → Finset β) :
    (s.biUnion t).card ≤ ∑ a ∈ s, (t a).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      grind

section
variable {F : FixedData} {P : PrimeGroups} {x : ℝ} (hP : P.Admissible F x)
include hP

lemma groupPrime_upper_of_admissible (hL : 1 ≤ L x) (p : P.GroupPrime) :
    (p.val : ℝ) ≤ Real.exp (L x ^ F.d) := by
  rcases Finset.mem_biUnion.mp (show p.val ∈ Finset.univ.biUnion P.primes by simpa [PrimeGroups.allPrimes] using p.property) with ⟨g, hg, hpg⟩
  rcases hP with ⟨_, _, _, _, _, hprime⟩
  have hp := hprime g p.val hpg
  cases hb : P.big g with
  | true =>
      grind
  | false =>
      simp [hb] at hp
      exact hp.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (le_of_lt (lt_trans F.bc F.cd))))

lemma group_count_le_two_C0_mul_T :
    P.count ≤ 2 * F.C₀ * T x := by
  classical
  rcases hP with ⟨_, hsmall, _, hbig, _⟩
  have hgroupsR : P.smallGroups.card + (P.bigGroups.card : ℝ) = P.count := by
    exact_mod_cast by
        simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using Finset.card_filter_add_card_filter_not
              (s := Finset.univ) (p := fun g => P.big g = false)
  linarith

lemma allPrimes_sum_le_exp_bound (hL : 1 ≤ L x) :
    ∑ p ∈ P.allPrimes, (p : ℝ) ≤
      3 * P.count * Real.exp (2 * L x ^ F.d) := by
  classical
  let M : ℝ := Real.exp (L x ^ F.d)
  have hMpos : 0 < M := Real.exp_pos _
  have hMge1 : 1 ≤ M := by
    apply Real.one_le_exp_iff.mpr
    positivity
  have hceil : (Nat.ceil M : ℝ) < M + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P.Group)) P.primes := by
    intro g hg k hk hne
    exact P.disjoint g k hne
  have hsumParts :
      ∑ p ∈ P.allPrimes, (p : ℝ) =
        ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ) := by
    simpa [PrimeGroups.allPrimes] using
      Finset.sum_biUnion hdisj (f := fun p : ℕ => (p : ℝ))
  calc
    _ =
        _ := hsumParts
    _ ≤ _ := Finset.sum_le_sum fun g hg => (show ∀ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ) ≤ 3 * M ^ 2 by
        intro g
        have hcard : (P.primes g).card ≤ Nat.ceil M + 1 := by
          calc
            (P.primes g).card ≤ (Finset.Iic (Nat.ceil M)).card := Finset.card_le_card (by
                intro p hp
                have hpM := groupPrime_upper_of_admissible hP hL
                  (⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩⟩ : P.GroupPrime)
                have hpnat : p ≤ Nat.ceil M := by
                  have hreal : (p : ℝ) ≤ (Nat.ceil M : ℝ) := by
                    dsimp [M] at hpM ⊢
                    exact hpM.trans (Nat.le_ceil _)
                  exact_mod_cast hreal
                exact Finset.mem_Iic.mpr hpnat)
            _ = Nat.ceil M + 1 := by simp
        calc
          ∑ p ∈ P.primes g, (p : ℝ) ≤
              ∑ p ∈ P.primes g, M := by
                apply Finset.sum_le_sum
                intro p hp
                have hpM := groupPrime_upper_of_admissible hP hL
                  (⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩⟩ : P.GroupPrime)
                omega
          _ = (P.primes g).card * M := by simp
          _ ≤ ((Nat.ceil M + 1 : ℕ) : ℝ) * M := by
                gcongr
          _ ≤ 3 * M ^ 2 := by
                have hcardR : ((Nat.ceil M + 1 : ℕ) : ℝ) ≤ M + 2 := by
                  grind
                nlinarith) g
    _ = 3 * P.count * (Real.exp (L x ^ F.d) * Real.exp (L x ^ F.d)) := by
          simp [M]
          ring
    _ = 3 * P.count * Real.exp (L x ^ F.d + L x ^ F.d) := by
          rw [← Real.exp_add]
    _ = 3 * P.count * Real.exp (2 * L x ^ F.d) := by
          ring

end

lemma groupPrime_sum_eq_allPrimes {P : PrimeGroups} (f : ℕ → ℝ) :
    ∑ p : P.GroupPrime, f p.val = ∑ p ∈ P.allPrimes, f p := by
  classical
  change ∑ p ∈ P.allPrimes.attach, f p.val = _
  rw [Finset.sum_attach]

lemma tendsto_T_div_L_rpow (r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => T x / L x ^ r) atTop (nhds 0) := by
  simpa [T, L, Function.comp_def] using ((isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero).comp (by
      exact Real.tendsto_log_atTop)

lemma eventually_const_mul_L_le_exp_Lpow (c d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, c * L x ≤ Real.exp (L x ^ d) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [show ∀ᶠ x : ℝ in atTop, c * ((L x ^ d) ^ d⁻¹ * Real.exp (- L x ^ d)) < 1 by
      simpa [mul_assoc] using
        (show Tendsto (fun x => c * (L x ^ d) ^ d⁻¹ * Real.exp (- L x ^ d)) atTop (nhds 0) by simpa [mul_assoc] using tendsto_const_nhds.mul ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d⁻¹ 1 (by norm_num)).comp ((tendsto_rpow_atTop hd).comp hL))).eventually (Iio_mem_nhds (by norm_num)), hL.eventually_ge_atTop 1] with x hx hLx
  have hpowEq : (L x ^ d) ^ d⁻¹ = L x :=
    Real.rpow_rpow_inv (le_trans (by norm_num) hLx) hd.ne'
  have hsmall' : c * L x * Real.exp (- L x ^ d) < 1 := by
    nlinarith
  exact (div_lt_one (Real.exp_pos _)).mp (by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      omega) |>.le

lemma eventually_const_mul_L_rpow_le_exp_L_rpow
    (c s d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, c * L x ^ s ≤ Real.exp (L x ^ d) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  filter_upwards [show ∀ᶠ x : ℝ in atTop, c * ((L x ^ d) ^ (s / d) * Real.exp (- L x ^ d)) < 1 by
      simpa [mul_assoc] using
        (show Tendsto (fun x => c * (L x ^ d) ^ (s / d) * Real.exp (- L x ^ d)) atTop (nhds 0) by simpa [mul_assoc] using tendsto_const_nhds.mul ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / d) 1 (by norm_num)).comp ((tendsto_rpow_atTop hd).comp hL))).eventually (Iio_mem_nhds (by norm_num)), hL.eventually_gt_atTop 0] with x hx hLx
  have hsmall' : c * L x ^ s * Real.exp (- L x ^ d) < 1 := by
    simpa [show (L x ^ d) ^ (s / d) = L x ^ s by
        rw [← Real.rpow_mul (le_of_lt hLx) d (s / d)]
        grind, mul_assoc] using hx
  exact (div_lt_one (Real.exp_pos _)).mp (by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      omega) |>.le

lemma L_rpow_052_mul_rpow_div_eq_inv {x d : ℝ} (hL : 1 ≤ L x) :
    L x ^ ((52 : ℝ) / 100) * L x ^ d / L x =
      (L x ^ (48 / 100 - d))⁻¹ := by
  have hLpos : 0 < L x := by linarith
  calc
    _ =
        _ := by
          rw [← Real.rpow_add hLpos]
    _ = _ := by
          simpa [Real.rpow_one] using
            (Real.rpow_sub hLpos (52 / 100 + d) 1).symm
    _ = L x ^ (- (48 / 100 - d)) := by ring
    _ = (L x ^ (48 / 100 - d))⁻¹ := by
          rw [Real.rpow_neg hLpos.le]

lemma dyad_card_real_lower_of_two_le {X } (hX : 2 ≤ X) :
    X / 2 ≤ (dyad X).card := by
  have hcard : (dyad X).card = ⌈2 * X⌉ - (⌈X⌉ : ℝ) := by
    exact_mod_cast Int.card_Ico_of_le (⌈X⌉) ⌈2 * X⌉ (Int.ceil_le_ceil (by linarith))
  have hhi : 2 * X ≤ ⌈2 * X⌉ := by exact_mod_cast Int.le_ceil (2 * X)
  have hlo : (⌈X⌉ : ℝ) < X + 1 := by exact_mod_cast Int.ceil_lt_add_one X
  linarith

lemma interval_modEq_count_error (a b r v) (hr : 0 < r) (hab : a ≤ b) :
    abs ({z ∈ Finset.Ico a b | z ≡ v [ZMOD r]}.card -
      (Finset.Ico a b).card / (r : ℝ)) ≤ 1 := by
  let ya : ℚ := (a - v) / r
  let yb : ℚ := (b - v) / r
  have hceil : ⌈ya⌉ ≤ ⌈yb⌉ := Int.ceil_le_ceil (by
      dsimp [ya, yb]
      gcongr)
  have hcard : (Finset.Ico a b).card = (b : ℝ) - a := by
    exact_mod_cast Int.card_Ico_of_le a b hab
  have hcountR :
      ({z ∈ Finset.Ico a b | z ≡ v [ZMOD r]}.card : ℝ) =
        (⌈yb⌉ : ℝ) - ⌈ya⌉ := by
    exact_mod_cast by
        have hc := Int.Ico_filter_modEq_card a b hr v
        grind
  have hya : (ya : ℝ) ≤ (⌈ya⌉ : ℝ) := by
    exact_mod_cast Int.le_ceil ya
  have hyb : (yb : ℝ) ≤ (⌈yb⌉ : ℝ) := by
    exact_mod_cast Int.le_ceil yb
  have hya' : (⌈ya⌉ : ℝ) < ya + 1 := by
    exact_mod_cast Int.ceil_lt_add_one ya
  have hyb' : (⌈yb⌉ : ℝ) < yb + 1 := by
    exact_mod_cast Int.ceil_lt_add_one yb
  have hyaR : (ya : ℝ) = ((a : ℝ) - v) / r := by
    dsimp [ya]
    push_cast
    ring
  have hybR : (yb : ℝ) = ((b : ℝ) - v) / r := by
    dsimp [yb]
    push_cast
    ring
  have hratio : (Finset.Ico a b).card / r = (yb : ℝ) - ya := by
    grind
  grind

section

variable {ι : Type*}

def elementarySymmetric (x : ι → ℝ) (s : Finset ι) (k)  :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

section
variable [DecidableEq ι] (x : ι → ℝ) (s : Finset ι)

lemma elementarySymmetric_nonneg
    (k) (hx : ∀ i ∈ s, 0 ≤ x i) : 0 ≤ elementarySymmetric x s k := by
  classical
  unfold elementarySymmetric
  apply Finset.sum_nonneg
  intro t ht
  apply Finset.prod_nonneg
  grind

lemma elementarySymmetric_insert
    (a) (ha : a ∉ s) (k) :
    elementarySymmetric x (insert a s) (k + 1) =
      elementarySymmetric x s (k + 1) + x a * elementarySymmetric x s k := by
  classical
  rw [elementarySymmetric, Finset.powersetCard_succ_insert ha k, Finset.sum_union (by
      rw [Finset.disjoint_left]
      grind), Finset.sum_image]
  · simp only [elementarySymmetric]
    have hinner :
        ∑ t ∈ Finset.powersetCard k s, ∏ i ∈ insert a t, x i =
          x a * ∑ t ∈ Finset.powersetCard k s, ∏ i ∈ t, x i := by
      calc
        ∑ t ∈ Finset.powersetCard k s, ∏ i ∈ insert a t, x i =
            ∑ t ∈ Finset.powersetCard k s, x a * ∏ i ∈ t, x i := by
          apply Finset.sum_congr rfl
          grind
        _ = x a * ∑ t ∈ Finset.powersetCard k s, ∏ i ∈ t, x i := by
          rw [Finset.mul_sum]
    grind
  · intro t ht u hu htu
    have hts := (Finset.mem_powersetCard.mp ht).1
    have hus := (Finset.mem_powersetCard.mp hu).1
    have hat : a ∉ t := by grind
    have hau : a ∉ u := by grind
    apply Finset.ext
    intro z
    have hzmem : z ∈ insert a t ↔ z ∈ insert a u :=
      by grind
    grind

end

section
variable (x : ι → ℝ)

section
variable (s : Finset ι)

def inclusionTruncation (h : ℕ)  :=
  ∑ k ∈ Finset.range (h + 1), (-1) ^ k * elementarySymmetric x s k

lemma elementarySymmetric_zero :
    elementarySymmetric x s 0 = 1 := by
  simp [elementarySymmetric]

end

lemma elementarySymmetric_empty (k) :
    elementarySymmetric x ∅ k = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [elementarySymmetric]
  · unfold elementarySymmetric
    rw [Finset.powersetCard_eq_empty.mpr (by
        simp
        omega)]
    grind

section
variable (s : Finset ι)

lemma inclusionTruncation_zero :
    inclusionTruncation x s 0 = 1 := by
  simp [inclusionTruncation, elementarySymmetric_zero]

lemma inclusionTruncation_succ (h : ℕ) :
    inclusionTruncation x s (h + 1) =
      inclusionTruncation x s h + (-1) ^ (h + 1) * elementarySymmetric x s (h + 1) := by
  simp [inclusionTruncation, Finset.sum_range_succ]

end

end

section
variable [DecidableEq ι] (x : ι → ℝ)

lemma inclusionTruncation_insert (s)
    (a) (ha : a ∉ s) (h : ℕ) :
    inclusionTruncation x (insert a s) (h + 1) =
      inclusionTruncation x s (h + 1) - x a * inclusionTruncation x s h := by
  induction h with
  | zero =>
      grind [inclusionTruncation_succ, inclusionTruncation_zero, elementarySymmetric_insert, elementarySymmetric_zero]
  | succ h ih =>
      grind [inclusionTruncation_succ, elementarySymmetric_insert]

lemma inclusionTruncation_bonferroni :
    ∀ s, (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) → ∀ h,
      (h % 2 = 0 → ∏ i ∈ s, (1 - x i) ≤ inclusionTruncation x s h) ∧
      (h % 2 = 1 → inclusionTruncation x s h ≤ ∏ i ∈ s, (1 - x i)) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro hx h
      constructor
      · intro _
        simp [inclusionTruncation, elementarySymmetric_empty]
      · intro _
        simp [inclusionTruncation, elementarySymmetric_empty]
  | @insert a s ha ih =>
      intro hx h
      have hxa := hx a (Finset.mem_insert_self a s)
      have ihall := ih (by grind)
      constructor
      · intro heven
        by_cases hzero : h = 0
        · subst h
          rw [inclusionTruncation_zero]
          simpa using Finset.prod_le_one₀ (s := insert a s) (f := fun i => 1 - x i)
            (fun i hi => sub_nonneg.mpr (hx i hi).2)
            (fun i hi => by grind)
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
          rw [inclusionTruncation_insert x s a ha k, Finset.prod_insert ha]
          nlinarith [mul_nonneg hxa.1 (sub_nonneg.mpr ((ihall k).2 (by omega))), (ihall _).1 (by simpa using heven)]
      · intro hodd
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
        rw [inclusionTruncation_insert x s a ha k, Finset.prod_insert ha]
        nlinarith [mul_nonneg hxa.1 (sub_nonneg.mpr ((ihall k).1 (by omega))), (ihall _).2 (by simpa using hodd)]

end

section
variable (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ)
include hu hv

lemma pow_add_linear_lower :
    u ^ (n + 1) + (n + 1) * v * u ^ n ≤ (u + v) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        _ ≤
            u ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1) * v * u ^ (n + 1) +
              (n + 1 : ℝ) * v ^ 2 * u ^ n := by
          have hnonneg : 0 ≤ (n + 1 : ℝ) * v ^ 2 * u ^ n := by positivity
          linarith
        _ = (u ^ (n + 1) + (n + 1 : ℝ) * v * u ^ n) * (u + v) := by
          push_cast
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (add_nonneg hu hv)
        _ = _ := by ring

lemma pow_add_factorial_bound :
    u ^ (n + 1) / (n + 1).factorial +
      v * u ^ n / n.factorial ≤
        (u + v) ^ (n + 1) / (n + 1).factorial := by
  have hfact1 : 0 < ((n + 1).factorial : ℝ) := by positivity
  have hf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    simp [Nat.factorial_succ]
  rw [show v * u ^ n / n.factorial = (n + 1) * v * u ^ n / ((n + 1).factorial : ℝ) by grind, ← add_div]
  apply (div_le_div_iff₀ hfact1 hfact1).2
  nlinarith [pow_add_linear_lower u v hu hv n]

end

lemma elementarySymmetric_bound [DecidableEq ι] (x) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ x i) → ∀ k : ℕ,
      elementarySymmetric x s k ≤ (∑ i ∈ s, x i) ^ k / k.factorial := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro hx k
      cases k with
      | zero => simp [elementarySymmetric]
      | succ k => positivity
  | @insert a s ha ih =>
      intro hx k
      have hxs : ∀ i ∈ s, 0 ≤ x i := by
        grind
      have hxa := hx a (Finset.mem_insert_self a s)
      cases k with
      | zero => simp [elementarySymmetric]
      | succ k =>
          have hsum : ∑ i ∈ insert a s, x i = ∑ i ∈ s, x i + x a := by
            grind
          calc
            _ =
                _ :=
              elementarySymmetric_insert x s a ha k
            _ ≤ _ := by
              exact add_le_add (ih hxs _)
                (mul_le_mul_of_nonneg_left (ih hxs k) hxa)
            _ ≤ _ :=
              by
                simpa [mul_div_assoc] using
                  pow_add_factorial_bound _ _
                    (Finset.sum_nonneg hxs) hxa k
            _ = _ := by grind

end

def integerPrimePathFactor (n) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p) (z)  :=
  ∏ i : Fin (n + 1),
    if p ∈ active i then if (p : ℤ) ∣ z + h i then 1 else 0
    else if (p : ℤ) ∣ z + h i then q i else 1

def residuePrimePathFactor {P : PrimeGroups} (n) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : P.GroupPrime) (r : Fin p.val)  :=
  ∏ i : Fin (n + 1),
    if p.val ∈ active i then
      if (p.val : ℤ) ∣ r.val + h i then 1 else 0
    else if (p.val : ℤ) ∣ r.val + h i then q i else 1

def activePrimeSet (n)
    (active : Fin (n + 1) → Finset ℕ)  :=
  (Finset.univ : Finset (Fin (n + 1))).biUnion active

section
variable {P : PrimeGroups} (n : ℕ)

section
variable (active : Fin (n + 1) → Finset ℕ)

def activeGroupPrimes : Finset P.GroupPrime :=
  Finset.univ.filter fun p => p.val ∈ activePrimeSet n active

def inactiveGroupPrimes : Finset P.GroupPrime :=
  Finset.univ.filter fun p => p.val ∉ activePrimeSet n active

end

def activeAllowedResidues
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : P.GroupPrime) : Finset (Fin p.val) :=
  Finset.univ.filter fun r =>
    ∀ i, p.val ∈ active i → (p.val : ℤ) ∣ r.val + h i

def residuePathDamping (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)
    (p : P.GroupPrime) (r : Fin p.val)  :=
  ∏ i : Fin (n + 1),
    if p.val ∈ active i then 1
    else if (p.val : ℤ) ∣ r.val + h i then q i else 1

end

lemma mem_activePrimeSet_iff (n)
    (active) (p) :
    p ∈ activePrimeSet n active ↔ ∃ i, p ∈ active i := by
  simp [activePrimeSet]

section
variable {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)

section
variable (p : P.GroupPrime)

section
variable (r : Fin p.val)

lemma residuePrimePathFactor_active_split :
    residuePrimePathFactor n q h active p r =
      if p.val ∈ activePrimeSet n active then
        if r ∈ activeAllowedResidues n h active p then
          residuePathDamping n q h active p r
        else 0
      else residuePathDamping n q h active p r := by
  classical
  by_cases hp : p.val ∈ activePrimeSet n active
  · by_cases hr : r ∈ activeAllowedResidues n h active p
    · have hhit : ∀ i, p.val ∈ active i →
          (p.val : ℤ) ∣ (r.val : ℤ) + h i := (Finset.mem_filter.mp hr).2
      rw [ite_eq_left hp, ite_eq_left hr]
      unfold residuePrimePathFactor residuePathDamping
      grind
    · obtain ⟨i, hi, hdiv⟩ := show ∃ i, p.val ∈ active i ∧ ¬ (p.val : ℤ) ∣ (r.val : ℤ) + h i by
          by_contra hnone
          apply hr
          apply Finset.mem_filter.mpr
          grind
      rw [ite_eq_left hp, ite_eq_right hr]
      unfold residuePrimePathFactor
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      grind
  · have hnone : ∀ i, p.val ∉ active i := by
      grind [mem_activePrimeSet_iff]
    rw [ite_eq_right hp]
    unfold residuePrimePathFactor residuePathDamping
    grind

lemma residuePrimePathFactor_as_allowed_sum :
    residuePrimePathFactor n q h active p r =
      ∑ r' ∈ activeAllowedResidues n h active p,
        if r = r' then residuePathDamping n q h active p r' else 0 := by
  classical
  rw [residuePrimePathFactor_active_split]
  by_cases hp : p.val ∈ activePrimeSet n active
  · rw [ite_eq_left hp]
    simp
  · rw [ite_eq_right hp, show activeAllowedResidues n h active p = Finset.univ by
        ext r'
        simp [activeAllowedResidues, show ∀ i, p.val ∉ active i by grind [mem_activePrimeSet_iff]], Finset.sum_eq_single r]
    · simp
    · grind
    · simp

end

lemma residuePrimePathExpectationFactor_as_allowed_sum :
    (p.val : ℝ)⁻¹ *
        ∑ r : Fin p.val, residuePrimePathFactor n q h active p r =
      (p.val : ℝ)⁻¹ *
        ∑ r ∈ activeAllowedResidues n h active p, residuePathDamping n q h active p r := by
  congr 1
  simp_rw [residuePrimePathFactor_as_allowed_sum]
  simp

lemma integerPrimePathFactor_modEq
    (z : ℤ) (r) (hmod : (p.val : ℤ) ∣ z - r.val) :
    integerPrimePathFactor n q h active p.val z =
      residuePrimePathFactor n q h active p r := by
  have hdiv (i : Fin (n + 1)) :
      (p.val : ℤ) ∣ z + h i ↔
        (p.val : ℤ) ∣ (r.val : ℤ) + h i := by
    constructor
    · intro hz
      convert dvd_sub hz hmod using 1; ring
    · intro hr
      convert dvd_add hmod hr using 1; ring
  unfold integerPrimePathFactor residuePrimePathFactor
  grind

end

section
variable (z : ℤ)

lemma pathFactor_as_groupPrime_product :
    P.pathFactor n q h active z =
      ∏ p : P.GroupPrime, integerPrimePathFactor n q h active p.val z := by
  classical
  calc
    _ =
        _ :=
      by rfl
    _ = _ :=
      (Finset.prod_attach P.allPrimes (fun p => integerPrimePathFactor n q h active p z)).symm
    _ = _ := by
      simp

lemma pathFactor_active_inactive_product :
    P.pathFactor n q h active z =
      (∏ p ∈ activeGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z) *
      ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z := by
  classical
  rw [pathFactor_as_groupPrime_product, ← Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset P.GroupPrime))
      (p := fun p => p.val ∈ activePrimeSet n active)
      (f := fun p => integerPrimePathFactor n q h active p.val z)]
  rfl

end

lemma residuePathFactor_as_prime_product (y) :
    P.residuePathFactor n q h active y =
      ∏ p : P.GroupPrime, residuePrimePathFactor n q h active p (y p) := by
  rfl

lemma residueExpectation_factorization :
    P.residueExpectation n q h active =
      ∏ p : P.GroupPrime,
        (p.val : ℝ)⁻¹ * ∑ r : Fin p.val, residuePrimePathFactor n q h active p r := by
  classical
  rw [PrimeGroups.residueExpectation, show Fintype.card P.Residues = ∏ p : P.GroupPrime, (p.val : ℝ) by simp [PrimeGroups.Residues, Fintype.card_pi], show ∑ y : P.Residues, P.residuePathFactor n q h active y = ∏ p : P.GroupPrime, ∑ r : Fin p.val, residuePrimePathFactor n q h active p r by
      simpa [residuePathFactor_as_prime_product] using
        (Finset.prod_univ_sum
          (t := fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))
          (f := fun p r => residuePrimePathFactor n q h active p r)).symm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

end

lemma one_sub_prod_le_sum_one_sub {ι } [DecidableEq ι]
    (s) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := by
        grind
      have hp1 : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one₀
        (fun i hi => (hfs i hi).1) (fun i hi => (hfs i hi).2)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hmul : f a * (1 - ∏ i ∈ s, f i) ≤ 1 - ∏ i ∈ s, f i :=
        by nlinarith
      grind

lemma card_fin_residue_divisibility_le_one (p) (hp : 0 < p) (d : ℤ) :
    (Finset.univ.filter fun r : Fin p => (p : ℤ) ∣ r.val + d).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro r hr s hs
  apply Fin.ext
  have hrdiv : (p : ℤ) ∣ (r.val : ℤ) + d := by grind
  have hsdiv : (p : ℤ) ∣ (s.val : ℤ) + d := by grind
  obtain ⟨k, hk⟩ := show (p : ℤ) ∣ (r.val : ℤ) - (s.val : ℤ) by
      convert dvd_sub hrdiv hsdiv using 1
      ring
  have hrlt : r.val < p := by exact_mod_cast r.isLt
  have hslt : s.val < p := by exact_mod_cast s.isLt
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp
  have hlow : -p < r.val - (s.val : ℤ) := by linarith
  have hhigh : r.val - s.val < (p : ℤ) := by linarith
  have hkzero : k = 0 := by
    by_cases hkneg : k < 0
    · have hmul := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hpz.le
      omega
    · by_cases hkpos : 0 < k
      · have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hpz.le
        omega
      · omega
  grind

section
variable {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)

section
variable (p : P.GroupPrime)

def residueMissCoefficient (r : Fin p.val)  :=
  1 - ∏ i : Fin (n + 1),
    if (p.val : ℤ) ∣ r.val + h i then q i else 1

def residueMissMean  :=
  (p.val : ℝ)⁻¹ * ∑ r : Fin p.val, residueMissCoefficient n q h p r

end

section
variable (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (p : P.GroupPrime)
include hq

section
variable (r : Fin p.val)

lemma residueMissCoefficient_nonneg :
    0 ≤ residueMissCoefficient n q h p r := sub_nonneg.mpr (by
      apply Finset.prod_le_one₀
      · grind
      grind)

lemma residueMissCoefficient_le_one :
    residueMissCoefficient n q h p r ≤ 1 := by
  have hprod : 0 ≤ ∏ i : Fin (n + 1),
      if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1 := by
    apply Finset.prod_nonneg
    grind
  dsimp [residueMissCoefficient]
  linarith

end

lemma residueMissMean_bounds :
    0 ≤ residueMissMean n q h p ∧
      residueMissMean n q h p ≤ (n + 1) / p.val := by
  have hsum0 : 0 ≤ ∑ r : Fin p.val, residueMissCoefficient n q h p r :=
    Finset.sum_nonneg fun r hr => residueMissCoefficient_nonneg n q h hq p r
  constructor
  · dsimp [residueMissMean]
    positivity
  · calc
      _ ≤
          _ :=
            mul_le_mul_of_nonneg_left (by
                classical
                calc
                  _ ≤
                      _ := by
                          apply Finset.sum_le_sum
                          intro r hr
                          exact show residueMissCoefficient n q h p r ≤ ∑ i : Fin (n + 1), if (p.val : ℤ) ∣ (r.val : ℤ) + h i then (1 : ℝ) else 0 by
                              classical
                              let f : Fin (n + 1) → ℝ := fun i =>
                                if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1
                              calc
                                1 - ∏ i : Fin (n + 1),
                                      (if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1) ≤
                                    ∑ i : Fin (n + 1),
                                      (1 - if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1) := by
                                        simpa [f] using one_sub_prod_le_sum_one_sub Finset.univ f (by grind)
                                _ ≤ _ := by
                                        apply Finset.sum_le_sum
                                        grind
                  _ = ∑ i : Fin (n + 1), ∑ r : Fin p.val,
                        if (p.val : ℤ) ∣ (r.val : ℤ) + h i then (1 : ℝ) else 0 := by
                          rw [Finset.sum_comm]
                  _ ≤ ∑ i : Fin (n + 1), 1 := by
                    apply Finset.sum_le_sum
                    intro i hi
                    have hsum :
                        ∑ r : Fin p.val,
                          (if (p.val : ℤ) ∣ (r.val : ℤ) + h i then (1 : ℝ) else 0) =
                          (Finset.univ.filter fun r : Fin p.val =>
                            (p.val : ℤ) ∣ (r.val : ℤ) + h i).card := by
                      simp
                    rw [hsum]
                    exact_mod_cast card_fin_residue_divisibility_le_one p.val (by
                        rcases Finset.mem_biUnion.mp (show p.val ∈ Finset.univ.biUnion P.primes by simpa [PrimeGroups.allPrimes] using p.property) with ⟨g, hg, hpmem⟩
                        exact (P.prime g p.val hpmem).pos) (h i)
                  _ = n + 1 := by simp) (inv_nonneg.mpr (show 0 < (p.val : ℝ) by
                rcases Finset.mem_biUnion.mp (show p.val ∈ Finset.univ.biUnion P.primes by simpa [PrimeGroups.allPrimes] using p.property) with ⟨g, hg, hpg⟩
                exact_mod_cast (P.prime g p.val hpg).pos).le)
      _ = _ := by ring

end

end

lemma prod_one_sub_ge_exp_neg_two_sum {ι } [Fintype ι] (u : ι → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (huhalf : ∀ i, u i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i, u i) ≤ ∏ i, (1 - u i) := by
  classical
  have hfactor_pos : ∀ i, 0 < 1 - u i := by
    grind
  calc
    _ ≤ _ :=
      Real.exp_le_exp.mpr (by
          rw [Real.log_prod (s := Finset.univ) (f := fun i => 1 - u i)]
          · rw [Finset.mul_sum]
            apply Finset.sum_le_sum
            intro i hi
            have hu0 := (hu0 i)
            have huhalf := (huhalf i)
            have hpos : 0 < 1 - u i := by linarith
            have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
            rw [Real.log_inv] at hlog
            have hdiv : (1 - u i)⁻¹ - 1 ≤ 2 * u i := by
              rw [show (1 - u i)⁻¹ - 1 = u i / (1 - u i) by field_simp; ring]
              apply (div_le_iff₀ hpos).2
              nlinarith
            linarith
          grind)
    _ = _ := Real.exp_log (by
        apply Finset.prod_pos
        grind)

section
variable {P : PrimeGroups}

lemma inactiveMissProduct_lower (n)
    (q) (h : Fin (n + 1) → ℤ)
    (active)
    (hμ0 : ∀ p ∈ inactiveGroupPrimes (P := P) n active,
      0 ≤ residueMissMean n q h p)
    (hμhalf : ∀ p ∈ inactiveGroupPrimes (P := P) n active,
      residueMissMean n q h p ≤ 1 / 2) :
    Real.exp (-2 * ∑ p ∈ inactiveGroupPrimes (P := P) n active,
        residueMissMean n q h p) ≤
      ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        (1 - residueMissMean n q h p) := by
  classical
  let U := inactiveGroupPrimes (P := P) n active
  let S := {p : P.GroupPrime // p ∈ U}
  have hprod := prod_one_sub_ge_exp_neg_two_sum
    (fun p : S => residueMissMean n q h p.val)
    (fun p => hμ0 p.val p.property)
    (fun p => hμhalf p.val p.property)
  rw [show ∑ p : S, residueMissMean n q h p.val = ∑ p ∈ U, residueMissMean n q h p by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach U _, show ∏ p : S, (1 - residueMissMean n q h p.val) = ∏ p ∈ U, (1 - residueMissMean n q h p) by
      rw [Finset.univ_eq_attach]
      exact Finset.prod_attach U (fun p => 1 - residueMissMean n q h p)] at hprod
  simpa [U] using hprod

lemma groupPrime_prime (p : P.GroupPrime) : Nat.Prime p.val := by
  rcases Finset.mem_biUnion.mp (show p.val ∈ Finset.univ.biUnion P.primes by simpa [PrimeGroups.allPrimes] using p.property) with ⟨g, hg, hpg⟩
  exact P.prime g p.val hpg

lemma groupPrime_pairwise_coprime :
    Pairwise (Function.onFun Nat.Coprime (fun p : P.GroupPrime => p.val)) := by
  intro p q hpq
  apply (Nat.coprime_primes (groupPrime_prime p) (groupPrime_prime q)).2
  grind

end

section
variable (p : ℕ) [NeZero p]

section
variable (z : ℤ)

def finResidueOfInt  :=
  (ZMod.finEquiv p).symm z

lemma finResidueOfInt_val :
    (finResidueOfInt p z).val = (z : ZMod p).val := by
  cases p with
  | zero => omega
  | succ p => rfl

lemma finResidueOfInt_modulus_dvd :
    (p : ℤ) ∣ z - (finResidueOfInt p z).val := (ZMod.intCast_eq_intCast_iff_dvd_sub
        ((finResidueOfInt p z).val) z p).mp (by exact_mod_cast (by
            rw [finResidueOfInt_val]
            simp))

end

lemma finEquiv_apply_eq_natCast (r) :
    ZMod.finEquiv p r = r.val := by
  have hval : (ZMod.finEquiv p r).val = r.val := by
    cases p with
    | zero => omega
    | succ p => rfl
  have hcast := ZMod.natCast_zmod_val (ZMod.finEquiv p r)
  grind

lemma finResidueOfInt_eq_of_dvd (z : ℤ)
    (r) (hr : (p : ℤ) ∣ z - r.val) :
    r = finResidueOfInt p z := by
  let r₀ := finResidueOfInt p z
  have hrdiv : (p : ℤ) ∣ (r.val : ℤ) - z := by
    simpa [sub_eq_add_neg, add_comm] using dvd_neg.mpr hr
  have hr₀div : (p : ℤ) ∣ (r₀.val : ℤ) - z := by
    have hneg := dvd_neg.mpr (by simpa [r₀] using finResidueOfInt_modulus_dvd p z)
    simpa [sub_eq_add_neg, add_comm] using hneg
  have hcard := card_fin_residue_divisibility_le_one p (by grind) (-z)
  exact (Finset.card_le_one.mp hcard) r (by grind) r₀ (by grind)

end

section
variable {P : PrimeGroups}

lemma integerPrimePathFactor_one_sub_eq_miss_sum (n)
    (q) (h : Fin (n + 1) → ℤ)
    (active) (p : P.GroupPrime) (z)
    (hactive : ∀ i, p.val ∉ active i) :
    1 - integerPrimePathFactor n q h active p.val z =
      ∑ r : Fin p.val,
        if (p.val : ℤ) ∣ z - r.val then
          residueMissCoefficient n q h p r else 0 := by
  classical
  have : NeZero p.val := ⟨(groupPrime_prime p).ne_zero⟩
  let r₀ := finResidueOfInt p.val z
  have hmod := finResidueOfInt_modulus_dvd p.val z
  calc
    _ =
        _ := by
          rw [integerPrimePathFactor_modEq n q h active p z r₀ (by grind)]
    _ = residueMissCoefficient n q h p r₀ := by
          simp [residuePrimePathFactor, residueMissCoefficient, hactive]
    _ = _ := (show (∑ r : Fin p.val, if (p.val : ℤ) ∣ z - r.val then residueMissCoefficient n q h p r else 0) = residueMissCoefficient n q h p r₀ by
        rw [Finset.sum_eq_single r₀]
        · grind
        · grind [finResidueOfInt_eq_of_dvd]
        · simp).symm

section
variable (A U : Finset P.GroupPrime)

section
variable (rA : (p : {p // p ∈ A}) → Fin p.val.val) (rU : (p : {p // p ∈ U}) → Fin p.val.val) (p : {p // p ∈ A ∪ U})

def combineGroupPrimeResidues : Fin p.val.val :=
  if hp : p.val ∈ A then rA ⟨p.val, hp⟩
  else rU ⟨p.val, (Finset.mem_union.mp p.property).resolve_left hp⟩

lemma combineGroupPrimeResidues_active (hp : p.val ∈ A) :
    combineGroupPrimeResidues A U rA rU p = rA ⟨p.val, hp⟩ := by
  simp [combineGroupPrimeResidues, hp]

end

section
variable (hdisj : Disjoint A U) (rA : (p : {p // p ∈ A}) → Fin p.val.val) (rU : (p : {p // p ∈ U}) → Fin p.val.val)
include hdisj

lemma combineGroupPrimeResidues_inactive
    (p : {p // p ∈ A ∪ U}) (hp : p.val ∈ U) :
    combineGroupPrimeResidues A U rA rU p = rU ⟨p.val, hp⟩ := by
  simp [combineGroupPrimeResidues, show p.val ∉ A by
      intro hA
      exact (Finset.disjoint_left.mp hdisj) hA hp]

lemma combineGroupPrimeResidues_hits_iff (z : ℤ) :
    (∀ p,
      (p.val.val : ℤ) ∣ z - (combineGroupPrimeResidues A U rA rU p).val) ↔
      (∀ p, (p.val.val : ℤ) ∣ z - (rA p).val) ∧
      ∀ p, (p.val.val : ℤ) ∣ z - (rU p).val := by
  constructor
  · intro hall
    constructor
    · intro p
      have h := hall ⟨p.val, Finset.mem_union_left U p.property⟩
      rwa [combineGroupPrimeResidues_active A U rA rU _ p.property] at h
    · intro p
      have h := hall ⟨p.val, Finset.mem_union_right A p.property⟩
      rwa [combineGroupPrimeResidues_inactive A U hdisj rA rU _ p.property] at h
  grind [combineGroupPrimeResidues_active, combineGroupPrimeResidues_inactive]

end

end

section
variable (n : ℕ)

lemma integerPrimePathFactor_as_residue_sum
    (q) (h : Fin (n + 1) → ℤ)
    (active) (p : P.GroupPrime) (z) :
    integerPrimePathFactor n q h active p.val z =
      ∑ r : Fin p.val,
        if (p.val : ℤ) ∣ z - r.val then
          residuePrimePathFactor n q h active p r else 0 := by
  classical
  have : NeZero p.val := ⟨(groupPrime_prime p).ne_zero⟩
  let r₀ := finResidueOfInt p.val z
  have hmod := finResidueOfInt_modulus_dvd p.val z
  have hunique : ∀ r : Fin p.val, (p.val : ℤ) ∣ z - r.val → r = r₀ := by
    intro r hr
    exact (Finset.card_le_one.mp (card_fin_residue_divisibility_le_one p.val (groupPrime_prime p).pos (-z))) r (by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert dvd_neg.mpr hr using 1
        ring) r₀ (by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert dvd_neg.mpr (show (p.val : ℤ) ∣ z - r₀.val by grind) using 1
        ring)
  have hsum :
      (∑ r : Fin p.val,
        if (p.val : ℤ) ∣ z - r.val then
          residuePrimePathFactor n q h active p r else 0) =
        residuePrimePathFactor n q h active p r₀ := by
    rw [Finset.sum_eq_single r₀]
    · grind
    · grind
    · simp
  grind [integerPrimePathFactor_modEq]

def activeAssignmentHits
    (active) (z)
    (a : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)  :=
  ∀ p : {p // p ∈ activeGroupPrimes (P := P) n active},
    (p.val.val : ℤ) ∣ z - (a p.val p.property).val

section
variable (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ)

def activeAssignmentWeight
    (a : ∀ p, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)  :=
  ∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
    residuePathDamping n q h active p.val (a p.val p.property)

lemma activeAssignment_indicator_product (z : ℤ)
    (a : ∀ p, p ∈ activeGroupPrimes (P := P) n active → Fin p.val) :
    ∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
      (if (p.val.val : ℤ) ∣ z - (a p.val p.property).val then
        residuePathDamping n q h active p.val (a p.val p.property) else 0) =
      (if activeAssignmentHits n active z a then 1 else 0) *
        activeAssignmentWeight n q h active a := by
  classical
  by_cases hh : activeAssignmentHits n active z a
  · rw [ite_eq_left hh, show ∏ p ∈ (activeGroupPrimes (P := P) n active).attach, (if (p.val.val : ℤ) ∣ z - (a p.val p.property).val then residuePathDamping n q h active p.val (a p.val p.property) else 0) = ∏ p ∈ (activeGroupPrimes (P := P) n active).attach, residuePathDamping n q h active p.val (a p.val p.property) by
        apply Finset.prod_congr rfl
        intro p hp
        simp [hh p], activeAssignmentWeight]
    simp
  · obtain ⟨p, hdiv⟩ := show ∃ p : {p // p ∈ activeGroupPrimes (P := P) n active}, ¬ (p.val.val : ℤ) ∣ z - (a p.val p.property).val by simpa [activeAssignmentHits] using hh
    rw [ite_eq_right hh]
    simp only [zero_mul]
    have hpAttach : p ∈ (activeGroupPrimes (P := P) n active).attach := by simp
    apply Finset.prod_eq_zero hpAttach
    grind

end

end

end

lemma prod_ite_zero_eq_indicator_mul_prod {ι } [DecidableEq ι]
    (s) (cond) [DecidablePred cond] (w : ι → ℝ) :
    (∏ i ∈ s, if cond i then w i else 0) =
      (if ∀ i ∈ s, cond i then (1 : ℝ) else 0) * ∏ i ∈ s, w i := by
  classical
  by_cases hall : ∀ i ∈ s, cond i
  · have hprod : (∏ i ∈ s, if cond i then w i else 0) = ∏ i ∈ s, w i := by
      apply Finset.prod_congr rfl
      grind
    grind
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i, hi, hcond⟩ := hall
    rw [Finset.prod_eq_zero hi]
    · simp
    grind

section
variable {P : PrimeGroups}

def integerMissValue (n) (q)
    (h : Fin (n + 1) → ℤ) (p : P.GroupPrime) (z)  :=
  ∑ r ∈ Finset.univ,
    if (p.val : ℤ) ∣ z - r.val then residueMissCoefficient n q h p r else 0

def inactiveResidueAssignmentHits (U : Finset P.GroupPrime)
    (z) (a : ∀ p : P.GroupPrime, p ∈ U → Fin p.val)  :=
  ∀ p : {p // p ∈ U}, (p.val.val : ℤ) ∣ z - (a p.val p.property).val

section
variable (n : ℕ)

section
variable (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)

section
variable (U : Finset P.GroupPrime)

def inactiveResidueAssignmentWeight (a : ∀ p, p ∈ U → Fin p.val)  :=
  ∏ p ∈ U.attach, residueMissCoefficient n q h p.val (a p.val p.property)

lemma integerMissProduct_expansion (z) :
    ∏ p ∈ U, integerMissValue n q h p z =
      ∑ a ∈ U.pi (fun p => Finset.univ),
        (if inactiveResidueAssignmentHits U z a then 1 else 0) *
          inactiveResidueAssignmentWeight n q h U a := by
  classical
  simp_rw [integerMissValue]
  rw [Finset.prod_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simpa [inactiveResidueAssignmentHits, inactiveResidueAssignmentWeight] using
    prod_ite_zero_eq_indicator_mul_prod
      (s := U.attach)
      (cond := fun p =>
        (p.val.val : ℤ) ∣ z - (a p.val p.property).val)
      (w := fun p =>
        residueMissCoefficient n q h p.val (a p.val p.property))

lemma inactiveResidueAssignmentWeight_sum :
    ∑ a ∈ U.pi (fun p => Finset.univ),
      inactiveResidueAssignmentWeight n q h U a =
      ∏ p ∈ U, ∑ r : Fin p.val, residueMissCoefficient n q h p r := by
  classical
  simpa [inactiveResidueAssignmentWeight] using
    (Finset.prod_sum U
      (fun p => Finset.univ)
      (fun p r => residueMissCoefficient n q h p r)).symm

end

section
variable (active : Fin (n + 1) → Finset ℕ) (z : ℤ)

lemma activeIntegerProduct_expansion :
    ∏ p ∈ activeGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z =
      ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
          (fun p => activeAllowedResidues n h active p),
        ∏ p ∈ (activeGroupPrimes (P := P) n active).attach,
          if (p.val.val : ℤ) ∣ z - (a p.val p.property).val then
            residuePathDamping n q h active p.val (a p.val p.property) else 0 := by
  classical
  rw [Finset.prod_congr rfl (by
      intro p hp
      exact show integerPrimePathFactor n q h active p.val z = ∑ r ∈ activeAllowedResidues n h active p, if (p.val : ℤ) ∣ z - (r.val : ℤ) then residuePathDamping n q h active p r else 0 by
          rw [integerPrimePathFactor_as_residue_sum]
          simp_rw [residuePrimePathFactor_as_allowed_sum]
          have hsplit (r : Fin p.val) :
              (if (p.val : ℤ) ∣ z - r.val then
                ∑ r' ∈ activeAllowedResidues n h active p,
                  if r = r' then residuePathDamping n q h active p r' else 0
               else 0) =
                ∑ r' ∈ activeAllowedResidues n h active p,
                  if (p.val : ℤ) ∣ z - r.val then
                    if r = r' then residuePathDamping n q h active p r' else 0
                  else 0 := by
            simp
          calc
            ∑ r : Fin p.val,
              (if (p.val : ℤ) ∣ z - r.val then
                ∑ r' ∈ activeAllowedResidues n h active p,
                  if r = r' then residuePathDamping n q h active p r' else 0
               else 0) =
                ∑ r : Fin p.val, ∑ r' ∈ activeAllowedResidues n h active p,
                  if (p.val : ℤ) ∣ z - r.val then
                    if r = r' then residuePathDamping n q h active p r' else 0
                  else 0 := by
                    grind
            _ = _ := by
                      rw [Finset.sum_comm]
            _ = ∑ r' ∈ activeAllowedResidues n h active p,
                  if (p.val : ℤ) ∣ z - r'.val then
                    residuePathDamping n q h active p r' else 0 := by
                      apply Finset.sum_congr rfl
                      intro r' hr'
                      rw [Finset.sum_eq_single r']
                      · simp
                      · grind
                      · simp), Finset.prod_sum]

lemma activeIntegerProduct_as_hit_sum :
    ∏ p ∈ activeGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z =
      ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
          (fun p => activeAllowedResidues n h active p),
        (if activeAssignmentHits n active z a then 1 else 0) *
          activeAssignmentWeight n q h active a := by
  rw [activeIntegerProduct_expansion]
  grind [activeAssignment_indicator_product]

lemma inactiveIntegerProduct_eq_miss_product :
    ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        integerPrimePathFactor n q h active p.val z =
      ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        (1 - ∑ r : Fin p.val,
          if (p.val : ℤ) ∣ z - r.val then
            residueMissCoefficient n q h p r else 0) := by
  apply Finset.prod_congr rfl
  intro p hp
  have hnot : p.val ∉ activePrimeSet n active := (Finset.mem_filter.mp hp).2
  grind [mem_activePrimeSet_iff, integerPrimePathFactor_one_sub_eq_miss_sum]

lemma pathFactor_as_active_assignment_sum :
    P.pathFactor n q h active z =
      ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
          (fun p => activeAllowedResidues n h active p),
        (if activeAssignmentHits n active z a then 1 else 0) *
          activeAssignmentWeight n q h active a *
          ∏ p ∈ inactiveGroupPrimes (P := P) n active,
            (1 - ∑ r : Fin p.val,
              if (p.val : ℤ) ∣ z - r.val then
                residueMissCoefficient n q h p r else 0) := by
  rw [pathFactor_active_inactive_product, activeIntegerProduct_as_hit_sum,
    inactiveIntegerProduct_eq_miss_product, Finset.sum_mul]

end

end

section
variable (active : Fin (n + 1) → Finset ℕ)

def activeModulusReal  :=
  ∏ p ∈ activeGroupPrimes (P := P) n active, (p.val : ℝ)

lemma activeModulusReal_le_exp_of_card (K) (y) (hy : 0 ≤ y)
    (hcard : (activeGroupPrimes (P := P) n active).card ≤ K)
    (hprime : ∀ p ∈ activeGroupPrimes (P := P) n active, p.val ≤ Real.exp y) :
    activeModulusReal (P := P) n active ≤ Real.exp (K * y) := by
  classical
  let Aset := activeGroupPrimes (P := P) n active
  have hM1 : 1 ≤ Real.exp y := by
    calc
      1 ≤ 1 + y := by linarith
      _ ≤ Real.exp y := by simpa [add_comm] using Real.add_one_le_exp y
  calc
    _ = _ := rfl
    _ ≤ _ := show ∏ p ∈ Aset, (p.val : ℝ) ≤ Real.exp y ^ Aset.card by
        calc
          _ ≤ ∏ p ∈ Aset, Real.exp y := by
            apply Finset.prod_le_prod₀
            · simp
            grind
          _ = _ := by simp
    _ ≤ _ := by gcongr
    _ = _ := exp_nat_pow_eq y K

end

lemma activeIndependentMass_eq_modulus_inv_weight_sum
    (q) (h : Fin (n + 1) → ℤ)
    (active) :
    ∏ p ∈ activeGroupPrimes (P := P) n active,
      (p.val : ℝ)⁻¹ *
        ∑ r ∈ activeAllowedResidues n h active p,
          residuePathDamping n q h active p r =
      (activeModulusReal (P := P) n active)⁻¹ *
        ∑ a ∈ (activeGroupPrimes (P := P) n active).pi
            (fun p => activeAllowedResidues n h active p),
          activeAssignmentWeight n q h active a := by
  classical
  calc
    _ =
        _ := by
          rw [Finset.prod_mul_distrib]
    _ = _ := by
          rw [Finset.prod_inv_distrib, Finset.prod_sum]
          rfl

end

end

lemma N_add_one_le_five_L {x } (hL : 1 ≤ L x) :
    (N x + 1 : ℕ) ≤ 5 * L x := by
  have hpow : L x ^ ((52 : ℝ) / 100) ≤ L x := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL
      (show (52 : ℝ) / 100 ≤ 1 by norm_num)
  have hceil : R x < L x ^ ((52 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN : (N x + 1 : ℕ) = 2 * (R x : ℝ) + 1 := by
    simp [N]
  linarith

section
variable {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)

section
variable (active : Fin (n + 1) → Finset ℕ)

section
variable (p : P.GroupPrime)

lemma residuePrimeExpectationFactor_eq_one_sub_missMean
    (hactive : ∀ i, p.val ∉ active i) :
    (p.val : ℝ)⁻¹ *
        ∑ r : Fin p.val, residuePrimePathFactor n q h active p r =
      1 - residueMissMean n q h p := by
  rw [Finset.sum_congr rfl (fun r hr => show residuePrimePathFactor n q h active p r = 1 - residueMissCoefficient n q h p r by simp [residuePrimePathFactor, residueMissCoefficient, hactive]), Finset.sum_sub_distrib, show ∑ _r : Fin p.val, (1 : ℝ) = p.val by simp]
  dsimp [residueMissMean]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast (groupPrime_prime p).ne_zero
  grind

lemma residuePrimeExpectationFactor_active_split :
    (p.val : ℝ)⁻¹ *
        ∑ r : Fin p.val, residuePrimePathFactor n q h active p r =
      if p.val ∈ activePrimeSet n active then
        (p.val : ℝ)⁻¹ *
          ∑ r ∈ activeAllowedResidues n h active p, residuePathDamping n q h active p r
      else 1 - residueMissMean n q h p := by
  grind [residuePrimePathExpectationFactor_as_allowed_sum, mem_activePrimeSet_iff, residuePrimeExpectationFactor_eq_one_sub_missMean]

end

lemma residueExpectation_active_inactive_factorization :
    P.residueExpectation n q h active =
      (∏ p ∈ activeGroupPrimes (P := P) n active,
        (p.val : ℝ)⁻¹ *
          ∑ r ∈ activeAllowedResidues n h active p,
            residuePathDamping n q h active p r) *
      ∏ p ∈ inactiveGroupPrimes (P := P) n active,
        (1 - residueMissMean n q h p) := by
  classical
  rw [residueExpectation_factorization, ← Finset.prod_filter_mul_prod_filter_not
    (s := Finset.univ)
    (p := fun p => p.val ∈ activePrimeSet n active)
    (f := fun p => (p.val : ℝ)⁻¹ *
      ∑ r : Fin p.val, residuePrimePathFactor n q h active p r)]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    grind [residuePrimeExpectationFactor_active_split]
  · apply Finset.prod_congr rfl
    intro p hp
    grind [residuePrimeExpectationFactor_active_split]

end

section
variable (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (active : Fin (n + 1) → Finset ℕ)
include hq

lemma active_inactive_miss_truncation_average_error (U)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (lo hi) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi,
          (if activeAssignmentHits n active z rA then 1 else 0) *
            inclusionTruncation (fun p => integerMissValue n q h p z) U H -
      (activeModulusReal (P := P) n active)⁻¹ *
        inclusionTruncation (fun p => residueMissMean n q h p) U H) ≤
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ k ∈ Finset.range (H + 1),
          elementarySymmetric (fun p => p.val) U k := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := I.card
  let K := Finset.range (H + 1)
  rw [show Finset.Ico lo hi = I by rfl,
    show ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * inclusionTruncation (fun p => integerMissValue n q h p z) U H = ∑ k ∈ K, (-1) ^ k * (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * elementarySymmetric (fun p => integerMissValue n q h p z) U k) by
        rw [show ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * inclusionTruncation (fun p => integerMissValue n q h p z) U H = ∑ k ∈ K, (-1) ^ k * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * elementarySymmetric (fun p => integerMissValue n q h p z) U k by
            calc
              _ = ∑ z ∈ I, ∑ k ∈ K,
                    (-1 : ℝ) ^ k *
                      ((if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                        elementarySymmetric (fun p => integerMissValue n q h p z) U k) := by
                      apply Finset.sum_congr rfl
                      intro z hz
                      simp only [inclusionTruncation]
                      rw [Finset.mul_sum]
                      grind
              _ = ∑ k ∈ K, ∑ z ∈ I,
                    (-1 : ℝ) ^ k *
                      ((if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                        elementarySymmetric (fun p => integerMissValue n q h p z) U k) := by
                      rw [Finset.sum_comm]
              _ = _ := by
                      apply Finset.sum_congr rfl
                      intro k hk
                      rw [Finset.mul_sum], Finset.mul_sum]
        ring, show (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation (residueMissMean n q h) U H = ∑ k ∈ K, (-1) ^ k * ((activeModulusReal (P := P) n active)⁻¹ * elementarySymmetric (residueMissMean n q h) U k) by
        simp only [inclusionTruncation]
        rw [Finset.mul_sum]
        grind]
  have hsumDiff :
      ∑ k ∈ K, (-1) ^ k *
          (((Finset.Ico lo hi).card : ℝ)⁻¹ *
            ∑ z ∈ I,
              (if activeAssignmentHits n active z rA then 1 else 0) *
                elementarySymmetric (fun p => integerMissValue n q h p z) U k) -
        ∑ k ∈ K, (-1) ^ k *
          ((activeModulusReal (P := P) n active)⁻¹ *
            elementarySymmetric (residueMissMean n q h) U k) =
      ∑ k ∈ K,
        ((-1) ^ k *
            (((Finset.Ico lo hi).card : ℝ)⁻¹ *
              ∑ z ∈ I,
                (if activeAssignmentHits n active z rA then 1 else 0) *
                  elementarySymmetric (fun p => integerMissValue n q h p z) U k) -
          (-1) ^ k *
            ((activeModulusReal (P := P) n active)⁻¹ *
              elementarySymmetric (residueMissMean n q h) U k)) := by
    symm
    rw [Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ K,
          abs ((-1) ^ k *
              (((Finset.Ico lo hi).card : ℝ)⁻¹ *
                ∑ z ∈ I,
                  (if activeAssignmentHits n active z rA then 1 else 0) *
                    elementarySymmetric (fun p => integerMissValue n q h p z) U k) -
              (-1) ^ k *
                ((activeModulusReal (P := P) n active)⁻¹ *
                  elementarySymmetric (residueMissMean n q h) U k)) := by
          rw [hsumDiff]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
          calc
            _ ≤ _ :=
              Finset.sum_le_sum fun k hk => (show ∀ k ∈ K, abs ((-1) ^ k * (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * elementarySymmetric (fun p => integerMissValue n q h p z) U k) - (-1) ^ k * ((activeModulusReal (P := P) n active)⁻¹ * elementarySymmetric (residueMissMean n q h) U k)) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ * elementarySymmetric (fun p => p.val) U k by
                  intro k hk
                  rw [← mul_sub, abs_mul]
                  have hbase := show abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ Finset.Ico lo hi, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * elementarySymmetric (fun p => integerMissValue n q h p z) U k - (activeModulusReal (P := P) n active)⁻¹ * elementarySymmetric (fun p => residueMissMean n q h p) U k) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ * elementarySymmetric (fun p => (p.val : ℝ)) U k by
                      classical
                      let I := Finset.Ico lo hi
                      let M : ℝ := I.card
                      let A := activeGroupPrimes (P := P) n active
                      let V := U.powersetCard k
                      rw [show Finset.Ico lo hi = I by rfl,
                        show ((Finset.Ico lo hi).card : ℝ)⁻¹ = M⁻¹ by rfl,
                        show M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * elementarySymmetric (fun p => integerMissValue n q h p z) U k = ∑ v ∈ V, M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * ∏ p ∈ v, integerMissValue n q h p z by rw [show ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * elementarySymmetric (fun p => integerMissValue n q h p z) U k = ∑ v ∈ V, ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * ∏ p ∈ v, integerMissValue n q h p z by
                            calc
                              _ = _ := by
                                      apply Finset.sum_congr rfl
                                      intro z hz
                                      simp only [elementarySymmetric]
                                      rw [Finset.mul_sum]
                              _ = _ := by rw [Finset.sum_comm], Finset.mul_sum], show (activeModulusReal (P := P) n active)⁻¹ * elementarySymmetric (residueMissMean n q h) U k = ∑ v ∈ V, (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p by
                            simp only [elementarySymmetric]
                            rw [Finset.mul_sum]]
                      rw [show ∑ v ∈ V, M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * ∏ p ∈ v, integerMissValue n q h p z - ∑ v ∈ V, (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p = ∑ v ∈ V, (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then 1 else 0) * ∏ p ∈ v, integerMissValue n q h p z - (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p) by simp]
                      simpa [I, M, elementarySymmetric] using show abs (∑ v ∈ V, (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * ∏ p ∈ v, integerMissValue n q h p z - (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p)) ≤ M⁻¹ * ∑ v ∈ V, ∏ p ∈ v, (p.val : ℝ) by
                          calc
                            _ ≤ ∑ v ∈ V,
                                abs (M⁻¹ * ∑ z ∈ I,
                                    (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                      ∏ p ∈ v, integerMissValue n q h p z -
                                  (activeModulusReal (P := P) n active)⁻¹ *
                                    ∏ p ∈ v, residueMissMean n q h p) := by
                                  exact Finset.abs_sum_le_sum_abs _ _
                            _ ≤ ∑ v ∈ V, M⁻¹ * ∏ p ∈ v, (p.val : ℝ) := by
                                  apply Finset.sum_le_sum
                                  intro v hv
                                  have hvsub : v ⊆ U := by grind
                                  simpa [I, M] using
                                    show abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ Finset.Ico lo hi, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * ∏ p ∈ v, integerMissValue n q h p z - (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∏ p ∈ v, (p.val : ℝ) by
                                        have hdisj := (hdisj.mono_right hvsub)
                                        classical
                                        let I := Finset.Ico lo hi
                                        let M : ℝ := I.card
                                        let A := activeGroupPrimes (P := P) n active
                                        let S := A ∪ v
                                        let B := v.pi (fun p => (Finset.univ : Finset (Fin p.val)))
                                        have hmodInv :
                                            (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ =
                                              (activeModulusReal (P := P) n active)⁻¹ *
                                                ∏ p ∈ v, (p.val : ℝ)⁻¹ := by
                                          rw [show ∏ i : {p // p ∈ S}, (i.val.val : ℝ) = activeModulusReal (P := P) n active * ∏ p ∈ v, (p.val : ℝ) by
                                              calc
                                                _ =
                                                    _ := by
                                                      simpa using Finset.prod_coe_sort S (fun p => (p.val : ℝ))
                                                _ = _ := by
                                                      rw [Finset.prod_union hdisj]
                                                _ = _ := by
                                                      rfl, mul_inv]
                                          simp
                                        have hdiff :
                                            abs (∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a *
                                                (M⁻¹ * ∑ z ∈ I,
                                                    (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                      (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0) -
                                                  (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹)) ≤
                                              M⁻¹ * (B.card : ℝ) := by
                                          calc
                                            _ ≤ ∑ a ∈ B,
                                                  abs (inactiveResidueAssignmentWeight n q h v a *
                                                    (M⁻¹ * ∑ z ∈ I,
                                                        (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                          (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0) -
                                                      (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹)) := by
                                                  exact Finset.abs_sum_le_sum_abs _ _
                                            _ ≤ ∑ _a ∈ B, M⁻¹ := by
                                                  apply Finset.sum_le_sum
                                                  intro a ha
                                                  rw [abs_mul]
                                                  have hweight := show 0 ≤ inactiveResidueAssignmentWeight n q h v a ∧ inactiveResidueAssignmentWeight n q h v a ≤ 1 by
                                                      classical
                                                      constructor
                                                      · apply Finset.prod_nonneg
                                                        grind [residueMissCoefficient_nonneg]
                                                      · apply Finset.prod_le_one₀
                                                        · grind [residueMissCoefficient_nonneg]
                                                        grind [residueMissCoefficient_le_one]
                                                  have herr := show abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ Finset.Ico lo hi, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * (if inactiveResidueAssignmentHits v z a then 1 else 0) - (∏ i : {p // p ∈ activeGroupPrimes (P := P) n active ∪ v}, (i.val.val : ℝ))⁻¹) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ by
                                                      classical
                                                      let A := activeGroupPrimes (P := P) n active
                                                      let S := A ∪ v
                                                      let rA' : (p : {p // p ∈ A}) → Fin p.val.val := fun p => rA p.val p.property
                                                      let rU' : (p : {p // p ∈ v}) → Fin p.val.val := fun p => a p.val p.property
                                                      let rS : (p : {p // p ∈ S}) → Fin p.val.val :=
                                                        combineGroupPrimeResidues A v rA' rU'
                                                      have hcombine := combineGroupPrimeResidues_hits_iff A v hdisj rA' rU'
                                                      rw [show ∑ z ∈ Finset.Ico lo hi, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * (if inactiveResidueAssignmentHits v z a then 1 else 0) = ({z ∈ Finset.Ico lo hi | activeAssignmentHits n active z rA ∧ inactiveResidueAssignmentHits v z a}.card : ℝ) by
                                                          calc
                                                            _ = ∑ z ∈ Finset.Ico lo hi,
                                                                  if activeAssignmentHits n active z rA ∧
                                                                      inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0 := by
                                                                    grind
                                                            _ = _ := by simp, show {z ∈ Finset.Ico lo hi | activeAssignmentHits n active z rA ∧ inactiveResidueAssignmentHits v z a} = {z ∈ Finset.Ico lo hi | ∀ p : {p // p ∈ S}, (p.val.val : ℤ) ∣ z - (rS p).val} by
                                                          ext z
                                                          simp only [Finset.mem_filter]
                                                          constructor
                                                          · rintro ⟨hz, hA, hU⟩
                                                            refine ⟨hz, ?_⟩
                                                            apply (hcombine z).mpr
                                                            exact ⟨by simpa [activeAssignmentHits, rA'] using hA,
                                                              by simpa [inactiveResidueAssignmentHits, rU'] using hU⟩
                                                          · rintro ⟨hz, hS⟩
                                                            rcases (hcombine z).mp hS with ⟨hA, hU⟩
                                                            exact ⟨hz, by simpa [activeAssignmentHits, rA'] using hA,
                                                              by simpa [inactiveResidueAssignmentHits, rU'] using hU⟩]
                                                      exact show abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ({z ∈ Finset.Ico lo hi | ∀ i : {p // p ∈ S}, (i.val.val : ℤ) ∣ z - (rS i).val}.card : ℝ) - (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ by
                                                          have hcrt := show abs (({z ∈ Finset.Ico lo hi | ∀ i : {p // p ∈ S}, (i.val.val : ℤ) ∣ z - (rS i).val}.card : ℝ) - (Finset.Ico lo hi).card / (∏ i : {p // p ∈ S}, i.val.val : ℝ)) ≤ 1 by
                                                              classical
                                                              let (p : P.GroupPrime) : NeZero p.val := ⟨(groupPrime_prime p).ne_zero⟩
                                                              let m : P.GroupPrime → ℕ := fun p => p.val
                                                              let y : (i : {p // p ∈ S}) → ZMod (m i.val) :=
                                                                fun i => ZMod.finEquiv (m i.val) (rS i)
                                                              have hcoords (z : ℤ) (i : {p // p ∈ S}) :
                                                                  z = y i ↔
                                                                    (i.val.val : ℤ) ∣ z - (rS i).val := by
                                                                change (z : ZMod (m i.val)) =
                                                                  ZMod.finEquiv (m i.val) (rS i) ↔ _
                                                                rw [finEquiv_apply_eq_natCast]
                                                                have hcast := ZMod.intCast_eq_intCast_iff_dvd_sub
                                                                  ((rS i).val) z (m i.val)
                                                                constructor
                                                                · intro hz
                                                                  apply hcast.mp
                                                                  exact_mod_cast hz.symm
                                                                · intro hd
                                                                  exact_mod_cast (hcast.mpr hd).symm
                                                              have hfilter :
                                                                  {z ∈ Finset.Ico lo hi | ∀ i : {p // p ∈ S},
                                                                    (i.val.val : ℤ) ∣ z - (rS i).val} =
                                                                  {z ∈ Finset.Ico lo hi | ∀ i : {p // p ∈ S},
                                                                    z = y i} := by
                                                                ext z
                                                                simp only [Finset.mem_filter]
                                                                constructor
                                                                · rintro ⟨hz, hdiv⟩
                                                                  refine ⟨hz, ?_⟩
                                                                  intro i
                                                                  grind
                                                                · rintro ⟨hz, hcast⟩
                                                                  refine ⟨hz, ?_⟩
                                                                  intro i
                                                                  grind
                                                              rw [hfilter]
                                                              simpa [m] using show abs (({z ∈ Finset.Ico lo hi | ∀ i : {i // i ∈ S}, (z : ZMod (m i.1)) = y i}.card : ℝ) - (Finset.Ico lo hi).card / (∏ i : {i // i ∈ S}, m i.1 : ℝ)) ≤ 1 by
                                                                  have hm : ∀ i ∈ S, 0 < m i := (by
                                                                        intro i hi
                                                                        exact (groupPrime_prime i).pos)
                                                                  have hc : Pairwise (Function.onFun Nat.Coprime (fun i : {i // i ∈ S} => m i.1)) := (by
                                                                    intro i j hij
                                                                    apply groupPrime_pairwise_coprime
                                                                    grind)
                                                                  classical
                                                                  let Q : ℕ := ∏ i : {i // i ∈ S}, m i.1
                                                                  let e := ZMod.prodEquivPi (fun i : {i // i ∈ S} => m i.1) hc
                                                                  let y : (i : {i // i ∈ S}) → ZMod (m i.1) := y
                                                                  let c : ZMod Q := e.symm y
                                                                  let v : ℤ := c.val
                                                                  have hQ : 0 < Q := by
                                                                    dsimp [Q]
                                                                    apply Finset.prod_pos
                                                                    grind
                                                                  have : NeZero Q := ⟨Nat.ne_of_gt hQ⟩
                                                                  have happly : ∀ z : ℤ, ∀ i : {i // i ∈ S},
                                                                      e z i = z := by
                                                                    intro z i
                                                                    exact congrFun (map_intCast e z) i
                                                                  have hcoord (z : ℤ) :
                                                                      e z = y ↔ ∀ i : {i // i ∈ S},
                                                                        z = y i := by
                                                                    constructor
                                                                    · intro hz i
                                                                      have hi := congrFun hz i
                                                                      grind
                                                                    grind
                                                                  have hclass (z : ℤ) :
                                                                      e z = y ↔ z ≡ v [ZMOD Q] := by
                                                                    rw [show e (z : ZMod Q) = y ↔ (z : ZMod Q) = c by
                                                                        constructor
                                                                        · intro hz
                                                                          apply e.injective
                                                                          exact hz.trans (e.apply_symm_apply y).symm
                                                                        · intro hz
                                                                          rw [hz]
                                                                          exact e.apply_symm_apply y, ← show (v : ZMod Q) = c by
                                                                        dsimp [v]
                                                                        simp]
                                                                    exact ZMod.intCast_eq_intCast_iff z v Q
                                                                  have hfilter :
                                                                      {z ∈ Finset.Ico lo hi | ∀ i : {i // i ∈ S},
                                                                        z = y i} =
                                                                      {z ∈ Finset.Ico lo hi | z ≡ v [ZMOD Q]} := by
                                                                    grind
                                                                  rw [hfilter]
                                                                  simpa [Q] using interval_modEq_count_error lo hi Q v (by exact_mod_cast hQ) hlohi
                                                          let M : ℝ := (Finset.Ico lo hi).card
                                                          let Q : ℝ := ∏ i : {p // p ∈ S}, (i.val.val : ℝ)
                                                          have hM : 0 < M := by
                                                            positivity
                                                          have hscaled :
                                                              abs (M⁻¹ * ({z ∈ Finset.Ico lo hi | ∀ i : {p // p ∈ S},
                                                                (i.val.val : ℤ) ∣ z - (rS i).val}.card -
                                                                  (Finset.Ico lo hi).card / Q)) ≤ M⁻¹ := by
                                                            have hInv : 0 ≤ M⁻¹ := inv_nonneg.mpr hM.le
                                                            have hcrt' :
                                                                abs (({z ∈ Finset.Ico lo hi | ∀ i : {p // p ∈ S},
                                                                  (i.val.val : ℤ) ∣ z - (rS i).val}.card : ℝ) -
                                                                  (Finset.Ico lo hi).card / Q) ≤ 1 := by
                                                              omega
                                                            rw [abs_mul, abs_of_nonneg hInv]
                                                            nlinarith
                                                          grind
                                                  calc
                                                    |inactiveResidueAssignmentWeight n q h v a| *
                                                          |M⁻¹ * ∑ z ∈ I,
                                                            (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                              (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0) -
                                                            (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹| ≤
                                                        1 * M⁻¹ := by
                                                          calc
                                                            _ ≤ 1 *
                                                                |M⁻¹ * ∑ z ∈ I,
                                                                  (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                                    (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0) -
                                                                  (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹| :=
                                                                mul_le_mul_of_nonneg_right
                                                                  (abs_le.mpr ⟨by linarith, hweight.2⟩)
                                                                  (abs_nonneg _)
                                                            _ ≤ 1 * M⁻¹ :=
                                                                mul_le_mul_of_nonneg_left herr (by norm_num)
                                                    _ = M⁻¹ := by ring
                                            _ = _ := by simp [mul_comm]
                                        have hcardB : (B.card : ℝ) = ∏ p ∈ v, (p.val : ℝ) := by
                                          exact_mod_cast show (v.pi (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))).card = ∏ p ∈ v, p.val by simp
                                        rw [show Finset.Ico lo hi = I by rfl,
                                          show ((Finset.Ico lo hi).card : ℝ)⁻¹ = M⁻¹ by rfl,
                                          show M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * ∏ p ∈ v, integerMissValue n q h p z = ∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a * (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0) by
                                              rw [show ∑ z ∈ I, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * ∏ p ∈ v, integerMissValue n q h p z = ∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a * ∑ z ∈ I, (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) * if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0 by
                                                  calc
                                                    _ = ∑ z ∈ I, ∑ a ∈ B,
                                                          (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                            (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0) *
                                                              inactiveResidueAssignmentWeight n q h v a := by
                                                          apply Finset.sum_congr rfl
                                                          intro z hz
                                                          rw [integerMissProduct_expansion, Finset.mul_sum]
                                                          apply Finset.sum_congr rfl
                                                          grind
                                                    _ = _ := by
                                                          rw [Finset.sum_comm]
                                                    _ = _ := by
                                                          apply Finset.sum_congr rfl
                                                          intro a ha
                                                          rw [Finset.mul_sum]
                                                          simp, Finset.mul_sum]
                                              ring, show (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p = ∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a * (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ by
                                                  rw [show ∏ p ∈ v, residueMissMean n q h p = (∏ p ∈ v, (p.val : ℝ)⁻¹) * ∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a by
                                                      rw [inactiveResidueAssignmentWeight_sum]
                                                      simp_rw [residueMissMean]
                                                      rw [Finset.prod_mul_distrib], ← mul_assoc, Finset.mul_sum]
                                                  grind]
                                        have hrewrite :
                                            (∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a *
                                                (M⁻¹ * ∑ z ∈ I,
                                                  (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                    (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0))) -
                                              ∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a *
                                                (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹ =
                                            ∑ a ∈ B, inactiveResidueAssignmentWeight n q h v a *
                                              ((M⁻¹ * ∑ z ∈ I,
                                                  (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                    (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0)) -
                                                (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹) := by
                                          symm
                                          calc
                                            _ = ∑ a ∈ B,
                                                  (inactiveResidueAssignmentWeight n q h v a *
                                                      (M⁻¹ * ∑ z ∈ I,
                                                        (if activeAssignmentHits n active z rA then (1 : ℝ) else 0) *
                                                          (if inactiveResidueAssignmentHits v z a then (1 : ℝ) else 0)) -
                                                    inactiveResidueAssignmentWeight n q h v a *
                                                      (∏ i : {p // p ∈ S}, (i.val.val : ℝ))⁻¹) := by
                                                    apply Finset.sum_congr rfl
                                                    grind
                                            _ = _ := by rw [Finset.sum_sub_distrib]
                                        grind
                            _ = M⁻¹ * ∑ v ∈ V, ∏ p ∈ v, (p.val : ℝ) := by
                                  rw [Finset.mul_sum]
                  rw [show |(-1 : ℝ) ^ k| = 1 by simp, one_mul]
                  omega) k hk
            _ = _ := by rw [Finset.mul_sum]

lemma uniform_residue_replacement_of_error_budget
    (hμ : ∀ p ∈ inactiveGroupPrimes (P := P) n active,
      0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ 1)
    (lambdaTot) (hlambdaTot : 0 ≤ lambdaTot)
    (hlambdaTotsum :
      ∑ p ∈ inactiveGroupPrimes (P := P) n active, residueMissMean n q h p ≤
        lambdaTot)
    (lo hi) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H) (hHeven : H % 2 = 0)
    (eps)
    (herr :
      ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 1),
            elementarySymmetric (fun p => p.val)
              (inactiveGroupPrimes (P := P) n active) k +
        ((Finset.Ico lo hi).card : ℝ)⁻¹ *
          ∑ k ∈ Finset.range (H + 2),
            elementarySymmetric (fun p => p.val)
              (inactiveGroupPrimes (P := P) n active) k +
        (activeModulusReal (P := P) n active)⁻¹ *
          (lambdaTot ^ (H + 1) / (H + 1).factorial) ≤
      eps * (activeModulusReal (P := P) n active)⁻¹ *
        ∏ p ∈ inactiveGroupPrimes (P := P) n active,
          (1 - residueMissMean n q h p)) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Ico lo hi, P.pathFactor n q h active z -
      P.residueExpectation n q h active) ≤
      eps * P.residueExpectation n q h active := by
  classical
  let I := Finset.Ico lo hi
  let M : ℝ := (I.card : ℝ)
  let Aset := activeGroupPrimes (P := P) n active
  let U := inactiveGroupPrimes (P := P) n active
  let B := Aset.pi (fun p : P.GroupPrime => activeAllowedResidues n h active p)
  let w := fun (a : ∀ p : P.GroupPrime, p ∈ Aset → Fin p.val) =>
    activeAssignmentWeight n q h active a
  let base := (activeModulusReal (P := P) n active)⁻¹ *
    ∏ p ∈ U, (1 - residueMissMean n q h p)
  have hweight : ∀ a ∈ B, 0 ≤ w a := by
    intro a ha
    exact show 0 ≤ activeAssignmentWeight n q h active a by
        classical
        unfold activeAssignmentWeight
        apply Finset.prod_nonneg
        intro p hp
        unfold residuePathDamping
        apply Finset.prod_nonneg
        grind
  rw [show M⁻¹ * ∑ z ∈ I, P.pathFactor n q h active z = ∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z a then 1 else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z)) by
      rw [show ∑ z ∈ I, P.pathFactor n q h active z = ∑ a ∈ B, w a * ∑ z ∈ I, (if activeAssignmentHits n active z a then 1 else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z) by
          calc
            _ = ∑ z ∈ I, ∑ a ∈ B,
                  (if activeAssignmentHits n active z a then 1 else 0) * w a *
                    ∏ p ∈ U, (1 - integerMissValue n q h p z) := by
                  apply Finset.sum_congr rfl
                  intro z hz
                  rw [pathFactor_as_active_assignment_sum]
                  apply Finset.sum_congr rfl
                  intro a ha
                  by_cases hh : activeAssignmentHits n active z a
                  · simp [hh, w, U, integerMissValue]
                  grind
            _ = ∑ a ∈ B, ∑ z ∈ I,
                  (if activeAssignmentHits n active z a then 1 else 0) * w a *
                    ∏ p ∈ U, (1 - integerMissValue n q h p z) := by
                  rw [Finset.sum_comm]
            _ = _ := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  rw [Finset.mul_sum]
                  simp, Finset.mul_sum]
      ring, show P.residueExpectation n q h active = ∑ a ∈ B, w a * base by
          rw [residueExpectation_active_inactive_factorization, activeIndependentMass_eq_modulus_inv_weight_sum]
          calc
            _ = ∑ a ∈ B,
                  ((activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ U,
                    (1 - residueMissMean n q h p)) * w a := by
                    calc
                      _ = ((activeModulusReal (P := P) n active)⁻¹ *
                            ∏ p ∈ U, (1 - residueMissMean n q h p)) *
                          ∑ a ∈ B, activeAssignmentWeight n q h active a := by ring
                      _ = _ := by rw [Finset.mul_sum]
            _ = _ := by
                  grind]
  rw [show ∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z a then 1 else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z)) - ∑ a ∈ B, w a * base = ∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z a then 1 else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z) - base) by
      symm
      calc
        _ = ∑ a ∈ B,
              (w a * (M⁻¹ * ∑ z ∈ I,
                  (if activeAssignmentHits n active z a then 1 else 0) *
                    ∏ p ∈ U, (1 - integerMissValue n q h p z)) - w a * base) := by
                apply Finset.sum_congr rfl
                grind
        _ = _ := by simp]
  have hsumBound :
      abs (∑ a ∈ B, w a *
          (M⁻¹ * ∑ z ∈ I,
              (if activeAssignmentHits n active z a then 1 else 0) *
                ∏ p ∈ U, (1 - integerMissValue n q h p z) - base)) ≤
        eps * ∑ a ∈ B, w a * base := by
    calc
      _ ≤ _ := show abs (∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z a then 1 else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z) - base)) ≤ ∑ a ∈ B, w a * (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => p.val) U k + ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => p.val) U k + (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / (H + 1).factorial)) by
                  calc
                    _ ≤ ∑ a ∈ B,
                        abs (w a *
                          (M⁻¹ * ∑ z ∈ I,
                              (if activeAssignmentHits n active z a then (1 : ℝ) else 0) *
                                ∏ p ∈ U, (1 - integerMissValue n q h p z) - base)) :=
                          Finset.abs_sum_le_sum_abs _ _
                    _ ≤ _ := Finset.sum_le_sum (by
                        intro a ha
                        rw [abs_mul]
                        have hta := (show ∀ a ∈ B, abs (M⁻¹ * ∑ z ∈ I, (if activeAssignmentHits n active z a then 1 else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z) - base) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => p.val) U k + ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => p.val) U k + (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / (H + 1).factorial) by
                            intro a ha
                            have hprod := show abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ Finset.Ico lo hi, (if activeAssignmentHits n active z a then (1 : ℝ) else 0) * ∏ p ∈ U, (1 - integerMissValue n q h p z) - (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ U, (1 - residueMissMean n q h p)) ≤ ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k + ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k + (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) by
                                have hdisj : Disjoint (activeGroupPrimes (P := P) n active) U := (by
                                      apply Finset.disjoint_left.mpr
                                      intro p hpA hpU
                                      exact (Finset.mem_filter.mp hpU).2 ((Finset.mem_filter.mp hpA).2))
                                classical
                                let I := Finset.Ico lo hi
                                let M : ℝ := (I.card : ℝ)
                                let X : P.GroupPrime → ℤ → ℝ := fun p z => integerMissValue n q h p z
                                let Xz (z : ℤ) : P.GroupPrime → ℝ := fun p => X p z
                                let μ : P.GroupPrime → ℝ := fun p => residueMissMean n q h p
                                let ind : ℤ → ℝ := fun z => if activeAssignmentHits n active z a then 1 else 0
                                have hM0 := inv_nonneg.mpr (show 0 < M by positivity).le
                                have hQ0 := inv_nonneg.mpr (show 0 < activeModulusReal (P := P) n active by
                                      unfold activeModulusReal
                                      apply Finset.prod_pos
                                      intro p hp
                                      exact_mod_cast (groupPrime_prime p).pos).le
                                have hX : ∀ p ∈ U, ∀ z, 0 ≤ X p z ∧ X p z ≤ 1 := by
                                  intro p hp z
                                  exact show 0 ≤ integerMissValue n q h p z ∧ integerMissValue n q h p z ≤ 1 by
                                      classical
                                      let S := Finset.univ.filter fun r : Fin p.val =>
                                        (p.val : ℤ) ∣ z - (r.val : ℤ)
                                      constructor
                                      · unfold integerMissValue
                                        apply Finset.sum_nonneg
                                        grind [residueMissCoefficient_nonneg]
                                      · rw [show integerMissValue n q h p z = ∑ r ∈ S, residueMissCoefficient n q h p r by simp [integerMissValue, S, Finset.sum_filter]]
                                        calc
                                          _ ≤ ∑ _r ∈ S, (1 : ℝ) := by
                                            apply Finset.sum_le_sum
                                            intro r hr
                                            exact residueMissCoefficient_le_one n q h hq p r
                                          _ = S.card := by simp
                                          _ ≤ 1 := by exact_mod_cast (by
                                              rw [show S = Finset.univ.filter fun r => (p.val : ℤ) ∣ (r.val : ℤ) + (-z) by
                                                  ext r
                                                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                                                  constructor
                                                  · intro hd
                                                    have hneg : (p.val : ℤ) ∣ -(z - (r.val : ℤ)) := dvd_neg.mpr hd
                                                    convert hneg using 1; ring
                                                  · intro hd
                                                    convert (show (p.val : ℤ) ∣ -((r.val : ℤ) - z) from dvd_neg.mpr hd) using 1; ring]
                                              exact card_fin_residue_divisibility_le_one p.val ((groupPrime_prime p).pos) _)
                                have hμ' : ∀ p ∈ U, 0 ≤ μ p ∧ μ p ≤ 1 := by
                                  grind
                                have hHsuccEven : (H + 1) % 2 = 1 := by omega
                                have hμsumNonneg : 0 ≤ ∑ p ∈ U, μ p :=
                                  Finset.sum_nonneg fun p hp => (hμ' p hp).1
                                have hXupper (z : ℤ) :
                                    ∏ p ∈ U, (1 - X p z) ≤ inclusionTruncation (Xz z) U H := by
                                  grind [inclusionTruncation_bonferroni]
                                have hXlower (z : ℤ) :
                                    inclusionTruncation (Xz z) U (H + 1) ≤ ∏ p ∈ U, (1 - X p z) := by
                                  grind [inclusionTruncation_bonferroni]
                                have hμlower : inclusionTruncation μ U (H + 1) ≤ ∏ p ∈ U, (1 - μ p) := by
                                  grind [inclusionTruncation_bonferroni]
                                let avgProd : ℝ := M⁻¹ * ∑ z ∈ I, ind z * ∏ p ∈ U, (1 - X p z)
                                let avgHigh : ℝ := M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (Xz z) U H
                                let avgLow : ℝ := M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (Xz z) U (H + 1)
                                let meanProd : ℝ := (activeModulusReal (P := P) n active)⁻¹ *
                                  ∏ p ∈ U, (1 - μ p)
                                let meanHigh : ℝ := (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation μ U H
                                let meanLow : ℝ := (activeModulusReal (P := P) n active)⁻¹ *
                                  inclusionTruncation μ U (H + 1)
                                have havgHigh : avgProd ≤ avgHigh := by
                                  dsimp [avgProd, avgHigh]
                                  apply mul_le_mul_of_nonneg_left _ hM0
                                  apply Finset.sum_le_sum
                                  intro z hz
                                  by_cases hzA : activeAssignmentHits n active z a
                                  · simpa [ind, hzA, X] using hXupper z
                                  · simp [ind, hzA]
                                have havgLow : avgLow ≤ avgProd := by
                                  dsimp [avgLow, avgProd]
                                  apply mul_le_mul_of_nonneg_left _ hM0
                                  apply Finset.sum_le_sum
                                  intro z hz
                                  by_cases hzA : activeAssignmentHits n active z a
                                  · simpa [ind, hzA, X] using hXlower z
                                  · simp [ind, hzA]
                                have hmeanLow : meanLow ≤ meanProd := by
                                  nlinarith
                                have hmeanHigh : meanProd ≤ meanHigh := mul_le_mul_of_nonneg_left (by
                                    exact (inclusionTruncation_bonferroni μ U hμ' H).1 hHeven) hQ0
                                have htail : meanHigh - meanLow ≤
                                    (activeModulusReal (P := P) n active)⁻¹ *
                                      (lambdaTot ^ (H + 1) / ((H + 1).factorial)) := by
                                  rw [← mul_sub, show inclusionTruncation μ U H - inclusionTruncation μ U (H + 1) = elementarySymmetric μ U (H + 1) by
                                      rw [inclusionTruncation_succ, show (-1 : ℝ) ^ (H + 1) = -1 by
                                          calc
                                            _ = _ :=
                                              congrArg (fun t => (-1 : ℝ) ^ t) (show H + 1 = 2 * (H / 2) + 1 by omega)
                                            _ = (-1 : ℝ) ^ (2 * (H / 2)) * (-1 : ℝ) := by ring
                                            _ = ((-1 : ℝ) ^ 2) ^ (H / 2) * (-1 : ℝ) := by simp
                                            _ = -1 := by norm_num]
                                      ring]
                                  exact mul_le_mul_of_nonneg_left (by
                                      calc
                                        _ ≤
                                            _ := (elementarySymmetric_bound μ U
                                                  (fun p hp => (hμ' p hp).1) (H + 1))
                                        _ ≤ _ := by
                                            gcongr) hQ0
                                have errH :
                                    |avgHigh - meanHigh| ≤ M⁻¹ *
                                      ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => p.val) U k := by
                                  simpa [avgHigh, meanHigh, I, M, ind, X, Xz, μ] using
                                    active_inactive_miss_truncation_average_error n q h hq active U hdisj a
                                      lo hi hlohi hcard H
                                have errHsucc :
                                    |avgLow - meanLow| ≤ M⁻¹ *
                                      ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => p.val) U k := by
                                  simpa [avgLow, meanLow, I, M, ind, X, Xz, μ] using
                                    active_inactive_miss_truncation_average_error n q h hq active U hdisj a
                                      lo hi hlohi hcard _
                                let E0 := M⁻¹ *
                                  ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => p.val) U k
                                let E1 := M⁻¹ *
                                  ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => p.val) U k
                                have hE0 : 0 ≤ E0 := by
                                  grind
                                have hE1 : 0 ≤ E1 := by
                                  grind
                                have hupper : avgProd - meanProd ≤ E0 + E1 +
                                    (activeModulusReal (P := P) n active)⁻¹ *
                                      (lambdaTot ^ (H + 1) / ((H + 1).factorial)) := by
                                  have hmain : avgHigh - meanHigh ≤ E0 := by
                                    grind
                                  grind
                                have hlower : meanProd - avgProd ≤ E0 + E1 +
                                    (activeModulusReal (P := P) n active)⁻¹ *
                                      (lambdaTot ^ (H + 1) / ((H + 1).factorial)) := by
                                  grind
                                rw [show (Finset.Ico lo hi) = I by rfl,
                                  show ((Finset.Ico lo hi).card : ℝ)⁻¹ = M⁻¹ by rfl, abs_le]
                                grind
                            omega) a ha
                        calc
                          _ ≤
                            _ :=
                              mul_le_mul_of_nonneg_right
                                (abs_le.mpr ⟨by grind, by rfl⟩) (abs_nonneg _)
                          _ ≤ _ :=
                              mul_le_mul_of_nonneg_left hta (hweight a ha))
      _ ≤ _ := (by
          apply Finset.sum_le_sum
          intro a ha
          exact mul_le_mul_of_nonneg_left (show ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => p.val) U k + ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => p.val) U k + (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial)) ≤ eps * base by grind) (hweight a ha))
      _ = _ := by
            calc
              _ = ∑ a ∈ B, eps * (w a * base) := by
                    apply Finset.sum_congr rfl
                    grind
              _ = _ := by rw [← Finset.mul_sum]
  omega

end

end

set_option maxHeartbeats 1000000 in
theorem uniform_residue_replacement_proof (F) (J) (A gamma : ℝ)
    (hA : 0 < A) (hgamma : 0 < gamma) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (P : PrimeGroups), P.Admissible F x →
      ∀ (h : Fin (N x + 1) → ℤ) (active : Fin (N x + 1) → Finset ℕ),
      (∀ i, active i ⊆ P.allPrimes ∧
        (active i).card ≤ (J + F.ell) * P.count) →
      ∀ X : ℝ, x ^ gamma ≤ X → X ≤ x ^ gamma⁻¹ →
      |((dyad X).card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (N x) (visitQ F.q (N x)) h active z -
          P.residueExpectation (N x) (visitQ F.q (N x)) h active| ≤
        Real.exp (-A * N x * T x) *
          P.residueExpectation (N x) (visitQ F.q (N x)) h active := by
  classical
    let cLambda : ℝ := 4 * F.C₀ * F.vMax
    let Ktr : ℝ := Real.exp 1 * cLambda +
        (A + 2 * cLambda + 1) / Real.log 2 + 1
    let cActive : ℝ := 10 * F.C₀ * ((J + F.ell : ℕ) : ℝ)
    let cCRT : ℝ := cActive + 3 * (10 * Ktr + 3) + 3
    let cScale : ℝ := 5 * (A + 2 * cLambda) + 4
    let delta : ℝ := (48 : ℝ) / 100 - F.d
    have hF_d_pos : 0 < F.d :=
      lt_trans F.a_pos (lt_trans F.ab (lt_trans F.bc F.cd))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdelta : 0 < delta := by dsimp [delta]; linarith [F.d_lt]
    have hcLambda : 0 < cLambda := by
      dsimp [cLambda]
      positivity [F.C₀_pos, F.vMax_pos]
    have hKtr : 0 < Ktr := by
      dsimp [Ktr]
      positivity [hA, hcLambda, hlog2]
    have hcActive : 0 < cActive := by
      dsimp [cActive]
      positivity [F.C₀_pos, F.ell_pos]
    have hcCRT : 0 < cCRT := by
      dsimp [cCRT]
      positivity [hcActive, hKtr]
    have hcScale : 0 < cScale := by
      dsimp [cScale]
      positivity [hA, hcLambda]
    have hLtop : Tendsto L atTop atTop := by
      change Tendsto Real.log atTop atTop
      exact Real.tendsto_log_atTop
    have hTtop : Tendsto T atTop atTop := by
      change Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop
      exact Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hXpowTop : Tendsto (fun x : ℝ => x ^ gamma) atTop atTop :=
      tendsto_rpow_atTop hgamma
    have hL_event : ∀ᶠ x : ℝ in atTop, 1 ≤ L x := hLtop.eventually_ge_atTop 1
    have hT_event : ∀ᶠ x : ℝ in atTop, 2 ≤ T x := hTtop.eventually_ge_atTop 2
    have hX_event : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ gamma := hXpowTop.eventually_ge_atTop 2
    have hmiss_event := show ∀ᶠ x : ℝ in atTop, ((N x + 1 : ℕ) : ℝ) / Real.exp (L x ^ F.a) < 1 / 2 by
        have hlog : Tendsto L atTop atTop := Real.tendsto_log_atTop
        have hdecay :=
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero F.a⁻¹ 1 (by norm_num)).comp ((tendsto_rpow_atTop F.a_pos).comp hlog)
        filter_upwards [show ∀ᶠ x : ℝ in atTop, (L x ^ F.a) ^ F.a⁻¹ * Real.exp (- L x ^ F.a) < 1 / 10 by
            simpa [one_mul] using
              hdecay.eventually (Iio_mem_nhds (by norm_num)), hlog.eventually_ge_atTop 1] with x hsmallx hLx
        have hpowEq : (L x ^ F.a) ^ F.a⁻¹ = L x :=
          Real.rpow_rpow_inv (le_trans (by norm_num) hLx) F.a_pos.ne'
        rw [show (N x + 1 : ℕ) / Real.exp (L x ^ F.a) = (N x + 1 : ℕ) * Real.exp (- L x ^ F.a) by rw [div_eq_mul_inv, ← Real.exp_neg]]
        calc
          _ ≤
              _ :=
            mul_le_mul_of_nonneg_right (N_add_one_le_five_L hLx) (Real.exp_pos _).le
          _ = 5 * ((L x ^ F.a) ^ F.a⁻¹ * Real.exp (- L x ^ F.a)) := by
            grind
          _ < 1 / 2 := by nlinarith
    have hprimeExp_event := eventually_const_mul_L_le_exp_Lpow
      (6 * F.C₀) F.d hF_d_pos
    have hdegreeExp_event := eventually_const_mul_L_rpow_le_exp_L_rpow
      (10 * Ktr + 4) 2 F.d hF_d_pos
    have hCRT_ratio_event : ∀ᶠ x : ℝ in atTop,
        T x / L x ^ delta < gamma / (4 * cCRT) := by
      have h := tendsto_T_div_L_rpow delta hdelta
      exact h.eventually (Iio_mem_nhds (div_pos hgamma (by positivity [hcCRT])))
    have hScale_ratio_event : ∀ᶠ x : ℝ in atTop,
        T x / L x ^ ((48 : ℝ) / 100) < gamma / (4 * cScale) := by
      have h := tendsto_T_div_L_rpow ((48 : ℝ) / 100) (by norm_num)
      exact h.eventually (Iio_mem_nhds (div_pos hgamma (by positivity [hcScale])))
    have hGood : ∀ᶠ x : ℝ in atTop,
        1 ≤ L x ∧ 2 ≤ T x ∧ 2 ≤ x ^ gamma ∧
          ((N x + 1 : ℕ) : ℝ) / Real.exp (L x ^ F.a) < 1 / 2 ∧
          6 * F.C₀ * L x ≤ Real.exp (L x ^ F.d) ∧
          (10 * Ktr + 4) * L x ^ (2 : ℝ) ≤ Real.exp (L x ^ F.d) ∧
          T x / L x ^ delta < gamma / (4 * cCRT) ∧
          T x / L x ^ ((48 : ℝ) / 100) < gamma / (4 * cScale) := by
      filter_upwards [hL_event, hT_event, hX_event, hmiss_event, hprimeExp_event,
        hdegreeExp_event, hCRT_ratio_event, hScale_ratio_event]
        with x hL hT hxPow hmiss hprimeExp hdegreeExp hCRTsmall hScalesmall
      exact ⟨hL, hT, hxPow, hmiss, hprimeExp, hdegreeExp, hCRTsmall, hScalesmall⟩
    obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hGood
    refine ⟨max x0 2, ?_⟩
    intro x hx P hP h active hactive X hXlo hXhi
    have hx0' : x0 ≤ x := le_trans (le_max_left x0 2) hx
    have hxTwo : 2 ≤ x := le_trans (le_max_right x0 2) hx
    obtain ⟨hL, hT, hxPow, hsmallMiss, hPrimeExp, hDegreeExp, hCRTsmall, hScalesmall⟩ :=
      hx0 x hx0'
    let n := N x
    let q : Fin (n + 1) → ℝ := visitQ F.q n
    let NT : ℝ := (n : ℝ) * T x
    let lambdaTot : ℝ := cLambda * NT
    let H : ℕ := 2 * Nat.ceil (Ktr * NT)
    let y : ℝ := L x ^ F.d
    let U := inactiveGroupPrimes (P := P) n active
    let Q := activeModulusReal (P := P) n active
    let Kactive : ℕ := (n + 1) * ((J + F.ell) * P.count)
    have hxpos : 0 < x := by linarith
    have hpow52_one : 1 ≤ L x ^ ((52 : ℝ) / 100) := by
      have hpow := Real.rpow_le_rpow_of_exponent_le hL
        (show (0 : ℝ) ≤ (52 : ℝ) / 100 by norm_num)
      simpa using hpow
    have hRcast : 1 ≤ (R x : ℝ) := by
      dsimp [R]
      exact le_trans hpow52_one (by exact_mod_cast Nat.le_ceil (L x ^ ((52 : ℝ) / 100)))
    have hNcast : (n : ℝ) = 2 * (R x : ℝ) := by simp [n, N]
    have hnTwo : 2 ≤ (n : ℝ) := by rw [hNcast]; nlinarith [hRcast]
    have hNT0 : 0 ≤ NT := by dsimp [NT]; positivity
    have hNT4 : 4 ≤ NT := by
      dsimp [NT]
      nlinarith [mul_nonneg (sub_nonneg.mpr hnTwo) (sub_nonneg.mpr hT)]
    have hNsharp : ((n + 1 : ℕ) : ℝ) ≤ 5 * L x ^ ((52 : ℝ) / 100) := by
      simpa [n] using by
          have hy : 1 ≤ L x ^ ((52 : ℝ) / 100) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hL
                  (show 0 ≤ (52 : ℝ) / 100 by norm_num)
          have hceil : (R x : ℝ) < L x ^ ((52 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
          have hN : (N x + 1 : ℕ) = 2 * (R x : ℝ) + 1 := by simp [N]
          linarith
    have hNle : (n : ℝ) ≤ 5 * L x ^ ((52 : ℝ) / 100) := by
      dsimp [n]
      exact le_trans (by norm_num : (N x : ℝ) ≤ (N x + 1 : ℕ)) hNsharp
    have hTleL : T x ≤ L x := by
      dsimp [T]
      have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L x)
      linarith
    have hpow52_le_L : L x ^ ((52 : ℝ) / 100) ≤ L x := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
        (show (52 : ℝ) / 100 ≤ 1 by norm_num)
    have hNTle5 : NT ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x := by
      dsimp [NT]
      exact mul_le_mul_of_nonneg_right hNle (by positivity)
    have hNTleL2 : NT ≤ 5 * L x ^ 2 := by
      calc
        NT ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x := hNTle5
        _ ≤ 5 * L x * L x := by gcongr
        _ = 5 * L x ^ 2 := by rw [pow_two]; ring
    have hLambda0 : 0 ≤ lambdaTot := by dsimp [lambdaTot]; positivity
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := by
      intro i
      exact show 0 ≤ visitQ F.q n i ∧ visitQ F.q n i ≤ 1 by
          unfold visitQ
          by_cases hi : i.val = 0 ∨ i.val = n
          · rw [ite_eq_left hi]
            exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr F.q_lt.le⟩
          · rw [ite_eq_right hi]
            exact ⟨F.q_pos.le, F.q_lt.le⟩
    have hactiveCardVisit : ∀ i, (active i).card ≤ (J + F.ell) * P.count := by
      intro i
      exact (hactive i).2
    have hActiveCard := show (activeGroupPrimes (P := P) n active).card ≤ (n + 1) * ((J + F.ell) * P.count) by
        classical
        calc
          _ ≤
              _ := by
                  apply Finset.card_le_card_of_injOn (fun p => p.val)
                  · intro p hp
                    exact (Finset.mem_filter.mp hp).2
                  simp
          _ ≤ _ :=
            card_biUnion_le_sum_card _ _
          _ ≤ ∑ _i : Fin (n + 1), (J + F.ell) * P.count := by
            apply Finset.sum_le_sum
            grind
          _ = _ := by simp
    have hActiveCard' : (activeGroupPrimes (P := P) n active).card ≤ Kactive := by
      simpa [Kactive] using hActiveCard
    have hKactiveCast : (Kactive : ℝ) ≤ cActive *
        L x ^ ((52 : ℝ) / 100) * T x := by
      dsimp [Kactive, cActive]
      push_cast
      have hPcount := group_count_le_two_C0_mul_T hP
      have hJell0 : 0 ≤ (J : ℝ) + (F.ell : ℝ) := by positivity
      have hP0 : 0 ≤ (P.count : ℝ) := by positivity
      have hNsharp' : (n : ℝ) + 1 ≤ 5 * L x ^ ((52 : ℝ) / 100) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hNsharp
      calc
        _ ≤ 5 * L x ^ ((52 : ℝ) / 100) *
            (((J : ℝ) + (F.ell : ℝ)) * (P.count : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hNsharp'
                (mul_nonneg hJell0 hP0)
        _ = 5 * L x ^ ((52 : ℝ) / 100) *
            ((J : ℝ) + (F.ell : ℝ)) * (P.count : ℝ) := by ring
        _ ≤ 5 * L x ^ ((52 : ℝ) / 100) *
            ((J : ℝ) + (F.ell : ℝ)) * (2 * F.C₀ * T x) := by
              apply mul_le_mul_of_nonneg_left hPcount
              positivity
        _ = _ := by ring
    have hY0 : 0 ≤ y := by dsimp [y]; positivity
    have hYone : 1 ≤ y := by
      dsimp [y]
      have hpow := Real.rpow_le_rpow_of_exponent_le hL
        (show (0 : ℝ) ≤ F.d by exact le_of_lt hF_d_pos)
      simpa using hpow
    have hExpY2 : 2 ≤ Real.exp y := by
      calc
        2 ≤ 1 + y := by linarith
        _ ≤ Real.exp y := by simpa [add_comm] using Real.add_one_le_exp y
    have hExp3Y4 : 4 ≤ Real.exp (3 * y) := by
      calc
        4 ≤ 1 + 3 * y := by nlinarith [hYone]
        _ ≤ Real.exp (3 * y) := by simpa [add_comm] using Real.add_one_le_exp (3 * y)
    have hKactive := activeModulusReal_le_exp_of_card n active Kactive y hY0 hActiveCard'
      (fun p hp => groupPrime_upper_of_admissible hP hL p)
    have hQpos : 0 < Q := by
      dsimp [Q, activeModulusReal]
      apply Finset.prod_pos
      intro p hp
      exact_mod_cast (groupPrime_prime p).pos
    have hQinv : 0 ≤ Q⁻¹ := inv_nonneg.mpr hQpos.le
    have hQ := hKactive
    have hmu0 : ∀ p ∈ U, 0 ≤ residueMissMean n q h p := by
      intro p hp
      exact (residueMissMean_bounds n q h hq p).1
    have hmuHalf : ∀ p ∈ U, residueMissMean n q h p ≤ 1 / 2 := by
      intro p hp
      have hnR : n + 1 ≤ ((N x + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right le_rfl 1
      calc
        residueMissMean n q h p ≤ _ :=
          (residueMissMean_bounds n q h hq p).2
        _ ≤ ((N x + 1 : ℕ) : ℝ) / (p.val : ℝ) := by
          gcongr
        _ ≤ _ :=
          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) (by
              rcases Finset.mem_biUnion.mp (show p.val ∈ Finset.univ.biUnion P.primes by simpa [PrimeGroups.allPrimes] using p.property) with ⟨g, hg, hpg⟩
              rcases hP with ⟨_, _, _, _, _, hprime⟩
              have hp := hprime g p.val hpg
              cases hb : P.big g with
              | false =>
                  grind
              | true =>
                  simp [hb] at hp
                  exact (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (le_of_lt (lt_trans F.ab F.bc)))).trans hp.1)
        _ ≤ _ := le_of_lt hsmallMiss
    have hmu : ∀ p ∈ U, 0 ≤ residueMissMean n q h p ∧
        residueMissMean n q h p ≤ 1 := by
      intro p hp
      exact ⟨hmu0 p hp, le_trans (hmuHalf p hp) (by norm_num)⟩
    have hmuSumAll := show ∑ p : P.GroupPrime, residueMissMean n q h p ≤ ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) * F.vMax by
        calc
          _ ≤
              _ := by
            apply Finset.sum_le_sum
            intro p hp
            exact (residueMissMean_bounds n q h hq p).2
          _ = _ := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.mul_sum]
          _ = (n + 1) * ∑ p ∈ P.allPrimes, (p : ℝ)⁻¹ := by
            grind [groupPrime_sum_eq_allPrimes]
          _ ≤ (n + 1) * (P.count * F.vMax) :=
            mul_le_mul_of_nonneg_left (by
                classical
                rcases hP with ⟨_, _, _, _, hV, _⟩
                have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset P.Group)) P.primes := by
                  intro g hg k hk hne
                  exact P.disjoint g k hne
                calc
                  ∑ p ∈ P.allPrimes, (p : ℝ)⁻¹ =
                      ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ)⁻¹ := by
                    simpa [PrimeGroups.allPrimes] using
                      Finset.sum_biUnion hdisj (f := fun p : ℕ => (p : ℝ)⁻¹)
                  _ ≤ _ :=
                    Finset.sum_le_sum fun g hg => (hV g).2
                  _ = _ := by simp) (by positivity)
          _ = (n + 1 : ℕ) * P.count * F.vMax := by
            push_cast
            ring
    have hmuSumSubset : ∑ p ∈ U, residueMissMean n q h p ≤
        ∑ p : P.GroupPrime, residueMissMean n q h p := by
      exact Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ
        (by intro p hp hnot; exact (residueMissMean_bounds n q h hq p).1)
    have hn1 : 1 ≤ n := by
      exact_mod_cast show (1 : ℝ) ≤ (n : ℝ) by linarith [hnTwo]
    have hNplusNat : n + 1 ≤ 2 * n := by omega
    have hNplusCast : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hNplusNat
    have hPcount := group_count_le_two_C0_mul_T hP
    have hmuSum : ∑ p ∈ U, residueMissMean n q h p ≤ lambdaTot := by
      calc
        ∑ p ∈ U, residueMissMean n q h p ≤
            ∑ p : P.GroupPrime, residueMissMean n q h p := hmuSumSubset
        _ ≤ ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) * F.vMax := hmuSumAll
        _ ≤ 2 * (n : ℝ) * (2 * F.C₀ * T x) * F.vMax := by
          have hNP : ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) ≤
              2 * (n : ℝ) * (2 * F.C₀ * T x) := by
            calc
              _ ≤ 2 * (n : ℝ) * (P.count : ℝ) :=
                mul_le_mul_of_nonneg_right hNplusCast (by positivity)
              _ ≤ 2 * (n : ℝ) * (2 * F.C₀ * T x) :=
                mul_le_mul_of_nonneg_left hPcount (by positivity)
          exact mul_le_mul_of_nonneg_right hNP F.vMax_pos.le
        _ = lambdaTot := by dsimp [lambdaTot, cLambda, NT]; ring
    have hprodLower := inactiveMissProduct_lower n q h active hmu0 hmuHalf
    have hNplusExp : ((N x + 1 : ℕ) : ℝ) ≤ 5 * L x := by
      exact N_add_one_le_five_L hL
    have hTcount : (P.count : ℝ) ≤ 2 * F.C₀ * L x := by
      calc
        (P.count : ℝ) ≤ 2 * F.C₀ * T x := hPcount
        _ ≤ 2 * F.C₀ * L x :=
          mul_le_mul_of_nonneg_left hTleL (by positivity [F.C₀_pos])
    have hPcountExp : 3 * (P.count : ℝ) ≤ 6 * F.C₀ * L x := by
      calc
        3 * (P.count : ℝ) ≤ 3 * (2 * F.C₀ * L x) :=
          mul_le_mul_of_nonneg_left hTcount (by norm_num)
        _ = 6 * F.C₀ * L x := by ring
    have hYPrimeExp : 6 * F.C₀ * L x ≤ Real.exp y := by simpa [y] using hPrimeExp
    have hprimeFactor : 3 * (P.count : ℝ) ≤ Real.exp y := hPcountExp.trans hYPrimeExp
    have hSigmaSubset : ∑ p ∈ U, (p.val : ℝ) ≤
        ∑ p : P.GroupPrime, (p.val : ℝ) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ
        (by intro p hp hnot; positivity)
    have hSigma : ∑ p ∈ U, (p.val : ℝ) ≤ Real.exp (3 * y) := by
      calc
        ∑ p ∈ U, (p.val : ℝ) ≤ ∑ p : P.GroupPrime, (p.val : ℝ) := hSigmaSubset
        _ = ∑ p ∈ P.allPrimes, (p : ℝ) := groupPrime_sum_eq_allPrimes (fun p => (p : ℝ))
        _ ≤ 3 * (P.count : ℝ) * Real.exp (2 * y) := by
          simpa [y] using allPrimes_sum_le_exp_bound hP hL
        _ ≤ Real.exp y * Real.exp (2 * y) :=
          mul_le_mul_of_nonneg_right hprimeFactor (Real.exp_pos _).le
        _ = Real.exp (3 * y) := by rw [← Real.exp_add]; congr 1; ring
    have hSigmaExp := hSigma
    have hNpow52 : (n : ℝ) ≤ 5 * L x ^ ((52 : ℝ) / 100) := by linarith [hNsharp]
    have hNTplus2 : (n : ℝ) * T x ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x :=
      mul_le_mul_of_nonneg_right hNpow52 (by positivity)
    have hNTcoarse : (n : ℝ) * T x ≤ 5 * L x ^ 2 := by
      calc
        (n : ℝ) * T x ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x := hNTplus2
        _ ≤ 5 * L x * L x := by gcongr
        _ = 5 * L x ^ 2 := by rw [pow_two]; ring
    have hTtwo : L x ^ ((52 : ℝ) / 100) * T x ≥ 1 := by
      have hTge1 : 1 ≤ T x := by linarith
      calc
        1 = (1 : ℝ) * 1 := by ring
        _ ≤ L x ^ ((52 : ℝ) / 100) * T x :=
          mul_le_mul hpow52_one hTge1 (by norm_num) (by linarith)
    have hceilArg : 0 ≤ Ktr * NT := by positivity
    have hceilLower : Ktr * NT ≤ (Nat.ceil (Ktr * NT) : ℝ) := by exact_mod_cast Nat.le_ceil (Ktr * NT)
    have hceilUpper : (Nat.ceil (Ktr * NT) : ℝ) < Ktr * NT + 1 :=
      Nat.ceil_lt_add_one hceilArg
    have hHeven : H % 2 = 0 := by simp [H]
    have hHdegLower : 2 * Ktr * NT ≤ ((H + 1 : ℕ) : ℝ) := by
      dsimp [H]
      push_cast
      have h2ceil : 2 * (Ktr * NT) ≤ 2 * (Nat.ceil (Ktr * NT) : ℝ) :=
        mul_le_mul_of_nonneg_left hceilLower (by norm_num)
      calc
        2 * Ktr * NT = 2 * (Ktr * NT) := by ring
        _ ≤ 2 * (Nat.ceil (Ktr * NT) : ℝ) := h2ceil
        _ ≤ 2 * (Nat.ceil (Ktr * NT) : ℝ) + 1 := by linarith
    have hHdegUpper : ((H + 1 : ℕ) : ℝ) ≤ (10 * Ktr + 3) *
        L x ^ ((52 : ℝ) / 100) * T x := by
      dsimp [H]
      push_cast
      let B : ℝ := L x ^ ((52 : ℝ) / 100) * T x
      have hB : 1 ≤ B := by simpa [B] using hTtwo
      have hceilUpper' : (Nat.ceil (Ktr * NT) : ℝ) ≤ Ktr * NT + 1 := hceilUpper.le
      have hceilBound : 2 * (Nat.ceil (Ktr * NT) : ℝ) + 1 ≤
          2 * Ktr * NT + 3 := by
        have htwice := mul_le_mul_of_nonneg_left hceilUpper' (by norm_num : 0 ≤ (2 : ℝ))
        nlinarith only [htwice]
      have hNTplusB : NT ≤ 5 * B := by
        calc
          NT = (n : ℝ) * T x := by rfl
          _ ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x := hNTplus2
          _ = 5 * B := by dsimp [B]; ring
      have hNTBound : 2 * Ktr * NT ≤ 10 * Ktr * B := by
        calc
          2 * Ktr * NT ≤ 2 * Ktr * (5 * B) :=
            mul_le_mul_of_nonneg_left hNTplusB (by positivity)
          _ = 10 * Ktr * B := by ring
      calc
        2 * (Nat.ceil (Ktr * NT) : ℝ) + 1 ≤ 2 * Ktr * NT + 3 := hceilBound
        _ ≤ 10 * Ktr * B + 3 := by
          simpa [add_comm] using add_le_add_right hNTBound 3
        _ ≤ (10 * Ktr + 3) * B := by
          calc
            10 * Ktr * B + 3 = 10 * Ktr * B + 3 * 1 := by ring
            _ ≤ 10 * Ktr * B + 3 * B := by
              simpa [add_comm] using
                add_le_add_left
                  (mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 3))
                  (10 * Ktr * B)
            _ = (10 * Ktr + 3) * B := by ring
        _ = (10 * Ktr + 3) * L x ^ ((52 : ℝ) / 100) * T x := by
          dsimp [B]
          ring
    have hHplus2coarse : ((H + 2 : ℕ) : ℝ) ≤
        (10 * Ktr + 4) * L x ^ 2 := by
      dsimp [H]
      push_cast
      have hceilUpper' : (Nat.ceil (Ktr * NT) : ℝ) ≤ Ktr * NT + 1 := hceilUpper.le
      have hceilBound : 2 * (Nat.ceil (Ktr * NT) : ℝ) + 2 ≤ 2 * Ktr * NT + 4 := by
        have htwice := mul_le_mul_of_nonneg_left hceilUpper' (by norm_num : 0 ≤ (2 : ℝ))
        nlinarith only [htwice]
      have hLsq : 1 ≤ L x ^ 2 := by
        exact one_le_pow₀ hL
      have hNTbound' : 2 * Ktr * NT ≤ 10 * Ktr * L x ^ 2 := by
        calc
          2 * Ktr * NT ≤ 2 * Ktr * (5 * L x ^ 2) :=
            mul_le_mul_of_nonneg_left hNTcoarse (by positivity)
          _ = 10 * Ktr * L x ^ 2 := by ring
      calc
        2 * (Nat.ceil (Ktr * NT) : ℝ) + 2 ≤ 2 * Ktr * NT + 4 := hceilBound
        _ ≤ 10 * Ktr * L x ^ 2 + 4 := by
          simpa [add_comm] using add_le_add_right hNTbound' 4
        _ ≤ (10 * Ktr + 4) * L x ^ 2 := by
          calc
            10 * Ktr * L x ^ 2 + 4 =
                10 * Ktr * L x ^ 2 + 4 * 1 := by ring
            _ ≤ 10 * Ktr * L x ^ 2 + 4 * L x ^ 2 := by gcongr
            _ = (10 * Ktr + 4) * L x ^ 2 := by ring
    have hHplus2Exp : ((H + 2 : ℕ) : ℝ) ≤ Real.exp y := by
      exact le_trans hHplus2coarse (by simpa [y, Real.rpow_natCast] using hDegreeExp)
    have hTpow52ge : 1 ≤ L x ^ ((52 : ℝ) / 100) * T x := hTtwo
    have hHdegreeLinear : ((H + 1 : ℕ) : ℝ) ≤
        (10 * Ktr + 3) * L x ^ ((52 : ℝ) / 100) * T x := hHdegUpper
    have hHplus2LinearCoarse : ((H + 2 : ℕ) : ℝ) ≤
        (10 * Ktr + 4) * L x ^ 2 := hHplus2coarse
    have hHplus2exp : ((H + 2 : ℕ) : ℝ) ≤ Real.exp y := hHplus2Exp
    have hNScale : NT ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x := hNTplus2
    have hNScaleCoarse : NT ≤ 5 * L x ^ 2 := hNTcoarse
    have hNTpositive : 0 < NT := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hNT4
    have hKtrFactor : 0 < 2 * Ktr * NT :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hKtr) hNTpositive
    have htailDegreePos : 0 < ((H + 1 : ℕ) : ℝ) := by
      exact lt_of_lt_of_le hKtrFactor hHdegLower
    have htailRatio :
        Real.exp 1 * lambdaTot / ((H + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hnum0 : 0 ≤ A + 2 * cLambda + 1 :=
        add_nonneg (add_nonneg hA.le
          (mul_nonneg (show (0 : ℝ) ≤ 2 from by norm_num) hcLambda.le))
          (show (0 : ℝ) ≤ 1 from by norm_num)
      have hfrac0 : 0 ≤ (A + 2 * cLambda + 1) / Real.log 2 :=
        div_nonneg hnum0 hlog2.le
      have hrest0 : 0 ≤ (A + 2 * cLambda + 1) / Real.log 2 + 1 :=
        add_nonneg hfrac0 (show (0 : ℝ) ≤ 1 from by norm_num)
      have hKfirst : Real.exp 1 * cLambda ≤ Ktr := by
        dsimp [Ktr]
        calc
          Real.exp 1 * cLambda ≤ Real.exp 1 * cLambda +
              ((A + 2 * cLambda + 1) / Real.log 2 + 1) := le_add_of_nonneg_right hrest0
          _ = Real.exp 1 * cLambda + (A + 2 * cLambda + 1) / Real.log 2 + 1 := by ring
      have hKnum : Real.exp 1 * cLambda * NT ≤ Ktr * NT :=
        mul_le_mul_of_nonneg_right hKfirst hNT0
      calc
        Real.exp 1 * lambdaTot / ((H + 1 : ℕ) : ℝ) =
            Real.exp 1 * cLambda * NT / ((H + 1 : ℕ) : ℝ) := by
              dsimp [lambdaTot]
              ring
        _ ≤ Ktr * NT / ((H + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hKnum htailDegreePos.le
        _ ≤ 1 / 2 := (div_le_iff₀ htailDegreePos).2 (by
          nlinarith only [hHdegLower])
    have htailSmall := factorial_tail_small_of_linear_degree hLambda0
      (H + 1) (Nat.succ_pos H) htailRatio
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKlog : A + 2 * cLambda + 1 ≤ Ktr * Real.log 2 := by
      have hcancel := div_mul_cancel₀ (A + 2 * cLambda + 1) hlog2pos.ne'
      have hlogTerm : 0 ≤ (Real.exp 1 * cLambda + 1) * Real.log 2 :=
        mul_nonneg
          (add_nonneg (mul_nonneg (Real.exp_pos 1).le hcLambda.le)
            (show (0 : ℝ) ≤ 1 from by norm_num)) hlog2pos.le
      dsimp [Ktr]
      nlinarith only [hcancel, hlogTerm]
    have hntlog :
        (A + 2 * cLambda + 1) * NT ≤ ((H + 1 : ℕ) : ℝ) * Real.log 2 := by
      have hcoef : A + 2 * cLambda + 1 ≤ 2 * Ktr * Real.log 2 := by
        nlinarith only [hKlog, mul_nonneg hKtr.le hlog2pos.le]
      have hcoefNT := mul_le_mul_of_nonneg_right hcoef hNT0
      have hdegreeLog := mul_le_mul_of_nonneg_right hHdegLower hlog2pos.le
      nlinarith only [hcoefNT, hdegreeLog]
    have htailExp :
        lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) ≤
          Real.exp (-A * NT - 2 * lambdaTot - 4) := by
      have hrate : Real.exp (-((H + 1 : ℕ) : ℝ) * Real.log 2) ≤
          Real.exp (-(A + 2 * cLambda + 1) * NT) :=
        Real.exp_le_exp.mpr (by nlinarith only [hntlog])
      have hrate2 : Real.exp (-(A + 2 * cLambda + 1) * NT) ≤
          Real.exp (-A * NT - 2 * lambdaTot - 4) := by
        apply Real.exp_le_exp.mpr
        dsimp [lambdaTot, cLambda]
        nlinarith only [hNT4]
      calc
        lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (H + 1) := htailSmall
        _ = Real.exp (-((H + 1 : ℕ) : ℝ) * Real.log 2) := by
            have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]
              norm_num
            grind [exp_nat_pow_eq]
        _ ≤ Real.exp (-(A + 2 * cLambda + 1) * NT) := hrate
        _ ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := hrate2
    have hSigmaU : ∑ p ∈ U, (p.val : ℝ) ≤ Real.exp (3 * y) := by
      have hUle : ∑ p ∈ U, (p.val : ℝ) ≤
          ∑ p : P.GroupPrime, (p.val : ℝ) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ
          (by intro p hp hnot; positivity)
      calc
        ∑ p ∈ U, (p.val : ℝ) ≤ ∑ p : P.GroupPrime, (p.val : ℝ) := hUle
        _ = ∑ p ∈ P.allPrimes, (p : ℝ) := groupPrime_sum_eq_allPrimes (fun p => (p : ℝ))
        _ ≤ 3 * (P.count : ℝ) * Real.exp (2 * y) := by
          simpa [y] using allPrimes_sum_le_exp_bound hP hL
        _ ≤ Real.exp y * Real.exp (2 * y) :=
          mul_le_mul_of_nonneg_right hprimeFactor (Real.exp_pos _).le
        _ = Real.exp (3 * y) := by rw [← Real.exp_add]; congr 1; ring
    have hSym := show ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k + ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k ≤ 2 * (H + 2 : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) by
        classical
        let f : P.GroupPrime → ℝ := fun p => (p.val : ℝ)
        let C : ℝ := Real.exp ((H + 1 : ℕ) * (3 * y))
        have hper : ∀ k ≤ H + 1,
            elementarySymmetric f U k ≤ C := by
          intro k hk
          have hbound := elementarySymmetric_bound f U
            (fun p hp => by positivity) k
          calc
            _ ≤
                _ := hbound
            _ ≤ _ := div_le_self (by positivity) (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k))
            _ ≤ Real.exp (3 * y) ^ k := by gcongr
            _ ≤ Real.exp (3 * y) ^ (H + 1) := by
                exact (show Monotone fun m => Real.exp (3 * y) ^ m by
                    apply monotone_nat_of_le_succ
                    intro m
                    rw [pow_succ]
                    calc
                      _ = Real.exp (3 * y) ^ m * 1 := by ring
                      _ ≤ _ :=
                        mul_le_mul_of_nonneg_left (show 1 ≤ Real.exp (3 * y) by
                            have hy3 : 0 ≤ 3 * y := by positivity
                            calc
                              1 ≤ 1 + 3 * y := by linarith
                              _ ≤ Real.exp (3 * y) := by simpa [add_comm] using Real.add_one_le_exp (3 * y)) (by positivity)) hk
            _ = C := by
                grind [exp_nat_pow_eq]
        have hsum1 :
            ∑ k ∈ Finset.range (H + 1), elementarySymmetric f U k ≤
              (H + 1) * C := by
          calc
            _ ≤ ∑ k ∈ Finset.range (H + 1), C :=
              Finset.sum_le_sum fun k hk => by
                grind
            _ = _ := by simp
        have hsum2 :
            ∑ k ∈ Finset.range (H + 2), elementarySymmetric f U k ≤
              (H + 2) * C := by
          calc
            _ ≤ ∑ k ∈ Finset.range (H + 2), C :=
              Finset.sum_le_sum fun k hk => by
                grind
            _ = _ := by simp
        calc
          _ ≤ (H + 1 : ℝ) * C + (H + 2 : ℝ) * C := by
            linarith
          _ = ((H + 1 : ℝ) + (H + 2 : ℝ)) * C := by ring
          _ ≤ _ := by
            have hC0 : 0 ≤ C := by positivity
            linarith
    have hSym0 : 0 ≤
        ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
          ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k := by
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro k hk
        exact elementarySymmetric_nonneg (fun p : P.GroupPrime => (p.val : ℝ)) U k
          (fun p hp => by positivity)
      · apply Finset.sum_nonneg
        intro k hk
        exact elementarySymmetric_nonneg (fun p : P.GroupPrime => (p.val : ℝ)) U k
          (fun p hp => by positivity)
    have hHfactor : 2 * ((H + 2 : ℕ) : ℝ) ≤ Real.exp (2 * y) := by
      calc
        2 * ((H + 2 : ℕ) : ℝ) ≤ 2 * Real.exp y :=
          mul_le_mul_of_nonneg_left hHplus2exp (by norm_num)
        _ ≤ Real.exp y * Real.exp y :=
          mul_le_mul_of_nonneg_right hExpY2 (Real.exp_pos _).le
        _ = Real.exp (2 * y) := by rw [← Real.exp_add]; congr 1; ring
    have hSymExp :
        ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
          ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k ≤
        Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
      calc
        _ ≤ 2 * ((H + 2 : ℕ) : ℝ) *
            Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) := by
              simpa [Nat.cast_add] using hSym
        _ ≤ Real.exp (2 * y) *
            Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) :=
              mul_le_mul_of_nonneg_right hHfactor (Real.exp_pos _).le
        _ = Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
              rw [← Real.exp_add]
              congr 1; ring
    have hXtwo : 2 ≤ X := le_trans hxPow hXlo
    have hInvLen := show ((dyad X).card : ℝ)⁻¹ ≤ 2 * Real.exp (-gamma * L x) by
        have hlen := dyad_card_real_lower_of_two_le hXtwo
        have hxpow : x ^ gamma = Real.exp (gamma * L x) :=
          by simpa [L, mul_comm] using Real.rpow_def_of_pos hxpos gamma
        have hbase : Real.exp (gamma * L x) / 2 ≤ (dyad X).card := by
          linarith
        calc
          _ ≤ (Real.exp (gamma * L x) / 2)⁻¹ := by
            gcongr
          _ = 2 * Real.exp (-gamma * L x) := by
            calc
              _ = 2 / Real.exp (gamma * L x) := by
                simp
              _ = 2 * Real.exp (-gamma * L x) := by
                rw [div_eq_mul_inv, ← Real.exp_neg]
                ring_nf
    have hM0 : 0 ≤ ((dyad X).card : ℝ)⁻¹ := by positivity
    have hQM : Q * ((dyad X).card : ℝ)⁻¹ ≤
        Real.exp ((Kactive : ℝ) * y) *
          (2 * Real.exp (-gamma * L x)) := by
      calc
        Q * ((dyad X).card : ℝ)⁻¹ ≤
            Real.exp ((Kactive : ℝ) * y) * ((dyad X).card : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hQ hM0
        _ ≤ Real.exp ((Kactive : ℝ) * y) * (2 * Real.exp (-gamma * L x)) :=
          mul_le_mul_of_nonneg_left hInvLen (Real.exp_pos _).le
    let Dval : ℝ := ((Kactive : ℝ) + 3 * ((H + 1 : ℕ) : ℝ) + 3) * y
    have hCRTscaled :
        Q * (((dyad X).card : ℝ)⁻¹ *
          (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
            ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k)) ≤
          Real.exp (-gamma * L x + Dval) := by
      calc
        _ = Q * ((dyad X).card : ℝ)⁻¹ *
            (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k) := by ring
        _ ≤ Real.exp ((Kactive : ℝ) * y) *
            (2 * Real.exp (-gamma * L x)) *
            (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
              ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k) :=
            mul_le_mul_of_nonneg_right hQM hSym0
        _ ≤ Real.exp ((Kactive : ℝ) * y) *
            (2 * Real.exp (-gamma * L x)) *
            Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) :=
            mul_le_mul_of_nonneg_left hSymExp (by positivity)
        _ ≤ Real.exp ((Kactive : ℝ) * y) *
            (Real.exp y * Real.exp (-gamma * L x)) *
            Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hExpY2 (Real.exp_pos _).le)
                (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (-gamma * L x + Dval) := by
            calc
              _ = Real.exp ((Kactive : ℝ) * y) * Real.exp y *
                  (Real.exp (-gamma * L x) *
                    Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y)) := by ring
              _ = Real.exp ((Kactive : ℝ) * y + y) *
                  Real.exp (-gamma * L x + (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y)) := by
                    rw [← Real.exp_add, ← Real.exp_add]
              _ = Real.exp (-gamma * L x + Dval) := by
                    rw [← Real.exp_add]
                    congr 1
                    dsimp [Dval]
                    push_cast
                    ring
    have hDcoef : (Kactive : ℝ) + 3 * ((H + 1 : ℕ) : ℝ) + 3 ≤
        cCRT * L x ^ ((52 : ℝ) / 100) * T x := by
      have hbase : 1 ≤ L x ^ ((52 : ℝ) / 100) * T x := hTtwo
      calc
        _ ≤ cActive * L x ^ ((52 : ℝ) / 100) * T x +
            3 * ((10 * Ktr + 3) * L x ^ ((52 : ℝ) / 100) * T x) + 3 := by
              nlinarith only [hKactiveCast, hHdegreeLinear]
        _ ≤ cCRT * L x ^ ((52 : ℝ) / 100) * T x := by
              dsimp [cCRT]
              nlinarith only [hbase]
    have hDpow : L x ^ ((52 : ℝ) / 100) * L x ^ F.d / L x =
        (L x ^ delta)⁻¹ := by
      simpa [delta] using
        L_rpow_052_mul_rpow_div_eq_inv (x := x) (d := F.d) hL
    have hDupper : Dval / L x ≤ cCRT * (T x / L x ^ delta) := by
      calc
        Dval / L x ≤
            cCRT * L x ^ ((52 : ℝ) / 100) * T x * y / L x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDcoef hY0) (by linarith)
        _ = cCRT * (T x / L x ^ delta) := by
            rw [show y = L x ^ F.d by rfl]
            calc
              _ = cCRT * T x *
                  (L x ^ ((52 : ℝ) / 100) * L x ^ F.d / L x) := by ring
              _ = cCRT * (T x / L x ^ delta) := by rw [hDpow]; ring
    have hDsmall : Dval / L x < gamma / 4 := by
      calc
        Dval / L x ≤ cCRT * (T x / L x ^ delta) := hDupper
        _ < cCRT * (gamma / (4 * cCRT)) :=
          mul_lt_mul_of_pos_left hCRTsmall hcCRT
        _ = gamma / 4 := by field_simp [hcCRT.ne']
    have hDle : Dval ≤ gamma / 4 * L x := by
      have h := (div_lt_iff₀ (by linarith : 0 < L x)).mp hDsmall
      exact le_of_lt h
    have hscaleUpper : NT ≤ 5 * L x ^ ((52 : ℝ) / 100) * T x := hNTplus2
    have hScaleCoef : A * NT + 2 * lambdaTot + 4 ≤ cScale *
        L x ^ ((52 : ℝ) / 100) * T x := by
      have hbase : 1 ≤ L x ^ ((52 : ℝ) / 100) * T x := hTtwo
      dsimp [lambdaTot, cLambda, cScale]
      calc
        _ ≤ 5 * (A + 2 * (4 * F.C₀ * F.vMax)) *
            L x ^ ((52 : ℝ) / 100) * T x + 4 := by
              have h := mul_le_mul_of_nonneg_left hscaleUpper
                (by positivity : 0 ≤ A + 2 * (4 * F.C₀ * F.vMax))
              nlinarith only [h]
        _ ≤ (5 * (A + 2 * (4 * F.C₀ * F.vMax)) + 4) *
            L x ^ ((52 : ℝ) / 100) * T x := by nlinarith only [hbase]
    have hpowRatio : L x ^ ((52 : ℝ) / 100) * T x / L x =
        T x / L x ^ ((48 : ℝ) / 100) := by
      have hpow := L_rpow_052_mul_rpow_div_eq_inv (x := x) (d := 0) hL
      have hpow' : L x ^ ((52 : ℝ) / 100) / L x =
          (L x ^ ((48 : ℝ) / 100))⁻¹ := by simpa using hpow
      calc
        L x ^ ((52 : ℝ) / 100) * T x / L x =
            T x * (L x ^ ((52 : ℝ) / 100) / L x) := by ring
        _ = T x * (L x ^ ((48 : ℝ) / 100))⁻¹ := by rw [hpow']
        _ = T x / L x ^ ((48 : ℝ) / 100) := by ring
    have hScaleOver : (A * NT + 2 * lambdaTot + 4) / L x ≤
        cScale * (T x / L x ^ ((48 : ℝ) / 100)) := by
      calc
        _ ≤ cScale * L x ^ ((52 : ℝ) / 100) * T x / L x :=
          div_le_div_of_nonneg_right hScaleCoef (by positivity)
        _ = cScale * (L x ^ ((52 : ℝ) / 100) * T x / L x) := by ring
        _ = _ := by rw [hpowRatio]
    have hScaleSmall : (A * NT + 2 * lambdaTot + 4) / L x < gamma / 4 := by
      calc
        _ ≤ cScale * (T x / L x ^ ((48 : ℝ) / 100)) := hScaleOver
        _ < cScale * (gamma / (4 * cScale)) :=
          mul_lt_mul_of_pos_left hScalesmall hcScale
        _ = gamma / 4 := by field_simp [hcScale.ne']
    have hScaleLe : A * NT + 2 * lambdaTot + 4 ≤ gamma / 4 * L x := by
      have h := (div_lt_iff₀ (by linarith : 0 < L x)).mp hScaleSmall
      exact le_of_lt h
    have hCRTtarget : -gamma * L x + Dval ≤ -A * NT - 2 * lambdaTot - 4 := by
      have hγL0 : 0 ≤ gamma * L x := mul_nonneg hgamma.le (by linarith [hL])
      nlinarith only [hDle, hScaleLe, hγL0]
    have hCRTexp : Real.exp (-gamma * L x + Dval) ≤
        Real.exp (-A * NT - 2 * lambdaTot - 4) :=
      Real.exp_le_exp.mpr hCRTtarget

    let sumLow : ℝ :=
      ∑ k ∈ Finset.range (H + 1),
        elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k
    let sumHigh : ℝ :=
      ∑ k ∈ Finset.range (H + 2),
        elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k
    let errCRT : ℝ := ((dyad X).card : ℝ)⁻¹ * sumLow +
      ((dyad X).card : ℝ)⁻¹ * sumHigh
    let tail : ℝ := lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)
    let missProd : ℝ := ∏ p ∈ U, (1 - residueMissMean n q h p)
    have hprodBase := inactiveMissProduct_lower n q h active hmu0 hmuHalf
    have hprod : Real.exp (-2 * lambdaTot) ≤ missProd := by
      calc
        Real.exp (-2 * lambdaTot) ≤
            Real.exp (-2 * ∑ p ∈ U, residueMissMean n q h p) := by
              apply Real.exp_le_exp.mpr
              nlinarith only [hmuSum]
        _ ≤ missProd := by simpa [missProd] using hprodBase
    have hCRT : Q * errCRT ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := by
      calc
        Q * errCRT = Q * (((dyad X).card : ℝ)⁻¹ * (sumLow + sumHigh)) := by
          dsimp [errCRT]
          ring
        _ ≤ Real.exp (-gamma * L x + Dval) := by
          simpa [sumLow, sumHigh] using hCRTscaled
        _ ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := hCRTexp
    have hTail : tail ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := by
      simpa [tail] using htailExp
    have hbudget := show errCRT + Q⁻¹ * tail ≤ Real.exp (-A * NT) * (Q⁻¹ * missProd) by
        let t : ℝ := -A * NT - 2 * lambdaTot
        have hsum : Real.exp (t - 4) + Real.exp (t - 4) ≤ Real.exp t := by
          have hmul : Real.exp (t - 4) = Real.exp t * Real.exp (-4) := by
            rw [show t - 4 = t + -4 by ring, Real.exp_add]
          calc
            _ =
                Real.exp t * (2 * Real.exp (-4)) := by grind
            _ ≤ _ := mul_le_mul_of_nonneg_left (show 2 * Real.exp (-4) ≤ 1 by
                rw [Real.exp_neg]
                exact (div_le_one (Real.exp_pos (4 : ℝ))).2 (by
                    calc
                      2 ≤ 1 + 4 := by norm_num
                      _ ≤ Real.exp 4 := by simpa [add_comm] using Real.add_one_le_exp 4)) (Real.exp_pos _).le
            _ = Real.exp t := by ring
        calc
          _ = Q⁻¹ * (Q * errCRT + tail) := by
            grind
          _ ≤ _ :=
            mul_le_mul_of_nonneg_left (show Q * errCRT + tail ≤ Real.exp (-A * NT - 2 * lambdaTot) by linarith) (inv_nonneg.mpr hQpos.le)
          _ = Real.exp (-A * NT) * (Q⁻¹ * Real.exp (-2 * lambdaTot)) := by
            rw [show -A * NT - 2 * lambdaTot = -A * NT + -2 * lambdaTot by ring,
              Real.exp_add]
            ring
          _ ≤ _ := by
            gcongr
    have herrorBudget :
        ((dyad X).card : ℝ)⁻¹ * sumLow +
          ((dyad X).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * tail ≤
        Real.exp (-A * NT) * Q⁻¹ * missProd := by
      calc
        _ = errCRT + Q⁻¹ * tail := by dsimp [errCRT]
        _ ≤ Real.exp (-A * NT) * (Q⁻¹ * missProd) := hbudget
        _ = Real.exp (-A * NT) * Q⁻¹ * missProd := by ring
    have hXceiltwo : X ≤ 2 * X := by linarith [hXlo]
    let lo : ℤ := ⌈X⌉
    let hi : ℤ := ⌈2 * X⌉
    have hlohi : lo ≤ hi := by
      dsimp [lo, hi]
      exact Int.ceil_le_ceil hXceiltwo
    have hcardDyad : 0 < (dyad X).card := by
      have hcardReal : (0 : ℝ) < ((dyad X).card : ℝ) := by
        have hcardLower := dyad_card_real_lower_of_two_le hXtwo
        linarith [hcardLower]
      exact_mod_cast hcardReal
    have hcard : 0 < (Finset.Ico lo hi).card := by
      simpa [lo, hi, dyad] using hcardDyad
    have hExpAssoc : Real.exp (-A * NT) = Real.exp (-A * (N x : ℝ) * T x) := by
      congr 1
      dsimp [NT, n]
      ring
    have heps : 0 ≤ Real.exp (-A * NT) := (Real.exp_pos _).le
    have hbudgetFinal :
        ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumLow +
          ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * tail ≤
        Real.exp (-A * NT) * Q⁻¹ * missProd := by
      simpa [lo, hi, dyad] using herrorBudget
    have hepsTarget : 0 ≤ Real.exp (-A * (N x : ℝ) * T x) := (Real.exp_pos _).le
    have hbudgetTarget :
        ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumLow +
          ((Finset.Ico lo hi).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * tail ≤
        Real.exp (-A * (N x : ℝ) * T x) * Q⁻¹ * missProd := by
      rw [← hExpAssoc]
      simpa [lo, hi, dyad] using herrorBudget
    exact uniform_residue_replacement_of_error_budget
      (P := P) n q h hq active hmu lambdaTot hLambda0 hmuSum
      lo hi hlohi hcard H hHeven (Real.exp (-A * (N x : ℝ) * T x))
      hbudgetTarget
