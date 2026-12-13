module

public import Erdos821.Blueprint.Graph
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.ZMod.QuotientRing

@[expose] public section

noncomputable section
open scoped BigOperators
open Filter
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Core

private lemma factorial_tail_small {lambdaTot : ℝ} (hlambda : 0 ≤ lambdaTot) (n : ℕ) (hn : 0 < n)
    (hratio : Real.exp 1 * lambdaTot / (n : ℝ) ≤ 1 / 2) :
    lambdaTot ^ n / (n.factorial : ℝ) ≤ Real.exp (-(n : ℝ) * Real.log 2) := by
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith
  have hseq : 1 ≤ Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hlog := Stirling.log_stirlingSeq_bounded_by_constant m
    have h0 : 0 ≤ Real.log (Stirling.stirlingSeq (m + 1)) := by linarith
    simpa [Real.exp_log (Stirling.stirlingSeq'_pos m)] using Real.exp_le_exp.mpr h0
  unfold Stirling.stirlingSeq at hseq
  have hncast : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfac : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    have h1 := (le_div_iff₀ hden).mp hseq
    have hroot : 1 ≤ Real.sqrt (2 * (n : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
    exact (le_mul_of_one_le_left (by positivity) hroot).trans (by simpa using h1)
  have hnc : (n : ℝ) ≠ 0 := by positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  calc lambdaTot ^ n / (n.factorial : ℝ)
      ≤ lambdaTot ^ n / ((n : ℝ) / Real.exp 1) ^ n := div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = (Real.exp 1 * lambdaTot / (n : ℝ)) ^ n := by rw [div_pow, div_pow, mul_pow]; field_simp [hnc, he]
    _ ≤ (1 / 2 : ℝ) ^ n := by gcongr
    _ = Real.exp (-(n : ℝ) * Real.log 2) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_nat_mul]; congr 1; ring

private lemma groupPrime_prime {P : PrimeGroups} (p : P.GroupPrime) : Nat.Prime p.val := by
  rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hpg⟩
  exact P.prime g p.val hpg

private lemma groupPrime_bounds {F : FixedData} {P : PrimeGroups} {x : ℝ}
    (hP : P.Admissible F x) (hL : 1 ≤ L x) (p : P.GroupPrime) :
    Real.exp ((L x) ^ F.a) ≤ (p.val : ℝ) ∧ (p.val : ℝ) ≤ Real.exp ((L x) ^ F.d) := by
  rcases Finset.mem_biUnion.mp p.property with ⟨g, _, hpg⟩
  have hp := hP.2.2.2.2.2 g p.val hpg
  cases hb : P.big g <;> simp [hb] at hp
  · exact ⟨hp.1, hp.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (F.bc.trans F.cd).le))⟩
  · exact ⟨(Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL (F.ab.trans F.bc).le)).trans hp.1, hp.2⟩

private lemma group_count_le {F : FixedData} {P : PrimeGroups} {x : ℝ} (hP : P.Admissible F x) :
    (P.count : ℝ) ≤ 2 * F.C₀ * T x := by
  have hc : P.smallGroups.card + P.bigGroups.card = P.count := by
    simpa [PrimeGroups.smallGroups, PrimeGroups.bigGroups] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P.Group)) (p := fun g => P.big g = false)
  have hR : (P.smallGroups.card : ℝ) + (P.bigGroups.card : ℝ) = P.count := by exact_mod_cast hc
  linarith [hP.2.1, hP.2.2.2.1]

private lemma allPrimes_sum_le_exp_bound {F : FixedData} {P : PrimeGroups} {x : ℝ}
    (hP : P.Admissible F x) (hL : 1 ≤ L x) :
    (∑ p ∈ P.allPrimes, (p : ℝ)) ≤ 3 * (P.count : ℝ) * Real.exp (2 * (L x) ^ F.d) := by
  let M : ℝ := Real.exp ((L x) ^ F.d)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hM2 : M * M = Real.exp (2 * (L x) ^ F.d) := by simp [M, ← Real.exp_add, two_mul]
  have hsum : (∑ p ∈ P.allPrimes, (p : ℝ)) = ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ) := by
    simpa [PrimeGroups.allPrimes] using Finset.sum_biUnion (fun g _ k _ hne => P.disjoint g k hne) (f := fun p : ℕ => (p : ℝ))
  rw [hsum]
  refine (Finset.sum_le_sum (g := fun _ : P.Group => 3 * Real.exp (2 * (L x) ^ F.d)) fun g _ => ?_).trans_eq (by simp; ring)
  have hsub : P.primes g ⊆ Finset.Iic (Nat.ceil M) := fun p hp => Finset.mem_Iic.mpr (by
    exact_mod_cast (groupPrime_bounds hP hL ⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩⟩).2.trans (Nat.le_ceil M))
  have hcard : ((P.primes g).card : ℝ) ≤ M + 2 := by
    have h1 : (P.primes g).card ≤ Nat.ceil M + 1 := (Finset.card_le_card hsub).trans (by simp)
    have h2 : (Nat.ceil M : ℝ) < M + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1R : ((P.primes g).card : ℝ) ≤ (Nat.ceil M : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hle : (∑ p ∈ P.primes g, (p : ℝ)) ≤ (P.primes g).card * M :=
    (Finset.sum_le_sum fun p hp =>
      (groupPrime_bounds hP hL ⟨p, Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hp⟩⟩).2).trans_eq (by simp [M, mul_comm])
  exact hle.trans (by nlinarith [hM1, hcard, hM2])

private lemma eventually_const_mul_L_rpow_le_exp_L_rpow (c s d : ℝ) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, c * (L x) ^ s ≤ Real.exp ((L x) ^ d) := by
  have hpow : Tendsto (fun x : ℝ => (L x) ^ d) atTop atTop := (tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop
  have hdec := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / d) 1 one_pos).comp hpow
  have hsmall := (tendsto_const_nhds (x := c) |>.mul hdec).eventually (Iio_mem_nhds (by simp : c * 0 < 1))
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx hLx
  have hpeq : ((L x) ^ d) ^ (s / d) = (L x) ^ s := by
    dsimp [L]; rw [← Real.rpow_mul hLx.le, mul_div_cancel₀ _ hd.ne']
  have h1 : c * (L x) ^ s / Real.exp ((L x) ^ d) < 1 := by
    rw [div_eq_mul_inv, ← Real.exp_neg]; simpa [hpeq, mul_assoc] using hx
  exact ((div_lt_one (Real.exp_pos _)).mp h1).le

private lemma interval_crt_groupPrime_average_error {P : PrimeGroups} (s : Finset P.GroupPrime)
    (r : (i : {p // p ∈ s}) → Fin i.val.val) (a b : ℤ) (hab : a ≤ b) (hcard : 0 < (Finset.Ico a b).card) :
    abs (((Finset.Ico a b).card : ℝ)⁻¹ *
        ({z ∈ Finset.Ico a b | ∀ i : {p // p ∈ s}, (i.val.val : ℤ) ∣ z - (r i).val}.card : ℝ) -
      (∏ i : {p // p ∈ s}, (i.val.val : ℝ))⁻¹) ≤ ((Finset.Ico a b).card : ℝ)⁻¹ := by
  let Q : ℕ := ∏ i : {p // p ∈ s}, i.val.val
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (groupPrime_prime i.val).pos
  have : NeZero (∏ i : {p // p ∈ s}, i.val.val) := ⟨hQ.ne'⟩
  have hc : Pairwise (Function.onFun Nat.Coprime (fun i : {p // p ∈ s} => i.val.val)) := fun i j hij =>
    (Nat.coprime_primes (groupPrime_prime i.val) (groupPrime_prime j.val)).2 fun hval => hij (Subtype.ext (Subtype.ext hval))
  let e := ZMod.prodEquivPi (fun i : {p // p ∈ s} => i.val.val) hc
  let y : (i : {p // p ∈ s}) → ZMod i.val.val := fun i => ((r i).val : ZMod i.val.val)
  let v : ℤ := (e.symm y).val
  have hv : (v : ZMod Q) = e.symm y := by dsimp [v]; exact_mod_cast ZMod.natCast_zmod_val (e.symm y)
  have hfilt : {z ∈ Finset.Ico a b | ∀ i : {p // p ∈ s}, (i.val.val : ℤ) ∣ z - (r i).val} =
      {z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]} := by
    ext z; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    rw [← ZMod.intCast_eq_intCast_iff, hv, show ((z : ZMod Q) = e.symm y) ↔ e (z : ZMod Q) = y by
      exact ⟨fun h => by rw [h, e.apply_symm_apply], fun h => e.injective (h.trans (e.apply_symm_apply y).symm)⟩]
    constructor
    · intro hd; funext i
      rw [congrFun (map_intCast e z) i]
      exact_mod_cast ((ZMod.intCast_eq_intCast_iff_dvd_sub ((r i).val : ℤ) z i.val.val).mpr (hd i)).symm
    · intro he i
      have hi := congrFun he i; rw [congrFun (map_intCast e z) i] at hi
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub ((r i).val : ℤ) z i.val.val).mp (by exact_mod_cast hi.symm)
  have hcnt : abs (({z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]}.card : ℝ) - (Finset.Ico a b).card / (Q : ℝ)) ≤ 1 := by
    let ya : ℚ := ((a - v : ℤ) : ℚ) / Q
    let yb : ℚ := ((b - v : ℤ) : ℚ) / Q
    have hQpos : (0 : ℤ) < Q := by exact_mod_cast hQ
    have hceil : ⌈ya⌉ ≤ ⌈yb⌉ := Int.ceil_le_ceil (div_le_div_of_nonneg_right (by exact_mod_cast sub_le_sub_right hab v) (by exact_mod_cast hQpos.le))
    have hc1 : ({z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]}.card : ℤ) = ⌈yb⌉ - ⌈ya⌉ := by
      rw [Int.Ico_filter_modEq_card a b hQpos v]; simpa [ya, yb] using max_eq_left (sub_nonneg.mpr hceil)
    have hc2 : ((Finset.Ico a b).card : ℝ) = (b : ℝ) - a := by exact_mod_cast Int.card_Ico_of_le a b hab
    have hya1 : (ya : ℝ) ≤ (⌈ya⌉ : ℝ) := by exact_mod_cast Int.le_ceil ya
    have hyb1 : (yb : ℝ) ≤ (⌈yb⌉ : ℝ) := by exact_mod_cast Int.le_ceil yb
    have hya2 : (⌈ya⌉ : ℝ) < ya + 1 := by exact_mod_cast Int.ceil_lt_add_one ya
    have hyb2 : (⌈yb⌉ : ℝ) < yb + 1 := by exact_mod_cast Int.ceil_lt_add_one yb
    have hratio : (Finset.Ico a b).card / (Q : ℝ) = (yb : ℝ) - ya := by rw [hc2]; dsimp [ya, yb]; push_cast; ring
    rw [show ({z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]}.card : ℝ) = (⌈yb⌉ : ℝ) - ⌈ya⌉ by exact_mod_cast hc1,
      hratio, abs_le]; constructor <;> linarith
  have hM : (0 : ℝ) < (Finset.Ico a b).card := by exact_mod_cast hcard
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQR' : (Q : ℝ) = ∏ i : {p // p ∈ s}, (i.val.val : ℝ) := by simp [Q]
  rw [hfilt, ← hQR', show ((Finset.Ico a b).card : ℝ)⁻¹ * ({z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]}.card : ℝ) - (Q : ℝ)⁻¹ =
    ((Finset.Ico a b).card : ℝ)⁻¹ * (({z ∈ Finset.Ico a b | z ≡ v [ZMOD (Q : ℤ)]}.card : ℝ) - (Finset.Ico a b).card / (Q : ℝ)) by
    field_simp [hM.ne', hQR.ne'], abs_mul, abs_of_nonneg (inv_nonneg.mpr hM.le)]
  exact (mul_le_mul_of_nonneg_left hcnt (inv_nonneg.mpr hM.le)).trans_eq (mul_one _)

/-! ### Elementary symmetric polynomials and Bonferroni bounds -/

private def elementarySymmetric {ι : Type*} (x : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

private def inclusionTruncation {ι : Type*} (x : ι → ℝ) (s : Finset ι) (h : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (h + 1), (-1 : ℝ) ^ k * elementarySymmetric x s k

private lemma elementarySymmetric_insert {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι)
    (a : ι) (ha : a ∉ s) (k : ℕ) :
    elementarySymmetric x (insert a s) (k + 1) =
      elementarySymmetric x s (k + 1) + x a * elementarySymmetric x s k := by
  rw [elementarySymmetric, Finset.powersetCard_succ_insert ha k, Finset.sum_union
    (Finset.disjoint_left.mpr fun t ht ht' => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'; exact ha ((Finset.mem_powersetCard.mp ht).1 (by simp)))]
  rw [Finset.sum_image (fun t ht u hu htu => Finset.ext fun z => by
    by_cases hza : z = a
    · subst z; simp [Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 ha, Finset.notMem_mono (Finset.mem_powersetCard.mp hu).1 ha]
    · simpa [hza] using eq_iff_iff.mp (congrArg (fun w : Finset ι => z ∈ w) htu))]
  simp only [elementarySymmetric, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun t ht => Finset.prod_insert (Finset.notMem_mono (Finset.mem_powersetCard.mp ht).1 ha)

private lemma inclusionTruncation_insert {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (s : Finset ι)
    (a : ι) (ha : a ∉ s) (h : ℕ) :
    inclusionTruncation x (insert a s) (h + 1) =
      inclusionTruncation x s (h + 1) - x a * inclusionTruncation x s h := by
  induction h with
  | zero =>
    simp only [inclusionTruncation, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      pow_zero, pow_one, one_mul, neg_mul]
    rw [elementarySymmetric_insert x s a ha 0]
    simp [elementarySymmetric]; ring
  | succ h ih =>
    simp only [inclusionTruncation, Finset.sum_range_succ] at ih ⊢
    rw [elementarySymmetric_insert x s a ha (h + 1), pow_succ (-1 : ℝ) (h + 1)]; linarith

private lemma inclusionTruncation_bonferroni {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) → ∀ h : ℕ,
      (h % 2 = 0 → ∏ i ∈ s, (1 - x i) ≤ inclusionTruncation x s h) ∧
      (h % 2 = 1 → inclusionTruncation x s h ≤ ∏ i ∈ s, (1 - x i)) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    have hempty : ∀ k, elementarySymmetric x ∅ k = if k = 0 then 1 else 0 := fun k => by
      cases k with
      | zero => simp [elementarySymmetric]
      | succ k => simp [elementarySymmetric, Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < k + 1)]
    constructor <;> (intro _; simp [inclusionTruncation, hempty])
  | @insert a s ha ih =>
    intro hx h
    have hxs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self a s)
    constructor
    · intro heven
      cases h with
      | zero =>
        simp only [inclusionTruncation, zero_add, Finset.sum_range_one, pow_zero, one_mul, elementarySymmetric,
          Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
        exact Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hx i hi).2) (fun i hi => by linarith [(hx i hi).1])
      | succ k =>
        rw [inclusionTruncation_insert x s a ha k, Finset.prod_insert ha]
        nlinarith [(ih hxs (k + 1)).1 heven, (ih hxs k).2 (by omega), hxa.1]
    · intro hodd
      cases h with
      | zero => simp at hodd
      | succ k =>
        rw [inclusionTruncation_insert x s a ha k, Finset.prod_insert ha]
        nlinarith [(ih hxs k).1 (by omega), (ih hxs (k + 1)).2 hodd, hxa.1]

private lemma elementarySymmetric_bound {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    ∀ s : Finset ι, (∀ i ∈ s, 0 ≤ x i) → ∀ k : ℕ,
      elementarySymmetric x s k ≤ (∑ i ∈ s, x i) ^ k / (k.factorial : ℝ) := by
  have hpow : ∀ (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ),
      u ^ (n + 1) + (n + 1 : ℝ) * v * u ^ n ≤ (u + v) ^ (n + 1) := fun u v hu hv n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := mul_le_mul_of_nonneg_right ih (add_nonneg hu hv)
      have hnn : 0 ≤ (n + 1 : ℝ) * v ^ 2 * u ^ n := by positivity
      rw [pow_succ (u + v) (n + 1), pow_succ u (n + 1)]; rw [pow_succ u n] at hm ⊢; push_cast; nlinarith [hm, hnn]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ k; cases k with
    | zero => simp [elementarySymmetric]
    | succ k => simp [elementarySymmetric, Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ι).card < k + 1)]
  | @insert a s ha ih =>
    intro hx k
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self a s)
    cases k with
    | zero => simp [elementarySymmetric]
    | succ k =>
      rw [elementarySymmetric_insert x s a ha k, Finset.sum_insert ha]
      refine (add_le_add (ih hxs (k + 1)) (mul_le_mul_of_nonneg_left (ih hxs k) hxa)).trans ?_
      have hf : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by simp [Nat.factorial_succ]
      rw [show x a * ((∑ i ∈ s, x i) ^ k / (k.factorial : ℝ)) = ((k + 1 : ℝ) * x a * (∑ i ∈ s, x i) ^ k) / ((k + 1).factorial : ℝ) by
        rw [hf]; field_simp, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simpa [add_comm] using hpow (∑ i ∈ s, x i) (x a) (Finset.sum_nonneg hxs) hxa k

private lemma elementarySymmetric_two_range_sum_bound {P : PrimeGroups}
    (U : Finset P.GroupPrime) (y : ℝ) (hy : 0 ≤ y) (H : ℕ)
    (hsigma : (∑ p ∈ U, (p.val : ℝ)) ≤ Real.exp (3 * y)) :
    (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) +
      ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k ≤
      2 * (H + 2 : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) := by
  let C : ℝ := Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y))
  have hE1 : 1 ≤ Real.exp (3 * y) := Real.one_le_exp (by positivity)
  have hper (k : ℕ) (hk : k ≤ H + 1) : elementarySymmetric (fun p => (p.val : ℝ)) U k ≤ C :=
    (elementarySymmetric_bound _ U (fun _ _ => by positivity) k).trans
      ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
        ((pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsigma k).trans
          ((pow_le_pow_right₀ hE1 hk).trans_eq (Real.exp_nat_mul _ _).symm)))
  have h1 : (∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k) ≤ (H + 1 : ℝ) * C :=
    (Finset.sum_le_sum fun k hk => hper k (by have := Finset.mem_range.mp hk; omega)).trans_eq (by simp)
  have h2 : (∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k) ≤ (H + 2 : ℝ) * C :=
    (Finset.sum_le_sum fun k hk => hper k (by have := Finset.mem_range.mp hk; omega)).trans_eq (by simp)
  have hC0 : 0 ≤ C := by positivity
  nlinarith

/-! ### Path factorizations and miss-event expansion -/

private def integerPrimePathFactor (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : ℕ) (z : ℤ) : ℝ :=
  ∏ i : Fin (n + 1), if p ∈ active i then (if (p : ℤ) ∣ z + h i then 1 else 0)
    else if (p : ℤ) ∣ z + h i then q i else 1

private def residuePrimePathFactor {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (r : Fin p.val) : ℝ :=
  ∏ i : Fin (n + 1), if p.val ∈ active i then (if (p.val : ℤ) ∣ (r.val : ℤ) + h i then 1 else 0)
    else if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1

private def activeGroupPrimes {P : PrimeGroups} (n : ℕ) (active : Fin (n + 1) → Finset ℕ) : Finset P.GroupPrime :=
  Finset.univ.filter fun p => ∃ i, p.val ∈ active i

private def inactiveGroupPrimes {P : PrimeGroups} (n : ℕ) (active : Fin (n + 1) → Finset ℕ) : Finset P.GroupPrime :=
  Finset.univ.filter fun p => ¬ ∃ i, p.val ∈ active i

private def activeAllowedResidues {P : PrimeGroups} (n : ℕ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) : Finset (Fin p.val) :=
  Finset.univ.filter fun r => ∀ i, p.val ∈ active i → (p.val : ℤ) ∣ (r.val : ℤ) + h i

private def residuePathDamping {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ)
    (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (r : Fin p.val) : ℝ :=
  ∏ i : Fin (n + 1), if p.val ∈ active i then 1 else if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1

private def residueMissCoefficient {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (p : P.GroupPrime) (r : Fin p.val) : ℝ :=
  1 - ∏ i : Fin (n + 1), if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1

private def residueMissMean {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (p : P.GroupPrime) : ℝ :=
  (p.val : ℝ)⁻¹ * ∑ r : Fin p.val, residueMissCoefficient n q h p r

private def integerMissValue {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (p : P.GroupPrime) (z : ℤ) : ℝ :=
  ∑ r : Fin p.val, if (p.val : ℤ) ∣ z - (r.val : ℤ) then residueMissCoefficient n q h p r else 0

private def activeModulusReal {P : PrimeGroups} (n : ℕ) (active : Fin (n + 1) → Finset ℕ) : ℝ :=
  ∏ p ∈ activeGroupPrimes (P := P) n active, (p.val : ℝ)

private lemma card_fin_residue_div_le_one (p : ℕ) (hp : 0 < p) (d : ℤ) :
    (Finset.univ.filter fun r : Fin p => (p : ℤ) ∣ (r.val : ℤ) + d).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r hr s hs => Fin.ext ?_
  have hdvd : (p : ℤ) ∣ (r.val : ℤ) - (s.val : ℤ) := by
    convert dvd_sub (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2 using 1; ring
  obtain ⟨k, hk⟩ := hdvd
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hrlt : (r.val : ℤ) < p := by exact_mod_cast r.isLt
  have hslt : (s.val : ℤ) < p := by exact_mod_cast s.isLt
  have hk0 : k = 0 := by nlinarith
  have : (r.val : ℤ) = s.val := by linarith [show (r.val : ℤ) - s.val = 0 by rw [hk, hk0, mul_zero]]
  exact_mod_cast this

private lemma exists_unique_fin_mod (p : ℕ) (hp : 0 < p) (z : ℤ) :
    ∃ r₀ : Fin p, (p : ℤ) ∣ z - (r₀.val : ℤ) ∧ ∀ r : Fin p, (p : ℤ) ∣ z - (r.val : ℤ) → r = r₀ := by
  have : NeZero p := ⟨hp.ne'⟩
  let r₀ : Fin p := (ZMod.finEquiv p).symm (z : ZMod p)
  have hr₀val : r₀.val = (z : ZMod p).val := by cases p with | zero => omega | succ _ => rfl
  have hr₀ : (p : ℤ) ∣ z - (r₀.val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (r₀.val : ℤ) z p).mp (by exact_mod_cast (by rw [hr₀val]; exact ZMod.natCast_zmod_val _))
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  exact Finset.card_le_one.mp (card_fin_residue_div_le_one p hp (-z)) r
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert dvd_neg.mpr hr using 1; ring⟩)
    r₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert dvd_neg.mpr hr₀ using 1; ring⟩)

private lemma integerPrimePathFactor_modEq {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime)
    (z : ℤ) (r : Fin p.val) (hmod : (p.val : ℤ) ∣ z - (r.val : ℤ)) :
    integerPrimePathFactor n q h active p.val z = residuePrimePathFactor n q h active p r := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have hdiv : ((p.val : ℤ) ∣ z + h i) ↔ (p.val : ℤ) ∣ (r.val : ℤ) + h i :=
    ⟨fun hz => by convert dvd_sub hz hmod using 1; ring, fun hr => by convert dvd_add hmod hr using 1; ring⟩
  by_cases ha : p.val ∈ active i <;> simp [ha, hdiv]

private lemma residuePrimePathFactor_as_allowed_sum {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (active : Fin (n + 1) → Finset ℕ) (p : P.GroupPrime) (r : Fin p.val) :
    residuePrimePathFactor n q h active p r =
      ∑ r' ∈ activeAllowedResidues n h active p, if r = r' then residuePathDamping n q h active p r' else 0 := by
  by_cases hr : r ∈ activeAllowedResidues n h active p
  · rw [Finset.sum_eq_single r (fun _ _ hne => by simp [Ne.symm hne]) (by simp [hr])]
    simp only [↓reduceIte]
    exact Finset.prod_congr rfl fun i _ => by
      by_cases ha : p.val ∈ active i <;> simp [ha, (Finset.mem_filter.mp hr).2 i]
  · have hbad : ∃ i, p.val ∈ active i ∧ ¬ (p.val : ℤ) ∣ (r.val : ℤ) + h i := by
      by_contra hnone; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by_contra fun hd => hnone ⟨i, hi, hd⟩⟩)
    obtain ⟨i, hi, hdiv⟩ := hbad
    rw [Finset.sum_eq_zero fun r' hr' => ite_eq_right (fun he : r = r' => hr (he.symm ▸ hr'))]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hdiv])

private lemma prod_ite_zero_eq_indicator_mul_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (cond : ι → Prop) [DecidablePred cond] (w : ι → ℝ) :
    (∏ i ∈ s, if cond i then w i else 0) = (if ∀ i ∈ s, cond i then (1 : ℝ) else 0) * ∏ i ∈ s, w i := by
  by_cases hall : ∀ i ∈ s, cond i
  · rw [ite_eq_left hall, one_mul]; exact Finset.prod_congr rfl fun i hi => by simp [hall i hi]
  · rw [ite_eq_right hall, zero_mul]; push Not at hall
    obtain ⟨i, hi, hc⟩ := hall; exact Finset.prod_eq_zero hi (by simp [hc])

private lemma residueMissCoefficient_bounds {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (p : P.GroupPrime) (r : Fin p.val) :
    0 ≤ residueMissCoefficient n q h p r ∧ residueMissCoefficient n q h p r ≤ 1 := by
  have h0 : 0 ≤ ∏ i : Fin (n + 1), if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1 :=
    Finset.prod_nonneg fun i _ => by split_ifs; exact (hq i).1; exact zero_le_one
  have h1 : (∏ i : Fin (n + 1), if (p.val : ℤ) ∣ (r.val : ℤ) + h i then q i else 1) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by split_ifs; exact (hq i).1; exact zero_le_one)
      (fun i _ => by split_ifs; exact (hq i).2; exact le_rfl)
  exact ⟨sub_nonneg.mpr h1, by dsimp [residueMissCoefficient]; linarith⟩

private lemma residueMissMean_bounds {P : PrimeGroups} (n : ℕ) (q : Fin (n + 1) → ℝ)
    (h : Fin (n + 1) → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (p : P.GroupPrime) :
    0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ (n + 1 : ℝ) / (p.val : ℝ) := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast (groupPrime_prime p).pos
  have hone_sub : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ), (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) →
      1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1 - f i) := fun s f hf => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hp1 : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one₀ (fun i hi => (hfs i hi).1) (fun i hi => (hfs i hi).2)
      rw [Finset.prod_insert ha, Finset.sum_insert ha]; nlinarith [ih hfs]
  have hsum : (∑ r : Fin p.val, residueMissCoefficient n q h p r) ≤ n + 1 := by
    refine (Finset.sum_le_sum fun r _ => (hone_sub Finset.univ _ fun i _ => by
      split_ifs; exact hq i; exact ⟨zero_le_one, le_rfl⟩).trans
      (Finset.sum_le_sum (g := fun i : Fin (n + 1) => if (p.val : ℤ) ∣ (r.val : ℤ) + h i then (1 : ℝ) else 0) fun i _ => by
        split_ifs; linarith [(hq i).1]; simp)).trans ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ : Fin (n + 1) => (1 : ℝ)) fun i _ => ?_).trans_eq (by simp)
    simpa [Finset.sum_boole] using (show ((Finset.univ.filter fun r : Fin p.val => (p.val : ℤ) ∣ (r.val : ℤ) + h i).card : ℝ) ≤ 1 by
      exact_mod_cast card_fin_residue_div_le_one p.val (groupPrime_prime p).pos (h i))
  exact ⟨mul_nonneg (inv_nonneg.mpr hp.le) (Finset.sum_nonneg fun r _ => (residueMissCoefficient_bounds n q h hq p r).1),
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq (by ring)⟩

private lemma prod_one_sub_ge_exp_neg_two_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu0 : ∀ i ∈ s, 0 ≤ u i) (huhalf : ∀ i ∈ s, u i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, u i) ≤ ∏ i ∈ s, (1 - u i) := by
  have hpos : ∀ i ∈ s, 0 < 1 - u i := fun i hi => by linarith [huhalf i hi]
  have hlog : -2 * ∑ i ∈ s, u i ≤ Real.log (∏ i ∈ s, (1 - u i)) := by
    rw [Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos i hi))
    rw [Real.log_inv] at h1
    have h2 : (1 - u i)⁻¹ - 1 ≤ 2 * u i := by
      rw [show (1 - u i)⁻¹ - 1 = u i / (1 - u i) by field_simp [(hpos i hi).ne']; ring]
      exact (div_le_iff₀ (hpos i hi)).2 (by nlinarith [hu0 i hi, huhalf i hi])
    linarith
  exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (Finset.prod_pos hpos))

/-! ### Active/inactive average error and error-budget replacement -/

private lemma active_inactive_miss_product_average_error {P : PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ) (U : Finset P.GroupPrime)
    (hdisj : Disjoint (activeGroupPrimes (P := P) n active) U)
    (rA : ∀ p : P.GroupPrime, p ∈ activeGroupPrimes (P := P) n active → Fin p.val)
    (hμ : ∀ p ∈ U, 0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ 1)
    (lambdaTot : ℝ) (hlambdaTotsum : (∑ p ∈ U, residueMissMean n q h p) ≤ lambdaTot)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H : ℕ) (hHeven : H % 2 = 0) :
    let ind : ℤ → ℝ := fun z =>
      if ∀ p : {p // p ∈ activeGroupPrimes (P := P) n active}, (p.val.val : ℤ) ∣ z - (rA p.val p.property).val then 1 else 0
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ Finset.Ico lo hi, ind z * ∏ p ∈ U, (1 - integerMissValue n q h p z) -
      (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ U, (1 - residueMissMean n q h p)) ≤
      ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k +
        ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k +
        (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
  intro ind
  let I := Finset.Ico lo hi
  let M : ℝ := I.card
  let A := activeGroupPrimes (P := P) n active
  have hMpos : 0 < M := by dsimp [M, I]; exact_mod_cast hcard
  have hM0 : 0 ≤ M⁻¹ := inv_nonneg.mpr hMpos.le
  have hQ0 : 0 ≤ (activeModulusReal (P := P) n active)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_pos fun p _ => by exact_mod_cast (groupPrime_prime p).pos).le
  -- Monomial CRT average error for any v ⊆ U
  have hmono (v : Finset P.GroupPrime) (hv : v ⊆ U) :
      abs (M⁻¹ * ∑ z ∈ I, ind z * ∏ p ∈ v, integerMissValue n q h p z -
        (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p) ≤
        M⁻¹ * ∏ p ∈ v, (p.val : ℝ) := by
    have hdv : Disjoint A v := hdisj.mono_right hv
    let B := v.pi (fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))
    let w (a : ∀ p, p ∈ v → Fin p.val) : ℝ := ∏ p ∈ v.attach, residueMissCoefficient n q h p.val (a p.val p.property)
    let hitU (a : ∀ p, p ∈ v → Fin p.val) (z : ℤ) : ℝ :=
      if ∀ p : {p // p ∈ v}, (p.val.val : ℤ) ∣ z - (a p.val p.property).val then 1 else 0
    have hexp (z : ℤ) : (∏ p ∈ v, integerMissValue n q h p z) = ∑ a ∈ B, hitU a z * w a := by
      simp_rw [integerMissValue]; rw [Finset.prod_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simpa [hitU, w] using prod_ite_zero_eq_indicator_mul_prod v.attach
        (fun p => (p.val.val : ℤ) ∣ z - (a p.val p.property).val)
        (fun p => residueMissCoefficient n q h p.val (a p.val p.property))
    have hmodInv : (∏ i : {p // p ∈ A ∪ v}, (i.val.val : ℝ))⁻¹ =
        (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, (p.val : ℝ)⁻¹ := by
      rw [show (∏ i : {p // p ∈ A ∪ v}, (i.val.val : ℝ)) = activeModulusReal (P := P) n active * ∏ p ∈ v, (p.val : ℝ) by
        rw [Finset.prod_coe_sort (A ∪ v) (fun p : P.GroupPrime => (p.val : ℝ)), Finset.prod_union hdv]; rfl,
        mul_inv, Finset.prod_inv_distrib]
    have hmean : (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p =
        ∑ a ∈ B, w a * (∏ i : {p // p ∈ A ∪ v}, (i.val.val : ℝ))⁻¹ := by
      have hwsum : (∑ a ∈ B, w a) = ∏ p ∈ v, ∑ r : Fin p.val, residueMissCoefficient n q h p r :=
        (Finset.prod_sum v _ _).symm
      simp_rw [residueMissMean, Finset.prod_mul_distrib, ← hwsum, ← mul_assoc, ← hmodInv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hact : M⁻¹ * ∑ z ∈ I, ind z * ∏ p ∈ v, integerMissValue n q h p z =
        ∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I, ind z * hitU a z) := by
      simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hact, hmean, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => M⁻¹) fun a _ => ?_).trans_eq (by
      simp [B, mul_comm]))
    rw [← mul_sub, abs_mul]
    have hw01 : 0 ≤ w a ∧ w a ≤ 1 := ⟨Finset.prod_nonneg fun p _ => (residueMissCoefficient_bounds n q h hq p.val _).1,
      Finset.prod_le_one₀ (fun p _ => (residueMissCoefficient_bounds n q h hq p.val _).1)
        (fun p _ => (residueMissCoefficient_bounds n q h hq p.val _).2)⟩
    have herr : abs (M⁻¹ * ∑ z ∈ I, ind z * hitU a z - (∏ i : {p // p ∈ A ∪ v}, (i.val.val : ℝ))⁻¹) ≤ M⁻¹ := by
      let rS : (p : {p // p ∈ A ∪ v}) → Fin p.val.val := fun p =>
        if hp : p.val ∈ A then rA p.val hp else a p.val ((Finset.mem_union.mp p.property).resolve_left hp)
      have hcnt : (∑ z ∈ I, ind z * hitU a z) =
          ({z ∈ I | ∀ p : {p // p ∈ A ∪ v}, (p.val.val : ℤ) ∣ z - (rS p).val}.card : ℝ) := by
        rw [show (∑ z ∈ I, ind z * hitU a z) =
            ∑ z ∈ I, if ∀ p : {p // p ∈ A ∪ v}, (p.val.val : ℤ) ∣ z - (rS p).val then (1 : ℝ) else 0 by
          refine Finset.sum_congr rfl fun z _ => ?_
          have hiff : ((∀ p : {p // p ∈ A}, (p.val.val : ℤ) ∣ z - (rA p.val p.property).val) ∧
              (∀ p : {p // p ∈ v}, (p.val.val : ℤ) ∣ z - (a p.val p.property).val)) ↔
              ∀ p : {p // p ∈ A ∪ v}, (p.val.val : ℤ) ∣ z - (rS p).val :=
            ⟨fun ⟨h1, h2⟩ p => by
              dsimp [rS]; split_ifs with hpA
              · exact h1 ⟨p.val, hpA⟩
              · exact h2 ⟨p.val, (Finset.mem_union.mp p.property).resolve_left hpA⟩,
             fun h1 => ⟨fun p => by simpa [rS, p.property] using h1 ⟨p.val, Finset.mem_union_left v p.property⟩,
               fun p => by
                 have hnot : p.val ∉ A := fun hA => Finset.disjoint_left.mp hdv hA p.property
                 simpa [rS, hnot] using h1 ⟨p.val, Finset.mem_union_right A p.property⟩⟩⟩
          dsimp only [ind, hitU]
          by_cases h1 : ∀ p : {p // p ∈ A}, (p.val.val : ℤ) ∣ z - (rA p.val p.property).val <;>
            by_cases h2 : ∀ p : {p // p ∈ v}, (p.val.val : ℤ) ∣ z - (a p.val p.property).val
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩), mul_one]
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h).2), mul_zero]
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 (hiff.mpr h).1), zero_mul]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 (hiff.mpr h).1), zero_mul]]
        simp
      rw [hcnt]; exact interval_crt_groupPrime_average_error (A ∪ v) rS lo hi hlohi hcard
    rw [abs_of_nonneg hw01.1]
    exact (mul_le_mul_of_nonneg_right hw01.2 (abs_nonneg _)).trans (by simpa using herr)
  -- Truncation average error for any degree D
  have htrunc (D : ℕ) :
      abs (M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (fun p => integerMissValue n q h p z) U D -
        (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation (fun p => residueMissMean n q h p) U D) ≤
        M⁻¹ * ∑ k ∈ Finset.range (D + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k := by
    have hact : M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (fun p => integerMissValue n q h p z) U D =
        ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ∑ v ∈ U.powersetCard k,
          M⁻¹ * ∑ z ∈ I, ind z * ∏ p ∈ v, integerMissValue n q h p z := by
      simp_rw [inclusionTruncation, elementarySymmetric, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hmean : (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation (fun p => residueMissMean n q h p) U D =
        ∑ k ∈ Finset.range (D + 1), (-1 : ℝ) ^ k * ∑ v ∈ U.powersetCard k,
          (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ v, residueMissMean n q h p := by
      simp_rw [inclusionTruncation, elementarySymmetric, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hact, hmean, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Finset.sum_sub_distrib,
      elementarySymmetric, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v hv => hmono v (Finset.mem_powersetCard.mp hv).1)
  -- Bonferroni sandwich
  have hX01 (p : P.GroupPrime) (z : ℤ) : 0 ≤ integerMissValue n q h p z ∧ integerMissValue n q h p z ≤ 1 := by
    obtain ⟨r₀, hr₀, hunique⟩ := exists_unique_fin_mod p.val (groupPrime_prime p).pos z
    rw [show integerMissValue n q h p z = residueMissCoefficient n q h p r₀ by
      unfold integerMissValue
      rw [Finset.sum_eq_single r₀ (fun r _ hne => ite_eq_right fun hd => hne (hunique r hd)) (by simp), ite_eq_left hr₀]]
    exact residueMissCoefficient_bounds n q h hq p r₀
  let avgProd := M⁻¹ * ∑ z ∈ I, ind z * ∏ p ∈ U, (1 - integerMissValue n q h p z)
  let avgHigh := M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (fun p => integerMissValue n q h p z) U H
  let avgLow := M⁻¹ * ∑ z ∈ I, ind z * inclusionTruncation (fun p => integerMissValue n q h p z) U (H + 1)
  let meanProd := (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ U, (1 - residueMissMean n q h p)
  let meanHigh := (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation (fun p => residueMissMean n q h p) U H
  let meanLow := (activeModulusReal (P := P) n active)⁻¹ * inclusionTruncation (fun p => residueMissMean n q h p) U (H + 1)
  have havgH : avgProd ≤ avgHigh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left ((inclusionTruncation_bonferroni _ U (fun p _ => hX01 p z) H).1 hHeven) (by dsimp [ind]; split_ifs <;> norm_num)) hM0
  have havgL : avgLow ≤ avgProd := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left ((inclusionTruncation_bonferroni _ U (fun p _ => hX01 p z) (H + 1)).2 (by omega)) (by dsimp [ind]; split_ifs <;> norm_num)) hM0
  have hmeanL : meanLow ≤ meanProd := mul_le_mul_of_nonneg_left ((inclusionTruncation_bonferroni _ U hμ (H + 1)).2 (by omega)) hQ0
  have hmeanH : meanProd ≤ meanHigh := mul_le_mul_of_nonneg_left ((inclusionTruncation_bonferroni _ U hμ H).1 hHeven) hQ0
  have htail : meanHigh - meanLow ≤ (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) := by
    have hsign : (-1 : ℝ) ^ (H + 1) = -1 := by
      rw [show H + 1 = 2 * (H / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
    have hstep : inclusionTruncation (fun p => residueMissMean n q h p) U H -
        inclusionTruncation (fun p => residueMissMean n q h p) U (H + 1) =
        elementarySymmetric (fun p => residueMissMean n q h p) U (H + 1) := by
      simp only [inclusionTruncation, Finset.sum_range_succ, hsign]; ring
    rw [show meanHigh - meanLow = (activeModulusReal (P := P) n active)⁻¹ * _ from (mul_sub _ _ _).symm, hstep]
    exact mul_le_mul_of_nonneg_left ((elementarySymmetric_bound _ U (fun p hp => (hμ p hp).1) (H + 1)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun p hp => (hμ p hp).1) hlambdaTotsum _) (by positivity))) hQ0
  have hE0 : 0 ≤ M⁻¹ * ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p => (p.val : ℝ)) U k :=
    mul_nonneg hM0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hE1 : 0 ≤ M⁻¹ * ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p => (p.val : ℝ)) U k :=
    mul_nonneg hM0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have errH := abs_le.mp (htrunc H)
  have errH1 := abs_le.mp (htrunc (H + 1))
  change |avgProd - meanProd| ≤ _
  rw [abs_le]; constructor <;> linarith

private lemma uniform_residue_replacement_of_error_budget {P : PrimeGroups}
    (n : ℕ) (q : Fin (n + 1) → ℝ) (h : Fin (n + 1) → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (active : Fin (n + 1) → Finset ℕ)
    (hμ : ∀ p ∈ inactiveGroupPrimes (P := P) n active, 0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ 1)
    (lambdaTot : ℝ) (hlambdaTotsum : (∑ p ∈ inactiveGroupPrimes (P := P) n active, residueMissMean n q h p) ≤ lambdaTot)
    (lo hi : ℤ) (hlohi : lo ≤ hi) (hcard : 0 < (Finset.Ico lo hi).card)
    (H : ℕ) (hHeven : H % 2 = 0) (eps : ℝ)
    (herr : ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 1),
          elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) (inactiveGroupPrimes (P := P) n active) k +
        ((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ k ∈ Finset.range (H + 2),
          elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) (inactiveGroupPrimes (P := P) n active) k +
        (activeModulusReal (P := P) n active)⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) ≤
      eps * ((activeModulusReal (P := P) n active)⁻¹ *
        ∏ p ∈ inactiveGroupPrimes (P := P) n active, (1 - residueMissMean n q h p))) :
    abs (((Finset.Ico lo hi).card : ℝ)⁻¹ * ∑ z ∈ Finset.Ico lo hi, P.pathFactor n q h active z -
      P.residueExpectation n q h active) ≤ eps * P.residueExpectation n q h active := by
  let I := Finset.Ico lo hi
  let M : ℝ := I.card
  let Aset := activeGroupPrimes (P := P) n active
  let U := inactiveGroupPrimes (P := P) n active
  let B := Aset.pi (fun p : P.GroupPrime => activeAllowedResidues n h active p)
  let w (a : ∀ p : P.GroupPrime, p ∈ Aset → Fin p.val) : ℝ :=
    ∏ p ∈ Aset.attach, residuePathDamping n q h active p.val (a p.val p.property)
  let ind (a : ∀ p : P.GroupPrime, p ∈ Aset → Fin p.val) (z : ℤ) : ℝ :=
    if ∀ p : {p // p ∈ Aset}, (p.val.val : ℤ) ∣ z - (a p.val p.property).val then 1 else 0
  let base := (activeModulusReal (P := P) n active)⁻¹ * ∏ p ∈ U, (1 - residueMissMean n q h p)
  have hdisj : Disjoint Aset U := Finset.disjoint_left.mpr fun p hpA hpU => (Finset.mem_filter.mp hpU).2 (Finset.mem_filter.mp hpA).2
  have hw_nn : ∀ a, 0 ≤ w a := fun a => Finset.prod_nonneg fun p _ =>
    Finset.prod_nonneg fun i _ => by split_ifs; exact zero_le_one; exact (hq i).1; exact zero_le_one
  have hpath (z : ℤ) : P.pathFactor n q h active z = ∑ a ∈ B, w a * (ind a z * ∏ p ∈ U, (1 - integerMissValue n q h p z)) := by
    have hprod : P.pathFactor n q h active z = (∏ p ∈ Aset, integerPrimePathFactor n q h active p.val z) *
        ∏ p ∈ U, integerPrimePathFactor n q h active p.val z := by
      change (∏ p ∈ P.allPrimes, integerPrimePathFactor n q h active p z) = _
      rw [← Finset.prod_coe_sort P.allPrimes (fun p => integerPrimePathFactor n q h active p z),
        ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset P.GroupPrime))
        (p := fun p => ∃ i, p.val ∈ active i)]; rfl
    have hA : (∏ p ∈ Aset, integerPrimePathFactor n q h active p.val z) = ∑ a ∈ B, ind a z * w a := by
      have hloc (p : P.GroupPrime) : integerPrimePathFactor n q h active p.val z =
          ∑ r ∈ activeAllowedResidues n h active p, if (p.val : ℤ) ∣ z - (r.val : ℤ) then residuePathDamping n q h active p r else 0 := by
        obtain ⟨r₀, hr₀, hunique⟩ := exists_unique_fin_mod p.val (groupPrime_prime p).pos z
        rw [integerPrimePathFactor_modEq n q h active p z r₀ hr₀, residuePrimePathFactor_as_allowed_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        by_cases he : r₀ = r'
        · subst he; simp [hr₀]
        · have hnd : ¬ (p.val : ℤ) ∣ z - (r'.val : ℤ) := fun hd => he (hunique r' hd).symm
          simp [he, hnd]
      rw [Finset.prod_congr rfl fun p _ => hloc p, Finset.prod_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simpa [ind, w] using prod_ite_zero_eq_indicator_mul_prod Aset.attach
        (fun p => (p.val.val : ℤ) ∣ z - (a p.val p.property).val)
        (fun p => residuePathDamping n q h active p.val (a p.val p.property))
    have hU : (∏ p ∈ U, integerPrimePathFactor n q h active p.val z) = ∏ p ∈ U, (1 - integerMissValue n q h p z) :=
      Finset.prod_congr rfl fun p hp => by
        obtain ⟨r₀, hr₀, hunique⟩ := exists_unique_fin_mod p.val (groupPrime_prime p).pos z
        have hnot : ∀ i, p.val ∉ active i := fun i hi => (Finset.mem_filter.mp hp).2 ⟨i, hi⟩
        rw [integerPrimePathFactor_modEq n q h active p z r₀ hr₀, show integerMissValue n q h p z = residueMissCoefficient n q h p r₀ by
          unfold integerMissValue; rw [Finset.sum_eq_single r₀ (fun r _ hne => ite_eq_right fun hd => hne (hunique r hd)) (by simp), ite_eq_left hr₀]]
        simp [residuePrimePathFactor, residueMissCoefficient, hnot]
    rw [hprod, hA, hU, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hmean : P.residueExpectation n q h active = ∑ a ∈ B, w a * base := by
    have hfac : P.residueExpectation n q h active = ∏ p : P.GroupPrime, (p.val : ℝ)⁻¹ * ∑ r : Fin p.val, residuePrimePathFactor n q h active p r := by
      rw [PrimeGroups.residueExpectation, show (Fintype.card P.Residues : ℝ) = ∏ p : P.GroupPrime, (p.val : ℝ) by simp [PrimeGroups.Residues, Fintype.card_pi],
        show (∑ y : P.Residues, P.residuePathFactor n q h active y) = ∏ p : P.GroupPrime, ∑ r : Fin p.val, residuePrimePathFactor n q h active p r by
          simpa [PrimeGroups.residuePathFactor, residuePrimePathFactor, Fintype.piFinset_univ] using
            (Finset.prod_univ_sum (t := fun p : P.GroupPrime => (Finset.univ : Finset (Fin p.val)))
              (fun p r => residuePrimePathFactor n q h active p r)).symm,
        ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    rw [hfac, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun p : P.GroupPrime => ∃ i, p.val ∈ active i)]
    have hA : (∏ p ∈ Aset, (p.val : ℝ)⁻¹ * ∑ r : Fin p.val, residuePrimePathFactor n q h active p r) =
        (activeModulusReal (P := P) n active)⁻¹ * ∑ a ∈ B, w a := by
      have h1 : ∀ p ∈ Aset, (∑ r : Fin p.val, residuePrimePathFactor n q h active p r) =
          ∑ r ∈ activeAllowedResidues n h active p, residuePathDamping n q h active p r := fun p _ => by
        simp_rw [residuePrimePathFactor_as_allowed_sum]; rw [Finset.sum_comm]; simp
      rw [Finset.prod_congr rfl fun p hp => by rw [h1 p hp], Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_sum]; rfl
    have hU : (∏ p ∈ U, (p.val : ℝ)⁻¹ * ∑ r : Fin p.val, residuePrimePathFactor n q h active p r) =
        ∏ p ∈ U, (1 - residueMissMean n q h p) := Finset.prod_congr rfl fun p hp => by
      have hnot : ∀ i, p.val ∉ active i := fun i hi => (Finset.mem_filter.mp hp).2 ⟨i, hi⟩
      have hsub : (∑ r : Fin p.val, residuePrimePathFactor n q h active p r) = (p.val : ℝ) - ∑ r : Fin p.val, residueMissCoefficient n q h p r := by
        simp_rw [show ∀ r, residuePrimePathFactor n q h active p r = 1 - residueMissCoefficient n q h p r from fun r => by
          simp [residuePrimePathFactor, residueMissCoefficient, hnot], Finset.sum_sub_distrib]; simp
      have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast (groupPrime_prime p).ne_zero
      rw [hsub]; dsimp [residueMissMean]; field_simp [hp0]
    change (∏ p ∈ Aset, _) * (∏ p ∈ U, _) = _
    rw [hA, hU, show (activeModulusReal (P := P) n active)⁻¹ * (∑ a ∈ B, w a) * (∏ p ∈ U, (1 - residueMissMean n q h p)) =
      (∑ a ∈ B, w a) * base by dsimp [base]; ring, Finset.sum_mul]
  have hact : M⁻¹ * ∑ z ∈ I, P.pathFactor n q h active z = ∑ a ∈ B, w a * (M⁻¹ * ∑ z ∈ I, ind a z * ∏ p ∈ U, (1 - integerMissValue n q h p z)) := by
    simp_rw [hpath]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]; ring
  change abs (M⁻¹ * ∑ z ∈ I, P.pathFactor n q h active z - P.residueExpectation n q h active) ≤ eps * P.residueExpectation n q h active
  rw [hact, hmean, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw_nn a), show eps * (w a * base) = w a * (eps * base) by ring]
  exact mul_le_mul_of_nonneg_left ((active_inactive_miss_product_average_error n q h hq active U hdisj a hμ lambdaTot hlambdaTotsum lo hi hlohi hcard H hHeven).trans herr) (hw_nn a)

/-! ### Main uniform residue replacement theorem -/

theorem uniform_residue_replacement_proof (F : FixedData) (J : ℕ) (A gamma : ℝ)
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
  let cLambda : ℝ := 4 * F.C₀ * F.vMax
  let Ktr : ℝ := Real.exp 1 * cLambda + (A + 2 * cLambda + 1) / Real.log 2 + 1
  let cActive : ℝ := 10 * F.C₀ * ((J + F.ell : ℕ) : ℝ)
  let cCRT : ℝ := cActive + 3 * (10 * Ktr + 3) + 3
  let cScale : ℝ := 5 * (A + 2 * cLambda) + 4
  let delta : ℝ := (48 : ℝ) / 100 - F.d
  have hFd : 0 < F.d := F.a_pos.trans (F.ab.trans (F.bc.trans F.cd))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdelta : 0 < delta := by dsimp [delta]; linarith [F.d_lt]
  have hcLambda : 0 < cLambda := by dsimp [cLambda]; positivity [F.C₀_pos, F.vMax_pos]
  have hKtr : 0 < Ktr := by dsimp [Ktr]; positivity [hA, hcLambda, hlog2]
  have hcCRT : 0 < cCRT := by dsimp [cCRT, cActive]; positivity [F.C₀_pos, F.ell_pos, hKtr]
  have hcScale : 0 < cScale := by dsimp [cScale]; positivity [hA, hcLambda]
  have hTdiv (r : ℝ) (hr : 0 < r) : Tendsto (fun x => T x / (L x) ^ r) atTop (nhds 0) := by
    simpa [T, L, Function.comp_def] using (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hGood : ∀ᶠ x : ℝ in atTop,
      1 ≤ L x ∧ 2 ≤ T x ∧ 2 ≤ x ^ gamma ∧
      11 * (L x) ^ (1 : ℝ) ≤ Real.exp ((L x) ^ F.a) ∧
      6 * F.C₀ * (L x) ^ (1 : ℝ) ≤ Real.exp ((L x) ^ F.d) ∧
      (10 * Ktr + 4) * (L x) ^ (2 : ℝ) ≤ Real.exp ((L x) ^ F.d) ∧
      T x / (L x) ^ delta < gamma / (4 * cCRT) ∧
      T x / (L x) ^ ((48 : ℝ) / 100) < gamma / (4 * cScale) := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
      (tendsto_rpow_atTop hgamma).eventually_ge_atTop 2,
      eventually_const_mul_L_rpow_le_exp_L_rpow 11 1 F.a F.a_pos,
      eventually_const_mul_L_rpow_le_exp_L_rpow (6 * F.C₀) 1 F.d hFd,
      eventually_const_mul_L_rpow_le_exp_L_rpow (10 * Ktr + 4) 2 F.d hFd,
      (hTdiv delta hdelta).eventually (Iio_mem_nhds (div_pos hgamma (by positivity : (0 : ℝ) < 4 * cCRT))),
      (hTdiv ((48 : ℝ) / 100) (by norm_num)).eventually (Iio_mem_nhds (div_pos hgamma (by positivity : (0 : ℝ) < 4 * cScale)))] with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 hGood
  refine ⟨max x0 2, fun x hx P hP h active hactive X hXlo _ => ?_⟩
  obtain ⟨hL, hT, hxPow, hMissExp, hPrimeExp, hDegExp, hCRTsmall, hScaleSmall⟩ := hx0 x ((le_max_left _ _).trans hx)
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hx)
  have hLpos : 0 < L x := by linarith only [hL]
  let n := N x; let q := visitQ F.q n; let NT : ℝ := (n : ℝ) * T x
  let lambdaTot : ℝ := cLambda * NT; let H : ℕ := 2 * Nat.ceil (Ktr * NT)
  let y : ℝ := (L x) ^ F.d; let U := inactiveGroupPrimes (P := P) n active
  let Q := activeModulusReal (P := P) n active
  have h52_1 : 1 ≤ (L x) ^ ((52 : ℝ) / 100) := by simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (0 : ℝ) ≤ 52 / 100)
  have h52_L : (L x) ^ ((52 : ℝ) / 100) ≤ L x := by simpa using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (52 : ℝ) / 100 ≤ 1)
  have hT_L : T x ≤ L x := by have := Real.log_le_sub_one_of_pos hLpos; dsimp [T]; linarith only [this]
  have hR1 : 1 ≤ (R x : ℝ) := h52_1.trans (by exact_mod_cast Nat.le_ceil _)
  have hN2 : 2 ≤ (n : ℝ) := by simp only [n, N, Nat.cast_mul, Nat.cast_ofNat]; linarith only [hR1]
  have hNsharp : ((n + 1 : ℕ) : ℝ) ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by
    have hc : (R x : ℝ) < (L x) ^ ((52 : ℝ) / 100) + 1 := Nat.ceil_lt_add_one (by positivity)
    simp only [n, N, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith only [hc, h52_1]
  have hNT4 : 4 ≤ NT := by dsimp [NT]; nlinarith only [hN2, hT]
  have hNT5 : NT ≤ 5 * (L x) ^ ((52 : ℝ) / 100) * T x := by
    have hnle : (n : ℝ) ≤ 5 * (L x) ^ ((52 : ℝ) / 100) := by
      have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith only [this, hNsharp]
    exact mul_le_mul_of_nonneg_right hnle (by linarith only [hT])
  have hNTsq : NT ≤ 5 * (L x) ^ 2 := by
    have hm := mul_le_mul h52_L hT_L (by linarith only [hT]) hLpos.le
    nlinarith only [hNT5, hm]
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun i => by
    dsimp [q, visitQ]; split_ifs; exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr F.q_lt.le⟩; exact ⟨F.q_pos.le, F.q_lt.le⟩
  have hPcount := group_count_le hP
  have hmuHalf (p : P.GroupPrime) : residueMissMean n q h p ≤ 1 / 2 := by
    have h1 := (residueMissMean_bounds n q h hq p).2
    have h2 : Real.exp ((L x) ^ F.a) ≤ (p.val : ℝ) := (groupPrime_bounds hP hL p).1
    have h3 : (n : ℝ) + 1 ≤ 5 * L x := by push_cast at hNsharp; linarith only [hNsharp, h52_L]
    have h4 : 11 * L x ≤ Real.exp ((L x) ^ F.a) := by simpa using hMissExp
    exact h1.trans ((div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) h2).trans
      ((div_le_iff₀ (Real.exp_pos _)).2 (by linarith only [h3, h4, hLpos])))
  have hmu : ∀ p ∈ U, 0 ≤ residueMissMean n q h p ∧ residueMissMean n q h p ≤ 1 := fun p _ =>
    ⟨(residueMissMean_bounds n q h hq p).1, (hmuHalf p).trans (by norm_num)⟩
  have hmuSum : (∑ p ∈ U, residueMissMean n q h p) ≤ lambdaTot := by
    have hrec : (∑ p : P.GroupPrime, (p.val : ℝ)⁻¹) ≤ (P.count : ℝ) * F.vMax := by
      rw [show (∑ p : P.GroupPrime, (p.val : ℝ)⁻¹) = ∑ p ∈ P.allPrimes, (p : ℝ)⁻¹ from
            Finset.sum_coe_sort P.allPrimes (fun p : ℕ => (p : ℝ)⁻¹),
        show (∑ p ∈ P.allPrimes, (p : ℝ)⁻¹) = ∑ g : P.Group, ∑ p ∈ P.primes g, (p : ℝ)⁻¹ by
          simpa [PrimeGroups.allPrimes] using Finset.sum_biUnion (fun g _ k _ hne => P.disjoint g k hne) (f := fun p : ℕ => (p : ℝ)⁻¹)]
      exact (Finset.sum_le_sum fun g _ => (hP.2.2.2.2.1 g).2).trans_eq (by simp [mul_comm])
    have hall : (∑ p ∈ U, residueMissMean n q h p) ≤ ((n + 1 : ℕ) : ℝ) * (P.count : ℝ) * F.vMax := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ fun p _ _ => (residueMissMean_bounds n q h hq p).1).trans ?_
      refine (Finset.sum_le_sum fun p _ => (residueMissMean_bounds n q h hq p).2).trans ?_
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]; push_cast
      exact (mul_le_mul_of_nonneg_left hrec (by positivity)).trans_eq (by ring)
    have hnp : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by push_cast; linarith only [hN2]
    refine hall.trans ?_; dsimp [lambdaTot, cLambda, NT]
    have h1 := mul_le_mul hnp hPcount (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 F.vMax_pos.le).trans_eq (by ring)
  have hY1 : 1 ≤ y := by simpa [y] using Real.rpow_le_rpow_of_exponent_le hL hFd.le
  have hExpY2 : 2 ≤ Real.exp y := by linarith only [hY1, Real.add_one_le_exp y]
  have hKact : (activeGroupPrimes (P := P) n active).card ≤ (n + 1) * ((J + F.ell) * P.count) := by
    have h1 : (activeGroupPrimes (P := P) n active).card ≤ ((Finset.univ : Finset (Fin (n + 1))).biUnion active).card :=
      Finset.card_le_card_of_injOn (fun p => p.val) (fun p hp => by
        obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hp).2; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    exact h1.trans (Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => (hactive i).2).trans_eq (by simp [n])))
  have hQle : Q ≤ Real.exp ((((n + 1) * ((J + F.ell) * P.count) : ℕ) : ℝ) * y) := by
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => (groupPrime_bounds hP hL p).2).trans ?_
    rw [Finset.prod_const]
    exact (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hKact).trans_eq (Real.exp_nat_mul _ _).symm
  have hKactR : ((((n + 1) * ((J + F.ell) * P.count) : ℕ) : ℝ)) ≤ cActive * (L x) ^ ((52 : ℝ) / 100) * T x := by
    dsimp [cActive]; push_cast
    have h1 := mul_le_mul hNsharp (mul_le_mul_of_nonneg_left hPcount (by positivity : 0 ≤ (J : ℝ) + F.ell)) (by positivity) (by positivity)
    push_cast at h1; linarith only [h1]
  have hSigma : (∑ p ∈ U, (p.val : ℝ)) ≤ Real.exp (3 * y) := by
    have h1 : (∑ p ∈ U, (p.val : ℝ)) ≤ ∑ p ∈ P.allPrimes, (p : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg U.subset_univ fun _ _ _ => by positivity).trans_eq
        (Finset.sum_coe_sort P.allPrimes (fun p : ℕ => (p : ℝ)))
    have h3P : 3 * (P.count : ℝ) ≤ Real.exp y := by
      have hpe : 6 * F.C₀ * L x ≤ Real.exp y := by simpa [y] using hPrimeExp
      nlinarith only [hPcount, hT_L, F.C₀_pos, hpe]
    exact h1.trans ((allPrimes_sum_le_exp_bound hP hL).trans
      ((mul_le_mul_of_nonneg_right h3P (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)))
  have hceilLo : Ktr * NT ≤ Nat.ceil (Ktr * NT) := Nat.le_ceil _
  have hceilHi : (Nat.ceil (Ktr * NT) : ℝ) < Ktr * NT + 1 := Nat.ceil_lt_add_one (by positivity)
  have hHlo : 2 * Ktr * NT ≤ ((H + 1 : ℕ) : ℝ) := by dsimp [H]; push_cast; linarith only [hceilLo]
  have hHhi : ((H + 1 : ℕ) : ℝ) ≤ (10 * Ktr + 3) * (L x) ^ ((52 : ℝ) / 100) * T x := by
    have hB1 : 1 ≤ (L x) ^ ((52 : ℝ) / 100) * T x := by nlinarith only [h52_1, hT]
    dsimp [H]; push_cast; nlinarith only [hceilHi, hNT5, hKtr, hB1]
  have hH2exp : ((H + 2 : ℕ) : ℝ) ≤ Real.exp y := by
    have hL2 : 1 ≤ (L x) ^ 2 := one_le_pow₀ hL
    have h1 : ((H + 2 : ℕ) : ℝ) ≤ (10 * Ktr + 4) * (L x) ^ 2 := by dsimp [H]; push_cast; nlinarith only [hceilHi, hNTsq, hKtr, hL2]
    exact h1.trans (by simpa [y, Real.rpow_natCast] using hDegExp)
  have htailExp : lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := by
    have hratio : Real.exp 1 * lambdaTot / ((H + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hK1 : Real.exp 1 * cLambda ≤ Ktr := by
        dsimp [Ktr]
        have hpos : 0 ≤ (A + 2 * cLambda + 1) / Real.log 2 := by positivity
        linarith only [hpos]
      refine (div_le_iff₀ (by positivity)).2 ?_; dsimp [lambdaTot]; nlinarith only [hHlo, hK1, hNT4]
    refine (factorial_tail_small (by positivity) (H + 1) (Nat.succ_pos H) hratio).trans (Real.exp_le_exp.mpr ?_)
    have hKl : A + 2 * cLambda + 1 ≤ Ktr * Real.log 2 := by
      have hcancel := div_mul_cancel₀ (A + 2 * cLambda + 1) hlog2.ne'
      have hpos : 0 ≤ (Real.exp 1 * cLambda + 1) * Real.log 2 := by positivity
      dsimp [Ktr]; nlinarith only [hcancel, hpos]
    dsimp [lambdaTot]; nlinarith only [hHlo, hKl, hNT4, hKtr, hlog2]
  have hXtwo : 2 ≤ X := hxPow.trans hXlo
  have hdyad_lo : X / 2 ≤ ((dyad X).card : ℝ) := by
    have hcard : ((dyad X).card : ℝ) = (⌈2 * X⌉ : ℝ) - (⌈X⌉ : ℝ) := by
      dsimp [dyad]; exact_mod_cast Int.card_Ico_of_le (⌈X⌉ : ℤ) ⌈2 * X⌉ (Int.ceil_le_ceil (by linarith only [hXtwo]))
    have h1 : 2 * X ≤ (⌈2 * X⌉ : ℝ) := by exact_mod_cast Int.le_ceil (2 * X)
    have h2 : (⌈X⌉ : ℝ) < X + 1 := by exact_mod_cast Int.ceil_lt_add_one X
    linarith only [hcard, h1, h2, hXtwo]
  have hdyad_pos : 0 < (dyad X).card := by exact_mod_cast (show (0 : ℝ) < (dyad X).card by linarith only [hdyad_lo, hXtwo])
  have hInvLen : ((dyad X).card : ℝ)⁻¹ ≤ 2 * Real.exp (-gamma * L x) := by
    have hxpow : x ^ gamma = Real.exp (gamma * L x) := by simpa [L, mul_comm] using Real.rpow_def_of_pos hxpos gamma
    have hbase : Real.exp (gamma * L x) / 2 ≤ (dyad X).card := by rw [← hxpow]; linarith only [hdyad_lo, hXlo]
    exact (inv_le_inv₀ (by exact_mod_cast hdyad_pos) (by positivity)).2 hbase |>.trans_eq
      (by rw [inv_div, div_eq_mul_inv, ← Real.exp_neg]; ring_nf)
  let sumLow := ∑ k ∈ Finset.range (H + 1), elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k
  let sumHigh := ∑ k ∈ Finset.range (H + 2), elementarySymmetric (fun p : P.GroupPrime => (p.val : ℝ)) U k
  have hSymExp : sumLow + sumHigh ≤ Real.exp (3 * ((H + 1 : ℕ) : ℝ) * y + 2 * y) := by
    have h1 : sumLow + sumHigh ≤ 2 * ((H + 2 : ℕ) : ℝ) * Real.exp (((H + 1 : ℕ) : ℝ) * (3 * y)) := by
      simpa [sumLow, sumHigh, Nat.cast_add] using elementarySymmetric_two_range_sum_bound U y (by positivity) H hSigma
    have h2 : 2 * ((H + 2 : ℕ) : ℝ) ≤ Real.exp (2 * y) :=
      (mul_le_mul_of_nonneg_left hH2exp (by norm_num)).trans
        ((mul_le_mul_of_nonneg_right hExpY2 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring))
  let Dval := ((((n + 1) * ((J + F.ell) * P.count) : ℕ) : ℝ) + 3 * ((H + 1 : ℕ) : ℝ) + 3) * y
  have hCRTscaled : Q * (((dyad X).card : ℝ)⁻¹ * (sumLow + sumHigh)) ≤ Real.exp (-A * NT - 2 * lambdaTot - 4) := by
    have hsum0 : 0 ≤ sumLow + sumHigh := add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have h1 : Q * (((dyad X).card : ℝ)⁻¹ * (sumLow + sumHigh)) ≤ Real.exp (-gamma * L x + Dval) := by
      have hQM : Q * ((dyad X).card : ℝ)⁻¹ ≤ Real.exp ((((n + 1) * ((J + F.ell) * P.count) : ℕ) : ℝ) * y) *
          (Real.exp y * Real.exp (-gamma * L x)) :=
        (mul_le_mul hQle hInvLen (by positivity) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExpY2 (Real.exp_pos _).le) (by positivity))
      rw [← mul_assoc]
      exact (mul_le_mul hQM hSymExp hsum0 (by positivity)).trans_eq
        (by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [Dval]; ring)
    have hpowDiv (d : ℝ) : (L x) ^ ((52 : ℝ) / 100) * (L x) ^ d / L x = ((L x) ^ ((48 : ℝ) / 100 - d))⁻¹ := by
      rw [← Real.rpow_add hLpos, div_eq_mul_inv, show (L x)⁻¹ = (L x) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add hLpos, show (52 : ℝ) / 100 + d + -1 = -((48 : ℝ) / 100 - d) by ring, Real.rpow_neg hLpos.le]
    have hB1 : 1 ≤ (L x) ^ ((52 : ℝ) / 100) * T x := by nlinarith only [h52_1, hT]
    have hDle : Dval ≤ (gamma / 4) * L x := by
      have hDc : ((((n + 1) * ((J + F.ell) * P.count) : ℕ) : ℝ) + 3 * ((H + 1 : ℕ) : ℝ) + 3) ≤
          cCRT * (L x) ^ ((52 : ℝ) / 100) * T x := by dsimp [cCRT]; nlinarith only [hKactR, hHhi, hB1]
      have hDu : Dval / L x ≤ cCRT * (T x / (L x) ^ delta) := by
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDc (by positivity)) hLpos.le).trans_eq ?_
        dsimp [y, delta]; rw [show cCRT * (L x) ^ ((52 : ℝ) / 100) * T x * (L x) ^ F.d / L x =
          cCRT * T x * ((L x) ^ ((52 : ℝ) / 100) * (L x) ^ F.d / L x) by ring, hpowDiv F.d]; ring
      have hlt : Dval / L x < gamma / 4 := hDu.trans_lt ((mul_lt_mul_of_pos_left hCRTsmall hcCRT).trans_eq (by field_simp [hcCRT.ne']))
      exact ((div_lt_iff₀ hLpos).mp hlt).le
    have hSle : A * NT + 2 * lambdaTot + 4 ≤ (gamma / 4) * L x := by
      have hSc : A * NT + 2 * lambdaTot + 4 ≤ cScale * (L x) ^ ((52 : ℝ) / 100) * T x := by
        dsimp [lambdaTot, cScale]; have := mul_le_mul_of_nonneg_left hNT5 (show 0 ≤ A + 2 * cLambda by positivity)
        nlinarith only [this, hB1]
      have hSu : (A * NT + 2 * lambdaTot + 4) / L x ≤ cScale * (T x / (L x) ^ ((48 : ℝ) / 100)) := by
        refine (div_le_div_of_nonneg_right hSc hLpos.le).trans_eq ?_
        have h0 : (L x) ^ ((52 : ℝ) / 100) / L x = ((L x) ^ ((48 : ℝ) / 100))⁻¹ := by simpa using hpowDiv 0
        rw [show cScale * (L x) ^ ((52 : ℝ) / 100) * T x / L x = cScale * T x * ((L x) ^ ((52 : ℝ) / 100) / L x) by ring, h0]; ring
      have hlt : (A * NT + 2 * lambdaTot + 4) / L x < gamma / 4 :=
        hSu.trans_lt ((mul_lt_mul_of_pos_left hScaleSmall hcScale).trans_eq (by field_simp [hcScale.ne']))
      exact ((div_lt_iff₀ hLpos).mp hlt).le
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hDle, hSle, mul_nonneg hgamma.le hLpos.le]))
  have hQpos : 0 < Q := Finset.prod_pos fun p _ => by exact_mod_cast (groupPrime_prime p).pos
  have hprod : Real.exp (-2 * lambdaTot) ≤ ∏ p ∈ U, (1 - residueMissMean n q h p) :=
    (Real.exp_le_exp.mpr (by linarith only [hmuSum])).trans (prod_one_sub_ge_exp_neg_two_sum U _ (fun p hp => (hmu p hp).1) (fun p _ => hmuHalf p))
  have hbudget : ((dyad X).card : ℝ)⁻¹ * sumLow + ((dyad X).card : ℝ)⁻¹ * sumHigh +
      Q⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) ≤
      Real.exp (-A * (N x : ℝ) * T x) * (Q⁻¹ * ∏ p ∈ U, (1 - residueMissMean n q h p)) := by
    have h2e : 2 * Real.exp (-4 : ℝ) ≤ 1 := by
      rw [Real.exp_neg]; exact (div_le_one (Real.exp_pos _)).2 (by linarith only [Real.add_one_le_exp (4 : ℝ)])
    have hsum : Q * (((dyad X).card : ℝ)⁻¹ * (sumLow + sumHigh)) + lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ) ≤
        Real.exp (-A * NT - 2 * lambdaTot) :=
      (add_le_add hCRTscaled htailExp).trans (by
        rw [show -A * NT - 2 * lambdaTot - 4 = (-A * NT - 2 * lambdaTot) + (-4) by ring, Real.exp_add]
        nlinarith only [Real.exp_pos (-A * NT - 2 * lambdaTot), h2e])
    rw [show ((dyad X).card : ℝ)⁻¹ * sumLow + ((dyad X).card : ℝ)⁻¹ * sumHigh + Q⁻¹ * (lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) =
      Q⁻¹ * (Q * (((dyad X).card : ℝ)⁻¹ * (sumLow + sumHigh)) + lambdaTot ^ (H + 1) / ((H + 1).factorial : ℝ)) by
      field_simp [hQpos.ne']]
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hQpos.le)).trans ?_
    rw [show -A * NT - 2 * lambdaTot = (-A * (N x : ℝ) * T x) + (-2 * lambdaTot) by dsimp [NT, n]; ring, Real.exp_add]
    exact (by ring : Q⁻¹ * (Real.exp (-A * (N x : ℝ) * T x) * Real.exp (-2 * lambdaTot)) =
      Real.exp (-A * (N x : ℝ) * T x) * (Q⁻¹ * Real.exp (-2 * lambdaTot))) ▸
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hQpos.le)) (Real.exp_pos _).le
  exact uniform_residue_replacement_of_error_budget (P := P) n q h hq active hmu lambdaTot hmuSum
    ⌈X⌉ ⌈2 * X⌉ (Int.ceil_le_ceil (by linarith)) hdyad_pos H (by simp [H]) (Real.exp (-A * (N x : ℝ) * T x)) hbudget

end Erdos821.P3Core
