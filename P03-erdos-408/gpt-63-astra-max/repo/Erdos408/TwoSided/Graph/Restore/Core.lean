module

public import Erdos408.Extraction.Allocation.Euler
public import Erdos408.TwoSided.Setup

/-!
# The centered core and the clipped core at the active primes

The pointwise facts about `F = 𝒲 (f_B - C_B)` and the clipped core `G` that Lemma G5 uses
(`blueprint/two_sided_correlation.md` §2), besides the crude U7 `|F(n)| ≤ L` of `Setup.lean`:

* the consequences of (6.1) used by G5;
* U8: eventually `F(p n) = F(n)` for every active prime `p`, which lies above the bands and
  below the slots;
* `G(p n) = G(n)` for every active prime `p`, since `G = G ∘ stripPrimes`.
-/

/-! ### The groups -/

@[expose] public section

namespace Erdos408.TwoSided.Restore

section
open Filter Finset

/-- The consequences of (6.1) used by Lemma G5: disjoint groups of primes in
`[exp(L^{0.27}), exp(L^{0.46})]`, masses `V_g ≥ v₋`, and `s_P ≤ 2 C₀ T`. -/
lemma groupAdmissible_facts {c₀ C₀ vlo vhi x : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Finset ℕ} {big : Finset ι} (hL : 1 ≤ Real.log x)
    (h : GroupAdmissible c₀ C₀ vlo vhi x P big) :
    (∀ g h, g ≠ h → Disjoint (P g) (P h)) ∧
      (∀ g, ∀ p ∈ P g, p.Prime ∧ Real.exp (Real.log x ^ᵣ 0.27) ≤ p ∧
        (p : ℝ) ≤ Real.exp (Real.log x ^ᵣ 0.46)) ∧
      (∀ g, vlo ≤ harmonicMass (P g)) ∧
      (Fintype.card ι : ℝ) ≤ 2 * C₀ * Real.log (Real.log x) := by
  obtain ⟨hdisj, -, hs₂, -, hb₂, hV, hSm, hBg, -⟩ := h
  have hexp : ∀ {a b : ℝ}, a ≤ b → Real.exp (Real.log x ^ a) ≤ Real.exp (Real.log x ^ b) :=
    fun hab => Real.exp_le_exp.2 <| Real.rpow_le_rpow_of_exponent_le hL hab
  refine ⟨hdisj, fun g p hp => ?_, fun g => hV g |>.1, ?_⟩
  · by_cases hg : g ∈ big
    · obtain ⟨hpr, h₁, h₂⟩ := mem_primesIcc.1 <| hBg g hg hp
      exact ⟨hpr, hexp (by norm_num) |>.trans h₁, h₂⟩
    · obtain ⟨hpr, h₁, h₂⟩ := mem_primesIcc.1 <| hSm g hg hp
      exact ⟨hpr, h₁, h₂.trans <| hexp <| by norm_num⟩
  · have hcard : ((univ \ big).card : ℝ) + big.card = Fintype.card ι := by
      rw [← card_univ]
      exact_mod_cast card_sdiff_add_card_eq_card <| subset_univ big
    linarith

/-! ### U8 and the invariance of the clipped core -/

/-- Eventually `2 L^{1/5} < L^{0.27}` and `exp(L^{0.46}) ≤ x^{c/T^{20}}`. -/
lemma eventually_band_lt_and_le_slot {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x ∧
      2 * Real.log x ^ᵣ (1 / 5) < Real.log x ^ᵣ 0.27 ∧
      Real.exp (Real.log x ^ᵣ 0.46) ≤ x ^ (c / Real.log (Real.log x) ^ 20) := by
  have h₁ := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.07) |>.comp Real.tendsto_log_atTop
  have h₂ := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.14) |>.comp Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 3, h₁.eventually_gt_atTop 2,
    h₂.eventually_ge_atTop ((50 : ℝ) ^ 20 / c), eventually_gt_atTop 0] with x hL h₁ h₂ hx0
  simp only [Function.comp_apply] at h₁ h₂
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right h₁ <| by positivity) <| by rw [← Real.rpow_add hL0]; norm_num
  · set T := Real.log L
    have hT0' : 0 < T := Real.log_pos <| by linarith
    -- `T ≤ 50 L^{0.02}`, so `T²⁰ L^{0.46} ≤ 50²⁰ L^{0.86} ≤ c L`
    have hT : T ≤ 50 * L ^ᵣ 0.02 := by
      exact le_of_le_of_eq (Real.log_le_rpow_div hL0.le (by norm_num : (0 : ℝ) < 0.02)) <| by ring
    have hT20 : T ^ 20 ≤ 50 ^ 20 * L ^ᵣ 0.4 := le_of_le_of_eq (pow_le_pow_left₀ hT0'.le hT 20) <| by
          rw [mul_pow, ← Real.rpow_mul_natCast hL0.le]
          norm_num
    have key : T ^ 20 * L ^ᵣ 0.46 ≤ c * L := by
      have hc' : (50 : ℝ) ^ 20 ≤ c * L ^ᵣ 0.14 := by
        rw [div_le_iff₀ hc] at h₂
        linarith
      calc _ ≤ c * L ^ᵣ 0.14 * L ^ᵣ 0.4 * L ^ᵣ 0.46 :=
          le_trans (mul_le_mul_of_nonneg_right hT20 <| by positivity) <| by gcongr
        _ = _ := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
            norm_num
    rw [Real.rpow_def_of_pos hx0, Real.exp_le_exp, mul_div_assoc', le_div_iff₀ <| pow_pos hT0' 20]
    linarith

/-- **U8.** Eventually, for an active prime `p` and every `n`, `F(p n) = F(n)`: active
primes lie above the bands and below the slots. -/
theorem eventually_centeredCore_mul_prime (q c₀ C₀ vlo vhi alo ahi : ℝ) (K₀ : ℕ) (CN c : ℝ)
    (d : ℕ) (hahi : ahi < 1 / 5) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
          ∀ p ∈ Finset.univ.biUnion P, ∀ n : ℕ,
            centeredCore x q a u v Bc (p * n) = centeredCore x q a u v Bc n := by
  filter_upwards [eventually_band_lt_and_le_slot hc, eventually_gt_atTop 1]
    with x ⟨hL, hband, hslot⟩ hx1 ι _ _ P big hadm r a u v Bc ha hu p hp n
  obtain ⟨-, hP, -, -⟩ := groupAdmissible_facts hL hadm
  obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
  obtain ⟨hpr, hp₁, hp₂⟩ := hP g p hpg
  -- `p` is no band prime
  have hnb : ∀ i, p ∉ band x (a i) := by
    intro i hpb
    unfold band at hpb
    obtain ⟨hpb, -⟩ := mem_filter.1 hpb
    have h₂ : (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a i) :=
      Nat.le_floor_iff (Real.exp_pos _).le |>.1 (mem_Icc.1 hpb).2
    have hai : Real.log x ^ a i ≤ Real.log x ^ᵣ (1 / 5) :=
      Real.rpow_le_rpow_of_exponent_le hL <| by linarith [(ha.2.1 i).2]
    have := hp₁.trans h₂
    rw [Real.exp_le_exp] at this
    linarith
  -- `p` lies below every slot
  have hpu := fun i =>
    hp₂.trans <| hslot.trans <| Real.rpow_le_rpow_of_exponent_le hx1.le <| hu.1 i
  unfold centeredCore markedWeight
  rw [TypeII.slotCount_prime_mul u v Bc hpr hpu]
  simp_rw [TypeII.primeCount_prime_mul (fun q hq => TypeII.band_prime hq) hpr <| hnb _]

/-- The clipped core is invariant under the active primes. -/
lemma coreAdmissible_mul_prime {B₀ x : ℝ} {ι : Type} [Fintype ι] {P : ι → Finset ℕ}
    {G : ℕ → ℝ} (hG : CoreAdmissible B₀ x P G) (hprime : ∀ g, ∀ p ∈ P g, p.Prime) :
    ∀ p ∈ Finset.univ.biUnion P, ∀ n, G (p * n) = G n := by
  intro p hp n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  obtain ⟨g, -, hpg⟩ := mem_biUnion.1 hp
  have hpr := hprime g p hpg
  rw [hG.1 <| p * n, hG.1 n]
  congr 1
  refine Nat.eq_of_factorization_eq (stripPrimes_ne_zero _ _) (stripPrimes_ne_zero _ _)
    fun r => ?_
  rw [factorization_stripPrimes, factorization_stripPrimes, Finsupp.filter_apply,
    Finsupp.filter_apply, Nat.factorization_mul hpr.ne_zero hn.ne']
  by_cases hr : r ∈ Finset.univ.biUnion P
  · simp [hr]
  · have hrp : r ≠ p := fun h => hr <| h ▸ hp
    simp [hr, Nat.Prime.factorization hpr, hrp.symm]

end

/-!
# The stripping bijection

Lemma G4 of `blueprint/two_sided_correlation.md` §4.3, for the cutoff pairing `Π^Ψ` of a
pattern with free slots `C g ⊆ Fin J` (PD §6.2, (6.14)–(6.15); WD §5.2). The encoding:

* the *shared* labels `s ∈ auxLabels P (sharedSlots C)`: a prime of `P g` in each shared slot
  `i ∉ C g` of the first `J`, and `1` in the free slots;
* the *unshared* part `l ∈ unsharedLists P C`: a prime of `P g` in each slot of
  `unsharedSlots C g` (the free slots, `castSucc`, and the final one), and `1` elsewhere;
* `merge C s l` is the list with `l` in the unshared slots and `s` in the shared ones; it is a
  bijection from shared labels and unshared parts onto all lists (`sum_allLists_eq`).

With `D_R = sharedProduct C s`, the cutoff pairing becomes a sum over the auxiliary labels
`a`, the shared labels `s`, the unshared parts `l, l'` of the source and the target, and the
stripped position `w = n / D_R` (`physSum_eq_sum_strip`); the target list shares `s`.
-/

/-! ### Slots and lists -/

section
open Finset
variable {ι : Type} {J : ℕ}

/-- The shared slots `{i : i ∉ C g}` of group `g` among the first `J`. -/
def sharedSlots (C : ι → Finset (Fin J)) (g : ι) : Finset <| Fin J :=
  univ \ C g

/-- A slot of the first `J` is unshared exactly when it is free. -/
lemma castSucc_mem_unsharedSlots {C : ι → Finset (Fin J)} {g : ι} {i : Fin J} :
    i.castSucc ∈ unsharedSlots C g ↔ i ∈ C g := by
  simp [unsharedSlots, Fin.castSucc_ne_last]

section
variable (C : ι → Finset (Fin J))

/-- The final slot is unshared. -/
lemma last_mem_unsharedSlots (g : ι) :
    Fin.last J ∈ unsharedSlots C g :=
  mem_insert_self _ _

/-- The list with unshared part `l` and shared labels `s`. -/
def merge (s : ι → Fin J → ℕ) (l : ι → Fin (J + 1) → ℕ) :
    ι → Fin (J + 1) → ℕ :=
  fun g j => if j ∈ unsharedSlots C g then l g j else (Fin.snoc (s g) 1 : Fin (J + 1) → ℕ) j

variable (p : ι → Fin (J + 1) → ℕ)

/-- The shared labels of a list, `1` in the free slots. -/
def shared : ι → Fin J → ℕ :=
  fun g i => if i ∈ C g then 1 else p g i.castSucc

/-- The unshared part of a list, padded with `1`. -/
def pad : ι → Fin (J + 1) → ℕ :=
  fun g j => if j ∈ unsharedSlots C g then p g j else 1

end

section
variable {C : ι → Finset (Fin J)}

section
variable {s : ι → Fin J → ℕ} {l : ι → Fin (J + 1) → ℕ} {g : ι}

/-- A merged list carries its unshared part in the unshared slots. -/
lemma merge_of_mem {j : Fin <| J + 1} (hj : j ∈ unsharedSlots C g) : merge C s l g j = l g j :=
  ite_eq_left hj

/-- A merged list carries its shared labels in the shared slots. -/
lemma merge_castSucc_of_notMem {i : Fin J} (hi : i ∉ C g) :
    merge C s l g i.castSucc = s g i := by
  rw [merge, ite_eq_right fun h => hi <| castSucc_mem_unsharedSlots.1 h, Fin.snoc_castSucc]

end

/-- A slot outside `unsharedSlots C g` is `i.castSucc` for a shared `i`. -/
lemma exists_castSucc_of_notMem {g : ι} {j : Fin <| J + 1}
    (hj : j ∉ unsharedSlots C g) : ∃ i, i ∉ C g ∧ j = i.castSucc := by
  induction j using Fin.lastCases with
  | last => exact absurd (last_mem_unsharedSlots C g) hj
  | cast i => exact ⟨i, fun h => hj <| castSucc_mem_unsharedSlots.2 h, rfl⟩

end

/-- A list is the merge of its shared labels and its unshared part. -/
lemma merge_shared_pad (C : ι → Finset (Fin J)) (p : ι → Fin (J + 1) → ℕ) :
    merge C (shared C p) (pad C p) = p := by
  funext g j
  by_cases hj : j ∈ unsharedSlots C g
  · rw [merge_of_mem hj, pad, ite_eq_left hj]
  · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj
    rw [merge_castSucc_of_notMem hi, shared, ite_eq_right hi]

variable [Fintype ι] [DecidableEq ι]

section
variable (P : ι → Finset ℕ)

/-- All lists of primes of the groups in `M` slots. -/
noncomputable def allLists (M : ℕ) : Finset (ι → Fin M → ℕ) :=
  Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => P g

/-- The unshared parts: a prime of `P g` in each unshared slot, `1` elsewhere. -/
noncomputable def unsharedLists (C : ι → Finset (Fin J)) :
    Finset (ι → Fin (J + 1) → ℕ) :=
  Fintype.piFinset fun g => Fintype.piFinset fun j =>
    if j ∈ unsharedSlots C g then P g else {1}

end

/-- The shared product `D_R = ∏_g ∏_{i ∉ C g} s_{g,i}`. -/
def sharedProduct (C : ι → Finset (Fin J)) (s : ι → Fin J → ℕ) : ℕ :=
  ∏ g, ∏ i ∈ sharedSlots C g, s g i

section
variable {P : ι → Finset ℕ}

/-- Membership in `unsharedLists`, slot by slot. -/
lemma mem_unsharedLists {C : ι → Finset (Fin J)}
    {l : ι → Fin (J + 1) → ℕ} :
    l ∈ unsharedLists P C ↔ ∀ g j, l g j ∈ if j ∈ unsharedSlots C g then P g else {1} := by
  simp only [unsharedLists, Fintype.mem_piFinset]

/-- Membership in `allLists`, slot by slot. -/
lemma mem_allLists {M : ℕ} {p : ι → Fin M → ℕ} :
    p ∈ allLists P M ↔ ∀ g j, p g j ∈ P g := by
  simp only [allLists, Fintype.mem_piFinset]

variable {C : ι → Finset (Fin J)}

section
variable {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C)) {g : ι} {i : Fin J}
include hs

/-- Shared labels are `1` in the free slots. -/
lemma eq_one_of_mem_sharedLabels (hi : i ∈ C g) : s g i = 1 := by
  have := mem_auxLabels.1 hs g i
  rwa [ite_eq_right <| by simp [sharedSlots, hi], mem_singleton] at this

/-- Shared labels lie in `P g` in the shared slots. -/
lemma mem_of_mem_sharedLabels (hi : i ∉ C g) : s g i ∈ P g := by
  have := mem_auxLabels.1 hs g i
  rwa [ite_eq_left <| by simp [sharedSlots, hi]] at this

end

section
variable {l : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) {g : ι} {j : Fin <| J + 1}
include hl

/-- Unshared parts are `1` in the shared slots. -/
lemma eq_one_of_mem_unsharedLists (hj : j ∉ unsharedSlots C g) : l g j = 1 := by
  have := mem_unsharedLists.1 hl g j
  rwa [ite_eq_right hj, mem_singleton] at this

/-- Unshared parts lie in `P g` in the unshared slots. -/
lemma mem_of_mem_unsharedLists (hj : j ∈ unsharedSlots C g) : l g j ∈ P g := by
  have := mem_unsharedLists.1 hl g j
  rwa [ite_eq_left hj] at this

end

variable {s : ι → Fin J → ℕ}

/-- The unshared part of a merged list. -/
lemma pad_merge
    {l : ι → Fin (J + 1) → ℕ} (hl : l ∈ unsharedLists P C) : pad C (merge C s l) = l := by
  funext g j
  by_cases hj : j ∈ unsharedSlots C g
  · rw [pad, ite_eq_left hj, merge_of_mem hj]
  · rw [pad, ite_eq_right hj, eq_one_of_mem_unsharedLists hl hj]

/-- The shared labels of a merged list. -/
lemma shared_merge
    (hs : s ∈ auxLabels P (sharedSlots C)) (l : ι → Fin (J + 1) → ℕ) :
    shared C (merge C s l) = s := by
  funext g i
  by_cases hi : i ∈ C g
  · rw [shared, ite_eq_left hi, eq_one_of_mem_sharedLabels hs hi]
  · rw [shared, ite_eq_right hi, merge_castSucc_of_notMem hi]

end

/-- **G4, the lists.** Summing over all lists is summing over the shared labels and the
unshared parts. -/
lemma sum_allLists_eq {R : Type*} [AddCommMonoid R] (P : ι → Finset ℕ)
    (C : ι → Finset (Fin J)) (f : (ι → Fin (J + 1) → ℕ) → R) :
    ∑ p ∈ allLists P <| J + 1, f p =
      ∑ s ∈ auxLabels P <| sharedSlots C, ∑ l ∈ unsharedLists P C, f (merge C s l) := by
  rw [← sum_product (f := fun sl : (ι → Fin J → ℕ) × (ι → Fin (J + 1) → ℕ) =>
    f <| merge C sl.1 sl.2)]
  refine sum_nbij' (fun p => (shared C p, pad C p)) (fun sl => merge C sl.1 sl.2) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_allLists] at hp
    refine (mem_product.2 ⟨mem_auxLabels.2 fun g i => ?_,
      mem_unsharedLists.2 fun g j => ?_⟩)
    · dsimp only
      by_cases hi : i ∈ C g
      · rw [ite_eq_right <| by simp [sharedSlots, hi], shared, ite_eq_left hi]
        exact mem_singleton_self 1
      · rw [ite_eq_left <| by simp [sharedSlots, hi], shared, ite_eq_right hi]
        exact hp g _
    · dsimp only
      by_cases hj : j ∈ unsharedSlots C g
      · rw [ite_eq_left hj, pad, ite_eq_left hj]
        exact hp g j
      · rw [ite_eq_right hj, pad, ite_eq_right hj]
        exact mem_singleton_self 1
  · rintro ⟨s, l⟩ hsl
    obtain ⟨hs, hl⟩ := mem_product.1 hsl
    refine mem_allLists.2 fun g j => ?_
    by_cases hj : j ∈ unsharedSlots C g
    · rw [merge_of_mem hj]
      exact mem_of_mem_unsharedLists hl hj
    · obtain ⟨i, hi, rfl⟩ := exists_castSucc_of_notMem hj
      rw [merge_castSucc_of_notMem hi]
      exact mem_of_mem_sharedLabels hs hi
  · intro p _
    exact merge_shared_pad C p
  · rintro ⟨s, l⟩ hsl
    obtain ⟨hs, hl⟩ := mem_product.1 hsl
    exact Prod.ext (shared_merge hs l) <| pad_merge hl
  · intro p _
    simp only [merge_shared_pad]

section
variable {P : ι → Finset ℕ}

/-- The shared labels are determined by the shared slots of their merges. -/
lemma eq_of_merge_castSucc {C : ι → Finset (Fin J)}
    {s s' : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
    (hs' : s' ∈ auxLabels P (sharedSlots C)) {l l' : ι → Fin (J + 1) → ℕ}
    (h : ∀ g, ∀ i, i ∉ C g → merge C s' l' g i.castSucc = merge C s l g i.castSucc) :
    s' = s := by
  funext g i
  by_cases hi : i ∈ C g
  · rw [eq_one_of_mem_sharedLabels hs hi, eq_one_of_mem_sharedLabels hs' hi]
  · have := h g i hi
    rwa [merge_castSucc_of_notMem hi, merge_castSucc_of_notMem hi] at this

variable (hprime : ∀ g, ∀ p ∈ P g, p.Prime) (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h))
  {C : ι → Finset (Fin J)} {s : ι → Fin J → ℕ} (hs : s ∈ auxLabels P (sharedSlots C))
include hprime hs

include hdisj in
/-- Shared labels of distinct primes in disjoint groups: their product divides every common
multiple. -/
lemma sharedProduct_dvd (hinj : ∀ g, Set.InjOn (s g) <| sharedSlots C g) {n : ℕ}
    (hdvd : ∀ g, ∀ i ∈ sharedSlots C g, s g i ∣ n) : sharedProduct C s ∣ n := by
  have hmem : ∀ g, ∀ i ∈ sharedSlots C g, s g i ∈ P g := fun g i hi =>
    mem_of_mem_sharedLabels hs <| by simpa [sharedSlots] using hi
  have himg := prod_image (s := univ.sigma <| sharedSlots C) (g := fun x => s x.1 x.2)
    (f := fun q : ℕ => q)
  rw [sharedProduct, prod_sigma', ← himg]
  · refine prod_primes_dvd n (fun q hq => ?_) fun q hq => ?_
    · obtain ⟨⟨g, i⟩, hx, rfl⟩ := mem_image.1 hq
      exact hprime g _ (hmem g i (mem_sigma.1 hx).2) |>.prime
    grind
  · rintro ⟨g, i⟩ hx ⟨g', i'⟩ hy heq
    have hx' := mem_sigma.1 (mem_coe.1 hx) |>.2
    have hy' := mem_sigma.1 (mem_coe.1 hy) |>.2
    simp only at heq
    obtain rfl : g = g' := by
      by_contra hne
      exact disjoint_left.1 (hdisj g g' hne) (hmem g i hx') <| heq ▸ hmem g' i' hy'
    have : i = i' := hinj g hx' hy' heq
    rw [this]

/-- Shared labels have a positive product. -/
lemma sharedProduct_pos :
    0 < sharedProduct C s :=
  prod_pos fun g _ => prod_pos fun i hi =>
    hprime g _ (mem_of_mem_sharedLabels hs <| by simpa [sharedSlots] using hi) |>.pos

end

/-- Reindexing the positions `n ∈ [1, N]` that are multiples of `D` by `n = D w`. -/
lemma sum_Icc_eq_sum_mul {R : Type*} [AddCommMonoid R] {D N : ℕ} (hD : 0 < D) (f : ℕ → R)
    (hf : ∀ n, f n ≠ 0 → D ∣ n) :
    ∑ n ∈ Icc 1 N, f n = ∑ w ∈ Icc 1 N, if D * w ≤ N then f <| D * w else 0 := by
  symm
  rw [← sum_filter, ← sum_image fun w₁ _ w₂ _ h => Nat.eq_of_mul_eq_mul_left hD h]
  refine sum_subset (fun n hn => ?_) fun n hn hn' => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hn
    obtain ⟨hw, hwN⟩ := mem_filter.1 hw
    exact mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 <| Nat.mul_ne_zero hD.ne' <| by
      grind, hwN⟩
  · by_contra h
    obtain ⟨w, rfl⟩ := hf _ h
    refine hn' <| mem_image.2 ⟨w, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, mem_Icc.1 hn |>.2⟩, rfl⟩
    · grind
    · exact Nat.le_mul_of_pos_left w hD |>.trans (mem_Icc.1 hn).2

/-! ### The cutoff pairing over all lists -/

section
variable (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
  (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (F G : ℕ → ℝ)
  (Ψ : ℝ → ℝ)

/-- The value of a summand of the cutoff pairing at source `(n, p)`, target list `p'` and
auxiliary labels `a`. -/
noncomputable def physValue (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    ℂ :=
  ((∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) *
      (∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹) *
      (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1) : ℝ) : ℂ) * K p p' a *
    ((Ψ (n / (x * edgeProduct C p a)) / n * F n * G (n + edgeProduct C p a) *
      q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
      q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) - (J + 1) * Fintype.card ι) : ℝ) : ℂ)

/-- The cutoff pairing `Π^Ψ_C` (`cutoffPairing` of `Graph/Insertion.lean`), restated. -/
noncomputable def physSum : ℂ :=
  ∑ n ∈ Icc 1 ⌊x ^ 2⌋₊, ∑ p ∈ physicalLists P (J + 1) n, ∑ a ∈ auxLabels P C,
    ∑ p' ∈ physicalLists P (J + 1) (n + edgeProduct C p a) |>.filter fun p' =>
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j,
      physValue x q₀ P C K F G Ψ n p p' a

end

/-- The conditions on a summand of the cutoff pairing: physical source and target lists, the
target sharing the source labels outside `C`, and the ban. -/
def PhysCond (C : ι → Finset (Fin J)) (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ)
    (a : ι → Fin J → ℕ) : Prop :=
  (∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n) ∧
    (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
    ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
      ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j

open Classical in
/-- A summand of the cutoff pairing over all lists, `0` off its support. -/
noncomputable def physTerm (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) :
    ℂ :=
  if PhysCond C n p p' a then physValue x q₀ P C K F G Ψ n p p' a else 0

/-- The cutoff pairing sums `physTerm` over all lists. -/
lemma physSum_eq_sum_allLists (x q₀ : ℝ) (P : ι → Finset ℕ) (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) :
    physSum x q₀ P C K F G Ψ =
      ∑ n ∈ Icc 1 ⌊x ^ 2⌋₊, ∑ p ∈ allLists P <| J + 1, ∑ a ∈ auxLabels P C,
        ∑ p' ∈ allLists P <| J + 1, physTerm x q₀ P C K F G Ψ n p p' a := by
  unfold physSum physicalLists allLists
  refine sum_congr rfl fun n _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : ∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun a _ => ?_
    rw [filter_filter, sum_filter]
    refine sum_congr rfl fun p' _ => ?_
    unfold physTerm PhysCond
    by_cases hp' : (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j
    · simp [*]
    grind
  · rw [ite_eq_right hp]
    exact (sum_eq_zero fun a _ => sum_eq_zero fun p' _ =>
      ite_eq_right fun h => hp h.1).symm

/-- **G4 (stripping bijection, exact).** The cutoff pairing is a sum over the auxiliary labels
`a`, the shared labels `s`, the unshared parts `l, l'` of source and target and the stripped
position `w`, at the source position `n = D_R w` and the lists `merge C s l`, `merge C s l'`. -/
theorem physSum_eq_sum_strip (x q₀ : ℝ) {P : ι → Finset ℕ}
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime) (hdisj : ∀ g h, g ≠ h → Disjoint (P g) (P h))
    (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ)
    (F G : ℕ → ℝ) (Ψ : ℝ → ℝ) :
    physSum x q₀ P C K F G Ψ =
      ∑ a ∈ auxLabels P C, ∑ s ∈ auxLabels P <| sharedSlots C, ∑ l ∈ unsharedLists P C,
        ∑ l' ∈ unsharedLists P C, ∑ w ∈ Icc 1 ⌊x ^ 2⌋₊,
          if sharedProduct C s * w ≤ ⌊x ^ 2⌋₊ then
            physTerm x q₀ P C K F G Ψ (sharedProduct C s * w) (merge C s l) (merge C s l') a
          else 0 := by
  set T := physTerm x q₀ P C K F G Ψ
  rw [physSum_eq_sum_allLists, sum_comm, sum_congr rfl fun p _ => sum_comm,
    sum_congr rfl fun p _ => sum_congr rfl fun a _ => sum_comm, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_allLists_eq P C]
  refine sum_congr rfl fun s hs => sum_congr rfl fun l _ => ?_
  rw [sum_allLists_eq P C, sum_eq_single_of_mem s hs]
  · refine sum_congr rfl fun l' _ => ?_
    refine sum_Icc_eq_sum_mul (sharedProduct_pos hprime hs) _ fun n hn => ?_
    have hc : PhysCond C n (merge C s l) (merge C s l') a := by
      by_contra hc
      exact hn <| ite_eq_right hc
    refine sharedProduct_dvd hprime hdisj hs (fun g i hi j hj hij => ?_) fun g i hi => ?_
    · have hi' : i ∉ C g := by simpa [sharedSlots] using hi
      have hj' : j ∉ C g := by simpa [sharedSlots] using hj
      exact Fin.castSucc_injective _ <| hc.1 g |>.1 (a₁ := i.castSucc) (a₂ := j.castSucc)
        <| by rw [merge_castSucc_of_notMem hi', merge_castSucc_of_notMem hj']; exact hij
    · have hi' : i ∉ C g := by simpa [sharedSlots] using hi
      have := hc.1 g |>.2 i.castSucc
      rwa [merge_castSucc_of_notMem hi'] at this
  · intro s' hs' hne
    refine sum_eq_zero fun l' _ => sum_eq_zero fun n _ => ite_eq_right fun hc => hne ?_
    exact eq_of_merge_castSucc hs hs' fun g i hi => hc.2.2 g |>.1 i hi

end

/-!
# Label masses

Labels `a ∈ auxLabels P S` (a prime of `P g` in each slot of `S g`, `1` elsewhere) carry the
product mass `labelMass P S a = ∏_g ∏_{i ∈ S g} μ_g(a_{g,i})`, `μ_g(p) = 1/(V_g p)`, of total
mass `1` (both in `Setup.lean`). It is a product measure (`sum_auxLabels_prod`). Its one- and
two-slot marginals bound the suppressed restrictions of S4 (blueprint §4.4):

* a label in a given slot satisfies `Q` with mass `∑_{p ∈ P_g, Q p} μ_g(p)`
  (`sum_labelMass_mul_ite`);
* two given slots of a group coincide with mass `∑_p μ_g(p)²` (`sum_labelMass_mul_ite_eq`).
-/

open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ℕ}

section
variable (P : ι → Finset ℕ) (S : ι → Finset (Fin J))

/-- The factor of the label mass at one slot. -/
noncomputable def slotMass (g : ι) (i : Fin J)
    (v : ℕ) : ℝ :=
  if i ∈ S g then (harmonicMass (P g) * v)⁻¹ else 1

omit [DecidableEq ι] in
/-- The label mass is a product over all slots. -/
lemma labelMass_eq_prod (a : ι → Fin J → ℕ) :
    labelMass P S a = ∏ g, ∏ i, slotMass P S g i (a g i) := by
  exact prod_congr rfl fun g _ => Fintype.prod_ite_mem (S g) _ |>.symm

/-- The label mass is a product measure. -/
lemma sum_auxLabels_prod (f : ι → Fin J → ℕ → ℝ) :
    ∑ a ∈ auxLabels P S, ∏ g, ∏ i, f g i (a g i) =
      ∏ g, ∏ i, ∑ v ∈ (if i ∈ S g then P g else {1}), f g i v := by
  unfold auxLabels
  calc _ = _ := prod_univ_sum _ _ |>.symm
    _ = _ := prod_congr rfl fun g _ => prod_univ_sum _ _ |>.symm

end

variable {P : ι → Finset ℕ} (hV : ∀ g, harmonicMass (P g) ≠ 0) (S : ι → Finset (Fin J))
include hV

omit [Fintype ι] [DecidableEq ι] in
/-- Each slot has mass `1`. -/
lemma sum_slotMass (g : ι) (i : Fin J) :
    ∑ v ∈ (if i ∈ S g then P g else {1}), slotMass P S g i v = 1 := by
  unfold slotMass
  by_cases hi : i ∈ S g
  · simp only [hi, ite_true, mul_inv]
    rw [← mul_sum]
    rw [show ∑ p ∈ P g, (p : ℝ)⁻¹ = harmonicMass (P g) by simp [harmonicMass]]
    exact inv_mul_cancel₀ <| hV g
  · simp [hi]

variable {g₀ : ι}

/-- The mass of the labels equal to `p` in the slots `R ⊆ S g₀` is `μ_{g₀}(p)^{|R|}`. -/
lemma sum_labelMass_mul_prod_ite {R : Finset <| Fin J} (hR : R ⊆ S g₀) {p : ℕ}
    (hp : p ∈ P g₀) :
    ∑ a ∈ auxLabels P S, labelMass P S a * ∏ i ∈ R, (if a g₀ i = p then 1 else 0) =
      (harmonicMass (P g₀) * p)⁻¹ ^ R.card := by
  set e : ι → Fin J → ℕ → ℝ := fun g i v =>
    if g = g₀ ∧ i ∈ R then (if v = p then 1 else 0) else 1
  have hprod : ∀ a : ι → Fin J → ℕ,
      ∏ i ∈ R, (if a g₀ i = p then (1 : ℝ) else 0) = ∏ g, ∏ i, e g i (a g i) := by
    intro a
    rw [Fintype.prod_eq_single g₀ fun g hg => prod_eq_one fun i _ => by simp [e, hg],
      ← Fintype.prod_ite_mem R]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ R <;> simp [e, hi]
  simp_rw [hprod, labelMass_eq_prod, ← prod_mul_distrib]
  rw [sum_auxLabels_prod P S fun g i v => slotMass P S g i v * e g i v,
    Fintype.prod_eq_single g₀ fun g hg => prod_eq_one fun i _ => by
    simp only [e, hg, false_and, ite_false, mul_one]; exact sum_slotMass hV S g i,
    ← prod_const, ← Fintype.prod_ite_mem R]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R
  · simp only [hi, ite_true, e, and_self, mul_ite, mul_one, mul_zero]
    rw [ite_eq_left <| hR hi, sum_ite_eq' (P g₀) p, ite_eq_left hp, slotMass, ite_eq_left <| hR hi]
  · simp only [hi, ite_false, e, and_false, mul_one]
    exact sum_slotMass hV S g₀ i

/-- The mass of the labels satisfying `Q` in one slot `i₀ ∈ S g₀`. -/
lemma sum_labelMass_mul_ite {i₀ : Fin J} (hi₀ : i₀ ∈ S g₀) (Q : ℕ → Prop)
    [DecidablePred Q] :
    ∑ a ∈ auxLabels P S, labelMass P S a * (if Q <| a g₀ i₀ then 1 else 0) =
      ∑ p ∈ P g₀ |>.filter Q, (harmonicMass (P g₀) * p)⁻¹ := by
  have hsplit : ∀ a ∈ auxLabels P S, (if Q <| a g₀ i₀ then (1 : ℝ) else 0) =
      ∑ p ∈ P g₀ |>.filter Q, ∏ i ∈ {i₀}, (if a g₀ i = p then 1 else 0) := by
    intro a ha
    have hmem : a g₀ i₀ ∈ P g₀ := by
      have := mem_auxLabels.1 ha g₀ i₀
      rwa [ite_eq_left hi₀] at this
    simp only [prod_singleton]
    rw [sum_ite_eq]
    by_cases hQ : Q (a g₀ i₀)
    · grind
    · grind
  rw [sum_congr rfl fun a ha => by rw [hsplit a ha], sum_congr rfl fun a _ => mul_sum _ _ _,
    sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_labelMass_mul_prod_ite hV S (singleton_subset_iff.2 hi₀) (mem_filter.1 hp).1,
    card_singleton, pow_one]

/-- The mass of the labels coinciding in two slots `i₀ ≠ j₀` of `S g₀`. -/
lemma sum_labelMass_mul_ite_eq {i₀ j₀ : Fin J} (hi₀ : i₀ ∈ S g₀) (hj₀ : j₀ ∈ S g₀)
    (hij : i₀ ≠ j₀) :
    ∑ a ∈ auxLabels P S, labelMass P S a * (if a g₀ i₀ = a g₀ j₀ then 1 else 0) =
      ∑ p ∈ P g₀, (harmonicMass (P g₀) * p)⁻¹ ^ 2 := by
  have hsplit : ∀ a ∈ auxLabels P S, (if a g₀ i₀ = a g₀ j₀ then (1 : ℝ) else 0) =
      ∑ p ∈ P g₀, ∏ i ∈ {i₀, j₀}, (if a g₀ i = p then 1 else 0) := by
    intro a ha
    have hmem : a g₀ j₀ ∈ P g₀ := by
      have := mem_auxLabels.1 ha g₀ j₀
      rwa [ite_eq_left hj₀] at this
    simp only [prod_pair hij, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left hmem]
  rw [sum_congr rfl fun a ha => by rw [hsplit a ha], sum_congr rfl fun a _ => mul_sum _ _ _,
    sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_labelMass_mul_prod_ite hV S (by
    grind) hp, card_pair hij]

end Erdos408.TwoSided.Restore
