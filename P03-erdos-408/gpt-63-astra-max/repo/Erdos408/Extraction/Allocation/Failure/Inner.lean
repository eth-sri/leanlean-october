module

public import Erdos408.Extraction.Allocation.Failure.USide
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# The `v`-side: the candidate part of `v`

The `u`-side model of a group `g` at the candidate part `d = v_P` is
`1 - α_g(d) (μ_g - e₂,g)`, where `α_g(d) = θ c₁ W_g(d) / V_g`. It lies in
`[0, 1]`, and when exactly one prime of `g` divides `d` it is at most
`1 - θ c₁ / 5`: then `W_g(d) = 1/V_g`, and the model mass `μ_g` of the other
primes of `g` is at least `2/5`.

The candidate part ranges over the `P`-factored `d`, weighted by `1/d`. The
weight is multiplicative over the disjoint groups, so the sum factors into
local sums, and the local sum of a group of the family loses a fixed fraction:
`∑_{d} [no lone prime in g] / d ≤ ∏_{p ∈ g} (1 - 1/p)⁻¹ - V_g`.
-/

@[expose] public noncomputable section

namespace Erdos408

section
open Finset

/-- The `u`-side coefficient `α_g(d) = θ c₁ W_g(d) / V_g` of a group. -/
def sideAlpha (c₁ : ℝ) (g : Finset ℕ) (d : ℕ) : ℝ :=
  chernoffTheta * c₁ * markedWeight {g} (1 / 2) id d / harmonicMass g

section
variable (g : Finset ℕ) (c : ℕ)

/-- The `u`-side model mass `μ_g - e₂,g` of a group, with `π = [p ∤ c] / (p - 1)`. -/
def sideModel : ℝ :=
  ∑ p ∈ g, modelWeight c p - ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p

/-- The absolute `u`-side model mass `μ_g + e₂,g` of a group. -/
def sideModelAbs : ℝ :=
  ∑ p ∈ g, modelWeight c p + ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p

end

/-- The facts about one group used on the `v`-side. -/
structure SideGroup (g : Finset ℕ) : Prop where
  mass_ge : 1 / 2 ≤ harmonicMass g
  mass_le : harmonicMass g ≤ 4 / 5
  prime : ∀ p ∈ g, p.Prime
  large : ∀ p ∈ g, 100 ≤ p

section Group
variable {g : Finset ℕ} (hg : SideGroup g)
include hg

section
variable (c : ℕ)

/-- `μ_g ≤ (100/99) V_g ≤ 1`. -/
lemma SideGroup.sum_modelWeight_le : ∑ p ∈ g, modelWeight c p ≤ 1 := by
  have h : ∀ p ∈ g, modelWeight c p ≤ 100 / 99 * ((1 : ℝ) / p) := by
    intro p hp
    have h100 : (100 : ℝ) ≤ p := by exact_mod_cast hg.large p hp
    unfold modelWeight
    split_ifs
    · positivity
    · rw [div_le_iff₀ <| by linarith]
      field_simp
      linarith
  calc _ ≤ _ := sum_le_sum h
    _ = 100 / 99 * harmonicMass g := by rw [← mul_sum]; rfl
  have := hg.mass_le; linarith

/-- The model weights of a group are nonnegative. -/
lemma SideGroup.modelWeight_nonneg : ∀ p ∈ g, 0 ≤ modelWeight c p :=
  fun p hp => Erdos408.modelWeight_nonneg <| hg.prime p hp

/-- `0 ≤ μ_g - e₂,g ≤ 1`, and `μ_g - e₂,g ≥ μ_g / 2`. -/
lemma SideGroup.sideModel_mem :
    0 ≤ sideModel g c ∧ sideModel g c ≤ 1 ∧ (∑ p ∈ g, modelWeight c p) / 2 ≤ sideModel g c := by
  have hμ := hg.sum_modelWeight_le c
  have hμ0 := sum_nonneg <| hg.modelWeight_nonneg c
  have he2 := sum_powersetCard_two_prod_le g <| hg.modelWeight_nonneg c
  have he20 : 0 ≤ ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p :=
    sum_nonneg fun K hK => prod_nonneg fun p hp =>
      hg.modelWeight_nonneg c p <| mem_powersetCard.1 hK |>.1 hp
  unfold sideModel
  refine ⟨by nlinarith, by linarith, by nlinarith⟩

/-- `0 ≤ μ_g + e₂,g ≤ 3/2`. -/
lemma SideGroup.sideModelAbs_le : sideModelAbs g c ≤ 3 / 2 := by
  have hμ := hg.sum_modelWeight_le c
  have hμ0 := sum_nonneg <| hg.modelWeight_nonneg c
  have he2 := sum_powersetCard_two_prod_le g <| hg.modelWeight_nonneg c
  unfold sideModelAbs
  nlinarith

end

variable {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
include hc₁ hc₁'

/-- `0 ≤ α_g(d) ≤ 1` for `0 ≤ c₁ ≤ 1/4`. -/
lemma SideGroup.sideAlpha_mem (d : ℕ) :
    0 ≤ sideAlpha c₁ g d ∧ sideAlpha c₁ g d ≤ 1 := by
  obtain ⟨h1, h2⟩ := markedWeight_half_mem hg.mass_ge d
  have hV := hg.mass_ge
  have hθ := chernoffTheta_pos
  have hθ1 := chernoffTheta_le_one
  unfold sideAlpha
  refine ⟨by positivity, ?_⟩
  rw [div_le_one <| by linarith]
  trans 1 * (1 / 4) * 2
  · gcongr
  · linarith

/-- The `u`-side model of a group lies in `[0, 1]`, and is at most `1 - θ c₁ / 5` when exactly
one prime of `g` divides `d` (with `p ∣ c ↔ p ∣ d` on `g`). -/
lemma SideGroup.one_sub_sideAlpha_mul_le {c d : ℕ}
    (hcd : ∀ p ∈ g, p ∣ c ↔ p ∣ d) :
    0 ≤ 1 - sideAlpha c₁ g d * sideModel g c ∧
      1 - sideAlpha c₁ g d * sideModel g c ≤
        1 - chernoffTheta * c₁ / 5 * (if primeCount g d = 1 then 1 else 0) := by
  obtain ⟨hα0, hα1⟩ := hg.sideAlpha_mem hc₁ hc₁' d
  obtain ⟨hm0, hm1, hm2⟩ := hg.sideModel_mem c
  refine ⟨by nlinarith, ?_⟩
  split_ifs with h1
  · -- a lone prime `p₀` of `g` divides `d`
    have hV := hg.mass_le
    have hV' := hg.mass_ge
    have hθ := chernoffTheta_pos
    have hmw : markedWeight {g} (1 / 2) id d = 1 / harmonicMass g := by
      rw [markedWeight_singleton]
      simp only [id, h1]
      norm_num
    have hα : chernoffTheta * c₁ ≤ sideAlpha c₁ g d := by
      have he : sideAlpha c₁ g d = chernoffTheta * c₁ * (1 / harmonicMass g ^ 2) := by
        unfold sideAlpha
        rw [hmw]
        field_simp
      rw [he]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [le_div_iff₀ <| by positivity]
      nlinarith
    -- `μ_g ≥ V_g - 1/p₀ ≥ 2/5`
    have hμ : 2 / 5 ≤ ∑ p ∈ g, modelWeight c p := by
      obtain ⟨p₀, hp₀⟩ := card_eq_one.1 h1
      have hp₀g : p₀ ∈ g := mem_filter.1 (hp₀ ▸ mem_singleton_self p₀) |>.1
      have hlow : ∀ p ∈ g, (1 : ℝ) / p - (if p = p₀ then (1 : ℝ) / p else 0) ≤
          modelWeight c p := by
        intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hg.prime p hp |>.two_le
        by_cases hpp : p = p₀
        · simp only [hpp, ↓reduceIte, sub_self]
          exact hg.modelWeight_nonneg c p₀ hp₀g
        · have hnd : ¬ p ∣ d := by
            intro hpd
            have : p ∈ g.filter (· ∣ d) := mem_filter.2 ⟨hp, hpd⟩
            rw [hp₀] at this
            exact hpp <| mem_singleton.1 this
          have hnc : ¬ p ∣ c := fun h => hnd <| hcd p hp |>.1 h
          simp only [hpp, ↓reduceIte, sub_zero, modelWeight, hnc]
          exact one_div_le_one_div_of_le (by linarith) <| by linarith
      have := sum_le_sum hlow
      rw [sum_sub_distrib, sum_ite_eq' g p₀, ite_eq_left hp₀g] at this
      have h100 : (100 : ℝ) ≤ p₀ := by exact_mod_cast hg.large p₀ hp₀g
      have : (1 : ℝ) / p₀ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h100
      unfold harmonicMass at hV'
      linarith
    have hm : 1 / 5 ≤ sideModel g c := by linarith
    have := mul_le_mul hα hm (by norm_num) hα0
    linarith
  · nlinarith

end Group

/-! ### Factoring over the groups -/

section
variable {𝒢 : Finset <| Finset ℕ} (hdisj : (𝒢 : Set (Finset ℕ)).PairwiseDisjoint id)
include hdisj

/-- A number whose primes lie in the disjoint groups `𝒢` is the product of its group parts. -/
lemma prod_keepPrimes_eq
    {d : ℕ} (hd : d ≠ 0) (hdP : ∀ p ∈ d.primeFactors, p ∈ 𝒢.biUnion id) :
    ∏ g ∈ 𝒢, keepPrimes g d = d := by
  refine Nat.eq_of_factorization_eq (prod_ne_zero_iff.2 fun g _ => keepPrimes_ne_zero g d) hd
    fun p => ?_
  rw [Nat.factorization_prod fun g _ => keepPrimes_ne_zero g d, Finsupp.coe_finsetSum,
    Finset.sum_apply]
  simp only [factorization_keepPrimes, Finsupp.filter_apply]
  by_cases hp : p ∈ d.primeFactors
  · obtain ⟨g₀, hg₀, hpg₀⟩ := mem_biUnion.1 <| hdP p hp
    rw [sum_eq_single g₀]
    · simp [show p ∈ g₀ from hpg₀]
    · intro g hg hne
      have : p ∉ g := fun hpg => disjoint_left.1 (hdisj hg hg₀ hne) hpg hpg₀
      simp [this]
    · exact fun h => absurd hg₀ h
  · have : d.factorization p = 0 := Finsupp.notMem_support_iff.1 <| by
      rwa [Nat.support_factorization]
    rw [this]
    exact sum_eq_zero fun g _ => by split_ifs <;> rfl

/-- Sums of products over the group parts factor: `∑_{d ∈ D} ∏_g h_g(d_g) ≤ ∏_g ∑_{m} h_g(m)`. -/
lemma sum_prod_keepPrimes_le {D : Finset ℕ}
    (hD : ∀ d ∈ D, d ≠ 0 ∧ ∀ p ∈ d.primeFactors, p ∈ 𝒢.biUnion id) (Dg : Finset ℕ → Finset ℕ)
    (hDg : ∀ d ∈ D, ∀ g ∈ 𝒢, keepPrimes g d ∈ Dg g) (h : Finset ℕ → ℕ → ℝ)
    (hh : ∀ g ∈ 𝒢, ∀ m ∈ Dg g, 0 ≤ h g m) :
    ∑ d ∈ D, ∏ g ∈ 𝒢, h g (keepPrimes g d) ≤ ∏ g ∈ 𝒢, ∑ m ∈ Dg g, h g m := by
  classical
  rw [← prod_coe_sort 𝒢 fun g => ∑ m ∈ Dg g, h g m, prod_univ_sum]
  set ι : ℕ → 𝒢 → ℕ := fun d g => keepPrimes g.1 d
  have hinj : Set.InjOn ι D := by
    intro d hd d' hd' hdd
    rw [← prod_keepPrimes_eq hdisj (hD d hd).1 (hD d hd).2,
      ← prod_keepPrimes_eq hdisj (hD d' hd').1 (hD d' hd').2, ← prod_coe_sort 𝒢,
      ← prod_coe_sort 𝒢]
    exact prod_congr rfl fun g _ => congrFun hdd g
  calc _ = ∑ κ ∈ D.image ι, ∏ g : 𝒢, h g.1 (κ g) :=
      Eq.trans (sum_congr rfl fun d _ => prod_coe_sort 𝒢 _ |>.symm) (sum_image (f := fun κ => ∏ g : 𝒢, h g.1 (κ g)) hinj).symm
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun κ hκ => ?_) fun κ hκ _ =>
          prod_nonneg fun g _ => hh g.1 g.2 _ <| Fintype.mem_piFinset.1 hκ g
        grind

end

/-- Group parts keep the primes of the group. -/
lemma primeCount_keepPrimes {g : Finset ℕ} (hg : ∀ p ∈ g, p.Prime) {d : ℕ} (hd : d ≠ 0) :
    primeCount g (keepPrimes g d) = primeCount g d := by
  unfold primeCount
  congr 1
  refine filter_congr fun p hp => ?_
  rw [hg p hp |>.dvd_iff_one_le_factorization <| keepPrimes_ne_zero g d,
    hg p hp |>.dvd_iff_one_le_factorization hd, factorization_keepPrimes,
    Finsupp.filter_apply_pos _ _ hp]

end

/-!
# Reduction to one free core factor

E6 begins with three reductions of `∑_w A_j(w + 1) F(w)`, all before any signed
expansion.

* `A_j = G_j ρ_j ≤ G_j`, since the allocation factor lies in `[0, 1]`, and the
  lower cutoff `w ≥ x/κ` is dropped.
* Chernoff: `F(w) ≤ e^{c₂ T} (Z_small(w) + Z_big(w))`, and
  `Z_F(w) = ∏_{g ∈ F} (1 - θ s_g(w)) ≤ ∏_{g ∈ F} (1 - α_g(v) ℓ(ω_g(u)))`.
* The core `G_j(v) = ∑_{e₁ ⋯ e_j = v̄} ∏ b(e_i)` is reparametrized by the
  candidate part `d = v_P` and the factors `e`, and the first factor `e₁` is
  made free: it runs over the rough `e₁ ∈ (⌊x^γ⌋, X / (r d)]` with
  `r = e₂ ⋯ e_j`. On the support `α_g(v) = α_g(d)`, as the factors carry no
  candidate prime.
-/

section
open Finset Real

/-- The weight `w(e) = 1/(D_j log e)` of a rough factor. -/
def roughWeight (x : ℝ) (j e : ℕ) : ℝ :=
  1 / (dampedDensity x j * Real.log e)

/-- The `u`-side product `Ψ_{F,d}(u) = ∏_{g ∈ F} (1 - α_g(d) ℓ(ω_g(u)))`. -/
def sideProd (c₁ : ℝ) (F : Finset <| Finset ℕ) (d u : ℕ) : ℝ :=
  ∏ g ∈ F, (1 - sideAlpha c₁ g d * ell (primeCount g u))

/-- The reduced sum over the candidate part `d`, the factors `e₂, …, e_j` and the free rough
factor `e₁`. -/
def freeFactorSum (x γ c₁ : ℝ) (j' X : ℕ) (F : Finset <| Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 X |>.filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
    ∑ e ∈ Fintype.piFinset fun _ : Fin j' => Icc 1 X,
      (∏ i, coreFactor x γ (j' + 1) (e i)) *
        ∑ a ∈ Ioc ⌊x ^ γ⌋₊ <| X / ((∏ i, e i) * d),
          (if ∀ p ∈ primesIcc 2 <| proxyCutoff x, ¬ p ∣ a then roughWeight x (j' + 1) a else 0) *
            sideProd c₁ F d (a * ((∏ i, e i) * d) - 1)

/-! ### Elementary facts -/

/-- Roughness: all prime factors exceed `Y` iff no prime `p ≤ Y` divides. -/
lemma forall_primeFactors_lt_iff {Y : ℝ} {a : ℕ} (ha : a ≠ 0) :
    (∀ p ∈ a.primeFactors, Y < p) ↔ ∀ p ∈ primesIcc 2 Y, ¬ p ∣ a := by
  constructor
  · intro h p hp hpa
    obtain ⟨hpr, -, hpY⟩ := mem_primesIcc.1 hp
    grind
  · intro h p hp
    obtain ⟨hpr, hpa, -⟩ := Nat.mem_primeFactors.1 hp
    by_contra hY
    push Not at hY
    exact h p (mem_primesIcc.2 ⟨hpr, by exact_mod_cast hpr.two_le, hY⟩) hpa

/-- The primes of `g ⊆ P` see the same divisibility in `n` and in `n_P`. -/
lemma primeCount_keepPrimes_of_subset {g P : Finset ℕ} (hgP : g ⊆ P) (hg : ∀ p ∈ g, p.Prime)
    {n : ℕ} (hn : n ≠ 0) : primeCount g (keepPrimes P n) = primeCount g n := by
  unfold primeCount
  congr 1
  refine filter_congr fun p hp => ?_
  rw [hg p hp |>.dvd_iff_one_le_factorization <| keepPrimes_ne_zero P n,
    hg p hp |>.dvd_iff_one_le_factorization hn, factorization_keepPrimes,
    Finsupp.filter_apply_pos _ _ <| hgP hp]

section
variable {c₁ : ℝ}

/-- The coefficient `α_g` only sees the primes of `g`. -/
lemma sideAlpha_congr {g : Finset ℕ} {m n : ℕ} (h : primeCount g m = primeCount g n) :
    sideAlpha c₁ g m = sideAlpha c₁ g n := by
  unfold sideAlpha
  rw [markedWeight_singleton, markedWeight_singleton]
  simp only [id, h]

variable (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
include hc₁ hc₁'

/-- `0 ≤ α_g ≤ 1` from `V_g ≥ 1/2` and `c₁ ≤ 1/4`. -/
lemma sideAlpha_mem_of_mass {g : Finset ℕ}
    (hV : 1 / 2 ≤ harmonicMass g) (d : ℕ) : 0 ≤ sideAlpha c₁ g d ∧ sideAlpha c₁ g d ≤ 1 := by
  obtain ⟨h1, h2⟩ := markedWeight_half_mem hV d
  have hθ := chernoffTheta_pos
  have hθ1 := chernoffTheta_le_one
  unfold sideAlpha
  refine ⟨by positivity, ?_⟩
  rw [div_le_one <| by linarith]
  trans 1 * (1 / 4) * 2
  · gcongr
  · linarith

/-- `Ψ_{F,d} ≥ 0`. -/
lemma sideProd_nonneg {F : Finset <| Finset ℕ}
    (hV : ∀ g ∈ F, 1 / 2 ≤ harmonicMass g) (d u : ℕ) : 0 ≤ sideProd c₁ F d u :=
  prod_nonneg fun g hg => by
    obtain ⟨h1, h2⟩ := sideAlpha_mem_of_mass hc₁ hc₁' (hV g hg) d
    have := ell_le_one <| primeCount g u
    nlinarith

end

/-- A sum over `(Fin (n + 1))`-tuples splits off the first coordinate. -/
lemma sum_piFinset_succ (I : Finset ℕ) (n : ℕ) (f : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ e ∈ Fintype.piFinset fun _ : Fin <| n + 1 => I, f e =
      ∑ a ∈ I, ∑ e' ∈ Fintype.piFinset fun _ : Fin n => I, f (Fin.cons a e') := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (S := fun _ : Fin <| n + 1 => I)
    fun _ => True
  rw [filter_true_of_mem fun _ _ => trivial, filter_true_of_mem fun _ _ => trivial] at h
  rw [h, sum_map, sum_product]
  rfl

/-! ### The reductions -/

/-- Chernoff with the depth-two bound, pointwise: `F(w) ≤ e^{c₂T} (Ψ_small(w) + Ψ_big(w))` with
`α_g` evaluated at `v = w + 1`. -/
lemma failureProb_le_sideProd {c₁ c₂ x : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hV : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g) (w : ℕ) :
    failureProb c₁ c₂ x w ≤ Real.exp (c₂ * logLog x) *
      (sideProd c₁ (smallGroups x) (w + 1) w + sideProd c₁ (bigGroups x) (w + 1) w) := by
  have hs :=
    fun g hg => successCoin_mem hc₁ hc₁' (hV g hg) w
  refine failureProb_le_exp_mul hs |>.trans <| mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  have hZ : ∀ F ⊆ candidateGroups x, ∏ g ∈ F, (1 - chernoffTheta * successCoin c₁ g w) ≤
      sideProd c₁ F (w + 1) w := by
    intro F hF
    refine prod_le_prod₀ (fun g hg => ?_) fun g hg => ?_
    · have := hs g (hF hg) |>.2
      have := chernoffTheta_le_one
      nlinarith [(hs g <| hF hg).1]
    · have hVg := hV g <| hF hg
      exact one_sub_mul_successCoin_le hc₁ (by linarith) w
  exact add_le_add (hZ _ subset_union_left) <| hZ _ subset_union_right

section
variable {x γ c₁ : ℝ}

/-- The reparametrization: `∑_{w ≤ M} G_j(w + 1) Ψ_F(w)` is at most the sum over the candidate
part `d`, the factors `e` with `d ∏ e ≤ X`, of `∏ b(e_i) Ψ_{F,d}(d ∏ e - 1)`. -/
lemma sum_proxyCore_mul_sideProd_le (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hγ : 1 ≤ x ^ γ) (hV : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g) {j : ℕ}
    (hj : 1 ≤ j) {F : Finset <| Finset ℕ} (hF : F ⊆ candidateGroups x) (M : ℕ) :
    ∑ w ∈ Icc 1 M, proxyCore x γ j (w + 1) * sideProd c₁ F (w + 1) w ≤
      ∑ d ∈ (Icc 1 (M + 1)).filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
        ∑ e ∈ Fintype.piFinset fun _ : Fin j => Icc 1 <| M + 1,
          (∏ i, coreFactor x γ j (e i)) *
            (if d * ∏ i, e i ≤ M + 1 then sideProd c₁ F d <| d * ∏ i, e i - 1 else 0) := by
  classical
  set P := candidatePrimes x
  set D := (Icc 1 (M + 1)).filter (· ∈ Nat.factoredNumbers P)
  set I := Icc 1 <| M + 1
  set f : ℕ × (Fin j → ℕ) → ℝ := fun t => (∏ i, coreFactor x γ j (t.2 i)) *
    (if t.1 * ∏ i, t.2 i ≤ M + 1 then sideProd c₁ F t.1 <| t.1 * ∏ i, t.2 i - 1 else 0)
  have hf0 : ∀ t, 0 ≤ f t := fun t => mul_nonneg
    (prod_nonneg fun i _ => coreFactor_nonneg hj hγ _)
    <| by split_ifs; exacts [sideProd_nonneg hc₁ hc₁' (fun g hg => hV g <| hF hg) _ _, le_rfl]
  have hgP : ∀ g ∈ F, g ⊆ P := fun g hg p hp => mem_biUnion.2 ⟨g, hF hg, hp⟩
  have hgpr : ∀ g ∈ F, ∀ p ∈ g, p.Prime := fun g hg p hp =>
    prime_of_mem_candidatePrimes <| hgP g hg hp
  -- the left side as a sum over pairs `(w, e)` with `e₁ ⋯ e_j = (w + 1)‾`
  set Sw := (Icc 1 M).sigma fun w => Nat.finMulAntidiag j <| stripPrimes P <| w + 1
  have hlhs : ∑ w ∈ Icc 1 M, proxyCore x γ j (w + 1) * sideProd c₁ F (w + 1) w =
      ∑ t ∈ Sw, (∏ i, coreFactor x γ j (t.2 i)) * sideProd c₁ F (t.1 + 1) t.1 := by
    rw [sum_sigma]
    refine sum_congr rfl fun w _ => ?_
    rw [proxyCore, sum_mul]
    rfl
  -- the injection `(w, e) ↦ (v_P, e)`
  set φ : (Σ _ : ℕ, Fin j → ℕ) → ℕ × (Fin j → ℕ) := fun t => (keepPrimes P <| t.1 + 1, t.2)
  have hφ : ∀ t ∈ Sw, keepPrimes P (t.1 + 1) * ∏ i, t.2 i = t.1 + 1 := by
    intro t ht
    obtain ⟨-, he⟩ := mem_sigma.1 ht
    rw [Nat.prod_eq_of_mem_finMulAntidiag he, mul_comm, stripPrimes_mul_keepPrimes P <| by omega]
  have hinj : Set.InjOn φ Sw := by
    intro t ht t' ht' h
    simp only [φ, Prod.mk.injEq] at h
    have h1 : t.1 + 1 = t'.1 + 1 := by rw [← hφ t ht, ← hφ t' ht', h.1, h.2]
    exact Sigma.ext (by omega) <| heq_of_eq h.2
  have hmaps : ∀ t ∈ Sw, φ t ∈ D ×ˢ Fintype.piFinset (fun _ : Fin j => I) := by
    intro t ht
    obtain ⟨hw, he⟩ := mem_sigma.1 ht
    have hw' := mem_Icc.1 hw
    have hkd : keepPrimes P (t.1 + 1) ∣ t.1 + 1 := ⟨stripPrimes P <| t.1 + 1, by
      rw [mul_comm, stripPrimes_mul_keepPrimes P <| by omega]⟩
    have hsd : stripPrimes P (t.1 + 1) ∣ t.1 + 1 := ⟨keepPrimes P <| t.1 + 1, by
      rw [stripPrimes_mul_keepPrimes P <| by omega]⟩
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨Nat.pos_of_ne_zero <| keepPrimes_ne_zero _ _,
      (Nat.le_of_dvd (by omega) hkd).trans <| by omega⟩, ?_⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    · exact Nat.mem_factoredNumbers_of_primeFactors_subset (keepPrimes_ne_zero _ _)
        fun p hp => mem_of_mem_primeFactors_keepPrimes hp
    · exact mem_Icc.2 ⟨Nat.pos_of_ne_zero <| Nat.ne_zero_of_mem_finMulAntidiag he i,
        (Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_finMulAntidiag he i).trans hsd)).trans
          <| by omega⟩
  have hval : ∀ t ∈ Sw, (∏ i, coreFactor x γ j (t.2 i)) * sideProd c₁ F (t.1 + 1) t.1 =
      f (φ t) := by
    intro t ht
    have h1 := hφ t ht
    have hw := (mem_Icc.1 (mem_sigma.1 ht).1).2
    simp only [f, φ, h1, show t.1 + 1 ≤ M + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    unfold sideProd
    refine prod_congr rfl fun g hg => ?_
    rw [sideAlpha_congr <| primeCount_keepPrimes_of_subset (hgP g hg) (hgpr g hg) <| by omega]
  rw [hlhs, sum_congr rfl hval, ← sum_image (f := f) hinj]
  refine (sum_le_sum_of_subset_of_nonneg (t := D ×ˢ Fintype.piFinset (fun _ : Fin j => I))
    (fun s hs => by obtain ⟨t, ht, rfl⟩ := mem_image.1 hs; exact hmaps t ht)
    fun s _ _ => hf0 s).trans <| le_of_eq ?_
  rw [sum_product]

/-- The first factor made free: the reparametrized sum is `freeFactorSum`. -/
lemma sum_tuples_eq_freeFactorSum (hγ : 0 ≤ x ^ γ) (j' X : ℕ)
    (F : Finset <| Finset ℕ) :
    ∑ d ∈ Icc 1 X |>.filter (· ∈ Nat.factoredNumbers (candidatePrimes x)),
        ∑ e ∈ Fintype.piFinset fun _ : Fin <| j' + 1 => Icc 1 X,
          (∏ i, coreFactor x γ (j' + 1) (e i)) *
            (if d * ∏ i, e i ≤ X then sideProd c₁ F d <| d * ∏ i, e i - 1 else 0) =
      freeFactorSum x γ c₁ j' X F := by
  unfold freeFactorSum
  refine sum_congr rfl fun d hd => ?_
  have hd1 := mem_Icc.1 (mem_filter.1 hd).1 |>.1
  rw [sum_piFinset_succ, sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hr1 : 1 ≤ ∏ i, e i := by
    rw [Nat.one_le_iff_ne_zero, prod_ne_zero_iff]
    exact fun i _ => by grind
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  generalize ∏ i, e i = r at hr1 ⊢
  have hrd : 0 < r * d := Nat.mul_pos (by omega) <| by omega
  rw [mul_sum]
  have hsub : Ioc ⌊x ^ γ⌋₊ (X / (r * d)) ⊆ Icc 1 X := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Ioc.1 ha
    exact mem_Icc.2 ⟨by omega, h2.trans <| Nat.div_le_self _ _⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun a ha => ?_
    obtain ⟨h1, h2⟩ := mem_Ioc.1 ha
    have hle : d * (a * r) ≤ X := by
      calc _ = _ := by ring
        _ ≤ X := Nat.le_div_iff_mul_le hrd |>.1 h2
    rw [ite_eq_left hle, show d * (a * r) - 1 = a * (r * d) - 1 by ring_nf]
    by_cases hr : ∀ p ∈ primesIcc 2 <| proxyCutoff x, ¬ p ∣ a
    · rw [coreFactor, ite_eq_left ⟨(Nat.floor_lt hγ |>.1 h1), (forall_primeFactors_lt_iff (Y := proxyCutoff x) (by omega) |>.2 hr)⟩, ite_eq_left hr, roughWeight]
      ring
    · rw [coreFactor, ite_eq_right fun h =>
          hr <| forall_primeFactors_lt_iff (by omega) |>.1 h.2, ite_eq_right hr]
      ring
  · intro a ha hna
    rw [mem_Ioc, not_and_or] at hna
    rcases hna with h | h
    · rw [coreFactor, ite_eq_right fun h' =>
          h <| Nat.floor_lt hγ |>.2 h'.1]
      ring
    · have : ¬ d * (a * r) ≤ X := by
        intro h'
        apply h
        rw [Nat.le_div_iff_mul_le hrd]
        exact le_of_eq_of_le (by ring) h'
      rw [ite_eq_right this]
      ring

end

/-- The reductions of E6: `∑_{x/κ ≤ w ≤ κ x} A_j(w + 1) F(w)` is at most `e^{c₂ T}` times the
free-factor sums of the two families. -/
theorem sum_proxyCoeff_mul_failureProb_le {x γ c₁ c₂ κ : ℝ} (hc₁ : 0 ≤ c₁) (hc₁' : c₁ ≤ 1 / 4)
    (hγ : 1 ≤ x ^ γ) (hV : ∀ g ∈ candidateGroups x, 1 / 2 ≤ harmonicMass g) (j' : ℕ) :
    ∑ w ∈ Icc 1 ⌊κ * x⌋₊ with x / κ ≤ ((w : ℕ) : ℝ),
        proxyCoeff x γ (j' + 1) (w + 1) * failureProb c₁ c₂ x w ≤
      Real.exp (c₂ * logLog x) * (freeFactorSum x γ c₁ j' (⌊κ * x⌋₊ + 1) (smallGroups x) +
        freeFactorSum x γ c₁ j' (⌊κ * x⌋₊ + 1) (bigGroups x)) := by
  set M := ⌊κ * x⌋₊
  have hj : 1 ≤ j' + 1 := by omega
  have hF0 : ∀ w, 0 ≤ failureProb c₁ c₂ x w := fun w => failureProb_nonneg <| (fun w g hg => successCoin_mem hc₁ hc₁' (hV g hg) w) w
  have hG0 := proxyCore_nonneg hj hγ
  have hAG : ∀ w, proxyCoeff x γ (j' + 1) (w + 1) ≤ proxyCore x γ (j' + 1) (w + 1) := by
    intro w
    rw [proxyCoeff_eq x γ _ <| by omega]
    exact mul_le_of_le_one_right (hG0 _) <| allocationFactor_le_one x hj _
  have hA0 : ∀ w, 0 ≤ proxyCoeff x γ (j' + 1) (w + 1) := by
    intro w
    rw [proxyCoeff_eq x γ _ <| by omega]
    exact mul_nonneg (hG0 _) <| allocationFactor_nonneg x _ _
  calc _
      ≤ _ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ =>
          mul_nonneg (hA0 w) <| hF0 w
    _ ≤ Real.exp (c₂ * logLog x) *
          (∑ w ∈ Icc 1 M, proxyCore x γ (j' + 1) (w + 1) * sideProd c₁ (smallGroups x) (w + 1) w +
            ∑ w ∈ Icc 1 M,
              proxyCore x γ (j' + 1) (w + 1) * sideProd c₁ (bigGroups x) (w + 1) w) :=
      le_of_le_of_eq (sum_le_sum fun w _ => mul_le_mul (hAG w) (failureProb_le_sideProd hc₁ hc₁' hV w)
          (hF0 w) <| hG0 _) <| by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun w _ => by ring
    _ ≤ _ := by
        gcongr
        · rw [← sum_tuples_eq_freeFactorSum <| by linarith]
          exact sum_proxyCore_mul_sideProd_le hc₁ hc₁' hγ hV hj subset_union_left M
        · rw [← sum_tuples_eq_freeFactorSum <| by linarith]
          exact sum_proxyCore_mul_sideProd_le hc₁ hc₁' hγ hV hj subset_union_right M

end

/-!
# The free-factor sum at fixed `d` and `r`

For the candidate part `d` and the product `r = e₂ ⋯ e_j` of rough factors, the
sum over the free rough factor `e₁ ∈ (A, B]` of `w(e₁) Ψ_{F,d}(e₁ r d - 1)` is
at most `S_∅ (Φ_F(d) + δ (5/2)^{|F|}) + 4 N w(A + 1) ∏_g #K_g`, where
`Φ_F(d) = ∏_{g ∈ F} (1 - θ c₁ / 5 [ω_g(d) = 1])` and `δ = 8 ε K / Π`: the
relative residue estimate (`Allocation/Failure/Sieve`) feeds the `u`-side
comparison (`Allocation/Failure/USide`), and the model of each group is bounded
on the `v`-side (`Allocation/Failure/VSide`). Since `r` is rough, a group prime
divides `r d` exactly when it divides `d`.

Also `S_∅ ≤ W (B (Π + 2ε) + N)` when `w ≤ W` on `(A, B]`, by the sifted count
with `U = ∅`; above `x^γ` one may take `W = 1/(D_j γ L)`.
-/

open Finset

/-- The `v`-side factor `Φ_F(d) = ∏_{g ∈ F} (1 - θ c₁ / 5 [ω_g(d) = 1])`. -/
def loneFactor (c₁ : ℝ) (F : Finset <| Finset ℕ) (d : ℕ) : ℝ :=
  ∏ g ∈ F, (1 - chernoffTheta * c₁ / 5 * (if primeCount g d = 1 then 1 else 0))

section
variable {F : Finset <| Finset ℕ} (hF : ∀ g ∈ F, SideGroup g) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
  (hc₁' : c₁ ≤ 1 / 4)
include hF hc₁ hc₁'

/-- The model product is at most `Φ_F(d)` when `p ∣ c ↔ p ∣ d` on the groups. -/
lemma prod_model_le_loneFactor {c d : ℕ} (hcd : ∀ g ∈ F, ∀ p ∈ g, p ∣ c ↔ p ∣ d) :
    ∏ g ∈ F, (1 - sideAlpha c₁ g d * (∑ p ∈ g, modelWeight c p -
      ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) ≤ loneFactor c₁ F d :=
  prod_le_prod₀ (fun g hg => hF g hg |>.one_sub_sideAlpha_mul_le hc₁ hc₁' (hcd g hg) |>.1)
    fun g hg => hF g hg |>.one_sub_sideAlpha_mul_le hc₁ hc₁' (hcd g hg) |>.2

/-- The absolute model product is at most `(5/2)^{|F|}`. -/
lemma prod_model_abs_le (d c : ℕ) :
    ∏ g ∈ F, (1 + |sideAlpha c₁ g d| * (∑ p ∈ g, modelWeight c p +
      ∑ K ∈ g.powersetCard 2, ∏ p ∈ K, modelWeight c p)) ≤ (5 / 2) ^ F.card := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun g hg => ?_) fun g hg => ?_
  · have h0 : 0 ≤ sideModelAbs g c := add_nonneg (sum_nonneg <| hF g hg |>.modelWeight_nonneg _)
      <| sum_nonneg fun K hK => prod_nonneg fun p hp =>
        hF g hg |>.modelWeight_nonneg _ p <| mem_powersetCard.1 hK |>.1 hp
    positivity
  · obtain ⟨h1, h2⟩ := hF g hg |>.sideAlpha_mem hc₁ hc₁' d
    have h5 := mul_le_mul h2 (hF g hg |>.sideModelAbs_le c) (add_nonneg (sum_nonneg <| hF g hg |>.modelWeight_nonneg _)
      <| sum_nonneg fun K hK => prod_nonneg fun p hp =>
        hF g hg |>.modelWeight_nonneg _ p <| mem_powersetCard.1 hK |>.1 hp) <| by norm_num
    unfold sideModelAbs at h5
    rw [abs_of_nonneg h1]
    linarith

end

variable (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
include hS

set_option maxHeartbeats 800000 in
/-- The free-factor sum at fixed `d` and `r`. -/
theorem sum_free_le {F : Finset (Finset ℕ)}
    (hF : ∀ g ∈ F, SideGroup g) (hFS : ∀ g ∈ F, g ⊆ S)
    (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₁' : c₁ ≤ 1 / 4) {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hrS : ∀ p ∈ S, ¬ p ∣ r) (R : ℕ)
    {A B : ℕ} (hA : 1 ≤ A) {w : ℕ → ℝ} (hw0 : ∀ e, 0 ≤ w e)
    (hw : ∀ e, A < e → w (e + 1) ≤ w e) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ e ∈ Ioc A B, w (A + 1) ≤ K * w e)
    (hδ : 2 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
      ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 1 / 2) :
    ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0) * sideProd c₁ F d (a * (r * d) - 1) ≤
      (∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0)) *
          (loneFactor c₁ F d + 8 * (∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p) * K /
            (∏ p ∈ S, (1 - (1 : ℝ) / p)) * (5 / 2) ^ F.card) +
        4 * ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ) * w (A + 1) *
          ∏ g ∈ F, ((lowSubsets g).card : ℝ) := by
  set ε := ∑ u ∈ S.powersetCard (R + 1), ∏ p ∈ u, (1 : ℝ) / p
  set Pi := ∏ p ∈ S, (1 - (1 : ℝ) / p)
  set N := ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ)
  set S0 := ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0)
  have hε0 : 0 ≤ ε := sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have hPi0 : 0 < Pi := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hS00 : 0 ≤ S0 := sum_nonneg fun a _ => by split_ifs <;> simp [hw0 a]
  have hcard0 : 0 ≤ ∏ g ∈ F, ((lowSubsets g).card : ℝ) := prod_nonneg fun _ _ => by positivity
  have hE0 : 0 ≤ 4 * N * w (A + 1) := mul_nonneg (by positivity) (hw0 _)
  have hδ0 : 0 ≤ 8 * ε * K / Pi := by positivity
  have hloneF0 : 0 ≤ loneFactor c₁ F d := prod_nonneg fun g _ => by
    have := chernoffTheta_le_one
    have := chernoffTheta_pos
    split_ifs <;> nlinarith
  by_cases hAB : A ≤ B
  swap
  · rw [Ioc_eq_empty (by omega), sum_empty]
    positivity
  have hrd : 1 ≤ r * d := one_le_mul hr hd
  -- the relative residue estimate for every admissible `U`
  have hstar : ∀ U ⊆ S, (∀ p ∈ U, ¬ p ∣ r * d) →
      |∑ e ∈ Ioc A B, (if (∀ p ∈ S, ¬ p ∣ e) ∧ ∀ p ∈ U, e * (r * d) ≡ 1 [MOD p] then w e else 0) -
          S0 / ∏ p ∈ U, ((p : ℝ) - 1)| ≤
        8 * ε * K / Pi * (S0 / ∏ p ∈ U, ((p : ℝ) - 1)) + 4 * N * w (A + 1) := fun U hU hc =>
    abs_weighted_cong_sub_le S U hS hU hc R hAB (fun e _ => hw0 e) hw hK0 hK hδ
  have hF' := sum_rough_mul_prod_le S hS F hFS hdisj (fun g => sideAlpha c₁ g d)
    (fun g hg => by
      obtain ⟨h1, h2⟩ := (hF g hg).sideAlpha_mem hc₁ hc₁' d
      rw [abs_le]
      constructor <;> linarith) hrd hA hw0 hE0 hstar
  simp only [sideProd]
  beta_reduce at hF'
  refine hF'.trans ?_
  -- the model of each group, and the absolute model
  have hcd : ∀ g ∈ F, ∀ p ∈ g, p ∣ r * d ↔ p ∣ d := by
    intro g hg p hp
    refine ⟨fun h => ?_, fun h => dvd_mul_of_dvd_right h r⟩
    rcases (Nat.Prime.dvd_mul (hS p (hFS g hg hp))).1 h with h | h
    · exact absurd h (hrS p (hFS g hg hp))
    · exact h
  have hmodel := prod_model_le_loneFactor hF hc₁ hc₁' hcd
  have habs := prod_model_abs_le hF hc₁ hc₁' d (r * d)
  have h1 := mul_le_mul_of_nonneg_left hmodel hS00
  have h2 := mul_le_mul_of_nonneg_left habs (mul_nonneg hδ0 hS00)
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans (le_of_eq ?_)
  ring

/-- The total free weight: `S_∅ ≤ W (B (Π + 2ε) + N)` when `w ≤ W` on `(A, B]`. -/
lemma sum_rough_weight_le (R : ℕ) {A B : ℕ}
    {w : ℕ → ℝ} {W : ℝ} (hwW : ∀ e ∈ Ioc A B, w e ≤ W) (hW : 0 ≤ W) :
    ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0) ≤
      W * ((B : ℝ) * (∏ p ∈ S, (1 - (1 : ℝ) / p) +
          2 * ∑ u ∈ S.powersetCard <| R + 1, ∏ p ∈ u, (1 : ℝ) / p) +
        ((S.powerset.filter (·.card ≤ R + 1)).card : ℝ)) := by
  by_cases hAB : A ≤ B
  swap
  · rw [Ioc_eq_empty <| by omega, sum_empty]
    have : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one <| by linarith]; linarith
      linarith
    positivity
  have h := abs_card_rough_cong_sub_le S ∅ hS (empty_subset S) (c := 1) (by simp) R hAB
  simp only [prod_empty, div_one, notMem_empty, IsEmpty.forall_iff, implies_true, and_true] at h
  have hcount := (abs_le.1 h).2
  have hle : ∑ a ∈ Ioc A B, (if ∀ p ∈ S, ¬ p ∣ a then w a else 0) ≤
      W * (((Ioc A B).filter fun e => ∀ p ∈ S, ¬ p ∣ e).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, mul_sum, sum_filter]
    refine sum_le_sum fun a ha => ?_
    split_ifs
    · grind
    · exact le_rfl
  refine hle.trans <| mul_le_mul_of_nonneg_left ?_ hW
  have hB : (B : ℝ) - A ≤ B := by linarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have hPi : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one <| by linarith]; linarith
    linarith
  have hε : 0 ≤ ∑ u ∈ S.powersetCard <| R + 1, ∏ p ∈ u, (1 : ℝ) / p :=
    sum_nonneg fun u _ => prod_nonneg fun p _ => by positivity
  have := mul_le_mul_of_nonneg_right hB <| add_nonneg hPi <| mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε
  nlinarith

end Erdos408
