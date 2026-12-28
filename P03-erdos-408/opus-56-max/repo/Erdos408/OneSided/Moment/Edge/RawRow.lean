module

public import Erdos408.OneSided.Moment.Phased.Edge
public import Erdos408.OneSided.Moment.Chain
public import Erdos408.OneSided.Moment.Edge.Anchor
public import Erdos408.OneSided.Moment.Phased.Neighbor

/-!
# The rows of the dirty raw edges

The weighted row bounds of PD §4 "Dirty raw edges" for M7 (`eventually_edgeRaw_normLe` in
`Moment/Edge.lean`), with Schur weight one. The raw part of the edge piece `(S, I)` has
coefficients bounded by `rawAmp`: the admissibility and raw determinant indicator
`[det(z, z') = D (b - a)]` times `M!^{-2K} ρ^{hits} ρ^{hits'} ∏_i w_i`, where `w_i` is
`S(x_i)/V(a_i)` for a promotion and `ν(a_i)` for a fresh prime.

* `sum_rawAmp_le_of_empty`: with no promotions the row is at most `16 · 2^K`. For each source
  omission tuple, sample the fresh labels; the fixed determinant `D(b - a)` leaves at most `16`
  targets (`mem:neighbor`).
* `sum_rawAmp_le_of_nonempty`: with promotions `I ≠ ∅` and `i_* = max I`, the row is at most
  `16 (8 C_ρ)^K B / M^K + 16 (4B)^K e^{-L^{a_{i_*}}/4}`. Outside the exceptional fresh draws of
  the second good-state test, fix the promoted particle `(p_*, ℓ_*)` of group `i_*` (mass at most
  `B`); the anchor congruence (`anchor_unique`) leaves one omission tuple, which the source
  symmetrization weighs by `M^{-K}`, and one choice of the other promoted primes. The index
  damping `n ρ^{n-1} ≤ C_ρ` (`mem:index-damping`) absorbs the other promoted multiplicities. For
  the exceptional fresh draws, use the crude count `(2B)^{|I|}`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Finset

variable {K : ℕ}

section

variable (q x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) (B N : ℕ)

section
variable (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r)

variable {x d Y d₀ u v r B} in
/-- The weight product `∏_i w_i` of an edge choice: `S(x_i)/V(a_i)` for a promotion of the
particle `x_i` with prime `a_i`, and `ν(a_i)` for a fresh prime `a_i`. -/
def rawWeight  :=
  ∏ i, if (c.2.2.2.1 i).2 then
    (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
      primeMass x d (c.2.2.2.1 i).1
  else primeWeight q x d N (c.2.2.2.1 i).1

variable {x d Y d₀ u v r B} in
/-- The raw determinant equation `det(z, z') = D (b - a)` of an edge choice. -/
def RawDet  :=
  edgeDet s c = edgePad s c *
    (∏ i, edgeSrc s c i (Fin.last _) - ∏ i, (c.2.2.2.1 i).1)

open scoped Classical in
variable {x d Y d₀ u v r B} in
/-- The bound for the raw coefficient: zero unless the choice is admissible and solves the raw
determinant equation, and otherwise `M!^{-2K} ρ^{hits(S, z)} ρ^{hits(S', z')} ∏_i w_i`. -/
def rawAmp  :=
  if EdgeValid x d Y d₀ u v r B s c ∧ RawDet s c then
    (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * rawWeight q N s c
  else 0

end

/-- The edge choices with stored groups `S` and promoted groups `I`. -/
def rawChoices (S I)  :=
  (edgeChoices x d Y d₀ u v r).filter fun c =>
    c.2.1 = S ∧ univ.filter (fun i => (c.2.2.2.1 i).2 = true) = I

/-- The new labels with promoted groups `I`: a prime of each band, flagged exactly on `I`. -/
def labChoices (I)  :=
  (Fintype.piFinset fun i => band x (d.a i) ×ˢ univ).filter fun lab =>
    univ.filter (fun i => (lab i).2 = true) = I

end

section
variable (I : Finset (Fin K))

/-- The fresh draw of the new labels outside `I`: the label for `i ∉ I`, and `1` for `i ∈ I`. -/
def freshOf (lab : Fin K → ℕ × Bool)  :=
  fun i => if i ∈ I then 1 else (lab i).1

/-- The other promoted primes `Z`: the label for `j ∈ I ∖ {i}`, and `1` otherwise. -/
def selOf (i) (lab : Fin K → ℕ × Bool)  :=
  fun j => if j ∈ I.erase i then (lab j).1 else 1

end

/-- The omission tuple of a source symmetrization: the slot moved to the last place. -/
def omitOf {M } (σ : Fin K → Equiv.Perm (Fin (M + 1)))  :=
  fun i => σ i (Fin.last M)

section

variable {x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B : ℕ}

section
variable (S : Particle x d → ℕ)

section
variable (y : ℕ × ℕ)

variable (x d) in
/-- The multiplicity `S(y)` of the pair `y` in the memory `S` (zero unless `y` is a
particle). -/
def memAt  :=
  ∑ xp : Particle x d, if xp.1 = y then S xp else 0

/-- A pair has the multiplicity of its particle, and none if it is not a particle. -/
theorem memAt_eq :
    memAt x d S y = if h : y ∈ particles x d then S ⟨y, h⟩ else 0 := by
  unfold memAt
  split_ifs with h
  · refine (Fintype.sum_eq_single (f := fun xp => if xp.1 = y then S xp else 0)
      ⟨y, h⟩ fun xp hne => ite_eq_right_iff.2 fun hxy =>
        absurd (Subtype.ext hxy) hne).trans ?_
    simp
  · exact sum_eq_zero fun xp _ => ite_eq_right_iff.2 fun hxy => absurd (hxy ▸ xp.2) h

/-- The real multiplicity sum of `rawWeight` is the multiplicity `memAt`. -/
theorem sum_ite_eq_memAt :
    (∑ xp : Particle x d, if xp.1 = y then (S xp : ℝ) else 0) = memAt x d S y := by
  unfold memAt
  push_cast
  rfl

end

section
variable (p : ℕ)

variable (x d) in
/-- The multiplicity `S(p, ·) = ∑_ℓ S(p, ℓ)` of the prime `p` in the memory `S`. -/
def rawMult  :=
  ∑ xp : Particle x d, if xp.1.1 = p then (S xp : ℝ) else 0

/-- The multiplicity of a prime is nonnegative. -/
theorem rawMult_nonneg : 0 ≤ rawMult x d S p :=
  sum_nonneg fun xp _ => by positivity

end

end

section
variable (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r)

/-- The pad product is the omission product of the source lists for the omission tuple of the
source symmetrization. -/
theorem edgePad_eq_omitProd :
    edgePad s c = omitProd s.2.1.1 (omitOf c.1) := by
  unfold edgePad omitProd omitOf
  refine prod_congr rfl fun i _ => ?_
  -- reindex the slots by `σ_i`, and split off the last slot
  have h₁ := Fin.prod_univ_castSucc (edgeSrc s c i)
  rw [show ∏ h, edgeSrc s c i h = ∏ h, s.2.1.1 i h from
    Equiv.prod_comp (c.1 i) (s.2.1.1 i)] at h₁
  refine Nat.eq_of_mul_eq_mul_right (show 0 < s.2.1.1 i (c.1 i (Fin.last _)) from (TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i _)).pos) ?_
  exact h₁.symm.trans (prod_erase_mul univ (s.2.1.1 i) (mem_univ (c.1 i (Fin.last _)))).symm

/-- The unshared source primes are the omitted labels. -/
theorem prod_edgeSrc_last :
    ∏ i, edgeSrc s c i (Fin.last _) = ∏ i, s.2.1.1 i (omitOf c.1 i) := rfl

end

/-- The product of the new labels splits into the anchor prime, the other promoted primes and
the fresh draw. -/
theorem prod_lab_eq {I : Finset (Fin K)} {i : Fin K} (hi : i ∈ I) (lab : Fin K → ℕ × Bool) :
    ∏ j, (lab j).1 = (lab i).1 * (∏ j, selOf I i lab j) * ∏ j, freshOf I lab j := by
  calc _ = ∏ j, (if j = i then (lab j).1 else 1) * selOf I i lab j *
        freshOf I lab j := by
        refine prod_congr rfl fun j _ => ?_
        simp only [selOf, freshOf, mem_erase]
        grind
    _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq']
        simp

end

/-! ### Counting symmetrizations -/

/-- The permutations sending `a` to `b` number `n!/n`: `|{τ : τ a = b}| · n = n!`. -/
theorem card_perm_apply_eq {α } [Fintype α] [DecidableEq α] (a b) :
    (univ.filter fun τ : Equiv.Perm α => τ a = b).card * Fintype.card α =
      (Fintype.card α).factorial := by
  -- every fiber has the size of the stabilizer
  have hfib : ∀ c, (univ.filter fun τ : Equiv.Perm α => τ a = c).card =
      (univ.filter fun τ : Equiv.Perm α => τ a = a).card := by
    intro c
    refine card_nbij' (fun τ => Equiv.swap a c * τ) (fun τ => Equiv.swap a c * τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hτ ⊢
      simp [Equiv.Perm.mul_apply, hτ]
    · intro τ hτ
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hτ ⊢
      simp [Equiv.Perm.mul_apply, hτ]
    · intro τ _
      simp
    · intro τ _
      simp
  have hsum := card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm α => τ a)
    (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_perm] at hsum
  rw [hsum, hfib b]
  simp only [hfib, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- The symmetrizations with a given omission tuple number `(M!/M)^K`. -/
theorem card_omitOf_eq {M } (o) :
    (univ.filter fun σ : Fin K → Equiv.Perm (Fin (M + 1)) => omitOf σ = o).card =
      ((M + 1).factorial / (M + 1) : ℝ) ^ K := by
  rw [show univ.filter fun σ : Fin K → Equiv.Perm (Fin (M + 1)) => omitOf σ = o = Fintype.piFinset fun i => univ.filter fun τ : Equiv.Perm (Fin (M + 1)) => τ (Fin.last M) = o i by
      ext σ
      simp [omitOf, funext_iff], Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun i _ => (show ∀ i, ((univ.filter fun τ : Equiv.Perm (Fin (M + 1)) => τ (Fin.last M) = o i).card : ℝ) = (M + 1).factorial / (M + 1) by
      intro i
      have h := card_perm_apply_eq (Fin.last M) (o i)
      rw [Fintype.card_fin] at h
      rw [eq_div_iff (by positivity)]
      exact_mod_cast h) i, prod_const,
    card_univ, Fintype.card_fin]

section

variable {x : ℝ} {d : Data K} {Y d₀ u v r : ℝ}

/-! ### The choices of a dirty piece -/

/-- A sum over the edge choices with stored groups `S` and promoted groups `I` is a sum over the
source symmetrization, the target, the new labels and the target symmetrization. -/
theorem sum_rawChoices (S I) (F : EdgeChoice x d Y d₀ u v r → ℝ) :
    ∑ c ∈ rawChoices x d Y d₀ u v r S I, F c =
      ∑ σ, ∑ z', ∑ lab ∈ labChoices x d I, ∑ σ', F (σ, S, z', lab, σ') := by
  rw [show ∑ σ, ∑ z', ∑ lab ∈ labChoices x d I, ∑ σ', F (σ, S, z', lab, σ') =
      ∑ t ∈ (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
        (univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ
          labChoices x d I ×ˢ univ,
        F (t.1, S, t.2.1, t.2.2.1, t.2.2.2) by simp only [sum_product]]
  refine sum_nbij' (fun c => (c.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2))
    (fun t => (t.1, S, t.2.1, t.2.2.1, t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [rawChoices, edgeChoices, mem_filter, mem_product, mem_univ, true_and,
      and_true] at hc
    simp only [labChoices, mem_filter, mem_product, mem_univ, true_and, and_true]
    grind
  · intro t ht
    simp only [labChoices, mem_filter, mem_product, mem_univ, true_and, and_true] at ht
    simp only [rawChoices, edgeChoices, mem_filter, mem_product, mem_univ, true_and,
      and_true]
    omega
  · intro c hc
    rw [← (mem_filter.1 hc).2.1]
  · grind
  · intro c hc
    rw [← (mem_filter.1 hc).2.1]

variable {I : Finset (Fin K)} {lab : Fin K → ℕ × Bool} (hlab : lab ∈ labChoices x d I) (i : Fin K)
include I hlab

/-- The labels of `labChoices` lie in the bands of their groups. -/
theorem mem_band_of_mem_labChoices : (lab i).1 ∈ band x (d.a i) :=
  (mem_product.1 (Fintype.mem_piFinset.1 (mem_filter.1 hlab).1 i)).1

/-- The labels of `labChoices` are flagged exactly on `I`. -/
theorem flag_iff_of_mem_labChoices : (lab i).2 = true ↔ i ∈ I := by
  rw [← (mem_filter.1 hlab).2, mem_filter]
  simp

end

section

variable {q x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B : ℕ}

/-! ### Index damping -/

/-- The damping constant `C_ρ = (1 - ρ)^{-2}` of `mem:index-damping`. -/
def dampConst (q)  := 1 / (1 - pendingWeight q) ^ 2

section
variable (hq : 0 < q)
include hq

/-- `ρ > 0`. -/
theorem pendingWeight_pos : 0 < pendingWeight q := Real.rpow_pos_of_pos hq _

section
variable (hq₁ : q < 1)
include hq₁

/-- `ρ < 1`. -/
theorem pendingWeight_lt_one : pendingWeight q < 1 :=
  Real.rpow_lt_one hq.le hq₁ (by norm_num)

/-- `C_ρ ≥ 1`. -/
theorem one_le_dampConst : 1 ≤ dampConst q := by
  have h₀ := pendingWeight_pos hq
  have h₁ := pendingWeight_lt_one hq hq₁
  unfold dampConst
  rw [le_div_iff₀ (by nlinarith), one_mul]
  nlinarith

/-- **The index damping** (PD `mem:index-damping`): `n ρ^{n-1} ≤ C_ρ`. -/
theorem mul_pow_le_dampConst (n : ℕ) :
    (n : ℝ) * pendingWeight q ^ (n - 1) ≤ dampConst q := by
  have h₀ := pendingWeight_pos hq
  have h₁ := pendingWeight_lt_one hq hq₁
  rcases n with _ | n
  · grind [one_le_dampConst]
  · have hle := le_hasSum (hasSum_coe_mul_geometric_of_norm_lt_one
            (by rwa [Real.norm_eq_abs, abs_of_pos h₀])) (n + 1) fun j _ => by positivity
    simp only [Nat.add_sub_cancel]
    unfold dampConst
    rw [pow_succ, ← mul_assoc, div_eq_mul_one_div] at hle
    nlinarith

end

end

/-- With disjoint bands, each particle is promoted by at most one group, so the memory after
the edge has `S'(x) ≥ S(x) - 1`. -/
theorem sub_one_le_edgeMem (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s : ChainState x d Y d₀ u v r B} {c }
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (xp) :
    s.2.2.1 xp - 1 ≤ edgeMem s c xp := by
  classical
  have hP : (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card ≤ 1 :=
    card_le_one.2 fun i hi j hj => by
      by_contra hij
      exact disjoint_left.1 (hdisj i j hij) (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i) (congrArg Prod.fst ((mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm) ▸ Erdos408.OneSided.mem_band_of_mem_edgeChoices hc j)
  unfold edgeMem
  omega

end

section

variable {q x : ℝ} {d : Data K} {N : ℕ}

/-! ### Measure facts -/

/-- With disjoint bands, a prime of band `i` has `V(p) = V_i`. -/
theorem primeMass_eq_of_mem_band
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {i } {p }
    (hp : p ∈ band x (d.a i)) : primeMass x d p = harmonicMass (band x (d.a i)) := by
  unfold primeMass
  rw [Fintype.sum_eq_single i fun j hji =>
    ite_eq_right_iff.2 fun hpj => absurd hp (disjoint_left.1 (hdisj j i hji) hpj)]
  exact ite_eq_left hp

/-- With nonnegative band masses and baselines at least `1/2`, the birth weights are
nonnegative; off the band primes `V(p) = 0`. -/
theorem primeWeight_nonneg_of (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (p) :
    0 ≤ primeWeight q x d N p := by
  have hV0 : 0 ≤ primeMass x d p :=
    sum_nonneg fun i _ => by grind
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    positivity
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_biUnion.2 ⟨i, mem_univ i, hpi⟩)
    grind

variable (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p)
include hdisj hV hb

/-- At a prime of band `i`, `0 < ν(p) ≤ 2 μ_i(p)` with `μ_i(p) = 1/(p V_i)`
(`mem:measure-masses`). -/
theorem primeWeight_le_two {i } {p }
    (hp : p ∈ band x (d.a i)) :
    0 < primeWeight q x d N p ∧
      primeWeight q x d N p ≤ 2 * (1 / (p * harmonicMass (band x (d.a i)))) := by
  have hVi := hV i
  have hb₁ := hb p (mem_biUnion.2 ⟨i, mem_univ i, hp⟩)
  have hp0 : 0 < p := by exact_mod_cast (TypeII.band_prime hp).pos
  unfold primeWeight
  rw [primeMass_eq_of_mem_band hdisj hp]
  refine ⟨one_div_pos.2 (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)), ?_⟩
  rw [show 2 * (1 / (p * harmonicMass (band x (d.a i)))) =
    1 / (harmonicMass (band x (d.a i)) * p * (1 / 2)) by field_simp]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : p * (1 / 2) ≤ (p + 1) * baseline q N p := by nlinarith
  nlinarith

/-- The fresh draws outside `I` have total birth weight at most `2^K`. -/
theorem sum_freshDraws_le (I) :
    ∑ T ∈ freshDraws x d I, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) ≤ 2 ^ K := by
  have hν := primeWeight_nonneg_of hV hb (q := q) 
  calc _
      = ∑ T ∈ freshDraws x d I, ∏ i, if i ∈ I then 1 else primeWeight q x d N (T i) := by
        refine sum_congr rfl fun T _ => ?_
        rw [prod_filter]
        simp
    _ = ∏ i, ∑ t ∈ if i ∈ I then {1} else band x (d.a i),
          if i ∈ I then 1 else primeWeight q x d N t := by
        rw [freshDraws, prod_univ_sum]
    _ ≤ ∏ _i : Fin K, 2 := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => ?_) fun i _ => ?_
        · grind
        split_ifs with hi
        · simp
        · have hVi : 0 < harmonicMass (band x (d.a i)) := by grind
          calc _
              ≤ _ :=
                sum_le_sum fun p hp => (primeWeight_le_two hdisj hV hb hp).2
            _ = 2 / harmonicMass (band x (d.a i)) * harmonicMass (band x (d.a i)) := by
                nth_rewrite 3 [harmonicMass]
                rw [mul_sum]
                grind
            _ = 2 := by field_simp
    _ = 2 ^ K := by simp

open scoped Classical in
/-- **The exceptional fresh draws** (PD `mem:measure-masses` and test (ii)): at a source passing
the second good-state test, the fresh draws outside `I ≠ ∅` failing the phase separation have
total birth weight at most `2^K exp(-L^{a_{i_*}}/4)`. -/
theorem sum_bad_le {d₀ rr : ℝ} {J : ℕ} {p : Lists K J}
    (hgood : GoodSecond x d d₀ rr p) {I : Finset (Fin K)} (hI : I.Nonempty) :
    ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T),
        ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) ≤
      2 ^ K * Real.exp (-Real.log x ^ d.a (I.max' hI) / 4) := by
  calc ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T),
        ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i)
      ≤ ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T),
          2 ^ K * freshWeight x d I T := by
        refine sum_le_sum fun T hT => ?_
        have hT' := Fintype.mem_piFinset.1 (mem_filter.1 hT).1
        unfold freshWeight
        calc _
            ≤ ∏ i ∈ univ.filter (· ∉ I), 2 * (1 / (T i * harmonicMass (band x (d.a i)))) :=
              prod_le_prod₀ (fun i _ => (primeWeight_nonneg_of hV hb) _) fun i hi => by
                grind [primeWeight_le_two]
          _ = _ := by
              rw [prod_mul_distrib, prod_const]
          _ ≤ 2 ^ K *
                ∏ i ∈ univ.filter (· ∉ I), 1 / (T i * harmonicMass (band x (d.a i))) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
                (prod_nonneg fun i _ => one_div_nonneg.2 (mul_nonneg (by positivity)
                  (by grind)))
              exact (card_filter_le _ _).trans (by simp)
    _ = _ := by
        rw [mul_sum]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left (hgood I hI) (by positivity)

end

/-! ### Summing the new labels -/

/-- **The label sum**: over the labels flagged on `I` whose fresh draw lies in `E`, a product of
nonnegative label weights `ω` sums to at most `Bm^{|I|} ∑_{T ∈ E} ∏_{i ∉ I} ω(T_i)`, if every
promoted group has `∑_{p ∈ 𝒫_i} ω(p, true) ≤ Bm`. -/
theorem sum_labChoices_le {x : ℝ} {d : Data K} (I : Finset (Fin K)) (E : Finset (Fin K → ℕ))
    {ω : ℕ × Bool → ℝ} (hω : ∀ l, 0 ≤ ω l) {Bm : ℝ}
    (hB : ∀ i ∈ I, ∑ p ∈ band x (d.a i), ω (p, true) ≤ Bm) :
    ∑ lab ∈ (labChoices x d I).filter (fun lab => freshOf I lab ∈ E), ∏ i, ω (lab i) ≤
      Bm ^ I.card * ∑ T ∈ E, ∏ i ∈ univ.filter (· ∉ I), ω (T i, false) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := freshOf I) (t := E) (fun lab hlab => (mem_filter.1 hlab).2),
    mul_sum]
  refine sum_le_sum fun T _ => ?_
  -- the label weights of the fiber as a product over the groups
  set g : Fin K → ℕ × Bool → ℝ := fun i l =>
    if i ∈ I then if l.2 then ω l else 0 else if l = (T i, false) then ω l else 0 with hg
  have hg0 : ∀ i l, 0 ≤ g i l := by grind
  calc _
      = _ := by
        refine sum_congr rfl fun lab hlab => prod_congr rfl fun i _ => ?_
        obtain ⟨⟨hlab, -⟩, hT⟩ := mem_filter.1 hlab |>.imp_left mem_filter.1
        have hf := flag_iff_of_mem_labChoices hlab i
        simp only [hg]
        by_cases hi : i ∈ I
        · grind
        · rw [ite_eq_right hi]
          have hl : lab i = (T i, false) := by
            refine Prod.ext ?_ ?_
            · rw [← hT]
              simp [freshOf, hi]
            grind
          grind
    _ ≤ _ :=
        sum_le_sum_of_subset_of_nonneg (fun lab hlab =>
          (mem_filter.1 (mem_filter.1 (mem_filter.1 hlab).1).1).1)
          fun lab _ _ => prod_nonneg fun i _ => hg0 i _
    _ = _ := (prod_univ_sum _ _).symm
    _ ≤ ∏ i, if i ∈ I then Bm else ω (T i, false) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun l _ => hg0 i l) fun i _ => ?_
        by_cases hi : i ∈ I
        · rw [ite_eq_left hi]
          simp only [hg, ite_eq_left hi, sum_product, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true, add_zero]
          grind
        · rw [ite_eq_right hi]
          simp only [hg, ite_eq_right hi]
          rw [sum_ite_eq']
          grind
    _ = _ := by
        rw [prod_ite, prod_const, filter_mem_eq_inter, univ_inter]

section

variable {q x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B N : ℕ}

/-! ### The crude row -/

variable (q x d N) in
/-- The crude weight of a new label: `2 S(p, ·)` for a promotion of a particle with prime `p`,
and `ν(p)` for a fresh prime `p`. -/
def labWeight (S) (l : ℕ × Bool)  :=
  if l.2 then 2 * rawMult x d S l.1 else primeWeight q x d N l.1

/-- The crude label weights are nonnegative. -/
theorem labWeight_nonneg (hν : ∀ p, 0 ≤ primeWeight q x d N p) (S)
    (l) : 0 ≤ labWeight q x d N S l := by
  unfold labWeight
  grind [rawMult_nonneg]

section
variable (s : ChainState x d Y d₀ u v r B)

/-- The determinant value `D (b - a)` of the raw equation, for the source symmetrization `σ` and
the new labels. -/
def rawN (σ)
    (lab : Fin K → ℕ × Bool)  :=
  omitProd s.2.1.1 (omitOf σ) *
    (∏ i, s.2.1.1 i (omitOf σ i) - ((∏ i, (lab i).1 : ℕ) : ℤ))

/-- The raw determinant equation as an equation for the target. -/
theorem rawDet_iff (c) :
    RawDet s c ↔ s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1 = rawN s c.1 c.2.2.2.1 := by
  unfold RawDet rawN
  rw [edgePad_eq_omitProd, prod_edgeSrc_last]
  rfl

end

/-- **The crude coefficient bound**: `rawAmp ≤ M!^{-2K} ∏_i ω(a_i) [det(z, z') = D (b - a)]`.
The pending weights are at most one, and a promotion weight `S(x_i)/V(a_i)` is at most
`2 S(a_i, ·)`. -/
theorem rawAmp_le_crude (hq : 0 < q) (hq₁ : q < 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) {c }
    (hc : c ∈ edgeChoices x d Y d₀ u v r) :
    rawAmp q N s c ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      (∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i)) *
      if s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1 = rawN s c.1 c.2.2.2.1 then 1 else 0 := by
  classical
  have hρ0 := (pendingWeight_pos hq).le
  have hρ1 := (pendingWeight_lt_one hq hq₁).le
  have hω0 : 0 ≤ ∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i) :=
    prod_nonneg fun i _ => labWeight_nonneg hν _ _
  unfold rawAmp
  split_ifs with hv hdet hdet
  · rw [mul_one]
    have hW : rawWeight q N s c ≤ ∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i) := by
      refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · split_ifs
        · exact div_nonneg (sum_nonneg fun xp _ => by positivity)
            (by rw [primeMass_eq_of_mem_band hdisj (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i)]; linarith [hV i])
        · exact hν _
      · unfold labWeight
        split_ifs with hf
        · have hVi := hV i
          rw [primeMass_eq_of_mem_band hdisj (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i), sum_ite_eq_memAt,
            div_le_iff₀ (by linarith)]
          have h₁ := show (memAt x d s.2.2.1 (edgePromoted c i) : ℝ) ≤ rawMult x d s.2.2.1 (edgePromoted c i).1 by
              rw [← sum_ite_eq_memAt]
              refine sum_le_sum fun xp _ => ?_
              grind
          have h₂ := rawMult_nonneg s.2.2.1 (c.2.2.2.1 i).1
          change memAt x d s.2.2.1 (edgePromoted c i) ≤ rawMult x d s.2.2.1 (c.2.2.2.1 i).1
            at h₁
          nlinarith
        · exact le_rfl
    have hW0 : 0 ≤ rawWeight q N s c := prod_nonneg fun i _ => by
      split_ifs
      · exact div_nonneg (sum_nonneg fun xp _ => by positivity)
          (by rw [primeMass_eq_of_mem_band hdisj (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i)]; linarith [hV i])
      · exact hν _
    calc _
        ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * 1 * 1 *
            ∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i) := by
          gcongr
          · exact pow_le_one₀ hρ0 hρ1
          · exact pow_le_one₀ hρ0 hρ1
      _ = _ := by ring
  · exact absurd ((rawDet_iff s c).1 hv.2) hdet
  · positivity
  positivity

/-- The targets with a given determinant against the source number at most `16`
(`mem:neighbor`). -/
theorem sum_target_le (hU : 0 < d₀ * Y * d.Hm) (s : ChainState x d Y d₀ u v r B) (n) :
    ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      (if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = n then (1 : ℝ) else 0) ≤ 16 := by
  rw [sum_coe_sort (rootPositions (d₀ * Y * d.Hm) d.Hn u v r)
    (fun z' => if s.1.1.1 * z'.2 - s.1.1.2 * z'.1 = n then 1 else 0), sum_boole]
  exact_mod_cast card_filter_det_le hU s.1.2 n

/-- The number of symmetrizations is `M!^K`. -/
theorem card_edgeSymm :
    Fintype.card (Fin K → Equiv.Perm (Fin (padCount x + 1))) =
      (((padCount x + 1).factorial ^ K : ℕ) : ℝ) := by
  simp [Fintype.card_perm]

/-- **The crude row** (PD `mem:edge-crude`, restricted): for any set `E` of fresh draws, the raw
coefficients of the piece `(S, I)` whose fresh draw lies in `E` sum to at most
`16 (2B)^{|I|} ∑_{T ∈ E} ∏_{i ∉ I} ν(T_i)`. The symmetrizations cancel `M!^{-2K}`, each promoted
group carries `∑_p 2 S(p, ·) ≤ 2B`, and the targets number at most `16`. -/
theorem sum_rawAmp_fresh_le (hq : 0 < q) (hq₁ : q < 1) (hU : 0 < d₀ * Y * d.Hm)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    (S I) (E) :
    ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ E),
        rawAmp q N s c ≤
      16 * (2 * B) ^ I.card * ∑ T ∈ E, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) := by
  classical
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set ω := labWeight q x d N s.2.2.1 with hω
  set Wsum := ∑ T ∈ E, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) with hWsum
  have hω0 : ∀ l, 0 ≤ ω l := labWeight_nonneg hν _
  -- the label sum
  have hlab : ∑ lab ∈ (labChoices x d I).filter (fun lab => freshOf I lab ∈ E),
      ∏ i, ω (lab i) ≤ (2 * B) ^ I.card * Wsum := by
    refine sum_labChoices_le I E hω0 fun i _ => ?_
    simp only [hω, labWeight, ↓reduceIte, ← mul_sum]
    have h₁ := show ∑ p ∈ band x (d.a i), rawMult x d s.2.2.1 p ≤ memSize s.2.2.1 by
        classical
        unfold rawMult memSize
        rw [sum_comm, Nat.cast_sum]
        refine sum_le_sum fun xp _ => ?_
        rw [sum_ite_eq]
        grind
    have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
    linarith
  -- the inner sum over the target, the labels and `σ'`
  calc _
      = _ := by
        rw [sum_filter, sum_rawChoices]
    _ ≤ ∑ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
          ∑ lab ∈ labChoices x d I, ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)),
            if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) *
              if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab then 1 else 0 else 0 := by
        refine sum_le_sum fun σ _ => sum_le_sum fun z' _ => sum_le_sum fun lab hlab =>
          sum_le_sum fun σ' _ => ?_
        by_cases hE : freshOf I lab ∈ E
        · simp only [hE, ↓reduceIte]
          refine rawAmp_le_crude hq hq₁ hdisj hV hν s ?_
          simp only [edgeChoices, mem_product, mem_univ, true_and, and_true]
          exact (mem_filter.1 hlab).1
        · simp only [hE, ↓reduceIte, le_refl]
    _ ≤ _ :=
        sum_le_sum fun σ _ => (show ∀ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r), ∑ lab ∈ labChoices x d I, ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)), (if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) * if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab then 1 else 0 else 0) ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * (16 * ((2 * B) ^ I.card * Wsum))) by
            intro σ
            simp only [sum_const, card_univ, nsmul_eq_mul, card_edgeSymm, ← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [sum_comm]
            calc _
                ≤ ∑ lab ∈ labChoices x d I, if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) * 16
                    else 0 := by
                  refine sum_le_sum fun lab _ => ?_
                  split_ifs
                  · rw [← mul_sum]
                    exact mul_le_mul_of_nonneg_left (sum_target_le hU s _)
                      (mul_nonneg (show 0 ≤ r₀ by positivity) (prod_nonneg fun i _ => hω0 _))
                  · simp
              _ = r₀ * 16 * ∑ lab ∈ (labChoices x d I).filter (fun lab => freshOf I lab ∈ E),
                    ∏ i, ω (lab i) := by
                  rw [sum_filter, mul_sum]
                  exact sum_congr rfl fun lab _ => by split_ifs <;> ring
              _ ≤ r₀ * 16 * ((2 * B) ^ I.card * Wsum) := mul_le_mul_of_nonneg_left hlab (by positivity)
              _ = r₀ * (16 * ((2 * B) ^ I.card * Wsum)) := by ring) σ
    _ = _ := by
        have hf : (((padCount x + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
        rw [sum_const, card_univ, nsmul_eq_mul, card_edgeSymm, hr₀]
        field_simp

end

section

variable {x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B : ℕ}

/-! ### The anchored row -/

/-- The conditions on a raw dirty edge used by the anchor argument: the omission product lies in
`[d₀, 2d₀)`, the new labels avoid the source labels (the ban), and the target solves the raw
determinant equation. -/
def AnchorCond (s : ChainState x d Y d₀ u v r B)
    (σ)
    (z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) (lab)  :=
  d₀ ≤ omitProd s.2.1.1 (omitOf σ) ∧ omitProd s.2.1.1 (omitOf σ) < 2 * d₀ ∧
    (∀ i i' h, (lab i).1 ≠ s.2.1.1 i' h) ∧
    s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab

end

section

variable {q x : ℝ} {d : Data K} {Y d₀ u v r : ℝ} {B N : ℕ}

/-! ### The rows -/

/-- The fresh draw of an edge choice of the piece `(S, I)` is a fresh draw outside `I`. -/
theorem freshOf_mem_freshDraws {S I } {c }
    (hc : c ∈ rawChoices x d Y d₀ u v r S I) : freshOf I c.2.2.2.1 ∈ freshDraws x d I := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  unfold freshOf
  split_ifs
  · exact mem_singleton_self 1
  · exact Erdos408.OneSided.mem_band_of_mem_edgeChoices (mem_filter.1 hc).1 i

variable (hq : 0 < q)
include hq

/-- The raw coefficients are nonnegative. -/
theorem rawAmp_nonneg
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) {c }
    (hc : c ∈ edgeChoices x d Y d₀ u v r) : 0 ≤ rawAmp q N s c := by
  have hρ0 := (pendingWeight_pos hq).le
  unfold rawAmp
  split_ifs
  · refine mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_)
    split_ifs
    · exact div_nonneg (sum_nonneg fun xp _ => by positivity)
        (by rw [primeMass_eq_of_mem_band hdisj (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i)]; linarith [hV i])
    · exact hν _
  · exact le_rfl

/-- **The row with promotions** (PD `mem:epsilon`, `I ≠ ∅`): the raw coefficients of the piece
`(S, I)` sum to at most `16 (4 C_ρ)^K B / M^K + 16 (2B + 1)^K 2^K exp(-L^{a_{i_*}}/4)`. At a
source failing the second good-state test the row vanishes; otherwise split the fresh draws by
the phase separation (`sum_rawAmp_good_le`, `sum_rawAmp_fresh_le` and `sum_bad_le`). -/
theorem sum_rawAmp_le_of_nonempty (hq₁ : q < 1) (hU : 0 < d₀ * Y * d.Hm)
    (hu : 0 < u) (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    (S : Finset (Fin K)) {I : Finset (Fin K)} (hI : I.Nonempty) :
    ∑ c ∈ rawChoices x d Y d₀ u v r S I, rawAmp q N s c ≤
      16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K +
        16 * (2 * B + 1) ^ K * (2 ^ K * Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)) := by
  classical
  have hdC := one_le_dampConst hq hq₁
  set rr := tau r (complement s.1.1) / tau r s.1.1 with hrr
  by_cases hgood : GoodSecond x d d₀ rr s.2.1.1
  · set G := (freshDraws x d I).filter (Separated x d d₀ I (I.max' hI) rr s.2.1.1)
      with hG
    set Bad := (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr s.2.1.1 T)
      with hBad
    rw [← sum_filter_add_sum_filter_not _ (fun c => freshOf I c.2.2.2.1 ∈ G)]
    refine add_le_add (by
        classical
        have hν := primeWeight_nonneg_of hV hb  
        set i₀ := I.max' hI with hi₀
        set G := (freshDraws x d I).filter (Separated x d d₀ I i₀
          (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1) with hG
        set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
        set κ := r₀ * (2 * dampConst q) ^ K with hκ
        have hκ0 : 0 ≤ κ := by have := one_le_dampConst hq hq₁; positivity
        set H : (Fin K → Equiv.Perm (Fin (padCount x + 1))) →
            ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → (Fin K → ℕ × Bool) → ℝ :=
          fun σ z' lab => if freshOf I lab ∈ G then
            (memAt x d s.2.2.1 ((lab i₀).1, lineOf (lab i₀).1 z'.1)) *
              (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (lab i).1) *
              (if AnchorCond s σ z' lab then 1 else 0) else 0 with hH
        have hA := show ∑ t ∈ (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I), (if freshOf I t.2.2 ∈ (freshDraws x d I).filter (fun T => Separated x d d₀ I (I.max' hI) (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T) then (memAt x d s.2.2.1 ((t.2.2 (I.max' hI)).1, lineOf (t.2.2 (I.max' hI)).1 t.2.1.1) : ℝ) * (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (t.2.2 i).1) * (if AnchorCond s t.1 t.2.1 t.2.2 then 1 else 0) else 0) ≤ B * (16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K * 2 ^ K) by
            classical
            have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
            set i₀ := I.max' hI with hi₀
            set G := (freshDraws x d I).filter (fun T => Separated x d d₀ I i₀
              (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T) with hG
            set Ω := (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
              ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I) with hΩ
            set C₀ := 16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K with hC₀
            set νF : (Fin K → ℕ) → ℝ := fun T => ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i)
              with hνF
            have hνF0 : ∀ T, 0 ≤ νF T := fun T => prod_nonneg fun i _ => hν _
            set P : Particle x d → (Fin K → Equiv.Perm (Fin (padCount x + 1))) ×
                ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) → Prop :=
              fun xp t => freshOf I t.2.2 ∈ G ∧
              xp.1 = ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) ∧ AnchorCond s t.1 t.2.1 t.2.2 with hP
            -- for a fixed anchor particle, the fresh draws and the count
            calc _
                = ∑ t ∈ Ω, ∑ xp : Particle x d, (s.2.2.1 xp) *
                    (if P xp t then νF (freshOf I t.2.2) else 0) := by
                  refine sum_congr rfl fun t _ => ?_
                  rw [← sum_ite_eq_memAt]
                  -- `∏_{i ∉ I} ν(a_i)` is the weight of the fresh draw
                  have hνt : ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (t.2.2 i).1 =
                      νF (freshOf I t.2.2) :=
                    prod_congr rfl fun i hi => by
                      simp only [freshOf, (mem_filter.1 hi).2, ↓reduceIte]
                  rw [hνt, sum_mul, sum_mul]
                  by_cases hG' : freshOf I t.2.2 ∈ G
                  · rw [ite_eq_left hG']
                    refine sum_congr rfl fun xp _ => ?_
                    simp only [hP, hG', true_and]
                    by_cases h₁ : xp.1 = ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) <;>
                      by_cases h₂ : AnchorCond s t.1 t.2.1 t.2.2 <;> simp [h₁, h₂]
                  · rw [ite_eq_right hG']
                    refine (sum_eq_zero fun xp _ => ?_).symm
                    simp [hP, hG']
              _ = ∑ xp : Particle x d, (s.2.2.1 xp) *
                    ∑ t ∈ Ω, (if P xp t then νF _ else 0) := by
                  rw [sum_comm]
                  exact sum_congr rfl fun xp _ => (mul_sum _ _ _).symm
              _ ≤ _ :=
                  sum_le_sum fun xp _ => mul_le_mul_of_nonneg_left ((show ∀ xp : Particle x d, ∑ t ∈ Ω, (if P xp t then νF (freshOf I t.2.2) else 0) ≤ C₀ * 2 ^ K by
                      intro xp
                      rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun t => freshOf I t.2.2) (t := G)
                        (fun t ht => (mem_filter.1 ht).2.1)]
                      calc ∑ T ∈ G, ∑ t ∈ (Ω.filter (P xp)).filter (fun t => freshOf I t.2.2 = T),
                            νF (freshOf I t.2.2)
                          = ∑ T ∈ G, ((Ω.filter (P xp)).filter (fun t => freshOf I t.2.2 = T)).card * νF T := by
                            refine sum_congr rfl fun T _ => ?_
                            rw [sum_congr rfl (g := fun _ => νF T) fun t ht => by rw [(mem_filter.1 ht).2],
                              sum_const, nsmul_eq_mul]
                        _ ≤ ∑ T ∈ G, C₀ * νF T := by
                            refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ (hνF0 T)
                            refine le_trans ?_ (show ((((univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I)).filter fun t : (Fin K → Equiv.Perm (Fin (padCount x + 1))) × ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) => freshOf I t.2.2 = T ∧ xp.1 = ((t.2.2 (I.max' hI)).1, lineOf (t.2.2 (I.max' hI)).1 t.2.1.1) ∧ AnchorCond s t.1 t.2.1 t.2.2).card : ℝ) ≤ 16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K by
                                have hsep := (mem_filter.1 hT).2
                                classical
                                set i₀ := I.max' hI with hi₀
                                set F := (univ ×ˢ
                                    (univ ×ˢ labChoices x d I)).filter
                                    fun t =>
                                      freshOf I t.2.2 = T ∧
                                      xp.1 = ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) ∧ AnchorCond s t.1 t.2.1 t.2.2
                                  with hFdef
                                rcases F.eq_empty_or_nonempty with hF | ⟨t₀, ht₀⟩
                                · rw [hF, card_empty, Nat.cast_zero]
                                  positivity
                                have hdata : ∀ t ∈ F, t.2.2 ∈ labChoices x d I ∧ freshOf I t.2.2 = T ∧
                                    xp.1.1 = (t.2.2 i₀).1 ∧ lineOf xp.1.1 t.2.1.1 = xp.1.2 ∧ AnchorCond s t.1 t.2.1 t.2.2 := by
                                  intro t ht
                                  obtain ⟨hmem, hT, hxp, hcond⟩ := mem_filter.1 ht
                                  refine ⟨(mem_product.1 (mem_product.1 hmem).2).2, hT, congrArg Prod.fst hxp, ?_, hcond⟩
                                  rw [hxp]
                                have hsel : ∀ t ∈ F, selOf I i₀ t.2.2 ∈ selections x d I i₀ := by
                                  intro t ht
                                  refine Fintype.mem_piFinset.2 fun j => ?_
                                  unfold selOf
                                  split_ifs with hj
                                  · exact mem_band_of_mem_labChoices (hdata t ht).1 j
                                  simp
                                have hselban : ∀ t ∈ F, ∀ j i h, selOf I i₀ t.2.2 j ≠ s.2.1.1 i h := by
                                  intro t ht j i h
                                  unfold selOf
                                  split_ifs
                                  · exact (hdata t ht).2.2.2.2.2.2.1 j i h
                                  · exact ((show ∀ i h, (s.2.1.1 i h).Prime from fun i h =>
                                        TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i h)) i h).one_lt.ne
                                have hdet : ∀ t ∈ F, s.1.1.1 * t.2.1.1.2 - s.1.1.2 * t.2.1.1.1 =
                                    (omitProd s.2.1.1 (omitOf t.1)) * ((∏ i, s.2.1.1 i (omitOf t.1 i)) -
                                      (xp.1.1 * (∏ j, selOf I i₀ t.2.2 j) * ∏ j, T j : ℕ)) := by
                                  intro t ht
                                  obtain ⟨-, hT, hp, -, hcond⟩ := hdata t ht
                                  rw [hcond.2.2.2, rawN, prod_lab_eq (I.max'_mem hI), hT, hp]
                                -- every triple of `F` has the omission tuple and the labels of `t₀`
                                have hsub : F ⊆ (univ.filter fun σ =>
                                    omitOf σ = omitOf t₀.1) ×ˢ ((univ.filter
                                      fun z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
                                        s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s t₀.1 t₀.2.2) ×ˢ {t₀.2.2}) := by
                                  intro t ht
                                  obtain ⟨ho, hl⟩ := (show ∀ t ∈ F, omitOf t.1 = omitOf t₀.1 ∧ t.2.2 = t₀.2.2 by
                                      intro t ht
                                      obtain ⟨hlab, hT, hp, hline, hcond⟩ := hdata t ht
                                      obtain ⟨hlab₀, hT₀, hp₀, hline₀, hcond₀⟩ := hdata t₀ ht₀
                                      obtain ⟨ho, hZ⟩ := anchor_unique hU hu hdisj s.2.1.2 s.1.2 hI hsep (hp ▸ mem_band_of_mem_labChoices hlab i₀)
                                        (fun i h => hp ▸ hcond.2.2.1 i₀ i h) (hsel t ht) (hsel t₀ ht₀) (hselban t ht)
                                        (hselban t₀ ht₀) hcond.1 hcond.2.1 hcond₀.1 hcond₀.2.1 t.2.1.2 t₀.2.1.2
                                        (hline.trans hline₀.symm) (hdet t ht) (hdet t₀ ht₀)
                                      refine ⟨ho, funext fun j => Prod.ext ?_ ?_⟩
                                      · by_cases hj : j = i₀
                                        · rw [hj, ← hp, ← hp₀]
                                        · by_cases hjI : j ∈ I
                                          · have := congrFun hZ j
                                            simp only [selOf, mem_erase, hj, ne_eq, not_false_eq_true, hjI, and_self,
                                              ↓reduceIte] at this
                                            exact this
                                          · have := congrFun (hT.trans hT₀.symm) j
                                            simp only [freshOf, hjI, ↓reduceIte] at this
                                            exact this
                                      · rw [Bool.eq_iff_iff, flag_iff_of_mem_labChoices hlab, flag_iff_of_mem_labChoices hlab₀]) t ht
                                  refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ho⟩, mem_product.2 ⟨mem_filter.2
                                    ⟨mem_univ _, ?_⟩, mem_singleton.2 hl⟩⟩
                                  rw [((hdata t ht).2.2.2.2).2.2.2]
                                  unfold rawN
                                  rw [ho, hl]
                                have hz : ((univ.filter fun z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
                                    s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s t₀.1 t₀.2.2).card : ℝ) ≤ 16 := by
                                  rw [natCast_card_filter]
                                  exact sum_target_le hU s _
                                calc _ ≤ ((univ.filter fun σ =>
                                      omitOf σ = omitOf t₀.1).card : ℝ) *
                                      (((univ.filter fun z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
                                        s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s t₀.1 t₀.2.2).card) * 1) := by
                                      have := card_le_card hsub
                                      rw [card_product, card_product, card_singleton] at this
                                      exact_mod_cast this
                                  _ ≤ (((padCount x + 1).factorial / (padCount x + 1))) ^ K * (16 * 1) := by
                                      rw [card_omitOf_eq]
                                      gcongr
                                  _ = 16 * (((padCount x + 1).factorial / (padCount x + 1))) ^ K := by ring)
                            refine Nat.cast_le.2 (card_le_card fun t ht => ?_)
                            obtain ⟨ht, hTt⟩ := mem_filter.1 ht
                            obtain ⟨htΩ, -, h₁, h₂⟩ := mem_filter.1 ht
                            exact mem_filter.2 ⟨htΩ, hTt, h₁, h₂⟩
                        _ = C₀ * ∑ T ∈ G, νF T := (mul_sum _ _ _).symm
                        _ ≤ _ := by
                            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                            exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => hνF0 T).trans
                              (sum_freshDraws_le hdisj hV hb I)) xp) (Nat.cast_nonneg _)
              _ = (memSize s.2.2.1) * (C₀ * 2 ^ K) := by
                  rw [← sum_mul, memSize, Nat.cast_sum]
              _ ≤ _ := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast mem_memStates.1 s.2.2.2  
        calc ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ G),
              rawAmp q N s c
            ≤ ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ G),
                κ * H c.1 c.2.2.1 c.2.2.2.1 := by
              refine sum_le_sum fun c hc => ?_
              obtain ⟨hc, hcG⟩ := mem_filter.1 hc
              refine (show rawAmp q N s c ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * (2 * dampConst q) ^ K * (memAt x d s.2.2.1 (edgePromoted c (I.max' hI)) : ℝ) * (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (c.2.2.2.1 i).1) * (if EdgeValid x d Y d₀ u v r B s c ∧ RawDet s c then 1 else 0) by
                  classical
                  obtain ⟨hc, -, hflag⟩ := mem_filter.1 hc
                  set i₀ := I.max' hI with hi₀
                  have hi₀I : i₀ ∈ I := I.max'_mem hI
                  have hρ0 := (pendingWeight_pos hq).le
                  have hρ1 := (pendingWeight_lt_one hq hq₁).le
                  have hdC := one_le_dampConst hq hq₁
                  have hVa : ∀ i, 1 / 2 ≤ primeMass x d (c.2.2.2.1 i).1 := fun i => by
                    rw [primeMass_eq_of_mem_band hdisj (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i)]
                    exact hV i
                  set m : Fin K → ℝ := fun i => (memAt x d s.2.2.1 (edgePromoted c i) : ℝ) with hm
                  set F := ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (c.2.2.2.1 i).1 with hF
                  have hF0 : 0 ≤ F := prod_nonneg fun i _ => hν _
                  have hm0 : ∀ i, 0 ≤ m i := fun i => Nat.cast_nonneg _
                  unfold rawAmp
                  split_ifs with h
                  · rw [mul_one]
                    -- the weight splits into the promotions and the fresh primes
                    have hW : rawWeight q N s c ≤ 2 ^ K * (m i₀ * ∏ i ∈ I.erase i₀, m i) * F := by
                      have hsplit : rawWeight q N s c = (∏ i ∈ I, m i / primeMass x d (c.2.2.2.1 i).1) * F := by
                        unfold rawWeight
                        rw [prod_ite, hflag]
                        congr 1
                        · exact prod_congr rfl fun i _ => by rw [sum_ite_eq_memAt]
                        · rw [hF]
                          refine prod_congr (filter_congr fun i _ => ?_) fun i _ => rfl
                          rw [← hflag, mem_filter]
                          simp
                      rw [hsplit]
                      refine mul_le_mul_of_nonneg_right ?_ hF0
                      calc ∏ i ∈ I, m i / primeMass x d (c.2.2.2.1 i).1 ≤ ∏ i ∈ I, 2 * m i :=
                            prod_le_prod₀ (fun i _ => div_nonneg (hm0 i) (by linarith [hVa i])) fun i _ => by
                              rw [div_le_iff₀ (by linarith [hVa i])]
                              nlinarith [hVa i, hm0 i]
                        _ = 2 ^ I.card * ∏ i ∈ I, m i := by rw [prod_mul_distrib, prod_const]
                        _ ≤ 2 ^ K * ∏ i ∈ I, m i := by
                            refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
                              (prod_nonneg fun i _ => hm0 i)
                            exact (card_le_univ I).trans (by simp)
                        _ = 2 ^ K * (m i₀ * ∏ i ∈ I.erase i₀, m i) := by rw [mul_prod_erase I m hi₀I]
                    -- the damping absorbs the other promotions
                    have hW0 : 0 ≤ rawWeight q N s c := prod_nonneg fun i _ => by
                      split_ifs
                      · exact div_nonneg (sum_nonneg fun xp _ => by positivity)
                          (by linarith [hVa i])
                      · exact hν _
                    set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
                    have hr0 : 0 ≤ r₀ := by positivity
                    set ρh := pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) with hρh
                    have hρh0 : 0 ≤ ρh := pow_nonneg hρ0 _
                    calc r₀ * pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 * ρh * rawWeight q N s c
                        ≤ r₀ * 1 * ρh * (2 ^ K * (m i₀ * ∏ i ∈ I.erase i₀, m i) * F) := by
                          gcongr
                          exact pow_le_one₀ hρ0 hρ1
                      _ = r₀ * 2 ^ K * m i₀ * F * (ρh * ∏ i ∈ I.erase i₀, m i) := by ring
                      _ ≤ r₀ * 2 ^ K * m i₀ * F * dampConst q ^ K :=
                          mul_le_mul_of_nonneg_left ((show pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * ∏ i ∈ (I.erase i₀), (memAt x d s.2.2.1 (edgePromoted c i) : ℝ) ≤ dampConst q ^ (I.erase i₀).card by
                              classical
                              set S := s.2.2.1 with hS
                              set S' := edgeMem s c with hS'
                              set y : Fin K → ℕ × ℕ := fun i => edgePromoted c i with hy
                              have h₀ := pendingWeight_pos hq
                              have h₁ := pendingWeight_lt_one hq hq₁
                              -- `S'(x_i) ≥ S(x_i) - 1`
                              have hmem : ∀ i, memAt x d S (y i) - 1 ≤ memAt x d S' (y i) := by
                                intro i
                                rw [memAt_eq, memAt_eq]
                                split_ifs
                                · exact sub_one_le_edgeMem hdisj hc _
                                omega
                              -- the promoted particles are distinct and hit the target
                              have hcard : ∀ xp : Particle x d, ((I.erase i₀).filter fun i => y i = xp.1).card ≤ 1 := fun xp =>
                                card_le_one.2 fun i hi j hj => by
                                  by_contra hij
                                  have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
                                  change (c.2.2.2.1 i).1 = (c.2.2.2.1 j).1 at hij'
                                  exact disjoint_left.1 (hdisj i j hij) (Erdos408.OneSided.mem_band_of_mem_edgeChoices hc i) (hij' ▸ Erdos408.OneSided.mem_band_of_mem_edgeChoices hc j)
                              have hexp : ∑ i ∈ (I.erase i₀), (memAt x d S (y i) - 1) ≤ pendingHits x d c.2.2.1.1 S' :=
                                (sum_le_sum fun i _ => hmem i).trans (by
                                    unfold memAt pendingHits
                                    rw [sum_comm]
                                    refine sum_le_sum fun xp _ => ?_
                                    rw [← sum_filter, sum_const, smul_eq_mul]
                                    rcases Nat.eq_zero_or_pos ((I.erase i₀).filter fun i => xp.1 = y i).card with h0 | hpos
                                    · rw [h0, zero_mul]
                                      exact Nat.zero_le _
                                    · obtain ⟨i, hi⟩ := card_pos.1 hpos
                                      have hline : lineOf xp.1.1 c.2.2.1.1 = xp.1.2 := by rw [(mem_filter.1 hi).2]; rfl
                                      rw [ite_eq_left_iff.2 (absurd hline)]
                                      have : ((I.erase i₀).filter fun i => xp.1 = y i).card ≤ 1 := by
                                        simpa only [eq_comm] using hcard xp
                                      nlinarith)
                              calc _
                                  ≤ pendingWeight q ^ (∑ i ∈ (I.erase i₀), (memAt x d S (y i) - 1)) *
                                      ∏ i ∈ (I.erase i₀), (memAt x d S (y i) : ℝ) :=
                                    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₀.le h₁.le hexp)
                                      (prod_nonneg fun _ _ => by positivity)
                                _ = ∏ i ∈ (I.erase i₀), ((memAt x d S (y i)) * pendingWeight q ^ (memAt x d S (y i) - 1)) := by
                                    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
                                    ring
                                _ ≤ ∏ _i ∈ (I.erase i₀), dampConst q :=
                                    prod_le_prod₀ (fun i _ => by positivity) fun i _ => mul_pow_le_dampConst hq hq₁ _
                                _ = _ := prod_const _).trans (pow_le_pow_right₀ hdC ((card_le_univ _).trans (by simp)))) (by have := hm0 i₀; positivity)
                      _ = r₀ * (2 * dampConst q) ^ K * m i₀ * F := by ring
                  positivity).trans ?_
              simp only [hH, hcG, ↓reduceIte, hκ]
              have hm := (Nat.cast_nonneg (α := ℝ) (memAt x d s.2.2.1 (edgePromoted c i₀)))
              have hF := prod_nonneg fun i (_ : i ∈ univ.filter (· ∉ I)) => hν (c.2.2.2.1 i).1
              split_ifs with h₁ h₂ h₂
              · exact le_of_eq (by simp only [edgePromoted]; ring)
              · exact absurd (by
                  obtain ⟨hv, hdet⟩ := h₁
                  obtain ⟨-, hban, hD₁, hD₂, -⟩ := hv
                  rw [edgePad_eq_omitProd] at hD₁ hD₂
                  exact ⟨hD₁, hD₂, hban, (rawDet_iff s c).1 hdet⟩) h₂
              · rw [mul_zero]
                positivity
              · simp
          _ = ∑ σ, ∑ z', ∑ lab ∈ labChoices x d I,
                ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)), κ * H σ z' lab := by
              rw [sum_filter, sum_rawChoices]
              refine sum_congr rfl fun σ _ => sum_congr rfl fun z' _ => sum_congr rfl fun lab _ =>
                sum_congr rfl fun σ' _ => ?_
              by_cases hG' : freshOf I lab ∈ G
              · rw [ite_eq_left hG']
              · rw [ite_eq_right hG']
                simp [hH, hG']
          _ = (((padCount x + 1).factorial ^ K : ℕ) : ℝ) * κ *
                ∑ t ∈ univ ×ˢ
                  (univ ×ˢ labChoices x d I),
                  H t.1 t.2.1 t.2.2 := by
              simp only [sum_const, card_univ, nsmul_eq_mul, card_edgeSymm, sum_product, mul_sum]
              refine sum_congr rfl fun σ _ => sum_congr rfl fun z' _ => sum_congr rfl fun lab _ => ?_
              ring
          _ ≤ _ :=
              mul_le_mul_of_nonneg_left hA (by positivity)
          _ = _ := by
              rw [hκ, hr₀, div_pow, show (4 * dampConst q) ^ K = 2 ^ K * (2 * dampConst q) ^ K by
                rw [← mul_pow]; ring]
              push_cast
              field_simp) ?_
    rw [show (rawChoices x d Y d₀ u v r S I).filter (fun c => ¬ freshOf I c.2.2.2.1 ∈ G) = (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ Bad) from filter_congr fun c hc => by
          simp only [hG, hBad, mem_filter, freshOf_mem_freshDraws hc, true_and]]
    refine (sum_rawAmp_fresh_le hq hq₁ hU hdisj hV hb s S I Bad).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
          (pow_le_pow_right₀ (by simp)
            ((card_le_univ I).trans (by simp)))) (by norm_num))
      (sum_bad_le hdisj hV hb hgood hI)
      (sum_nonneg fun T _ => prod_nonneg fun i _ => (primeWeight_nonneg_of hV hb) _) (by positivity)
  · -- a source failing the second good-state test has no admissible edge
    refine le_trans (le_of_eq (sum_eq_zero fun c _ => ?_)) (by positivity)
    unfold rawAmp
    exact ite_eq_right fun h => absurd h.1.2.2.2.2.2.1.2 hgood

