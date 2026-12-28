module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseDrvBTopProg
public import Chazelle.Core.DownPhaseDrvBSize
public import Chazelle.Core.Setup

/-!
# Down-phase base (D9), top level, part 2: the math

* interior descriptors: `desc_int`, `liBit_iff`, `descWF_int`;
* `reg_sizes`: from the level invariant at a level with `γ = 2^(⌈βλ⌉+12)`, the bounds the region
  loop needs (`S₀ = 5 γ + 8` points per region, `Cm = γ + 2` walk edges per arc, `n ≤ Cm` when
  `K = 0`), from `regPts_length_le`, `arcCnt_le`, `n_le_of_empty`;
* `newLB_facts`: `L ++ newLB` is a valid chord list containing every vertex chord of `Q`
  (`newL_ok`, `newL_full`, `newL0_ok`, `newL0_full`);
* `count_le`: `K ≤ cnt λ (2^p + 1)` from (I3);
* `top_cost`: the total cost is `O(n)`.
-/

namespace Chazelle.Core.DrvB.BTop

open Chazelle.Visibility (chords)

@[expose] public section

/-! ## Interior descriptors -/

variable {m : ℕ → ℕ} {D A n K c p b Λ lam κR κS κD κB Cc Γ K₂ K' S₀ Cm Mb : ℕ} {Q : Polygon}

section
variable (h : ModelDescAt m D Q Q.interiorModel)
include h

theorem desc_int :
    m D = 1 ∧ (m (D + 1) = 1 ↔ Q.LeftInside) := by
  rcases h with ⟨-, H, C, -, hC⟩ | ⟨h1, h2, -⟩
  · exact absurd hC.symm (Restore.chainModel_ne_interior C Q)
  grind

theorem liBit_iff :
    liBit m D = true ↔ Q.LeftInside := by
  grind [desc_int]

end

theorem descWF_int {P : Polygon}
    (h : ModelDescAt m D P.sheared P.sheared.interiorModel) (hA : D + 6 ≤ A) :
    ModelDescWF P A m D :=
  ⟨hA, fun h0 => by have := (desc_int h).1; omega⟩

/-! ## Sizes of the regions -/

theorem host_run_length (hn : 1 ≤ n) : (Host.pts n [HostItem.run 0 (n - 1)]).length = n := by
  grind [Host.pts, HostItem.pts]

theorem topGrade_le' (n : ℕ) : topGrade n ≤ n := by
  exact Nat.clog_le_of_le_pow ((Nat.sub_le n 1).trans (Nat.lt_two_pow_self).le)

section sizes

variable {P : Polygon} {L : List (ℕ × ℕ × ℕ)} {E : List ℕ} {li : Bool} {γ : ℕ}

section
variable (hG : P.GoodEnv) (hok : P.sheared.interiorModel.ChordTriplesOK P.sheared L)
  (hperm : E.Perm (List.range (2 * L.length)))
  (hsort : E.Pairwise (P.sheared.interiorModel.codeLe P.sheared L))
include hG hok hperm hsort

/-- **The bounds of the region loop.** -/
theorem reg_sizes
    (hdeg : P.sheared.interiorModel.DegLe
      ((BuildNF.buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) 4)
    (hwt : P.sheared.interiorModel.Semigranular
      ((BuildNF.buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared) γ)
    (hli : li = true ↔ P.sheared.LeftInside) :
    (∀ r, r < L.length + 1 → (ptsB li P.sheared L E r).length ≤ 5 * γ + 8) ∧
      (L.length = 0 → P.n ≤ γ + 2) ∧
      (∀ r, r < L.length + 1 →
        ∀ j ∈ ((BuildNF.buildNF P.sheared.interiorModel P.sheared L E).region r).arcs,
          arcCnt P.n ((BuildNF.buildNF P.sheared.interiorModel P.sheared L E).arc j) ≤ γ + 2) := by
  have_hQ
  have_hn
  have hn3 : 3 ≤ P.sheared.n := by have := hQ.1; omega
  by_cases hK : L.length = 0
  · have hL := List.length_eq_zero_iff.1 hK
    subst hL
    have hnγ := n_le_of_empty hQ (by
        have := hperm.length_eq
        grind) hwt
    refine ⟨fun r _ => ?_, by omega, fun r _ j _ => ?_⟩
    · unfold ptsB
      rw [ite_eq_left hK, wlist_length, auto host_run_length]
      omega
    · unfold arcCnt
      have := Nat.mod_lt (((BuildNF.buildNF P.sheared.interiorModel P.sheared [] E).arc j).e.edge +
        P.n - ((BuildNF.buildNF P.sheared.interiorModel P.sheared [] E).arc j).s.edge)
        (show 0 < P.n by omega)
      omega
  · obtain ⟨-, -, -, reg, hRC, hCS, hAO, hRO, -⟩ := auto DownMath.isNF_build
    have B : BaseCtx P.sheared L E reg li := ⟨hQ, (goodShear_epsOf hG.2).2.1, hok, hperm, hsort, by omega,
      ⟨hRC, hCS, hAO, hRO⟩, hli⟩
    have hR : ∀ r, r < L.length + 1 →
        r < (BuildNF.buildNF P.sheared.interiorModel P.sheared L E).nRegions := fun r hr => by
      grind [NF.nRegions, BuildNF.buildNF]
    refine ⟨fun r hr => ?_, by omega, fun r hr j hj => ?_⟩
    · unfold ptsB
      rw [ite_eq_right hK]
      have h1 := regPts_length_le B (hR r hr) hwt
      have h2 := hdeg _ (B.hregs.1.1 r (hR r hr))
      have h3 : (P.sheared.interiorModel.deg
          ((BuildNF.buildNF P.sheared.interiorModel P.sheared L E).F P.sheared.interiorModel P.sheared)
          (reg r) + 1) * γ ≤ 5 * γ := auto Nat.mul_le_mul_right
      omega
    · have := arcCnt_le B (hR r hr) hwt hj
      grind

/-- **The completed chord list**: valid, and containing every vertex chord of `Q`. -/
theorem newLB_facts
    (hli : li = true ↔ P.sheared.LeftInside) :
    P.sheared.interiorModel.ChordTriplesOK P.sheared (L ++ newLB li P.sheared L E) ∧
      chords P.sheared ⊆ famL P.sheared.interiorModel P.sheared (L ++ newLB li P.sheared L E) := by
  have_hQ
  have hDH : P.sheared.DistinctHeights := (goodShear_epsOf hG.2).2.1
  by_cases hK : L.length = 0
  · rw [newLB_zero li P.sheared E hK]
    have hL := List.length_eq_zero_iff.1 hK
    subst hL
    exact ⟨auto newL0_ok, auto newL0_full⟩
  · rw [auto newLB_pos li P.sheared E]
    obtain ⟨-, -, -, reg, hRC, hCS, hAO, hRO, -⟩ := auto DownMath.isNF_build
    have B : BaseCtx P.sheared L E reg li := ⟨hQ, hDH, hok, hperm, hsort, by omega,
      ⟨hRC, hCS, hAO, hRO⟩, hli⟩
    exact ⟨newL_ok B, newL_full B⟩

end

end sizes

/-! ## Counts and costs -/

/-- (I3) as a bound: `K ≤ cnt (2^p + 1)`. -/
theorem count_le (h : K * 2 ^ b ≤ c * (2 ^ p + 2 ^ b)) : K ≤ c * (2 ^ p + 1) := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  exact auto Nat.le_of_mul_le_mul_right (h.trans (by
      calc c * (2 ^ p + 2 ^ b) ≤ c * ((2 ^ p + 1) * 2 ^ b) := Nat.mul_le_mul_left _ (by
          have : 2 ^ p ≤ 2 ^ p * 2 ^ b := auto Nat.le_mul_of_pos_right
          grind)
        _ = c * (2 ^ p + 1) * 2 ^ b := by ring))

/-- A count below the threshold is at most the sum of the counts below it. -/
theorem cnt_le_sum (cnt : ℕ → ℕ) (h : lam < Λ) :
    cnt lam ≤ ∑ i ∈ Finset.range Λ, cnt i :=
  auto Finset.single_le_sum (f := cnt) _ (Finset.mem_range.2 h)

theorem clog_le_self (m : ℕ) : Nat.clog 2 m ≤ m :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

/-- **The cost constant of the top level.** -/
def topK (κR κS κD κB Cc Γ : ℕ) : ℕ :=
  κR * (3 * Cc + 1) * (5 * Γ + 9) * (Γ + 3) + κS * (9 * Cc + 2) * (20 * Γ + 33) +
    (κD + κB) * (3 * Cc + 2) + 40

attribute [grind =] topK

theorem topK_ge (h : 1 ≤ κS) : 20 * Γ + 73 ≤ topK κR κS κD κB Cc Γ := by
  unfold topK
  have h1 : 1 ≤ κS * (9 * Cc + 2) := by grind
  have h2 : 20 * Γ + 33 ≤ κS * (9 * Cc + 2) * (20 * Γ + 33) := auto Nat.le_mul_of_pos_left
  omega

/-- **The total cost is linear.** -/
theorem top_cost (hK : K ≤ Cc * (2 * n + 3))
    (hK₂ : K₂ ≤ 2 * n) (hA : A ≤ 2 * K + 1) (hK' : K' ≤ K + K₂) (hS₀ : S₀ ≤ 5 * Γ + 8)
    (hCm : Cm ≤ Γ + 2) (hMb : Mb ≤ 20 * Γ + 32) :
    16 * n + 30 + κR * (K + 1) * (S₀ + 1) * (Cm + 1) +
        κS * (K + K₂ + A + 1) * (Nat.clog 2 Mb + 1) + κD * (K + K₂ + 1) + κB * (K' + 1) ≤
      topK κR κS κD κB Cc Γ * (n + 1) := by
  have e : topK κR κS κD κB Cc Γ * (n + 1) =
      κR * ((3 * Cc + 1) * (n + 1)) * (5 * Γ + 9) * (Γ + 3) +
        κS * ((9 * Cc + 2) * (n + 1)) * (20 * Γ + 33) + κD * ((3 * Cc + 2) * (n + 1)) +
        κB * ((3 * Cc + 2) * (n + 1)) + 40 * (n + 1) := by
    grind
  have hX3 : K + K₂ + 1 ≤ (3 * Cc + 2) * (n + 1) := by
    grind
  have t1 : κR * (K + 1) * (S₀ + 1) * (Cm + 1) ≤
      κR * ((3 * Cc + 1) * (n + 1)) * (5 * Γ + 9) * (Γ + 3) :=
    auto Nat.mul_le_mul (auto Nat.mul_le_mul (auto Nat.mul_le_mul_left))
  have t2 : κS * (K + K₂ + A + 1) * (Nat.clog 2 Mb + 1) ≤
      κS * ((9 * Cc + 2) * (n + 1)) * (20 * Γ + 33) :=
    Nat.mul_le_mul (auto Nat.mul_le_mul_left) (by grind [clog_le_self])
  have t3 : κD * (K + K₂ + 1) ≤ κD * ((3 * Cc + 2) * (n + 1)) := Nat.mul_le_mul_left _ hX3
  have t4 : κB * (K' + 1) ≤ κB * ((3 * Cc + 2) * (n + 1)) := auto Nat.mul_le_mul_left
  omega
