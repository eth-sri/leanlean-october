module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleCostB
public import Chazelle.Core.OracleCost
public import Chazelle.Cost.Oracle

/-!
# Lemma 3.6 (WP-H), part 27: the query fits its budget

`qcost_le`: the cost of the query (loading, the top test, the chord search, the scan of `D*`,
four locations and cluster scans) is at most `κq (γ^{1/3} (m + 1)^{2/3} + 1)`.  The ingredients:
Lemma 2.3 (`K γ ≤ 60 (2 m + 7)` chords, degree cap `4`), at most `5 (K + 1)` arcs, the book of
`μ ≤ A + 3` nodes with `k` minimal (`OracleQ.scan_le_gen`), and `⌈log₂ x⌉ ≤ 8 x^{2/3}`
(`Chazelle.Cost.clog_le_eight_rpow`) for the binary searches.
-/

namespace Chazelle.Core.OracleR

open OracleQ OracleBook

@[expose] public section

variable {P : Polygon} {m : ℕ → ℕ} {O E : ℕ} {V : QV} {H : Host} {C : Chain} {N : NF}
  {B : BookData} {k : ℕ}

/-- The chord family has one chord per record. -/
theorem chords_ncard {Q : Polygon} (hN : C.model.IsNF Q N) :
    (N.F C.model Q).ncard = N.chords.length := by
  classical_hinj

section
variable (h : QAt P m O E V H C N B k)
include h

/-- **Lemma 2.3 for the structure**: `K γ ≤ 60 (2 m + 7)`. -/
theorem QAt.chords_le :
    V.K * m (O + 2) ≤ 60 * (2 * V.m + 7) := by
  have hC := h.canon
  have := (walkAx_of_goodModel (Or.inl ⟨C, h.simple, rfl⟩)).lemma23_walk hC.1.1.2.1 hC.1.1.1 hC.2.1 hC.2.2.1
  rw [chords_ncard hC.1, walk_n] at this
  rw [h.hK, show V.m = C.m by
      obtain ⟨-, -, -, hd2, -⟩ := h.desc; rw [← h.dm, hd2]]; linarith

/-- The cost constant of the query. -/
def κq : ℕ := 2 * 10 ^ 12

attribute [grind =] κq

/-- **The query fits its budget.** -/
theorem QAt.qcost_le :
    ((100 + (715 * V.L + 700 + dstarCost m V +
      4 * candCost V (NCof (min (m (O + 2)) (2 * V.m + 7))) (8 * k ^ 2) + 500) : ℕ)) ≤
      κq * ((m (O + 2)) ^ ((1 : ℝ) / 3) * ((V.m : ℝ) + 1) ^ ((2 : ℝ) / 3) + 1) := by
  have hP := h.simple
  have_hC_4
  set γ := m (O + 2) with hγdef
  set w := min γ (2 * V.m + 7) with hwdef
  have hγ1 := gamma_pos hP hC
  have hKγ : V.K * γ ≤ 60 * (2 * V.m + 7) := h.chords_le
  have hK : V.K ≤ 60 * (2 * V.m + 7) := le_trans (Nat.le_mul_of_pos_right _ hγ1) hKγ
  have hA5 : V.A ≤ 5 * (V.K + 1) := by
    have := arcs_le_regions hP hC
    rw [regions_eq hP hC.1] at this
    rw [h.hA, h.hK]; omega
  have hμ := h.μ_A
  have hds : dstarCost m V ≤ 7 * k ^ 2 * (NCof w + 6) + 4 := h.dstarCost_le hP
  have hscan := scan_le_gen (w := w) hγ1 (by
      have h2 : V.K * (γ + 1) ≤ 2 * (V.K * γ) := by nlinarith
      calc V.μ * (γ + 1) ≤ (5 * V.K + 8) * (γ + 1) := auto Nat.mul_le_mul_right
        _ = 5 * (V.K * (γ + 1)) + 8 * (γ + 1) := by ring
        _ ≤ 4200 * (2 * V.m + 1) + 8 * (γ + 1) := by omega) h.k_min
    (min_le_left _ _) (min_le_right _ _)
  set G := γ ^ ((1 : ℝ) / 3) * ((V.m : ℝ) + 1) ^ ((2 : ℝ) / 3) with hG
  have hG1 : (V.m + 1) ^ ((2 : ℝ) / 3) ≤ G := by
    have : 1 ≤ (γ : ℝ) ^ ((1 : ℝ) / 3) :=
      auto Real.one_le_rpow (by exact_mod_cast hγ1)
    have h0 : 0 ≤ ((V.m : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith
  have hlog := Chazelle.Cost.clog_le_eight_rpow (V.A + V.K)
  have hpow : ((V.A + V.K : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ 2525 * G := by
    have e1 : ((V.A + V.K : ℕ)) ^ ((2 : ℝ) / 3) ≤ (2525 * ((V.m : ℝ) + 1)) ^ ((2 : ℝ) / 3) :=
      auto Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega))
    rw [auto Real.mul_rpow _ (by positivity)] at e1
    have e2 : (2525 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2525 := by
      have := auto Real.rpow_le_rpow_of_exponent_le (x := 2525) _
        (show 2 / 3 ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have e3 : 0 ≤ ((V.m : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
    nlinarith
  have hLR : V.L ≤ 20200 * G + 1 := by
    have : V.L ≤ (Nat.clog 2 (V.A + V.K) : ℝ) + 1 := by exact_mod_cast h.L_le
    linarith
  -- the scans in reals
  set X := k ^ 2 with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ h.k_pos
  have hscan' : (w + 1) * X ≤ 134688 * G := by
    grind
  -- the cost in naturals
  have hcR : ((100 + (715 * V.L + 700 + dstarCost m V + 4 * candCost V (NCof w) (8 * X) + 500) :
      ℕ)) ≤ 23424 + 22715 * V.L + 7947142 * ((w + 1) * (X : ℝ)) := by
    exact_mod_cast (by
        unfold candCost
        rw [show NCof w = 5660 * w + 62500 by grind] at hds ⊢
        have hXw : w ≤ w * X := Nat.le_mul_of_pos_right _ hX1
        grind)
  rw [show (κq : ℝ) = 2 * 10 ^ 12 by unfold κq; norm_num]
  grind
