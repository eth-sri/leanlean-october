module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutDecide
public import Chazelle.Core.ShootCutTile

/-!
# WP-G, part 28: the plan of the general case

* `arcWt_ge`: a stretch of `L` counted edges inside the unwrapped interval `[A, T]` of an arc
  (within one lap) weighs at least `L`: every stretch of the main loop is at most `γ` long;
* `key_eq_of_unw`: two keys congruent modulo `n` are equal;
* `plan`: in the general case (not `SAME`, not a single piece) the first walk vertex `c₀` and the
  final one `f` have unwrapped positions `k_s < U₀ ≤ F ≤ T < U₀ + n`
  (`T = k_s + len (k_s, k_e)`), with `F < T` iff a last piece is handed.
-/

namespace Chazelle.Core

@[expose] public section

open Chazelle.Chain (sideInArc)

namespace ShootCut

variable {a b A T n x y : ℝ} {v L N : ℕ}

/-- **A stretch of counted edges** inside the unwrapped interval of an arc weighs at least its
length. -/
theorem arcWt_ge (C : Chain)
    (ha : 0 ≤ a ∧ a < ((2 * C.m + 7 : ℕ))) (hb : 0 ≤ b ∧ b < ((2 * C.m + 7 : ℕ)))
    (hA : ∃ i : ℤ, A = a + i * ((2 * C.m + 7 : ℕ)))
    (hT : ∃ k : ℤ, T = b + k * ((2 * C.m + 7 : ℕ)))
    (hTA : T ≤ A + ((2 * C.m + 7 : ℕ))) (hv6 : 6 ≤ v % (2 * C.m + 7))
    (hvL : v % (2 * C.m + 7) + L ≤ 2 * C.m + 6) (hAv : A ≤ v) (hvT : v + L ≤ T) :
    L ≤ C.model.arcWt a b := by
  set_n
  set c := v % n with hc
  unfold Model.arcWt
  have hW : C.model.W.n = n := chainModel_n C
  have := Set.ncard_le_ncard (show ((Finset.Ico c (c + L) : Finset ℕ) : Set ℕ) ⊆
      {p : ℕ | p < C.model.W.n ∧ C.model.counted p ∧
        ∃ t : ℝ, 0 < t ∧ t < 1 ∧ sideInArc a b (p + t)} by
      intro p hp
      simp only [Finset.coe_Ico, Set.mem_Ico] at hp
      refine ⟨by omega, auto (auto chainModel_counted_iff C p).2, 1 / 2, by norm_num, by norm_num, ?_⟩
      have hpn : ((p : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega)
      refine sideInArc_unw (by grind) ha.1 ha.2 hb.1 hb.2 (by positivity) (by linarith) hA
        (X := v + ((p - c : ℕ)) + 1 / 2) ⟨((v / n : ℕ)), ?_⟩ hT ?_ ?_ hTA
      · rw [Int.cast_natCast, show v = c + ((v / n : ℕ) : ℝ) * n by
            have := Nat.mod_add_div v n
            exact_mod_cast (by grind)]
        push_cast [show c ≤ p by omega]
        ring
      · grind
      · have : ((p - c : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast (by omega)
        linarith) ((Set.finite_lt_nat _).subset fun p hp => hp.1)
  rw [Set.ncard_coe_finset, Nat.card_Ico] at this
  omega

/-- **Two keys congruent modulo `n`** in `[0, n)` are equal. -/
theorem key_eq_of_unw (hn : 0 < n) (hx : 0 ≤ x ∧ x < n) (hy : 0 ≤ y ∧ y < n)
    {i j : ℤ} (h : x + i * n = y + j * n) : x = y := by
  have hij : ((i - j : ℤ)) * n = y - x := by grind
  have h3 : i - j > -1 := by exact_mod_cast (show ((i - j : ℤ) : ℝ) > -1 by
                                 by_contra hc; nlinarith)
  have h4 : i - j < 1 := by exact_mod_cast (show ((i - j : ℤ) : ℝ) < 1 by
                                by_contra hc; nlinarith)
  grind

/-- The walk edge `p` is in the uncounted block. -/
def InUB (m p : ℕ) : Prop := p ≤ 5 ∨ p = 2 * m + 6

attribute [grind =] InUB

instance (m p : ℕ) : Decidable (InUB m p) := inferInstanceAs (Decidable (_ ∨ _))

/-- The position of a walk edge in the uncounted block (`0` for `2m + 6`, `p + 1` for `p ≤ 5`). -/
def uIx (p : ℕ) : ℕ := if p ≤ 5 then p + 1 else 0

/-- The core hands a single piece `[s, e]` from `first`. -/
def Done (m e₁ e₂ : ℕ) : Prop :=
  (InUB m e₁ ∧ InUB m e₂ ∧ uIx e₁ < uIx e₂) ∨ (¬ InUB m e₁ ∧ InUB m e₂ ∧ ¬ e₁ + 1 < 2 * m + 6)

/-- The first walk vertex of the main loop. -/
def c0Of (m e₁ : ℕ) : ℕ := if e₁ ≤ 5 ∨ e₁ = 2 * m + 6 then 6 else e₁ + 1

/-- The final walk vertex of the main loop. -/
def fOf (m e₂ : ℕ) : ℕ := if e₂ ≤ 5 ∨ e₂ = 2 * m + 6 then 2 * m + 5 else e₂

attribute [grind =] uIx Done c0Of fOf

set_option hygiene false

local macro "rw_hT1" : tactic => `(tactic| (
    rw [hT1 hT]
    have : ((2 * C.m + 5 : ℕ) : ℝ) + 1 ≤ e₂ := by exact_mod_cast (by omega)
    grind))

local macro "have_hT" : tactic => `(tactic| (
    have hT : ks < ke := by
      have : (e₁ : ℝ) + 1 ≤ e₂ := by exact_mod_cast (by omega)
      grind))

local macro "have_e₁_5" : tactic => `(tactic| (
    have : (e₁ : ℝ) + 1 ≤ 6 := by exact_mod_cast (by omega)
    grind))

local macro "rwd_ite_eq_right" : tactic => `(tactic| (
    rwd [ite_eq_right]; exact auto Nat.mod_eq_of_lt))

local macro "rw_auto_4" : tactic => `(tactic| (
    rw [auto hT2]
    have : ((2 * C.m + 5 + n : ℕ) : ℝ) + 1 ≤ e₂ + n := by
      exact_mod_cast (by omega)
    grind))

local macro "refine_e₁_2" : tactic => `(tactic| (
    refine ⟨e₁ + 1, 2 * C.m + 5, ?_, ?_, ?_, by omega, by omega, ?_, fun _ => ?_, fun h => ?_⟩))

local macro "refine_m" : tactic => `(tactic| (
    refine ⟨6, 2 * C.m + 5, ?_, ?_, ?_, by omega, by omega, ?_, fun _ => ?_, fun h => ?_⟩))

/-- **The plan of the general case.** -/
theorem plan (C : Chain) (Q : Polygon) {s e : WPos}
    (hs : C.model.ProperPos Q N s) (he : C.model.ProperPos Q N e)
    (hs1 : s.edge < 2 * C.m + 7) (he1 : e.edge < 2 * C.m + 7)
    (hsame : ¬ (s.edge = e.edge ∧ C.model.key Q s < C.model.key Q e))
    (hdone : ¬ Done C.m s.edge e.edge) :
    ∃ U₀ F, U₀ % (2 * C.m + 7) = c0Of C.m s.edge ∧ C.model.key Q s < U₀ ∧
      F % (2 * C.m + 7) = fOf C.m e.edge ∧ U₀ ≤ F ∧ F < U₀ + (2 * C.m + 7) ∧
      F ≤ C.model.key Q s + len ((2 * C.m + 7 : ℕ))
        (C.model.key Q s) (C.model.key Q e) ∧
      ((InUB C.m e.edge ∨ 0 < C.model.param Q e) →
        F < C.model.key Q s + len ((2 * C.m + 7 : ℕ))
          (C.model.key Q s) (C.model.key Q e)) ∧
      (¬ (InUB C.m e.edge ∨ 0 < C.model.param Q e) →
        F = C.model.key Q s + len ((2 * C.m + 7 : ℕ))
          (C.model.key Q s) (C.model.key Q e)) := by
  set M := C.model
  set ks := M.key Q s with hks
  set ke := M.key Q e with hke
  set_n
  have hm1 := C.one_le
  have bs := key_bounds hs
  have be := key_bounds he
  have hkeq : ke = e.edge + M.param Q e := rfl
  have hT1 : ks < ke → ks + len n ks ke = ke := fun h => by grind [len]
  have hT2 : ¬ ks < ke → ks + len n ks ke = ke + n := fun h => by
    grind [len]
  set e₁ := s.edge with he₁
  set e₂ := e.edge with he₂
  unfold c0Of fOf
  rcases (show e₁ ≤ 5 ∨ e₁ = 2 * C.m + 6 ∨ (6 ≤ e₁ ∧ e₁ ≤ 2 * C.m + 5) by omega) with
    h1 | h1 | h1 <;>
  rcases (show e₂ ≤ 5 ∨ e₂ = 2 * C.m + 6 ∨ (6 ≤ e₂ ∧ e₂ ≤ 2 * C.m + 5) by omega) with
    h2 | h2 | h2
  -- the start in `0 … 5`
  · -- the end in `0 … 5`: `e₂ ≤ e₁`
    have hT : ¬ ks < ke := by
      rcases (show e₂ ≤ e₁ by
          grind).lt_or_eq with hlt | heq
      · have : (e₂ : ℝ) + 1 ≤ e₁ := by exact_mod_cast hlt
        grind
      grind
    refine_m
    · rw [ite_eq_left (Or.inl h1)]; exact auto Nat.mod_eq_of_lt
    · have_e₁_5
    · rw [ite_eq_left (Or.inl h2)]; exact auto Nat.mod_eq_of_lt
    all_goals grind
  · -- the end on `2m + 6`
    have_hT
    refine_m
    · rw [ite_eq_left (Or.inl h1)]; exact auto Nat.mod_eq_of_lt
    · have_e₁_5
    · rw [ite_eq_left (Or.inr h2)]; exact auto Nat.mod_eq_of_lt
    · rw_hT1
    · rw_hT1
    grind
  · -- the end on the double boundary
    have_hT
    refine ⟨6, e₂, ?_, ?_, ?_, by omega, by omega, ?_, fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left (Or.inl h1)]; exact auto Nat.mod_eq_of_lt
    · have_e₁_5
    · rwd_ite_eq_right
    all_goals grind
  -- the start on `2m + 6`
  · grind
  · -- both on `2m + 6`
    refine ⟨6 + n, 2 * C.m + 5 + n, ?_, ?_, ?_, by omega, by omega, ?_, fun _ => ?_, fun h => ?_⟩
    · rw [ite_eq_left (Or.inr h1), Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
    · have : e₁ + 1 ≤ ((6 + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
      grind
    · rw [ite_eq_left (Or.inr h2), Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
    · rw_auto_4
    · rw_auto_4
    grind
  · -- the start on `2m + 6`, the end on the double boundary
    have hT : ¬ ks < ke := by
      have : (e₂ : ℝ) + 1 ≤ e₁ := by exact_mod_cast (by omega)
      grind
    refine ⟨6 + n, e₂ + n, ?_, ?_, ?_, by omega, by omega, ?_, fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left (Or.inr h1), Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
    · have : e₁ + 1 ≤ ((6 + n : ℕ) : ℝ) := by exact_mod_cast (by omega)
      grind
    · rwd [ite_eq_right, Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
    all_goals grind
  -- the start on the double boundary
  · -- the end in `0 … 5`
    have hne : e₁ + 1 < 2 * C.m + 6 := by
      grind
    have hT : ¬ ks < ke := by
      have : (e₂ : ℝ) + 1 ≤ e₁ := by exact_mod_cast (by omega)
      grind
    refine_e₁_2
    · rwd_ite_eq_right
    · grind
    · rw [ite_eq_left (Or.inl h2)]; exact auto Nat.mod_eq_of_lt
    all_goals grind
  · -- the end on `2m + 6`
    have hne : e₁ + 1 < 2 * C.m + 6 := by
      grind
    have_hT
    refine_e₁_2
    · rwd_ite_eq_right
    · grind
    · rw [ite_eq_left (Or.inr h2)]; exact auto Nat.mod_eq_of_lt
    · rw_hT1
    · rw_hT1
    grind
  · -- both on the double boundary
    rcases (show e₁ < e₂ ∨ e₂ ≤ e₁ by omega) with h3 | h3
    · have_hT
      refine ⟨e₁ + 1, e₂, ?_, ?_, ?_, by omega, by omega, ?_, fun h => ?_, fun h => ?_⟩
      · rwd_ite_eq_right
      · grind
      · rwd_ite_eq_right
      all_goals grind
    · have hT : ¬ ks < ke := by
        rcases h3.lt_or_eq with hlt | heq
        · have : (e₂ : ℝ) + 1 ≤ e₁ := by exact_mod_cast hlt
          grind
        grind
      refine ⟨e₁ + 1, e₂ + n, ?_, ?_, ?_, by omega, by omega, ?_, fun h => ?_, fun h => ?_⟩
      · rwd_ite_eq_right
      · grind
      · rwd [ite_eq_right, Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
      all_goals grind
