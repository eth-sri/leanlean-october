module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFTile
public import Chazelle.Core.RestoreFPieceGeo

/-!
# WP-E, the search: the walk vertices of a light key interval

The walk vertices of a closed key interval of weight `≤ 1` lie within `9` steps of its start edge
(at most one counted and seven uncounted walk edges come before them) — the cover of a kind-0
piece by its vertex tests.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Chazelle.Chain (sideInArc)
open DownHost ArcT

variable {n x l a b : ℝ} {M : Model} {j n0 p w u : ℕ} {Q : Polygon} {s e : WPos}

/-- The walk edges meeting the open cyclic key interval `(a, b)`. -/
def MeetsArc (M : Model) (a b : ℝ) (p : ℕ) : Prop :=
  p < M.W.n ∧ ∃ t, 0 < t ∧ t < 1 ∧ sideInArc a b (p + t)

theorem wrapK_bounds (h0 : 0 ≤ x) (h1 : x < 2 * n) :
    0 ≤ wrapK n x ∧ wrapK n x < n := by
  grind [wrapK]

theorem unwrapK_wrapK (_hl : 0 ≤ l ∧ l < n) (h0 : l ≤ x) (h1 : x < l + n) :
    unwrapK n l (wrapK n x) = x := by
  grind [unwrapK, wrapK]

/-- **An edge of the unwrapped interval `[⌊a⌋, P)` meets the interval `(a, b)`.** -/
theorem meets_of_unwrapped (ha : 0 ≤ a ∧ a < M.W.n)
    (hb : 0 ≤ b ∧ b < M.W.n) (hab : a < unwrapK M.W.n a b) (hja : j + 1 > a)
    (hjb : j + 1 ≤ unwrapK M.W.n a b) (_hjn : j < a + M.W.n) :
    MeetsArc M a b (j % M.W.n) := by
  set n := M.W.n
  set y := (max a j + (j + 1)) / 2 with hy
  have hy2 : j < y := by
    grind
  have hy3 : y < j + 1 := by
    grind
  have hub := (unwrapK_bounds ha hb).2
  -- the wrapped point
  have huw := unwrapK_wrapK ha (show a < y by
      grind).le (by linarith)
  refine ⟨Nat.mod_lt _ (by exact_mod_cast (show (0 : ℝ) < n by grind)), y - j, by linarith, by linarith, ?_⟩
  have e : ((j % n : ℕ)) + (y - j) = wrapK n y := by
    unfold wrapK
    by_cases hj : j < n
    · rw [Nat.mod_eq_of_lt hj]
      have : y < n := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
        linarith
      grind
    · rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt (by
          have : (j : ℝ) < 2 * n := by linarith
          have : j < 2 * n := by exact_mod_cast this
          omega), ite_eq_right (by
          have : (n : ℝ) ≤ j := by exact_mod_cast (by omega : n ≤ j)
          linarith), auto Nat.cast_sub]; ring
  grind [unwrapK, sideInArc]

set_option hygiene false

local macro "obtain_Pn" : tactic => `(tactic| (
    obtain ⟨Pn, hPn, hPmod⟩ : ∃ Pn : ℕ, Pn = P ∧ Pn % n = p := by
      rw [hPdef]; unfold unwrapK
      split_ifs
      · exact ⟨p, rfl, Nat.mod_eq_of_lt hp⟩
      · exact_p
    have hsP : s.edge ≤ Pn := by
      have : (s.edge : ℝ) ≤ Pn := by linarith [hPb.1, hs.1]
      exact_mod_cast this
    set t := Pn - s.edge with htdef
    have hub := (unwrapK_bounds ha hke).2
    have htn : t ≤ n := by
      have : (Pn : ℝ) < s.edge + 1 + n := by linarith [hs.2.1]
      have : Pn < s.edge + 1 + n := by exact_mod_cast this
      omega
    have hmeet : ∀ d, d < t → MeetsArc M a b ((s.edge + d) % n) := fun d hd =>
      meets_of_unwrapped ha hke hab
        (by have : s.edge ≤ ((s.edge + d : ℕ) : ℝ) := by grind
            linarith [hs.2.1])
        (by have : ((s.edge + d : ℕ) : ℝ) + 1 ≤ Pn := by exact_mod_cast (by omega)
            grind)
        (by have : ((s.edge + d : ℕ) : ℝ) + 1 ≤ Pn := by exact_mod_cast (by omega)
            grind)
    set S := (fun d => (s.edge + d) % n) '' Set.Iio t with hS
    have hcS : S.ncard = t := by
      rw [hS, (show Set.InjOn (fun d => (s.edge + d) % n) (Set.Iio t) by
          intro x hx y hy hxy
          simp only [Set.mem_Iio] at hx hy
          by_contra hne'
          rcases Nat.lt_or_gt_of_ne hne' with h | h
          · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h.le).1 (Nat.ModEq.add_left_cancel' _ hxy)
            rcases k with _ | k
            all_goals grind
          · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h.le).1 (Nat.ModEq.add_left_cancel' _ hxy).symm
            rcases k with _ | k
            all_goals grind).ncard_image, Set.ncard_eq_toFinset_card', Set.toFinset_Iio]
      simp))

local macro "have_hkey" : tactic => `(tactic| (
    have hkey : a = s.edge + M.param Q s := rfl
    have ha : 0 ≤ a ∧ a < n := by
      have : (s.edge : ℝ) + 1 ≤ n := by exact_mod_cast hse
      constructor <;> linarith [hs.1, hs.2.1]
    have hab : a < unwrapK n a b := by
      have := unwrapK_bounds ha hke
      unfold unwrapK at *
      split_ifs at * with h1
      all_goals grind
    set P := unwrapK n a p with hPdef
    have hPb : a ≤ P ∧ P ≤ unwrapK n a b := by
      rcases hx with hx | hx | hx
      · have := (cyc_unwrap ha ha hke ⟨by positivity, by exact_mod_cast hp⟩ (by rw [unwrapK_self]; omega)).1 hx
        rw [unwrapK_self] at this; grind
      · rw [hPdef, hx, unwrapK_self]; grind
      grind))

local macro "rintro_x_3" : tactic => `(tactic| (
    rintro x ⟨⟨d, hd, rfl⟩, hc⟩
    obtain ⟨hlt, τ, h0, h1, hi⟩ := hmeet d hd
    exact ⟨hlt, hc, τ, h0, h1, hi⟩))

local macro "exact_finite_Iio" : tactic => `(tactic| (
    exact (Set.finite_Iio n).subset fun x hx => hx.1))

/-- **The walk vertices of a light closed key interval** are within `9` steps of its start edge. -/
theorem light_cover
    (hunc : {p | p < M.W.n ∧ ¬ M.counted p}.ncard ≤ 7)
    (hs : M.ProperPos Q n0 s) (hse : s.edge < M.W.n) (hke : 0 ≤ M.key Q e ∧ M.key Q e < M.W.n)
    (hne : M.key Q s ≠ M.key Q e) (hwt : M.arcWt (M.key Q s) (M.key Q e) ≤ 1)
    (hp : p < M.W.n) (hx : ClosedArc (M.key Q s) (M.key Q e) p) :
    ∃ t, t < 10 ∧ (s.edge + t) % M.W.n = p := by
  classical
  set_n_2
  have_hkey
  -- `P` is the natural `p` or `p + n`
  obtain_Pn
  have h1 : (S ∩ {p | M.counted p}).ncard ≤ 1 := by
    refine le_trans (Set.ncard_le_ncard ?_ ?_) hwt
    · rintro_x_3
    · exact_finite_Iio
  have h2 : (S \ {p | M.counted p}).ncard ≤ 7 := by
    refine le_trans (Set.ncard_le_ncard ?_ ?_) hunc
    · rintro x ⟨⟨d, hd, rfl⟩, hc⟩
      exact ⟨auto Nat.mod_lt, hc⟩
    · exact_finite_Iio
  have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S {p | M.counted p} ((Set.finite_Iio t).image _)
  refine ⟨t, by omega, ?_⟩
  rw [htdef, show s.edge + (Pn - s.edge) = Pn by omega, hPmod]

/-- **The steps from the start edge to a walk vertex of a closed key interval** are at most its
weight plus the uncounted edges. -/
theorem steps_le
    (hunc : {p | p < M.W.n ∧ ¬ M.counted p}.ncard ≤ u)
    (hs : M.ProperPos Q n0 s) (hse : s.edge < M.W.n) (hke : 0 ≤ M.key Q e ∧ M.key Q e < M.W.n)
    (hne : M.key Q s ≠ M.key Q e) (hwt : M.arcWt (M.key Q s) (M.key Q e) ≤ w)
    (hp : p < M.W.n) (hx : ClosedArc (M.key Q s) (M.key Q e) p) :
    ∃ t, t ≤ w + u ∧ (s.edge + t) % M.W.n = p ∧
      ((s.edge + t : ℕ)) = unwrapK M.W.n (M.key Q s) p := by
  classical
  set_n_2
  have_hkey
  -- `P` is the natural `p` or `p + n`
  obtain_Pn
  have h1 : (S ∩ {p | M.counted p}).ncard ≤ w := by
    refine le_trans (Set.ncard_le_ncard ?_ ?_) hwt
    · rintro_x_3
    · exact_finite_Iio
  have h2 : (S \ {p | M.counted p}).ncard ≤ u := by
    refine le_trans (Set.ncard_le_ncard ?_ ?_) hunc
    · rintro x ⟨⟨d, hd, rfl⟩, hc⟩
      exact ⟨auto Nat.mod_lt, hc⟩
    · exact_finite_Iio
  have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S {p | M.counted p} ((Set.finite_Iio t).image _)
  refine ⟨t, by omega, ?_, ?_⟩
  · rw [htdef, show s.edge + (Pn - s.edge) = Pn by omega, hPmod]
  · rw [htdef, show s.edge + (Pn - s.edge) = Pn by omega, hPn]
