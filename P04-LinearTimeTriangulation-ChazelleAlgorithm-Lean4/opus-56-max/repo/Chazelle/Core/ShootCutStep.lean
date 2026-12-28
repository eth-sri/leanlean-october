module

public import Chazelle.Auto
public import Chazelle.Core.ShootCutValid
public import Chazelle.Core.ShootCutWt
public import Chazelle.Core.ShootCutDyadic

/-!
# WP-G, part 13: the pieces of one step of the core

* `single_ok`: a single walk edge `[c, c + 1]` of the double boundary is a valid kind-0 piece;
* `stretch_up`, `stretch_down`: along a run stretch the walk visits consecutive vertices of `Q`;
* `blockUp_ok`, `blockDn_ok`: an aligned block of the dyadic cover of a stretch is a valid piece
  (kind `1` with its grade-table entry when `g ≥ 1`, kind `0` when `g = 0`).
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideE sideInArc)

namespace ShootCut

variable {c g Λ q L b e : ℕ}

variable {P : Polygon} {C : Chain} {m : ℕ → ℕ} {h γ : ℕ}

theorem proper_vtx' (P : Polygon) (C : Chain) (p : ℕ) :
    C.model.ProperPos P.sheared P.n ⟨p, 0⟩ := proper_vtx _ _ _ _

/-- **A single edge** between two walk vertices is a valid kind-0 piece. -/
theorem single_ok (e x0 dir pw : ℕ) (hc : c + 1 < 2 * C.m + 7) :
    PcOK P C m h γ ⟨⟨c, 0⟩, ⟨c + 1, 0⟩, 0, e, x0, dir, pw⟩ := by
  refine ⟨proper_vtx' P C _, proper_vtx' P C _, by grind, by omega, Or.inl rfl,
    fun _ => ?_, by grind⟩
  simp only [key_hgt0]
  exact auto wt_within C.model _ le_rfl

/-- **The grade of a block of weight at most `γ ≤ cap`** is processed and its granularity is
at most `cutGran γ`. -/
theorem block_grade (hg : 1 ≤ g) (hγ : 2 ^ g ≤ γ) (hcap : γ ≤ 2 ^ (Λ - 1)) :
    g < Λ ∧ gradeGran g ≤ cutGran γ := by
  have h1 : g ≤ Λ - 1 := by
    have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hγ.trans hcap)
    omega
  refine ⟨by
    omega, ?_⟩
  apply gradeGran_mono
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hγ.trans (auto Nat.le_pow_clog _ γ))

set_option hygiene false

local macro "have_hp_3" : tactic => `(tactic| (
    have hp := Nat.two_pow_pos g
    have e1 : (b + 1) * 2 ^ g = b * 2 ^ g + 2 ^ g := by ring
    rcases Nat.eq_zero_or_pos g with rfl | hg))

/-- **A block of an upward stretch** `[q, q + L]` (walk vertices `c + d ↦ Q.vtx (q + d)`). -/
theorem blockUp_ok (hwalk : ∀ d, d ≤ L →
      C.model.W.vtx (c + d) = P.sheared.vtx (q + d))
    (h6 : 6 ≤ c) (hcL : c + L ≤ 2 * C.m + 6) (hqL : q + L < P.n) (hLγ : L ≤ γ)
    (hcap : γ ≤ 2 ^ (m h - 1)) (hlo : q ≤ b * 2 ^ g) (hhi : (b + 1) * 2 ^ g ≤ q + L)
    (he : 1 ≤ g → e = entryAddr m h g b) :
    PcOK P C m h γ ⟨⟨c + (b * 2 ^ g - q), 0⟩, ⟨c + (b * 2 ^ g - q) + 2 ^ g, 0⟩,
      if 0 < g then 1 else 0, e, b * 2 ^ g, 1, 2 ^ g⟩ := by
  have_hp_3
  · grind [single_ok]
  · simp only [hg, ite_true]
    have hγ : 2 ^ g ≤ γ := by omega
    obtain ⟨hΛ, hgran⟩ := auto block_grade
    refine ⟨proper_vtx' P C _, proper_vtx' P C _, by grind, by grind, Or.inr rfl,
      by grind, fun _ => ⟨g, b, hg, hΛ, ?_, he hg, rfl, rfl, by omega, hgran,
        rfl, rfl, by grind, rfl, by grind, Or.inl rfl, fun d hd => ?_⟩⟩
    · unfold gradeCount
      have : b * 2 ^ g + 2 ^ g ≤ P.n - 1 := by omega
      have : b * 2 ^ g ≤ P.n - 2 := by omega
      have := (Nat.le_div_iff_mul_le hp).2 this
      omega
    · simp only [↓reduceIte]
      rwd [Nat.add_assoc, hwalk]
      grind

/-- **A block of a downward stretch** from the top `q` (walk vertices `c + d ↦ Q.vtx (q - d)`). -/
theorem blockDn_ok (hwalk : ∀ d, d ≤ L →
      C.model.W.vtx (c + d) = P.sheared.vtx (q - d))
    (h6 : 6 ≤ c) (hcL : c + L ≤ 2 * C.m + 6) (hq : q < P.n) (hLq : L ≤ q) (hLγ : L ≤ γ)
    (hcap : γ ≤ 2 ^ (m h - 1)) (hlo : q - L ≤ b * 2 ^ g) (hhi : (b + 1) * 2 ^ g ≤ q)
    (he : 1 ≤ g → e = entryAddr m h g b) :
    PcOK P C m h γ ⟨⟨c + (q - (b + 1) * 2 ^ g), 0⟩, ⟨c + (q - (b + 1) * 2 ^ g) + 2 ^ g, 0⟩,
      if 0 < g then 1 else 0, e, b * 2 ^ g, 0, 2 ^ g⟩ := by
  have_hp_3
  · grind [single_ok]
  · simp only [hg, ite_true]
    have hγ : 2 ^ g ≤ γ := by omega
    obtain ⟨hΛ, hgran⟩ := auto block_grade
    refine ⟨proper_vtx' P C _, proper_vtx' P C _, by grind, by grind, Or.inr rfl,
      by grind, fun _ => ⟨g, b, hg, hΛ, ?_, he hg, rfl, rfl, by omega, hgran,
        rfl, rfl, by grind, rfl, by grind, Or.inr rfl, fun d hd => ?_⟩⟩
    · unfold gradeCount
      have : b * 2 ^ g ≤ P.n - 2 := by omega
      have := (Nat.le_div_iff_mul_le hp).2 this
      omega
    · simp only [show 0 ≠ 1 by decide, ↓reduceIte]
      rwd [Nat.add_assoc, hwalk]
      grind
