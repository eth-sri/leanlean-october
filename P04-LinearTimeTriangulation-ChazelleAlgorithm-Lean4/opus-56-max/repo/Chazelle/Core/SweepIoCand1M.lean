module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoSpec
public import Chazelle.Core.SweepEvGenM

/-!
# The sweep RAM (WP-D), answers: the candidate step of side `1`, mathematics

* `onCB_of_right`, `onCB_of_left`: candidates of `C₂` (`C₁`) are candidates of `C`;
* `freeAt_left_of`, `freeAt_right_of`: a free direction for `C` is free for `C₁` (`C₂`) below its
  top;
* `whole_hit_cases`: below both tops the first hit of `C` is that of `C₁` or of `C₂`;
* `whole_hit_above`: above the top of `C₁` it is that of `C₂`;
* `hit_onCB`: the first hit is a point of the chain or of the box, at a positive parameter.
-/

namespace Chazelle.Core.SweepIo

open Set Filter Topology Sweep
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Chain (sideLeft)

@[expose] public section

section M
variable {x z : Point} {σ : ℝ}

variable (J : Merge.Junction)

theorem radius_right : J.right.radius = J.whole.radius := FuseMath.radius_of_P J rfl
theorem radius_left : J.left.radius = J.whole.radius := FuseMath.radius_of_P J rfl

theorem onCB_of_right (h : J.right.OnCB x) : J.whole.OnCB x := by
  rcases_h
  · exact Or.inl (J.right_set_subset h)
  all_goals grind [Chain.OnCB, radius_right]

theorem onCB_of_left (h : J.left.OnCB x) : J.whole.OnCB x := by
  rcases_h
  · exact Or.inl (J.left_set_subset h)
  all_goals grind [Chain.OnCB, radius_left]

theorem freeAt_left_of (hz : z.2 ≤ J.left.top.2) (h : J.whole.FreeAt z σ) :
    J.left.FreeAt z σ := by
  filter_upwards [h] with t ht
  exact auto dom_left J

theorem freeAt_right_of (hz : z.2 ≤ J.right.top.2) (h : J.whole.FreeAt z σ) :
    J.right.FreeAt z σ := by
  filter_upwards [h] with t ht
  exact auto dom_right J

section
variable (hσ : σ = 1 ∨ σ = -1)
include hσ

theorem whole_hit_cases (hz₁ : z.2 ≤ J.left.top.2)
    (hz₂ : z.2 ≤ J.right.top.2) :
    J.whole.hitParam z σ = J.left.hitParam z σ ∨ J.whole.hitParam z σ = J.right.hitParam z σ := by
  rw [whole_hitParam_eq_min J (hz₂.trans J.right_top_le) hσ, left_hitParam_eq J hz₁,
    right_hitParam_eq J hz₂]
  grind

theorem whole_hit_above (hz₂ : z.2 ≤ J.right.top.2)
    (hz₁ : J.left.top.2 < z.2) (hf : J.right.FreeAt z σ) :
    J.whole.hitParam z σ = J.right.hitParam z σ :=
  (whole_of_genuine_above₁ J hz₂ hz₁ hσ (auto (genuine_iff J.right hz₂ hσ).2)).2

end

end M

/-- **The first hit is a point of the chain or of the box.** -/
theorem hit_onCB (C : Chain) {z : Point} {σ : ℝ} (hz : z.2 ≤ C.top.2) (hσ : σ = 1 ∨ σ = -1)
    (hf : C.FreeAt z σ) : 0 < C.hitParam z σ ∧ C.OnCB (rayPt z σ (C.hitParam z σ)) := by
  obtain ⟨hT, hout, hin⟩ := auto Merge.hit_of_freeAt C
  set T := C.hitParam z σ with hTd
  refine ⟨hT, ?_⟩
  rcases (Merge.not_mem_dom_iff C (by grind)).1 hout with
    hb | hs
  · -- on the box boundary
    have h2 : |z.2| < C.radius := (C.dom_subset_box (hin (T / 2) (by linarith) (by linarith))).2
    have h1 : |z.1 + σ * T| ≤ C.radius := by
      by_contra hgt
      set δ := |z.1 + σ * T| - C.radius with hδ
      set t := T - min (T / 2) (δ / 2) with ht
      have hm1 : min (T / 2) (δ / 2) ≤ T / 2 := min_le_left _ _
      have hm0 : 0 < min (T / 2) (δ / 2) := by grind
      have hd := (C.dom_subset_box (hin t (by linarith) (by linarith))).1
      have h3 : |z.1 + σ * T| ≤ |z.1 + σ * t| + |σ * (T - t)| := by
        grind
      grind
    have : ¬ (|z.1 + σ * T| < C.radius ∧ |z.2| < C.radius) := hb
    grind [Chain.OnCB]
  · exact Or.inl hs
