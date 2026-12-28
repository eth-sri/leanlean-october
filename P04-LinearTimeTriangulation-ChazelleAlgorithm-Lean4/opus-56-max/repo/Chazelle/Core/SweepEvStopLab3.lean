module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopLab2
public import Chazelle.Core.SweepEvStep

/-!
# The sweep (WP-D), stage 2: the side labels of an anchored stop chord (part 3)

* `slb_nonfused_kind`: a chord of `F₂⁺` in no chord of `S₂` is shot from the shared vertex or the
  top of `C₂`;
* `slb_nonfused_tie`: two such chords never make a tie at a vertex position of the open right
  stretch other than the split vertex;
* `slb_tieOut`: at the split vertex, a tie of a chord attached on the `C₁` part and a chord whose
  other attachments are off the stretch is `TieOut`.
-/

namespace Chazelle.Core.SweepEv

open Set Sweep
open Chazelle.Visibility (rayPt)
open WalkEmbed

@[expose] public section

variable {a w : Point} {σ ρ : ℝ} {S₂ : Set (Set Point)} {e e' G : Set Point} {Q : Polygon}

variable {J : Merge.Junction}

/-- A point of a shoot lies on the ray. -/
theorem slb_shoot_pt {C : Chain} (hw : w ∈ C.shoot a σ) :
    w.2 = a.2 ∧ ∃ s, 0 ≤ s ∧ w.1 = a.1 + σ * s := by
  unfold Chain.shoot at hw
  obtain ⟨u, hu0, hu1, rfl⟩ := Geometry.mem_segment_iff_lerp.1 hw
  refine ⟨by grind, u * C.hitParam a σ,
    mul_nonneg hu0 (Real.sInf_nonneg fun _ ht => ht.1.le), ?_⟩
  grind

section
variable (hS₂ : S₂ ⊆ J.right.augChords) (he : e ∈ J.F₂plus S₂)
include hS₂ he

/-- A chord of `F₂⁺` in no chord of `S₂`: a shared chord or a top chord. -/
theorem slb_nonfused_kind
    (hnf : ∀ c ∈ S₂, ¬ e ⊆ c) :
    ∃ a σ, (a = J.shared ∨ a = J.right.top) ∧ (σ = 1 ∨ σ = -1) ∧
      e = J.whole.shoot a σ := by
  rcases f2_cases he with ⟨c, hc, a, σ, ha, -, rfl⟩ | ⟨σ, hσ, -, rfl⟩ | ⟨σ, hσ, -, rfl⟩
  · exact absurd (auto shoot_sub_end) (hnf c hc)
  · exact ⟨_, σ, Or.inl rfl, hσ, rfl⟩
  · exact ⟨_, σ, Or.inr rfl, hσ, rfl⟩

/-- **No tie of two non-fused chords** at a point other than the shared vertex and the top of
`C₂`. -/
theorem slb_nonfused_pt
    (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e)
    (hnf : ∀ c ∈ S₂, ¬ e ⊆ c) (hnf' : ∀ c ∈ S₂, ¬ e' ⊆ c) (hw : w ∈ e)
    (hw' : w ∈ e') (hwv : w ≠ J.shared) (hwt : w ≠ J.right.top) : False := by
  obtain ⟨a, σ, ha, hσ, rfl⟩ := slb_nonfused_kind hS₂ he hnf
  obtain ⟨a', σ', ha', hσ', rfl⟩ := slb_nonfused_kind hS₂ he' hnf'
  obtain ⟨h2, s, hs, h1⟩ := slb_shoot_pt hw
  obtain ⟨h2', s', hs', h1'⟩ := slb_shoot_pt hw'
  have haa : a = a' := by
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · rfl
    · exact auto shared_eq_top_of_snd J
    · exact (auto shared_eq_top_of_snd J).symm
    grind
  have hs0 : s = 0 := by
    have := auto (mul_eq_zero.1 (show σ * (s + s') = 0 by grind)).resolve_left
    linarith
  grind

end

/-- **No tie of two non-fused chords** at a vertex position of the open right stretch other than
the split vertex. -/
theorem slb_nonfused_tie (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e)
    (hnf : ∀ c ∈ S₂, ¬ e ⊆ c) (hnf' : ∀ c ∈ S₂, ¬ e' ⊆ c) {d : ℕ} (hd : d < Lst J)
    (hd0 : d ≠ 0) (hdr : d ≠ J.rL1)
    (hA : J.whole.model.W.SideAttach e ((gW J + d) % J.whole.model.W.n) 0)
    (hA' : J.whole.model.W.SideAttach e' ((gW J + d) % J.whole.model.W.n) 0) :
    False := by
  have_hC
  have hoff := hC.off_M hd le_rfl zero_lt_one
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
  have h2 : d + 1 ≤ ((J.rL1 + J.rL2 : ℕ) : ℝ) := by
    exact_mod_cast hd
  by_cases hwt : J.whole.model.W.sidePt ((gW J + d) % J.whole.model.W.n) 0 =
      J.right.top
  · exact auto no_tie_at_top2 J hP hS₂.2.1 hS₂.1 hd _ he he' (Ne.symm hne)
  · exact slb_nonfused_pt hS₂.2.1 he he' hne hnf hnf' hA.2.2.2.1 hA'.2.2.2.1 (fun h =>
        off_shared_out J hP hS₂.2.1 hS₂.1 (Nat.mod_lt _ hC.n_pos) le_rfl zero_lt_one h (show 0 < off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
      ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + 0) ∧
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
        ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + 0) <
        ((J.rL1 + J.rL2 : ℕ)) by
          grind)) hwt

/-- In case G the slit has positive length. -/
theorem slb_rδ_pos (h : J.rL1 < Lst J) : 0 < J.rδ := by
  unfold Lst at h
  unfold Merge.Junction.rL2 at h
  unfold Merge.Junction.rδ
  grind

/-- **The tie at the split vertex leaving the stretch** (`TieOut`). -/
theorem slb_tieOut (hP : J.P.Simple)
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂) (he' : e' ∈ J.F₂plus S₂) (hne : e' ≠ e) (hlt : J.rL1 < Lst J)
    (hd0 : J.rL1 ≠ 0)
    (hA : J.whole.model.W.SideAttach e ((gW J + J.rL1) % J.whole.model.W.n) 0)
    (hA' : J.whole.model.W.SideAttach e' ((gW J + J.rL1) % J.whole.model.W.n) 0)
    (hK : ∃ q s, J.whole.model.W.SideAttach e q s ∧ (Lst J) ≤ J.oW (q + s))
    (hOff : OffOut J e' ((gW J + J.rL1) % J.whole.model.W.n) 0)
 (hρ : ρ = 1 ∨ ρ = -1)
    (hS : J.whole.model.SideOf ρ e G) (hS' : J.whole.model.SideOf ρ e' G) :
    TieOut J S₂ G := by
  have_hC
  have hsplit : J.whole.model.W.sidePt ((gW J + J.rL1) % J.whole.model.W.n) 0 =
      J.right.top := sidePt_split J hP hS₂.2.1 hS₂.1 hlt
  have hsplit' := sidePt_split J hP hS₂.2.1 hS₂.1 hlt
  obtain ⟨q, s, hB, hBo⟩ := hK
  obtain ⟨pb', tb', hB', hBne'⟩ := far_attach hC.hM (hF.2.1 he') J.right.top
  refine ⟨e, e', J.rL1, q, pb', s, tb', ρ, he, he', hne, hd0, hlt, hA, hA', hB, hB', by
      intro h
      obtain ⟨rfl, rfl⟩ := hC.hM.attach_unique (hC.hF he) hB hA h
      have : J.oW (((gW J + J.rL1) % J.whole.model.W.n : ℕ) + 0) = J.rL1 + 0 := auto hC.off_M
      have : J.rL1 < (Lst J : ℝ) := by exact_mod_cast hlt
      linarith,
    by grind, fun h => ?_, hOff pb' tb' hB' (by grind), hρ,
    hS, hS', hsplit ▸ hA.2.2.2.1, hsplit ▸ hA'.2.2.2.1⟩
  have : (Lst J) ≤ off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (q + s) :=
    hBo
  have : ((J.rL1 + J.rL2 : ℕ)) = (Lst J : ℝ) := rfl
  linarith
