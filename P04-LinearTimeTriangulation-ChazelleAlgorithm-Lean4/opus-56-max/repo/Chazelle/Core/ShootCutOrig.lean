module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutSeg

/-!
# WP-G, part 6: origins and hit points as symbolic points

On a regular host (`HostRegular`), every non-horizontal edge of the host polygon lies on the line
of an edge of `Q` (`HostEdgeOK`).  So a walk position of the chain model at the height of a
vertex `h` of `Q` on such a host edge is the symbolic point `onEdge e h` (`pos_eq_onEdge`); this is
how the ray-shooter turns walk-position origins into query origins of the Lemma 3.6 structure and
how it names hit points.

* `xAt_eq_of_line`: two points on a non-horizontal line define the same line;
* `edgeOf`: the edge of `Q` carrying a host edge;
* `pos_eq_onEdge`: the walk position at height code `h + 1` on a non-horizontal host edge.
* `firstHit_shift`: moving the origin along the ray line, behind every point of the set on that
  line, shifts the first-hit parameter.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open Chazelle.Geometry (lerp)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd xAt xAt_left xAt_right xAt_lerp)

namespace ShootCut

variable {u w a b z z' : Point} {e p h : ℕ} {sp₁ sp₂ : SymPt}

theorem goodEnv_distinct {P : Polygon} (hG : P.GoodEnv) : P.sheared.DistinctHeights :=
  (goodShear_epsOf hG.2).2.1

/-- A point lies on the line through `u` and `w` (as a graph over the height). -/
def OnLine (u w a : Point) : Prop := a.1 = xAt u w a.2

/-- **Two points of a line define it.** -/
theorem xAt_eq_of_line (huw : u.2 ≠ w.2) (hab : a.2 ≠ b.2) (ha : OnLine u w a)
    (hb : OnLine u w b) (y : ℝ) : xAt a b y = xAt u w y := by
  unfold OnLine at ha hb
  grind [xAt]

/-- **The edge of `Q` carrying a host edge** (for `HostEdgeOK` pairs). -/
def edgeOf (n : ℕ) : SymPt → SymPt → ℕ
  | .vtx i, .vtx j => if j = (i + 1) % n then i else j
  | .vtx _, .onEdge e _ => e
  | .onEdge e _, _ => e

variable {Q : Polygon}

section
variable (hD : Q.DistinctHeights) (hn : 2 ≤ Q.n)
include hD hn

theorem vtx_onLine (he : e < Q.n) :
    OnLine (Q.vtx e) (Q.vtx ((e + 1) % Q.n)) (Q.vtx e) ∧
      OnLine (Q.vtx e) (Q.vtx ((e + 1) % Q.n)) (Q.vtx ((e + 1) % Q.n)) := by
  have hne :=
    hD _ _ he (auto Nat.mod_lt) (by
      intro h
      rcases (show e + 1 < Q.n ∨ e + 1 = Q.n by omega) with h' | h'
      · rw_mod_eq_of_lt_2
      · rw [h', Nat.mod_self] at h; omega)
  grind [OnLine, xAt]

/-- The edges of `Q` are not horizontal. -/
theorem edge_nh (he : e < Q.n) :
    (Q.vtx e).2 ≠ (Q.vtx ((e + 1) % Q.n)).2 :=
  hD _ _ he (auto Nat.mod_lt) (by
      intro h
      rcases (show e + 1 < Q.n ∨ e + 1 = Q.n by omega) with h' | h'
      · rw_mod_eq_of_lt_2
      · rw [h', Nat.mod_self] at h; omega)

/-- **The symbolic points of a regular host edge lie on the line of its edge of `Q`.** -/
theorem hostEdge_onLine
    (hl₁ : sp₁.Lt Q.n) (hl₂ : sp₂.Lt Q.n) (hok : HostEdgeOK Q.n sp₁ sp₂)
    (hnh : (sp₁.eval Q).2 ≠ (sp₂.eval Q).2) :
    edgeOf Q.n sp₁ sp₂ < Q.n ∧
      OnLine (Q.vtx (edgeOf Q.n sp₁ sp₂)) (Q.vtx ((edgeOf Q.n sp₁ sp₂ + 1) % Q.n)) (sp₁.eval Q) ∧
      OnLine (Q.vtx (edgeOf Q.n sp₁ sp₂)) (Q.vtx ((edgeOf Q.n sp₁ sp₂ + 1) % Q.n)) (sp₂.eval Q) := by
  have onE : ∀ e h, e < Q.n → OnLine (Q.vtx e) (Q.vtx ((e + 1) % Q.n)) ((SymPt.onEdge e h).eval Q) :=
    fun e h _ => rfl
  cases sp₁ with
  | vtx i =>
    cases sp₂ with
    | vtx j =>
      simp only [HostEdgeOK] at hok
      simp only [SymPt.Lt] at hl₁ hl₂
      grind [edgeOf, vtx_onLine, SymPt.eval]
    | onEdge e h =>
      refine ⟨hl₂.1, ?_, onE e h hl₂.1⟩
      rcases hok with rfl | rfl
      · exact (vtx_onLine hD hn hl₂.1).1
      · exact (vtx_onLine hD hn hl₂.1).2
  | onEdge e h =>
    simp only [SymPt.Lt] at hl₁
    refine ⟨hl₁.1, onE e h hl₁.1, ?_⟩
    cases sp₂ with
    | vtx j =>
      rcases hok with rfl | rfl
      · exact (vtx_onLine hD hn hl₁.1).1
      · exact (vtx_onLine hD hn hl₁.1).2
    | onEdge e' h' =>
      simp only [HostEdgeOK] at hok
      grind [edgeOf, SymPt.eval]

end

/-- **A walk position at a vertex height on a non-horizontal regular host edge** is the symbolic
point `onEdge e h`, `e` the edge of `Q` carrying the host edge. -/
theorem pos_eq_onEdge (M : Model) (hD : Q.DistinctHeights) (hn : 2 ≤ Q.n)
 (ha : M.wa p = sp₁.eval Q) (hb : M.wb p = sp₂.eval Q) (hl₁ : sp₁.Lt Q.n)
    (hl₂ : sp₂.Lt Q.n) (hok : HostEdgeOK Q.n sp₁ sp₂) (hnh : (M.wa p).2 ≠ (M.wb p).2) :
    M.pos Q ⟨p, h + 1⟩ = (SymPt.onEdge (edgeOf Q.n sp₁ sp₂) h).eval Q := by
  rw [ha, hb] at hnh
  obtain ⟨he, h1, h2⟩ := hostEdge_onLine hD hn hl₁ hl₂ hok hnh
  unfold Model.pos Model.param
  simp only
  rw [auto ite_eq_right, ha, hb]
  have hx := xAt_lerp hnh (((Q.vtx h).2 - (sp₁.eval Q).2) / ((sp₂.eval Q).2 - (sp₁.eval Q).2))
  rw [show (lerp (sp₁.eval Q) (sp₂.eval Q)
      (((Q.vtx h).2 - (sp₁.eval Q).2) / ((sp₂.eval Q).2 - (sp₁.eval Q).2))).2 = (Q.vtx h).2 from hpar_snd hnh _, xAt_eq_of_line (edge_nh hD hn he) hnh h1 h2] at hx
  ext
  · rw [← hx]; rfl
  grind [SymPt.eval]

/-! ## Shifting the origin along the ray line -/

/-- **Shifting the origin**: if every point of `S` on the ray line is strictly ahead of both `z`
and `z'` (same height), the first hits from `z` and `z'` correspond. -/
theorem firstHit_shift {S : Set Point} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hy : z.2 = z'.2) (hahead : ∀ x ∈ S, x.2 = z.2 → 0 < σ * (x.1 - z.1) ∧ 0 < σ * (x.1 - z'.1)) :
    (∀ t', FirstHit S z' σ t' → FirstHit S z σ (t' + σ * (z'.1 - z.1))) ∧
      (NoHit S z' σ → NoHit S z σ) := by
  have_hσ2
  have key : ∀ t, rayPt z σ t = rayPt z' σ (t - σ * (z'.1 - z.1)) := by
    grind
  -- parameters of points of `S` on the line
  have ahead_z : ∀ t, rayPt z σ t ∈ S → 0 < t := by
    intro t ht
    have := (hahead _ ht rfl).1
    simp only [rayPt_fst] at this
    nlinarith
  refine ⟨fun t' ht' => ⟨?_, ?_, fun s hs1 hs2 hsS => ?_⟩, fun hN t ht hS => ?_⟩
  · apply ahead_z
    rw [key]; simp only [add_sub_cancel_right]; exact ht'.2.1
  · rw [key]; simp only [add_sub_cancel_right]; exact ht'.2.1
  · rw [key] at hsS
    have hpos : 0 < s - σ * (z'.1 - z.1) := by
      grind
    exact ht'.2.2 _ hpos (by linarith) hsS
  · rw [key] at hS
    have hpos : 0 < t - σ * (z'.1 - z.1) := by
      grind
    exact auto hN
