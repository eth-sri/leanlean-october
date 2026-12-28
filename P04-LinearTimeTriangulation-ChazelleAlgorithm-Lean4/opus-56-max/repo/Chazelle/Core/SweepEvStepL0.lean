module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStep
public import Chazelle.Core.SweepEvEnv
public import Chazelle.Core.DownPhaseMathJunc
public import Chazelle.Core.NFLocateHost
public import Chazelle.Core.GranPz

/-!
# The sweep (WP-D), stage 3: `F₂⁺` is a chord family of `Q`

`F₂plus_chordFamily'`: if the chords of `S₂` are at vertex heights of `Q` and every vertex of `C`
is at a vertex height of `Q`, then `F₂⁺` is a chord family of `Q` in the model of `C` (finite,
admissible, every chord at a vertex height: each chord of `F₂⁺` passes through an end of a chord
of `S₂`, the shared vertex or the top of `C₂`, `f2_cases`).

`whole_vertex_height`: the vertices of a chain with a well-formed descriptor are host points,
at vertex heights of `Qof P`.

**`F₂plus_chordFamily`**: in the environment of the event loop, `F₂⁺` (of the normal form `N₂`)
is a chord family of `Qof P` in the model of `C`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Sweep

@[expose] public section

variable {J : Merge.Junction} {Q P : Polygon} {E B W : ℕ} {m F : ℕ → ℕ}

/-- **`F₂⁺` is a chord family** when the vertices of `C` are at vertex heights of `Q`. -/
theorem F₂plus_chordFamily' {S₂ : Set (Set Point)}
    (hS₂ : J.right.model.ChordFamily Q S₂)
    (hvtx : ∀ k, ∃ h, h < Q.n ∧ (J.whole.vertex k).2 = (Q.vtx h).2) :
    J.whole.model.ChordFamily Q (J.F₂plus S₂) := by
  have hS₂a : S₂ ⊆ J.right.augChords := hS₂.2.1
  refine ⟨F₂plus_finite J hS₂.1, F₂plus_subset J hS₂a, fun e he => ?_⟩
  -- a point of `e` at a vertex height of `Q`
  obtain ⟨z⟩ : ∃ z ∈ e, ∃ h, h < Q.n ∧ z.2 = (Q.vtx h).2 := by
    rcases f2_cases he with ⟨c, hc, a, σ, ha, -, rfl⟩ | ⟨σ, -, -, rfl⟩ | ⟨σ, -, -, rfl⟩
    · refine ⟨a, origin_mem J, ?_⟩
      obtain ⟨h⟩ := hS₂.2.2 c hc
      obtain ⟨y, l, r, hH, -, hcy⟩ := Merge.augChords_spec (hS₂a hc)
      have hlr := hH.lt
      have hmem : a ∈ c := by
        grind [Visibility.hseg]
      grind [Visibility.hseg]
    · obtain ⟨h, hh, e⟩ := hvtx J.m₁
      exact ⟨J.shared, origin_mem J, h, hh, e⟩
    · obtain ⟨h, hh, e⟩ := hvtx (J.m₁ + J.right.topIdx)
      refine ⟨J.right.top, origin_mem J, h, hh, ?_⟩
      rw [← e, Merge.Junction.whole_vertex_add]; rfl
  obtain ⟨y, l, r, -, -, rfl, -⟩ := Merge.augChords_spec (F₂plus_subset J hS₂a he)
  grind [Visibility.hseg]

/-- **The vertices of a described chain are at vertex heights of `Qof P`.** -/
theorem whole_vertex_height (hn3 : 3 ≤ P.n) {H : Host}
    {C : Chain} (hwf : ChainWF P E m B) (hC : ChainDescAt m B P.sheared H C) (k : ℕ) :
    ∃ h, h < P.sheared.n ∧ (C.vertex k).2 = (P.sheared.vtx h).2 := by
  have_hQn
  rw [DownMath.chain_vertex_host hC.2.1 k, Gran.eval_snd]
  refine ⟨_, Gran.hv_lt ?_, rfl⟩
  set L := H.pts P.sheared.n
  by_cases hi : (C.s + k) % L.length < L.length
  · rw [auto List.getD_eq_getElem]
    exact auto NFLoc.hostWF_pts (by rw [hQn]; exact (hwf.2 H C hC).2.1) _ _ (List.getElem_mem _)
  grind [SymPt.Lt]

/-- **`F₂⁺` is a chord family of `Qof P`** in the environment of the event loop. -/
theorem F₂plus_chordFamily {sh : Stmt} {Bs : Finset ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} {c₀ : Config}
    {N₁ N₂ : NF} (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) :
    J.whole.model.ChordFamily P.sheared (J.F₂plus (N₂.F J.right.model P.sheared)) := by
  obtain ⟨-, -, hwf, ⟨H, hC, -⟩, -⟩ := E.ctxW
  exact F₂plus_chordFamily' E.hNF₂.1 (whole_vertex_height E.hG.1.1 hwf hC)
