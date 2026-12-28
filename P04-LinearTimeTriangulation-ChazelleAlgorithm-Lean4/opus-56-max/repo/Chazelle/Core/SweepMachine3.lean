module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepMachine2

/-!
# The sweep (WP-D), part 19: the abstract machine, brackets, pockets and the start

* `no_label_of_pocket`: a chord of `F₂⁺` attached at the base copy of the shared vertex (offset `0`)
  and at a key of the `C₁` part closes a **pocket**: the regions faced after that key (up to the
  end of the walk) have no label.  (The `C₁`-part analogue of `no_label_of_bracket`.)
* `dir_opposite`: the two attachments of a chord are its two ends, so the chord leaves them in
  opposite directions (the side label stored when a bracket opens is the one used when it closes).
* `valid_start`: the region faced just before the start of the `C₁` part (the other copy of the
  shared vertex, offset `L`) has the label faced in the model of `C₂` just before the end of the
  right stretch (`rlabel_before0`), the initial label `λ₀` of the sweep.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft freeIn regionsIn)
open WalkEmbed

namespace Sweep

section Machine

variable {S₂ : Set (Set Point)} {G e V : Set Point} {pa pb px : ℕ} {ta tb tx : ℝ}

variable (J : Merge.Junction)

/-- **The regions of a pocket have no label**: a chord of `F₂⁺` attached at the base copy of the
shared vertex (offset `0`) and at a key `A` of the `C₁` part; every non-cut position after `A`
faces an unlabelled region. -/
theorem no_label_of_pocket (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (he : e ∈ J.F₂plus S₂)
    (hA : J.whole.model.W.SideAttach e pa ta) (hB : J.whole.model.W.SideAttach e pb tb)
    (hAB : J.whole.model.W.sidePt pa ta ≠ J.whole.model.W.sidePt pb tb)
    (hAo : ((J.rL1 + J.rL2 : ℕ)) ≤
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pa + ta))
    (hBo : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pb + tb) = 0)
 (hpx : px < J.whole.model.W.n) (htx : tx ∈ Ioo 0 1)
    (hcx : ¬ J.whole.model.IsCut (J.F₂plus S₂) (px + tx))
    (hfx : J.whole.model.Faces px tx G)
    (hx : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (pa + ta) <
      off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (px + tx)) :
    ∀ V, ¬ J.RLabel S₂ G V := by
  rintro_V
  set g := 6 + J.whole.tpos J.m₁ with hgdef
  have hgn : (g : ℝ) < n := by exact_mod_cast hC.hg
  apply_eq_iff_not_separates
  obtain_a0
  have hyrl : d + t < ((J.rL1 + J.rL2 : ℕ)) := by
    have_d
    grind
  grind [sideInArc, off]

/-- **The two attachments of a chord are its two ends**: the chord leaves them in opposite
directions. -/
theorem dir_opposite {M : Model} (hM : WalkAx M) (he : e ∈ M.Adm)
 (hA : M.W.SideAttach e pa ta) (hB : M.W.SideAttach e pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (hdA : ∀ z ∈ e, (M.W.sidePt pa ta).1 ≤ z.1) : ∀ z ∈ e, z.1 ≤ (M.W.sidePt pb tb).1 := by
  obtain ⟨a', b', -, hcab', hend⟩ := end_of_not_mem hM he
  have hAe := hA.2.2.2.1
  have hBe := hB.2.2.2.1
  have hA' := hend _ hAe (hM.trace pa hA.1 ta hA.2.1 hA.2.2.1.le)
  have hB' := hend _ hBe (hM.trace pb hB.1 tb hB.2.1 hB.2.2.1.le)
  rw [hcab'] at hAe hBe ⊢
  intro z hz
  obtain_s_4
  have h1 := auto hdA a'
  have h2 := auto hdA b'
  simp only [Geometry.lerp_fst]
  rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB'
  · grind
  · rw [hB']; rw [hA'] at h2; nlinarith
  · rw [hB']; rw [hA'] at h1; nlinarith
  grind

/-- **The initial label**: the region faced just before the start of the `C₁` part (the copy of the
shared vertex at offset `L`) has the label `λ₀` faced in the model of `C₂` just before the end of
the right stretch. -/
theorem valid_start (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite) (hL1 : 1 ≤ J.rL1 + J.rL2)
 (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂)
    (hW : BeforeFaces J.whole.model
      ((6 + J.whole.tpos J.m₁ + (J.rL1 + J.rL2)) % J.whole.model.W.n) 0 G)
    (hW₂ : BeforeFaces J.right.model
      ((6 + J.right.tpos 0 + (dq J.rL1 J.rδ (J.rL1 + J.rL2 - 1) + 1)) %
        J.right.model.W.n) 0 V) :
    Valid J S₂ G V :=
  valid_of_rlabel J hP hS₂ hS₂f hG hV
    (rlabel_before0 J hP hS₂ hS₂f hL1 le_rfl hW hW₂)
