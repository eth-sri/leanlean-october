module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIface

/-!
# The sweep (WP-D), stage 3: the invariant of the event loop (label sets)

The event loop of stage 3 walks the keys of the `C₁` part of the walk of `C` (offsets `oW ≥ Lst`)
with a **label set** `Λ` (at most four regions of `S₂`).  Its invariant `EvInv J S₂ oK Λ` at the
last processed key (offset `oK`) speaks about every later non-cut position `x` reached through
cuts carrying only **bracket chords** (`EvBrk`: every attachment on the `C₁` part): the region
faced at `x` either has a valid label in `Λ` (or a gap label, `EvVal`), or `x` is **enclosed**
(`EvEncl`: strictly between the two attachments of a bracket chord, or after the `C₁` attachment
of a chord attached at offset `0`, a pocket), where no label is needed.

* `evInv_mono`: across keys carrying only bracket chords the invariant (and `Λ`) is kept;
* `evInv_pocket`: after a pocket key every position is enclosed;
* `labIn_of_evInv`: the invariant gives the label facts of the event log (`LabIn`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology WalkEmbed

namespace Sweep

section EvInv

variable {S₂ Λ : Set (Set Point)} {oK oK' ta tb t : ℝ} {e G : Set Point} {pa pb p : ℕ}

variable (J : Merge.Junction)

/-- **A bracket chord**: every attachment lies on the `C₁` part. -/
def EvBrk (e : Set Point) : Prop :=
  ∀ p t, J.whole.model.W.SideAttach e p t → (Lst J) ≤ J.oW (p + t)

/-- **The offset `o` is enclosed**: strictly between the two attachments of a chord of `F₂⁺` on
the `C₁` part, or after the `C₁` attachment of a chord attached at offset `0` (a pocket). -/
def EvEncl (S₂ : Set (Set Point)) (o : ℝ) : Prop :=
  ∃ e ∈ J.F₂plus S₂, ∃ pa pb ta tb, J.whole.model.W.SideAttach e pa ta ∧
    J.whole.model.W.SideAttach e pb tb ∧
    J.whole.model.W.sidePt pa ta ≠ J.whole.model.W.sidePt pb tb ∧
    (Lst J) ≤ J.oW (pa + ta) ∧ J.oW (pa + ta) < o ∧ (o < J.oW (pb + tb) ∨ J.oW (pb + tb) = 0)

/-- **A label set is valid for a region**: some valid label (`Valid`) of the region is in the set
or is a gap label. -/
def EvVal (S₂ : Set (Set Point)) (Λ : Set (Set Point)) (G : Set Point) : Prop :=
  ∃ L, (L ∈ Λ ∨ J.GapLab S₂ L) ∧ L ∈ J.right.model.regions S₂ ∧ Valid J S₂ G L

/-- **The facts at a non-cut position**: it is enclosed, or the regions faced there have a valid
label set. -/
def EvPos (S₂ : Set (Set Point)) (Λ : Set (Set Point)) (p : ℕ) (t : ℝ) : Prop :=
  EvEncl J S₂ (J.oW (p + t)) ∨
    ∀ G ∈ J.whole.model.regions (J.F₂plus S₂), J.whole.model.Faces p t G →
      EvVal J S₂ Λ G

/-- **The invariant of the event loop** at a key with offset `oK` and label set `Λ`: every later
non-cut position reached through keys carrying only bracket chords has `EvPos`. -/
def EvInv (S₂ : Set (Set Point)) (oK : ℝ) (Λ : Set (Set Point)) : Prop :=
  ∀ p t, p < J.whole.model.W.n → t ∈ Ioo 0 1 →
    ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + t) → oK < J.oW (p + t) →
    (∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      oK < J.oW (q + s) → J.oW (q + s) < J.oW (p + t) → EvBrk J e) →
    EvPos J S₂ Λ p t

variable {J}

/-- **Keys carrying only bracket chords keep the invariant.** -/
theorem evInv_mono
    (h : EvInv J S₂ oK Λ) (hle : oK ≤ oK')
    (hbr : ∀ e ∈ J.F₂plus S₂, ∀ q s, J.whole.model.W.SideAttach e q s →
      oK < J.oW (q + s) → J.oW (q + s) ≤ oK' → EvBrk J e) :
    EvInv J S₂ oK' Λ := by
  grind [EvInv]

/-- **After a pocket key** every position is enclosed. -/
theorem evInv_pocket (he : e ∈ J.F₂plus S₂)
 (hA : J.whole.model.W.SideAttach e pa ta)
    (hB : J.whole.model.W.SideAttach e pb tb)
    (hAB : J.whole.model.W.sidePt pa ta ≠ J.whole.model.W.sidePt pb tb)
    (hAo : (Lst J) ≤ J.oW (pa + ta)) (hBo : J.oW (pb + tb) = 0) (Λ : Set (Set Point)) :
    EvInv J S₂ (J.oW (pa + ta)) Λ :=
  fun _ _ _ _ _ ho _ => Or.inl ⟨e, he, pa, pb, ta, tb, hA, hB, hAB, hAo, ho, Or.inr hBo⟩

/-- `oW` is the offset from the base `gW`. -/
theorem oW_eq (x : ℝ) :
    J.oW x = off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) x := rfl

theorem Lst_eq : (Lst J) = ((J.rL1 + J.rL2 : ℕ) : ℝ) := rfl

section
variable (hP : J.P.Simple) (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
  (hp : p < J.whole.model.W.n)
include hP hS₂ hS₂f hp

/-- **An enclosed position faces an unlabelled region.** -/
theorem not_rlabel_of_encl
    (ht : t ∈ Ioo 0 1)
    (hnc : ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + t))
    (hE : EvEncl J S₂ (J.oW (p + t)))
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂)) (hf : J.whole.model.Faces p t G)
    (V : Set Point) : ¬ J.RLabel S₂ G V := by
  obtain ⟨e, he, pa, pb, ta, tb, hA, hB, hAB, hAo, ho, hBo⟩ := hE
  rcases hBo with hBo | hBo
  · exact no_label_of_bracket J hP hS₂ hS₂f hG he hA hB hAB hAo (hAo.trans (ho.trans hBo).le) hp ht hnc hf
      (Or.inl ⟨ho, hBo⟩) V
  · exact no_label_of_pocket J hP hS₂ hS₂f hG he hA hB hAB hAo hBo hp ht hnc hf ho V

/-- **A cut-free stretch just after a position** facing the region faced just after it. -/
theorem after_pos_exists
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hW : AfterFaces J.whole.model p t G) :
    ∃ s, 0 < s ∧ t + s < 1 ∧ J.whole.model.Faces p (t + s) G ∧
      ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + (t + s)) ∧
      J.oW (p + (t + s)) = J.oW (p + t) + s ∧
      ∀ x, J.whole.model.IsCut (J.F₂plus S₂) x → 0 ≤ x → x < J.whole.model.W.n →
        ¬ (J.oW (p + t) < J.oW x ∧ J.oW x < J.oW (p + (t + s))) := by
  have hC := auto corr_right0 J
  obtain ⟨δ, hδ⟩ := hW
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_not_cut_after hC.hM hC.hF hC.hfin (p + t))
  have hδ₁' : 0 < δ₁ := hδ₁
  set s := min (min δ δ₁) (1 - t) / 2 with hs
  have hm : 0 < min (min δ δ₁) (1 - t) := by grind
  have h1 := min_le_left (min δ δ₁) (1 - t)
  have h2 := min_le_right (min δ δ₁) (1 - t)
  have_h3_3
  have hs0 : 0 < s := by linarith
  have hoff : J.oW (p + (t + s)) = J.oW (p + t) + s :=
    off_add_small hC.hg hp ht0 hs0.le (by linarith)
  refine ⟨s, hs0, by linarith, by grind, ?_, hoff, ?_⟩
  · have_hsub_2
    rwa [← add_assoc]
  · rintro x hx hx0 hxn ⟨hlo, hhi⟩
    rw [hoff] at hhi
    have := hsub ⟨show 0 < J.oW x - J.oW (p + t) by linarith,
      show J.oW x - J.oW (p + t) < δ₁ by linarith⟩
    rw [Set.mem_ofPred_eq] at this
    apply this
    rw [eq_of_off_small hC.hg hp ht0 (by linarith) (by linarith) hx0 hxn
        (show J.oW x = J.oW (p + t) + (J.oW x - J.oW (p + t)) by ring)] at hx
    exact hx

/-- **The label facts of the event log from the invariant.** -/
theorem labIn_of_evInv
    (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : EvInv J S₂ (J.oW (p + t)) Λ) : LabIn J S₂ p t Λ := by
  intro G hG hW V hV hR
  obtain ⟨s, hs0, hs1, hf, hnc, hoff, hgap⟩ := auto after_pos_exists
  have hpos := auto h p (t + s) hp _ hnc _
    fun e he q s' hA h1 h2 => by
      obtain ⟨k0, k1⟩ := Corr.key_mem hA.1 hA.2.1 hA.2.2.1
      exact absurd (by grind) (hgap _ ⟨e, he, q, s', hA, rfl⟩ k0 k1)
  rcases hpos with hE | hval
  · exact absurd hR (not_rlabel_of_encl hP hS₂ hS₂f hp (by grind) hnc hE hG hf V)
  grind [Valid, LabS, EvVal]
