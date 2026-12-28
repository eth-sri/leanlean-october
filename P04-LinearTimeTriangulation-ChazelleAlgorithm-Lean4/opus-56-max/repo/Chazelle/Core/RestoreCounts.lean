module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreSearch

/-!
# WP-E, Lemma 3.2 part 4: a good split is seen by the count test

The search certifies a candidate chord `e` of region `R` by counting the exit chords of `R`
attached strictly on each side of `e` (`splitsWell_of_counts`).  For completeness it needs the
converse: a chord that splits `R` well passes the count test.

* `cyc_cases`: a key is one of two distinct keys or strictly inside one of the two cyclic
  intervals they bound.
* `exit_side`: an exit chord `c ≠ e` of `R` has an attachment strictly inside one side of `e`,
  and every region of `insert e S` it touches lies in that side's component of `D \ e`.
* `counts_of_splitsWell`: if `e` splits `R` well, at least two exit chords of `R` are attached
  strictly on each side of `e`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (ChordSystem sideInArc SideSectorIn freeIn regionsIn TouchesIn regionsIn_subset regionsIn_isPreconnected regionsIn_nonempty sideKey_inj)
open Merge (exitsIn)

variable {a b x ta tb : ℝ} {c c' e R : Set Point} {pa pb : ℕ}

variable {M : Model}

/-- A key is one of two distinct keys or strictly inside one of the two cyclic intervals. -/
theorem cyc_cases (hab : a ≠ b) :
    x = a ∨ x = b ∨ sideInArc a b x ∨ sideInArc b a x := by
  grind [sideInArc]

/-- Two attachment positions with distinct points have distinct keys. -/
theorem key_ne_of_attach {W : Polygon}
    (hA : W.SideAttach c pa ta) (hB : W.SideAttach c' pb tb)
    (hAB : W.sidePt pa ta ≠ W.sidePt pb tb) : pa + ta ≠ pb + tb := by
  intro h
  obtain ⟨h1⟩ := sideKey_inj hA.2.1 hA.2.2.1 hB.2.1 hB.2.2.1 h
  grind

/-- **An admissible chord other than `e` has an attachment off the two attachment keys of
`e`.** -/
theorem exists_attach_off (hM : WalkAx M) (he : e ∈ M.Adm) (hc : c ∈ M.Adm)
    (hce : c ≠ e) (hA : M.W.SideAttach e pa ta)
    (hB : M.W.SideAttach e pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb) :
    ∃ p t, M.W.SideAttach c p t ∧
      (sideInArc (pa + ta) (pb + tb) (p + t) ∨ sideInArc (pb + tb) (pa + ta) (p + t)) := by
  have hne := key_ne_of_attach hA hB hAB
  obtain ⟨a, b, hab, hcab, -, hopen, ⟨⟨p₁⟩, -⟩, ⟨⟨p₂⟩, -⟩⟩ :=
    hM.ends c hc
  obtain ⟨ea, eb, heab, heq, -, heopen, -⟩ := hM.ends e he
  -- the attachment points of `e` are its ends
  have hAe : M.W.sidePt pa ta = ea ∨ M.W.sidePt pa ta = eb := by
    rw [heq] at hA; exact hM.attach_endpoint heopen hA
  have hBe : M.W.sidePt pb tb = ea ∨ M.W.sidePt pb tb = eb := by
    rw [heq] at hB; exact hM.attach_endpoint heopen hB
  -- if both attachments of `c` sit at keys of `e`, then `c = e`
  have pos_of : ∀ p t, M.W.SideAttach c p t →
      p + t = pa + ta ∨ p + t = pb + tb →
      M.W.sidePt p t = M.W.sidePt pa ta ∨ M.W.sidePt p t = M.W.sidePt pb tb := by
    intro p t hat hk
    rcases hk with hk | hk
    · obtain ⟨h1⟩ := sideKey_inj hat.2.1 hat.2.2.1 hA.2.1 hA.2.2.1 hk
      grind
    · obtain ⟨h1⟩ := sideKey_inj hat.2.1 hat.2.2.1 hB.2.1 hB.2.2.1 hk
      grind
  by_contra hno
  have off : ∀ p t, M.W.SideAttach c p t →
      p + t = pa + ta ∨ p + t = pb + tb := by
    grind [cyc_cases]
  apply hce
  rw [hcab, heq]
  -- `{a, b} = {ea, eb}`
  have hpts : (a = ea ∧ b = eb) ∨ (a = eb ∧ b = ea) := by
    grind
  rcases hpts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Geometry.segment_comm _ _

set_option hygiene false

local macro "intro_hQK" : tactic => `(tactic| (
    intro hQK
    refine h2.trans (ncard_le_ncard (fun c hc => ?_) (hfinE _ _))
    rcases hside Q hQ c hc with h | h
    all_goals grind [exitsIn, sideExits]))

local macro "exact_subset_component_of_touches" : tactic => `(tactic| (
    exact ⟨subset_component_of_touches hM.isOpen hF (hSF hcS) heF hce hx hxK (hsub Q hQ)
      (regionsIn_isPreconnected hQ) hcQ, p, t, hat, hin⟩))

/-- **A good split is seen by the count test.**  If the admissible chord `e`, attached at two
positions with distinct points, splits the region `R` of `S` well, then at least two exit chords
of `R` are attached strictly inside each of the two key intervals cut by `e`. -/
theorem counts_of_splitsWell (hM : WalkAx M) {S : Set (Set Point)} (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hR : R ∈ regionsIn M.D S)
    (he : e ∈ M.Adm) (hA : M.W.SideAttach e pa ta)
    (hB : M.W.SideAttach e pb tb) (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (hsw : SplitsWell M S R e) :
    2 ≤ (sideExits M S R (pa + ta) (pb + tb)).ncard ∧
      2 ≤ (sideExits M S R (pb + tb) (pa + ta)).ncard := by
  obtain ⟨heS, heR, hP⟩ := hsw
  set F := insert e S with hFdef
  have_hF_2
  obtain ⟨K₁, K₂, hK, ⟨c₁, hK₁⟩, ⟨c₂, hK₂⟩, hsec₁, hsec₂⟩ := hM.split he hA hB hAB
  have hdisj : Disjoint K₁ K₂ := by
    rw [hK₁, hK₂]; rw [hK₁, hK₂] at hK; exact components_disjoint hK
  have_hsub
  -- every exit chord of a half lies on one side, with the half in that side's component
  have hside : ∀ Q ∈ regionsIn M.D F, ∀ c ∈ exitsIn M.D S Q,
      (Q ⊆ K₁ ∧ ∃ p t, M.W.SideAttach c p t ∧ sideInArc (pa + ta) (pb + tb) (p + t)) ∨
      (Q ⊆ K₂ ∧ ∃ p t, M.W.SideAttach c p t ∧ sideInArc (pb + tb) (pa + ta) (p + t)) := by
    intro Q hQ c ⟨hcS, hcQ⟩
    have hce : c ≠ e := by grind
    obtain ⟨p, t, hat, hin⟩ := exists_attach_off hM he (hS hcS) hce hA hB hAB
    obtain ⟨hp, ht0, ht1, -⟩ := id hat
    rcases hin with hin | hin
    · left
      obtain ⟨x, hx, hxK⟩ := exists_near_attach hM (hS hcS) hat (auto hsec₁ p hp t)
      rw [hK₁] at hxK ⊢
      exact_subset_component_of_touches
    · right
      obtain ⟨x, hx, hxK⟩ := exists_near_attach hM (hS hcS) hat (auto hsec₂ p hp t)
      rw [hK₂] at hxK ⊢
      exact_subset_component_of_touches
  have hR₁R : R₁ ⊆ R := fun z hz => by
    have h : z ∈ R \ e := by rw [← hs.union]; grind
    grind
  have hR₂R : R₂ ⊆ R := fun z hz => by
    have h : z ∈ R \ e := by rw [← hs.union]; grind
    grind
  have hc₁ := hP R₁ hs.mem₁ hR₁R
  have hc₂ := hP R₂ hs.mem₂ hR₂R
  have hfinE : ∀ k₁ k₂ : ℝ, (sideExits M S R k₁ k₂).Finite := fun k₁ k₂ =>
    ((fun Q =>
      hfin.subset (Merge.exitsIn_subset S Q)) R).subset (sideExits_subset S R k₁ k₂)
  -- a half lies in one component
  have hin : ∀ Q ∈ regionsIn M.D F, Q ⊆ R → 2 ≤ (exitsIn M.D S Q).ncard → Q ⊆ K₁ ∨ Q ⊆ K₂ := by
    intro Q hQ _ h2
    obtain ⟨c⟩ := auto nonempty_of_ncard_ne_zero (s := exitsIn M.D S Q)
    grind
  -- the exits of a half in `K₁` are on the first side, and so on
  have hcount : ∀ Q ∈ regionsIn M.D F, Q ⊆ R → 2 ≤ (exitsIn M.D S Q).ncard →
      (Q ⊆ K₁ → 2 ≤ (sideExits M S R (pa + ta) (pb + tb)).ncard) ∧
      (Q ⊆ K₂ → 2 ≤ (sideExits M S R (pb + tb) (pa + ta)).ncard) := by
    intro Q hQ hQR h2
    obtain ⟨z⟩ := regionsIn_nonempty hQ
    have htouch : ∀ c, TouchesIn M.D c Q → TouchesIn M.D c R := by
      rintro c ⟨w, hw, hwc⟩
      exact ⟨w, hw, closure_mono hQR hwc⟩
    constructor
    · intro_hQK
    · intro_hQK
  -- the two halves are in different components
  have hdiff : ¬ ((R₁ ⊆ K₁ ∧ R₂ ⊆ K₁) ∨ (R₁ ⊆ K₂ ∧ R₂ ⊆ K₂)) := by
    obtain ⟨ea, eb, -, heq, -, heopen, -⟩ := hM.ends e he
    set z := Geometry.lerp ea eb (1 / 2) with hz
    have hzD : z ∈ M.D := heopen _ ⟨by norm_num, by norm_num⟩
    have hze : z ∈ e := by
      rw [heq]; exact auto Geometry.lerp_mem_segment
    obtain ⟨ρ, hρ, hball⟩ := auto Metric.isOpen_iff.1 (hF.regionsIn_open hSF hR) z
    obtain ⟨ε₀, hε₀, hsep⟩ := hF.chord_separates_in (singleton_subset_iff.2 heF) (mem_singleton e) hze hzD
    set ε := min (ε₀ / 2) (ρ / 2) with hε
    have_hε0_3
    obtain ⟨hu, hd, hne⟩ := hsep ε hε0 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [show freeIn M.D {e} = M.D \ e by
        ext w; simp [freeIn]] at hu hd hne
    have hmemR : ∀ w : Point, dist w z < ρ → w ∈ M.D \ e → w ∈ R₁ ∪ R₂ := by
      intro w hw hwe
      rw [hs.union]
      exact ⟨hball hw, hwe.2⟩
    have hU12 := hmemR _ (by
        rw_dist_eq
        simp only [sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hε0]
        rw [max_eq_right hε0.le]
        linarith [min_le_right (ε₀ / 2) (ρ / 2)]) hu
    have hD12 := hmemR _ (by
        rw_dist_eq
        simp only [sub_self, abs_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hε0]
        rw [max_eq_right hε0.le]
        linarith [min_le_right (ε₀ / 2) (ρ / 2)]) hd
    have same : ∀ K : Set Point, (∃ c₀, K = connectedComponentIn (M.D \ e) c₀) →
        ((z.1, z.2 + ε) : Point) ∈ K → ((z.1, z.2 - ε) : Point) ∈ K → False := by
      rintro K ⟨c₀, rfl⟩ h1 h2
      exact hne ((connectedComponentIn_eq h1).symm.trans (connectedComponentIn_eq h2))
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hu' : ((z.1, z.2 + ε) : Point) ∈ K₁ := hU12.elim (fun h => h1 h) fun h => h2 h
      have hd' : ((z.1, z.2 - ε) : Point) ∈ K₁ := hD12.elim (fun h => h1 h) fun h => h2 h
      grind
    · have hu' : ((z.1, z.2 + ε) : Point) ∈ K₂ := hU12.elim (fun h => h1 h) fun h => h2 h
      have hd' : ((z.1, z.2 - ε) : Point) ∈ K₂ := hD12.elim (fun h => h1 h) fun h => h2 h
      grind
  have i1 := hin R₁ hs.mem₁ hR₁R hc₁
  have i2 := hin R₂ hs.mem₂ hR₂R hc₂
  have k1 := hcount R₁ hs.mem₁ hR₁R hc₁
  have k2 := hcount R₂ hs.mem₂ hR₂R hc₂
  grind
