module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseHostSimple

/-!
# WP-M (X, part 5): the sorted host keys of a region

For a region `U` of a submap `F` (walk-axiom model), the sorted host keys `hk i` of `U`
(`hostKeyList`) are strictly increasing, they are exactly the host keys, and consecutive ones
(cyclically) span a **gap** of one of two kinds (`gap_cases`):
* **arc gap** (`ArcGap`): the gap lies in an arc of `U`;
* **chord gap** (`ChordGap`): a chord of `F` is attached at both ends.
No gap is of both kinds (`not_arc_and_chord`).
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open Chazelle.Geometry (lerp lerp_mem_segment)

variable {i j : ℕ} {x : ℝ}

variable {M : Model} {F : Set (Set Point)} {U : Set Point}

/-- The `i`-th host key. -/
noncomputable def hk (M : Model) (F : Set (Set Point)) (U : Set Point) (i : ℕ) : ℝ :=
  (hostKeyList M F U).getD i 0

/-- The number of host keys. -/
noncomputable def nk (M : Model) (F : Set (Set Point)) (U : Set Point) : ℕ :=
  (hostKeyList M F U).length

section

variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
include hM hF hfin

theorem hk_mem_iff (x : ℝ) : x ∈ hostKeyList M F U ↔ x ∈ hostKeys M F U := by
  rw [hostKeyList_eq (auto hostKeys_finite), Finset.mem_sort, Set.Finite.mem_toFinset]

/-- **The host keys are strictly increasing.** -/
theorem hk_strictMono (hij : i < j) (hj : j < nk M F U) : hk M F U i < hk M F U j := by
  have hS := auto hostKeys_finite (U := U)
  have hnodup : (hostKeyList M F U).Nodup := by rw [hostKeyList_eq hS]; exact Finset.sort_nodup _ _
  unfold hk
  rw [List.getD_eq_getElem _ _ (lt_trans hij hj), auto List.getD_eq_getElem]
  refine lt_of_le_of_ne (List.pairwise_iff_getElem.1 (by rw [hostKeyList_eq hS]; exact Finset.pairwise_sort _ _) i j (lt_trans hij hj) hj hij) ?_
  grind

section
variable (hi : i < nk M F U)
include hi

theorem hk_inj (hj : j < nk M F U) (h : hk M F U i = hk M F U j) :
    i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact absurd h (auto hk_strictMono).ne
  · exact absurd h.symm (auto hk_strictMono).ne

theorem hk_mem : hk M F U i ∈ hostKeys M F U := by
  rw [← hk_mem_iff hM hF hfin]; unfold hk; rw [auto List.getD_eq_getElem]
  grind

end

theorem exists_hk (hx : x ∈ hostKeys M F U) : ∃ i, i < nk M F U ∧ hk M F U i = x := by
  rw [← hk_mem_iff hM hF hfin] at hx
  obtain_i_5
  exact ⟨i, hi, by grind [hk]⟩

/-- **No host key inside a gap.** -/
theorem hk_gap (hi : i < nk M F U)
    (hx : x ∈ hostKeys M F U) :
    ¬ sideInArc (hk M F U i) (hk M F U ((i + 1) % nk M F U)) x :=
  sorted_gap (fun _ _ hij hj => hk_strictMono hM hF hfin hij hj) hi
    ((hk_mem_iff hM hF hfin x).2 hx)

theorem hk_succ_ne (h2 : 2 ≤ nk M F U) (hi : i < nk M F U) :
    hk M F U i ≠ hk M F U ((i + 1) % nk M F U) := by
  intro h
  have := hk_inj hM hF hfin hi (auto Nat.mod_lt) h
  by_cases h1 : i + 1 < nk M F U
  · rw_mod_eq_of_lt
  · rw [show i + 1 = nk M F U by omega, Nat.mod_self] at this; omega

end

/-- **An arc gap**: the gap after the host key `i` lies in an arc of `U`. -/
def ArcGap (M : Model) (F : Set (Set Point)) (U : Set Point) (i : ℕ) : Prop :=
  ∃ a b, M.IsArc F U a b ∧
    ∀ x : ℝ, 0 ≤ x → x < M.W.n →
      sideInArc (hk M F U i) (hk M F U ((i + 1) % nk M F U)) x → sideInArc a b x

/-- **A chord gap**: a chord of `F` is attached at both ends of the gap after the host key `i`,
at distinct points. -/
def ChordGap (M : Model) (F : Set (Set Point)) (U : Set Point) (i : ℕ) : Prop :=
  ∃ c ∈ F, ∃ p p' t t', M.W.SideAttach c p t ∧ M.W.SideAttach c p' t' ∧
    hk M F U i = p + t ∧ hk M F U ((i + 1) % nk M F U) = p' + t' ∧
    M.W.sidePt p t ≠ M.W.sidePt p' t'

/-- **Every gap is an arc gap or a chord gap.** -/
theorem gap_cases (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite) (hne : F.Nonempty)
    (hU : U ∈ M.regions F) (h2 : 2 ≤ nk M F U) (hi : i < nk M F U) :
    ArcGap M F U i ∨ ChordGap M F U i := by
  rcases gap hM hF hfin hne hU (auto hk_mem) (hk_mem hM hF hfin (auto Nat.mod_lt))
    (hk_succ_ne hM hF hfin h2 hi) (fun x hx => hk_gap hM hF hfin hi hx) with
    ⟨a, b, harc, hsub⟩ | h
  all_goals grind [ArcGap, ChordGap]

/-- **No gap is of both kinds**: the chord would run along the walk. -/
theorem not_arc_and_chord (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
    (h2 : 2 ≤ nk M F U) (hi : i < nk M F U) (hA : ArcGap M F U i)
    (hC : ChordGap M F U i) : False := by
  obtain ⟨a', b', harc, hsub⟩ := hA
  obtain ⟨c, hc, p, p', t, t', hAt, hBt, ha, hb, hAB⟩ := hC
  have hsi : (i + 1) % nk M F U < nk M F U := Nat.mod_lt _ (by omega)
  have hb1 := hostKeys_bounds (hk_mem hM hF hfin hi)
  have hb2 := hostKeys_bounds (hk_mem hM hF hfin hsi)
  have hPa : hostPt M.W (hk M F U i) = M.W.sidePt p t := by
    rw [ha, hostPt_eq M.W hAt.2.1 hAt.2.2.1]
  have hPb : hostPt M.W (hk M F U ((i + 1) % nk M F U)) = M.W.sidePt p' t' := by
    rw [hb, hostPt_eq M.W hBt.2.1 hBt.2.2.1]
  obtain ⟨-, -, hopen, -⟩ := hM.attach_seg (hF hc) hAt hBt hAB
  obtain ⟨q, hq, s, hs0, hs1, hz, -⟩ := arcEdge_of_noVertex M.W hb1.1 hb1.2 hb2.1 hb2.2
    (by
      intro k hk hkin
      exact hk_gap hM hF hfin hi
        (Or.inr ⟨k, hk, rfl, a', b', harc, hsub k (Nat.cast_nonneg k) (by exact_mod_cast hk) hkin⟩)
        hkin)
    (lerp (hostPt M.W (hk M F U i)) (hostPt M.W (hk M F U ((i + 1) % nk M F U))) (1 / 2))
    (lerp_mem_segment _ _ (by norm_num) (by norm_num))
  have hD := hopen (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [← hPa, ← hPb, hz] at hD
  exact hM.trace q hq s hs0 hs1.le hD
