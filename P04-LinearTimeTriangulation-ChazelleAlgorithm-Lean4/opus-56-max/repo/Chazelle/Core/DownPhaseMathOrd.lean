module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseMathCyc

/-!
# Down phase, math (H-R1): the arcs of a region in cyclic order

Let the arcs of the region `R` be listed as `(a t, b t)`, `t < k`, in increasing order of their
start keys (as the region records of `buildNF` list them).  Going around the walk from `a 0`, the
host keys are: the start `a t`, the inner walk vertices, the end `b t`, possibly one junction point
(a walk vertex between two chord gaps), then the start `a (t + 1)` of the next arc (`arcs_cycle`).
With `O t = Σ_{s < t} (d s + 1 + J s)` (`d s` the gaps of arc `s`, `J s ∈ {0, 1}` the junction
after it) the start of arc `t` is the host key of index `i 0 + O t` (mod `N`), and `O k = N`.

* `cyc_start`: a key outside an arc whose next gap lies in the arc is the start of the arc;
* `start_of_arcGap`: an arc gap at a cut starts an arc of `R`;
* `arcGap_of_start`: the start of an arc starts an arc gap.
-/

namespace Chazelle.Core.DownMath

@[expose] public section

open Set
open Chazelle.Chain (sideInArc TouchesIn)
open DownHost

variable {n a b x y : ℝ} {j k : ℕ}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point}

/-- **The start of a cyclic interval**: if `x` is not in `(a, b)` but the gap `(x, y)` is, then
`x = a`. -/
theorem cyc_start (hxy : x ≠ y) (hx0 : 0 ≤ x) (hxn : x < n)
    (hyn : y < n) (_ha0 : 0 ≤ a) (_han : a < n)
    (hsub : ∀ z, 0 ≤ z → z < n → sideInArc x y z → sideInArc a b z)
    (hnot : ¬ sideInArc a b x) : x = a := by
  -- a point of the gap just after `x`, below any given bound `u > x`
  have hpt : ∀ u, x < u → ∃ z, x < z ∧ z < u ∧ 0 ≤ z ∧ z < n ∧ sideInArc a b z := by
    intro u hu
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨(x + min u y) / 2, ?_, ?_, ?_, ?_, ?_⟩
      all_goals grind [sideInArc]
    · refine ⟨(x + min u n) / 2, ?_, ?_, ?_, ?_, ?_⟩
      all_goals grind [sideInArc]
  unfold sideInArc at hnot hpt
  by_cases hab : a < b
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    all_goals grind
  · simp only [ite_eq_right hab] at hnot hpt
    push Not at hnot
    by_contra hne
    have hxa : x < a := lt_of_le_of_ne hnot.1 hne
    grind

/-- The length of the group of host keys of arc `t`: its `d t + 1` keys from the start to the
key before the next group, plus the junction. -/
def grpLen (d J : ℕ → ℕ) (t : ℕ) : ℕ := d t + 1 + J t

/-- The offset of group `t`: the sum of the lengths of the groups before it. -/
def grpOff (d J : ℕ → ℕ) (t : ℕ) : ℕ := ∑ s ∈ Finset.range t, grpLen d J s

theorem grpOff_succ (d J : ℕ → ℕ) (t : ℕ) : grpOff d J (t + 1) = grpOff d J t + grpLen d J t := by
  unfold grpOff; rw [Finset.sum_range_succ]

section

variable (hQ : Q.Simple) (hFam : Q.interiorModel.ChordFamily Q S) (hne : S.Nonempty)
  (hR : R ∈ Q.interiorModel.regions S)
include hQ hFam hne hR

section
variable (hj : j < nk Q.interiorModel S R)
include hj

/-- **An arc gap at a cut starts an arc of `R`.** -/
theorem start_of_arcGap
    (hA : ArcGap Q.interiorModel S R j)
    (hcut : Q.interiorModel.IsCut S (hk Q.interiorModel S R j)) :
    ∃ b, Q.interiorModel.IsArc S R (hk Q.interiorModel S R j) b := by
  set_I
  have h3 : 3 ≤ N := auto three_le_nk
  obtain ⟨a', b', harc, hsub⟩ := hA
  have hsj : (j + 1) % N < N := auto Nat.mod_lt
  have hbx := hostKeys_bounds (hk_mem hM hFam.2.1 hFam.1 hj)
  have hby := hostKeys_bounds (hk_mem hM hFam.2.1 hFam.1 hsj)
  have e := cyc_start (hk_succ_ne hM hFam.2.1 hFam.1 (by omega) hj) hbx.1 hbx.2 hby.2
    harc.1 harc.2.1 hsub fun h => auto harc.2.2.2.2.2.1
  grind

/-- **The start of an arc starts an arc gap.** -/
theorem arcGap_of_start
    (harc : Q.interiorModel.IsArc S R (hk Q.interiorModel S R j) b) :
    ArcGap Q.interiorModel S R j := by
  obtain ⟨i_l, d, hD⟩ := auto arc_keys (walkAx_interiorModel hQ) hFam.2.1 hFam.1
  have := hk_inj (walkAx_interiorModel hQ) hFam.2.1 hFam.1 hD.hil hj hD.hl
  subst this
  have h := arcData_gap hQ hFam hne hR harc hD hD.hd0
  rwa [add_zero, Nat.mod_eq_of_lt hD.hil] at h

end

set_option hygiene false

local macro "have_h0N" : tactic => `(tactic| (
    have h0N := hil 0 hk1
    rwd [show i t + grpLen d J t = (i t + grpLen d J t - N) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt] at his
    grind))

/-- **The arcs of `R` in cyclic order** (see the module doc). -/
theorem arcs_cycle (hdh : Q.DistinctHeights) (hk1 : 0 < k) (a b : ℕ → ℝ)
    (harc : ∀ t, t < k → Q.interiorModel.IsArc S R (a t) (b t))
    (hsort : ∀ t t', t < t' → t' < k → a t < a t')
    (hcomp : ∀ a' b', Q.interiorModel.IsArc S R a' b' → ∃ t, t < k ∧ a t = a' ∧ b t = b') :
    ∃ i d J : ℕ → ℕ,
      (∀ t, t < k → ArcData Q.interiorModel S R (a t) (b t) (i t) (d t)) ∧
      (∀ t, t < k → (J t = 0 ↔
        ArcGap Q.interiorModel S R ((i t + d t + 1) % nk Q.interiorModel S R))) ∧
      (∀ t, t < k → J t ≤ 1) ∧
      (∀ t, t < k → i t = i 0 + grpOff d J t) ∧
      grpOff d J k = nk Q.interiorModel S R := by
  classical
  set I := Q.interiorModel with hI
  set N := nk I S R with hN
  have_hM_4
  have_hF
  have h3 : 3 ≤ N := auto three_le_nk
  have hAD : ∀ t, t < k → ∃ i d, ArcData I S R (a t) (b t) i d :=
    fun t ht => arc_keys hM hF hfin hne hR (harc t ht)
  choose! i d hD using hAD
  set J : ℕ → ℕ := fun t => if ArcGap I S R ((i t + d t + 1) % N) then 0 else 1 with hJ
  have hJ0 : ∀ t, (J t = 0 ↔ ArcGap I S R ((i t + d t + 1) % N)) := by
    grind
  have hJ1 : ∀ t, J t ≤ 1 := by grind
  -- the start indices increase
  have hil : ∀ t, t < k → i t < N := fun t ht => (hD t ht).hil
  have hmono : ∀ t t', t < t' → t' < k → i t < i t' := by
    intro t t' htt ht'
    by_contra_h_3
    · have := hk_strictMono hM hF hfin h (auto hil t)
      rw [(hD t' ht').hl, (auto hD t).hl] at this
      grind
    · have := hsort t t' htt ht'
      rw [← (hD t' ht').hl, ← (auto hD t).hl, h] at this
      grind
  have hi0 : ∀ t, t < k → i 0 ≤ i t := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | h
    all_goals grind
  -- an arc start is an arc gap
  have hstartA : ∀ s, s < k → ArcGap I S R (i s) := by
    intro s hs
    exact arcGap_of_start hQ hFam hne hR (hil s hs) (by rw [(hD s hs).hl]; exact harc s hs)
  -- the facts after the end of arc `t`
  have hafter : ∀ t, t < k →
      ChordGap I S R ((i t + d t) % N) ∧
      (∃ s, s < k ∧ i s = (i t + grpLen d J t) % N) ∧
      (∀ j, 0 < j → j < grpLen d J t → ∀ s, s < k → i s ≠ (i t + j) % N) := by
    intro t ht
    have hDt := hD t ht
    set m := (i t + d t) % N with hm
    have hmN : m < N := auto Nat.mod_lt
    have hbm : hk I S R m = b t := hDt.hr
    obtain ⟨c, ⟨hc, htc⟩, pc, tc, hAc, hec⟩ := hM.exists_exit_at_end hF hfin hne hR (harc t ht)
    obtain ⟨hCm, hnext⟩ := end_chord hQ hFam hne hR hmN ⟨c, hc, htc, pc, tc, hAc, by grind⟩ (by
        rw [show prevIdx N m = (i t + (d t - 1)) % N by
            rw [show m = ((i t + (d t - 1)) % N + 1) % N by
                rw [hm, Nat.mod_add_mod, show i t + (d t - 1) + 1 = i t + d t by have := hDt.hd0; omega]]; exact prevIdx_succ (auto Nat.mod_lt)]; exact arcData_gap hQ hFam hne hR (harc t ht) hDt (by have := hDt.hd0; omega))
    set q₁ := (m + 1) % N with hq₁
    have hq₁N : q₁ < N := auto Nat.mod_lt
    have hq₁e : q₁ = (i t + d t + 1) % N := by grind
    obtain ⟨pz, tz, hAz, hez⟩ := auto hnext c hc htc pc tc
    have hnot_m : ∀ s, s < k → i s ≠ m := by
      intro s hs he
      exact auto not_arc_and_chord hM hF hfin _ hmN _ hCm
    -- no arc start inside the arc
    have hnot_in : ∀ j, 0 < j → j < d t → ∀ s, s < k → i s ≠ (i t + j) % N := by
      intro j hj0 hjd s hs he
      have hin := (hDt.inner j hj0 hjd).2
      rw [← he, (hD s hs).hl] at hin
      exact (harc t ht).2.2.2.2.2.1 _ hin (WalkAx.arc_cuts hne (harc s hs)).1
    by_cases hA₁ : ArcGap I S R q₁
    · -- the next key starts the next arc
      have hJt : J t = 0 := by grind
      obtain ⟨b', hb'⟩ := start_of_arcGap hQ hFam hne hR hq₁N hA₁ ⟨c, hc, pz, tz, hAz, hez⟩
      obtain ⟨s, hs, has, -⟩ := auto hcomp
      refine ⟨hCm, ⟨s, hs, ?_⟩, ?_⟩
      · rw [hk_inj hM hF hfin (hil s hs) hq₁N (by rw [(hD s hs).hl, has]), hq₁e]; unfold grpLen; rw [hJt]; grind
      · intro j hj0 hj s' hs'
        unfold grpLen at hj; rw [hJt] at hj
        rcases Nat.lt_or_ge j (d t) with hjd | hjd
        · grind
        · rw [show j = d t by omega]; grind
    · -- a junction
      have hJt : J t = 1 := by
        grind
      obtain ⟨-, hA₂⟩ := junction hQ hFam hne hR hdh hq₁N (by rw [hq₁, prevIdx_succ hmN]; omega) hA₁
      have hC₁ :=
        (auto gap_cases).resolve_left hA₁
      obtain ⟨c'', hc'', -, p₂, -, t₂, -, hA₂', -, he₂, -⟩ := hC₁
      have hq₂N : (q₁ + 1) % N < N := auto Nat.mod_lt
      obtain ⟨b', hb'⟩ := start_of_arcGap hQ hFam hne hR hq₂N hA₂ ⟨c'', hc'', p₂, t₂, hA₂', he₂⟩
      obtain ⟨s, hs, has, -⟩ := auto hcomp
      refine ⟨hCm, ⟨s, hs, ?_⟩, ?_⟩
      · rw [hk_inj hM hF hfin (hil s hs) hq₂N (by rw [(hD s hs).hl, has]), hq₁e, Nat.mod_add_mod]; unfold grpLen; rw [hJt]; grind
      · intro j hj0 hj s' hs'
        unfold grpLen at hj; rw [hJt] at hj
        rcases Nat.lt_or_ge j (d t) with hjd | hjd
        · grind
        · rcases (show j = d t ∨ j = d t + 1 by omega) with rfl | rfl
          all_goals grind
  -- the offsets
  have hstep : ∀ t, t < k → (t + 1 < k → i t + grpLen d J t = i (t + 1)) ∧
      (t + 1 = k → i t + grpLen d J t = i 0 + N) := by
    intro t ht
    obtain ⟨-, ⟨s, hs, his⟩, hnone⟩ := hafter t ht
    have hdN := (hD t ht).hdN
    have hG : grpLen d J t ≤ N + 1 := by unfold grpLen; grind
    -- the next start is not `i 0` strictly inside the group
    have hle : i t + grpLen d J t ≤ i 0 + N := by
      by_contra h; have hj0 : 0 < i 0 + N - i t := by have := hil t ht; omega
      apply hnone (i 0 + N - i t) hj0 (by omega) 0 hk1
      rw [show i t + (i 0 + N - i t) = i 0 + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (hil 0 hk1)]
    constructor
    · intro ht1
      -- the next start is `i (t + 1)`
      have hlt : i t + grpLen d J t < i 0 + N := by
        rcases hle.lt_or_eq with h | h
        · omega
        · exfalso
          have h1 := auto hmono t (t + 1)
          have h2 := hil (t + 1) ht1
          apply hnone (i (t + 1) - i t) (by omega) (by omega) (t + 1) ht1
          rw [show i t + (i (t + 1) - i t) = i (t + 1) by omega, Nat.mod_eq_of_lt h2]
      have hgN : i t + grpLen d J t < N ∨ N ≤ i t + grpLen d J t := Nat.lt_or_ge _ _
      rcases hgN with hgN | hgN
      · rw [Nat.mod_eq_of_lt hgN] at his
        -- `s` is after `t`, and no start lies in between
        have hst : t < s := by
          by_contra_h_3
          all_goals grind [grpLen]
        rcases (show s = t + 1 ∨ t + 1 < s by omega) with rfl | hs1
        · omega
        · exfalso
          have h1 := auto hmono t (t + 1)
          apply hnone (i (t + 1) - i t) (by omega) (by grind) (t + 1) ht1
          rw [show i t + (i (t + 1) - i t) = i (t + 1) by omega,
            auto Nat.mod_eq_of_lt]
      · exfalso
        have_h0N
    · intro ht1
      rcases hle.lt_or_eq with h | h
      · exfalso
        -- the next start would come after the last one
        rcases Nat.lt_or_ge (i t + grpLen d J t) N with hgN | hgN
        · rw [Nat.mod_eq_of_lt hgN] at his
          have hst : t < s := by
            by_contra h'; push Not at h'
            rcases h'.lt_or_eq with h' | h'
            all_goals grind [grpLen]
          omega
        · have_h0N
      omega
  have hoff : ∀ t, t < k → i t = i 0 + grpOff d J t := by
    intro t ht
    induction t with
    | zero => simp [grpOff]
    | succ t ih =>
      grind [grpOff_succ]
  refine ⟨i, d, J, hD, by grind, by grind, hoff, ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  grind [grpOff_succ]
