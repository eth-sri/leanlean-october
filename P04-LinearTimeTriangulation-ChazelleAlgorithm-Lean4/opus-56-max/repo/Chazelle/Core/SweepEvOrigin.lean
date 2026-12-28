module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvTasks2
public import Chazelle.Core.SweepEvLabM
public import Chazelle.Core.SweepMachine14

/-!
# The sweep (WP-D), stage 3: the chord seen from a valid origin (Task O, mathematics)

For an endpoint query of `N₂` whose origin `a` is a point of `C₂` other than the shared vertex and
the top of `C₂`, and whose first hit in `C` comes strictly before its first hit in `C₂`, the hit
point `w` lies strictly inside the chord of `S₂` along which the query shoots, hence in the domain
of `C₂`.  This single fact gives everything:

* `start_key_pt`: the point of the start key (offset `Lst`) is the shared vertex;
* `Lst_lt_of_dom`: a position of the walk of `C` whose point is in the domain of `C₂` is strictly
  beyond the start (offset `> Lst`);
* `origin_hit`: the direction is free for `C`, the hit parameter is positive, and `w` is off the
  domain of `C` and in the domain of `C₂`;
* `origin_not_stop`: the chord `shoot J.whole a σ` is not a stop chord (the origin of a stop chord
  is off the domain of `C`, so it would be `a` or `w`);
* `origin_attach`: its attachment at `w`, beyond the start, not at the shared vertex;
* `origin_inj`: the chord determines the origin, the direction and the chord of `S₂`;
* **`originTask : OriginTask`**.
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open WalkEmbed

namespace Sweep

section Origin

variable {p j : ℕ} {t σ σ' : ℝ} {c c' : Set Point} {a b a' : Point} {S₂ : Set (Set Point)}

variable {J : Merge.Junction}

section
variable (hP : J.P.Simple)
include hP

/-- **The point of the start key** (offset `Lst`) is the shared vertex. -/
theorem start_key_pt :
    J.whole.model.W.sidePt ((gW J + Lst J) % J.whole.model.W.n) 0 = J.shared := by
  have hn := cm_n J.whole
  have_hm
  have_hτ
  by_cases hlt : Lst J < lOff J
  · obtain ⟨hv, -, hτ, hL⟩ := caseB_facts J hlt
    rw [show (gW J + Lst J) % J.whole.model.W.n = 2 * J.whole.m + 6 by
        unfold gW
        rw [hL, hn, auto Nat.mod_eq_of_lt]
        omega, (sidePt_top_copies J.whole).2, shared_eq_top J hv]
  · have := start_pt J hP
    rw [add_zero, auto Nat.mod_eq_of_lt, ← gL_eq J, show lOff J = Lst J by
        by_cases hv : VNotTop J
        · rw [lOff_of_vnt J hv, Lst_rlen]
        · exact (caseC_facts J hv hlt).2.1] at this
    omega

/-- **A position whose point is in the domain of `C₂` is strictly beyond the start.** -/
theorem Lst_lt_of_dom (hp : p < J.whole.model.W.n)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hD : J.whole.model.W.sidePt p t ∈ J.right.dom) :
    (Lst J) < J.oW (p + t) := by
  have hn := cm_n J.whole
  have hτw := tpos_lt J.whole J.m₁
  have hvD : J.shared ∉ J.right.dom := fun h =>
    J.right.not_mem_set_of_mem_dom h J.shared_mem_right
  set D := dOf J.whole.model.W.n (gW J) p with hDdef
  have hoW : J.oW (p + t) = D + t := by rw [oW_def, auto off_key' (by unfold gW; omega)]
  rw [hoW]
  by_contra hle
  push Not at hle
  rcases (show 0 ≤ D + t by positivity).lt_or_eq with h0 | h0
  · rcases hle.lt_or_eq with hL | hL
    · -- in the open right stretch: not in the domain of `C₂`
      have e : off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) =
          D + t := hoW
      exact stretch_not_dom₂ J hP (empty_subset _) finite_empty hp ht0 ht1
        ⟨by grind, by rwa [e]⟩ hD
    · -- at the start key: the shared vertex
      have hDL : D = Lst J := by
        have h1' : D ≤ Lst J := by exact_mod_cast (show (D : ℝ) ≤ Lst J by linarith)
        have h2' : Lst J < D + 1 := by exact_mod_cast (show (Lst J : ℝ) < D + 1 by linarith)
        omega
      have ht : t = 0 := by grind
      rw [show p = (gW J + Lst J) % J.whole.model.W.n by
          rw [← hDL, hDdef, add_dOf (by unfold gW; omega) hp], ht, start_key_pt hP] at hD
      grind
  · -- at the base: the shared vertex
    have := sidePt_off_zero J hP (empty_subset _) finite_empty hp ht0 ht1
      (show off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ)) (p + t) = 0
        from hoW.trans h0.symm)
    grind

/-- **The first hit from a valid origin**: the direction is free for `C`, the hit parameter is
positive, the hit point is off the domain of `C` and in the domain of `C₂`, and the points before
it are in the domain of `C`. -/
theorem origin_hit (hc : c ∈ J.right.augChords)
 (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared)
    (hlt : J.whole.hitParam a σ < J.right.hitParam a σ) :
    (σ = 1 ∨ σ = -1) ∧ J.whole.FreeAt a σ ∧ 0 < J.whole.hitParam a σ ∧
      rayPt a σ (J.whole.hitParam a σ) ∉ J.whole.dom ∧
      (∀ s, 0 < s → s < J.whole.hitParam a σ → rayPt a σ s ∈ J.whole.dom) ∧
      rayPt a σ (J.whole.hitParam a σ) ∈ J.right.dom := by
  obtain ⟨hfr, ha₂, -⟩ := right_hit_end hc ha
  have hfree := auto whole_free_end
  obtain ⟨hτ⟩ := auto Merge.hit_of_freeAt J.whole (le_trans ha₂ J.right_top_le) _ hfree
  obtain ⟨-, -, hint₂⟩ := auto Merge.hit_of_freeAt J.right ha₂ _ hfr
  grind

/-- A point of the chord from a valid origin, off the domain of `C` and other than the origin, is
the hit point. -/
theorem origin_end (hc : c ∈ J.right.augChords)
 (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared)
    (hlt : J.whole.hitParam a σ < J.right.hitParam a σ)
    (hb : b ∈ J.whole.shoot a σ) (hbD : b ∉ J.whole.dom) (hba : b ≠ a) :
    b = rayPt a σ (J.whole.hitParam a σ) := by
  obtain ⟨-, -, hτ, -, hint, -⟩ := auto origin_hit
  refine seg_end hb hbD (fun s hs => ?_) hba
  rw [lerp_rayPt]
  exact hint _ (mul_pos hs.1 hτ) (by nlinarith [hs.2])

/-- **The chord from a valid origin is not a stop chord.** -/
theorem origin_not_stop
    (hS₂ : S₂ ⊆ J.right.augChords) (hc : c ∈ J.right.augChords)
 (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared) (hat : a ≠ J.right.top)
    (hlt : J.whole.hitParam a σ < J.right.hitParam a σ) :
    ¬ StopChord2 J S₂ (J.whole.shoot a σ) := by
  obtain ⟨-, -, -, -, -, hwR⟩ := auto origin_hit
  have key : ∀ b, b ∈ J.whole.shoot a σ → b ∉ J.whole.dom → b ≠ a → b ∈ J.right.dom :=
    fun b hb hbD hba => by grind [origin_end]
  have hset : ∀ b, b ∈ J.right.set → b ∉ J.whole.dom := fun b hb hd =>
    J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset hb)
  rintro ((⟨σ', -, -, he⟩ | ⟨c', hc', b, σ', hb, hbR, -, he⟩) | ⟨σ', -, -, he⟩)
  · exact J.right.not_mem_set_of_mem_dom
      (key _ (by rw [he]; exact origin_mem J) (hset _ J.shared_mem_right) (Ne.symm hav)) J.shared_mem_right
  · have hbR' := key b (by rw [he]; exact origin_mem J) (by
        rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact (end_not_mem_dom J hS₂ hc').1
        · exact (end_not_mem_dom J hS₂ hc').2) fun h => hbR (h ▸ haR)
    obtain ⟨y, l, r, hH, -, -, hl, hr⟩ := Merge.augChords_spec (hS₂ hc')
    rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rw [hl] at hbR'; exact hH.left_not hbR'
    · rw [hr] at hbR'; exact hH.right_not hbR'
  · exact J.right.not_mem_set_of_mem_dom
      (key _ (by rw [he]; exact origin_mem J) (hset _ J.right.top_mem_set) (Ne.symm hat)) J.right.top_mem_set

/-- **The attachment of the chord from a valid origin at its hit point**, beyond the start, not
at the shared vertex. -/
theorem origin_attach
    (hS₂ : S₂ ⊆ J.right.augChords) (hc : c ∈ S₂)
 (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared)
    (hlt : J.whole.hitParam a σ < J.right.hitParam a σ) :
    ∃ p t, p < J.whole.model.W.n ∧ 0 ≤ t ∧ t < 1 ∧
      J.whole.model.W.SideAttach (J.whole.shoot a σ) p t ∧
      J.whole.model.W.sidePt p t = rayPt a σ (J.whole.hitParam a σ) ∧
      (Lst J) < J.oW (p + t) ∧ J.whole.model.W.sidePt p t ≠ J.shared := by
  obtain ⟨-, hfree, -, hwD, -, hwR⟩ := auto origin_hit hP (hS₂ hc)
  obtain ⟨p, t, hA, hpt⟩ := endpoint_attach (FactsChain.walkAx J.whole hP) (F₂plus_subset J hS₂ (auto shoot_end_mem)) (Geometry.right_mem_segment _ _) hwD
  refine ⟨p, t, hA.1, hA.2.1, hA.2.2.1, hA, hpt,
    auto Lst_lt_of_dom hP hA.1 hA.2.1 hA.2.2.1, fun h => ?_⟩
  rw [hpt] at h
  rw [h] at hwR
  exact J.right.not_mem_set_of_mem_dom hwR J.shared_mem_right

end

/-- **A chord of `C₂` is determined by an end and the direction along it.** -/
theorem chord_of_end (hc : c ∈ J.right.augChords)
    (hc' : c' ∈ J.right.augChords)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (ha' : (σ = 1 ∧ a = Merge.lend c') ∨ (σ = -1 ∧ a = Merge.rend c')) : c = c' := by
  obtain ⟨-, -, -, hR, -⟩ := right_hit_end hc ha
  obtain ⟨-, -, -, hR', -⟩ := right_hit_end hc' ha'
  obtain ⟨y, l, r, -, -, rfl, hl⟩ := Merge.augChords_spec hc
  obtain ⟨y', l', r', -, -, rfl, hl'⟩ := Merge.augChords_spec hc'
  grind

/-- **The chord from a valid origin determines the origin, the direction and the chord of `C₂`.** -/
theorem origin_inj (hP : J.P.Simple) (hc : c ∈ J.right.augChords)
    (hc' : c' ∈ J.right.augChords)
    (ha : (σ = 1 ∧ a = Merge.lend c) ∨ (σ = -1 ∧ a = Merge.rend c))
    (ha' : (σ' = 1 ∧ a' = Merge.lend c') ∨ (σ' = -1 ∧ a' = Merge.rend c'))
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared)
    (hlt : J.whole.hitParam a σ < J.right.hitParam a σ)
    (ha'R : a' ∈ J.right.set) (ha'v : a' ≠ J.shared)
    (hlt' : J.whole.hitParam a' σ' < J.right.hitParam a' σ')
    (heq : J.whole.shoot a σ = J.whole.shoot a' σ') :
    a = a' ∧ σ = σ' ∧ c = c' := by
  obtain ⟨hσ, -, hτ, hwD, -, hwR⟩ := origin_hit hP hc ha haR hav hlt
  obtain ⟨hσ', -, hτ', -, -, hwR'⟩ := auto origin_hit
  have haa : a = a' := by
    by_contra hne
    rw [← origin_end hP hc' ha' ha'R ha'v hlt' (by rw [← heq]; exact origin_mem J) (fun hd =>
          J.whole.not_mem_set_of_mem_dom hd (J.right_set_subset haR)) hne] at hwR'
    exact J.right.not_mem_set_of_mem_dom hwR' haR
  subst haa
  -- the directions: the hit points coincide
  have h1 := congrArg Prod.fst (origin_end hP hc' ha' ha'R ha'v hlt' (by rw [← heq]; exact Geometry.right_mem_segment _ _) hwD fun h => by
        rw [h] at hwR; exact J.right.not_mem_set_of_mem_dom hwR haR)
  rw [rayPt_fst, rayPt_fst] at h1
  have hσσ : σ = σ' := by
    rcases_hσ_2
    all_goals grind
  subst hσσ
  exact ⟨rfl, rfl, auto chord_of_end⟩

/-- The chord of an endpoint query and the position of its origin on it. -/
theorem query_chord {Q : Polygon} {N : NF} (hj : j < 2 * N.nChords) :
    (N.chord (j / 2)).toSet J.right.model Q ∈ N.F J.right.model Q ∧
      ((endDir j = 1 ∧ J.endOrigin Q N j =
          Merge.lend ((N.chord (j / 2)).toSet J.right.model Q)) ∨
        (endDir j = -1 ∧ J.endOrigin Q N j =
          Merge.rend ((N.chord (j / 2)).toSet J.right.model Q))) := by
  grind [NF.chord, endDir, NF.nChords, Merge.Junction.endOrigin, NF.F]

end Origin

/-- **Task O: the chord seen from a valid origin.** -/
theorem originTask : SweepEv.OriginTask := by
  intro J Q N hP hN _hF
  have hS₂ : N.F J.right.model Q ⊆ J.right.augChords := hN.1.2.1
  refine ⟨fun j hj haR hav hat hlt => ?_, fun j j' hj hj' haR hav _hat hlt haR' hav' _hat' hlt'
    heq => ?_⟩
  · obtain ⟨hc, ha⟩ := query_chord (J := J) (Q := Q) hj
    exact ⟨origin_not_stop hP hS₂ (hS₂ hc) ha haR hav hat hlt,
      auto origin_attach⟩
  · obtain ⟨hc, ha⟩ := query_chord (J := J) (Q := Q) hj
    obtain ⟨hc', ha'⟩ := query_chord (J := J) (Q := Q) hj'
    obtain ⟨-, hσ, hcc⟩ := auto origin_inj hP (hS₂ hc) (hS₂ hc')
    have hk := auto hN.2.1 (j / 2) (j' / 2)
    grind [endDir]
