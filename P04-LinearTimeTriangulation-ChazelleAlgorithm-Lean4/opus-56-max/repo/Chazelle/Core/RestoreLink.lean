module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreMath

/-!
# WP-E, part 2: the link lemma — a chord with two exits on each side splits well

Let `R` be a region of a finite admissible family `S` of a walk-axiom model, and `e ∉ S` an
admissible chord whose open part lies in `R`, attached to the walk at two positions `A`, `B` with
distinct points (keys `ka`, `kb`).  The exit chords of `R` attached at some key strictly between
`ka` and `kb` (`sideExits M S R ka kb`) all touch the same one of the two halves of `R` cut by
`e`, and those attached strictly between `kb` and `ka` touch the other one (the side-aware
Lemma 2.1, `WalkAx.split`).  Hence (`splitsWell_of_sideExits`): **if at least two exit chords of
`R` are attached on each side of `e`, then `e` splits `R` well** (`Restore.SplitsWell`).

This is the form used by the restoration driver: the arcs `Aᵢ`, `Aⱼ` joined by the chord found by
Lemma 3.2 need not be nonconsecutive (two chords of `S` can be attached at one walk vertex, the
tie of `Chazelle.Core.FactsTie`); what matters is the number of exit chords of `R` attached on
each side, which the driver counts from the normal form.

* `exists_near_attach`: an attached admissible chord has points in the domain arbitrarily close
  to the attachment, inside the left sector;
* `subset_component_of_touches`: a connected subset of `D \ e` touched by a chord `c ≠ e` of the
  family lies in the component of `D \ e` containing the open part of `c`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Metric
open Chazelle.Chain (ChordSystem regionsIn TouchesIn SideSectorIn sideInArc sideLeft freeIn regionsIn_subset regionsIn_isPreconnected regionsIn_nonempty)
open Chazelle.Merge (exitsIn IsSplit)
open Chazelle.Geometry (lerp)

variable {a b x c₀ c₁ c₂ : Point} {ρ t ta tb : ℝ} {c K e U A R : Set Point} {p pa pb : ℕ}
  {F S : Set (Set Point)}

variable {M : Model}

/-- The exit chords of `R` attached (somewhere) at a key strictly between `k₁` and `k₂`. -/
def sideExits (M : Model) (S : Set (Set Point)) (R : Set Point) (k₁ k₂ : ℝ) : Set (Set Point) :=
  {c | c ∈ exitsIn M.D S R ∧ ∃ p t, M.W.SideAttach c p t ∧ sideInArc k₁ k₂ (p + t)}

theorem sideExits_subset (S : Set (Set Point)) (R : Set Point) (k₁ k₂ : ℝ) :
    sideExits M S R k₁ k₂ ⊆ exitsIn M.D S R := fun _ h => h.1

/-- Points of a segment close to its start. -/
theorem exists_lerp_near (hab : a ≠ b) (hρ : 0 < ρ) :
    ∃ s, 0 < s ∧ s < 1 ∧ lerp a b s ≠ a ∧ dist (lerp a b s) a < ρ := by
  have hd : 0 < dist b a := dist_pos.2 hab.symm
  set s := min (1 / 2) (ρ / (2 * dist b a)) with hs
  have hs0 : 0 < s := auto lt_min _ (div_pos hρ (by positivity))
  have hdist : dist (lerp a b s) a = s * dist b a := by
    rw [Geometry.lerp_eq_add_smul, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs0, dist_eq_norm]
  refine ⟨s, hs0, auto lt_of_le_of_lt (min_le_left _ _), ?_, ?_⟩
  · intro h
    have h' : dist (lerp a b s) a = 0 := by grind
    grind
  · rw [hdist]
    calc s * dist b a ≤ ρ / (2 * dist b a) * dist b a :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
      _ = ρ / 2 := by field_simp
      _ < ρ := by linarith

/-- **An attached admissible chord enters the left sector**: for every set `K` containing the
small left sector at the attachment, the chord has a point in the domain lying in `K`. -/
theorem exists_near_attach (hM : WalkAx M) (hc : c ∈ M.Adm)
    (hA : M.W.SideAttach c p t) (hK : SideSectorIn M.W K p t) :
    ∃ x ∈ c ∩ M.D, x ∈ K := by
  obtain ⟨a, b, hab, rfl, -, hopen, -⟩ := hM.ends c hc
  have hA' := hA
  obtain ⟨hp, ht, ht1, hmem, r, hr, hsec⟩ := hA
  obtain ⟨r', hr', hK⟩ := hK
  have hend := hM.attach_endpoint hopen hA'
  -- a point of the open part near the attachment point
  have key : ∀ u v : Point, u ≠ v → (∀ s ∈ Ioo 0 1, lerp u v s ∈ M.D) →
      Chazelle.segment u v = Chazelle.segment a b → M.W.sidePt p t = u →
      ∃ x ∈ Chazelle.segment a b ∩ M.D, x ∈ K := by
    intro u v huv hop hseg hpt
    obtain ⟨s, hs0⟩ := exists_lerp_near huv (lt_min hr hr')
    have hxs : lerp u v s ∈ Chazelle.segment a b := by
      grind [segment]
    refine ⟨_, ⟨hxs, by grind⟩, hK _ ?_ ?_⟩
    · rw [mem_ball, hpt]; grind
    grind
  rcases hend with h | h
  · grind
  · exact key b a hab.symm (WalkAx.open_rev hopen) (Geometry.segment_comm _ _) h

/-- **A touched connected set lies on the side of the chord.**  If `c ≠ e` are chords of a chord
system, `x` is a point of `c` in the domain lying in the component `K` of `D \ e`, and the
preconnected set `U ⊆ D \ e` is touched by `c`, then `U ⊆ K`. -/
theorem subset_component_of_touches (hD : IsOpen M.D)
    (hF : ChordSystem M.D F) (hc : c ∈ F) (he : e ∈ F) (hce : c ≠ e)
 (hx : x ∈ c ∩ M.D) (hxK : x ∈ connectedComponentIn (M.D \ e) c₀)
 (hU : U ⊆ M.D \ e) (hUc : IsPreconnected U) (ht : TouchesIn M.D c U) :
    U ⊆ connectedComponentIn (M.D \ e) c₀ := by
  have hK := connectedComponentIn_eq hxK
  have hcD : c ∩ M.D ⊆ M.D \ e := fun z hz =>
    ⟨hz.2, fun hze => auto hF.inter_subset_compl hc he hce _ hz.2⟩
  have hcK : c ∩ M.D ⊆ connectedComponentIn (M.D \ e) c₀ := by
    rw [hK]
    exact (hF.chord_inter_nonempty_isPreconnected hc).2.subset_connectedComponentIn hx hcD
  have hopen : IsOpen (connectedComponentIn (M.D \ e) c₀) :=
    (hD.sdiff (hF.isClosed_chord he)).connectedComponentIn
  obtain ⟨z, hz, hzU⟩ := ht
  obtain ⟨u, huK, huU⟩ := mem_closure_iff.1 hzU _ hopen (hcK hz)
  rw [connectedComponentIn_eq huK]
  exact hUc.subset_connectedComponentIn huU hU

/-- Two distinct components of one set are disjoint. -/
theorem components_disjoint
    (hne : connectedComponentIn A c₁ ≠ connectedComponentIn A c₂) :
    Disjoint (connectedComponentIn A c₁) (connectedComponentIn A c₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  exact hne ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)

theorem pair_cases {X u v a b : Set Point} (hx : X = u ∨ X = v) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (hab : a ≠ b) : X = a ∨ X = b := by
  grind

/-- **The link lemma.**  Let `R` be a region of the finite admissible family `S`, and `e ∉ S` an
admissible chord with open part in `R`, attached at two positions with distinct points and keys
`ka`, `kb`.  If at least two exit chords of `R` are attached strictly between `ka` and `kb`, and
at least two strictly between `kb` and `ka`, then `e` splits `R` well. -/
theorem splitsWell_of_sideExits (hM : WalkAx M) (hS : S ⊆ M.Adm)
    (hfin : S.Finite) (hR : R ∈ regionsIn M.D S)
    (he : e ∈ M.Adm) (heS : e ∉ S) (heR : e ∩ M.D ⊆ R)
    (hA : M.W.SideAttach e pa ta) (hB : M.W.SideAttach e pb tb)
    (hAB : M.W.sidePt pa ta ≠ M.W.sidePt pb tb)
    (h1 : 2 ≤ (sideExits M S R (pa + ta) (pb + tb)).ncard)
    (h2 : 2 ≤ (sideExits M S R (pb + tb) (pa + ta)).ncard) : SplitsWell M S R e := by
  refine ⟨heS, heR, ?_⟩
  set F := insert e S with hFdef
  have_hF_2
  obtain_K₁
  have hdisj := components_disjoint hK
  -- the halves are connected subsets of `D \ e`
  have_hsub
  have side : ∀ c₀ (k₁ k₂),
      (∀ p < M.W.n, ∀ t : ℝ, 0 ≤ t → t < 1 → sideInArc k₁ k₂ (p + t) →
        SideSectorIn M.W (connectedComponentIn (M.D \ e) c₀) p t) →
      ∀ c ∈ sideExits M S R k₁ k₂, (TouchesIn M.D c R₁ ∨ TouchesIn M.D c R₂) ∧
        ∀ Q ∈ regionsIn M.D F, TouchesIn M.D c Q → Q ⊆ connectedComponentIn (M.D \ e) c₀ := by
    intro c₀ k₁ k₂ hsec c hc
    obtain ⟨⟨hcS, hcR⟩, p, t, hat, hin⟩ := hc
    refine ⟨?_, fun Q hQ hcQ => ?_⟩
    · have hmem : c ∈ exitsIn M.D S R := ⟨hcS, hcR⟩
      rw [hs.exits_eq_union hF hSF heF heS (subset_refl S)] at hmem
      rcases hmem with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
    · obtain ⟨hp, ht0, ht1, -⟩ := id hat
      obtain ⟨x, hx, hxK⟩ := exists_near_attach hM (hS hcS) hat (auto hsec p hp t)
      exact auto subset_component_of_touches hM.isOpen hF (hSF hcS) heF _ hx hxK (hsub Q hQ)
        (regionsIn_isPreconnected hQ)
  have hs1 := side c₁ _ _ hsec₁
  have hs2 := side c₂ _ _ hsec₂
  -- pick one exit chord on each side
  have hne1 : (sideExits M S R (pa + ta) (pb + tb)).Nonempty :=
    auto nonempty_of_ncard_ne_zero
  have hne2 : (sideExits M S R (pb + tb) (pa + ta)).Nonempty :=
    auto nonempty_of_ncard_ne_zero
  obtain ⟨d₁, hd₁⟩ := hne1
  obtain ⟨d₂, hd₂⟩ := hne2
  have hR12 : ∀ Q, Q = R₁ ∨ Q = R₂ → Q ∈ regionsIn M.D F := by
    rintro Q (rfl | rfl)
    · exact hs.mem₁
    · exact hs.mem₂
  -- the half touched by `d₁` lies in `K₁`, the one touched by `d₂` in `K₂`
  obtain ⟨Ra, hRa, hRaK⟩ : ∃ Ra, (Ra = R₁ ∨ Ra = R₂) ∧ TouchesIn M.D d₁ Ra := by
    grind
  obtain ⟨Rb, hRb, hRbK⟩ : ∃ Rb, (Rb = R₁ ∨ Rb = R₂) ∧ TouchesIn M.D d₂ Rb := by
    grind
  have notBoth : ∀ Q ∈ regionsIn M.D F, Q ⊆ connectedComponentIn (M.D \ e) c₁ →
      Q ⊆ connectedComponentIn (M.D \ e) c₂ → False := by
    intro Q hQ h₁ h₂
    obtain ⟨z⟩ := regionsIn_nonempty hQ
    grind
  have hab : Ra ≠ Rb := by
    grind
  intro P hP hPR
  have gen : ∀ (c₀ c₀') (k₁ k₂) (Rx Ry),
      (∀ c ∈ sideExits M S R k₁ k₂, (TouchesIn M.D c R₁ ∨ TouchesIn M.D c R₂) ∧
        ∀ Q ∈ regionsIn M.D F, TouchesIn M.D c Q → Q ⊆ connectedComponentIn (M.D \ e) c₀) →
      (Ry = R₁ ∨ Ry = R₂) → Ry ⊆ connectedComponentIn (M.D \ e) c₀' →
      Disjoint (connectedComponentIn (M.D \ e) c₀) (connectedComponentIn (M.D \ e) c₀') →
      (∀ Q, (Q = R₁ ∨ Q = R₂) → Q = Rx ∨ Q = Ry) →
      2 ≤ (sideExits M S R k₁ k₂).ncard → 2 ≤ (exitsIn M.D S Rx).ncard := by
    intro c₀ c₀' k₁ k₂ Rx Ry hside hRy hRyK hdis hcases hcount
    refine hcount.trans (ncard_le_ncard (fun c hc => ⟨(hside c hc).1.elim
      (fun _ => hc.1.1) fun _ => hc.1.1, ?_⟩) ((fun Q =>
        hfin.subset (Merge.exitsIn_subset S Q)) Rx))
    have hQ : ∀ Q, (Q = R₁ ∨ Q = R₂) → TouchesIn M.D c Q → Q = Rx := by
      intro Q hQ12 hcQ
      rcases hcases Q hQ12 with h | h
      · omega
      · exfalso
        have hQK := (hside c hc).2 Q (hR12 Q hQ12) hcQ
        obtain ⟨z, hz⟩ := regionsIn_nonempty (hR12 Q hQ12)
        rw [h] at hz hQK
        exact hdis.notMem_of_mem_left (hQK hz) (hRyK hz)
    rcases (hside c hc).1 with h | h
    all_goals grind
  rcases pair_cases (hs.eq_of_subset hP hPR) hRa hRb hab with rfl | rfl
  · exact gen c₁ c₂ _ _ P Rb hs1 hRb ((hs2 d₂ hd₂).2 Rb (hR12 Rb hRb) hRbK) hdisj
      (fun Q hQ => auto pair_cases) h1
  · exact gen c₂ c₁ _ _ P Ra hs2 hRa ((hs1 d₁ hd₁).2 Ra (hR12 Ra hRa) hRaK) hdisj.symm
      (fun Q hQ => (pair_cases hQ hRa hRb hab).symm) h2
