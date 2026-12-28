module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseExtractCorr
public import Chazelle.Core.DownPhaseFrontier

/-!
# WP-M (X, part 17): the extraction theorem

For a region `R` of a nonempty interior submap `S` of a simple polygon `Q` (`Ctx`), a chord gap
`g` of its host keys, the host chain `C = hostChain Q S R g` and a chord family `F₁` of
`chainModel C`, let `T = S ∪ kept R F₁` (the chain chords meeting `R` are added):
* (X1) `T` is a chord family of the interior model, and the added chords meet the domain only in
  `R` (`chordFamily_kept`, `kept_local`);
* every region `V ⊆ R` of `T` lies in a region `U` of `F₁` (`exists_chain_region`);
* (X2) its weight is at most the weight of `U` (`weight_kept`): each arc of `V` lies inside an
  arc of `R`, and the arc correspondence `arcCorr` transfers it (`ArcT.arcWt_le`);
* (X3) its degree is at most the degree of `U` plus the degree of `R` (`deg_kept`).
-/

namespace Chazelle.Core.Extract

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc TouchesIn freeIn regionsIn)
open Chazelle.Visibility (hseg)
open DownHost
open ArcT (wrapK)

variable {n l r a b x₀ x : ℝ} {F G F₁ : Set (Set Point)} {U V c : Set Point} {k i : ℕ}

variable {Q : Polygon} {S : Set (Set Point)} {R : Set Point} {g : ℕ}
  {h3 : 3 ≤ nk Q.interiorModel S R}

/-- **An interval inside an arc, unwrapped.**  If `(a, b)` and `(l, r)` share a key `x₀` and
`(a, b)` contains neither `l` nor `r`, then, unwrapped from `l`, `(a, b)` is an increasing
sub-interval of `(l, r)`. -/
theorem unwrap_sub (hl : 0 ≤ l ∧ l < n) (hr : 0 ≤ r ∧ r < n)
    (ha : 0 ≤ a ∧ a < n) (hb : 0 ≤ b ∧ b < n) (hx : 0 ≤ x₀ ∧ x₀ < n)
    (hlr : l < unwrapK n l r) (hab : a ≠ b) (hxab : sideInArc a b x₀)
    (hxlr : sideInArc l r x₀) (hla : ¬ sideInArc a b l) (hra : ¬ sideInArc a b r) :
    unwrapK n l a < unwrapK n l b ∧ unwrapK n l b ≤ unwrapK n l r := by
  grind [sideInArc, unwrapK]

/-- A cut of `S` is a cut of any larger family. -/
theorem isCut_mono {M : Model} (hFG : F ⊆ G) (h : M.IsCut F x) :
    M.IsCut G x := by
  grind [Model.IsCut]

section
variable (X : Ctx Q S R) (hg : g < nk Q.interiorModel S R) (hgc : ChordGap Q.interiorModel S R g)
  (hF₁ : F₁ ⊆ (hostChain Q S R g h3).model.Adm)
include X hg hgc hF₁

/-- **(X2) for one arc.** -/
theorem arcWt_kept
    (hfin₁ : F₁.Finite)
 (hU : U ∈ (hostChain Q S R g h3).model.regions F₁)
 (hVR : V ⊆ R) (hVU : V ⊆ U)
    (harc : Q.interiorModel.IsArc (S ∪ kept R F₁) V a b) :
    Q.interiorModel.arcWt a b ≤ (hostChain Q S R g h3).model.weight F₁ U := by
  obtain ⟨p, hp, t, ht, hxab, hncT, hfV⟩ := WalkAx.exists_pos_in_arc (X.hne.mono subset_union_left) harc
  obtain ⟨Y, hY, l, r, harcY, hxlr⟩ := X.walkAx.arc_around X.hFam.2.1 X.hFam.1 X.hne fun h => hncT (isCut_mono subset_union_left h)
  rw [WalkAx.faces_unique hY X.hR (harcY.2.2.2.2.2.2 p t hp ht.1 ht.2 hxlr) (auto hfV.mono)] at harcY
  obtain ⟨hcl, hcr, -⟩ := WalkAx.arc_cuts X.hne harcY
  obtain ⟨-, -, hab⟩ := WalkAx.arc_cuts (X.hne.mono subset_union_left) harc
  have ha : 0 ≤ a ∧ a < Q.interiorModel.W.n := ⟨harc.1, harc.2.1⟩
  have hb : 0 ≤ b ∧ b < Q.interiorModel.W.n := ⟨harc.2.2.1, harc.2.2.2.1⟩
  have hlb : 0 ≤ l ∧ l < Q.interiorModel.W.n := ⟨harcY.1, harcY.2.1⟩
  obtain ⟨i_l, d, hA⟩ := arc_keys X.walkAx X.hFam.2.1 X.hFam.1 X.hne X.hR harcY
  have hl0 : ukey Q.interiorModel S R i_l 0 = l := by rw [ukey_zero hA.hil, hA.hl]
  obtain ⟨h1, h2⟩ := unwrap_sub hlb ⟨harcY.2.2.1, harcY.2.2.2.1⟩ ha hb (by
      refine ⟨by grind, ?_⟩
      have : ((p + 1 : ℕ)) ≤ (Q.interiorModel.W.n : ℝ) := by exact_mod_cast hp
      grind) (by
      rw [← hA.hud, ← hl0]
      exact ukey_mono X.walkAx X.hFam.2.1 X.hFam.1 hA.hil hA.hd0 hA.hdN) hab hxab hxlr (fun h =>
      harc.2.2.2.2.2.1 l h (isCut_mono subset_union_left hcl)) fun h =>
      harc.2.2.2.2.2.1 r h (isCut_mono subset_union_left hcr)
  refine ArcT.arcWt_le (walkAx_chainModel (hostPts_simple X.hQ X.hFam X.hne X.hR)) hF₁ hfin₁ hU (auto arcCorr)
    ?_ h1 ?_ ?_ ?_ harc.2.2.2.2.2.1 harc.2.2.2.2.2.2
  · grind [unwrapK]
  · rw [hA.hud]; omega
  · intro x hx0 hxn hx
    exact ⟨unwrapK Q.interiorModel.W.n l x, (cyc_unwrap hlb ha hb (by grind) h1).1 hx,
      auto wrapK_unwrapK⟩
  grind [sideInArc, unwrapK, wrapK]

/-- **(X2) The weight transfer.** -/
theorem weight_kept
    (hfin₁ : F₁.Finite)
 (hU : U ∈ (hostChain Q S R g h3).model.regions F₁)
 (hVR : V ⊆ R) (hVU : V ⊆ U) :
    Q.interiorModel.weight (S ∪ kept R F₁) V ≤
      (hostChain Q S R g h3).model.weight F₁ U := by
  apply csSup_le'
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  exact auto arcWt_kept

/-- **(X1, localization)** The kept chords are admissible and meet the domain only in `R`. -/
theorem kept_local
    (hc : c ∈ kept R F₁) :
    c ∈ Q.interiorModel.Adm ∧ c ∩ Q.interiorModel.D ⊆ R :=
  kept_adm X.hQ X.hFam X.hne X.hR hg hgc (hF₁ hc.1) hc.2

end

/-- The walk vertices of the interior walk are vertices of `Q`. -/
theorem interiorWalk_vtx (hk : k < Q.interiorWalk.n) :
    ∃ h, h < Q.n ∧ Q.interiorWalk.vtx k = Q.vtx h := by
  have hk' := (show Q.interiorWalk.n = Q.n by
      grind [Polygon.n, Polygon.interiorWalk]) ▸ hk
  unfold Polygon.interiorWalk
  split_ifs
  · grind
  · exact ⟨Q.n - 1 - k, by omega, FactsInterior.rev_vtx Q k hk'⟩

section
variable (X : Ctx Q S R)
include X

/-- **Host points lie at vertex heights of `Q`.** -/
theorem host_height (hi : i < nk Q.interiorModel S R) :
    ∃ h, h < Q.n ∧ (hostPt Q.interiorModel.W (hk Q.interiorModel S R i)).2 = (Q.vtx h).2 := by
  rcases hk_mem X.walkAx X.hFam.2.1 X.hFam.1 hi with ⟨c, hc, -, p, t, hA, e⟩ | ⟨k, hk, e, -⟩
  · rw [e, hostPt_eq _ hA.2.1 hA.2.2.1]
    obtain ⟨h, hh, a, b, rfl⟩ := X.hFam.2.2 c hc
    exact ⟨h, hh, hA.2.2.2.1.1⟩
  · rw [e, show ((k : ℕ)) = (k : ℝ) + 0 by ring, auto hostPt_eq,
      Chazelle.Chain.sidePt_zero]
    grind [interiorWalk_vtx, Polygon.interiorModel]

/-- **Every region of the extended family inside `R` lies in a region of `F₁`.** -/
theorem exists_chain_region
    (hV : V ∈ Q.interiorModel.regions (S ∪ kept R F₁)) (hVR : V ⊆ R) :
    ∃ U ∈ (hostChain Q S R g h3).model.regions F₁, V ⊆ U := by
  obtain_v
  have hdom : R ⊆ (hostChain Q S R g h3).dom := region_sub_dom X.hQ X.hFam X.hne X.hR
  have hfree : V ⊆ freeIn (hostChain Q S R g h3).dom F₁ := by
    intro z hz
    refine ⟨by grind, fun ⟨c, hc, hzc⟩ => ?_⟩
    exact (Chazelle.Chain.regionsIn_subset hV hz).2 ⟨c, Or.inr ⟨hc, z, hzc, hVR hz⟩, hzc⟩
  exact ⟨_, ⟨v, hfree hv, rfl⟩,
    (Chazelle.Chain.regionsIn_isPreconnected hV).subset_connectedComponentIn hv hfree⟩

/-- **(X3) The degree bound.** -/
theorem deg_kept (hg : g < nk Q.interiorModel S R)
    (hgc : ChordGap Q.interiorModel S R g)
    (hF₁ : F₁ ⊆ (hostChain Q S R g h3).model.Adm) (hfin₁ : F₁.Finite)
 (hVR : V ⊆ R) (hVU : V ⊆ U) :
    Q.interiorModel.deg (S ∪ kept R F₁) V ≤
      (hostChain Q S R g h3).model.deg F₁ U + Q.interiorModel.deg S R := by
  unfold Model.deg
  refine le_trans (Set.ncard_le_ncard (by
      rintro c ⟨hc | hc, z, hz, hzV⟩
      · exact Or.inr ⟨hc, z, hz, closure_mono hVR hzV⟩
      · exact Or.inl ⟨hc.1, z, ⟨hz.1, (region_sub_dom X.hQ X.hFam X.hne X.hR) ((auto kept_local).2 hz)⟩, closure_mono hVU hzV⟩) ?_) (Set.ncard_union_le _ _)
  exact (hfin₁.subset (by grind)).union (auto X.hFam.1.subset)
