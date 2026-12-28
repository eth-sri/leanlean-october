module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OracleArcs
public import Chazelle.Core.FactsTree

/-!
# Lemma 3.6 (WP-H), part 6: from crossings of the chain to zipper edges

The node-level cluster argument (`OracleQ.cluster_query_nodes`) needs, for two distinct regions
facing each other across the chain (`CrossAdj`), two adjacent nodes.  The nodes are the arcs of
the normal form (spine positions); this file shows that the arcs of the two regions at the
crossing point contain, in their interiors, keys of two positions at that point of the chain
(`ZipRel`), which is what the preprocessing's zipper edges record.

* `not_mem_chord_of_crossAdj`: a crossing point lies on no chord.
* `arcHit_of_crossAdj`: both regions have an arc through the crossing point.
* `interior_of_arcHit`: an arc through a point of the chain off the chords contains a key of a
  position at that point in its interior.
* `cross_zip`: **the bridge**.
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc regionsIn)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)

namespace OracleQ

variable {Q : Polygon} {N : NF} {F : Set (Set Point)} {A B V : Set Point} {x : Point} {σ a b : ℝ}

/-- The arcs at spine positions `p` and `q` meet at a point of the chain: their interiors
contain keys of two positions at that point. -/
def ZipRel (C : Chain) (Q : Polygon) (N : NF) (p q : ℕ) : Prop :=
  ∃ p₁ p₂, ∃ t₁ t₂, p₁ < C.model.W.n ∧ p₂ < C.model.W.n ∧
    0 ≤ t₁ ∧ t₁ < 1 ∧ 0 ≤ t₂ ∧ t₂ < 1 ∧
    C.model.W.sidePt p₁ t₁ ∈ C.set ∧
    C.model.W.sidePt p₁ t₁ = C.model.W.sidePt p₂ t₂ ∧
    sideInArc (sk C.model Q N p) (ek C.model Q N p) (p₁ + t₁) ∧
    sideInArc (sk C.model Q N q) (ek C.model Q N q) (p₂ + t₂)

theorem ZipRel.symm {C : Chain} {p q : ℕ} (h : ZipRel C Q N p q) :
    ZipRel C Q N q p := by
  grind [ZipRel]

section
variable (C : Chain)

/-- **A crossing point lies on no chord**: the points of the line just before and just after
it are in regions. -/
theorem not_mem_chord_of_crossAdj
    (hF : F ⊆ C.augChords) (hA : A ∈ C.model.regions F)
    (hB : B ∈ C.model.regions F) (hσ : σ = 1 ∨ σ = -1)
    (hAe : ∀ᶠ t in 𝓝[>] 0, rayPt x (-σ) t ∈ A)
    (hBe : ∀ᶠ t in 𝓝[>] 0, rayPt x σ t ∈ B) : ∀ c ∈ F, x ∉ c := by
  intro c hc hxc
  obtain ⟨y, a, b, h, -, rfl, -⟩ := Merge.augChords_spec (hF hc)
  have hfreeA :=
    hAe.mono fun t ht => (Chazelle.Chain.regionsIn_subset hA ht).2
  have hab := h.lt
  -- one of the two directions runs along the chord
  have hmem : ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → (∀ᶠ t in 𝓝[>] 0, rayPt x τ t ∉ ⋃₀ F) →
      (τ = 1 → b ≤ x.1) ∧ (τ = -1 → x.1 ≤ a) := by
    intro τ hτ hfree
    constructor
    · intro hτ1
      subst hτ1
      by_contra hlt
      push Not at hlt
      obtain ⟨t⟩ := (hfree.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      grind [Visibility.hseg]
    · intro hτ1
      subst hτ1
      by_contra hlt
      push Not at hlt
      obtain ⟨t⟩ := (hfree.and (Ioo_mem_nhdsGT (sub_pos.2 hlt))).exists
      grind [Visibility.hseg]
  have_hnσ
  have e1 := hmem σ hσ (hBe.mono fun t ht => (Chazelle.Chain.regionsIn_subset hB ht).2)
  grind

/-- **Both regions of a crossing have an arc through the crossing point.** -/
theorem arcHit_of_crossAdj (hP : C.P.Simple)
    (hFam : C.model.ChordFamily Q F)
    (hA : A ∈ C.model.regions F) (hB : B ∈ C.model.regions F)
 (hx : x ∈ C.set) (hσ : σ = 1 ∨ σ = -1)
    (hAe : ∀ᶠ t in 𝓝[>] 0, rayPt x (-σ) t ∈ A)
    (hBe : ∀ᶠ t in 𝓝[>] 0, rayPt x σ t ∈ B) : ArcHit C F A x ∧ ArcHit C F B x := by
  have hxd : x ∉ C.dom := fun h => C.not_mem_set_of_mem_dom h hx
  have e0 : ∀ τ : ℝ, rayPt x τ 0 = x := by grind
  obtain ⟨εA, hεA, hsubA⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hAe
  obtain ⟨εB, hεB, hsubB⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hBe
  have h1 := auto arcHit_right C hP hFam hA (C.snd_le_top_of_mem_set hx) _ hεA
    fun t h0 h1 => hsubA (by grind)
  have h2 := auto arcHit_right C hP hFam hB (C.snd_le_top_of_mem_set hx) hσ hεB
    fun t h0 h1 => hsubB (by grind)
  grind

/-- **An arc through a point of the chain off the chords contains in its interior the key of a
position at that point** (for a nonempty family). -/
theorem interior_of_arcHit (hne : F.Nonempty)
 (harc : C.model.IsArc F V a b) (hx : x ∈ C.set)
    (hxF : ∀ c ∈ F, x ∉ c) (hmem : x ∈ C.model.arcSet a b) :
    ∃ p, ∃ t, p < C.model.W.n ∧ 0 ≤ t ∧ t < 1 ∧
      C.model.W.sidePt p t = x ∧ sideInArc a b (p + t) := by
  obtain ⟨hca⟩ := WalkAx.arc_cuts hne harc
  obtain ⟨p, t, hp, ht0, ht1, hkey, rfl⟩ := hmem
  -- a key of a position at `x` is not a cut
  have hnocut : ∀ q s, 0 ≤ s → s < 1 → C.model.W.sidePt q s =
      Geometry.lerp (C.model.wa p) (C.model.wb p) t →
      ¬ C.model.IsCut F (q + s) := by
    rintro q s hs0 hs1 hq ⟨c, hc, q', s', hatt, hk⟩
    obtain ⟨-, hs'0, hs'1, hin, -⟩ := hatt
    obtain ⟨rfl, rfl⟩ := Chazelle.Chain.sideKey_inj hs0 hs1 hs'0 hs'1 hk
    grind
  rcases eq_or_lt_of_le ht1 with h1 | h1
  · -- the end of the walk edge: the start of the next one
    subst h1
    by_cases hlast : p + 1 < C.model.W.n
    · have hpt : C.model.W.sidePt (p + 1) 0 =
          Geometry.lerp (C.model.wa p) (C.model.wb p) 1 := by
        rw [Chazelle.Chain.sidePt_zero, Geometry.lerp_one]
        show C.model.W.vtx (p + 1) = C.model.W.vtx ((p + 1) % C.model.W.n)
        rw [Nat.mod_eq_of_lt hlast]
      grind
    · exfalso
      rw [show Geometry.lerp (C.model.wa p) (C.model.wb p) 1 = C.slitTop by
          rw [Geometry.lerp_one]
          show (C.sideWalk C.sideBeta).vtx ((p + 1) % (C.sideWalk C.sideBeta).n) = C.slitTop
          rw [show (p + 1) % (C.sideWalk C.sideBeta).n = 0 by
              show (p + 1) % C.model.W.n = 0
              rw [show p + 1 = C.model.W.n by omega, Nat.mod_self], C.sideWalk_vtx_zero]] at hx
      have := C.snd_le_top_of_mem_set hx
      simp only [Chain.slitTop] at this
      linarith [C.top_snd_lt_radius]
  grind_wa

/-- **The bridge from crossings to zipper edges.**  If two distinct regions face each other
across the chain, arcs of them at two spine positions meet at a point of the chain
(`ZipRel`). -/
theorem cross_zip (hP : C.P.Simple)
    (hN : C.model.IsNF Q N) {reg : ℕ → Set Point}
    (hR : RegionCorr C.model Q N reg) (hA : ArcsOK C.model Q N reg)
 (hAr : A ∈ C.model.regions (N.F C.model Q))
    (hBr : B ∈ C.model.regions (N.F C.model Q)) (hAB : A ≠ B)
    (hcr : CrossAdj C A B) :
    ∃ p q, p < N.arcs.length ∧ q < N.arcs.length ∧ reg (N.rgi p) = A ∧ reg (N.rgi q) = B ∧
      ZipRel C Q N p q := by
  set F := N.F C.model Q
  have hFam : C.model.ChordFamily Q F := hN.1
  obtain ⟨x, hx, σ, hσ, hAe, hBe⟩ := hcr
  -- the family is nonempty: otherwise there is a single region
  obtain ⟨hitA, hitB⟩ := arcHit_of_crossAdj C hP hFam hAr hBr hx hσ hAe hBe
  -- the arcs of the two regions through `x`, located on the spine
  have locate : ∀ V, V ∈ C.model.regions F → ArcHit C F V x →
      ∃ p, p < N.arcs.length ∧ reg (N.rgi p) = V ∧ ∃ p₁ : ℕ, ∃ t₁ : ℝ,
        p₁ < C.model.W.n ∧ 0 ≤ t₁ ∧ t₁ < 1 ∧ C.model.W.sidePt p₁ t₁ = x ∧
        sideInArc (sk C.model Q N p) (ek C.model Q N p) (p₁ + t₁) := by
    intro V hV ⟨a, b, harc, hmem⟩
    obtain ⟨p₁, t₁, hp₁, ht₀, ht₁, hpt, hin⟩ := interior_of_arcHit C (by
        by_contra hF
        rw [Set.not_nonempty_iff_eq_empty] at hF
        obtain ⟨hfin, hcard, -⟩ := regionTree _ Q F (auto Or.inl) hFam
        rw [hF, Set.ncard_empty, zero_add] at hcard
        obtain ⟨U⟩ := Set.ncard_eq_one.1 hcard
        grind) harc hx (not_mem_chord_of_crossAdj C hFam.2.1 hAr hBr hσ hAe hBe) hmem
    obtain ⟨r, hr, rfl⟩ := hR.2.2 V hV
    obtain ⟨j, hj, hjr⟩ := hA.2.2.1 r hr a b harc
    obtain ⟨p, hp, hpj⟩ := NFLoc.seq_surj hN hj
    refine ⟨p, hp, ?_, p₁, t₁, hp₁, ht₀, ht₁, hpt, ?_⟩
    · show reg (N.arc (N.seq.getD p 0)).reg = reg r
      grind
    · show sideInArc (C.model.key Q (N.arc (N.seq.getD p 0)).s)
        (C.model.key Q (N.arc (N.seq.getD p 0)).e) (p₁ + t₁)
      grind
  obtain ⟨p, hp, hpA, p₁, t₁, hp₁, h10, h11, hpt₁, hin₁⟩ := locate A hAr hitA
  obtain ⟨q, hq, hqB, p₂, t₂, hp₂, h20, h21, hpt₂, hin₂⟩ := locate B hBr hitB
  exact ⟨p, q, hp, hq, hpA, hqB, p₁, p₂, t₁, t₂, hp₁, hp₂, h10, h11, h20, h21,
    hpt₁ ▸ hx, hpt₁.trans hpt₂.symm, hin₁, hin₂⟩
