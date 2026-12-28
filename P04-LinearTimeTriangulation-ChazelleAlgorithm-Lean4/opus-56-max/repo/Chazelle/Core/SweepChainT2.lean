module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepChainT

/-!
# The sweep (WP-D), part 8c: the walk along a chain without `TopStrict` (F2)

The walk of `SweepChain.half_walk` with the enlarged family `S₂x` of the model of `C₂` and the
split step (`SweepChainT.split_step`): walking along a chain gives a label, a bound, or a pair of
gap labels (`GapPair`: the tracked region is a gap label and so is some label of the region).
Lemma (E) holds in the weakened form of (K3) (`label_side_gen2`).
-/

namespace Chazelle.Core

@[expose] public section

open Set Filter Topology Metric
open Chazelle.Chain (sideInArc sideLeft)
open Chazelle.Geometry (lerp)
open WalkEmbed

namespace Sweep

section Walk2

variable {Q : Polygon} {S₂ : Set (Set Point)} {ρ θ tb t : ℝ} {G V f V' e c : Set Point} {d pb : ℕ}

variable (J : Merge.Junction)

/-- **A pair of gap labels**: `V` is a gap label and some label of `G` is a gap label. -/
def GapPair (S₂ : Set (Set Point)) (G V : Set Point) : Prop :=
  J.GapLab S₂ V ∧ ∃ Vg, J.GapLab S₂ Vg ∧ J.RLabel S₂ G Vg

section
variable (hP : J.P.Simple) (hS₂ : J.right.model.ChordFamily Q S₂)
  (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hρ : ρ = 1 ∨ ρ = -1) (hθ : θ = 1 ∨ θ = -1)
  (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
include hP hS₂ hF hρ hθ hG

/-- **Walking along a chain** without `TopStrict`.  As `half_walk`, with the chord of the model
of `C₂` in `S₂x`; the tracked region may switch sides of the slit at the split vertex, and the
walk ends with a label, a bound, or a pair of gap labels. -/
theorem half_walk2 :
    ∀ N d t f pf tf V,
      V ∈ J.right.model.regions S₂ →
      (beyond (J.F₂plus S₂) (θ * ρ) (J.whole.model.W.sidePt pf tf)).ncard ≤ N →
      d < J.rL1 + J.rL2 → 0 ≤ t → t < 1 → (t = 0 → d ≠ 0) → f ∈ J.F₂plus S₂ →
      J.whole.model.W.SideAttach f
        ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t →
      J.whole.model.W.SideAttach f pf tf →
      J.whole.model.W.sidePt ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t ≠
        J.whole.model.W.sidePt pf tf →
      J.whole.model.SideOf ρ f G →
      0 < θ * ρ * ((J.whole.model.W.sidePt
        ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t).1 -
          (J.whole.model.W.sidePt pf tf).1) →
      (∃ c ∈ S₂x J S₂, f ⊆ c ∧ J.right.model.SideOf ρ c V) →
      J.RLabel S₂ G V ∨ Bound J.whole.model (J.F₂plus S₂) G
        ((6 + J.whole.tpos J.m₁ : ℕ)) ((J.rL1 + J.rL2 : ℕ)) θ
        (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
          ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + t)) ∨
        GapPair J S₂ G V := by
  have_hC
  have_hM_2
  have_hg0
  have_hgn
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro d t f pf tf V hV hN hd ht0 ht1 hd0 hf hfA hfF hNF hS hori htrack
  set_W_2
  set L := J.rL1 + J.rL2 with hLdef
  have hthrough : (∀ (p : ℕ) (t' : ℝ), p < W.n → t' ∈ Ioo (0 : ℝ) 1 →
      ¬ J.whole.model.IsCut (J.F₂plus S₂) (p + t') → J.whole.model.Faces p t' G →
      0 < off W.n (g : ℝ) (p + t') → off W.n (g : ℝ) (p + t') < ((L : ℕ) : ℝ) →
      0 < θ * (off W.n (g : ℝ) (p + t') - off W.n (g : ℝ) (pf + tf)) ∨
        ((L : ℕ) : ℝ) ≤ off W.n (g : ℝ) (pf + tf) ∨ off W.n (g : ℝ) (pf + tf) ≤ 0) →
      Bound J.whole.model (J.F₂plus S₂) G (g : ℝ) ((L : ℕ) : ℝ) θ
        (off W.n (g : ℝ) ((((g + d) % W.n : ℕ) : ℝ) + t)) :=
    (chord_bound hM hFs hf hfA hfF hNF hρ hG hS hθ hori hg0 hgn (by
      rw [auto hC.off_M]
      rcases ht0.lt_or_eq with h | h
      · grind
      · have := hd0 h.symm
        have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 this
        linarith) (by
      rw [auto hC.off_M]
      have : (d : ℝ) + 1 ≤ ((L : ℕ) : ℝ) := by exact_mod_cast hd
      linarith))
  by_cases_hin
  · grind
  -- the far end is in the right stretch
  obtain_hpf
  rw [hoF] at hin1
  clear_value d'
  subst hpf
  obtain ⟨c, hc, hfc, hVs⟩ := htrack
  -- the partner step: from a partner at the far end, a label, a bound or a gap pair there
  have hstep : ∀ (f' : Set Point) (V' : Set Point), tf = 0 → d' ≠ 0 → f' ∈ J.F₂plus S₂ →
      f' ≠ f → W.SideAttach f' ((g + d') % W.n) 0 → J.whole.model.SideOf ρ f' G →
      V' ∈ J.right.model.regions S₂ →
      ((∃ c' ∈ S₂x J S₂, f' ⊆ c' ∧ J.right.model.SideOf ρ c' V') ∨
        ((J.shared ∈ f' ∨ J.right.top ∈ f') ∧ OffOut J f' ((g + d') % W.n) 0)) →
      J.RLabel S₂ G V' ∨ Bound J.whole.model (J.F₂plus S₂) G (g : ℝ) ((L : ℕ) : ℝ) θ
        (off W.n (g : ℝ) ((((g + d') % W.n : ℕ) : ℝ) + 0)) ∨ GapPair J S₂ G V' := by
    intro f' V' htf0 hd'0 hf' hne hA' hS' hV' hpart
    subst_htf0
    set Pn := W.sidePt ((g + d) % W.n) t with hPndef
    set_Bp
    have hθρ : θ * ρ * θ * ρ = 1 := by
      rcases hθ with rfl | rfl <;> grind <;> norm_num
    have hori' : 0 < θ * ρ * (Pf.1 - Bp.1) := by
      nlinarith [mul_pos hori hori]
    rcases hpart with ⟨c', hc', hfc', hVs'⟩ | ⟨-, hoff⟩
    · -- recursion along the partner
      exact ih _ (lt_of_lt_of_le (by
          refine_ncard_lt_ncard
          · grind
          · obtain_z_5
            obtain_s_4
            simp only [Geometry.lerp_fst] at hz'
            nlinarith) hN) d' 0 f' pb tb V' hV' le_rfl hd' le_rfl zero_lt_one
        (fun _ => hd'0) hf' hA' hB (Ne.symm hBne) hS' hori' ⟨c', hc', hfc', hVs'⟩
    · -- the partner leaves the stretch
      right; left
      have hBout := hoff pb tb hB hBne
      refine chord_bound hM hFs hf' hA' hB (Ne.symm hBne) hρ hG hS' hθ hori' hg0 hgn ?_ ?_
        (by grind)
      all_goals grind
  -- combining a result at the far end
  have hcomb : ∀ V' : Set Point, (V' = V ∨ (J.GapLab S₂ V ∧ J.GapLab S₂ V')) → tf = 0 →
      (J.RLabel S₂ G V' ∨ Bound J.whole.model (J.F₂plus S₂) G g ((L : ℕ)) θ
        (off W.n g ((((g + d') % W.n : ℕ)) + 0)) ∨ GapPair J S₂ G V') →
      J.RLabel S₂ G V ∨ Bound J.whole.model (J.F₂plus S₂) G g ((L : ℕ)) θ
        (off W.n g ((((g + d) % W.n : ℕ)) + t)) ∨ GapPair J S₂ G V := by
    intro V' hVV htf0 h
    subst htf0
    rcases h with hRL | hbd | ⟨hg'⟩
    · rcases hVV with rfl | ⟨hgV, hgV'⟩
      · grind
      · exact Or.inr (Or.inr ⟨hgV, V', hgV', hRL⟩)
    · right; left
      exact hthrough fun p t' hp ht' hnc hfG h0 hL => Or.inl (auto hbd p t')
    grind [GapPair]
  by_cases hsplit : tf = 0 ∧ d' = J.rL1
  · obtain ⟨htf0, hdL⟩ := hsplit
    subst htf0
    subst hdL
    have hd'0 : J.rL1 ≠ 0 := by
      intro h; rw [h] at hin1; grind
    rcases split_step J hP hS₂ hF (by
        by_contra h0
        have := auto hC.hδ
        omega) hf hc hfc hfF hρ hG hV hS hVs with
      hRL | hgp | ⟨hgV, f', hf', hne, hA', hS', hpart⟩
    all_goals grind
  · have hsec' : tf = 0 → d' ≠ 0 ∧ d' ≠ J.rL1 := by
      intro htf
      refine ⟨fun h => ?_, by grind⟩
      subst htf
      rw [h] at hin1
      grind
    rcases local_step2 J hP hS₂ hF hd' hfF.2.1 hfF.2.2.1 hsec' hf hc hfc hfF hρ hG hV hS hVs
      with hRL | ⟨htf0⟩
    all_goals grind

/-- **The bound from one chord of a tie** without `TopStrict` (as `end_bound`). -/
theorem end_bound2
    (hV : V ∈ J.right.model.regions S₂) (hd : d < J.rL1 + J.rL2) (hd0 : d ≠ 0)
 (hf : f ∈ J.F₂plus S₂)
    (hfA : J.whole.model.W.SideAttach f
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
 (hB : J.whole.model.W.SideAttach f pb tb)
    (hBne : J.whole.model.W.sidePt pb tb ≠ J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)
    (hS : J.whole.model.SideOf ρ f G)
    (hori : 0 < θ * ρ * ((J.whole.model.W.sidePt
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0).1 -
        (J.whole.model.W.sidePt pb tb).1))
    (htr : (∃ c ∈ S₂x J S₂, f ⊆ c ∧ J.right.model.SideOf ρ c V) ∨
      ((J.shared ∈ f ∨ J.right.top ∈ f) ∧
        OffOut J f ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) 0)) :
    J.RLabel S₂ G V ∨ Bound J.whole.model (J.F₂plus S₂) G
      ((6 + J.whole.tpos J.m₁ : ℕ)) ((J.rL1 + J.rL2 : ℕ)) θ
      (off J.whole.model.W.n ((6 + J.whole.tpos J.m₁ : ℕ))
        ((((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n : ℕ)) + 0)) ∨
      GapPair J S₂ G V := by
  rcases htr with htr | ⟨-, hoff⟩
  · exact auto half_walk2 J hP hS₂ hF hρ hθ hG _ d 0 f pb tb V hV le_rfl hd le_rfl zero_lt_one
      (fun _ => hd0) hf hfA hB (Ne.symm hBne)
  right; left
  have_hC
  have hoF0 := hC.off_M hd le_rfl zero_lt_one
  refine chord_bound hC.hM hC.hF hf hfA hB (Ne.symm hBne) hρ hG hS hθ hori (Nat.cast_nonneg _) (by exact_mod_cast hC.hg) ?_ ?_
    fun _ _ _ _ _ _ _ _ => Or.inr ?_
  · rw [hoF0]
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hd0
    linarith
  · rw [hoF0]
    have_d
    linarith
  · by_contra hc
    push Not at hc
    exact (hoff pb tb hB hBne) ⟨hc.2, hc.1⟩

end

/-- A gap pair of `G` and a label of `G` make the (K3) alternative. -/
theorem gapPair_label (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hS₂f : S₂.Finite)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV' : V' ∈ J.right.model.regions S₂) (hL : J.RLabel S₂ G V')
    (hgp : GapPair J S₂ G V) : V' = V ∨ (J.GapLab S₂ V' ∧ J.GapLab S₂ V) := by
  obtain ⟨hgV, Vg, hgVg, hRLg⟩ := hgp
  right
  refine ⟨?_, hgV⟩
  rcases label_right3 J hP hS₂ hS₂f hG hV' hgVg.2.1 hL hRLg with rfl | ⟨h, -⟩
  all_goals omega

/-- **Lemma (E) without `TopStrict`** (the weakened form of (K3)): let `e ∈ F₂⁺`, contained in
`c ∈ S₂`, be attached at a position of the right stretch (not the base or the split vertex),
`G` on the side `ρ` of `e` and `V` on the side `ρ` of `c`.  Then every label of `G` is `V`, or
it and `V` are gap labels. -/
theorem label_side_gen2 (hP : J.P.Simple)
 (hS₂ : J.right.model.ChordFamily Q S₂)
    (hF : J.whole.model.ChordFamily Q (J.F₂plus S₂)) (hd : d < J.rL1 + J.rL2)
 (ht0 : 0 ≤ t) (ht1 : t < 1) (hsec : t = 0 → d ≠ 0 ∧ d ≠ J.rL1)
 (he : e ∈ J.F₂plus S₂) (hc : c ∈ S₂) (hec : e ⊆ c)
    (heA : J.whole.model.W.SideAttach e
      ((6 + J.whole.tpos J.m₁ + d) % J.whole.model.W.n) t)
 (hρ : ρ = 1 ∨ ρ = -1)
    (hG : G ∈ J.whole.model.regions (J.F₂plus S₂))
    (hV : V ∈ J.right.model.regions S₂) (hV' : V' ∈ J.right.model.regions S₂)
    (hGs : J.whole.model.SideOf ρ e G) (hVs : J.right.model.SideOf ρ c V)
    (hL : J.RLabel S₂ G V') : V' = V ∨ (J.GapLab S₂ V' ∧ J.GapLab S₂ V) := by
  have_hC
  have_hM_2
  have hcx := subset_S₂x J S₂ hc
  rcases local_step2 J hP hS₂ hF hd ht0 ht1 hsec he hcx hec heA hρ hG hV hGs hVs with
    hRL | ⟨rfl, f', hf', hne, hA', hS', hpart⟩
  · exact auto label_right3 J hP hS₂.2.1 hS₂.1
  have hd0 : d ≠ 0 := by grind
  set W := J.whole.model.W with hWdef
  set A := (6 + J.whole.tpos J.m₁ + d) % W.n with hAdef
  obtain_pb
  set Pa := W.sidePt A 0 with hPadef
  set Bp := W.sidePt pb tb with hBpdef
  set Bq := W.sidePt pb' tb' with hBqdef
  have h1 : Bp.1 ≠ Pa.1 := by grind
  have h1' : Bq.1 ≠ Pa.1 := by grind
  have hopp := tie_opposite hM hFs he hf' hne heA hA' hB.2.2.2.1 hB'.2.2.2.1 h1 h1'
  obtain_θ
  have hθρ : θ * ρ * (θ * ρ) = 1 := by
    grind
  have hori' : 0 < -θ * ρ * (Pa.1 - Bq.1) := by
    rw [show -θ * ρ * (Pa.1 - Bq.1) = θ * ρ * (Bq.1 - Pa.1) by ring]
    exact pos_of_mul_pos_right (by
        rw [show (θ * ρ * (Pa.1 - Bp.1)) * (θ * ρ * (Bq.1 - Pa.1)) =
          (θ * ρ * (θ * ρ)) * (-((Bp.1 - Pa.1) * (Bq.1 - Pa.1))) by ring, hθρ, one_mul]
        linarith) hori.le
  have hθ' : -θ = 1 ∨ -θ = -1 := by grind
  rcases auto end_bound2 J hP hS₂ hF hρ hθ hG hV hd hd0 he heA hB hBne hGs hori with hRL | hb1 | hgp
  · exact auto label_right3 J hP hS₂.2.1 hS₂.1
  · rcases end_bound2 J hP hS₂ hF hρ hθ' hG hV hd hd0 hf' hA' hB' hBne' hS' hori' hpart with
      hRL | hb2 | hgp
    · exact auto label_right3 J hP hS₂.2.1 hS₂.1
    · exfalso
      obtain ⟨d'', hd'', t'', ht'', hnc, hfG, -⟩ := hL
      have ho := hC.off_M hd'' ht''.1.le ht''.2
      have hpos : 0 < off W.n ((6 + J.whole.tpos J.m₁ : ℕ))
          ((((6 + J.whole.tpos J.m₁ + d'') % W.n : ℕ)) + t'') := by
        grind
      have hlt : off W.n ((6 + J.whole.tpos J.m₁ : ℕ))
          ((((6 + J.whole.tpos J.m₁ + d'') % W.n : ℕ)) + t'') <
            ((J.rL1 + J.rL2 : ℕ)) := by
        rw [ho]; have : d'' + 1 ≤ ((J.rL1 + J.rL2 : ℕ) : ℝ) := by exact_mod_cast hd''
        grind
      have x1 := auto hb1 _ t'' (Nat.mod_lt _ hC.n_pos)
      have x2 := auto hb2 _ t'' (Nat.mod_lt _ hC.n_pos)
      linarith
    · exact auto gapPair_label J hP hS₂.2.1 hS₂.1
  · exact auto gapPair_label J hP hS₂.2.1 hS₂.1
