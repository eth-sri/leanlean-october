module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.FuseMathCut

/-!
# The weight bound of the revised fusion (`FusionWeightSpec`, WP-D math)

The paper proof of `docs/design-merge-v2.md` §2.4, formalised.  Let `J` be a junction with
`J.P` simple and `SharedGeneric J`, let `S₁`, `S₂` be γ-semigranular admissible families of the
chain models of `C₁ = J.left` and `C₂ = J.right`, and let `S' = J.fusion S₁ S₂ ∪ glueChords J`.

1. **Pieces** (`side_pieces`).  The walk of `C` read from the copy of the shared vertex left
   towards `C₁` agrees with the walk of `C₁` read from the shared vertex, for the whole left tour
   (`WalkEmbed.tourV_left`), up to the boxes: the two boxes sit at the same offset
   (`WalkEmbed.left_box_eq`, case Sh), outside the stretch (case N), or only the box of `C₁` is
   inside (case G) — then the stretch is split at the copy of the top of `C₁`, which is a cut of
   `S'` (`topglue_cut`).  Each piece carries the stretch bound `γ` (`WalkEmbed.arcWt_le_of_stretch`
   with `cut_transfer`).  The same holds on the right.
2. **Covering** (`cover`): every key inside a counted walk edge of `C` lies in a piece.
3. **Assembly** (`arc_bound`): an arc of `S'` avoiding the inner copy of the shared vertex avoids
   every end key of a piece (copies of the shared vertex are cuts, `vkey_cut_or_inner`), so it
   meets at most `γ` counted edges (`WalkEmbed.arcWt_le_of_pieces`); an arc through the inner copy
   `k` is split at `k` (`Model.arcWt_le_split_vertex`), the cap chord bounds one part by one edge
   (`inner_cap_cut`), and the other part avoids all end keys (`inner_unique`).
-/

namespace Chazelle.Core

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideLeft)
open WalkEmbed

namespace FuseMath

variable {C' : Chain} {Q : Polygon} {Si S' S₁ S₂ : Set (Set Point)}
  {γ g₀ g₀' L₀ n g s p J₀ J₀' ℓ kt τ i m₁ m₂ τ₂ : ℕ} {t a b : ℝ}

variable (J : Merge.Junction)

/-- The end keys of the pieces: walk vertices of `C` at the shared vertex, and cut keys at walk
vertices. -/
def bdryK (S' : Set (Set Point)) : Set ℝ :=
  {x | ∃ k, k < J.whole.model.W.n ∧ x = k ∧
    (J.whole.model.W.vtx k = J.sharedV ∨ J.whole.model.IsCut S' k)}

theorem radius_of_P (h : C'.P = J.P) : C'.radius = J.whole.radius := by
  grind [Merge.Junction.whole, Chain.radius]

/-- **The stretch bound along an agreement with a side walk.** -/
theorem agree_bound (hP : J.P.Simple) (hC'P : C'.P = J.P)
 (hSi : C'.model.ChordFamily Q Si)
    (hsg : C'.model.Semigranular Si γ)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared → ∃ e ∈ S', Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ S', Merge.rend c ∈ e ∧ e ⊆ c))
    (hshared : J.sharedChords ⊆ S')
 (hg₀ : g₀ < J.whole.model.W.n) (hg₀' : g₀' < C'.model.W.n)
    (hLn : L₀ ≤ J.whole.model.W.n) (hLn' : L₀ ≤ C'.model.W.n)
    (hA : Agree J.whole.model.W C'.model.W g₀ g₀' L₀) (a b : ℝ)
    (hstr : ∀ x : ℝ, 0 ≤ x → x < J.whole.model.W.n → sideInArc a b x →
      0 < off J.whole.model.W.n g₀ x ∧ off J.whole.model.W.n g₀ x < L₀)
    (hfree : ∀ x, sideInArc a b x → ¬ J.whole.model.IsCut S' x) :
    J.whole.model.arcWt a b ≤ γ := by
  have hR := radius_of_P J hC'P
  refine arcWt_le_of_stretch (auto Or.inl) hSi hsg hg₀ hg₀' hLn hLn' ?_ ?_ hstr hfree
  · intro d hd hc
    rw_counted_iff_box
    grind
  · intro d hd t ht ht1 hdt hc
    exact auto cut_transfer J hP (hC'P ▸ hP) hSi.2.1

/-- The offset from a later base of the stretch. -/
theorem off_shift (hg : g < n) (hp : p < n) (hs : s ≤ dOf n g p)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    off n (((g + s) % n : ℕ)) (p + t) = ((dOf n g p - s : ℕ)) + t := by
  have hn : 0 < n := by omega
  have hD := dOf_lt hn g p
  have := off_key (g := (g + s) % n) (Nat.mod_lt _ hn) (show dOf n g p - s < n by omega) ht ht1
  rwa [show ((g + s) % n + (dOf n g p - s)) % n = p by
      rw [Nat.mod_add_mod, show g + s + (dOf n g p - s) = g + dOf n g p by omega, add_dOf hg hp]] at this

/-- **The pieces of one side.**  Every key inside a walk edge of `C` strictly inside the stretch
of one side (read from the copy of the shared vertex left towards that side, of length `ℓ`, or
`ℓ + 7` when the box of `C` is inside it) lies strictly inside a piece. -/
theorem side_pieces (hP : J.P.Simple) (S₁ S₂ : Set (Set Point)) (hC'P : C'.P = J.P)
 (hT : ∀ e, e ≤ ℓ → J.whole.tourV J₀ e = C'.tourV J₀' e)
    (hv0 : J.whole.tourV J₀ 0 = J.sharedV) (hvℓ : J.whole.tourV J₀ ℓ = J.sharedV)
    (hℓ' : ℓ ≤ 2 * C'.m) (hℓ : ℓ < 2 * J.whole.m)
    (hbox : 2 * J.whole.m - J.whole.tpos J₀ < ℓ →
      2 * C'.m - C'.tpos J₀' = 2 * J.whole.m - J.whole.tpos J₀)
 (hkt : kt ∈ topIdxs J) (hktm : kt ≤ J.whole.m) (hvert : J.whole.vertex kt = C'.top)
 (hSi : C'.model.ChordFamily Q Si)
    (hsg : C'.model.Semigranular Si γ)
    (hend : ∀ c ∈ Si, (Merge.lend c ≠ J.shared →
        ∃ e ∈ J.fusion S₁ S₂ ∪ J.glueChords, Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ J.fusion S₁ S₂ ∪ J.glueChords, Merge.rend c ∈ e ∧ e ⊆ c))
 (hp : p < J.whole.model.W.n) (ht : 0 < t) (ht1 : t < 1)
    (hin : dOf J.whole.model.W.n (6 + J.whole.tpos J₀) p <
      (if 2 * J.whole.m - J.whole.tpos J₀ < ℓ then ℓ + 7 else ℓ)) :
    ∃ g L, PieceOK J.whole.model (J.fusion S₁ S₂ ∪ J.glueChords)
      (bdryK J (J.fusion S₁ S₂ ∪ J.glueChords)) γ g L ∧
      0 < off J.whole.model.W.n g (p + t) ∧ off J.whole.model.W.n g (p + t) < L := by
  set_C_2
  set W' := C'.model.W with hW'
  set S' := J.fusion S₁ S₂ ∪ J.glueChords with hS'
  have hn := cm_n C
  have hn' := cm_n C'
  have hshared : J.sharedChords ⊆ S' := fun c hc => Or.inl (Or.inr hc)
  set τ := C.tpos J₀ with hτ
  set τ' := C'.tpos J₀' with hτ'
  have hτlt := tpos_lt C J₀
  have hτ'lt := tpos_lt C' J₀'
  set g := 6 + τ with hg_def
  set g' := 6 + τ' with hg'_def
  have_hg
  -- keys at the shared vertex are end keys
  have hK_v : ∀ k : ℕ, k < W.n → W.vtx k = J.sharedV → (k : ℝ) ∈ bdryK J S' :=
    fun k hk hv => ⟨k, hk, rfl, Or.inl hv⟩
  have hK_c : ∀ k : ℕ, k < W.n → C.model.IsCut S' k → (k : ℝ) ∈ bdryK J S' :=
    fun k hk hc => ⟨k, hk, rfl, Or.inr hc⟩
  have hstart : (g : ℝ) ∈ bdryK J S' := by
    refine hK_v g hg ?_
    have := auto walk_tour C J₀ 0
    rw [add_zero, Nat.mod_eq_of_lt hg] at this
    grind
  have hoffp := off_key' hg hp ht.le ht1
  by_cases hsl : s < ℓ
  · -- case Sh: the boxes at the same offset
    rw [ite_eq_left hsl] at hin
    have hss : s = s' := by omega
    refine ⟨g, ℓ + 7, ⟨hg, by omega, hstart, ?_, ?_⟩, ?_, ?_⟩
    · refine hK_v _ (auto Nat.mod_lt) ?_
      have := auto walk_after C J₀ (ℓ - s)
      grind
    · exact agree_bound J hP hC'P hSi hsg hend hshared hg hg' (by grind) (by omega) (agree_Sh hT (radius_of_P J hC'P).symm hℓ.le hℓ' hss hsl)
    · grind
    · rw [hoffp]
      have : (dOf W.n g p : ℝ) + 1 ≤ ℓ + 7 := by exact_mod_cast hin
      grind
  rw [ite_eq_right hsl] at hin
  push Not at hsl
  -- the end key of the stretch
  have hend_key : (((g + ℓ) % W.n : ℕ) : ℝ) ∈ bdryK J S' := by
    refine hK_v _ (auto Nat.mod_lt) ?_
    have := auto walk_tour C J₀ ℓ
    grind
  by_cases hsl' : ℓ ≤ s'
  · -- case N: no box inside the stretch
    refine ⟨g, ℓ, ⟨hg, by omega, hstart, hend_key, ?_⟩, ?_, ?_⟩
    · exact agree_bound J hP hC'P hSi hsg hend hshared hg hg' (by grind) (by omega) (agree_N hT hsl hsl')
    · grind
    · rw [hoffp]
      have : (dOf W.n g p : ℝ) + 1 ≤ ℓ := by exact_mod_cast hin
      linarith
  -- case G: only the box of the side chain is inside the stretch
  push Not at hsl'
  have hA1 := agree_G1 hT hsl hsl'
  have hA2 := agree_G2 hT hℓ' hsl hsl'
  have hs'1 : 1 ≤ s' := by omega
  set k₀ := (g + s') % W.n with hk₀
  have hk₀n : k₀ < W.n := auto Nat.mod_lt
  -- the corner at the split key is the slit corner of the side chain
  have hprev : W.sidePrev k₀ 0 = C'.sideTour C'.sideBeta (2 * C'.m - 1) := by
    unfold Polygon.sidePrev
    rwd [ite_eq_left rfl, hk₀, mod_pred_mod, auto hA1 (s' - 1),
      show g' + (s' - 1) = (2 * C'.m - 1) + 6 by omega, Nat.mod_eq_of_lt]
    exact auto C'.sideWalk_vtx_tour
  have hnext : W.sideNext k₀ = C'.sideTour C'.sideBeta 1 := by
    unfold Polygon.sideNext
    rwd [hk₀, hA2, show (g' + s' + 7) % W'.n = 6 by
        rwd [hn', show g' + s' + 7 = 6 + (2 * C'.m + 7) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt],
      auto Nat.mod_eq_of_lt]
    exact auto C'.sideWalk_vtx_tour
  by_cases hD : dOf W.n g p < s'
  · refine ⟨g, s', ⟨hg, by omega, hstart, hK_c _ hk₀n (topglue_cut J hP S₁ S₂ (hC'P ▸ hP) hkt hktm hvert hk₀n hprev (by
            rw [hA1 s' le_rfl]
            exact auto walk_box C' J₀' 0) hnext), ?_⟩, ?_, ?_⟩
    · exact agree_bound J hP hC'P hSi hsg hend hshared hg hg' (by grind) (by omega) hA1
    · grind
    · rw [hoffp]
      have : (dOf W.n g p : ℝ) + 1 ≤ s' := by exact_mod_cast hD
      linarith
  · push Not at hD
    refine ⟨k₀, ℓ - s', ⟨hk₀n, by omega, hK_c _ hk₀n (topglue_cut J hP S₁ S₂ (hC'P ▸ hP) hkt hktm hvert hk₀n hprev (by
            rw [hA1 s' le_rfl]
            exact auto walk_box C' J₀' 0) hnext), ?_, ?_⟩, ?_, ?_⟩
    · rw [hk₀, Nat.mod_add_mod, show g + s' + (ℓ - s') = g + ℓ by omega]; omega
    · exact agree_bound J hP hC'P hSi hsg hend hshared hk₀n (auto Nat.mod_lt) (by grind) (by omega) hA2
    · rw [hk₀, off_shift hg hp hD ht.le ht1]; positivity
    · rw [hk₀, off_shift hg hp hD ht.le ht1]
      have : ((dOf W.n g p - s' : ℕ)) + 1 ≤ ((ℓ - s' : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith

/-! ## Covering the walk of `C` by the two sides -/

theorem dOf_six (hτ : τ + 7 ≤ n) (hi : i + 7 ≤ n) :
    dOf n (6 + τ) (6 + i) = if τ ≤ i then i - τ else i + n - τ := by
  unfold dOf
  split_ifs with h
  · rwd [show 6 + i + n - (6 + τ) = (i - τ) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt]
  · rwd [show 6 + i + n - (6 + τ) = i + n - τ by omega,
      Nat.mod_eq_of_lt]

/-- The arithmetic of the covering: every tour edge lies in the left or the right stretch. -/
theorem cover_arith (h1 : 1 ≤ m₁) (h2 : 1 ≤ m₂) (hτ : τ < 2 * (m₁ + m₂))
    (hτ₂ : τ₂ = (τ + 2 * m₁) % (2 * (m₁ + m₂))) (hi : i < 2 * (m₁ + m₂)) :
    dOf (2 * (m₁ + m₂) + 7) (6 + τ) (6 + i) <
        (if 2 * (m₁ + m₂) - τ < 2 * m₁ then 2 * m₁ + 7 else 2 * m₁) ∨
      dOf (2 * (m₁ + m₂) + 7) (6 + τ₂) (6 + i) <
        (if 2 * (m₁ + m₂) - τ₂ < 2 * m₂ then 2 * m₂ + 7 else 2 * m₂) := by
  have hτ₂' : τ₂ = τ + 2 * m₁ ∨
      (2 * (m₁ + m₂) ≤ τ + 2 * m₁ ∧ τ₂ = τ + 2 * m₁ - 2 * (m₁ + m₂)) := by
    rcases lt_or_ge (τ + 2 * m₁) (2 * (m₁ + m₂)) with h | h
    · left; rw [hτ₂, Nat.mod_eq_of_lt h]
    · right; refine ⟨h, ?_⟩; rwd [hτ₂, Nat.mod_eq_sub_mod h,
        Nat.mod_eq_of_lt]
  have hτ₂lt : τ₂ < 2 * (m₁ + m₂) := by rw [hτ₂]; exact auto Nat.mod_lt
  grind [dOf_six]

theorem tpos_rel : J.whole.tpos J.m₁ =
    (J.whole.tpos (J.m₁ + 2 * J.m₂) + 2 * J.m₁) % (2 * J.whole.m) := by
  have hb := bS_le J.whole
  unfold Chain.tpos
  simp only [Merge.Junction.whole_m] at hb ⊢
  rw [Nat.mod_add_mod, show J.m₁ + 2 * J.m₂ + 2 * (J.m₁ + J.m₂) - bS J.whole + 2 * J.m₁ =
    (J.m₁ + 2 * (J.m₁ + J.m₂) - bS J.whole) + 2 * (J.m₁ + J.m₂) by omega, Nat.add_mod_right]

/-- **Every key inside a counted walk edge of `C` lies inside a piece.** -/
theorem cover (hP : J.P.Simple)
    (hS₁ : J.left.model.ChordFamily Q S₁) (hS₂ : J.right.model.ChordFamily Q S₂)
 (hsg₁ : J.left.model.Semigranular S₁ γ)
    (hsg₂ : J.right.model.Semigranular S₂ γ) :
    ∀ p, p < J.whole.model.W.n → J.whole.model.counted p → ∀ t, 0 < t →
      t < 1 → ∃ g L, PieceOK J.whole.model (J.fusion S₁ S₂ ∪ J.glueChords)
        (bdryK J (J.fusion S₁ S₂ ∪ J.glueChords)) γ g L ∧
        0 < off J.whole.model.W.n g (p + t) ∧ off J.whole.model.W.n g (p + t) < L := by
  intro p hp hc t ht ht1
  have_h1_5
  have_hwm
  obtain_hc1
  have hend : ∀ c ∈ S₁ ∪ S₂, (Merge.lend c ≠ J.shared →
        ∃ e ∈ J.fusion S₁ S₂ ∪ J.glueChords, Merge.lend c ∈ e ∧ e ⊆ c) ∧
      (Merge.rend c ≠ J.shared → ∃ e ∈ J.fusion S₁ S₂ ∪ J.glueChords, Merge.rend c ∈ e ∧ e ⊆ c) := by
    intro c hc
    obtain ⟨hl⟩ := Merge.Junction.end_mem_fusion J hP hS₁.2.1 hS₂.2.1 hc
    grind
  have hτlt := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
  rw_hwm
  · refine side_pieces J hP S₁ S₂ rfl (fun e he => tourV_left J he) ?_ ?_ (by simp) (by omega)
      (left_box_eq J) (by simp [topIdxs])
      (by have := J.left.topIdx_le; grind [Merge.Junction.left])
      rfl hS₁ hsg₁ (fun c hc => hend c (Or.inl hc)) hp ht ht1 ?_
    · rwd [tourV_left, tourV_left_zero]; rfl
    · rw [tourV_left J le_rfl, tourV_left_end]; rfl
    · rwa [cm_n J.whole, hwm]
  · refine side_pieces J hP S₁ S₂ rfl (fun e he => tourV_right J he) ?_ ?_ (by simp) (by omega)
      (right_box_eq J) (by simp [topIdxs])
      (by have := J.right.topIdx_le; grind [Merge.Junction.right])
      (Merge.Junction.whole_vertex_add J _) hS₂ hsg₂ (fun c hc => hend c (Or.inr hc)) hp ht ht1 ?_
    · rwd [tourV_right, tourV_right_zero]; rfl
    · rw [tourV_right J le_rfl, tourV_right_end]; rfl
    · rwa [cm_n J.whole, hwm]

/-! ## The weight bound -/

theorem not_sideInArc_end (a k : ℝ) : ¬ sideInArc a k k := by
  grind [sideInArc]

theorem not_sideInArc_start (k b : ℝ) : ¬ sideInArc k b k := by
  grind [sideInArc]

/-- **Every arc of the revised fusion meets at most `γ + 1` counted edges.** -/
theorem arc_bound (hP : J.P.Simple) (hgen : SharedGeneric J)
    (hS₁ : J.left.model.ChordFamily Q S₁) (hS₂ : J.right.model.ChordFamily Q S₂)
 (hsg₁ : J.left.model.Semigranular S₁ γ)
    (hsg₂ : J.right.model.Semigranular S₂ γ)
    (hfree : ∀ x, sideInArc a b x → ¬ J.whole.model.IsCut (J.fusion S₁ S₂ ∪ J.glueChords) x) :
    J.whole.model.arcWt a b ≤ γ + 1 := by
  set M := J.whole.model with hM
  set S' := J.fusion S₁ S₂ ∪ J.glueChords with hS'
  have hsub : ∀ a' b', (∀ x, sideInArc a' b' x → ¬ M.IsCut S' x) →
      (∀ k : ℕ, k < M.W.n → M.W.vtx k = J.sharedV → sideInArc a' b' k → InnerCopy J k → False) →
      M.arcWt a' b' ≤ γ := by
    intro a' b' hf hi
    refine arcWt_le_of_pieces (cover J hP hS₁ hS₂ hsg₁ hsg₂) ?_ hf
    rintro x ⟨k, hk, rfl, hv | hc⟩ hx
    · rcases vkey_cut_or_inner J hP hgen S₁ S₂ hk hv with hc | hin
      all_goals grind
    grind
  by_cases hin : ∃ k : ℕ, k < M.W.n ∧ M.W.vtx k = J.sharedV ∧ sideInArc a b k ∧ InnerCopy J k
  · obtain ⟨k, hk, hv, hkab, hinner⟩ := hin
    obtain ⟨q, hq, hqk⟩ := auto inner_cap_cut J hP hgen S₁ S₂
    have hk6 := (auto vkey_nbrs J).1
    have hsplit := M.arcWt_le_split_vertex hkab
    have honly : ∀ k' : ℕ, k' < M.W.n → M.W.vtx k' = J.sharedV → InnerCopy J k' → k' = k :=
      fun k' hk' hv' hi' => auto inner_unique J
    rcases hqk with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
    · have hA := hsub a k
        (fun x hx => hfree x (sideInArc_sub_left hkab hx))
        (by grind [not_sideInArc_end])
      have hB : M.arcWt k b ≤ 1 := (M.arcWt_mono fun x hx =>
          auto sideInArc_before_cut).trans
        (arcWt_le_one_of_within M hq1 le_rfl hq2.le)
      omega
    · have hA : M.arcWt a k ≤ 1 := (M.arcWt_mono fun x hx =>
          auto sideInArc_after_cut).trans
        (arcWt_le_one_of_within M (k := k - 1) hq2
          (by rwd [Nat.cast_sub]; grind)
          (by rwd [Nat.cast_sub]; grind))
      have hB := hsub k b
        (fun x hx => hfree x (sideInArc_sub_right hkab hx))
        (by grind [not_sideInArc_start])
      omega
  grind

/-- **WP-D (math): the weight bound of the revised fusion** (`FusionWeightSpec`): the fusion of
two γ-semigranular submaps plus the glue chords is `(γ + 1)`-semigranular. -/
theorem fusionWeightSpec : FusionWeightSpec := by
  intro J Q S₁ S₂ γ hP hgen hS₁ hS₂ hsg₁ hsg₂ U hU
  unfold fuseLoss Model.weight
  rcases ((fun ab : ℝ × ℝ => J.whole.model.arcWt ab.1 ab.2) ''
      {ab | J.whole.model.IsArc (J.fusion S₁ S₂ ∪ J.glueChords) U ab.1 ab.2}).eq_empty_or_nonempty
    with h | h
  · rw [h, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le h ?_
    rintro _ ⟨ab, hab, rfl⟩
    exact arc_bound J hP hgen hS₁ hS₂ hsg₁ hsg₂ hab.2.2.2.2.2.1
