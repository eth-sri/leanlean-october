module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseDropWt

/-!
# WP-M (X, part 1): arc transfer between two models

The weight bounds of the extraction (X2) and of the transition (T3) compare an interval of the
walk of one model (`M₂`, the interior model) with an interval of the walk of another (`M₁`, a
chain model), along a stretch where the two walks run over the same points with the same left
sides.

`ArcCorr` packages the correspondence: a strictly increasing key map `κ` from an unwrapped key
range `[lo, hi]` of `M₂` onto a key range of `M₁` such that
* vertex keys correspond to vertex keys;
* a cut of `F₁` at `κ x` is a cut of `F₂` at `x` (so the image of a cut-free interval is
  cut-free);
* facing `V` at `x` gives facing `U` at `κ x`;
* the walk edges of `M₁` in the image are counted.

**Main result** (`arcWt_le`): a cut-free interval of `M₂` inside the range facing `V` has at most
the weight of the region `U` of `F₁`.  All interior walk edges met by it map injectively to
counted edges of one arc of `U`.
-/

namespace Chazelle.Core.ArcT

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideInArc)
open BoxT (edgesIn arcWt_eq' edgesIn_finite arcWt_le_weight)

variable {x n x' a b l r y₀ c d aa bb : ℝ}

/-- Wrap an unwrapped key of `[0, 2n)` into `[0, n)`. -/
noncomputable def wrapK (n x : ℝ) : ℝ := if x < n then x else x - n

/-- The key is not a vertex key. -/
def NonVtx (x : ℝ) : Prop := ∀ k : ℕ, x ≠ k

/-- **A key correspondence** between the unwrapped key range `[lo, hi]` of `M₂` and a key range of
`M₁`. -/
structure ArcCorr (M₁ M₂ : Model) (F₁ F₂ : Set (Set Point)) (U V : Set Point) (lo hi : ℝ)
    (κ : ℝ → ℝ) : Prop where
  lo_nonneg : 0 ≤ lo
  lo_lt : lo < M₂.W.n
  hi_le : hi ≤ lo + M₂.W.n
  mono : StrictMonoOn κ (Icc lo hi)
  range : ∀ x ∈ Icc lo hi, 0 ≤ κ x ∧ κ x < M₁.W.n
  onto : ∀ y, κ lo ≤ y → y ≤ κ hi → ∃ x ∈ Icc lo hi, κ x = y
  vtx : ∀ x ∈ Ioo lo hi, NonVtx x → NonVtx (κ x)
  vtx' : ∀ x ∈ Ioo lo hi, ¬ NonVtx x → ¬ NonVtx (κ x)
  cut : ∀ x ∈ Ioo lo hi, M₁.IsCut F₁ (κ x) → M₂.IsCut F₂ (wrapK M₂.W.n x)
  faces : ∀ x ∈ Ioo lo hi, NonVtx x →
    M₂.Faces ⌊wrapK M₂.W.n x⌋₊ (wrapK M₂.W.n x - ⌊wrapK M₂.W.n x⌋₊) V →
      M₁.Faces ⌊κ x⌋₊ (κ x - ⌊κ x⌋₊) U
  counted : ∀ x ∈ Ioo lo hi, NonVtx x → M₁.counted ⌊κ x⌋₊

/-! ## Floors -/

theorem floor_lt_of_nonVtx (h0 : 0 ≤ x) (hx : NonVtx x) :
    (⌊x⌋₊) < x ∧ x < ⌊x⌋₊ + 1 := by
  refine ⟨lt_of_le_of_ne (Nat.floor_le h0) fun e => hx _ e.symm, Nat.lt_floor_add_one x⟩

theorem wrapK_nonneg (hx : 0 ≤ x) (_hx' : x < 2 * n) : 0 ≤ wrapK n x := by
  grind [wrapK]

theorem wrapK_lt (_hn : 0 < n) (_hx : 0 ≤ x) (hx' : x < 2 * n) : wrapK n x < n := by
  grind [wrapK]

theorem nonVtx_wrapK {n : ℕ} (hx : NonVtx x) : NonVtx (wrapK n x) := by
  intro k e
  unfold wrapK at e
  split_ifs at e
  · exact hx k e
  · exact auto hx (k + n)

theorem nonVtx_of_wrapK {n : ℕ} (hx : NonVtx (wrapK n x)) : NonVtx x := by
  intro k e
  unfold wrapK at hx
  split_ifs at hx with h
  · exact hx k e
  · exact hx (k - n) (by rw [e]; push_cast [show n ≤ k by
                                     have : (n : ℝ) ≤ k := by grind
                                     exact_mod_cast this]; ring)

namespace ArcCorr

variable {M₁ M₂ : Model} {F₁ F₂ : Set (Set Point)} {U V : Set Point} {lo hi : ℝ} {κ : ℝ → ℝ}
variable (h : ArcCorr M₁ M₂ F₁ F₂ U V lo hi κ)
include h

/-- Keys in one walk edge of `M₁` come from keys in one walk edge of `M₂`. -/
theorem floor_eq (hx : x ∈ Ioo lo hi) (hx' : x' ∈ Ioo lo hi) (hv : NonVtx x)
    (hv' : NonVtx x') (he : ⌊κ x⌋₊ = ⌊κ x'⌋₊) : ⌊x⌋₊ = ⌊x'⌋₊ := by
  have h0 : ∀ z ∈ Ioo lo hi, 0 ≤ z := fun z hz => le_trans h.lo_nonneg hz.1.le
  -- the general statement for `x ≤ x'`
  have key : ∀ z z', z ∈ Ioo lo hi → z' ∈ Ioo lo hi → NonVtx z → NonVtx z' → z ≤ z' →
      ⌊κ z⌋₊ = ⌊κ z'⌋₊ → ⌊z⌋₊ = ⌊z'⌋₊ := by
    intro z z' hz hz' hvz hvz' hle hf
    by_contra hne
    set k := ⌊z⌋₊ + 1
    have hz1 := floor_lt_of_nonVtx (h0 z hz) hvz
    have hz2 := floor_lt_of_nonVtx (h0 z' hz') hvz'
    have hk2 : k < z' := by
      have : (k : ℝ) ≤ ⌊z'⌋₊ := by exact_mod_cast (lt_of_le_of_ne (Nat.floor_le_floor hle) hne)
      grind
    have hkk := h.vtx' _ (by grind) fun hn => hn k rfl
    simp only [NonVtx, not_forall, not_not] at hkk
    obtain ⟨K, hK⟩ := hkk
    have hIcc : ∀ w ∈ Ioo lo hi, w ∈ Icc lo hi := by grind
    have m1 : κ z < κ k := auto h.mono (hIcc z hz) (auto hIcc)
    have m2 : κ k < κ z' := h.mono (auto hIcc) (hIcc z' hz') hk2
    have f1 : (⌊κ z⌋₊ : ℝ) + 1 ≤ K := by
      have : ⌊κ z⌋₊ < K := by
        rw [Nat.floor_lt ((h.range z (hIcc z hz)).1)]; grind
      exact_mod_cast this
    have f2 : (K : ℝ) ≤ ⌊κ z'⌋₊ := by
      exact_mod_cast (auto Nat.le_floor)
    grind
  grind

/-- A cut-free interval inside the range has a cut-free image. -/
theorem image_free (hlo : lo ≤ a) (hab : a < b) (hhi : b ≤ hi)
    (hfree : ∀ x ∈ Ioo a b, ¬ M₂.IsCut F₂ (wrapK M₂.W.n x)) :
    ∀ y ∈ Ioo (κ a) (κ b), ¬ M₁.IsCut F₁ y := by
  intro y hy hc
  have hlo' : κ lo ≤ κ a := auto h.mono.monotoneOn _ _ hlo
  have hhi' : κ b ≤ κ hi := auto h.mono.monotoneOn _ _ hhi
  obtain ⟨x, hx, rfl⟩ := auto h.onto y
  have hxa : a < x := by
    by_contra hxa; push Not at hxa
    have := auto h.mono.monotoneOn hx _ hxa
    grind
  have hxb : x < b := by
    by_contra hxb; push Not at hxb
    have := auto h.mono.monotoneOn _ hx hxb
    grind
  exact auto hfree x _ (auto h.cut x)

end ArcCorr

/-! ## A linear cut-free interval lies in the arc around one of its points -/

theorem linear_sub_arc (hy₀ : sideInArc l r y₀) (hc : c < y₀) (hd : y₀ < d)
    (hl : ¬ (c < l ∧ l < d)) (hr : ¬ (c < r ∧ r < d)) :
    ∀ y, c < y → y < d → sideInArc l r y := by
  grind [sideInArc]

/-! ## The arc transfer -/

variable {M₁ M₂ : Model} {F₁ F₂ : Set (Set Point)} {U V : Set Point} {lo hi : ℝ} {κ : ℝ → ℝ}

/-- **Arc transfer**: a cut-free interval `(a, b)` of `M₂` inside the range of a correspondence,
facing `V`, weighs at most the region `U` of `F₁`. -/
theorem arcWt_le (hM₁ : WalkAx M₁) (hF₁ : F₁ ⊆ M₁.Adm) (hfin₁ : F₁.Finite)
    (hU : U ∈ M₁.regions F₁) (h : ArcCorr M₁ M₂ F₁ F₂ U V lo hi κ)
 (hlo : lo ≤ aa) (hab : aa < bb) (hhi : bb ≤ hi)
    (hin : ∀ x : ℝ, 0 ≤ x → x < M₂.W.n → sideInArc a b x →
      ∃ xx ∈ Ioo aa bb, wrapK M₂.W.n xx = x)
    (hout : ∀ xx ∈ Ioo aa bb, sideInArc a b (wrapK M₂.W.n xx))
    (hfree : ∀ x, sideInArc a b x → ¬ M₂.IsCut F₂ x)
    (hfac : ∀ p t, p < M₂.W.n → 0 < t → t < 1 → sideInArc a b (p + t) →
      M₂.Faces p t V) :
    M₂.arcWt a b ≤ M₁.weight F₁ U := by
  set n₂ := M₂.W.n
  have hn₂ : (0 : ℝ) < n₂ := lt_of_le_of_lt h.lo_nonneg h.lo_lt
  have hIcc : ∀ w, w ∈ Ioo aa bb → w ∈ Icc lo hi := by grind
  have hIoo : ∀ w, w ∈ Ioo aa bb → w ∈ Ioo lo hi := by grind
  have hx0 : ∀ w, w ∈ Ioo aa bb → 0 ≤ w := fun w hw => auto le_trans h.lo_nonneg
  have hx2 : ∀ w, w ∈ Ioo aa bb → w < 2 * n₂ := fun w hw => by
    have := (hIcc w hw).2; have := h.hi_le; have := h.lo_lt; linarith
  -- the image interval is cut-free
  have hfreeI := h.image_free hlo hab hhi (by grind)
  -- the witness function
  classical
  set g : ℕ → ℝ := fun p =>
    if hp : ∃ xx ∈ Ioo aa bb, NonVtx xx ∧ ⌊wrapK n₂ xx⌋₊ = p then hp.choose else 0 with hg
  have hgspec : ∀ p ∈ edgesIn M₂ a b,
      g p ∈ Ioo aa bb ∧ NonVtx (g p) ∧ ⌊wrapK n₂ (g p)⌋₊ = p := by
    rintro p ⟨hp, -, t, ht0, ht1, hx⟩
    have hxn : 0 ≤ p + t := by positivity
    have hxlt : p + t < n₂ := by
      have : (p : ℝ) + 1 ≤ n₂ := by exact_mod_cast hp
      linarith
    obtain ⟨xx, hxx, hw⟩ := auto hin
    have hvw : NonVtx (wrapK n₂ xx) := by
      rw [hw]; intro k e
      have hk1 : (p : ℝ) < k := by linarith
      have hk2 : k < ((p + 1 : ℕ) : ℝ) := by grind
      have := Nat.cast_lt.1 hk1; have := Nat.cast_lt.1 hk2; omega
    have hex : ∃ xx ∈ Ioo aa bb, NonVtx xx ∧ ⌊wrapK n₂ xx⌋₊ = p := by
      refine ⟨xx, hxx, nonVtx_of_wrapK hvw, ?_⟩
      rw [hw, Nat.floor_eq_iff hxn]
      grind
    grind
  by_cases hE : (edgesIn M₂ a b).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hE
    rw [arcWt_eq', hE, Set.ncard_empty]; omega
  obtain ⟨p₀, hp₀⟩ := hE
  obtain ⟨hx₀, hv₀, -⟩ := hgspec p₀ hp₀
  set y₀ := κ (g p₀)
  have hy₀r := h.range _ (hIcc _ hx₀)
  have hy₀v := h.vtx _ (hIoo _ hx₀) hv₀
  have hy₀c : ¬ M₁.IsCut F₁ y₀ := fun hc =>
    hfree _ (hout _ hx₀) (h.cut _ (hIoo _ hx₀) hc)
  have hIa : aa ∈ Icc lo hi := by grind
  have hIb : bb ∈ Icc lo hi := by grind
  have hya : κ aa < y₀ := h.mono hIa (hIcc _ hx₀) hx₀.1
  have hyb : y₀ < κ bb := h.mono (hIcc _ hx₀) hIb hx₀.2
  -- the arc of `U` around `y₀`
  obtain ⟨l, r, harc, hlr⟩ : ∃ l r, M₁.IsArc F₁ U l r ∧ ∀ y ∈ Ioo (κ aa) (κ bb), sideInArc l r y := by
    have hfac₀ : ∀ y ∈ Ioo (κ aa) (κ bb), NonVtx y → M₁.Faces ⌊y⌋₊ (y - ⌊y⌋₊) U := by
      intro y hy hvy
      obtain ⟨x, hx, rfl⟩ := h.onto y
        (le_trans (auto h.mono.monotoneOn _ hIa hlo) hy.1.le)
        (le_trans hy.2.le (auto h.mono.monotoneOn hIb _ hhi))
      have hxa : aa < x := by
        by_contra hxa; push Not at hxa
        linarith [h.mono.monotoneOn hx hIa hxa, hy.1]
      have hxb : x < bb := by
        by_contra hxb; push Not at hxb
        linarith [h.mono.monotoneOn hIb hx hxb, hy.2]
      have hvx : NonVtx x := by
        grind [ArcCorr.vtx']
      refine h.faces x (by grind) hvx ?_
      have hw0 := wrapK_nonneg (hx0 x ⟨hxa, hxb⟩) (hx2 x ⟨hxa, hxb⟩)
      have hwl := wrapK_lt hn₂ (hx0 x ⟨hxa, hxb⟩) ((by grind))
      have hwv := nonVtx_wrapK (n := n₂) hvx
      have hfl := floor_lt_of_nonVtx hw0 hwv
      apply hfac
      · have : (⌊wrapK n₂ x⌋₊ : ℝ) < n₂ := by grind
        exact_mod_cast this
      all_goals grind
    by_cases hF : F₁.Nonempty
    · have hp := (Nat.floor_le hy₀r.1)
      have hy₀p := floor_lt_of_nonVtx hy₀r.1 hy₀v
      obtain ⟨X, hX, l, r, harcX, hin₀⟩ := auto hM₁.arc_around
      -- `X = U`: both are faced just at `y₀`
      have hXU : X = U := by
        have hpn : ⌊y₀⌋₊ < M₁.W.n := by
          exact_mod_cast (lt_of_le_of_lt hp hy₀r.2)
        have ht0 : 0 < y₀ - ⌊y₀⌋₊ := by grind
        have ht1 : y₀ - ⌊y₀⌋₊ < 1 := by grind
        exact auto WalkAx.faces_unique hX hU (auto harcX.2.2.2.2.2.2)
      subst hXU
      refine ⟨l, r, harcX, ?_⟩
      have hl : ¬ (κ aa < l ∧ l < κ bb) := fun hl =>
        hfreeI l hl (by
          rcases harcX.2.2.2.2.1 with ⟨hl', -⟩ | ⟨hF', -⟩
          · omega
          · exact absurd hF' hF.ne_empty)
      have hr : ¬ (κ aa < r ∧ r < κ bb) := fun hr =>
        hfreeI r hr (by
          rcases harcX.2.2.2.2.1 with ⟨-, hr', -⟩ | ⟨hF', -⟩
          · omega
          · exact absurd hF' hF.ne_empty)
      grind [linear_sub_arc]
    · -- the empty family: the pinned arc
      rw [Set.not_nonempty_iff_eq_empty] at hF
      have hn1 : (0 : ℝ) < M₁.W.n := by grind
      refine ⟨0, 0, ⟨le_rfl, hn1, le_rfl, hn1, by grind,
        fun x _ hc => by obtain ⟨c, hc, -⟩ := hc; grind, ?_⟩, ?_⟩
      · intro p t hp ht0 ht1 _
        obtain ⟨X, hX, hfX⟩ := hM₁.exists_faces_of_not_cut hF₁ hfin₁ hp ⟨ht0, ht1⟩
          fun hc => by obtain ⟨c, hc, -⟩ := hc; grind
        -- a single region
        have hXU : X = U := by
          obtain ⟨x, hx, rfl⟩ := hX
          obtain ⟨u, hu, rfl⟩ := hU
          have hfr : Chazelle.Chain.freeIn M₁.D F₁ = M₁.D := by
            rw [hF]; unfold Chazelle.Chain.freeIn; simp
          have hpre := hM₁.preconn
          rw [hfr] at hx hu ⊢
          rw [connectedComponentIn_eq (hpre.subset_connectedComponentIn hx subset_rfl
            (by omega) |> fun h' => by omega)]
        grind
      grind [sideInArc, ArcCorr.range]
  -- the injection of edges
  rw [arcWt_eq']
  refine le_trans ?_ (arcWt_le_weight harc)
  rw [arcWt_eq']
  refine Set.ncard_le_ncard_of_injOn (fun p => ⌊κ (g p)⌋₊) ?_ ?_ (edgesIn_finite l r)
  · intro p hp
    obtain ⟨hx, hv, -⟩ := hgspec p hp
    have hr := h.range _ (hIcc _ hx)
    have hyv := h.vtx _ (hIoo _ hx) hv
    have hfl := floor_lt_of_nonVtx hr.1 hyv
    refine ⟨?_, h.counted _ (hIoo _ hx) hv, κ (g p) - ⌊κ (g p)⌋₊, by grind,
      by grind, ?_⟩
    · have : (⌊κ (g p)⌋₊ : ℝ) < M₁.W.n := by grind
      exact_mod_cast this
    · rw [add_sub_cancel]
      exact hlr _ ⟨h.mono hIa (hIcc _ hx) hx.1, h.mono (hIcc _ hx) hIb hx.2⟩
  · intro p hp q hq e
    obtain ⟨hx, hv, hpe⟩ := hgspec p hp
    obtain ⟨hy, hw, hqe⟩ := hgspec q hq
    have hfl := auto h.floor_eq (hIoo _ hx) (hIoo _ hy)
    rw [← hpe, ← hqe]
    -- equal floors give equal wrapped floors
    have hx0' := hx0 _ hx; have hy0' := hx0 _ hy
    unfold wrapK
    by_cases h1 : g p < n₂ <;> by_cases h2 : g q < n₂
    · grind
    · exfalso
      have a1 : ⌊g p⌋₊ < n₂ := by
        have := Nat.floor_lt hx0' |>.2 h1; omega
      have a2 : n₂ ≤ ⌊g q⌋₊ := auto Nat.le_floor
      omega
    · exfalso
      have a1 : ⌊g q⌋₊ < n₂ := by
        have := Nat.floor_lt hy0' |>.2 h2; omega
      have a2 : n₂ ≤ ⌊g p⌋₊ := auto Nat.le_floor
      omega
    · simp only [h1, h2, ↓reduceIte]
      have e1 : ⌊g p - n₂⌋₊ = ⌊g p⌋₊ - n₂ := by
        simp
      have e2 : ⌊g q - n₂⌋₊ = ⌊g q⌋₊ - n₂ := by
        simp
      omega
