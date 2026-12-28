module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseHostData
public import Chazelle.Core.DownPhaseArcT

/-!
# WP-M (X, part 6): the host keys of an arc

For an arc `(l, r)` of a region `U` (nonempty family), the host keys from `l` to `r` in cyclic
order are `hk (i_l + j)` (indices mod `N`) for `j = 0, …, d`.  Unwrapped (`ukey`), they are the
breakpoints of the arc: strictly increasing, the inner ones are walk vertex keys, and every walk
vertex key in the arc is one of them (`arc_keys`).  The gaps along the arc are arc gaps
(`arc_gap`).
-/

namespace Chazelle.Core.DownHost

@[expose] public section

open Set
open Chazelle.Chain (sideInArc)
open ArcT (wrapK)

variable {n l a b y x r : ℝ} {i₀ j j' p i_l d : ℕ}

variable {M : Model} {F : Set (Set Point)} {U : Set Point}

/-- **Unwrapping** relative to `l`: keys from `l` on stay, keys before `l` move up by `n`. -/
noncomputable def unwrapK (n l x : ℝ) : ℝ := if l ≤ x then x else x + n

/-- **Cyclic betweenness in unwrapped form.** -/
theorem cyc_unwrap (hl : 0 ≤ l ∧ l < n) (ha : 0 ≤ a ∧ a < n)
    (hb : 0 ≤ b ∧ b < n) (hy : 0 ≤ y ∧ y < n) (hab : unwrapK n l a < unwrapK n l b) :
    sideInArc a b y ↔ unwrapK n l a < unwrapK n l y ∧ unwrapK n l y < unwrapK n l b := by
  grind [sideInArc, unwrapK]

theorem unwrapK_self : unwrapK n l l = l := by grind [unwrapK]

theorem unwrapK_bounds (hl : 0 ≤ l ∧ l < n) (hx : 0 ≤ x ∧ x < n) :
    l ≤ unwrapK n l x ∧ unwrapK n l x < l + n := by
  grind [unwrapK]

theorem wrapK_unwrapK (hx : 0 ≤ x ∧ x < n) : wrapK n (unwrapK n l x) = x := by
  grind [unwrapK, wrapK]

/-- The unwrapped key of the host key `j` steps after `i₀`. -/
noncomputable def ukey (M : Model) (F : Set (Set Point)) (U : Set Point) (i₀ j : ℕ) : ℝ :=
  if i₀ + j < nk M F U then hk M F U (i₀ + j) else hk M F U (i₀ + j - nk M F U) + M.W.n

set_option hygiene false

local macro "have_hb_3" : tactic => `(tactic| (
    have hb : ∀ i, i < nk M F U → 0 ≤ hk M F U i ∧ hk M F U i < M.W.n := fun i hi =>
      hostKeys_bounds (auto hk_mem)))

local macro "have_hb_4" : tactic => `(tactic| (
    have hb : ∀ i, i < N → 0 ≤ hk M F U i ∧ hk M F U i < n := fun i hi =>
      hostKeys_bounds (auto hk_mem)))

section

variable (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
include hM hF hfin

section
variable (hi₀ : i₀ < nk M F U)
include hi₀

theorem ukey_mono (hjj : j < j') (hj' : j' < nk M F U) :
    ukey M F U i₀ j < ukey M F U i₀ j' := by
  have_hb_3
  unfold ukey
  split_ifs with h1 h2 h2
  · exact auto hk_strictMono
  · grind
  · omega
  · have := auto hk_strictMono (U := U) hM hF hfin (i := i₀ + j - nk M F U)
      (j := i₀ + j' - nk M F U)
    linarith

theorem wrapK_ukey (hj : j < nk M F U) :
    wrapK M.W.n (ukey M F U i₀ j) = hk M F U ((i₀ + j) % nk M F U) := by
  have_hb_3
  unfold ukey wrapK
  split_ifs with h1 h2 h2
  · rw [Nat.mod_eq_of_lt h1]
  · grind
  · grind
  · rw [add_sub_cancel_right, show (i₀ + j) % nk M F U = i₀ + j - nk M F U by
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]]

/-- `ukey` is the unwrapped key relative to `hk i₀`. -/
theorem ukey_eq_unwrap (hj : j < nk M F U) :
    ukey M F U i₀ j = unwrapK M.W.n (hk M F U i₀) (hk M F U ((i₀ + j) % nk M F U)) := by
  unfold ukey unwrapK
  split_ifs with h1 h2 h2
  · rw [Nat.mod_eq_of_lt h1]
  · exfalso; rw [Nat.mod_eq_of_lt h1] at h2
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · grind
    · exact h2 (hk_strictMono hM hF hfin (by omega) h1).le
  · exfalso
    rw [show (i₀ + j) % nk M F U = i₀ + j - nk M F U by
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]] at h2
    exact not_le.2 (auto hk_strictMono) h2
  · rw [show (i₀ + j) % nk M F U = i₀ + j - nk M F U by
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]]

omit hM hF hfin in
theorem ukey_zero : ukey M F U i₀ 0 = hk M F U i₀ := by
  grind [ukey]

end

end

/-- Steps from `a` to `b` modulo `N`. -/
theorem add_steps_mod {N a b : ℕ} (ha : a < N) (hb : b < N) : (a + (b + N - a) % N) % N = b := by
  rcases Nat.lt_or_ge b a with h | h
  · rw [show (b + N - a) % N = b + N - a from auto Nat.mod_eq_of_lt, show a + (b + N - a) = b + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [show (b + N - a) % N = b - a by
        rwd [show b + N - a = (b - a) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt], show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]

/-! ## The keys of an arc -/

/-- **The data of an arc**: its first host key index `i_l` and its number `d` of gaps. -/
structure ArcData (M : Model) (F : Set (Set Point)) (U : Set Point) (l r : ℝ) (i_l d : ℕ) :
    Prop where
  hil : i_l < nk M F U
  hd0 : 0 < d
  hdN : d < nk M F U
  hl : hk M F U i_l = l
  hr : hk M F U ((i_l + d) % nk M F U) = r
  hud : ukey M F U i_l d = unwrapK M.W.n l r
  inner : ∀ j, 0 < j → j < d → (∃ k : ℕ, hk M F U ((i_l + j) % nk M F U) = k) ∧
    sideInArc l r (hk M F U ((i_l + j) % nk M F U))
  vtx : ∀ x : ℝ, 0 ≤ x → x < M.W.n → sideInArc l r x → (∃ k : ℕ, x = k) →
    ∃ j, 0 < j ∧ j < d ∧ hk M F U ((i_l + j) % nk M F U) = x
  gaps : ∀ j, j < d → ∀ y : ℝ, 0 ≤ y → y < M.W.n →
    sideInArc (hk M F U ((i_l + j) % nk M F U)) (hk M F U ((i_l + (j + 1)) % nk M F U)) y →
    sideInArc l r y

/-- **The host keys of an arc.**  For an arc `(l, r)` of `U`, with `l = hk i_l` and `d` steps to
`r`: the unwrapped keys `ukey i_l j` (`j ≤ d`) run from `l` to the unwrapped `r`, the inner ones
are walk vertex keys inside the arc, every walk vertex key of the arc is one of them, and the
gaps between them are arc gaps. -/
theorem arc_keys (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite) (hne : F.Nonempty)
    (hU : U ∈ M.regions F) (harc : M.IsArc F U l r) :
    ∃ i_l d, ArcData M F U l r i_l d := by
  set N := nk M F U with hN
  set n := (M.W.n : ℝ)
  obtain ⟨hcl⟩ := WalkAx.arc_cuts hne harc
  obtain ⟨i_l, hil, hl⟩ := exists_hk hM hF hfin (by
      obtain ⟨c, ⟨hc, ht⟩, p, t, hA, h⟩ := auto hM.exists_exit_at_start
      exact Or.inl ⟨c, hc, ht, p, t, hA, h⟩)
  obtain ⟨i_r, hir, hr⟩ := exists_hk hM hF hfin (by
      obtain ⟨c, ⟨hc, ht⟩, p, t, hA, h⟩ := auto hM.exists_exit_at_end
      exact Or.inl ⟨c, hc, ht, p, t, hA, h⟩)
  have hN2 : 2 ≤ N := by grind
  set d := (i_r + N - i_l) % N with hd
  have hdN : d < N := auto Nat.mod_lt
  have hid : (i_l + d) % N = i_r := add_steps_mod hil hir
  have_hb_4
  have hlb : 0 ≤ l ∧ l < n := by grind
  have huk : ∀ j, j < N → ukey M F U i_l j = unwrapK n l (hk M F U ((i_l + j) % N)) := by
    grind [ukey_eq_unwrap]
  have hud : ukey M F U i_l d = unwrapK n l r := by grind
  have hu0 : ukey M F U i_l 0 = l := by grind [ukey]
  have hmem : ∀ j, j < N → 0 ≤ hk M F U ((i_l + j) % N) ∧ hk M F U ((i_l + j) % N) < n :=
    fun j _ => hb _ (Nat.mod_lt _ (by omega))
  have hlr' : unwrapK n l l < unwrapK n l r := by
    grind [unwrapK, ukey_mono]
  -- inner keys are in the arc
  have hin : ∀ j, 0 < j → j < d → sideInArc l r (hk M F U ((i_l + j) % N)) := by
    grind [ukey_mono, unwrapK_self, cyc_unwrap]
  refine ⟨i_l, d, hil, by
      by_contra h0; push Not at h0
      rw [show d = 0 by omega, add_zero, Nat.mod_eq_of_lt hil] at hid
      grind, hdN, hl, by grind, hud, fun j hj0 hjd => ⟨?_, hin j hj0 hjd⟩,
    ?_, ?_⟩
  · -- a host key inside an arc is a vertex key
    have hK := hk_mem (U := U) hM hF hfin (Nat.mod_lt (i_l + j) (by omega))
    rcases hK with hx | ⟨k, -, e, -⟩
    · exact absurd (exitKeys_subset_cuts hx) (harc.2.2.2.2.2.1 _ (hin j hj0 hjd))
    grind
  · -- every vertex key inside is one of them
    rintro x hx0 hxn hxin ⟨k, rfl⟩
    obtain ⟨i, hi, hik⟩ := exists_hk hM hF hfin (Or.inr ⟨k, by
          exact_mod_cast hxn, rfl, l, r, harc, hxin⟩)
    set j := (i + N - i_l) % N with hj
    have hjN : j < N := Nat.mod_lt _ (by omega)
    have hij : (i_l + j) % N = i := add_steps_mod hil hi
    have hxu := (cyc_unwrap hlb hlb (by grind) (by grind) hlr').1 hxin
    rw [unwrapK_self, ← hik, ← hij, ← huk j hjN] at hxu
    refine ⟨j, ?_, ?_, by grind⟩
    · grind
    · by_contra hjd; push Not at hjd
      rcases hjd.lt_or_eq with h | h
      · have := ukey_mono hM hF hfin hil h hjN
        grind
      grind
  · -- the gaps along the arc
    intro j hjd y hy0 hyn hy
    have hy' := (cyc_unwrap hlb (hmem j (by omega)) (hmem (j + 1) (by omega)) (by grind) (by
        rwd [← huk, ← huk (j + 1) (by omega)]
        grind [ukey_mono])).1 hy
    rw [cyc_unwrap hlb hlb (by grind) (by grind) hlr', unwrapK_self]
    rwd [← huk, ← huk (j + 1) (by omega)] at hy'
    constructor
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · grind
      · have := ukey_mono hM hF hfin hil h0 (by omega)
        grind
    · rcases (show j + 1 ≤ d by omega).lt_or_eq with h1 | h1
      · have := ukey_mono hM hF hfin hil h1 hdN
        grind
      grind

/-! ## The pieces of an arc -/

theorem unwrapK_wrapK (_hl : 0 ≤ l) (_hn : 0 < n) (hy1 : l ≤ y) (hy2 : y < l + n) :
    unwrapK n l (wrapK n y) = y := by
  grind [unwrapK, wrapK]

/-- **The walk point of an unwrapped key** in the closed key interval of walk edge `p` (taken
modulo `n`). -/
theorem hostPt_wrap_lerp (W : Polygon) (hn : 0 < W.n) (hp : p < 2 * W.n)
    (hy1 : p ≤ y) (hy2 : y ≤ p + 1) (hy3 : y < 2 * W.n) :
    hostPt W (wrapK W.n y) =
      Chazelle.Geometry.lerp (W.vtx (p % W.n)) (W.vtx ((p % W.n + 1) % W.n)) (y - p) := by
  set n := W.n
  rcases hy2.lt_or_eq with hy2 | hy2
  · -- inside the edge
    unfold wrapK
    split_ifs with h
    · rw [show y = p + (y - p) by ring, hostPt_eq W (by linarith) (by linarith), Nat.mod_eq_of_lt (by exact_mod_cast (lt_of_le_of_lt hy1 h))]
      grind [Polygon.sidePt]
    · have_hpn_2
      rw [show y - n = ((p - n : ℕ)) + (y - p) by push_cast [hpn]; ring,
        hostPt_eq W (by linarith) (by linarith), show p % n = p - n by
          rwd [Nat.mod_eq_sub_mod hpn, Nat.mod_eq_of_lt]]
      rfl
  · -- the end of the edge
    subst hy2
    rw [show ((p : ℝ) + 1 - p) = 1 by ring, Chazelle.Geometry.lerp_one]
    unfold wrapK
    split_ifs with h
    · have hpn : p + 1 < n := by
        have : ((p + 1 : ℕ) : ℝ) < n := by grind
        exact_mod_cast this
      rw [show p + 1 = ((p + 1 : ℕ) : ℝ) + 0 by grind,
        hostPt_eq W le_rfl one_pos, Chazelle.Chain.sidePt_zero,
        Nat.mod_eq_of_lt (show p < n by omega), Nat.mod_eq_of_lt hpn]
    · have hpn : n ≤ p + 1 := by
        have : n ≤ ((p + 1 : ℕ) : ℝ) := by grind
        exact_mod_cast this
      have hlt : p + 1 - n < n := by
        have : ((p + 1 : ℕ)) < ((2 * n : ℕ) : ℝ) := by grind
        have : p + 1 < 2 * n := by exact_mod_cast this
        omega
      rw [show p + 1 - n = ((p + 1 - n : ℕ) : ℝ) + 0 by push_cast [hpn]; ring,
        hostPt_eq W le_rfl one_pos, Chazelle.Chain.sidePt_zero]
      congr 1
      rcases Nat.lt_or_ge p n with h' | h'
      · rw [Nat.mod_eq_of_lt h', show p + 1 = n by omega, Nat.mod_self]; omega
      · rw [show p % n = p - n by
            rwd [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt], auto Nat.mod_eq_of_lt]
        omega

/-- **A piece of an arc** lies in one walk edge: between two consecutive host keys of an arc there
is no walk vertex key, so the walk points of the keys between them are those of one walk edge
`p` (modulo `n`), affinely in the key. -/
theorem arc_piece (hM : WalkAx M) (hF : F ⊆ M.Adm) (hfin : F.Finite)
    (hA : ArcData M F U l r i_l d) (hj : j < d) :
    ∃ p : ℕ, p ≤ ukey M F U i_l j ∧ ukey M F U i_l (j + 1) ≤ p + 1 ∧ p < 2 * M.W.n ∧
      ∀ y, ukey M F U i_l j ≤ y → y ≤ ukey M F U i_l (j + 1) →
        hostPt M.W (wrapK M.W.n y) = Chazelle.Geometry.lerp (M.W.vtx (p % M.W.n))
          (M.W.vtx ((p % M.W.n + 1) % M.W.n)) (y - p) := by
  set N := nk M F U
  set n := (M.W.n : ℝ)
  have hil := hA.hil
  have hdN := hA.hdN
  have_hb_4
  have hlb := hA.hl ▸ hb i_l hil
  have hn : 0 < n := lt_of_le_of_lt hlb.1 hlb.2
  have hnN : 0 < M.W.n := by
    have : 0 < (M.W.n : ℝ) := hn
    exact_mod_cast this
  have hu0 : ukey M F U i_l 0 = l := by rw [ukey_zero hil, hA.hl]
  have hab : ukey M F U i_l j < ukey M F U i_l (j + 1) :=
    auto ukey_mono hM hF hfin hil (Nat.lt_succ_self j)
  have hla : l ≤ ukey M F U i_l j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · grind
    · rw [← hu0]; exact (ukey_mono hM hF hfin hil h0 (by omega)).le
  have hbr : ukey M F U i_l (j + 1) ≤ unwrapK n l r := by
    rw [← hA.hud]
    rcases (show j + 1 ≤ d by omega).lt_or_eq with h | h
    · exact (ukey_mono hM hF hfin hil h hdN).le
    grind
  have hrb := hA.hr ▸ hb _ (Nat.mod_lt _ (by omega))
  have hur := (unwrapK_bounds hlb hrb).2
  set p := ⌊ukey M F U i_l j⌋₊ with hp
  have hpa : p ≤ ukey M F U i_l j := Nat.floor_le (le_trans hlb.1 hla)
  have hap : ukey M F U i_l j < p + 1 := Nat.lt_floor_add_one _
  -- no vertex key inside the piece
  have hbp : ukey M F U i_l (j + 1) ≤ p + 1 := by
    by_contra hbp
    push Not at hbp
    set k := (p : ℝ) + 1
    have hk1 : l < k := lt_of_le_of_lt hla hap
    have hwk := ArcT.wrapK_nonneg (n := n) (le_trans hlb.1 hk1.le) (by grind)
    have huw := unwrapK_wrapK hlb.1 hn hk1.le (lt_trans (lt_of_lt_of_le hbp hbr) hur)
    obtain ⟨j', hj'0⟩ := hA.vtx _ hwk (ArcT.wrapK_lt hn (le_trans hlb.1 hk1.le) (by grind)) (by grind [sideInArc, unwrapK]) (by
        unfold wrapK
        split_ifs with h
        · exact ⟨p + 1, by grind⟩
        · refine ⟨p + 1 - M.W.n, ?_⟩
          push_cast [show M.W.n ≤ p + 1 by
              have : M.W.n ≤ ((p + 1 : ℕ) : ℝ) := by grind
              exact_mod_cast this]; ring)
    have hu' : ukey M F U i_l j' = k := by
      grind [ukey_eq_unwrap, ArcData.hl]
    have h1 : j < j' := by
      by_contra_h_3
      · have := ukey_mono hM hF hfin hil h (by omega); linarith
      grind
    have h2 : j' < j + 1 := by
      by_contra_h_3
      · have := ukey_mono hM hF hfin hil h (by omega); linarith
      grind
    omega
  refine ⟨p, hpa, hbp, ?_, fun y hy1 hy2 => ?_⟩
  · have : ((p : ℕ)) < ((2 * M.W.n : ℕ) : ℝ) := by grind
    exact_mod_cast this
  · have hp2 : p < 2 * M.W.n := by
      have : ((p : ℕ)) < ((2 * M.W.n : ℕ) : ℝ) := by grind
      exact_mod_cast this
    grind [hostPt_wrap_lerp]
