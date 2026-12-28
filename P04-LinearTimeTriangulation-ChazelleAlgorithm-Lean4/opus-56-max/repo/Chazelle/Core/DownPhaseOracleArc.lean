module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleSet

/-!
# WP-M (E7-B, part 3): an interior subarc as one or two chain arcs (O3)

A subarc of the interior walk of `Q` spanning `L ≤ n - 1` walk edges from the walk vertex `u`
is served through the chain `ch Q u L` of `Q` (start `cStart Q u L`, `L` edges), whose chain
model walk agrees with the interior walk from `u` (`agree_pre`), up to the top of the chain if
the tour passes the box there (then from the walk vertex `6` on, `agree_post`).

For the subarc from `⟨u, h₁⟩` (parameter `x`) to `⟨(u + e) mod n, h₂⟩` (offset `y = e + t₂`):

* `sub_arcSet`: its point set is `oset (interiorWalk Q) u x y`;
* `chain_arcSet_one` (no split, `τ ≤ L`): the chain arc from `⟨g', h₁⟩` to `⟨g' + e, h₂⟩`
  (`g' = 6 + τ`, `τ` the tour offset) has the same point set;
* `chain_arcSet_two` (split at the top, `τ > L`, `L₁ = 2L - τ`): the chain arcs from `⟨g', h₁⟩`
  to the top `⟨2L + 6, 0⟩` and from `⟨6, 0⟩` to `⟨6 + e - L₁, h₂⟩` have the union;
* parameters agree (`param_start`, `param_end_one`, `param_end_two`), and the weights of the
  chain arcs are at most `L` (`wt_one`, `wt_two₁`, `wt_two₂`).
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideE)
open Chazelle.Geometry (lerp lerp_zero lerp_one)

variable {p e h₂ h₁ : ℕ}

variable {Q : Polygon}

/-! ## Vertices of the interior walk -/

/-- The vertex of `Q` at vertex `p` of the interior walk. -/
noncomputable def iv (Q : Polygon) (p : ℕ) : ℕ := by
  classical
  exact if Q.LeftInside then p else Q.n - 1 - p

section
variable (hp : p < Q.n)
include hp

theorem iv_lt : iv Q p < Q.n := by
  grind [iv]

theorem iw_vtx : Q.interiorWalk.vtx p = Q.vtx (iv Q p) := by
  grind [Polygon.n, iv, Polygon.vtx, Polygon.interiorWalk]

end

theorem mi_n : Q.interiorModel.W.n = Q.n := interiorModel_n Q

/-! ## The chain of a stretch of the interior walk -/

/-- The first vertex (in `Q`) of the chain read along the interior walk from `u` for `L`
steps. -/
noncomputable def cStart (Q : Polygon) (u L : ℕ) : ℕ := by
  classical
  exact if Q.LeftInside then u else (Q.n - 1 - u + (Q.n - L)) % Q.n

theorem cStart_lt {u L : ℕ} (hu : u < Q.n) : cStart Q u L < Q.n := by
  unfold cStart; split_ifs
  · omega
  · exact auto Nat.mod_lt

theorem uStart_cStart {u L : ℕ} (hu : u < Q.n) (hL : L < Q.n) : uStart Q (cStart Q u L) L = u := by
  unfold uStart cStart
  by_cases hl : Q.LeftInside
  · simp only [hl, ↓reduceIte]; exact Nat.mod_eq_of_lt hu
  · simp only [hl, ↓reduceIte]
    have e : ((Q.n - 1 - u + (Q.n - L)) % Q.n + L) % Q.n = Q.n - 1 - u := by
      rwd [Nat.mod_add_mod, show Q.n - 1 - u + (Q.n - L) + L = (Q.n - 1 - u) + Q.n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt]
    omega

/-- **The chain of the stretch** of `L` edges of the interior walk from `u`. -/
noncomputable def ch (Q : Polygon) (u L : ℕ) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n) : Chain :=
  subChain Q (cStart Q u L) L h1 h2

theorem ch_m {u L : ℕ} {h1 : 1 ≤ L} {h2 : L + 1 ≤ Q.n} : (ch Q u L h1 h2).m = L := rfl

theorem ch_P {u L : ℕ} {h1 : 1 ≤ L} {h2 : L + 1 ≤ Q.n} : (ch Q u L h1 h2).P = Q := rfl

/-- The tour offset of the chain read along the interior walk. -/
noncomputable def tau (Q : Polygon) (u L : ℕ) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n) : ℕ :=
  (ch Q u L h1 h2).tpos (jStart Q L)

theorem tau_lt {u L : ℕ} {h1 : 1 ≤ L} {h2 : L + 1 ≤ Q.n} : tau Q u L h1 h2 < 2 * L :=
  WalkEmbed.tpos_lt _ _

theorem cm_n' {u L : ℕ} {h1 : 1 ≤ L} {h2 : L + 1 ≤ Q.n} :
    (ch Q u L h1 h2).model.W.n = 2 * L + 7 := WalkEmbed.cm_n _

/-- **The interior walk agrees with the chain model walk** from `u`, resp. `6 + τ`, up to the top
of the chain or the end of the stretch. -/
theorem agree_pre {u L : ℕ} (hu : u < Q.n) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n) :
    WalkEmbed.Agree Q.interiorWalk (ch Q u L h1 h2).model.W u
      (6 + tau Q u L h1 h2) (min L (2 * L - tau Q u L h1 h2)) := by
  intro d hd
  have e1 := auto iw_tour (a := cStart Q u L) (hm1 := h1) (hm := h2) _ (d := d)
  rwd [uStart_cStart] at e1
  rw [e1]
  have_ht_2
  exact (WalkEmbed.walk_tour (ch Q u L h1 h2) (jStart Q L) d (by show tau Q u L h1 h2 + d ≤ 2 * L; omega)).symm

/-- **After the top** (when the tour passes the box inside the stretch): the interior walk from
`u + L₁` agrees with the chain model walk from its vertex `6`. -/
theorem agree_post {u L : ℕ} (hu : u < Q.n) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n)
    (hs : L < tau Q u L h1 h2) :
    WalkEmbed.Agree Q.interiorWalk (ch Q u L h1 h2).model.W
      (u + (2 * L - tau Q u L h1 h2)) 6 (L - (2 * L - tau Q u L h1 h2)) := by
  intro d hd
  have_ht_2
  have e1 := auto iw_tour (a := cStart Q u L) (hm1 := h1) (hm := h2) _
    (d := 2 * L - tau Q u L h1 h2 + d)
  rwd [uStart_cStart] at e1
  rw [show u + (2 * L - tau Q u L h1 h2) + d = u + (2 * L - tau Q u L h1 h2 + d) by ring, e1]
  have e2 := WalkEmbed.walk_after (ch Q u L h1 h2) (jStart Q L) d (by show d ≤ 2 * L; omega)
  rw [show (6 + (ch Q u L h1 h2).tpos (jStart Q L) +
      (2 * (ch Q u L h1 h2).m - (ch Q u L h1 h2).tpos (jStart Q L)) + 7 + d) %
      (ch Q u L h1 h2).model.W.n = (6 + d) % (ch Q u L h1 h2).model.W.n by
      rw [cm_n', ch_m]
      have : (ch Q u L h1 h2).tpos (jStart Q L) < 2 * L := tau_lt
      rw [show 6 + (ch Q u L h1 h2).tpos (jStart Q L) +
        (2 * L - (ch Q u L h1 h2).tpos (jStart Q L)) + 7 + d = (6 + d) + (2 * L + 7) by
        omega, Nat.add_mod_right]] at e2
  rw [e2]
  rfl

/-! ## The point set of the interior subarc -/

theorem key_eq (M : Model) (Q : Polygon) (x : WPos) : M.key Q x = x.edge + M.param Q x := rfl

/-! ## Chain arcs -/

section chainArc

variable {u L : ℕ} (hu : u < Q.n) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n)

/-- The chain model of the stretch. -/
noncomputable abbrev MC (Q : Polygon) (u L : ℕ) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n) : Model :=
  (ch Q u L h1 h2).model

include hu in
/-- The start parameter is the same in both models. -/
theorem param_start (h₁ : ℕ) :
    (MC Q u L h1 h2).param Q ⟨6 + tau Q u L h1 h2, h₁⟩ = Q.interiorModel.param Q ⟨u, h₁⟩ := by
  have_ht_2
  have h0 : 0 < min L (2 * L - tau Q u L h1 h2) := by omega
  have := param_agree (M := Q.interiorModel) (M' := MC Q u L h1 h2) (agree_pre hu h1 h2) Q h0 h₁
  rwd [Nat.add_zero, Nat.add_zero, mi_n, Nat.mod_eq_of_lt hu, cm_n',
    Nat.mod_eq_of_lt] at this
  grind

include hu in
/-- The end parameter is the same in both models (no split). -/
theorem param_end_one (hs : tau Q u L h1 h2 ≤ L) (he : e < L ∨ (e = L ∧ h₂ = 0)) :
    (MC Q u L h1 h2).param Q ⟨6 + tau Q u L h1 h2 + e, h₂⟩ =
      Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ := by
  rcases he with he | ⟨-, rfl⟩
  · have := auto param_agree (M := Q.interiorModel) (M' := MC Q u L h1 h2) (agree_pre hu h1 h2) Q
      (d := e) _ h₂
    rw [mi_n, cm_n', Nat.mod_eq_of_lt (show 6 + tau Q u L h1 h2 + e < 2 * L + 7 by omega)]
      at this
    exact this.symm
  · rfl

include hu in
/-- The end parameter is the same in both models (after the top). -/
theorem param_end_two (hs : L < tau Q u L h1 h2)
    (hle : 2 * L - tau Q u L h1 h2 ≤ e) (he : e < L ∨ (e = L ∧ h₂ = 0)) :
    (MC Q u L h1 h2).param Q ⟨6 + (e - (2 * L - tau Q u L h1 h2)), h₂⟩ =
      Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ := by
  rcases he with he | ⟨-, rfl⟩
  · have := auto param_agree (M := Q.interiorModel) (M' := MC Q u L h1 h2) (agree_post hu h1 h2 hs) Q
      (d := e - (2 * L - tau Q u L h1 h2)) _ h₂
    have_ht_2
    rw [mi_n, cm_n', Nat.mod_eq_of_lt (show 6 + (e - (2 * L - tau Q u L h1 h2)) < 2 * L + 7 by
      omega), show u + (2 * L - tau Q u L h1 h2) + (e - (2 * L - tau Q u L h1 h2)) = u + e by
      omega] at this
    exact this.symm
  · rfl

set_option hygiene false

local macro "set_x" : tactic => `(tactic| (
    set x := Q.interiorModel.param Q ⟨u, h₁⟩ with hxd
    set t₂ := Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ with ht₂
    set g := 6 + tau Q u L h1 h2 with hg))

local macro "have_hn_8" : tactic => `(tactic| (
    have hn : (MC Q u L h1 h2).W.n = 2 * L + 7 := cm_n'
    have hge : e ≤ L := by omega))

include hu in
/-- **The chain arc, no split**: the same point set as the interior subarc. -/
theorem chain_arcSet_one (hs : tau Q u L h1 h2 ≤ L)
    (hx : 0 ≤ Q.interiorModel.param Q ⟨u, h₁⟩ ∧ Q.interiorModel.param Q ⟨u, h₁⟩ < 1)
    (hy : 0 ≤ Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ ∧
      Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ < 1)
    (he : e < L ∨ (e = L ∧ h₂ = 0))
    (hxy : Q.interiorModel.param Q ⟨u, h₁⟩ < e + Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩) :
    (MC Q u L h1 h2).arcSet ((MC Q u L h1 h2).key Q ⟨6 + tau Q u L h1 h2, h₁⟩)
      ((MC Q u L h1 h2).key Q ⟨6 + tau Q u L h1 h2 + e, h₂⟩) =
      oset Q.interiorWalk u (Q.interiorModel.param Q ⟨u, h₁⟩)
        (e + Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩) := by
  set_x
  have_hn_8
  rw [key_eq, key_eq, param_start hu h1 h2, auto param_end_one]
  have hg' : g < (MC Q u L h1 h2).W.n := by omega
  have hbn : ((g + e : ℕ)) + t₂ < (MC Q u L h1 h2).W.n := by
    have : ((g + e : ℕ) : ℝ) + 1 ≤ (MC Q u L h1 h2).W.n := by
      exact_mod_cast (by omega)
    grind
  rw [auto arcSet_eq_oset _ hg' hx.1 hx.2]
  have hl := auto len_key hg' hx.2 hy.1
  rw [auto Nat.mod_eq_of_lt] at hl
  rw [hl, show x + (e + t₂ - x) = e + t₂ by ring]
  exact (oset_congr (agree_pre hu h1 h2) (by
      rwd [min_eq_left]
      rcases he with he | ⟨he, h0⟩
      · have : (e : ℝ) + 1 ≤ L := by exact_mod_cast he
        grind
      grind [Model.param])).symm

include hu in
/-- **The chain arcs, split at the top**: the union has the point set of the interior subarc. -/
theorem chain_arcSet_two (hs : L < tau Q u L h1 h2)
    (hle : 2 * L - tau Q u L h1 h2 ≤ e)
    (hx : 0 ≤ Q.interiorModel.param Q ⟨u, h₁⟩ ∧ Q.interiorModel.param Q ⟨u, h₁⟩ < 1)
    (hy : 0 ≤ Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ ∧
      Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩ < 1)
    (he : e < L ∨ (e = L ∧ h₂ = 0))
    (hxy : (2 * L - tau Q u L h1 h2 : ℕ) <
      e + Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩) :
    (MC Q u L h1 h2).arcSet ((MC Q u L h1 h2).key Q ⟨6 + tau Q u L h1 h2, h₁⟩)
      ((MC Q u L h1 h2).key Q ⟨2 * L + 6, 0⟩) =
      oset Q.interiorWalk u (Q.interiorModel.param Q ⟨u, h₁⟩)
        ((2 * L - tau Q u L h1 h2 : ℕ)) ∧
    (MC Q u L h1 h2).arcSet ((MC Q u L h1 h2).key Q ⟨6, 0⟩)
      ((MC Q u L h1 h2).key Q ⟨6 + (e - (2 * L - tau Q u L h1 h2)), h₂⟩) =
      oset Q.interiorWalk u ((2 * L - tau Q u L h1 h2 : ℕ))
        (e + Q.interiorModel.param Q ⟨(u + e) % Q.n, h₂⟩) := by
  set_x
  set L₁ := 2 * L - tau Q u L h1 h2 with hL₁
  have_ht_2
  have_hn_8
  have hL₁0 : 0 < L₁ := by omega
  have hL₁L : L₁ < L := by omega
  constructor
  · rw [key_eq, key_eq, param_start hu h1 h2, param_zero, add_zero]
    have hg' : g < (MC Q u L h1 h2).W.n := by omega
    rw [arcSet_eq_oset _ hg' hx.1 hx.2 (by positivity) (by
        rw [hn]; grind), show ((2 * L + 6 : ℕ)) = (((g + L₁) % (MC Q u L h1 h2).W.n : ℕ) : ℝ) + 0 by
        rwd [add_zero, Nat.mod_eq_of_lt]
        congr 1; omega]
    have hL₁r : (1 : ℝ) ≤ L₁ := by exact_mod_cast hL₁0
    rw [auto len_key hg' hx.2 le_rfl _ (by
        rw [hn]
        have : L₁ ≤ ((2 * L + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        grind),
      show x + (L₁ + 0 - x) = L₁ by ring]
    exact (oset_congr (agree_pre hu h1 h2) (by grind)).symm
  · have hA := agree_post hu h1 h2 hs
    rw [key_eq, key_eq, param_zero, auto param_end_two, add_zero]
    have h6 : 6 < (MC Q u L h1 h2).W.n := by omega
    have hb0 : 0 ≤ ((6 + (e - L₁) : ℕ)) + t₂ := by grind
    have hbn : ((6 + (e - L₁) : ℕ)) + t₂ < (MC Q u L h1 h2).W.n := by
      have : ((6 + (e - L₁) : ℕ) : ℝ) + 1 ≤ (MC Q u L h1 h2).W.n := by
        exact_mod_cast (by omega)
      grind
    have ha : (((6 : ℕ))) = ((6 : ℕ) : ℝ) + 0 := by ring
    rw [ha, auto arcSet_eq_oset]
    have hmod : (6 + (e - L₁)) % (MC Q u L h1 h2).W.n = 6 + (e - L₁) :=
      auto Nat.mod_eq_of_lt
    have hpos : 0 < (e - L₁ : ℕ) + t₂ := by
      have e1 : ((e - L₁ : ℕ) : ℝ) = e - L₁ := Nat.cast_sub hle
      grind
    have hlap : ((e - L₁ : ℕ)) + t₂ ≤ 0 + (MC Q u L h1 h2).W.n := by
      grind
    have hl := len_key h6 zero_lt_one hy.1
      hpos hlap
    rw [hmod] at hl
    rw [hl, show 0 + (((e - L₁ : ℕ)) + t₂ - 0) = ((e - L₁ : ℕ)) + t₂ by ring]
    rw [← oset_congr hA (by
        rcases he with he | ⟨he⟩
        · have : ((e - L₁ : ℕ)) + 1 ≤ ((L - L₁ : ℕ) : ℝ) := by
            exact_mod_cast (by omega)
          grind
        grind [Model.param]), ← oset_shift _ _ L₁ le_rfl]
    congr 1
    · ring
    · have e1 : ((e - L₁ : ℕ) : ℝ) = e - L₁ := Nat.cast_sub hle
      grind
