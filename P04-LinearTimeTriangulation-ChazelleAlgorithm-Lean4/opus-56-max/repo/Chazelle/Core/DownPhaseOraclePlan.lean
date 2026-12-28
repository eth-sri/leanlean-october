module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.DownPhaseOracleHit

/-!
# WP-M (E7-B, part 5): the plan of an interior query

A query of the interior oracles (a subarc of the interior walk from `s = ⟨e₁, h₁⟩` to
`e = ⟨e₂, h₂⟩`) is served by one or two subarcs of at most `n - 1` edges, each by one or two arcs
of the chain model of its chain (`DownPhaseOracleArc`).

* `nh`: the end is normalized (a height code at the height of the start vertex of its edge
  becomes the vertex code `0`, `param_nh`), so that a nonzero code has a positive parameter
  (`param_pos_nh`);
* `plan_arc`: with `ee` the offset of the end edge (`dOf`, or `0`/`n` on one edge) and
  `L = ee + [h₂ ≠ 0]` the number of walk edges met, the point set is `oset e₁ x (ee + t₂)` and the
  weight is `L` (`n` if `L = n + 1`);
* `CArc`: the facts the chain shooter and cutter need for one chain arc (proper ends on the walk,
  inner points, weight, point set); `chainArcs_one`, `chainArcs_two`: the chain arcs of a subarc;
* `oset_sub_set`: the points of a subarc lie on its chain.
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideE)
open Chazelle.Geometry (lerp lerp_zero lerp_one lerp_fst lerp_snd)

variable {u L p h e e₁ h₁ e₂ h₂ : ℕ} {x y a b B t t₂ : ℝ}

variable {Q : Polygon}

/-! ## Point sets -/

theorem oset_mod (W : Polygon) (g : ℕ) (x y : ℝ) : oset W (g % W.n) x y = oset W g x y := by
  ext z; constructor
  · rintro_d
    exact ⟨d, t, h0, h1, h2, h3, by simp only [Nat.add_assoc, Nat.mod_add_mod]⟩
  · rintro_d
    exact ⟨d, t, h0, h1, h2, h3, by simp only [Nat.add_assoc, Nat.mod_add_mod]⟩

/-- **The points of a subarc lie on its chain.** -/
theorem oset_sub_set (hu : u < Q.n) (h1 : 1 ≤ L) (h2 : L + 1 ≤ Q.n)
    (hy : y ≤ L) : oset Q.interiorWalk u x y ⊆ (ch Q u L h1 h2).set := by
  rintro _ ⟨d, t, ht0, ht1, hx, hdy, rfl⟩
  have hd : d ≤ L := by
    have : (d : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have tv : ∀ k, k ≤ L → Q.interiorWalk.vtx ((u + k) % Q.interiorWalk.n) =
      (ch Q u L h1 h2).tourV (jStart Q L) k := fun k hk => by
    have e1 := auto iw_tour (a := cStart Q u L) (hm1 := h1) (hm := h2)
    rwd [uStart_cStart] at e1
    exact e1
  rcases ht0.lt_or_eq with htp | rfl
  · have hd1 : d + 1 ≤ L := by
      grind
    rw [tv d hd, show u + d + 1 = u + (d + 1) by ring, tv (d + 1) hd1]
    unfold jStart
    split_ifs
    · rw [ShootCut.tourV_up _ hd, ShootCut.tourV_up _ hd1]
      exact ShootCut.segment_mem_set _ (show d < (ch Q u L h1 h2).m by rw [ch_m]; omega)
        (ShootCut.lerp_mem_segment ht0 ht1)
    · rw [show (ch Q u L h1 h2).tourV L d = (ch Q u L h1 h2).vertex (L - d) from ShootCut.tourV_down (ch Q u L h1 h2) hd, show (ch Q u L h1 h2).tourV L (d + 1) =
          (ch Q u L h1 h2).vertex (L - (d + 1)) from ShootCut.tourV_down (ch Q u L h1 h2) hd1]
      refine ShootCut.segment_mem_set _ (k := L - (d + 1)) (by rw [ch_m]; omega) ?_
      rw [show L - (d + 1) + 1 = L - d by omega, Chazelle.Geometry.segment_comm]
      exact ShootCut.lerp_mem_segment ht0 ht1
  · rw [lerp_zero, tv d hd]
    exact auto Chain.vertex_mem_set

/-! ## Points of the interior walk are within the coordinate bound -/

theorem abs_lerp_le (ha : |a| ≤ B) (hb : |b| ≤ B) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : |a + t * (b - a)| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith

/-- A proper position of the interior walk lies within the coordinate bound of `Q`. -/
theorem mi_pos_bound (hp : p < Q.n) (hpp : Q.interiorModel.ProperPos Q Q.n ⟨p, h⟩) :
    |(Q.interiorModel.pos Q ⟨p, h⟩).1| ≤ Q.coordBound ∧
      |(Q.interiorModel.pos Q ⟨p, h⟩).2| ≤ Q.coordBound := by
  have i1 := iv_lt hp
  have i2 := iv_lt (p := (p + 1) % Q.n) (auto Nat.mod_lt)
  unfold Model.pos
  rw [mi_wa hp, mi_wb hp, lerp_fst, lerp_snd]
  exact ⟨abs_lerp_le (Jordan.abs_fst_vtx_le_coordBound Q i1)
      (Jordan.abs_fst_vtx_le_coordBound Q i2) hpp.1 hpp.2.1.le,
    abs_lerp_le (Jordan.abs_snd_vtx_le_coordBound Q i1)
      (Jordan.abs_snd_vtx_le_coordBound Q i2) hpp.1 hpp.2.1.le⟩

/-! ## The normalized end -/

/-- **The normalized height code**: a code at the height of the start vertex of the edge becomes
the vertex code `0` (same key, same point). -/
noncomputable def nh (Q : Polygon) (e h : ℕ) : ℕ := by
  classical
  exact if h ≠ 0 ∧ h - 1 = iv Q e then 0 else h

theorem param_nh (he : e < Q.n) :
    Q.interiorModel.param Q ⟨e, nh Q e h⟩ = Q.interiorModel.param Q ⟨e, h⟩ := by
  unfold nh
  split_ifs with hc
  · obtain ⟨h0, h1⟩ := hc
    obtain_h
    simp only [Nat.add_sub_cancel] at h1
    show 0 = _
    unfold Model.param
    simp only
    rw [mi_wa he, ← h1]
    grind
  grind

theorem nh_le : nh Q e h ≤ h := by
  grind [nh]

theorem nh_zero_or : nh Q e h = 0 ∨ nh Q e h = h := by
  grind [nh]

/-- A nonzero normalized code has a positive parameter. -/
theorem param_pos_nh (hD : Q.DistinctHeights) (hn : 2 ≤ Q.n) (he : e < Q.n)
    (hh : h ≤ Q.n) (hp0 : 0 ≤ Q.interiorModel.param Q ⟨e, h⟩) (h0 : nh Q e h ≠ 0) :
    0 < Q.interiorModel.param Q ⟨e, nh Q e h⟩ := by
  have hnh := nh_zero_or.resolve_left h0
  rw [hnh] at h0 ⊢
  have hc : ¬ (h ≠ 0 ∧ h - 1 = iv Q e) := by
    intro hc; unfold nh at hnh; grind
  obtain_h
  have hne : h' ≠ iv Q e := by omega
  rcases hp0.lt_or_eq with hlt | heq
  · omega
  · exfalso
    unfold Model.param at heq
    simp only at heq
    have hwa := mi_wa he
    have hwb := mi_wb he
    have hnh' : (Q.interiorModel.wa e).2 ≠ (Q.interiorModel.wb e).2 := by
      rw [hwa, hwb]
      refine hD _ _ (iv_lt he) (iv_lt (p := (e + 1) % Q.n) (auto Nat.mod_lt)) ?_
      unfold iv
      split_ifs
      · intro hc2
        rcases_e
        · rw [Nat.mod_eq_of_lt h3] at hc2; omega
        · rw [h3, Nat.mod_self] at hc2; omega
      · intro hc2
        rcases_e
        · rw [Nat.mod_eq_of_lt h3] at hc2; omega
        · rw [h3, Nat.mod_self] at hc2; omega
    rw [ite_eq_right hnh', eq_comm, div_eq_zero_iff] at heq
    rcases heq with heq | heq
    · rw [hwa] at heq
      exact auto hD _ _ _ (iv_lt he) hne (by linarith)
    grind

/-! ## The plan of a query -/

/-- **The offset of the end edge** of an interior query from its start edge: `dOf`, or on one
edge `0` (the end after the start) or `n` (the query goes once around). -/
noncomputable def eeOf (Q : Polygon) (e₁ h₁ e₂ h₂ : ℕ) : ℕ := by
  classical
  exact if WalkEmbed.dOf Q.n e₁ e₂ = 0 then
    (if Q.interiorModel.param Q ⟨e₁, h₁⟩ < Q.interiorModel.param Q ⟨e₂, h₂⟩ then 0 else Q.n)
  else WalkEmbed.dOf Q.n e₁ e₂

/-- The number of walk edges met by a query whose end edge is at offset `ee`. -/
def spanL (ee h₂ : ℕ) : ℕ := ee + (if h₂ = 0 then 0 else 1)

attribute [grind =] spanL

theorem param_hgt_zero (M : Model) (e : ℕ) : M.param Q ⟨e, 0⟩ = 0 := rfl

/-- The weight of a query going once around past its start. -/
theorem arcWt_around (he₁ : e₁ < Q.n) (hx : x < 1) (ht0 : 0 < t₂)
    (htx : t₂ ≤ x) : Q.interiorModel.arcWt (e₁ + x) (e₁ + t₂) = Q.n := by
  rw [auto Q.interiorModel.arcWt_closed (show ∀ p, p < Q.interiorModel.W.n →
      (Q.interiorModel.counted p ↔ 0 ≤ p ∧ p < Q.interiorModel.W.n) by grind [Polygon.interiorModel]), mi_n]
  grind [keyCeil, arcWtNat]

/-- **The plan of an interior query** (with the normalized end). -/
theorem plan_arc (hn : 3 ≤ Q.n) (he₁ : e₁ < Q.n) (he₂ : e₂ < Q.n)
    (hx : 0 ≤ Q.interiorModel.param Q ⟨e₁, h₁⟩ ∧ Q.interiorModel.param Q ⟨e₁, h₁⟩ < 1)
    (hy : 0 ≤ Q.interiorModel.param Q ⟨e₂, h₂⟩ ∧ Q.interiorModel.param Q ⟨e₂, h₂⟩ < 1)
    (hnz : h₂ = 0 ∨ 0 < Q.interiorModel.param Q ⟨e₂, h₂⟩) :
    Q.interiorModel.arcSet (Q.interiorModel.key Q ⟨e₁, h₁⟩)
        (Q.interiorModel.key Q ⟨e₂, h₂⟩) =
      oset Q.interiorWalk e₁ (Q.interiorModel.param Q ⟨e₁, h₁⟩)
        (eeOf Q e₁ h₁ e₂ h₂ + Q.interiorModel.param Q ⟨e₂, h₂⟩) ∧
    Q.interiorModel.param Q ⟨e₁, h₁⟩ < eeOf Q e₁ h₁ e₂ h₂ + Q.interiorModel.param Q ⟨e₂, h₂⟩ ∧
    (e₁ + eeOf Q e₁ h₁ e₂ h₂) % Q.n = e₂ ∧ eeOf Q e₁ h₁ e₂ h₂ ≤ Q.n ∧
    ((h₂ = 0 ∧ eeOf Q e₁ h₁ e₂ h₂ = spanL (eeOf Q e₁ h₁ e₂ h₂) h₂) ∨
      (h₂ ≠ 0 ∧ eeOf Q e₁ h₁ e₂ h₂ + 1 = spanL (eeOf Q e₁ h₁ e₂ h₂) h₂ ∧
        0 < Q.interiorModel.param Q ⟨e₂, h₂⟩)) ∧
    1 ≤ spanL (eeOf Q e₁ h₁ e₂ h₂) h₂ ∧
    (spanL (eeOf Q e₁ h₁ e₂ h₂) h₂ ≤ Q.n → Q.interiorModel.arcWt
      (Q.interiorModel.key Q ⟨e₁, h₁⟩) (Q.interiorModel.key Q ⟨e₂, h₂⟩) =
        spanL (eeOf Q e₁ h₁ e₂ h₂) h₂) ∧
    (Q.n < spanL (eeOf Q e₁ h₁ e₂ h₂) h₂ → Q.interiorModel.arcWt
      (Q.interiorModel.key Q ⟨e₁, h₁⟩) (Q.interiorModel.key Q ⟨e₂, h₂⟩) = Q.n) := by
  set x := Q.interiorModel.param Q ⟨e₁, h₁⟩ with hxd
  set t₂ := Q.interiorModel.param Q ⟨e₂, h₂⟩ with ht₂
  set ee := eeOf Q e₁ h₁ e₂ h₂ with heed
  have hn0 : 0 < Q.n := by omega
  have hd := WalkEmbed.add_dOf he₁ he₂
  have hdl := WalkEmbed.dOf_lt hn0 e₁ e₂
  -- the offset and its properties
  have hE : (x < ee + t₂ ∧ ee + t₂ ≤ x + Q.n) ∧ (e₁ + ee) % Q.n = e₂ ∧ ee ≤ Q.n ∧
      (ee = 0 → h₂ ≠ 0) := by
    rw [heed]
    unfold eeOf
    by_cases h0 : WalkEmbed.dOf Q.n e₁ e₂ = 0
    · rw [ite_eq_left h0]
      rw [h0, Nat.add_zero, Nat.mod_eq_of_lt he₁] at hd
      by_cases hlt : x < t₂
      · rw [ite_eq_left hlt]
        have h3 : (3 : ℝ) ≤ Q.n := by exact_mod_cast hn
        refine ⟨by grind, by
          rw [Nat.add_zero, Nat.mod_eq_of_lt he₁, hd], by omega, fun _ hz => ?_⟩
        grind [Model.param]
      · rw [ite_eq_right hlt]
        push Not at hlt
        refine ⟨⟨by linarith [hy.1, hx.2, (show (1 : ℝ) ≤ Q.n by exact_mod_cast (by omega))], by linarith⟩, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt he₁, hd], le_rfl,
          by omega⟩
    · rw [ite_eq_right h0]
      have h1 : (1 : ℝ) ≤ WalkEmbed.dOf Q.n e₁ e₂ := by exact_mod_cast (by omega)
      have h2 : ((WalkEmbed.dOf Q.n e₁ e₂ : ℕ) : ℝ) + 1 ≤ Q.n := by exact_mod_cast hdl
      grind
  obtain ⟨⟨hxy, hlap⟩, hmod, heen, hee0⟩ := hE
  have hsp : ((h₂ = 0 ∧ ee = spanL ee h₂) ∨ (h₂ ≠ 0 ∧ ee + 1 = spanL ee h₂ ∧ 0 < t₂)) := by
    grind
  have hkc : keyCeil ee t₂ = spanL ee h₂ := by
    grind [keyCeil, Model.param]
  have hb : Q.interiorModel.key Q ⟨e₂, h₂⟩ = (((e₁ + ee) % Q.n : ℕ)) + t₂ := by
    rw [hmod]; rfl
  have hu' : e₁ < Q.interiorModel.W.n := by rw [mi_n]; omega
  refine ⟨?_, hxy, hmod, heen, hsp, ?_, fun hle => ?_, fun hlt => ?_⟩
  · rw [key_eq, hb]
    rw [auto arcSet_eq_oset _ hu' hx.1 hx.2 _ (by
        rw [mi_n]
        have : (((e₁ + ee) % Q.n : ℕ) : ℝ) + 1 ≤ Q.n := by exact_mod_cast (Nat.mod_lt _ hn0)
        grind), mi_n, len_key he₁ hx.2 hy.1 hxy hlap]
    congr 1; ring
  · omega
  · rw [key_eq, hb, ← hkc]
    have := arcWt_off Q.interiorModel (by grind [Polygon.interiorModel]) le_rfl hu' (Nat.zero_le _) hx.1 hx.2 hy.1 hy.2 hxy
      (Or.inl ⟨rfl, rfl, by rw [hkc, mi_n]; omega⟩)
    rw [mi_n] at this
    omega
  · -- once around: `ee = n`, the end on the start edge, before the start
    rcases hsp with ⟨h0⟩ | ⟨h0⟩
    · omega
    · rw [show ee = Q.n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt he₁] at hmod
      grind [arcWt_around, Model.key]
