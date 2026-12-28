module

public import Chazelle.Auto
public import Chazelle.Core.DownPhaseOracleQPlan

/-!
# WP-M (E7-B, part 13): translating chain-model positions along a stretch

The interior cutter calls the chain cutter on a chain arc of the chain `C = ch Q u L` of a
subarc.  The arc lies in a **stretch** (`Stretch`) where the interior walk of `Q`, read from its
vertex `u₀`, agrees with the walk of `chainModel C`, read from its vertex `g₀` (`ℓ` steps, inside
the double boundary).  A position `x` of the chain walk with key in `[g₀, g₀ + ℓ]` is translated to
the interior position `trP x = ⟨(u₀ + (x.edge - g₀)) mod n, x.hgt⟩` (`trP_spec`): it is proper, has
the same parameter and the same point.  Arcs between two such positions have the same point set
and the same weight in both models (`trP_arc`).

* `cm_nh`: the walk edges `6 … 2m + 6` of a chain model are not horizontal.
-/

namespace Chazelle.Core.IOrc

@[expose] public section

open Set
open Chazelle.Chain (sideInArc sideE)
open Chazelle.Geometry (lerp lerp_zero lerp_one)

/-! ## The double boundary is not horizontal -/

variable {e a L' b c L : ℕ} {x y : WPos}

/-- **The walk edges `6 … 2m + 6` of a chain model are not horizontal.** -/
theorem cm_nh {C : Chain} (hD : C.P.DistinctHeights) (h6 : 6 ≤ e)
    (he : e ≤ 2 * C.m + 6) : (C.model.wa e).2 ≠ (C.model.wb e).2 := by
  rcases he.lt_or_eq with he | rfl
  · have hstep := C.sideTour_step C.sideBeta (e - 6)
    rw [show C.model.wa e = C.P.vtx (cVtx C e) from cm_vtx_tour C h6 he.le, show C.model.wb e = C.P.vtx (cVtx C (e + 1)) by
        unfold Model.wb; rwd [chainModel_n C, Nat.mod_eq_of_lt]
        exact auto cm_vtx_tour C]
    exact hD _ _ (cVtx_lt C e) (cVtx_lt C (e + 1)) (by
        unfold cVtx
        rw [show e + 1 - 6 = e - 6 + 1 by omega]
        intro hc
        have := C.sideEdgeIdx_inj (C.sideIdx_le C.sideBeta (e - 6)) (C.sideIdx_le C.sideBeta (e - 6 + 1)) hc
        omega)
  · rw [show C.model.wa (2 * C.m + 6) = C.top by
        unfold Model.wa
        rwd [cm_vtx_tour]
        unfold cVtx
        rw [show 2 * C.m + 6 - 6 = 2 * C.m by omega, C.sideIdx_two_m]; rfl, show C.model.wb (2 * C.m + 6) = C.slitTop by
        unfold Model.wb; rw [chainModel_n C, show 2 * C.m + 6 + 1 = 2 * C.m + 7 by ring, Nat.mod_self]; rfl]
    have := C.top_snd_lt_radius
    grind [Chain.slitTop]

/-! ## Stretches -/

/-- **A stretch** of the interior walk of `Q` from its vertex `u₀` agreeing with the walk of the
chain model of `C` from its vertex `g₀`, for `ℓ` steps inside the double boundary. -/
structure Stretch (Q : Polygon) (C : Chain) (u₀ g₀ ℓ : ℕ) : Prop where
  hu : u₀ < Q.n
  h6 : 6 ≤ g₀
  hend : g₀ + ℓ ≤ 2 * C.m + 6
  hCP : C.P = Q
  hD : Q.DistinctHeights
  hn : 3 ≤ Q.n
  hℓ : ℓ < Q.n
  agree : WalkEmbed.Agree Q.interiorWalk C.model.W u₀ g₀ ℓ

/-- **The translation** of a chain-model position. -/
def trP (n u₀ g₀ : ℕ) (x : WPos) : WPos := ⟨(u₀ + (x.edge - g₀)) % n, x.hgt⟩

section

variable {Q : Polygon} {C : Chain} {u₀ g₀ ℓ : ℕ} (S : Stretch Q C u₀ g₀ ℓ)

section
variable (_S : Stretch Q C u₀ g₀ ℓ)
include _S

include S in
omit S in
theorem str_cmn : C.model.W.n = 2 * C.m + 7 := chainModel_n C

include S in
omit S in
/-- The edge of a proper position with key in the stretch. -/
theorem str_edge (hx : C.model.ProperPos Q Q.n x)
    (hk0 : g₀ ≤ C.model.key Q x) (hk1 : C.model.key Q x ≤ g₀ + ℓ) :
    g₀ ≤ x.edge ∧ x.edge ≤ g₀ + ℓ ∧ (x.edge < g₀ + ℓ ∨ C.model.param Q x = 0) := by
  have hp0 := hx.1
  have hp1 := hx.2.1
  rw [key_eq] at hk0 hk1
  have b1 : g₀ < x.edge + 1 := by exact_mod_cast (show (g₀ : ℝ) < x.edge + 1 by linarith)
  have b2 : x.edge ≤ g₀ + ℓ := by exact_mod_cast (show (x.edge : ℝ) ≤ g₀ + ℓ by linarith)
  refine ⟨by omega, b2, ?_⟩
  rcases b2.lt_or_eq with h | h
  · omega
  · right
    have : (x.edge : ℝ) = g₀ + ℓ := by exact_mod_cast h
    linarith

end

section
variable (hx : C.model.ProperPos Q Q.n x) (hk0 : g₀ ≤ C.model.key Q x)
  (hk1 : C.model.key Q x ≤ g₀ + ℓ)
include hx hk0 hk1

include S in
/-- **The translated position** has the same parameter, is proper, and has the same point. -/
theorem trP_spec :
    Q.interiorModel.param Q (trP Q.n u₀ g₀ x) = C.model.param Q x ∧
      Q.interiorModel.ProperPos Q Q.n (trP Q.n u₀ g₀ x) ∧ (trP Q.n u₀ g₀ x).edge < Q.n ∧
      Q.interiorModel.pos Q (trP Q.n u₀ g₀ x) = C.model.pos Q x := by
  obtain ⟨hg1, hg2, hlt⟩ := auto str_edge
  have hmi : Q.interiorModel.W.n = Q.n := mi_n
  have hend := S.hend
  have h6 := S.h6
  set d := x.edge - g₀ with hd
  have hxe : x.edge = g₀ + d := by omega
  have hxe' : x.edge = (g₀ + d) % C.model.W.n := by
    rw [str_cmn S, auto Nat.mod_eq_of_lt]; omega
  have htr : trP Q.n u₀ g₀ x = ⟨(u₀ + d) % Q.interiorModel.W.n, x.hgt⟩ := by
    grind [trP]
  have hpar : Q.interiorModel.param Q (trP Q.n u₀ g₀ x) = C.model.param Q x := by
    rcases hlt with hlt | hpz
    · rw [htr, auto param_agree (M := Q.interiorModel) S.agree Q (d := d)
          _ x.hgt, ← hxe']
    · rw [hpz]
      -- the end of the stretch: both parameters vanish
      rcases Nat.eq_zero_or_pos x.hgt with h0 | h0
      · grind [Model.param]
      obtain ⟨h'⟩ : ∃ h', x.hgt = h' + 1 := ⟨x.hgt - 1, by omega⟩
      have hnh := cm_nh (show C.P.DistinctHeights by grind [Stretch.hCP, Stretch.hD]) (e := x.edge) (by omega) (by omega)
      have hva : Q.interiorModel.wa ((u₀ + d) % Q.interiorModel.W.n) =
          C.model.wa x.edge := by
        exact (auto S.agree d).trans (congrArg _ hxe'.symm)
      rw [htr]
      grind [Model.param]
  refine ⟨hpar, ⟨by rw [hpar]; exact hx.1, by rw [hpar]; exact hx.2.1, hx.2.2⟩, by
      exact Nat.mod_lt _ (by have := S.hn; omega), ?_⟩
  -- the point
  rcases hlt with hlt | hpz
  · rw [htr, auto pos_agree (M := Q.interiorModel) S.agree Q (d := d)
        _ x.hgt, ← hxe']
  · unfold Model.pos
    rw [hpar, hpz, lerp_zero, lerp_zero, htr]
    exact (auto S.agree d).trans (congrArg _ hxe'.symm)

include S in
/-- The interior key of a translated position. -/
theorem trP_key :
    Q.interiorModel.key Q (trP Q.n u₀ g₀ x) =
      (((u₀ + (x.edge - g₀)) % Q.n : ℕ)) + C.model.param Q x := by
  grind [trP, trP_spec, Model.key]

end

include S in
/-- **Arcs between translated positions** have the same point set and weight. -/
theorem trP_arc (hx : C.model.ProperPos Q Q.n x)
    (hy : C.model.ProperPos Q Q.n y) (hx0 : g₀ ≤ C.model.key Q x)
    (hy1 : C.model.key Q y ≤ g₀ + ℓ)
    (hxy : C.model.key Q x < C.model.key Q y) :
    Q.interiorModel.arcSet (Q.interiorModel.key Q (trP Q.n u₀ g₀ x))
        (Q.interiorModel.key Q (trP Q.n u₀ g₀ y)) =
      C.model.arcSet (C.model.key Q x) (C.model.key Q y) ∧
    Q.interiorModel.arcWt (Q.interiorModel.key Q (trP Q.n u₀ g₀ x))
        (Q.interiorModel.key Q (trP Q.n u₀ g₀ y)) =
      C.model.arcWt (C.model.key Q x) (C.model.key Q y) := by
  have hx1 : C.model.key Q x ≤ g₀ + ℓ := hxy.le.trans hy1
  have hy0 : g₀ ≤ C.model.key Q y := hx0.trans hxy.le
  obtain ⟨gx1, gx2, -⟩ := str_edge S hx hx0 hx1
  obtain ⟨gy1, gy2, gy3⟩ := auto str_edge
  have hcm := str_cmn S
  have hmi : Q.interiorModel.W.n = Q.n := mi_n
  have hiw : Q.interiorWalk.n = Q.n := Trans.iw_n
  have hend := S.hend
  have h6 := S.h6
  have hℓ := S.hℓ
  have hn := S.hn
  rw [auto trP_key, auto trP_key]
  set tx := C.model.param Q x with htx
  set ty := C.model.param Q y with hty
  have tx0 := hx.1
  have tx1 := hx.2.1
  have ty0 := hy.1
  have ty1 := hy.2.1
  simp only [key_eq] at hxy hx0 hy1 ⊢
  set dx := x.edge - g₀ with hdx
  set dy := y.edge - g₀ with hdy
  have hxe : x.edge = g₀ + dx := by omega
  have hye : y.edge = g₀ + dy := by omega
  have hdxy : dx ≤ dy := by
    have : (x.edge : ℝ) < y.edge + 1 := by linarith
    have : x.edge < y.edge + 1 := by exact_mod_cast this
    omega
  set e := dy - dx with he
  have hye' : y.edge = x.edge + e := by omega
  have hxyr : tx < e + ty := by
    have : e = (y.edge : ℝ) - x.edge := by rw [hye']; grind
    grind
  have hey : e + ty ≤ ℓ - dx := by
    have : e = (y.edge : ℝ) - x.edge := by rw [hye']; grind
    have : (x.edge : ℝ) = g₀ + dx := by exact_mod_cast hxe
    linarith
  have hmod : ((u₀ + dx) % Q.n + e) % Q.n = (u₀ + dy) % Q.n := by
    grind
  have hmodc : (x.edge + e) % C.model.W.n = y.edge := by
    rwd [← hye', hcm, Nat.mod_eq_of_lt]
  have hen : e + ty ≤ tx + Q.n := by
    have : (ℓ : ℝ) < Q.n := by exact_mod_cast hℓ
    grind
  have hu' : (u₀ + dx) % Q.n < Q.interiorModel.W.n := by rw [hmi]; exact auto Nat.mod_lt
  have hxe2 : x.edge < C.model.W.n := by omega
  constructor
  · -- the point sets
    have hb0 : 0 ≤ (((u₀ + dy) % Q.n : ℕ)) + ty := by positivity
    have hbn : (((u₀ + dy) % Q.n : ℕ)) + ty < Q.interiorModel.W.n := by
      have : (((u₀ + dy) % Q.n : ℕ) : ℝ) + 1 ≤ Q.n := by exact_mod_cast (auto Nat.mod_lt)
      grind
    rw [auto arcSet_eq_oset, hmi, ← hmod,
      auto len_key]
    have hb0' : 0 ≤ y.edge + ty := by positivity
    have hbn' : y.edge + ty < C.model.W.n := by
      have : (y.edge : ℝ) + 1 ≤ C.model.W.n := by
        exact_mod_cast (by omega)
      linarith
    rw [auto arcSet_eq_oset]
    have hlap' : e + ty ≤ tx + C.model.W.n := by
      rw [hcm]; push_cast
      have : ℓ < Q.n := by exact_mod_cast hℓ
      have : e ≤ ℓ := by grind
      have : (1 : ℝ) ≤ 2 * C.m + 7 - ℓ := by
        have : ((ℓ + 1 : ℕ)) ≤ ((2 * C.m + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        grind
      linarith
    have hl2 := len_key hxe2 tx1 ty0 hxyr hlap'
    rw [hmodc] at hl2
    rw [hl2]
    rw [show oset Q.interiorModel.W ((u₀ + dx) % Q.n) = oset Q.interiorWalk (u₀ + dx) by
        funext a b
        show oset Q.interiorWalk ((u₀ + dx) % Q.n) a b = _
        rw [← hiw]; exact oset_mod _ _ _ _, hxe, ← auto oset_shift, ← auto oset_shift]
    exact auto oset_congr S.agree
  · -- the weights
    have hkc : keyCeil e ty ≤ e + 1 := keyCeil_le_succ
    have hkc' : keyCeil e ty = e ∨ (keyCeil e ty = e + 1 ∧ 0 < ty) := by
      grind [keyCeil]
    have w1 := arcWt_off Q.interiorModel (by grind [Polygon.interiorModel]) le_rfl
      hu' (Nat.zero_le _) tx0 tx1 ty0 ty1 hxyr (by grind)
    rw [hmi, hmod] at w1
    have w2 := arcWt_off C.model (chain_counted C) (by omega)
      hxe2 (by omega) tx0 tx1 ty0 ty1 hxyr (by grind)
    grind


include S in
/-- **The interior walk agrees with the chain walk** at the translated position. -/
theorem trP_agree (hx : g₀ ≤ x.edge) (h : x.edge - g₀ + a + L' ≤ ℓ) :
    WalkAgree Q.interiorModel.W C.model.W (((trP Q.n u₀ g₀ x).edge + a) % Q.n)
      ((x.edge + a) % C.model.W.n) L' := by
  intro d hd
  have hmi : Q.interiorModel.W.n = Q.n := mi_n
  have := auto S.agree (x.edge - g₀ + a + d)
  have e1 : (((trP Q.n u₀ g₀ x).edge + a) % Q.n + d) % Q.n =
      (u₀ + (x.edge - g₀ + a + d)) % Q.n := by
    unfold trP; grind
  grind [Polygon.interiorModel]

theorem walkAgree_trans {A B C' : Polygon} (h₁ : WalkAgree A B a b L)
    (h₂ : WalkAgree B C' (b % B.n) c L) : WalkAgree A C' a c L := fun d hd => by
  rw [h₁ d hd, ← h₂ d hd, Nat.mod_add_mod]

include S in
/-- **The chain weight of an arc in the stretch** between two vertex positions. -/
theorem str_wt0 (hx : x.hgt = 0) (hy : y.hgt = 0) (hxy : x.edge < y.edge)
    (hx0 : g₀ ≤ x.edge) (hy1 : y.edge ≤ g₀ + ℓ) :
    C.model.arcWt (C.model.key Q x) (C.model.key Q y) = y.edge - x.edge := by
  have hcm := str_cmn S
  have hend := S.hend
  have h6 := S.h6
  rw [show C.model.key Q x = x.edge + 0 by
      grind [Model.key, Model.param], show C.model.key Q y = (((x.edge + (y.edge - x.edge)) % C.model.W.n : ℕ)) + 0 by
      rwd [key_eq, show x.edge + (y.edge - x.edge) = y.edge by omega,
        Nat.mod_eq_of_lt]
      grind [Model.param]]
  have hk : keyCeil (y.edge - x.edge) 0 = y.edge - x.edge := by grind [keyCeil]
  rw [auto arcWt_off C.model (chain_counted C) _ _
    _ le_rfl zero_lt_one le_rfl zero_lt_one
    (by have : 1 ≤ ((y.edge - x.edge : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith), hk]

include S in
/-- **`PieceWalk` along the stretch**: a kind-1 piece of the chain cutter inside the stretch is a
piece of the interior walk, its chain visited along the same vertices. -/
theorem trP_pieceWalk {s e : WPos} {Cα : Chain} (hpw : PieceWalk C.model Cα s e)
    (hwt : C.model.arcWt (C.model.key Q s) (C.model.key Q e) = Cα.m)
    (hse : C.model.key Q s < C.model.key Q e)
    (hs0 : g₀ ≤ C.model.key Q s) (he1 : C.model.key Q e ≤ g₀ + ℓ)
    (hvl : (∀ d, d ≤ Cα.m → C.model.W.vtx ((s.edge + d) % C.model.W.n) =
        Cα.vertex d) ∨
      (∀ d, d ≤ Cα.m → C.model.W.vtx ((s.edge + d) % C.model.W.n) =
        Cα.vertex (Cα.m - d))) :
    PieceWalk Q.interiorModel Cα (trP Q.n u₀ g₀ s) (trP Q.n u₀ g₀ e) ∧
      ((∀ d, d ≤ Cα.m → Q.interiorModel.W.vtx (((trP Q.n u₀ g₀ s).edge + d) %
          Q.interiorModel.W.n) = Cα.vertex d) ∨
        (∀ d, d ≤ Cα.m → Q.interiorModel.W.vtx (((trP Q.n u₀ g₀ s).edge + d) %
          Q.interiorModel.W.n) = Cα.vertex (Cα.m - d))) := by
  obtain ⟨hs, he, hsn, hee, g', hg', hw⟩ := hpw
  have hcm := str_cmn S
  have hmi : Q.interiorModel.W.n = Q.n := mi_n
  have hend := S.hend
  have hn := S.hn
  have ks : C.model.key Q s = s.edge := by
    grind [Model.key, Model.param]
  have ke : C.model.key Q e = e.edge := by
    grind [Model.key, Model.param]
  rw [ks, ke] at hse
  rw [ks] at hs0
  rw [ke] at he1
  have hs0' : g₀ ≤ s.edge := by exact_mod_cast hs0
  have he1' : e.edge ≤ g₀ + ℓ := by exact_mod_cast he1
  have hse' : s.edge < e.edge := by exact_mod_cast hse
  have hm : Cα.m = e.edge - s.edge := by grind [str_wt0]
  have hdiff : s.edge + Cα.m = e.edge := by omega
  have hA := trP_agree S hs0' (a := 0) (L' := Cα.m) (by omega)
  simp only [Nat.add_zero] at hA
  have hsl := Nat.mod_eq_of_lt hsn
  have hts : (trP Q.n u₀ g₀ s).edge < Q.n := by exact auto Nat.mod_lt
  have htsmod := Nat.mod_eq_of_lt hts
  rw [htsmod, hsl] at hA
  have hte : (trP Q.n u₀ g₀ e).edge = ((trP Q.n u₀ g₀ s).edge + Cα.m) % Q.interiorModel.W.n := by
    unfold trP; rw [hmi, Nat.mod_add_mod, ← hdiff, show u₀ + (s.edge - g₀) + Cα.m = u₀ + (s.edge + Cα.m - g₀) by
      omega]
  refine ⟨⟨hs, he, by omega, hte, g', hg', ?_⟩, ?_⟩
  · rcases hw with hw | ⟨L₁, h1, h2, h3, hw1, hw2⟩
    · grind [walkAgree_trans]
    · refine Or.inr ⟨L₁, h1, h2, h3, walkAgree_trans
        (fun d hd => auto hA d) (by grind), ?_⟩
      rw [hmi]
      refine walkAgree_trans (trP_agree S hs0' (a := L₁) (L' := Cα.m - L₁) (by omega)) ?_
      rw [Nat.mod_mod]
      omega
  · rcases hvl with hv | hv
    · left; intro d hd; rw [hA d hd]; grind
    · right; intro d hd; rw [hA d hd]; grind
