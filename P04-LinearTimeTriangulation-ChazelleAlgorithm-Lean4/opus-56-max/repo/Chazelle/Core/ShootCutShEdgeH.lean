module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShEdgeR

/-!
# WP-G, part 45: the segment machine `edgeH`

The decision tree of `edgeSel` on the RAM (see `ShootCutShEdgeR`).  `eqTree`: the ends at one
height; `neTree`: the ends at different heights, with `midTree` for the origin strictly between.
-/

namespace Chazelle.Core.ShootCut

open Machine Programs SignK SweepPrim

@[expose] public section

/-! ## The programs -/

variable {c c' : Config} {B dst e h p i A : ℕ} {q pU pV : Point}

/-- The ends at one height. -/
def eqTree : Stmt :=
  .ifLtN 140312 K1 cand0
    (aheadT 140270 140314 ;; .ifLtN 140314 K1 cand0
      (nearT 140316 ;; .ifLtN 140316 K1 (candFrom 140270 140263 140264)
        (candFrom 140281 140265 140266)))

/-- The point at the height of the origin, strictly inside the segment. -/
def xTree : Stmt :=
  .instr (.addN 140304 140236 K1) ;; ptLoad 140262 140304 140292 ;;
    aheadT 140292 140314 ;; .ifLtN 140314 K1 cand0 (candFrom 140292 140262 140304)

/-- The origin neither at the height of `U` nor at the one of `V`. -/
def midTree : Stmt :=
  hLess 140274 140234 140317 ;; hLess 140234 140285 140318 ;;
    hLess 140285 140234 140319 ;; hLess 140234 140274 140320 ;;
      .ifLtN 140317 K1 (.ifLtN 140319 K1 cand0 (.ifLtN 140320 K1 cand0 xTree))
        (.ifLtN 140318 K1 (.ifLtN 140319 K1 cand0 (.ifLtN 140320 K1 cand0 xTree)) xTree)

/-- The ends at different heights. -/
def neTree : Stmt :=
  .ifLtN 140312 K1
    (.ifLtN 140313 K1 midTree
      (aheadT 140281 140314 ;; .ifLtN 140314 K1 cand0 (candFrom 140281 140265 140266)))
    (aheadT 140270 140314 ;; .ifLtN 140314 K1 cand0 (candFrom 140270 140263 140264))

/-- **The segment machine.** -/
def edgeH : Stmt :=
  ptLoad 140263 140264 140270 ;; ptLoad 140265 140266 140281 ;;
    hEq 140274 140285 140311 ;; hEq 140234 140274 140312 ;;
      hEq 140234 140285 140313 ;; .ifLtN 140311 K1 neTree eqTree

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

/-! ## Frames -/

theorem PtRecB.keep {R : ℝ} (h : PtRecB P c B q R)
    (hk : agreesOn r c' c, B ≤ r → r < B + 11) : PtRecB P c' B q R := by
  obtain ⟨ax, hy, fr⟩ := h
  refine ⟨auto absRec_copy',
    auto hy.copy, fun h7 => ?_⟩
  obtain ⟨s, hs, hl, hv⟩ := auto fr
  exact ⟨s, auto NFLoc.symPtIn_copy, hl, hv⟩

theorem Bkb_bedge (hd : Bedge dst = true) (r : ℕ) (h : Bkb dst r = true) :
    Bedge r = true := by
  grind

/-! ## The ends at one height -/

/-- The walk position in `e`, `h` has the point `q`, is proper, on a walk edge. -/
def PosAt (P : Polygon) (C : Chain) (c : Config) (e h : ℕ) (q : Point) : Prop :=
  C.model.pos P.sheared ⟨c.nreg e, c.nreg h⟩ = q ∧
    C.model.ProperPos P.sheared P.n ⟨c.nreg e, c.nreg h⟩ ∧ c.nreg e < C.model.W.n

theorem PosAt.keep (hp : PosAt P C c e h q)
    (he : c'.nreg e = c.nreg e) (hh : c'.nreg h = c.nreg h) : PosAt P C c' e h q := by
  grind [PosAt]

theorem ne_of_seg {U V z X : Point} (hz : z ∉ seg U V) (hX : X ∈ seg U V) (hy : z.2 = X.2) :
    X.1 ≠ z.1 := by grind

set_option hygiene false

local macro "obtain_c_11" : tactic => `(tactic| (
    obtain ⟨c', k, ex, hk, ca, f⟩ := cand0_exec (P := P) (C := C) c₁ w₁
      (hc.2 (by norm_num))))

local macro "have_fe₁" : tactic => `(tactic| (
    have fe₁ : FrameB Bedge c c₁ := (by grind)))

theorem eqTree_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (rU : PtRecB P c 140270 pU C.radius) (rV : PtRecB P c 140281 pV C.radius)
    (pU' : PosAt P C c 140263 140264 pU) (pV' : PosAt P C c 140265 140266 pV)
    (hUV : pU.2 = pV.2) (b12 : BitIs c 140312 (z.2 = pU.2)) (hz : z ∉ seg pU pV) :
    runs P W eqTree c 600 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
      FrameB Bedge c c' := by
  have_hW_2
  have hc := auto edge_cand (X := pU) E.hσ
  unfold eqTree
  by_cases t0 : c.nreg 140312 < c.nreg K1
  · have hzU : ¬ z.2 = pU.2 := fun h => by have := b12.2.2 h; rw [E.k1] at t0; omega
    rw [show edgeSel _ _ _ _ _ _ _ _ = 0 by grind [edgeSel]] at hc
    obtain ⟨c', k, ex, hk, ca, f⟩ := cand0_exec (P := P) (C := C) c hw
      (hc.2 (by norm_num))
    exact ⟨c', _, .ifLtN_true t0 ex, by omega, ca, f⟩
  have hzU := b12.2.1 (by have := b12.1; rw [E.k1] at t0; omega)
  obtain ⟨c₁, k₁, e₁, hk₁, a₁, f₁⟩ := auto aheadT_exec c hw E (dst := 140314)
    _ _ rU.1 (ne_of_seg hz (U_mem_seg pU pV) hzU)
  have E₁ := auto E.frame
  have kp : agreesOn r c₁ c, 140260 ≤ r → r < 140300 → r ≠ 140314 := by grind
  have rU₁ := rU.keep fun r h1 h2 => auto kp r
  have rV₁ := rV.keep fun r h1 h2 => auto kp r
  have_fe₁
  have w₁ := e₁.wb_right
  have t0' := t0
  by_cases t1 : c₁.nreg 140314 < c₁.nreg K1
  · have hA : ¬ 0 < σ * (pU.1 - z.1) := fun h => by
      have := a₁.2.2 h; rw [E₁.k1] at t1; omega
    rw [show edgeSel _ _ _ _ _ _ _ _ = 0 by grind [edgeSel]] at hc
    obtain_c_11
    exact ⟨c', _, .ifLtN_false t0' (e₁ ;; .ifLtN_true t1 ex), by omega, ca, fe₁.trans f⟩
  have hA := a₁.2.1 (by have := a₁.1; rw [E₁.k1] at t1; omega)
  obtain ⟨c₂, k₂, e₂, hk₂, a₂, f₂⟩ := auto nearT_exec c₁ w₁ E₁ (dst := 140316) _
    rU₁.1 rV₁.1
  have E₂ := auto E₁.frame
  have kp₂ : agreesOn r c₂ c₁, 140260 ≤ r → r < 140300 → r ≠ 140316 :=
    by grind
  have rU₂ := rU₁.keep fun r h1 h2 => auto kp₂ r
  have rV₂ := rV₁.keep fun r h1 h2 => auto kp₂ r
  have pU₂ := (pU'.keep (auto kp)
      (auto kp)).keep (auto kp₂)
    (auto kp₂)
  have pV₂ := (pV'.keep (auto kp)
      (auto kp)).keep (auto kp₂)
    (auto kp₂)
  have fe₂ : FrameB Bedge c₁ c₂ := by grind
  have w₂ := e₂.wb_right
  have t1' := t1
  by_cases t2 : c₂.nreg 140316 < c₂.nreg K1
  · have hn : σ * pU.1 ≤ σ * pV.1 := by
      by_contra h; have := a₂.2.2 h; rw [E₂.k1] at t2; omega
    rw [show edgeSel _ _ _ _ _ _ _ _ = 1 by grind [edgeSel]] at hc
    obtain ⟨c', k, ex, hk, ca, f⟩ := auto candFrom_exec c₂ w₂
      _ _ _
      _ rU₂.1 (hc.1 rfl) pU₂.2.1 pU₂.2.2 (by rw [pU₂.1, hzU])
    exact ⟨c', _, .ifLtN_false t0' (e₁ ;; .ifLtN_false t1' (e₂ ;; .ifLtN_true t2 ex)),
      by omega, ca, by grind⟩
  have hn := a₂.2.1 (by have := a₂.1; rw [E₂.k1] at t2; omega)
  rw [show edgeSel _ _ _ _ _ _ _ _ = 2 by grind [edgeSel]] at hc
  obtain ⟨c', k, ex, hk, ca, f⟩ := auto candFrom_exec c₂ w₂
    _ _ _
    _ rV₂.1 (hc.1 rfl) pV₂.2.1 pV₂.2.2 (by rw [pV₂.1, hzU, hUV])
  exact ⟨c', _, .ifLtN_false t0' (e₁ ;; .ifLtN_false t1' (e₂ ;; .ifLtN_false t2 ex)),
    by omega, ca, by grind⟩

/-! ## The point at the height of the origin -/

/-- A step framed by `Bkb dst` keeps the environment. -/
theorem ShEnv.bkb (E : ShEnv P W H C z σ c) (hd : Bedge dst = true)
    (f : FrameB (Bkb dst) c c') : ShEnv P W H C z σ c' :=
  auto E.frame

theorem xTree_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (h62 : c.nreg 140262 = p) (h36 : c.nreg 140236 = i)
    (hq : C.model.pos P.sheared ⟨p, i + 1⟩ ∈ seg pU pV)
    (hqy : (C.model.pos P.sheared ⟨p, i + 1⟩).2 = z.2)
    (hpp : C.model.ProperPos P.sheared P.n ⟨p, i + 1⟩) (hpn : p < C.model.W.n)
    (hqR : |(C.model.pos P.sheared ⟨p, i + 1⟩).2| < C.radius)
    (hUV : pU.2 ≠ pV.2) (hz : z ∉ seg pU pV) (hroom : c.nreg ALLOC + 15800 ≤ W) :
    runs P W xTree c 16200 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
      FrameB Bedge c c' := by
  have_hW_2
  have hin : i + 1 ≤ P.n := hpp.2.2
  have e₁ := Exec.addN (P := P) hw 140304 140236 K1 (by rw [h36, E.k1]; omega)
  set c₁ := { c with nreg := upd c.nreg 140304 (c.nreg 140236 + c.nreg K1) } with hc₁
  have g₁ : keeps c₁ c [140304] := by grind
  have_fe₁
  have E₁ := E.frame fe₁ Bedge_env
  have q04 : c₁.nreg 140304 = i + 1 := by rw [hc₁]; simp [h36, E.k1]
  have q62 : c₁.nreg 140262 = p := by grind
  obtain ⟨c₂, k₂, e₂, hk₂, r₂, f₂⟩ := auto ptLoad_exec c₁ e₁.wb_right E₁ (e := 140262)
    (h := 140304) (B := 140292)
  rw [q62, q04] at r₂
  obtain ⟨c₃, k₃, e₃, hk₃, a₃, f₃⟩ := auto aheadT_exec c₂ e₂.wb_right (auto E₁.frame)
    (dst := 140314) _ _ r₂.1 (ne_of_seg hz hq hqy.symm)
  have fe₃ : FrameB Bedge c₂ c₃ := FrameB.wk f₃ ((by grind))
  have hc := auto seg_at E.hσ
  have w₃ := e₃.wb_right
  unfold xTree
  by_cases t : c₃.nreg 140314 < c₃.nreg K1
  · rw [ite_eq_right fun h => by
        have := a₃.2.2 h; grind] at hc
    obtain ⟨c', k, ex, hk, ca, f⟩ := cand0_exec (P := P) (C := C) c₃ w₃
      (hc.2 (by norm_num))
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; .ifLtN_true t ex, by omega, ca,
      ((fe₁.trans (by grind)).trans fe₃).trans f⟩
  · rw [ite_eq_left (a₃.2.1 (by have := a₃.1; grind))] at hc
    obtain ⟨c', k, ex, hk, ca, f⟩ := auto candFrom_exec c₃ w₃
      _ (e := 140262) (h := 140304) _ _
      _ (r₂.keep fun r h1 h2 => auto (show ∀ r, 140260 ≤ r → r < 140310 → c₃.nreg r = c₂.nreg r by grind) r).1 (hc.1 rfl)
    exact ⟨c', _, e₁ ;; e₂ ;; e₃ ;; .ifLtN_false t ex, by omega, ca,
      ((fe₁.trans (by grind)).trans fe₃).trans f⟩

/-! ## The origin strictly inside the heights -/

/-- The geometry of the segment on the walk edge `p`. -/
def SegGeo (C : Chain) (p : ℕ) (pU pV : Point) : Prop :=
  p < C.model.W.n ∧ ∃ α β, 0 ≤ α ∧ α ≤ β ∧ β ≤ 1 ∧
    pU = Chazelle.Geometry.lerp (C.model.wa p) (C.model.wb p) α ∧
    pV = Chazelle.Geometry.lerp (C.model.wa p) (C.model.wb p) β

theorem midTree_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (rU : PtRecB P c 140270 pU C.radius)
    (rV : PtRecB P c 140281 pV C.radius) (h62 : c.nreg 140262 = p)
    (geo : SegGeo C p pU pV) (hUV : pU.2 ≠ pV.2) (hzU : z.2 ≠ pU.2) (hzV : z.2 ≠ pV.2)
    (hz : z ∉ seg pU pV) (hroom : c.nreg ALLOC + 15800 ≤ W) :
    runs P W midTree c 17300 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
      FrameB Bedge c c' := by
  have step : ∀ c₀ dst, WordsBounded W c₀ → ShEnv P W H C z σ c₀ →
      PtRecB P c₀ 140270 pU C.radius → PtRecB P c₀ 140281 pV C.radius →
      c₀.nreg 140262 = p → c₀.nreg ALLOC = c.nreg ALLOC → 140317 ≤ dst → dst < 140321 →
      ∀ a b ya yb, (a = 140274 ∨ a = 140234 ∨ a = 140285) → (b = 140274 ∨ b = 140234 ∨ b = 140285) →
      HRecS P c₀ a ya C.radius → HRecS P c₀ b yb C.radius →
      runs P W (hLess a b dst) c₀ 250 c₁, BitIs c₁ dst (ya < yb) ∧
        FrameB (Bkb dst) c₀ c₁ ∧ ShEnv P W H C z σ c₁ ∧ PtRecB P c₁ 140270 pU C.radius ∧
        PtRecB P c₁ 140281 pV C.radius ∧ c₁.nreg 140262 = p ∧ c₁.nreg ALLOC = c.nreg ALLOC ∧
        agreesOn r c₁ c₀, r ≠ dst → 140262 ≤ r → r < 140330 :=
    fun c₀ dst hw₀ E₀ rU₀ rV₀ h62₀ hA₀ hd1 hd2 a b ya yb ha hb hA hB => by
      obtain ⟨c₁, k, ex, hk, bt, f⟩ := auto hLess_exec E₀.hG (by have := E.hW; grind) c₀ hw₀ (dst := dst)
        _ _ _ E₀.k1 C.radius_pos hA hB
      exact ⟨c₁, k, ex, hk, bt, f, auto E₀.bkb _ f,
        auto rU₀.keep,
        auto rV₀.keep,
        by grind⟩
  obtain ⟨c₁, k₁, e₁, hk₁, b17, f₁, E₁, rU₁, rV₁, q₁, a₁, kp₁⟩ := auto step c 140317 hw E rU rV h62 rfl
    le_rfl _ 140274 140234 _ _ (Or.inl rfl) _ rU.2.1 E.oy
  obtain ⟨c₂, k₂, e₂, hk₂, b18, f₂, E₂, rU₂, rV₂, q₂, a₂, kp₂⟩ := auto step c₁ 140318 e₁.wb_right E₁ rU₁
    rV₁ q₁ a₁ _ _ 140234 140285 _ _ _
    _ E₁.oy rV₁.2.1
  obtain ⟨c₃, k₃, e₃, hk₃, b19, f₃, E₃, rU₃, rV₃, q₃, a₃, kp₃⟩ := auto step c₂ 140319 e₂.wb_right E₂ rU₂
    rV₂ q₂ a₂ _ _ 140285 140234 _ _ _
    _ rV₂.2.1 E₂.oy
  obtain ⟨c₄, k₄, e₄, hk₄, b20, f₄, E₄, rU₄, rV₄, q₄, a₄⟩ := auto step c₃ 140320 e₃.wb_right E₃ rU₃
    rV₃ q₃ a₃ _ _ 140234 140274 _ _ _
    (Or.inl rfl) E₃.oy rU₃.2.1
  -- the bits survive
  have b17' : BitIs c₄ 140317 (pU.2 < z.2) :=
    auto ((b17.of_eq (auto kp₂)).of_eq
      (auto kp₃)).of_eq
  have b18' : BitIs c₄ 140318 (z.2 < pV.2) :=
    auto (b18.of_eq (auto kp₃)).of_eq
  have b19' : BitIs c₄ 140319 (pV.2 < z.2) :=
    auto b19.of_eq
  have fe :=
    (((FrameB.wk f₁ (Bkb_bedge (by decide))).trans (FrameB.wk f₂ (Bkb_bedge (by decide)))).trans
      (FrameB.wk f₃ (Bkb_bedge (by decide)))).trans (FrameB.wk f₄ (Bkb_bedge (by decide)))
  have hpre : ∀ {s : Stmt} {c' : Config} {k : ℕ}, Exec P W s c₄ c' k →
      Exec P W (hLess 140274 140234 140317 ;; hLess 140234 140285 140318 ;;
        hLess 140285 140234 140319 ;; hLess 140234 140274 140320 ;; s) c c'
        (k₁ + (k₂ + (k₃ + (k₄ + k)))) := fun ex => e₁ ;; e₂ ;; e₃ ;; e₄ ;; ex
  obtain ⟨hpn, α, β, hα, hαβ, hβ, hpU, hpV⟩ := geo
  have xcase : (pU.2 < z.2 ∧ z.2 < pV.2) ∨ (pV.2 < z.2 ∧ z.2 < pU.2) →
      runs P W xTree c₄ 16200 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
        FrameB Bedge c₄ c' := fun hmid => by
    have bU := rU.2.1.bounds C.radius_pos
    have bV := rV.2.1.bounds C.radius_pos
    -- the origin is at the height of a vertex of `Q`
    obtain ⟨-, hzR, -, hi, hzi⟩ : c₄.nreg 140234 = 1 ∧ |z.2| < C.radius ∧
        c₄.nreg (140234 + 1) = 0 ∧ c₄.nreg (140234 + 2) < P.n ∧
        z.2 = (P.sheared.vtx (c₄.nreg (140234 + 2))).2 := by
      rcases E₄.oy with ⟨_, h⟩ | ⟨_, h⟩ | h
      all_goals grind
    set i := c₄.nreg (140234 + 2) with hi_def
    have hm := mid_pos C.model P.sheared hα hαβ hβ (by rw [← hpU, ← hpV, ← hzi]; omega)
    rw [← hpU, ← hpV] at hm
    obtain ⟨hmem, hy, hp0, hp1⟩ := hm
    exact auto xTree_exec c₄ e₄.wb_right E₄ q₄ rfl hmem _
      ⟨hp0.le, hp1, by grind⟩
  have ocase : ¬ ((pU.2 < z.2 ∧ z.2 < pV.2) ∨ (pV.2 < z.2 ∧ z.2 < pU.2)) →
      runsEq P W cand0 c₄ 1 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
        FrameB Bedge c₄ c' := fun hmid => by
    refine cand0_exec c₄ e₄.wb_right ((seg_out (x := 0) ?_).2 (by norm_num))
    rintro ⟨h1, h2⟩
    apply hmid
    rcases le_total pU.2 pV.2 with h | h
    · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
      exact Or.inl ⟨lt_of_le_of_ne h1 (Ne.symm hzU), lt_of_le_of_ne h2 hzV⟩
    · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
      exact Or.inr ⟨lt_of_le_of_ne h1 (Ne.symm hzV), lt_of_le_of_ne h2 hzU⟩
  have k1 := E₄.k1
  unfold midTree
  -- the tree
  have T2 : (¬ (pU.2 < z.2 ∧ z.2 < pV.2)) → runs P W (.ifLtN 140319 K1 cand0
      (.ifLtN 140320 K1 cand0 xTree)) c₄ 16210 c',
    CandAt P C c' 140220 (seg pU pV) z σ ∧ FrameB Bedge c₄ c' := fun hn => by
    by_cases t19 : c₄.nreg 140319 < c₄.nreg K1
    · have h19 : ¬ pV.2 < z.2 := fun h => by have := b19'.2.2 h; omega
      obtain ⟨c', k, ex, hk, ca, f⟩ := ocase (by tauto)
      exact ⟨c', _, .ifLtN_true t19 ex, by omega, ca, f⟩
    have h19 := b19'.2.1 (by have := b19'.1; omega)
    by_cases t20 : c₄.nreg 140320 < c₄.nreg K1
    · have h20 : ¬ z.2 < pU.2 := fun h => by have := b20.2.2 h; omega
      obtain ⟨c', k, ex, hk, ca, f⟩ := ocase (by tauto)
      exact ⟨c', _, .ifLtN_false t19 (.ifLtN_true t20 ex), by omega, ca, f⟩
    have h20 := b20.2.1 (by have := b20.1; omega)
    obtain ⟨c', k, ex, hk, ca, f⟩ := auto xcase
    exact ⟨c', _, .ifLtN_false t19 (.ifLtN_false t20 ex), by omega, ca, f⟩
  by_cases t17 : c₄.nreg 140317 < c₄.nreg K1
  · have h17 : ¬ pU.2 < z.2 := fun h => by have := b17'.2.2 h; omega
    obtain ⟨c', k, ex, hk, ca, f⟩ := auto T2
    exact ⟨c', _, hpre (.ifLtN_true t17 ex), by omega, ca, fe.trans f⟩
  by_cases t18 : c₄.nreg 140318 < c₄.nreg K1
  · obtain ⟨c', k, ex, hk, ca, f⟩ := T2 fun h => (fun h => by have := b18'.2.2 h; omega) h.2
    exact ⟨c', _, hpre (.ifLtN_false t17 (.ifLtN_true t18 ex)), by omega, ca, fe.trans f⟩
  obtain ⟨c', k, ex, hk, ca, f⟩ := xcase (Or.inl ⟨b17'.2.1 (by have := b17'.1; omega), b18'.2.1 (by have := b18'.1; omega)⟩)
  exact ⟨c', _, hpre (.ifLtN_false t17 (.ifLtN_false t18 ex)), by omega, ca, fe.trans f⟩

/-! ## The ends at different heights -/

/-- The answer at an end of the segment at the height of the origin. -/
theorem endCase_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (hq : q ∈ seg pU pV) (hqz : q.2 = z.2) (hUV : pU.2 ≠ pV.2)
    (hz : z ∉ seg pU pV) (hA : 140262 ≤ A ∧ A + 11 ≤ 140310) (he : 140262 ≤ e ∧ e < 140270)
    (hh : 140262 ≤ h ∧ h < 140270) (rq : PtRecB P c A q C.radius) (pq : PosAt P C c e h q) :
    runs P W (aheadT A 140314 ;; .ifLtN 140314 K1 cand0 (candFrom A e h)) c 270 c',
      CandAt P C c' 140220 (seg pU pV) z σ ∧ FrameB Bedge c c' := by
  have_hW_2
  obtain ⟨c₁, k₁, e₁, hk₁, a₁, f₁⟩ := auto aheadT_exec c hw E (dst := 140314)
    _ _ rq.1 (ne_of_seg hz hq hqz.symm)
  have E₁ := E.bkb (by decide) f₁
  have kp : agreesOn r c₁ c, 140262 ≤ r → r < 140310 := by grind
  have pq₁ := pq.keep (auto kp e) (auto kp h)
  have_fe₁
  have hc := auto seg_at E.hσ
  have w₁ := e₁.wb_right
  by_cases t : c₁.nreg 140314 < c₁.nreg K1
  · rw [ite_eq_right fun h => by
        have := a₁.2.2 h; rw [E₁.k1] at t; omega] at hc
    obtain_c_11
    exact ⟨c', _, e₁ ;; .ifLtN_true t ex, by omega, ca, fe₁.trans f⟩
  · rw [ite_eq_left (a₁.2.1 (by have := a₁.1; rw [E₁.k1] at t; omega))] at hc
    obtain ⟨c', k, ex, hk, ca, f⟩ := auto candFrom_exec c₁ w₁
      _ _ _ _ (rq.keep fun r h1 h2 => auto kp r).1 (hc.1 rfl)
      pq₁.2.1 pq₁.2.2 (by rw [pq₁.1, ← hqz])
    exact ⟨c', _, e₁ ;; .ifLtN_false t ex, by omega, ca, fe₁.trans f⟩

theorem neTree_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (rU : PtRecB P c 140270 pU C.radius)
    (rV : PtRecB P c 140281 pV C.radius) (pU' : PosAt P C c 140263 140264 pU)
    (pV' : PosAt P C c 140265 140266 pV) (h62 : c.nreg 140262 = p) (geo : SegGeo C p pU pV)
    (hUV : pU.2 ≠ pV.2) (b12 : BitIs c 140312 (z.2 = pU.2)) (b13 : BitIs c 140313 (z.2 = pV.2))
    (hz : z ∉ seg pU pV) (hroom : c.nreg ALLOC + 15800 ≤ W) :
    runs P W neTree c 17400 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
      FrameB Bedge c c' := by
  have k1 := E.k1
  unfold neTree
  by_cases t12 : c.nreg 140312 < c.nreg K1
  · by_cases t13 : c.nreg 140313 < c.nreg K1
    · obtain ⟨c', k, ex, hk, ca, f⟩ := midTree_exec c hw E rU rV h62 geo hUV (fun h => by have := b12.2.2 h; omega) (fun h => by have := b13.2.2 h; omega) hz hroom
      exact ⟨c', _, .ifLtN_true t12 (.ifLtN_true t13 ex), by omega, ca, f⟩
    obtain ⟨c', k, ex, hk, ca, f⟩ := auto endCase_exec c hw E (V_mem_seg pU pV) (b13.2.1 (by have := b13.1; omega)).symm hUV hz _ _ _ rV pV'
    exact ⟨c', _, .ifLtN_true t12 (.ifLtN_false t13 ex), by omega, ca, f⟩
  obtain ⟨c', k, ex, hk, ca, f⟩ := auto endCase_exec c hw E (U_mem_seg pU pV) (b12.2.1 (by have := b12.1; omega)).symm hUV hz _ _ _ rU pU'
  exact ⟨c', _, .ifLtN_false t12 ex, by omega, ca, f⟩

/-! ## The segment machine -/

/-- The input of the segment machine: an end position, proper, and a box vertex or strictly
inside the height range of the box. -/
def EndIn (P : Polygon) (C : Chain) (c : Config) (e h : ℕ) (q : Point) : Prop :=
  PosAt P C c e h q ∧ (c.nreg h = 0 ∨ |q.2| < C.radius)

theorem edgeH_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (iU : EndIn P C c 140263 140264 pU) (iV : EndIn P C c 140265 140266 pV)
    (h62 : c.nreg 140262 = p) (geo : SegGeo C p pU pV) (hz : z ∉ seg pU pV)
    (hroom : c.nreg ALLOC + 50000 ≤ W) :
    runs P W edgeH c 50000 c', CandAt P C c' 140220 (seg pU pV) z σ ∧
      FrameB Bedge c c' := by
  obtain ⟨⟨pUe, pUp, pUn⟩, pUy⟩ := iU
  obtain ⟨c₁, k₁, e₁, hk₁, rU₁, f₁⟩ := auto ptLoad_exec c hw E
    (B := 140270) _ _ _ pUn pUp
  rw [pUe] at rU₁
  have_fe₁
  have E₁ := E.frame fe₁ Bedge_env
  have kp₁ : agreesOn r c₁ c, 140262 ≤ r → r < 140270 := by grind
  have_hA₁
  -- `V`
  obtain ⟨⟨pVe, pVp⟩, pVy⟩ := iV
  obtain ⟨c₂, k₂, e₂, hk₂, rV₂, f₂⟩ := auto ptLoad_exec c₁ e₁.wb_right E₁ (e := 140265)
    (h := 140266) (B := 140281)
  rwd [kp₁, kp₁, pVe] at rV₂
  have_hA₂
  have rU₂ := rU₁.keep fun r h1 h2 => auto (show ∀ r, 140262 ≤ r → r < 140281 → c₂.nreg r = c₁.nreg r by grind) r
  have hEqStep : ∀ c₀ (a b dst) (ya yb), WordsBounded W c₀ →
      ShEnv P W H C z σ c₀ → 140311 ≤ dst → dst < 140314 → HRecS P c₀ a ya C.radius →
      HRecS P c₀ b yb C.radius →
      runs P W (hEq a b dst) c₀ 20 c₁, BitIs c₁ dst (ya = yb) ∧
        keeps c₁ c₀ [dst] ∧ FrameB Bedge c₀ c₁ ∧ ShEnv P W H C z σ c₁ :=
    fun c₀ a b dst ya yb hw₀ E₀ hd1 hd2 hA hB => by
      obtain ⟨c₁, k, ex, hk, bt, hc⟩ := auto hEq_exec E₀.hG _ c₀ hw₀ (dst := dst) E₀.k1 C.radius_pos hA hB
      have fr : FrameB Bedge c₀ c₁ := by
        rw [hc]; grind
      exact ⟨c₁, k, ex, hk, bt, fun r hr => by rw [hc]; grind, fr, E₀.frame fr Bedge_env⟩
  obtain ⟨c₃, k₃, e₃, hk₃, b11, kp₃, fe₃, E₃⟩ := auto hEqStep c₂ 140274 140285 140311 _ _ e₂.wb_right
    (auto E₁.frame) le_rfl _ rU₂.2.1 rV₂.2.1
  have rU₃ := rU₂.keep fun r h1 h2 => auto kp₃ r
  obtain ⟨c₄, k₄, e₄, hk₄, b12, kp₄, fe₄, E₄⟩ := auto hEqStep c₃ 140234 140274 140312 _ _ e₃.wb_right
    E₃ _ _ E₃.oy rU₃.2.1
  have rV₄ := (rV₂.keep fun r h1 h2 => auto kp₃ r).keep fun r h1 h2 => auto kp₄ r
  obtain ⟨c₅, k₅, e₅, hk₅, b13, kp₅, fe₅, E₅⟩ := auto hEqStep c₄ 140234 140285 140313 _ _ e₄.wb_right
    E₄ _ _ E₄.oy rV₄.2.1
  have rU₅ := (rU₃.keep fun r h1 h2 => auto kp₄ r).keep fun r h1 h2 => auto kp₅ r
  have rV₅ := rV₄.keep fun r h1 h2 => auto kp₅ r
  have kk : agreesOn r c₅ c₂, 140262 ≤ r → r < 140270 := by grind
  have pU₅ := (show PosAt P C c₂ 140263 140264 pU by
      grind [PosAt]).keep (auto kk) (auto kk)
  have pV₅ := (show PosAt P C c₂ 140265 140266 pV by
      grind [PosAt]).keep (auto kk) (auto kk)
  have b11' : BitIs c₅ 140311 (pU.2 = pV.2) :=
    auto (b11.of_eq (auto kp₄)).of_eq
  have fe := (((fe₁.trans (by grind)).trans fe₃).trans fe₄).trans fe₅
  have hpre : ∀ {s : Stmt} {c' : Config} {k : ℕ}, Exec P W s c₅ c' k →
      Exec P W (ptLoad 140263 140264 140270 ;; ptLoad 140265 140266 140281 ;;
        hEq 140274 140285 140311 ;; hEq 140234 140274 140312 ;;
          hEq 140234 140285 140313 ;; s) c c' (k₁ + (k₂ + (k₃ + (k₄ + (k₅ + k))))) :=
    fun ex => e₁ ;; e₂ ;; e₃ ;; e₄ ;; e₅ ;; ex
  unfold edgeH
  by_cases t11 : c₅.nreg 140311 < c₅.nreg K1
  · obtain ⟨c', k, ex, hk, ca, f⟩ := auto neTree_exec c₅ e₅.wb_right E₅ rU₅ rV₅ pU₅ pV₅ _ geo (fun h => by have := b11'.2.2 h; rw [E₅.k1] at t11; omega) (auto b12.of_eq)
    exact ⟨c', _, hpre (.ifLtN_true t11 ex), by omega, ca, fe.trans f⟩
  · obtain ⟨c', k, ex, hk, ca, f⟩ := eqTree_exec c₅ e₅.wb_right E₅ rU₅ rV₅ pU₅ pV₅ (b11'.2.1 (by have := b11'.1; rw [E₅.k1] at t11; omega)) (auto b12.of_eq) hz
    exact ⟨c', _, hpre (.ifLtN_false t11 ex), by omega, ca, fe.trans f⟩
