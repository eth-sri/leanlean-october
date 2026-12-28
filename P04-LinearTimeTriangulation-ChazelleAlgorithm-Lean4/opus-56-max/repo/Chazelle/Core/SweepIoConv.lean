module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoLHit5

/-!
# The sweep RAM (WP-D), answers: positions of the chain models in the model of `C`

A walk position of the model `M₁` of `C₁` (or `M₂` of `C₂`) that is a point of the chain or of a
vertical side of the box is converted to a walk position of the model `M` of `C = J.whole` with
the same point (`convVal`, `conv_pos`):

* on a vertical side of the box (edges `1`, `3`) the boxes agree (`boxTwin_pos`);
* the start of the up-slit edge (the top of the chain, parameter `0`) is the tour vertex `6`;
* a tour edge is mapped by the correspondence of its side (`corrL_sidePt`, `corrR_sidePt`):
  offset `d₂` from the base `g'` of the side model, inverse of `dq`, and the edge `(g + d) mod n`
  of `M`.

`convS b nr pe po` computes it on the RAM from the constants of the correspondence
(`sw 40 … 44` right, `sw 45 … 49` left; `b` their base) and the walk length `nr` of the side model.
-/

namespace Chazelle.Core.SweepIo

open Machine Machine.Stmt Programs SweepRam SweepPrim WalkEmbed
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {p p' h m τ L1 L2 δ x g d n g' e b nr pe po : ℕ} {M M' : Model}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-! ## The mathematics -/

/-- Agreeing walk points give agreeing edge ends. -/
theorem wab_of_sidePt {W W' : Polygon} (h : ∀ t, W.sidePt p t = W'.sidePt p' t) :
    W.vtx p = W'.vtx p' ∧ W.vtx ((p + 1) % W.n) = W'.vtx ((p' + 1) % W'.n) := by
  constructor
  · have := h 0; grind [Polygon.sidePt]
  · have := h 1; grind [Polygon.sidePt]

/-- Positions on edges with the same ends have the same parameter and point. -/
theorem param_pos_of_wab (ha : M.wa p = M'.wa p')
    (hb : M.wb p = M'.wb p') (Q : Polygon) (h : ℕ) :
    M.param Q ⟨p, h⟩ = M'.param Q ⟨p', h⟩ ∧ M.pos Q ⟨p, h⟩ = M'.pos Q ⟨p', h⟩ := by
  grind [Model.pos, Model.param]

/-- **A side of a junction for the conversion**: the side model `M'` of the chain `C'`, the
constants of its correspondence with the model `M` of `C` (with the three cases of the lengths),
and the agreement of the vertical box sides. -/
structure SideConv (M M' : Model) (C' : Chain) (g g' L1 L2 δ : ℕ) : Prop where
  hM' : M' = C'.model
  hτ : ∃ τ, g' = 6 + τ ∧ τ < 2 * C'.m ∧ ((L1 = 2 * C'.m + 7 ∧ L2 = 0 ∧ δ = 0) ∨
    (τ = 0 ∧ L1 = 2 * C'.m ∧ L2 = 0 ∧ δ = 0) ∨ (0 < τ ∧ L1 = 2 * C'.m - τ ∧ L2 = τ ∧ δ = 7))
  hg : g < M.W.n
  hMn : 6 < M.W.n
  hL : L1 + L2 ≤ M.W.n
  corr : ∀ d, d < L1 + L2 → ∀ t,
    M.W.sidePt ((g + d) % M.W.n) t = M'.W.sidePt ((g' + Sweep.dq L1 δ d) % M'.W.n) t
  box : ∀ e, (e = 1 ∨ e = 3) → M.wa e = M'.wa e ∧ M.wb e = M'.wb e

section
variable (J : Merge.Junction) (hP : J.P.Simple)
include hP

/-- The side of `C₂`. -/
theorem sideConvR :
    SideConv J.whole.model J.right.model J.right (6 + J.whole.tpos J.m₁)
      (6 + J.right.tpos 0) J.rL1 J.rL2 J.rδ := by
  have hC := Sweep.corr_right0 J hP (Set.empty_subset _) Set.finite_empty
  have hτ := tpos_lt J.right 0
  have_hm2_2
  refine ⟨rfl, ⟨J.right.tpos 0, rfl, hτ, ?_⟩, hC.hg, by rw [cm_n]; omega, hC.hL,
    fun d hd t => corrR_sidePt J hP hd t,
    fun e he => ?_⟩
  · grind [Merge.Junction.rL1, Merge.Junction.rL2, Merge.Junction.rδ]
  · obtain ⟨ha, hb, -⟩ := boxTwin_pos (FuseMath.radius_of_P J (C' := J.right) rfl) he
      ⟨[]⟩ 0
    grind

/-- The side of `C₁`. -/
theorem sideConvL :
    SideConv J.whole.model J.left.model J.left (6 + J.whole.tpos (J.m₁ + 2 * J.m₂))
      (6 + J.left.tpos J.m₁) (Sweep.lL1 J) (Sweep.lL2 J) J.lδ := by
  have hC := Sweep.corr_left0 J hP (Set.empty_subset _) Set.finite_empty
  have hτ := tpos_lt J.left J.m₁
  have_hm1_2
  refine ⟨rfl, ⟨J.left.tpos J.m₁, rfl, hτ, ?_⟩, hC.hg, by rw [cm_n]; omega, hC.hL,
    fun d hd t => corrL_sidePt J hP hd t,
    fun e he => ?_⟩
  · grind [Sweep.lL2, Merge.Junction.lδ, Sweep.lL1]
  · obtain ⟨ha, hb, -⟩ := boxTwin_pos (FuseMath.radius_of_P J (C' := J.left) rfl) he
      ⟨[]⟩ 0
    grind

end

/-- The offset in `M` of the tour edge `x` of the side model (inverse of `dq`). -/
def convD (g' L1 δ n' x : ℕ) : ℕ :=
  if (if x < g' then x + (n' - g') else x - g') < L1 then (if x < g' then x + (n' - g') else x - g')
  else (if x < g' then x + (n' - g') else x - g') - δ

/-- The edge `(g + d) mod n`. -/
def convM (g n d : ℕ) : ℕ := if d < n - g then g + d else d - (n - g)

/-- **The converted edge.** -/
def convVal (g g' L1 δ n' n e : ℕ) : ℕ :=
  if e < 6 then e else convM g n (convD g' L1 δ n' (if e + 1 = n' then 6 else e))

attribute [grind =] convD convM convVal

/-- The tour vertex `6` of a chain model is its top, as is the vertex `2m + 6`. -/
theorem slit_start_pos (C : Chain) (Q : Polygon)
    (h0 : C.model.param Q ⟨2 * C.m + 6, h⟩ = 0) :
    C.model.param Q ⟨6, h⟩ = 0 ∧
      C.model.pos Q ⟨6, h⟩ = C.model.pos Q ⟨2 * C.m + 6, h⟩ := by
  have hv6 : C.model.wa 6 = C.top := C.sideWalk_vtx_six _
  have hvt : C.model.wa (2 * C.m + 6) = C.top := by
    show (C.sideWalk C.sideBeta).vtx (2 * C.m + 6) = C.top
    rw [show 2 * C.m + 6 = 2 * C.m + 6 by rfl, C.sideWalk_vtx_tour _ le_rfl, Chain.sideTour_two_m]
  have hwb : C.model.wb (2 * C.m + 6) = C.slitTop := C.sideWalk_vtx_wrap _
  have hR := C.top_snd_lt_radius
  grind [Chain.slitTop, Model.pos, Model.param]

/-- The index arithmetic of a tour edge. -/
theorem conv_arith (hτ : τ < 2 * m)
    (hc : (L1 = 2 * m + 7 ∧ L2 = 0 ∧ δ = 0) ∨ (τ = 0 ∧ L1 = 2 * m ∧ L2 = 0 ∧ δ = 0) ∨
      (0 < τ ∧ L1 = 2 * m - τ ∧ L2 = τ ∧ δ = 7)) (hx6 : 6 ≤ x) (hx : x < 2 * m + 6) :
    convD (6 + τ) L1 δ (2 * m + 7) x < L1 + L2 ∧
      (6 + τ + Sweep.dq L1 δ (convD (6 + τ) L1 δ (2 * m + 7) x)) % (2 * m + 7) = x := by
  have key : ∀ v, v = x ∨ v = x + (2 * m + 7) → v % (2 * m + 7) = x := by
    rintro v (rfl | rfl)
    · exact auto Nat.mod_eq_of_lt
    · rw [Nat.add_mod_right]; exact auto Nat.mod_eq_of_lt
  grind

theorem add_mod_cases (hg : g < n) (hd : d < n) : (g + d) % n = convM g n d := by
  unfold convM
  split_ifs with h
  · exact auto Nat.mod_eq_of_lt
  · rw [show g + d = (d - (n - g)) + n by omega, Nat.add_mod_right]
    exact auto Nat.mod_eq_of_lt

/-- **The converted position has the same point.** -/
theorem conv_pos {C' : Chain}
    (hS : SideConv M M' C' g g' L1 L2 δ) (Q : Polygon)
    (hv : (e = 1 ∨ e = 3) ∨ (6 ≤ e ∧ e < 2 * C'.m + 6) ∨
      (e = 2 * C'.m + 6 ∧ M'.param Q ⟨e, h⟩ = 0)) :
    convVal g g' L1 δ M'.W.n M.W.n e < M.W.n ∧
      M.param Q ⟨convVal g g' L1 δ M'.W.n M.W.n e, h⟩ = M'.param Q ⟨e, h⟩ ∧
      M.pos Q ⟨convVal g g' L1 δ M'.W.n M.W.n e, h⟩ = M'.pos Q ⟨e, h⟩ := by
  obtain ⟨hM', ⟨τ, hg', hτ, hc⟩, hg⟩ := hS
  subst hM' hg'
  have hn' := cm_n C'
  -- the tour case for an edge `x`
  have tour : ∀ x, 6 ≤ x → x < 2 * C'.m + 6 →
      convM g M.W.n (convD (6 + τ) L1 δ C'.model.W.n x) < M.W.n ∧
      M.param Q ⟨convM g M.W.n (convD (6 + τ) L1 δ C'.model.W.n x), h⟩ =
        C'.model.param Q ⟨x, h⟩ ∧
      M.pos Q ⟨convM g M.W.n (convD (6 + τ) L1 δ C'.model.W.n x), h⟩ =
        C'.model.pos Q ⟨x, h⟩ := by
    intro x hx6 hx
    rw [hn']
    obtain ⟨hdL⟩ := auto conv_arith
    rwd [← add_mod_cases]
    obtain ⟨ha, hb⟩ := wab_of_sidePt (show ∀ t, M.W.sidePt ((g + convD (6 + τ) L1 δ (2 * C'.m + 7) x) % M.W.n) t =
        C'.model.W.sidePt x t by
        grind)
    obtain ⟨hp, hq⟩ := param_pos_of_wab ha hb Q h
    exact ⟨auto Nat.mod_lt, hp, hq⟩
  unfold convVal
  rcases hv with he | ⟨he6, he⟩ | ⟨rfl, h0⟩
  · have he6 : e < 6 := by omega
    grind [param_pos_of_wab]
  all_goals grind [slit_start_pos]

/-! ## The RAM -/

def cX : ℕ := sw 3300
def cT : ℕ := sw 3301
def cDd : ℕ := sw 3302

/-- **The conversion** of the edge in `pe` to the edge `po` of `M`, with the constants of the
correspondence at `b … b + 4` (`g, g', L1, L2, δ`) and the walk length of the side model in `nr`
(scratch `cX, cT, cDd`). -/
def convS (b nr pe po : ℕ) : Stmt :=
  .ifLtN pe K6 (.instr (.copyN po pe))
    (block [.copyN cX pe, .addN cT pe K1] ;;
    eqT cT nr (.instr (.copyN cX K6)) ;;
    .ifLtN cX (b + 1) (block [.subN cT nr (b + 1), .addN cT cX cT])
        (.instr (.subN cT cX (b + 1))) ;;
    .ifLtN cT (b + 2) (.instr (.copyN cDd cT)) (.instr (.subN cDd cT (b + 4))) ;;
    .instr (.subN cT (sw 35) b) ;;
      .ifLtN cDd cT (.instr (.addN po b cDd)) (.instr (.subN po cDd cT)))

/-- The registers `convS` writes. -/
def CvSet (po r : ℕ) : Prop := r = po ∨ r = cX ∨ r = cT ∨ r = cDd

attribute [grind =] cX cT cDd CvSet

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The conversion on the RAM.** -/
theorem convS_irs (hbr : b = sw 40 ∨ b = sw 45) (hnr : nr = sw 33 ∨ nr = sw 34)
    (hpe : pe ≠ cX ∧ pe ≠ cT ∧ pe ≠ cDd) (hpo : IScr po ∧ po ≠ cX ∧ po ≠ cT ∧ po ≠ cDd)
    (hI : IInv W c₀ c) (hK : Consts c₀)
    (hpn : c.nreg pe < c.nreg nr) (hg' : c.nreg (b + 1) < c.nreg nr) (hnW : c.nreg nr ≤ W)
    (hg : c.nreg b < c.nreg (sw 35)) (hnW' : c.nreg (sw 35) ≤ W) :
    IRS P W c₀ (convS b nr pe po) c 22 (fun c' =>
      c'.nreg po = convVal (c.nreg b) (c.nreg (b + 1)) (c.nreg (b + 2)) (c.nreg (b + 4))
        (c.nreg nr) (c.nreg (sw 35)) (c.nreg pe) ∧
      (agreesOn r c' c, ¬ CvSet po r) ∧ c'.nmem = c.nmem) := by
  have hKc := hK.fix hI
  have k1 := hKc.2.1
  have k6 := hKc.2.2.1
  have hbl : 240040 ≤ b ∧ b ≤ 240045 := by grind
  have hnl : 240033 ≤ nr ∧ nr ≤ 240034 := by grind
  have eX : cX = 243300 := rfl
  have eT : cT = 243301 := rfl
  have eD : cDd = 243302 := rfl
  have e6 : K6 = 240612 := rfl
  have e1 : K1 = 240611 := rfl
  have scX : IScr cX := by grind
  have scT : IScr cT := by grind
  have scD : IScr cDd := by grind
  unfold convS
  by_cases hbox : c.nreg pe < c.nreg K6
  · refine (IRS.ifT hbox (IRS.instr1 (i := .copyN po pe) hI hpo.1)).mono (by norm_num) ?_
    rintro_c_2
    · show upd c.nreg po (c.nreg pe) po = _
      grind
    · show upd c.nreg po (c.nreg pe) r = _
      grind
  refine IRS.mono (K := 21) (IRS.ifF hbox ?_) (by norm_num) fun _ h => h
  -- the box test failed: `6 ≤ e`
  set e := c.nreg pe with he
  have ok1 : okB W c.nmem [.copyN cX pe, .addN cT pe K1] c.nreg :=
    ⟨scX, ⟨scT, by
      simp only [regI, upd]
      grind⟩, trivial⟩
  refine (IRS.seq (K₂ := 17) (auto IRS.block) ?_).mono (by simp) fun _ h => h
  rintro c₁ hI₁ - - hc1
  have v1X : c₁.nreg cX = e := by
    rw [hc1]; simp only [regB, regI]; rwd [upd_other, upd_same]
  have v1T : c₁.nreg cT = e + 1 := by
    rw [hc1]; simp only [regB, regI]; rwd [upd_same, upd_other _ _ _ hpe.1, upd_other, k1]
  have k1r : keeps c₁ c [cX, cT] := by
    intro r h1 h2; rw [hc1]; simp only [regB, regI]; grind
  have fx : agreesOn r c₁ c, 240000 ≤ r → r < 240700 := fun r h1 h2 =>
    auto k1r r
  -- step 2: `x := 6` at the end of the walk
  have hnr1 : c₁.nreg nr = c.nreg nr := by grind
  have k6' : c₁.nreg K6 = 6 := by grind
  refine (IRS.seq (K₂ := 11) (show IRS P W c₀ (eqT cT nr (.instr (.copyN cX K6))) c₁ 6 (fun c' =>
      c'.nreg cX = (if e + 1 = c.nreg nr then 6 else e) ∧
      keeps c' c₁ [cX] ∧ c'.nmem = c₁.nmem) by
      unfold eqT
      by_cases h1 : c₁.nreg cT < c₁.nreg nr
      · refine (IRS.ifT h1 (IRS.skip (K := 0) hI₁ ?_)).mono (by norm_num) fun _ h => h
        grind
      refine IRS.mono (K := 6) (IRS.ifF h1 ?_) (by norm_num) fun _ h => h
      by_cases h2 : c₁.nreg nr < c₁.nreg cT
      · refine (IRS.ifT h2 (IRS.skip (K := 0) hI₁ ?_)).mono (by norm_num) fun _ h => h
        exact ⟨by rw [v1X, ite_eq_right (show ¬ (e + 1 = c.nreg nr) by omega)], fun _ _ => rfl, rfl⟩
      refine (IRS.ifF h2 (IRS.instr1 (i := .copyN cX K6) hI₁ scX)).mono (by norm_num) ?_
      rintro_c_2
      · show upd c₁.nreg cX (c₁.nreg K6) cX = _
        grind
      · show upd c₁.nreg cX (c₁.nreg K6) r = _
        grind) ?_).mono (by norm_num) fun _ h => h
  rintro c₂ hI₂ - - ⟨v2X, k2r⟩
  set x := (if e + 1 = c.nreg nr then 6 else e) with hx
  have fx2 : agreesOn r c₂ c, 240000 ≤ r → r < 240700 := by grind
  have g2 : c₂.nreg (b + 1) = c.nreg (b + 1) := by grind
  have n2 : c₂.nreg nr = c.nreg nr := by grind
  refine (IRS.seq (K₂ := 7) (show IRS P W c₀ (.ifLtN cX (b + 1) (block [.subN cT nr (b + 1), .addN cT cX cT])
      (.instr (.subN cT cX (b + 1)))) c₂ 4 (fun c' =>
      c'.nreg cT = (if x < c.nreg (b + 1) then x + (c.nreg nr - c.nreg (b + 1))
        else x - c.nreg (b + 1)) ∧
      keeps c' c₂ [cT] ∧ c'.nmem = c₂.nmem) by
      by_cases h1 : c₂.nreg cX < c₂.nreg (b + 1)
      · refine (IRS.ifT h1 (IRS.block _ hI₂ (by
            refine ⟨scT, ⟨scT, ?_⟩, trivial⟩
            show (upd c₂.nreg cT (c₂.nreg nr - c₂.nreg (b + 1))) cX +
              (upd c₂.nreg cT (c₂.nreg nr - c₂.nreg (b + 1))) cT ≤ W
            rw [auto upd_other, upd_same, n2, g2, v2X]
            omega))).mono (by norm_num) ?_
        rintro_c_2
        · simp_regB
        · simp_regB_2
      · refine (IRS.ifF h1 (IRS.instr1 (i := .subN cT cX (b + 1)) hI₂ scT)).mono (by norm_num) ?_
        rintro_c_2
        · show upd c₂.nreg cT (c₂.nreg cX - c₂.nreg (b + 1)) cT = _
          grind
        · show upd c₂.nreg cT _ r = _
          grind) ?_).mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - ⟨v3T⟩
  have fx3 : agreesOn r c₃ c, 240000 ≤ r → r < 240700 := by grind
  -- step 4: `d`
  refine (IRS.seq (K₂ := 4) (show IRS P W c₀ (.ifLtN cT (b + 2) (.instr (.copyN cDd cT))
      (.instr (.subN cDd cT (b + 4)))) c₃ 3 (fun c' =>
      c'.nreg cDd = convD (c.nreg (b + 1)) (c.nreg (b + 2)) (c.nreg (b + 4)) (c.nreg nr) x ∧
      keeps c' c₃ [cDd] ∧ c'.nmem = c₃.nmem) by
      by_cases h1 : c₃.nreg cT < c₃.nreg (b + 2)
      · refine (IRS.ifT h1 (IRS.instr1 (i := .copyN cDd cT) hI₃ scD)).mono (by norm_num) ?_
        rintro_c_2
        · show upd c₃.nreg cDd (c₃.nreg cT) cDd = _
          grind
        · show upd c₃.nreg cDd _ r = _
          grind
      · refine (IRS.ifF h1 (IRS.instr1 (i := .subN cDd cT (b + 4)) hI₃ scD)).mono (by norm_num) ?_
        rintro_c_2
        · show upd c₃.nreg cDd (c₃.nreg cT - c₃.nreg (b + 4)) cDd = _
          grind
        · show upd c₃.nreg cDd _ r = _
          grind) ?_).mono (by norm_num) fun _ h => h
  rintro c₄ hI₄ - - ⟨v4D, k4r⟩
  set d := convD (c.nreg (b + 1)) (c.nreg (b + 2)) (c.nreg (b + 4)) (c.nreg nr) x with hd
  have fx4 : agreesOn r c₄ c, 240000 ≤ r → r < 240700 := by grind
  -- step 5: `n - g`
  refine (IRS.seq (K₂ := 3) (IRS.instr1 (i := .subN cT (sw 35) b) hI₄ scT) ?_).mono (by norm_num)
    fun _ h => h
  rintro c₅ hI₅ - - rfl
  have v5T : (upd c₄.nreg cT (c₄.nreg (sw 35) - c₄.nreg b)) cT = c.nreg (sw 35) - c.nreg b := by
    grind
  have v5D : (upd c₄.nreg cT (c₄.nreg (sw 35) - c₄.nreg b)) cDd = d := by
    rwd [upd_other, v4D]
  have v5b : (upd c₄.nreg cT (c₄.nreg (sw 35) - c₄.nreg b)) b = c.nreg b := by
    rwd [upd_other, show c₄.nreg b = c.nreg b by grind]
  -- step 6: the edge
  set c₅ := { c₄ with nreg := upd c₄.nreg cT (c₄.nreg (sw 35) - c₄.nreg b) } with hc5
  have hpost : ∀ c' : Config, c'.nreg po = convVal (c.nreg b) (c.nreg (b + 1)) (c.nreg (b + 2))
      (c.nreg (b + 4)) (c.nreg nr) (c.nreg (sw 35)) e →
      (keeps c' c₅ [po]) → c'.nmem = c₅.nmem →
      c'.nreg po = convVal (c.nreg b) (c.nreg (b + 1)) (c.nreg (b + 2)) (c.nreg (b + 4))
        (c.nreg nr) (c.nreg (sw 35)) (c.nreg pe) ∧
      (agreesOn r c' c, ¬ CvSet po r) ∧ c'.nmem = c.nmem := by
    grind
  by_cases h6 : c₅.nreg cDd < c₅.nreg cT
  · have ok6 : okI W c₅.nreg (.addN po b cDd) := ⟨hpo.1, by
      grind⟩
    refine (IRS.ifT h6 (IRS.instr1 hI₅ ok6)).mono (by norm_num) ?_
    rintro c' rfl
    refine hpost _ ?_ (fun r hr => ?_) rfl
    · show upd c₅.nreg po (c₅.nreg b + c₅.nreg cDd) po = _
      grind
    · show upd c₅.nreg po _ r = _
      grind
  · refine (IRS.ifF h6 (IRS.instr1 (i := .subN po cDd cT) hI₅ hpo.1)).mono (by norm_num) ?_
    rintro c' rfl
    refine hpost _ ?_ (fun r hr => ?_) rfl
    · show upd c₅.nreg po (c₅.nreg cDd - c₅.nreg cT) po = _
      grind
    · show upd c₅.nreg po _ r = _
      grind
