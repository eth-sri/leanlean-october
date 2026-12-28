module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvStopTasks3

/-!
# The sweep (WP-D), stage 2: the far end of a stop chord (RAM)

`stWin`: from the candidates of `C₁` (`r1F`) and `C₂` (`r2F`) for the first hit of `C` from the
origin, the nearer one (`callAbsCmp` of their abscissas): the far end `farPt` (`win_min`,
`win_only2`); its position in the walk of `C` (`convS`), and its arrival position there in the
direction `σ` (`callArr` with the reversed code `oNB`): the attachment `A₁` at `a1F + 1, a1F + 2`
(`stWin_irs`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepPrim SweepRam Sweep SweepStop
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open Chazelle.Chain (sideLeft)

@[expose] public section

variable {a Z : Point} {b n kind k : ℕ} {τ₁ τ₂ x₁ x₂ R σ τ : ℝ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

def wC1 : ℕ := sw 4096
def wC2 : ℕ := sw 4097
def wBit : ℕ := sw 4047
def wnE : ℕ := sw 4048
def wnH : ℕ := sw 4049

/-- Compare the two candidates (the nearer along the ray). -/
def winCmp : Stmt :=
  callAbsCmp (r1F + 3) (r2F + 3) wC1 ;; callAbsCmp (r2F + 3) (r1F + 3) wC2 ;;
    .ifLtN K0 oB (.instr (.copyN wBit wC1)) (.instr (.copyN wBit wC2))

/-- Select the candidate: `wBit = 1` for the candidate of `C₁`. -/
def winSel : Stmt := .ifLtN K0 r1F winCmp (.instr (.constN wBit 0))

/-- Its position in the walk of `C`. -/
def winConv : Stmt :=
  .ifLtN K0 wBit (convS (sw 45) (sw 33) (r1F + 1) wnE ;; .instr (.copyN wnH (r1F + 2)))
    (convS (sw 40) (sw 34) (r2F + 1) wnE ;; .instr (.copyN wnH (r2F + 2)))

/-- **The far end and its attachment.** -/
def stWin : Stmt := winSel ;; winConv ;; callArr (sw 2) wnE wnH oNB a1F

/-- The registers `stWin` writes (besides the oracle bands). -/
def WinR (r : ℕ) : Prop :=
  (sw 700 ≤ r ∧ r < sw 2200) ∨ (sw 3000 ≤ r ∧ r < sw 4000) ∨ (sw 4047 ≤ r ∧ r ≤ sw 4052) ∨
    (sw 4096 ≤ r ∧ r ≤ sw 4097)

attribute [grind =] wC1 wC2 wBit wnE wnH WinR

/-! ## The comparison -/

/-- The order of the abscissas along the ray. -/
theorem ray_lt_iff (hb : b ≤ 1) :
    (if b = 1 then (rayPt a (dirOf b) τ₁).1 < (rayPt a (dirOf b) τ₂).1
      else (rayPt a (dirOf b) τ₂).1 < (rayPt a (dirOf b) τ₁).1) ↔ τ₁ < τ₂ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl
  · rwd [ite_eq_right, rayPt_fst, rayPt_fst, dirOf_zero]
    grind
  · rw [ite_eq_left rfl, rayPt_fst, rayPt_fst, dirOf_one]
    grind

theorem winCmp_irs (hI : IInv W c₀ c) (hG : P.GoodEnv) (hW : P.n + 3 ≤ W) (hK : Consts c)
 (hb : b ≤ 1) (hB : c.nreg oB = b) (h₁ : AbsRec P c (r1F + 3) x₁ R)
    (h₂ : AbsRec P c (r2F + 3) x₂ R) (hroom : c.nreg ALLOC + 600 ≤ W) :
    IRS P W c₀ winCmp c 541 (fun c' => c'.nreg wBit ≤ 1 ∧
      (c'.nreg wBit = 1 ↔ (if b = 1 then x₁ < x₂ else x₂ < x₁)) ∧
      EFr (fun r => r = wC1 ∨ r = wC2 ∨ r = wBit) c c') := by
  refine IRS.seq (K₂ := 272) (auto callAbsCmp_irs) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨hb1, k1, -, m1⟩
  have kr : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → r ≠ wC1 := fun r h1 h2 h3 =>
    k1 r (not_oracle_sw h1 h2) h3 (by grind)
  refine IRS.seq (K₂ := 3) (callAbsCmp_irs hI₁ hG hW
    (by grind) (by grind) (absRec_transport h₂
      (by grind)
      (by grind)
      (by grind)
      (by grind)) (absRec_transport h₁
      (by grind)
      (by grind)
      (by grind)
      (by grind))
    (by omega)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨hb2, k2, -, m2⟩
  have kr2 : agreesOn r c₂ c, 240000 ≤ r → r < 250000 → r ≠ wC1 → r ≠ wC2 :=
    fun r h1 h2 h3 h4 => (k2 r (not_oracle_sw h1 h2) h4 (by grind)).trans
      (by grind)
  have c2K0 : c₂.nreg K0 = 0 := by
    rwd [kr2]; exact hK.1
  have c2C1 : c₂.nreg wC1 = c₁.nreg wC1 :=
    k2 _ (not_oracle_sw (by grind) (by grind))
      (by grind) (by grind)
  have fr : ∀ c', (keeps c' c₂ [wBit]) →
      c'.nmem = c₂.nmem → EFr (fun r => r = wC1 ∨ r = wC2 ∨ r = wBit) c c' := by
    intro c' hq hm
    grind [EFr]
  refine_ite
  · refine (copy1_irs hI₂ (by grind)).mono le_rfl ?_
    rintro c' ⟨a1, a2, a3⟩
    refine ⟨by rw [a1, c2C1]; exact hb1.1, ?_, fr c' a2 a3⟩
    rw [a1, c2C1, ite_eq_left (by grind)]; exact hb1.2
  · refine (copy1_irs hI₂ (by grind)).mono le_rfl ?_
    rintro c' ⟨a1, a2, a3⟩
    refine ⟨by rw [a1]; exact hb2.1, ?_, fr c' a2 a3⟩
    rw [a1, ite_eq_right (by grind)]; exact hb2.2

/-! ## The selected position -/

theorem dirOf_rev' (hb : b ≤ 1) : dirOf (1 - b) = -dirOf b := by
  grind [dirOf]

/-- A candidate position: of the class of `convS`, its point on the chain or on a wall. -/
theorem winPos {C : Chain} {Q : Polygon} {x : WPos}
    (he : x.edge < C.model.W.n) (hpp : C.model.ProperPos Q n x)
    (hpos : C.model.pos Q x = rayPt a σ τ) (hon : C.OnCB (rayPt a σ τ))
    (hy : |a.2| < C.radius) :
    PosClass C Q x ∧ (rayPt a σ τ ∈ C.set ∨
      (|(rayPt a σ τ).1| = C.radius ∧ |(rayPt a σ τ).2| < C.radius)) := by
  rcases hon with h | h | h
  · refine ⟨posClass_of he hpp.1 hpp.2.1 (by grind) (Or.inl ?_), Or.inl h⟩
    rw [hpos]; exact C.snd_le_top_of_mem_set h
  · refine ⟨auto posClass_of he hpp.1 hpp.2.1, Or.inr ⟨h, ?_⟩⟩
    exact hy
  grind

/-- **The selected position in the walk of `C`.** -/
theorem winConv_irs {J : Merge.Junction} (hP : J.P.Simple) (hI : IInv W c₀ c) (hK : Consts c₀)
    (hfx : Fx P W J c) (hW : J.whole.model.W.n ≤ W)
    (h1 : c.nreg wBit = 1 → c.nreg (r1F + 1) < J.left.model.W.n ∧
      J.left.model.ProperPos P.sheared P.n ⟨c.nreg (r1F + 1), c.nreg (r1F + 2)⟩ ∧
      PosClass J.left P.sheared ⟨c.nreg (r1F + 1), c.nreg (r1F + 2)⟩ ∧
      J.left.model.pos P.sheared ⟨c.nreg (r1F + 1), c.nreg (r1F + 2)⟩ = Z)
    (h0 : c.nreg wBit ≠ 1 → c.nreg (r2F + 1) < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n ⟨c.nreg (r2F + 1), c.nreg (r2F + 2)⟩ ∧
      PosClass J.right P.sheared ⟨c.nreg (r2F + 1), c.nreg (r2F + 2)⟩ ∧
      J.right.model.pos P.sheared ⟨c.nreg (r2F + 1), c.nreg (r2F + 2)⟩ = Z)
    (hK0 : c.nreg K0 = 0) (hb : c.nreg wBit ≤ 1) :
    IRS P W c₀ winConv c 25 (fun c' => c'.nreg wnE < J.whole.model.W.n ∧
      J.whole.model.ProperPos P.sheared P.n ⟨c'.nreg wnE, c'.nreg wnH⟩ ∧
      J.whole.model.pos P.sheared ⟨c'.nreg wnE, c'.nreg wnH⟩ = Z ∧
      (agreesOn r c' c, ¬ CvSet wnE r → r ≠ wnH) ∧ c'.nmem = c.nmem) := by
  refine_ite
  · obtain ⟨a1, a2, a3, a4⟩ := auto h1
    refine IRS.seq (K₂ := 1) (auto convL_irs) ?_
    rintro c₁ hI₁ - - ⟨v1⟩
    refine_copy1_irs
    rintro c' ⟨b1⟩
    grind [Core.Model.ProperPos]
  · obtain ⟨a1, a2, a3, a4⟩ := auto h0
    refine IRS.seq (K₂ := 1) (auto convR_irs) ?_
    rintro c₁ hI₁ - - ⟨v1⟩
    refine_copy1_irs
    rintro c' ⟨b1⟩
    grind [Core.Model.ProperPos]

/-! ## The far end and its attachment -/

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {J : Merge.Junction} {N₁ N₂ : NF}

set_option maxHeartbeats 1000000 in
/-- **The far end of the stop chord and its attachment `A₁`.** -/
theorem stWin_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (hD : OrgD P J N₂ kind k b) (hB : c.nreg oB = b) (hNB : c.nreg oNB = 1 - b)
    (h1 : ResOK P J.left (J.stOrig P.sheared N₂ kind k b) (dirOf b)
      (J.left.FreeAt (J.stOrig P.sheared N₂ kind k b) (dirOf b) ∧
        (J.stOrig P.sheared N₂ kind k b).2 ≤ J.left.top.2) r1F c)
    (h2 : ResOK P J.right (J.stOrig P.sheared N₂ kind k b) (dirOf b)
      (J.right.FreeAt (J.stOrig P.sheared N₂ kind k b) (dirOf b)) r2F c)
    (hroom : c.nreg ALLOC + 35600 ≤ W) :
    IRS P W c₀ stWin c 35600 (fun c' => c'.nreg (a1F + 1) < J.whole.model.W.n ∧
      J.whole.model.ProperPos P.sheared P.n ⟨c'.nreg (a1F + 1), c'.nreg (a1F + 2)⟩ ∧
      Arrival J.whole.model.W (farPt J.whole (J.stOrig P.sheared N₂ kind k b) (dirOf b))
        (dirOf b) (c'.nreg (a1F + 1))
        (J.whole.model.param P.sheared ⟨c'.nreg (a1F + 1), c'.nreg (a1F + 2)⟩) ∧
      EFr WinR c c') := by
  have hσ := SweepStop.dirOf_cases' b
  obtain ⟨-, ha2, hay, -⟩ := stOrig_facts E.hP E.hNF₂ hD.ok
  set a := J.stOrig P.sheared N₂ kind k b with ha
  set σ := dirOf b with hσdef
  have hf : J.whole.FreeAt a σ := hD.free
  have hK := E.hK.fix hI
  -- the candidate of `C₂`
  obtain ⟨τ₂, t2p, t2on, t2e, t2pp, t2pos, t2abs, t2g⟩ := h2.2.1 (h2.2.2 (free_right hf ha2))
  have t2h := t2g (free_right hf ha2)
  obtain ⟨t2cl, t2z⟩ := winPos t2e t2pp t2pos t2on hay
  have hGood1 : ∀ h : J.left.FreeAt a σ ∧ a.2 ≤ J.left.top.2, c.nreg r1F = 1 := h1.2.2
  -- the far end is on `C` or a wall
  have hZ : farPt J.whole a σ ∈ J.whole.set ∨
      (|(farPt J.whole a σ).1| = J.whole.radius ∧ |(farPt J.whole a σ).2| < J.whole.radius) := by
    rcases hit_cases ha2 hσ with hh | ⟨hl, hh⟩
    · unfold farPt; rw [hh, ← t2h]
      rcases t2z with z | z
      · exact Or.inl (J.right_set_subset z)
      · exact Or.inr z
    · obtain ⟨τ₁, t1p, t1on, t1e, t1pp, t1pos, -, t1g⟩ := h1.2.1 (hGood1 ⟨free_left hf hl, hl⟩)
      obtain ⟨-, t1z⟩ := winPos t1e t1pp t1pos t1on hay
      unfold farPt; rw [hh, ← t1g ⟨free_left hf hl, hl⟩]
      rcases t1z with z | z
      · exact Or.inl (J.left_set_subset z)
      · exact Or.inr z
  refine IRS.seq (K₂ := 25 + 35007) (show IRS P W c₀ winSel c 543 (fun c₁ => c₁.nreg wBit ≤ 1 ∧
      (c₁.nreg wBit = 1 → ∃ τ₁, 0 < τ₁ ∧ J.left.OnCB (rayPt a σ τ₁) ∧
        c.nreg (r1F + 1) < J.left.model.W.n ∧
        J.left.model.ProperPos P.sheared P.n ⟨c.nreg (r1F + 1), c.nreg (r1F + 2)⟩ ∧
        J.left.model.pos P.sheared ⟨c.nreg (r1F + 1), c.nreg (r1F + 2)⟩ = rayPt a σ τ₁ ∧
        τ₁ = J.whole.hitParam a σ) ∧
      (c₁.nreg wBit ≠ 1 → τ₂ = J.whole.hitParam a σ) ∧
      EFr (fun r => r = wC1 ∨ r = wC2 ∨ r = wBit) c c₁) by
      refine_ite
      · obtain ⟨τ₁, t1p, t1on, t1e, t1pp, t1pos, t1abs, t1g⟩ := h1.2.1 (by have := h1.1; omega)
        refine (auto winCmp_irs hI E.hG (by have := E.hWh; grind) hK hD.ok.2.1).mono (by norm_num) ?_
        rintro c₁ ⟨w1, w2, w3⟩
        rw [ray_lt_iff hD.ok.2.1] at w2
        refine ⟨w1, fun hw => ⟨τ₁, t1p, t1on, t1e, t1pp, t1pos, win_min ha2 hσ hf t1p t1on t1g t2p t2on t2h (Or.inl rfl) le_rfl (w2.1 hw).le⟩, fun hw => auto win_min ha2 hσ hf t1p t1on t1g t2p t2on t2h (Or.inr rfl), w3⟩
      · have hf0 : c.nreg r1F ≠ 1 := by rw [hK.1] at h; omega
        refine (set1_irs hI (by grind)
          (Nat.zero_le _)).mono (by norm_num) ?_
        rintro c₁ ⟨w1, w2, w3⟩
        refine ⟨by omega, by omega,
          fun _ => auto win_only2, ?_⟩
        grind [EFr]) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₁ hI₁ - hA₁ ⟨s1, s2, s3, s4⟩
  have k1 : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → r ≠ wC1 → r ≠ wC2 → r ≠ wBit :=
    fun r h1 h2 h3 h4 h5 => s4.1 r (not_oracle_sw h1 h2) (by tauto) (by grind)
  have hfar : farPt J.whole a σ = rayPt a σ (J.whole.hitParam a σ) := rfl
  refine IRS.seq (winConv_irs (Z := farPt J.whole a σ) E.hP hI₁ E.hK (E.fx hI₁)
      (by have := E.hWn; omega)
      (fun hw => by
        obtain ⟨τ₁, t1p, t1on, t1e, t1pp, t1pos, t1h⟩ := s2 hw
        obtain ⟨t1cl, -⟩ := winPos t1e t1pp t1pos t1on hay
        grind)
      (fun hw => by
        grind) (by
        rwd [k1]; exact hK.1) s1) ?_
  rintro c₂ hI₂ - hA₂ ⟨v1, v2, v3, k2, m2⟩
  have kA : c₂.nreg ALLOC = c₁.nreg ALLOC := auto k2
  refine (callArr_irs hI₂ (E.fx hI₂).ctxW (by grind)
    (by grind) v1 v2 (by grind) (by omega)).mono le_rfl ?_
  rintro c' ⟨⟨f1, f2, f3⟩, k3, hA3, m3⟩
  rw [v3, show c₂.nreg oNB = 1 - b by
      grind, dirOf_rev' hD.ok.2.1, neg_neg] at f2 f3
  have hexist := (freeAt_iff_arr J.whole E.hP (SweepStop.neg_cases hσ) hZ).1 (far_free J.whole (le_trans ha2 J.right_top_le) hσ hf)
  rw [neg_neg] at hexist
  obtain ⟨e1, e2, e3⟩ := f2 (by
      by_contra hne
      grind)
  refine ⟨e1, e2, e3, fun r hr hX hra => ?_, ?_, fun x hx => ?_⟩
  · have hX' : ¬ ((sw 700 ≤ r ∧ r < sw 2200) ∨ (sw 3000 ≤ r ∧ r < sw 4000) ∨
      (sw 4047 ≤ r ∧ r ≤ sw 4052) ∨ (sw 4096 ≤ r ∧ r ≤ sw 4097)) := hX
    rw [auto k3 r,
      auto k2 r (by unfold CvSet wnE cX cT cDd sw at *; omega),
      s4.1 r hr (by unfold wC1 wC2 wBit sw at *; omega) hra]
  · have := s4.2.1; omega
  · rw [m3 x (by have := s4.2.1; omega), m2, s4.2.2 x hx]
