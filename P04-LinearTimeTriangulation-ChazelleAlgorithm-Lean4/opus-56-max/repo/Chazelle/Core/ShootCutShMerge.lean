module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.ShootCutShEdgeH

/-!
# WP-G, part 46: keeping the nearest candidate

`mrg`: the best answer so far (`CandAt` at `140210`, for the set `S₁` shot so far) and a new
candidate (`CandAt` at `140220`, for `S₂`) give the best answer for `S₁ ∪ S₂` (`cand_union`):
the candidate replaces the best one if the best one is empty or the candidate is nearer in the
direction of the ray (one `xLess`).
-/

namespace Chazelle.Core.ShootCut

open Machine Machine.Stmt Programs SignK WalkKey SweepPrim

@[expose] public section

variable {c c' : Config} {b : ℕ} {S S₁ S₂ : Set Point} {x : ℝ}

/-- Copy the candidate over the best answer. -/
def copyC : Stmt :=
  block (copies [(140210, 140220), (140211, 140221), (140212, 140222), (140213, 140223),
    (140214, 140224), (140215, 140225), (140216, 140226)])

/-- The comparison bit: the candidate is nearer. -/
def cmpT : Stmt := .ifLtN 140241 K1 (xLess 140211 140221 140310) (xLess 140221 140211 140310)

/-- **Keep the nearest.** -/
def mrg : Stmt :=
  .ifLtN 140220 K1 .skip (.ifLtN 140210 K1 copyC (cmpT ;; .ifLtN 140310 K1 .skip copyC))

/-- The registers written by `mrg`. -/
def Bmrg (r : ℕ) : Bool := Bk r || decide (140210 ≤ r ∧ r < 140217) || r == 140310

attribute [grind =] Bmrg

variable {P : Polygon} {W : ℕ} {H : Host} {C : Chain} {z : Point} {σ : ℝ}

theorem CandAt.cand (h : CandAt P C c b S z σ) :
    ∃ x, Cand S z σ (c.nreg b) x ∧ (c.nreg b = 1 → AbsRec P c (b + 1) x C.radius ∧
      C.model.ProperPos P.sheared P.n ⟨c.nreg (b + 5), c.nreg (b + 6)⟩ ∧
      c.nreg (b + 5) < C.model.W.n ∧
      C.model.pos P.sheared ⟨c.nreg (b + 5), c.nreg (b + 6)⟩ = (x, z.2)) := by
  by_cases h1 : c.nreg b = 1
  · obtain ⟨x⟩ := h.2.2 h1
    grind [Cand]
  · exact ⟨0, ⟨by omega, fun _ => h.2.1 h1⟩, by omega⟩

theorem CandAt.of_cand (hb : c.nreg b ≤ 1)
    (hc : Cand S z σ (c.nreg b) x)
    (hr : c.nreg b = 1 → AbsRec P c (b + 1) x C.radius ∧
      C.model.ProperPos P.sheared P.n ⟨c.nreg (b + 5), c.nreg (b + 6)⟩ ∧
      c.nreg (b + 5) < C.model.W.n ∧
      C.model.pos P.sheared ⟨c.nreg (b + 5), c.nreg (b + 6)⟩ = (x, z.2)) :
    CandAt P C c b S z σ :=
  ⟨hb, hc.2, fun h1 => ⟨x, by grind, hc.1 h1, by grind⟩⟩

theorem copyC_exec (c : Config) (hw : WordsBounded W c) :
    ∃ c', Exec P W copyC c c' 7 ∧ (∀ j, j < 7 → c'.nreg (140210 + j) = c.nreg (140220 + j)) ∧
      FrameB Bmrg c c' := by
  obtain ⟨c', e, v, k, rr, m, rm, o⟩ := auto copies_exec (P := P) [(140210, 140220), (140211, 140221),
    (140212, 140222), (140213, 140223), (140214, 140224), (140215, 140225), (140216, 140226)] c
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  refine ⟨c', e, fun j hj => ?_, fun r hr => k r (by simp [Bmrg] at hr ⊢; omega),
    by grind, m, rm, o⟩
  obtain ⟨v0, v1, v2, v3, v4, v5, v6⟩ := v
  interval_cases j <;> omega <;> assumption

/-- The register facts of a candidate copied over the best answer. -/
theorem recs_copied
    (hk : ∀ j, j < 7 → c'.nreg (140210 + j) = c.nreg (140220 + j))
    (r : c.nreg 140220 = 1 → AbsRec P c (140220 + 1) x C.radius ∧
      C.model.ProperPos P.sheared P.n ⟨c.nreg (140220 + 5), c.nreg (140220 + 6)⟩ ∧
      c.nreg (140220 + 5) < C.model.W.n ∧
      C.model.pos P.sheared ⟨c.nreg (140220 + 5), c.nreg (140220 + 6)⟩ = (x, z.2)) :
    c'.nreg 140210 = 1 → AbsRec P c' (140210 + 1) x C.radius ∧
      C.model.ProperPos P.sheared P.n ⟨c'.nreg (140210 + 5), c'.nreg (140210 + 6)⟩ ∧
      c'.nreg (140210 + 5) < C.model.W.n ∧
      C.model.pos P.sheared ⟨c'.nreg (140210 + 5), c'.nreg (140210 + 6)⟩ = (x, z.2) := by
  intro h1
  obtain ⟨a, p, n, q⟩ := auto r
  rwd [hk, hk]
  exact ⟨auto absRec_copy', p, n, q⟩

theorem mrg_exec (c : Config) (hw : WordsBounded W c) (E : ShEnv P W H C z σ c)
 (hB : CandAt P C c 140210 S₁ z σ) (hC : CandAt P C c 140220 S₂ z σ) :
    runs P W mrg c 270 c', CandAt P C c' 140210 (S₁ ∪ S₂) z σ ∧
      FrameB Bmrg c c' := by
  have_hW_2
  have k1 := E.k1
  obtain ⟨x₁, c₁', r₁⟩ := hB.cand
  obtain ⟨x₂, c₂', r₂⟩ := hC.cand
  have hu := cand_union c₁' c₂'
  unfold mrg
  by_cases t0 : c.nreg 140220 < c.nreg K1
  · -- no candidate: keep
    simp only [show ¬ c.nreg 140220 = 1 by omega, false_and, ↓reduceIte] at hu
    exact ⟨c, _, .ifLtN_true t0 (.skip hw), by norm_num, CandAt.of_cand hB.1 hu r₁,
      FrameB.refl _ _⟩
  have hf₂ : c.nreg 140220 = 1 := by have := hC.1; omega
  by_cases t1 : c.nreg 140210 < c.nreg K1
  · simp only [hf₂, show ¬ c.nreg 140210 = 1 by omega, ne_eq, not_false_eq_true, true_or, and_self, ↓reduceIte] at hu
    obtain ⟨c', e, hk, f⟩ := copyC_exec (P := P) c hw
    refine ⟨c', _, .ifLtN_false t0 (.ifLtN_true t1 e), by norm_num,
      by grind [CandAt.of_cand, recs_copied], f⟩
  have hf₁ : c.nreg 140210 = 1 := by have := hB.1; omega
  obtain ⟨xr₁, -⟩ := r₁ hf₁
  obtain ⟨xr₂, -⟩ := r₂ hf₂
  -- the comparison bit
  have st : ∀ {r : ℕ} {x : ℝ}, AbsRec P c r x C.radius → c.nreg r = 1 → |x| < C.radius :=
    by grind [AbsRec]
  obtain ⟨c₁, k₁, e₁, hk₁, bt, f₁⟩ : runs P W cmpT c 252 c₁,
    BitIs c₁ 140310 (σ * x₂ < σ * x₁) ∧ FrameB (Bkb 140310) c c₁ := by
    unfold cmpT
    by_cases hs : c.nreg 140241 < c.nreg K1
    · obtain ⟨c₁, k, ex, hk, b, f⟩ := auto xLess_exec E.hG hW c hw (dst := 140310) _ _
        _ k1 (AbsRec.weak xr₁) (AbsRec.weak xr₂) ((by grind))
      refine ⟨c₁, _, .ifLtN_true hs ex, by omega, b.congr ?_, f⟩
      rw [show σ = -1 by
          rcases E.hσ with h | h
          · have := E.sig.2.2 h; omega
          omega]; grind
    · obtain ⟨c₁, k, ex, hk, b, f⟩ := auto xLess_exec E.hG hW c hw (dst := 140310) _ _
        _ k1 (AbsRec.weak xr₂) (AbsRec.weak xr₁) ((by grind [AbsRec]))
      refine ⟨c₁, _, .ifLtN_false hs ex, by omega, b.congr ?_, f⟩
      rw [E.sig.2.1 (by have := E.sig.1; omega)]; grind
  have kp : agreesOn r c₁ c, 140210 ≤ r → r < 140227 := by grind
  have fm₁ : FrameB Bmrg c c₁ := by grind
  have k1' : c₁.nreg K1 = 1 := by grind
  by_cases t2 : c₁.nreg 140310 < c₁.nreg K1
  · simp only [hf₂, hf₁, ne_eq, not_true_eq_false, false_or, show ¬ σ * x₂ < σ * x₁ from fun h => by have := bt.2.2 h; omega, and_false, ↓reduceIte] at hu
    refine ⟨c₁, _, .ifLtN_false t0 (.ifLtN_false t1 (e₁ ;; .ifLtN_true t2 (.skip e₁.wb_right))),
      by omega, CandAt.of_cand (by grind)
        (by rw [auto kp, hf₁]; omega) fun h => ?_, fm₁⟩
    obtain ⟨a, p, n, q⟩ := auto r₁
    rwd [kp, kp]
    exact ⟨auto absRec_copy', p, n, q⟩
  · simp only [hf₂, hf₁, ne_eq, not_true_eq_false, false_or, bt.2.1 (by have := bt.1; omega), and_self, ↓reduceIte] at hu
    obtain ⟨c', e, hk, f⟩ := copyC_exec (P := P) c₁ e₁.wb_right
    have h0 : c'.nreg 140210 = c.nreg 140220 := by grind
    refine ⟨c', _, .ifLtN_false t0 (.ifLtN_false t1 (e₁ ;; .ifLtN_false t2 e)), by omega,
      auto CandAt.of_cand _ _ (recs_copied (by grind) r₂),
      fm₁.trans f⟩
