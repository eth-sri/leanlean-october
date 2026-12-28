module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvWinR2

/-!
# The sweep (WP-D), stage 3: the window of the event loop (RAM, part 3)

The body of the window computation (`bodyS`): for a nonempty family, the comparison of the key
with the end of its located arc, the step to the successor arc if the key is that end, the
comparison with the end of the arc after the key and the decision of the window end
(`BodyPost`); for the empty family, `wX = 1`.
-/

namespace Chazelle.Core.SweepEv

open Machine Programs SweepIo WalkEmbed SweepRam
open Chazelle.Chain (sideInArc)

@[expose] public section

variable {i r q : ℕ}

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

theorem wr_sw (h1 : 3000 ≤ i) (h2 : i < 6000) : WR (sw i) :=
  by grind

theorem ne_of_wr (hr : ¬ WR r) (hq : WR q) : r ≠ q := by grind

theorem win_off_inj {n g x y : ℝ} (hx0 : 0 ≤ x) (hxn : x < n) (hy0 : 0 ≤ y) (hyn : y < n)
    (h : off n g x = off n g y) : x = y := by
  unfold off at h; grind

/-! ## The body: the arc after the key and the decision -/

def neS : Stmt := cmpS ;; eqS ;; cmpS ;; decS

def bodyS : Stmt := .ifLtN K0 wCh neS (.instr (.constN wX 1))

/-- The post of the body. -/
def BodyPost (P : Polygon) (J : Merge.Junction) (N₁ : NF) (x₀ : ℝ) (u₀ : WPos) (d₀ : ℕ)
    (c c' : Config) : Prop :=
  ∃ o', o' < N₁.arcs.length ∧ ArcRegs N₁ c' o' ∧
    ((N₁.F J.left.model P.sheared).Nonempty →
      (sideInArc (OracleQ.sk J.left.model P.sheared N₁ o')
          (OracleQ.ek J.left.model P.sheared N₁ o') x₀ ∨
        OracleQ.sk J.left.model P.sheared N₁ o' = x₀) ∧
      DecOut J (U₁ P J (N₁.arc (OracleQ.sj N₁ o')).e < U₁ P J u₀) d₀
        (N₁.arc (OracleQ.sj N₁ o')).e.edge (N₁.arc (OracleQ.sj N₁ o')).e.hgt c') ∧
    (N₁.F J.left.model P.sheared = ∅ → c'.nreg wX = 1) ∧
    (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ WR r) ∧ c'.nmem = c.nmem


theorem win_F_nonempty_iff {M : Model} {Q : Polygon} {N : NF} :
    (N.F M Q).Nonempty ↔ 0 < N.chords.length := by
  constructor
  · rintro ⟨x, r, hr, -⟩
    grind
  · intro h
    obtain ⟨r, hr⟩ := List.exists_mem_of_length_pos h
    exact ⟨_, r, hr, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- **The body.** -/
theorem bodyS_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c)
    (he1 : c.nreg wE1 < J.left.model.W.n)
    (hpx : J.left.model.ProperPos P.sheared P.n ⟨c.nreg wE1, c.nreg kH⟩)
    (h6x : c.nreg kH = 0 → 6 ≤ c.nreg wE1)
    (ho : c.nreg wO < N₁.arcs.length) (har : ArcRegs N₁ c (c.nreg wO))
    (hl1 : ¬ J.left.model.IsCut (N₁.F J.left.model P.sheared)
        (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩) →
      N₁.F J.left.model P.sheared = ∅ ∨
        sideInArc (OracleQ.sk J.left.model P.sheared N₁ (c.nreg wO))
          (OracleQ.ek J.left.model P.sheared N₁ (c.nreg wO))
          (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩))
    (hl2 : J.left.model.IsCut (N₁.F J.left.model P.sheared)
        (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩) →
      OracleQ.sk J.left.model P.sheared N₁ (c.nreg wO) =
          J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩ ∨
        OracleQ.ek J.left.model P.sheared N₁ (c.nreg wO) =
          J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩)
    (hch : c.nreg wCh = N₁.chords.length) (hroom : c.nreg ALLOC + 22100 ≤ W) :
    IRS P W c₀ bodyS c 22100 (BodyPost P J N₁
      (J.left.model.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩) ⟨c.nreg wE1, c.nreg kH⟩
      (c.nreg wD) c) := by
  set M := J.left.model with hMd
  set x₀ := M.key P.sheared ⟨c.nreg wE1, c.nreg kH⟩ with hx₀
  have_k0
  have hP₁ : J.left.P.Simple := E.hP
  have hNF := E.hNF₁
  unfold bodyS
  by_cases hne : c.nreg K0 < c.nreg wCh
  swap
  · -- the empty family
    refine (IRS.ifF hne (auto win_irs_const')).mono (by norm_num) ?_
    rintro c' ⟨v, o, m⟩
    refine ⟨c.nreg wO, ho, ?_, fun h => absurd (by grind [NF.F]) h.ne_empty, fun _ => v,
      by grind, m⟩
    grind [ArcRegs]
  have hFne : (N₁.F M P.sheared).Nonempty := by rw [win_F_nonempty_iff]; omega
  refine IRS.mono (IRS.ifT hne ?_) le_rfl fun _ h => h
  -- facts on arcs
  have hpp : ∀ j, j < N₁.arcs.length → M.ProperPos P.sheared P.n (N₁.arc j).e ∧
      (N₁.arc j).e.edge < M.W.n ∧ ((N₁.arc j).e.hgt = 0 → 6 ≤ (N₁.arc j).e.edge) := by
    intro j hj
    obtain ⟨-, ⟨hpe, hee, -⟩⟩ := auto arc_end_facts
    exact ⟨hpe, hee, end6 hP₁ hNF hFne hj⟩
  have hNT := win_nt E hI
  have hNA := hNT.nfAt
  obtain ⟨b7⟩ := NFLoc.nfWithin_bounds hNT hNF (arcs_pos hP₁ hNF)
  obtain ⟨-, -, hTB, -⟩ := win_tab E hI
  have hAc := hI.hA
  have hTBW : c.nreg TBR ≤ W := by omega
  set o := c.nreg wO with hod
  have hsj : OracleQ.sj N₁ o < N₁.arcs.length := NFLoc.seq_lt hNF ho
  obtain ⟨hr1, hr2, hr3, hr4⟩ := har
  obtain ⟨hpe, hee, he6⟩ := hpp _ hsj
  have hxr := key₁_range he1 hpx
  -- 1. compare with the end of the located arc
  refine IRS.seq (K₂ := 11082) (auto cmpS_irs E hI he1 _ hpx
    (by rw [hr3, hr4]; omega)) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₁ hI₁ - - ⟨b1, b2, k1, m1, a1⟩
  have k1' : agreesOn r c₁ c, ¬ WR r → bandOf r ∉ oracleBands := by grind [ne_of_wr, wr_sw]
  have e1 : agreesOn q c₁ c, q = wO ∨ q = wA ∨ q = wR ∨ q = wEE ∨ q = wEH ∨ q = wE1 ∨ q = kH ∨ q = wD ∨
      q = sw 3 := by
    intro q hq
    have hq' : 240000 ≤ q ∧ q < 250000 ∧ q ≠ wC ∧ q ≠ sw 3011 := by
      rcases hq with h | h | h | h | h | h | h | h | h <;> subst h <;>
        simp only [sw, wO, wA, wR, wEE, wEH, wE1, kH, wD, wC] <;> omega
    exact k1 q (not_oracle_sw hq'.1 hq'.2.1) hq'.2.2.1 hq'.2.2.2
  rw [show (⟨c.nreg wEE, c.nreg wEH⟩ : WPos) = (N₁.arc (OracleQ.sj N₁ o)).e by
      rw [hr3, hr4]] at b1 b2
  -- 2. the successor if the key is the end
  refine IRS.seq (K₂ := 11050) (auto eqS_irs hI₁ E.hK hNF _
    _ _
    _ _ b1 b2
    (by grind [ArcRegs])) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₂ hI₂ - - ⟨q1, q2, har2, k2, m2⟩
  set o' := c₂.nreg wO with ho'd
  have nA : ∀ q, (q = wE1 ∨ q = kH ∨ q = wD ∨ q = sw 3) → ¬ ArcW q := by
    intro q hq; rcases hq with h | h | h | h <;> subst h <;>
      simp only [ArcW, wT, wA, wR, wEE, wEH, wL, wO, wE1, kH, wD, sw] <;> omega
  have e2 : agreesOn q c₂ c, (q = wE1 ∨ q = kH ∨ q = wD ∨ q = sw 3) := by grind
  rw [show c₁.nreg wO = o by grind] at q1 q2
  have hsel : o' < N₁.arcs.length ∧
      (sideInArc (OracleQ.sk M P.sheared N₁ o') (OracleQ.ek M P.sheared N₁ o') x₀ ∨
        OracleQ.sk M P.sheared N₁ o' = x₀) := by
    by_cases hp : U₁ P J ⟨c.nreg wE1, c.nreg kH⟩ < U₁ P J (N₁.arc (OracleQ.sj N₁ o)).e ∨
        U₁ P J (N₁.arc (OracleQ.sj N₁ o)).e < U₁ P J ⟨c.nreg wE1, c.nreg kH⟩
    · rw [q1 hp]
      refine ⟨ho, arc_of_loc hFne hl1 hl2 fun h => ?_⟩
      grind [U₁, OracleQ.ek]
    · push Not at hp
      rw [q2 (not_lt.2 hp.1) (not_lt.2 hp.2)]
      exact ⟨OracleQ.succP_lt ho, Or.inr (arc_of_loc' hP₁ hNF ho hFne ((show ∀ y : WPos, y.edge < M.W.n → M.ProperPos P.sheared P.n y →
      U₁ P J y = U₁ P J ⟨c.nreg wE1, c.nreg kH⟩ → M.key P.sheared y = x₀ by
            intro y hy hpy h
            have := key₁_range hy hpy
            exact win_off_inj this.1 this.2 hxr.1 hxr.2 h) _ hee hpe (le_antisymm hp.1 hp.2)))⟩
  obtain ⟨ho', hin⟩ := hsel
  obtain ⟨hr1', hr2', hr3', hr4'⟩ := har2
  have hsj' : OracleQ.sj N₁ o' < N₁.arcs.length := NFLoc.seq_lt hNF ho'
  obtain ⟨hpe'⟩ := hpp _ hsj'
  have a2 : c₂.nreg ALLOC = c.nreg ALLOC := by
    rw [k2 _ (by simp only [ArcW, wT, wA, wR, wEE, wEH, wL, wO, ALLOC, sw]; omega), a1]
  have eE1 := e2 wE1 (by simp)
  have ekH := e2 kH (by simp)
  -- 3. compare with the end of the arc after the key
  refine IRS.seq (K₂ := 32) (auto cmpS_irs E hI₂ _ _
    _ (by rw [hr3', hr4']; omega) (by rwa [eE1, ekH])) ?_ |>.mono (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - ⟨b1', b2', k3, m3⟩
  rw [show (⟨c₂.nreg wEE, c₂.nreg wEH⟩ : WPos) = (N₁.arc (OracleQ.sj N₁ o')).e by
      rw [hr3', hr4'], eE1, ekH] at b2'
  have e3 : agreesOn q c₃ c₂, (q = wD ∨ q = wEE ∨ q = wEH ∨ q = wA ∨ q = wR) := by
    intro q hq
    have hq' : 240000 ≤ q ∧ q < 250000 ∧ q ≠ wC ∧ q ≠ sw 3011 := by
      rcases hq with h | h | h | h | h <;> subst h <;>
        simp only [sw, wEE, wEH, wD, wC, wA, wR] <;> omega
    exact k3 q (not_oracle_sw hq'.1 hq'.2.1) hq'.2.2.1 hq'.2.2.2
  -- 4. the decision
  refine (decS_irs hI₃ E.hK E.hM b2' (by grind) E.hWn).mono
    (by norm_num) ?_
  rintro c₄ ⟨hdec, k4, m4⟩
  rwd [e3, e2, e3, hr3', e3, hr4'] at hdec
  have nD : ∀ q, (q = wA ∨ q = wR ∨ q = wEE ∨ q = wEH) → ¬ DecW q := by
    intro q hq; rcases hq with h | h | h | h <;> subst h <;>
      simp only [DecW, wX, wE, wH, wDE, wPs, wA, wR, wEE, wEH, sw] <;> omega
  refine ⟨o', ho', ⟨?_, ?_, ?_, ?_⟩, by grind, fun h => absurd h hFne.ne_empty,
    fun r hr hw => ?_, by grind⟩
  · grind
  · grind
  · grind
  · grind
  · rw [k4 r (by
        rintro (h | h | h | h | h) <;> grind <;> grind
        all_goals grind), k3 r hr (ne_of_wr hw (auto wr_sw (i := 3010)))
      (ne_of_wr hw (auto wr_sw (i := 3011))), k2 r (by rintro (h | h | h | h | h | h | h) <;> grind <;> grind), k1' r hw hr]
