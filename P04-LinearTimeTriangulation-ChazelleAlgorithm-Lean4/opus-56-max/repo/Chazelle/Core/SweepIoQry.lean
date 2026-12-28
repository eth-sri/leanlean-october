module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepIoPipe2

/-!
# The sweep RAM (WP-D), answers: the per-query program

`qry_run`: the per-query program `qryP c0 c1` from the loop registers: read the query, convert
its position to the walk of `C` (`convQ_sem`), the flag (`flagS`); for a direction that is not
free the zero record; otherwise the bits, the cleared accumulator, the candidate step of the side
(an `IRS` contract `hc` with the cost `Kc`), the winner in the walk of `C` (`winVal_sem`), the
record (`recS`) and the result `(1, h, lp, rp)` in the slot (`QryPost`).
-/

namespace Chazelle.Core.SweepIo

open Machine Programs SweepRam WalkEmbed Sweep
open Chazelle.Visibility (rayPt)
open Chazelle.Chain (sideLeft sideInArc)

@[expose] public section

variable {J : Merge.Junction} {H : Host} {i E j Kc : ℕ}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- Register (in)equalities of the pipeline. -/
macro "rne" : tactic => `(tactic| (simp only [qE, qH, qD, qJ, zE, zF, zP, zPh, yE, yH, wF, wP,
  wPh, rL, rR, rho, bL, bR, cX, cT, cDd, ALLOC, accA, tAq, tH, sZ, sTq, kO, pJ, pA, pR, sSide, K0,
  K1, K2, K3, K4, K5, K6, sO, sw] at *; omega))

section
variable (hI : IInv W c₀ c)
include hI

/-- **The query position in the walk of `C`.** -/
theorem convQ_sem (hK : Consts c₀)
    (hst : SweepEv.St0S P c₀ H J) (hP : J.P.Simple) (hWm : 2 * J.whole.m + 7 ≤ W)
    (hi : i ≤ 1) (hs : c.nreg sSide = i)
    (hcls : PosClass (J.sideChain i) P.sheared ⟨c.nreg qE, c.nreg qH⟩) :
    IRS P W c₀ convQ c 24 (fun c' => c'.nreg zE < J.whole.model.W.n ∧
      J.whole.model.param P.sheared ⟨c'.nreg zE, c.nreg qH⟩ =
        (J.sideChain i).model.param P.sheared ⟨c.nreg qE, c.nreg qH⟩ ∧
      J.whole.model.pos P.sheared ⟨c'.nreg zE, c.nreg qH⟩ =
        (J.sideChain i).model.pos P.sheared ⟨c.nreg qE, c.nreg qH⟩ ∧
      (agreesOn r c' c, ¬ CvSet zE r) ∧ c'.nmem = c.nmem) := by
  have k1 := (hK.fix hI).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, h45, h33, h34, h35, -⟩ := id hst
  have rr : agreesOn x c c₀, 240000 ≤ x → x < 240700 := fun x h1 h2 =>
    auto hI.hin
  have r : ∀ j, j < 700 → c.nreg (sw j) = c₀.nreg (sw j) := by grind
  have hm1 : J.left.m ≤ J.whole.m := sideChain_m_le J 0
  have hm2 : J.right.m ≤ J.whole.m := sideChain_m_le J 1
  have v35 : c.nreg (sw 35) = 2 * J.whole.m + 7 := by grind
  rcases sideChain_cases J hi with ⟨rfl, hC⟩ | ⟨rfl, hC⟩
  · rw [hC] at hcls ⊢
    have hqE : c.nreg qE < 2 * J.left.m + 6 + 1 := by
      rcases hcls with (h | h) | ⟨-, h⟩ | ⟨h, -⟩ <;> grind <;> omega
    have v33 : c.nreg (sw 33) = 2 * J.left.m + 7 := by grind
    have v45 : c.nreg (sw 45) = 6 + J.whole.tpos (J.m₁ + 2 * J.m₂) := by
      rwd [r, show 45 = 45 + 0 from rfl, h45]; rfl
    have v46 : c.nreg (sw 45 + 1) = 6 + J.left.tpos J.m₁ := by
      rwd [show sw 45 + 1 = sw 46 from rfl, r, show 46 = 45 + 1 from rfl,
        h45]; rfl
    have t1 := tpos_lt J.left J.m₁
    have t2 := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
    refine (IRS.ifT (by omega) (auto convS_irs (Or.inr rfl) (Or.inl rfl))).mono (by norm_num) ?_
    rintro c' ⟨h1⟩
    obtain ⟨a1⟩ := auto convL_val
    grind
  · rw [hC] at hcls ⊢
    have hqE : c.nreg qE < 2 * J.right.m + 6 + 1 := by
      rcases hcls with (h | h) | ⟨-, h⟩ | ⟨h, -⟩ <;> grind <;> omega
    have v34 : c.nreg (sw 34) = 2 * J.right.m + 7 := by grind
    have v40 : c.nreg (sw 40) = 6 + J.whole.tpos J.m₁ := by
      rwd [r, show 40 = 40 + 0 from rfl, h40]; rfl
    have v41 : c.nreg (sw 40 + 1) = 6 + J.right.tpos 0 := by
      rwd [show sw 40 + 1 = sw 41 from rfl, r, show 41 = 40 + 1 from rfl,
        h40]; rfl
    have t1 := tpos_lt J.right 0
    have t2 := tpos_lt J.whole J.m₁
    refine (IRS.ifF (by omega) (auto convS_irs (Or.inl rfl) (Or.inr rfl))).mono (by norm_num) ?_
    rintro c' ⟨h1⟩
    obtain ⟨a1⟩ := auto convR_val
    grind

/-- **The winner in the walk of `C`.** -/
theorem winVal_sem
    (hst : SweepEv.St0S P c₀ H J) (hP : J.P.Simple) {z : Point} {σ T : ℝ}
    (hzR : |z.2| < J.whole.radius)
    (hbL : c.nreg bL = 1 → z.2 ≤ J.left.top.2) (hbR : c.nreg bR = 1 → z.2 ≤ J.right.top.2)
    (hpp : (J.ModB (c.nreg bL) (c.nreg bR) (c.nreg (accA + 3))).model.ProperPos P.sheared
      P.n ⟨c.nreg (accA + 1), c.nreg (accA + 2)⟩)
    (he : c.nreg (accA + 1) < (J.ModB (c.nreg bL) (c.nreg bR) (c.nreg (accA + 3))).model.W.n)
    (hpos : (J.ModB (c.nreg bL) (c.nreg bR) (c.nreg (accA + 3))).model.pos P.sheared
      ⟨c.nreg (accA + 1), c.nreg (accA + 2)⟩ = rayPt z σ T) :
    winVal c < J.whole.model.W.n ∧
      J.whole.model.ProperPos P.sheared P.n ⟨winVal c, c.nreg (accA + 2)⟩ ∧
      J.whole.model.pos P.sheared ⟨winVal c, c.nreg (accA + 2)⟩ = rayPt z σ T := by
  have rr : agreesOn x c c₀, 240000 ≤ x → x < 240700 := fun x h1 h2 =>
    auto hI.hin
  have hy : ∀ C : Chain, C.P = J.P → |(C.model.pos P.sheared
      ⟨c.nreg (accA + 1), c.nreg (accA + 2)⟩).2| < C.radius → True := by grind
  unfold winVal
  split_ifs with h1 h2
  · rw [show J.ModB (c.nreg bL) (c.nreg bR) (c.nreg (accA + 3)) = J.left by
        unfold Merge.Junction.ModB; grind] at hpp he hpos
    have hcls :=
      auto posClass_of he hpp.1 hpp.2.1
        (by grind [Merge.Junction.left, Merge.Junction.whole, Chain.radius])
    obtain ⟨a1⟩ := auto convL_val
    grind [Core.Model.ProperPos]
  · rw [show J.ModB (c.nreg bL) (c.nreg bR) (c.nreg (accA + 3)) = J.right by
        grind [Merge.Junction.ModB]] at hpp he hpos
    have hcls :=
      auto posClass_of he hpp.1 hpp.2.1
        (by grind [Merge.Junction.right, Merge.Junction.whole, Chain.radius])
    obtain ⟨a1⟩ := auto convR_val
    grind [Core.Model.ProperPos]
  grind [Merge.Junction.ModB]

end

/-- The postcondition of a query. -/
def QryPost (J : Merge.Junction) (P : Polygon) (i : ℕ) (L : List (ℕ × ℕ × ℕ)) (j : ℕ)
    (c c' : Config) : Prop :=
  (∃ r, c'.nmem (c.nreg pR) = r.1 ∧ c'.nmem (c.nreg pR + 1) = r.2.1 ∧
    c'.nmem (c.nreg pR + 2) = r.2.2.1 ∧ c'.nmem (c.nreg pR + 3) = r.2.2.2 ∧
    SeesInWhole J P.sheared i (L.getD j (0, 0, 0)) r) ∧
  (∀ a, a < c.nreg ALLOC → (a < c.nreg pR ∨ c.nreg pR + 4 ≤ a) → c'.nmem a = c.nmem a) ∧
  (agreesOn r c' c, sw 5000 ≤ r → r < sw 6000) ∧
  c.nreg ALLOC ≤ c'.nreg ALLOC

/-- A frame: registers outside the oracle bands and outside `S` (other than the allocator)
kept, the allocator not lowered, memory below it kept. -/
def PFr (S : ℕ → Prop) (c c' : Config) : Prop :=
  (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ S r → r ≠ ALLOC) ∧
    c.nreg ALLOC ≤ c'.nreg ALLOC ∧ (sameBelow (c.nreg ALLOC) c'.nmem c.nmem)

theorem PFr.trans {S S' : ℕ → Prop} {c₁ c₂ c₃ : Config} (h₁ : PFr S c₁ c₂) (h₂ : PFr S' c₂ c₃)
    (hS : ∀ r, S r → S' r) : PFr S' c₁ c₃ :=
  ⟨fun r h0 h1 h2 => (auto h₂.1 r).trans (auto h₁.1 r),
    h₁.2.1.trans h₂.2.1, fun a ha => (h₂.2.2 a (lt_of_lt_of_le ha h₁.2.1)).trans (h₁.2.2 a ha)⟩

/-- The registers a query writes (besides the slot, the oracle bands and the allocator). -/
def QW (r : ℕ) : Prop := (sw 1000 ≤ r ∧ r < sw 3400) ∨ (sw 4000 ≤ r ∧ r < sw 5000)

attribute [grind =] QW

set_option hygiene false

local macro "rw_w1" : tactic => `(tactic| (
    rw [w1]; unfold mem4'; simp))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
/-- **The per-query program.** -/
theorem qry_run {c0 c1 : Stmt} {X : MemCtx} {Ok : Polygon → Model → Prop}
    {Aux : Polygon → Merge.Junction → NF → Config → Prop}
    {N₁ N₂ : NF} {L : List (ℕ × ℕ × ℕ)}
    (hB : ABase P W X Ok Aux J H N₁ N₂ E L i c₀) (hI : IInv W c₀ c)
    (hpJ : c.nreg pJ = j) (hj : j < L.length) (hpA : c.nreg pA = c₀.nreg (sw 8) + 3 * j)
    (hpR : c.nreg pR = c₀.nreg (sw 11) + 4 * j) (hslot : c.nreg pR + 4 ≤ c.nreg ALLOC)
    (hc : ∀ c', IInv W c₀ c' → QState P J i (qPt J P i L j) c' → c'.nreg qJ = j →
      (i = 1 → c'.nreg qJ < 2 * N₂.nChords →
        (c'.nreg qE, c'.nreg qH, c'.nreg qD) = (sweepEndQ N₂.chords).getD (c'.nreg qJ) (0, 0, 0)) →
      c'.nreg accA = 0 → c'.nreg ALLOC + Kc ≤ W →
      IRS P W c₀ (if i = 0 then c0 else c1) c' Kc
        fun c'' => CandOut P J (qPt J P i L j) c' c'' ∧ CandFr c' c'')
    (hroom : c.nreg ALLOC + (87100 + Kc) ≤ W) :
    IRS P W c₀ (qryP c0 c1) c (87100 + Kc) (QryPost J P i L j c) := by
  have hA := hB.hA
  have hK := hA.hK
  have_hQn
  set q := L.getD j (0, 0, 0) with hq_def
  have hqL : q ∈ L := by rw [hq_def, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  have hqOK := hB.hq q hqL
  set z := qPt J P i L j with hz_def
  have hzq : (J.sideChain i).model.pos P.sheared ⟨q.1, q.2.1⟩ = z := rfl
  obtain ⟨hcls, hzR, hzts, hzt, hzC⟩ := query_facts J hqOK
  rw [hzq] at hzR hzts hzt hzC
  have hLm := hB.hLm
  have hAc := hI.hA
  obtain ⟨g1, g2, g3⟩ := hB.hLat j hj
  refine (IRS.seq (K₂ := 87094 + Kc) (loadQ_irs hI hK (by omega)) ?_).mono
    (by omega) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨l1, l2, l3, l4, l5, l6⟩
  have e1 : c₁.nreg qE = q.1 := by
    rw [l2, hI.hm _ (by omega), hpA, show c₀.nreg (sw 8) + 3 * j = c₀.nreg (sw 8) + 3 * j + 0
      by ring, ← g1]; rfl
  have e2 : c₁.nreg qH = q.2.1 := by rw [l3, hI.hm _ (by omega), hpA, ← g2]
  have hside : ∀ c', IInv W c₀ c' → c'.nreg sSide = i := fun c' h' =>
    (h'.hin _ (by unfold sSide IFix sw; omega)).trans hB.hside
  have hA1 : c₁.nreg ALLOC = c.nreg ALLOC := l5 _ (by unfold qJ ALLOC sw; omega)
    (by unfold qE ALLOC sw; omega) (by unfold qH ALLOC sw; omega) (by unfold qD ALLOC sw; omega)
    (by unfold tAq ALLOC sw; omega)
  -- 2. the position in the walk of `C`
  refine (IRS.seq (K₂ := 87070 + Kc) (convQ_sem hI₁ hK hA.hst hA.hP hA.hWm hB.hi (hside c₁ hI₁)
    (by rwa [e1, e2])) ?_).mono (by omega) fun _ h => h
  rintro c₂ hI₂ hA₂ hA₂' ⟨v1, v2, v3, v4, v5⟩
  rw [e1, e2] at v2 v3
  rw [hzq] at v3
  have k2 : keeps c₂ c₁ [zE, cX, cT, cDd] := fun r a b d e =>
    v4 r (by unfold CvSet; rintro (h | h | h | h) <;> simp_all)
  have e2' : c₂.nreg qH = q.2.1 := by rw [k2 qH (by rne) (by rne) (by rne) (by rne), e2]
  have e3' : c₂.nreg qD = q.2.2 := by rw [k2 qD (by rne) (by rne) (by rne) (by rne), show c₁.nreg qD = q.2.2 by rw [l4, hI.hm _ (by omega), hpA, ← g3]]
  have e0' : c₂.nreg qJ = j := by rw [k2 qJ (by rne) (by rne) (by rne) (by rne), show c₁.nreg qJ = j by rw [l1, hpJ]]
  have hA2 : c₂.nreg ALLOC = c.nreg ALLOC := by
    rw [k2 ALLOC (by rne) (by rne) (by rne) (by rne), hA1]
  -- 3. the flag
  obtain ⟨-, hq1, hqn, hp0, hp1, -⟩ := hqOK
  have hpp2 : J.whole.model.ProperPos P.sheared P.n ⟨c₂.nreg zE, c₂.nreg qH⟩ := by
    rw [e2']; exact ⟨by rwa [v2], by rwa [v2], by rwa [← hQn]⟩
  refine (IRS.seq (K₂ := 52063 + Kc) (flagS_irs hI₂ hA.hP (hA.ctxW hI₂) v1 hpp2
    (by rwa [e2']) hzR hzC (by omega)) ?_).mono (by omega) fun _ h => h
  rintro c₃ hI₃ hA₃ hA₃' ⟨u1, u2, u3, u4, u5, u6⟩
  rw [e3'] at u2 u3
  have s3 : agreesOn r c₃ c₂, 240000 ≤ r → r < 250000 → r ≠ zF → r ≠ zP → r ≠ zPh := fun r h1 h2 a b d =>
    u4 r (not_oracle_sw h1 h2) a b d (by rne)
  have hKc3 := hK.fix hI₃
  -- the slot
  have hR3 : c₃.nreg pR = c.nreg pR := by
    rw [s3 pR (by rne) (by rne) (by rne) (by rne) (by rne), k2 pR (by rne) (by rne) (by rne) (by rne),
      l5 pR (by rne) (by rne) (by rne) (by rne) (by rne)]
  have hslotA : c₀.nreg ALLOC ≤ c.nreg pR := by
    rw [hpR, hB.hres]; omega
  -- the frame so far
  have fr3 : PFr QW c c₃ := by
    refine ⟨fun r h0 h1 h2 => ?_, by omega, fun a ha => ?_⟩
    · have : ¬ (sw 3200 ≤ r ∧ r < sw 3400) := fun h => h1 (Or.inl ⟨by unfold sw at *; omega, h.2⟩)
      rw [u4 r h0 (by rne) (by rne) (by rne) h2, k2 r (by rne) (by rne) (by rne) (by rne),
        l5 r (by rne) (by rne) (by rne) (by rne) (by rne)]
    · rwd [u6, v5, l6]
  by_cases hf : c₃.nreg zF < c₃.nreg K1
  · -- not free: the zero record
    refine (IRS.ifT hf (store4_irs hI₃ hK (by rne) (by rne) (by rne) (by rwa [hR3])
      (by omega))).mono (by omega) ?_
    rintro c' ⟨w1, w2⟩
    have k0 := hKc3.1
    rw [hR3, k0] at w1
    refine ⟨⟨(0, 0, 0, 0), ?_, ?_, ?_, ?_, seesInWhole_notFree' J P.sheared i q hzq rfl (fun h => by
        have := u2.2 h; rw [hKc3.2.1] at hf; omega) _
      (by norm_num)⟩, fun a ha hout => ?_, fun r h1 h2 => ?_, ?_⟩
    · rw_w1
    · rw_w1
    · rw_w1
    · rw_w1
    · rw [w1]; unfold mem4'
      simp_upd_3
      exact fr3.2.2 a ha
    · rw [w2 r (by rne)]
      exact fr3.1 r (not_oracle_sw (by unfold sw at h1; omega) (by unfold sw at h2; omega))
        (by unfold QW; unfold sw at *; omega) (by rne)
    · rw [w2 ALLOC (by rne)]; exact fr3.2.1
  -- free: the candidates
  have hf1 : c₃.nreg zF = 1 := by rw [hKc3.2.1] at hf; omega
  obtain ⟨a1, a2, a3⟩ := u3 hf1
  have q3H : c₃.nreg qH = q.2.1 := by rw [s3 qH (by rne) (by rne) (by rne) (by rne) (by rne), e2']
  have hvz : (P.sheared.vtx (q.2.1 - 1)).2 = z.2 := by rw [← hB.hht q hqL, hzq]
  refine (IRS.ifF hf (K := 52061 + Kc) ?_).mono (by omega) fun _ h => h
  -- 5. the bits
  refine (IRS.seq (K₂ := 35095 + Kc) (bitsQ_irs hI₃ hK hB.hi (hside c₃ hI₃) (hA.ctxL hI₃)
    (hA.ctxR hI₃) (by rw [q3H]; exact ⟨hq1, by rwa [← hQn]⟩)
    (fun h0 => by
      rw [q3H, hvz]; have := hzts; subst h0; simpa [Merge.Junction.sideChain] using this)
    (fun h1 => by
      rw [q3H, hvz]; have := hzts; subst h1; simpa [Merge.Junction.sideChain] using this)
    (by omega)) ?_).mono (by omega) fun _ h => h
  rintro c₄ hI₄ hA₄ hA₄' ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩
  rw [q3H, hvz] at b2 b4
  have okA : okB W c₄.nmem [.constN accA 0] c₄.nreg :=
    ⟨⟨iscr_sw (by rne) (by rne), Nat.zero_le _⟩, trivial⟩
  refine (IRS.seq (K₂ := 35094 + Kc) (IRS.block _ hI₄ okA) ?_).mono (by simp; omega) fun _ h => h
  rintro c₅ hI₅ - - hc5
  have v5 : keeps c₅ c₄ [accA] := fun r hr => by
    rw [hc5]; exact upd_other _ _ _ hr
  have s5 : agreesOn r c₅ c₃, 240000 ≤ r → r < 250000 → r ≠ bL → r ≠ bR → ¬ (sw 3230 ≤ r ∧ r < sw 3300) →
      r ≠ accA := fun r h1 h2 a b d e => by
    rw [v5 r e, (fun r h1 h2 a b d =>
        b5 r (not_oracle_sw h1 h2) a b d (by rne)) r h1 h2 a b d]
  have hA5 : c₅.nreg ALLOC = c₄.nreg ALLOC := v5 _ (by rne)
  have q5E : c₅.nreg qE = q.1 := by
    rw [s5 qE (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), show c₃.nreg qE = q.1 by rw [s3 qE (by rne) (by rne) (by rne) (by rne) (by rne), show c₂.nreg qE = q.1 by rw [k2 qE (by rne) (by rne) (by rne) (by rne), e1]]]
  have q5H : c₅.nreg qH = q.2.1 := by
    rw [s5 qH (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), q3H]
  have q5D : c₅.nreg qD = q.2.2 := by
    rw [s5 qD (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), show c₃.nreg qD = q.2.2 by rw [s3 qD (by rne) (by rne) (by rne) (by rne) (by rne), e3']]
  have q5J : c₅.nreg qJ = j := by
    rw [s5 qJ (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), show c₃.nreg qJ = j by rw [s3 qJ (by rne) (by rne) (by rne) (by rne) (by rne), e0']]
  have q5zE : c₅.nreg zE = c₂.nreg zE := by
    rw [s5 zE (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), s3 zE (by rne) (by rne) (by rne) (by rne) (by rne)]
  have q5P := s5 zP (by rne) (by rne) (by rne) (by rne) (by rne) (by rne)
  have q5Ph :=
    s5 zPh (by rne) (by rne) (by rne) (by rne) (by rne) (by rne)
  have q5bL : c₅.nreg bL = c₄.nreg bL := v5 _ (by rne)
  have q5bR : c₅.nreg bR = c₄.nreg bR := v5 _ (by rne)
  have hKc5 := hK.fix hI₅
  refine (IRS.seq (K₂ := 35068) (by
      have hcand := hc c₅ hI₅ (by
          refine ⟨by rw [q5E, q5H, q5D]; exact hB.hq q hqL, by rw [q5E, q5H]; exact hB.hht q hqL,
            by rwa [q5E, q5H], by rwa [q5zE], by rwa [q5zE, q5H, ← e2'],
            by rw [q5zE, q5H, ← e2', e2']; exact v3, by rw [q5D]; exact u2.1 hf1,
            by rwa [q5P], by rwa [q5P, q5Ph], by rwa [q5P, q5Ph, q5D],
            by rw [q5bL]; exact ⟨b1, b2⟩, by rw [q5bR]; exact ⟨b3, b4⟩⟩) q5J (by
          intro hi1 hlt
          obtain ⟨L₁, hL, -⟩ := hB.hend hi1
          rw [q5E, q5H, q5D, q5J]
          rw [q5J] at hlt
          have hlen : (sweepEndQ N₂.chords).length = 2 * N₂.nChords := by
            simp [sweepEndQ, NF.nChords]
          rwd [hq_def, hL, List.getD_append]) (by rw [hc5]; simp only [regB, regI, upd_same]) (by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hB.hi with h0 | h0
      · rw [ite_eq_left h0] at hcand
        exact IRS.ifT (by rw [hside c₅ hI₅, hKc5.2.1, h0]; norm_num) hcand
      · rwd [ite_eq_right] at hcand
        exact IRS.ifF (by rw [hside c₅ hI₅, hKc5.2.1, h0]; norm_num) hcand) ?_).mono (by omega) fun _ h => h
  rintro c₆ hI₆ hA₆ hA₆' ⟨⟨Lc, hacc, hgood, hhit⟩, cf1, cf2, cf3⟩
  rw [q5D] at hacc hgood hhit
  obtain ⟨wf, wt, wpp, we, wpos⟩ := winner_eq hacc hgood hhit
  have s6 : agreesOn r c₆ c₅, 240000 ≤ r → r < 250000 → ¬ (sw 1000 ≤ r ∧ r < sw 3200) →
      ¬ (sw 3230 ≤ r ∧ r < sw 3400) → ¬ (sw 4000 ≤ r ∧ r < sw 5000) :=
    fun r h1 h2 a b d => cf1 r (not_oracle_sw h1 h2) a b d (by rne)
  have q6bL := s6 bL (by rne) (by rne) (by rne) (by rne) (by rne)
  have q6bR := s6 bR (by rne) (by rne) (by rne) (by rne) (by rne)
  rw [← q6bL, ← q6bR] at wpp we wpos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h40, h45, h33, h34, h35, -⟩ := id hA.hst
  have rr6 : agreesOn x c₆ c₀, 240000 ≤ x → x < 240700 := fun x h1 h2 =>
    hI₆.hin _ ⟨h1, h2⟩
  have hmL : J.left.m ≤ J.whole.m := sideChain_m_le J 0
  have hmR : J.right.m ≤ J.whole.m := sideChain_m_le J 1
  have hWm := hA.hWm
  -- 8. the winner in the walk of `C`
  refine (IRS.seq (K₂ := 35038) (winQ_irs hI₆ hK ⟨by rwa [q6bL, q5bL],
      by rwa [q6bR, q5bR]⟩ (fun t0 l1 => ?_) fun t1 r1 => ?_) ?_).mono (by omega)
    fun _ h => h
  · rw [show J.ModB (c₆.nreg bL) (c₆.nreg bR) (c₆.nreg (accA + 3)) = J.left by
        unfold Merge.Junction.ModB; rw [ite_eq_left ⟨t0, l1⟩], cm_n] at we
    have t1 := tpos_lt J.left J.m₁
    have t2 := tpos_lt J.whole (J.m₁ + 2 * J.m₂)
    rwd [rr6 (sw 33) (by rne) (by rne), rr6 (sw 45 + 1) (by rne) (by rne),
      rr6 (sw 45) (by rne) (by rne), rr6 (sw 35) (by rne) (by rne), h33, h35, show sw 45 = sw (45 + 0) from rfl, h45,
      show sw (45 + 0) + 1 = sw (45 + 1) from rfl, h45]
    simp only [cstL, List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rw [show J.ModB (c₆.nreg bL) (c₆.nreg bR) (c₆.nreg (accA + 3)) = J.right by
        unfold Merge.Junction.ModB; rwd [ite_eq_right, ite_eq_left ⟨t1, r1⟩], cm_n] at we
    have t1 := tpos_lt J.right 0
    have t2 := tpos_lt J.whole J.m₁
    rwd [rr6 (sw 34) (by rne) (by rne), rr6 (sw 40 + 1) (by rne) (by rne),
      rr6 (sw 40) (by rne) (by rne), rr6 (sw 35) (by rne) (by rne), h34, h35, show sw 40 = sw (40 + 0) from rfl, h40,
      show sw (40 + 0) + 1 = sw (40 + 1) from rfl, h40]
    simp only [cstR, List.getD_cons_zero, List.getD_cons_succ]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  rintro c₇ hI₇ hA₇ hA₇' ⟨y1, y2, y3, y4⟩
  obtain ⟨w1, w2, w3⟩ := winVal_sem hI₆ hA.hst hA.hP hzR
    (fun h => by rw [q6bL, q5bL] at h; exact b2.1 h) (fun h => by rw [q6bR, q5bR] at h; exact b4.1 h)
    wpp we wpos
  rw [← y1] at w1
  rw [← y1, ← y2] at w2 w3
  have s7 : agreesOn r c₇ c₅, 240000 ≤ r → r < 250000 → ¬ (sw 1000 ≤ r ∧ r < sw 3200) →
      ¬ (sw 3230 ≤ r ∧ r < sw 3400) → ¬ (sw 4000 ≤ r ∧ r < sw 5000) → r ≠ yE → r ≠ yH := fun r h1 h2 a b d e f => by
    rw [y3 r e f (by rne) (by rne) (by rne), s6 r h1 h2 a b d]
  have q7D : c₇.nreg qD = q.2.2 := by
    rw [s7 qD (by rne) (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), q5D]
  have q7H : c₇.nreg qH = q.2.1 := by
    rw [s7 qH (by rne) (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), q5H]
  have q7P : c₇.nreg zP = c₃.nreg zP := by
    rw [s7 zP (by rne) (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), q5P]
  have hA7 : c₇.nreg ALLOC = c₆.nreg ALLOC := y3 _ (by rne) (by rne) (by rne) (by rne) (by rne)
  -- 9. the record
  refine (IRS.seq (K₂ := 8) (recS_irs hI₇ hK hA.hP (hA.ctxW hI₇) hzt (by rw [q7D]; exact u2.1 hf1)
    rfl (by rwa [q7D, q7P, show c₇.nreg zPh = c₃.nreg zPh by
                rw [s7 zPh (by rne) (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), q5Ph]]) w1 w2 (by rwa [q7D]) hzR hvz (by unfold recK; omega)) ?_).mono (by simp [recK]) fun _ h => h
  rintro c₈ hI₈ hA₈ hA₈' ⟨hRD, x1, x2, x3⟩
  rw [q7D, q7P] at hRD
  refine IRS.seq (K₂ := 7) (IRS.block _ hI₈ ⟨iscr_sw (by rne) (by rne), trivial⟩) ?_
  rintro c₉ hI₉ - - hc9
  have v9 : keeps c₉ c₈ [tH] := fun r hr => by
    rw [hc9]; exact upd_other _ _ _ hr
  have fr : PFr QW c c₉ := ((((((fr3.trans ⟨fun r h0 h1 h2 => b5 r h0
        (by intro h; apply h1; subst h; left; rne) (by intro h; apply h1; subst h; left; rne)
        (fun h => h1 (Or.inl ⟨by unfold sw at *; omega, by unfold sw at *; omega⟩)) h2, b6, b7⟩ fun _ h => h).trans ⟨fun r _ h1 _ => v5 r (by intro h; apply h1; subst h; left; rne),
        by omega, fun a _ => by rw [show c₅.nmem = c₄.nmem by rw [hc5]]⟩ fun _ h => h).trans
    ⟨fun r h0 h1 h2 => cf1 r h0
        (fun h => h1 (Or.inl ⟨h.1, by unfold sw at *; omega⟩))
        (fun h => h1 (Or.inl ⟨by unfold sw at *; omega, h.2⟩)) (fun h => h1 (Or.inr h)) h2, cf2, cf3⟩ fun _ h => h).trans ⟨fun r _ h1 _ => y3 r (by intro h; apply h1; subst h; left; rne)
        (by intro h; apply h1; subst h; left; rne) (by intro h; apply h1; subst h; left; rne)
        (by intro h; apply h1; subst h; left; rne) (by intro h; apply h1; subst h; left; rne),
        by omega, fun a _ => by rw [y4]⟩ fun _ h => h).trans ⟨fun r h0 h1 h2 => x1 r h0
        (by intro h; apply h1; subst h; left; rne) (by intro h; apply h1; subst h; left; rne)
        (by intro h; apply h1; subst h; left; rne) (by intro h; apply h1; subst h; left; rne)
        (by intro h; apply h1; subst h; left; rne) (by intro h; apply h1; subst h; left; rne) h2,
        x2, x3⟩ fun _ h => h).trans ⟨fun r _ h1 _ => v9 r (by intro h; apply h1; subst h; left; rne),
        by rw [v9 ALLOC (by rne)], fun a _ => by rw [show c₉.nmem = c₈.nmem by rw [hc9]]⟩
    fun _ h => h)
  have hR9 := fr.1 pR (not_oracle_sw (by rne) (by rne))
    (by unfold QW; rne) (by rne)
  -- 11. the store
  refine (store4_irs hI₉ hK (by rne) (by rne) (by rne) (by rwa [hR9])
    (by omega)).mono le_rfl ?_
  rintro c' ⟨w1, w2⟩
  rw [hR9, (hK.fix hI₉).2.1, show c₉.nreg tH = q.2.1 - 1 by
      rw [hc9]; simp only [regB, regI, upd_same]; rw [show c₈.nreg qH = q.2.1 by
                                                      rw [(fun r h1 h2 a b d e f g =>
                                                          x1 r (not_oracle_sw h1 h2) a b d e f g (by rne)) qH (by rne) (by rne) (by rne) (by rne) (by rne) (by rne) (by rne) (by rne), q7H], (hK.fix hI₈).2.1], v9 rL (by rne), v9 rR (by rne)] at w1
  refine ⟨⟨(1, q.2.1 - 1, c₈.nreg rL, c₈.nreg rR), ?_, ?_, ?_, ?_, seesInWhole_hit J P.sheared i q hzq rfl hzt ⟨u2.1 hf1, rfl⟩ hRD⟩,
    fun a ha hout => ?_, fun r h1 h2 => ?_, ?_⟩
  · rw_w1
  · rw_w1
  · rw_w1
  · rw_w1
  · rw [w1]; unfold mem4'
    simp_upd_3
    exact fr.2.2 a ha
  · rw [w2 r (by rne)]
    exact fr.1 r (not_oracle_sw (by grind) (by grind))
      (by unfold QW; unfold sw at *; omega) (by rne)
  · rw [w2 ALLOC (by rne)]; exact fr.2.1

open Classical in
/-- The cost of the candidate step of a query. -/
noncomputable def candK (κ0 κ1 F : ℕ → ℕ) (c₀ : Config) (J : Merge.Junction) (P : Polygon)
    (N₁ N₂ : NF) (L : List (ℕ × ℕ × ℕ)) (i j : ℕ) : ℕ :=
  if i = 0 then κ0 (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1)
  else κ1 (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1) +
    (if BruteQ J N₂ j (qPt J P i L j) then
      κ1 (c₀.nreg (sw 6)) * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) else 0)

theorem candK_le (κ0 κ1 F : ℕ → ℕ) (c₀ : Config) (J : Merge.Junction) (P : Polygon)
    (N₁ N₂ : NF) (L : List (ℕ × ℕ × ℕ)) (hi : i ≤ 1) (j : ℕ) :
    87100 + candK κ0 κ1 F c₀ J P N₁ N₂ L i j ≤
      qCost (fun D => κ0 D + κ1 D + 87100) F c₀ J P N₁ N₂ L i j := by
  grind [candK, qCost]

open Classical in
/-- **The per-query procedure from the candidate steps.** -/
theorem qry_of_cands (h0 : Cand0Spec) (h1 : Cand1Spec) :
    ∃ init0 Aux κ0,
      InitSpec init0 Aux κ0 ∧ QrySpec Aux := by
  obtain ⟨init0, cand0, Aux, κ0, hInit, hRob, hC0⟩ := h0
  obtain ⟨cand1, κ1, hC1⟩ := h1
  refine ⟨init0, Aux, κ0, hInit, fun sh => qryP (cand0 sh) (cand1 sh),
    fun D => κ0 D + κ1 D + 87100, ?_⟩
  intro sh Bs F X Ok hsh hBs hXl P W c₀ c J H N₁ N₂ E L i j hB hI hpJ hj hpA hpR hslot hroom
  have hle := candK_le κ0 κ1 F c₀ J P N₁ N₂ L hB.hi j
  refine (qry_run hB
    hI hpJ hj hpA hpR hslot ?_ (by omega)).mono hle fun c' h => h
  intro c' hI' hQS hqJ hend hacc hroom'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hB.hi with h0 | h0
  · subst h0
    rw [ite_eq_left rfl]
    exact auto hC0 sh Bs F X Ok hsh hBs hXl P W c₀ c' J H N₁ N₂ E _ hB.hA (hB.hAux rfl)
  · subst h0
    rwd [ite_eq_right]
    rw [show candK κ0 κ1 F c₀ J P N₁ N₂ L 1 j =
        κ1 (c₀.nreg (sw 6)) * (F (c₀.nreg (sw 5)) + c₀.nreg TLR + 1) +
          (if BruteQ J N₂ (c'.nreg qJ) (qPt J P 1 L j) then
            κ1 (c₀.nreg (sw 6)) * (N₁.arcs.length + 1) * (F (c₀.nreg (sw 5)) + 1) else 0) by
        grind [candK]] at hroom' ⊢
    exact hC1 sh Bs F X Ok hsh hBs hXl P W c₀ c' J H N₁ N₂ E _ hB.hA hI' hQS (hend rfl) hacc
      hroom'
