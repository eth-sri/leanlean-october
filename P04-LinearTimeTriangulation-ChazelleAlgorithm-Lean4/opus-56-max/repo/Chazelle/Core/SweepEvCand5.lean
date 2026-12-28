module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvEnv

/-!
# The sweep (WP-D), stage 3: one candidate (RAM), the composite

`evCand_irs`: soundness (`CandRes`) and completeness (`CandComp`) of one candidate.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepPrim SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {S₂ : Set (Set Point)} {ch : Set Point} {a : Point} {σ t : ℝ}
  {p n b d e h u T j x KG : ℕ} {c₃ c' : Config}

/-- **Completeness of a candidate**: a chord of `C` from `a` ending on the `C₁` part beyond the
start, before the far end of the chord of `C₂`, whose hit lies on the arcs `lo`, is accepted at
its attachment. -/
def CandComp (P : Polygon) (J : Merge.Junction) (S₂ : Set (Set Point)) (T j u d : ℕ) (a : Point)
    (σ : ℝ) (lo : Set Point) (c c' : Config) : Prop :=
  ∀ p t, J.whole.model.W.SideAttach (J.whole.shoot a σ) p t →
    J.whole.model.W.sidePt p t = rayPt a σ (J.whole.hitParam a σ) →
    (Lst J) < J.oW (p + t) → J.whole.model.W.sidePt p t ≠ J.shared →
    J.whole.hitParam a σ < J.right.hitParam a σ → rayPt a σ (J.whole.hitParam a σ) ∈ lo →
    ∃ h, J.whole.model.param P.sheared ⟨p, h⟩ = t ∧ AccAt P J S₂ T j u d a σ c c' p h

/-- The cost of a candidate. -/
def evCandK (Fg K KG : ℕ) : ℕ := evShotK Fg K + KG + 56500

attribute [grind =] evCandK

/-- The preparation of completeness: the genuine hit, its arrival and its offset. -/
theorem cand_prep {J : Merge.Junction} (hP : J.P.Simple)
    (hS₂ : S₂ ⊆ J.right.augChords) (hch : ch ∈ S₂)
    (ha : (σ = 1 ∧ a = Merge.lend ch) ∨ (σ = -1 ∧ a = Merge.rend ch)) (haR : a ∈ J.right.set)
    (hav : a ≠ J.shared) (ha₁ : a.2 ≤ J.left.top.2)
    (h1 : J.whole.model.W.SideAttach (J.whole.shoot a σ) p t)
    (h2 : J.whole.model.W.sidePt p t = rayPt a σ (J.whole.hitParam a σ))
    (h3 : (Lst J) < J.oW (p + t)) (h4 : J.whole.model.W.sidePt p t ≠ J.shared)
    (h5 : J.whole.hitParam a σ < J.right.hitParam a σ) :
    Genuine J.left a σ (J.whole.hitParam a σ) ∧
      J.whole.hitParam a σ < (Merge.rend ch).1 - (Merge.lend ch).1 ∧
      ∃ d, MValid J d t ∧ mEdge J d = p ∧
        Arrival J.left.model.W (rayPt a σ (J.whole.hitParam a σ)) σ
          ((b₁ J + d) % J.left.model.W.n) t := by
  obtain ⟨hfr, -, -, hR, -⟩ := right_hit_end (hS₂ hch) ha
  obtain ⟨hg⟩ := auto map_complete hP ha₁ _ (auto whole_free_end)
  grind

theorem mod_back (hb : b < n) (hd : d < n) : ((b + d) % n + n - b) % n = d := by
  rcases Nat.lt_or_ge (b + d) n with h | h
  · rw [Nat.mod_eq_of_lt h, show b + d + n - b = d + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hd]
  · rw [show (b + d) % n = b + d - n by rwd [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt], show b + d - n + n - b = d by omega, Nat.mod_eq_of_lt hd]

/-- Same key and best candidate. -/
def SameKB (c c' : Config) : Prop :=
  c'.nreg kE = c.nreg kE ∧ c'.nreg kH = c.nreg kH ∧ ∀ r, BestR r → c'.nreg r = c.nreg r

theorem bestSame_lift {c : Config} (hs : SameKB c c₃) (h : BestSame c₃ c') : BestSame c c' :=
  ⟨h.1.trans (hs.2.2 _ (Or.inl rfl)), h.2.1.trans (auto hs.2.2),
    h.2.2.1.trans (auto hs.2.2),
    h.2.2.2.1.trans (lblOf_congr fun q hq => auto hs.2.2 q),
    h.2.2.2.2.trans (auto hs.2.2)⟩

theorem offerRel_lift {P : Polygon} {J : Merge.Junction} {c : Config}
    (hs : SameKB c c₃) (hO : OfferRel P J c₃ c' e h u d) : OfferRel P J c c' e h u d := by
  obtain ⟨eKE⟩ := hs
  have eLb : c₃.lblOf bN bL = c.lblOf bN bL :=
    auto lblOf_congr
  grind [OfferRel, BestSame]

theorem tabUpd_congr {m m' : ℕ → ℕ}
    (hm : x ≠ T + 3 * j → x ≠ T + 3 * j + 1 → x ≠ T + 3 * j + 2 → m' x = m x) :
    tabUpd m' T j e h x = tabUpd m T j e h x := by
  unfold tabUpd upd
  grind

theorem accAt_lift {P : Polygon} {J : Merge.Junction}
 {c : Config} (hs : SameKB c c₃)
    (hA : c.nreg ALLOC ≤ c₃.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem)
    (hacc : AccAt P J S₂ T j u d a σ c₃ c' e h) : AccAt P J S₂ T j u d a σ c c' e h :=
  ⟨hacc.1, fun x hx => by
    rwd [hacc.2.1]
    grind [tabUpd_congr], offerRel_lift hs hacc.2.2⟩

theorem rejAt_lift {c : Config} (hs : SameKB c c₃) (hA : c.nreg ALLOC ≤ c₃.nreg ALLOC)
    (hm : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem) (hr : RejAt c₃ c') : RejAt c c' :=
  ⟨fun x hx => (auto hr.1 x).trans (hm x hx), bestSame_lift hs hr.2⟩

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

set_option hygiene false

local macro "refine_mono" : tactic => `(tactic| (
    refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hI₁ rfl)) (by omega) ?_
    rintro c' rfl
    refine rejQ c₁ frR1 hA₁ (fun x hx => fr1.2.2 x hx) best1 ?_))

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
/-- **One candidate.** -/
theorem evCand_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) {g : Stmt}
    (hgen : GenOK P W c₀ J g KG) {L : List ℕ} (hL : ∀ a ∈ L, a < N₁.arcs.length)
    (hgK : c.nreg wGK = L.length) (hAB : c.nreg wGB + 4 * L.length ≤ c.nreg ALLOC)
    (harcs : ∀ k, k < L.length → ShotList.arcAt c.nmem (c.nreg wGB) k =
      nArc J.left.model P.sheared N₁ (L.getD k 0))
 (hch : ch ∈ N₂.F J.right.model P.sheared)
    (hD : c.nreg oD ≤ 1)
    (ha : (dirOf (c.nreg oD) = 1 ∧ a = Merge.lend ch) ∨ (dirOf (c.nreg oD) = -1 ∧ a = Merge.rend ch))
    {s : SymPt} (hsym : c.SymPtIn oSym s) (hsl : s.Lt P.n) (hse : s.eval P.sheared = a)
    (habs : AbsRec P c oAbsA a.1 J.left.radius) (haR : a ∈ J.right.set) (hav : a ≠ J.shared)
    (ha₁ : a.2 ≤ J.left.top.2)
    (hfe : c.nreg oFE < J.right.model.W.n)
    (hfp : J.right.model.ProperPos P.sheared P.n ⟨c.nreg oFE, c.nreg oFC⟩)
    (hfar : J.right.model.pos P.sheared ⟨c.nreg oFE, c.nreg oFC⟩ =
      if c.nreg oD = 1 then Merge.rend ch else Merge.lend ch)
    (hj : 2 * c.nreg oK + c.nreg oS < 2 * N₂.nChords)
    (hk : P.PosW J (c.nreg kE) (c.nreg kH)) (hb : c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH))
    (hbF : c.nreg bF ≤ 1) (hbN : c.nreg bN ≤ 4)
    (hroom : c.nreg ALLOC + evCandK (F (c₀.nreg (sw 5))) L.length KG ≤ W) :
    IRS P W c₀ (evCand sh g) c (evCandK (F (c₀.nreg (sw 5))) L.length KG) (fun c' =>
      CandRes P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * c.nreg oK + c.nreg oS)
        (c.nreg oUp) (c.nreg oDn) a (dirOf (c.nreg oD)) c c' ∧
      CandComp P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * c.nreg oK + c.nreg oS)
        (c.nreg oUp) (c.nreg oDn) a (dirOf (c.nreg oD))
        (ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) L.length []) c c' ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC) := by
  have hP := E.hP
  have hS₂ : N₂.F J.right.model P.sheared ⊆ J.right.augChords := E.hNF₂.1.2.1
  have hS₂f := E.hNF₂.1.1
  set_S₂
  set σ := dirOf (c.nreg oD) with hσd
  obtain ⟨hmd, hmwf, hm0, hcd⟩ := E.md hI
  subst hse
  set lo := ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) L.length [] with hlo
  -- the rejection
  have rejQ : ∀ c' : Config,
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC) →
      c.nreg ALLOC ≤ c'.nreg ALLOC → (sameBelow (c.nreg ALLOC) c'.nmem c.nmem) →
      (agreesOn r c' c, BestR r) →
      (∀ p t, J.whole.model.W.SideAttach (J.whole.shoot (s.eval P.sheared) σ) p t →
        J.whole.model.W.sidePt p t =
          rayPt (s.eval P.sheared) σ (J.whole.hitParam (s.eval P.sheared) σ) →
        (Lst J) < J.oW (p + t) → J.whole.model.W.sidePt p t ≠ J.shared →
        J.whole.hitParam (s.eval P.sheared) σ < J.right.hitParam (s.eval P.sheared) σ →
        rayPt (s.eval P.sheared) σ (J.whole.hitParam (s.eval P.sheared) σ) ∈ lo → False) →
      CandRes P J S₂ (c.nreg cTB) (2 * c.nreg oK + c.nreg oS) (c.nreg oUp) (c.nreg oDn)
        (s.eval P.sheared) σ c c' ∧
      CandComp P J S₂ (c.nreg cTB) (2 * c.nreg oK + c.nreg oS) (c.nreg oUp) (c.nreg oDn)
        (s.eval P.sheared) σ lo c c' ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC := by
    intro c' hr hA hm hB hno
    refine ⟨Or.inl ⟨hm, hB _ (Or.inl rfl), auto hB, auto hB,
      lblOf_congr fun q hq => auto hB q,
      hB _ (auto Or.inr)⟩, fun p t h1 h2 h3 h4 h5 h6 =>
        by grind, hr, hA⟩
  -- 1. the shot
  refine IRS.mono
    (IRS.seq (K₂ := KG + 56500)
    (evShot_irs E.hsh E.hBs E.hXl hI E.hK E.hG E.hWh hP E.hX E.hcap E.hOk₁ E.hNF₁ E.hsg₁ hmd hmwf
      hm0 (E.ctx1' hI) hcd hL hgK hAB harcs hsym hsl haR hav ha₁ hD (by
      grind)) ?_)
    (by grind) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨⟨f1, f2, f3⟩, fr1⟩
  have k01 := (E.hK.fix hI₁).1
  have keep1 : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → ¬ ShW r :=
    fun r h1 h2 h3 => auto fr1.1 r (not_oracle_sw h1 h2)
  have nShW : ∀ r, ShW r → CandR r := fun r hr => by
    unfold ShW RS eF eNo sw at hr; unfold CandR sw; omega
  have best1 : agreesOn r c₁ c, BestR r := fun r hr => keep1 r
    (by unfold BestR LblR bF bE bH bN bL sw at hr; omega)
    (by unfold BestR LblR bF bE bH bN bL sw at hr; omega)
    (by unfold BestR LblR bF bE bH bN bL sw at hr; unfold ShW RS eF eNo sw; omega)
  have frR1 : agreesOn r c₁ c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC :=
    fun r hr h1 h2 => auto fr1.1 r
  -- the completeness data
  have prep := fun (p : ℕ) (t : ℝ) h1 h2 h3 h4 h5 =>
    auto cand_prep (S₂ := S₂) hP hS₂ hch ha haR hav ha₁ (p := p) (t := t)
  by_cases hF : c₁.nreg K0 < c₁.nreg eF
  · rw [k01] at hF
    obtain ⟨τ, hτ, huq, hAle, hA1, hA0⟩ := auto f3
    refine IRS.mono (K := KG + 56498 + 2) (IRS.ifT (by omega) ?_) (by omega)
      fun _ h => h
    by_cases hAr : c₁.nreg K0 < c₁.nreg eA
    · rw [k01] at hAr
      obtain ⟨hpe, hppA, hArr, hnorm⟩ := hA1 (by omega)
      refine IRS.mono (K := KG + 56496 + 2) (IRS.ifT (by omega) ?_) (by omega)
        fun _ h => h
      -- 2. the genuineness check
      have eD1 : c₁.nreg oD = c.nreg oD := keep1 _ (by unfold oD sw; norm_num) (by unfold oD sw; norm_num)
        (by unfold ShW RS oD eF eNo sw; omega)
      have habs1 : AbsRec P c₁ oAbsA (s.eval P.sheared).1 J.left.radius := ShotList.absRec_copy habs
        (keep1 _ (by grind) (by grind)
          (by unfold ShW RS oAbsA eF eNo sw; omega))
        (keep1 _ (by grind) (by grind)
          (by unfold ShW RS oAbsA eF eNo sw; omega))
        (keep1 _ (by grind) (by grind)
          (by unfold ShW RS oAbsA eF eNo sw; omega))
        (keep1 _ (by grind) (by grind)
          (by unfold ShW RS oAbsA eF eNo sw; omega))
      refine IRS.seq (K₁ := KG) (K₂ := 56496) (hgen c₁ (s.eval P.sheared) σ τ hI₁ (by grind)
        (by omega) (by grind) habs1 haR hav ha₁ hτ hpe hppA hArr) ?_
      rintro c₂ hI₂ hA₂ hA₂' ⟨hbG, frG⟩
      have k02 : c₂.nreg K0 = 0 := (E.hK.fix hI₂).1
      have keep2' : agreesOn r c₂ c, (sw 2200 ≤ r ∧ r < sw 2240) ∨ (sw 2283 < r ∧ r < sw 3000) := fun r hr => (fun r h1 h2 h3 h4 => (frG.1 r (not_oracle_sw h1 h2) h4 (by grind)).trans
            (keep1 r h1 h2 h3)) r (by grind)
        (by grind) (by unfold ShW RS eF eNo sw at *; omega)
        (by unfold GR cG sw at *; omega)
      have keepA2 : agreesOn r c₂ c₁, eA ≤ r → r ≤ eA + 2 := fun r h1 h2 =>
        frG.1 r (not_oracle_sw (by grind) (by grind))
          (by unfold GR cG eA sw at *; omega) (by unfold eA ALLOC sw at *; omega)
      have nGR : ∀ r, GR r → CandR r := fun r hr => by unfold GR cG sw at hr; unfold CandR sw; omega
      have frR2 : agreesOn r c₂ c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC :=
        fun r hr h1 h2 => (frG.1 r hr (fun h => h1 (nGR r h)) h2).trans (auto frR1 r)
      have best2 : agreesOn r c₂ c, BestR r := fun r hr => by
        rw [← best1 r hr]
        exact frG.1 r (not_oracle_sw (by unfold BestR LblR bF bE bH bN bL sw at hr; omega)
          (by unfold BestR LblR bF bE bH bN bL sw at hr; omega))
          (by unfold BestR LblR bF bE bH bN bL at hr; unfold GR cG sw at *; omega)
          (by unfold BestR LblR bF bE bH bN bL ALLOC sw at *; omega)
      have hm2c : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := fun x hx =>
        (auto frG.2.2 x).trans (fr1.2.2 x hx)
      by_cases hGb : c₂.nreg K0 < c₂.nreg cG
      · rw [k02] at hGb
        refine IRS.mono (K := 56494 + 2) (IRS.ifT (by omega) ?_) (by omega) fun _ h => h
        -- 3. the far-end test
        have eE1 := keepA2 (eA + 1) (by omega) (by omega)
        have eFE : c₂.nreg oFE = c.nreg oFE := keep2' _ (Or.inl ⟨by unfold oFE sw; omega,
          by unfold oFE sw; omega⟩)
        have eFC : c₂.nreg oFC = c.nreg oFC := keep2' _ (Or.inl ⟨by unfold oFC sw; omega,
          by unfold oFC sw; omega⟩)
        have eD2 : c₂.nreg oD = c.nreg oD := keep2' _ (Or.inl ⟨by unfold oD sw; omega,
          by unfold oD sw; omega⟩)
        have hw : J.left.model.pos P.sheared ⟨c₁.nreg (eA + 1), c₁.nreg (eA + 2)⟩ =
            rayPt (s.eval P.sheared) σ τ := hArr.2.2.2.1
        have hy1 : |(J.left.model.pos P.sheared ⟨c₁.nreg (eA + 1), c₁.nreg (eA + 2)⟩).2| <
            J.left.radius := by
          rw [hw, Visibility.rayPt_snd]
          rw [show J.left.radius = J.right.radius from rfl]
          exact lt_of_le_of_lt (J.right.abs_le_coordBound_of_mem_set haR).2
            J.right.coordBound_lt_radius
        have hy2 : |(J.right.model.pos P.sheared ⟨c.nreg oFE, c.nreg oFC⟩).2| <
            J.right.radius := by
          rw [hfar]
          obtain ⟨-, -, -, -, hl2, hr2⟩ := right_hit_end (hS₂ hch) ha
          split_ifs <;> [rw [hr2]; rw [hl2]] <;>
          exact lt_of_le_of_lt (J.right.abs_le_coordBound_of_mem_set haR).2
            J.right.coordBound_lt_radius
        refine IRS.seq (K₁ := 34000) (K₂ := 22494) (farChk_irs hI₂ E.hK (E.ctx1' hI₂) (E.ctx2' hI₂)
          (by omega) (by grind) (by grind)
          (by omega) (by grind) (by grind)
          (by omega) (by
            grind)) ?_
        rintro c₃ hI₃ hA₃ hA₃' ⟨hbF', frF⟩
        rw [eE1, keepA2 (eA + 2) (by omega) (by omega), eFE, eFC, eD2, hw, hfar] at hbF'
        -- the bit is the far-end condition
        have hbFr := hbF'.congr (show (if c.nreg oD = 1 then (rayPt (s.eval P.sheared) σ τ).1 <
              (if c.nreg oD = 1 then Merge.rend ch else Merge.lend ch).1
            else (if c.nreg oD = 1 then Merge.rend ch else Merge.lend ch).1 <
              (rayPt (s.eval P.sheared) σ τ).1) ↔ τ < (Merge.rend ch).1 - (Merge.lend ch).1 by
            rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hd1 : c.nreg oD = 1 := by
                by_contra h; rw [hσd] at h1; unfold dirOf at h1; grind
              rw [ite_eq_left hd1, ite_eq_left hd1, Visibility.rayPt_fst, h1, h2]
              constructor <;> grind <;> linarith
            · have hd1 : c.nreg oD ≠ 1 := by
                intro h; rw [hσd] at h1; unfold dirOf at h1; grind
              rw [ite_eq_right hd1, ite_eq_right hd1, Visibility.rayPt_fst, h1, h2]
              constructor <;> grind <;> linarith)
        have k03 : c₃.nreg K0 = 0 := (E.hK.fix hI₃).1
        have keep3 : agreesOn r c₃ c₂, ¬ (cAW ≤ r ∧ r ≤ cFr) → bandOf r ∉ oracleBands → r ≠ ALLOC := fun r h1 h2 h3 => auto frF.1 r
        have frR3 : agreesOn r c₃ c, bandOf r ∉ oracleBands → ¬ CandR r → r ≠ ALLOC :=
          fun r hr h1 h2 => (keep3 r (fun h => h1 ((fun r hr => by
            unfold cAW cFr sw at hr; unfold CandR sw; omega) r h)) hr h2).trans (auto frR2 r)
        have best3 : agreesOn r c₃ c, BestR r := fun r hr => by
          rw [← best2 r hr]
          exact keep3 r (by unfold BestR LblR bF bE bH bN bL at hr; unfold cAW cFr sw at *; omega)
            (not_oracle_sw (by unfold BestR LblR bF bE bH bN bL sw at hr; omega)
              (by unfold BestR LblR bF bE bH bN bL sw at hr; omega))
            (by unfold BestR LblR bF bE bH bN bL ALLOC sw at *; omega)
        have hA3c : c.nreg ALLOC ≤ c₃.nreg ALLOC := (hA₁.trans frG.2.1).trans frF.2.1
        have hm3c : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem := fun x hx =>
          (auto frF.2.2 x).trans (hm2c x hx)
        by_cases hFr : c₃.nreg K0 < c₃.nreg cFr
        · rw [k03] at hFr
          refine IRS.mono (K := 22300 + 2) (IRS.ifT (by omega) ?_) (by omega)
            fun _ h => h
          -- 4. the accepting tail
          have kc3 : agreesOn r c₃ c, (sw 2200 ≤ r ∧ r < sw 2240) ∨ (sw 2283 < r ∧ r < sw 3000) := fun r hr => by
            rw [auto keep3 r (by unfold cAW cFr sw at *; omega)
              (not_oracle_sw (by grind) (by grind))]
            exact keep2' r hr
          have kA3 : agreesOn r c₃ c₁, eA ≤ r → r ≤ eA + 2 := fun r h1 h2 => by
            rw [keep3 r (by unfold cAW cFr eA sw at *; omega)
              (not_oracle_sw (by unfold eA sw at h1; omega) (by unfold eA sw at h2; omega))
              (by unfold ALLOC eA sw at *; omega)]
            exact keepA2 r h1 h2
          have e31 := kA3 (eA + 1) (by omega) (by omega)
          have e32 := kA3 (eA + 2) (by omega) (by omega)
          have hs3 : SameKB c c₃ := ⟨kc3 _ (Or.inr ⟨by unfold kE sw; omega, by unfold kE sw; omega⟩),
            kc3 _ (Or.inr ⟨by unfold kH sw; omega, by unfold kH sw; omega⟩), best3⟩
          have eK3 : c₃.nreg oK = c.nreg oK := kc3 _ (Or.inl ⟨by grind, by grind⟩)
          have eS3 : c₃.nreg oS = c.nreg oS := kc3 _ (Or.inl ⟨by unfold oS sw; omega, by unfold oS sw; omega⟩)
          refine (evAccT_irs (S₂ := S₂) hI₃ E.hK E.hM hP hS₂ hS₂f hch ha haR hav ha₁ (hbG.2.1 (by have := hbG.1; omega)) (hbFr.2.1 (by have := hbFr.1; omega))
            (by omega) (by grind) (by grind)
            (by grind) E.ctxW E.hgw (by rw [hs3.1, hs3.2.1]; omega)
            (by rw [hs3.2.2 _ (Or.inl rfl), hs3.2.2 _ (Or.inr (Or.inl rfl)),
              hs3.2.2 _ (auto Or.inr)]; omega)
            (by rw [hs3.2.2 _ (Or.inl rfl)]; omega)
            (by rw [hs3.2.2 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; omega)
            (by rw [E.tb' hI₃]; exact E.hT) (by rw [E.tb' hI₃, eK3, eS3]; have := E.hTW; omega) E.hWn (by unfold evCandK at hroom; omega)).mono le_rfl ?_
          rintro c' ⟨hacc, hrej, hfr4, hA4⟩
          rw [e31, e32, (E.tb' hI₃).trans (E.tb' hI).symm, eK3, eS3, kc3 _ (Or.inl ⟨by unfold oUp sw; omega, by unfold oUp sw; omega⟩), kc3 _ (Or.inl ⟨by unfold oDn sw; omega, by unfold oDn sw; omega⟩)] at hacc
          rw [e31, e32] at hrej
          refine ⟨?_, ?_, fun r hr h1 h2 => (auto hfr4 r).trans (auto frR3 r), hA3c.trans hA4⟩
          · by_cases hMV : SweepEv.MVal J ((c₁.nreg (eA + 1) + J.left.model.W.n - b₁ J) %
                J.left.model.W.n) (c₁.nreg (eA + 2))
            · exact Or.inr ⟨_, _, accAt_lift hs3 hA3c hm3c (hacc hMV)⟩
            · exact Or.inl (rejAt_lift hs3 hA3c hm3c (hrej hMV))
          · intro p t h1 h2 h3 h4 h5 h6
            obtain ⟨hg, -, d₀, hv₀, hpd, harr₀⟩ := auto prep p t
            have hτT := auto huq
            subst hτT
            obtain ⟨hpq, htq⟩ := auto arrival_unique hP ha₁ _ hg hArr harr₀
            have hdd : (c₁.nreg (eA + 1) + J.left.model.W.n - b₁ J) %
                J.left.model.W.n = d₀ := by
              rw [hpq]
              exact mod_back (b₁_lt (J := J)) (lt_of_lt_of_le hv₀.1 (E₁_le hP))
            have hacc' := accAt_lift hs3 hA3c hm3c (hacc (by
                rw [hdd]
                refine ⟨hv₀.1, hv₀.2.1, fun h => hv₀.2.2.1 ⟨h.1, h.2.1, fun ht0 => h.2.2 ?_⟩⟩
                grind))
            rw [hdd, hpd] at hacc'
            refine ⟨_, ?_, hacc'⟩
            obtain ⟨-, hmem, hS, hpt, -⟩ := hacc'.1
            exact (auto (FactsChain.walkAx J.whole hP).attach_unique (F₂plus_subset J hS₂ hmem) hS h1).2
        · rw [k03] at hFr
          have hnlt : ¬ τ < (Merge.rend ch).1 - (Merge.lend ch).1 := fun h => by
            have := hbFr.2.2 h; omega
          refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hI₃ rfl)) (by omega) ?_
          rintro c' rfl
          refine rejQ c₃ frR3 hA3c hm3c best3 ?_
          intro p t h1 h2 h3 h4 h5 h6
          grind
      · rw [k02] at hGb
        have hng : ¬ Genuine J.left (s.eval P.sheared) σ τ := fun h => by have := hbG.2.2 h; omega
        refine IRS.mono (K := 0 + 2) (auto IRS.ifF _ (IRS.skip hI₂ rfl)) (by omega) ?_
        rintro c' rfl
        refine rejQ c₂ frR2 (hA₁.trans frG.2.1) hm2c best2 ?_
        intro p t h1 h2 h3 h4 h5 h6
        grind
    · rw [k01] at hAr
      have hA0' : c₁.nreg eA ≠ 1 := by omega
      refine_mono
      intro p t h1 h2 h3 h4 h5 h6
      obtain ⟨hg, -, d, -, -, harr⟩ := auto prep p t
      have := auto huq
      grind
  · rw [k01] at hF
    refine_mono
    grind
