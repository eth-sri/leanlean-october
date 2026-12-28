module

public import Chazelle.Auto
public import Chazelle.Core.SweepEvLab
public import Chazelle.Core.SweepEvSpec

/-!
# The sweep (WP-D), stage 3: the offer of a candidate to the minimum (RAM)

`offerC`: the candidate position `(cME, eA + 2)` of the walk of `C` is compared (offsets from
`gW`) with the current key `(kE, kH)`; if it is beyond the key it is offered to the best
candidate `(bF; bE, bH)` with the labels `oUp, oDn` (label list `bN, bL`): a smaller candidate
replaces it, an equal one adds its labels.
-/

namespace Chazelle.Core.SweepEv

open Machine Machine.Stmt Programs SweepIo SweepPrim WalkEmbed SweepRam Sweep

@[expose] public section

def kE : ℕ := sw 2400
def kH : ℕ := sw 2401
def bF : ℕ := sw 2410
def bE : ℕ := sw 2411
def bH : ℕ := sw 2412
def bN : ℕ := sw 2413
def bL : ℕ := sw 2414
def cO : ℕ := sw 2280
def cO2 : ℕ := sw 2282
def cGW : ℕ := sw 659

/-- The offset (from `gW`) of a position of the walk of `C`. -/
noncomputable def _root_.Chazelle.Polygon.offK (P : Polygon) (J : Merge.Junction) (e h : ℕ) : ℝ :=
  off J.whole.model.W.n (gW J) (J.whole.model.key P.sheared ⟨e, h⟩)

/-- Take the candidate. -/
def takeL : List Instr :=
  [.constN bF 1, .copyN bE cME, .copyN bH (eA + 2), .constN bN 2, .copyN bL oUp, .copyN (bL + 1) oDn]

/-- Compare with the best candidate. -/
def offCmp' : Stmt :=
  callOff (sw 2) cME (eA + 2) bE bH cGW cO2 ;;
    .ifLtN K0 cO2 (block takeL) (.ifLtN K0 (cO2 + 1) .skip
      (addLab bN bL oUp ;; addLab bN bL oDn))

/-- **The offer of a candidate.** -/
def offerC : Stmt :=
  callOff (sw 2) cME (eA + 2) kE kH cGW cO ;;
    .ifLtN K0 (cO + 1) (.ifLtN K0 bF offCmp' (block takeL)) .skip

/-- The registers of the best candidate. -/
def BestR (q : ℕ) : Prop := q = bF ∨ q = bE ∨ q = bH ∨ LblR bN bL q

attribute [grind =] kE kH bF bE bH bN bL cO cO2 cGW BestR

/-- The best-candidate state is unchanged. -/
def BestSame (c c' : Config) : Prop :=
  c'.nreg bF = c.nreg bF ∧ c'.nreg bE = c.nreg bE ∧ c'.nreg bH = c.nreg bH ∧
    c'.lblOf bN bL = c.lblOf bN bL ∧ c'.nreg bN = c.nreg bN

/-- **The outputs of the offer.** -/
def OfferOut (P : Polygon) (J : Merge.Junction) (c c' : Config) : Prop :=
  c'.nreg bF ≤ 1 ∧ c'.nreg bN ≤ 4 ∧
  (¬ P.offK J (c.nreg kE) (c.nreg kH) < P.offK J (c.nreg cME) (c.nreg (eA + 2)) → BestSame c c') ∧
  (P.offK J (c.nreg kE) (c.nreg kH) < P.offK J (c.nreg cME) (c.nreg (eA + 2)) →
    (c.nreg bF ≠ 1 ∨ P.offK J (c.nreg cME) (c.nreg (eA + 2)) < P.offK J (c.nreg bE) (c.nreg bH)) →
    c'.nreg bF = 1 ∧ c'.nreg bE = c.nreg cME ∧ c'.nreg bH = c.nreg (eA + 2) ∧
    c'.lblOf bN bL = [c.nreg oUp, c.nreg oDn] ∧ c'.nreg bN = 2) ∧
  (P.offK J (c.nreg kE) (c.nreg kH) < P.offK J (c.nreg cME) (c.nreg (eA + 2)) → c.nreg bF = 1 →
    P.offK J (c.nreg cME) (c.nreg (eA + 2)) = P.offK J (c.nreg bE) (c.nreg bH) →
    c'.nreg bF = 1 ∧ c'.nreg bE = c.nreg bE ∧ c'.nreg bH = c.nreg bH ∧
    c'.lblOf bN bL = addL (addL (c.lblOf bN bL) (c.nreg oUp)) (c.nreg oDn)) ∧
  (P.offK J (c.nreg kE) (c.nreg kH) < P.offK J (c.nreg cME) (c.nreg (eA + 2)) → c.nreg bF = 1 →
    P.offK J (c.nreg bE) (c.nreg bH) < P.offK J (c.nreg cME) (c.nreg (eA + 2)) → BestSame c c') ∧
  EFr (fun q => BestR q ∨ (cO ≤ q ∧ q ≤ cO2 + 1)) c c'

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

set_option hygiene false

local macro "simp_takeL" : tactic => `(tactic| (
    simp only [takeL, regB, regI, upd, bF, bE, bH, bN, bL, cME, eA, oUp, oDn, sw]; simp))

theorem takeL_val (m f : ℕ → ℕ) :
    regB m takeL f bF = 1 ∧ regB m takeL f bE = f cME ∧ regB m takeL f bH = f (eA + 2) ∧
    regB m takeL f bN = 2 ∧ regB m takeL f bL = f oUp ∧ regB m takeL f (bL + 1) = f oDn ∧
    (∀ q, ¬ BestR q → regB m takeL f q = f q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q hq => regB_other _ _ _ fun i hi => ?_⟩
  · simp_takeL
  · simp_takeL
  · simp_takeL
  · simp_takeL
  · simp_takeL
  · simp_takeL
  grind [takeL, dstI]

theorem lblOf_take {c c' : Config} (h1 : c'.nreg bN = 2) (h2 : c'.nreg bL = c.nreg oUp)
    (h3 : c'.nreg (bL + 1) = c.nreg oDn) : c'.lblOf bN bL = [c.nreg oUp, c.nreg oDn] := by
  unfold Config.lblOf; rw [h1]; simp [List.range_succ, h2, h3]

theorem lblOf_congr {c c' : Config} (h : agreesOn q c' c, LblR bN bL q) :
    c'.lblOf bN bL = c.lblOf bN bL := by
  unfold Config.lblOf
  rw [h bN (Or.inl rfl)]
  apply List.map_congr_left
  grind

theorem bestR_reg {q : ℕ} (h : BestR q ∨ (cO ≤ q ∧ q ≤ cO2 + 1)) : sw 2280 ≤ q ∧ q ≤ sw 2417 := by
  grind

set_option maxRecDepth 100000 in
/-- **The offer of a candidate.** -/
theorem offerC_irs {J : Merge.Junction} (hI : IInv W c₀ c) (hK₀ : Consts c₀)
    (hctx : ChainCtx P W c (sw 2) J.whole) (hgw : c.nreg cGW = gW J)
    (hgn : gW J < J.whole.model.W.n)
    (hc : P.PosW J (c.nreg cME) (c.nreg (eA + 2))) (hk : P.PosW J (c.nreg kE) (c.nreg kH))
    (hb : c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH)) (hbF : c.nreg bF ≤ 1)
    (hbN : c.nreg bN ≤ 4) (hroom : c.nreg ALLOC + 22200 ≤ W) :
    IRS P W c₀ offerC c 22200 (OfferOut P J c) := by
  set oc := P.offK J (c.nreg cME) (c.nreg (eA + 2)) with hoc
  set ok := P.offK J (c.nreg kE) (c.nreg kH) with hok
  set ob := P.offK J (c.nreg bE) (c.nreg bH) with hob
  refine IRS.seq (K₂ := 11192) (auto callOff_irs hI hctx
    ⟨by norm_num [sw], by norm_num [sw], by unfold cME sw; norm_num, by unfold cME sw; norm_num,
      by unfold eA sw; norm_num, by unfold eA sw; norm_num, by unfold kE sw; norm_num,
      by unfold kE sw; norm_num, by unfold kH sw; norm_num, by unfold kH sw; norm_num,
      by unfold cGW sw; norm_num, by unfold cGW sw; norm_num⟩
    ⟨by unfold cO sw; norm_num, by unfold cO sw; norm_num⟩ hc.1 hk.1 (by rwa [hgw])
    hc.2.1 hk.2.1 hc.2.2 hk.2.2) ?_
  rintro c₁ hI₁ hA₁ hA₁' ⟨b1, b2, k₁, ha₁, hm₁⟩
  rw [show ((c.nreg cGW : ℕ)) = (gW J : ℝ) by rw [hgw]] at b1 b2
  change BitIs c₁ (cO + 1) (ok < oc) at b2
  have kk₁ : agreesOn r c₁ c, ¬ (cO ≤ r ∧ r ≤ cO2 + 1) → bandOf r ∉ oracleBands → r ≠ ALLOC := fun r h1 h2 h3 => k₁ r h2 (fun h => h1 ⟨by omega, by
        unfold cO cO2 sw at *; omega⟩) (fun h => h1 ⟨by omega, by unfold cO cO2 sw at *; omega⟩) h3
  have ksw₁ : agreesOn r c₁ c, 240000 ≤ r → r < 250000 → ¬ (cO ≤ r ∧ r ≤ cO2 + 1) :=
    fun r h1 h2 h3 => kk₁ r h3 (not_oracle_sw h1 h2) (by unfold ALLOC; omega)
  have k01 := (hK₀.fix hI₁).1
  have fr1 : EFr (fun q => BestR q ∨ (cO ≤ q ∧ q ≤ cO2 + 1)) c c₁ :=
    ⟨fun r hr hX hra => kk₁ r (fun h => hX (Or.inr h)) hr hra, ha₁, hm₁⟩
  have same1 : agreesOn r c₁ c, BestR r := fun r hr => ksw₁ r
    (by have := bestR_reg (Or.inl hr); unfold sw at this; omega)
    (by have := bestR_reg (Or.inl hr); unfold sw at this; omega)
    (by unfold BestR LblR bF bE bH bN bL cO cO2 sw at *; omega)
  have bs1 : BestSame c c₁ := ⟨same1 _ (Or.inl rfl), same1 _ (Or.inr (Or.inl rfl)),
    same1 _ (Or.inr (Or.inr (Or.inl rfl))), lblOf_congr fun q hq => same1 q (Or.inr (Or.inr (Or.inr hq))),
    same1 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  -- the take block from a configuration `c₂` agreeing with `c` outside the scratch
  have takeIRS : ∀ c₂ : Config, IInv W c₀ c₂ → EFr (fun q => BestR q ∨ (cO ≤ q ∧ q ≤ cO2 + 1)) c c₂ →
      (agreesOn r c₂ c, r = cME ∨ r = eA + 2 ∨ r = oUp ∨ r = oDn) →
      ok < oc → (c.nreg bF ≠ 1 ∨ oc < ob) →
      IRS P W c₀ (block takeL) c₂ 6 (OfferOut P J c) := by
    intro c₂ hI₂ fr2 hr2 hlt0 hcase
    refine (IRS.block takeL hI₂ (by
        exact ⟨⟨auto iscr_sw', by omega⟩, auto iscr_sw',
          auto iscr_sw', ⟨auto iscr_sw', by omega⟩,
          auto iscr_sw', iscr_sw (by unfold bL sw; norm_num)
            (by unfold bL sw; norm_num), trivial⟩)).mono le_rfl ?_
    rintro c' hc'
    obtain ⟨t1, t2, t3, t4, t5, t6, tO⟩ := takeL_val c₂.nmem c₂.nreg
    have e1 : c'.nreg bF = 1 := by rwa [hc']
    have e4 : c'.nreg bN = 2 := by rwa [hc']
    refine ⟨by omega, by omega, absurd hlt0, fun _ _ => ⟨e1, by rw [hc']; exact t2.trans (hr2 _ (Or.inl rfl)), by rw [hc']; exact t3.trans (hr2 _ (Or.inr (Or.inl rfl))), lblOf_take e4 (by rw [hc']; exact t5.trans (hr2 _ (Or.inr (Or.inr (Or.inl rfl))))) (by rw [hc']; exact t6.trans (hr2 _ (Or.inr (Or.inr (Or.inr rfl))))), e4⟩,
      fun h hb1 heq => ?_, fun h hb1 hlt => ?_, fr2.trans ⟨fun r hr hX hra => by
        rw [hc']; exact tO r fun h => hX (Or.inl h),
        by rw [hc']; exact (tO ALLOC (by unfold BestR LblR bF bE bH bN bL ALLOC sw; omega)).ge,
        fun a _ => by rw [hc']⟩⟩
    · rcases hcase with h' | h'
      · exact absurd hb1 h'
      · exact absurd heq (ne_of_lt h')
    · rcases hcase with h' | h'
      · exact absurd hb1 h'
      · exact absurd hlt (not_lt.2 h'.le)
  have keepc₁ : agreesOn r c₁ c, r = cME ∨ r = eA + 2 ∨ r = oUp ∨ r = oDn := by
    rintro r (rfl | rfl | rfl | rfl)
    · exact ksw₁ _ (by unfold cME sw; norm_num) (by unfold cME sw; norm_num) (by unfold cME cO cO2 sw; omega)
    · exact ksw₁ _ (by unfold eA sw; norm_num) (by unfold eA sw; norm_num) (by unfold eA cO cO2 sw; omega)
    · exact ksw₁ _ (by unfold oUp sw; norm_num) (by unfold oUp sw; norm_num) (by unfold oUp cO cO2 sw; omega)
    · exact ksw₁ _ (by unfold oDn sw; norm_num) (by unfold oDn sw; norm_num) (by unfold oDn cO cO2 sw; omega)
  by_cases h2 : c₁.nreg K0 < c₁.nreg (cO + 1)
  · rw [k01] at h2
    have hlt := b2.2.1 (by have := b2.1; omega)
    refine IRS.mono (K := 11190 + 2) (IRS.ifT (by rwa [k01]) ?_) (by norm_num) fun _ h => h
    have bF1 := bs1.1
    by_cases h3 : c₁.nreg K0 < c₁.nreg bF
    · rw [k01, bF1] at h3
      have hbF1 : c.nreg bF = 1 := by omega
      refine IRS.mono (IRS.ifT (by rwa [k01, bF1]) ?_) le_rfl fun _ h => h
      have hbP := hb hbF1
      have eBE := bs1.2.1
      have egw := (ksw₁ _ (by unfold cGW sw; norm_num)
        (by unfold cGW sw; norm_num) (by unfold cGW cO cO2 sw; omega)).trans hgw
      have eME := keepc₁ _ (Or.inl rfl)
      have eE2 := keepc₁ _ (Or.inr (Or.inl rfl))
      refine IRS.seq (K₂ := 180) (auto callOff_irs hI₁ (hctx.transport
          (ksw₁ _ (by norm_num [sw]) (by norm_num [sw]) (by unfold cO sw; omega)) hm₁ ha₁)
        ⟨by norm_num [sw], by norm_num [sw], by unfold cME sw; norm_num, by unfold cME sw; norm_num,
          by unfold eA sw; norm_num, by unfold eA sw; norm_num, by unfold bE sw; norm_num,
          by unfold bE sw; norm_num, by unfold bH sw; norm_num, by unfold bH sw; norm_num,
          by unfold cGW sw; norm_num, by unfold cGW sw; norm_num⟩
        ⟨by unfold cO2 sw; norm_num, by unfold cO2 sw; norm_num⟩ (by rw [eME]; exact hc.1)
        (by rw [eBE]; exact hbP.1) (by rwa [egw]) (by rw [eME, eE2]; exact hc.2.1)
        (by rw [eBE, bs1.2.2.1]; exact hbP.2.1) (by rw [eME, eE2]; exact hc.2.2)
        (by rw [eBE, bs1.2.2.1]; exact hbP.2.2)) ?_
      rintro c₂ hI₂ hA₂ hA₂' ⟨d1, d2, k₂, ha₂, hm₂⟩
      rw [egw, eME, eE2, eBE, bs1.2.2.1] at d1 d2
      change BitIs c₂ cO2 (oc < ob) at d1
      change BitIs c₂ (cO2 + 1) (ob < oc) at d2
      have kk₂ : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → r ≠ cO2 → r ≠ cO2 + 1 :=
        fun r h1 h2 h3 h4 => k₂ r (not_oracle_sw h1 h2) h3 h4 (by unfold ALLOC; omega)
      have fr2 := fr1.trans
        ⟨fun r hr hX hra => k₂ r hr (fun h => hX (Or.inr ⟨by rw [h]; unfold cO cO2 sw; omega,
          by omega⟩)) (fun h => hX (Or.inr ⟨by rw [h]; unfold cO cO2 sw; omega, by rw [h]⟩))
          hra, ha₂, hm₂⟩
      have keepc₂ : agreesOn r c₂ c, r = cME ∨ r = eA + 2 ∨ r = oUp ∨ r = oDn := by
        intro r hr
        rw [← keepc₁ r hr]
        rcases hr with rfl | rfl | rfl | rfl
        · exact kk₂ _ (by unfold cME sw; norm_num) (by unfold cME sw; norm_num) (by unfold cME cO2 sw; omega)
            (by unfold cME cO2 sw; omega)
        · exact kk₂ _ (by unfold eA sw; norm_num) (by unfold eA sw; norm_num) (by unfold eA cO2 sw; omega)
            (by unfold eA cO2 sw; omega)
        · exact kk₂ _ (by unfold oUp sw; norm_num) (by unfold oUp sw; norm_num) (by unfold oUp cO2 sw; omega)
            (by unfold oUp cO2 sw; omega)
        · exact kk₂ _ (by unfold oDn sw; norm_num) (by unfold oDn sw; norm_num) (by unfold oDn cO2 sw; omega)
            (by unfold oDn cO2 sw; omega)
      have same2 : agreesOn r c₂ c, BestR r := fun r hr => by
        rw [← same1 r hr]
        have := bestR_reg (Or.inl hr)
        exact auto kk₂ r _ _
          (by unfold BestR LblR bF bE bH bN bL cO2 sw at *; omega)
          (by unfold BestR LblR bF bE bH bN bL cO2 sw at *; omega)
      have bs2 : BestSame c c₂ := ⟨same2 _ (Or.inl rfl), same2 _ (Or.inr (Or.inl rfl)),
        same2 _ (Or.inr (Or.inr (Or.inl rfl))),
        lblOf_congr fun q hq => same2 q (Or.inr (Or.inr (Or.inr hq))),
        same2 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      have k02 := (hK₀.fix hI₂).1
      by_cases h4 : c₂.nreg K0 < c₂.nreg cO2
      · rw [k02] at h4
        exact auto (IRS.ifT (by rw [k02]; exact h4) (takeIRS c₂ hI₂ fr2 keepc₂ hlt (Or.inr (d1.2.1 (by have := d1.1; omega))))).mono
          _ fun _ h => h
      · rw [k02] at h4
        have hnlt2 : ¬ oc < ob := fun h => by have := d1.2.2 h; omega
        refine IRS.mono (K := 176 + 2) (IRS.ifF (by rwa [k02]) ?_) (by norm_num) fun _ h => h
        by_cases h5 : c₂.nreg K0 < c₂.nreg (cO2 + 1)
        · rw [k02] at h5
          have hlt3 := d2.2.1 (by have := d2.1; omega)
          refine IRS.mono (K := 0 + 2) (IRS.ifT (by rwa [k02]) (IRS.skip hI₂ rfl)) (by norm_num) ?_
          rintro c' rfl
          exact ⟨by rwa [bs2.1], by rwa [bs2.2.2.2.2], absurd hlt,
            fun _ h => by rcases h with h | h; exact absurd hbF1 h; exact absurd hlt3 (not_lt.2 h.le),
            fun _ _ heq => absurd heq (ne_of_gt hlt3), fun _ _ _ => bs2, fr2⟩
        · rw [k02] at h5
          refine IRS.mono (K := 60 + 2) (IRS.ifF (by rwa [k02]) ?_) (by norm_num) fun _ h => h
          have hsN : IScr bN := auto iscr_sw'
          have hsL : ∀ i, i < 4 → IScr (bL + i) := fun i hi =>
            iscr_sw (by unfold bL sw; omega) (by unfold bL sw; omega)
          have hKN : ∀ k, k = K1 ∨ k = K2 ∨ k = K3 ∨ k = K4 → ¬ LblR bN bL k := by
            rintro k (rfl | rfl | rfl | rfl) <;> simp only [LblR, bN, bL, K1, K2, K3, K4, sw] <;> omega
          refine IRS.seq (K₂ := 30) (auto addLab_irs hI₂ (hK₀.fix hI₂) hsN hsL (fun i hi => by unfold bN bL sw; omega)
            (by unfold oUp bN sw; omega) (fun i hi => by unfold oUp bL sw; omega) hKN (by rwa [bs2.2.2.2.2])) ?_
          rintro c₃ hI₃ hA₃ hA₃' ⟨g1, g2, g3, g4⟩
          refine (addLab_irs hI₃ (hK₀.fix hI₃) hsN hsL (fun i hi => by unfold bN bL sw; omega)
            (by unfold oDn bN sw; omega) (fun i hi => by unfold oDn bL sw; omega) hKN g1 (by omega)).mono
            le_rfl ?_
          rintro c' ⟨f1, f2, f3, f4⟩
          have nLF : ¬ LblR bN bL bF := by unfold LblR bN bL bF sw; omega
          have nLE : ¬ LblR bN bL bE := by unfold LblR bN bL bE sw; omega
          have nLH : ¬ LblR bN bL bH := by unfold LblR bN bL bH sw; omega
          have e1 : c'.nreg bF = c.nreg bF := by rw [f3 _ nLF, g3 _ nLF]; exact bs2.1
          refine ⟨by rwa [e1], f1, absurd hlt,
            fun _ h => by rcases h with h | h; exact absurd hbF1 h; exact absurd h hnlt2,
            fun _ _ _ => ⟨by rw [e1, hbF1], by rw [f3 _ nLE, g3 _ nLE]; exact bs2.2.1,
              by rw [f3 _ nLH, g3 _ nLH]; exact bs2.2.2.1, by rw [f2, g2, show c₃.nreg oDn = c.nreg oDn by
                                                                  rw [g3 _ (by unfold LblR bN bL oDn sw; omega)]; exact keepc₂ _ (Or.inr (Or.inr (Or.inr rfl))), keepc₂ _ (Or.inr (Or.inr (Or.inl rfl))), bs2.2.2.2.1]⟩,
            fun _ _ h => absurd (by
              linarith [not_lt.1 fun h => by have := d2.2.2 h; omega, not_lt.1 hnlt2]) (ne_of_gt h), fr2.trans (EFr.trans
              ⟨fun r hr hX hra => g3 r fun h => hX (Or.inl (Or.inr (Or.inr (Or.inr h)))), hA₃, ?_⟩
              ⟨fun r hr hX hra => f3 r fun h => hX (Or.inl (Or.inr (Or.inr (Or.inr h)))), ?_, ?_⟩)⟩
          · intro a _; rw [g4]
          · exact (f3 ALLOC (by unfold LblR bN bL ALLOC sw; omega)).ge
          · intro a _; rw [f4]
    · rw [k01, bF1] at h3
      refine auto IRS.mono (IRS.ifF (by rwa [k01, bF1])
        (takeIRS c₁ hI₁ fr1 keepc₁ hlt (auto Or.inl))) _ fun _ h => h
  · rw [k01] at h2
    have hnlt : ¬ ok < oc := fun h => by have := b2.2.2 h; omega
    refine IRS.mono (K := 0 + 2) (IRS.ifF (by rwa [k01]) (IRS.skip hI₁ rfl)) (by norm_num) ?_
    rintro c' rfl
    exact ⟨by rwa [bs1.1], by rwa [bs1.2.2.2.2], fun _ => bs1,
      fun h => absurd h hnlt, fun h => absurd h hnlt, fun h => absurd h hnlt, fr1⟩
