module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvCand5
public import Chazelle.Core.SweepEvOrg3

/-!
# The sweep (WP-D), stage 3: one origin (RAM)

`orgDo sh g`: the end `oS` of the chord `oK` of `N₂`: read it (`orgHead`), classify it
(`orgCls`), and for a valid origin (class `1`) read its abscissa (`callAbs`) and run the candidate
(`evCand`).  `orgDo_irs`: soundness `CandRes` and completeness `CandComp` for every origin on `C₂`
other than the shared vertex and the top of `C₂` (an origin above the top of `C₁` has its first
hit in `C` on `C₂`, `high_no_hit`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo WalkEmbed SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {Q : Polygon} {A K T j u d k s KG : ℕ} {S₂ : Set (Set Point)} {a : Point} {σ : ℝ}

/-- **One origin**: the end `oS` of the chord `oK` of `N₂`. -/
def orgDo (sh g : Stmt) : Stmt :=
  orgHead ;; orgCls ;; .ifLtN oCl K1 .skip (.ifLtN K1 oCl .skip
    (callAbs (sw 21) oE oC oAbsA ;; evCand sh g))

/-- The cost of one origin. -/
def orgDoK (Fg K KG : ℕ) : ℕ := evCandK Fg K KG + 60000

/-- The registers an origin may write. -/
def OrgR (r : ℕ) : Prop := CandR r ∨ (sw 2202 ≤ r ∧ r ≤ sw 2232)

attribute [grind =] orgDoK OrgR

theorem loSet_congr {M : Model} {m m' : ℕ → ℕ}
    {hs : List (WPos × WPos)} (h : ∀ x, A ≤ x → x < A + 4 * K → m' x = m x) :
    ShotList.loSet M Q m' A K hs = ShotList.loSet M Q m A K hs := by
  have ha : ∀ j, j < K → ShotList.arcAt m' A j = ShotList.arcAt m A j := by grind [ShotList.arcAt]
  grind [ShotList.loSet]

theorem candComp_lift {P : Polygon} {J : Merge.Junction}
 {lo : Set Point} {c c₃ c' : Config} (hs : SameKB c c₃)
    (hA : c.nreg ALLOC ≤ c₃.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem)
    (h : CandComp P J S₂ T j u d a σ lo c₃ c') : CandComp P J S₂ T j u d a σ lo c c' :=
  fun p t h1 h2 h3 h4 h5 h6 => by
    obtain ⟨hh, e1, e2⟩ := auto h p t
    exact ⟨hh, e1, auto accAt_lift⟩

theorem candRes_lift {P : Polygon} {J : Merge.Junction}
 {c c₃ c' : Config} (hs : SameKB c c₃)
    (hA : c.nreg ALLOC ≤ c₃.nreg ALLOC) (hm : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem)
    (h : CandRes P J S₂ T j u d a σ c₃ c') : CandRes P J S₂ T j u d a σ c c' := by
  rcases h with h | ⟨e, hh, h⟩
  · exact Or.inl (auto rejAt_lift)
  · exact Or.inr ⟨e, hh, auto accAt_lift⟩

/-- The ends of a chord record are positions of the walk proper. -/
theorem end_facts {P : Polygon} {J : Merge.Junction} {N₂ : NF}
    (hNF : J.right.model.IsNF P.sheared N₂) (hk : k < N₂.nChords) (s : ℕ) :
    (endPos N₂ k s).edge < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n (endPos N₂ k s) ∧
      (farEnd N₂ k s).edge < J.right.model.W.n ∧
      J.right.model.ProperPos P.sheared P.n (farEnd N₂ k s) := by
  have hA := hNF.2.2.1 k hk
  have hhn := (regOf_spec hNF).2.2.2.2.2.1 k hk
  have_hQn
  unfold endPos farEnd
  split_ifs
  · exact ⟨hA.1.1, ⟨hA.1.2.1, hA.1.2.2.1, by grind [CRec.lpos]⟩, hA.2.1, ⟨hA.2.2.1, hA.2.2.2.1, by grind [CRec.rpos]⟩⟩
  · exact ⟨hA.2.1, ⟨hA.2.2.1, hA.2.2.2.1, by grind [CRec.rpos]⟩, hA.1.1, ⟨hA.1.2.1, hA.1.2.2.1, by grind [CRec.lpos]⟩⟩

/-- The origin and the direction of the end `s` of chord `k`. -/
theorem endOrigin_ks {J : Merge.Junction} {N₂ : NF}
    (hNF : J.right.model.IsNF Q N₂) (hk : k < N₂.nChords) (hs : s ≤ 1) :
    J.endOrigin Q N₂ (2 * k + s) = J.right.model.pos Q (endPos N₂ k s) ∧
      endDir (2 * k + s) = dirOf (if s = 0 then 1 else 0) ∧
      ((dirOf (if s = 0 then 1 else 0) = 1 ∧
          J.endOrigin Q N₂ (2 * k + s) = Merge.lend ((N₂.chord k).toSet J.right.model Q)) ∨
        (dirOf (if s = 0 then 1 else 0) = -1 ∧
          J.endOrigin Q N₂ (2 * k + s) = Merge.rend ((N₂.chord k).toSet J.right.model Q))) ∧
      J.right.model.pos Q (farEnd N₂ k s) =
        (if (if s = 0 then 1 else 0) = 1 then Merge.rend ((N₂.chord k).toSet J.right.model Q)
          else Merge.lend ((N₂.chord k).toSet J.right.model Q)) := by
  have hj : 2 * k + s < 2 * N₂.nChords := by omega
  obtain ⟨hO, -⟩ := endOrigin_eq J hNF hj
  have hF := farOrigin_eq J hNF hj
  rw [show (2 * k + s) / 2 = k by omega, show (2 * k + s) % 2 = s by omega] at hO hF
  refine ⟨hO, by grind [endDir, dirOf], ?_, ?_⟩
  all_goals grind [dirOf, Merge.Junction.endOrigin]

/-- **An origin above the top of `C₁`** has its first hit in `C` on `C₂`. -/
theorem high_no_hit {J : Merge.Junction} (haR : a ∈ J.right.set)
    (hσ : σ = 1 ∨ σ = -1) (hhigh : ¬ a.2 ≤ J.left.top.2) :
    ¬ J.whole.hitParam a σ < J.right.hitParam a σ := by
  rw [auto whole_hit_right (J.right.snd_le_top_of_mem_set haR) hσ _ (by
      refine le_csInf (auto Merge.rayHitSet_nonempty) fun t ht => ?_
      obtain ⟨ht0, hout⟩ := ht
      refine J.right.hitParam_le_of_not_mem_dom a σ ht0 fun hd => ?_
      rcases hout with h | h
      · exact h (J.right.dom_subset_box hd)
      grind)]
  grind

variable {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx} {Ok : Polygon → Model → Prop}
  {P : Polygon} {W : ℕ} {c₀ c : Config} {J : Merge.Junction} {N₁ N₂ : NF}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
/-- **One origin.** -/
theorem orgDo_irs (E : EvEnv sh Bs F X Ok P W c₀ J N₁ N₂) (hI : IInv W c₀ c) {g : Stmt}
    (hgen : GenOK P W c₀ J g KG) {L : List ℕ} (hL : ∀ a ∈ L, a < N₁.arcs.length)
    (hgK : c.nreg wGK = L.length) (hAB : c.nreg wGB + 4 * L.length ≤ c.nreg ALLOC)
    (harcs : ∀ k, k < L.length → ShotList.arcAt c.nmem (c.nreg wGB) k =
      nArc J.left.model P.sheared N₁ (L.getD k 0))
 (hkd : c.nreg oK = k) (hsd : c.nreg oS = s) (hk : k < N₂.nChords) (hs : s ≤ 1)
    (hkey : P.PosW J (c.nreg kE) (c.nreg kH))
    (hb : c.nreg bF = 1 → P.PosW J (c.nreg bE) (c.nreg bH))
    (hbF : c.nreg bF ≤ 1) (hbN : c.nreg bN ≤ 4)
    (hroom : c.nreg ALLOC + orgDoK (F (c₀.nreg (sw 5))) L.length KG ≤ W) :
    IRS P W c₀ (orgDo sh g) c (orgDoK (F (c₀.nreg (sw 5))) L.length KG) (fun c' =>
      CandRes P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * k + s)
        (N₂.chord k).up (N₂.chord k).dn
        (J.endOrigin P.sheared N₂ (2 * k + s)) (endDir (2 * k + s)) c c' ∧
      (J.endOrigin P.sheared N₂ (2 * k + s) ∈ J.right.set →
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.shared →
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.right.top →
        CandComp P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * k + s)
          (N₂.chord k).up (N₂.chord k).dn
          (J.endOrigin P.sheared N₂ (2 * k + s)) (endDir (2 * k + s))
          (ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) L.length []) c c') ∧
      (¬ (J.endOrigin P.sheared N₂ (2 * k + s) ∈ J.right.set ∧
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.shared ∧
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.right.top) → RejAt c c') ∧
      (agreesOn r c' c, bandOf r ∉ oracleBands → ¬ OrgR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c'.nreg ALLOC) := by
  have hNF := E.hNF₂
  obtain ⟨hEe, hEp, hFe, hFp⟩ := end_facts hNF hk s
  obtain ⟨hband, -⟩ := endPos_band hNF hk s
  obtain ⟨hO, hDir, hLR, hFar⟩ := endOrigin_ks hNF hk hs
  refine IRS.mono
    (IRS.seq (K₂ := 31410 + (4 + (16707 + evCandK (F (c₀.nreg (sw 5))) L.length KG)))
      (orgHead_irs hI E.hK (E.ctx2' hI) hNF (E.nw₂' hI) le_rfl (by omega)
        (by omega) (by grind)) ?_)
    (by grind) fun _ h => h
  rintro c₁ hI₁ hA₁ hA₁' ⟨-, vUp, vDn, vD, vE, vC, vFE, vFC, fr₁, -, hm₁⟩
  simp only [hkd, hsd] at vUp vDn vD vE vC vFE vFC
  obtain ⟨hpp', -, hpos'⟩ := nhgt_facts hEp
  refine IRS.seq
    (orgCls_irs hI₁ E.hK E.hO (E.ctx2' hI₁) (by rw [vE]; have := cm_n J.right; omega) (by grind) (by grind)
      (by grind)) ?_
  rintro c₂ hI₂ hA₂ hA₂' ⟨cl2, cl2iff, cl1iff, clsym, fr₂, -, hm₂⟩
  rw [show J.right.model.pos P.sheared ⟨c₁.nreg oE, c₁.nreg oC⟩ =
      J.endOrigin P.sheared N₂ (2 * k + s) by
      grind] at cl2iff cl1iff clsym
  have keep2 : agreesOn r c₂ c, bandOf r ∉ oracleBands → (r < sw 2202 ∨ sw 2232 < r) → r ≠ ALLOC := fun r h1 h2 h3 =>
    (fr₂ r h1 (by grind) h3).trans
      (by grind)
  have keep21 : agreesOn r c₂ c₁, bandOf r ∉ oracleBands → r < oCl → r ≠ ALLOC :=
    by grind
  have hm12 : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := by grind
  have best2 : agreesOn r c₂ c, BestR r := fun r hr => keep2 r
    (band_sw_not (by unfold BestR LblR bF bE bH bN bL sw at hr; omega))
    (by unfold BestR LblR bF bE bH bN bL sw at hr; unfold sw; omega)
    (by unfold BestR LblR bF bE bH bN bL sw at hr; unfold ALLOC; omega)
  have k1 : c₂.nreg K1 = 1 := (E.hK.fix hI₂).2.1
  -- the rejection (class `0` or `2`)
  have rejQ : c₂.nreg oCl ≠ 1 →
      CandRes P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * k + s)
        (N₂.chord k).up (N₂.chord k).dn
        (J.endOrigin P.sheared N₂ (2 * k + s)) (endDir (2 * k + s)) c c₂ ∧
      (J.endOrigin P.sheared N₂ (2 * k + s) ∈ J.right.set →
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.shared →
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.right.top →
        CandComp P J (N₂.F J.right.model P.sheared) (c.nreg cTB) (2 * k + s)
          (N₂.chord k).up (N₂.chord k).dn
          (J.endOrigin P.sheared N₂ (2 * k + s)) (endDir (2 * k + s))
          (ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) L.length []) c c₂) ∧
      (¬ (J.endOrigin P.sheared N₂ (2 * k + s) ∈ J.right.set ∧
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.shared ∧
        J.endOrigin P.sheared N₂ (2 * k + s) ≠ J.right.top) → RejAt c c₂) ∧
      (agreesOn r c₂ c, bandOf r ∉ oracleBands → ¬ OrgR r → r ≠ ALLOC) ∧
      c.nreg ALLOC ≤ c₂.nreg ALLOC := by
    intro hn1
    refine ⟨Or.inl ⟨hm12, best2 _ (Or.inl rfl), best2 _ (by grind),
      best2 _ (by grind),
      lblOf_congr fun q hq => best2 q (by grind),
      best2 _ (Or.inr (by grind))⟩, ?_, fun _ => ⟨hm12, best2 _ (Or.inl rfl),
      best2 _ (by grind), best2 _ (by grind),
      lblOf_congr fun q hq => best2 q (by grind),
      best2 _ (Or.inr (by grind))⟩, ?_, by omega⟩
    · intro haR hav hat p t _ _ _ _ h5 _
      exact absurd h5 (high_no_hit haR (by
          grind) (by grind))
    grind
  by_cases hc0 : c₂.nreg oCl < c₂.nreg K1
  · exact IRS.mono (K := 0 + 2) (IRS.ifT hc0 (IRS.skip hI₂ (rejQ (by omega)))) (by omega)
      fun _ h => h
  refine IRS.mono (K := 16707 + evCandK (F (c₀.nreg (sw 5))) L.length KG + 2 + 2)
    (IRS.ifF hc0 ?_) (by omega) fun _ h => h
  by_cases hc2 : c₂.nreg K1 < c₂.nreg oCl
  · exact IRS.mono (K := 0 + 2) (IRS.ifT hc2 (IRS.skip hI₂ (rejQ (by omega)))) (by omega)
      fun _ h => h
  refine IRS.ifF hc2 ?_
  obtain ⟨haR, hav, hat, ha₁⟩ := cl1iff.1 (by omega)
  obtain ⟨sy, hsym, hsl, hse⟩ := clsym (by omega)
  -- 3. the abscissa
  have eE2 : c₂.nreg oE = c₁.nreg oE := keep21 _ (band_sw_not (by grind))
    (by grind) (by grind)
  have eC2 : c₂.nreg oC = c₁.nreg oC := keep21 _ (band_sw_not (by grind))
    (by grind) (by grind)
  refine IRS.seq (K₁ := 16707) (K₂ := evCandK (F (c₀.nreg (sw 5))) L.length KG)
    (callAbs_irs hI₂ (E.ctx2' hI₂)
      (by grind) (by grind)
      (by omega) (by grind) (by grind)
      (by grind)) ?_
  rintro c₃ hI₃ hA₃ hA₃' ⟨habs3, fr₃, -, hm₃⟩
  rw [show J.right.model.pos P.sheared ⟨c₂.nreg oE, c₂.nreg oC⟩ =
      J.endOrigin P.sheared N₂ (2 * k + s) by grind] at habs3
  have keep32 : agreesOn r c₃ c₂, bandOf r ∉ oracleBands → (r < oAbsA ∨ oAbsA + 3 < r) → r ≠ ALLOC := fr₃
  have keep3 : agreesOn r c₃ c, bandOf r ∉ oracleBands → (r < sw 2202 ∨ sw 2232 < r) → r ≠ ALLOC := fun r h1 h2 h3 =>
    (keep32 r h1 (by unfold oAbsA sw at *; omega) h3).trans (keep2 r h1 h2 h3)
  have hm3 : sameBelow (c.nreg ALLOC) c₃.nmem c.nmem := fun x hx =>
    (hm₃ x (by omega)).trans (hm12 x hx)
  have best3 : agreesOn r c₃ c, BestR r := fun r hr => keep3 r
    (band_sw_not (by unfold BestR LblR bF bE bH bN bL sw at hr; omega))
    (by unfold BestR LblR bF bE bH bN bL sw at hr; unfold sw; omega)
    (by unfold BestR LblR bF bE bH bN bL sw at hr; unfold ALLOC; omega)
  have r3 : agreesOn r c₃ c, 240000 ≤ r → r < 250000 → (r < sw 2202 ∨ sw 2232 < r) :=
    fun r h1 h2 h3 => keep3 r (band_sw_not (by omega)) h3 (by grind)
  have r31 : agreesOn r c₃ c₁, 240000 ≤ r → r < oCl :=
    fun r h1 h2 => (fun r h1 h2 h3 => (keep32 r h1 (by unfold oAbsA oCl sw at *; omega) h3).trans
        (keep21 r h1 h2 h3)) r (band_sw_not ⟨h1, by unfold oCl sw at h2; omega⟩) h2
      (by grind)
  have same3 : SameKB c c₃ :=
    ⟨r3 _ (by unfold kE sw; omega) (by unfold kE sw; omega) (by unfold kE sw; omega),
      r3 _ (by unfold kH sw; omega) (by unfold kH sw; omega) (by unfold kH sw; omega), best3⟩
  have eGK : c₃.nreg wGK = c.nreg wGK :=
    r3 _ (by unfold wGK sw; omega) (by unfold wGK sw; omega) (by unfold wGK sw; omega)
  have eGB : c₃.nreg wGB = c.nreg wGB :=
    r3 _ (by unfold wGB sw; omega) (by unfold wGB sw; omega) (by unfold wGB sw; omega)
  have eK : c₃.nreg oK = k := by
    rw [r3 _ (by unfold oK sw; omega) (by unfold oK sw; omega) (by unfold oK sw; omega), hkd]
  have eS : c₃.nreg oS = s := by
    rw [r3 _ (by unfold oS sw; omega) (by unfold oS sw; omega) (by unfold oS sw; omega), hsd]
  have eD : c₃.nreg oD = if s = 0 then 1 else 0 := by
    rw [r31 _ (by unfold oD sw; omega) (by unfold oD oCl sw; omega), vD]
  have eFE : c₃.nreg oFE = (farEnd N₂ k s).edge := by
    rw [r31 _ (by unfold oFE sw; omega) (by unfold oFE oCl sw; omega), vFE]
  have eFC : c₃.nreg oFC = (farEnd N₂ k s).hgt := by
    rw [r31 _ (by unfold oFC sw; omega) (by unfold oFC oCl sw; omega), vFC]
  refine (evCand_irs E hI₃ hgen hL (by omega) (by omega)
      (fun i hi => by rw [eGB, ← harcs i hi]; unfold ShotList.arcAt
                      rw [hm3 _ (by omega), hm3 _ (by omega), hm3 _ (by omega), hm3 _ (by omega)])
      (by
        refine ⟨N₂.chord k, ?_, rfl⟩
        unfold NF.chord
        rw [NFLoc.getD_of_lt _ hk]
        exact List.getElem_mem _) (by rw [eD]; split_ifs <;> omega) (by rw [eD]; omega) (symPtIn_transport hsym
        (keep32 _ (band_sw_not (by unfold oSym sw; omega)) (by unfold oSym oAbsA sw; omega)
          (by unfold oSym ALLOC sw; omega))
        (keep32 _ (band_sw_not (by unfold oSym sw; omega)) (by unfold oSym oAbsA sw; omega)
          (by unfold oSym ALLOC sw; omega))
        (keep32 _ (band_sw_not (by unfold oSym sw; omega)) (by unfold oSym oAbsA sw; omega)
          (by unfold oSym ALLOC sw; omega))) hsl hse habs3 haR hav ha₁
      (by omega) (by rw [eFE, eFC]; omega) (by rw [eFE, eFC, eD]; omega) (by omega)
      (by rw [same3.1, same3.2.1]; omega)
      (by rw [best3 _ (Or.inl rfl), best3 _ (Or.inr (Or.inl rfl)),
        best3 _ (Or.inr (by omega))]; omega)
      (by rw [best3 _ (Or.inl rfl)]; omega)
      (by rw [best3 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; omega)
      (by grind)).mono le_rfl ?_
  rintro c' ⟨hres, hcomp, hfr, hA'⟩
  rw [(hI₃.hin _ (by unfold IFix cTB sw; omega)).trans (hI.hin _ (by unfold IFix cTB sw; omega)).symm, eK, eS, show c₃.nreg oUp = (N₂.chord k).up by
      rw [r31 _ (by unfold oUp sw; omega) (by unfold oUp oCl sw; omega), vUp], show c₃.nreg oDn = (N₂.chord k).dn by
      rw [r31 _ (by unfold oDn sw; omega) (by unfold oDn oCl sw; omega), vDn], eD, ← hDir] at hres hcomp
  rw [show ShotList.loSet J.left.model P.sheared c₃.nmem (c₃.nreg wGB) L.length [] =
      ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) L.length [] by
      rw [eGB]; exact loSet_congr fun x _ hx => hm3 x (by omega)] at hcomp
  refine ⟨candRes_lift same3 (by omega) hm3 hres, fun _ _ _ => candComp_lift same3 (by omega) hm3 hcomp,
    by grind, fun r h1 h2 h3 => ?_, by omega⟩
  unfold OrgR at h2
  push Not at h2
  rw [hfr r h1 (by grind) h3]
  exact keep3 r h1 (by omega) h3
