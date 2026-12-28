module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvShot
public import Chazelle.Core.SweepEvCand

/-!
# The sweep (WP-D), stage 3: the shot of a candidate (RAM), the run

`evShot_irs`: the contract `ShotOut` of `evShot`, from the symbolic point of a valid origin (a
point of `C₂` other than the shared vertex, not above the top of `C₁`).
-/

namespace Chazelle.Core.SweepEv

open Set Machine Programs SweepIo SweepRam Sweep
open Chazelle.Visibility (rayPt)

@[expose] public section

variable {J : Merge.Junction}

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

/-- A valid origin lies in the domain of `C₁`. -/
theorem origin_mem_left_dom (hP : J.P.Simple) {a : Point}
    (haR : a ∈ J.right.set) (hav : a ≠ J.shared) (ha₁ : a.2 ≤ J.left.top.2) : a ∈ J.left.dom := by
  by_contra hn
  rcases (Merge.not_mem_dom_iff J.left ha₁).1 hn with hb | hs
  · exact hb (J.right.set_subset_box haR)
  · exact auto not_mem_left_of_right

/-- The direction of a code `≤ 1` and of its complement. -/
theorem dirOf_rev {d : ℕ} (hd : d ≤ 1) : -dirOf (1 - d) = dirOf d := by
  grind [dirOf]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
/-- **The shot of a candidate.** -/
theorem evShot_irs {sh : Stmt} {Bs : Finset ℕ} {F : ℕ → ℕ} {X : MemCtx}
    {Ok : Polygon → Model → Prop} (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ oracleBands)
    (hXl : X.CapLocal) {N : NF} {L : List ℕ}
    (hI : IInv W c₀ c) (hK₀ : Consts c₀) (hG : P.GoodEnv) (hWh : hostWords P.n ≤ W)
    (hP : J.P.Simple)
    (hX : X.holds P c₀.nmem (c₀.nreg (sw 10)) (c₀.nreg ALLOC))
    (hcap : c₀.nreg (sw 5) ≤ X.cap P c₀.nmem (c₀.nreg (sw 10)))
    (hOk : Ok P J.left.model) (hNF : J.left.model.IsNF P.sheared N)
    (hsg : J.left.model.Semigranular (N.F J.left.model P.sheared) (c₀.nreg (sw 5)))
    (hmd : ModelDescAt c.nmem (c.nreg MD₁) P.sheared J.left.model)
    (hmwf : ModelDescWF P (c.nreg ALLOC) c.nmem (c.nreg MD₁)) (hm0 : c.nmem (c.nreg MD₁) = 0)
    (hctx : ChainCtx P W c CD₁ J.left) (hcd : c.nreg CD₁ = c.nreg MD₁ + 1)
    (hL : ∀ a ∈ L, a < N.arcs.length) (hgK : c.nreg wGK = L.length)
    (hAB : c.nreg wGB + 4 * L.length ≤ c.nreg ALLOC)
    (harcs : ∀ k, k < L.length → ShotList.arcAt c.nmem (c.nreg wGB) k =
      nArc J.left.model P.sheared N (L.getD k 0))
    {s : SymPt} (hs : c.SymPtIn oSym s) (hsl : s.Lt P.n)
    (haR : s.eval P.sheared ∈ J.right.set) (hav : s.eval P.sheared ≠ J.shared)
    (ha₁ : (s.eval P.sheared).2 ≤ J.left.top.2) (hD : c.nreg oD ≤ 1)
    (hroom : c.nreg ALLOC + evShotK (F (c₀.nreg (sw 5))) L.length ≤ W) :
    IRS P W c₀ (evShot sh) c (evShotK (F (c₀.nreg (sw 5))) L.length) (fun c' =>
      ShotOut P J c.nmem (c.nreg wGB) L.length (s.eval P.sheared) (dirOf (c.nreg oD)) c' ∧
      EFr ShW c c') := by
  have hK := hK₀.fix hI
  set a := s.eval P.sheared with ha
  set σ := dirOf (c.nreg oD) with hσ
  set K := L.length with hKd
  have_hσ_4
  have hW2 : 2 ≤ W := by grind
  have hPW : P.n + 3 ≤ W := by grind
  have haD := auto origin_mem_left_dom
  have hR₁ : J.left.radius = J.right.radius := rfl
  have hay : |a.2| < J.left.radius := by
    exact lt_of_le_of_lt (J.right.abs_le_coordBound_of_mem_set haR).2 J.right.coordBound_lt_radius
  -- 1. prepare the shot block
  have hok : okB W c.nmem evPrepL c.nreg := by
    simp only [evPrepL, okB, okI]
    grind
  refine IRS.seq (K₂ := ShotList.shotCost (F (c₀.nreg (sw 5))) K + 49989)
    (IRS.block evPrepL hI hok) ?_ |>.mono
    (by simp only [evPrepL, evShotK, List.length_cons, List.length_nil]; omega) fun _ h => h
  rintro c₁ hI₁ - - hc1
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, pR, po⟩ := evPrepL_val c.nmem c.nreg
  have_hm1
  have q1 : agreesOn q c₁ c, (q < 241300 ∨ 241309 < q) → q ≠ eRD := fun q hq hq' => by
    rw [hc1]; grind
  have_hA1
  have c0 : c₁.nreg RS = c.nreg MD₁ := by rw [hc1]; grind
  have c1' : c₁.nreg (RS + 1) = c.nreg wGB := by rw [hc1]; grind
  have_c2
  have c6 : c₁.nreg (RS + 6) = c.nreg oD := by rw [hc1]; grind
  have c7 : c₁.nreg (RS + 7) = c₀.nreg (sw 5) := by
    rw [hc1]; show regB _ _ _ 241307 = _; exact auto hI.hin
  have c8 : c₁.nreg (RS + 8) = c₀.nreg (sw 10) := by
    rw [hc1]; show regB _ _ _ 241308 = _; exact auto hI.hin
  have c9 : c₁.nreg (RS + 9) = 0 := by rw [hc1]; grind
  have cR : c₁.nreg eRD = 1 - c.nreg oD := by
    rw [hc1]; show regB c.nmem evPrepL c.nreg eRD = _; rw [pR, show c.nreg K1 = 1 from hK.2.1]
  have hhl : ShotList.holeList c₁ RS = [] := by
    unfold ShotList.holeList; rw [c9]; rfl
  have hori : c₁.OriginIn (RS + 3) (.sym s) := by
    exact symPtIn_transport hs (by rw [hc1]; grind) (by rw [hc1]; grind)
      (by rw [hc1]; grind)
  -- 2. the precondition of the shot
  have hlow := hI₁.hm
  have hX1 : X.holds P c₁.nmem (c₁.nreg (RS + 8)) (c₁.nreg ALLOC) := by
    rw [c8]
    exact X.mono _ _ _ _ _ hI₁.hA (auto X.local_ _ _ _ _ _ _ hX)
  have hcap1 : c₁.nreg (RS + 7) ≤ X.cap P c₁.nmem (c₁.nreg (RS + 8)) := by
    rw [c7, c8, auto hXl P c₀.nmem c₁.nmem]; omega
  have hreg := hctx.hostReg
  obtain ⟨-, -, -, ⟨H, hCD, -⟩, -, hWm⟩ := id hctx
  have hmD : ModelDescAt c₁.nmem (c₁.nreg RS) P.sheared J.left.model := by
    grind
  have hRS1 : c₁.nreg RS + 1 = c.nreg CD₁ := by omega
  have pre : ShotList.ShotPre X Ok RS P W c₁ := by
    refine ⟨hG, hWh, hX1, hcap1, by grind, by grind,
      by omega, by omega, H, J.left,
      by rwa [hRS1, hm1], by grind, hOk, hWm, fun j hj => ?_,
      by omega, .sym s, hori, hsl,
      Or.inr ⟨IOrc.innerPt_chain J.left ?_ ?_, by grind⟩, hay, ?_⟩
    · rw [c2'] at hj
      rw [c1', hm1, harcs j hj, c7]
      exact nArc_piece hP hNF hsg (hL _ (getD_mem_of_lt hj))
    · exact (J.right.abs_le_coordBound_of_mem_set haR).1
    · exact (J.right.abs_le_coordBound_of_mem_set haR).2
    · intro p t hp ht0 ht1 hpt
      exfalso
      apply (FactsChain.walkAx J.left hP).trace p hp t ht0 ht1
      show J.left.model.W.sidePt p t ∈ J.left.dom
      rwa [show J.left.model.W.sidePt p t = Geometry.lerp (J.left.model.wa p)
          (J.left.model.wb p) t from rfl, hpt]
  -- 3. the shot
  refine IRS.seq (K₂ := 49989 - 11 + 11)
    (shot_irs hsh hBs hXl hI₁ pre (by rw [c7, c2', hA1]; grind)) ?_
    |>.mono (by grind) fun _ h => h
  rintro c₂ hI₂ - hAb ⟨hpost, k2, hA2, hm2⟩
  obtain ⟨hfl, A, hlo, hhi, hyes, hno⟩ := hpost J.left.model (.sym s) hmD hori
  rw [c6] at hyes hno
  have hev : Origin.eval J.left.model P.sheared (Origin.sym s) = a := rfl
  rw [hev] at hyes hno
  rw_c1
  have hAoff : A ⊆ J.left.domᶜ := by
    intro w hw
    have_hhi
    exact Sweep.arcSet_subset_compl_dom J.left hP _ _ hj
  -- registers after the shot
  have keep2 : agreesOn r c₂ c₁, 240000 ≤ r → r < 250000 → ¬ (RS ≤ r ∧ r < RS + 300) :=
    fun r h1 h2 h3 => auto k2 r (not_oracle_sw h1 h2)
  have hA2' := hA1 ▸ hA2
  have hm2' : sameBelow (c.nreg ALLOC) c₂.nmem c.nmem := by grind
  have cd2 : c₂.nreg CD₁ = c.nreg CD₁ :=
    (by grind)
  have hctx2 := auto hctx.transport
  have eR2 : c₂.nreg eRD = 1 - c.nreg oD :=
    by grind
  -- the frame so far
  have fr2 : EFr ShW c c₂ := by
    refine ⟨fun r hr hX hra => ?_, hA2', hm2'⟩
    by_cases hsw : 240000 ≤ r ∧ r < 250000
    · rw [keep2 r hsw.1 hsw.2 fun h => hX (Or.inl h)]
      exact auto q1 r _
        fun h => hX (auto Or.inr)
    · rw [auto k2 r]
      exact auto q1 r
  -- 4. copy the flag
  have hok3 : okB W c₂.nmem [.copyN eF 241320] c₂.nreg :=
    ⟨iscr_sw (by grind) (by grind), trivial⟩
  refine IRS.seq (K₁ := 1) (K₂ := 49977) (IRS.block [.copyN eF 241320] hI₂ hok3) ?_ |>.mono
    (by norm_num) fun _ h => h
  rintro c₃ hI₃ - - hc3
  have v3 : c₃.nreg eF = c₂.nreg 241320 := by
    rw [hc3]; simp [regB, regI, eF, sw]
  have k3 : keeps c₃ c₂ [eF] := fun r hr => by
    rw [hc3]; simp only [regB, regI]; grind
  have_hm3
  have hA3 : c₃.nreg ALLOC = c₂.nreg ALLOC := auto k3
  have fr3 := fr2.trans ⟨fun r _ hX _ => k3 r fun h => hX (auto Or.inr), hA3.ge, by grind⟩
  have hk0 := (hK₀.fix hI₃).1
  -- the uniqueness of the hit parameter for genuine hits
  have huniq : ∀ t, FirstHit A a σ t → ∀ τ₀, Genuine J.left a σ τ₀ →
      rayPt a σ τ₀ ∈ ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) K [] →
      t = τ₀ := by
    grind [FirstHit, Genuine]
  have hcompl : ∀ τ₀, Genuine J.left a σ τ₀ →
      rayPt a σ τ₀ ∈ ShotList.loSet J.left.model P.sheared c.nmem (c.nreg wGB) K [] →
      c₂.nreg 241320 = 1 := by
    intro τ₀ hg hτ₀
    by_contra hne
    exact hno hne τ₀ hg.1 (hlo hτ₀)
  by_cases hf : c₃.nreg K0 < c₃.nreg eF
  · -- a hit
    rw [hk0, v3] at hf
    have hfl' : c₂.nreg 241320 ≤ 1 := hfl
    have h1 : c₂.nreg 241320 = 1 := by omega
    obtain ⟨t, hFH, hpp2, he2, hpos2⟩ := hyes h1
    have hpos2' : J.left.model.pos P.sheared ⟨c₂.nreg 241321, c₂.nreg 241322⟩ = rayPt a σ t :=
      hpos2
    have he2' : c₂.nreg 241321 < J.left.model.W.n := he2
    have hpp2' : J.left.model.ProperPos P.sheared P.n ⟨c₂.nreg 241321, c₂.nreg 241322⟩ := hpp2
    have e3 : c₃.nreg 241321 = c₂.nreg 241321 := k3 _ (by unfold eF sw; omega)
    have h3' : c₃.nreg 241322 = c₂.nreg 241322 := k3 _ (by unfold eF sw; omega)
    have hctx3 :=
      auto hctx2.transport (k3 _ (by unfold CD₁ eF sw; omega)) _ hA3.ge
    have eR3 := (k3 _ (by unfold eRD eF sw; omega)).trans eR2
    have hK1 : evShotK (F (c₀.nreg (sw 5))) K = ShotList.shotCost (F (c₀.nreg (sw 5))) K + 50000 :=
      rfl
    rw [c7, c2', hA1] at hAb
    rw [hK1] at hroom
    generalize ShotList.shotCost (F (c₀.nreg (sw 5))) K = S at hAb hroom
    have hroom3 : c₃.nreg ALLOC + 35007 ≤ W := by grind
    refine IRS.mono (K := 49975 + 2) (IRS.ifT (by omega) ?_) (by norm_num)
      fun _ h => h
    refine IRS.seq (K₂ := 14968) (auto callArr_irs hI₃ hctx3
      ⟨by unfold CD₁ sw; norm_num, by unfold CD₁ sw; norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by unfold eRD sw; norm_num, by unfold eRD sw; norm_num⟩
      ⟨by unfold eA sw; norm_num, by unfold eA sw; norm_num⟩) ?_ |>.mono
      (by norm_num) fun _ h => h
    rintro c₄ hI₄ hA₄ hA₄' ⟨harr, k4, hal4, hm4⟩
    unfold ArrAt at harr
    rw [e3, h3', eR3, hpos2', dirOf_rev hD] at harr
    have k4' : agreesOn r c₄ c₃, bandOf r ∉ oracleBands → (r < eA ∨ eA + 2 < r) → r ≠ ALLOC := fun r hr h hra => auto k4 r
    have fr4 : EFr ShW c c₄ := fr3.trans ⟨fun r hr hX hra => k4' r hr (by
      by_contra h; push Not at h; exact hX (Or.inr ⟨by unfold eF eA sw at *; omega,
        by unfold eA eNo sw at *; omega⟩)) hra, hal4, hm4⟩
    have eF4 : c₄.nreg eF = 1 := by
      rw [k4' eF (not_oracle_sw (by unfold eF sw; norm_num) (by unfold eF sw; norm_num))
        (by unfold eF eA sw; omega) (by unfold eF ALLOC sw; omega), v3, h1]
    obtain ⟨hfA, hA1', hA0⟩ := harr
    have hk04 := (hK₀.fix hI₄).1
    by_cases ha4 : c₄.nreg K0 < c₄.nreg eA
    · -- normalise the arrival position
      rw [hk04] at ha4
      have hfa1 : c₄.nreg eA = 1 := by omega
      obtain ⟨hpe, hppA, hArr⟩ := hA1' hfa1
      have hctx4 := hctx3.transport (k4' _
        (not_oracle_sw (by unfold CD₁ sw; norm_num) (by unfold CD₁ sw; norm_num))
        (by unfold CD₁ eA sw; omega) (by unfold CD₁ ALLOC sw; omega)) hm4 hal4
      refine (IRS.ifT (by omega) (normS_irs hI₄ (hK₀.fix hI₄) hctx4
        ⟨by unfold CD₁ sw; norm_num, by unfold CD₁ sw; norm_num, by unfold eA sw; norm_num,
          by unfold eA sw; norm_num, by unfold eA sw; norm_num, by unfold eA sw; norm_num⟩
        ⟨by unfold eNo sw; norm_num, by unfold eNo sw; norm_num, by unfold eNo eA sw; norm_num,
          by unfold eNo eA sw; norm_num, by unfold eNo eA sw; norm_num, by unfold eNo eA sw; norm_num,
          by norm_num⟩ hpe hppA (fun _ _ _ _ => by
            have e : J.left.model.pos P.sheared ⟨c₄.nreg (eA + 1), c₄.nreg (eA + 2)⟩ =
                J.left.model.W.sidePt (c₄.nreg (eA + 1))
                  (J.left.model.param P.sheared ⟨c₄.nreg (eA + 1), c₄.nreg (eA + 2)⟩) := rfl
            rw [e, hArr.2.2.2.1]; grind)
        (by grind))).mono
        (by norm_num) ?_
      rintro c₅ ⟨n1, n2, k5, hal5, hm5⟩
      obtain ⟨hppN, hparN, hposN, hnz⟩ := nhgt_facts hppA
      have eA5 : c₅.nreg eA = 1 := by
        rw [auto k5 eA (not_oracle_sw (by unfold eA sw; norm_num) (by unfold eA sw; norm_num))
          _ (by unfold eA eNo sw; omega) (by unfold eA eNo sw; omega)
          (by unfold eA ALLOC sw; omega), hfa1]
      have eF5 : c₅.nreg eF = 1 := by
        rw [k5 eF (not_oracle_sw (by unfold eF sw; norm_num) (by unfold eF sw; norm_num))
          (by unfold eF eA sw; omega) (by unfold eF eNo sw; omega) (by unfold eF eNo sw; omega)
          (by unfold eF ALLOC sw; omega), eF4]
      refine ⟨⟨by omega, by omega, fun _ => ⟨t, hFH.1, huniq t hFH, by omega,
        fun _ => ?_, by omega⟩⟩, fr4.trans ⟨fun r hr hX hra => k5 r hr ?_ ?_ ?_ hra,
          hal5, hm5⟩⟩
      all_goals grind
    · refine (IRS.ifF ha4 (IRS.skip (K := 0) hI₄ rfl)).mono (by norm_num) ?_
      rintro c' rfl
      refine ⟨⟨by omega, by omega, fun _ => ⟨t, hFH.1, huniq t hFH, hfA,
        by omega, by omega⟩⟩, fr4⟩
  · -- no hit
    refine (IRS.ifF hf (IRS.skip (K := 0) hI₃ rfl)).mono (by norm_num) ?_
    rintro c' rfl
    have h0 : c₂.nreg 241320 ≠ 1 := by omega
    grind [ShotOut]
