module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreTestMath
public import Chazelle.Core.NFDecompGlue

/-!
# WP-E, Lemma 3.2 part 13: the candidate test meets its contract

* `hit_exact`: the exactness package of a hit of the test (the first exit, admissibility, the
  attachments at the candidate and at the arrival position);
* `record_ok`: the chord triple written by the test describes that chord and is attached;
* `test_post`: the postcondition of `TestOK` for the normal form of the run;
* `testOK`: **the candidate test meets `TestOK`**.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Set Filter Topology
open Chazelle.Chain (sideLeft)
open Chazelle.Visibility (rayPt rayPt_fst rayPt_snd)
open ShotListG Machine

variable {W h σb lp rp A D A' D' d Fg B : ℕ} {c₀ c' : Config} {reg : ℕ → Set Point} {T : ℝ}
  {m F : ℕ → ℕ}

variable {P : Polygon} {M : Model} {N : NF}

/-- **The exactness package of a hit.** -/
theorem hit_exact (hE : TGood P W M N c₀) (hTF : TestFacts P M N c₀ c')
 (hregs : M.NFRegs P.sheared N reg) (h10 : c'.nreg 83010 = 1)
    (h11 : c'.nreg 83011 = 1) :
    ∃ T > 0,
      (∀ t, 0 < t → t < T → rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t ∈
        reg (c₀.nreg 83002)) ∧
      rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∉ M.D ∧
      M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩ =
        rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∧
      c'.nreg 83012 < M.W.n ∧ M.ProperPos P.sheared P.n ⟨c'.nreg 83012, c'.nreg 83013⟩ ∧
      chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∈ M.Adm ∧
      M.W.SideAttach (chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T)
        c₀.xOf.edge (M.param P.sheared c₀.xOf) ∧
      M.W.SideAttach (chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T)
        (c'.nreg 83012) (M.param P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩) ∧
      (c'.nreg 83014 = 1 ↔
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared c₀.xOf)
          (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩) (N.chordAt (c₀.nreg 83002) t))
          (N.region (c₀.nreg 83002)).chords.length ∧
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩)
          (M.key P.sheared c₀.xOf) (N.chordAt (c₀.nreg 83002) t))
          (N.region (c₀.nreg 83002)).chords.length) := by
  obtain ⟨-, hiv, -, -, -, -, h5⟩ := hTF
  have hV := hiv.1 h10
  obtain ⟨m, B, hs, A, harr, hnear, hlo, hhi, hyes, -⟩ := h5 h10
  obtain ⟨t, f₀, hfh, hp0, he0, hpos0, hpp, hpe, hposf, harrv, hint, hcnt, -⟩ := hyes h11
  obtain ⟨hout, hstr, hadm, p', t', hatt, hw'⟩ := auto hit_math hE.hGM hE.hNF hregs hE.hr hE.hxp hE.hxe
    hV hE.x_top
  have hσ := dir_pm (c₀.nreg 83008)
  have hposf' := hposf.trans hpos0
  refine ⟨t, hfh.1, hstr, hout, hposf', hpe, hpp, hadm, ?_, ?_, hcnt⟩
  · exact attach_start hE.hxe hE.hxp.1 hE.hxp.2.1 hσ hfh.1 hV.2.1
  · rcases_kind
    · have ha := harrv C hM
      rw [hpos0] at ha
      exact attach_end ha.1 ha.2.1 ha.2.2.1 hσ hfh.1 ha.2.2.2.1 (by rw [ha.2.2.2.1]; exact ha.2.2.2.2)
    · exact attach_far_simple (by rw [hM]; exact (FactsInterior.interiorWalk_spec ((shearInvariance P.epsOf P).1 hE.hG.1)).1) hatt hw' hpe hpp.1 hpp.2.1 hposf'

/-- **The chord triple of the test** describes the chord of the hit and is attached. -/
theorem record_ok {Q : Polygon} {x f : WPos} (_hσb : σb ≤ 1)
    (hT : 0 < T) (hy : (M.pos Q x).2 = (Q.vtx h).2)
    (hf : M.pos Q f = rayPt (M.pos Q x) (dirOf σb) T)
    (hA : M.W.SideAttach (chordOf (M.pos Q x) (dirOf σb) T) x.edge (M.param Q x))
    (hB : M.W.SideAttach (chordOf (M.pos Q x) (dirOf σb) T) f.edge (M.param Q f))
    (hlr : (σb = 1 → lp = x.edge ∧ rp = f.edge) ∧ (σb ≠ 1 → lp = f.edge ∧ rp = x.edge)) :
    (recOf (h, lp, rp)).toSet M Q = chordOf (M.pos Q x) (dirOf σb) T ∧
      (recOf (h, lp, rp)).Attached M Q := by
  have hfy : (M.pos Q f).2 = (Q.vtx h).2 := by grind
  have px := pos_code M Q hy
  have pf := pos_code M Q hfy
  have qx := param_code M Q hy
  have qf := param_code M Q hfy
  have hfx : (M.pos Q f).1 = (M.pos Q x).1 + dirOf σb * T := by grind
  by_cases h1 : σb = 1
  · obtain ⟨rfl, rfl⟩ := hlr.1 h1
    have e : (recOf (h, x.edge, f.edge)).toSet M Q = chordOf (M.pos Q x) (dirOf σb) T := by
      show Visibility.hseg (Q.vtx h).2 (M.pos Q ⟨x.edge, h + 1⟩).1 (M.pos Q ⟨f.edge, h + 1⟩).1 = _
      rw [px, pf, chordOf, hfx, show dirOf σb = 1 by grind [dirOf], hy, min_eq_left (by linarith), max_eq_right (by linarith)]
    grind_rpos
  · obtain ⟨rfl, rfl⟩ := hlr.2 h1
    have e : (recOf (h, f.edge, x.edge)).toSet M Q = chordOf (M.pos Q x) (dirOf σb) T := by
      show Visibility.hseg (Q.vtx h).2 (M.pos Q ⟨f.edge, h + 1⟩).1 (M.pos Q ⟨x.edge, h + 1⟩).1 = _
      rw [px, pf, chordOf, hfx, show dirOf σb = -1 by grind [dirOf], hy, min_eq_right (by linarith), max_eq_left (by linarith)]
    grind_rpos


/-- The candidate and a point of its ray at a positive parameter differ. -/
theorem ray_ne {z : Point} (hT : 0 < T) : z ≠ rayPt z (dirOf σb) T := by
  intro h
  have := congrArg Prod.fst h
  rw [rayPt_fst] at this
  rcases dir_pm σb with h1 | h1 <;> rw [h1] at this <;> linarith

/-- **The postcondition of `TestOK`** for the normal form of the run. -/
theorem test_post (hE : TGood P W M N c₀)
    (hTF : TestFacts P M N c₀ c') (hregs : M.NFRegs P.sheared N reg) :
    (c'.nreg 83014 = 1 →
      (recOf (c'.nreg 83015, c'.nreg 83016, c'.nreg 83017)).Attached M P.sheared ∧
      c'.nreg 83015 < P.sheared.n ∧
      (recOf (c'.nreg 83015, c'.nreg 83016, c'.nreg 83017)).toSet M P.sheared ∈ M.Adm ∧
      SplitsWell M (N.F M P.sheared) (reg (c₀.nreg 83002))
        ((recOf (c'.nreg 83015, c'.nreg 83016, c'.nreg 83017)).toSet M P.sheared)) ∧
    (c'.nreg 83010 = 1 → c'.nreg 83011 = 1 →
      ∃ T > 0,
        (∀ t, 0 < t → t < T → rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t ∈
          reg (c₀.nreg 83002)) ∧
        M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩ =
          rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∧
        c'.nreg 83012 < M.W.n ∧ M.ProperPos P.sheared P.n ⟨c'.nreg 83012, c'.nreg 83013⟩ ∧
        chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∈ M.Adm ∧
        M.W.SideAttach (chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T)
          c₀.xOf.edge (M.param P.sheared c₀.xOf) ∧
        M.W.SideAttach (chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T)
          (c'.nreg 83012) (M.param P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩) ∧
        (c'.nreg 83014 = 1 ↔ CountOK M (N.F M P.sheared) (reg (c₀.nreg 83002))
          (M.key P.sheared c₀.xOf) (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩))) ∧
    (sideLeft M.W c₀.xOf.edge (M.param P.sheared c₀.xOf)
        (rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) 1) →
      (N.region (c₀.nreg 83002)).chords ≠ [] →
      (∀ T > 0, (∀ t, 0 < t → t < T →
          rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t ∈ M.D) →
        rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∉ M.D →
        chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∈ M.Adm →
        chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∉ N.F M P.sheared →
        chordOf (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) T ∩ M.D ⊆ reg (c₀.nreg 83002) →
        c'.nreg 83010 = 1 ∧ c'.nreg 83011 = 1)) := by
  have hGM := hE.hGM
  have hNF := hE.hNF
  have hr := hE.hr
  obtain ⟨b10, hiv, b11, b14, i11, i14, h5⟩ := hTF
  -- the counts of the test are those of `CountOK`
  have hcount : ∀ f : WPos,
      (2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared c₀.xOf) (M.key P.sheared f)
          (N.chordAt (c₀.nreg 83002) t)) (N.region (c₀.nreg 83002)).chords.length ∧
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared f) (M.key P.sheared c₀.xOf)
          (N.chordAt (c₀.nreg 83002) t)) (N.region (c₀.nreg 83002)).chords.length) ↔
      CountOK M (N.F M P.sheared) (reg (c₀.nreg 83002)) (M.key P.sheared c₀.xOf)
        (M.key P.sheared f) := fun f => by
    unfold CountOK
    rw [sideExits_ncard hGM hNF hregs hr, sideExits_ncard hGM hNF hregs hr]
  refine ⟨fun hs => ?_, fun h10 h11 => ?_, fun hL hch T hT hdom hout hadm hnF hsub => ?_⟩
  · -- soundness
    have h11 := i14 hs
    have h10 := i11 h11
    obtain ⟨T, hT, hstr, -, hposf, hpe, hpp, hadm, hA, hB, hcnt⟩ :=
      auto hit_exact hE ⟨b10, hiv, b11, b14, i11, i14, h5⟩
    obtain ⟨m, B, hs', A, -, -, -, -, hyes, -⟩ := h5 h10
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htri⟩ := hyes h11
    obtain ⟨t15, t1, t2⟩ := htri hs
    have hy : (M.pos P.sheared c₀.xOf).2 = (P.sheared.vtx (c₀.nreg 83007)).2 := hE.hy.symm
    obtain ⟨he, hat⟩ := record_ok hE.hσ hT hy hposf
      hA hB ⟨t1, t2⟩
    rw [t15]
    refine ⟨hat, by rw [show P.sheared.n = P.n from shear_n _ _]; exact hE.hh, by grind, ?_⟩
    rw [he]
    obtain ⟨c1, c2⟩ := (hcount _).1 (hcnt.1 hs)
    exact splitsWell_of_counts (walkAx_of_goodModel hGM) hNF.1.2.1 hNF.1.1 (hregs.1.1 _ hr) hadm hA hB (by
        show M.pos P.sheared c₀.xOf ≠ M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩
        grind [ray_ne]) c1 c2
  · -- exactness
    obtain ⟨T, hT, hstr, -, hposf⟩ :=
      auto hit_exact hE ⟨b10, hiv, b11, b14, i11, i14, h5⟩
    grind
  · -- completeness
    have h10 := hiv.2 (auto valid_compl hGM hNF hregs hr hE.hxp hE.hxe)
    refine ⟨h10, ?_⟩
    by_contra h11
    obtain ⟨m, B, hs', A, harr, hnear, hlo, -, -, hno⟩ := h5 h10
    exact noHit_false hGM hNF hregs hr hE.hxp hE.hxe (auto valid_compl hGM hNF hregs hr hE.hxp hE.hxe) hE.x_top harr hnear hlo hT hout (hno h11)


/-! ## The cost -/

/-- The cost factor of the test for a degree cap `d`. -/
def testκ (d : ℕ) : ℕ := testK (d + 1) d 0 + 16 * (d + 2)

attribute [grind =] testκ

theorem testK_split (A D Fg : ℕ) : testK A D Fg = testK A D 0 + (A + 1) * (16 * Fg) := by
  grind

theorem testK_mono (hA : A ≤ A') (hD : D ≤ D') : testK A D 0 ≤ testK A' D' 0 := by
  simp only [testK, shotAK, shotCostG, nodeG, validK, arcScanK, arcKB, vertexK, exitScanK,
    exitKB, buildK, bodyK, normK, postHitK, countK, countKB, shK]
  nlinarith

/-- **The cost of the test** is at most `testκ d · (F γ + 1)`. -/
theorem testK_le (hA : A ≤ d + 1) (hD : D ≤ d) :
    testK A D Fg ≤ testκ d * (Fg + 1) := by
  rw [testK_split]
  have h1 := testK_mono hA hD
  unfold testκ
  nlinarith


/-! ## The contract -/

/-- The normal form `N'` with the fields other than chords, arcs and regions taken from `N`. -/
def patch (N N' : NF) : NF :=
  ⟨N'.chords, N'.arcs, N'.regions, N.seq, N.dec, N.root, N.lpar⟩

/-- A normal form at the handle of the run agrees with the run's on chords, arcs and regions. -/
theorem nf_patch {N N' : NF} (h : NFAt m B N) (h' : NFAt m B N') :
    patch N N' = N := by
  unfold patch
  rw [NFLoc.nfAt_chords_eq h h', NFLoc.nfAt_arcs_eq h h', DecR.nfAt_regions_eq' h h']

/-- **The candidate test meets its contract.** -/
theorem testOK {X : MemCtx} {Ok : Polygon → Model → Prop} {sh : Stmt} {Bs Bo : Finset ℕ}
 (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ Bo) (hXl : X.CapLocal)
    (hB8 : bRestore ∉ Bo) (hBo : oracleBands ⊆ Bo) :
    TestOK (testS sh) testκ F X Ok Bo := by
  intro P W c hw pre hroom
  dsimp only at hroom ⊢
  obtain ⟨hG, hW, hX, hcap, hwf, hreg, hsimp, hσ, M, N, hMD, hGM, hOk, hNw, hNF, hdeg, hsg, hr,
    hxe, hxp, hxc, hkind, hxC, hh, hy⟩ := pre
  have hE := auto tgood_of
  obtain ⟨reg₀, hregs₀⟩ := hE.regs
  have hdg :=
    hdeg _ (hregs₀.1.1 _ hr)
  have hA := auto arcs_le_deg
  have hD := auto chords_le_deg
  have hK := testK_le (Fg := F (c.nreg 83003)) (show (N.region (c.nreg 83002)).arcs.length ≤
    c.nreg 83009 + 1 by omega) (show (N.region (c.nreg 83002)).chords.length ≤ c.nreg 83009 by omega)
  obtain ⟨c', k, ex, hk, hI, hrf, hTF⟩ := testS_rsb hsh hBs hXl hB8 hBo hw hE hX hcap hOk hsg
    (by omega)
  refine ⟨c', k, ex, le_trans hk hK, ?_, auto (RF.to_frame hrf).mono⟩
  obtain ⟨b10, hiv, b11, b14, i11, i14, h5⟩ := hTF
  refine ⟨fun q hq hq' => hI.hin q (by grind) (by omega), b10, b11,
    b14, fun M' N' reg hMD' hNA' hNF' hregs' => ?_⟩
  have eM := (NFLoc.modelDesc_unique hMD' hMD).symm
  subst eM
  have e := nf_patch hNw.holds hNA'
  rw [show N'.F M P.sheared = N.F M P.sheared by
      have : N'.F M P.sheared = (patch N N').F M P.sheared := rfl
      grind, show ∀ r, N'.region r = N.region r by grind [NF.region, patch]]
  exact test_post hE ⟨b10, hiv, b11, b14, i11, i14, h5⟩ (by
      have h : M.NFRegs P.sheared (patch N N') reg := hregs'
      grind)
