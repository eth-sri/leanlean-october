module

public import Chazelle.Auto
public import Chazelle.Core.RestoreTRunB
public import Chazelle.Core.RestoreTCount
public import Chazelle.Core.RestoreTValid2
public import Chazelle.Core.RestoreTLeft
public import Chazelle.Core.RestoreTDir
public import Chazelle.Core.RestoreTSetup

/-!
# WP-E, the candidate test on the RAM: the program

```
testS sh = tSetup; tInit; validS;
           if valid then (arcBuild; holeS; shPrep; shot; hitCp;
                          if hit then (tArr; countS; if succ then writeT))
```

This file defines the program and proves the run lemmas of its stages.

* `postHit_rs`: after a hit, the arrival step, the count test and the chord triple.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs NFLoc ShotList ShotListG

/-! ## The program -/

/-- The output bits `hit` and `succ` start at `0`. -/
def tInit : Stmt := .instr (.constN 83011 0) ;; .instr (.constN 83014 0)

/-- The chord triple: the height vertex, then the left and the right walk edge (the candidate's
edge first for a ray to the right). -/
def writeT : Stmt := .instr (.copyN 83015 83007) ;;
  .ifLtN 83022 83008 (.instr (.copyN 83016 83005) ;; .instr (.copyN 83017 83012))
    (.instr (.copyN 83016 83012) ;; .instr (.copyN 83017 83005))

/-- After a hit: the arrival position, the count test, the chord triple. -/
def postHit : Stmt := tArr ;; countS gKey ;; .ifLtN 83022 83014 writeT .skip

/-- The hit bit and the arrival position of the wrapper. -/
def hitCp : Stmt := .instr (.copyN 83011 84020) ;;
  .instr (.copyN 83012 84021) ;; .instr (.copyN 83013 84022)

/-- The shot part of the test. -/
def shotA (sh : Stmt) : Stmt :=
  arcBuild ;; holeS ;; shPrep ;; shotListG gKey xcR sh RS0 ;; hitCp

/-- **The candidate test.** -/
def testS (sh : Stmt) : Stmt :=
  tSetup ;; tInit ;; validS gKey gLeft tTurnN tTurnP ;;
    .ifLtN 83022 83010 (shotA sh ;; .ifLtN 83022 83011 postHit .skip) .skip

variable {P : Polygon} {W : ℕ} {M : Model} {N : NF} {c₀ c : Config}

/-! ## The chord triple -/

set_option hygiene false

local macro "rw_1_2" : tactic => `(tactic| (
    rw [o₅.1 _ (by simp [hitW]), auto keep, o₃.1 _ (by simp [shW]),
      k12 _ (by simp [holeL, chainHL]), auto ag₁ _ _ _ (by simp [buildL])]))

local macro "refine_copy" : tactic => `(tactic| (
    refine (RS.copy hI₂ (by grind)).mono
      le_rfl fun c₃ h₃ => ?_
    have k₂ : keeps c₂ c₁ [83016] := fun r hr => by rw [h₂, upd_ne hr]))

section
variable (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
include hE hI

/-- **The chord triple.** -/
theorem writeT_rs :
    RS P W c₀ writeT c 6 (fun c' => c'.nreg 83015 = c₀.nreg 83007 ∧
      (c₀.nreg 83008 = 1 → c'.nreg 83016 = c₀.nreg 83005 ∧ c'.nreg 83017 = c.nreg 83012) ∧
      (c₀.nreg 83008 ≠ 1 → c'.nreg 83016 = c.nreg 83012 ∧ c'.nreg 83017 = c₀.nreg 83005) ∧
      Agr c c' [83015, 83016, 83017]) := by
  have i05 : c.nreg 83005 = c₀.nreg 83005 := auto hI.hin
  have i08 : c.nreg 83008 = c₀.nreg 83008 := auto hI.hin
  have hσ := hE.hσ
  refine RS.seq (K₂ := 5) (auto RS.copy) fun c₁ hI₁ _ h₁ => ?_
  have a07 : c₁.nreg 83015 = c₀.nreg 83007 := by rw [h₁, upd_eq, auto hI.hin]
  have k₁ : keeps c₁ c [83015] := fun r hr => by rw [h₁, upd_ne hr]
  by_cases hs : c₀.nreg 83008 = 1
  · refine (RS.ifT (by
        rw [auto k₁, auto k₁, hI.h22, i08, hs]; omega) (RS.seq (K₂ := 1) (auto RS.copy) fun c₂ hI₂ _ h₂ => ?_)).mono (by norm_num)
      fun _ h => h
    refine_copy
    refine ⟨by rwd [h₃, upd_ne, k₂, a07], fun _ => ⟨?_, ?_⟩,
      by omega, fun q _ _ hq => ?_⟩
    · rwd [h₃, upd_ne, h₂, upd_eq, k₁, i05]
    · rwd [h₃, upd_eq, k₂, k₁]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [h₃, upd_ne hq.2.2, k₂ _ hq.2.1, k₁ _ hq.1]
  · refine (RS.ifF (by grind) (RS.seq (K₂ := 1) (auto RS.copy) fun c₂ hI₂ _ h₂ => ?_)).mono (by norm_num)
      fun _ h => h
    refine_copy
    refine ⟨by rwd [h₃, upd_ne, k₂, a07], by omega,
      fun _ => ⟨?_, ?_⟩, fun q _ _ hq => ?_⟩
    · rwd [h₃, upd_ne, h₂, upd_eq, k₁]
    · rwd [h₃, upd_eq, k₂, k₁, i05]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      rw [h₃, upd_ne hq.2.2, k₂ _ hq.2.1, k₁ _ hq.1]


/-! ## After a hit -/

/-- The cost bound of the post-hit stage for a region with `D` exit chords. -/
def postHitK (D : ℕ) : ℕ := 35012 + (countK 11010 D + 8)

attribute [grind =] postHitK

/-- **After a hit**: from the returned position of the far end, the arrival position (chain
models), the count test at it, and the chord triple on success.  Registers `83010`, `83011` are
unchanged. -/
theorem postHit_rs
    (hp : M.ProperPos P.sheared P.n ⟨c.nreg 83012, c.nreg 83013⟩) (he : c.nreg 83012 < M.W.n)
    (hy : ∀ C : Chain, M = C.model →
      |(M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩).2| < C.radius)
    (hex : ∀ C : Chain, M = C.model → ∃ p t, Sweep.Arrival M.W
      (M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩) (dirOf (c₀.nreg 83008)) p t)
    (hroom : c.nreg ALLOC + postHitK (N.region (c₀.nreg 83002)).chords.length ≤ W) :
    RS P W c₀ postHit c (postHitK (N.region (c₀.nreg 83002)).chords.length) (fun c' =>
      M.ProperPos P.sheared P.n ⟨c'.nreg 83012, c'.nreg 83013⟩ ∧ c'.nreg 83012 < M.W.n ∧
      M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩ = M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩ ∧
      (∀ C : Chain, M = C.model → Sweep.Arrival M.W
        (M.pos P.sheared ⟨c.nreg 83012, c.nreg 83013⟩) (dirOf (c₀.nreg 83008)) (c'.nreg 83012)
        (M.param P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩)) ∧
      (M = P.sheared.interiorModel → c'.nreg 83012 = c.nreg 83012 ∧ c'.nreg 83013 = c.nreg 83013) ∧
      c'.nreg 83014 ≤ 1 ∧
      (c'.nreg 83014 = 1 ↔
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared c₀.xOf)
          (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩) (N.chordAt (c₀.nreg 83002) t))
          (N.region (c₀.nreg 83002)).chords.length ∧
        2 ≤ cntP (fun t => SideHit M P N (M.key P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩)
          (M.key P.sheared c₀.xOf) (N.chordAt (c₀.nreg 83002) t))
          (N.region (c₀.nreg 83002)).chords.length) ∧
      (c'.nreg 83014 = 1 → c'.nreg 83015 = c₀.nreg 83007 ∧
        (c₀.nreg 83008 = 1 → c'.nreg 83016 = c₀.nreg 83005 ∧ c'.nreg 83017 = c'.nreg 83012) ∧
        (c₀.nreg 83008 ≠ 1 → c'.nreg 83016 = c'.nreg 83012 ∧ c'.nreg 83017 = c₀.nreg 83005)) ∧
      c'.nreg 83010 = c.nreg 83010 ∧ c'.nreg 83011 = c.nreg 83011) := by
  unfold postHitK at hroom ⊢
  refine RS.seq (tArr_rs hE hI hp he hy hex (by omega)) fun c₁ hI₁ hA₁ h₁ => ?_
  obtain ⟨p₁, e₁, q₁, arr₁, int₁, ag₁⟩ := h₁
  refine RS.seq (auto count_rs gKey_ok hE (posG_of_band e₁ p₁ ((by grind))) hI₁ rfl rfl) fun c₂ hI₂ hA₂ h₂ => ?_
  obtain ⟨b14, i14, ag₂⟩ := h₂
  have k₂ : agreesOn r c₂ c₁, r ∈ [83010, 83011, 83012, 83013] := fun r hr =>
    auto ag₂ r _ _ (by simp [countW] at hr ⊢; omega)
  have k₁ : agreesOn r c₁ c, r ∈ [83010, 83011] := fun r hr =>
    auto ag₁ r
  by_cases hs : c₂.nreg 83014 = 1
  · refine (RS.ifT (by
        rw [hI₂.h22, hs]; omega) (writeT_rs hE hI₂)).mono (by omega) fun c₃ h₃ => ?_
    obtain ⟨w15, w1, w2, ag₃⟩ := h₃
    have k₃ : agreesOn r c₃ c₂, r ∈ [83010, 83011, 83012, 83013, 83014] :=
      fun r hr => ag₃ r (by simp at hr; omega) (by simp at hr; omega) (by simp at hr ⊢; omega)
    grind
  · refine (RS.ifF (by omega) (RS.skip (K := 0) (Q := fun c' => c' = c₂) hI₂ rfl)).mono (by omega)
      fun c₃ h₃ => ?_
    grind

end


/-! ## The start -/

theorem tInit_rs (_hE : TGood P W M N c₀) (hI : TInv W c₀ c) :
    RS P W c₀ tInit c 2 (fun c' => c'.nreg 83011 = 0 ∧ c'.nreg 83014 = 0 ∧
      Agr c c' [83011, 83014]) := by
  refine RS.seq (K₂ := 1) (auto RS.const hI _
    (Nat.zero_le _))
    fun c₁ hI₁ _ h₁ => ?_
  refine (RS.const hI₁ (by grind) (Nat.zero_le _)).mono
    le_rfl fun c₂ h₂ => ⟨?_, ?_, fun q _ _ hq => ?_⟩
  · rwd [h₂, upd_ne, h₁, upd_eq]
  · rw [h₂, upd_eq]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [h₂, upd_ne hq.2, h₁, upd_ne hq.1]

/-! ## The shot stage -/

theorem holeList_congr {c c' : Config} (h : agreesOn r c' c, 84009 ≤ r → r ≤ 84015) :
    ShotList.holeList c' 84000 = ShotList.holeList c 84000 := by
  unfold ShotList.holeList
  rw [show c'.nreg (84000 + 9) = c.nreg (84000 + 9) from (by grind)]
  apply List.map_congr_left
  grind [holeAt]

theorem holeOut_congr {Q : Polygon} {z : Point} {c c' : Config}
    (h : agreesOn r c' c, 84009 ≤ r → r ≤ 84015) (ho : HoleOut M Q c z) :
    HoleOut M Q c' z := by
  grind [HoleOut, holeList_congr]

/-- The registers `hitCp` writes. -/
def hitW : List ℕ := [83011, 83012, 83013]

theorem hitCp_rs (hI : TInv W c₀ c) :
    RS P W c₀ hitCp c 3 (fun c' => c'.nreg 83011 = c.nreg 84020 ∧ c'.nreg 83012 = c.nreg 84021 ∧
      c'.nreg 83013 = c.nreg 84022 ∧ Out c c' hitW) := by
  obtain ⟨c₁, e₁, v₁, o₁⟩ := out_instr (P := P) (Exec.copyN hI.hw 83011 84020)
  obtain ⟨c₂, e₂, v₂, o₂⟩ := out_instr (P := P) (Exec.copyN e₁.wb_right 83012 84021)
  obtain ⟨c₃, e₃, v₃, o₃⟩ := out_instr (P := P) (Exec.copyN e₂.wb_right 83013 84022)
  have ho : Out c c₃ hitW := ((o₁.trans o₂).trans o₃).mono fun r hr => by
    grind [hitW]
  refine RS.out hI (fun r hr => by
      grind [hitW])
    (e₁ ;; e₂ ;; e₃) (by omega) ho ⟨?_, ?_, ?_, ho⟩
  · rwd [o₃.1, o₂.1, v₁]
  · rwd [o₃.1, v₂, o₁.1]
  · rwd [v₃, o₂.1, o₁.1]

/-- The cost bound of the shot stage. -/
def shotAK (Fg A : ℕ) : ℕ := buildK A + (100 + (9 + (shotCostG Fg shK A + 3)))

attribute [grind =] shotAK

/-- **The result of the shot stage** from the start `c₀`, at `c'`: the hit bit, and a set `A`
between the arc points outside the holes and all arc points (for an array listing the arcs of
the region and holes near the candidate) on which the ray first hits at the arrival position, or
which it misses. -/
def ShotRes (P : Polygon) (M : Model) (N : NF) (c₀ c' : Config) : Prop :=
  c'.nreg 83011 ≤ 1 ∧
    ∃ m B hs A,
      (∀ j, j < (N.region (c₀.nreg 83002)).arcs.length →
        ShotList.arcAt m B j = nArc M P.sheared N (c₀.nreg 83002) j) ∧
      Near M P.sheared hs (M.pos P.sheared c₀.xOf) ∧
      loSet M P.sheared m B (N.region (c₀.nreg 83002)).arcs.length hs ⊆ A ∧
      A ⊆ hiSet M P.sheared m B (N.region (c₀.nreg 83002)).arcs.length ∧
      (c'.nreg 83011 = 1 → ∃ t, FirstHit A (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t ∧
        M.ProperPos P.sheared P.n ⟨c'.nreg 83012, c'.nreg 83013⟩ ∧ c'.nreg 83012 < M.W.n ∧
        M.pos P.sheared ⟨c'.nreg 83012, c'.nreg 83013⟩ =
          Visibility.rayPt (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)) t) ∧
      (c'.nreg 83011 ≠ 1 → NoHit A (M.pos P.sheared c₀.xOf) (dirOf (c₀.nreg 83008)))

/-- **The shot stage.** -/
theorem shotA_rsb {X : MemCtx} {Ok : Polygon → Model → Prop} {sh : Stmt} {Bs Bo : Finset ℕ}
    {F : ℕ → ℕ} (hE : TGood P W M N c₀) (hI : TInv W c₀ c)
    (hX : X.holds P c₀.nmem (c₀.nreg 83004) (c₀.nreg ALLOC))
    (hcap : c₀.nreg 83003 ≤ X.cap P c₀.nmem (c₀.nreg 83004)) (hXl : X.CapLocal) (hOk : Ok P M)
    (hne : (N.F M P.sheared).Nonempty) (hsg : M.Semigranular (N.F M P.sheared) (c₀.nreg 83003))
    (hsh : ShooterOK sh Bs F X Ok) (hBs : Bs ⊆ Bo) (hB8 : bRestore ∉ Bo)
    (hBo : oracleBands ⊆ Bo)
    (hroom : c.nreg ALLOC +
      shotAK (F (c₀.nreg 83003)) (N.region (c₀.nreg 83002)).arcs.length ≤ W) :
    RSB (dBands ∪ Bo) P W c₀ (shotA sh) c
      (shotAK (F (c₀.nreg 83003)) (N.region (c₀.nreg 83002)).arcs.length)
      (fun c' => ShotRes P M N c₀ c' ∧ c'.nreg 83010 = c.nreg 83010 ∧
        c'.nreg 83014 = c.nreg 83014) := by
  set K := (N.region (c₀.nreg 83002)).arcs.length with hK
  unfold shotAK at hroom ⊢
  refine RSB.seq (RSB.of_RS Finset.subset_union_left (auto arcBuild_rs))
    fun c₁ hI₁ hA₁ h₁ => ?_
  obtain ⟨b81, bA, b31, barr, ag₁⟩ := h₁
  refine RSB.seq (RSB.of_RS Finset.subset_union_left (holeS_rs hE hI₁))
    fun c₂ hI₂ hA₂ h₂ => ?_
  obtain ⟨hho, o₂⟩ := h₂
  refine RSB.seq (RSB.of_RS Finset.subset_union_left (shPrep_rs hE hI₂))
    fun c₃ hI₃ hA₃ h₃ => ?_
  obtain ⟨hcp, h03, o₃⟩ := h₃
  -- the registers of the shot block
  have cp : ∀ p ∈ shL, c₃.nreg p.1 = c₂.nreg p.2 := hcp
  have in2 : agreesOn q c₂ c₀, 80000 ≤ q → q < 83010 := hI₂.hin
  have k12 : agreesOn r c₂ c₁, r ∉ holeL := o₂.1
  have hA21 : c₂.nreg ALLOC = c₁.nreg ALLOC := k12 _ (by simp [holeL, chainHL, ALLOC])
  have hA32 : c₃.nreg ALLOC = c₂.nreg ALLOC := o₃.1 _ (by simp [shW, ALLOC])
  have hm21 : c₂.nmem = c₁.nmem := o₂.2.2.1
  have hm32 : c₃.nmem = c₂.nmem := o₃.2.2.1
  have h01 : c₃.nreg 84001 = c.nreg ALLOC := by
    rw [cp (84001, 83081) (by simp [shL]), k12 _ (by simp [holeL, chainHL]), b81]
  have h02 : c₃.nreg 84002 = K := by
    rw [cp (84002, 83031) (by simp [shL]), k12 _ (by simp [holeL, chainHL]), b31]
  have h04 : c₃.nreg 84004 = c₀.nreg 83005 := by
    rw [cp (84004, 83005) (by simp [shL]), auto in2]
  have h05 : c₃.nreg 84005 = c₀.nreg 83006 := by
    rw [cp (84005, 83006) (by simp [shL]), auto in2]
  have h06 : c₃.nreg 84006 = c₀.nreg 83008 := by
    rw [cp (84006, 83008) (by simp [shL]), auto in2]
  have h07 : c₃.nreg 84007 = c₀.nreg 83003 := by
    rw [cp (84007, 83003) (by simp [shL]), auto in2]
  have hpre := auto shotPre_of (X := X) (Ok := Ok) hE hI₃ hX hcap hXl hOk hne hsg (by rw [cp (84000, 83000) (by simp [shL]), auto in2]) h01 h02 h03 h04
    h05 h07 (by rw [cp (84008, 83004) (by simp [shL]), auto in2]) _ _ (holeOut_congr (fun r h1 h2 => o₃.1 r (by simp [shW]; omega)) hho)
  refine RSB.seq (auto (auto shot_rsb).mono
    _ fun _ h => h) fun c₄ hI₄ hA₄ h₄ => ?_
  obtain ⟨hpost, keep⟩ := h₄
  refine RSB.of_RS Finset.subset_union_left ((hitCp_rs hI₄).mono le_rfl fun c₅ h₅ => ?_)
  obtain ⟨v11, v12, v13, o₅⟩ := h₅
  -- the wrapper's postcondition at the model and the candidate
  obtain ⟨hfl, A, hlo, hhi, hyes, hno⟩ := hpost M (.walk c₀.xOf) hpre.2.2.2.2.2.1 ⟨h03, h04, h05⟩
  rw [show dirOf (c₃.nreg (RS0 + 6)) = dirOf (c₀.nreg 83008) by
      grind] at hyes hno
  refine ⟨⟨by grind, c₃.nmem, c.nreg ALLOC, ShotList.holeList c₃ RS0, A, by grind, ?_,
    ?_, ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · rw [show ShotList.holeList c₃ RS0 = ShotList.holeList c₂ 84000 from holeList_congr fun r h1 h2 => o₃.1 r (by simp [shW]; omega)]; exact hho.2.2.2
  · grind
  · grind
  · grind [Origin.eval]
  · exact hno (by grind)
  · rw_1_2
  · rw_1_2
