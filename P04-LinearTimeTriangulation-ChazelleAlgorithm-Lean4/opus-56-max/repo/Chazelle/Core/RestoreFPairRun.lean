module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFPair

/-!
# WP-E, the search on the RAM (`FindOK`), part 26: the run of an ordered pair of arcs

For the pair `(i, j)` (`81030`, `81031`) of arcs of region `r`: read the ends of arc `i` and the
start of arc `j` (the target, `81140`, `81141`), normalise the ends of arc `i`, cut arc `i` with
the cutter, and run the piece loop over its list (rebased after the cutter's allocations).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {B B' : Finset ℕ} {W i j Kp : ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- **A call with a frame**: the search's registers (band `bRestore`) survive any call whose bands
avoid `bRestore`. -/
theorem FRS.callF {P : Polygon} {s : Stmt}
    {Pre : Polygon → ℕ → Config → Prop} {Post : Polygon → Config → Config → Prop}
    {cost : Polygon → Config → ℕ}
    (hs : Meets s B' Pre Post cost) (hB : B' ⊆ B) (hI : FInv W c₀ c) (hpre : Pre P W c)
    (hroom : c.nreg ALLOC + cost P c ≤ W) (h8 : bRestore ∉ B') :
    FRS B P W c₀ s c (cost P c) (fun c' => Post P c c' ∧ c.nreg ALLOC ≤ c'.nreg ALLOC ∧
      sameBelow (c.nreg ALLOC) c'.nmem c.nmem ∧
      agreesOn r c' c, bandOf r ∉ B' → r ≠ ALLOC) := by
  obtain_c_6
  have hp : agreesOn q c' c, FFix q := by grind
  exact ⟨c', k, ex, hk, ⟨ex.wb_right, fun q hq => (hp q hq).trans (hI.hin q hq),
    le_trans hI.hA hfr.2.2.2.2.2.1,
    fun a ha => (hfr.2.2.1 a (lt_of_lt_of_le ha hI.hA)).trans (hI.hm a ha)⟩,
    (RF.of_frame hfr hI.hA).mono hB le_rfl, hpost, hfr.2.2.2.2.2.1, hfr.2.2.1, hfr.1⟩

/-- Arc `t` of region `r`. -/
def arcOf (N : NF) (r t : ℕ) : ARec := N.arc ((N.region r).arcs.getD t 0)

/-- **The facts about arc `t` of region `r`** the pair run needs (from the normal form). -/
structure ArcOK (E : FEnv) (t : ℕ) : Prop where
  ht : t < (E.N.region E.r).arcs.length
  hj : (E.N.region E.r).arcs.getD t 0 < E.N.arcs.length
  se : (arcOf E.N E.r t).s.edge < E.M.W.n
  ee : (arcOf E.N E.r t).e.edge < E.M.W.n
  sp : E.M.ProperPos E.P.sheared E.P.n (arcOf E.N E.r t).s
  ep : E.M.ProperPos E.P.sheared E.P.n (arcOf E.N E.r t).e
  sy : ∀ C : Chain, E.M = C.model → |(E.M.pos E.P.sheared (arcOf E.N E.r t).s).2| < C.radius
  ey : ∀ C : Chain, E.M = C.model → |(E.M.pos E.P.sheared (arcOf E.N E.r t).e).2| < C.radius
  sI : (E.M.normOf E.P.sheared (arcOf E.N E.r t).s).hgt = 0 ∨
    E.M.InnerPt (E.M.pos E.P.sheared (arcOf E.N E.r t).s)
  eI : (E.M.normOf E.P.sheared (arcOf E.N E.r t).e).hgt = 0 ∨
    E.M.InnerPt (E.M.pos E.P.sheared (arcOf E.N E.r t).e)
  wt : E.M.arcWt (E.M.key E.P.sheared (arcOf E.N E.r t).s) (E.M.key E.P.sheared (arcOf E.N E.r t).e)
    ≤ E.γ

/-! ## The reads -/

def prL1 : List Instr := [.copyN 81134 81001, .copyN 81121 81002, .copyN 81100 81030]
def prL2 : List Instr := [.copyN 81035 81103, .copyN 81036 81106, .copyN 81037 81107,
  .copyN 81038 81108, .copyN 81100 81031]
def prL3 : List Instr := [.copyN 81140 81103, .copyN 81141 81106]

/-- **The reads** of the pair: the ends of arc `i` in `81035 … 81038`, the start of arc `j` in
`81140`, `81141`. -/
def prReads : Stmt := Stmt.block prL1 ;; arcLoad ;; Stmt.block prL2 ;;
  arcLoad ;; Stmt.block prL3

/-- The registers the reads write. -/
def RdW (q : ℕ) : Prop :=
  LeafW q ∨ (81035 ≤ q ∧ q ≤ 81038) ∨ q = 81121 ∨ q = 81134 ∨ q = 81140 ∨ q = 81141

attribute [grind =] RdW

theorem prReads_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hi : c.nreg 81030 = i) (hj : c.nreg 81031 = j) (hAi : ArcOK E i)
    (hAj : ArcOK E j) :
    FRS B E.P E.W c₀ prReads c 70 (fun c' =>
      c'.nreg 81035 = (arcOf E.N E.r i).s.edge ∧ c'.nreg 81036 = (arcOf E.N E.r i).s.hgt ∧
      c'.nreg 81037 = (arcOf E.N E.r i).e.edge ∧ c'.nreg 81038 = (arcOf E.N E.r i).e.hgt ∧
      c'.nreg 81140 = (arcOf E.N E.r j).s.edge ∧ c'.nreg 81141 = (arcOf E.N E.r j).s.hgt ∧
      agreesOn q c' c, ¬ RdW q) := by
  have hN : NFWithin c₀.nmem E.NH (c₀.nreg ALLOC) E.N := by rw [hE.m0, hE.a0]; exact hE.hNW
  refine FRS.seq (K₂ := 67) (FRS.block hB _ hI (by
      simp only [prL1, okB, okI, FScr, FOut]; norm_num)) fun c₁ hI₁ _ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem prL1 c.nreg q := fun q => by rw [h₁]
  have v34 : c₁.nreg 81134 = E.NH := by rw [e₁]; simp [prL1, regB, regI, upd, show c.nreg 81001 = E.NH by rw [auto hI.hin, hE.i1]]
  have v21 : c₁.nreg 81121 = E.r := by rw [e₁]; simp [prL1, regB, regI, upd, show c.nreg 81002 = E.r by rw [auto hI.hin, hE.i2]]
  have v00 : c₁.nreg 81100 = i := by rw [e₁]; simp [prL1, regB, regI, upd, hi]
  have f₁ : keeps c₁ c [81134, 81121, 81100] := fun q a b d => by
    rw [e₁]; simp [prL1, regB, regI, upd, a, b, d]
  refine FRS.seq (K₂ := 37) (auto arcLoad_fs hE hB hI₁ (N := E.N) _
    (by rw [v21]; exact hE.hr) (by rw [v21, v00]; exact hAi.ht) (by rw [v21, v00]; exact hAi.hj))
    fun c₂ hI₂ _ h₂ => ?_
  obtain ⟨-, a03, a06, a07, a08, f₂⟩ := h₂
  rw [v21, v00] at a03 a06 a07 a08
  refine FRS.seq (K₂ := 32) (FRS.block hB _ hI₂ (by
      simp only [prL2, okB, okI, FScr, FOut]; norm_num)) fun c₃ hI₃ _ h₃ => ?_
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem prL2 c₂.nreg q := fun q => by rw [h₃]
  have v35 : c₃.nreg 81035 = (arcOf E.N E.r i).s.edge := by
    rw [e₃]; simp [prL2, regB, regI, upd]; rw [a03]; rfl
  have v36 : c₃.nreg 81036 = (arcOf E.N E.r i).s.hgt := by
    rw [e₃]; simp [prL2, regB, regI, upd]; rw [a06]; rfl
  have v37 : c₃.nreg 81037 = (arcOf E.N E.r i).e.edge := by
    rw [e₃]; simp [prL2, regB, regI, upd]; rw [a07]; rfl
  have v38 : c₃.nreg 81038 = (arcOf E.N E.r i).e.hgt := by
    rw [e₃]; simp [prL2, regB, regI, upd]; rw [a08]; rfl
  have w00 : c₃.nreg 81100 = j := by rw [e₃]; simp [prL2, regB, regI, upd, show c₂.nreg 81031 = j by
                                                  grind]
  have f₃ : agreesOn q c₃ c₂, ¬ (81035 ≤ q ∧ q ≤ 81038) → q ≠ 81100 := fun q a b => by
    rw [e₃]; simp [prL2, regB, regI, upd, b, show q ≠ 81035 by omega, show q ≠ 81036 by omega,
      show q ≠ 81037 by omega, show q ≠ 81038 by omega]
  have w34 : c₃.nreg 81134 = E.NH := by
    grind
  have w21 : c₃.nreg 81121 = E.r := by
    grind
  refine FRS.seq (K₂ := 2) (auto arcLoad_fs hE hB hI₃ (N := E.N) _
    (by rw [w21]; exact hE.hr) (by rw [w21, w00]; exact hAj.ht) (by rw [w21, w00]; exact hAj.hj))
    fun c₄ hI₄ _ h₄ => ?_
  obtain ⟨-, b03, b06, -, -, f₄⟩ := h₄
  rw [w21, w00] at b03 b06
  refine (FRS.block hB _ hI₄ (by simp only [prL3, okB, okI, FScr, FOut]; norm_num)).mono (by simp [prL3]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c₄.nmem prL3 c₄.nreg q := fun q => by rw [h']
  have f' : keeps c' c₄ [81140, 81141] := fun q a b => by
    rw [e']; simp [prL3, regB, regI, upd, a, b]
  have g4 : agreesOn q c' c₃, ¬ LeafW q → q ≠ 81140 → q ≠ 81141 := fun q h a b => by
    grind
  refine ⟨by grind,
    by grind,
    by grind,
    by grind,
    by rw [e']; simp [prL3, regB, regI, upd]; rw [b03]; rfl,
    by rw [e']; simp [prL3, regB, regI, upd]; rw [b06]; rfl, fun q hq => ?_⟩
  grind


/-! ## The cutter and the pieces -/

/-- **The cutter's contract** at the input positions `u`, `v` (memory `m`, allocator `A`, list
at `L`). -/
def CutPost (E : FEnv) (u v : WPos) (m : ℕ → ℕ) (A L : ℕ) : Prop :=
  let q := m L
  let pc := fun i j => m (L + 1 + 7 * i + j)
  let key := fun e h => E.M.key E.P.sheared ⟨e, h⟩
  L + 1 + 7 * q ≤ A ∧ q ≤ E.G E.γ ∧ 1 ≤ q ∧
  key (pc 0 0) (pc 0 1) = key u.edge u.hgt ∧
  key (pc (q - 1) 2) (pc (q - 1) 3) = key v.edge v.hgt ∧
  (∀ i, i + 1 < q → key (pc i 2) (pc i 3) = key (pc (i + 1) 0) (pc (i + 1) 1)) ∧
  (∀ i, i + 1 < q → Chain.sideInArc (key (pc i 0) (pc i 1)) (key v.edge v.hgt)
    (key (pc i 2) (pc i 3))) ∧
  (∀ i, i < q → pc i 4 = 0 → E.M.arcWt (key (pc i 0) (pc i 1)) (key (pc i 2) (pc i 3)) ≤ 1) ∧
  (∀ i, i < q → pc i 4 = 1 → ChainWF E.P A m (pc i 5) ∧
    ∃ Hs Cα N, ChainDescAt m (pc i 5) E.P.sheared Hs Cα ∧
    NFWithin m (pc i 6) A N ∧
    (∃ γ', γ' ≤ E.H E.γ ∧ IsCanonicalNF Cα.model E.P.sheared N γ' 4) ∧
    E.M.arcSet (key (pc i 0) (pc i 1)) (key (pc i 2) (pc i 3)) = Cα.set ∧
    E.M.arcWt (key (pc i 0) (pc i 1)) (key (pc i 2) (pc i 3)) = Cα.m ∧
    PieceWalk E.M Cα ⟨pc i 0, pc i 1⟩ ⟨pc i 2, pc i 3⟩ ∧ Cα.P = E.P.sheared ∧
    ((∀ d, d ≤ Cα.m → E.M.W.vtx ((pc i 0 + d) % E.M.W.n) = Cα.vertex d) ∨
      (∀ d, d ≤ Cα.m → E.M.W.vtx ((pc i 0 + d) % E.M.W.n) = Cα.vertex (Cα.m - d)))) ∧
  (∀ i, i < q → E.M.ProperPos E.P.sheared E.P.n ⟨pc i 0, pc i 1⟩ ∧
    E.M.ProperPos E.P.sheared E.P.n ⟨pc i 2, pc i 3⟩ ∧ pc i 0 < E.M.W.n ∧ pc i 2 < E.M.W.n) ∧
  (∀ i, i < q → pc i 4 ≤ 1)

/-- The arguments of the cutter (band `bCut`). -/
def cutL : List Instr := [.copyN 150000 81000, .copyN 150001 81035, .copyN 150002 81036,
  .copyN 150003 81037, .copyN 150004 81038, .copyN 150009 81003, .copyN 150013 81004]

/-- The piece loop's start: the list `81076`, its length `81078`, the index `81079`. -/
def plL : List Instr := [.copyN 81076 150010, .loadN 81078 81076, .constN 81079 0]

/-- **One ordered pair of arcs.** -/
def pairBody (cu sT : Stmt) : Stmt := prReads ;; aNorm 81035 ;; aNorm 81037 ;;
  Stmt.block cutL ;; cu ;; Stmt.block plL ;; pieceLoop sT

/-- The registers the pair writes. -/
def PairW (q : ℕ) : Prop := PW q ∨ RdW q ∨ (81035 ≤ q ∧ q ≤ 81047) ∨ q = 81076 ∨ q = 81078

attribute [grind =] PairW

/-- The cost bound of a pair (`Kp`: the bound of a piece). -/
def pairK (E : FEnv) (Kp : ℕ) : ℕ :=
  70 + anK + anK + 7 + E.G E.γ + 3 + ((Kp + 22) * E.G E.γ + 2)

set_option hygiene false

local macro "rw_e₄" : tactic => `(tactic| (
    rw [e₄]; simp [cutL, regB, regI, upd]; omega))

theorem pairBody_fs (hE : FGood E c₀) (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hi : c.nreg 81030 = i) (hj : c.nreg 81031 = j) (hAi : ArcOK E i) (hAj : ArcOK E j)
    (hPG : ∀ c', FInv E.W c₀ c' → CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r i).s)
      (E.M.normOf E.P.sheared (arcOf E.N E.r i).e) c'.nmem (c'.nreg ALLOC) (c'.nreg 81076) →
      ∀ i', i' < c'.nmem (c'.nreg 81076) → PieceGood (E.re c') c' (c'.nreg 81076) Kp i')
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + pairK E Kp ≤ E.W) :
    FRS B E.P E.W c₀ (pairBody E.cu E.sT) c (pairK E Kp) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ PairW q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      ∃ c₃ : Config, FInv E.W c₀ c₃ ∧ CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r i).s)
        (E.M.normOf E.P.sheared (arcOf E.N E.r i).e) c₃.nmem (c₃.nreg ALLOC) (c₃.nreg 81076) ∧
        c₃.nreg 81140 = (arcOf E.N E.r j).s.edge ∧ c₃.nreg 81141 = (arcOf E.N E.r j).s.hgt ∧
        ∀ i', i' < c₃.nmem (c₃.nreg 81076) →
          PieceDone (E.re c₃) c₃ c₃ (c₃.nreg 81076) i' (c'.nreg 81007)) := by
  obtain ⟨-, ue, upos, ukey, -⟩ := normOf_facts hAi.sp
  obtain ⟨-, ve, vpos, vkey, -⟩ := normOf_facts hAi.ep
  have hGW := hroom
  unfold pairK at hGW
  -- the reads
  refine FRS.seq (K₁ := 70) (K₂ := pairK E Kp - 70) (prReads_fs hE hB hI hi hj hAi hAj)
    (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono (by unfold pairK; omega) fun _ h => h
  obtain ⟨r35, r36, r37, r38, r40, r41, f₁⟩ := h₁
  -- normalise the start of arc `i`
  refine FRS.seq (K₁ := anK) (K₂ := pairK E Kp - 70 - anK) (aNorm_fs hE hB hI₁ (s := 81035)
    (by omega)
    (by rw [show (81035 : ℕ) + 1 = 81036 from rfl, r35, r36]; exact hAi.sp)
    (by rw [r35]; exact hAi.se)
    (fun C hC => by rw [show (81035 : ℕ) + 1 = 81036 from rfl, r35, r36]; exact hAi.sy C hC)
    (by omega)) (fun c₂ hI₂ hA₂ h₂ => ?_) |>.mono (by unfold pairK; omega) fun _ h => h
  obtain ⟨n35, n36, f₂⟩ := h₂
  rw [show (81035 : ℕ) + 1 = 81036 from rfl, r35, r36] at n36
  have m37 : c₂.nreg 81037 = c₁.nreg 81037 :=
    by grind
  have m38 : c₂.nreg 81038 = c₁.nreg 81038 :=
    by grind
  -- normalise its end
  refine FRS.seq (K₁ := anK) (K₂ := pairK E Kp - 70 - anK - anK) (aNorm_fs hE hB hI₂ (s := 81037)
    (by omega)
    (by rw [show (81037 : ℕ) + 1 = 81038 from rfl, m37, m38, r37, r38]; exact hAi.ep)
    (by rw [m37, r37]; exact hAi.ee)
    (fun C hC => by
      rw [show (81037 : ℕ) + 1 = 81038 from rfl, m37, m38, r37, r38]; exact hAi.ey C hC)
    (by omega)) (fun c₃ hI₃ hA₃ h₃ => ?_) |>.mono (by unfold pairK; omega) fun _ h => h
  obtain ⟨o37, o38, f₃⟩ := h₃
  rw [show (81037 : ℕ) + 1 = 81038 from rfl, m37, m38, r37, r38] at o38
  have x35 : c₃.nreg 81035 = (arcOf E.N E.r i).s.edge := by
    grind
  have x36 : c₃.nreg 81036 = (E.M.normOf E.P.sheared (arcOf E.N E.r i).s).hgt := by
    rw [f₃ _ (by norm_num) (by norm_num) (by grind) (by norm_num) (by omega), n36]
  have x37 : c₃.nreg 81037 = (arcOf E.N E.r i).e.edge := by omega
  -- the cutter's arguments
  have ok4 : okB E.W c₃.nmem cutL c₃.nreg := by
    simp [cutL, okB, okI, FScr, FOut, bandOf, oracleBands, kernelBands, bCut]
  refine FRS.seq (K₁ := 7) (K₂ := pairK E Kp - 70 - anK - anK - 7) (FRS.block hB _ hI₃ ok4)
    (fun c₄ hI₄ hA₄ h₄ => ?_) |>.mono (by unfold pairK; omega) fun _ h => h
  have e₄ : ∀ q, c₄.nreg q = regB c₃.nmem cutL c₃.nreg q := fun q => by rw [h₄]
  have f₄ : agreesOn q c₄ c₃, q < 150000 := fun q hq => by
    rw [e₄, regB_other _ _ _ fun i hi => ?_]
    simp only [cutL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dstI] <;> omega
  have rd0 : rd c₄ bCut 0 = E.MD := by
    show c₄.nreg 150000 = _
    rw [e₄]; simp [cutL, regB, regI, upd]; rw [hI₃.hin _ (by grind), hE.i0]
  have rd1 : rd c₄ bCut 1 = (E.M.normOf E.P.sheared (arcOf E.N E.r i).s).edge := by
    show c₄.nreg 150001 = _
    rw_e₄
  have rd2 : rd c₄ bCut 2 = (E.M.normOf E.P.sheared (arcOf E.N E.r i).s).hgt := by
    show c₄.nreg 150002 = _
    rw_e₄
  have rd3 : rd c₄ bCut 3 = (E.M.normOf E.P.sheared (arcOf E.N E.r i).e).edge := by
    show c₄.nreg 150003 = _
    rw_e₄
  have rd4 : rd c₄ bCut 4 = (E.M.normOf E.P.sheared (arcOf E.N E.r i).e).hgt := by
    show c₄.nreg 150004 = _
    rw_e₄
  have rd9 : rd c₄ bCut 9 = E.γ := by
    show c₄.nreg 150009 = _
    rw [e₄]; simp [cutL, regB, regI, upd]; rw [hI₃.hin _ (by grind), hE.i3]
  have rd13 : rd c₄ bCut 13 = E.g := by
    show c₄.nreg 150013 = _
    rw [e₄]; simp [cutL, regB, regI, upd]; rw [hI₃.hin _ (by grind), hE.i4]
  have pu : (⟨rd c₄ bCut 1, rd c₄ bCut 2⟩ : WPos) =
      E.M.normOf E.P.sheared (arcOf E.N E.r i).s := by rw [rd1, rd2]
  have pv : (⟨rd c₄ bCut 3, rd c₄ bCut 4⟩ : WPos) =
      E.M.normOf E.P.sheared (arcOf E.N E.r i).e := by rw [rd3, rd4]
  have hEb := hE.rebase hI₄
  -- the cutter
  have hcall := FRS.callF (B := B) (P := E.P) (W := E.W) (c₀ := c₀) (c := c₄) hE.hcu
    (hE.hBc.trans (Finset.subset_union_right.trans hBT)) hI₄
    ⟨hE.hG, hE.hWh, by rw [rd13]; exact hEb.hX, by rw [rd9, rd13]; exact hEb.hcap,
      by rw [rd0]; exact hEb.hwf, E.M, by rw [rd0]; exact hEb.hMD, hE.hOk,
      by rw [pu]; exact (normOf_facts hAi.sp).1.1, by rw [pv]; exact (normOf_facts hAi.ep).1.1,
      by rw [rd1, ue]; exact hAi.se, by rw [rd3, ve]; exact hAi.ee,
      by grind [ArcOK.sI], by grind [ArcOK.eI],
      by grind [ArcOK.wt]⟩
    (by grind) fun h => hE.hB8 (hE.hBc h)
  refine FRS.seq (K₁ := E.G E.γ) (K₂ := 3 + ((Kp + 22) * E.G E.γ + 2))
    (hcall.mono (by grind) fun _ h => h) (fun c₅ hI₅ hA₅ h₅ => ?_) |>.mono
    (by unfold pairK; omega) fun _ h => h
  obtain ⟨hpost, -, -, f₅⟩ := h₅
  -- the piece loop's start
  have ok6 : okB E.W c₅.nmem plL c₅.nreg := by
    simp only [plL, okB, okI, FScr, FOut]; norm_num
  refine FRS.seq (K₁ := 3) (K₂ := (Kp + 22) * E.G E.γ + 2) (FRS.block hB _ hI₅ ok6)
    fun c₆ hI₆ hA₆ h₆ => ?_
  have e₆ : ∀ q, c₆.nreg q = regB c₅.nmem plL c₅.nreg q := fun q => by rw [h₆]
  have nm6 : c₆.nmem = c₅.nmem := by rw [h₆]
  have s76 : c₆.nreg 81076 = rd c₅ bCut 10 := by rw [e₆]; simp [plL, regB, regI, upd]; rfl
  have s78 : c₆.nreg 81078 = c₆.nmem (c₆.nreg 81076) := by
    rw [nm6, s76, e₆]; simp [plL, regB, regI, upd]; rfl
  have s79 : c₆.nreg 81079 = 0 := by rw [e₆]; simp [plL, regB, regI, upd]
  have a6 : c₆.nreg ALLOC = c₅.nreg ALLOC := by rw [e₆]; simp [plL, regB, regI, upd, ALLOC]
  have f₆ : keeps c₆ c₅ [81076, 81078, 81079] := fun q a b d => by
    rw [e₆]; simp [plL, regB, regI, upd, a, b, d]
  -- the frame so far
  have g6 : agreesOn q c₆ c, 80000 ≤ q → q < 83000 → ¬ PairW q := fun q a b hq => by
    have h8 : bandOf q = bRestore := by unfold bandOf bRestore; omega
    rw [f₆ q (fun h => hq (Or.inr (by omega)))
        (fun h => hq (Or.inr (by omega)))
        fun h => hq (Or.inl (Or.inr (by omega))),
      f₅ q (by rw [h8]; exact fun h => hE.hB8 (hE.hBc h)) (by unfold ALLOC; omega),
      f₄ q (by omega),
      f₃ q a (by omega) (by unfold KeyW; omega)
        (fun h => hq (Or.inr (by omega)))
        fun h => hq (Or.inr (by omega)),
      f₂ q a (by omega) (by unfold KeyW; omega)
        (fun h => hq (Or.inr (by omega)))
        fun h => hq (Or.inr (by omega)),
      f₁ q fun h => hq (Or.inr (Or.inl h))]
  have nP : ∀ q, 81007 ≤ q → q ≤ 81010 → ¬ PairW q := fun q a b => by
    unfold PairW RdW PW K1W DescW NodeW LeafW KeyW VertW; omega
  have hw₆ : FWin E c₆ := hw.congr' fun q a b => g6 q (by omega) (by omega) (nP q a b)
  -- through the cutter, from the reads
  have g16 : agreesOn q c₆ c₁, 81140 ≤ q → q ≤ 81141 := fun q a b => by
    have h8 : bandOf q = bRestore := by unfold bandOf bRestore; omega
    rw [f₆ q (by omega) (by omega) (by omega),
      f₅ q (by rw [h8]; exact fun h => hE.hB8 (hE.hBc h)) (by unfold ALLOC; omega),
      f₄ q (by omega), f₃ q (by omega) (by omega) (by unfold KeyW; omega) (by omega) (by omega),
      f₂ q (by omega) (by omega) (by unfold KeyW; omega) (by omega) (by omega)]
  have t40 : c₆.nreg 81140 = (arcOf E.N E.r j).s.edge := by rw [g16 _ le_rfl (by norm_num), r40]
  have t41 : c₆.nreg 81141 = (arcOf E.N E.r j).s.hgt := by rw [g16 _ (by norm_num) le_rfl, r41]
  -- the cutter's contract
  have hcp : CutPost E (E.M.normOf E.P.sheared (arcOf E.N E.r i).s)
      (E.M.normOf E.P.sheared (arcOf E.N E.r i).e) c₆.nmem (c₆.nreg ALLOC) (c₆.nreg 81076) := by
    have hp := hpost E.M (by rw [rd0]; exact hEb.hMD)
    rw [rd1, rd2, rd3, rd4, rd9] at hp
    rw [nm6, a6, s76]
    exact hp.2
  have hq₆ : c₆.nmem (c₆.nreg 81076) ≤ E.G E.γ := hcp.2.1
  -- the piece loop, rebased
  have hE₆ := hE.rebase hI₆
  have hloop := pieceLoop_fs hE₆ hB hBT ⟨hI₆.hw, by omega, le_rfl, by omega⟩ hw₆
    rfl s78 s79 (hPG c₆ hI₆ hcp) (by rw [t40, t41]; exact ⟨hAj.se, hAj.sp⟩) hnW
    (by
      have := Nat.mul_le_mul_left (Kp + 22) hq₆
      show c₆.nreg ALLOC + _ ≤ E.W
      omega)
  refine ((FRS.restrict hI₆ hloop hI₆.hA).mono (by
    have := Nat.mul_le_mul_left (Kp + 22) hq₆; omega) fun c₇ h₇ => ?_)
  obtain ⟨w₇, f₇, m₇, d₇⟩ := h₇
  have nPW : ∀ q, ¬ PairW q → ¬ PW q := fun q h h' => h (Or.inl h')
  refine ⟨w₇, fun q a b hq => (f₇ q a b (nPW q hq)).trans (g6 q (by omega) b hq),
    fun h => m₇ (by rw [g6 _ (by norm_num) (by norm_num) (nP _ le_rfl (by norm_num))]; omega),
    c₆, hI₆, hcp, t40, t41, d₇⟩
