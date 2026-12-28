module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.SweepEvLoopStartM

/-!
# The sweep (WP-D), stage 3: the start of the event loop (task L0, RAM part 1: the stops)

`stStep`: if the stop `sP` lies at the current key (offset comparison `callOff`), append the
labels of its auxiliary record if it is anchored (`addLab`), set the anchored flag `aF`, and
advance `sP`.  Run twice from `sP = 0` at the start key, it skips exactly the stops at the start
key (at most two, `stops_two`).

The state of the label list and of the pointer: `StI`.
-/

namespace Chazelle.Core.SweepEv

open Set Machine Machine.Stmt Programs SweepIo SweepRam Sweep

@[expose] public section

/-! ## Registers -/

variable {q n a b x g r : ℕ} {l : List ℕ}

def zE : ℕ := sw 2480
def zH : ℕ := sw 2481
def zO : ℕ := sw 2482
def aF : ℕ := sw 2484
def zX : ℕ := sw 2485
def zA : ℕ := sw 2486
def zN : ℕ := sw 2487
def zL : ℕ := sw 2488
def zM : ℕ := sw 2489
def zT : ℕ := sw 2490

/-! ## The code -/

/-- Load the position of stop `sP`. -/
def lsStLoad : List Instr :=
  [.addN zX sP sP, .addN zX zX zX, .addN zX zX sP, .addN zX zX sB, .loadN zE zX,
    .addN zX zX K1, .loadN zH zX]

/-- Load the auxiliary record of stop `sP`: anchored flag, count, two labels. -/
def stAux : List Instr :=
  [.addN zX sP sP, .addN zX zX zX, .addN zX zX sP, .addN zX zX aB, .loadN zA zX,
    .addN zX zX K1, .loadN zN zX, .addN zX zX K1, .loadN zL zX, .addN zX zX K1, .loadN zM zX]

/-- The labels of an anchored stop. -/
def stLabs : Stmt :=
  .ifLtN zA K1 .skip (.instr (.constN aF 1) ;;
    .ifLtN K0 zN (addLab kN kL zL) .skip ;; .ifLtN K1 zN (addLab kN kL zM) .skip)

/-- Take the stop `sP`. -/
def stTake : Stmt := block stAux ;; stLabs ;; .instr (.addN sP sP K1)

/-- **One stop step.** -/
def stStep : Stmt :=
  .ifLtN sP sC (block lsStLoad ;; callOff (sw 2) kE kH zE zH cGW zO ;;
    .ifLtN K0 zO .skip stTake) .skip

/-- The cost of a stop step. -/
def stStepK : ℕ := 12000

attribute [grind =] zE zH zO aF zX zA zN zL zM zT stStepK

/-! ## The blocks -/

variable {P : Polygon} {W : ℕ} {c₀ c : Config}

section
variable (m f : ℕ → ℕ)

theorem stLoad_val (hk1 : f K1 = 1) :
    regB m lsStLoad f zE = m (f sB + 5 * f sP) ∧ regB m lsStLoad f zH = m (f sB + 5 * f sP + 1) := by
  simp only [lsStLoad, regB, regI, upd, zX, zE, zH, sP, sB, K1, sw]
  grind

theorem stLoad_other (h1 : q ≠ zX) (h2 : q ≠ zE) (h3 : q ≠ zH) :
    regB m lsStLoad f q = f q :=
  regB_other m lsStLoad f fun i hi => by
    simp only [lsStLoad, List.mem_cons, List.not_mem_nil, or_false] at hi
    grind [dstI]

theorem stLoad_ok (hk1 : f K1 = 1) (hb : f sB + 5 * f sP + 1 ≤ W) :
    okB W m lsStLoad f := by
  simp only [lsStLoad, okB, okI, regI, upd, zX, zE, zH, sP, sB, K1, sw]
  grind

theorem stAux_val (hk1 : f K1 = 1) :
    regB m stAux f zA = m (f aB + 5 * f sP) ∧ regB m stAux f zN = m (f aB + 5 * f sP + 1) ∧
    regB m stAux f zL = m (f aB + 5 * f sP + 2) ∧ regB m stAux f zM = m (f aB + 5 * f sP + 3) := by
  simp only [stAux, regB, regI, upd, zX, zA, zN, zL, zM, sP, aB, K1, sw]
  grind

theorem stAux_other (h1 : q ≠ zX) (h2 : q ≠ zA) (h3 : q ≠ zN)
    (h4 : q ≠ zL) (h5 : q ≠ zM) : regB m stAux f q = f q :=
  regB_other m stAux f fun i hi => by
    simp only [stAux, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dstI] <;> intro h <;> subst h <;> simp_all

theorem stAux_ok (hk1 : f K1 = 1) (hb : f aB + 5 * f sP + 3 ≤ W) :
    okB W m stAux f := by
  simp only [stAux, okB, okI, regI, upd, zX, zA, zN, zL, zM, sP, aB, K1, sw]
  grind

end

/-! ## Label lists -/

/-- The labels appended for an anchored stop with `n` labels `a`, `b`. -/
def labAdd (l : List ℕ) (n a b : ℕ) : List ℕ :=
  if 1 < n then addL (if 0 < n then addL l a else l) b else (if 0 < n then addL l a else l)

/-- The labels of an auxiliary record (if anchored). -/
def axLabs (x : ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  if x.1 = 1 then (if 0 < x.2.1 then [x.2.2.1] else []) ++ (if 1 < x.2.1 then [x.2.2.2.1] else [])
  else []

theorem st_addL_len (l : List ℕ) (v : ℕ) : (addL l v).length ≤ l.length + 1 := by
  grind [addL]

theorem labAdd_len (l : List ℕ) (n a b : ℕ) : (labAdd l n a b).length ≤ l.length + 2 := by
  grind [labAdd, st_addL_len]

theorem labAdd_old (h : x ∈ l) : x ∈ labAdd l n a b := by
  grind [labAdd, addL]

theorem labAdd_mem (h : x ∈ labAdd l n a b) :
    x ∈ l ∨ (0 < n ∧ x = a) ∨ (1 < n ∧ x = b) := by
  unfold labAdd at h
  grind [addL]

theorem labAdd_new (hl : l.length ≤ 2)
    (h : (0 < n ∧ x = a) ∨ (1 < n ∧ x = b)) : x ∈ labAdd l n a b := by
  grind [labAdd, addL]

theorem lblR_facts : IScr kN ∧ (∀ i, i < 4 → IScr (kL + i)) ∧ (∀ i, i < 4 → kN ≠ kL + i) ∧
    (∀ k, k = K1 ∨ k = K2 ∨ k = K3 ∨ k = K4 → ¬ LblR kN kL k) :=
  by grind

section
variable (hI : IInv W c₀ c) (hK : Consts c₀) (hN : c.nreg kN ≤ 4)
include hI hK hN

/-- A conditional label: append the value of `r` if `g < zN`. -/
theorem condLab_irs
    (hrN : r ≠ kN) (hrL : ∀ i, i < 4 → r ≠ kL + i) (hW : 4 ≤ W) :
    IRS P W c₀ (.ifLtN g zN (addLab kN kL r) .skip) c 32 (fun c' => c'.nreg kN ≤ 4 ∧
      c'.lblOf kN kL = (if c.nreg g < c.nreg zN then addL (c.lblOf kN kL) (c.nreg r)
        else c.lblOf kN kL) ∧
      (agreesOn q c' c, ¬ LblR kN kL q) ∧ c'.nmem = c.nmem) := by
  obtain ⟨hsN, hsL, hNL, hKN⟩ := lblR_facts
  refine_ite
  · refine (addLab_irs hI (hK.fix hI) hsN hsL hNL hrN hrL hKN hN hW).mono le_rfl ?_
    grind
  · exact auto IRS.skip

set_option maxRecDepth 20000 in
/-- **The labels of the loaded auxiliary record.** -/
theorem stLabs_irs
    (hA1 : c.nreg zA ≤ 1) (hW : 4 ≤ W) :
    IRS P W c₀ stLabs c 70 (fun c' => c'.nreg kN ≤ 4 ∧
      c'.lblOf kN kL = (if c.nreg zA = 1 then
        labAdd (c.lblOf kN kL) (c.nreg zN) (c.nreg zL) (c.nreg zM) else c.lblOf kN kL) ∧
      c'.nreg aF = (if c.nreg zA = 1 then 1 else c.nreg aF) ∧
      (agreesOn q c' c, ¬ LblR kN kL q → q ≠ aF) ∧ c'.nmem = c.nmem) := by
  have k1 := (hK.fix hI).2.1
  unfold stLabs
  by_cases hz : c.nreg zA < c.nreg K1
  · refine (IRS.ifT hz (IRS.skip (K := 68) hI ⟨hN, ?_, ?_, fun _ _ _ => rfl, rfl⟩)).mono
      (by omega) fun _ h => h
    all_goals grind
  · refine (IRS.ifF hz ?_).mono le_rfl fun _ h => h
    simp only [show c.nreg zA = 1 by omega, ite_true]
    -- set the flag
    refine IRS.seq (K₂ := 67) (IRS.instr1 hI
      ⟨by grind, by omega⟩) ?_
    rintro c₁ hI₁ - - hc₁
    have f1 : keeps c₁ c [aF] := fun q hq => by
      rw [hc₁]; simp [regI, upd_other _ _ _ hq]
    have v1 : c₁.nreg aF = 1 := by rw [hc₁]; simp [regI]
    have_m1
    have hlbl1 : c₁.lblOf kN kL = c.lblOf kN kL := by
      unfold Config.lblOf
      rw [auto f1]
      refine List.map_congr_left fun i hi => f1 _ ?_
      grind
    have k0₁ := (hK.fix hI₁).1
    -- the first label
    refine IRS.seq (K₂ := 32 + 3) (condLab_irs hI₁ hK
      (by rwa [auto f1]) (by unfold zL kN sw; omega)
      (fun i hi => by unfold zL kL sw; omega) hW) ?_ |>.mono (by omega) fun _ h => h
    rintro c₂ hI₂ - - ⟨n2, l2⟩
    refine (condLab_irs hI₂ hK n2 (by grind)
      (by grind) hW).mono (by omega) ?_
    grind [labAdd]

end

/-! ## The state of the stop steps -/

/-- The default record. -/
def d5 : ℕ × ℕ × ℕ × ℕ × ℕ := (0, 0, 0, 0, 0)

/-- **The state of the stop steps**: the stops before `sP` lie at the start key, the label list
holds the labels of the anchored ones (at most two per stop), `aF` says whether one is anchored. -/
def StI (P : Polygon) (J : Merge.Junction) (N₂ : NF) (rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (c : Config) : Prop :=
  c.nreg kN ≤ 4 ∧ c.nreg sP ≤ 2 ∧ c.nreg sP ≤ rs.length ∧
    (∀ i hi, i < c.nreg sP → P.soff J rs[i] = Lst J) ∧
    (c.lblOf kN kL).length ≤ 2 * c.nreg sP ∧
    (∀ i, i < c.nreg sP → ∀ v ∈ axLabs (ax.getD i d5), v ∈ c.lblOf kN kL) ∧
    (∀ v ∈ c.lblOf kN kL, v < N₂.nRegions) ∧
    c.nreg aF ≤ 1 ∧ (c.nreg aF = 1 ↔ ∃ i, i < c.nreg sP ∧ (ax.getD i d5).1 = 1)

/-- The registers written by a stop step. -/
def WS (q : ℕ) : Prop :=
  q = zX ∨ q = zE ∨ q = zH ∨ q = zO ∨ q = zO + 1 ∨ q = zA ∨ q = zN ∨ q = zL ∨ q = zM ∨
    LblR kN kL q ∨ q = aF ∨ q = sP

attribute [grind =] WS

theorem ws_stR (h : WS q) : StR q := by
  unfold WS LblR at h
  unfold StR
  simp only [zX, zE, zH, zO, zA, zN, zL, zM, aF, sP, kE, kH, kN, kL, gN, gR, dF, lC, sw] at h ⊢
  omega

theorem lblOf_congrK {c c' : Config} (h : agreesOn q c' c, LblR kN kL q) :
    c'.lblOf kN kL = c.lblOf kN kL := by
  unfold Config.lblOf
  rw [h kN (Or.inl rfl)]
  refine List.map_congr_left fun i hi => h _ (Or.inr ?_)
  grind

theorem stI_congr {P : Polygon} {J : Merge.Junction} {N₂ : NF} {rs ax : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {c c' : Config} (h : StI P J N₂ rs ax c)
    (hr : agreesOn q c' c, (LblR kN kL q ∨ q = aF ∨ q = sP)) : StI P J N₂ rs ax c' := by
  grind [StI, Config.lblOf]
