module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFLeaf
public import Chazelle.Core.RestoreNodeDec

/-!
# WP-E, the search on the RAM (`FindOK`), part 22: the descent of a stretch

From the root of the piece's normal form, run nodes while the code `x` (`81150`) is even, then
run the leaf of the region `x / 2`.  A step counter (`81142`) bounds the number of nodes by the
depth of the decomposition; the continue bit (`81151`) is `1 - x mod 2`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs NFLoc

variable {n x y g g' L Dα Bα dd : ℕ} {B : Finset ℕ} {N Nα : NF} {Cα : Chain} {Hα : Host}

/-- Load the root code. -/
def rootL : List Instr :=
  [.addN 81150 81134 81016, .addN 81150 81150 81013, .loadN 81150 81150, .constN 81142 0]

/-- The parity of the code: `81121 = x / 2`, `81151 = 1 - x mod 2`. -/
def parS : Stmt :=
  Stmt.block [.copyN 81120 81150] ;; halfS ;; Stmt.block [.subN 81151 81012 81122]

/-- The cost bound of `parS`. -/
def paK (E : FEnv) (x : ℕ) : ℕ := halfK E.P.n x + 2

variable {E : FEnv} {c₀ c : Config}

section
variable (h : x ≤ y)
include h

theorem halfK_mono : halfK n x ≤ halfK n y := by
  unfold halfK
  have := Nat.div_le_div_right (c := 2 * (n / 2)) h
  omega

theorem ndK_mono : ndK E x ≤ ndK E y := by
  unfold ndK clK
  have := halfK_mono (n := E.P.n) h
  omega

end

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
include hE hB hI

theorem rootLoad_fs
    (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N) :
    FRS B E.P E.W c₀ (Stmt.block rootL) c 4 (fun c' =>
      c'.nreg 81150 = N.root ∧ c'.nreg 81142 = 0 ∧
      keeps c' c [81150, 81142]) := by
  have_hN
  have hB11 :=
    robust_addr fun m' hm' => (hN m' hm').2.2.2.2.1
  have_hA0
  have_k7
  refine (FRS.block hB _ hI (by simp only [rootL, okB, okI, regI, upd, FScr, FOut, k7, k2]; grind)).mono (by simp [rootL]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem rootL c.nreg q := fun q => by rw [h']
  refine ⟨?_, ?_, fun q h1 h2 => ?_⟩
  · rw [e']; simp [rootL, regB, regI, upd, k7, k2]; exact hN'.nfAt.2.2.2.1
  · rw [e']; simp [rootL, regB, regI, upd]
  · rw [e']; simp [rootL, regB, regI, upd, h1, h2]

theorem parS_fs
    (hroom : c.nreg ALLOC + paK E (c.nreg 81150) ≤ E.W) :
    FRS B E.P E.W c₀ parS c (paK E (c.nreg 81150)) (fun c' =>
      c'.nreg 81121 = c.nreg 81150 / 2 ∧ c'.nreg 81151 = 1 - c.nreg 81150 % 2 ∧
      agreesOn q c' c, ¬ (81120 ≤ q ∧ q ≤ 81124) → q ≠ 81151) := by
  refine FRS.seq (K₂ := halfK E.P.n (c.nreg 81150) + 1) (FRS.block hB _ hI (by
      simp only [okB, okI, FScr, FOut]; norm_num))
    (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono (by grind [paK]) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.copyN 81120 81150] c.nreg q := fun q => by rw [h₁]
  have f₁ : keeps c₁ c [81120] := fun q h => by
    rw_e₁_2
  refine FRS.seq (halfS_fs hE hB hI₁ (by rw [e₁]; simp [regB, regI, upd]) (by rw [show c₁.nreg ALLOC = c.nreg ALLOC by grind]; unfold paK at hroom; omega))
    fun c₂ hI₂ hA₂ ⟨h21, h22, f₂⟩ => ?_
  refine (FRS.block hB _ hI₂ (by
      simp only [okB, okI, FScr, FOut]; norm_num)).mono (by simp) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c₂.nmem [.subN 81151 81012 81122] c₂.nreg q := fun q => by
    rw [h']
  refine ⟨?_, ?_, fun q h1 h2 => ?_⟩
  · rw [e']; simp [regB, regI, upd]; omega
  · rw [e']; simp [regB, regI, upd, show c₂.nreg 81012 = 1 by rw [auto hI₂.hin, hE.k1], h22]
  · rw [e']; simp [regB, regI, upd, h2]
    rwd [f₂, f₁]

end

/-- A valid decomposition code. -/
def VCode (N : NF) (x : ℕ) : Prop :=
  (x % 2 = 0 ∧ x / 2 < N.nChords) ∨ (x % 2 = 1 ∧ x / 2 < N.nRegions)

theorem VCode.le (h : VCode N x) : x ≤ 2 * (N.nChords + N.nRegions) + 1 := by
  grind [VCode]

/-- The registers the descent writes. -/
def DescW (q : ℕ) : Prop := NodeW q ∨ LeafW q ∨ q = 81151 ∨ q = 81142

attribute [grind =] DescW

/-- The completeness clause of the descent at the code `x` (from the descent's start `c`). -/
def DComp (E : FEnv) (c₀ c : Config) (Cα : Chain) (Nα : NF) (g g' L : ℕ) (f x : ℕ) : Prop :=
  ∀ reg ai bi aj bj dX regα T,
    DescGood E c₀ Cα Nα g g' L reg ai bi aj bj dX regα T →
    aj = E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ →
    (0 < c.nreg 81141 ∨ c₀.nreg 81021 ≤ c.nreg 81140) → f = 1 ∨ Nα.Below x T

/-- **The invariant of the descent loop** (from the descent's start `c`). -/
def DInv (E : FEnv) (c₀ c : Config) (Cα : Chain) (Nα : NF) (g g' L : ℕ) (d : Config) : Prop :=
  FWin E d ∧ (agreesOn q d c, 81011 ≤ q → q < 83000 → ¬ DescW q) ∧
  (c.nreg 81007 = 1 → d.nreg 81007 = 1) ∧ VCode Nα (d.nreg 81150) ∧
  d.nreg 81151 = 1 - d.nreg 81150 % 2 ∧ d.nreg 81121 = d.nreg 81150 / 2 ∧
  Nα.parentCode^[d.nreg 81142] (d.nreg 81150) = Nα.root ∧
  (∀ t, t < d.nreg 81142 → Nα.parentCode^[t] (d.nreg 81150) ≠ Nα.root) ∧
  DComp E c₀ c Cα Nα g g' L (d.nreg 81007) (d.nreg 81150)

/-- The body of the descent loop. -/
def descBody (sT : Stmt) : Stmt :=
  nodeS sT ;; parS ;; Stmt.block [.addN 81142 81142 81012]

/-- The largest code of a normal form. -/
def maxCode (N : NF) : ℕ := 2 * (N.nChords + N.nRegions) + 1

/-- The cost of a descent step. -/
def dbK (E : FEnv) (N : NF) : ℕ := ndK E (maxCode N) + paK E (maxCode N) + 1

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hBT : restoreBands ∪ E.Bo ⊆ B)
include hE hB hBT

theorem desc_body
    {cs : Config}
    (hP : PCtx E c₀ Cα Hα Nα g g' L Dα Bα) (hR : SRegs cs g g' L Dα Bα)
    (hDd : IsDecomp Nα dd)
    (hJ : cs.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨cs.nreg 81140, cs.nreg 81141⟩)
    (hdW : dd + 1 ≤ E.W)
    (hI : FInv E.W c₀ c) (hL : DInv E c₀ cs Cα Nα g g' L c) (hg : c.nreg 81011 < c.nreg 81151)
    (hroom : c.nreg ALLOC + dbK E Nα ≤ E.W) :
    FRS B E.P E.W c₀ (descBody E.sT) c (dbK E Nα) (fun c' => DInv E c₀ cs Cα Nα g g' L c' ∧
      dd + 1 - c'.nreg 81142 < dd + 1 - c.nreg 81142) := by
  obtain ⟨hw, fr, mo, hv, h51, h21, hpath, hnot, hcomp⟩ := hL
  have hk : c.nreg 81150 / 2 < Nα.nChords := by rcases hv with h | h <;> omega
  have hx : c.nreg 81150 = 2 * (c.nreg 81150 / 2) := by omega
  -- the depth bound
  have hdep : c.nreg 81142 ≤ dd := by
    obtain ⟨j⟩ := hDd.2.2.2.2.2.2.1 (c.nreg 81150) fun _ => hk
    grind
  have rg : agreesOn q c cs, (81130 ≤ q ∧ q ≤ 81141) := fun q h =>
    auto fr q _ _ fun h' => by
      rcases h' with h' | h' | h' | h'
      · unfold NodeW KeyW VertW at h'; omega
      · unfold LeafW KeyW VertW at h'; omega
      all_goals omega
  obtain ⟨r30⟩ := hR
  have hRc : SRegs c g g' L Dα Bα := ⟨by grind, by grind,
    by grind, by grind, by grind,
    by grind⟩
  have hx' : 2 * (c.nreg 81150 / 2) ≤ maxCode Nα := by unfold maxCode; omega
  refine FRS.seq (K₂ := paK E (maxCode Nα) + 1)
    (auto node_fs hE hB hBT hI hw hP hRc _ hx hk (by
      have := ndK_mono (E := E) hx'; unfold dbK at hroom; omega))
    (fun c₂ hI₂ hA₂ ⟨w₂, f₂, m₂, lh₂, raw₂⟩ => ?_) |>.mono
    (by unfold dbK; have := ndK_mono (E := E) hx'; omega) fun _ h => h
  -- the child
  set k := c.nreg 81150 / 2 with hkdef
  have hchild : VCode Nα (c₂.nreg 81150) ∧ c₂.nreg 81150 ≠ Nα.root ∧
      Nα.parentCode (c₂.nreg 81150) = 2 * k := by
    have h9 := hDd.2.2.2.2.2.2.2.2.1 k hk (c₂.nreg 81150) lh₂
    refine ⟨h9.2, h9.1, ?_⟩
    rcases lh₂ with h | h <;> rw [h]
    · exact (hDd.2.2.1 k hk).1
    · exact (hDd.2.2.1 k hk).2
  obtain ⟨hv₂, hnr₂, hpar₂⟩ := hchild
  have hx₂ : c₂.nreg 81150 ≤ maxCode Nα := hv₂.le
  have hnd := ndK_mono (E := E) hx'
  have hpk : paK E (c₂.nreg 81150) ≤ paK E (maxCode Nα) := by
    have := halfK_mono (n := E.P.n) hx₂; unfold paK; omega
  refine FRS.seq (K₂ := 1) (parS_fs hE hB hI₂ (by unfold dbK at hroom; omega))
    (fun c₃ hI₃ hA₃ ⟨p21, p51, f₃⟩ => ?_) |>.mono
    (by omega) fun _ h => h
  have k1 : c₃.nreg 81012 = 1 := by rw [auto hI₃.hin, hE.k1]
  refine (FRS.block hB _ hI₃ (by
      grind [okI, okB])).mono (by simp) fun c₄ h₄ => ?_
  have e₄ : ∀ q, c₄.nreg q = regB c₃.nmem [.addN 81142 81142 81012] c₃.nreg q := fun q => by
    rw [h₄]
  have f₄ : keeps c₄ c₃ [81142] := fun q h => by
    rw [e₄]; simp [regB, regI, upd, h]
  have v42 : c₄.nreg 81142 = c.nreg 81142 + 1 := by rw [e₄]; simp [regB, regI, upd, k1, show c₃.nreg 81142 = c.nreg 81142 by
                                                                 grind]
  have z50 : c₄.nreg 81150 = c₂.nreg 81150 := by
    grind
  refine ⟨⟨w₂.congr' fun q a b => by rwd [f₄, f₃],
    fun q a b hq => ?_, by grind, by grind,
    by grind, by grind,
    by rw [v42, z50, Function.iterate_succ_apply, hpar₂, ← hx]; omega, fun t ht => ?_,
    fun reg ai bi aj bj dX regα T hD hJ' hJr' => ?_⟩, by omega⟩
  · grind
  · rw [v42] at ht
    rw [z50]
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · exact hnr₂
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [Function.iterate_succ_apply, hpar₂, ← hx]
      grind
  · rw [show c₄.nreg 81007 = c₂.nreg 81007 by
        grind, z50]
    rcases auto hcomp reg ai bi aj bj dX regα T with h | hb
    · grind
    · by_cases hf₂ : c₂.nreg 81007 = 1
      · omega
      · right
        have h0 : c₂.nreg 81007 = 0 := by have := w₂.1; omega
        rw [hx] at hb
        exact auto node_dec

/-- **The descent of a stretch.** -/
def descS (sT : Stmt) : Stmt :=
  Stmt.block rootL ;; parS ;; .whileLtN 81011 81151 (descBody sT) ;; leafS sT

/-- A bound on the leaf steps of every region. -/
noncomputable def lmuB (Cα : Chain) (Q : Polygon) (N : NF) : ℕ :=
  (Finset.range N.nRegions).sup (fun r => lmu Cα Q N r (2 * Cα.m + 7))

/-- The cost bound of the descent. -/
noncomputable def descK (E : FEnv) (Cα : Chain) (N : NF) (dd : ℕ) : ℕ :=
  4 + (paK E (maxCode N) + (((dbK E N + 2) * (dd + 1) + 2) +
    (15 + ((lbK E + 2) * lmuB Cα E.P.sheared N + 2))))

theorem desc_fs
    (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hP : PCtx E c₀ Cα Hα Nα g g' L Dα Bα) (hR : SRegs c g g' L Dα Bα)
    (hDd : IsDecomp Nα dd) (hdW : dd + 1 ≤ E.W)
    (hJ : c.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hnW : 2 * E.M.W.n ≤ E.W) (h2α : 2 * (2 * Cα.m + 7) ≤ E.W)
    (hWa : ∀ r, r < Nα.nRegions → 2 * (2 * Cα.m + 7) + (Nα.region r).arcs.length ≤ E.W)
    (hroom : c.nreg ALLOC + descK E Cα Nα dd ≤ E.W) :
    FRS B E.P E.W c₀ (descS E.sT) c (descK E Cα Nα dd) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ DescW q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      ∀ reg ai bi aj bj dX regα T,
        DescGood E c₀ Cα Nα g g' L reg ai bi aj bj dX regα T →
        aj = E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ →
        (0 < c.nreg 81141 ∨ c₀.nreg 81021 ≤ c.nreg 81140) → c'.nreg 81007 = 1) := by
  have hR' := hR
  obtain_r30
  have hv0 : VCode Nα Nα.root := hDd.2.2.2.2.2.2.2.2.2
  -- the root
  refine FRS.seq (K₂ := descK E Cα Nα dd - 4)
    (rootLoad_fs hE hB hI (N := Nα) (by rw [r34]; exact hP.hNW))
    (fun c₁ hI₁ hA₁ ⟨v50, v42, f₁⟩ => ?_) |>.mono (by unfold descK; omega) fun _ h => h
  have hpk : paK E (c₁.nreg 81150) ≤ paK E (maxCode Nα) := by
    have := halfK_mono (n := E.P.n) (v50 ▸ hv0.le : c₁.nreg 81150 ≤ maxCode Nα); unfold paK; omega
  refine FRS.seq
    (K₂ := ((dbK E Nα + 2) * (dd + 1) + 2) + (15 + ((lbK E + 2) * lmuB Cα E.P.sheared Nα + 2)))
    (parS_fs hE hB hI₁ (by unfold descK at hroom; omega))
    (fun c₂ hI₂ hA₂ ⟨p21, p51, f₂⟩ => ?_) |>.mono (by unfold descK; omega) fun _ h => h
  have y50 : c₂.nreg 81150 = Nα.root := by
    grind
  have y42 : c₂.nreg 81142 = 0 := by
    grind
  have nDW : ∀ q, (q = 81011 ∨ (81130 ≤ q ∧ q ≤ 81141) ∨ q = 81007) → ¬ DescW q := fun q hq h => by
    rcases_h_3
    · unfold NodeW KeyW VertW at h; omega
    · unfold LeafW KeyW VertW at h; omega
    all_goals omega
  refine FRS.seq
    ((FRS.while (DInv E c₀ c Cα Nα g g' L)
      (fun d => dd + 1 - d.nreg 81142) (dbK E Nα) (fun d hd hgd => ?_)
      (fun d hId hd hgd hroomd => auto desc_body)
      hI₂ (by
      refine ⟨hw.congr' fun q a b => by
          rwd [f₂, f₁], by grind, by grind,
        by grind, by omega,
        by omega, by rw [y42, y50]; rfl, by omega,
        fun reg ai bi aj bj dX regα T hD _ _ => Or.inr (by rw [y50]; exact below_root hDd hD.hT)⟩) (by rw [y42, Nat.sub_zero]; unfold descK at hroom; omega)).mono
      (by rw [y42, Nat.sub_zero]) fun _ h => h)
    (fun c₃ hI₃ hA₃ ⟨hL₃, hex⟩ => ?_) |>.mono le_rfl fun _ h => h
  · obtain ⟨-, frd, -, hvd, h51d, -, -, hnotd, -⟩ := hd
    rw [auto frd, k0_of hE hI, h51d] at hgd
    obtain ⟨j⟩ := hDd.2.2.2.2.2.2.1 (d.nreg 81150) fun _ => (by rcases hvd with h | h <;> omega)
    grind
  obtain ⟨hw₃, fr₃, mo₃, hv₃, h51₃, h21₃, -, -, hcomp₃⟩ := hL₃
  rw [auto fr₃, k0_of hE hI, h51₃] at hex
  have hrn : c₃.nreg 81150 / 2 < Nα.nRegions := by rcases hv₃ with h | h <;> omega
  have rg₃ : agreesOn q c₃ c, (81130 ≤ q ∧ q ≤ 81141) := by grind
  have hlm : lmu Cα E.P.sheared Nα (c₃.nreg 81150 / 2) (2 * Cα.m + 7) ≤ lmuB Cα E.P.sheared Nα :=
    Finset.le_sup (f := fun r => lmu Cα E.P.sheared Nα r (2 * Cα.m + 7)) (Finset.mem_range.2 hrn)
  have hlm' := Nat.mul_le_mul_left (lbK E + 2) hlm
  refine (leaf_fs hE hB hBT hI₃ hw₃ hP ⟨by grind, by grind,
      by grind, by grind, by grind,
      by grind⟩ h21₃ hrn hnW h2α (hWa _ hrn)
    (by unfold descK at hroom; omega)).mono (by omega)
    fun c' ⟨w', f', m', gl⟩ => ⟨w', by grind, by omega, ?_⟩
  intro_reg
  rcases auto hcomp₃ reg ai bi aj bj dX regα T with h | hb
  · omega
  rw [show c₃.nreg 81150 = 2 * (c₃.nreg 81150 / 2) + 1 by grind] at hb
  have_hsimp_2
  have hXn : g' + dX < Cα.model.W.n := by
    rw [Stretch.nα Cα]; have := hD.hXL; have := hP.hS.hgL; omega
  obtain ⟨t, ht, hjt, hcl⟩ := arc_of_target (auto Or.inl) hP.hNα hD hXn
  rw [← leaf_target hDd hrn hD.hT hb] at ht hjt hcl
  refine gl t ht (g' + dX) ⟨by have := hD.hX0; omega, by have := hD.hXL; omega, reg, hD.hregs,
    hD.hch, ?_, ?_⟩ ?_
  · rw [show g' + dX - g' = dX by omega]
    intro C hC
    exact hD.hinB C hC (hP.hS.memM hD.hXL le_rfl one_pos)
  · rw [show g' + dX - g' = dX by omega]; exact hD.hgX
  · intro w hw
    unfold lj at hw ⊢
    obtain ⟨-, -, -, regβ, -, -, -, -, -, -, hpp⟩ := hP.hNα
    obtain ⟨hs, he⟩ := hpp _ hjt
    obtain ⟨ese, eee⟩ := arc_edges hP.hNα hjt
    rw [Stretch.nα Cα] at ese eee hXn
    exact arc_int ese eee (by unfold Model.key; linarith [hs.1]) (by unfold Model.key; linarith [hs.2.1])
      (by unfold Model.key; linarith [he.1]) (by unfold Model.key; linarith [he.2.1]) hw hXn hcl
