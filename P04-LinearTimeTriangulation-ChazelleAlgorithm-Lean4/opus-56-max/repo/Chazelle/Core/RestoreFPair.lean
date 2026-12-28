module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFKind1
public import Chazelle.Core.RestoreFRebase
public import Chazelle.Core.RestoreTNorm

/-!
# WP-E, the search on the RAM (`FindOK`), part 25: an ordered pair of arcs

* `aNorm s`: normalise the walk position in `s`, `s + 1` (height code `0` iff parameter `0`), as
  the cutter's precondition asks (`ShootCut.box_param_pos'` at the box edges of a chain model).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim

variable {B : Finset ℕ} {s g g' L f f' i Kp q : ℕ} {cT cT' : Config} {Cα : Chain} {N : NF}

/-- **Normalising a walk position** in `s`, `s + 1`. -/
def aNorm (s : ℕ) : Stmt :=
  .ifLtN 81011 (s + 1) (.ifLtN s 81021 .skip
    (Stmt.block [.copyN 81044 s, .constN 81045 0] ;; cmpM 81046 81044 81045 s (s + 1) ;;
      .ifLtN 81011 81046 .skip (Stmt.block [.constN (s + 1) 0]))) .skip

/-- The cost bound of `aNorm`. -/
def anK : ℕ := 11040

attribute [grind =] anK

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
include hE hB hI

theorem aNorm_fs
    (hs : 81030 ≤ s ∧ s + 1 ≤ 81043)
    (hp : E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg s, c.nreg (s + 1)⟩) (hen : c.nreg s < E.M.W.n)
    (hy : ∀ C : Chain, E.M = C.model →
      |(E.M.pos E.P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩).2| < C.radius)
    (hroom : c.nreg ALLOC + anK ≤ E.W) :
    FRS B E.P E.W c₀ (aNorm s) c anK (fun c' =>
      c'.nreg s = c.nreg s ∧
      c'.nreg (s + 1) = (E.M.normOf E.P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩).hgt ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ s + 1 → ¬ (81044 ≤ q ∧ q ≤ 81047)) := by
  have k0 := k0_of hE hI
  unfold Core.Model.normOf
  -- height code 0: nothing to do
  by_cases a1 : c.nreg 81011 < c.nreg (s + 1)
  swap
  · refine (FRS.ifF a1 (FRS.skip (K := 0) hI ⟨rfl, ?_, fun _ _ _ _ _ _ => rfl⟩)).mono
      (by grind) fun _ h => h
    split_ifs <;> simp [show c.nreg (s + 1) = 0 by omega]
  refine (FRS.ifT a1 ?_).mono (K := anK - 2) (by omega) fun _ h => h
  by_cases a2 : c.nreg s < c.nreg 81021
  · refine (FRS.ifT a2 (FRS.skip (K := 0) hI ⟨rfl, ?_, by omega⟩)).mono
      (by omega) fun _ h => h
    have hv : c.nreg 81021 = c₀.nreg 81021 := auto hI.hin
    have hpos : 0 < E.M.param E.P.sheared ⟨c.nreg s, c.nreg (s + 1)⟩ := by
      by_cases hch : ∃ C : Chain, E.M = C.model
      · obtain ⟨C, hC⟩ := hch
        have hn7 : E.M.W.n = 2 * C.m + 7 := by rw [hC]; exact chainModel_n C
        have h6 := (auto hE.hvc 6 _ fun C' hC' => by
          rw [hC', pos_eq_sidePt]
          show (C'.sideWalk C'.sideBeta).sidePt 6 0 ∈ C'.set
          rw [Chazelle.Chain.sidePt_zero, C'.sideWalk_vtx_six]
          exact C'.top_mem_set).1
        have hp0 := hp.1
        have hy' := hy C hC
        rw [hC] at hp0 hy' ⊢
        exact auto ShootCut.box_param_pos' C E.P.sheared
      · have := (auto hE.hvc (c.nreg s)).1
        omega
    grind
  refine (FRS.ifF a2 ?_).mono (K := anK - 4) (by grind) fun _ h => h
  have hv : c.nreg 81021 = c₀.nreg 81021 := auto hI.hin
  refine FRS.seq (K₂ := 11025) (FRS.block hB _ hI (by
      simp only [okB, okI, FScr, FOut]; norm_num)) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.copyN 81044 s, .constN 81045 0] c.nreg q :=
    fun q => by rw [h₁]
  have v44 : c₁.nreg 81044 = c.nreg s := by
    rw [e₁]; simp [regB, regI, upd]
  have v45 : c₁.nreg 81045 = 0 := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : keeps c₁ c [81044, 81045] := fun q a b => by
    rw_e₁_4
  have w0 : c₁.nreg s = c.nreg s := auto f₁
  have w1 : c₁.nreg (s + 1) = c.nreg (s + 1) := auto f₁
  have_hA₁_3
  refine FRS.seq (K₂ := 3) (auto cmpM_fs hE hB hI₁ _ _
    _ _ _ _
    _ _ _ (by
      rw [v44, v45]
      refine ⟨hen, ⟨le_of_eq rfl, by grind [Model.param], Nat.zero_le _⟩, fun C hC _ => ?_⟩
      have := hE.vlo6 C hC; grind) (by
      grind [Core.Model.PosG]))
    fun c₂ hI₂ hA₂ ⟨b46, _, f₂⟩ => ?_
  rw [v44, v45, w0, w1, key_vtx_lt_iff] at b46
  have k0₂ := k0_of hE hI₂
  have g₂ : agreesOn q c₂ c, 80000 ≤ q → q < 90000 → ¬ KeyW q → ¬ (81044 ≤ q ∧ q ≤ 81047) := fun q a b h1 h2 => by
    rwd [f₂, f₁]
  have y0 : c₂.nreg s = c.nreg s := by grind
  by_cases a3 : c₂.nreg 81011 < c₂.nreg 81046
  · refine (FRS.ifT a3 (FRS.skip (K := 0) hI₂ ⟨y0, ?_, fun q a b h1 h2 h3 => auto g₂ q⟩)).mono
      (by omega) fun _ h => h
    rw [ite_eq_right (ne_of_gt (by
        exact b46.2.1 (by have := b46.1; omega))), show c₂.nreg (s + 1) = c.nreg (s + 1) by grind]
  · refine (FRS.ifF a3 (FRS.block hB _ hI₂ (by
        simp only [okB, okI, FScr, FOut]; grind))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₂.nmem [.constN (s + 1) 0] c₂.nreg q := fun q => by rw [h']
    refine ⟨by rw [e']; simp [regB, regI, upd]; omega, by rw [e', ite_eq_left (by
                                                              have h46 : c₂.nreg 81046 ≠ 1 := by omega
                                                              exact le_antisymm (not_lt.1 fun h => h46 (b46.2.2 h)) hp.1)]; simp [regB, regI, upd],
      fun q a b h1 h2 h3 => by rw [e']; simp [regB, regI, upd, h2]; grind⟩

/-! ## The piece loop -/

/-- The reads of piece `i` (`81079`) of the list at `L` (`81076`): its record address `81080`,
kind `81077`, start edge `81070`. -/
def pbL : List Instr :=
  [.addN 81080 81076 81012, .addN 81080 81080 81079, .addN 81080 81080 81079,
    .addN 81080 81080 81079, .addN 81080 81080 81079, .addN 81080 81080 81079,
    .addN 81080 81080 81079, .addN 81080 81080 81079, .addN 81073 81080 81014,
    .addN 81073 81073 81012, .loadN 81077 81073, .loadN 81070 81080]

/-- **One piece.** -/
def pieceBody (sT : Stmt) : Stmt :=
  Stmt.block pbL ;; .ifLtN 81011 81077 (ifEq 81077 81012 (k1S sT)) (kind0 sT) ;;
    Stmt.block [.addN 81079 81079 81012]

/-- The record address of piece `i` of the list at `L`. -/
def prOf (L i : ℕ) : ℕ := L + 1 + 7 * i

attribute [grind =] prOf

theorem pbL_fs
    (hPR : prOf (c.nreg 81076) (c.nreg 81079) + 6 < c₀.nreg ALLOC) :
    FRS B E.P E.W c₀ (Stmt.block pbL) c 12 (fun c' =>
      c'.nreg 81080 = prOf (c.nreg 81076) (c.nreg 81079) ∧
      c'.nreg 81077 = c₀.nmem (prOf (c.nreg 81076) (c.nreg 81079) + 4) ∧
      c'.nreg 81070 = c₀.nmem (prOf (c.nreg 81076) (c.nreg 81079)) ∧
      keeps c' c [81070, 81073, 81077, 81080]) := by
  have_hA0
  have_k1
  have k3 : c.nreg 81014 = 3 := by rw [auto hI.hin, hE.k3]
  unfold prOf at *
  refine (FRS.block hB _ hI (by
      simp only [pbL, okB, okI, regI, upd, FScr, FOut, k1, k3]; norm_num; omega)).mono (by simp [pbL]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem pbL c.nreg q := fun q => by rw [h']
  refine ⟨?_, ?_, ?_, fun q a b d e => ?_⟩
  · rw [e']; simp [pbL, regB, regI, upd, k1]; omega
  · rw [e']; simp [pbL, regB, regI, upd, k1, k3]
    rw [show c.nreg 81076 + 1 + c.nreg 81079 + c.nreg 81079 + c.nreg 81079 + c.nreg 81079 +
      c.nreg 81079 + c.nreg 81079 + c.nreg 81079 + 3 + 1 =
      c.nreg 81076 + 1 + 7 * c.nreg 81079 + 4 by ring]
    exact auto hI.hm
  · rw [e']; simp [pbL, regB, regI, upd, k1]
    rw [show c.nreg 81076 + 1 + c.nreg 81079 + c.nreg 81079 + c.nreg 81079 + c.nreg 81079 +
      c.nreg 81079 + c.nreg 81079 + c.nreg 81079 = c.nreg 81076 + 1 + 7 * c.nreg 81079 by ring]
    exact auto hI.hm
  · rw_e_2
    simp only [pbL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases_hi_4

end

/-- The facts a kind-1 piece at the record `PR` needs (from the cutter's contract, below the base
of the search). -/
structure K1Hyp (E : FEnv) (c₀ : Config) (PR : ℕ) (Hs : Host) (Cα : Chain) (N : NF) (γ' : ℕ) :
    Prop where
  hPR : PR + 6 < c₀.nreg ALLOC
  hCD : ChainDescAt c₀.nmem (c₀.nmem (PR + 5)) E.P.sheared Hs Cα
  hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c₀.nmem (PR + 5))
  hNW : NFWithin c₀.nmem (c₀.nmem (PR + 6)) (c₀.nreg ALLOC) N
  hcan : IsCanonicalNF Cα.model E.P.sheared N γ' 4
  hQ : Cα.P = E.P.sheared
  hdir : (∀ d, d ≤ Cα.m → E.M.W.vtx ((c₀.nmem PR + d) % E.M.W.n) = Cα.vertex d) ∨
    (∀ d, d ≤ Cα.m → E.M.W.vtx ((c₀.nmem PR + d) % E.M.W.n) = Cα.vertex (Cα.m - d))
  hs : c₀.nmem PR < E.M.W.n
  hmn : Cα.m < E.M.W.n
  hVs : VSet E (c₀.nmem PR)
  h2α : 2 * (2 * Cα.m + 7) ≤ E.W
  hWa : ∀ r, r < N.nRegions → 2 * (2 * Cα.m + 7) + (N.region r).arcs.length ≤ E.W
  hdW : decDepth 4 N.nChords + 1 ≤ E.W

/-- The facts of piece `i` of the list at `L` the loop needs. -/
def PieceGood (E : FEnv) (c₀ : Config) (L Kp i : ℕ) : Prop :=
  prOf L i + 6 < c₀.nreg ALLOC ∧ c₀.nmem (prOf L i) < E.M.W.n ∧ k0K E ≤ Kp ∧
    (c₀.nmem (prOf L i + 4) = 1 → ∃ Hs Cα N γ', K1Hyp E c₀ (prOf L i) Hs Cα N γ' ∧
      k1K E Cα N ≤ Kp)

/-- **What the run of piece `i` tells**, with the success flag `f` (target in `cT`). -/
def PieceDone (E : FEnv) (c₀ cT : Config) (L i f : ℕ) : Prop :=
  (c₀.nmem (prOf L i + 4) = 0 → ∀ reg, E.M.NFRegs E.P.sheared E.N reg →
    (E.N.region E.r).chords ≠ [] → ∀ t, t < 10 →
      VSet E ((c₀.nmem (prOf L i) + t) % E.M.W.n) → ∀ σb, σb ≤ 1 →
        GoodAt E reg ((c₀.nmem (prOf L i) + t) % E.M.W.n) σb → f = 1) ∧
  (c₀.nmem (prOf L i + 4) = 1 → ∃ Hs Cα N γ', K1Hyp E c₀ (prOf L i) Hs Cα N γ' ∧
    ∃ J, (∀ d, d ≤ Cα.m → E.M.W.vtx ((c₀.nmem (prOf L i) + d) % E.M.W.n) =
        Cα.tourV J d) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] → ∀ v,
        (v = c₀.nmem (prOf L i) ∨ v = (c₀.nmem (prOf L i) + Cα.m) % E.M.W.n ∨
          (2 * Cα.m < Cα.tpos J + Cα.m ∧
            v = (c₀.nmem (prOf L i) + (2 * Cα.m - Cα.tpos J)) % E.M.W.n)) →
        VSet E v → ∀ σb, σb ≤ 1 → GoodAt E reg v σb → f = 1) ∧
      (Cα.tpos J + Cα.m ≤ 2 * Cα.m →
        SComp E c₀ cT Cα N (c₀.nmem (prOf L i)) (6 + Cα.tpos J) Cα.m f) ∧
      (2 * Cα.m < Cα.tpos J + Cα.m →
        SComp E c₀ cT Cα N (c₀.nmem (prOf L i)) (6 + Cα.tpos J)
          (2 * Cα.m - Cα.tpos J) f ∧
        SComp E c₀ cT Cα N ((c₀.nmem (prOf L i) + (2 * Cα.m - Cα.tpos J)) %
          E.M.W.n) 6 (Cα.m - (2 * Cα.m - Cα.tpos J)) f))

theorem SComp.mono
    (h : SComp E c₀ cT Cα N g g' L f) (hf : f = 1 → f' = 1) : SComp E c₀ cT Cα N g g' L f' :=
  fun reg ai bi aj bj dX regα T hD hJ hJr => hf (h reg ai bi aj bj dX regα T hD hJ hJr)

theorem PieceDone.mono (h : PieceDone E c₀ cT L i f)
    (hf : f = 1 → f' = 1) : PieceDone E c₀ cT L i f' := by
  grind [PieceDone, SComp]

theorem SComp.congr
    (h : SComp E c₀ cT Cα N g g' L f) (h40 : cT'.nreg 81140 = cT.nreg 81140)
    (h41 : cT'.nreg 81141 = cT.nreg 81141) : SComp E c₀ cT' Cα N g g' L f := by
  grind [SComp]

/-- The registers the piece loop writes. -/
def PW (q : ℕ) : Prop := K1W q ∨ (81070 ≤ q ∧ q ≤ 81073) ∨ q = 81077 ∨ q = 81079 ∨ q = 81080

attribute [grind =] PW

theorem pieceBody_fs (hE : FGood E c₀) (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hL : c.nreg 81076 = L) (hi : c.nreg 81079 = i) (hG : PieceGood E c₀ L Kp i)
    (hJ : c.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + (Kp + 20) ≤ E.W) :
    FRS B E.P E.W c₀ (pieceBody E.sT) c (Kp + 20) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ PW q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧ c'.nreg 81079 = i + 1 ∧
      PieceDone E c₀ c L i (c'.nreg 81007)) := by
  obtain ⟨hPR, hs0, hk0, hk1⟩ := hG
  refine FRS.seq (K₂ := Kp + 8) (auto pbL_fs)
    (fun c₁ hI₁ hA₁ ⟨v80, v77, v70, f₁⟩ => ?_) |>.mono (by omega) fun _ h => h
  rw [hL, hi] at v80 v77 v70
  have k0₁ := k0_of hE hI₁
  have_k1₁
  have hw₁ := hw.congr' fun q a b => auto f₁ q
  have e40 : c₁.nreg 81140 = c.nreg 81140 := by grind
  have e41 : c₁.nreg 81141 = c.nreg 81141 := by grind
  have e79 : c₁.nreg 81079 = i := by
    grind
  -- the final counter step
  have fin : ∀ c₂ : Config, FInv E.W c₀ c₂ → FWin E c₂ →
      (agreesOn q c₂ c, 81011 ≤ q → q < 83000 → ¬ PW q → q ≠ 81079) →
      c₂.nreg 81079 = i → (c.nreg 81007 = 1 → c₂.nreg 81007 = 1) →
      PieceDone E c₀ c L i (c₂.nreg 81007) → c₂.nreg ALLOC + 1 ≤ E.W →
      FRS B E.P E.W c₀ (Stmt.block [.addN 81079 81079 81012]) c₂ 1 (fun c' => FWin E c' ∧
        (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ PW q) ∧
        (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧ c'.nreg 81079 = i + 1 ∧
        PieceDone E c₀ c L i (c'.nreg 81007)) := by
    intro c₂ hI₂ hw₂ f₂ h79 m₂ d₂ _
    have k1₂ : c₂.nreg 81012 = 1 := by grind
    have hiW : i + 1 ≤ E.W := by
      have := hI.hA; grind
    refine (FRS.block hB _ hI₂ (by
        grind [okI, okB])).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₂.nmem [.addN 81079 81079 81012] c₂.nreg q := fun q => by
      rw [h']
    have f' : keeps c' c₂ [81079] := fun q h => by
      rw_e_3
    have g07 : c'.nreg 81007 = c₂.nreg 81007 := by grind
    exact ⟨auto hw₂.congr', by grind,
      by omega, by rw [e']; simp [regB, regI, upd, k1₂, h79],
      by grind⟩
  have nPW : ∀ q, ¬ PW q → q ≠ 81070 ∧ q ≠ 81073 ∧ q ≠ 81077 ∧ q ≠ 81080 := by grind
  by_cases a1 : c₁.nreg 81011 < c₁.nreg 81077
  · refine FRS.seq (K₁ := Kp + 6) (K₂ := 1) (Q₁ := fun c₂ => FWin E c₂ ∧
        (agreesOn q c₂ c, 81011 ≤ q → q < 83000 → ¬ PW q → q ≠ 81079) ∧
        c₂.nreg 81079 = i ∧ (c.nreg 81007 = 1 → c₂.nreg 81007 = 1) ∧
        PieceDone E c₀ c L i (c₂.nreg 81007))
      (FRS.ifT a1 ?_ |>.mono (K := Kp + 6) (by omega)
      fun _ h => h) (fun c₂ hI₂ hA₂ h₂ => ?_) |>.mono (by omega) (fun _ h => h)
    rotate_left
    · exact auto fin c₂ hI₂ h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2.1 h₂.2.2.2.2
    by_cases a2 : c₁.nreg 81077 = c₁.nreg 81012
    · obtain ⟨Hs, Cα, N, γ', hK, hKp⟩ := auto hk1
      refine (FRS.ifEq_eq a2 (kind1_fs hE hB hBT hI₁ hw₁ (by omega)
        (by rw [v80]; exact hK.hCD) (by grind [K1Hyp.hwf]) (by grind [K1Hyp.hNW])
        hK.hcan hK.hQ (by grind [K1Hyp.hdir]) (by grind) hK.hmn
        (by grind [K1Hyp.hVs]) (by grind) hnW hK.h2α hK.hWa hK.hdW
        (by omega))).mono (by omega) fun c₂ ⟨w₂, f₂, m₂, J, hV, ht, hs1, hs2⟩ => ?_
      rw [v80] at hV ht hs1 hs2
      refine ⟨w₂, by grind,
        by rw [f₂ _ (by norm_num) (by norm_num) (by unfold K1W DescW NodeW LeafW KeyW VertW; omega),
          e79],
        by grind,
        ⟨by omega, fun _ => ⟨Hs, Cα, N, γ', hK, J, hV, ht,
          by grind [SComp.congr],
          by grind [SComp.congr]⟩⟩⟩
    · refine auto (FRS.ifEq_ne (K := Kp) hI₁ a2 ⟨hw₁, by grind, e79,
        by grind,
        by omega, by omega⟩).mono _ fun _ h => h
  · have hk : c₀.nmem (prOf L i + 4) = 0 := by omega
    refine FRS.seq (K₂ := 1) (FRS.ifF a1 ((kind0_fs hE hB hBT hI₁ hw₁ v70 hs0
      (by omega)).mono hk0 fun c₂ h => h)) (fun c₂ hI₂ hA₂ ⟨w₂, f₂, m₂, t₂⟩ => ?_) |>.mono
      (by omega) fun _ h => h
    refine auto fin c₂ hI₂ w₂ ((by grind))
      _
      _
      ⟨fun _ => t₂, by omega⟩


theorem PieceDone.congr (h : PieceDone E c₀ cT L i f)
    (h40 : cT'.nreg 81140 = cT.nreg 81140) (h41 : cT'.nreg 81141 = cT.nreg 81141) :
    PieceDone E c₀ cT' L i f := by
  grind [PieceDone, SComp]

/-- **The piece loop** over the pieces `81079 < 81078` of the list at `81076`. -/
def pieceLoop (sT : Stmt) : Stmt := .whileLtN 81079 81078 (pieceBody sT)

/-- The invariant of the piece loop (from its start `c`). -/
def PLI (E : FEnv) (c₀ c : Config) (L q : ℕ) (c' : Config) : Prop :=
  FWin E c' ∧ (agreesOn r c' c, 81011 ≤ r → r < 83000 → ¬ PW r) ∧
    (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧ c'.nreg 81079 ≤ q ∧
    ∀ i, i < c'.nreg 81079 → PieceDone E c₀ c L i (c'.nreg 81007)

theorem pieceLoop_fs (hE : FGood E c₀) (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hL : c.nreg 81076 = L) (hq : c.nreg 81078 = q) (h0 : c.nreg 81079 = 0)
    (hG : ∀ i, i < q → PieceGood E c₀ L Kp i)
    (hJ : c.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + (Kp + 22) * q ≤ E.W) :
    FRS B E.P E.W c₀ (pieceLoop E.sT) c ((Kp + 22) * q + 2) (fun c' => FWin E c' ∧
      (agreesOn r c' c, 81011 ≤ r → r < 83000 → ¬ PW r) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      ∀ i, i < q → PieceDone E c₀ c L i (c'.nreg 81007)) := by
  have hq0 : c.nreg 81078 - c.nreg 81079 = q := by omega
  have n78 : ¬ PW 81078 := by grind
  have n76 : ¬ PW 81076 := by grind
  have n40 : ¬ PW 81140 := by grind
  have n41 : ¬ PW 81141 := by grind
  refine (FRS.while (PLI E c₀ c L q)
    (fun d => d.nreg 81078 - d.nreg 81079) (Kp + 20) (by omega)
    (fun d hId hd hlt hroomd => ?_) hI ⟨hw, by omega, id, by grind⟩ (by grind)).mono (by grind)
    fun c' hP => ?_
  · obtain ⟨dw, df, dm⟩ := hd
    have d78 : d.nreg 81078 = q := by grind
    have d40 := df _ (by norm_num) (by norm_num) n40
    have d41 := df _ (by norm_num) (by norm_num) n41
    rw [d78] at hlt
    refine (auto pieceBody_fs hE hB hBT hId dw _ rfl
      (hG _ hlt)).mono le_rfl
      fun c' ⟨w', f', m', h79, pd⟩ => ?_
    have c78 : c'.nreg 81078 = q := by grind
    refine ⟨⟨w', by grind, by omega,
      by omega, fun i hi => ?_⟩, by omega⟩
    rcases Nat.lt_or_ge i (d.nreg 81079) with h | h
    all_goals grind [PieceDone.mono, PieceDone.congr]
  grind [PLI]
