module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFEndP

/-!
# WP-E, the search on the RAM (`FindOK`), part 15: the test condition at a candidate offset

`gEnd s o`: for the candidate host vertex `(81182, 0)` (key `κ`), `o := [if the end `s` is in the
stretch and its first test was valid then (κ ∈ (kE, kF) ↔ s + 6) else true]` — the condition
`GEnd` the test at the end leaves (`81196 … 81199`, `81190 … 81195` scratch).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideInArc)

variable {B : Finset ℕ} {s o p : ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- The comparisons of the test condition. -/
def gEndC (s o : ℕ) : Stmt :=
  cmpM 81190 (s + 1) (s + 2) (s + 3) (s + 4) ;; cmpM 81192 (s + 1) (s + 2) 81182 81011 ;;
    cmpM 81194 81182 81011 (s + 3) (s + 4) ;; side3 81196 81190 81192 81194 ;;
      xnorR o 81196 (s + 6)

/-- **The test condition of the end `s` at the candidate vertex `81182`.** -/
def gEnd (s o : ℕ) : Stmt :=
  Stmt.block [.constN o 1] ;;
    .ifLtN 81011 s (.ifLtN 81011 (s + 5) (gEndC s o) .skip) .skip

/-- The registers `gEnd` writes. -/
def GW (o q : ℕ) : Prop := KeyW q ∨ q = o ∨ (81190 ≤ q ∧ q ≤ 81196)

attribute [grind =] GW

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
include hE hB hI

theorem gEnd_fs
    (hs : 81160 ≤ s ∧ s + 9 < 81190) (ho : 81197 ≤ o ∧ o < 81200)
    (hs1 : c.nreg s ≤ 1) (hs5 : c.nreg (s + 5) ≤ 1) (hs6 : c.nreg (s + 6) ≤ 1)
    (hxE : c.nreg s = 1 → c.nreg (s + 5) = 1 →
      E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
    (hxF : c.nreg s = 1 → c.nreg (s + 5) = 1 →
      E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
    (hxU : E.M.PosG E.P.sheared E.P.n ⟨c.nreg 81182, 0⟩)
    (hroom : c.nreg ALLOC + 33100 ≤ E.W) :
    FRS B E.P E.W c₀ (gEnd s o) c 33100 (fun c' =>
      BitIs c' o (c.nreg s = 1 → c.nreg (s + 5) = 1 →
        (sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
          (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
          (E.M.key E.P.sheared ⟨c.nreg 81182, 0⟩) ↔ c.nreg (s + 6) = 1)) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ GW o q) := by
  obtain ⟨hs1'⟩ := hs
  refine (FRS.seq (K₂ := 33084) (auto setR_fs)
    fun c₁ hI₁ hA₁ ⟨v₁, f₁⟩ => ?_).mono (by omega) fun _ h => h
  have k0 := k0_of hE hI₁
  have g := f₁
  set P := c.nreg s = 1 → c.nreg (s + 5) = 1 →
    (sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
      (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
      (E.M.key E.P.sheared ⟨c.nreg 81182, 0⟩) ↔ c.nreg (s + 6) = 1) with hP
  have vac : ¬ (c.nreg s = 1 ∧ c.nreg (s + 5) = 1) →
      FRS B E.P E.W c₀ .skip c₁ 0 (fun c' => BitIs c' o P ∧
        agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ GW o q) := fun hn =>
    FRS.skip hI₁ (by grind [BitIs])
  have q0 := auto g s
  have q5 := auto g (s + 5)
  by_cases a1 : c₁.nreg 81011 < c₁.nreg s
  swap
  · exact auto (FRS.ifF a1 (vac fun h => by omega)).mono
  refine (FRS.ifT a1 ?_).mono (K := 33084) (by omega) fun _ h => h
  by_cases a2 : c₁.nreg 81011 < c₁.nreg (s + 5)
  swap
  · exact auto (FRS.ifF a2 (vac fun h => by omega)).mono
  refine (FRS.ifT a2 ?_).mono (K := 33082) (by omega) fun _ h => h
  have h0 : c.nreg s = 1 := by omega
  have h5 : c.nreg (s + 5) = 1 := by omega
  -- the comparisons
  have_nk
  have ir : ∀ q, 81000 ≤ q → q < 82000 → InR q := by grind
  have_r1
  have r82 := auto g 81182
  refine (FRS.seq (K₂ := 22058) (auto cmpM_fs hE hB hI₁ _
    _ _ _
    _ _ _
    _ _ (by rw [r1, r2]; exact hxE h0 h5))
    fun c₂ hI₂ hA₂ ⟨b0, b1, f₂⟩ => ?_).mono (by omega) fun _ h => h
  have g₂ : agreesOn q c₂ c₁, 81100 ≤ q → q < 81190 := fun q h1 h2 =>
    auto f₂ q
  refine (FRS.seq (K₂ := 11036) (cmpM_fs hE hB hI₂ (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind)
    (by grind)
    (by grind) (by omega))
    fun c₃ hI₃ hA₃ ⟨b2, b3, f₃⟩ => ?_).mono (by omega) fun _ h => h
  rwd [g₂ (s + 1) (by omega) (by omega), g₂ (s + 2) (by omega) (by omega), r1, r2,
    g₂, k0_of hE hI₂, r82] at b2
  have g₃ : agreesOn q c₃ c₁, 81100 ≤ q → q < 81190 := fun q h1 h2 => by
    rw [f₃ q (by omega) (by omega) (by grind) (by omega) (by omega), g₂ q h1 h2]
  refine (FRS.seq (K₂ := 14) (cmpM_fs hE hB hI₃ (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind)
    (by grind)
    (by grind)
    (by omega)) fun c₄ hI₄ hA₄ ⟨b4, b5, f₄⟩ => ?_).mono (by omega) fun _ h => h
  rwd [g₃, k0_of hE hI₃, r82, g₃ (s + 3) (by omega) (by omega),
    g₃ (s + 4) (by omega) (by omega), r3, r4] at b4
  have p4 : agreesOn q c₄ c₃, 81190 ≤ q → q ≤ 81193 := fun q h1 h2 =>
    f₄ q (by omega) (by omega) (by grind) (by omega) (by omega)
  have b0' := b0.of_eq (show c₄.nreg 81190 = c₂.nreg 81190 by
    rwd [p4, f₃ _ (by norm_num) (by norm_num)
      (nk _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num)])
  have b2' := b2.of_eq (p4 81192 (by norm_num) (by norm_num))
  rw [r1, r2, r3, r4] at b0'
  refine (FRS.seq (K₂ := 6) (side3_fs hE hB hI₄ (by grind)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b0' b2' b4)
    fun c₅ hI₅ hA₅ ⟨b6, f₅⟩ => ?_).mono (by omega) fun _ h => h
  have e6 : c₅.nreg (s + 6) = c.nreg (s + 6) := by
    rw [auto f₅, auto f₄, auto g₃, auto g]
  have b7 : BitIs c₅ (s + 6) (c.nreg (s + 6) = 1) := ⟨by omega, by omega⟩
  refine (xnorR_fs hE hB hI₅ ⟨by omega, by omega⟩ (by omega) (by omega) b6 b7).mono
    le_rfl fun c' ⟨b8, f₈⟩ => ⟨b8.congr ?_, fun q a b hq => ?_⟩
  · rw [hP, sideInArc_iff']
    grind
  · have hk : ¬ KeyW q := fun h => hq (Or.inl h)
    have ho' : q ≠ o := fun h => hq (Or.inr (Or.inl h))
    rw [f₈ q ho', auto f₅ q, auto f₄ q, auto f₃ q, auto f₂ q, g q ho']

/-! ## A candidate offset -/

/-- The host vertex `81182 := (g + u) mod n` and the piece-chain vertex `81183 := g' + u` of the
candidate offset `u` in `81180`. -/
def wPos : Stmt :=
  Stmt.block [.subN 81188 81017 81130] ;;
    .ifLtN 81180 81188 (Stmt.block [.addN 81182 81130 81180])
      (Stmt.block [.subN 81182 81180 81188]) ;; Stmt.block [.addN 81183 81131 81180]

/-- `o := ¬ (end s in the stretch ∧ its vertex is the candidate's ∧ it is at a vertex)`. -/
def neEnd (s p o : ℕ) : Stmt :=
  Stmt.block [.constN o 1] ;;
    .ifLtN 81011 s (.ifLtN 81183 p .skip (.ifLtN p 81183 .skip
      (.ifLtN 81011 (s + 7) .skip (Stmt.block [.constN o 0])))) .skip

/-- **The candidate check**: `81181 := [u < L ∧ 81021 ≤ vM ∧ (u is not an end) ∧ GA ∧ GB]`. -/
def wcand : Stmt :=
  wPos ;; Stmt.block [.constN 81181 0] ;;
    .ifLtN 81180 81132 (.ifLtN 81182 81021 .skip
      (gEnd 81160 81197 ;; gEnd 81170 81198 ;; neEnd 81160 81153 81184 ;;
        neEnd 81170 81154 81185 ;; andR 81186 81184 81185 ;;
          andR 81187 81197 81198 ;; andR 81181 81186 81187)) .skip


theorem wPos_fs
    (hg : c.nreg 81130 < E.M.W.n) (hun : c.nreg 81180 < E.M.W.n)
    (hu' : c.nreg 81131 + c.nreg 81180 ≤ E.W) :
    FRS B E.P E.W c₀ wPos c 5 (fun c' =>
      c'.nreg 81182 = (c.nreg 81130 + c.nreg 81180) % E.M.W.n ∧
      c'.nreg 81183 = c.nreg 81131 + c.nreg 81180 ∧
      keeps c' c [81182, 81183, 81188]) := by
  set n := E.M.W.n
  have n17 : c.nreg 81017 = n := by rw [auto hI.hin, hE.wn]
  refine FRS.seq (K₂ := 4) (FRS.block hB _ hI (by
      simp only [okB, okI]; grind)) fun c₁ hI₁ hA₁ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.subN 81188 81017 81130] c.nreg q := fun q => by
    rw [h₁]
  have v88 : c₁.nreg 81188 = n - c.nreg 81130 := by rw [e₁]; simp [regB, regI, upd, n17]
  have f₁ : keeps c₁ c [81188] := fun q hq => by
    rw_e₁_3
  have w80 := auto f₁ 81180
  have hnW : n ≤ E.W := by
    have := hI₁.hw.1 81017; grind
  refine FRS.seq (K₂ := 1) (show FRS B E.P E.W c₀ (.ifLtN 81180 81188 (Stmt.block [.addN 81182 81130 81180])
      (Stmt.block [.subN 81182 81180 81188])) c₁ 3 (fun c' =>
        c'.nreg 81182 = (c.nreg 81130 + c.nreg 81180) % n ∧
        keeps c' c₁ [81182]) by
      by_cases hc : c₁.nreg 81180 < c₁.nreg 81188
      · refine (FRS.ifT hc (FRS.block hB _ hI₁ (by
            simp only [okB, okI]
            grind))).mono (by simp) fun c' h' => ?_
        have e' : ∀ q, c'.nreg q = regB c₁.nmem [.addN 81182 81130 81180] c₁.nreg q :=
          fun q => by rw [h']
        refine_q
        rwd [f₁, w80, Nat.mod_eq_of_lt]
      · refine (FRS.ifF hc (FRS.block hB _ hI₁ (by
            simp only [okB, okI]; grind))).mono (by simp) fun c' h' => ?_
        have e' : ∀ q, c'.nreg q = regB c₁.nmem [.subN 81182 81180 81188] c₁.nreg q :=
          fun q => by rw [h']
        refine_q
        rw [v88, w80] at hc ⊢
        rwd [show c.nreg 81130 + c.nreg 81180 = (c.nreg 81180 - (n - c.nreg 81130)) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]) fun c₂ hI₂ hA₂ ⟨u2, f₂⟩ => ?_
  refine (FRS.block hB _ hI₂ (by
      simp only [okB, okI]
      grind)).mono (by simp) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c₂.nmem [.addN 81183 81131 81180] c₂.nreg q :=
    fun q => by rw [h']
  refine ⟨by rw [e']; simp [regB, regI, upd]; omega, ?_, fun q h1 h2 h3 => ?_⟩
  · rw_e
    grind
  · rw [e']; simp [regB, regI, upd, h2]; grind

theorem neEnd_fs
    (ho : SReg o) (hs1 : c.nreg s ≤ 1) (hos : o ≠ s) (hop : o ≠ p)
    (ho83 : o ≠ 81183) (ho7 : o ≠ s + 7) :
    FRS B E.P E.W c₀ (neEnd s p o) c 10 (fun c' =>
      BitIs c' o (¬ (c.nreg s = 1 ∧ c.nreg 81183 = c.nreg p ∧ c.nreg (s + 7) = 0)) ∧
      keeps c' c [o]) := by
  refine (FRS.seq (K₂ := 9) (setR_fs hB hI ho (by have := hE.hWh; grind)) fun c₁ hI₁ _ ⟨v₁, f₁⟩ => ?_).mono
    (by omega) fun _ h => h
  have k0 := k0_of hE hI₁
  have q0 := f₁ s (Ne.symm hos)
  have q83 := f₁ 81183 (Ne.symm ho83)
  have qp := f₁ p (Ne.symm hop)
  have q7 := f₁ (s + 7) (Ne.symm ho7)
  have yes : ¬ (c.nreg s = 1 ∧ c.nreg 81183 = c.nreg p ∧ c.nreg (s + 7) = 0) →
      FRS B E.P E.W c₀ .skip c₁ 0 (fun c' => BitIs c' o
        (¬ (c.nreg s = 1 ∧ c.nreg 81183 = c.nreg p ∧ c.nreg (s + 7) = 0)) ∧
        keeps c' c [o]) := fun h =>
    FRS.skip hI₁ ⟨BitIs.const_one v₁ h, f₁⟩
  by_cases a1 : c₁.nreg 81011 < c₁.nreg s
  swap
  · exact auto (FRS.ifF a1 (yes fun h => by omega)).mono
  refine (FRS.ifT a1 ?_).mono (K := 9) (by omega) fun _ h => h
  by_cases a2 : c₁.nreg 81183 < c₁.nreg p
  · exact auto (FRS.ifT a2 (yes fun h => by omega)).mono
  refine_ifF_5
  by_cases a3 : c₁.nreg p < c₁.nreg 81183
  · exact auto (FRS.ifT a3 (yes fun h => by omega)).mono
  refine (FRS.ifF a3 ?_).mono le_rfl fun _ h => h
  by_cases a4 : c₁.nreg 81011 < c₁.nreg (s + 7)
  · exact auto (FRS.ifT a4 (yes fun h => by omega)).mono
  · exact auto (FRS.ifF a4 ((setR_fs hB hI₁ ho (Nat.zero_le _)).mono le_rfl fun c' ⟨v, f⟩ =>
      ⟨auto BitIs.const_zero,
        (by grind)⟩)).mono _ fun _ h => h

/-- The test condition of the end `s` at the host vertex `v`, in the configuration `c`. -/
def GAt (E : FEnv) (c : Config) (s v : ℕ) : Prop :=
  c.nreg s = 1 → c.nreg (s + 5) = 1 →
    (sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
      (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
      (E.M.key E.P.sheared ⟨v, 0⟩) ↔ c.nreg (s + 6) = 1)

/-- The candidate condition of the offset `u`. -/
def WCand (E : FEnv) (c₀ c : Config) (u : ℕ) : Prop :=
  u < c.nreg 81132 ∧ c₀.nreg 81021 ≤ (c.nreg 81130 + u) % E.M.W.n ∧
    ¬ (c.nreg 81160 = 1 ∧ c.nreg 81131 + u = c.nreg 81153 ∧ c.nreg 81167 = 0) ∧
    ¬ (c.nreg 81170 = 1 ∧ c.nreg 81131 + u = c.nreg 81154 ∧ c.nreg 81177 = 0) ∧
    GAt E c 81160 ((c.nreg 81130 + u) % E.M.W.n) ∧ GAt E c 81170 ((c.nreg 81130 + u) % E.M.W.n)

/-- The facts of an end that the candidate check needs. -/
def EndOK (E : FEnv) (c : Config) (s : ℕ) : Prop :=
  c.nreg s ≤ 1 ∧ c.nreg (s + 5) ≤ 1 ∧ c.nreg (s + 6) ≤ 1 ∧
    (c.nreg s = 1 → c.nreg (s + 5) = 1 →
      E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ ∧
      E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)

/-- The cost bound of `wcand`. -/
def wcK : ℕ := 66300

/-- The registers `wcand` writes. -/
def WcW (q : ℕ) : Prop := KeyW q ∨ (81181 ≤ q ∧ q ≤ 81199)

attribute [grind =] wcK WcW

theorem wcand_fs
    (hA : EndOK E c 81160) (hBo : EndOK E c 81170) (hg : c.nreg 81130 < E.M.W.n)
    (hun : c.nreg 81180 < E.M.W.n) (hu' : c.nreg 81131 + c.nreg 81180 ≤ E.W)
    (hroom : c.nreg ALLOC + wcK ≤ E.W) :
    FRS B E.P E.W c₀ wcand c wcK (fun c' => BitIs c' 81181 (WCand E c₀ c (c.nreg 81180)) ∧
      c'.nreg 81183 = c.nreg 81131 + c.nreg 81180 ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ WcW q) := by
  have_nk
  set u := c.nreg 81180
  set vM := (c.nreg 81130 + u) % E.M.W.n
  refine (FRS.seq (K₂ := 66295) (auto wPos_fs) fun c₁ hI₁ hA₁ ⟨w82, w83, f₁⟩ => ?_).mono
    (by grind) fun _ h => h
  refine (FRS.seq (K₂ := 66294) (auto setR_fs hB hI₁ _
    (Nat.zero_le _)) fun c₂ hI₂ hA₂ ⟨v81, f₂⟩ => ?_).mono (by omega) fun _ h => h
  -- the registers of `c` below the candidate's
  have R2 : agreesOn q c₂ c, (q < 81181 ∨ (81189 < q ∧ q ≠ 81181)) → q ≠ 81182 → q ≠ 81183 → q ≠ 81188 := by grind
  have r82 : c₂.nreg 81182 = vM := by grind
  have r21 : c₂.nreg 81021 = c₀.nreg 81021 := auto hI₂.hin
  have fin : ∀ c' : Config, (agreesOn q c' c₂, 80000 ≤ q → q < 90000 → ¬ WcW q) →
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ WcW q := fun c' h q a b hq => by
    rw [auto h q, auto f₂ q, auto f₁ q]
  have c283 : c₂.nreg 81183 = c.nreg 81131 + u := by grind
  have no : ¬ WCand E c₀ c u → FRS B E.P E.W c₀ .skip c₂ 0 (fun c' =>
      BitIs c' 81181 (WCand E c₀ c u) ∧ c'.nreg 81183 = c.nreg 81131 + u ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ WcW q) := fun hn =>
    FRS.skip hI₂ ⟨BitIs.const_zero v81 hn, c283, by grind⟩
  by_cases a1 : c₂.nreg 81180 < c₂.nreg 81132
  swap
  · exact auto (FRS.ifF a1 (no fun h => by grind [WCand])).mono
  refine (FRS.ifT a1 ?_).mono (K := 66294) (by omega) fun _ h => h
  by_cases a2 : c₂.nreg 81182 < c₂.nreg 81021
  · exact auto (FRS.ifT a2 (no fun h => by grind [WCand])).mono
  refine_ifF_5
  have hvl : c₀.nreg 81021 ≤ vM := by omega
  have slot : ∀ s, (s = 81160 ∨ s = 81170) → ∀ j, j ≤ 9 → c₂.nreg (s + j) = c.nreg (s + j) :=
    fun s hs j hj => auto R2
  have hxU : E.M.PosG E.P.sheared E.P.n ⟨c₂.nreg 81182, 0⟩ := by
    rw [r82]
    exact auto posG_of_vlo hE hI (auto Nat.mod_lt) ⟨le_of_eq rfl, by grind [Model.param], Nat.zero_le _⟩
  obtain ⟨a1', a5', a6', ax'⟩ := (show ∀ s, (s = 81160 ∨ s = 81170) → EndOK E c s → EndOK E c₂ s by
      grind [EndOK]) 81160 (Or.inl rfl) hA
  have hAW : c₂.nreg ALLOC + 66292 ≤ E.W := by grind
  refine (FRS.seq (K₂ := 33138) (gEnd_fs hE hB hI₂ ⟨by norm_num,
    by norm_num⟩ ⟨by norm_num, by norm_num⟩ a1' a5' a6' (fun h0 h5 => (ax' h0 h5).1)
    (fun h0 h5 => (ax' h0 h5).2) hxU (by omega)) fun c₃ hI₃ hA₃ ⟨g97, f₃⟩ => ?_).mono
    (by omega) fun _ h => h
  have R3 := f₃
  have eok₃ : EndOK E c₃ 81170 := by
    grind [EndOK]
  obtain ⟨b1', b5', b6', bx'⟩ := eok₃
  refine (FRS.seq (K₂ := 38) (gEnd_fs hE hB hI₃ ⟨by norm_num,
    by norm_num⟩ ⟨by norm_num, by norm_num⟩ b1' b5' b6' (fun h0 h5 => (bx' h0 h5).1)
    (fun h0 h5 => (bx' h0 h5).2) (by
      rw [R3 _ (by norm_num) (by norm_num) (by grind)]; omega) (by omega)) fun c₄ hI₄ hA₄ ⟨g98, f₄⟩ => ?_).mono
    (by omega) fun _ h => h
  have R4 := f₄
  refine (FRS.seq (K₂ := 28) (neEnd_fs hE hB hI₄
    ⟨by norm_num, by norm_num⟩ (by grind) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ) fun c₅ hI₅ hA₅ ⟨n84, f₅⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := 18) (neEnd_fs hE hB hI₅
    ⟨by norm_num, by norm_num⟩ (by
      rw [f₅ _ (by norm_num), R4 _ (by norm_num) (by norm_num) (by grind)]
      omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ) fun c₆ hI₆ hA₆ ⟨n85, f₆⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := 12) (andR_fs hE hB hI₆ ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (n84.of_eq (f₆ 81184 (by norm_num))) n85) fun c₇ hI₇ hA₇ ⟨a86, f₇⟩ => ?_).mono (by omega)
    fun _ h => h
  refine (FRS.seq (K₂ := 6) (auto andR_fs hE hB hI₇ ⟨by norm_num, by norm_num⟩
    _ _ (g97.of_eq (by
      rwd [f₇, f₆, f₅,
        auto R4 _ _ _ (by unfold GW KeyW; omega)])) (g98.of_eq (by
      rwd [f₇, f₆, f₅]))) fun c₈ hI₈ hA₈ ⟨a87, f₈⟩ => ?_).mono (by omega)
    fun _ h => h
  refine (andR_fs hE hB hI₈ ⟨by norm_num, by norm_num⟩ (by norm_num)
    (by norm_num) (a86.of_eq (auto f₈ 81186)) a87).mono le_rfl
    fun c₉ ⟨a81, f₉⟩ => ⟨a81.congr ?_, ?_, fun q a b hq => ?_⟩
  · -- the condition, read back in `c`
    have T3 : agreesOn q c₃ c, (81100 ≤ q ∧ q < 81181) := fun q hq => by
      grind
    have T4 : agreesOn q c₄ c, (81100 ≤ q ∧ q < 81181) := fun q hq => by
      rw [auto R4 q _ _ (by unfold GW KeyW; omega), T3 q hq]
    have T5 : agreesOn q c₅ c, (81100 ≤ q ∧ q < 81181) := fun q hq => by
      rwd [f₅, T4 q hq]
    have c483 : c₄.nreg 81183 = c.nreg 81131 + u := by
      grind
    rwd [T4, c483, T4,
      auto T4 (81160 + 7), T5, show c₅.nreg 81183 = c.nreg 81131 + u by rwd [f₅, c483],
      T5, auto T5 (81170 + 7)]
    have S2 : agreesOn q c₂ c, (81100 ≤ q ∧ q < 81181) := fun q hq =>
      auto R2 q
    have S3 := T3
    rwd [S2, auto S2 (81160 + 5),
      auto S2 (81160 + 1), auto S2 (81160 + 2),
      auto S2 (81160 + 3), auto S2 (81160 + 4),
      auto S2 (81160 + 6), r82,
      S3, auto S3 (81170 + 5),
      auto S3 (81170 + 1), auto S3 (81170 + 2),
      auto S3 (81170 + 3), auto S3 (81170 + 4),
      auto S3 (81170 + 6),
      auto R3 81182 _ _ (by unfold GW KeyW; omega), r82]
    unfold WCand GAt
    rw [show c₂.nreg 81180 = u by grind, show c₂.nreg 81132 = c.nreg 81132 by grind] at a1
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨a1, hvl, h1, h2, h3, h4⟩,
      fun ⟨_, _, h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
  · rwd [f₉, f₈, f₇, f₆,
      f₅, auto R4 _ _ _ (by unfold GW KeyW; omega),
      auto R3 _ _ _ (by unfold GW KeyW; omega), c283]
  · unfold WcW at hq
    have gw : ∀ o, 81181 ≤ o → o ≤ 81199 → ¬ GW o q := fun o h1 h2 h => by
      rcases_h
      all_goals grind
    rw [auto f₉ q, auto f₈ q, auto f₇ q, auto f₆ q, auto f₅ q,
      R4 q a b (gw _ (by norm_num) (by norm_num)), R3 q a b (gw _ (by norm_num) (by norm_num)),
      auto f₂ q,
      auto f₁ q]
