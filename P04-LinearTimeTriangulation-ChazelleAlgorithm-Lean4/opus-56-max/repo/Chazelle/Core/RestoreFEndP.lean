module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFEndS

/-!
# WP-E, the search on the RAM (`FindOK`), part 13: an end of a node chord

`endHead s p`: clear `s`, `s + 5`, `s + 6`; if `g' ≤ p < g' + L`, compare the piece-chain keys of
`(p, 0)` and `(p, h + 1)` (`s + 7 := [0 < param]`), set `s := [g' < p ∨ 0 < param]` (the end is
strictly inside the stretch) and, if so, the host edge `s + 1` and height code `s + 2` (`endMap`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideInArc)

variable {B : Finset ℕ} {s p σ : ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- The inner part of `endHead` (the end is in `[g', g' + L)`). -/
def endHeadIn (s p : ℕ) : Stmt :=
  cmpA (s + 7) p 81011 p 81155 ;;
    .ifLtN 81131 p (Stmt.block [.constN s 1])
      (.ifLtN 81011 (s + 7) (Stmt.block [.constN s 1]) .skip) ;;
      .ifLtN 81011 s (endMap s p) .skip

/-- **The head of an end**: in-stretch bit, host edge and height code. -/
def endHead (s p : ℕ) : Stmt :=
  Stmt.block [.constN s 0, .constN (s + 5) 0, .constN (s + 6) 0] ;;
    .ifLtN p 81131 .skip (.ifLtN p 81135 (endHeadIn s p) .skip)

/-- The height code of an end: `h + 1` inside a walk edge, `0` at a vertex. -/
noncomputable def endCode (Cα : Chain) (Q : Polygon) (p h1 : ℕ) : ℕ :=
  if Cα.model.key Q ⟨p, 0⟩ < Cα.model.key Q ⟨p, h1⟩ then h1 else 0

/-- The registers `endHead` writes (besides the key registers). -/
def HeadW (s q : ℕ) : Prop := KeyW q ∨ q = s ∨ q = s + 1 ∨ q = s + 2 ∨ q = s + 5 ∨ q = s + 6 ∨
  q = s + 7 ∨ q = s + 8 ∨ q = s + 9

/-- The cost bound of `endHead`. -/
def ehK : ℕ := 11040

attribute [grind =] HeadW ehK

theorem endHead_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hs : 81160 ≤ s ∧ s + 9 < 81190) (hp : p = 81153 ∨ p = 81154)
    {H : Host} {Cα : Chain}
    (hwf : ChainWF E.P (c.nreg ALLOC) c.nmem (c.nreg 81133))
    (hC : ChainDescAt c.nmem (c.nreg 81133) E.P.sheared H Cα) (hWm : 2 * Cα.m + 7 ≤ E.W)
    (h6 : 6 ≤ c.nreg 81131) (hg : c.nreg 81130 < E.M.W.n)
    (hL : c.nreg 81135 - c.nreg 81131 ≤ E.M.W.n)
    (hpe : PosOK Cα E.P.sheared E.P.n ⟨c.nreg p, c.nreg 81155⟩)
    (hroom : c.nreg ALLOC + ehK ≤ E.W) :
    FRS B E.P E.W c₀ (endHead s p) c ehK (fun c' =>
      BitIs c' s (c.nreg 81131 ≤ c.nreg p ∧ c.nreg p < c.nreg 81135 ∧
        (c.nreg 81131 < c.nreg p ∨ Cα.model.key E.P.sheared ⟨c.nreg p, 0⟩ <
          Cα.model.key E.P.sheared ⟨c.nreg p, c.nreg 81155⟩)) ∧
      (c'.nreg s = 1 → c'.nreg (s + 1) = (c.nreg 81130 + (c.nreg p - c.nreg 81131)) % E.M.W.n ∧
        c'.nreg (s + 2) = endCode Cα E.P.sheared (c.nreg p) (c.nreg 81155) ∧
        BitIs c' (s + 7) (Cα.model.key E.P.sheared ⟨c.nreg p, 0⟩ <
          Cα.model.key E.P.sheared ⟨c.nreg p, c.nreg 81155⟩)) ∧
      c'.nreg (s + 5) = 0 ∧ c'.nreg (s + 6) = 0 ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ HeadW s q) := by
  obtain ⟨hs1⟩ := hs
  set g' := c.nreg 81131
  set pE := c.nreg p
  set h1 := c.nreg 81155
  set kz := Cα.model.key E.P.sheared ⟨pE, 0⟩
  set kh := Cα.model.key E.P.sheared ⟨pE, h1⟩
  refine (FRS.seq (K₂ := 11035) (FRS.block hB _ hI (by
      simp only [okB, okI]
      grind)) fun c₁ hI₁ hA₁ h₁ => ?_).mono
    (by grind) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.constN s 0, .constN (s + 5) 0, .constN (s + 6) 0]
      c.nreg q := fun q => by rw [h₁]
  have v0 : c₁.nreg s = 0 := by rw [e₁]; simp [regB, regI, upd]
  have v5 : c₁.nreg (s + 5) = 0 := by rw [e₁]; simp [regB, regI, upd]
  have v6 : c₁.nreg (s + 6) = 0 := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : agreesOn q c₁ c, q ≠ s → q ≠ s + 5 → q ≠ s + 6 := fun q a b d => by
    rw [e₁]; simp [regB, regI, upd, a, b, d]
  have hA₁' : c₁.nreg ALLOC = c.nreg ALLOC := auto f₁
  have r := fun q (hq : q < 81160 ∨ 81190 ≤ q) => auto f₁ q
  have rp : c₁.nreg p = pE := auto r p
  have r31 : c₁.nreg 81131 = g' := by grind
  have r35 : c₁.nreg 81135 = c.nreg 81135 := by grind
  have fin0 : ∀ c' : Config, (agreesOn q c' c₁, 80000 ≤ q → q < 90000 → ¬ HeadW s q) →
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ HeadW s q :=
    by grind
  have no : ¬ (g' ≤ pE ∧ pE < c.nreg 81135 ∧ (g' < pE ∨ kz < kh)) →
      FRS B E.P E.W c₀ .skip c₁ 0 (fun c' =>
      BitIs c' s (g' ≤ pE ∧ pE < c.nreg 81135 ∧ (g' < pE ∨ kz < kh)) ∧
      (c'.nreg s = 1 → c'.nreg (s + 1) = (c.nreg 81130 + (pE - g')) % E.M.W.n ∧
        c'.nreg (s + 2) = endCode Cα E.P.sheared pE h1 ∧ BitIs c' (s + 7) (kz < kh)) ∧
      c'.nreg (s + 5) = 0 ∧ c'.nreg (s + 6) = 0 ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ HeadW s q) := fun hn =>
    FRS.skip hI₁ ⟨BitIs.const_zero v0 hn, by omega, v5, v6,
      by grind⟩
  by_cases a1 : c₁.nreg p < c₁.nreg 81131
  · exact auto (FRS.ifT a1 (no fun h => by omega)).mono
  refine_ifF_2
  by_cases a2 : c₁.nreg p < c₁.nreg 81135
  swap
  · exact auto (FRS.ifF a2 (no fun h => by omega)).mono
  refine (FRS.ifT a2 ?_).mono (K := 11033) (by omega) fun _ h => h
  rw [rp, r31] at a1
  rw [rp, r35] at a2
  -- the comparison
  have ir : ∀ q, 80000 ≤ q → q < 90000 → InR q := by grind
  have_nk
  refine FRS.seq (K₂ := 21) (auto cmpA_fs hE hB hI₁ _
    (auto ir p) _ (auto ir p)
    _ (nk p (by omega) (by omega)) _ (nk p (by omega) (by omega)) _
    _ (by rwa [show c₁.nmem = c.nmem by grind, auto r 81133])
    hWm (by
      rw [rp, auto r 81011, auto hI.hin, hE.k0]
      grind [PosOK, Core.Model.ProperPos, Model.param]))
    fun c₂ hI₂ hA₂ ⟨b7, _, f₂⟩ => ?_
  rw [rp, auto r 81011, auto hI.hin 81011, hE.k0,
    auto r 81155] at b7
  have g₂ : agreesOn q c₂ c₁, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ s + 7 → q ≠ s + 8 := f₂
  have k0₂ := k0_of hE hI₂
  have w31 : c₂.nreg 81131 = g' := by
    rw [auto g₂, r31]
  have w7 : c₂.nreg p = pE := by
    rw [auto g₂ _ _ _ (nk p (by omega) (by omega)), rp]
  -- the in-stretch bit
  refine (FRS.seq (K₂ := 12) (show FRS B E.P E.W c₀ (.ifLtN 81131 p (Stmt.block [.constN s 1])
      (.ifLtN 81011 (s + 7) (Stmt.block [.constN s 1]) .skip)) c₂ 5 (fun c' =>
        BitIs c' s (g' < pE ∨ kz < kh) ∧ keeps c' c₂ [s]) by
      by_cases a3 : c₂.nreg 81131 < c₂.nreg p
      · exact auto (FRS.ifT a3 ((setR_fs hB hI₂ (by grind) (by omega)).mono le_rfl
          fun c' ⟨v, f⟩ => ⟨BitIs.const_one v (Or.inl (by rw [w31, w7] at a3; exact a3)), f⟩)).mono
          _ fun _ h => h
      refine (FRS.ifF a3 ?_).mono le_rfl fun _ h => h
      by_cases a4 : c₂.nreg 81011 < c₂.nreg (s + 7)
      · exact auto (FRS.ifT a4 ((setR_fs hB hI₂ (by grind) (by omega)).mono le_rfl
          fun c' ⟨v, f⟩ => ⟨BitIs.const_one v (Or.inr (b7.2.1 (by have := b7.1; omega))), f⟩)).mono
          _ fun _ h => h
      · exact auto (FRS.ifF a4 (FRS.skip (K := 0) hI₂ ⟨auto BitIs.const_zero _ fun h => by
          rcases h with h | h
          · omega
          · have := b7.2.2 h; omega, by omega⟩)).mono _ fun _ h => h) fun c₃ hI₃ hA₃ ⟨b0, f₃⟩ => ?_).mono (by omega)
    fun _ h => h
  have fin : ∀ c' : Config, (agreesOn q c' c₃, q ≠ s + 1 → q ≠ s + 2 → q ≠ s + 9) →
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ HeadW s q := by
    grind
  have s5 : ∀ c' : Config, (agreesOn q c' c₃, q ≠ s + 1 → q ≠ s + 2 → q ≠ s + 9) →
      c'.nreg (s + 5) = 0 ∧ c'.nreg (s + 6) = 0 := by grind
  have k0₃ := k0_of hE hI₃
  by_cases a5 : c₃.nreg 81011 < c₃.nreg s
  · have b7' : c₃.nreg (s + 7) ≤ 1 := by rwd [f₃]; exact b7.1
    refine (FRS.ifT a5 ((endMap_fs hE hB hI₃ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (by omega) (by omega)
      (fun q hq => by unfold FFix at hq; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (by rw [auto f₃, auto f₃, w31, w7]; omega)
      (by rw [auto f₃, auto g₂, auto r 81130]; omega)
      (by rw [auto f₃, auto f₃, w31, w7]; omega)).mono le_rfl
      fun c' ⟨u1, u2, u3, uf⟩ => ?_)).mono (by omega) fun _ h => h
    have e30 : c₃.nreg 81130 = c.nreg 81130 := by
      rwd [f₃, auto g₂ _ _ _ (nk _ (by norm_num) (by norm_num)), r]
    have e7 : c₃.nreg p = pE := by grind
    have e31 : c₃.nreg 81131 = g' := by grind
    have e77 : c₃.nreg (s + 7) = c₂.nreg (s + 7) := auto f₃
    refine ⟨(b0.of_eq (auto uf s)).congr ⟨by grind,
      fun h => h.2.2⟩, fun _ => ⟨by grind, ?_,
        b7.of_eq (by rwd [uf, e77])⟩, (s5 c' uf).1, (s5 c' uf).2,
      fin c' uf⟩
    unfold endCode
    split_ifs with hk
    · rw [u2 (by rw [e77]; exact b7.2.2 hk), show c₃.nreg 81155 = h1 by
          rwd [f₃, auto g₂ _ _ _ (nk _ (by norm_num) (by norm_num)), r]]
    · exact u3 (by rw [e77]; by_contra hne; exact hk (auto b7.2.1))
  · exact auto (FRS.ifF a5 (FRS.skip (K := 0) hI₃ ⟨by grind,
      (by omega), (s5 c₃ ((by omega))).1, (s5 c₃ ((by omega))).2,
      fin c₃ ((by omega))⟩)).mono _ fun _ h => h

/-- **The tail of an end**: if it is strictly inside the stretch and its host edge is in the
edge range, the two tests (`endRun`), then the side bit (`endSd`). -/
def endTail (s σ : ℕ) (sT : Stmt) : Stmt :=
  .ifLtN 81011 s (.ifLtN (s + 1) 81021 .skip (.ifLtN (s + 1) 81025 (endRun s σ sT) .skip) ;;
    endSd s) .skip

/-- The cost bound of `endTail`. -/
def etK (E : FEnv) : ℕ := erK E + 33095

/-- The registers `endTail` writes below the test's registers. -/
def TailW (s q : ℕ) : Prop := RunW s q ∨ SdW s q

attribute [grind =] TailW

theorem FWin.congr' {c c' : Config} (h : FWin E c)
    (hq : agreesOn q c' c, 81007 ≤ q → q ≤ 81010) : FWin E c' := by
  grind [FWin]

/-- The edge range of the candidates. -/
def InRange (c₀ : Config) (e : ℕ) : Prop := c₀.nreg 81021 ≤ e ∧ e < c₀.nreg 81025

section
variable (hE : FGood E c₀)
include hE

theorem nfregs_of : ∃ reg, E.M.NFRegs E.P.sheared E.N reg := by
  obtain_reg_4

theorem endTail_fs (hB : dBands ⊆ B)
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hs : 81160 ≤ s ∧ s + 9 < 81190) (hσ : σ ≤ 1) (h5 : c.nreg (s + 5) = 0)
    (h6 : c.nreg (s + 6) = 0) (hs1 : c.nreg s ≤ 1)
    (hcand : c.nreg s = 1 → InRange c₀ (c.nreg (s + 1)) → ∀ σb, σb ≤ 1 →
      CandOK E ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ (c.nreg 81152) σb)
    (hJ : c.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hroom : c.nreg ALLOC + etK E ≤ E.W) :
    FRS B E.P E.W c₀ (endTail s σ E.sT) c (etK E) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ TailW s q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (c.nreg s = 1 → InRange c₀ (c.nreg (s + 1)) →
        ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        c.nreg (s + 2) = 0 → ∀ σb, σb ≤ 1 → GoodAt E reg (c.nreg (s + 1)) σb →
          c'.nreg 81007 = 1) ∧
      c'.nreg (s + 5) ≤ 1 ∧
      (c'.nreg (s + 5) = 1 → c.nreg s = 1 ∧ InRange c₀ (c.nreg (s + 1)) ∧ c.nreg 81007 = 0) ∧
      (c.nreg s = 1 → InRange c₀ (c.nreg (s + 1)) → c.nreg 81007 = 0 →
        ∃ ct ct' : Config, TOut E ct ct' ∧ ct.nreg 81060 = c.nreg (s + 1) ∧
        ct.nreg 81061 = c.nreg (s + 2) ∧ ct.nreg 81063 = σ ∧
        c'.nreg (s + 3) = ct'.nreg 83012 ∧ c'.nreg (s + 4) = ct'.nreg 83013 ∧
        (c'.nreg (s + 5) = 1 ↔ (ct'.nreg 83010 = 1 ∧ ct'.nreg 83011 = 1 ∧
          (0 < ct'.nreg 83013 ∨ c₀.nreg 81021 ≤ ct'.nreg 83012))) ∧
        (ct'.nreg 81007 = 1 → c'.nreg 81007 = 1)) ∧
      c'.nreg (s + 6) ≤ 1 ∧
      (c'.nreg (s + 5) = 1 → (0 < c.nreg 81141 ∨ c₀.nreg 81021 ≤ c.nreg 81140) →
        (c'.nreg (s + 6) = 1 ↔ (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ =
          E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ ∨
        sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
          (E.M.key E.P.sheared ⟨c'.nreg (s + 3), c'.nreg (s + 4)⟩)
          (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩))))) := by
  obtain ⟨hs1'⟩ := hs
  have k0 := k0_of hE hI
  have i21 : ∀ c' : Config, FInv E.W c₀ c' → c'.nreg 81021 = c₀.nreg 81021 := fun c' h =>
    auto h.hin
  have i25 : ∀ c' : Config, FInv E.W c₀ c' → c'.nreg 81025 = c₀.nreg 81025 := fun c' h =>
    auto h.hin
  by_cases a0 : c.nreg 81011 < c.nreg s
  swap
  · exact (FRS.ifF a0 (FRS.skip (K := 0) hI ⟨hw, by omega, id, by grind⟩)).mono
      (by unfold etK; omega) fun _ h => h
  refine (FRS.ifT a0 ?_).mono (K := erK E + 33093) (by unfold etK; omega) fun _ h => h
  -- the tests
  refine (FRS.seq (K₂ := 33087) (show FRS B E.P E.W c₀ (.ifLtN (s + 1) 81021 .skip
      (.ifLtN (s + 1) 81025 (endRun s σ E.sT) .skip)) c (erK E + 4) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ RunW s q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (InRange c₀ (c.nreg (s + 1)) →
        ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        c.nreg (s + 2) = 0 → ∀ σb, σb ≤ 1 → GoodAt E reg (c.nreg (s + 1)) σb →
          c'.nreg 81007 = 1) ∧
      c'.nreg (s + 5) ≤ 1 ∧
      (c'.nreg (s + 5) = 1 → InRange c₀ (c.nreg (s + 1)) ∧ c.nreg 81007 = 0) ∧
      (InRange c₀ (c.nreg (s + 1)) → c.nreg 81007 = 0 →
        ∃ ct ct' : Config, TOut E ct ct' ∧ ct.nreg 81060 = c.nreg (s + 1) ∧
        ct.nreg 81061 = c.nreg (s + 2) ∧ ct.nreg 81063 = σ ∧
        c'.nreg (s + 3) = ct'.nreg 83012 ∧ c'.nreg (s + 4) = ct'.nreg 83013 ∧
        (c'.nreg (s + 5) = 1 ↔ (ct'.nreg 83010 = 1 ∧ ct'.nreg 83011 = 1 ∧
          (0 < ct'.nreg 83013 ∨ c₀.nreg 81021 ≤ ct'.nreg 83012))) ∧
        (ct'.nreg 81007 = 1 → c'.nreg 81007 = 1))) by
      have out : ¬ InRange c₀ (c.nreg (s + 1)) → FRS B E.P E.W c₀ .skip c 0 (fun c' => FWin E c' ∧
          (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ RunW s q) ∧
          (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
          (InRange c₀ (c.nreg (s + 1)) →
            ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
            c.nreg (s + 2) = 0 → ∀ σb, σb ≤ 1 → GoodAt E reg (c.nreg (s + 1)) σb →
              c'.nreg 81007 = 1) ∧
          c'.nreg (s + 5) ≤ 1 ∧
          (c'.nreg (s + 5) = 1 → InRange c₀ (c.nreg (s + 1)) ∧ c.nreg 81007 = 0) ∧
          (InRange c₀ (c.nreg (s + 1)) → c.nreg 81007 = 0 →
            ∃ ct ct' : Config, TOut E ct ct' ∧ ct.nreg 81060 = c.nreg (s + 1) ∧
            ct.nreg 81061 = c.nreg (s + 2) ∧ ct.nreg 81063 = σ ∧
            c'.nreg (s + 3) = ct'.nreg 83012 ∧ c'.nreg (s + 4) = ct'.nreg 83013 ∧
            (c'.nreg (s + 5) = 1 ↔ (ct'.nreg 83010 = 1 ∧ ct'.nreg 83011 = 1 ∧
              (0 < ct'.nreg 83013 ∨ c₀.nreg 81021 ≤ ct'.nreg 83012))) ∧
            (ct'.nreg 81007 = 1 → c'.nreg 81007 = 1))) := fun hn =>
        FRS.skip hI ⟨hw, by omega, id, by grind⟩
      by_cases r1 : c.nreg (s + 1) < c.nreg 81021
      · exact auto (FRS.ifT r1 (out fun h => by grind [InRange])).mono
      refine (FRS.ifF r1 ?_).mono le_rfl fun _ h => h
      by_cases r2 : c.nreg (s + 1) < c.nreg 81025
      swap
      · exact auto (FRS.ifF r2 (out fun h => by grind [InRange])).mono
      have hr : InRange c₀ (c.nreg (s + 1)) :=
        ⟨by grind, by grind⟩
      refine (FRS.ifT r2 ((auto endRun_fs hE hB hBT hI hw _ hσ h5 (hcand (by omega) hr)
        _ (by unfold etK at hroom; omega)).mono le_rfl
        fun c' ⟨w', f', m', g', v', v1', t'⟩ => ⟨w', f', m', fun _ => g', v',
          by grind, fun _ hz => by have := t' hz; rw [i21 c hI] at this; omega⟩)).mono
        (by omega) fun _ h => h) fun c₁ hI₁ hA₁ ⟨w₁, f₁, m₁, g₁, v₁, vv₁, t₁⟩ => ?_).mono
    (by omega) fun _ h => h
  have e1 : c₁.nreg (s + 1) = c.nreg (s + 1) := by grind
  have e2 : c₁.nreg (s + 2) = c.nreg (s + 2) := by grind
  have e40 : c₁.nreg 81140 = c.nreg 81140 := f₁ _ (by omega) (by omega)
    (by unfold RunW VertW; omega)
  have e41 : c₁.nreg 81141 = c.nreg 81141 := f₁ _ (by omega) (by omega)
    (by unfold RunW VertW; omega)
  obtain ⟨reg₀, hreg₀⟩ := nfregs_of hE
  refine (auto endSd_fs hE hB hI₁ _ v₁ (fun h => by
        obtain ⟨hr, -⟩ := vv₁ h
        have hc := auto hcand _ hr 0
        rw [e1, e2]
        exact posG_of_vlo hE hI hc.1 hc.2.1 (Or.inr (by rw [i21 c hI]; exact hr.1))) (fun h => by
        obtain ⟨hr, hz⟩ := vv₁ h
        obtain ⟨ct, ct', hT, -, -, -, h3, h4, hv, -⟩ := t₁ hr hz
        obtain ⟨b10, b11, b12⟩ := hv.1 h
        obtain_hex
        rw [h3, h4]
        exact auto posG_of_vlo) _
    (by
      have h' : c.nreg ALLOC + (erK E + 33095) ≤ E.W := hroom
      linarith)).mono le_rfl fun c' ⟨u6, us, uf⟩ => ?_
  have back : agreesOn q c' c₁, 81011 ≤ q → q < 83000 → ¬ SdW s q := by grind
  have b5 : c'.nreg (s + 5) = c₁.nreg (s + 5) := back _ (by omega) (by omega)
    (by grind)
  have b3 : c'.nreg (s + 3) = c₁.nreg (s + 3) := back _ (by omega) (by omega)
    (by grind)
  have b4 : c'.nreg (s + 4) = c₁.nreg (s + 4) := back _ (by omega) (by omega)
    (by grind)
  have bf7 : c'.nreg 81007 = c₁.nreg 81007 := by grind
  refine ⟨w₁.congr' fun q a b =>
      uf q (by omega) (by omega) (by unfold SdW KeyW; omega), by grind, by grind,
    (by grind),
    by omega, by grind, fun _ hr hz => ?_, u6,
    fun h hj => ?_⟩
  all_goals grind
