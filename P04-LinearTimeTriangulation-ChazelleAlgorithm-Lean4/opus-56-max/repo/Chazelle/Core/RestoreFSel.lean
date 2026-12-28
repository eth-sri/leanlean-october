module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFWit

/-!
# WP-E, the search on the RAM (`FindOK`), part 16: choosing the witness offset

`wsel`: try the offsets `u = 1`, then `p_A - g' + 1` (if the left end is in the stretch), then
`p_B - g' + 1` (if the right end is), stopping at the first that passes `wcand` (`81181`, the
offset in `81180`, its piece-chain vertex in `81183`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs
open Chazelle.Chain (sideInArc)

variable {c' : Config} {u s p : ℕ} {B : Finset ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- Try the offset `p - g' + 1` of the end `s` (edge register `p`) if it is in the stretch. -/
def wTry (s p : ℕ) : Stmt :=
  .ifLtN 81011 81181 .skip (.ifLtN 81011 s
    (Stmt.block [.subN 81180 p 81131, .addN 81180 81180 81012] ;; wcand) .skip)

/-- **The witness selection.** -/
def wsel : Stmt :=
  Stmt.block [.constN 81180 1] ;; wcand ;; wTry 81160 81153 ;; wTry 81170 81154

/-- The registers the witness selection writes. -/
def WsW (q : ℕ) : Prop := KeyW q ∨ (81180 ≤ q ∧ q ≤ 81199)

attribute [grind =] WsW

/-- The candidate condition depends only on the registers it reads. -/
theorem WCand.congr (h : agreesOn q c' c, ¬ WsW q → 81100 ≤ q → q < 81200)
 : WCand E c₀ c' u ↔ WCand E c₀ c u := by
  grind [WCand, GAt]


/-- The invariant of the witness selection, relative to the start `c`. -/
def WsInv (E : FEnv) (c₀ c c' : Config) : Prop :=
  c'.nreg 81181 ≤ 1 ∧ (c'.nreg 81181 = 1 → WCand E c₀ c (c'.nreg 81180) ∧
    c'.nreg 81183 = c.nreg 81131 + c'.nreg 81180) ∧
  (agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ WsW q) ∧ 1 ≤ c'.nreg 81180

theorem EndOK.congr {c : Config} (h : EndOK E c s)
    (he : ∀ j, j ≤ 6 → c'.nreg (s + j) = c.nreg (s + j)) : EndOK E c' s := by
  have e0 := auto he 0
  grind [EndOK]

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c') (hA : EndOK E c 81160)
  (hBo : EndOK E c 81170)
include hE hB hI hA hBo

theorem wcand_inv
    (hfr : agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ WsW q)
    (hg : c.nreg 81130 < E.M.W.n) (hun : c'.nreg 81180 < E.M.W.n)
    (hu' : c.nreg 81131 + c'.nreg 81180 ≤ E.W) (hu1 : 1 ≤ c'.nreg 81180)
    (hroom : c'.nreg ALLOC + wcK ≤ E.W) :
    FRS B E.P E.W c₀ wcand c' wcK (fun c'' => WsInv E c₀ c c'' ∧
      (WCand E c₀ c (c'.nreg 81180) → c''.nreg 81181 = 1) ∧ c''.nreg 81180 = c'.nreg 81180) := by
  refine (auto wcand_fs hE hB hI ((auto hA.congr)) (auto hBo.congr)).mono le_rfl fun c'' ⟨b, e83, f⟩ => ?_
  have u80 : c''.nreg 81180 = c'.nreg 81180 := by grind
  refine ⟨⟨b.1, fun h => ⟨by rw [u80]; exact (WCand.congr (by grind)).1 (b.2.1 h), by
    grind⟩,
    fun q a b' hq => ?_, by omega⟩, fun h => b.2.2 ((WCand.congr (by grind)).2 h), u80⟩
  rw [f q a b' fun h => hq (h.elim Or.inl fun h' => Or.inr ⟨by omega, h'.2⟩), auto hfr q]

/-- **One try.** -/
theorem wTry_fs
    (hv : WsInv E c₀ c c') (hsp : (s = 81160 ∧ p = 81153) ∨ (s = 81170 ∧ p = 81154))
    (hg : c.nreg 81130 < E.M.W.n) (hL : c.nreg 81132 < E.M.W.n)
    (hgL : c.nreg 81131 + c.nreg 81132 ≤ E.W)
    (hp : c.nreg s = 1 → c.nreg 81131 ≤ c.nreg p ∧ c.nreg p - c.nreg 81131 < c.nreg 81132)
    (hroom : c'.nreg ALLOC + wcK + 6 ≤ E.W) :
    FRS B E.P E.W c₀ (wTry s p) c' (wcK + 6) (fun c'' => WsInv E c₀ c c'' ∧
      (c'.nreg 81181 = 1 → c''.nreg 81181 = 1) ∧
      (c.nreg s = 1 → WCand E c₀ c (c.nreg p - c.nreg 81131 + 1) → c''.nreg 81181 = 1)) := by
  have k0 := k0_of hE hI
  obtain ⟨v1, v2, v3, v4⟩ := hv
  have fr : agreesOn q c' c, ¬ WsW q → 81100 ≤ q → q < 81200 := by grind
  have es := auto fr s (by unfold WsW KeyW; omega)
  have ep := auto fr p (by unfold WsW KeyW; omega)
  have hs1 : c.nreg s ≤ 1 := by rcases hsp with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [hA.1, hBo.1]
  by_cases a1 : c'.nreg 81011 < c'.nreg 81181
  · exact auto (FRS.ifT a1 (FRS.skip (K := 0) hI ⟨⟨v1, v2, v3, v4⟩, id, by omega⟩)).mono _
      fun _ h => h
  refine_ifF_2
  have h0 : c'.nreg 81181 = 0 := by omega
  by_cases a2 : c'.nreg 81011 < c'.nreg s
  swap
  · exact auto (FRS.ifF a2 (FRS.skip (K := 0) hI ⟨⟨v1, v2, v3, v4⟩, fun h => by omega,
      fun h => by omega⟩)).mono _ fun _ h => h
  refine (FRS.ifT a2 ?_).mono (K := wcK + 4) (by omega) fun _ h => h
  obtain ⟨hp1⟩ := auto hp
  have k1 : c'.nreg 81012 = 1 := by rw [auto hI.hin, hE.k1]
  refine FRS.seq (K₂ := wcK) (FRS.block hB _ hI (by
      simp only [okB, okI, regI, upd]
      grind)) fun c₁ hI₁ hA₁ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c'.nmem [.subN 81180 p 81131, .addN 81180 81180 81012]
      c'.nreg q := fun q => by rw [h₁]
  have u80 : c₁.nreg 81180 = c.nreg p - c.nreg 81131 + 1 := by
    rw [e₁]; simp [regB, regI, upd, k1, ep, show c'.nreg 81131 = c.nreg 81131 by grind]
  have f₁ : keeps c₁ c' [81180] := fun q hq => by
    rw_e₁_3
  refine auto (auto wcand_inv).mono

end

/-- The cost bound of `wsel`. -/
def wsK : ℕ := 3 * wcK + 20

attribute [grind =] wsK

theorem wsel_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
    (hA : EndOK E c 81160) (hBo : EndOK E c 81170) (hg : c.nreg 81130 < E.M.W.n)
    (hL : c.nreg 81132 < E.M.W.n) (hgL : c.nreg 81131 + c.nreg 81132 ≤ E.W)
    (hL0 : 0 < c.nreg 81132)
    (hpA : c.nreg 81160 = 1 → c.nreg 81131 ≤ c.nreg 81153 ∧ c.nreg 81153 - c.nreg 81131 < c.nreg 81132)
    (hpB : c.nreg 81170 = 1 → c.nreg 81131 ≤ c.nreg 81154 ∧ c.nreg 81154 - c.nreg 81131 < c.nreg 81132)
    (hroom : c.nreg ALLOC + wsK ≤ E.W) :
    FRS B E.P E.W c₀ wsel c wsK (fun c' => c'.nreg 81181 ≤ 1 ∧
      (c'.nreg 81181 = 1 → WCand E c₀ c (c'.nreg 81180) ∧
        c'.nreg 81183 = c.nreg 81131 + c'.nreg 81180 ∧ 1 ≤ c'.nreg 81180) ∧
      ((WCand E c₀ c 1 ∨
        (c.nreg 81160 = 1 ∧ WCand E c₀ c (c.nreg 81153 - c.nreg 81131 + 1)) ∨
        (c.nreg 81170 = 1 ∧ WCand E c₀ c (c.nreg 81154 - c.nreg 81131 + 1))) →
          c'.nreg 81181 = 1) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ WsW q) := by
  refine (FRS.seq (K₂ := 3 * wcK + 12) (setR_fs hB hI (by grind) (by omega))
    fun c₁ hI₁ hA₁ ⟨v₁, f₁⟩ => ?_).mono (by grind) fun _ h => h
  refine (FRS.seq (K₂ := 2 * wcK + 12) (wcand_inv hE hB hI₁ hA hBo (by grind) hg (by omega)
    (by omega) (by omega) (by grind))
    fun c₂ hI₂ hA₂ ⟨iv₂, hw₂, _⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := wcK + 6) (auto wTry_fs hE hB hI₂ hA hBo iv₂ (Or.inl ⟨rfl, rfl⟩)) fun c₃ hI₃ hA₃ ⟨iv₃, m₃, t₃⟩ => ?_).mono (by omega)
    fun _ h => h
  refine (auto wTry_fs hE hB hI₃ hA hBo iv₃ ((by omega)) hg hL hgL hpB).mono le_rfl fun c₄ ⟨iv₄, m₄, t₄⟩ => ?_
  grind [WsInv]
