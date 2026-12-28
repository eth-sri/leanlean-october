module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFLt
public import Chazelle.Core.RestoreFVert

/-!
# WP-E, the search on the RAM (`FindOK`), part 9: the ends of a node chord

Stretch registers: `81130` the host base vertex `g`, `81131` the piece-chain base vertex `g'`,
`81132` the length `L`, `81133` the piece chain's descriptor, `81134` its normal form, `81135`
`g' + L`.  Node registers: `81152` the height vertex `h` of the chord, `81153`/`81154` its left and
right walk edges, `81155 = h + 1`.

For an end in the walk edge register `p`, with result slot `s` (`81160` left, `81170` right):

* `endPre s p`: `s + 7 := [0 < param]` (piece-chain keys of `(p, 0)` and `(p, h + 1)`), and
  `s := [g' ≤ p < g' + L ∧ (g' < p ∨ 0 < param)]` (the end is strictly inside the stretch).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {B : Finset ℕ} {r v s p : ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- A scratch register of the search outside the candidate and the test's registers. -/
def SReg (r : ℕ) : Prop := 81028 ≤ r ∧ r < 83000

attribute [grind =] SReg

/-- **Setting a scratch register.** -/
theorem setR_fs (hB : dBands ⊆ B) (hI : FInv E.W c₀ c) (hr : SReg r)
    (hv : v ≤ E.W) :
    FRS B E.P E.W c₀ (Stmt.block [.constN r v]) c 1 (fun c' => c'.nreg r = v ∧
      keeps c' c [r]) := by
  refine (FRS.block hB _ hI (by
      simp only [okB, okI]; grind)).mono (by simp) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem [.constN r v] c.nreg q := fun q => by rw [h']
  exact ⟨by rw [e']; simp [regB, regI, upd], fun q hq => by rw [e']; simp [regB, regI, upd, hq]⟩

/-- The host edge and height code of an end strictly inside the stretch. -/
def endMap (s p : ℕ) : Stmt :=
  Stmt.block [.subN (s + 1) p 81131, .subN (s + 9) 81017 81130] ;;
    .ifLtN (s + 1) (s + 9) (Stmt.block [.addN (s + 1) (s + 1) 81130])
      (Stmt.block [.subN (s + 1) (s + 1) (s + 9)]) ;;
      Stmt.block [.constN (s + 2) 0] ;;
        .ifLtN 81011 (s + 7) (Stmt.block [.copyN (s + 2) 81155]) .skip

/-- **The host position of an end.** -/
theorem endMap_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hs : SReg s) (hs9 : SReg (s + 9)) (_hp1 : p ≠ s + 1) (_hp9 : p ≠ s + 9)
    (hsF : ∀ q, FFix q → q ≠ s + 1 ∧ q ≠ s + 2 ∧ q ≠ s + 9) (h7 : s + 7 ≠ s + 2)
    (h71 : s + 7 ≠ s + 1) (h79 : s + 7 ≠ s + 9) (h1 : s + 1 ≠ 81130) (h9 : s + 9 ≠ 81130)
    (h55 : 81155 ≠ s + 1 ∧ 81155 ≠ s + 2 ∧ 81155 ≠ s + 9)
    (hp : c.nreg 81131 ≤ c.nreg p) (hg : c.nreg 81130 < E.M.W.n)
    (hd : c.nreg p - c.nreg 81131 < E.M.W.n) :
    FRS B E.P E.W c₀ (endMap s p) c 10 (fun c' =>
      c'.nreg (s + 1) = (c.nreg 81130 + (c.nreg p - c.nreg 81131)) % E.M.W.n ∧
      (c.nreg (s + 7) = 1 → c'.nreg (s + 2) = c.nreg 81155) ∧
      (c.nreg (s + 7) = 0 → c'.nreg (s + 2) = 0) ∧
      agreesOn q c' c, q ≠ s + 1 → q ≠ s + 2 → q ≠ s + 9) := by
  unfold SReg at hs hs9
  set n := E.M.W.n with hn
  have fx : ∀ c', FInv E.W c₀ c' → c'.nreg 81017 = n ∧ c'.nreg 81011 = 0 :=
    fun c' hI' => ⟨by rw [auto hI'.hin, hE.wn],
      by rw [auto hI'.hin, hE.k0]⟩
  obtain ⟨n17, k0⟩ := fx c hI
  have h17 : s + 1 ≠ 81017 := by omega
  have h17' : s + 9 ≠ 81017 := by omega
  refine FRS.seq (K₂ := 8) (FRS.block hB _ hI (by
      simp only [okB, okI]
      grind)) fun c₁ hI₁ _ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.subN (s + 1) p 81131, .subN (s + 9) 81017 81130]
      c.nreg q := fun q => by rw [h₁]
  have v1 : c₁.nreg (s + 1) = c.nreg p - c.nreg 81131 := by
    rw [e₁]; simp [regB, regI, upd]
  have v9 : c₁.nreg (s + 9) = n - c.nreg 81130 := by
    rw [e₁]; simp [regB, regI, upd, n17, show s ≠ 81016 by omega, show s ≠ 81129 by omega]
  have f₁ : agreesOn q c₁ c, q ≠ s + 1 → q ≠ s + 9 := fun q h1 h2 => by
    rw_e₁
  refine FRS.seq (K₂ := 5) (show FRS B E.P E.W c₀ (.ifLtN (s + 1) (s + 9) (Stmt.block [.addN (s + 1) (s + 1) 81130])
      (Stmt.block [.subN (s + 1) (s + 1) (s + 9)])) c₁ 3 (fun c' =>
        c'.nreg (s + 1) = (c.nreg 81130 + (c.nreg p - c.nreg 81131)) % n ∧
        agreesOn q c' c₁, q ≠ s + 1) by
      by_cases hc : c₁.nreg (s + 1) < c₁.nreg (s + 9)
      · refine (FRS.ifT hc ((FRS.block hB _ hI₁ (by
            refine ⟨⟨by grind, ?_⟩, trivial⟩
            have := hI₁.hw.1 81017
            grind)))).mono (by simp) fun c' h' => ?_
        have e' : ∀ q, c'.nreg q = regB c₁.nmem [.addN (s + 1) (s + 1) 81130] c₁.nreg q :=
          fun q => by rw [h']
        refine_q
        rw [v1, f₁ 81130 (Ne.symm h1) (Ne.symm h9), auto Nat.mod_eq_of_lt]; omega
      · refine (FRS.ifF hc ((FRS.block hB _ hI₁ (by
            simp only [okB, okI]; grind)))).mono (by simp) fun c' h' => ?_
        have e' : ∀ q, c'.nreg q = regB c₁.nmem [.subN (s + 1) (s + 1) (s + 9)] c₁.nreg q :=
          fun q => by rw [h']
        refine_q
        rw [v1, v9] at hc ⊢
        rwd [show c.nreg 81130 + (c.nreg p - c.nreg 81131) =
          (c.nreg p - c.nreg 81131 - (n - c.nreg 81130)) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt]) fun c₂ hI₂ _ ⟨u1, g₂⟩ => ?_
  refine FRS.seq (K₂ := 4) (auto setR_fs hB hI₂ _ (Nat.zero_le _))
    fun c₃ hI₃ _ ⟨u2, g₃⟩ => ?_
  have g7 : c₃.nreg (s + 7) = c.nreg (s + 7) := by
    grind
  have g11 : c₃.nreg 81011 = 0 := by grind
  have fin : ∀ c' : Config, (agreesOn q c' c₃, q ≠ s + 2) →
      agreesOn q c' c, q ≠ s + 1 → q ≠ s + 2 → q ≠ s + 9 :=
    by grind
  by_cases hc : c₃.nreg 81011 < c₃.nreg (s + 7)
  · refine (FRS.ifT hc (FRS.block hB _ hI₃ (by
        simp only [okB, okI]; grind))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₃.nmem [.copyN (s + 2) 81155] c₃.nreg q :=
      fun q => by rw [h']
    have f' : agreesOn q c' c₃, q ≠ s + 2 := fun q hq => by
      rw_e_4
    refine ⟨by grind, fun _ => ?_, by omega, fin c' f'⟩
    rw_e
    grind
  · exact auto (FRS.ifF hc (FRS.skip (K := 0) hI₃ ⟨by rwd [g₃, u1],
      fun h1 => by omega, fun _ => u2, fin c₃ fun _ _ => rfl⟩)).mono
      _ fun _ h => h
