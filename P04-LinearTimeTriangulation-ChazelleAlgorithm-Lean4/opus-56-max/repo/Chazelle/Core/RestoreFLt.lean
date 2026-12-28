module

public import Chazelle.Auto
public import Chazelle.Core.RestoreFKey

/-!
# WP-E, the search on the RAM (`FindOK`), part 8: key comparisons into registers

* `cmpM r a b d e`: `r := [key x < key y]`, `r + 1 := [key y < key x]` for the positions
  `x = (a, b)`, `y = (d, e)` of the host model (`fKey`);
* `cmpA r a b d e`: the same for the chain model of the piece chain whose descriptor address is
  in `81133` (`keyCmp`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim

variable {r a b d e : ℕ} {B : Finset ℕ}

/-- **Host key comparison** into `r`, `r + 1`. -/
def cmpM (r a b d e : ℕ) : Stmt :=
  fKey a b d e ;; Stmt.block [.copyN r 50210, .copyN (r + 1) 50211]

/-- The setup of a comparison in the piece's chain model. -/
def cmpAL : List Instr := [.copyN 83020 81133, .constN 83022 0]

/-- **Piece-chain key comparison** into `r`, `r + 1`. -/
def cmpA (r a b d e : ℕ) : Stmt :=
  Stmt.block cmpAL ;; keyCmp a b d e ;;
    Stmt.block [.copyN r 50210, .copyN (r + 1) 50211]

variable {E : FEnv} {c₀ c : Config}

/-- The output registers of a comparison: band `bRestore`, scratch, not a key register. -/
def CmpR (r : ℕ) : Prop := 81028 ≤ r ∧ r + 1 < 83000

attribute [grind =] CmpR

theorem copy2 {c₁ : Config} (hr : CmpR r) (hI₁ : FInv E.W c₀ c₁)
    (hB : dBands ⊆ B) :
    FRS B E.P E.W c₀ (Stmt.block [.copyN r 50210, .copyN (r + 1) 50211]) c₁ 2 (fun c' =>
      c'.nreg r = c₁.nreg 50210 ∧ c'.nreg (r + 1) = c₁.nreg 50211 ∧
      agreesOn q c' c₁, q ≠ r → q ≠ r + 1) := by
  unfold CmpR at hr
  refine (FRS.block hB _ hI₁ (by
      simp only [okB, okI]
      grind)).mono (by simp) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c₁.nmem [.copyN r 50210, .copyN (r + 1) 50211] c₁.nreg q :=
    fun q => by rw [h']
  refine ⟨by rw [e']; simp [regB, regI, upd], by rw [e']; simp [regB, regI, upd,
      show 50211 ≠ r by omega], fun q h1 h2 => by rw [e']; simp [regB, regI, upd, h1, h2]⟩

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c) (hr : CmpR r) (ha : InR a)
  (hb : InR b) (hd : InR d) (he : InR e) (hka : ¬ KeyW a) (hkb : ¬ KeyW b) (hkd : ¬ KeyW d)
  (hke : ¬ KeyW e)
include hE hB hI hr ha hb hd he hka hkb hkd hke

/-- **Host key comparison** as a run step of the search. -/
theorem cmpM_fs
    (hx : E.M.PosG E.P.sheared E.P.n ⟨c.nreg a, c.nreg b⟩)
    (hy : E.M.PosG E.P.sheared E.P.n ⟨c.nreg d, c.nreg e⟩)
    (hroom : c.nreg ALLOC + 11022 ≤ E.W) :
    FRS B E.P E.W c₀ (cmpM r a b d e) c 11022 (fun c' =>
      BitIs c' r (E.M.key E.P.sheared ⟨c.nreg a, c.nreg b⟩ <
        E.M.key E.P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      BitIs c' (r + 1) (E.M.key E.P.sheared ⟨c.nreg d, c.nreg e⟩ <
        E.M.key E.P.sheared ⟨c.nreg a, c.nreg b⟩) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ r → q ≠ r + 1) := by
  refine FRS.seq (K₂ := 2) (auto fKey_fs) fun c₁ hI₁ _ ⟨b1, b2, f1⟩ => ?_
  refine (auto copy2).mono le_rfl (by grind [BitIs])

/-- **Piece-chain key comparison** as a run step of the search. -/
theorem cmpA_fs
    {H : Host} {Cα : Chain}
    (hwf : ChainWF E.P (c.nreg ALLOC) c.nmem (c.nreg 81133))
    (hC : ChainDescAt c.nmem (c.nreg 81133) E.P.sheared H Cα) (hWm : 2 * Cα.m + 7 ≤ E.W)
    (hx : PosOK Cα E.P.sheared E.P.n ⟨c.nreg a, c.nreg b⟩)
    (hy : PosOK Cα E.P.sheared E.P.n ⟨c.nreg d, c.nreg e⟩)
    (hroom : c.nreg ALLOC + 11010 ≤ E.W) :
    FRS B E.P E.W c₀ (cmpA r a b d e) c 11010 (fun c' =>
      BitIs c' r (Cα.model.key E.P.sheared ⟨c.nreg a, c.nreg b⟩ <
        Cα.model.key E.P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      BitIs c' (r + 1) (Cα.model.key E.P.sheared ⟨c.nreg d, c.nreg e⟩ <
        Cα.model.key E.P.sheared ⟨c.nreg a, c.nreg b⟩) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ r → q ≠ r + 1) := by
  refine FRS.seq (K₂ := 11008) (FRS.block hB _ hI (by
      simp only [cmpAL, okB, okI]
      grind)) fun c₁ hI₁ hA₁ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem cmpAL c.nreg q := fun q => by rw [h₁]
  have r20 : c₁.nreg 83020 = c.nreg 81133 := by rw [e₁]; simp [cmpAL, regB, regI, upd]
  have f₁ : keeps c₁ c [83020, 83022] := fun q h1 h2 => by
    rw [e₁]; simp [cmpAL, regB, regI, upd, h1, h2]
  have hA₁' : c₁.nreg ALLOC = c.nreg ALLOC := auto f₁
  have kf : agreesOn q c₁ c, ¬ KeyW q := fun q hq => by
    unfold KeyW at hq; exact auto f₁ q
  obtain ⟨c₂, k₂, ex, hk, b1, b2, hf⟩ := auto keyCmp_exec ha hb hd he hI₁.hw hE.hG hE.hWh
    _ (by rwa [show c₁.nmem = c.nmem by grind, r20]) (by rw [e₁]; simp [cmpAL, regB, regI, upd])
  have h8 : agreesOn q c₂ c₁, 80000 ≤ q → q < 90000 := fun q h1 h2 =>
    auto hf.1 q (by rw [band8 h1 h2]; simp [primBands, bRestore, bSign, bLocate])
  refine FRS.seq (K₂ := 2) (auto FRS.prim (Q := fun c' => c' = c₂) hB hI₁ ex hf le_rfl _ rfl)
    fun c₃ hI₃ _ h₃ => ?_
  subst h₃
  refine (auto copy2).mono le_rfl (by grind [BitIs])
