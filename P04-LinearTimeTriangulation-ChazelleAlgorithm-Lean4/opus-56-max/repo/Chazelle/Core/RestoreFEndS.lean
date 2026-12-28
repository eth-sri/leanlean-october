module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFBits
public import Chazelle.Core.RestoreFEndT

/-!
# WP-E, the search on the RAM (`FindOK`), part 12: the side bit of an end

`endSd s`: when the first test at the end was valid (`s + 5`), `s + 6 := [aⱼ = kE ∨ aⱼ ∈ (kE, kF)]`
for the host keys `kE` of the end `(s + 1, s + 2)`, `kF` of the far position `(s + 3, s + 4)`
and `aⱼ` of the start `(81140, 81141)` of the target arc (`81190 … 81195` scratch).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideInArc)

variable {e h s : ℕ} {B : Finset ℕ}

variable {E : FEnv} {c₀ c : Config}

section
variable (hE : FGood E c₀)
include hE

/-- A host position the comparisons accept: in range, proper, and not a box vertex. -/
theorem posG_of_vlo (hI : FInv E.W c₀ c) (he : e < E.M.W.n)
    (hp : E.M.ProperPos E.P.sheared E.P.n ⟨e, h⟩) (hv : 0 < h ∨ c.nreg 81021 ≤ e) :
    E.M.PosG E.P.sheared E.P.n ⟨e, h⟩ := by
  refine ⟨he, hp, fun C hM h0 => ?_⟩
  have := hE.vlo6 C hM
  rw [auto hI.hin] at hv
  grind

/-- The comparisons of the side bit. -/
def endSdC (s : ℕ) : Stmt :=
  cmpM 81190 (s + 1) (s + 2) (s + 3) (s + 4) ;; cmpM 81192 (s + 1) (s + 2) 81140 81141 ;;
    cmpM 81194 81140 81141 (s + 3) (s + 4) ;; side3 (s + 6) 81190 81192 81194 ;;
      eqor (s + 6) 81192 81193

/-- **The side bit of an end.** -/
def endSd (s : ℕ) : Stmt :=
  Stmt.block [.constN (s + 6) 0] ;;
    .ifLtN 81011 (s + 5) (.ifLtN 81011 81141 (endSdC s) (.ifLtN 81140 81021 .skip (endSdC s)))
      .skip

/-- The registers `endSd` writes. -/
def SdW (s q : ℕ) : Prop := KeyW q ∨ q = s + 6 ∨ (81190 ≤ q ∧ q ≤ 81195)

attribute [grind =] SdW

theorem endSdC_fs (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hs : 81150 ≤ s ∧ s + 9 < 81190)
    (hxE : E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
    (hxF : E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
    (hxJ : E.M.PosG E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hroom : c.nreg ALLOC + 33080 ≤ E.W) :
    FRS B E.P E.W c₀ (endSdC s) c 33080 (fun c' =>
      BitIs c' (s + 6) (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ =
          E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ ∨
        sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
          (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
          (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩)) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ SdW s q) := by
  obtain ⟨hs1⟩ := hs
  set kE := E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩
  set kF := E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩
  set kJ := E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩
  have nk : ∀ q, 81100 ≤ q → q < 82000 → ¬ KeyW q := by grind
  have ir : ∀ q, 81100 ≤ q → q < 82000 → InR q := by grind
  refine (FRS.seq (K₂ := 22058) (auto cmpM_fs)
    fun c₁ hI₁ hA₁ ⟨b0, b1, f₁⟩ => ?_).mono (by omega) fun _ h => h
  have g₁ : agreesOn q c₁ c, 81100 ≤ q → q < 81190 := fun q h1 h2 =>
    auto f₁ q
  have j₁ : agreesOn q c₁ c, q = 81140 ∨ q = 81141 := by grind
  refine (FRS.seq (K₂ := 11036) (cmpM_fs hE hB hI₁ (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind)
    (by grind)
    (by grind) (by omega))
    fun c₂ hI₂ hA₂ ⟨b2, b3, f₂⟩ => ?_).mono (by omega) fun _ h => h
  rw [g₁ (s + 1) (by omega) (by omega), g₁ (s + 2) (by omega) (by omega), j₁ 81140 (Or.inl rfl),
    j₁ 81141 (Or.inr rfl)] at b2 b3
  have g₂ : agreesOn q c₂ c, 81100 ≤ q → q < 81190 := fun q h1 h2 => by
    rw [f₂ q (by omega) (by omega) (by grind) (by omega) (by omega), g₁ q h1 h2]
  refine (FRS.seq (K₂ := 14) (cmpM_fs hE hB hI₂ (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind) (by grind)
    (by grind) (by grind)
    (by grind)
    (by grind) (by omega))
    fun c₃ hI₃ hA₃ ⟨b4, b5, f₃⟩ => ?_).mono (by omega) fun _ h => h
  rw [g₂ 81140 (by omega) (by omega), g₂ 81141 (by omega) (by omega),
    g₂ (s + 3) (by omega) (by omega), g₂ (s + 4) (by omega) (by omega)] at b4 b5
  have p3 : agreesOn q c₃ c₂, 81190 ≤ q → q ≤ 81193 := fun q h1 h2 =>
    f₃ q (by omega) (by omega) (by grind) (by omega) (by omega)
  have b0' : BitIs c₃ 81190 (kE < kF) := b0.of_eq (by grind)
  have b2' : BitIs c₃ 81192 (kE < kJ) := b2.of_eq (by grind)
  have b3' : BitIs c₃ 81193 (kJ < kE) := b3.of_eq (by grind)
  refine (FRS.seq (K₂ := 5) (side3_fs hE hB hI₃ (by grind) (by omega)
    (by omega) (by omega) (by omega) b0' b2' b4) fun c₄ hI₄ hA₄ ⟨b6, f₄⟩ => ?_).mono
    (by omega) fun _ h => h
  refine (auto eqor_fs hE hB hI₄ _ b6
    (b2'.of_eq (auto f₄)) (b3'.of_eq (auto f₄))).mono le_rfl
    fun c₅ ⟨b7, f₅⟩ => ⟨b7.congr ?_, fun q h1 h2 hq => ?_⟩
  · rw [sideInArc_iff']
    constructor
    · rintro (h | ⟨h1⟩)
      all_goals grind
    · rintro (h | h)
      all_goals grind
  · have hk : ¬ KeyW q := by grind
    rw [auto f₅ q, auto f₄ q, auto f₃ q,
      auto f₂ q, auto f₁ q]

/-- **The side bit of an end** as a run step (guarded by the validity bit and a check that the
target arc's start is a position the comparisons accept). -/
theorem endSd_fs (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hs : 81150 ≤ s ∧ s + 9 < 81190) (h5 : c.nreg (s + 5) ≤ 1)
    (hxE : c.nreg (s + 5) = 1 → E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
    (hxF : c.nreg (s + 5) = 1 → E.M.PosG E.P.sheared E.P.n ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
    (hJ : c.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hroom : c.nreg ALLOC + 33087 ≤ E.W) :
    FRS B E.P E.W c₀ (endSd s) c 33087 (fun c' => c'.nreg (s + 6) ≤ 1 ∧
      (c.nreg (s + 5) = 1 → (0 < c.nreg 81141 ∨ c.nreg 81021 ≤ c.nreg 81140) →
        (c'.nreg (s + 6) = 1 ↔ (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ =
          E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ ∨
        sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
          (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
          (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩)))) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ SdW s q) := by
  obtain ⟨hs1⟩ := hs
  refine (FRS.seq (K₂ := 33086) (auto setR_fs hB hI _ (Nat.zero_le _))
    fun c₁ hI₁ hA₁ ⟨v₁, f₁⟩ => ?_).mono (by omega) fun _ h => h
  have k0 := k0_of hE hI₁
  have g := f₁
  have fin : ∀ c' : Config, (agreesOn q c' c₁, 80000 ≤ q → q < 90000 → ¬ SdW s q) →
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ SdW s q :=
    by grind
  have run : c.nreg (s + 5) = 1 → (0 < c.nreg 81141 ∨ c.nreg 81021 ≤ c.nreg 81140) →
      FRS B E.P E.W c₀ (endSdC s) c₁ 33080 (fun c' => c'.nreg (s + 6) ≤ 1 ∧
      (c.nreg (s + 5) = 1 → (0 < c.nreg 81141 ∨ c.nreg 81021 ≤ c.nreg 81140) →
        (c'.nreg (s + 6) = 1 ↔ (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ =
          E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ ∨
        sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
          (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
          (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩)))) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ SdW s q) := by
    intro h5' hv
    have_r1
    have r40 := auto g 81140
    have r41 := auto g 81141
    have hJ' :=
      posG_of_vlo hE hI hJ.1 hJ.2 hv
    refine (endSdC_fs hE hB hI₁ (by omega) (by grind)
      (by grind) (by grind)
      (by omega)).mono le_rfl
      (by grind [BitIs])
  have skip0 : ¬ (c.nreg (s + 5) = 1 ∧ (0 < c.nreg 81141 ∨ c.nreg 81021 ≤ c.nreg 81140)) →
      FRS B E.P E.W c₀ .skip c₁ 0 (fun c' => c'.nreg (s + 6) ≤ 1 ∧
      (c.nreg (s + 5) = 1 → (0 < c.nreg 81141 ∨ c.nreg 81021 ≤ c.nreg 81140) →
        (c'.nreg (s + 6) = 1 ↔ (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ =
          E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩ ∨
        sideInArc (E.M.key E.P.sheared ⟨c.nreg (s + 1), c.nreg (s + 2)⟩)
          (E.M.key E.P.sheared ⟨c.nreg (s + 3), c.nreg (s + 4)⟩)
          (E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩)))) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ SdW s q) := fun hn =>
    FRS.skip hI₁ ⟨by omega, by omega, by grind⟩
  have q5 := auto g (s + 5)
  have q40 := auto g 81140
  have q41 := auto g 81141
  have q21 : c₁.nreg 81021 = c.nreg 81021 := by grind
  by_cases a1 : c₁.nreg 81011 < c₁.nreg (s + 5)
  · refine_ifT_2
    by_cases a2 : c₁.nreg 81011 < c₁.nreg 81141
    · exact auto (FRS.ifT a2 (auto run _ (Or.inl (by rw [k0, q41] at a2; exact a2)))).mono
    refine (FRS.ifF a2 ?_).mono (K := 33084) (by omega) fun _ h => h
    by_cases a3 : c₁.nreg 81140 < c₁.nreg 81021
    · exact auto (FRS.ifT a3 (skip0 fun ⟨_, h⟩ => by
        omega)).mono
    · exact auto (FRS.ifF a3 (auto run _ (auto Or.inr))).mono _
        fun _ h => h
  · exact auto (FRS.ifF a1 (skip0 fun ⟨h, _⟩ => by omega)).mono
