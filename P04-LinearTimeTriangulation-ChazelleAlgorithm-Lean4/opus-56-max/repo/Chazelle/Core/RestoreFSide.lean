module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFBits
public import Chazelle.Core.RestoreFRef
public import Chazelle.Core.ShotListFrame

/-!
# WP-E, the search on the RAM (`FindOK`), part 18: the side of the witness and the child

In the piece chain's keys (`cmpA`): `81106 := [κ(u) ∈ (kA, kB)]` for the witness vertex
`(81183, 0)` and the chord ends `A = (81153, 81155)`, `B = (81154, 81155)`;
`81107 := [kS = kA ∨ kS ∈ (kA, kB)]` for the reference arc start `S = (81108, 81109)`; then
`81150 := lo` (`81118`) if the two bits agree, else `hi` (`81119`).
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs SweepPrim
open Chazelle.Chain (sideInArc)

variable {A D A' r a b d e : ℕ} {H : Host} {Cα : Chain} {B : Finset ℕ}

variable {E : FEnv} {c₀ c : Config}

/-- A chain descriptor below the search's base allocator stays readable. -/
theorem chain_keep {P : Polygon} {m m' : ℕ → ℕ}
    (hwf : ChainWF P A m D) (hC : ChainDescAt m D P.sheared H Cα) (he : sameBelow A m' m)
 (hA : A ≤ A') : ChainDescAt m' D P.sheared H Cα ∧ ChainWF P A' m' D := by
  obtain ⟨-, -, hEb, -⟩ := hwf.2 H Cα hC
  have h5 := hwf.1
  exact ⟨auto ShotList.chainDescAt_copy,
    auto ShotList.chainWF_copy⟩

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
include hE hB hI

/-- **Piece-chain comparison** with the descriptor fixed below the base allocator. -/
theorem cmpA_fs₀
    (hr : CmpR r) (ha : InR a) (hb : InR b) (hd : InR d) (he : InR e)
    (hka : ¬ KeyW a) (hkb : ¬ KeyW b) (hkd : ¬ KeyW d) (hke : ¬ KeyW e)
    (hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c.nreg 81133))
    (hC : ChainDescAt c₀.nmem (c.nreg 81133) E.P.sheared H Cα) (hWm : 2 * Cα.m + 7 ≤ E.W)
    (hx : PosOK Cα E.P.sheared E.P.n ⟨c.nreg a, c.nreg b⟩)
    (hy : PosOK Cα E.P.sheared E.P.n ⟨c.nreg d, c.nreg e⟩)
    (hroom : c.nreg ALLOC + 11010 ≤ E.W) :
    FRS B E.P E.W c₀ (cmpA r a b d e) c 11010 (fun c' =>
      BitIs c' r (Cα.model.key E.P.sheared ⟨c.nreg a, c.nreg b⟩ <
        Cα.model.key E.P.sheared ⟨c.nreg d, c.nreg e⟩) ∧
      BitIs c' (r + 1) (Cα.model.key E.P.sheared ⟨c.nreg d, c.nreg e⟩ <
        Cα.model.key E.P.sheared ⟨c.nreg a, c.nreg b⟩) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ r → q ≠ r + 1) := by
  obtain ⟨hC', hwf'⟩ := chain_keep hwf hC (hI.hm) hI.hA
  exact auto cmpA_fs

/-- The side computations and the choice. -/
def sideCh : Stmt :=
  cmpA 81100 81153 81155 81154 81155 ;; cmpA 81102 81153 81155 81183 81011 ;;
    cmpA 81104 81183 81011 81154 81155 ;; side3 81106 81100 81102 81104 ;;
      cmpA 81110 81153 81155 81108 81109 ;; cmpA 81112 81108 81109 81154 81155 ;;
        side3 81107 81100 81110 81112 ;; eqor 81107 81110 81111 ;;
          xnorR 81114 81106 81107 ;;
            .ifLtN 81011 81114 (Stmt.block [.copyN 81150 81118])
              (Stmt.block [.copyN 81150 81119])

/-- The cost bound of `sideCh`. -/
def scK : ℕ := 5 * 11010 + 40

/-- The registers `sideCh` writes. -/
def ScW (q : ℕ) : Prop := KeyW q ∨ (81100 ≤ q ∧ q ≤ 81114) ∨ q = 81150

attribute [grind =] scK ScW

theorem sideCh_fs
    (hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c.nreg 81133))
    (hC : ChainDescAt c₀.nmem (c.nreg 81133) E.P.sheared H Cα) (hWm : 2 * Cα.m + 7 ≤ E.W)
    (hpA : PosOK Cα E.P.sheared E.P.n ⟨c.nreg 81153, c.nreg 81155⟩)
    (hpB : PosOK Cα E.P.sheared E.P.n ⟨c.nreg 81154, c.nreg 81155⟩)
    (hpU : PosOK Cα E.P.sheared E.P.n ⟨c.nreg 81183, 0⟩)
    (hpS : PosOK Cα E.P.sheared E.P.n ⟨c.nreg 81108, c.nreg 81109⟩)
    (hroom : c.nreg ALLOC + scK ≤ E.W) :
    FRS B E.P E.W c₀ sideCh c scK (fun c' =>
      let k := fun x => Cα.model.key E.P.sheared x
      let kA := k ⟨c.nreg 81153, c.nreg 81155⟩
      let kB := k ⟨c.nreg 81154, c.nreg 81155⟩
      let kU := k ⟨c.nreg 81183, 0⟩
      let kS := k ⟨c.nreg 81108, c.nreg 81109⟩
      ((sideInArc kA kB kU ↔ (kS = kA ∨ sideInArc kA kB kS)) → c'.nreg 81150 = c.nreg 81118) ∧
      (¬ (sideInArc kA kB kU ↔ (kS = kA ∨ sideInArc kA kB kS)) →
        c'.nreg 81150 = c.nreg 81119) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ ScW q) := by
  have_nk
  have ir : ∀ q, 81000 ≤ q → q < 82000 → InR q := by grind
  -- the registers read
  let Rd : ℕ → Prop := fun q => q = 81108 ∨ q = 81109 ∨ q = 81118 ∨ q = 81119 ∨ q = 81133 ∨
    q = 81153 ∨ q = 81154 ∨ q = 81155 ∨ q = 81183
  have keep : ∀ (c₁ c₂ : Config) r, (agreesOn q c₂ c₁, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ r →
      q ≠ r + 1) → 81100 ≤ r →
      (r + 1 ≤ 81107 ∨ (81110 ≤ r ∧ r + 1 ≤ 81114)) → agreesOn q c₂ c₁, Rd q := by
    intro c₁ c₂ r f h1 h2 q hq
    exact auto f q _ _ (nk q (by omega) (by omega))
  have keepb : ∀ (c₁ c₂) r, BitFr r c₁ c₂ → 81100 ≤ r → r ≤ 81114 →
      r ≠ 81108 → r ≠ 81109 → agreesOn q c₂ c₁, Rd q := by
    intro c₁ c₂ r f h1 h2 h3 h4 q hq
    simp only [Rd] at hq
    exact auto f q
  have mA := fun (c' : Config) (h : agreesOn q c' c, Rd q) =>
    show PosOK Cα E.P.sheared E.P.n ⟨c'.nreg 81153, c'.nreg 81155⟩ by
      rw [h 81153 (by simp [Rd]), h 81155 (by simp [Rd])]; exact hpA
  have mB := fun (c' : Config) (h : agreesOn q c' c, Rd q) =>
    show PosOK Cα E.P.sheared E.P.n ⟨c'.nreg 81154, c'.nreg 81155⟩ by
      rw [h 81154 (by simp [Rd]), h 81155 (by simp [Rd])]; exact hpB
  have mU := fun (c' : Config) (h : agreesOn q c' c, Rd q) (hI' : FInv E.W c₀ c') =>
    show PosOK Cα E.P.sheared E.P.n ⟨c'.nreg 81183, c'.nreg 81011⟩ by
      rw [auto h 81183, k0_of hE hI']; omega
  have mS := fun (c' : Config) (h : agreesOn q c' c, Rd q) =>
    show PosOK Cα E.P.sheared E.P.n ⟨c'.nreg 81108, c'.nreg 81109⟩ by
      rw [h 81108 (by simp [Rd]), h 81109 (by simp [Rd])]; exact hpS
  have mD := fun (c' : Config) (h : agreesOn q c' c, Rd q) =>
    show c'.nreg 81133 = c.nreg 81133 from h 81133 (by simp [Rd])
  have hAW : c.nreg ALLOC + scK ≤ E.W := hroom
  unfold scK at hAW
  -- the comparisons
  refine (FRS.seq (K₂ := 4 * 11010 + 40) (auto cmpA_fs₀ hE hB hI (r := 81100) ⟨by norm_num, by norm_num⟩
    (auto ir) (auto ir)
    (auto ir) (auto ir)
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num)) hwf hC hWm
    (auto mA c) (auto mB c)) fun c₁ hI₁ hA₁ ⟨b0, _, f₁⟩ => ?_).mono
    (by grind) fun _ h => h
  have p1 := keep c c₁ 81100 f₁ (by norm_num) (by norm_num)
  refine (FRS.seq (K₂ := 3 * 11010 + 40) (cmpA_fs₀ hE hB hI₁ (r := 81102) ⟨by norm_num, by norm_num⟩
    (auto ir) (auto ir)
    (auto ir) (auto ir)
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (by rw [mD c₁ p1]; exact hwf) (by rw [mD c₁ p1]; exact hC) hWm
    (mA c₁ p1) (mU c₁ p1 hI₁) (by omega)) fun c₂ hI₂ hA₂ ⟨b2, _, f₂⟩ => ?_).mono
    (by omega) fun _ h => h
  have p2 : agreesOn q c₂ c, Rd q := fun q hq => by
    rw [keep c₁ c₂ 81102 f₂ (by norm_num) (by norm_num) q hq,
      p1 q hq]
  refine (FRS.seq (K₂ := 2 * 11010 + 40) (cmpA_fs₀ hE hB hI₂ (r := 81104) ⟨by norm_num, by norm_num⟩
    (ir _ (by norm_num) (by norm_num)) (ir _ (by norm_num) (by norm_num))
    (ir _ (by norm_num) (by norm_num)) (ir _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (by rw [mD c₂ p2]; exact hwf) (by rw [mD c₂ p2]; exact hC) hWm
    (mU c₂ p2 hI₂) (mB c₂ p2) (by omega)) fun c₃ hI₃ hA₃ ⟨b4, _, f₃⟩ => ?_).mono
    (by omega) fun _ h => h
  have p3 : agreesOn q c₃ c, Rd q := fun q hq => by
    rw [keep c₂ c₃ 81104 f₃ (by norm_num) (by norm_num) q hq,
      p2 q hq]
  -- the bits in `c₃`
  have b0₃ : BitIs c₃ 81100 _ := b0.of_eq (by grind)
  refine (FRS.seq (K₂ := 2 * 11010 + 32) (side3_fs hE hB hI₃ (r := 81106) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) b0₃ (b2.of_eq (f₃ _ (by norm_num) (by norm_num)
      (nk _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num))) b4)
    fun c₄ hI₄ hA₄ ⟨b6, f₄⟩ => ?_).mono (by omega) fun _ h => h
  have p4 : agreesOn q c₄ c, Rd q := by grind
  refine (FRS.seq (K₂ := 11010 + 32) (auto cmpA_fs₀ hE hB hI₄ (r := 81110) ⟨by norm_num, by norm_num⟩
    (auto ir) (auto ir)
    (auto ir) (auto ir)
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    _ (by rw [mD c₄ p4]; exact hC) hWm
    (mA c₄ p4) (mS c₄ p4)) fun c₅ hI₅ hA₅ ⟨b10, b11, f₅⟩ => ?_).mono
    (by omega) fun _ h => h
  have p5 : agreesOn q c₅ c, Rd q := fun q hq => by
    rw [keep c₄ c₅ 81110 f₅ (by norm_num) (by norm_num) q hq,
      p4 q hq]
  refine (FRS.seq (K₂ := 32) (cmpA_fs₀ hE hB hI₅ (r := 81112) ⟨by norm_num, by norm_num⟩
    (ir _ (by norm_num) (by norm_num)) (ir _ (by norm_num) (by norm_num))
    (ir _ (by norm_num) (by norm_num)) (ir _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (nk _ (by norm_num) (by norm_num)) (nk _ (by norm_num) (by norm_num))
    (by rw [mD c₅ p5]; omega) (by rw [mD c₅ p5]; exact hC) hWm
    (mS c₅ p5) (mB c₅ p5) (by omega)) fun c₆ hI₆ hA₆ ⟨b12, _, f₆⟩ => ?_).mono
    (by omega) fun _ h => h
  have p6 : agreesOn q c₆ c, Rd q := fun q hq => by
    rw [keep c₅ c₆ 81112 f₆ (by norm_num) (by norm_num) q hq,
      p5 q hq]
  have g6 : agreesOn q c₆ c₅, 81100 ≤ q → q ≤ 81111 := fun q h1 h2 =>
    f₆ q (by omega) (by omega) (nk q (by omega) (by omega)) (by omega) (by omega)
  have g5 : agreesOn q c₅ c₄, 81100 ≤ q → q ≤ 81107 := fun q h1 h2 =>
    f₅ q (by omega) (by omega) (nk q (by omega) (by omega)) (by omega) (by omega)
  have b10₆ : BitIs c₆ 81110 _ := b10.of_eq (g6 _ (by norm_num) (by norm_num))
  refine (FRS.seq (K₂ := 19) (side3_fs hE hB hI₆ (r := 81107) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (b0₃.of_eq (by
      rw [g6 _ (by norm_num) (by norm_num), g5 _ (by norm_num) (by norm_num), f₄ _ (by norm_num)])) b10₆ b12)
    fun c₇ hI₇ hA₇ ⟨b7, f₇⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := 14) (eqor_fs hE hB hI₇ (r := 81107) ⟨by norm_num, by norm_num⟩ b7
    (b10₆.of_eq (f₇ _ (by norm_num))) ((b11.of_eq (g6 _ (by norm_num) (by norm_num))).of_eq (f₇ _ (by norm_num))))
    fun c₈ hI₈ hA₈ ⟨b7', f₈⟩ => ?_).mono (by omega) fun _ h => h
  refine (FRS.seq (K₂ := 3) (xnorR_fs hE hB hI₈ (r := 81114) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) (b6.of_eq (by
      rw [f₈ _ (by norm_num), f₇ _ (by norm_num), g6 _ (by norm_num) (by norm_num),
        g5 _ (by norm_num) (by norm_num)])) b7') fun c₉ hI₉ hA₉ ⟨b14, f₉⟩ => ?_).mono (by omega)
    fun _ h => h
  have p9 : agreesOn q c₉ c, Rd q := fun q hq => by
    rw [auto keepb c₈ c₉ 81114 f₉ _ _ _ _ q,
      auto keepb c₇ c₈ 81107 f₈ _ _ _ _ q,
      auto keepb c₆ c₇ 81107 f₇ _ _ _ _ q, p6 q hq]
  -- rewrite the bits in `c`'s terms
  have z1 := k0_of hE hI₁
  have z2 := k0_of hE hI₂
  simp only [p1 81153 (by omega), p1 81155 (by omega), p1 81183 (by omega), z1] at b2
  simp only [p2 81154 (by omega), p2 81155 (by omega), p2 81183 (by omega), z2] at b4
  simp only [p4 81153 (by omega), p4 81155 (by omega), p4 81108 (by omega),
    p4 81109 (by omega)] at b10 b11
  simp only [p5 81154 (by omega), p5 81155 (by omega), p5 81108 (by omega),
    p5 81109 (by omega)] at b12
  -- the frame
  have frA : ∀ (c₁ c₂ : Config) (r : ℕ), (agreesOn q c₂ c₁, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ r →
      q ≠ r + 1) → 81100 ≤ r → r + 1 ≤ 81114 → agreesOn q c₂ c₁, 80000 ≤ q →
      q < 90000 → ¬ KeyW q → ¬ (81100 ≤ q ∧ q ≤ 81114) :=
    fun c₁ c₂ r h h1 h2 q a b hk hr => auto h q
  have frB : ∀ (c₁ c₂ : Config) (r : ℕ), BitFr r c₁ c₂ → 81100 ≤ r → r ≤ 81114 → agreesOn q c₂ c₁, 80000 ≤ q →
      q < 90000 → ¬ KeyW q → ¬ (81100 ≤ q ∧ q ≤ 81114) :=
    fun c₁ c₂ r h h1 h2 q _ _ _ hr => auto h q
  have F9 : agreesOn q c₉ c, 80000 ≤ q → q < 90000 → ¬ KeyW q → ¬ (81100 ≤ q ∧ q ≤ 81114) := fun q a b hk hr => by
    rw [auto frB c₈ c₉ 81114 f₉ _ _ q,
      auto frB c₇ c₈ 81107 f₈ _ _ q,
      auto frB c₆ c₇ 81107 f₇ _ _ q,
      auto frA c₅ c₆ 81112 f₆ _ _ q,
      auto frA c₄ c₅ 81110 f₅ _ _ q,
      auto frB c₃ c₄ 81106 f₄ _ _ q,
      auto frA c₂ c₃ 81104 f₃ _ _ q,
      auto frA c₁ c₂ 81102 f₂ _ _ q,
      auto frA c c₁ 81100 f₁ _ _ q]
  -- the decision bit
  rw [auto p1 81153, auto p1 81155, auto p1 81183, z1,
    auto p2 81183, z2, auto p2 81154, auto p2 81155,
    auto p4 81153, auto p4 81155, auto p4 81108,
    auto p4 81109, auto p5 81108, auto p5 81109,
    auto p5 81154, auto p5 81155] at b14
  set kA := Cα.model.key E.P.sheared ⟨c.nreg 81153, c.nreg 81155⟩ with hkA
  set kB := Cα.model.key E.P.sheared ⟨c.nreg 81154, c.nreg 81155⟩ with hkB
  set kU := Cα.model.key E.P.sheared ⟨c.nreg 81183, 0⟩ with hkU
  set kS := Cα.model.key E.P.sheared ⟨c.nreg 81108, c.nreg 81109⟩ with hkS
  have k0₉ := k0_of hE hI₉
  have fin : ∀ c' : Config, (keeps c' c₉ [81150]) →
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ ScW q := fun c' h q a b hq => by
    rw [h q fun e => hq (Or.inr (Or.inr e)), F9 q a b (fun e => hq (Or.inl e))
      fun e => hq (Or.inr (Or.inl e))]
  by_cases a1 : c₉.nreg 81011 < c₉.nreg 81114
  · refine (FRS.ifT a1 (FRS.block hB _ hI₉ (by
        simp only [okB, okI]; exact ⟨Or.inl (auto Or.inl), trivial⟩))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₉.nmem [.copyN 81150 81118] c₉.nreg q := fun q => by rw [h']
    exact ⟨fun _ => (by rw [e']; simp [regB, regI, upd]; exact auto p9 81118), fun h => absurd ((b14.2.trans (iff_congr (sideInArc_iff' _ _ _).symm (by
          constructor
          · rintro (h | ⟨h1⟩)
            · exact Or.inr ((sideInArc_iff' _ _ _).2 h)
            grind
          · rintro (h | h)
            · grind
            · exact Or.inl ((sideInArc_iff' _ _ _).1 h)))).1 (by have := b14.1; omega)) h,
      fin c' fun q hq => by rw [e']; simp [regB, regI, upd, hq]⟩
  · refine (FRS.ifF a1 (FRS.block hB _ hI₉ (by
        simp only [okB, okI]; exact ⟨Or.inl (auto Or.inl), trivial⟩))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₉.nmem [.copyN 81150 81119] c₉.nreg q := fun q => by rw [h']
    exact ⟨fun h => auto absurd ((b14.2.trans (iff_congr (sideInArc_iff' _ _ _).symm (by
          constructor
          · rintro (h | ⟨h1⟩)
            · exact Or.inr ((sideInArc_iff' _ _ _).2 h)
            grind
          · rintro (h | h)
            · grind
            · exact Or.inl ((sideInArc_iff' _ _ _).1 h)))).2 h), fun _ => (by rw [e']; simp [regB, regI, upd]; exact auto p9 81119),
      fin c' fun q hq => by rw [e']; simp [regB, regI, upd, hq]⟩
