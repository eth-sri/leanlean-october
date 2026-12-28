module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFDesc
public import Chazelle.Core.RestorePieceMath

/-!
# WP-E, the search on the RAM (`FindOK`), part 23: a kind-1 piece

The piece record at `81080` (seven words: the ends, the kind, the chain descriptor `Dα`, the
normal-form handle `Bα`).  Read the chain (`s`, `m`, top index, side bit), decide the direction
of the piece's walk (one height-vertex test of its first vertex), compute `g' = 6 + tpos J` and
the stretch lengths `L₁`, `L₂`; test the piece ends and the junction; descend each stretch.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {B : Finset ℕ} {Hs : Host} {Cα : Chain} {x γ' : ℕ}

/-- The reads of the piece and its chain. -/
def k1L : List Instr :=
  [.loadN 81089 81080, .addN 81090 81080 81015, .loadN 81133 81090, .addN 81090 81090 81012,
    .loadN 81134 81090, .addN 81090 81133 81012, .loadN 81082 81090, .addN 81090 81090 81012,
    .loadN 81081 81090, .addN 81090 81090 81012, .loadN 81083 81090, .addN 81090 81090 81012,
    .loadN 81084 81090]

variable {E : FEnv} {c₀ c : Config}

set_option hygiene false

local macro "rw_e_5" : tactic => `(tactic| (
    rw [e']; simp [k1L, regB, regI, upd, k5, k1, m5]))

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B)
include hE hB

theorem k1Load_fs (hI : FInv E.W c₀ c)
    (hPR : c.nreg 81080 + 6 < c₀.nreg ALLOC)
    (hCD : ChainDescAt c₀.nmem (c₀.nmem (c.nreg 81080 + 5)) E.P.sheared Hs Cα)
    (hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c₀.nmem (c.nreg 81080 + 5))) :
    FRS B E.P E.W c₀ (Stmt.block k1L) c 13 (fun c' =>
      c'.nreg 81089 = c₀.nmem (c.nreg 81080) ∧
      c'.nreg 81133 = c₀.nmem (c.nreg 81080 + 5) ∧ c'.nreg 81134 = c₀.nmem (c.nreg 81080 + 6) ∧
      c'.nreg 81082 = Cα.s ∧ c'.nreg 81081 = Cα.m ∧ c'.nreg 81083 = Cα.topIdx ∧
      (c'.nreg 81084 = 1 ↔ Cα.sideBeta = true) ∧
      keeps c' c [81081, 81082, 81083, 81084, 81089, 81090, 81133, 81134]) := by
  have_hA0
  have_hm_4
  have hD5 := hwf.1
  have_k5
  have_k1
  have m5 : c.nmem (c.nreg 81080 + 5) = c₀.nmem (c.nreg 81080 + 5) := by grind
  refine (FRS.block hB _ hI (by
      simp only [k1L, okB, okI, regI, upd, FScr, FOut, k5, k1]
      grind)).mono (by simp [k1L]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem k1L c.nreg q := fun q => by rw [h']
  obtain ⟨-, -, h1, h2, h3, h4⟩ := hCD
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q a1 a2 a3 a4 a5 a6 a7 a8 => ?_⟩
  · rw [e']; simp [k1L, regB, regI, upd]; grind
  · rw [e']; simp [k1L, regB, regI, upd, k5]; omega
  · rw [e']; simp [k1L, regB, regI, upd, k5, k1]; grind
  · rw [e']; simp [k1L, regB, regI, upd, k5, k1, m5]; grind
  · rw_e_5
    grind
  · rw_e_5
    grind
  · rw_e_5
    rw [show c₀.nmem (c.nreg 81080 + 5) + 1 + 1 + 1 + 1 = c₀.nmem (c.nreg 81080 + 5) + 4 by ring,
      auto (show ∀ j, j ≤ 4 → c.nmem (c₀.nmem (c.nreg 81080 + 5) + j) =
      c₀.nmem (c₀.nmem (c.nreg 81080 + 5) + j) by grind) 4]; omega
  · rw_e_2
    simp only [k1L, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases_hi_3

/-- The direction: `J = 0` (`81085`) if the first vertex of the piece is at the height of the
chain's first vertex, else `J = m`. -/
def k1Dir : Stmt :=
  Stmt.block [.copyN 81060 81089, .constN 81061 0] ;; fHv 81060 ;;
    Stmt.block [.copyN 81085 81081] ;; ifEq 81062 81082 (Stmt.block [.constN 81085 0])

theorem k1Dir_fs (hI : FInv E.W c₀ c)
    (hs : c.nreg 81089 < E.M.W.n) (hset : VSet E (c.nreg 81089))
    (hroom : c.nreg ALLOC + hvK + 9 ≤ E.W) :
    FRS B E.P E.W c₀ k1Dir c (hvK + 9) (fun c' => ∃ h, h < E.P.n ∧
      (E.P.sheared.vtx h).2 = (E.M.pos E.P.sheared ⟨c.nreg 81089, 0⟩).2 ∧
      c'.nreg 81085 = (if h = c.nreg 81082 then 0 else c.nreg 81081) ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → q ≠ 81060 → q ≠ 81061 → q ≠ 81062 → q ≠ 81064 →
        q ≠ 81085) := by
  refine FRS.seq (K₂ := hvK + 7) (FRS.block hB _ hI (by
      simp only [okB, okI, FScr, FOut]; norm_num)) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
    (by grind) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.copyN 81060 81089, .constN 81061 0] c.nreg q :=
    fun q => by rw [h₁]
  have v60 : c₁.nreg 81060 = c.nreg 81089 := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : keeps c₁ c [81060, 81061] := fun q a b => by
    rw_e₁_4
  have_hA₁_3
  refine FRS.seq (auto fHv_fs hE hB hI₁ _ _ _
    _ _ (by rwa [v60]))
    fun c₂ hI₂ hA₂ ⟨hh, hy, f₂⟩ => ?_
  rw [v60] at hy
  refine FRS.seq (K₂ := 5) (FRS.block hB _ hI₂ (by
      simp only [okB, okI, FScr, FOut]; norm_num)) (fun c₃ hI₃ hA₃ h₃ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem [.copyN 81085 81081] c₂.nreg q := fun q => by rw [h₃]
  have f₃ : keeps c₃ c₂ [81085] := fun q h => by
    rw_e₃
  have u62 : c₃.nreg 81062 = c₂.nreg 81062 := by grind
  have u82 : c₃.nreg 81082 = c.nreg 81082 := by
    grind
  by_cases he : c₃.nreg 81062 = c₃.nreg 81082
  · refine FRS.ifEq_eq he ((FRS.block hB _ hI₃ (by
        simp only [okB, okI, FScr, FOut]; norm_num)).mono (by simp) fun c' h' => ?_)
    have e' : ∀ q, c'.nreg q = regB c₃.nmem [.constN 81085 0] c₃.nreg q := fun q => by rw [h']
    refine ⟨c₂.nreg 81062, hh, hy, ?_, fun q a b h1 h2 h3 h4 h5 => ?_⟩
    · rw [u62, u82] at he; rw [e', ite_eq_left he]; simp [regB, regI, upd]
    · rw [e']; simp [regB, regI, upd, h5]; grind
  · refine FRS.ifEq_ne hI₃ he ⟨c₂.nreg 81062, hh, hy, ?_, by grind⟩
    rw [show c₃.nreg 81085 = c.nreg 81081 by
        rw [e₃]; simp [regB, regI, upd]
        grind, ite_eq_right (by rw [u62, u82] at he; exact he)]

/-- The tour offset, the stretch lengths. -/
def k1Pos : Stmt :=
  Stmt.block [.addN 81091 81081 81081, .subN 81092 81091 81083] ;;
    ifEq 81084 81012 (Stmt.block [.copyN 81092 81083]) ;;
      Stmt.block [.addN 81086 81085 81091, .subN 81086 81086 81092] ;;
        .ifLtN 81086 81091 .skip (Stmt.block [.subN 81086 81086 81091]) ;;
          Stmt.block [.addN 81093 81086 81081] ;;
            .ifLtN 81091 81093 (Stmt.block [.subN 81087 81091 81086, .subN 81088 81081 81087])
              (Stmt.block [.copyN 81087 81081, .constN 81088 0])

theorem k1Pos_fs (hI : FInv E.W c₀ c)
 (hm : c.nreg 81081 = Cα.m) (ht : c.nreg 81083 = Cα.topIdx)
    (hb : c.nreg 81084 = 1 ↔ Cα.sideBeta = true) (hJ : c.nreg 81085 ≤ Cα.m)
    (hW : 4 * Cα.m ≤ E.W) :
    FRS B E.P E.W c₀ k1Pos c 18 (fun c' =>
      c'.nreg 81086 = Cα.tpos (c.nreg 81085) ∧ c'.nreg 81091 = 2 * Cα.m ∧
      (Cα.tpos (c.nreg 81085) + Cα.m ≤ 2 * Cα.m →
        c'.nreg 81087 = Cα.m ∧ c'.nreg 81088 = 0) ∧
      (2 * Cα.m < Cα.tpos (c.nreg 81085) + Cα.m →
        c'.nreg 81087 = 2 * Cα.m - Cα.tpos (c.nreg 81085) ∧
        c'.nreg 81088 = Cα.m - (2 * Cα.m - Cα.tpos (c.nreg 81085))) ∧
      keeps c' c [81086, 81087, 81088, 81091, 81092, 81093]) := by
  have h1m := Cα.one_le
  have hbS := WalkEmbed.bS_le Cα
  have hbSd : WalkEmbed.bS Cα = if Cα.sideBeta then Cα.topIdx else 2 * Cα.m - Cα.topIdx := rfl
  -- 2m and 2m - top
  refine FRS.seq (K₂ := 16) (FRS.block hB _ hI (by
      grind [okI, okB])) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.addN 81091 81081 81081, .subN 81092 81091 81083]
      c.nreg q := fun q => by rw [h₁]
  have v91 : c₁.nreg 81091 = 2 * Cα.m := by rw [e₁]; simp [regB, regI, upd, hm]; ring
  have f₁ : keeps c₁ c [81091, 81092] := fun q a b => by
    rw_e₁_4
  have_k1₁
  -- bS
  refine FRS.seq (K₁ := 5) (K₂ := 11) (Q₁ := fun c' => c'.nreg 81092 = WalkEmbed.bS Cα ∧
      keeps c' c₁ [81092]) ?_ (fun c₂ hI₂ hA₂ ⟨v92', f₂⟩ => ?_) |>.mono
    (by omega) fun _ h => h
  · by_cases hβ : c₁.nreg 81084 = c₁.nreg 81012
    · refine FRS.ifEq_eq hβ ((FRS.block hB _ hI₁ (by
          simp only [okB, okI, FScr, FOut]; norm_num)).mono (by simp) fun c' h' => ?_)
      have e' : ∀ q, c'.nreg q = regB c₁.nmem [.copyN 81092 81083] c₁.nreg q := fun q => by
        rw [h']
      rwd [k1₁, f₁] at hβ
      refine ⟨?_, fun q hq => by rw [e']; simp [regB, regI, upd, hq]⟩
      rw [e']; simp [regB, regI, upd]
      grind
    · refine FRS.ifEq_ne hI₁ hβ ⟨?_, fun _ _ => rfl⟩
      rwd [k1₁, f₁] at hβ
      rw [show c₁.nreg 81092 = 2 * Cα.m - Cα.topIdx by
          rw [e₁]; simp [regB, regI, upd, hm, ht]; omega, hbSd, ite_eq_right fun h => hβ (hb.2 h)]
  -- J + 2m - bS, mod 2m
  refine FRS.seq (K₂ := 9) (FRS.block hB _ hI₂ (by
      grind [okI, okB])) (fun c₃ hI₃ hA₃ h₃ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem [.addN 81086 81085 81091, .subN 81086 81086 81092]
      c₂.nreg q := fun q => by rw [h₃]
  have v86 : c₃.nreg 81086 = c.nreg 81085 + 2 * Cα.m - WalkEmbed.bS Cα := by
    rw [e₃]; simp [regB, regI, upd, show c₂.nreg 81085 = c.nreg 81085 by
                 grind, show c₂.nreg 81091 = 2 * Cα.m by grind, v92']
  have f₃ : keeps c₃ c₂ [81086] := fun q h => by
    rw_e₃
  have x91 : c₃.nreg 81091 = 2 * Cα.m := by grind
  refine FRS.seq (K₁ := 3) (K₂ := 5) (Q₁ := fun c' =>
      c'.nreg 81086 = Cα.tpos (c.nreg 81085) ∧ keeps c' c₃ [81086])
    ?_ (fun c₄ hI₄ hA₄ ⟨v86', f₄⟩ => ?_) |>.mono (by omega) fun _ h => h
  · unfold Chain.tpos
    by_cases a : c₃.nreg 81086 < c₃.nreg 81091
    · refine_ifT_3
      rw [v86, x91] at a; rw [v86, Nat.mod_eq_of_lt a]
    · refine_ifF_3
      have e' : ∀ q, c'.nreg q = regB c₃.nmem [.subN 81086 81086 81091] c₃.nreg q := fun q => by
        rw [h']
      refine_q
      rw [v86, x91] at *
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  -- L₁, L₂
  have tl := WalkEmbed.tpos_lt Cα (c.nreg 81085)
  have y81 : c₄.nreg 81081 = Cα.m := by
    grind
  refine FRS.seq (K₂ := 4) (FRS.block hB _ hI₄ (by
      grind [okI, okB])) (fun c₅ hI₅ hA₅ h₅ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₅ : ∀ q, c₅.nreg q = regB c₄.nmem [.addN 81093 81086 81081] c₄.nreg q := fun q => by
    rw [h₅]
  have v93 : c₅.nreg 81093 = Cα.tpos (c.nreg 81085) + Cα.m := by
    rw [e₅]; simp [regB, regI, upd, v86', y81]
  have f₅ : keeps c₅ c₄ [81093] := fun q h => by
    rw [e₅]; simp [regB, regI, upd, h]
  have z86 : c₅.nreg 81086 = Cα.tpos (c.nreg 81085) := by grind
  have z81 : c₅.nreg 81081 = Cα.m := by grind
  have z91 : c₅.nreg 81091 = 2 * Cα.m := by grind
  have fr : keeps c₅ c [81086, 81087, 81088, 81091, 81092, 81093] := by grind
  by_cases a : c₅.nreg 81091 < c₅.nreg 81093
  · refine (FRS.ifT a (FRS.block hB _ hI₅ (by
        simp only [okB, okI, FScr, FOut]; norm_num))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₅.nmem [.subN 81087 81091 81086, .subN 81088 81081 81087]
        c₅.nreg q := fun q => by rw [h']
    refine ⟨by rw [e']; simp [regB, regI, upd, z86], by rw [e']; simp [regB, regI, upd, z91],
      by omega, fun _ => ⟨by rw [e']; simp [regB, regI, upd, z91, z86],
        by rw [e']; simp [regB, regI, upd, z91, z86, z81]⟩,
      fun q a1 a2 a3 a4 a5 a6 => by rw [e']; simp [regB, regI, upd, a2, a3]; grind⟩
  · refine (FRS.ifF a (FRS.block hB _ hI₅ (by
        simp only [okB, okI, FScr, FOut]; norm_num))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₅.nmem [.copyN 81087 81081, .constN 81088 0] c₅.nreg q :=
      fun q => by rw [h']
    refine ⟨by rw [e']; simp [regB, regI, upd, z86], by rw [e']; simp [regB, regI, upd, z91],
      fun _ => ⟨by rw [e']; simp [regB, regI, upd, z81], by rw [e']; simp [regB, regI, upd]⟩,
      by omega,
      fun q a1 a2 a3 a4 a5 a6 => by rw [e']; simp [regB, regI, upd, a2, a3]; grind⟩

/-- Test the host vertex `(s + x) mod n` (`s` in `81089`, offset in register `x`). -/
def vOff (x : ℕ) (sT : Stmt) : Stmt :=
  Stmt.block [.addN 81071 81089 x] ;;
    .ifLtN 81071 81017 .skip (Stmt.block [.subN 81071 81071 81017]) ;; vTest sT

/-- The cost bound of `vOff`. -/
def voK (E : FEnv) : ℕ := tvK E + 8

theorem vOff_fs
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (_hx : x ≠ 81071) (hs : c.nreg 81089 < E.M.W.n) (hxn : c.nreg x < E.M.W.n)
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + voK E ≤ E.W) :
    FRS B E.P E.W c₀ (vOff x E.sT) c (voK E) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
        VSet E ((c.nreg 81089 + c.nreg x) % E.M.W.n) → ∀ σb, σb ≤ 1 →
        GoodAt E reg ((c.nreg 81089 + c.nreg x) % E.M.W.n) σb → c'.nreg 81007 = 1)) := by
  have_n17
  refine FRS.seq (K₂ := tvK E + 7) (FRS.block hB _ hI (by
      simp only [okB, okI, FScr, FOut]; grind)) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
    (by grind [voK]) fun _ h => h
  simp only [List.length_cons, List.length_nil] at hA₁
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.addN 81071 81089 x] c.nreg q := fun q => by rw [h₁]
  have v71 : c₁.nreg 81071 = c.nreg 81089 + c.nreg x := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : keeps c₁ c [81071] := fun q h => by
    rw_e₁_2
  have n17₁ : c₁.nreg 81017 = E.M.W.n := by grind
  refine FRS.seq (K₁ := 3) (K₂ := tvK E + 4) (Q₁ := fun c' =>
      c'.nreg 81071 = (c.nreg 81089 + c.nreg x) % E.M.W.n ∧
      keeps c' c [81071]) ?_ (fun c₂ hI₂ hA₂ ⟨v₂, f₂⟩ => ?_) |>.mono
    (by omega) fun _ h => h
  · by_cases a : c₁.nreg 81071 < c₁.nreg 81017
    · refine_ifT
      rw [v71, n17₁] at a; rw [v71, Nat.mod_eq_of_lt a]
    · refine_ifF
      have_e_3
      rw_e
      rw [v71, n17₁] at *
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  refine (vTest_fs hE hB hBT hI₂ (auto hw.congr') (by rw [v₂]; exact auto Nat.mod_lt) (by unfold voK at hroom; omega)).mono le_rfl
    fun c' ⟨w', fr', m', g'⟩ => ⟨w', by grind,
      by grind, fun reg hr hch hs σb hσb hg => ?_⟩
  rw [v₂] at g'
  exact g' reg hr hch hs σb hσb hg

/-- The registers of the first stretch: `(s, 6 + tpos, L₁)`. -/
def str1L : List Instr :=
  [.copyN 81130 81089, .addN 81131 81086 81015, .addN 81131 81131 81012, .copyN 81132 81087,
    .addN 81135 81131 81087]

theorem str1_fs (hI : FInv E.W c₀ c)
    (hW : c.nreg 81086 + 6 + c.nreg 81087 ≤ E.W) :
    FRS B E.P E.W c₀ (Stmt.block str1L) c 5 (fun c' =>
      c'.nreg 81130 = c.nreg 81089 ∧ c'.nreg 81131 = 6 + c.nreg 81086 ∧
      c'.nreg 81132 = c.nreg 81087 ∧ c'.nreg 81135 = 6 + c.nreg 81086 + c.nreg 81087 ∧
      keeps c' c [81130, 81131, 81132, 81135]) := by
  have_k5
  have_k1
  refine (FRS.block hB _ hI (by simp only [str1L, okB, okI, regI, upd, FScr, FOut, k5, k1]; grind)).mono (by simp [str1L]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem str1L c.nreg q := fun q => by rw [h']
  refine ⟨by rw [e']; simp [str1L, regB, regI, upd], by rw [e']; simp [str1L, regB, regI, upd, k5, k1]; ring,
    by rw [e']; simp [str1L, regB, regI, upd], by rw [e']; simp [str1L, regB, regI, upd, k5, k1]; ring,
    fun q a b d e => by rw [e']; simp [str1L, regB, regI, upd, a, b, d, e]⟩

/-- The registers of the second stretch: `((s + L₁) mod n, 6, L₂)`. -/
def str2 : Stmt :=
  Stmt.block [.addN 81130 81089 81087] ;;
    .ifLtN 81130 81017 .skip (Stmt.block [.subN 81130 81130 81017]) ;;
      Stmt.block [.constN 81131 6, .copyN 81132 81088, .addN 81135 81131 81088]

theorem str2_fs (hI : FInv E.W c₀ c)
    (hs : c.nreg 81089 < E.M.W.n) (hL : c.nreg 81087 < E.M.W.n) (hnW : 2 * E.M.W.n ≤ E.W)
    (hW : 6 + c.nreg 81088 ≤ E.W) :
    FRS B E.P E.W c₀ str2 c 7 (fun c' =>
      c'.nreg 81130 = (c.nreg 81089 + c.nreg 81087) % E.M.W.n ∧ c'.nreg 81131 = 6 ∧
      c'.nreg 81132 = c.nreg 81088 ∧ c'.nreg 81135 = 6 + c.nreg 81088 ∧
      keeps c' c [81130, 81131, 81132, 81135]) := by
  have_n17
  refine FRS.seq (K₂ := 6) (FRS.block hB _ hI (by
      simp only [okB, okI, FScr, FOut]; grind)) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.addN 81130 81089 81087] c.nreg q := fun q => by rw [h₁]
  have v30 : c₁.nreg 81130 = c.nreg 81089 + c.nreg 81087 := by rw [e₁]; simp [regB, regI, upd]
  have f₁ : keeps c₁ c [81130] := fun q h => by
    rw_e₁_2
  have n17₁ : c₁.nreg 81017 = E.M.W.n := by grind
  refine FRS.seq (K₂ := 3) (Q₁ := fun c' =>
      c'.nreg 81130 = (c.nreg 81089 + c.nreg 81087) % E.M.W.n ∧
      keeps c' c [81130]) ?_ fun c₂ hI₂ hA₂ ⟨v₂, f₂⟩ => ?_
  · by_cases a : c₁.nreg 81130 < c₁.nreg 81017
    · refine_ifT
      rw [v30, n17₁] at a; rw [v30, Nat.mod_eq_of_lt a]
    · refine_ifF
      have e' : ∀ q, c'.nreg q = regB c₁.nmem [.subN 81130 81130 81017] c₁.nreg q :=
        fun q => by rw [h']
      refine ⟨?_, fun q hq => by rw [e']; simp [regB, regI, upd, hq]; grind⟩
      rw_e
      rw [v30, n17₁] at *
      rwd [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt]
  have y88 : c₂.nreg 81088 = c.nreg 81088 := by grind
  refine (FRS.block hB _ hI₂ (by simp only [okB, okI, regI, upd, FScr, FOut, y88]; grind)).mono (by simp) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c₂.nmem [.constN 81131 6, .copyN 81132 81088,
      .addN 81135 81131 81088] c₂.nreg q := fun q => by rw [h']
  refine ⟨by rw [e']; simp [regB, regI, upd]; omega, by rw [e']; simp [regB, regI, upd],
    by rw [e']; simp [regB, regI, upd, y88], by rw [e']; simp [regB, regI, upd, y88],
    fun q a b d e => by rw [e']; simp [regB, regI, upd, b, d, e]; grind⟩

/-- The vertex tests of a kind-1 piece: its ends and the junction of its stretches. -/
def k1Tests (sT : Stmt) : Stmt :=
  vOff 81011 sT ;; vOff 81081 sT ;; .ifLtN 81011 81088 (vOff 81087 sT) .skip

/-- **A kind-1 piece.** -/
def k1S (sT : Stmt) : Stmt :=
  Stmt.block k1L ;; k1Dir ;; k1Pos ;; k1Tests sT ;; Stmt.block str1L ;;
    descS sT ;; .ifLtN 81011 81088 (str2 ;; descS sT) .skip

/-- The cost bound of a kind-1 piece. -/
noncomputable def k1K (E : FEnv) (Cα : Chain) (N : NF) : ℕ :=
  13 + (hvK + 9 + (18 + (voK E + (voK E + ((voK E + 2) + (5 +
    (descK E Cα N (decDepth 4 N.nChords) + (7 + descK E Cα N (decDepth 4 N.nChords) + 2))))))))

/-- The registers a kind-1 piece writes. -/
def K1W (q : ℕ) : Prop := DescW q ∨ (81081 ≤ q ∧ q ≤ 81099) ∨ (81130 ≤ q ∧ q ≤ 81135)

attribute [grind =] K1W

/-- The completeness of a stretch `(g, g', L)` of a kind-1 piece (from the piece's start `c`). -/
def SComp (E : FEnv) (c₀ c : Config) (Cα : Chain) (N : NF) (g g' L f : ℕ) : Prop :=
  ∀ reg ai bi aj bj dX regα T,
    DescGood E c₀ Cα N g g' L reg ai bi aj bj dX regα T →
    aj = E.M.key E.P.sheared ⟨c.nreg 81140, c.nreg 81141⟩ →
    (0 < c.nreg 81141 ∨ c₀.nreg 81021 ≤ c.nreg 81140) → f = 1

theorem kind1_fs
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hPR : c.nreg 81080 + 6 < c₀.nreg ALLOC) {N : NF}
    (hCD : ChainDescAt c₀.nmem (c₀.nmem (c.nreg 81080 + 5)) E.P.sheared Hs Cα)
    (hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c₀.nmem (c.nreg 81080 + 5)))
    (hNW : NFWithin c₀.nmem (c₀.nmem (c.nreg 81080 + 6)) (c₀.nreg ALLOC) N)
    (hcan : IsCanonicalNF Cα.model E.P.sheared N γ' 4) (hQ : Cα.P = E.P.sheared)
    (hdir : (∀ d, d ≤ Cα.m → E.M.W.vtx ((c₀.nmem (c.nreg 81080) + d) % E.M.W.n) = Cα.vertex d) ∨
      (∀ d, d ≤ Cα.m →
        E.M.W.vtx ((c₀.nmem (c.nreg 81080) + d) % E.M.W.n) = Cα.vertex (Cα.m - d)))
    (hs : c₀.nmem (c.nreg 81080) < E.M.W.n) (hmn : Cα.m < E.M.W.n)
    (hVs : VSet E (c₀.nmem (c.nreg 81080)))
    (hJ : c.nreg 81140 < E.M.W.n ∧ E.M.ProperPos E.P.sheared E.P.n ⟨c.nreg 81140, c.nreg 81141⟩)
    (hnW : 2 * E.M.W.n ≤ E.W) (h2α : 2 * (2 * Cα.m + 7) ≤ E.W)
    (hWa : ∀ r, r < N.nRegions → 2 * (2 * Cα.m + 7) + (N.region r).arcs.length ≤ E.W)
    (hdW : decDepth 4 N.nChords + 1 ≤ E.W)
    (hroom : c.nreg ALLOC + k1K E Cα N ≤ E.W) :
    FRS B E.P E.W c₀ (k1S E.sT) c (k1K E Cα N) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ K1W q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      ∃ J, (∀ d, d ≤ Cα.m → E.M.W.vtx ((c₀.nmem (c.nreg 81080) + d) % E.M.W.n) =
          Cα.tourV J d) ∧
        (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] → ∀ v,
          (v = c₀.nmem (c.nreg 81080) ∨ v = (c₀.nmem (c.nreg 81080) + Cα.m) % E.M.W.n ∨
            (2 * Cα.m < Cα.tpos J + Cα.m ∧
              v = (c₀.nmem (c.nreg 81080) + (2 * Cα.m - Cα.tpos J)) % E.M.W.n)) →
          VSet E v → ∀ σb, σb ≤ 1 → GoodAt E reg v σb → c'.nreg 81007 = 1) ∧
        (Cα.tpos J + Cα.m ≤ 2 * Cα.m →
          SComp E c₀ c Cα N (c₀.nmem (c.nreg 81080)) (6 + Cα.tpos J) Cα.m
            (c'.nreg 81007)) ∧
        (2 * Cα.m < Cα.tpos J + Cα.m →
          SComp E c₀ c Cα N (c₀.nmem (c.nreg 81080)) (6 + Cα.tpos J)
            (2 * Cα.m - Cα.tpos J) (c'.nreg 81007) ∧
          SComp E c₀ c Cα N ((c₀.nmem (c.nreg 81080) + (2 * Cα.m - Cα.tpos J)) %
            E.M.W.n) 6 (Cα.m - (2 * Cα.m - Cα.tpos J)) (c'.nreg 81007))) := by
  have h1m := Cα.one_le
  set s₀ := c₀.nmem (c.nreg 81080) with hs₀
  set Dα := c₀.nmem (c.nreg 81080 + 5) with hDα
  set Bα := c₀.nmem (c.nreg 81080 + 6) with hBα
  refine FRS.seq (K₂ := k1K E Cα N - 13) (k1Load_fs hE hB hI hPR hCD hwf)
    (fun c₁ hI₁ hA₁ ⟨l89, l33, l34, l82, l81, l83, l84, f₁⟩ => ?_) |>.mono
    (by unfold k1K; omega) fun _ h => h
  -- the direction
  refine FRS.seq (K₂ := k1K E Cα N - 13 - (hvK + 9))
    (k1Dir_fs hE hB hI₁ (by omega) (by grind)
      (by unfold k1K at hroom; omega))
    (fun c₂ hI₂ hA₂ ⟨h, hh, hy, d85, f₂⟩ => ?_) |>.mono (by unfold k1K; omega) fun _ h => h
  rw [l82, l81] at d85
  rw [l89] at hy
  have hV := dir_correct (ShootCut.goodEnv_distinct hE.hG) hQ (by rwa [show E.P.sheared.n = E.P.n from shear_n _ _]) (by
      have := (hwf.2 Hs Cα hCD).2.2.2; grind) hs
    (by rw [hy]; show (E.M.W.sidePt s₀ 0).2 = _
        rw [Chazelle.Chain.sidePt_zero]) hdir
  set J := if h = Cα.s then 0 else Cα.m with hJdef
  have r₂ : agreesOn q c₂ c₁, 80000 ≤ q → q < 90000 → ¬ (81060 ≤ q ∧ q ≤ 81064) → q ≠ 81085 := fun q a b h1 h2 => f₂ q a b (by omega) (by omega) (by omega)
        (by omega) h2
  have q81 : c₂.nreg 81081 = Cα.m := by grind
  refine FRS.seq (K₂ := k1K E Cα N - 13 - (hvK + 9) - 18)
    (k1Pos_fs hE hB hI₂ q81 (by grind) (by rwa [show c₂.nreg 81084 = c₁.nreg 81084 by grind]) (by rw [d85, hJdef]; split_ifs <;> omega) (by omega))
    (fun c₃ hI₃ hA₃ ⟨p86, p91, pa, pb, f₃⟩ => ?_) |>.mono (by unfold k1K; omega) fun _ h => h
  rw [d85] at p86 pa pb
  set tp := Cα.tpos J with htp
  have htp2 : tp < 2 * Cα.m := WalkEmbed.tpos_lt Cα J
  -- the lengths
  obtain ⟨L₁, L₂, hL₁, hL₂, hcase⟩ : ∃ L₁ L₂, c₃.nreg 81087 = L₁ ∧ c₃.nreg 81088 = L₂ ∧
      ((tp + Cα.m ≤ 2 * Cα.m ∧ L₁ = Cα.m ∧ L₂ = 0) ∨
        (2 * Cα.m < tp + Cα.m ∧ L₁ = 2 * Cα.m - tp ∧ L₂ = Cα.m - (2 * Cα.m - tp))) := by
    by_cases hc : tp + Cα.m ≤ 2 * Cα.m
    all_goals grind
  have hL1m : L₁ ≤ Cα.m := by omega
  have hL2p : 0 < L₂ ↔ 2 * Cα.m < tp + Cα.m := by
    omega
  -- the frame so far
  have G₃ : agreesOn q c₃ c, 81011 ≤ q → q < 83000 → ¬ K1W q := fun q a b hq => by
    have h1 : ¬ (81081 ≤ q ∧ q ≤ 81099) := fun h => hq (Or.inr (Or.inl h))
    have h2 : ¬ (81130 ≤ q ∧ q ≤ 81135) := fun h => hq (Or.inr (Or.inr h))
    have h3 : ¬ (81060 ≤ q ∧ q ≤ 81064) := fun h => hq (Or.inl (Or.inr (Or.inl
      (Or.inr (Or.inl h)))))
    rwd [f₃,
      r₂,
      f₁]
  have G07 : agreesOn q c₃ c, 81007 ≤ q → q ≤ 81010 := fun q a b => by
    rwd [f₃,
      r₂,
      f₁]
  have s89 : c₃.nreg 81089 = s₀ := by grind
  have s81 : c₃.nreg 81081 = Cα.m := by grind
  have k0₃ := k0_of hE hI₃
  refine FRS.seq (K₁ := voK E + (voK E + (voK E + 2)))
    (K₂ := 5 + (descK E Cα N (decDepth 4 N.nChords) +
      (7 + descK E Cα N (decDepth 4 N.nChords) + 2))) (Q₁ := fun d => FWin E d ∧
      (agreesOn q d c₃, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071) ∧
      (c.nreg 81007 = 1 → d.nreg 81007 = 1) ∧
      (∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] → ∀ v,
        (v = s₀ ∨ v = (s₀ + Cα.m) % E.M.W.n ∨
          (2 * Cα.m < tp + Cα.m ∧ v = (s₀ + (2 * Cα.m - tp)) % E.M.W.n)) →
        VSet E v → ∀ σb, σb ≤ 1 → GoodAt E reg v σb → d.nreg 81007 = 1)) ?_
    (fun c₆ hI₆ hA₆ ⟨hw₆, f₆, m₆, t₆⟩ => ?_) |>.mono (by unfold k1K at *; omega) fun _ h => h
  · refine FRS.seq (vOff_fs hE hB hBT hI₃ (hw.congr' G07) (by norm_num) (by omega)
      (by omega) hnW (by unfold k1K at hroom; omega))
      fun c₄ hI₄ hA₄ ⟨hw₄, f₄, m₄, t₄⟩ => ?_
    have w81 : c₄.nreg 81081 = Cα.m := by
      rw [f₄ _ (by norm_num) (by norm_num) (by unfold VertW; omega) (by norm_num), s81]
    have w89 : c₄.nreg 81089 = s₀ := by
      rw [f₄ _ (by norm_num) (by norm_num) (by unfold VertW; omega) (by norm_num), s89]
    refine FRS.seq (vOff_fs hE hB hBT hI₄ hw₄ (by norm_num) (by omega)
      (by omega) hnW (by unfold k1K at hroom; omega))
      fun c₅ hI₅ hA₅ ⟨hw₅, f₅, m₅, t₅⟩ => ?_
    rw [w89, w81] at t₅
    rw [s89, k0₃, Nat.add_zero, Nat.mod_eq_of_lt hs] at t₄
    have x88 : c₅.nreg 81088 = L₂ := by
      grind
    have x87 : c₅.nreg 81087 = L₁ := by
      grind
    have x89 : c₅.nreg 81089 = s₀ := by
      rw [f₅ _ (by norm_num) (by norm_num) (by unfold VertW; omega) (by norm_num), w89]
    have k0₅ := k0_of hE hI₅
    have F5 : agreesOn q c₅ c₃, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071 :=
      fun q a b h1 h2 => by rw [f₅ q a b h1 h2, f₄ q a b h1 h2]
    by_cases a : c₅.nreg 81011 < c₅.nreg 81088
    · refine (FRS.ifT a (vOff_fs hE hB hBT hI₅ hw₅ (by norm_num)
        (by omega) (by omega) hnW (by unfold k1K at hroom; omega))).mono
        (by omega) fun c₆ ⟨hw₆, f₆, m₆, t₆⟩ => ⟨hw₆, fun q a b h1 h2 => by
          rw [f₆ q a b h1 h2, F5 q a b h1 h2], fun h => m₆ (m₅ (m₄ (by rw [G07 _ le_rfl (by norm_num)]; omega))), ?_⟩
      rw [x89, x87] at t₆
      intro reg hr hch v hv hvs σb hσb hg
      rcases hv with rfl | rfl | ⟨-, rfl⟩
      · exact m₆ (m₅ (t₄ reg hr hch hvs σb hσb hg))
      · exact m₆ (t₅ reg hr hch hvs σb hσb hg)
      · rcases hcase with ⟨h0, -, h2⟩ | ⟨h0, h1, -⟩
        · omega
        · rw [← h1] at hvs hg; exact t₆ reg hr hch hvs σb hσb hg
    · refine (FRS.ifF a (FRS.skip (K := 0) hI₅ ⟨hw₅, F5, fun h => m₅ (m₄ (by rw [G07 _ le_rfl (by norm_num)]; omega)), ?_⟩)).mono
        (by omega) fun _ h => h
      intro reg hr hch v hv hvs σb hσb hg
      rcases hv with rfl | rfl | ⟨h3, rfl⟩
      · exact m₅ (t₄ reg hr hch hvs σb hσb hg)
      · exact t₅ reg hr hch hvs σb hσb hg
      grind
  -- the facts at `c₆`
  have nV : agreesOn q c₆ c₃, (q = 81089 ∨ q = 81086 ∨ q = 81087 ∨ q = 81088 ∨ q = 81133 ∨ q = 81134 ∨
      q = 81140 ∨ q = 81141 ∨ q = 81081) := fun q hq =>
    f₆ q (by omega) (by omega) (by unfold VertW; omega) (by omega)
  have u89 : c₆.nreg 81089 = s₀ := by rwd [nV, s89]
  have u86 : c₆.nreg 81086 = tp := by rwd [nV, p86]
  have u87 : c₆.nreg 81087 = L₁ := by rwd [nV, hL₁]
  have u88 : c₆.nreg 81088 = L₂ := by rwd [nV, hL₂]
  have u33 : c₆.nreg 81133 = Dα := by rwd [nV, show c₃.nreg 81133 = Dα by grind]
  have u34 : c₆.nreg 81134 = Bα := by rwd [nV, show c₃.nreg 81134 = Bα by grind]
  have G₆ : agreesOn q c₆ c, 81011 ≤ q → q < 83000 → ¬ K1W q := fun q a b hq => by
    rw [f₆ q a b (fun h => hq (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl h))))))
      fun h => hq (Or.inl (Or.inr (Or.inl (Or.inr (by omega))))), G₃ q a b hq]
  -- the stretches
  obtain ⟨hst1, hst2⟩ := piece_stretches hs hmn hV
  have hS1 : Stretch E.M Cα s₀ (6 + tp) L₁ := by
    rcases hcase with ⟨h0, h1, -⟩ | ⟨h0, h1, -⟩
    · rw [h1]; exact hst1 h0
    · rw [h1]; exact (hst2 h0).1
  have hPC : ∀ {g g' L : ℕ}, Stretch E.M Cα g g' L → PCtx E c₀ Cα Hs N g g' L Dα Bα :=
    fun hS => ⟨hS, hQ, hcan.1, ⟨_, hcan.2.2.2⟩, hNW, hCD, hwf, by omega⟩
  -- the first stretch
  refine FRS.seq
    (str1_fs hE hB hI₆ (by omega))
    (fun c₇ hI₇ hA₇ ⟨a30, a31, a32, a35, f₇⟩ => ?_) |>.mono le_rfl fun _ h => h
  rw [u89] at a30; rw [u86] at a31; rw [u87] at a32; rw [u86, u87] at a35
  have hR₇ : SRegs c₇ s₀ (6 + tp) L₁ Dα Bα := ⟨a30, a31, a32,
    by rwd [f₇, u33],
    by rwd [f₇, u34], by omega⟩
  have b40 : c₇.nreg 81140 = c.nreg 81140 := by
    rwd [f₇, show c₆.nreg 81140 = c.nreg 81140 by
        rwd [nV, G₃ _ (by norm_num) (by norm_num) (by unfold K1W DescW NodeW LeafW KeyW VertW; omega)]]
  have b41 : c₇.nreg 81141 = c.nreg 81141 := by
    rwd [f₇, show c₆.nreg 81141 = c.nreg 81141 by
        rwd [nV, G₃ _ (by norm_num) (by norm_num) (by unfold K1W DescW NodeW LeafW KeyW VertW; omega)]]
  refine FRS.seq (desc_fs hE hB hBT hI₇ (hw₆.congr' fun q a b => f₇ q (by omega) (by omega) (by omega) (by omega)) (hPC hS1) hR₇ hcan.2.2.2 hdW (by grind)
    hnW h2α hWa (by unfold k1K at hroom; omega))
    fun c₈ hI₈ hA₈ ⟨hw₈, f₈, m₈, t₈⟩ => ?_
  have nD : agreesOn q c₈ c₇, (q = 81089 ∨ q = 81087 ∨ q = 81088 ∨ q = 81133 ∨ q = 81134 ∨ q = 81140 ∨
      q = 81141) := fun q hq =>
    f₈ q (by omega) (by omega) (by unfold DescW NodeW LeafW KeyW VertW; omega)
  have v88 : c₈.nreg 81088 = L₂ := by
    rwd [nD, f₇, u88]
  have k0₈ := k0_of hE hI₈
  have G₈ : agreesOn q c₈ c, 81011 ≤ q → q < 83000 → ¬ K1W q := fun q a b hq => by
    rw [f₈ q a b fun h => hq (Or.inl h), f₇ q (fun h => hq (Or.inr (by omega)))
      (fun h => hq (Or.inr (by omega)))
      (fun h => hq (Or.inr (by omega)))
      fun h => hq (Or.inr (Or.inr ⟨by omega, by omega⟩)), G₆ q a b hq]
  have m8 : c.nreg 81007 = 1 → c₈.nreg 81007 = 1 := fun h => m₈ (by
    rw [f₇ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact m₆ h)
  have t8' : SComp E c₀ c Cα N s₀ (6 + tp) L₁ (c₈.nreg 81007) := by
    intro_reg
    rw [← b40, ← b41] at hJa hJr
    exact t₈ reg ai bi aj bj dX regα T hD hJa hJr
  have t6' : ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] → ∀ v,
      (v = s₀ ∨ v = (s₀ + Cα.m) % E.M.W.n ∨
        (2 * Cα.m < tp + Cα.m ∧ v = (s₀ + (2 * Cα.m - tp)) % E.M.W.n)) →
      VSet E v → ∀ σb, σb ≤ 1 → GoodAt E reg v σb → c₈.nreg 81007 = 1 :=
    fun reg hr hch v hv hvs σb hσb hg => m₈ (by
      rwd [f₇]
      exact t₆ reg hr hch v hv hvs σb hσb hg)
  by_cases a : c₈.nreg 81011 < c₈.nreg 81088
  · have h2c := hL2p.1 (by rw [k0₈, v88] at a; exact a)
    obtain ⟨-, hL1e, hL2e⟩ : 2 * Cα.m < tp + Cα.m ∧ L₁ = 2 * Cα.m - tp ∧
        L₂ = Cα.m - (2 * Cα.m - tp) := by
      rcases hcase with ⟨h0, -⟩ | h
      · omega
      · exact h
    have hS2 : Stretch E.M Cα ((s₀ + L₁) % E.M.W.n) 6 L₂ := by
      rw [hL1e, hL2e]; exact (hst2 h2c).2
    have w89 : c₈.nreg 81089 = s₀ := by
      rwd [nD, f₇, u89]
    have w87 : c₈.nreg 81087 = L₁ := by
      rwd [nD, f₇, u87]
    refine (FRS.ifT a (FRS.seq (K₂ := descK E Cα N (decDepth 4 N.nChords)) (str2_fs hE hB hI₈ (by rwa [w89])
      (by omega) hnW (by omega))
      fun c₉ hI₉ hA₉ ⟨d30, d31, d32, d35, f₉⟩ => ?_)).mono (by omega) fun _ h => h
    rw [w89, w87] at d30; rw [v88] at d32 d35
    have hR₉ : SRegs c₉ ((s₀ + L₁) % E.M.W.n) 6 L₂ Dα Bα := ⟨d30, d31, d32,
      by rwd [f₉, nD,
        f₇, u33],
      by rwd [f₉, nD,
        f₇, u34], d35⟩
    have e40 : c₉.nreg 81140 = c.nreg 81140 := by
      rwd [f₉, nD, b40]
    have e41 : c₉.nreg 81141 = c.nreg 81141 := by
      rwd [f₉, nD, b41]
    refine (desc_fs hE hB hBT hI₉ (hw₈.congr' fun q a b => f₉ q (by omega) (by omega) (by omega)
        (by omega)) (hPC hS2) hR₉ hcan.2.2.2 hdW (by rw [e40, e41]; exact hJ)
      hnW h2α hWa (by unfold k1K at hroom; omega)).mono le_rfl
      fun c' ⟨hw', f', m', t'⟩ => ⟨hw', fun q a b hq => ?_, fun h => m' (by
        rw [f₉ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact m8 h),
        J, hV, fun reg hr hch v hv hvs σb hσb hg => m' (by
          rw [f₉ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
          exact t6' reg hr hch v hv hvs σb hσb hg), fun h => absurd h (by omega), fun _ => ⟨?_, ?_⟩⟩
    · rw [f' q a b fun h => hq (Or.inl h), f₉ q (fun h => hq (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        (fun h => hq (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        (fun h => hq (Or.inr (Or.inr ⟨by omega, by omega⟩)))
        fun h => hq (Or.inr (Or.inr ⟨by omega, by omega⟩)), G₈ q a b hq]
    · rw [← hL1e]
      intro_reg
      exact m' (by rw [f₉ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
                   exact t8' reg ai bi aj bj dX regα T hD hJa hJr)
    · rw [← hL1e, show Cα.m - L₁ = L₂ by omega]
      intro_reg
      rw [← e40, ← e41] at hJa hJr
      exact t' reg ai bi aj bj dX regα T hD hJa hJr
  · have hL2 : L₂ = 0 := by omega
    have h1c : tp + Cα.m ≤ 2 * Cα.m := by
      by_contra h; exact absurd (hL2p.2 (by omega)) (by omega)
    refine (FRS.ifF a (FRS.skip (K := 0) hI₈ ⟨hw₈, G₈, m8, J, hV, t6', fun _ => ?_,
      fun h => absurd h (by omega)⟩)).mono (by omega) fun _ h => h
    rw [← show L₁ = Cα.m by rcases hcase with ⟨-, h1, -⟩ | ⟨h0, -, -⟩ <;> omega]; exact t8'
