module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.RestoreFRef
public import Chazelle.Core.RestoreFKind0
public import Chazelle.Core.RestoreFSide
public import Chazelle.Core.RestoreLeafMath

/-!
# WP-E, the search on the RAM (`FindOK`), part 21: the leaf of the descent

At the leaf region `r` (`81121`) of the piece's normal form (handle `81134`), visit the arcs of
`r` one by one; on an arc, visit `arcCnt` walk vertices of `Cα`'s walk from the start edge, and
test (both directions) the host vertex of every visited vertex strictly inside the stretch.

* `arcLoad`: the arc `j = arcs(r)[t]` (`81102`) and its ends `(81103, 81106)`, `(81107, 81108)`.
-/

namespace Chazelle.Core.Restore

@[expose] public section

open Machine Programs

variable {B : Finset ℕ} {N Nα : NF} {P : Polygon} {W a b K nc se sh ee eh j w r g g' L Dα Bα : ℕ}
  {S : Stmt} {Q : Config → Prop} {Cα : Chain} {H Hα : Host} {cs d d' : Config}

/-- The reads of the arc index `j = arcs(r)[t]`. -/
def arcL1 : List Instr :=
  [.addN 81114 81134 81015, .loadN 81114 81114, .addN 81114 81114 81121,
    .addN 81114 81114 81121, .addN 81114 81114 81121, .addN 81114 81114 81121,
    .addN 81114 81114 81121, .addN 81114 81114 81012, .loadN 81114 81114,
    .addN 81115 81134 81016, .loadN 81115 81115, .addN 81114 81115 81114,
    .addN 81114 81114 81100, .loadN 81102 81114]

/-- The reads of the ends of the arc `j`. -/
def arcL2 : List Instr :=
  [.addN 81114 81134 81014, .addN 81114 81114 81012, .loadN 81114 81114,
    .addN 81114 81114 81102, .addN 81114 81114 81102, .addN 81114 81114 81102,
    .addN 81114 81114 81102, .addN 81114 81114 81102, .addN 81114 81114 81012,
    .loadN 81103 81114, .addN 81114 81114 81012, .loadN 81106 81114,
    .addN 81114 81114 81012, .loadN 81107 81114, .addN 81114 81114 81012, .loadN 81108 81114]

/-- **The arc of the leaf at index `t`.** -/
def arcLoad : Stmt := Stmt.block arcL1 ;; Stmt.block arcL2

variable {E : FEnv} {c₀ c : Config}

set_option hygiene false

local macro "simp_arcL2" : tactic => `(tactic| (
    simp only [arcL2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> simp only [dstI] <;> omega))

local macro "rw_e₂" : tactic => `(tactic| (
    rw [e₂]; simp [arcL2, regB, regI, upd, k3₁, k1₁, w34, v02, m₁, e4]
    grind))

theorem arcLoad_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N)
    (hr : c.nreg 81121 < N.nRegions) (ht : c.nreg 81100 < (N.region (c.nreg 81121)).arcs.length)
    (hj : (N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0 < N.arcs.length) :
    FRS B E.P E.W c₀ arcLoad c 30 (fun c' =>
      c'.nreg 81102 = (N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0 ∧
      c'.nreg 81103 = (N.arc ((N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0)).s.edge ∧
      c'.nreg 81106 = (N.arc ((N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0)).s.hgt ∧
      c'.nreg 81107 = (N.arc ((N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0)).e.edge ∧
      c'.nreg 81108 = (N.arc ((N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0)).e.hgt ∧
      keeps c' c [81102, 81103, 81106, 81107, 81108, 81114, 81115]) := by
  have_hN
  obtain ⟨hB7, -, hab, hrb, hlb, -⟩ := nf_bounds hN'
  have_hA0
  obtain ⟨-, -, -, hl, -⟩ := hN'.nfAt.2.2.2.2.2.2.2.1 _ hr
  obtain ⟨-, s1, s2, s3, s4⟩ := hN'.nfAt.2.2.2.2.2.2.1 _ hj
  have b1 := hrb _ hr
  have b2 := auto hlb
  have_b3
  refine FRS.seq (K₂ := 16) (FRS.block hB _ hI (by
      simp only [arcL1, okB, okI, regI, upd]
      simp only [FScr, FOut, k5, k7, k1]
      norm_num
      try rw [show c.nmem (c.nreg 81134 + 5) + c.nreg 81121 + c.nreg 81121 + c.nreg 81121 +
      c.nreg 81121 + c.nreg 81121 + 1 = c.nmem (c.nreg 81134 + 5) + 5 * c.nreg 81121 + 1 by ring]
      (repeat' apply And.intro) <;> omega)) fun c₁ hI₁ hA₁ h₁ => ?_
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem arcL1 c.nreg q := fun q => by rw [h₁]
  have m₁ : c₁.nmem = c.nmem := by grind
  have v02 : c₁.nreg 81102 = (N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0 := by
    rw [e₁]; simp [arcL1, regB, regI, upd, k5, k7, k1]
    grind
  have f₁ : keeps c₁ c [81102, 81114, 81115] := fun q h1 h2 h3 => by
    rw [e₁]; refine regB_other _ _ _ fun i hi => ?_
    simp only [arcL1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases_hi_2
  obtain ⟨-, -, k3₁, k1₁⟩ := fx c₁ hI₁
  have w34 := auto f₁ 81134
  have e4 : c.nreg 81134 + 3 + 1 = c.nreg 81134 + 4 := by ring
  generalize hjdef : (N.region (c.nreg 81121)).arcs.getD (c.nreg 81100) 0 = j at v02 b3 s1 s2 s3 s4 ⊢
  -- stage 2
  refine (FRS.block hB _ hI₁ (by
      simp only [arcL2, okB, okI, regI, upd]
      simp only [FScr, FOut, k3₁, k1₁, w34, v02, m₁]
      norm_num
      rw [e4]
      omega)).mono (by simp [arcL2]) fun c₂ h₂ => ?_
  have e₂ : ∀ q, c₂.nreg q = regB c₁.nmem arcL2 c₁.nreg q := fun q => by rw [h₂]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · rw [e₂, regB_other _ _ _ fun i hi => ?_, v02]
    simp_arcL2
  · rw [e₂]; simp [arcL2, regB, regI, upd, k3₁, k1₁, w34, v02, m₁, e4]; grind
  · rw_e₂
  · rw_e₂
  · rw_e₂
  · rw [e₂, regB_other _ _ _ fun i hi => ?_, auto f₁ q]
    simp_arcL2

/-- Run `S` if `a = b`. -/
def ifEq (a b : ℕ) (S : Stmt) : Stmt := .ifLtN a b .skip (.ifLtN b a .skip S)

theorem FRS.ifEq_eq
    (h : c.nreg a = c.nreg b) (hS : FRS B P W c₀ S c K Q) :
    FRS B P W c₀ (ifEq a b S) c (K + 4) Q :=
  auto (FRS.ifF (by omega) (auto FRS.ifF)).mono

theorem FRS.ifEq_ne
    (hI : FInv W c₀ c) (h : c.nreg a ≠ c.nreg b) (hq : Q c) :
    FRS B P W c₀ (ifEq a b S) c (K + 4) Q := by
  by_cases_h1
  · exact auto (FRS.ifT h1 (FRS.skip (K := 0) hI hq)).mono
  · exact auto (FRS.ifF h1 (auto FRS.ifT _ (FRS.skip (K := 0) hI hq))).mono

/-- **The count of an arc**: `w` (`81110`), the count (`81104`), the next arc index. -/
def cntS : Stmt :=
  Stmt.block [.constN 81110 0, .loadN 81111 81134] ;;
    .ifLtN 81011 81111 (ifEq 81103 81107
        (cmpA 81112 81103 81106 81107 81108 ;; Stmt.block [.copyN 81110 81112])) .skip ;;
      Stmt.block [.addN 81104 81107 81105, .subN 81104 81104 81103] ;;
        .ifLtN 81104 81105 .skip (Stmt.block [.subN 81104 81104 81105]) ;;
          Stmt.block [.addN 81104 81104 81012] ;;
            ifEq 81103 81107 (.ifLtN 81011 81110 .skip
                (Stmt.block [.addN 81104 81104 81105])) ;;
              Stmt.block [.addN 81100 81100 81012]

/-- The cost bound of `cntS`. -/
def csK : ℕ := 11040

attribute [grind =] csK

/-- The bit `w` of an arc with ends `(se, sh)`, `(ee, eh)` (normal form with `nc` chords). -/
noncomputable def wBit (Cα : Chain) (Q : Polygon) (nc se sh ee eh : ℕ) : ℕ := by
  classical
  exact if 0 < nc ∧ se = ee ∧ Cα.model.key Q ⟨se, sh⟩ < Cα.model.key Q ⟨ee, eh⟩
    then 1 else 0

theorem wBit_spec {Q : Polygon} :
    wBit Cα Q nc se sh ee eh = 0 ∨
      Cα.model.key Q ⟨se, sh⟩ < Cα.model.key Q ⟨ee, eh⟩ := by
  grind [wBit]

/-- The registers `cntS` writes. -/
def CsW (q : ℕ) : Prop := KeyW q ∨ q = 81100 ∨ q = 81104 ∨ (81110 ≤ q ∧ q ≤ 81113)

attribute [grind =] CsW

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B)
include hE hB

theorem cntS_fs (hI : FInv E.W c₀ c)
 (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N)
    (hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c.nreg 81133))
    (hC : ChainDescAt c₀.nmem (c.nreg 81133) E.P.sheared H Cα) (hWm : 2 * Cα.m + 7 ≤ E.W)
    (hse : c.nreg 81103 < c.nreg 81105) (hee : c.nreg 81107 < c.nreg 81105)
    (hNW : 2 * c.nreg 81105 ≤ E.W)
    (hpos : 0 < N.nChords → PosOK Cα E.P.sheared E.P.n ⟨c.nreg 81103, c.nreg 81106⟩ ∧
      PosOK Cα E.P.sheared E.P.n ⟨c.nreg 81107, c.nreg 81108⟩)
    (htW : c.nreg 81100 + 1 ≤ E.W)
    (hroom : c.nreg ALLOC + csK ≤ E.W) :
    FRS B E.P E.W c₀ cntS c csK (fun c' =>
      c'.nreg 81104 = arcCnt (c.nreg 81105) (c.nreg 81103) (c.nreg 81107) (c'.nreg 81110) ∧
      c'.nreg 81110 = wBit Cα E.P.sheared N.nChords (c.nreg 81103) (c.nreg 81106) (c.nreg 81107)
        (c.nreg 81108) ∧
      c'.nreg 81100 = c.nreg 81100 + 1 ∧
      agreesOn q c' c, 80000 ≤ q → q < 90000 → ¬ CsW q) := by
  have k0 := k0_of hE hI
  have_k1
  have_hN
  refine FRS.seq (K₂ := csK - 2) (FRS.block hB _ hI (by
      simp only [okB, okI, FScr, FOut]; norm_num)) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
    (by grind) fun _ h => h
  have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.constN 81110 0, .loadN 81111 81134] c.nreg q :=
    fun q => by rw [h₁]
  have v10 : c₁.nreg 81110 = 0 := by rw [e₁]; simp [regB, regI, upd]
  have v11 : c₁.nreg 81111 = N.nChords := by rw [e₁]; exact hN'.nfAt.1
  have f₁ : keeps c₁ c [81110, 81111] := fun q h1 h2 => by
    rw_e₁
  have hA₁' : c₁.nreg ALLOC = c.nreg ALLOC := f₁ _ (by grind) (by grind)
  have r := fun q (h : 81100 ≤ q ∧ q ≤ 81109) => f₁ q (by omega) (by omega)
  have k0₁ := k0_of hE hI₁
  refine FRS.seq (K₁ := 11017) (K₂ := 18) (Q₁ := fun c' =>
      c'.nreg 81110 = wBit Cα E.P.sheared N.nChords (c.nreg 81103) (c.nreg 81106) (c.nreg 81107)
        (c.nreg 81108) ∧
      agreesOn q c' c₁, 80000 ≤ q → q < 90000 → ¬ KeyW q → q ≠ 81110 → q ≠ 81112 → q ≠ 81113) ?_ (fun c₂ hI₂ hA₂ ⟨hw₂, f₂⟩ => ?_) |>.mono
    (by grind) fun _ h => h
  · by_cases a1 : c₁.nreg 81011 < c₁.nreg 81111
    swap
    · refine (FRS.ifF a1 (FRS.skip (K := 0) hI₁ ⟨?_, by omega⟩)).mono
        (by omega) fun _ h => h
      rw [v10]; unfold wBit; rwd [ite_eq_right]
    refine (FRS.ifT a1 ?_).mono (K := 11017) (by omega) fun _ h => h
    have hpos' := hpos (by rw [v11, k0₁] at a1; exact a1)
    by_cases e : c₁.nreg 81103 = c₁.nreg 81107
    swap
    · grind [FRS.ifEq_ne, wBit]
    refine FRS.ifEq_eq e ((FRS.seq (K₂ := 1) (cmpA_fs₀ hE hB hI₁ (by grind)
      (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind)
      (by rwa [show c₁.nreg 81133 = c.nreg 81133 by grind]) hWm
      (by grind)
      (by grind)
      (by grind)) fun c' hI' _ ⟨b12, _, f'⟩ => ?_).mono (by norm_num) fun _ h => h)
    refine (FRS.block hB _ hI' (by
        simp only [okB, okI, FScr, FOut]; norm_num)).mono (by simp) fun c'' h'' => ?_
    have e' : ∀ q, c''.nreg q = regB c'.nmem [.copyN 81110 81112] c'.nreg q := fun q => by rw [h'']
    refine ⟨?_, fun q a b hk h1 h2 h3 => ?_⟩
    · rw_e
      have hb := b12
      rwd [r, r,
        r, r] at hb
      have he : c.nreg 81103 = c.nreg 81107 := by
        grind
      unfold wBit
      by_cases hk : Cα.model.key E.P.sheared ⟨c.nreg 81103, c.nreg 81106⟩ <
          Cα.model.key E.P.sheared ⟨c.nreg 81107, c.nreg 81108⟩
      · rw [auto ite_eq_left]; exact hb.2.2 hk
      · rw [auto ite_eq_right]
        have := hb.1; have h2 : c'.nreg 81112 ≠ 1 := fun h => hk (hb.2.1 h); omega
    · rw [e']; simp only [regB, regI, upd, ite_eq_right h1]; grind
  -- stage 3 on: the count
  have r₂ : agreesOn q c₂ c, 81100 ≤ q → q ≤ 81109 := fun q a b => by
    rw [auto f₂ q,
      auto f₁ q]
  have k1₂ : c₂.nreg 81012 = 1 := by grind
  have k0₂ := k0_of hE hI₂
  have x05 := auto r₂ 81105
  have x00 := auto r₂ 81100
  refine FRS.seq (K₂ := 16) (FRS.block hB _ hI₂ (by
      grind [okI, okB])) (fun c₃ hI₃ hA₃ h₃ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₃ : ∀ q, c₃.nreg q = regB c₂.nmem [.addN 81104 81107 81105, .subN 81104 81104 81103]
      c₂.nreg q := fun q => by rw [h₃]
  have u04 : c₃.nreg 81104 = c.nreg 81107 + c.nreg 81105 - c.nreg 81103 := by
    rw [e₃]; simp [regB, regI, upd, r₂ 81103 (by norm_num) (by norm_num), x05, r₂ 81107 (by norm_num) (by norm_num)]
  have f₃ : keeps c₃ c₂ [81104] := fun q h => by
    rw_e₃
  have u05 : c₃.nreg 81105 = c.nreg 81105 := by grind
  -- the modulus
  refine FRS.seq (K₁ := 3) (K₂ := 13) (Q₁ := fun c' =>
      c'.nreg 81104 = (c.nreg 81107 + c.nreg 81105 - c.nreg 81103) % c.nreg 81105 ∧
      keeps c' c₃ [81104]) ?_ (fun c₄ hI₄ hA₄ ⟨u04', f₄⟩ => ?_) |>.mono
    (by omega) fun _ h => h
  · by_cases a : c₃.nreg 81104 < c₃.nreg 81105
    · refine_ifT_3
      rw [u04] at a ⊢; rw [u05] at a; rw [Nat.mod_eq_of_lt a]
    · refine_ifF_3
      have e' : ∀ q, c'.nreg q = regB c₃.nmem [.subN 81104 81104 81105] c₃.nreg q :=
        fun q => by rw [h']
      refine_q
      rw [u04, u05] at *
      rwd [Nat.mod_eq_sub_mod, auto Nat.mod_eq_of_lt]
  have hN0 : 0 < c.nreg 81105 := by omega
  have hml := Nat.mod_lt (c.nreg 81107 + c.nreg 81105 - c.nreg 81103) hN0
  refine FRS.seq (K₂ := 12) (FRS.block hB _ hI₄ (by
      grind [okI, okB])) (fun c₅ hI₅ hA₅ h₅ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₅ : ∀ q, c₅.nreg q = regB c₄.nmem [.addN 81104 81104 81012] c₄.nreg q := fun q => by
    rw [h₅]
  have v₅ : c₅.nreg 81104 = (c.nreg 81107 + c.nreg 81105 - c.nreg 81103) % c.nreg 81105 + 1 := by
    rw [e₅]; simp [regB, regI, upd, show c₄.nreg 81012 = 1 by grind, u04']
  have f₅ : keeps c₅ c₂ [81104] := fun q h => by
    rw [e₅]; simp [regB, regI, upd, h]; grind
  have y03 : c₅.nreg 81103 = c.nreg 81103 := by grind
  have y07 : c₅.nreg 81107 = c.nreg 81107 := by grind
  have y10 : c₅.nreg 81110 = c₂.nreg 81110 := auto f₅
  have k0₅ := k0_of hE hI₅
  refine FRS.seq (K₁ := 7) (K₂ := 5) (Q₁ := fun c' =>
      c'.nreg 81104 = arcCnt (c.nreg 81105) (c.nreg 81103) (c.nreg 81107) (c₂.nreg 81110) ∧
      keeps c' c₅ [81104]) ?_ (fun c₆ hI₆ hA₆ ⟨v₆, f₆⟩ => ?_) |>.mono
    (by omega) fun _ h => h
  · unfold arcCnt
    by_cases e : c₅.nreg 81103 = c₅.nreg 81107
    · refine FRS.ifEq_eq e ?_
      by_cases a : c₅.nreg 81011 < c₅.nreg 81110
      · refine (FRS.ifT a (FRS.skip (K := 0) hI₅ ⟨?_, by omega⟩)).mono (by omega)
          fun _ h => h
        rwd [v₅, ite_eq_right]
      · refine (FRS.ifF a (FRS.block hB _ hI₅ (by
            grind [okI, okB]))).mono (by simp) fun c' h' => ?_
        have e' : ∀ q, c'.nreg q = regB c₅.nmem [.addN 81104 81104 81105] c₅.nreg q :=
          fun q => by rw [h']
        refine_q
        rwd [v₅, show c₅.nreg 81105 = c.nreg 81105 by grind, ite_eq_left]
    · refine FRS.ifEq_ne hI₅ e ⟨?_, by omega⟩
      grind
  have k1₆ : c₆.nreg 81012 = 1 := by grind
  have z00 : c₆.nreg 81100 = c.nreg 81100 := by grind
  refine (FRS.block hB _ hI₆ (by
      simp only [okB, okI, FScr, FOut, k1₆, z00]; grind)).mono (by simp) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c₆.nmem [.addN 81100 81100 81012] c₆.nreg q := fun q => by
    rw [h']
  have f' : keeps c' c₆ [81100] := fun q hq => by
    rw_e_4
  have w' : c'.nreg 81110 = c₂.nreg 81110 := by
    grind
  refine ⟨by grind, by omega, ?_, fun q a b hq => ?_⟩
  · rw [e']; simp [regB, regI, upd, k1₆, z00]
  · rw [auto f' q, auto f₆ q, auto f₅ q,
      auto f₂ q, auto f₁ q]

/-- **A vertex step of the leaf**: test the host vertex of `v` (`81103`) if `v` is strictly inside
the stretch, then `v ← v + 1 mod N`, `cnt ← cnt - 1`. -/
def vStep (sT : Stmt) : Stmt :=
  .ifLtN 81131 81103 (.ifLtN 81103 81135
      (Stmt.block [.subN 81071 81103 81131, .addN 81071 81071 81130] ;;
        .ifLtN 81071 81017 .skip (Stmt.block [.subN 81071 81071 81017]) ;; vTest sT)
      .skip) .skip ;;
    Stmt.block [.addN 81103 81103 81012, .subN 81104 81104 81012] ;;
      .ifLtN 81103 81105 .skip (Stmt.block [.constN 81103 0])

/-- The cost bound of `vStep`. -/
def vsK (E : FEnv) : ℕ := tvK E + 20

theorem vStep_fs
    (hBT : restoreBands ∪ E.Bo ⊆ B) (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hv : c.nreg 81103 < c.nreg 81105) (hNW : 2 * c.nreg 81105 ≤ E.W)
    (hg : c.nreg 81130 < E.M.W.n) (hL : c.nreg 81135 - c.nreg 81131 ≤ E.M.W.n)
    (hnW : 2 * E.M.W.n ≤ E.W) (hroom : c.nreg ALLOC + vsK E ≤ E.W) :
    FRS B E.P E.W c₀ (vStep E.sT) c (vsK E) (fun c' => FWin E c' ∧
      c'.nreg 81103 = (c.nreg 81103 + 1) % c.nreg 81105 ∧ c'.nreg 81104 = c.nreg 81104 - 1 ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071 → q ≠ 81103 → q ≠ 81104) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (c.nreg 81131 < c.nreg 81103 → c.nreg 81103 < c.nreg 81135 →
        ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
          VSet E ((c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n) → ∀ σb, σb ≤ 1 →
          GoodAt E reg ((c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n) σb →
          c'.nreg 81007 = 1)) := by
  have_n17
  refine FRS.seq (K₁ := tvK E + 15) (K₂ := 5) (Q₁ := fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (c.nreg 81131 < c.nreg 81103 → c.nreg 81103 < c.nreg 81135 →
        ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
          VSet E ((c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n) → ∀ σb, σb ≤ 1 →
          GoodAt E reg ((c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n) σb →
          c'.nreg 81007 = 1)) ?_ (fun c₁ hI₁ hA₁ ⟨hw₁, f₁, m₁, g₁⟩ => ?_) |>.mono
    (by unfold vsK; omega) fun _ h => h
  · by_cases a1 : c.nreg 81131 < c.nreg 81103
    swap
    · exact auto (FRS.ifF a1 (FRS.skip (K := 0) hI ⟨hw, fun _ _ _ _ _ => rfl, id,
        fun h => absurd h a1⟩)).mono _ fun _ h => h
    refine_ifT_2
    by_cases a2 : c.nreg 81103 < c.nreg 81135
    swap
    · exact auto (FRS.ifF a2 (FRS.skip (K := 0) hI ⟨hw, fun _ _ _ _ _ => rfl, id,
        fun _ h => absurd h a2⟩)).mono _ fun _ h => h
    refine (FRS.ifT a2 ?_).mono le_rfl fun _ h => h
    refine FRS.seq (K₂ := tvK E + 9) (FRS.block hB _ hI (by
        simp only [okB, okI, regI, upd, FScr, FOut]; grind)) (fun c₁ hI₁ hA₁ h₁ => ?_) |>.mono
      (by grind) fun _ h => h
    simp only [List.length_cons, List.length_nil] at hA₁
    have e₁ : ∀ q, c₁.nreg q = regB c.nmem [.subN 81071 81103 81131, .addN 81071 81071 81130]
        c.nreg q := fun q => by rw [h₁]
    have v71 : c₁.nreg 81071 = c.nreg 81103 - c.nreg 81131 + c.nreg 81130 := by
      rw [e₁]; simp [regB, regI, upd]
    have f₁ : keeps c₁ c [81071] := fun q h => by
      rw_e₁_2
    have n17₁ : c₁.nreg 81017 = E.M.W.n := by grind
    have hlt : c.nreg 81103 - c.nreg 81131 + c.nreg 81130 < 2 * E.M.W.n := by omega
    refine FRS.seq (K₁ := 3) (K₂ := tvK E + 4) (Q₁ := fun c' =>
        c'.nreg 81071 = (c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n ∧
        keeps c' c [81071]) ?_ (fun c₂ hI₂ hA₂ ⟨v₂, f₂⟩ => ?_) |>.mono
      (by omega) fun _ h => h
    · by_cases a : c₁.nreg 81071 < c₁.nreg 81017
      · refine_ifT
        rw [v71, n17₁] at *
        rw [auto Nat.mod_eq_of_lt]; ring
      · refine_ifF
        have_e_3
        rw_e
        rw [v71, n17₁] at *
        rw_auto_2
    refine (vTest_fs hE hB hBT hI₂ (auto hw.congr') (by rw [v₂]; exact auto Nat.mod_lt) (by unfold vsK at hroom; omega)).mono le_rfl
      fun c' ⟨w', fr', m', g'⟩ => ⟨w', by grind,
        by grind, fun _ _ reg hr hch hs σb hσb hg => ?_⟩
    rw [v₂] at g'
    exact g' reg hr hch hs σb hσb hg
  -- the step
  have_k1₁
  have z05 := f₁ 81105 (by norm_num) (by norm_num) (by unfold VertW; omega) (by norm_num)
  refine FRS.seq (K₂ := 3) (FRS.block hB _ hI₁ (by
      grind [okI, okB])) (fun c₂ hI₂ hA₂ h₂ => ?_) |>.mono
    (by simp) fun _ h => h
  have e₂ : ∀ q, c₂.nreg q = regB c₁.nmem [.addN 81103 81103 81012, .subN 81104 81104 81012]
      c₁.nreg q := fun q => by rw [h₂]
  have v03 : c₂.nreg 81103 = c.nreg 81103 + 1 := by rw [e₂]; simp [regB, regI, upd, k1₁, f₁ 81103 (by norm_num) (by norm_num) (by unfold VertW; omega) (by norm_num)]
  have v04 : c₂.nreg 81104 = c.nreg 81104 - 1 := by rw [e₂]; simp [regB, regI, upd, k1₁, f₁ 81104 (by norm_num) (by norm_num) (by unfold VertW; omega) (by norm_num)]
  have f₂ : keeps c₂ c₁ [81103, 81104] := fun q h1 h2 => by
    rw [e₂]; simp [regB, regI, upd, h1, h2]
  have v05 : c₂.nreg 81105 = c.nreg 81105 := by grind
  have fin : ∀ c' : Config, (keeps c' c₂ [81103]) →
      c'.nreg 81103 = (c.nreg 81103 + 1) % c.nreg 81105 →
      FWin E c' ∧ c'.nreg 81103 = (c.nreg 81103 + 1) % c.nreg 81105 ∧
      c'.nreg 81104 = c.nreg 81104 - 1 ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ VertW q → q ≠ 81071 → q ≠ 81103 → q ≠ 81104) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      (c.nreg 81131 < c.nreg 81103 → c.nreg 81103 < c.nreg 81135 →
        ∀ reg, E.M.NFRegs E.P.sheared E.N reg → (E.N.region E.r).chords ≠ [] →
          VSet E ((c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n) → ∀ σb, σb ≤ 1 →
          GoodAt E reg ((c.nreg 81130 + (c.nreg 81103 - c.nreg 81131)) % E.M.W.n) σb →
          c'.nreg 81007 = 1) := by
    intro c' hf h3
    have e07 : c'.nreg 81007 = c₁.nreg 81007 := by
      grind
    refine ⟨auto (hw₁.congr' fun q a b => auto f₂ q).congr', h3, by grind,
      by grind, by omega, by grind⟩
  by_cases a : c₂.nreg 81103 < c₂.nreg 81105
  · refine (FRS.ifT a (FRS.skip (K := 0) hI₂ (fin c₂ ((by omega)) ?_))).mono (by omega)
      fun _ h => h
    rw [v03] at a ⊢; rw [v05] at a; rw [Nat.mod_eq_of_lt a]
  · refine (FRS.ifF a (FRS.block hB _ hI₂ (by
        simp only [okB, okI, FScr, FOut]; norm_num))).mono (by simp) fun c' h' => ?_
    have e' : ∀ q, c'.nreg q = regB c₂.nmem [.constN 81103 0] c₂.nreg q := fun q => by rw [h']
    refine fin c' (fun q hq => by rw [e']; simp [regB, regI, upd, hq]) ?_
    rw_e
    rw [show c.nreg 81103 + 1 = c.nreg 81105 by omega, Nat.mod_self]

end

/-! ## The leaf loop -/

/-- The arc of index `t` of the region `r`. -/
def lj (N : NF) (r t : ℕ) : ℕ := (N.region r).arcs.getD t 0

/-- The count of the arc of index `t` of the region `r`. -/
noncomputable def lcnt (Cα : Chain) (Q : Polygon) (N : NF) (r nα t : ℕ) : ℕ :=
  arcCnt nα (N.arc (lj N r t)).s.edge (N.arc (lj N r t)).e.edge
    (wBit Cα Q N.nChords (N.arc (lj N r t)).s.edge (N.arc (lj N r t)).s.hgt
      (N.arc (lj N r t)).e.edge (N.arc (lj N r t)).e.hgt)

/-- The arc of index `t` covers `x₀` (for every admissible bit). -/
def Covered (Cα : Chain) (Q : Polygon) (N : NF) (r nα t x₀ : ℕ) : Prop :=
  ∀ w, (w = 0 ∨ Cα.model.key Q (N.arc (lj N r t)).s <
      Cα.model.key Q (N.arc (lj N r t)).e) →
    ∃ i, i < arcCnt nα (N.arc (lj N r t)).s.edge (N.arc (lj N r t)).e.edge w ∧
      ((N.arc (lj N r t)).s.edge + i) % nα = x₀

/-- A good vertex of the stretch for the leaf: strictly inside, with a good host candidate. -/
def LGood (E : FEnv) (g g' L x₀ : ℕ) : Prop :=
  g' < x₀ ∧ x₀ < g' + L ∧ ∃ reg, E.M.NFRegs E.P.sheared E.N reg ∧ (E.N.region E.r).chords ≠ [] ∧
    VSet E ((g + (x₀ - g')) % E.M.W.n) ∧ ∃ σb, σb ≤ 1 ∧
      GoodAt E reg ((g + (x₀ - g')) % E.M.W.n) σb

/-- The setup of the leaf. -/
def leafInitL : List Instr :=
  [.addN 81114 81134 81015, .loadN 81114 81114, .addN 81114 81114 81121,
    .addN 81114 81114 81121, .addN 81114 81114 81121, .addN 81114 81114 81121,
    .addN 81114 81114 81121, .loadN 81101 81114, .constN 81100 0, .constN 81104 0,
    .addN 81115 81133 81013, .loadN 81115 81115, .addN 81105 81115 81115,
    .addN 81105 81105 81016, .subN 81109 81101 81100]

/-- The loop guard: `cnt + (na - t)`. -/
def guardL : List Instr := [.subN 81109 81101 81100, .addN 81109 81109 81104]

/-- **The leaf.** -/
def leafS (sT : Stmt) : Stmt :=
  Stmt.block leafInitL ;; .whileLtN 81011 81109
    (.ifLtN 81011 81104 (vStep sT) (arcLoad ;; cntS) ;; Stmt.block guardL)

/-- The cost of a loop body of the leaf. -/
def lbK (E : FEnv) : ℕ := vsK E + csK + 34

/-- The registers the leaf writes. -/
def LeafW (q : ℕ) : Prop := KeyW q ∨ VertW q ∨ q = 81071 ∨ (81100 ≤ q ∧ q ≤ 81115)

attribute [grind =] LeafW

theorem arc_edges {Q : Polygon} (hNF : Cα.model.IsNF Q N)
    (hj : j < N.arcs.length) :
    (N.arc j).s.edge < Cα.model.W.n ∧ (N.arc j).e.edge < Cα.model.W.n := by
  obtain ⟨-, -, -, reg, -, -, harcs, -, -, -, hpp⟩ := hNF
  obtain ⟨hs, he⟩ := hpp j hj
  have harc := (harcs.1 j hj).2
  exact ⟨by exact_mod_cast (show ((N.arc j).s.edge : ℝ) < Cα.model.W.n by
                have := harc.2.1; have := hs.1
                unfold Model.key at *; linarith), by exact_mod_cast (show ((N.arc j).e.edge : ℝ) < Cα.model.W.n by
                                      have := harc.2.2.2.1; have := he.1
                                      unfold Model.key at *; linarith)⟩

theorem leafInit_fs (hE : FGood E c₀) (hB : dBands ⊆ B) (hI : FInv E.W c₀ c)
 (hN : NFWithin c₀.nmem (c.nreg 81134) (c₀.nreg ALLOC) N)
    (hr : c.nreg 81121 < N.nRegions)
    (hwf : ChainWF E.P (c₀.nreg ALLOC) c₀.nmem (c.nreg 81133))
    (hC : ChainDescAt c₀.nmem (c.nreg 81133) E.P.sheared H Cα) (hWm : 2 * Cα.m + 7 ≤ E.W) :
    FRS B E.P E.W c₀ (Stmt.block leafInitL) c 15 (fun c' =>
      c'.nreg 81101 = (N.region (c.nreg 81121)).arcs.length ∧ c'.nreg 81100 = 0 ∧
      c'.nreg 81104 = 0 ∧ c'.nreg 81105 = 2 * Cα.m + 7 ∧
      c'.nreg 81109 = (N.region (c.nreg 81121)).arcs.length ∧
      keeps c' c [81100, 81101, 81104, 81105, 81109, 81114, 81115]) := by
  have_hN
  obtain ⟨hB7, -, -, hrb, -⟩ := nf_bounds hN'
  obtain ⟨hC', hwf'⟩ := chain_keep hwf hC (hI.hm) hI.hA
  have_hA0
  have hD5 := hwf.1
  obtain ⟨hna, -⟩ := hN'.nfAt.2.2.2.2.2.2.2.1 _ hr
  have b1 := hrb _ hr
  have hm := hC'.2.2.2.1
  have_k5
  have_k7
  refine (FRS.block hB _ hI (by
      simp only [leafInitL, okB, okI, regI, upd]
      simp only [FScr, FOut, k5, k7, k2]
      norm_num
      omega)).mono (by simp [leafInitL]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem leafInitL c.nreg q := fun q => by rw [h']
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  · rw [e']; simp [leafInitL, regB, regI, upd, k5]; grind
  · rw [e']; simp [leafInitL, regB, regI, upd]
  · rw [e']; simp [leafInitL, regB, regI, upd]
  · rw [e']; simp [leafInitL, regB, regI, upd, k2, k7, hm]; ring
  · rw [e']; simp [leafInitL, regB, regI, upd, k5]; grind
  · rw_e_2
    simp only [leafInitL, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases_hi

/-- The total number of loop steps of the leaf. -/
noncomputable def lmu (Cα : Chain) (Q : Polygon) (N : NF) (r nα : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (N.region r).arcs.length, (lcnt Cα Q N r nα t + 1)

/-- The remaining loop steps of the leaf in the configuration `d`. -/
noncomputable def lmuAt (Cα : Chain) (Q : Polygon) (N : NF) (r nα : ℕ) (d : Config) : ℕ :=
  d.nreg 81104 + ∑ t ∈ Finset.Ico (d.nreg 81100) (N.region r).arcs.length, (lcnt Cα Q N r nα t + 1)

theorem arcCnt_pos {N : ℕ} : 1 ≤ arcCnt N se ee w := by grind

theorem arcCnt_le {N : ℕ} (hN : 0 < N) : arcCnt N se ee w ≤ 2 * N := by
  unfold arcCnt
  have := Nat.mod_lt (ee + N - se) hN
  grind

/-- **The invariant of the leaf loop** without the guard (from the leaf's start `c`). -/
def LInv0 (E : FEnv) (c : Config) (Cα : Chain) (Nα : NF) (r g g' L : ℕ) (d : Config) : Prop :=
  FWin E d ∧ (agreesOn q d c, 81011 ≤ q → q < 83000 → ¬ LeafW q) ∧
  (c.nreg 81007 = 1 → d.nreg 81007 = 1) ∧
  d.nreg 81101 = (Nα.region r).arcs.length ∧ d.nreg 81105 = 2 * Cα.m + 7 ∧
  d.nreg 81100 ≤ (Nα.region r).arcs.length ∧
  (d.nreg 81100 = 0 → d.nreg 81104 = 0) ∧
  (0 < d.nreg 81100 →
    d.nreg 81104 ≤ lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (d.nreg 81100 - 1) ∧
    d.nreg 81103 = ((Nα.arc (lj Nα r (d.nreg 81100 - 1))).s.edge +
      (lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (d.nreg 81100 - 1) - d.nreg 81104)) %
        (2 * Cα.m + 7)) ∧
  (∀ t', (t' + 1 < d.nreg 81100 ∨ (t' + 1 = d.nreg 81100 ∧ d.nreg 81104 = 0)) →
    ∀ x₀, LGood E g g' L x₀ → Covered Cα E.P.sheared Nα r (2 * Cα.m + 7) t' x₀ →
      d.nreg 81007 = 1) ∧
  (0 < d.nreg 81100 → ∀ x₀, LGood E g g' L x₀ → ∀ i,
    i < lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (d.nreg 81100 - 1) - d.nreg 81104 →
    ((Nα.arc (lj Nα r (d.nreg 81100 - 1))).s.edge + i) % (2 * Cα.m + 7) = x₀ →
      d.nreg 81007 = 1)

/-- **The invariant of the leaf loop.** -/
def LInv (E : FEnv) (c : Config) (Cα : Chain) (Nα : NF) (r g g' L : ℕ) (d : Config) : Prop :=
  LInv0 E c Cα Nα r g g' L d ∧
    d.nreg 81109 = d.nreg 81104 + ((Nα.region r).arcs.length - d.nreg 81100)

theorem LInv0.congr
    (h : LInv0 E cs Cα Nα r g g' L d) (he : keeps d' d [81109]) :
    LInv0 E cs Cα Nα r g g' L d' := by
  grind [LInv0, FWin]

/-- The guard keeps the invariant. -/
theorem guard_fs (hB : dBands ⊆ B)
 (hI : FInv E.W c₀ c) (h : LInv0 E cs Cα Nα r g g' L c)
    (hW : c.nreg 81104 + (Nα.region r).arcs.length ≤ E.W) :
    FRS B E.P E.W c₀ (Stmt.block guardL) c 2 (fun c' => LInv E cs Cα Nα r g g' L c' ∧
      lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) c' = lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) c) := by
  have l01 := h.2.2.2.1
  refine (FRS.block hB _ hI (by simp only [guardL, okB, okI, regI, upd, FScr, FOut]; grind)).mono (by simp [guardL]) fun c' h' => ?_
  have e' : ∀ q, c'.nreg q = regB c.nmem guardL c.nreg q := fun q => by rw [h']
  have f' : keeps c' c [81109] := fun q hq => by
    rw [e']; simp [guardL, regB, regI, upd, hq]
  refine ⟨⟨h.congr f', ?_⟩, ?_⟩
  · rw [auto f' 81104, auto f' 81100, e']
    simp [guardL, regB, regI, upd, l01]; omega
  grind [lmuAt]

/-- The body of the leaf loop. -/
def leafBody (sT : Stmt) : Stmt :=
  .ifLtN 81011 81104 (vStep sT) (arcLoad ;; cntS) ;; Stmt.block guardL

section
variable (hE : FGood E c₀) (hB : dBands ⊆ B) (hBT : restoreBands ∪ E.Bo ⊆ B)
include hE hB hBT

/-- **One step of the leaf loop** keeps the invariant and decreases the remaining steps. -/
theorem leaf_body
    (hP : PCtx E c₀ Cα Hα Nα g g' L Dα Bα) (hR : SRegs cs g g' L Dα Bα)
    (hr : cs.nreg 81121 = r) (hrn : r < Nα.nRegions) (hnW : 2 * E.M.W.n ≤ E.W)
    (h2α : 2 * (2 * Cα.m + 7) ≤ E.W)
    (hWa : 2 * (2 * Cα.m + 7) + (Nα.region r).arcs.length ≤ E.W)
    (hI : FInv E.W c₀ c) (hL : LInv E cs Cα Nα r g g' L c) (hg : c.nreg 81011 < c.nreg 81109)
    (hroom : c.nreg ALLOC + lbK E ≤ E.W) :
    FRS B E.P E.W c₀ (leafBody E.sT) c (lbK E) (fun c' => LInv E cs Cα Nα r g g' L c' ∧
      lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) c' < lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) c) := by
  obtain ⟨r30⟩ := hR
  obtain ⟨⟨hw, fr, mo, l01, l05, l00, l0, lc, ldone, lcur⟩, l09⟩ := hL
  have hS := hP.hS
  have_hsimp_2
  have hNα := hP.hNα
  have hnα := Stretch.nα Cα
  obtain ⟨-, -, -, regα, -, -, harcs, -⟩ := id hNα
  have hj : ∀ t, t < (Nα.region r).arcs.length → lj Nα r t < Nα.arcs.length := fun t ht =>
    ((harcs.2.2.2 r hrn (lj Nα r t)).1 (by grind [lj])).1
  have k0 := k0_of hE hI
  have x30 : c.nreg 81130 = g := by grind
  have x31 : c.nreg 81131 = g' := by grind
  have x33 : c.nreg 81133 = Dα := by grind
  have x34 : c.nreg 81134 = Bα := by grind
  have x35 : c.nreg 81135 = g' + L := by grind
  have x21 : c.nreg 81121 = r := by grind
  have hna : (Nα.region r).arcs.length ≤ E.W := by omega
  refine FRS.seq (K₁ := vsK E + csK + 32) (Q₁ := fun d =>
      LInv0 E cs Cα Nα r g g' L d ∧ d.nreg 81104 ≤ 2 * (2 * Cα.m + 7) ∧
      lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) d < lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) c) ?_
    (fun d hId _ ⟨h0, hb, hμ⟩ => (auto guard_fs).mono le_rfl
      fun d' ⟨h1, h2⟩ => ⟨h1, h2 ▸ hμ⟩) |>.mono (by unfold lbK; omega) fun _ h => h
  by_cases hcnt : c.nreg 81011 < c.nreg 81104
  · -- a vertex step
    have hc0 : 0 < c.nreg 81104 := by omega
    have ht0 : 0 < c.nreg 81100 := by
      omega
    obtain ⟨lcle, lv⟩ := lc ht0
    have hnα0 : 0 < 2 * Cα.m + 7 := by omega
    have hv : c.nreg 81103 < c.nreg 81105 := by rw [lv, l05]; exact Nat.mod_lt _ hnα0
    refine (FRS.ifT hcnt (auto vStep_fs hE hB hBT hI hw hv _
      (by rw [x30]; exact hS.hg) (by rw [x35, x31]; have := hS.hLn; omega) hnW
      (by unfold lbK at hroom; omega))).mono (by omega)
      fun c₂ ⟨w₂, v₂, n₂, f₂, m₂, g₂⟩ => ?_
    have fq : agreesOn q c₂ c, 81011 ≤ q → q < 83000 → ¬ LeafW q := fun q a b hq =>
      f₂ q a b (fun h => hq (Or.inr (Or.inl h))) (fun h => hq (auto Or.inr))
        (fun h => hq (auto Or.inr)) 
        fun h => hq (auto Or.inr)
    have y00 : c₂.nreg 81100 = c.nreg 81100 := f₂ _ (by norm_num) (by norm_num)
      (by unfold VertW; omega) (by norm_num) (by norm_num) (by norm_num)
    have y01 : c₂.nreg 81101 = c.nreg 81101 := f₂ _ (by norm_num) (by norm_num)
      (by unfold VertW; omega) (by norm_num) (by norm_num) (by norm_num)
    have y05 : c₂.nreg 81105 = c.nreg 81105 := f₂ _ (by norm_num) (by norm_num)
      (by unfold VertW; omega) (by norm_num) (by norm_num) (by norm_num)
    rw [l05] at v₂
    have cur' : ∀ x₀, LGood E g g' L x₀ → ∀ i,
        i < lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (c.nreg 81100 - 1) - c₂.nreg 81104 →
        ((Nα.arc (lj Nα r (c.nreg 81100 - 1))).s.edge + i) % (2 * Cα.m + 7) = x₀ →
          c₂.nreg 81007 = 1 := by
      intro x₀ hx i hi he
      rw [n₂] at hi
      by_cases hlt : i < lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (c.nreg 81100 - 1) - c.nreg 81104
      · exact m₂ (lcur ht0 x₀ hx i hlt he)
      · rw [show i = lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (c.nreg 81100 - 1) - c.nreg 81104 by
            omega, ← lv] at he
        subst he
        obtain ⟨a, b, reg, hreg, hch, hvs, σb, hσb, hgd⟩ := hx
        rw [x30, x31, x35] at g₂
        exact g₂ a b reg hreg hch hvs σb hσb hgd
    refine ⟨⟨w₂, fun q a b hq => by rw [auto fq q, auto fr q], by grind,
      by omega, by omega, by omega, by omega,
      fun _ => ⟨by grind, ?_⟩, ?_, fun _ => by rw [y00]; omega⟩, ?_, ?_⟩
    · rw [v₂, lv, y00, n₂, Nat.mod_add_mod]
      congr 1; omega
    · intro t' ht' x₀ hx hcov
      rw [y00] at ht'
      rcases ht' with h | ⟨h, h0⟩
      · exact m₂ (ldone t' (Or.inl h) x₀ hx hcov)
      · obtain ⟨i, hi, he⟩ := hcov _ wBit_spec
        rw [show t' = c.nreg 81100 - 1 by omega] at hi he
        exact cur' x₀ hx i (by rwa [h0]) he
    · rw [n₂]; have := arcCnt_le (se := (Nα.arc (lj Nα r (c.nreg 81100 - 1))).s.edge)
        (ee := (Nα.arc (lj Nα r (c.nreg 81100 - 1))).e.edge)
        (w := wBit Cα E.P.sheared Nα.nChords (Nα.arc (lj Nα r (c.nreg 81100 - 1))).s.edge
          (Nα.arc (lj Nα r (c.nreg 81100 - 1))).s.hgt (Nα.arc (lj Nα r (c.nreg 81100 - 1))).e.edge
          (Nα.arc (lj Nα r (c.nreg 81100 - 1))).e.hgt) hnα0
      unfold lcnt at lcle; omega
    · unfold lmuAt; grind
  · -- an arc step
    have htn : c.nreg 81100 < (Nα.region r).arcs.length := by
      omega
    have hjt := hj _ htn
    obtain ⟨ese, eee⟩ := arc_edges hNα hjt
    rw [hnα] at ese eee
    refine (FRS.ifF hcnt (FRS.seq (K₂ := csK) (auto arcLoad_fs hE hB hI (N := Nα)
      (by rw [x34]; exact hP.hNW) _ _
      (by rwa [x21])) fun c₂ hI₂ hA₂ ⟨a02, a03, a06, a07, a08, af⟩ => ?_)).mono
      (by omega) fun _ h => h
    rw [x21] at a02 a03 a06 a07 a08
    have af' : agreesOn q c₂ c, 81116 ≤ q := fun q a => auto af q
    have z05 : c₂.nreg 81105 = 2 * Cα.m + 7 := by
      grind
    have z00 : c₂.nreg 81100 = c.nreg 81100 := by grind
    refine (auto cntS_fs hE hB hI₂ (N := Nα) (by rwd [af', x34]; exact hP.hNW)
      (by rwd [af', x33]; exact hP.hwf)
      (by rwd [af', x33]; exact hP.hD) hP.hWm (by rwa [a03, z05]) (by rwa [a07, z05])
      _
      (fun h => by rw [a03, a06, a07, a08]; exact arc_posOK hsimp hNα ((fun h =>
                                                ⟨_, _, Dec.chord_mem h, rfl⟩) h) hjt)
      _ (by unfold lbK at hroom; omega)).mono le_rfl
      fun c₃ ⟨b04, b10, b00, bf⟩ => ?_
    have bf' : agreesOn q c₃ c, 81011 ≤ q → q < 83000 → ¬ LeafW q := fun q a b hq => by
      have h1 : ¬ CsW q := fun h => by
        rcases_h_3
        all_goals grind
      rwd [bf, af q (fun h => hq (auto Or.inr))
        (fun h => hq (auto Or.inr))
        (fun h => hq (auto Or.inr))
        (fun h => hq (auto Or.inr))
        (fun h => hq (auto Or.inr))
        (fun h => hq (auto Or.inr))
        fun h => hq (auto Or.inr)]
    have nCs : agreesOn q c₃ c₂, (q = 81007 ∨ q = 81008 ∨ q = 81009 ∨ q = 81010 ∨ q = 81101 ∨ q = 81103 ∨
        q = 81105) := fun q hq =>
      bf q (by omega) (by omega) (by unfold CsW KeyW; omega)
    have c07 : c₃.nreg 81007 = c.nreg 81007 := by
      grind
    have hw₃ := hw.congr' fun q a b => by
      rwd [nCs, af]
    have hlc : c₃.nreg 81104 = lcnt Cα E.P.sheared Nα r (2 * Cα.m + 7) (c.nreg 81100) := by
      rw [b04, b10, a03, a06, a07, a08, z05]; rfl
    have hv3 : c₃.nreg 81103 = (Nα.arc (lj Nα r (c.nreg 81100))).s.edge := by
      rwd [nCs, a03]; rfl
    rw [z00] at b00
    refine ⟨⟨hw₃, by grind, by grind, by grind,
      by grind, by omega, by omega,
      fun _ => ⟨by rw [b00, hlc]; simp, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [b00, hlc, hv3, Nat.add_sub_cancel, Nat.sub_self, Nat.add_zero,
        Nat.mod_eq_of_lt ese]
    · intro t' ht' x₀ hx hcov
      rw [b00, hlc] at ht'
      rw [c07]
      rcases ht' with h | ⟨h⟩
      all_goals grind
    · intro _ x₀ _ i hi
      rw [b00, hlc] at hi
      grind
    · rw [hlc]; exact auto arcCnt_le
    · unfold lmuAt
      rw [b00, hlc, show c.nreg 81104 = 0 by omega, Finset.sum_eq_sum_Ico_succ_bot htn]
      omega

/-- **The leaf**: every good vertex of the stretch covered by an arc of the leaf region sets the
success flag. -/
theorem leaf_fs
    (hI : FInv E.W c₀ c) (hw : FWin E c)
    (hP : PCtx E c₀ Cα Hα Nα g g' L Dα Bα) (hR : SRegs c g g' L Dα Bα)
    (hr : c.nreg 81121 = r) (hrn : r < Nα.nRegions) (hnW : 2 * E.M.W.n ≤ E.W)
    (h2α : 2 * (2 * Cα.m + 7) ≤ E.W)
    (hWa : 2 * (2 * Cα.m + 7) + (Nα.region r).arcs.length ≤ E.W)
    (hroom : c.nreg ALLOC + 15 + (lbK E + 2) * lmu Cα E.P.sheared Nα r (2 * Cα.m + 7) ≤ E.W) :
    FRS B E.P E.W c₀ (leafS E.sT) c
      (15 + ((lbK E + 2) * lmu Cα E.P.sheared Nα r (2 * Cα.m + 7) + 2)) (fun c' => FWin E c' ∧
      (agreesOn q c' c, 81011 ≤ q → q < 83000 → ¬ LeafW q) ∧
      (c.nreg 81007 = 1 → c'.nreg 81007 = 1) ∧
      ∀ t', t' < (Nα.region r).arcs.length → ∀ x₀, LGood E g g' L x₀ →
        Covered Cα E.P.sheared Nα r (2 * Cα.m + 7) t' x₀ → c'.nreg 81007 = 1) := by
  have hR' := hR
  obtain_r30
  refine FRS.seq (auto leafInit_fs hE hB hI (N := Nα) (by rw [r34]; exact hP.hNW)
    _ (by rw [r33]; exact hP.hwf) (by rw [r33]; exact hP.hD) hP.hWm)
    fun c₁ hI₁ hA₁ ⟨i01, i00, i04, i05, i09, fi⟩ => ?_
  rw [hr] at i01 i09
  have e07 : c₁.nreg 81007 = c.nreg 81007 := by grind
  have hμ₁ : lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7) c₁ = lmu Cα E.P.sheared Nα r (2 * Cα.m + 7) := by
    unfold lmuAt lmu; rw [i04, i00, Finset.range_eq_Ico]; simp
  have k0 := k0_of hE hI₁
  refine (FRS.while (LInv E c Cα Nα r g g' L)
    (lmuAt Cα E.P.sheared Nα r (2 * Cα.m + 7)) (lbK E) (fun d hd hgd => ?_)
    (fun d hId hd hgd hroomd => auto leaf_body)
    hI₁ (by
      refine ⟨⟨hw.congr' fun q a b => auto fi q, fun q a b hq =>
          auto fi q, by omega, i01, i05,
        by omega, fun _ => i04, by grind⟩, by omega⟩) (by grind)).mono (by grind) fun c' ⟨hL', hex⟩ => ?_
  · obtain ⟨⟨-, -, -, -, -, l00, -⟩, l09⟩ := hd
    unfold lmuAt
    by_cases hc : 0 < d.nreg 81104
    · omega
    · rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      omega
  · obtain ⟨⟨hw', fr', mo', l01, l05, l00, l0, lc, ldone, lcur⟩, l09⟩ := hL'
    have z11 : c'.nreg 81011 = 0 := by
      grind
    refine ⟨hw', fr', mo', fun t' ht' x₀ hx hcov => ldone t' ?_ x₀ hx hcov⟩
    omega
