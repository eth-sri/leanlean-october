module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.NFBuildInit
public import Chazelle.Core.SortRam

/-!
# WP-C (BuildNF), RAM part 5: records and the sort of the event codes

`phaseA` saves the inputs (`r43001 = B`, `r43002 = K`), allocates the record table
`T = ALLOC` (`8K` words) and the code list `S₀ = T + 8K` (`2K` words), fills them (`recLoop`), and
sorts the codes with `SortR.sortStmt evCmp` (`phaseA_exec`): the sorted codes `E` lie at
`r30005`, a permutation of `range (2K)` sorted by `codeLe`.
-/

namespace Chazelle.Core.BuildRam

open Machine Machine.Stmt Programs SortL

@[expose] public section

variable {E E' D a n r B K A₀ : ℕ} {m : ℕ → ℕ}

/-- The setup: inputs, constants, allocation of the records and the code list. -/
def setupA : Stmt :=
  block [.copyN 43001 40001, .copyN 43002 40002, .constN 43010 0, .constN 43011 1,
    .addN 42001 43002 43002, .copyN 42000 9999, .addN 43030 42001 42001,
    .addN 43030 43030 43030, .addN 43031 42000 43030, .addN 9999 43031 42001,
    .constN 43020 0, .copyN 43021 43001, .copyN 43022 42000, .copyN 43023 43031,
    .constN 43024 0]

/-- **Phase A**: records, code list, sort. -/
def phaseA : Stmt :=
  setupA ;; recLoop ;; block [.copyN 30003 43031, .copyN 30004 42001] ;;
    SortR.sortStmt evCmp

/-- The cost bound of phase A. -/
def costA (K : ℕ) : ℕ := 32 * K + 22 + SortR.sortCost 11010 (2 * K)

attribute [grind =] costA

theorem modelDescWF_mono {P : Polygon}
    (h : ModelDescWF P E m D) (hE : E ≤ E') : ModelDescWF P E' m D :=
  ⟨by have := h.1; omega, fun h0 => (h.2 h0).mono hE⟩

theorem seg_range (h : ∀ i, i < n → m (a + i) = i) :
    seg m a n = List.range n := by
  unfold seg
  conv_rhs => rw [← List.map_id (List.range n)]
  exact auto List.map_congr_left

section exec

variable {P : Polygon} {W : ℕ}

/-- A band outside `{bBuild, bSort, bSign}`. -/
theorem band_out (hr : bandOf r ∉ ({bBuild, bSort, bSign} : Finset ℕ)) :
    bandOf r ∉ insert bSort ({bSign, bBuild} : Finset ℕ) ∧
      (r < 10000 ∨ (20000 ≤ r ∧ r < 30000) ∨ 50000 ≤ r) := by
  grind

/-- The setup of phase A. -/
theorem setupA_exec (c : Config) (hw : WordsBounded W c) (hB' : c.nreg 40001 = B)
    (hK : c.nreg 40002 = K) (hA : c.nreg 9999 = A₀) (hroom : A₀ + 10 * K ≤ W) (hW1 : 1 ≤ W) :
    runsEq P W setupA c 15 c₁,
      (c₁.nreg 43001 = B ∧ c₁.nreg 43002 = K ∧ c₁.nreg 43010 = 0 ∧ c₁.nreg 43011 = 1 ∧
      c₁.nreg 42001 = 2 * K ∧ c₁.nreg 42000 = A₀ ∧ c₁.nreg 43031 = A₀ + 8 * K ∧
      c₁.nreg 9999 = A₀ + 10 * K ∧ c₁.nreg 43020 = 0 ∧ c₁.nreg 43021 = B ∧
      c₁.nreg 43022 = A₀ ∧ c₁.nreg 43023 = A₀ + 8 * K ∧ c₁.nreg 43024 = 0 ∧
      keeps c₁ c [43001, 43002, 43010, 43011, 42001, 42000, 43030, 43031, 9999, 43020, 43021, 43022, 43023, 43024] ∧
      c₁.rreg = c.rreg ∧ c₁.nmem = c.nmem ∧ c₁.rmem = c.rmem ∧ c₁.output = c.output)  := by
  exec_block
  all_goals first
    | (config_simp; simp (config := { failIfUnchanged := false }) only [hK, hA, hB']; omega)
    | skip
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r h1 h2 h3 h4 h5 h6 h7 h8 h9
    h10 h11 h12 h13 h14 => ?_, rfl, rfl, rfl, rfl⟩
  all_goals (config_simp <;> (try simp only [hK, hA, hB']) <;>
    (try simp (disch := omega) only [upd_other]) <;> omega)

set_option maxHeartbeats 1000000 in
/-- **Phase A.** -/
theorem phaseA_exec (hG : P.GoodEnv) (hWn : hostWords P.n ≤ W) (c : Config)
    (hw : WordsBounded W c) {M : Model} {L : List (ℕ × ℕ × ℕ)}
    (hwf : ModelDescWF P (c.nreg ALLOC) c.nmem D) (hM : ModelDescAt c.nmem D P.sheared M)
    (hL : M.ChordTriplesOK P.sheared L) (hCL : ChordListAt c.nmem B L)
    (hB : B + 3 * L.length ≤ c.nreg ALLOC) (hD : c.nreg 40000 = D) (hB' : c.nreg 40001 = B)
    (hK : c.nreg 40002 = L.length) (hroom : c.nreg ALLOC + costA L.length ≤ W) :
    ∃ c' k, Exec P W phaseA c c' k ∧ k ≤ costA L.length ∧ WordsBounded W c' ∧
      Frame {bBuild, bSort, bSign} c c' k ∧
      c'.nreg 40000 = D ∧ c'.nreg 42000 = c.nreg ALLOC ∧ c'.nreg 42001 = 2 * L.length ∧
      c'.nreg 43001 = B ∧ c'.nreg 43002 = L.length ∧ c'.nreg 43010 = 0 ∧ c'.nreg 43011 = 1 ∧
      RecsAt c'.nmem (c.nreg ALLOC) L ∧
      c.nreg ALLOC + 10 * L.length ≤ c'.nreg 30005 ∧
      c'.nreg 30005 + 2 * L.length ≤ c'.nreg ALLOC ∧
      ∃ E, seg c'.nmem (c'.nreg 30005) (2 * L.length) = E ∧
        E.Perm (List.range (2 * L.length)) ∧ E.Pairwise (M.codeLe P.sheared L) := by
  set A₀ := c.nreg ALLOC with hA₀
  set K := L.length with hKdef
  have_hA_6
  have hWn' : P.n + 3 ≤ W := by grind
  have hroom' : A₀ + 32 * K + 22 + SortR.sortCost 11010 (2 * K) ≤ W := by
    grind
  -- setup
  obtain ⟨c₁, k₁, x₁, hk₁, v₁⟩ := auto setupA_exec (P := P) c
  obtain_r1
  have_hI₁
  obtain ⟨c₂, k₂, x₂, hk₂, hk₂', w₂, I₂, i₂⟩ := auto recLoop_exec (P := P) hCL hB rfl _ (fun x hx => by
      have := hL.2.2.2 x hx
      have_hn
      omega) x₁.wb_right
  -- the sort's inputs
  have hA₂ : c₂.nreg 9999 = A₀ + 10 * K := by rwd [I₂.fr, r8]
  have hS₂ : c₂.nreg 43031 = A₀ + 8 * K := by rwd [I₂.fr, r7]
  have hN₂ : c₂.nreg 42001 = 2 * K := by rwd [I₂.fr, r5]
  obtain ⟨c₃, k₃, x₃, hk₃, v30003, v30004, g₃, mm₃, rr₃, rm₃, out₃⟩ : runsEq P W (block [.copyN 30003 43031, .copyN 30004 42001]) c₂ 2 c₃,
    c₃.nreg 30003 = A₀ + 8 * K ∧ c₃.nreg 30004 = 2 * K ∧
      keeps c₃ c₂ [30003, 30004] ∧ c₃.nmem = c₂.nmem ∧
      sameRest c₃ c₂ := by
    have y1 := Exec.copyN (P := P) w₂ 30003 43031
    have y2 := Exec.copyN (P := P) y1.wb_right 30004 42001
    refine ⟨_, _, y1 ;; y2 ;; .skip y2.wb_right, rfl, ?_, ?_, by grind, rfl, rfl,
      rfl, rfl⟩
    all_goals grind
  have hA₃ : c₃.nreg 9999 = A₀ + 10 * K := by grind
  -- memory at the sort
  have mem₃ : ∀ a, c₃.nmem a = recMem c.nmem L A₀ (A₀ + 8 * K) K a := fun a => by
    rw [mm₃, I₂.mem, i₂]
  have hbelow : sameBelow A₀ c₃.nmem c.nmem := by grind [recMem]
  have hrecs : RecsAt c₃.nmem A₀ L := recsAt_of fun q hq => by
    rw [mem₃]; unfold recMem; rwd [ite_eq_left, show A₀ + q - A₀ = q by omega]
  have hlist : seg c₃.nmem (A₀ + 8 * K) (2 * K) = List.range (2 * K) := by grind [seg_range, recMem]
  obtain ⟨hM₃, hwf₃⟩ := auto desc_agree
  have hwf₃' : ModelDescWF P (A₀ + 10 * K) c₃.nmem D := auto modelDescWF_mono
  have hT₃ : c₃.nreg 42000 = A₀ := by
    rwd [g₃, I₂.fr, r6]
  have hcmp := evCmp_ok (P := P) (W := W) hG hWn (A₀ := A₀ + 10 * K) (by omega) hwf₃' hM₃ hL
    hrecs (by omega) c₃.nreg
  obtain ⟨c₄, k₄, x₄, hk₄, J₄, F₄, e₄, e₄', E, hE, hperm, hsort⟩ :=
    SortR.sortStmt_exec hcmp (by decide)
      (evLeB_trans M P.sheared L _)
      (evLeB_total M P.sheared L _) x₃.wb_right ⟨by
        rwd [g₃, I₂.fr,
          fr₁, hD], hT₃, by grind⟩ (by rw [show ALLOC = 9999 from rfl, hA₃]; exact evJ_stable _ _ _ _ _ _) (List.range (2 * K))
      (by grind) (by grind)
      (by grind)
      (by grind)
  rw [List.length_range] at hk₄ e₄' hE
  obtain ⟨j1, j2, j3, j4, j5⟩ := J₄
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F₄
  have hA₄ : A₀ + 10 * K ≤ c₄.nreg 9999 := by
    grind
  have hA₄' : c₄.nreg 9999 ≤ A₀ + 10 * K + k₄ := by
    grind
  rw [show ALLOC = 9999 from rfl, hA₃] at F3 F4
  refine ⟨c₄, _, x₁ ;; x₂ ;; x₃ ;; x₄, by grind, x₄.wb_right, ⟨fun r hr hra => ?_, fun r hr => ?_,
    fun a ha => ?_, fun a ha => ?_, ?_, ?_, ?_⟩, j1, j2, j3, ?_, ?_, ?_, ?_,
    fun c hc => ?_, ?_, e₄', E, hE, hperm, ?_⟩
  · -- registers outside the bands
    obtain ⟨hr3, hr'⟩ := band_out hr
    rwd [F1 r hr3 hra, g₃, I₂.fr]
    grind
  · rw [F2 r (band_out hr).1, rr₃, I₂.rr, rr₁]
  · rw [F3 a (lt_of_lt_of_le ha (Nat.le_add_right _ _))]
    exact hbelow a ha
  · rw [F4 a (by grind), rm₃, I₂.rm, rm₁]
  · rw [F5, out₃, I₂.out, out₁]
  · grind
  · show c₄.nreg 9999 ≤ A₀ + _; omega
  · rwd [j5, g₃,
      I₂.fr, r1]
  · rwd [j5, g₃, I₂.rK]
  · rwd [j5, g₃, I₂.r0]
  · rwd [j5, g₃, I₂.r1]
  · obtain ⟨a1⟩ := hrecs c hc
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind <;> assumption
  · grind
  · refine (hsort.and (hperm.nodup_iff.2 List.nodup_range)).imp_of_mem fun {a b} ha hb hab => ?_
    grind
