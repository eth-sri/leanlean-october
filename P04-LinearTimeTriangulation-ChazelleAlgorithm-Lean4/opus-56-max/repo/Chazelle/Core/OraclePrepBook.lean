module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepPhB2
public import Chazelle.Core.OracleQueryMeets

/-!
# Lemma 3.6 (WP-H), preprocessing part 33: the clusters of the book

`ClFacts`: the cluster facts of the structure (flags of `D*` at `FL`, labels at `LAB`, the
parameter `k`).  `trivS`: when there is no chord (`K = 0`, so at most `8` nodes), every node is in
`D*` and `k = 2`.  `bookS`: `mapS; clStage` when `0 < K`, else `trivS`.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleBook OracleBook.BookData

@[expose] public section

variable {m m' : ℕ → ℕ} {B : BookData} {FL LAB k X W rb rv0 μ b v0 A γ CH1 CH2 A₅ : ℕ}
  {P : Polygon} {c : Config}

/-- **The cluster facts.** -/
structure ClFacts (m : ℕ → ℕ) (B : BookData) (FL LAB k : ℕ) : Prop where
  k_pos : 1 ≤ k
  μ_le : B.N ≤ k ^ 3
  k_min : k = 1 ∨ (k - 1) ^ 3 < B.N
  card : ((Finset.range B.N).filter fun v => m (FL + v) = 1).card ≤ 7 * k ^ 2
  hlab : ∀ u v (w : (OracleQ.bookGraph B).Walk u v), (∀ x ∈ w.support, m (FL + x) ≠ 1) →
    m (LAB + u) = m (LAB + v)
  clus : ∀ l, ((Finset.range B.N).filter fun v => m (FL + v) ≠ 1 ∧ m (LAB + v) = l).card ≤ k ^ 2

theorem ClFacts.mono (h : ClFacts m B FL LAB k)
    (hX : sameBelow X m' m) (hFL : FL + B.N ≤ X) (hLAB : LAB + B.N ≤ X) :
    ClFacts m' B FL LAB k where
  k_pos := h.k_pos
  μ_le := h.μ_le
  k_min := h.k_min
  card := by
    refine le_trans (le_of_eq ?_) h.card
    congr 1; grind
  hlab u v w hw := by
    rwd [hX, hX]
    exact auto h.hlab u v w
  clus l := by
    refine le_trans (le_of_eq ?_) (h.clus l)
    congr 1; grind

/-- The trivial cluster facts: every node in `D*`, `k = 2` (at most `8` nodes, at least `2`). -/
theorem ClFacts.triv (h2 : 2 ≤ B.N) (h8 : B.N ≤ 8)
    (hfl : ∀ v, v < B.N → m (FL + v) = 1) : ClFacts m B FL LAB 2 where
  k_pos := by norm_num
  μ_le := by omega
  k_min := by omega
  card := by
    grind
  hlab u v w hw := absurd (hfl u u.2) (hw u w.start_mem_support)
  clus l := by
    rw [Finset.card_eq_zero.2]
    all_goals grind

/-! ## The trivial decomposition -/

/-- The fill body: address `base + v`, value in `rv0`. -/
def fillBody (rb rv0 : ℕ) : Stmt := block [.addN 60094 rb 60093, .copyN 60095 rv0]

/-- **The trivial decomposition**: `FL[v] := 1`, `LAB[v] := 0`, `k := 2`. -/
def trivS : Stmt :=
  block [.copyN 130004 9999, .addN 9999 9999 60034, .copyN 130005 9999,
      .addN 9999 9999 60034, .constN 60090 2] ;;
    scatS 60093 60034 120011 60094 60095 (fillBody 130004 120011) ;;
      scatS 60093 60034 120011 60094 60095 (fillBody 130005 120012)

theorem fill_exec (hrb : rb = 130004 ∨ rb = 130005)
    (hrv : rv0 = 120011 ∨ rv0 = 120012) (hw : WordsBounded W c)
    (hμ : c.nreg 60034 = μ) (h1 : c.nreg 120011 = 1) (hb : c.nreg rb = b) (hv : c.nreg rv0 = v0)
    (hW : b + μ ≤ W) :
    runs P W (scatS 60093 60034 120011 60094 60095 (fillBody rb rv0)) c (μ * 6 + 3) c',
      keeps c' c [60093, 60094, 60095] ∧
      c'.rreg = c.rreg ∧ c'.nmem = scat c.nmem (fun i => b + i) (fun _ => v0) μ ∧
      c'.rmem = c.rmem ∧ c'.output = c.output := by
  obtain ⟨c', k, ex, hk, r', -, mm, rm, o, -⟩ := scatS_exec
    (ri := 60093)
    (B := fun r => decide (r = 60094 ∨ r = 60095)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun d => d.nreg rb = b ∧ d.nreg rv0 = v0) 0
    (fun d d' hJ hr _ => ⟨by rw [auto hr rb _
        (by rcases hrb with rfl | rfl <;> decide)]; omega,
      by rw [auto hr rv0]; omega⟩) (κ := 2) (fun i => b + i) (fun _ => v0) (by omega)
    (fun i d hi hJ hwd hri => by
      obtain ⟨d', k, e, hk, v1, v2⟩ : runsEq P W (fillBody rb rv0) d 2 d',
        d'.nreg 60094 = b + i ∧ d'.nreg 60095 = v0 := by
        rcases hrb with rfl | rfl <;> rcases hrv with rfl | rfl <;>
        · exec_block
          all_goals grind
      exact ⟨d', k, e, by omega, exec_frameB e (by
          rcases hrb with rfl | rfl <;> rcases hrv with rfl | rfl <;> decide), v1, v2⟩)
    hw (by omega) hμ h1 (by omega)
  refine ⟨c', k, ex, by nlinarith, by grind, ?_, mm, rm, o⟩
  exact funext fun r => exec_rframeS ex (B := fun _ => false)
    (by rcases hrb with rfl | rfl <;> rcases hrv with rfl | rfl <;> decide) r rfl

section
variable (hw : WordsBounded W c)
include hw

theorem trivS_exec
    (hμ : c.nreg 60034 = μ) (h1 : c.nreg 120011 = 1) (h0 : c.nreg 120012 = 0)
    (hAl : c.nreg 9999 = A) (hW : A + 2 * μ ≤ W) (h2W : 2 ≤ W) :
    runs P W trivS c (12 * μ + 12) c', c'.nreg 130004 = A ∧
      c'.nreg 130005 = A + μ ∧ c'.nreg 60090 = 2 ∧ c'.nreg 9999 = A + 2 * μ ∧
      (∀ v, v < μ → c'.nmem (A + v) = 1) ∧ sameBelow A c'.nmem c.nmem ∧
      keeps c' c [130004, 130005, 9999, 60090, 60093, 60094, 60095] ∧
      sameRest c' c := by
  obtain ⟨c₁, k₁, e₁, hk₁, a4, a5, a9, a90, R₁, m₁, rr₁⟩ : runsEq P W (block [.copyN 130004 9999, .addN 9999 9999 60034, .copyN 130005 9999,
        .addN 9999 9999 60034, .constN 60090 2]) c 5 c₁,
    c₁.nreg 130004 = A ∧ c₁.nreg 130005 = A + μ ∧ c₁.nreg 9999 = A + 2 * μ ∧
      c₁.nreg 60090 = 2 ∧
      keeps c₁ c [130004, 130005, 9999, 60090] ∧
      c₁.nmem = c.nmem ∧ sameRest c₁ c := by
    exec_block
    all_goals grind
  obtain ⟨c₂, k₂, e₂, hk₂, R₂, rr₂, m₂, rm₂⟩ := auto fill_exec (P := P)
    (Or.inl rfl) (Or.inl rfl) e₁.wb_right (by rwd [R₁, hμ]) _ a4
    (by rwd [R₁, h1])
  obtain ⟨c₃, k₃, e₃, hk₃, R₃, rr₃, m₃, rm₃⟩ := auto fill_exec (P := P)
    (Or.inr rfl) (Or.inr rfl) e₂.wb_right (by rwd [R₂,
      R₁, hμ])
    _ (by rwd [R₂, a5])
    (by rwd [R₂, R₁, h0])
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by omega, ?_, ?_, ?_, ?_, fun v hv => ?_, fun a ha => ?_,
    fun r a b d e f g h => ?_, by grind⟩
  · grind
  · grind
  · grind
  · grind
  · rwd [m₃, scat_other, m₂]
    exact auto scat_at
  · rw [m₃, auto scat_below _ ha, m₂, auto scat_below _ ha, m₁]
  · rw [auto R₃ r, auto R₂ r, auto R₁ r]

/-! ## The clusters of the book -/

/-- **The clusters of the book**: the planar map and the cluster decomposition when there are
chords, the trivial decomposition otherwise. -/
def bookS : Stmt := .ifLtN 120012 120039 (mapS ;; clStage) trivS

/-- The bands of `bookS`. -/
def kBands : Finset ℕ := {bSort, bDecomp, bOPrep, bCluster}

attribute [grind =] kBands

set_option maxHeartbeats 8000000 in
theorem bookS_exec (hG : P.GoodEnv)
    {C : Chain} {N : NF} (hCQ : C.P = P.sheared)
    (hcan : IsCanonicalNF C.model P.sheared N γ 4)
 (hgok : OracleQ.GraphOK C P.sheared N B) (hBN : B.N = N.arcs.length + 3)
 (h1r : c.nreg 60001 = CH1) (h2r : c.nreg 60002 = CH2)
    (hI : c.nreg 60008 = B.I.length) (hμ : c.nreg 60034 = B.N) (hE : c.nreg 60037 = B.E)
    (hone : c.nreg 120011 = 1) (hzero : c.nreg 120012 = 0) (htwo : c.nreg 120048 = 2)
    (hK : c.nreg 120039 = N.chords.length) (hAl : c.nreg 9999 = A₅)
    (hP : PairsAt c.nmem CH1 CH2 (B.I ++ B.O)) (hC1 : CH1 + (B.I ++ B.O).length ≤ A₅)
    (hC2 : CH2 + (B.I ++ B.O).length ≤ A₅)
    (hroom : A₅ + 10 * B.E + SortR.sortCost 20 (2 * B.E) + 3 * B.N + 3 + clCost B.N B.E ≤ W)
    (hPW : P.n + 3 ≤ W) (hNW : 8 * B.N + 8 ≤ W) :
    ∃ c' k, Exec P W bookS c c' k ∧
      k ≤ 400 * B.E + SortR.sortCost 20 (2 * B.E) + 30 * B.N + 150 + clCost B.N B.E ∧
      GF kBands A₅ c c' ∧ (agreesOn r c' c, 120010 ≤ r → r ≤ 120049) ∧
      c'.nreg 60034 = B.N ∧ A₅ ≤ c'.nreg ALLOC ∧
      c'.nreg ALLOC ≤ A₅ + 10 * B.E + SortR.sortCost 20 (2 * B.E) + 3 * B.N + 3 + k ∧
      A₅ ≤ c'.nreg 130004 ∧ A₅ ≤ c'.nreg 130005 ∧ c'.nreg 130004 + B.N ≤ c'.nreg ALLOC ∧
      c'.nreg 130005 + B.N ≤ c'.nreg ALLOC ∧
      ClFacts c'.nmem B (c'.nreg 130004) (c'.nreg 130005) (c'.nreg 60090) := by
  have_hAL
  have_hsimp
  have hBE : B.E = B.N + (B.I ++ B.O).length := by
    grind [E]
  by_cases hK0 : 0 < N.chords.length
  · -- the planar map and the clusters
    obtain ⟨c₁, k₁, e₁, hk₁, F₁, al1a, al1b, h71, MP, hR⟩ := auto mapS_exec (P := P) hw (OracleQ.valid_of_graphOK hsimp hcan.1 (by
          apply Set.nonempty_of_ncard_ne_zero
          rw [OracleR.chords_ncard hcan.1]; omega) hgok)
    have mp : ∀ r, (r = 60034 ∨ r = 60037 ∨ r = 120011) → MPres r := by grind
    obtain ⟨c₂, k₂, e₂, hk₂, F₂, al2a, al2b, K6₂, kpos, kcube, kmin, p4, p5, p4', p5', pcard, pwalk,
        pclus⟩ := clStage_exec e₁.wb_right rfl (by grind)
      (by grind) (by grind) rfl hR hPW hNW
      (by omega)
    refine ⟨c₂, _, auto .ifLtN_true _ (e₁ ;; e₂), ?_, ?_, ?_, ?_, ?_, ?_,
      by omega, by omega, p4', p5', ⟨kpos, kcube, kmin, pcard, pwalk, pclus⟩⟩
    all_goals grind [GF, FrameN]
  · -- the trivial decomposition
    have hA5 : N.arcs.length ≤ 5 := by
      have h1 := arcs_le_regions hsimp hcan
      rw [regions_eq hsimp hcan.1, show N.chords.length = 0 by omega] at h1
      omega
    obtain ⟨c₁, k₁, e₁, hk₁⟩ := trivS_exec hw
      hμ hone hzero hAl (by omega) (by omega)
    refine ⟨c₁, _, auto .ifLtN_false, by omega, ?_, ?_, ?_, ?_, ?_,
      by omega, by omega, by grind, by grind, ?_⟩
    all_goals grind [GF, ClFacts.triv]
