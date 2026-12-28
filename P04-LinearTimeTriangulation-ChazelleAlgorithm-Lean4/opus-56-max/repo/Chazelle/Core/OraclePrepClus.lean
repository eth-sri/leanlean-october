module

public import Chazelle.Auto
public import Chazelle.Programs.Steps
public import Chazelle.Core.OraclePrepMap
public import Chazelle.Core.ClusterMeets

/-!
# Lemma 3.6 (WP-H), preprocessing part 24: the cluster decomposition of the book

`kS`: the least `k ≥ 1` with `μ ≤ k³` (`μ` in `60034`), by incremental squares and cubes
(`60090 … 60092`); `clSet`: the inputs of the cluster decomposition (handle, `μ`, `E`, `k`) in band
`bCluster`; `clStage := kS; clSet; clusterProg` (`clStage_exec`): the flags of `D*` and the labels
of the clusters, with the walk property on the book graph.
-/

namespace Chazelle.Core.OracleR

open Machine Machine.Stmt Programs SignK OracleBook OracleBook.BookData

@[expose] public section

/-! ## The cube root -/

variable {P : Polygon} {W j μ Bh A : ℕ} {c : Config}

/-- One step: `(k, k², k³) ↦ (k + 1, (k + 1)², (k + 1)³)`. -/
def kBody : Stmt :=
  block [.addN 60092 60092 60091, .addN 60092 60092 60091, .addN 60092 60092 60091,
    .addN 60092 60092 60090, .addN 60092 60092 60090, .addN 60092 60092 60090,
    .addN 60092 60092 120011, .addN 60091 60091 60090, .addN 60091 60091 60090,
    .addN 60091 60091 120011, .addN 60090 60090 120011]

/-- **The least `k ≥ 1` with `μ ≤ k³`.** -/
def kS : Stmt :=
  block [.constN 60090 1, .constN 60091 1, .constN 60092 1] ;; .whileLtN 60092 60034 kBody

/-- The registers written by `kS`. -/
def BK3 (r : ℕ) : Bool := decide (60090 ≤ r ∧ r ≤ 60092)

attribute [grind =] BK3

section
variable (hw : WordsBounded W c)
include hw

theorem kBody_exec
    (h0 : c.nreg 60090 = j) (h1 : c.nreg 60091 = j ^ 2) (h2 : c.nreg 60092 = j ^ 3)
    (hone : c.nreg 120011 = 1) (hj : 1 ≤ j) (hlt : j ^ 3 < μ) (hW : 8 * μ ≤ W) :
    runsEq P W kBody c 11 c', FrameB BK3 c c' ∧ c'.nreg 60090 = j + 1 ∧
      c'.nreg 60091 = (j + 1) ^ 2 ∧ c'.nreg 60092 = (j + 1) ^ 3 := by
  suffices H : ∃ c' k, Exec P W kBody c c' k ∧ k = 11 ∧ c'.nreg 60090 = j + 1 ∧
      c'.nreg 60091 = (j + 1) ^ 2 ∧ c'.nreg 60092 = (j + 1) ^ 3 by
    obtain ⟨c', k, ex, hk, a, b, d⟩ := H
    exact ⟨c', k, ex, hk, auto exec_frameB, a, b, d⟩
  have hb : (j + 1) ^ 3 ≤ 8 * j ^ 3 := by nlinarith [sq_nonneg j, pow_pos (by omega : 0 < j) 2]
  exec_block
  all_goals (try config_simp)
  all_goals (try rw [h0, h1, h2, hone])
  all_goals (try nlinarith)
  grind

theorem kS_exec
    (hμ : c.nreg 60034 = μ) (hone : c.nreg 120011 = 1) (hW : 8 * μ + 8 ≤ W) :
    runs P W kS c (16 * μ + 5) c', FrameB BK3 c c' ∧
      1 ≤ c'.nreg 60090 ∧ μ ≤ c'.nreg 60090 ^ 3 ∧
      (c'.nreg 60090 = 1 ∨ (c'.nreg 60090 - 1) ^ 3 < μ) := by
  obtain ⟨c₁, k₁, e₁, hk₁, a0, a1, a2, R₁⟩ : runsEq P W (block [.constN 60090 1, .constN 60091 1, .constN 60092 1]) c 3 c₁,
    c₁.nreg 60090 = 1 ∧ c₁.nreg 60091 = 1 ∧ c₁.nreg 60092 = 1 ∧
      (agreesOn r c₁ c, BK3 r = false) := by
    exec_block
    all_goals grind
  let I : Config → Prop := fun d => WordsBounded W d ∧ d.nreg 60034 = μ ∧ d.nreg 120011 = 1 ∧
    ∃ j, 1 ≤ j ∧ d.nreg 60090 = j ∧ d.nreg 60091 = j ^ 2 ∧ d.nreg 60092 = j ^ 3 ∧
      (j = 1 ∨ (j - 1) ^ 3 < μ)
  have hI₁ : I c₁ := ⟨e₁.wb_right, by grind, by grind,
    1, le_rfl, a0, by omega, by omega, Or.inl rfl⟩
  obtain ⟨c₂, k₂, e₂, ⟨-, -, -, j, hj1, b0, -, b2⟩, hn, hk₂, -⟩ :=
    SortR.whileLtN_potential_lb (P := P) (W := W) (a := 60092) (b := 60034) (body := kBody) I
      (fun d => 16 * (μ - d.nreg 60090)) (fun _ => 0) (by grind)
      (fun d ⟨hwd, dμ, d1, j, hj1, d0, dsq, dcu, _⟩ ht => by
        rw [dcu, dμ] at ht
        obtain ⟨d', k, ex, hk, F, v0, v1, v2⟩ := auto kBody_exec (P := P)
        have hjμ : j < μ := lt_of_le_of_lt (by nlinarith [pow_pos (by omega : 0 < j) 2]) ht
        refine ⟨d', k, ex, ⟨ex.wb_right, by grind, by grind,
          j + 1, by omega, v0, v1, v2, by grind⟩, ?_, Nat.zero_le _⟩
        omega) hI₁
  refine ⟨c₂, _, e₁ ;; e₂, ?_, auto exec_frameB (e₁ ;; e₂), by omega, ?_, ?_⟩
  · omega
  · rw [b0]; have : c₂.nreg 60034 = μ := by
      rwd [auto (auto exec_frameB e₂ (B := BK3)).1, R₁, hμ]
    omega
  grind

end

/-! ## The call -/

/-- The inputs of the cluster decomposition. -/
def clSet : Stmt :=
  block [.copyN 130000 60071, .copyN 130001 60034, .copyN 130002 60037, .copyN 130003 60090]

/-- **The cluster stage.** -/
def clStage : Stmt := kS ;; clSet ;; Cluster.clusterProg

/-- The cost of the cluster decomposition for `μ` nodes and `E` edges. -/
def clCost (μ E : ℕ) : ℕ := Cluster.clusterK * ((μ + E) * (Nat.clog 2 (μ + E) + 1) + 1)

attribute [grind =] clCost

theorem card_fin_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p]
    [DecidablePred fun v : Fin n => p v] :
    (Finset.univ.filter fun v : Fin n => p v).card = ((Finset.range n).filter p).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · grind
  · rintro ⟨h, hp⟩; exact ⟨⟨x, h⟩, hp, rfl⟩

open Classical in
theorem clStage_exec (hw : WordsBounded W c) {B : BookData}
 (hBh : c.nreg 60071 = Bh) (hμ : c.nreg 60034 = B.N) (hE : c.nreg 60037 = B.E)
    (hone : c.nreg 120011 = 1) (hA : c.nreg ALLOC = A)
    (hR : Robust A c.nmem fun m => PlanarMapAt m Bh B.N B.E ∧
      memGraph m Bh B.N B.E = OracleQ.bookGraph B)
    (hPW : P.n + 3 ≤ W) (hW : 8 * B.N + 8 ≤ W) (hroom : A + clCost B.N B.E ≤ W) :
    ∃ c' k, Exec P W clStage c c' k ∧ k ≤ 16 * B.N + 9 + clCost B.N B.E ∧
      FrameN {bDecomp, bCluster} c c' ∧ A ≤ c'.nreg ALLOC ∧ c'.nreg ALLOC ≤ A + k ∧
      (agreesOn r c' c, bandOf r = 6 → (r < 60090 ∨ 60092 < r)) ∧
      1 ≤ c'.nreg 60090 ∧ B.N ≤ c'.nreg 60090 ^ 3 ∧
      (c'.nreg 60090 = 1 ∨ (c'.nreg 60090 - 1) ^ 3 < B.N) ∧
      A ≤ c'.nreg 130004 ∧ A ≤ c'.nreg 130005 ∧
      c'.nreg 130004 + B.N ≤ c'.nreg ALLOC ∧ c'.nreg 130005 + B.N ≤ c'.nreg ALLOC ∧
      ((Finset.range B.N).filter fun v => c'.nmem (c'.nreg 130004 + v) = 1).card ≤
        7 * c'.nreg 60090 ^ 2 ∧
      (∀ u v (w : (OracleQ.bookGraph B).Walk u v),
        (∀ x ∈ w.support, c'.nmem (c'.nreg 130004 + x) ≠ 1) →
          c'.nmem (c'.nreg 130005 + u) = c'.nmem (c'.nreg 130005 + v)) ∧
      (∀ l, ((Finset.range B.N).filter fun v => c'.nmem (c'.nreg 130004 + v) ≠ 1 ∧
        c'.nmem (c'.nreg 130005 + v) = l).card ≤ c'.nreg 60090 ^ 2) := by
  have_hAL
  obtain ⟨c₁, k₁, e₁, hk₁, F₁, kpos⟩ := auto kS_exec (P := P)
  set kk := c₁.nreg 60090 with hkk
  obtain ⟨c₂, k₂, e₂, hk₂, F₂, s0, s1, s2, s3⟩ : runsEq P W clSet c₁ 4 c₂,
    FrameB (fun r => decide (130000 ≤ r ∧ r ≤ 130003)) c₁ c₂ ∧ c₂.nreg 130000 = Bh ∧
      c₂.nreg 130001 = B.N ∧ c₂.nreg 130002 = B.E ∧ c₂.nreg 130003 = kk := by
    suffices H : ∃ c₂ k₂, Exec P W clSet c₁ c₂ k₂ ∧ k₂ = 4 ∧ c₂.nreg 130000 = Bh ∧
        c₂.nreg 130001 = B.N ∧ c₂.nreg 130002 = B.E ∧ c₂.nreg 130003 = kk by
      obtain ⟨c₂, k₂, ex, hk, a, b, d, e⟩ := H
      exact ⟨c₂, k₂, ex, hk, auto exec_frameB, a, b, d, e⟩
    have w₁ := e₁.wb_right
    exec_block
    grind
  have m₂ := F₂.2.2.1.trans F₁.2.2.1
  have A₂ : c₂.nreg ALLOC = A := by
    grind
  have r0 : rd c₂ bCluster 0 = Bh := s0
  have r1 : rd c₂ bCluster 1 = B.N := s1
  have r2 : rd c₂ bCluster 2 = B.E := s2
  have r3 : rd c₂ bCluster 3 = kk := s3
  obtain ⟨c₃, k₃, e₃, hk₃, post, F₃⟩ := clusterProg_meets P W c₂ e₂.wb_right
    (by grind [Robust]) (show c₂.nreg ALLOC + Cluster.clusterK * ((rd c₂ bCluster 1 + rd c₂ bCluster 2) *
      (Nat.clog 2 (rd c₂ bCluster 1 + rd c₂ bCluster 2) + 1) + 1) ≤ W by
      rwa [A₂, r1, r2])
  beta_reduce at hk₃
  rw [r1, r2] at hk₃
  obtain ⟨p4, p5, p4', p5', pcard, pwalk, pclus⟩ := post
  revert p4' p5' pcard pwalk pclus
  rw [r0, r1, r2, r3, (auto hR c₂.nmem).2]
  intro p4' p5' pcard pwalk pclus
  have k3 : c₃.nreg 60090 = kk := by
    grind
  have A₃b : c₃.nreg ALLOC ≤ A + k₃ := by grind
  refine ⟨c₃, _, e₁ ;; e₂ ;; e₃, by unfold clCost; omega, ?_, by omega, by omega, ?_,
    by omega, by grind, by grind,
    by rwa [← A₂], by rwa [← A₂], p4', p5', ?_, pwalk, ?_⟩
  · exact (PF.frameN (B := fun r => BK3 r || decide (130000 ≤ r ∧ r ≤ 130003))
          ⟨by grind,
          by grind,
          by grind, by grind,
          by grind⟩
          (by grind)
          (by grind)).trans (auto FrameN.mono (Frame.toN F₃)) (by omega)
  · grind
  · rw [k3]; refine le_trans (le_of_eq ?_) pcard
    refine Eq.trans ?_ (card_fin_filter B.N fun v => c₃.nmem (c₃.nreg 130004 + v) = 1).symm
    omega
  · intro l; rw [k3]; refine le_trans (le_of_eq ?_) (pclus l)
    refine Eq.trans ?_ (card_fin_filter B.N fun v => c₃.nmem (c₃.nreg 130004 + v) ≠ 1 ∧
      c₃.nmem (c₃.nreg 130005 + v) = l).symm
    omega
