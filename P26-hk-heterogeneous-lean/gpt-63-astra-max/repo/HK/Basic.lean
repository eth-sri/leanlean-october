import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Heterogeneous Hegselmann–Krause dynamics
The model, conjectures, and systems of the challenge. `Opinions` and `row` are just syntax:
all the vectors have type `Fin n → ℝ`, with indices starting at zero. -/

noncomputable section
namespace HK
open Filter Matrix Real

scoped notation "Opinions" n => Fin n → ℝ
scoped notation3 "AllPos" r:arg => ∀ i, 0 < (r : Opinions _) i

-- Convergence of sequences
scoped notation:50 f " ⟶ₜ " y:51 => Tendsto f atTop (nhds y)

inductive Model | sbc | sbi

variable (m : Model) {n} (r x : Opinions n) (f : ℕ → Opinions n)
  (L y : Opinions n) (i j : Fin n) (t τ : ℕ)

/-- Confidence uses the listener's radius; influence uses the speaker's. -/
def Model.bound := match m with
  | .sbc => r i
  | .sbi => r j

def neighbors := Finset.univ.filter fun j => |y i - y j| ≤ m.bound r i j

local notation "N" => neighbors m r

def proximityDigraph := Digraph.mk fun i j => j ∈ N y i

def adjMatrix :=
  Matrix.of fun i j => if j ∈ N y i then (1:ℝ) / (N y i).card else 0

local notation "G" => proximityDigraph m r
local notation "M" => adjMatrix m r

def step := M y *ᵥ y

def traj := (step m r)^[t] y

def FixedFrom := ∀ t, τ ≤ t → f t = f τ

local notation:max "nextX" t:arg => f (t+1)

/-- (2.2): nonempty fixed and strictly converging classes. -/
def PseudoStableAfter :=
  f ⟶ₜ L ∧
    ∃ F C : Finset _, F.Nonempty ∧ C.Nonempty ∧ Disjoint F C ∧ F ∪ C = Finset.univ ∧
      ∀ t, τ ≤ t → (∀ i ∈ F, f t i = L i) ∧
        ∀ i ∈ C, (f t i < nextX t i ∧ nextX t i < L i) ∨
          (f t i > nextX t i ∧ nextX t i > L i)

/-- Final value at constant topology (3.1). -/
def fvct := limUnder atTop fun t => M y ^ t *ᵥ y

/-- Per-step convergence factor (6.1). -/
def perStepFactor :=
  (nextX t i - fvct m r (f t) i) / (f t i - fvct m r (f t) i)

/-- Half the minimum slack to a threshold in either direction (4.1). -/
def equiTopologyDistance :=
  1/2 * sInf {d | ∃ j, j ≠ i ∧ (d = abs (|L i - L j| - r i) ∨ d = abs (|L i - L j| - r j))}

local notation "E" => equiTopologyDistance r L

def EquiTopologyNbhd :=
  ∀ i, (0 < E i → |y i - L i| < E i) ∧
    (E i = 0 → |y i - L i| = E i)

/-! ### The conjectures and both readings of Theorem 6.4(iv) -/
local notation3 "constantFrom" r:arg x:arg τ:arg =>
  ∀ t, τ ≤ t → proximityDigraph m r (traj m r x t) = proximityDigraph m r (traj m r x τ)

local notation3 "settles" X:arg t => FixedFrom X t ∨ ∃ y, PseudoStableAfter X y t

-- The same statement for a fixed number of agents, for a model, and in full generality.
local macro "claim " P:ident F:ident A:ident r:ident x:ident body:term : command =>
  `(def $A n := ∀ $r $x : Opinions n, AllPos $r → $body
    def $F := ∀ n, $A m n
    def $P := ∀ m, $F m)

claim Conjecture22 Conjecture22For Conjecture22ForAgents r x ∃ τ, constantFrom r x τ
claim Conjecture23 Conjecture23For Conjecture23ForAgents r x
  ∃ t, settles (traj m r x) t
claim Theorem64ivLiteral Theorem64ivLiteralFor Theorem64ivLiteralForAgents r x
  ∀ τ, constantFrom r x τ → ∃ t, τ ≤ t ∧ ∃ y, PseudoStableAfter (traj m r x) y t
claim Theorem64iv Theorem64ivFor Theorem64ivForAgents r x
  ∀ τ, constantFrom r x τ → ∃ t, τ ≤ t ∧ settles (traj m r x) t

/-! ### The four source systems, two smaller systems, and two with spectators -/

local prefix:max "−" => Neg.neg
local macro "row " n:ident xs:term:arg+ : command =>
  `(@[scoped simp] def $n : Opinions $(Lean.quote xs.size) := ![$xs,*])

row sbc7_x0   0 38 69 84 99 130 168
row sbc7_r   18 42 48 12 48  42  18
row sbc7_lim  0 36 72 84 96 132 168
row sbc7_v    0  2 −3 0 3 −2 0

def sbiRate := (1 - √5) / 8
row sbi7_x0   0 (15/2) (10 - goldenRatio/2) 11 (12 + goldenRatio/2) (29/2) 22
row sbi7_r    8 4 4 8 4 4 8
row sbi7_lim  0 7 10 11 12 15 22
row sbi_v     0 1 −goldenRatio 0 goldenRatio −1 0

row sbc6_x0   0 22 37 103 118 140
row sbc6_r   10 70 70  70  70  10
row sbc6_lim  0 20 40 100 120 140
row sbc6_v    0 2 −3 3 −2 0

row sbi7b_x0   0 71 (100 - goldenRatio) 110 (120 + goldenRatio) 149 220
row sbi7b_r   85 35 35 75 35 35 85
row sbi7b_lim  0 70 100 110 120 150 220

def sbc5Rate := (1 - √2) / 3
row sbc5_x0   0 7 (12 - √2) 19 24
row sbc5_r    3 9 9 9 3
row sbc5_lim  0 6 12 18 24
row sbc5_v    0 1 −√2 1 0

def sbi6Rate := (13 - √249) / 40
local notation "α" => 10/16
local notation "β" => (-5 - √249)/16
row sbi6_x0   0 (25 + α) (31 + β) (44 + 8/16) (55 + α) 90
row sbi6_r    45 18 27 (45/2) 27 54
row sbi6_lim  0 25 31 44 55 90
row sbi6_v    0 α β (8/16) α 0

row sbc9_x0  0 22 37 103 118 140 210 280 300
row sbc9_r  10 70 70  70  70  10 100  10  10
row sbi8_x0  0 60 71 (100 - goldenRatio) 110 (120 + goldenRatio) 149 220
row sbi8_r  85  1 35 35 75 35 35 85

/-! ### Five-agent systems with complex modes or almost uniform radii -/

row sbi5_r   31 9 5 15 28
row sbi5_lim  0 10 18 20 42

variable (z : Opinions 3) (ρ δ : ℝ)

row sbi5LinearStep ((z 0 + z 2)/3) ((z 0 + z 1 + z 2)/5) ((z 1 + z 2)/4)
def sbi5Offset t := sbi5LinearStep^[t] ![1/3 - ρ, 1/5, 0]
row sbi5Lift 0 (z 0) (z 1) (z 2) 0
def sbi5_x0 := sbi5_lim + sbi5Lift (sbi5Offset ρ 0)

local notation "smallR" => 6-3*δ
local notation "largeR" => 6+3*δ
row sbc5Family_r smallR largeR largeR largeR smallR
def sbc5Family_x0 := fun i => sbc5_lim i + δ * sbc5_v i

/-! Certificates for explicit orbits, including ones with changing topology. -/
-- Give specializations of the general theorems their own names and exact inferred statements.
scoped macro "corollary " n:ident p:term : command =>
  `(theorem $n : type_of% $p := $p)

-- Tables are given by consecutive runs of indices (inclusive), or explicit
-- sets for rows with gaps. Both expand to ordinary Finset literals.
scoped macro:max a:num "…" b:num : term =>
  `(({$((a.getNat...=b.getNat).toArray.map Lean.Syntax.mkNatLit):term,*} : Finset _))

scoped notation "Rate" q:arg => -1/4 < q ∧ q < 0

variable (q : ℝ) (v : ℝ → Opinions n) (T : ℕ → Fin n → Finset (Fin n))

/-- The rows at *any* time `t` advance the proposed orbit at *any* time `u`.
In particular we can check both parities without doing separate spectral calculations. -/
structure Orbit : Prop where
  start : x = f 0 ∧ AllPos r
  valid : ∀ t, N (f t) = T t ∧ ∀ u, M (f t) *ᵥ f u = f u.succ

/-- One real mode at a negative rate. `v` gives the displacement at a
specified scale, so all the different normalizations use the same certificate. -/
structure Mode : Prop extends Orbit m r x (fun t i => L i + v (q^t) i) T where
  rate : Rate q
  linear : ∀ t i, v (q^t) i = q^t * v 1 i
  moves : ∃ i, 0 < v 1 i

local notation "X" => traj m r x

section
variable {m r x L y q v f T}

theorem same : G x = G y ↔
    N x = N y := by
  simp [proximityDigraph, funext_iff, Finset.ext_iff]

/-- Holding the graph at time `t` fixed reproduces the entire tail. -/
theorem frozen (h : f ⟶ₜ L) t
    (s : ∀ k, t ≤ k → M (f t) *ᵥ f k = f k.succ) :
    fvct m r (f t) = L := by
  apply Tendsto.limUnder_eq
  apply (h.comp (tendsto_add_atTop_nat t)).congr
  intro k
  symm
  induction k <;> simp_all [pow_succ', ← Matrix.mulVec_mulVec, Nat.succ_add]

namespace Orbit
variable (h : Orbit m r x f T)
include h

theorem form t : X t = f t := by
  induction t <;> simp_all [traj, Function.iterate_succ_apply', step, h.start.1, h.valid]

theorem table t : N (X t) = T t := by simp [h.form, h.valid]

/-- Step-by-step change in the table rules out any constant tail. -/
theorem changes
    (d : ∀ t, T t.succ ≠ T t := by
      intro
      simp only [Nat.even_add_one]
      split_ifs <;> decide) :
    (∀ τ, ∃ t, τ ≤ t ∧ G (X t) ≠ G (X τ)) ∧
    ¬ Conjecture22ForAgents m n := by
  rw [and_iff_left_of_imp ?_]
  · intro t
    use t.succ
    grind [same, table]
  rintro e p
  obtain ⟨k,a⟩ := p r x h.start.2
  specialize e k
  grind

end Orbit

scoped notation3 "Unstable" f =>
  (∀ t, ¬ FixedFrom f t) ∧ ∀ y t, ¬ PseudoStableAfter f y t

/-- For either a negative eigenmode or the complex pair we exhibit one agent
crossing its limit in every five-step window. -/
scoped notation "Crosses" f:arg i:arg z:arg t =>
  (∃ k, t ≤ k ∧ k ≤ t+4 ∧ f k i < z) ∧ ∃ k, t ≤ k ∧ k ≤ t+4 ∧ z < f k i

theorem unstable (h : f ⟶ₜ L) i
    (osc : ∀ t, Crosses f i (L i) t) : Unstable f := by
  constructor
  · intro t
    grind [FixedFrom, osc t]
  intro y τ a
  grind (splits := 120) [PseudoStableAfter, tendsto_nhds_unique a.1 h, osc τ, Finset.mem_univ i]

section
variable {S} (a : Orbit m r x f (fun _ => S))
include a

theorem Orbit.constant t : G (X t) = G x := by
  rw [same, a.table, ← a.table 0]
  rfl

/-- A constant digraph and oscillation give all three refutations at that agent count. -/
theorem Orbit.reject (h : Unstable X) :
    ¬ Conjecture23ForAgents m n ∧ ¬ Theorem64ivForAgents m n ∧ ¬ Theorem64ivLiteralForAgents m n := by
  and_intros <;> intro p <;> specialize p r x a.start.2 <;>
    try specialize p 0 (fun t _ => a.constant t)
  all_goals grind

end

/-- The bounds are slightly asymmetric: even powers can be as large as one,
but negative powers stay above `-1/4`. The second interval controls the SBI spectator term. -/
theorem powers (h : Rate q) t :
    (0 < q^t ↔ Even t) ∧ (q^t < 0 ↔ ¬Even t) ∧
      q^t ∈ Set.Icc (-1/4) 1 ∧ (1/4:ℝ)^t ∈ Set.Icc 0 1 := by
  induction t <;>
    simp_all [Nat.even_add_one, pow_succ, mul_neg_iff, mul_pos_iff, h.2.not_gt] <;>
    and_intros <;> nlinarith

namespace Mode
variable (h : Mode m r x L q v T)
include h

theorem conv : X ⟶ₜ L := by
  simpa [funext h.form, h.linear] using! ((@tendsto_pow_atTop_nhds_zero_of_abs_lt_one q
    (by grind [h.rate])).smul_const (v 1)).const_add L

theorem final t : fvct m r (X t) = L := by
  apply frozen h.conv
  simp [h.form, h.valid]

theorem bad : Unstable X := by
  obtain ⟨i, hi⟩ := h.moves
  apply unstable h.conv i
  intro t
  simp [h.form, h.linear, mul_neg_iff, hi, powers h.rate]
  grind [@Nat.even_add_one t]

theorem factor (S : Finset _)
    (nz : ∀ i ∈ S, v 1 i ≠ 0 := by norm_num <;> grind) :
    (∀ t i, i ∈ S → perStepFactor m r X i t = q) ∧
      ∀ i ∈ S, ∀ ρ, 0 ≤ ρ → ¬ (perStepFactor m r X i ·) ⟶ₜ ρ := by
  rw [and_iff_left_of_imp ?_]
  · simp [perStepFactor, ↓h.final, h.form, ↓h.linear, pow_succ]
    grind [h.rate, pow_ne_zero]
  intro e
  simp +contextual [e, tendsto_const_nhds_iff]
  grind [h.rate]
end Mode
end

/-! Equi-topology neighborhoods and convergence at positive margin. -/
theorem proximityDigraph_eq_of_equiTopologyNbhd (h : EquiTopologyNbhd r L y) :
    G y = G L := by
  -- Each endpoint is either unmoved or uses strictly less than half the slack.
  ext a b
  simp [proximityDigraph, neighbors]
  set R := m.bound r a b
  have small i j : j ≠ i → R = r i ∨ R = r j →
      E i ∈ Set.Icc 0 (1/2 * abs (|L i - L j| - R)) := by
    intros
    unfold equiTopologyDistance
    constructor
    on_goal 2 =>
      gcongr
      refine csInf_le ⟨0, ?_⟩ ?_
    all_goals grind [Real.sInf_nonneg, mem_lowerBounds]
  grind [cases Model, Model.bound, EquiTopologyNbhd]

variable (h : traj m r x ⟶ₜ L)
  (p : AllPos (equiTopologyDistance r L))
include h p

theorem eventually_constant_of_tendsto :
    ∃ T, ∀ t, T ≤ t → G (X t) = G L :=
  eventually_atTop.mp <| (eventually_all.mpr fun i => Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp h i) _ (p i)).mono
    fun t a => proximityDigraph_eq_of_equiTopologyNbhd m r L _
      <| by grind [EquiTopologyNbhd, Real.dist_eq]

theorem fvct_eq_and_equilibrium_of_tendsto :
    (∃ T, ∀ t, T ≤ t → fvct m r (X t) = L) ∧ step m r L = L := by
  obtain ⟨T, e⟩ := eventually_constant_of_tendsto m r x L h p
  refine ⟨⟨T, fun t ht => frozen h t ?_⟩, tendsto_nhds_unique_of_eventuallyEq
    (((continuous_const.matrix_mulVec continuous_id).tendsto L).comp h)
    (h.comp (tendsto_add_atTop_nat 1)) (eventually_atTop.mpr ⟨T,?_⟩)⟩
  all_goals
    intro k hk
    try have := ht.trans hk
    simp_all [traj, step, Function.iterate_succ_apply', adjMatrix, same]
