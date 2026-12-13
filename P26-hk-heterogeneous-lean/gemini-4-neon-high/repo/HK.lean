module

public import Mathlib

namespace HK

open Topology Matrix

meta def mk (s : Lean.Ident) a := Lean.mkIdent <| s.getId.appendAfter a

local notation:50 f:51 " ~> " l:51 => Filter.Tendsto f Filter.atTop (𝓝 l)
local notation:50 "V" k:51 => Fin k → ℝ

noncomputable section

@[expose] public section

inductive Model
  | sbc
  | sbi

section
variable (m : Model) {n : ℕ} (r z y x₀ : V n) (x : ℕ → V n)

def Model.bound (i j : Fin n) := match m with | .sbc => r i | .sbi => r j

def neighbors i := Finset.univ.filter fun j => |y i - y j| ≤ m.bound r i j

def proximityDigraph := Digraph.mk fun i j => j ∈ neighbors m r y i

def adjMatrix :=
  of fun i j => if j ∈ neighbors m r y i then 1 / ((neighbors m r y i).card : ℝ) else 0

def step := adjMatrix m r y *ᵥ y

def traj t := (step m r)^[t] x₀

def FixedFrom τ := ∀ t, τ ≤ t → x t = x τ

def PseudoStableAfter xinf τ :=
  x ~> xinf ∧
    ∃ F C, F.Nonempty ∧ C.Nonempty ∧ Disjoint F C ∧ F ∪ C = Finset.univ ∧
      ∀ t, τ ≤ t →
        (∀ i ∈ F, x t i = xinf i) ∧
        ∀ i ∈ C, (x t i < x (t + 1) i ∧ x (t + 1) i < xinf i) ∨
          (x t i > x (t + 1) i ∧ x (t + 1) i > xinf i)

def fvct := Filter.limUnder Filter.atTop fun t => adjMatrix m r y ^ t *ᵥ y

def perStepFactor i t :=
  (x (t + 1) i - fvct m r (x t) i) / (x t i - fvct m r (x t) i)

def equiTopologyDistance i :=
  1 / 2 * sInf {d | ∃ j, j ≠ i ∧ (d = |(|z i - z j|) - r i| ∨ d = |(|z i - z j|) - r j|)}

def EquiTopologyNbhd :=
  ∀ i, (0 < equiTopologyDistance r z i → |y i - z i| < equiTopologyDistance r z i) ∧
    (equiTopologyDistance r z i = 0 → |y i - z i| = equiTopologyDistance r z i)

end

local macro "conjs" a:ident b:ident c:ident d:ident : command => do
  let x ← `(traj m r x₀)
  let cd ← `(∀ t, τ ≤ t → proximityDigraph m r ($x t) = proximityDigraph m r ($x τ))
  let p ← `(∃ xinf, PseudoStableAfter $x xinf t₂)
  let g s body :=
    let u := mk s "ForAgents"
    let f := mk s "For"
    `(def $u m n := ∀ r x₀ : V n, (∀ i, 0 < r i) → $body
      def $f m := ∀ n, $u m n
      def $s := ∀ m, $f m)
  let h s body := do g s <| ← `(∀ τ, $cd → ∃ t₂, τ ≤ t₂ ∧ $body)
  return ⟨Lean.mkNullNode #[← g a <| ← `(∃ τ, $cd),
    ← g b <| ← `(∃ τ, FixedFrom $x τ ∨ ∃ xinf, PseudoStableAfter $x xinf τ),
    ← h c p, ← h d <| ← `(FixedFrom $x t₂ ∨ $p)]⟩

conjs Conjecture22 Conjecture23 Theorem64ivLiteral Theorem64iv

local macro "vec" n:ident "[" vs:term,* "]" : command =>
  `(def $n : V $(Lean.quote vs.getElems.size) := ![$[$vs],*])

local macro "vec0" n:ident "[" vs:term,* "]" : command => `(vec $n [0, $[$vs],*])

vec0 sbc7_x0 [38, 69, 84, 99, 130, 168]
vec sbc7_r [18, 42, 48, 12, 48, 42, 18]
vec0 sbc7_lim [36, 72, 84, 96, 132, 168]
vec0 sbc7_v [2, -3, 0, 3, -2, 0]

def sbiRate := (1 - Real.sqrt 5) / 8

vec0 sbi7_x0 [15 / 2, 10 - Real.goldenRatio / 2, 11, 12 + Real.goldenRatio / 2, 29 / 2, 22]
vec sbi7_r [8, 4, 4, 8, 4, 4, 8]
vec0 sbi7_lim [7, 10, 11, 12, 15, 22]
vec0 sbi_v [1, -Real.goldenRatio, 0, Real.goldenRatio, -1, 0]

vec0 sbc6_x0 [22, 37, 103, 118, 140]
vec sbc6_r [10, 70, 70, 70, 70, 10]
vec0 sbc6_lim [20, 40, 100, 120, 140]
vec0 sbc6_v [2, -3, 3, -2, 0]

vec0 sbi7b_x0 [71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
vec sbi7b_r [85, 35, 35, 75, 35, 35, 85]
vec0 sbi7b_lim [70, 100, 110, 120, 150, 220]

def sbc5Rate := (1 - Real.sqrt 2) / 3
vec0 sbc5_x0 [7, 12 - Real.sqrt 2, 19, 24]
vec sbc5_r [3, 9, 9, 9, 3]
vec0 sbc5_lim [6, 12, 18, 24]
vec0 sbc5_v [1, -Real.sqrt 2, 1, 0]

def sbi6Rate := (13 - Real.sqrt 249) / 40
vec0 sbi6_x0 [25 + 10 / 16, 31 + (-5 - Real.sqrt 249) / 16, 44 + 8 / 16, 55 + 10 / 16, 90]
vec sbi6_r [45, 18, 27, 45 / 2, 27, 54]
vec0 sbi6_lim [25, 31, 44, 55, 90]
vec0 sbi6_v [10 / 16, (-5 - Real.sqrt 249) / 16, 8 / 16, 10 / 16, 0]

vec0 sbc9_x0 [22, 37, 103, 118, 140, 210, 280, 300]
vec sbc9_r [10, 70, 70, 70, 70, 10, 100, 10, 10]
vec0 sbi8_x0 [60, 71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
vec sbi8_r [85, 1, 35, 35, 75, 35, 35, 85]

vec sbi5_r [31, 9, 5, 15, 28]
vec0 sbi5_lim [10, 18, 20, 42]
def sbi5LinearStep (z : V 3) : V 3 :=
  ![(z 0 + z 2) / 3, (z 0 + z 1 + z 2) / 5, (z 1 + z 2) / 4]
def sbi5Offset (ρ : ℝ) (t : ℕ) : V 3 :=
  sbi5LinearStep^[t] ![1 / 3 - ρ, 1 / 5, 0]
def sbi5Lift (z : V 3) : V 5 := ![0, z 0, z 1, z 2, 0]
def sbi5_x0 ρ := sbi5_lim + sbi5Lift (sbi5Offset ρ 0)

def sbc5Family_r (δ : ℝ) : V 5 :=
  ![6 - 3 * δ, 6 + 3 * δ, 6 + 3 * δ, 6 + 3 * δ, 6 - 3 * δ]
def sbc5Family_x0 δ i := sbc5_lim i + δ * sbc5_v i

end

local macro "rpos" r:term : term => `(by
  intro i
  fin_cases i <;> norm_num [$r:term])

local macro "bnd" a:term "," x:term "," b:term : tactic =>
  `(tactic| have : $a ≤ $x ∧ $x ≤ $b := by constructor <;> nlinarith)

local macro "nt[" xs:term,* "]" : term =>
  `(![{0}, $[$xs],*, {$(Lean.quote <| xs.getElems.size + 1):term}])

section
variable {m : Model} {n : ℕ} {r x₀ : V n}
local notation "tx" => traj m r x₀

lemma traj_succ t : tx (t + 1) = step m r (tx t) := Function.iterate_succ_apply' _ _ _

lemma adj_mulVec y z i :
    (adjMatrix m r y *ᵥ z) i = (∑ j ∈ neighbors m r y i, z j) / (neighbors m r y i).card := by
  simp [adjMatrix, mulVec, dotProduct, div_eq_inv_mul, ← Finset.mul_sum]

lemma digraph_const {T} (h : ∀ t, neighbors m r (tx t) = T) t :
    proximityDigraph m r (tx t) = proximityDigraph m r x₀ := by
  have := h 0
  simp_all [proximityDigraph, traj]

lemma not_c23_64 (hr : ∀ i, 0 < r i)
    (hfp : (∀ τ, ¬ FixedFrom tx τ) ∧ ∀ x τ, ¬ PseudoStableAfter tx x τ)
    (hd : ∀ t, proximityDigraph m r (tx t) = proximityDigraph m r x₀) :
    ¬ Conjecture23ForAgents m n ∧ ¬ Theorem64ivForAgents m n := by
  constructor <;> intro h
  grind [h r x₀ hr]
  grind [h r x₀ hr 0 fun t _ => hd t]

lemma fvct_of_step {t lim}
    (hs : ∀ k, adjMatrix m r (tx t) *ᵥ tx (k + t) = tx (k + t + 1))
    (hlim : tx ~> lim) : fvct m r (tx t) = lim := by
  have hpow : ∀ k, adjMatrix m r (tx t) ^ k *ᵥ tx t = tx (k + t) :=
    Nat.rec (by simp) fun k ih => by rw [pow_succ', ← mulVec_mulVec, ih, hs, Nat.succ_add]
  simp [fvct, hpow]
  exact hlim.comp (Filter.tendsto_add_atTop_nat t) |>.limUnder_eq

lemma geo [NeZero n] {lim v : V n} {x} {q a} (hq : a < q ∧ q < 0)
    (hx : ∀ t, x t = fun i => lim i + q ^ t * v i)
    (hv : v 1 ≠ 0) (ha : -1 ≤ a := by norm_num) :
    x ~> lim ∧ (∀ τ, ¬ FixedFrom x τ) ∧ (∀ xinf τ, ¬ PseudoStableAfter x xinf τ) := by
  have hlim : x ~> lim := tendsto_pi_nhds.2 fun i => by
    simpa [hx] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by grind [abs_lt])
      |>.mul_const (v i) |>.const_add (lim i)
  refine ⟨hlim, fun τ h => ?_, fun xinf τ ⟨hl, _, _, _, ⟨i, hi⟩, _, _, h⟩ => ?_⟩
  grind [congrFun (h _ τ.le_succ) 1, pow_succ', pow_ne_zero]
  rcases (h τ le_rfl).2 i hi with h | h
  all_goals
    simp [hx, pow_succ', tendsto_nhds_unique hl hlim] at h
    nlinarith

end

lemma pow_b (q : ℝ) t (a := q) (h : -1 ≤ a ∧ a ≤ 0 ∧ a ≤ q ∧ q ≤ 1 := by grind) :
    a ≤ q ^ t ∧ q ^ t ≤ 1 :=
  Nat.rec (by
    simp
    linarith) (by
    intro _ ih
    rw [pow_succ]
    by_cases q ≤ 0 <;> constructor <;> nlinarith) t

local notation "r6" => (-1 / 6 : ℝ)

local macro:max a:num ".." b:num : term =>
  `(({ $[$(Array.range' a.getNat (b.getNat + 1 - a.getNat) |>.map Lean.quote):term],* } : Finset _))

lemma q6 : -1 < r6 ∧ r6 < 0 := by norm_num

lemma lit_64 {m} (h : ¬ Theorem64ivFor m) : ¬ Theorem64ivLiteralFor m := fun hl =>
  h fun n r x₀ hr τ hτ => hl n r x₀ hr τ hτ |>.imp fun _ => .imp_right .inr

lemma sbiRate_eq : sbiRate = (1 - Real.goldenRatio) / 4 := by
  unfold sbiRate
  ring

lemma sbiRate_b : -1 / 4 < sbiRate ∧ sbiRate < 0 := by
  grind [sbiRate_eq, Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]

lemma sbi_pow t :
    (-1 / 4 ≤ sbiRate ^ t ∧ sbiRate ^ t ≤ 1) ∧
    (-1 / 2 ≤ sbiRate ^ t * Real.goldenRatio ∧ sbiRate ^ t * Real.goldenRatio ≤ 2) ∧
    1 < Real.goldenRatio ∧ Real.goldenRatio < 2 := by
  have := sbiRate_b
  have := pow_b sbiRate t
  have := Real.one_lt_goldenRatio
  have := Real.goldenRatio_lt_two
  repeat' constructor
  all_goals nlinarith

lemma sbc5_b : Real.sqrt 2 < 1.5 ∧ -1 / 6 < sbc5Rate ∧ sbc5Rate < 0 := by
  unfold sbc5Rate
  repeat' constructor
  all_goals nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]

lemma sbi6_b : Real.sqrt 249 < 16 ∧ -3 / 40 < sbi6Rate ∧ sbi6Rate < 0 := by
  unfold sbi6Rate
  repeat' constructor
  all_goals nlinarith [Real.sq_sqrt (x := 249) <| by norm_num, Real.sqrt_nonneg 249]

lemma sbc5_eq : sbc5_r = sbc5Family_r 1 ∧ sbc5_x0 = sbc5Family_x0 1 := by
  constructor
  all_goals
    ext i
    fin_cases i <;>
      simp [sbc5_r, sbc5Family_r, sbc5_x0, sbc5Family_x0, sbc5_lim, sbc5_v] <;> ring

lemma sbi5_succ ρ k : sbi5Offset ρ (k + 1) = sbi5LinearStep (sbi5Offset ρ k) :=
  Function.iterate_succ_apply' _ _ _

local macro "sys" cf:ident nb:ident "(" as:ident* ")" m:ident r:term:arg x0:term:arg
    T:term:arg "[" ts:term,* "]" x0d:ident f:term "=>" tac:tacticSeq : command => do
  let t := Lean.mkIdent `t
  let p := mk cf "_"
  let e := ts.getElems.push x0d
  let x ← `(traj $m $r $x0)
  `(private lemma $p $t : neighbors $m $r $f = $T := by
      ($tac)
      try simp only [one_div, inv_pow] at *
      ext i j
      fin_cases i <;> fin_cases j <;> simp [neighbors, Model.bound, abs_le, $[$ts:term],*]
      all_goals try grind
      all_goals grind [Even.pow_pos, Odd.pow_neg, Nat.not_even_iff_odd]
    theorem $cf : ∀ $t, $x $t = $f := Nat.rec
      (by ext i
          fin_cases i <;> simp [traj, $[$e:term],*] <;> ring)
      fun $t ih => by
        ext i
        rw [traj_succ, step, adj_mulVec, ih, $p $as*]
        try rw [Real.inv_goldenRatio]
        fin_cases i
        all_goals try split_ifs
        all_goals simp [Finset.sum_insert, pow_succ, sbiRate_eq, sbi6Rate, sbc5Rate, sbi5_succ,
            sbi5LinearStep, $[$e:term],*] <;>
          grind [Real.sq_sqrt]
    theorem $nb $t : neighbors $m $r ($x $t) = $T := $cf $as* $t ▸ $p $as* $t)

local macro "gsys" s:ident m:ident v:ident T:term:arg q:term
    "=>" tac:tacticSeq : command =>
  let r := mk s "_r"
  let x0 := mk s "_x0"
  let lim := mk s "_lim"
  `(sys $(mk s "_closed_form") $(mk s "_neighbors") () $m $r $x0
      $T [$r, $lim, $v] $x0 fun i => $lim i + $q * $v i => $tac)

local macro "fp" s:ident m:ident q:term:arg v:ident hb:term:arg S:term : command => do
  let r := mk s "_r"
  let x0 := mk s "_x0"
  let cf := mk s "_closed_form"
  let nb := mk s "_neighbors"
  let fv := mk s "_fvct"
  let ps := mk s "_perStepFactor"
  let p := mk s "_p"
  let x ← `(traj $m $r $x0)
  `(private def $p := geo $hb $cf <| by simp [$v:term]
    theorem $(mk s "_digraph_constant") t :
        proximityDigraph $m $r ($x t) = proximityDigraph $m $r $x0 :=
      digraph_const $nb t
    theorem $fv t : fvct $m $r ($x t) = $(mk s "_lim") :=
      fvct_of_step (by
        intro _
        simp [traj_succ, step, adjMatrix, $nb:term]) <| And.left $p
    theorem $ps t i (hi : i ∈ $S) :
        perStepFactor $m $r $x i t = $q := by
      rw [perStepFactor, $fv:term]
      fin_cases i <;> simp_all [$cf:term, $v:term, pow_succ'] <;>
        grind [pow_ne_zero, And.right $hb, Real.sqrt_nonneg]
    theorem $(mk s "_perStepFactor_not_tendsto") i (hi : i ∈ $S) ρ (hρ : 0 ≤ ρ) :
        ¬ (perStepFactor $m $r $x i ·) ~> ρ := by
      intro h
      simp [$ps:term _ i hi] at h
      linarith [$hb])

local macro "alt7" s:ident m:ident j:num c:ident : command =>
  let r := mk s "_r"
  let x0 := mk s "_x0"
  let d := mk s "_digraph_not_eventually_constant"
  `(theorem $d τ :
        ∃ t, τ ≤ t ∧ proximityDigraph $m $r (traj $m $r $x0 t) ≠ proximityDigraph $m $r (traj $m $r $x0 τ) :=
      ⟨τ + 1, τ.le_succ, by
        intro h
        have := congrArg (·.Adj 3 $j) h
        simp [proximityDigraph, $(mk s "_neighbors"):term, Nat.even_add_one] at this
        grind [Nat.not_even_iff_odd]⟩
    theorem $c : ¬ Conjecture22ForAgents $m 7 := by
      intro h
      have ⟨τ, _⟩ := h $r $x0 <| rpos $r
      grind [$d:term τ])

local macro "c2364" a:ident b:ident m:ident k:num p:term : command =>
  let c := mk a "_"
  `(private def $c := $p
    theorem $a : ¬ Conjecture23ForAgents $m $k := And.left $c
    theorem $b : ¬ Theorem64ivForAgents $m $k := And.right $c)

local macro "neg3" c:ident T:ident a:term "," b:term : command =>
  let tF := mk T "For"
  let s := mk c "_sbc"
  `(theorem $s : ¬ $tF Model.sbc := $a
    theorem $(mk c "_sbi") : ¬ $tF Model.sbi := $b
    theorem $c : ¬ $T := $s ∘ (· Model.sbc))

public section

local notation "X7" => traj Model.sbc sbc7_r sbc7_x0
local notation "Y7" => traj Model.sbi sbi7_r sbi7_x0
local notation "X6" => traj Model.sbc sbc6_r sbc6_x0
local notation "Y7b" => traj Model.sbi sbi7b_r sbi7b_x0
local notation "X5" => traj Model.sbc sbc5_r sbc5_x0
local notation "Y6" => traj Model.sbi sbi6_r sbi6_x0

section
variable (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
include hδ0 hδ1

sys sbc5Family_closed_form sbc5Family_neighbors (δ hδ0 hδ1) Model.sbc (sbc5Family_r δ) (sbc5Family_x0 δ)
  nt[0..2, 1..3, 2..4]
  [sbc5Family_r, sbc5_lim, sbc5_v] sbc5Family_x0
  fun i => sbc5_lim i + (sbc5Rate ^ t * δ) * sbc5_v i =>
  have := sbc5_b
  have := pow_b sbc5Rate t
  have := Real.sqrt_nonneg 2
  bnd -δ, sbc5Rate ^ t * δ, δ
  bnd -3 / 2 * δ, sbc5Rate ^ t * δ * Real.sqrt 2, 3 / 2 * δ

end

gsys sbc7 Model.sbc sbc7_v
  nt[0..2, 1..4, if Even t then {3} else 2..4, 2..5, 4..6]
  r6 ^ t =>
  have := pow_b r6 t

gsys sbi7 Model.sbi sbi_v
  nt[0..3, 1..4, if Even t then 1..5 else 2..4, 2..5, 3..6]
  sbiRate ^ t / 2 =>
  have := sbi_pow t
  have := sbiRate_b.2

gsys sbc6 Model.sbc sbc6_v
  nt[0..2, 0..3, 2..5, 3..5]
  r6 ^ t =>
  have := pow_b r6 t

gsys sbi7b Model.sbi sbi_v
  nt[0..3, 1..4, 2..4, 2..5, 3..6]
  sbiRate ^ t =>
  have := sbi_pow t

gsys sbi6 Model.sbi sbi6_v
  nt[0..3, 0..4, {0, 2, 3, 4, 5}, 2..5]
  sbi6Rate ^ t =>
  have := sbi6_b
  have := pow_b sbi6Rate t
  have := Real.sqrt_nonneg 249
  bnd -27 / 20, sbi6Rate ^ t * Real.sqrt 249, 16

sys sbc9_closed_form sbc9_neighbors () Model.sbc sbc9_r sbc9_x0
  nt[0..2, 0..3, 2..5, 3..5, {5}, 4..8, {7}]
  [sbc9_r] sbc9_x0
  ![0, 20 + 2 * r6 ^ t, 40 - 3 * r6 ^ t, 100 + 3 * r6 ^ t,
    120 - 2 * r6 ^ t, 140, 210 + 12 / 11 * (r6 ^ t - (1 / 5) ^ t), 280, 300] =>
  have := pow_b r6 t
  have := pow_b (1 / 5) t 0

sys sbi8_closed_form sbi8_neighbors () Model.sbi sbi8_r sbi8_x0
  nt[{0, 1, 2, 4}, {0, 2, 3, 4}, 2..5, 3..5, 3..6, 4..7]
  [sbi8_r] sbi8_x0
  ![0, 60 + Real.goldenRatio⁻¹ * ((1 / 4) ^ t - sbiRate ^ t), 70 + sbiRate ^ t,
    100 - Real.goldenRatio * sbiRate ^ t, 110, 120 + Real.goldenRatio * sbiRate ^ t,
    150 - sbiRate ^ t, 220] =>
  rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]
  have := sbi_pow t
  have := pow_b (1 / 4) t 0
  bnd 0, (1 / 4) ^ t * Real.goldenRatio, 2

theorem sbc5_closed_form t : X5 t = fun i => sbc5_lim i + sbc5Rate ^ t * sbc5_v i := by
  simpa [sbc5_eq] using sbc5Family_closed_form 1 zero_lt_one le_rfl t

theorem sbc5_neighbors t :
    neighbors Model.sbc sbc5_r (X5 t) = nt[0..2, 1..3, 2..4] := by
  simpa [sbc5_eq] using sbc5Family_neighbors 1 zero_lt_one le_rfl t

theorem sbc9_spectator_lt t (ht : 1 ≤ t) : traj Model.sbc sbc9_r sbc9_x0 t 6 < 210 := by
  rw [sbc9_closed_form]
  dsimp
  linarith [le_abs_self (r6 ^ t), abs_pow r6 t,
    pow_lt_pow_left₀ (by norm_num : |r6| < 1 / 5) (abs_nonneg _) <| Nat.ne_of_gt ht]

theorem sbi8_spectator_gt t (ht : 1 ≤ t) : 60 < traj Model.sbi sbi8_r sbi8_x0 t 1 := by
  rw [sbi8_closed_form]
  dsimp
  nlinarith [inv_pos.2 Real.goldenRatio_pos, le_abs_self (sbiRate ^ t), abs_pow sbiRate t,
    pow_lt_pow_left₀ (by grind [abs_lt, sbiRate_b] : |sbiRate| < 1 / 4) (abs_nonneg _) <| Nat.ne_of_gt ht]

private def pSbc7 := geo q6 sbc7_closed_form <| by simp [sbc7_v]
private def pSbi7 := geo sbiRate_b (v := (sbi_v · / 2))
  (fun k => sbi7_closed_form k |>.trans <| by
    ext i
    ring) <| by simp [sbi_v]

fp sbc5 Model.sbc sbc5Rate sbc5_v sbc5_b.2 1..3
fp sbi6 Model.sbi sbi6Rate sbi6_v sbi6_b.2 1..4
fp sbc6 Model.sbc r6 sbc6_v q6 1..4
fp sbi7b Model.sbi sbiRate sbi_v sbiRate_b ({1, 2, 4, 5} : Finset _)

theorem small_digraph_constant t :
    proximityDigraph Model.sbc sbc5_r (X5 t) = proximityDigraph Model.sbc sbc5_r sbc5_x0 ∧
    proximityDigraph Model.sbi sbi6_r (Y6 t) = proximityDigraph Model.sbi sbi6_r sbi6_x0 :=
  ⟨sbc5_digraph_constant t, sbi6_digraph_constant t⟩

theorem alternating_fvct t :
    fvct Model.sbc sbc7_r (X7 t) = sbc7_lim ∧ fvct Model.sbi sbi7_r (Y7 t) = sbi7_lim := by
  refine ⟨fvct_of_step ?_ pSbc7.1, fvct_of_step ?_ pSbi7.1⟩
  all_goals
    intro _
    ext i
    simp [adj_mulVec, sbc7_neighbors, sbi7_neighbors]
    fin_cases i
    all_goals try split_ifs
    all_goals simp [Finset.sum_insert, sbc7_closed_form, sbi7_closed_form, sbc7_lim, sbc7_v,
        sbi7_lim, sbi_v, sbiRate_eq, pow_succ] <;>
      grind [Real.sq_sqrt]

theorem tendsto_limits :
    X7 ~> sbc7_lim ∧ Y7 ~> sbi7_lim ∧ X6 ~> sbc6_lim ∧ Y7b ~> sbi7b_lim :=
  ⟨pSbc7.1, pSbi7.1, sbc6_p.1, sbi7b_p.1⟩

alt7 sbc7 Model.sbc 2 not_conjecture22_sbc_seven
alt7 sbi7 Model.sbi 1 not_conjecture22_sbi_seven

theorem not_fixedFrom τ :
    ¬ FixedFrom X7 τ ∧ ¬ FixedFrom Y7 τ ∧ ¬ FixedFrom X6 τ ∧ ¬ FixedFrom Y7b τ :=
  ⟨pSbc7.2.1 τ, pSbi7.2.1 τ, sbc6_p.2.1 τ, sbi7b_p.2.1 τ⟩

theorem small_not_fixedFrom τ : ¬ FixedFrom X5 τ ∧ ¬ FixedFrom Y6 τ :=
  ⟨sbc5_p.2.1 τ, sbi6_p.2.1 τ⟩

theorem not_pseudoStableAfter xinf yinf τ :
    ¬ PseudoStableAfter X7 xinf τ ∧ ¬ PseudoStableAfter Y7 xinf τ ∧
    ¬ PseudoStableAfter X6 yinf τ ∧ ¬ PseudoStableAfter Y7b xinf τ :=
  ⟨pSbc7.2.2 xinf τ, pSbi7.2.2 xinf τ, sbc6_p.2.2 yinf τ, sbi7b_p.2.2 xinf τ⟩

theorem small_tendsto : X5 ~> sbc5_lim ∧ Y6 ~> sbi6_lim := ⟨sbc5_p.1, sbi6_p.1⟩

theorem small_not_pseudoStableAfter xinf yinf τ :
    ¬ PseudoStableAfter X5 xinf τ ∧ ¬ PseudoStableAfter Y6 yinf τ :=
  ⟨sbc5_p.2.2 xinf τ, sbi6_p.2.2 yinf τ⟩

c2364 not_conjecture23_sbc_five not_theorem64iv_sbc_five Model.sbc 5
  not_c23_64 (rpos sbc5_r) sbc5_p.2 sbc5_digraph_constant
c2364 not_conjecture23_sbi_six not_theorem64iv_sbi_six Model.sbi 6
  not_c23_64 (rpos sbi6_r) sbi6_p.2 sbi6_digraph_constant

neg3 not_conjecture22 Conjecture22 not_conjecture22_sbc_seven ∘ (· 7), not_conjecture22_sbi_seven ∘ (· 7)
neg3 not_conjecture23 Conjecture23 not_conjecture23_sbc_five ∘ (· 5), not_conjecture23_sbi_six ∘ (· 6)
neg3 not_theorem64iv Theorem64iv not_theorem64iv_sbc_five ∘ (· 5), not_theorem64iv_sbi_six ∘ (· 6)
neg3 not_theorem64iv_literal Theorem64ivLiteral lit_64 not_theorem64iv_sbc, lit_64 not_theorem64iv_sbi

theorem proximityDigraph_eq_of_equiTopologyNbhd m {n} (r z y : V n)
    (h : EquiTopologyNbhd r z y) : proximityDigraph m r y = proximityDigraph m r z := by
  have hb i j (hij : j ≠ i) :
      0 ≤ equiTopologyDistance r z i ∧
      equiTopologyDistance r z i ≤ 1 / 2 * |(|z i - z j|) - r i| ∧
      equiTopologyDistance r z i ≤ 1 / 2 * |(|z i - z j|) - r j| := by
    unfold equiTopologyDistance
    refine ⟨mul_nonneg (by norm_num) <| Real.sInf_nonneg ?_, ?_, ?_⟩
    all_goals try
      gcongr
      refine csInf_le ⟨0, ?_⟩ ⟨j, hij, by simp⟩
    all_goals rintro _ ⟨_, _, rfl | rfl⟩ <;> positivity
  ext i j
  simp [proximityDigraph, neighbors]
  rcases eq_or_ne j i with rfl | hij
  simp
  cases m <;> grind [Model.bound, abs_eq_max_neg, EquiTopologyNbhd, hb i j hij, hb j i hij.symm]

section
variable (m : Model) {n : ℕ} (r x₀ xinf : V n)
  (hconv : traj m r x₀ ~> xinf)
  (hε : ∀ i, 0 < equiTopologyDistance r xinf i)
include hconv hε
local notation "tx" => traj m r x₀

theorem eventually_constant_of_tendsto :
    ∃ T, ∀ t, T ≤ t → proximityDigraph m r (tx t) = proximityDigraph m r xinf :=
  let ⟨T, hT⟩ := Filter.eventually_atTop.1 <| Filter.eventually_all.2 fun i =>
    Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hconv i) _ (hε i)
  ⟨T, fun t ht => proximityDigraph_eq_of_equiTopologyNbhd m r xinf _
    fun i => ⟨fun _ => Real.dist_eq _ _ ▸ hT t ht i, by grind⟩⟩

theorem fvct_eq_and_equilibrium_of_tendsto :
    (∃ T, ∀ t, T ≤ t → fvct m r (tx t) = xinf) ∧ step m r xinf = xinf :=
  let ⟨T, hT⟩ := eventually_constant_of_tendsto m r x₀ xinf hconv hε
  have hn t (ht : T ≤ t) : neighbors m r (tx t) = neighbors m r xinf := by
    ext i j
    exact congrArg (·.Adj i j) (hT t ht) |>.to_iff
  ⟨⟨T, fun t ht => fvct_of_step (by
      intro k
      simp [traj_succ, step, adjMatrix, hn t ht, hn (k + t) (by omega)]) hconv⟩,
    tendsto_nhds_unique
      (continuous_const.matrix_mulVec continuous_id |>.tendsto xinf |>.comp hconv |>.congr' <|
        Filter.eventually_atTop.2 ⟨T, by
          intro t ht
          simp [traj_succ, step, adjMatrix, hn t ht]⟩)
      (hconv.comp <| Filter.tendsto_add_atTop_nat 1)⟩

end

theorem equiTopologyDistance_pos :
    (∀ i, 0 < equiTopologyDistance sbc6_r sbc6_lim i) ∧
    (∀ i, 0 < equiTopologyDistance sbi7b_r sbi7b_lim i) := by
  constructor
  all_goals
    intro i
    refine mul_pos (by norm_num) <| zero_lt_one.trans_le <| le_csInf ⟨_, i + 1, by simp, .inl rfl⟩ ?_
    rintro _ ⟨k, hk, rfl | rfl⟩ <;> fin_cases i <;> fin_cases k <;>
      simp_all [sbc6_r, sbc6_lim, sbi7b_r, sbi7b_lim] <;> norm_num

theorem equiTopologyDistance_eq_zero :
    (∀ i ∈ 2..4, equiTopologyDistance sbc7_r sbc7_lim i = 0) ∧
    (∀ i ∈ ({1, 3, 5} : Finset _), equiTopologyDistance sbi7_r sbi7_lim i = 0) := by
  constructor
  all_goals
    intro i hi
    refine mul_eq_zero_of_right _ <| IsLeast.csInf_eq
      ⟨?_, by rintro _ ⟨_, _, rfl | rfl⟩ <;> positivity⟩
  use if i = 3 then 2 else 3
  swap
  use if i = 3 then 1 else 3
  all_goals fin_cases i <;> simp_all [sbc7_r, sbc7_lim, sbi7_r, sbi7_lim] <;> norm_num

theorem sbi5_root_exists : ∃ ρ : ℝ, 57 / 100 < ρ ∧ ρ < 29 / 50 ∧
    60 * ρ ^ 3 - 47 * ρ ^ 2 + 9 * ρ - 1 = 0 := by
  simp [← and_assoc, ← Set.mem_Ioo]
  refine intermediate_value_Ioo ?_ (by fun_prop) ⟨?_, ?_⟩ <;> norm_num

section
variable (ρ : ℝ) (hlo : 57 / 100 < ρ) (hhi : ρ < 29 / 50)
include hlo hhi
local notation "Y5" => traj Model.sbi sbi5_r (sbi5_x0 ρ)
local notation "z5" => sbi5Offset ρ
local notation:max f:max "⋆" => f ρ hlo hhi

lemma sbi5_bound : ∀ t i, |z5 t i| ≤ (2 / 3) ^ t / 3 := Nat.rec
  (by intro i
      fin_cases i <;> simp [sbi5Offset] <;> grind [abs_le])
  fun _ ih i => by
    fin_cases i <;> simp [sbi5_succ, sbi5LinearStep, pow_succ] <;>
      grind [abs_le, ih 0, ih 1, ih 2]

sys sbi5_trajectory sbi5_neighbors (ρ hlo hhi) Model.sbi sbi5_r (sbi5_x0 ρ)
  nt[{0, 1, 3}, 0..4, {0, 2, 3, 4}]
  [sbi5_r, sbi5_lim, sbi5Lift] sbi5_x0
  sbi5_lim + sbi5Lift (z5 t) =>
  have _ i := abs_le.1 <| sbi5_bound⋆ t i
  have := (pow_b (2 / 3) t 0).2

theorem sbi5_tendsto : Y5 ~> sbi5_lim :=
  have hz i : (z5 · i) ~> 0 :=
    squeeze_zero_norm (by
        intro t
        simpa using sbi5_bound⋆ t i) <|
      by simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := 2 / 3) (by norm_num) |>.div_const 3
  tendsto_pi_nhds.2 fun i => by
    fin_cases i <;> simp [sbi5_trajectory⋆, sbi5Lift] <;>
      simpa using tendsto_const_nhds.add <| hz _

theorem sbi5_digraph_constant t :
    proximityDigraph Model.sbi sbi5_r (Y5 t) = proximityDigraph Model.sbi sbi5_r (sbi5_x0 ρ) :=
  digraph_const sbi5_neighbors⋆ t

section
variable (hp : 60 * ρ ^ 3 - 47 * ρ ^ 2 + 9 * ρ - 1 = 0)
include hp

theorem sbi5_oscillates_every_five t i (hi : i ∈ 1..3) :
    (∃ k, t ≤ k ∧ k ≤ t + 4 ∧ Y5 k i < sbi5_lim i) ∧
    (∃ k, t ≤ k ∧ k ≤ t + 4 ∧ sbi5_lim i < Y5 k i) := by
  set α := 47 / 60 - ρ with hα
  set β := ρ ^ 2 - 47 / 60 * ρ + 3 / 20 with hβ
  let c := α * (α ^ 2 - 2 * β)
  let d := β * (β - α ^ 2)
  have : 0 < β ∧ c < 0 ∧ d < 0 := by
    repeat' constructor
    all_goals try apply mul_neg_of_pos_of_neg
    all_goals nlinarith
  have hrec : ∀ k j, z5 (k + 2) j = α * z5 (k + 1) j - β * z5 k j :=
    Nat.rec (by
        intro j
        fin_cases j <;> simp [sbi5Offset, sbi5LinearStep] <;> nlinarith)
      fun k ih j => by
        conv_lhs => rw [sbi5_succ, funext ih]
        fin_cases j <;> simp [sbi5_succ, sbi5LinearStep] <;> ring
  have ⟨j, hj⟩ : ∃ j, ∀ v, sbi5Lift v i = v j := by
    fin_cases i <;> simp_all [sbi5Lift] <;> aesop
  have hnz : ∀ k, z5 k j = 0 → z5 (k + 1) j ≠ 0 :=
    Nat.rec (by
      fin_cases j <;> simp [sbi5Offset, sbi5LinearStep]
      linarith)
      fun k ih h1 h2 => ih (by grind) h1
  simp [sbi5_trajectory⋆, hj]
  have : z5 (t + 4) j = c * z5 (t + 1) j + d * z5 t j := by grind
  constructor
  all_goals
    by_contra! hn
    refine hnz t ?_ ?_ <;>
      nlinarith [hn t le_rfl (by omega), hn _ t.le_succ (by omega), hn _ (by omega) le_rfl]

theorem sbi5_not_fixedFrom τ : ¬ FixedFrom Y5 τ := by
  intro hf
  grind [fun t ht => congrFun (hf t ht) 1, sbi5_oscillates_every_five⋆ hp τ 1 (by simp)]

theorem sbi5_not_pseudoStableAfter xinf τ : ¬ PseudoStableAfter Y5 xinf τ := by
  rintro ⟨hlim, F, C, -, -, -, hFC, h⟩
  cases tendsto_nhds_unique hlim sbi5_tendsto⋆
  have hs (h1 : 1 ∈ C) t (ht : τ ≤ t) : Y5 t 1 < sbi5_lim 1 ↔ Y5 τ 1 < sbi5_lim 1 :=
    Nat.le_induction .rfl (by grind) t ht
  grind [sbi5_oscillates_every_five⋆ hp τ 1 (by simp), Finset.ext_iff.1 hFC 1]

end
end

c2364 not_conjecture23_sbi_five not_theorem64iv_sbi_five Model.sbi 5
  sbi5_root_exists.elim fun ρ ⟨hlo, hhi, hp⟩ =>
    not_c23_64 (rpos sbi5_r) ⟨sbi5_not_fixedFrom ρ hlo hhi hp, sbi5_not_pseudoStableAfter ρ hlo hhi hp⟩ <|
      sbi5_digraph_constant ρ hlo hhi

theorem sbc5_near_homogeneous ε (hε : 0 < ε) :
    ∃ r x₀ : V 5,
      (∀ i, 0 < r i) ∧
      (∀ i j, r i < (1 + ε) * r j) ∧
      r 0 < r 1 ∧
      (∀ t, proximityDigraph Model.sbc r (traj Model.sbc r x₀ t) =
        proximityDigraph Model.sbc r x₀) ∧
      traj Model.sbc r x₀ ~> sbc5_lim ∧
      (∀ τ, ¬ FixedFrom (traj Model.sbc r x₀) τ) ∧
      (∀ xinf τ, ¬ PseudoStableAfter (traj Model.sbc r x₀) xinf τ) := by
  let δ := min 1 (ε / 4)
  have hδ0 : 0 < δ := by positivity
  have ⟨hδ1, _⟩ := le_min_iff.1 <| le_refl δ
  refine ⟨sbc5Family_r δ, sbc5Family_x0 δ, ?_, ?_, ?_,
    digraph_const <| sbc5Family_neighbors δ hδ0 hδ1,
    geo sbc5_b.2 (v := (δ * sbc5_v ·))
      (by
        intro t
        simp [sbc5Family_closed_form δ hδ0 hδ1, mul_assoc]) <| by simp [sbc5_v, hδ0.ne']⟩
  all_goals
    simp [sbc5Family_r, Fin.forall_fin_succ]
    repeat' constructor
    all_goals nlinarith
