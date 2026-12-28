module

public import Erdos408.OneSided.Moment.Chain
public import Erdos408.OneSided.Moment.Edge.Measure
public import Erdos408.OneSided.Moment.Edge.Clean
public import Erdos408.OneSided.Moment.Edge.DirtyRaw
public import Erdos408.OneSided.Moment.Edge.DirtyComp

/-!
# The signed edge bound

M5–M9 of `blueprint/one_sided_type_ii.md` §5.5 and §16 (PD §4, `mem:clean-bound`,
`mem:raw-dirty-norm`, `mem:comparison-small`, `mem:signed-edge`). The edge coefficient is
`w(s, c) ([t - b + a = 0] - ∫_𝔐 e(θ(t - b + a)))` with a real amplitude `w = edgeAmp`. Split the
edge choices by the set `S` of stored groups and the set `I` of promoted groups:

* the *clean* piece `S = I = ∅` keeps both kernel terms, whose difference is the minor-arc
  integral `∫_{𝕋 ∖ 𝔐}`, and has norm at most `L^{-G - 1/2}` (M6, by the lattice shape M5 and
  the bilinear Gram bound);
* each *dirty* piece is split into its raw part `w [t - b + a = 0]` and its comparison part
  `-w ∫_𝔐`, each of norm at most `L^{-G - 1}`: the raw parts by the second good-state test
  and the anchor congruence (M7, needs `K ≥ K₀`), the comparison parts by the line count
  (M8).

There are at most `4^K` dirty pieces, so `‖ℰ‖ ≤ L^{-G}` (`eventually_chainEdge_normLe_of_parts`,
which gives M9 in `Moment/Phased.lean`).
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

open Filter Finset

variable {K : ℕ}

section

variable (q A₀ x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) (B : ℕ)

variable {x d Y d₀ u v r B} in
/-- The kernel shift `t - b + a` of an edge, with `t = det/D`. -/
def edgeShift (s : ChainState x d Y d₀ u v r B) (c)  :=
  edgeDet s c / edgePad s c - ∏ i, edgeSrc s c i (Fin.last _) + ∏ i, (c.2.2.2.1 i).1

section
variable (N : ℕ) (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r)

open scoped Classical in
/-- The real amplitude of the edge coefficient: everything but the kernel
`[t - b + a = 0] - ∫_𝔐 e(θ(t - b + a))`; zero unless the choice is admissible. -/
def edgeAmp  :=
  if EdgeValid x d Y d₀ u v r B s c then
    (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
      (∏ i, if (c.2.2.2.1 i).2 then
        (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
          primeMass x d (c.2.2.2.1 i).1
      else primeWeight q x d N (c.2.2.2.1 i).1) *
      (d₀ / edgePad s c) * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _)) / Y) *
      dyadicBump ((∏ i, (c.2.2.2.1 i).1) / Y) * plateau ((edgeDet s c / edgePad s c : ℤ) / Y)
  else 0

/-- The edge coefficient is the amplitude times the kernel. -/
theorem chainEdgeCoef_eq :
    chainEdgeCoef q A₀ x d Y d₀ u v r B N s c =
      edgeAmp q x d Y d₀ u v r B N s c *
        ((if edgeShift s c = 0 then 1 else 0) - arcIntegral A₀ x Y (edgeShift s c)) := by
  unfold chainEdgeCoef edgeAmp edgeShift
  by_cases hv : EdgeValid x d Y d₀ u v r B s c
  · -- `t = b - a ↔ t - b + a = 0`
    simp only [hv, ↓reduceIte, show ∀ t b a : ℤ, (t = b - a) = (t - b + a = 0) from fun t b a => propext (by omega)]
  · simp [hv]

end

/-- The edge choices with stored groups `S` and promoted groups `I`. -/
def edgePartChoices (S I)  :=
  (edgeChoices x d Y d₀ u v r).filter fun c =>
    c.2.1 = S ∧ univ.filter (fun i => (c.2.2.2.1 i).2 = true) = I

variable (N : ℕ)

/-- The clean edge: no stores and no promotions, with the full kernel. -/
def edgeClean  :=
  choiceOp (edgePartChoices x d Y d₀ u v r ∅ ∅) (chainEdgeCoef q A₀ x d Y d₀ u v r B N)
    (chainEdgeOut x d Y d₀ u v r B)

section
variable (S I : Finset (Fin K))

/-- The raw part `w [t - b + a = 0]` of the edge piece `(S, I)`. -/
def edgeRaw  :=
  choiceOp (edgePartChoices x d Y d₀ u v r S I)
    (fun s c => edgeAmp q x d Y d₀ u v r B N s c * if edgeShift s c = 0 then 1 else 0)
    (chainEdgeOut x d Y d₀ u v r B)

/-- The comparison part `-w ∫_𝔐 e(θ(t - b + a))` of the edge piece `(S, I)`. -/
def edgeComp  :=
  choiceOp (edgePartChoices x d Y d₀ u v r S I)
    (fun s c => -(edgeAmp q x d Y d₀ u v r B N s c * arcIntegral A₀ x Y (edgeShift s c)))
    (chainEdgeOut x d Y d₀ u v r B)

end

/-- The edge is the clean edge plus the raw and comparison parts of the dirty pieces. -/
theorem chainEdge_eq_parts (f) :
    chainEdge q A₀ x d Y d₀ u v r B N f =
      edgeClean q A₀ x d Y d₀ u v r B N f +
        ∑ SI ∈ (univ : Finset (Finset (Fin K) × Finset (Fin K))).erase (∅, ∅),
          (edgeRaw q x d Y d₀ u v r B N SI.1 SI.2 f +
            edgeComp q A₀ x d Y d₀ u v r B N SI.1 SI.2 f) := by
  classical
  funext s
  -- regroup the choices by their stored and promoted groups
  rw [show chainEdge q A₀ x d Y d₀ u v r B N f s = ∑ SI : Finset (Fin K) × Finset (Fin K), ∑ c ∈ edgePartChoices x d Y d₀ u v r SI.1 SI.2, chainEdgeCoef q A₀ x d Y d₀ u v r B N s c * f _ by
      rw [chainEdge, choiceOp, ← sum_fiberwise (edgeChoices x d Y d₀ u v r)
        (fun c => (c.2.1, univ.filter fun i => (c.2.2.2.1 i).2 = true))]
      refine sum_congr rfl fun SI _ => ?_
      rw [edgePartChoices, filter_congr fun c _ => Prod.ext_iff], ← add_sum_erase _ _ (mem_univ (∅, ∅))]
  simp only [Pi.add_apply, Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun SI _ => ?_
  simp only [edgeRaw, edgeComp, choiceOp, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [chainEdgeCoef_eq]
  ring

end

/-- The weighted square norm is the square of a Euclidean norm, with weights `√μ`. -/
theorem wnormSq_eq_norm_sq {ι } [Fintype ι] {μ } (hμ : ∀ i, 0 ≤ μ i)
    (g) :
    wnormSq μ g =
      ‖(WithLp.toLp 2 fun i => Real.sqrt (μ i) * g i : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, wnormSq]
  refine sum_congr rfl fun i _ => ?_
  rw [PiLp.toLp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hμ i)]

/-- Norm bounds add (Minkowski): `‖∑_k T_k f‖ ≤ ∑_k c_k ‖f‖`. -/
theorem NormLe.sum {ι κ γ } [Fintype ι] [Fintype κ] {μ } {ν }
    (hμ : ∀ i, 0 ≤ μ i) (s) {T : γ → (κ → ℂ) → ι → ℂ} {c : γ → ℝ}
    (hc : ∀ k ∈ s, 0 ≤ c k) (hT : ∀ k ∈ s, NormLe μ ν (T k) (c k)) :
    NormLe μ ν (fun f => ∑ k ∈ s, T k f) (∑ k ∈ s, c k) := by
  intro f
  set φ : (ι → ℂ) → EuclideanSpace ℂ ι :=
    fun g => WithLp.toLp 2 fun i => (Real.sqrt (μ i) : ℂ) * g i with hφ
  -- each piece has Euclidean norm at most `c_k ‖f‖_ν`
  have hk : ∀ k ∈ s, ‖φ (T k f)‖ ≤ c k * Real.sqrt (wnormSq ν f) := by
    intro k hk
    rw [← Real.sqrt_sq (norm_nonneg _), hφ, ← wnormSq_eq_norm_sq hμ, ← Real.sqrt_sq (hc k hk),
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (hT k hk f)
  -- the embedding is additive, so Minkowski is the triangle inequality
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (show ‖φ (∑ k ∈ s, T k f)‖ ≤ (∑ k ∈ s, c k) * Real.sqrt (wnormSq ν f) by
      have : φ (∑ k ∈ s, T k f) = ∑ k ∈ s, φ (T k f) := by
        rw [hφ, ← WithLp.toLp_sum]
        refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
        simp [Finset.sum_apply, Finset.mul_sum]
      rw [this, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (sum_le_sum hk)) 2
  rw [hφ, ← wnormSq_eq_norm_sq hμ, mul_pow] at hsq
  by_cases hW : 0 ≤ wnormSq ν f
  · grind
  · -- a negative `‖f‖²_ν` forces every `c_k = 0`
    push Not at hW
    rw [sum_eq_zero (show ∀ k ∈ s, c k = 0 by
        intro k hk
        have  := nonpos_of_mul_nonneg_left ((sum_nonneg fun i _ => mul_nonneg (hμ i) (sq_nonneg _)).trans (hT k hk f)) hW
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _)))] at hsq ⊢
    simpa using hsq

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : ι → ℝ} {ν : κ → ℝ}

/-- Norm bounds add: `‖(S + T) f‖ ≤ (a + b) ‖f‖`. -/
theorem NormLe.add
    (hμ : ∀ i, 0 ≤ μ i) {S T } {a b } (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : NormLe μ ν S a) (hT : NormLe μ ν T b) :
    NormLe μ ν (fun f => S f + T f) (a + b) := by
  simpa [Fintype.sum_bool] using NormLe.sum hμ (univ : Finset Bool) (T := fun k => bif k then S else T)
        (c := fun k => bif k then a else b) (fun k _ => by grind)
        (fun k _ => by cases k <;> assumption)

/-- A norm bound can be raised, for a nonnegative input measure. -/
theorem NormLe.mono
    (hν : ∀ j, 0 ≤ ν j) {T } {a b } (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : NormLe μ ν T a) : NormLe μ ν T b := fun f =>
  (hT f).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab 2)
    (sum_nonneg fun j _ => mul_nonneg (hν j) (sq_nonneg _)))

end

/-- M8, the dirty comparison parts: for `B ≤ L³`, each has norm at most `L^{-G - 1}`. -/
theorem eventually_edgeComp_normLe {q C CX alo ahi Dstar g } (hq : 0 < q) (hq₁ : q < 1)
    (halo : 1 / 10 < alo) (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ,
      ∀ u v r : ℝ, 2 ^ k * 2 ^ j * d.Hm ≤ u → u ≤ 16 * (2 ^ k * 2 ^ j * d.Hm) →
        d.Hn ≤ v → v ≤ 2 * d.Hn → 0 ≤ r → r ≤ 1 →
      ∀ B N : ℕ, B ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ S I : Finset (Fin K), (S, I) ≠ (∅, ∅) →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (edgeComp q (arcExp Dstar C) x d (2 ^ j) (2 ^ k) u v r B N S I)
          (Real.log x ^ (-(edgePrec Dstar C + 1))) := by
  -- `edgeComp` is `compOp` of `Moment/Edge/DirtyComp.lean`, with `Y = 2^j ≥ 1`, `d₀ = 2^k > 0`
  filter_upwards [eventually_compOp_normLe (K := K) (C := C) (CX := CX) (ahi := ahi)
    (A₀ := arcExp Dstar C) (G := edgePrec Dstar C) hq hq₁ halo hg]
    with x hx d hd j k u v r _ _ _ _ _ _ B N hB hN S I hSI
  subst hN
  exact hx d hd _ _ u v r B (one_le_pow₀ (by norm_num)) (by positivity) hB S I hSI
