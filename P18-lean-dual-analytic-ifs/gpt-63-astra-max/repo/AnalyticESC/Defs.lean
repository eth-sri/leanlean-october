module

public import Mathlib
@[expose] public section

/-!
# Analytic self-conformal sets on the real line

We use the vocabulary of the audit throughout, including the same hypotheses for the
cited theorems of Bowen and Rapaport. Groups of maps in one class are bundled as `IFS`
to share the hypotheses and estimates on their complex neighbourhood.
-/

noncomputable section

namespace AnalyticESC

-- Share the notation for the alphabet, finite and infinite words with the
-- theorem statements, leaving their underlying types explicit to Lean.
scoped notation "Family " N:arg => Fin N → ℂ → ℂ
scoped notation "Block " N:arg n:arg => Fin n → Fin N
scoped notation "Addr " N:arg => ℕ → Fin N
scoped notation "Word " N:arg => List (Fin N)

scoped notation "front " w:arg n:arg => List.ofFn fun k : Fin n => w (k : ℕ)

end AnalyticESC

namespace Challenge

open Set Metric AnalyticESC

/-- The unit interval `I = [0,1]`. -/
abbrev I : Set ℝ := Icc 0 1

/-- The open `δ`-neighbourhood `B_δ = {z ∈ ℂ : ∃ x ∈ I, |z - x| < δ}` of `I` in `ℂ`. -/
def nbhd (δ : ℝ) := {z | ∃ x ∈ I, ‖z - (x : ℂ)‖ < δ}

/-- The class `S^ω_ε(I)` of Section 1.1, for a map given by its holomorphic extension:
(A) `f` is complex analytic on `B_{2ε}` and real at the real points of `B_{2ε}`;
(B) `f(I) ⊆ I` and `f(cl B_ε) ⊆ B_ε`; (C) `0 < |f'(z)| < 1` for `z ∈ cl B_ε`. -/
structure InClass (ε : ℝ) (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (nbhd (2 * ε))
  im_eq_zero : ∀ x : ℝ, (x : ℂ) ∈ nbhd (2 * ε) → (f x).im = 0
  re_mem_I : ∀ x ∈ I, (f x).re ∈ I
  mapsTo : ∀ z ∈ closure (nbhd ε), f z ∈ nbhd ε
  deriv_ne_zero : ∀ z ∈ closure (nbhd ε), deriv f z ≠ 0
  norm_deriv_lt_one : ∀ z ∈ closure (nbhd ε), ‖deriv f z‖ < 1

variable {N : ℕ} (ε : ℝ) (f : Family N)

/-- `f_w = f_{w₁} ∘ ⋯ ∘ f_{w_k}` for a finite word `w`, with `f_∅ = id`. -/
def comp (w : Word N) := w.foldr (fun i g => f i ∘ g) id

/-- `sup_{x ∈ [0,1]} |f_i(x) - f_j(x)|` for finite words `i` and `j`. -/
def supDist (i j : Word N) :=
  ⨆ x : I, ‖comp f i x - comp f j x‖

/-- The strong exponential separation condition (Definition 1.2): there is `c > 0` with
`sup_{x ∈ [0,1]} |f_i(x) - f_j(x)| ≥ c^n` for all distinct `i, j ∈ Σ_n` and all `n`. -/
def SESC :=
  ∃ c > 0, ∀ n, ∀ i j : Block N n, i ≠ j → c ^ n ≤ supDist f (List.ofFn i) (List.ofFn j)

/-- Nonvanishing of the derivatives at every finite orbit of a point of `I`. -/
def NonzeroDerivatives :=
  ∀ (i : Fin N) (w : Word N) (x : I), deriv (f i) (comp f w x) ≠ 0

/-- The distortion `f''/f'`. -/
def nonlin (g : ℂ → ℂ) (z : ℂ) (_h : deriv g z ≠ 0) :=
  deriv (deriv g) z / deriv g z

variable (hd : NonzeroDerivatives f)

/-- The dual natural projection `H_w` of (1.4) for a finite word `w`. The term with index `n`
(from `0`) is `(f_i''/f_i')(f_{v^←}(z)) · f_{v^←}'(z)`, where `v` is the prefix of the first `n`
letters, `i` the next letter and `f_{v^←} = f_{v_n} ∘ ⋯ ∘ f_{v_1}`. -/
def dualProjFin (w : Word N) (x : I) :=
  ∑ n : Fin w.length,
    nonlin (f (w.get n)) (comp f (w.take n).reverse x) (hd (w.get n) (w.take n).reverse x) *
      deriv (comp f (w.take n).reverse) x

/-- The dual natural projection `H_w` of (1.4) for an infinite word `w`. -/
def dualProjInf (w : Addr N) (x : I) :=
  ∑' n, nonlin (f (w n)) (comp f (front w n).reverse x)
    (hd (w n) (front w n).reverse x) *
      deriv (comp f (front w n).reverse) x

/-- The constant `c_max` of (1.7): the supremum of `|f_i'|` over `cl B_ε` and `i`. -/
def cmax :=
  ⨆ (i : Fin N) (z : closure (nbhd ε)), ‖deriv (f i) z‖

/-- `β = sup_{x ∈ [0,1], i} |f_i''/f_i'(x)|` (Proposition 1.8). -/
def beta :=
  ⨆ (x : I) (i : Fin N), ‖nonlin (f i) x (hd i [] x)‖

/-- The maps `f₁(x) = x/8`, `f₂(x) = x/8 + x²/32`, `f₃(x) = x/16 + x²/32 + 29/32` of the example in
Section 1.2.2. -/
def exampleMaps : Family 3 :=
  ![fun z => z / 8, fun z => z / 8 + z ^ 2 / 32, fun z => z / 16 + z ^ 2 / 32 + 29 / 32]

/-- The natural projection `π(w) = lim_{n → ∞} f_{w₁ ⋯ wₙ}(0)` of (1.3). -/
def natProj (w : Addr N) :=
  Filter.limUnder Filter.atTop fun n => (comp f (front w n) 0).re

/-- The attractor `Λ = π(Σ)`. -/
def attractor := range (natProj f)

/-- `g` is an analytic, invertible map on `[0,1]` (Definition 1.9): analytic on a neighbourhood
of each point of `[0,1]` and injective on `[0,1]`. -/
def IsAnalyticCoord (g : ℝ → ℝ) := AnalyticOnNhd ℝ g I ∧ InjOn g I

/-- The maps `F_j` of `[0,1]` are conjugated to a self-similar IFS (Definition 1.9): for an
analytic invertible `g`, `g ∘ F_j ∘ g⁻¹` is the similarity `y ↦ λ_j y + t_j` with
`λ_j ∈ (-1,1) \ {0}`, that is, `g(F_j(x)) = λ_j g(x) + t_j` on `[0,1]`. -/
def ConjSelfSimilar {M : ℕ} (F : Fin M → ℝ → ℝ) :=
  ∃ g, IsAnalyticCoord g ∧ ∃ lam t : Fin M → ℝ, ∀ j,
    lam j ≠ 0 ∧ |lam j| < 1 ∧ ∀ x ∈ I, g (F j x) = lam j * g x + t j

/-- The infinite word `w w w ⋯` for a nonempty finite word `w`. -/
def periodic {m : ℕ} (hm : 0 < m) (w : Block N m) :=
  fun n => w ⟨n % m, Nat.mod_lt n hm⟩

/-- The `𝒞²` distance: the maximum over maps of the sum of the uniform distances
between their values, first derivatives and second derivatives on `[0,1]` (Section 1.1). -/
def d2 (g : Family N) :=
  ⨆ i, (⨆ x : I, ‖f i x - g i x‖) +
    (⨆ x : I, ‖deriv (f i) x - deriv (g i) x‖) +
    (⨆ x : I, ‖deriv (deriv (f i)) x - deriv (deriv (g i)) x‖)

/-- The space `𝔖_N` of Section 1.1: IFSs whose maps lie in `S^ω_ε(I)` for some `ε > 0`, which may
depend on the system. -/
def InUnionClass := ∃ ε > 0, ∀ i, InClass ε (f i)

section Dimension

open MeasureTheory Filter Topology

/-- Division with a proof that the denominator is nonzero. -/
def divide (a b : ℝ) (_hb : b ≠ 0) := a / b

/-- The scales `0 < r < 1`, on which `log r` is nonzero. -/
abbrev Scale := {r : ℝ // 0 < r ∧ r < 1}

/-- Scales tending to zero from above. -/
def scaleZero : Filter Scale := comap Subtype.val (𝓝[>] (0 : ℝ))

/-- The logarithmic ratio at a scale in `(0,1)`. -/
def logRatio (a : ℝ) (r : Scale) :=
  divide (Real.log a) (Real.log r) (Real.log_neg r.2.1 r.2.2).ne

-- Keep the expression shared by the measure statements and the example explicit.
scoped notation "LocalDim " μ:arg x:arg d:arg =>
  Tendsto (fun r : Scale => logRatio (Measure.real μ (closedBall x r)) r) scaleZero (𝓝 d)

/-! ### Dimension theory (Sections 1.2.1 and 1.2.2) -/

/-- The exponential separation condition (ESC): there is `c > 0` with
`sup_{x ∈ [0,1]} |f_i(x) - f_j(x)| ≥ c^n` for all distinct `i, j ∈ Σ_n`, for infinitely many
`n`. -/
def ESC :=
  ∃ c > 0, ∃ᶠ n in atTop, ∀ i j : Block N n, i ≠ j →
    c ^ n ≤ supDist f (List.ofFn i) (List.ofFn j)

variable (t : ℝ) (n : ℕ)

/-- The sum `∑_{w ∈ Σ_n} (sup_{x ∈ I} |f_w'(x)|)^t`. The pressure is
`P(t) = lim_n log(pressureSum f t n) / n`; its zero is `s(Φ)` (Section 1.2.1). -/
def pressureSum :=
  ∑ w : Block N n, (⨆ x : I, ‖deriv (comp f (List.ofFn w)) x‖) ^ t

/-- The normalized logarithmic pressure sum, at positive word length `n + 1`. -/
def pressureRatio :=
  divide (Real.log (pressureSum f t (n + 1))) ((n + 1 : ℕ) : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

variable (p : Fin N → ℝ) (μ : Measure ℝ)

/-- The entropy `H(p) = -∑_i p_i log p_i` of a probability vector. -/
def entropy := -∑ i, p i * Real.log (p i)

/-- `p` is a positive probability vector. -/
def IsProbVec := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- The Lyapunov exponent `χ(Φ, p) = -∑_i p_i ∫ log|f_i'| dμ` of Section 1.2.1, for the measure
`μ`, with the derivatives of the real maps `x ↦ f_i(x)`. -/
def lyapunov :=
  -∑ i, p i * ∫ x, Real.log |deriv (fun y : ℝ => (f i y).re) x| ∂μ

/-- `μ` is the self-conformal measure of `Φ` and `p`, (1.2): a Borel probability measure on
`[0,1]` with `μ = ∑_i p_i μ ∘ f_i⁻¹`. -/
def IsSelfConformal :=
  IsProbabilityMeasure μ ∧ μ Iᶜ = 0 ∧
    μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x : ℝ => (f i x).re)

/-- Equality in (1.6): the pressure has a unique zero `s(Φ)`, the attractor has Hausdorff
dimension `min{1, s(Φ)}`, and for every positive probability vector `p` the self-conformal measure
`μ_p` has local dimension `min{1, H(p)/χ}` at `μ_p`-almost every point. -/
def DimEquality :=
  (∃ s : ℝ, (∀ t, Tendsto (pressureRatio f t) atTop (𝓝 0) ↔ t = s) ∧
      dimH (attractor f) = ENNReal.ofReal (min 1 s)) ∧
    ∀ p : Fin N → ℝ, IsProbVec p → ∀ μ : Measure ℝ, IsSelfConformal f p μ →
      ∀ hχ : lyapunov f p μ ≠ 0,
      ∀ᵐ x ∂μ, LocalDim μ x (min 1 (divide (entropy p) (lyapunov f p μ) hχ))

/-- The potential `φ_s(ω) = s log|f'_{ω₀}(π(σω))|` on `Σ = (Fin N)^ℕ`, where `σ` is the left
shift. -/
def potential (s : ℝ) (ω : Addr N) :=
  s * Real.log ‖deriv (f (ω 0)) (natProj f fun i => ω (i + 1))‖

/-- `ν` is a Gibbs measure for the potential `φ` on `Σ = (Fin N)^ℕ` in Bowen's sense: there are
`c₁, c₂ > 0` and `P` with `c₁ ≤ ν[x₀ ⋯ x_{m-1}] / exp(-P m + ∑_{k<m} φ(σ^k x)) ≤ c₂` for every
`x ∈ Σ` and `m ≥ 0`, where `σ` is the left shift. -/
def IsGibbsMeasure (φ : (Addr N) → ℝ) (ν : Measure (Addr N)) :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ P : ℝ, ∀ (x : Addr N) (m : ℕ),
    c₁ * Real.exp (-P * m + ∑ k ∈ Finset.range m, φ (fun i => x (i + k))) ≤
        ν.real {y | ∀ i < m, y i = x i} ∧
      ν.real {y | ∀ i < m, y i = x i} ≤
        c₂ * Real.exp (-P * m + ∑ k ∈ Finset.range m, φ (fun i => x (i + k)))

/-- The `L^q` dimension `D_μ(q) = τ_μ(q)/(q - 1)` of Section 1.2.2, where
`τ_μ(q) = liminf_{r → 0} log(∑_{k ∈ ℤ} μ([kr, (k+1)r))^q) / log r`. -/
def lqDim (q : ℝ) (hq : q - 1 ≠ 0) :=
  divide (liminf (fun r : Scale =>
    logRatio (∑' k : ℤ, μ.real (Ico (k * (r : ℝ)) ((k + 1) * (r : ℝ))) ^ q) r)
    scaleZero) (q - 1) hq

/-! ### Cited results

The results that the paper cites are stated as in their sources and are explicit hypotheses of
the theorems that use them. Rapaport's results are stated, as in his paper, for real maps `φ_i`
of `I = [0,1]`. -/

/-- `φ_u = φ_{u₁} ∘ ⋯ ∘ φ_{uₙ}` for real maps and a finite word `u`, with `φ_∅ = id`. -/
def realComp (φ : Fin N → ℝ → ℝ) (u : Word N) := u.foldr (fun i g => φ i ∘ g) id

/-- The hypotheses of Rapaport's Theorem 1.2 and Corollary 1.3: `φ_i(I) ⊆ I`, each `φ_i` is real
analytic on a neighbourhood of each point of `I`, `0 < |φ_i'(x)| < 1` for `x ∈ I`, the maps have no
common fixed point in `I`, and the system is exponentially separated: there is `c > 0` such that
for infinitely many `n`, `sup_{x ∈ I} |φ_u(x) - φ_v(x)| ≥ c^n` for all distinct `u, v` of length
`n`. -/
structure RapaportHyp (φ : Fin N → ℝ → ℝ) : Prop where
  mapsTo : ∀ i, MapsTo (φ i) I I
  analytic : ∀ i, AnalyticOnNhd ℝ (φ i) I
  deriv_pos : ∀ i, ∀ x ∈ I, 0 < |deriv (φ i) x|
  deriv_lt_one : ∀ i, ∀ x ∈ I, |deriv (φ i) x| < 1
  no_common_fixed_point : ¬ ∃ x ∈ I, ∀ i, φ i x = x
  exp_separated : ∃ c > 0, ∃ᶠ n in atTop, ∀ u v : Block N n, u ≠ v →
    c ^ n ≤ ⨆ x : I, |realComp φ (List.ofFn u) x - realComp φ (List.ofFn v) x|

/-- **Cited result.** R. Bowen, *Equilibrium states and the ergodic theory of Anosov
diffeomorphisms*, Lecture Notes in Mathematics 470, Springer, 1975, Theorem 1.4, for the one-sided
full shift on `N ≥ 1` symbols: a potential `φ` with
`sup{|φ(x) - φ(y)| : x_i = y_i for i < k} ≤ b α^k` for all `k`, where `b > 0` and `0 < α < 1`, has a
Gibbs measure. Bowen states the theorem for two-sided mixing subshifts of finite type; a potential
of the coordinates `i ≥ 0` has the same variations, and the image of the two-sided Gibbs measure
under `x ↦ (x_i)_{i ≥ 0}` has the same cylinder measures. -/
def BowenGibbsStatement :=
  ∀ {N : ℕ}, 0 < N → ∀ (φ : (Addr N) → ℝ) {b α : ℝ}, 0 < b → 0 < α → α < 1 →
    (∀ (k : ℕ) (x y : Addr N), (∀ i < k, x i = y i) → |φ x - φ y| ≤ b * α ^ k) →
    ∃ ν : Measure (Addr N), IsProbabilityMeasure ν ∧ IsGibbsMeasure φ ν

/-- **Cited result.** A. Rapaport, *Dimension of self-conformal measures associated to an
exponentially separated analytic IFS on ℝ*, arXiv:2412.16753v2, Theorem 1.2, together with the exact
dimensionality of self-conformal measures, D.-J. Feng and H. Hu, *Dimension theory of iterated
function systems*, Comm. Pure Appl. Math. 62 (2009): under `RapaportHyp`, for a positive
probability vector `p`, the self-conformal measure `μ = ∑_i p_i φ_i μ` on `I` satisfies
`lim_{δ → 0} log μ(B(x,δ)) / log δ = min{1, H(p)/χ}` for `μ`-almost every `x`, where
`H(p) = -∑ p_i log p_i` and `χ = -∑ p_i ∫ log|φ_i'| dμ`. -/
def RapaportMeasureStatement :=
  ∀ {N : ℕ} (φ : Fin N → ℝ → ℝ), RapaportHyp φ →
    ∀ p : Fin N → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ Iᶜ = 0 →
      μ = ∑ i, ENNReal.ofReal (p i) • μ.map (φ i) →
      ∀ hχ : (-∑ i, p i * ∫ y, Real.log |deriv (φ i) y| ∂μ) ≠ 0,
      ∀ᵐ x ∂μ, LocalDim μ x (min 1 (divide (-∑ i, p i * Real.log (p i))
          (-∑ i, p i * ∫ y, Real.log |deriv (φ i) y| ∂μ) hχ))

/-- **Cited result.** A. Rapaport, *Dimension of self-conformal measures associated to an
exponentially separated analytic IFS on ℝ*, arXiv:2412.16753v2, Corollary 1.3: under `RapaportHyp`,
the attractor `K`, the nonempty compact set `K ⊆ I` with `K = ⋃_i φ_i(K)`, has Hausdorff dimension
`min{1, s(Φ)}`, where `s(Φ)` is the zero of the pressure
`P(t) = lim_n (1/n) log ∑_{u ∈ Σ_n} (sup_{x ∈ I} |φ_u'(x)|)^t`. -/
def RapaportSetStatement :=
  ∀ {N : ℕ} (φ : Fin N → ℝ → ℝ), RapaportHyp φ →
    ∀ K : Set ℝ, K.Nonempty → IsCompact K → K ⊆ I → K = ⋃ i, φ i '' K →
    ∀ s : ℝ, Tendsto (fun n : ℕ => divide (Real.log (∑ u : Block N (n+1),
        (⨆ x : I, |deriv (realComp φ (List.ofFn u)) x|) ^ s)) ((n + 1 : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) atTop (𝓝 0) →
      dimH K = ENNReal.ofReal (min 1 s)

end Dimension

end Challenge

open Challenge
namespace AnalyticESC

variable {N : ℕ}

structure IFS (N : ℕ) where
  f : Family N
  ε : ℝ
  ε_pos : 0 < ε
  inClass : ∀ i, InClass ε (f i)

def pack {f : Family N} (h : InUnionClass f) : IFS N := ⟨f,_,h.choose_spec.1,h.choose_spec.2⟩

def shift (w : Addr N) (n : ℕ) := fun i => w (i+n)

namespace IFS

variable (Φ : IFS N)

abbrev tube := nbhd Φ.ε

def comp := Challenge.comp Φ.f
@[simp] abbrev jac w := deriv (Φ.comp w)
def cmax := Challenge.cmax Φ.ε Φ.f
/-- Include `1` in the infimum so the lower bound works even for an empty alphabet. -/
def cmin := ⨅ i : Option (Fin N), i.elim 1 fun j => ⨅ z : closure Φ.tube, ‖deriv (Φ.f j) z‖
def natProj := Challenge.natProj Φ.f

end IFS
end AnalyticESC
