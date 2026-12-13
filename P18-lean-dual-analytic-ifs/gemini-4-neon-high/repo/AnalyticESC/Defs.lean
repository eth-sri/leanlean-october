module

public import Mathlib

@[expose] public section

namespace Challenge

open Set Metric

abbrev I : Set ℝ := Icc 0 1

def nbhd (δ : ℝ) : Set ℂ := {z | ∃ x ∈ I, ‖z - (x : ℂ)‖ < δ}

structure InClass (ε : ℝ) (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (nbhd (2 * ε))
  im_eq_zero : ∀ x : ℝ, (x : ℂ) ∈ nbhd (2 * ε) → (f x).im = 0
  re_mem_I : ∀ x ∈ I, (f x).re ∈ I
  mapsTo : ∀ z ∈ closure (nbhd ε), f z ∈ nbhd ε
  deriv_ne_zero : ∀ z ∈ closure (nbhd ε), deriv f z ≠ 0
  norm_deriv_lt_one : ∀ z ∈ closure (nbhd ε), ‖deriv f z‖ < 1

variable {N : ℕ}

def comp (f : Fin N → ℂ → ℂ) (w : List (Fin N)) : ℂ → ℂ := w.foldr (fun i g => f i ∘ g) id

noncomputable def supDist (f : Fin N → ℂ → ℂ) (i j : List (Fin N)) : ℝ :=
  ⨆ x : I, ‖comp f i x - comp f j x‖

def SESC (f : Fin N → ℂ → ℂ) : Prop :=
  ∃ c > 0, ∀ n, ∀ i j : Fin n → Fin N, i ≠ j → c ^ n ≤ supDist f (List.ofFn i) (List.ofFn j)

def NonzeroDerivatives (f : Fin N → ℂ → ℂ) : Prop :=
  ∀ (i : Fin N) (w : List (Fin N)) (x : I), deriv (f i) (comp f w x) ≠ 0

noncomputable def nonlin (g : ℂ → ℂ) (z : ℂ) (_h : deriv g z ≠ 0) : ℂ :=
  deriv (deriv g) z / deriv g z

noncomputable def dualProjFin (f : Fin N → ℂ → ℂ) (hd : NonzeroDerivatives f)
    (w : List (Fin N)) (x : I) : ℂ :=
  ∑ n : Fin w.length,
    nonlin (f (w.get n)) (comp f (w.take n).reverse x) (hd (w.get n) (w.take n).reverse x) *
      deriv (comp f (w.take n).reverse) x

noncomputable def dualProjInf (f : Fin N → ℂ → ℂ) (hd : NonzeroDerivatives f)
    (w : ℕ → Fin N) (x : I) : ℂ :=
  ∑' n, nonlin (f (w n)) (comp f (List.ofFn fun k : Fin n => w k).reverse x)
    (hd (w n) (List.ofFn fun k : Fin n => w k).reverse x) *
      deriv (comp f (List.ofFn fun k : Fin n => w k).reverse) x

noncomputable def cmax (ε : ℝ) (f : Fin N → ℂ → ℂ) : ℝ :=
  ⨆ (i : Fin N) (z : closure (nbhd ε)), ‖deriv (f i) z‖

noncomputable def beta (f : Fin N → ℂ → ℂ) (hd : NonzeroDerivatives f) : ℝ :=
  ⨆ (x : I) (i : Fin N), ‖nonlin (f i) x (hd i [] x)‖

noncomputable def exampleMaps : Fin 3 → ℂ → ℂ :=
  ![fun z => z / 8, fun z => z / 8 + z ^ 2 / 32, fun z => z / 16 + z ^ 2 / 32 + 29 / 32]

noncomputable def natProj (f : Fin N → ℂ → ℂ) (w : ℕ → Fin N) : ℝ :=
  Filter.limUnder Filter.atTop fun n => (comp f (List.ofFn fun k : Fin n => w k) 0).re

def attractor (f : Fin N → ℂ → ℂ) : Set ℝ := range (natProj f)

def IsAnalyticCoord (g : ℝ → ℝ) : Prop := AnalyticOnNhd ℝ g I ∧ InjOn g I

def ConjSelfSimilar {M : ℕ} (F : Fin M → ℝ → ℝ) : Prop :=
  ∃ g, IsAnalyticCoord g ∧ ∃ lam t : Fin M → ℝ, ∀ j,
    lam j ≠ 0 ∧ |lam j| < 1 ∧ ∀ x ∈ I, g (F j x) = lam j * g x + t j

def periodic {m : ℕ} (hm : 0 < m) (w : Fin m → Fin N) : ℕ → Fin N :=
  fun n => w ⟨n % m, Nat.mod_lt n hm⟩

noncomputable def d2 (f g : Fin N → ℂ → ℂ) : ℝ :=
  ⨆ i, (⨆ x : I, ‖f i x - g i x‖) +
    (⨆ x : I, ‖deriv (f i) x - deriv (g i) x‖) +
    (⨆ x : I, ‖deriv (deriv (f i)) x - deriv (deriv (g i)) x‖)

def InUnionClass (f : Fin N → ℂ → ℂ) : Prop := ∃ ε > 0, ∀ i, InClass ε (f i)

section Dimension

open MeasureTheory Filter Topology

noncomputable def divide (a b : ℝ) (_hb : b ≠ 0) : ℝ := a / b

abbrev Scale := {r : ℝ // 0 < r ∧ r < 1}

def scaleZero : Filter Scale := comap Subtype.val (𝓝[>] (0 : ℝ))

noncomputable def logRatio (a : ℝ) (r : Scale) : ℝ :=
  divide (Real.log a) (Real.log r) (Real.log_neg r.2.1 r.2.2).ne

def ESC (f : Fin N → ℂ → ℂ) : Prop :=
  ∃ c > 0, ∃ᶠ n in atTop, ∀ i j : Fin n → Fin N, i ≠ j →
    c ^ n ≤ supDist f (List.ofFn i) (List.ofFn j)

noncomputable def pressureSum (f : Fin N → ℂ → ℂ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin N, (⨆ x : I, ‖deriv (comp f (List.ofFn w)) x‖) ^ t

noncomputable def pressureRatio (f : Fin N → ℂ → ℂ) (t : ℝ) (n : ℕ) : ℝ :=
  divide (Real.log (pressureSum f t (n + 1))) ((n + 1 : ℕ) : ℝ)
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

noncomputable def entropy (p : Fin N → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

def IsProbVec (p : Fin N → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

noncomputable def lyapunov (f : Fin N → ℂ → ℂ) (p : Fin N → ℝ) (μ : Measure ℝ) : ℝ :=
  -∑ i, p i * ∫ x, Real.log |deriv (fun y : ℝ => (f i y).re) x| ∂μ

def IsSelfConformal (f : Fin N → ℂ → ℂ) (p : Fin N → ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ Iᶜ = 0 ∧
    μ = ∑ i, ENNReal.ofReal (p i) • μ.map (fun x : ℝ => (f i x).re)

def DimEquality (f : Fin N → ℂ → ℂ) : Prop :=
  (∃ s : ℝ, (∀ t, Tendsto (pressureRatio f t) atTop (𝓝 0) ↔ t = s) ∧
      dimH (attractor f) = ENNReal.ofReal (min 1 s)) ∧
    ∀ p : Fin N → ℝ, IsProbVec p → ∀ μ : Measure ℝ, IsSelfConformal f p μ →
      ∀ hχ : lyapunov f p μ ≠ 0,
      ∀ᵐ x ∂μ, Tendsto (fun r : Scale => logRatio (μ.real (closedBall x r)) r) scaleZero
        (𝓝 (min 1 (divide (entropy p) (lyapunov f p μ) hχ)))

noncomputable def potential (f : Fin N → ℂ → ℂ) (s : ℝ) (ω : ℕ → Fin N) : ℝ :=
  s * Real.log ‖deriv (f (ω 0)) (natProj f fun i => ω (i + 1))‖

def IsGibbsMeasure (φ : (ℕ → Fin N) → ℝ) (ν : Measure (ℕ → Fin N)) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ P : ℝ, ∀ (x : ℕ → Fin N) (m : ℕ),
    c₁ * Real.exp (-P * m + ∑ k ∈ Finset.range m, φ (fun i => x (i + k))) ≤
        ν.real {y | ∀ i < m, y i = x i} ∧
      ν.real {y | ∀ i < m, y i = x i} ≤
        c₂ * Real.exp (-P * m + ∑ k ∈ Finset.range m, φ (fun i => x (i + k)))

noncomputable def lqDim (μ : Measure ℝ) (q : ℝ) (hq : q - 1 ≠ 0) : ℝ :=
  divide (liminf (fun r : Scale =>
    logRatio (∑' k : ℤ, μ.real (Ico (k * (r : ℝ)) ((k + 1) * (r : ℝ))) ^ q) r)
    scaleZero) (q - 1) hq

def realComp (φ : Fin N → ℝ → ℝ) (u : List (Fin N)) : ℝ → ℝ := u.foldr (fun i g => φ i ∘ g) id

structure RapaportHyp (φ : Fin N → ℝ → ℝ) : Prop where
  mapsTo : ∀ i, MapsTo (φ i) I I
  analytic : ∀ i, AnalyticOnNhd ℝ (φ i) I
  deriv_pos : ∀ i, ∀ x ∈ I, 0 < |deriv (φ i) x|
  deriv_lt_one : ∀ i, ∀ x ∈ I, |deriv (φ i) x| < 1
  no_common_fixed_point : ¬ ∃ x ∈ I, ∀ i, φ i x = x
  exp_separated : ∃ c > 0, ∃ᶠ n in atTop, ∀ u v : Fin n → Fin N, u ≠ v →
    c ^ n ≤ ⨆ x : I, |realComp φ (List.ofFn u) x - realComp φ (List.ofFn v) x|

def BowenGibbsStatement : Prop :=
  ∀ {N : ℕ}, 0 < N → ∀ (φ : (ℕ → Fin N) → ℝ) {b α : ℝ}, 0 < b → 0 < α → α < 1 →
    (∀ (k : ℕ) (x y : ℕ → Fin N), (∀ i < k, x i = y i) → |φ x - φ y| ≤ b * α ^ k) →
    ∃ ν : Measure (ℕ → Fin N), IsProbabilityMeasure ν ∧ IsGibbsMeasure φ ν

def RapaportMeasureStatement : Prop :=
  ∀ {N : ℕ} (φ : Fin N → ℝ → ℝ), RapaportHyp φ →
    ∀ p : Fin N → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
    ∀ μ : Measure ℝ, IsProbabilityMeasure μ → μ Iᶜ = 0 →
      μ = ∑ i, ENNReal.ofReal (p i) • μ.map (φ i) →
      ∀ hχ : (-∑ i, p i * ∫ y, Real.log |deriv (φ i) y| ∂μ) ≠ 0,
      ∀ᵐ x ∂μ, Tendsto (fun r : Scale => logRatio (μ.real (closedBall x r)) r) scaleZero
        (𝓝 (min 1 (divide (-∑ i, p i * Real.log (p i))
          (-∑ i, p i * ∫ y, Real.log |deriv (φ i) y| ∂μ) hχ)))

def RapaportSetStatement : Prop :=
  ∀ {N : ℕ} (φ : Fin N → ℝ → ℝ), RapaportHyp φ →
    ∀ K : Set ℝ, K.Nonempty → IsCompact K → K ⊆ I → K = ⋃ i, φ i '' K →
    ∀ s : ℝ, Tendsto (fun n : ℕ => divide (Real.log (∑ u : Fin (n + 1) → Fin N,
        (⨆ x : I, |deriv (realComp φ (List.ofFn u)) x|) ^ s)) ((n + 1 : ℕ) : ℝ)
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) atTop (𝓝 0) →
      dimH K = ENNReal.ofReal (min 1 s)

end Dimension

end Challenge

namespace AnalyticESC

open Set Metric Filter Topology MeasureTheory

abbrev I := Challenge.I
abbrev nbhd := Challenge.nbhd
abbrev InClass := Challenge.InClass

structure IFS (N : ℕ) (ε : ℝ) where
  f : Fin N → ℂ → ℂ
  ε_pos : 0 < ε
  inClass : ∀ i, InClass ε (f i)

inductive Word (N : ℕ) where
  | fin (w : List (Fin N))
  | inf (w : ℕ → Fin N)

namespace Word

variable {N : ℕ}

def length : Word N → ℕ∞
  | fin w => w.length
  | inf _ => ⊤

def get? : Word N → ℕ → Option (Fin N)
  | fin w, n => w[n]?
  | inf w, n => some (w n)

def take : Word N → ℕ → List (Fin N)
  | fin w, n => w.take n
  | inf w, n => List.ofFn fun k : Fin n => w k

def prepend (a : List (Fin N)) : Word N → Word N
  | fin w => fin (a ++ w)
  | inf w => inf fun n => if h : n < a.length then a[n] else w (n - a.length)

noncomputable def commonPrefixLength (i j : Word N) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∀ k < n, (i.get? k).isSome ∧ i.get? k = j.get? k), (n : ℕ∞)

end Word

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

abbrev comp (w : List (Fin N)) : ℂ → ℂ := Challenge.comp Φ.f w
noncomputable abbrev supDist (i j : List (Fin N)) : ℝ := Challenge.supDist Φ.f i j
abbrev ESC : Prop := Challenge.ESC Φ.f
abbrev SESC : Prop := Challenge.SESC Φ.f
noncomputable abbrev natProj (w : ℕ → Fin N) : ℝ := Challenge.natProj Φ.f w
abbrev attractor : Set ℝ := Challenge.attractor Φ.f
noncomputable abbrev cmax : ℝ := Challenge.cmax ε Φ.f
noncomputable abbrev pressureSum (t : ℝ) (n : ℕ) : ℝ := Challenge.pressureSum Φ.f t n
noncomputable abbrev lyapunov (p : Fin N → ℝ) (μ : Measure ℝ) : ℝ := Challenge.lyapunov Φ.f p μ
abbrev IsSelfConformal (p : Fin N → ℝ) (μ : Measure ℝ) : Prop := Challenge.IsSelfConformal Φ.f p μ

def realMap (i : Fin N) (x : ℝ) : ℝ := (Φ.f i x).re

def NoCoincidence : Prop :=
  ∀ i j : List (Fin N), i ≠ j → ∃ x ∈ I, Φ.comp i (x : ℂ) ≠ Φ.comp j (x : ℂ)

noncomputable def cmin : ℝ := ⨅ (i : Fin N) (z : closure (nbhd ε)), ‖deriv (Φ.f i) z‖

noncomputable def nonlin (i : Fin N) (z : ℂ) : ℂ := deriv (deriv (Φ.f i)) z / deriv (Φ.f i) z

noncomputable def dualTerm (w : Word N) (n : ℕ) (z : ℂ) : ℂ :=
  match w.get? n with
  | none => 0
  | some i => Φ.nonlin i (Φ.comp (w.take n).reverse z) * deriv (Φ.comp (w.take n).reverse) z

noncomputable def dualProj (w : Word N) (z : ℂ) : ℂ := ∑' n, Φ.dualTerm w n z

def DualSSC : Prop :=
  ∀ i j : ℕ → Fin N, i 0 ≠ j 0 → ∃ x ∈ I, Φ.dualProj (.inf i) x ≠ Φ.dualProj (.inf j) x

end IFS

noncomputable def d2Map (f g : ℂ → ℂ) : ℝ :=
  (⨆ x : I, ‖f ((x : ℝ) : ℂ) - g ((x : ℝ) : ℂ)‖) +
    (⨆ x : I, ‖deriv f ((x : ℝ) : ℂ) - deriv g ((x : ℝ) : ℂ)‖) +
    (⨆ x : I, ‖deriv (deriv f) ((x : ℝ) : ℂ) - deriv (deriv g) ((x : ℝ) : ℂ)‖)

noncomputable abbrev d2 {N : ℕ} {ε ε' : ℝ} (Φ : IFS N ε) (Ψ : IFS N ε') : ℝ :=
  Challenge.d2 Φ.f Ψ.f

theorem positive_length_tendsto_iff (g : ℕ → ℝ) :
    Tendsto (fun n : ℕ => Challenge.divide (g (n + 1)) ((n + 1 : ℕ) : ℝ)
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) atTop (𝓝 0) ↔
    Tendsto (fun n : ℕ => g n / n) atTop (𝓝 0) := by
  simpa only [Challenge.divide] using
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => g n / (n : ℝ)) (l := 𝓝 0) 1)

end AnalyticESC
