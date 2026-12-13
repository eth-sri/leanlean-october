module

public import Erdos408.OneSided.Setup
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Erdos408.Extraction.TypeII.Bands
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The lift

The physical states and operators of PD §3.2 (`blueprint/one_sided_type_ii.md` §4), at a
fixed label dyad `Y` and pad dyad `d₀`.

* A state is a primitive position `P ∈ Ω = [U, 16U] × [V, 2V]`, with `U = d₀ Y H_m` and
  `V = H_n`, together with ordered lists of `M = J + 1` distinct primes of each band, all
  dividing `P₁`. The state measure `∏_i V_i^{-M}` is constant, so adjoints are conjugate
  transposes.
* `rowOp` is the row operation `𝒯`: it copies the pads (slots `0, …, J - 1`), replaces
  the last slot of each group by a new label distinct from every source label (the
  cross-edge ban), and has the multiplier `𝒦` of PD `eq:det-kernel`. `symOp` averages over the
  orders of the lists, `goodOp` projects onto good states, and
  `edgeOp = 𝒢 𝒮 𝒯 𝒮 𝒢` is the operator `𝒜`.
* `endVec` is the endpoint vector `f = ᾱ_m β_{P₂}` with `m = P₁ / (list product)`; the
  vector `g` of PD `det:endpoints` equals `f`. `rowPairing` and `pairing` are `⟨f, 𝒯 f⟩` and
  `⟨f, 𝒜 f⟩`, and `detMoment` is `∑_P ⟨u_P, (𝒜𝒜^*)^R u_P⟩`.

The damping exponent `q` of the lift is a free parameter: it equals one at the endpoints,
so it affects only the moment.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset
open scoped Matrix
variable {K : ℕ}

/-- `J = ⌊L^{0.01}⌋`, the number of pads in each group. -/
def padCount (x : ℝ) : ℕ := ⌊Real.log x ^ᵣ (1 / 100)⌋₊

/-- `R = ⌈L^{1/2} / 2⌉`; the moment has `N = 2R` edges. -/
def momentPower (x : ℝ) : ℕ := ⌈Real.log x ^ᵣ (1 / 2) / 2⌉₊

/-- Ordered lists of `J + 1` labels in each of the `K` groups. -/
abbrev Lists (K J : ℕ) := Fin K → Fin (J + 1) → ℕ

/-- The primitive positions in `Ω = [U, 16U] × [V, 2V]`, with `U = d₀ Y H_m`, `V = H_n`. -/
def positions (d : Data K) (Y d₀ : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc ⌈d₀ * Y * d.Hm⌉₊ ⌊16 * (d₀ * Y * d.Hm)⌋₊) ×ˢ (Icc ⌈d.Hn⌉₊ ⌊2 * d.Hn⌋₊)).filter
    fun P => Nat.Coprime P.1 P.2

open scoped Classical in
/-- The ordered lists of `J + 1` distinct primes of each band. -/
def lists (x : ℝ) (d : Data K) (J : ℕ) : Finset <| Lists K J :=
  (Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin <| J + 1 => band x <| d.a i).filter
    fun p => ∀ i, Function.Injective <| p i

section
variable (x : ℝ) (d : Data K) (Y d₀ : ℝ)

/-- The physical states: a position and lists whose labels all divide `P₁`. -/
def states : Finset ((ℕ × ℕ) × Lists K (padCount x)) :=
  (positions d Y d₀ ×ˢ lists x d (padCount x)).filter fun s => ∀ i h, s.2 i h ∣ s.1.1

/-- The physical state space. -/
abbrev State := ↥(states x d Y d₀)

end

/-! ### Products of labels -/

section
variable {J : ℕ} (p : Lists K J)

/-- The product of all labels. -/
def listProd : ℕ := ∏ i, ∏ h, p i h

/-- The pad product `D`: the labels in slots `0, …, J - 1`. -/
def padProd : ℕ := ∏ i, ∏ h : Fin J, p i h.castSucc

/-- The product of the last slots. -/
def lastProd : ℕ := ∏ i, p i (Fin.last J)

/-- The product of the labels after omitting slot `o i` in each group `i`. -/
def omitProd (o : Fin K → Fin (J + 1)) : ℕ :=
  ∏ i, ∏ h ∈ univ.erase <| o i, p i h

end

/-! ### Good states -/

/-- `r_P = c / P₁ mod 1` for the completion `P₁ d - P₂ c = 1`, so `c ≡ -P₂⁻¹ (mod P₁)`. -/
def rootRatio (P : ℕ × ℕ) : ℝ := ((-(P.2 : ZMod P.1)⁻¹ : ZMod P.1).val : ℝ) / P.1

/-- The distance `‖t‖` from `t` to the nearest integer. -/
def circleDist (t : ℝ) : ℝ := |t - round t|

/-- Test (i) of PD §3.2 at the ratio `r`: for every omission product `D ∈ [d₀, 2d₀)` and
`1 ≤ l ≤ Y^{0.2}`, `‖l D r‖ > Y^{-0.7}`. -/
def GoodFirst (Y d₀ : ℝ) {J : ℕ} (r : ℝ) (p : Lists K J) : Prop :=
  ∀ o : Fin K → Fin (J + 1), d₀ ≤ (omitProd p o : ℝ) → (omitProd p o : ℝ) < 2 * d₀ →
    ∀ l : ℕ, 1 ≤ l → (l : ℝ) ≤ Y ^ᵣ (1 / 5) →
      Y ^ (-(7 / 10 : ℝ)) < circleDist (l * omitProd p o * r)

section
variable (x : ℝ) (d : Data K)

section
variable (I : Finset <| Fin K)

/-- The fresh draws outside `I`: a prime of `𝒫_i` for `i ∉ I`, and `1` for `i ∈ I`. -/
def freshDraws : Finset (Fin K → ℕ) :=
  Fintype.piFinset fun i => if i ∈ I then {1} else band x <| d.a i

/-- The probability `∏_{i ∉ I} μ_i(T_i)` of a fresh draw, `μ_i(p) = 1 / (p V_i)`. -/
def freshWeight (T : Fin K → ℕ) : ℝ :=
  ∏ i ∈ univ.filter (· ∉ I), 1 / ((T i : ℝ) * harmonicMass (band x <| d.a i))

/-- The selections `Z`: a prime of `𝒫_j` for `j ∈ I \ {i}`, and `1` otherwise. -/
def selections (i : Fin K) : Finset (Fin K → ℕ) :=
  Fintype.piFinset fun j => if j ∈ I.erase i then band x <| d.a j else {1}

end

/-- For the fresh draw `T`, the points `D Z T r` belonging to distinct integers `D Z` are
pairwise at circle distance at least `100 e^{-L^{a_i}}`. Here `D` ranges over the omission
products in `[d₀, 2d₀)`. -/
def Separated (d₀ : ℝ) (I : Finset <| Fin K) (i : Fin K) {J : ℕ}
    (r : ℝ) (p : Lists K J) (T : Fin K → ℕ) : Prop :=
  ∀ o o' : Fin K → Fin (J + 1), ∀ Z ∈ selections x d I i, ∀ Z' ∈ selections x d I i,
    d₀ ≤ (omitProd p o : ℝ) → (omitProd p o : ℝ) < 2 * d₀ →
    d₀ ≤ (omitProd p o' : ℝ) → (omitProd p o' : ℝ) < 2 * d₀ →
    omitProd p o * ∏ j, Z j ≠ omitProd p o' * ∏ j, Z' j →
    100 * Real.exp (-Real.log x ^ d.a i) ≤
      circleDist (((omitProd p o * ∏ j, Z j : ℕ) - (omitProd p o' * ∏ j, Z' j : ℕ) : ℝ) *
        (∏ j, T j : ℕ) * r)

end

open scoped Classical in
/-- Test (ii) of PD §3.2 at the ratio `r`: for every nonempty set `I` of groups, with
`i_* = max I`, the fresh draws outside `I` failing `Separated` have probability at most
`exp(-L^{a_{i_*}} / 4)`. -/
def GoodSecond (x : ℝ) (d : Data K) (d₀ : ℝ) {J : ℕ} (r : ℝ) (p : Lists K J) : Prop :=
  ∀ I : Finset <| Fin K, ∀ hI : I.Nonempty,
    ∑ T ∈ freshDraws x d I |>.filter fun T => ¬ Separated x d d₀ I (I.max' hI) r p T,
        freshWeight x d I T ≤
      Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)

/-- A state is good when both tests pass at its ratio `r_P`. -/
def IsGood (x : ℝ) (d : Data K) (Y d₀ : ℝ) {J : ℕ} (P : ℕ × ℕ) (p : Lists K J) : Prop :=
  GoodFirst Y d₀ (rootRatio P) p ∧ GoodSecond x d d₀ (rootRatio P) p

/-! ### Operators -/

/-- `det(P, Q) = P₁ Q₂ - P₂ Q₁`. -/
def det (P Q : ℕ × ℕ) : ℤ := P.1 * Q.2 - P.2 * Q.1

open scoped Classical in
/-- The row operation `𝒯` of PD §3.2. From the source `(P, p)` to the target `(Q, p')`: the
pads are copied, each new last label differs from every source label, the pad product
`D` lies in `[d₀, 2d₀)` and divides `det(P, Q)`, and the multiplier is
`∏ V_i^{-1}` (the new labels) times
`(d₀/D) η(b/Y) η(a/Y) ψ(t/Y) {[t = b - a] - ∫_𝔐 e(θ(t - b + a)) dθ}` times the damping
`q^{(ω(P₁) - KM)/2 + (ω(Q₁) - KM)/2}`, with `t = det(P, Q) / D`, `b` and `a` the
products of the source's and target's last slots. -/
def rowOp (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ) :
    Matrix (State x d Y d₀) (State x d Y d₀) ℂ := fun s s' =>
  if (∀ i (h : Fin <| padCount x), s'.1.2 i h.castSucc = s.1.2 i h.castSucc) ∧
      (∀ i i' h', s'.1.2 i (Fin.last _) ≠ s.1.2 i' h') ∧
      d₀ ≤ (padProd s.1.2 : ℝ) ∧ (padProd s.1.2 : ℝ) < 2 * d₀ ∧
      (padProd s.1.2 : ℤ) ∣ det s.1.1 s'.1.1 then
    (((d.bandMass x)⁻¹ * (d₀ / padProd s.1.2) * dyadicBump (lastProd s.1.2 / Y) *
        dyadicBump (lastProd s'.1.2 / Y) * plateau ((det s.1.1 s'.1.1 / padProd s.1.2 : ℤ) / Y) *
        q ^ (((bandCount x d s.1.1.1 : ℝ) - K * (padCount x + 1)) / 2 +
          ((bandCount x d s'.1.1.1 : ℝ) - K * (padCount x + 1)) / 2) : ℝ) : ℂ) *
      ((if det s.1.1 s'.1.1 / padProd s.1.2 = (lastProd s.1.2 : ℤ) - lastProd s'.1.2 then 1
          else 0) -
        arcIntegral A₀ x Y
          (det s.1.1 s'.1.1 / padProd s.1.2 - lastProd s.1.2 + lastProd s'.1.2))
  else 0

open scoped Classical in
/-- The slot symmetrization `𝒮`: the average over the orders of the lists. -/
def symOp (x : ℝ) (d : Data K) (Y d₀ : ℝ) : Matrix (State x d Y d₀) (State x d Y d₀) ℂ :=
  fun s s' =>
    if s.1.1 = s'.1.1 ∧
        ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i then
      (((padCount x + 1).factorial ^ K : ℕ) : ℂ)⁻¹
    else 0

open scoped Classical in
/-- The projection `𝒢` onto good states. -/
def goodOp (x : ℝ) (d : Data K) (Y d₀ : ℝ) : Matrix (State x d Y d₀) (State x d Y d₀) ℂ :=
  Matrix.diagonal fun s => if IsGood x d Y d₀ s.1.1 s.1.2 then 1 else 0

/-- The restricted, symmetrized operator `𝒜 = 𝒢 𝒮 𝒯 𝒮 𝒢`. -/
def edgeOp (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ) :
    Matrix (State x d Y d₀) (State x d Y d₀) ℂ :=
  goodOp x d Y d₀ * symOp x d Y d₀ * rowOp q A₀ x d Y d₀ * symOp x d Y d₀ * goodOp x d Y d₀

/-! ### Pairings and the moment -/

/-- The state measure `∏_i V_i^{-M}`. -/
def stateMass (x : ℝ) (d : Data K) : ℝ := (d.bandMass x)⁻¹ ^ (padCount x + 1)

/-- The inner product `⟨u, v⟩ = ∏_i V_i^{-M} ∑_s ū(s) v(s)`. -/
def stateInner {x : ℝ} {d : Data K} {Y d₀ : ℝ} (u v : State x d Y d₀ → ℂ) : ℂ :=
  (stateMass x d : ℂ) * ∑ s, star (u s) * v s

/-- The endpoint vector `f(P, p) = ᾱ_m β_{P₂}`, `m = P₁ / (list product)`. It vanishes
unless `m` is rough, so the band part of `P₁` is exactly the list product. -/
def endVec (x : ℝ) (d : Data K) (Y d₀ : ℝ) (s : State x d Y d₀) : ℂ :=
  star (d.α <| s.1.1.1 / listProd s.1.2) * d.β s.1.1.2

section
variable (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ)

/-- `⟨f, 𝒯 f⟩`. -/
def rowPairing : ℂ :=
  stateInner (endVec x d Y d₀) (rowOp q A₀ x d Y d₀ *ᵥ endVec x d Y d₀)

/-- `⟨f, 𝒜 f⟩`. -/
def pairing : ℂ :=
  stateInner (endVec x d Y d₀) (edgeOp q A₀ x d Y d₀ *ᵥ endVec x d Y d₀)

end

open scoped Classical in
/-- The determinant moment `∑_P ⟨u_P, (𝒜𝒜^*)^R u_P⟩`, where `u_P` is one on every state at
the position `P`. -/
def detMoment (q A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ) : ℂ :=
  (stateMass x d : ℂ) * ∑ s, ∑ s',
    if s.1.1 = s'.1.1 then
      ((edgeOp q A₀ x d Y d₀ * (edgeOp q A₀ x d Y d₀)ᴴ) ^ momentPower x) s s'
    else 0

end

/-!
# Uniform band facts

The facts B1–B5 of `blueprint/one_sided_type_ii.md` §2, uniform over band exponents in a
fixed window. A band is `band x a = {p prime : exp(L^a) ≤ p ≤ exp(2 L^a)}` with `L = log x`.

* B1. Bands whose exponents differ by a fixed gap are eventually disjoint and ordered.
* B2. Band primes lie in `[exp(L^a), exp(2 L^a)]`. For exponents below `0.2` they are below
  the roughness level `W = exp(L^{0.24})`, so they divide no rough integer. For exponents
  above a fixed positive bound they exceed every fixed power of `L`.
* B3. The harmonic mass of a band is eventually in `[1/2, 1]` (Mertens).
* B4. `∑_{p ∈ band} 1/p² ≤ 2 exp(-L^a)` and `|band| ≤ exp(2 L^a)`.
* B5. A product of one prime from each band lies in
  `[exp(∑ L^{a_i}), exp(2 ∑ L^{a_i})]`.
-/

/-! ### Band membership and growth -/

section
open Filter Finset

/-- A band prime lies in `[exp(L^a), exp(2 L^a)]`. -/
theorem mem_band_bounds {x a : ℝ} {p : ℕ} (hp : p ∈ band x a) :
    Real.exp (Real.log x ^ a) ≤ p ∧ (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) := by
  unfold band at hp
  rw [mem_filter, mem_Icc] at hp
  exact ⟨Nat.ceil_le.1 hp.1.1, Nat.le_floor_iff (by positivity) |>.1 hp.1.2⟩

/-- Exponents at least `g` apart give `2 L^a < L^{a'}`, eventually. -/
theorem eventually_two_mul_rpow_lt {g : ℝ} (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ a a' : ℝ, a + g ≤ a' → 2 * Real.log x ^ a < Real.log x ^ a' := by
  have hLg := tendsto_rpow_atTop hg |>.comp Real.tendsto_log_atTop
  filter_upwards [hLg.eventually_gt_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL a a' h
  have hx' : 2 < Real.log x ^ g := hx
  have hLa : 0 < Real.log x ^ a := by positivity
  -- `L^{a'} ≥ L^a L^g > 2 L^a`
  calc 2 * Real.log x ^ a < Real.log x ^ a * Real.log x ^ g := by nlinarith
    _ = Real.log x ^ (a + g) := Real.rpow_add (by linarith) a g |>.symm
    _ ≤ Real.log x ^ a' := Real.rpow_le_rpow_of_exponent_le hL h

/-! ### B1: disjoint and ordered -/

/-- Bands at least `g` apart are eventually disjoint. -/
theorem eventually_band_disjoint {g : ℝ} (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ a a' : ℝ, a + g ≤ a' → Disjoint (band x a) (band x a') := by
  filter_upwards [eventually_two_mul_rpow_lt hg] with x hx a a' h
  refine disjoint_left.2 fun p hp hp' => ?_
  have := Real.exp_lt_exp.2 <| hx a a' h
  linarith [(mem_band_bounds hp).2, (mem_band_bounds hp').1]

/-! ### B2: size of band primes -/

section
variable {x a : ℝ} {p : ℕ} (hp : p ∈ band x a)
include hp

/-- A band prime is at least `exp(L^a)`. -/
theorem exp_le_of_mem_band :
    Real.exp (Real.log x ^ a) ≤ p :=
  mem_band_bounds hp |>.1

/-- A band prime is at most `exp(2 L^a)`. -/
theorem le_exp_of_mem_band :
    (p : ℝ) ≤ Real.exp (2 * Real.log x ^ a) :=
  mem_band_bounds hp |>.2

end

section
variable {ahi : ℝ} (hahi : ahi < 1 / 5)
include hahi

/-- For exponents at most `ahi < 0.2`, band primes are eventually below `W = exp(L^{0.24})`. -/
theorem eventually_lt_roughLevel :
    ∀ᶠ x : ℝ in atTop, ∀ a ≤ ahi, ∀ p ∈ band x a, (p : ℝ) < roughLevel x := by
  filter_upwards [eventually_two_mul_rpow_lt (show 0 < 0.24 - ahi by linarith)]
    with x hx a ha p hp
  have := Real.exp_lt_exp.2 <| hx a 0.24 <| by linarith
  unfold roughLevel
  linarith [le_exp_of_mem_band hp]

/-- For exponents at most `ahi < 0.2`, band primes eventually divide no nonzero rough
integer. -/
theorem eventually_not_dvd_of_isRough :
    ∀ᶠ x : ℝ in atTop, ∀ a ≤ ahi, ∀ p ∈ band x a, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ p ∣ m := by
  filter_upwards [eventually_lt_roughLevel hahi] with x hx a ha p hp m hm hrough hdvd
  linarith [hx a ha p hp, hrough p (Nat.mem_primeFactors.2 ⟨TypeII.band_prime hp, hdvd, hm⟩)]

end

/-- For exponents at least `alo > 0`, band primes eventually exceed `L^A` for any fixed
`A`. -/
theorem eventually_rpow_lt_of_mem_band {alo : ℝ} (halo : 0 < alo) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ a, alo ≤ a → ∀ p ∈ band x a, Real.log x ^ A < p := by
  have hexp := tendsto_exp_div_rpow_atTop (A / alo) |>.comp
    <| tendsto_rpow_atTop halo |>.comp Real.tendsto_log_atTop
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL a ha p hp
  have hx' : 1 < Real.exp (Real.log x ^ alo) / (Real.log x ^ alo) ^ (A / alo) := hx
  -- `(L^{alo})^{A/alo} = L^A`
  rw [← Real.rpow_mul <| by linarith, mul_div_cancel₀ _ halo.ne'] at hx'
  rw [one_lt_div <| by positivity] at hx'
  have hle : Real.exp (Real.log x ^ alo) ≤ Real.exp (Real.log x ^ a) :=
    Real.exp_le_exp.2 <| Real.rpow_le_rpow_of_exponent_le hL ha
  linarith [exp_le_of_mem_band hp]

/-! ### B3: harmonic mass -/

/-- For exponents at least `alo ≥ 1/10`, the harmonic mass of a band is eventually in
`[1/2, 1]`. -/
theorem eventually_harmonicMass_band {alo : ℝ} (halo : 1 / 10 ≤ alo) :
    ∀ᶠ x : ℝ in atTop, ∀ a, alo ≤ a →
      1 / 2 ≤ harmonicMass (band x a) ∧ harmonicMass (band x a) ≤ 1 := by
  obtain ⟨L₀, hL₀⟩ := TypeII.harmonicMass_band_ge
  obtain ⟨E, hE0, hE⟩ := mertens_second
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10) |>.comp Real.tendsto_log_atTop).eventually_ge_atTop (5 + 4 * E),
    Real.tendsto_log_atTop.eventually_ge_atTop (max L₀ 1)] with x hx hL a ha
  refine ⟨hL₀ x a (le_of_max_le_left hL) <| halo.trans ha, ?_⟩
  set u := Real.log x ^ a with hu
  have hu5 :=
    (show 5 + 4 * E ≤ Real.log x ^ᵣ (1 / 10) from hx).trans
      <| Real.rpow_le_rpow_of_exponent_le (le_of_max_le_right hL) <| halo.trans ha
  -- the band lies in `(exp(u - 1), exp(2u)]`
  have hsub : band x a ⊆ primesIoc (Real.exp <| u - 1) (Real.exp <| 2 * u) := by
    intro p hp
    have := Real.exp_lt_exp.2 <| show u - 1 < u by linarith
    exact mem_primesIoc.2 ⟨TypeII.band_prime hp, by linarith [exp_le_of_mem_band hp],
      le_exp_of_mem_band hp⟩
  have hm := hE (Real.exp <| u - 1) (Real.exp <| 2 * u) (by linarith [Real.add_one_le_exp (u - 1)]) <| Real.exp_le_exp.2 <| by linarith
  rw [Real.log_exp, Real.log_exp, abs_le] at hm
  -- Mertens: `log (2u / (u - 1)) ≤ log 2 + 1 / (u - 1)`
  have hu1 : 0 < u - 1 := by linarith
  have hlog : Real.log (2 * u / (u - 1)) ≤ Real.log 2 + 1 / (u - 1) := by
    have hq : 0 < u / (u - 1) := div_pos (by linarith) hu1
    rw [mul_div_assoc, Real.log_mul two_ne_zero hq.ne']
    have h1 := Real.log_le_sub_one_of_pos hq
    have h2 : u / (u - 1) - 1 = 1 / (u - 1) := by field_simp; ring
    linarith
  have hEdiv : 1 / (u - 1) + E / (u - 1) ≤ 1 / 4 := by
    rw [← add_div, div_le_iff₀ hu1]
    linarith
  have hsum : harmonicMass (band x a) ≤
      ∑ p ∈ primesIoc (Real.exp <| u - 1) <| Real.exp <| 2 * u, (1 : ℝ) / p :=
    sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  linarith [hm.2, Real.log_two_lt_d9]

/-! ### B4: squares and cardinality -/

/-- `∑_{p ∈ band} 1/p² ≤ 2 exp(-L^a)`, for every `x` and `a`. -/
theorem sum_band_inv_sq_le (x a : ℝ) :
    ∑ p ∈ band x a, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * Real.exp (-Real.log x ^ a) := by
  set N := ⌈Real.exp (Real.log x ^ a)⌉₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 <| Real.exp_pos _).ne'
  -- the band lies in `(N - 1, M + 1)`
  have hsub : band x a ⊆ Ioo (N - 1) (⌊Real.exp (2 * Real.log x ^ a)⌋₊ + 1) := by
    intro p hp
    unfold band at hp
    rw [mem_filter, mem_Icc] at hp
    rw [mem_Ioo]
    omega
  calc _ ≤ 2 / (((N - 1 : ℕ) : ℝ) + 1) :=
      le_trans (by
        simp_rw [one_div]
        gcongr) <| sum_Ioo_inv_sq_le _ _
    _ ≤ 2 / Real.exp (Real.log x ^ a) := by
        rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by
          rw [Nat.cast_sub hN1, Nat.cast_one, sub_add_cancel]]
        bound
    _ = _ := by rw [Real.exp_neg, div_eq_mul_inv]

/-- A band has at most `exp(2 L^a)` primes. -/
theorem card_band_le (x a : ℝ) : (band x a |>.card : ℝ) ≤ Real.exp (2 * Real.log x ^ a) := by
  have hN1 : 1 ≤ ⌈Real.exp (Real.log x ^ a)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 <| Real.exp_pos _).ne'
  -- `|band| ≤ M + 1 - N ≤ M`
  have hcard : (band x a).card ≤ ⌊Real.exp (2 * Real.log x ^ a)⌋₊ := by
    unfold band
    refine card_filter_le _ _ |>.trans ?_
    rw [Nat.card_Icc]
    omega
  exact le_trans (by exact_mod_cast hcard)
    <| Nat.floor_le (Real.exp_pos _).le

/-! ### B5: label products -/

/-- A product of one prime from each band lies in `[exp(∑ L^{a_i}), exp(2 ∑ L^{a_i})]`. -/
theorem labelProduct_bounds {K : ℕ} {x : ℝ} {a : Fin K → ℝ} {p : Fin K → ℕ}
    (hp : ∀ i, p i ∈ band x (a i)) :
    Real.exp (∑ i, Real.log x ^ a i) ≤ ∏ i, (p i : ℝ) ∧
      ∏ i, (p i : ℝ) ≤ Real.exp (2 * ∑ i, Real.log x ^ a i) := by
  constructor
  · rw [Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => Real.exp_pos _ |>.le) fun i _ => exp_le_of_mem_band <| hp i
  · rw [mul_sum, Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => le_exp_of_mem_band <| hp i

end

/-!
# Good ratios

PD Lemma 3.2 (`blueprint/one_sided_type_ii.md` §5.3): for fixed lists, the ratios
`r ∈ [0, 1]` failing either good-state test have measure at most `exp(-L^{a₋}/4)`, uniformly
in the lists and the varying data.

* For a nonzero integer `N`, the set of `r ∈ [0, 1]` with `‖N r‖ ≤ δ` lies within `δ / |N|`
  of the `2|N| + 1` points `k / N`, so it has measure at most `6δ`.
* Test (i). There are at most `M^K` omission products `D` and at most `Y^{0.2}` integers `l`.
  For the integer `N = l D ≥ 1`, the bad set has measure at most `6 Y^{-0.7}`. The total is
  at most `6 M^K Y^{-0.5}`.
* Test (ii). Fix `I` with `i_* = max I`. For each fresh draw `T`, the ratios at which some
  pair of distinct trial integers `DZ ≠ D'Z'` violates the separation have measure at most
  `#pairs · 600 exp(-L^{a_{i_*}})`. The trial integers number at most
  `M^K exp(2K L^{a_{i_*} - g})`, by the gap (B6). Averaging over `T` (total probability one)
  and applying Markov's inequality at the threshold `exp(-L^{a_{i_*}}/4)` gives
  `600 M^{2K} exp(4K L^{a_{i_*} - g} - (3/4) L^{a_{i_*}})` for each of the `2^K` sets `I`.
* Uniformity. Both totals are at most `exp(-L^{a₋}/4)/2` once `L^g ≥ 32K` and
  `L^{a₋} ≥ 8(K + 2K L^{0.01} + 600)`, using `M ≤ exp(L^{0.01})`.
-/

/-! ### Small circle distances -/

/-! ### Test (i) -/

/-! ### Test (ii) -/

open Finset
variable {K : ℕ}

section
variable {x : ℝ} {d : Data K} (I : Finset <| Fin K) (hV : ∀ i, 0 < harmonicMass (band x <| d.a i))
include hV

/-- The fresh draws have total probability one when every band has positive mass. -/
theorem sum_freshWeight :
    ∑ T ∈ freshDraws x d I, freshWeight x d I T = 1 := by
  unfold freshDraws freshWeight
  simp_rw [prod_filter]
  have h := prod_univ_sum (fun i => if i ∈ I then {1} else band x <| d.a i)
    fun i (q : ℕ) => if i ∉ I then 1 / ((q : ℝ) * harmonicMass (band x <| d.a i)) else 1
  beta_reduce at h
  rw [← h]
  refine prod_eq_one fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [hi]
  · simp only [hi, ite_false, not_false_eq_true, ite_true]
    -- `∑_{q ∈ 𝒫_i} 1 / (q V_i) = V_i / V_i`
    rw [sum_congr rfl fun (q : ℕ) _ => div_div (1 : ℝ) (q : ℝ) _ |>.symm, ← sum_div]
    exact div_self (hV i).ne'

/-- A fresh draw has nonnegative probability. -/
theorem freshWeight_nonneg (T : Fin K → ℕ) :
    0 ≤ freshWeight x d I T :=
  prod_nonneg fun i _ => div_nonneg zero_le_one <| mul_nonneg (Nat.cast_nonneg _) (hV i).le

end

/-- With `i_* = max I`, the selections number at most `exp(2 L^{a_{i_*} - g})^K`: every
selected group lies at least `g` below `i_*`, by the gap (B6). -/
theorem card_selections_le {C CX alo ahi g x : ℝ} {d : Data K}
    (hd : Admissible C CX alo ahi g x d) (hL : 1 ≤ Real.log x) {I : Finset <| Fin K}
    (hI : I.Nonempty) :
    (selections x d I (I.max' hI) |>.card : ℝ) ≤
      Real.exp (2 * Real.log x ^ (d.a (I.max' hI) - g)) ^ K := by
  unfold selections
  rw [Fintype.card_piFinset, Nat.cast_prod]
  calc _
      ≤ ∏ _j : Fin K, Real.exp (2 * Real.log x ^ (d.a (I.max' hI) - g)) := by
        refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
        split_ifs with hj
        · -- `j < i_*`, so `a_j ≤ a_{i_*} - g`
          have hgap := hd.gap _ _ <| lt_of_le_of_ne (le_max' _ _ <| mem_of_mem_erase hj) <| ne_of_mem_erase hj
          exact card_band_le _ _ |>.trans <| Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hL <| by linarith) zero_le_two
        · rw [card_singleton, Nat.cast_one]
          exact Real.one_le_exp <| by positivity
    _ = _ := by
        simp

end Erdos408.OneSided
