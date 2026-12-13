module

public import Erdos408.OneSided.Moment.Chain

/-!
# Configurations: the path expansion over a root-independent index set

RR2 of `blueprint/one_sided_type_ii.md` §15, in the form used by the root replacement. The
fixed-line path expansion `rootMoment_eq_sum_lineFactor` sums over paths of states of
`freeRootModel` at the root `ϱ = (u, v, r)`, whose positions depend on `ϱ`. All of them lie
in the square `|z₁|, |z₂| ≤ rootBound U V`, which depends only on `U = d₀ Y H_m` and
`V = H_n`. A *configuration* is a path of `N + 1` states over this square
(`squareModel`). Then

`rootMoment(ϱ, ℓ) = ∑_ω c(ω) · A(ω, ϱ) · ∏_p λ_p(ω, ℓ_p)`  (`rootMoment_eq_sum_conf`),

where

* `confCoeff` is the root-independent coefficient `c(ω)`: the state mass, the endpoint
  condition `z₀ = z_N = e₁`, and the kernel `𝒮 𝒯 𝒮` at `q = 1` along the path;
* `confInd` is the archimedean indicator `A(ω, ϱ)`: every visit is a position at `ϱ`
  (the box) and passes both good-state tests at the transported ratio `τ(w_z)/τ(z)`;
* `confLineFactor` is the line factor `λ_p`, as `lineFactor`.

The primes of the lists along `ω` are `confActive ω`; at every other band prime the line
factor is the damping `∏_j (1 - η'_j [ℓ = [z_j]_p])`.

The line-free states at `ϱ` include into the square states (`toSquare`), onto the states at a
position at `ϱ`. Along the inclusion, the line-free edge operator is `g (𝒮 𝒯 𝒮) g`, with `g`
the visit indicator (`freeRootModel_edgeOp_eq`), so the weight of a path is `c(ω) A(ω, ϱ)`
up to the mass and endpoint condition (`pathWeight_eq_prod_confKernel`). The configurations
with a visit off the positions at `ϱ` have `A(ω, ϱ) = 0`.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset
variable {K : ℕ}

/-- The square `|z₁|, |z₂| ≤ rootBound U V`, which contains the positions at every root. -/
def rootSquare (U V : ℝ) : Finset (ℤ × ℤ) :=
  Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ Icc (-(rootBound U V : ℤ)) (rootBound U V)

section
variable (x : ℝ) (d : Data K) (Y d₀ : ℝ)

/-- The square model: the points of `rootSquare`, with every prime dividing. Its ratio is
never used. -/
def squareModel : PosModel where
  Pos := ↥(rootSquare (d₀ * Y * d.Hm) d.Hn)
  det z z' := z.1.1 * z'.1.2 - z.1.2 * z'.1.1
  FirstDvd _ _ := True
  ratio _ := 0

/-- The configurations: paths of `N + 1` states of the square model, `N = 2R`. -/
abbrev Conf :=
  Fin (2 * momentPower x + 1) → (squareModel d Y d₀).State x d

end

section
variable (A₀ x : ℝ) (d : Data K) (Y d₀ : ℝ)

/-- The root-free kernel `𝒮 𝒯 𝒮` of the square model at `q = 1`. -/
def confKernel :
    Matrix (squareModel d Y d₀ |>.State x d) (squareModel d Y d₀ |>.State x d) ℂ :=
  (squareModel d Y d₀).symOp x d * (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ *
    (squareModel d Y d₀).symOp x d

/-- The coefficient `c(ω)`: the state mass, the endpoint condition `z₀ = z_N = e₁`, and the
kernel `𝒮 𝒯 𝒮` along the path. It does not depend on the root. -/
def confCoeff (ω : Conf x d Y d₀) : ℂ :=
  (stateMass x d : ℂ) *
    (if (ω 0).1.1.1 = (1, 0) ∧ (ω <| Fin.last _).1.1.1 = (1, 0) then 1 else 0) *
    ∏ j : Fin (2 * momentPower x), confKernel A₀ x d Y d₀ (ω j.castSucc) (ω j.succ)

end

/-- The transported ratio `τ(w_z)/τ(z)` at the ratio `r`, the ratio of `rootModel`. -/
def rootRatioAt (r : ℝ) (z : ℤ × ℤ) : ℝ := tau r (complement z) / tau r z

open scoped Classical in
/-- The indicator of one visit at the root `ϱ = (u, v, r)`: the point is a position at `ϱ`
and the state passes both good-state tests at the transported ratio. -/
def visitInd (x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) (s : squareModel d Y d₀ |>.State x d) : ℝ :=
  if s.1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r ∧
      GoodFirst Y d₀ (rootRatioAt r s.1.1.1) s.1.2 ∧
      GoodSecond x d d₀ (rootRatioAt r s.1.1.1) s.1.2 then 1
  else 0

/-- The archimedean indicator `A(ω, ϱ)`: the product of the visit indicators. -/
def confInd (x : ℝ) (d : Data K) (Y d₀ : ℝ) (ω : Conf x d Y d₀) (u v r : ℝ) : ℝ :=
  ∏ j, visitInd x d Y d₀ u v r (ω j)

section
variable {x : ℝ} {d : Data K} {Y d₀ : ℝ}

section
variable (q : ℝ) (p : ℕ) (ω : Conf x d Y d₀)

/-- The lines `[z_j]_p` along a configuration, extended by `0` past the end. -/
def confLines (j : ℕ) : ℕ :=
  if h : j < 2 * momentPower x + 1 then lineOf p (ω ⟨j, h⟩).1.1.1 else 0

/-- The line factor `λ_p(ω, l)` of a configuration, as `lineFactor`:
`∏_{j active} [l = [z_j]_p] ∏_{j inactive} (1 - η'_j [l = [z_j]_p])`. -/
def confLineFactor (l : ℕ) : ℝ :=
  (∏ j ∈ activeSet p ω, if l = confLines p ω j then 1 else 0) *
    ∏ j ∈ range (2 * momentPower x + 1) |>.filter (· ∉ activeSet p ω),
      (1 - dampDefect q (2 * momentPower x) j * if l = confLines p ω j then 1 else 0)

end

variable (ω : Conf x d Y d₀)

/-- The primes in the lists along a configuration. -/
def confActive : Finset ℕ :=
  univ.biUnion fun j => univ.biUnion fun i => univ.image fun h => ω j |>.1.2 i h

/-- A configuration is live when its indicator is nonzero at some root of the box
`[U, 16U] × [V, 2V] × [0, 1]`. Only live configurations contribute to the root
replacement. -/
def ConfLive : Prop :=
  ∃ u v r : ℝ, d₀ * Y * d.Hm ≤ u ∧ u ≤ 16 * (d₀ * Y * d.Hm) ∧ d.Hn ≤ v ∧ v ≤ 2 * d.Hn ∧
    0 ≤ r ∧ r ≤ 1 ∧ confInd x d Y d₀ ω u v r ≠ 0

end

/-! ### Elementary bounds -/

section
variable (x : ℝ) (d : Data K)

/-- A visit indicator is `0` or `1`. -/
theorem visitInd_mem_Icc (Y d₀ u v r : ℝ)
    (s : squareModel d Y d₀ |>.State x d) :
    0 ≤ visitInd x d Y d₀ u v r s ∧ visitInd x d Y d₀ u v r s ≤ 1 := by
  unfold visitInd
  split_ifs <;> norm_num

/-- The archimedean indicator lies in `[0, 1]`. -/
theorem confInd_mem_Icc (Y d₀ : ℝ) (ω : Conf x d Y d₀) (u v r : ℝ) :
    0 ≤ confInd x d Y d₀ ω u v r ∧ confInd x d Y d₀ ω u v r ≤ 1 :=
  ⟨prod_nonneg fun j _ => visitInd_mem_Icc x d Y d₀ u v r (ω j) |>.1,
    prod_le_one₀ (fun j _ => visitInd_mem_Icc x d Y d₀ u v r (ω j) |>.1)
      fun j _ => visitInd_mem_Icc x d Y d₀ u v r (ω j) |>.2⟩

end

section
variable {q : ℝ} (hq : 0 < q) (hq₁ : q < 1)
include hq hq₁

/-- The damping defect lies in `[0, 1]` for `q ∈ (0, 1)`. -/
theorem dampDefect_mem_Icc (N j : ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  unfold dampDefect
  have h₁ := Real.sqrt_le_one.mpr hq₁.le
  have h₀ := Real.sqrt_nonneg q
  split_ifs <;> constructor <;> linarith

/-- The line factor lies in `[0, 1]` for `q ∈ (0, 1)`. -/
theorem confLineFactor_mem_Icc {x : ℝ} {d : Data K}
    {Y d₀ : ℝ} (p : ℕ) (ω : Conf x d Y d₀) (l : ℕ) :
    0 ≤ confLineFactor q p ω l ∧ confLineFactor q p ω l ≤ 1 := by
  have hind : ∀ j, (0 : ℝ) ≤ (if l = confLines p ω j then 1 else 0) ∧
      (if l = confLines p ω j then (1 : ℝ) else 0) ≤ 1 := fun j => by
    split_ifs <;> norm_num
  have hfac : ∀ j, 0 ≤ 1 - dampDefect q (2 * momentPower x) j *
        (if l = confLines p ω j then (1 : ℝ) else 0) ∧
      1 - dampDefect q (2 * momentPower x) j *
        (if l = confLines p ω j then (1 : ℝ) else 0) ≤ 1 := fun j => by
    obtain ⟨h₀, h₁⟩ := dampDefect_mem_Icc hq hq₁ (2 * momentPower x) j
    obtain ⟨i₀, i₁⟩ := hind j
    constructor <;> nlinarith
  unfold confLineFactor
  have hA := prod_le_one₀ (s := activeSet p ω) (fun j _ => hind j |>.1) fun j _ => hind j |>.2
  have hB := prod_le_one₀ (s := range (2 * momentPower x + 1) |>.filter (· ∉ activeSet p ω))
    (fun j _ => hfac j |>.1) fun j _ => hfac j |>.2
  have hB₀ := prod_nonneg (s := range (2 * momentPower x + 1) |>.filter (· ∉ activeSet p ω))
    fun j _ => hfac j |>.1
  refine ⟨mul_nonneg (prod_nonneg fun j _ => hind j |>.1) hB₀,
    mul_le_mul_of_nonneg_right hA hB₀ |>.trans <| by rw [one_mul]; exact hB⟩

end

/-! ### The line-free states among the square states -/

section Square
variable {d : Data K} {Y d₀ u v r x : ℝ}

/-- The positions at a root lie in the square. -/
theorem rootPositions_subset_rootSquare (U V u v r : ℝ) :
    rootPositions U V u v r ⊆ rootSquare U V :=
  filter_subset _ _

/-- The inclusion of the line-free states at a root into the square states: keep the position
and the lists. -/
def toSquare (s : freeRootModel d Y d₀ u v r |>.State x d) : squareModel d Y d₀ |>.State x d :=
  ⟨(⟨s.1.1.1, rootPositions_subset_rootSquare _ _ u v r s.1.1.2⟩, s.1.2), by
    classical
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_product.1 (mem_filter.1 s.2).1 |>.2⟩,
      fun _ _ => trivial⟩⟩

/-- The inclusion of the line-free states is injective. -/
theorem toSquare_injective :
    Function.Injective <| toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) := fun _ _ h =>
  Subtype.ext (Prod.ext (Subtype.ext (congrArg (·.1.1.1) h))
    (congrArg (·.1.2) h))

/-- The image of the line-free states is the square states at a position at the root. -/
theorem mem_range_toSquare_iff (t : squareModel d Y d₀ |>.State x d) :
    t ∈ Set.range (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x)) ↔ t.1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    exact s.1.1.2
  · intro ht
    exact ⟨⟨(⟨t.1.1.1, ht⟩, t.1.2), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,
      mem_product.1 (mem_filter.1 t.2).1 |>.2⟩, fun _ _ => trivial⟩⟩, rfl⟩

open scoped Classical in
/-- The indicator of the square states at a position at the root `ϱ = (u, v, r)`. -/
def rootPosInd (u v r : ℝ) (t : squareModel d Y d₀ |>.State x d) : ℂ :=
  if t.1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r then 1 else 0

/-- The indicator commutes with `𝒮` of the square model, which keeps the position. -/
theorem symOp_mul_rootPosInd :
    (squareModel d Y d₀).symOp x d * Matrix.diagonal (rootPosInd u v r) =
      Matrix.diagonal (rootPosInd u v r) * (squareModel d Y d₀).symOp x d := by
  classical
  ext t t'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : t.1.1 = t'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, t'.1.2 i = t.1.2 i ∘ σ i
  · rw [show rootPosInd u v r t' = rootPosInd u v r t by
        simp only [rootPosInd, h.1], mul_comm]
  · simp only [PosModel.symOp, h, ite_false, zero_mul, mul_zero]

/-- `𝒮` of the line-free model is the restriction of `𝒮` of the square model. -/
theorem symOp_toSquare (s s' : freeRootModel d Y d₀ u v r |>.State x d) :
    (freeRootModel d Y d₀ u v r).symOp x d s s' =
      (squareModel d Y d₀).symOp x d (toSquare s) (toSquare s') := by
  refine if_congr (and_congr ⟨fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ Iff.rfl) rfl rfl
  · have h' := Subtype.ext_iff.1 h
    exact h'
  · have h' := Subtype.ext_iff.1 h
    exact h'

/-- `𝒯` of the line-free model is the restriction of `𝒯` of the square model. -/
theorem rowOp_toSquare (A₀ : ℝ) (s s' : freeRootModel d Y d₀ u v r |>.State x d) :
    (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ s s' =
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ (toSquare s) (toSquare s') :=
  rfl

/-- `𝒢` of the line-free model is diagonal with the visit indicators of the included
states. -/
theorem goodOp_eq_diagonal_visitInd :
    (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ =
      Matrix.diagonal fun s => (visitInd x d Y d₀ u v r <| toSquare s : ℂ) := by
  classical
  refine congrArg Matrix.diagonal <| funext fun s => ?_
  have hmem : (toSquare s).1.1.1 ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r := s.1.1.2
  simp only [visitInd, hmem, true_and, apply_ite fun t : ℝ => (t : ℂ), Complex.ofReal_one,
    Complex.ofReal_zero]
  exact if_congr Iff.rfl rfl rfl

/-- `A⁰(s, s') = g(s) (𝒮 𝒯 𝒮)(s, s') g(s')` along the inclusion, where `g` is the visit
indicator and `𝒮 𝒯 𝒮` is the kernel of the square model. -/
theorem freeRootModel_edgeOp_eq (A₀ : ℝ) (s s' : freeRootModel d Y d₀ u v r |>.State x d) :
    (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ s s' =
      (visitInd x d Y d₀ u v r <| toSquare s : ℂ) *
        confKernel A₀ x d Y d₀ (toSquare s) (toSquare s') *
        (visitInd x d Y d₀ u v r <| toSquare s' : ℂ) := by
  classical
  have hι := toSquare_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x)
  have hv : ∀ s : freeRootModel d Y d₀ u v r |>.State x d, rootPosInd u v r (toSquare s) = 1 :=
    fun s => ite_eq_left s.1.1.2
  have hv₀ : ∀ t ∉ Set.range (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x)), rootPosInd u v r t = 0 := fun t ht =>
    ite_eq_right <| mt (mem_range_toSquare_iff t).2 ht
  -- step: restrict `𝒮 𝒯 𝒮`, with the indicator between the factors
  have h₂ := mul_apply_eq_restrict hι hv hv₀ (mul_apply_eq_restrict hι hv hv₀ symOp_toSquare <| rowOp_toSquare A₀) symOp_toSquare
  -- step: the indicators commute out past `𝒮`
  have hk : (squareModel d Y d₀).symOp x d * Matrix.diagonal (rootPosInd u v r) *
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ * Matrix.diagonal (rootPosInd u v r) *
      (squareModel d Y d₀).symOp x d =
      Matrix.diagonal (rootPosInd u v r) * confKernel A₀ x d Y d₀ *
        Matrix.diagonal (rootPosInd u v r) := by
    rw [confKernel, symOp_mul_rootPosInd]
    simp only [mul_assoc]
    rw [← symOp_mul_rootPosInd]
  have he : (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ =
      (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ *
        ((freeRootModel d Y d₀ u v r).symOp x d *
          (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ *
          (freeRootModel d Y d₀ u v r).symOp x d) *
        (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ := by
    simp only [PosModel.edgeOp, mul_assoc]
  rw [he, goodOp_eq_diagonal_visitInd, Matrix.mul_diagonal, Matrix.diagonal_mul, h₂, hk,
    Matrix.mul_diagonal, Matrix.diagonal_mul, hv, hv, one_mul, mul_one]

/-- A visit indicator other than `1` is `0`. -/
theorem visitInd_eq_zero_of_ne_one {t : squareModel d Y d₀ |>.State x d}
    (ht : visitInd x d Y d₀ u v r t ≠ 1) : visitInd x d Y d₀ u v r t = 0 := by
  unfold visitInd at ht ⊢
  split_ifs at ht ⊢ with h
  · exact ht rfl |>.elim
  · rfl

/-- The line-free weight of a path is the kernel `𝒮 𝒯 𝒮` along the included path, times the
visit indicators: every visit carries `g` once or twice, and `g² = g`. -/
theorem pathWeight_eq_prod_confKernel {A₀ : ℝ} {N : ℕ} (hN : 0 < N)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) :
    pathWeight A₀ x d Y d₀ u v r path =
      (∏ j : Fin N, confKernel A₀ x d Y d₀ (toSquare <| path j.castSucc)
        (toSquare <| path j.succ)) * ∏ j, (visitInd x d Y d₀ u v r <| toSquare <| path j : ℂ) := by
  simp only [pathWeight, freeRootModel_edgeOp_eq]
  by_cases h : ∀ j, visitInd x d Y d₀ u v r (toSquare <| path j) = 1
  · simp [h]
  -- step: a visit with `g = 0` kills both sides
  push Not at h
  obtain ⟨k, hk⟩ := h
  have hk₀ := visitInd_eq_zero_of_ne_one hk
  rw [prod_eq_zero (mem_univ k) <| by rw [hk₀, Complex.ofReal_zero], mul_zero]
  by_cases hl : k = Fin.last N
  · have hk0 : k ≠ 0 := by
      rw [hl]
      exact Fin.ext_iff.not.2 <| by simp; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk0
    exact prod_eq_zero (mem_univ j) <| by rw [hk₀, Complex.ofReal_zero, mul_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    exact prod_eq_zero (mem_univ j) <| by simp [*]

end Square

/-! ### The expansion over configurations -/

/-- **RR2 over configurations**: with disjoint bands, the root moment at any root and lines
is `∑_ω c(ω) A(ω, ϱ) ∏_p λ_p(ω, ℓ_p)`. The paths of `freeRootModel` at `ϱ` are the
configurations whose visits are all positions at `ϱ`; along them the edge operator is
`𝒢 (𝒮 𝒯 𝒮) 𝒢`, with `𝒮 𝒯 𝒮` independent of the root. -/
theorem rootMoment_eq_sum_conf {q A₀ x : ℝ} (hq : 0 < q) {d : Data K} {Y d₀ : ℝ}
    (hR : 0 < momentPower x)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j)) (u v r : ℝ)
    (ℓ : ℕ → ℕ) :
    rootMoment q A₀ x d Y d₀ u v r ℓ =
      ∑ ω : Conf x d Y d₀, confCoeff A₀ x d Y d₀ ω * (confInd x d Y d₀ ω u v r : ℂ) *
        ∏ p ∈ bandPrimes x d, (confLineFactor q p ω <| ℓ p : ℂ) := by
  have hι := toSquare_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x)
  rw [rootMoment_eq_sum_lineFactor hq hR hdisj ℓ, mul_sum]
  refine Fintype.sum_of_injective (toSquare ∘ ·)
    (fun _ _ h => funext fun j => hι <| congrFun h j) _ _ (fun ω hω => ?_) fun path => ?_
  · -- step: a configuration with a visit off the positions at the root has `A(ω, ϱ) = 0`
    obtain ⟨j, hj⟩ : ∃ j, ω j ∉ Set.range (toSquare (d := d) (Y := Y) (d₀ := d₀) (u := u)
        (v := v) (r := r) (x := x)) := by
      by_contra h
      push Not at h
      choose path hpath using h
      exact hω ⟨path, funext hpath⟩
    rw [confInd, prod_eq_zero (mem_univ j) <| ite_eq_right fun h => hj <| mem_range_toSquare_iff (ω j) |>.2 h.1, Complex.ofReal_zero, mul_zero, zero_mul]
  · -- step: along an included path, the weight splits into `c(ω)` and `A(ω, ϱ)`
    have hline : ∀ p, lineFactor q p path (ℓ p) = confLineFactor q p (toSquare ∘ path) (ℓ p) :=
      fun p => rfl
    have hends : (if ((toSquare ∘ path) 0).1.1.1 = (1, 0) ∧
        ((toSquare ∘ path) <| Fin.last _).1.1.1 = (1, 0) then (1 : ℂ) else 0) =
        if (path 0).1.1.1 = (1, 0) ∧ (path <| Fin.last _).1.1.1 = (1, 0) then 1 else 0 :=
      rfl
    rw [pathWeight_eq_prod_confKernel <| by omega, confCoeff, hends, confInd, Complex.ofReal_prod]
    simp only [hline, Function.comp_apply]
    ring

end

/-!
# The tube

PD `det:tube` ((3.30), §3.5), for the configurations of `Config.lean`. A configuration with
`c(ω) ≠ 0` starts at `e₁`, its consecutive determinants are below `10 H`, `H = d₀ Y`, since
the pad product `D ∈ [d₀, 2d₀)` divides `det(z, z')` and the plateau forces
`|det(z, z')/D| < 5Y`, and `d₀, Y` are below the product of the labels, since `D ≥ d₀` and the
bump `η(b/Y)` forces `b > Y`.

If moreover the configuration is live, all its visits are positions at one root `ϱ` of the
box. Then `g z_j ∈ Ω` and `det(g z, g z') = det(z, z')`, so consecutive slopes of `g z_j`
differ by at most `10 H / U²`, and `z_{j,2} = det(g e₁, g z_j)` is at most `2560 N H`
(`tube_of_live`). Since `τ(z_j) ∈ [1/16, 16]`, also `|z_{j,1}| ≤ 2560 N H + 16`.
-/

/-! ### Nonzero entries of the operators -/

open Finset
variable {K : ℕ}

/-- The dyadic bump vanishes at `y ≤ 1`. -/
theorem one_lt_of_dyadicBump_ne_zero {y : ℝ} (h : dyadicBump y ≠ 0) : 1 < y := by
  by_contra hy
  push Not at hy
  exact h <| by
    rw [dyadicBump, Real.smoothTransition.zero_of_nonpos <| by linarith,
      Real.smoothTransition.zero_of_nonpos <| by linarith, sub_zero]

/-- The plateau vanishes at `|t| ≥ 5`. -/
theorem abs_lt_of_plateau_ne_zero {t : ℝ} (h : plateau t ≠ 0) : |t| < 5 := by
  by_contra ht
  push Not at ht
  exact h <| Real.smoothTransition.zero_of_nonpos <| by linarith

/-- The product of all labels is the pad product times the last-slot product. -/
theorem listProd_eq_padProd_mul_lastProd {J : ℕ} (p : Lists K J) :
    listProd p = padProd p * lastProd p := by
  simp only [listProd, padProd, lastProd, ← prod_mul_distrib, Fin.prod_univ_castSucc]

/-- The product of all labels is invariant under reordering each group. -/
theorem listProd_comp_perm {J : ℕ} (p p' : Lists K J) (σ : Fin K → Equiv.Perm (Fin <| J + 1))
    (h : ∀ i, p' i = p i ∘ σ i) : listProd p' = listProd p := by
  refine prod_congr rfl fun i _ => ?_
  rw [h i]
  apply Equiv.prod_comp

/-- A nonzero entry of the slot symmetrization keeps the position and reorders the lists. -/
theorem PosModel.symOp_ne_zero_imp (M : PosModel) {x : ℝ} {d : Data K} {s s' : M.State x d}
    (h : M.symOp x d s s' ≠ 0) :
    s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i := by
  exact ite_ne_right_iff.1 h |>.1

/-- A nonzero entry of the row operation has pad product `D ≥ d₀`, determinant below
`10 d₀ Y` (as `D < 2 d₀` divides it and the plateau forces `|det / D| < 5 Y`), and last-slot
product above `Y` (by the bump). -/
theorem PosModel.rowOp_ne_zero_imp (M : PosModel) {q A₀ x : ℝ} {d : Data K} {Y d₀ : ℝ}
    (hY : 0 < Y) (hd₀ : 0 < d₀) {s s' : M.State x d} (h : M.rowOp q A₀ x d Y d₀ s s' ≠ 0) :
    d₀ ≤ (padProd s.1.2 : ℝ) ∧ |(M.det s.1.1 s'.1.1 : ℝ)| < 10 * d₀ * Y ∧
      Y < lastProd s.1.2 := by
  unfold PosModel.rowOp at h
  obtain ⟨⟨-, -, hD₀, hD₁, hdvd⟩, h⟩ := ite_ne_right_iff.1 h
  have hA := Complex.ofReal_ne_zero.1 <| left_ne_zero_of_mul h
  have hpl := right_ne_zero_of_mul <| left_ne_zero_of_mul hA
  -- step: the bump forces `b > Y`
  have hlast := one_lt_of_dyadicBump_ne_zero <| right_ne_zero_of_mul <| left_ne_zero_of_mul <| left_ne_zero_of_mul
    <| left_ne_zero_of_mul hA
  rw [one_lt_div hY] at hlast
  -- step: the plateau forces `|det / D| < 5 Y`
  have hk := abs_lt_of_plateau_ne_zero hpl
  rw [abs_div, abs_of_pos hY, div_lt_iff₀ hY] at hk
  set D := padProd s.1.2
  have hDpos := hd₀.trans_le hD₀
  obtain ⟨k, hkD⟩ := hdvd
  rw [show M.det s.1.1 s'.1.1 / (D : ℤ) = k by
    rw [hkD, Int.mul_ediv_cancel_left _ <| by exact_mod_cast hDpos.ne']] at hk
  refine ⟨hD₀, ?_, hlast⟩
  rw [hkD, Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hDpos]
  nlinarith

/-- A nonzero entry of `𝒮 𝒯 𝒮` passes through a nonzero entry of each factor. -/
theorem exists_of_confKernel_ne_zero {A₀ x : ℝ} {d : Data K} {Y d₀ : ℝ}
    {s s' : squareModel d Y d₀ |>.State x d} (h : confKernel A₀ x d Y d₀ s s' ≠ 0) :
    ∃ t t', (squareModel d Y d₀).symOp x d s t ≠ 0 ∧
      (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t' ≠ 0 ∧
      (squareModel d Y d₀).symOp x d t' s' ≠ 0 := by
  unfold confKernel at h
  rw [Matrix.mul_apply] at h
  obtain ⟨t', -, ht'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨hST, hS'⟩ := mul_ne_zero_iff.1 ht'
  rw [Matrix.mul_apply] at hST
  obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hST
  obtain ⟨hS, hT⟩ := mul_ne_zero_iff.1 ht
  exact ⟨t, t', hS, hT, hS'⟩

/-! ### Slopes in the box -/

/-- Points `P_j = (A_j, B_j)`, `j ≤ N`, with `A_j ∈ [U, 16U]` and consecutive determinants at
most `10 H` have `|det(P₀, P_j)| ≤ 2560 N H`: consecutive slopes differ by at most
`10 H / U²`, and `det(P₀, P_j) = A₀ A_j (B_j / A_j - B₀ / A₀)`. -/
theorem abs_det_le_of_consecutive {N : ℕ} {U H : ℝ} (hU : 0 < U) (hH : 0 ≤ H)
    (A B : Fin (N + 1) → ℝ) (hA : ∀ j, U ≤ A j ∧ A j ≤ 16 * U)
    (hdet : ∀ j : Fin N, |A j.castSucc * B j.succ - B j.castSucc * A j.succ| ≤ 10 * H)
    (j : Fin <| N + 1) : |A 0 * B j - B 0 * A j| ≤ 2560 * N * H := by
  have hApos := fun j => hU.trans_le (hA j).1
  -- step: the slopes move by at most `10 H / U²` per edge
  have hslope : ∀ n (hn : n < N + 1),
      |B ⟨n, hn⟩ / A ⟨n, hn⟩ - B 0 / A 0| ≤ n * (10 * H / U ^ 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have ha := hApos ⟨n, by omega⟩
      have hb := hApos ⟨n + 1, hn⟩
      have hstep : |B ⟨n + 1, hn⟩ / A ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ / A ⟨n, by omega⟩| ≤
          10 * H / U ^ 2 := by
        have hd : |A ⟨n, by omega⟩ * B ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ * A ⟨n + 1, hn⟩| ≤
            10 * H := hdet ⟨n, by omega⟩
        have hUU : U ^ 2 ≤ A ⟨n + 1, hn⟩ * A ⟨n, by omega⟩ := by
          rw [sq]
          exact mul_le_mul (hA _).1 (hA _).1 hU.le hb.le
        rw [div_sub_div _ _ hb.ne' ha.ne', abs_div, abs_of_pos <| mul_pos hb ha,
          div_le_div_iff₀ (mul_pos hb ha) <| by positivity]
        calc _
            ≤ 10 * H * U ^ 2 := by
              gcongr
              calc _
                  = |A ⟨n, by omega⟩ * B ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ * A ⟨n + 1, hn⟩| := by
                    congr 1
                    ring
                _ ≤ _ := hd
          _ ≤ _ := by gcongr
      calc _
          ≤ |B ⟨n + 1, hn⟩ / A ⟨n + 1, hn⟩ - B ⟨n, by omega⟩ / A ⟨n, by omega⟩| +
            |B ⟨n, by omega⟩ / A ⟨n, by omega⟩ - B 0 / A 0| := abs_sub_le _ _ _
        _ ≤ 10 * H / U ^ 2 + n * (10 * H / U ^ 2) := add_le_add hstep <| ih <| by omega
        _ = _ := by push_cast; ring
  -- step: `det(P₀, P_j) = A₀ A_j (s_j - s₀)`
  have hj : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
  have h0 := hApos 0
  have hjpos := hApos j
  rw [show A 0 * B j - B 0 * A j = A 0 * A j * (B j / A j - B 0 / A 0) by
    field_simp, abs_mul, abs_of_pos <| mul_pos h0 hjpos]
  have hs := hslope j j.isLt
  calc _ ≤ 16 * U * (16 * U) * (j * (10 * H / U ^ 2)) :=
        mul_le_mul (mul_le_mul (hA 0).2 (hA j).2 hjpos.le <| by linarith) hs (abs_nonneg _)
          <| by positivity
    _ = 2560 * j * H := by field_simp; ring
    _ ≤ _ := by gcongr

variable {A₀ x : ℝ} {d : Data K} {Y d₀ : ℝ} (hY : 0 < Y) (hd₀ : 0 < d₀) (hHm : 0 < d.Hm)
  (hR : 0 < momentPower x) {ω : Conf x d Y d₀} (hc : confCoeff A₀ x d Y d₀ ω ≠ 0)
include hY hd₀ hR hc

/-- `c(ω) ≠ 0` forces the start `z₀ = e₁`, consecutive determinants below `10 d₀ Y`, and
`d₀ ≤ ∏ labels`, `Y < ∏ labels` for the labels of the first state. -/
theorem confCoeff_ne_zero_imp :
    (ω 0).1.1.1 = (1, 0) ∧
      (∀ j : Fin <| 2 * momentPower x,
        |(((ω j.castSucc).1.1.1.1 * (ω j.succ).1.1.1.2 -
            (ω j.castSucc).1.1.1.2 * (ω j.succ).1.1.1.1 : ℤ) : ℝ)| < 10 * d₀ * Y) ∧
      d₀ ≤ listProd (ω 0).1.2 ∧ Y < listProd (ω 0).1.2 := by
  unfold confCoeff at hc
  obtain ⟨hc', hker⟩ := mul_ne_zero_iff.1 hc
  have hend := ite_ne_right_iff.1 (right_ne_zero_of_mul hc') |>.1
  rw [prod_ne_zero_iff] at hker
  -- step: each edge passes through a nonzero entry of `𝒯`
  have hedge : ∀ j : Fin <| 2 * momentPower x, ∃ t t' : (squareModel d Y d₀).State x d,
      (ω j.castSucc).1.1 = t.1.1 ∧ listProd t.1.2 = listProd (ω j.castSucc).1.2 ∧
      t'.1.1 = (ω j.succ).1.1 ∧ (squareModel d Y d₀).rowOp 1 A₀ x d Y d₀ t t' ≠ 0 := by
    intro j
    obtain ⟨t, t', hS, hT, hS'⟩ := exists_of_confKernel_ne_zero <| hker j <| mem_univ _
    obtain ⟨hpos, σ, hσ⟩ := squareModel d Y d₀ |>.symOp_ne_zero_imp hS
    exact ⟨t, t', hpos, listProd_comp_perm _ _ σ hσ,
      squareModel d Y d₀ |>.symOp_ne_zero_imp hS' |>.1, hT⟩
  refine ⟨hend.1, fun j => ?_, ?_⟩
  · obtain ⟨t, t', hpos, -, hpos', hT⟩ := hedge j
    have h := squareModel d Y d₀ |>.rowOp_ne_zero_imp hY hd₀ hT |>.2.1
    rw [← hpos, hpos'] at h
    exact_mod_cast h
  · -- step: the first edge bounds `d₀` and `Y` by the labels of the first state
    obtain ⟨t, t', -, hprod, -, hT⟩ := hedge ⟨0, by omega⟩
    obtain ⟨hD, -, hb⟩ := squareModel d Y d₀ |>.rowOp_ne_zero_imp hY hd₀ hT
    have hlp := listProd_eq_padProd_mul_lastProd t.1.2
    have hcast : (Fin.castSucc ⟨0, by omega⟩ : Fin (2 * momentPower x + 1)) = 0 := rfl
    rw [hcast] at hprod
    rw [← hprod, hlp, Nat.cast_mul]
    have hD₁ : (1 : ℝ) ≤ padProd t.1.2 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 <| by
        rintro h0; rw [h0, Nat.cast_zero] at hD; linarith
    have hb₁ : (1 : ℝ) ≤ lastProd t.1.2 := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 <| by
        rintro h0; rw [h0, Nat.cast_zero] at hb; linarith
    constructor <;> nlinarith

include hHm in
/-- **The tube** (`det:tube`): a live configuration with `c(ω) ≠ 0` has
`|z_{j,2}| ≤ 2560 N H` and `|z_{j,1}| ≤ 2560 N H + 16` at every visit, `H = d₀ Y`. -/
theorem tube_of_live (hω : ConfLive ω) (j : Fin <| 2 * momentPower x + 1) :
    |(ω j |>.1.1.1.2 : ℝ)| ≤ 2560 * (2 * momentPower x) * (d₀ * Y) ∧
      |(ω j |>.1.1.1.1 : ℝ)| ≤ 2560 * (2 * momentPower x) * (d₀ * Y) + 16 := by
  classical
  obtain ⟨hz₀, hdet, -⟩ := confCoeff_ne_zero_imp hY hd₀ hR hc
  obtain ⟨u, v, r, hu₁, hu₂, -, -, hr₀, hr₁, hind⟩ := hω
  have hU : 0 < d₀ * Y * d.Hm := by positivity
  have hu := hU.trans_le hu₁
  -- step: every visit is a position at the root `(u, v, r)`
  have hvis : ∀ i, d₀ * Y * d.Hm ≤ u * tau r (ω i).1.1.1 ∧
      u * tau r (ω i).1.1.1 ≤ 16 * (d₀ * Y * d.Hm) := by
    intro i
    have hi := prod_ne_zero_iff.1 hind i <| mem_univ _
    unfold visitInd at hi
    obtain ⟨-, h₁, h₂, -⟩ := mem_filter.1 (ite_ne_right_iff.1 hi).1.1 |>.2
    exact ⟨h₁, h₂⟩
  -- step: `g z ∈ Ω` and `det(g z, g z') = det(z, z')`
  set A : Fin (2 * momentPower x + 1) → ℝ := fun i => u * tau r (ω i).1.1.1
  set B : Fin (2 * momentPower x + 1) → ℝ :=
    fun i => v * tau r (ω i).1.1.1 + (ω i |>.1.1.1.2 : ℝ) / u
  have hid : ∀ i k, A i * B k - B i * A k =
      (ω i |>.1.1.1.1 : ℝ) * (ω k).1.1.1.2 - (ω i |>.1.1.1.2 : ℝ) * (ω k).1.1.1.1 := by
    intro i k
    simp only [A, B, tau]
    field_simp
    ring
  have h₂ := abs_det_le_of_consecutive hU (by positivity : 0 ≤ d₀ * Y) A B
    (fun i => ⟨hvis i |>.1, by linarith [(hvis i).2]⟩) (fun i => by
      rw [hid]
      have := hdet i
      push_cast at this
      linarith) j
  rw [hid, hz₀] at h₂
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sub_zero] at h₂
  have h₂' : |(ω j |>.1.1.1.2 : ℝ)| ≤ 2560 * (2 * momentPower x) * (d₀ * Y) := by
    push_cast at h₂
    linarith
  refine ⟨h₂', ?_⟩
  -- step: `τ(z_j) ∈ (0, 16]`, and `z_{j,1} = τ(z_j) - r z_{j,2}`
  have hτ₀ := pos_of_mul_pos_right (hU.trans_le (hvis j).1) hu.le
  have hτ₁ : tau r (ω j).1.1.1 ≤ 16 := by
    by_contra h
    push Not at h
    have := hvis j |>.2
    nlinarith
  have hrz : |r * (ω j |>.1.1.1.2 : ℝ)| ≤ |(ω j |>.1.1.1.2 : ℝ)| := by
    rw [abs_mul, abs_of_nonneg hr₀]
    exact mul_le_of_le_one_left (abs_nonneg _) hr₁
  rw [show (ω j |>.1.1.1.1 : ℝ) = tau r (ω j).1.1.1 - r * (ω j).1.1.1.2 by
    simp only [tau]
    ring]
  calc |tau r (ω j).1.1.1 - r * (ω j |>.1.1.1.2 : ℝ)|
      ≤ |tau r (ω j).1.1.1| + |r * (ω j |>.1.1.1.2 : ℝ)| := abs_sub _ _
    _ ≤ 16 + 2560 * (2 * momentPower x) * (d₀ * Y) := by
        rw [abs_of_pos hτ₀]
        linarith
    _ = 2560 * (2 * momentPower x) * (d₀ * Y) + 16 := by ring

end Erdos408.OneSided
