/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.GMC.CircleAverage
public import DOZZ.GMC.FiniteChaosSmoothKahane
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Semicontinuity.Lindelof

@[expose] public noncomputable section

namespace DOZZ.Proofs

/-! Algebra behind the weighted local-moment threshold and annular summability exponent. -/

/-- The weighted radial scaling exponent factors into the positive charge factor and the
insertion-slack factor. -/
theorem weightedGmcMomentExponent_factorization (γ α p : ℝ) :
    γ * (Q γ - α) * p - γ ^ 2 * p ^ 2 / 2 =
      (γ * p / 2) * (2 * (Q γ - α) - γ * p) := by
  ring

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter Topology
open scoped BigOperators

/-! Algebraic bounds for the derivatives of finite affine soft maxima. -/

/-- Weighted first and second moments control the weighted variance. -/
theorem weighted_variance_bounds
    {ι : Type*} [Fintype ι] (a w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (B : ℝ) (_hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    |(∑ i, a i * w i) / (∑ i, w i)| ≤ B ∧
      0 ≤ ((∑ i, a i ^ 2 * w i) * (∑ i, w i) - (∑ i, a i * w i) ^ 2) /
        (∑ i, w i) ^ 2 ∧
      ((∑ i, a i ^ 2 * w i) * (∑ i, w i) - (∑ i, a i * w i) ^ 2) /
        (∑ i, w i) ^ 2 ≤ B ^ 2 := by
  classical
  have hsecond : (∑ i, a i ^ 2 * w i) ≤ B ^ 2 * ∑ i, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (hw i)
    have h := abs_le.mp (ha i)
    nlinarith
  refine ⟨?_, div_nonneg (sub_nonneg.mpr (by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _ => mul_nonneg (sq_nonneg _) (hw i)) (fun i _ => hw i)
    intro i hi
    nlinarith only [sq_nonneg (a i * w i)])) (sq_nonneg _), ?_⟩
  · rw [abs_div, abs_of_pos hW]
    apply (div_le_iff₀ hW).mpr
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (ha i) (hw i))
    apply Finset.sum_congr rfl
    intro i hi
    rw [abs_mul, abs_of_nonneg (hw i)]
  · apply (div_le_iff₀ (sq_pos_of_pos hW)).mpr
    nlinarith

/-! Smooth convex approximation of finite maxima of affine functions. -/

/-- The exponential sum of a finite family of affine functions. -/
def affineSoftMaxSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := ∑ i, Real.exp (β * (a i * x + b i))

/-- The first weighted affine-slope sum. -/
def affineSoftMaxSlopeSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := ∑ i, a i * Real.exp (β * (a i * x + b i))

/-- The second weighted affine-slope sum. -/
def affineSoftMaxSlopeSquareSum {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := ∑ i, a i ^ 2 * Real.exp (β * (a i * x + b i))

/-- A smooth maximum of finitely many affine functions. -/
def affineSoftMax {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := Real.log (affineSoftMaxSum a b β x) / β

/-- The derivative of the smooth affine maximum is the weighted mean slope. -/
def affineSoftMaxDeriv {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := affineSoftMaxSlopeSum a b β x / affineSoftMaxSum a b β x

/-- The second derivative is the weighted variance of the affine slopes. -/
def affineSoftMaxSecondDeriv {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) : ℝ := β *
      ((affineSoftMaxSlopeSquareSum a b β x) * affineSoftMaxSum a b β x -
        (affineSoftMaxSlopeSum a b β x) ^ 2) / (affineSoftMaxSum a b β x) ^ 2

theorem affineSoftMaxSum_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (β x : ℝ) : 0 < affineSoftMaxSum a b β x := by
  classical
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem affineSoftMaxSum_hasDerivAt {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (β x : ℝ) :
    HasDerivAt (affineSoftMaxSum a b β) (β * affineSoftMaxSlopeSum a b β x) x := by
  classical
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((((hasDerivAt_id x).const_mul (a i)).add_const (b i)).const_mul β).exp) using 1
  · funext y
    rfl
  · dsimp [affineSoftMaxSlopeSum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem affineSoftMax_hasDerivAt {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (β x : ℝ) (hβ : β ≠ 0) :
    HasDerivAt (affineSoftMax a b β) (affineSoftMaxDeriv a b β x) x := by
  convert ((affineSoftMaxSum_hasDerivAt a b β x).log (affineSoftMaxSum_pos a b β x).ne').div_const β using 1
  · funext y
    rfl
  · dsimp [affineSoftMaxDeriv]
    field_simp

theorem affineSoftMaxDeriv_hasDerivAt {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (β x : ℝ) :
    HasDerivAt (affineSoftMaxDeriv a b β) (affineSoftMaxSecondDeriv a b β x) x := by
  have affineSoftMaxSlopeSum_hasDerivAt :
      HasDerivAt (affineSoftMaxSlopeSum a b β)
        (β * affineSoftMaxSlopeSquareSum a b β x) x := by
    classical
    convert HasDerivAt.fun_sum (fun i _ =>
      (((((hasDerivAt_id x).const_mul (a i)).add_const (b i)).const_mul β).exp).const_mul (a i)) using 1
    · funext y
      rfl
    · dsimp [affineSoftMaxSlopeSquareSum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  convert (affineSoftMaxSlopeSum_hasDerivAt).div (affineSoftMaxSum_hasDerivAt a b β x) (affineSoftMaxSum_pos a b β x).ne' using 1
  · funext y
    rfl
  · dsimp [affineSoftMaxSecondDeriv]
    ring

/-- Smooth affine maxima have globally bounded derivatives and nonnegative second derivative. -/
theorem affineSoftMax_derivative_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ B₁ B₂ : ℝ, (∀ x, ‖affineSoftMaxDeriv a b β x‖ ≤ B₁) ∧
      (∀ x, ‖affineSoftMaxSecondDeriv a b β x‖ ≤ B₂) ∧
        ∀ x, 0 ≤ affineSoftMaxSecondDeriv a b β x := by
  classical
  let B := 1 + ∑ i, |a i|
  have ha (i : ι) : |a i| ≤ B := by
    have h := Finset.single_le_sum (f := fun i => |a i|)
      (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    linarith
  have hb (x : ℝ) := weighted_variance_bounds a
    (fun i => Real.exp (β * (a i * x + b i)))
    (fun i => Real.exp_nonneg _) (affineSoftMaxSum_pos a b β x) B (by positivity) ha
  have hsecond (x : ℝ) : 0 ≤ affineSoftMaxSecondDeriv a b β x := by
    simp [affineSoftMaxSecondDeriv, mul_div_assoc]
    exact mul_nonneg hβ (hb x).2.1
  refine ⟨B, β * B ^ 2, ?_, ?_, hsecond⟩
  · intro x
    exact (hb x).1
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hsecond x)]
    simp [affineSoftMaxSecondDeriv, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb x).2.2 hβ

/-! Uniform bounds and convergence for finite affine soft maxima. -/

/-- The maximum of a nonempty finite family of affine functions. -/
def affineMax {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => a i * x + b i)

theorem affineMax_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (x : ℝ) (i : ι) : a i * x + b i ≤ affineMax a b x := by
  classical
  exact Finset.le_sup' (fun j => a j * x + b j) (Finset.mem_univ i)

/-- Soft maxima lie between the true maximum and the maximum plus the logarithmic cardinal error. -/
theorem affineSoftMax_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (β x : ℝ) (hβ : 0 < β) :
    affineMax a b x ≤ affineSoftMax a b β x ∧
      affineSoftMax a b β x ≤ affineMax a b x + Real.log (Fintype.card ι : ℝ) / β := by
  classical
  have hSpos := affineSoftMaxSum_pos a b β x
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply Finset.sup'_le
    intro i hi
    have hE : Real.exp (β * (a i * x + b i)) ≤ affineSoftMaxSum a b β x := by
      exact Finset.single_le_sum (f := fun j => Real.exp (β * (a j * x + b j)))
        (fun j _ => Real.exp_nonneg _) hi
    have h := Real.log_le_log (Real.exp_pos _) hE
    rw [Real.log_exp] at h
    exact (le_div_iff₀ hβ).mpr (by simpa [mul_comm] using h)
  · have hsum : affineSoftMaxSum a b β x ≤
        (Fintype.card ι : ℝ) * Real.exp (β * affineMax a b x) := by
      calc
        _ ≤ ∑ i : ι, Real.exp (β * affineMax a b x) := by
          apply Finset.sum_le_sum
          intro i hi
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (affineMax_le a b x i) hβ.le)
        _ = _ := by simp
    have h := Real.log_le_log hSpos hsum
    rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    apply (div_le_iff₀ hβ).mpr
    refine le_of_le_of_eq h ?_
    field_simp; ring

/-- Finite affine maxima have at most linear growth. -/
theorem affineMax_linear_growth {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖affineMax a b x‖ ≤ C * (‖x‖ + 1) := by
  classical
  let C := 1 + ∑ i, |a i| + ∑ i, |b i|
  have ha (i : ι) : |a i| ≤ C := by
    have h := Finset.single_le_sum (f := fun i => |a i|)
      (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    have hb := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset ι)) => abs_nonneg (b j))
    linarith
  have hb (i : ι) : |b i| ≤ C := by
    have h := Finset.single_le_sum (f := fun i => |b i|)
      (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    have ha := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset ι)) => abs_nonneg (a j))
    linarith
  have hline (i : ι) (x : ℝ) : |a i * x + b i| ≤ C * (|x| + 1) := by
    refine le_trans (abs_add_le _ _) ?_
    simp
    refine le_of_le_of_eq (add_le_add
      (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)) (hb i)) ?_
    ring
  refine ⟨C, (by positivity), ?_⟩
  intro x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · exact (abs_le.mp (hline (Classical.arbitrary ι) x)).1.trans (affineMax_le a b x _)
  · exact Finset.sup'_le _ _ (fun i _ => (abs_le.mp (hline i x)).2)

/-- Increasing the inverse smoothing scale recovers the finite affine maximum pointwise. -/
theorem affineSoftMax_tendsto {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (x : ℝ) :
    Tendsto (fun n : ℕ => affineSoftMax a b ((n : ℝ) + 1) x) atTop (𝓝 (affineMax a b x)) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using tendsto_const_nhds.add ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).const_div_atTop (Real.log (Fintype.card ι : ℝ))))
    (fun n => (affineSoftMax_bounds a b _ x (by positivity)).1)
    (fun n => (affineSoftMax_bounds a b _ x (by positivity)).2)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory Topology

/-! Convergence of nonnegative masses in mean from almost everywhere convergence and convergence
of their expectations. -/

/-- Scheffé's argument for nonnegative real masses, on an arbitrary measure space. -/
theorem nonneg_integral_abs_sub_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hfn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ f n ω) (hgn : ∀ᵐ ω ∂P, 0 ≤ g ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (f · ω) atTop (𝓝 (g ω)))
    (hmean : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P))) :
    Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
  have hminInt (n : ℕ) :=
    hg.mono ((hf n).aemeasurable.min hg.aemeasurable).aestronglyMeasurable (by
      filter_upwards [hfn n, hgn] with ω hfω hgω
      simp only [Real.norm_eq_abs, abs_of_nonneg (le_min hfω hgω),
        abs_of_nonneg hgω]
      exact min_le_right _ _)
  have hmin : Tendsto (fun n => ∫ ω, min (f n ω) (g ω) ∂P) atTop
      (𝓝 (∫ ω, g ω ∂P)) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro n
      fun_prop
    · exact hg
    · intro n
      filter_upwards [hfn n, hgn] with ω hfω hgω
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hfω hgω)]
      exact min_le_right _ _
    · filter_upwards [hlim] with ω hω
      simpa using hω.min (tendsto_const_nhds (x := g ω))
  have heq (n : ℕ) : (∫ ω, |f n ω - g ω| ∂P) =
      (∫ ω, f n ω ∂P) + (∫ ω, g ω ∂P) - 2 * (∫ ω, min (f n ω) (g ω) ∂P) := by
    conv_lhs => rhs; equals (fun ω => f n ω + g ω - 2 * min (f n ω) (g ω)) =>
      funext ω
      rcases le_total (f n ω) (g ω) with h | h
      · grind
      · grind
    rw [integral_sub (f := fun ω => f n ω + g ω)
      
      ((hf n).add hg) ((hminInt n).const_mul 2),
      integral_add (hf n) hg, integral_const_mul]
  simp_rw [heq]
  convert (hmean.add tendsto_const_nhds).sub (hmin.const_mul 2) using 1; ring_nf

end DOZZ.Proofs

namespace DOZZ.Proofs

open Function _root_.Set

/-! Countable supporting affine functions on the positive half-line. -/

/-- The right derivative at an interior positive point defines a supporting affine function. -/
theorem convex_right_tangent_le
    (F : ℝ → ℝ) (hF : ConvexOn ℝ (Ici 0) F) (r : ℝ) (hr : 0 < r)
    (x : ℝ) (hx : 0 < x) :
    F r + derivWithin F (Ioi r) r * (x - r) ≤ F x := by
  have hrint : r ∈ interior (Ici 0) := by simpa using hr
  rcases lt_trichotomy r x with hlt | heq | hgt
  · have h := hF.rightDeriv_le_slope_of_mem_interior hrint hx.le hlt
    rw [slope_def_field] at h
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith
  · subst x
    simp
  · have h := (hF.slope_le_leftDeriv_of_mem_interior hx.le hrint hgt).trans
      (hF.leftDeriv_le_rightDeriv_of_mem_interior hrint)
    rw [slope_def_field] at h
    have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp h
    linarith

/-- Every convex test on the nonnegative half-line is the pointwise supremum on positive
arguments of a countable family of globally affine minorants. -/
theorem convex_positive_countable_affine_minorants
    (F : ℝ → ℝ) (hF : ConvexOn ℝ (Ici 0) F) :
    ∃ (a b : ℕ → ℝ),
      (∀ n x, 0 < x → a n * x + b n ≤ F x) ∧
        ∀ x, 0 < x → (⨆ n, a n * x + b n) = F x := by
  classical
  let S := Ioi (0 : ℝ)
  let G : S → ℝ := (F ·.val)
  let L : ℝ → ℝ → ℝ := fun r x =>
    F r + derivWithin F (Ioi r) r * (x - r)
  let A : Set (S → ℝ) := {f | ∃ r : ℝ, 0 < r ∧ f = fun x => L r x.val}
  have hAupper : G ∈ upperBounds A := by
    intro f hf x
    obtain ⟨r, hr, rfl⟩ := hf
    exact convex_right_tangent_le F hF r hr x.val x.property
  have hAcont : ∀ f ∈ A, LowerSemicontinuous f := by
    intro f hf
    obtain ⟨r, hr, rfl⟩ := hf
    have h : Continuous (fun x : S => L r x.val) := by fun_prop
    exact h.lowerSemicontinuous
  obtain ⟨A', hsub, hcount, hlub⟩ := exists_countable_lowerSemicontinuous_isLUB hAcont (by
    refine ⟨hAupper, ?_⟩
    intro g hg x
    have h := hg (show (fun y : S => L x.val y.val) ∈ A from
      ⟨x.val, x.property, rfl⟩) x
    simpa [L, G] using h)
  have hnonempty : A'.Nonempty := by
    by_contra hempty
    have hbound : (fun x : S => G x - 1) ∈ upperBounds A' := by simp [Set.not_nonempty_iff_eq_empty.mp hempty]
    have h := hlub.2 hbound (⟨1, by change (0 : ℝ) < 1; norm_num⟩ : S)
    linarith
  obtain ⟨f, hf⟩ := hcount.exists_eq_range hnonempty
  have hrep (n : ℕ) :=
    hsub (hf ▸ mem_range_self n)
  choose r hr hfr using hrep
  let a : ℕ → ℝ := fun n => derivWithin F (Ioi (r n)) (r n)
  let b : ℕ → ℝ := fun n => F (r n) - a n * r n
  have hline (n : ℕ) (x : S) : f n x = a n * x.val + b n := by
    rw [hfr n]
    ring
  have hsup := hlub.csSup_eq hnonempty
  rw [hf, sSup_range] at hsup
  refine ⟨a, b, ?_, ?_⟩
  · intro n x hx
    rw [← hline n ⟨x, hx⟩]
    exact hAupper (hsub (hf ▸ mem_range_self n)) ⟨x, hx⟩
  · intro x hx
    simpa [iSup_apply, hline, G] using congrFun hsup (⟨x, hx⟩ : S)

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory Topology
open scoped Distributions _root_.ENNReal _root_.NNReal

/-! Spatial sampling of nonnegative integrable random fields converges in mean. -/

/-- Every finite spatial sample average is integrable. -/
theorem spatial_empirical_average_integrable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure S) [IsProbabilityMeasure ν] (f : Ω → S → ℝ)
    (hf : Integrable (fun p : Ω × S => f p.1 p.2) (P.prod ν)) (n : ℕ) :
    Integrable (fun p : Ω × (ℕ → S) =>
      (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val))
      (P.prod (Measure.infinitePi (fun _ : ℕ => ν))) :=
  (integrable_finsetSum Finset.univ (fun i _ =>
    by
        exact ((MeasurePreserving.id P).prod ⟨measurable_pi_apply i.val, Measure.infinitePi_map_eval (fun _ => ν) i.val⟩).integrable_comp_of_integrable hf)).const_mul _

/-- Joint integrability upgrades the spatial strong law to convergence in mean on the product
of the field probability space and the independent spatial sampling space. -/
theorem spatial_empirical_average_L1
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure S) [IsProbabilityMeasure ν] (f : Ω → S → ℝ)
    (hjoint : Measurable (fun p : Ω × S => f p.1 p.2))
    (hf : Integrable (fun p : Ω × S => f p.1 p.2) (P.prod ν))
    (hnonneg : ∀ ω x, 0 ≤ f ω x) :
    let Q := Measure.infinitePi (fun _ : ℕ => ν)
    Tendsto (fun n : ℕ => ∫ p : Ω × (ℕ → S),
      |(n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val) - ∫ x, f p.1 x ∂ν|
      ∂(P.prod Q)) atTop (𝓝 0) := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ => ν)
  let μ := P.prod Q
  let avg : ℕ → Ω × (ℕ → S) → ℝ :=
    fun n p => (n : ℝ)⁻¹ * ∑ i : Fin n, f p.1 (p.2 i.val)
  let g : Ω × (ℕ → S) → ℝ := fun p => ∫ x, f p.1 x ∂ν
  have heval (i : ℕ) : MeasurePreserving (fun q : ℕ → S => q i) Q ν :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ℕ => ν) i⟩
  have hmap (i : ℕ) :=
    (MeasurePreserving.id P).prod (heval i)
  have hterm (i : ℕ) :=
    (hmap i).integrable_comp_of_integrable hf
  have htermMean (i : ℕ) : (∫ p : Ω × (ℕ → S), f p.1 (p.2 i) ∂μ) =
      ∫ p : Ω × S, f p.1 p.2 ∂(P.prod ν) := by
    rw [← (hmap i).map_eq] at hf ⊢
    exact (integral_map (hmap i).measurable.aemeasurable hf.aestronglyMeasurable).symm
  have havg (n : ℕ) : Integrable (avg n) μ :=
    (integrable_finsetSum Finset.univ (fun i _ => hterm i.val)).const_mul _
  have hg := hf.integral_prod_left.comp_fst Q
  exact nonneg_integral_abs_sub_tendsto_zero μ avg g havg hg
    (fun n => ae_of_all _ fun p => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun i _ => hnonneg _ _))
    (ae_of_all _ fun p => integral_nonneg fun x => hnonneg _ _) (by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · exact ae_empirical_average_tendsto P ν f hjoint hf.prod_right_ae
      · apply measurableSet_tendsto_fun
        · fun_prop
        · exact hjoint.stronglyMeasurable.integral_prod_right'.measurable.comp measurable_fst) (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hterm i.val)]
      simp_rw [htermMean]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
      conv_lhs => equals ∫ p : Ω × S, f p.1 p.2 ∂(P.prod ν) =>
        rw [integral_prod g hg]
        simp only [g, integral_const, probReal_univ, one_smul]
        exact (integral_prod _ hf).symm)

/-! Integrability and sampling of finite-cutoff chaos fields. -/

def fieldWickDensity {Ω S : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (h : S → ℝ≥0) (γ : ℝ) (ω : Ω) (x : S) : ℝ :=
  (h x : ℝ) * Real.exp (γ * Φ ω x - γ ^ 2 / 2 *
    DOZZ.gaussianVariance P (fun ω => Φ ω x))

/-- The spatial Wick density is jointly measurable. -/
theorem fieldWickDensity_measurable
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (h : S → ℝ≥0) (hh : Measurable h) (γ : ℝ) :
    Measurable (fun p : Ω × S => fieldWickDensity P Φ h γ p.1 p.2) := ((measurable_coe_nnreal_real.comp hh).comp measurable_snd).mul
    (Real.measurable_exp.comp ((measurable_const.mul hΦ.1).sub
      (measurable_const.mul
        ((centeredGaussianField_variance_measurable P Φ hΦ).comp measurable_snd))))

/-- Wick normalization gives joint integrability and the exact spatial mean. -/
theorem fieldWickDensity_integrable_mean
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Nonempty S]
    (P : Measure Ω) (Φ : Ω → S → ℝ) (hΦ : DOZZ.IsCenteredGaussianField P Φ)
    (ν : FiniteMeasure S) (h : S → ℝ≥0) (hh : Measurable h)
    (hhb : ∃ c : ℝ≥0, ∀ x, h x ≤ c) (γ : ℝ) :
    Integrable (fun p : Ω × S => fieldWickDensity P Φ h γ p.1 p.2)
      (P.prod (ν.normalize : Measure S)) ∧
    (∫ p : Ω × S, fieldWickDensity P Φ h γ p.1 p.2
      ∂(P.prod (ν.normalize : Measure S))) = ∫ x, (h x : ℝ) ∂(ν.normalize : Measure S) := by
  have : IsProbabilityMeasure P := (hΦ.2 0 Fin.elim0).1
  have hpoint (x : S) : Integrable (fun ω => fieldWickDensity P Φ h γ ω x) P ∧
      (∫ ω, fieldWickDensity P Φ h γ ω x ∂P) = (h x : ℝ) := by
    have hw := wick_exponential_integrable_expectation P
      (fun ω (_ : Fin 1) => Φ ω x) (hΦ.2 1 (fun _ => x)) (0 : Fin 1) γ
    constructor
    · exact hw.1.const_mul _
    · change (∫ ω, h x * Real.exp _ ∂P) = _
      simp [integral_const_mul, hw.2, mul_one]
  have hnorm (x : S) : (∫ ω, ‖fieldWickDensity P Φ h γ ω x‖ ∂P) = (h x : ℝ) := by
    simpa only [fieldWickDensity, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (Real.exp_nonneg _))] using (hpoint x).2
  have hint : Integrable (fun p : Ω × S => fieldWickDensity P Φ h γ p.1 p.2)
      (P.prod (ν.normalize : Measure S)) := by
    apply (integrable_prod_iff' (fieldWickDensity_measurable P Φ hΦ h hh γ).aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun x => (hpoint x).1
    · simp_rw [hnorm]
      exact centeredGaussianField_bounded_weight_integrable ν h hh hhb
  refine ⟨hint, ?_⟩
  rw [integral_prod_symm _ hint]
  simp_rw [(hpoint _).2]

/-! Smooth-test Kahane interpolation for finite Gaussian chaos sums. -/

/-- Cross covariance of independent coordinates on a product space is zero for centered
Gaussian families. -/
theorem gaussianCovariance_product_cross_eq_zero
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (i j : ι) :
    DOZZ.gaussianCovariance (PX.prod PY)
        (fun ω => X ω.1 i) (fun ω => Y ω.2 j) = 0 := by
  let : IsProbabilityMeasure PX := hX.1
  let : IsProbabilityMeasure PY := hY.1
  rw [DOZZ.gaussianCovariance, integral_prod_mul (fun x => X x i) (fun y => Y y j),
    coord_mean PX X hX i, coord_mean PY Y hY j]
  simp

/-- The covariance of the concatenation of independent centered Gaussian vectors on a product
space is block diagonal. -/
theorem gaussianCovariance_product_concat
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (i j : Sum ι ι) :
    DOZZ.gaussianCovariance (PX.prod PY)
        (fun ω => match i with | Sum.inl k => X ω.1 k | Sum.inr k => Y ω.2 k)
        (fun ω => match j with | Sum.inl k => X ω.1 k | Sum.inr k => Y ω.2 k) =
      match i, j with
      | Sum.inl k, Sum.inl l =>
          DOZZ.gaussianCovariance PX (fun ω => X ω k) (fun ω => X ω l)
      | Sum.inr k, Sum.inr l =>
          DOZZ.gaussianCovariance PY (fun ω => Y ω k) (fun ω => Y ω l)
      | _, _ => 0 := by
  cases i with
  | inl i =>
      cases j with
      | inl j =>
          /- Covariance of two coordinates pulled back from the first factor of a product measure. -/
          classical
          let : IsProbabilityMeasure PX := hX.1
          let : IsProbabilityMeasure PY := hY.1
          let μ : Measure (ΩX × ΩY) := PX.prod PY
          let hfst : MeasurePreserving Prod.fst μ PX := measurePreserving_fst
          have hiMem : MemLp (fun ω => X ω i) 2 PX := by
            obtain ⟨hm, _⟩ := hX.2.2 (Pi.single i 1)
            simpa [Pi.single_apply] using hm
          have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
            simpa using ENNReal.inv_two_add_inv_two⟩
          have hprodMem := hiMem.mul (by
            obtain ⟨hm, _⟩ := hX.2.2 (Pi.single j 1)
            simpa [Pi.single_apply] using hm) (hpqr := hHolder)
          have hprodMap : Integrable (fun x => X x i * X x j) (μ.map Prod.fst) := by
            exact hfst.map_eq ▸ memLp_one_iff_integrable.mp (by convert hprodMem using 1)
          have hmap := integral_map hfst.aemeasurable hprodMap.aestronglyMeasurable
          rw [hfst.map_eq] at hmap
          exact hmap.symm
      | inr j =>
          exact gaussianCovariance_product_cross_eq_zero PX PY X Y hX hY i j
  | inr i =>
      cases j with
      | inl j =>
          simpa [DOZZ.gaussianCovariance, mul_comm] using
          (gaussianCovariance_product_cross_eq_zero PX PY X Y hX hY j i)
      | inr j =>
          /- Covariance of two coordinates pulled back from the second factor of a product measure. -/
          classical
          let : IsProbabilityMeasure PX := hX.1
          let : IsProbabilityMeasure PY := hY.1
          let μ : Measure (ΩX × ΩY) := PX.prod PY
          let hsnd : MeasurePreserving Prod.snd μ PY := measurePreserving_snd
          have hiMem : MemLp (fun ω => Y ω i) 2 PY := by
            obtain ⟨hm, _⟩ := hY.2.2 (Pi.single i 1)
            simpa [Pi.single_apply] using hm
          have hHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
            simpa using ENNReal.inv_two_add_inv_two⟩
          have hprodMem := hiMem.mul (by
            obtain ⟨hm, _⟩ := hY.2.2 (Pi.single j 1)
            simpa [Pi.single_apply] using hm) (hpqr := hHolder)
          have hprodMap : Integrable (fun y => Y y i * Y y j) (μ.map Prod.snd) := by
            exact hsnd.map_eq ▸ memLp_one_iff_integrable.mp (by convert hprodMem using 1)
          have hmap := integral_map hsnd.aemeasurable hprodMap.aestronglyMeasurable
          rw [hsnd.map_eq] at hmap
          exact hmap.symm

/-- Gaussian integration by parts for a smooth Kahane score on the concatenated independent
blocks. This is the reusable Stein step in the finite interpolation argument. -/
theorem kahaneSumVectorScore_gaussian_integration_by_parts
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (a v : ι → ℝ) (γ t : ℝ) (F' F'' : ℝ → ℝ)
    (hF'meas : Measurable F') (hF''meas : Measurable F'')
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (c : Sum ι ι → ℝ) (hc : ∀ k, 0 ≤ c k) (M : ℝ) (hM : 0 ≤ M)
    (hGbound : ∀ z i,
      ‖kahaneSumVectorScore a v γ t F' z i‖ ≤
        M * Real.exp (∑ k, c k * |z k|))
    (hDbound : ∀ z i k,
      ‖kahaneSumVectorScoreDerivative a v γ t F' F'' z i k‖ ≤
        M * Real.exp (∑ k, c k * |z k|))
    (i : ι) (k : Sum ι ι) :
    ∫ ω, (fun ω : ΩX × ΩY =>
        match k with
        | Sum.inl j => X ω.1 j
        | Sum.inr j => Y ω.2 j) ω *
        kahaneSumVectorScore a v γ t F'
          (fun j => match j with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l) i ∂(PX.prod PY) =
      ∑ j, DOZZ.gaussianCovariance (PX.prod PY)
          (fun ω => match k with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l)
          (fun ω => match j with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l) *
        ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F''
          (fun j => match j with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l) i j ∂(PX.prod PY) := by
  classical
  let G : (Sum ι ι → ℝ) → ℝ := fun z => kahaneSumVectorScore a v γ t F' z i
  let D : (Sum ι ι → ℝ) → Sum ι ι → ℝ := fun z j =>
    kahaneSumVectorScoreDerivative a v γ t F' F'' z i j
  have hDmeas : ∀ j, Measurable (D · j) := by
    intro j
    cases j with
    | inl j =>
        by_cases hij : i = j
        · simp [D, kahaneSumVectorScoreDerivative,
            kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
            hij]
          fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
        · simp [D, kahaneSumVectorScoreDerivative,
            kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
            hij]
          fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
    | inr j =>
        by_cases hij : i = j
        · simp [D, kahaneSumVectorScoreDerivative,
            kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
            hij]
          fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
        · simp [D, kahaneSumVectorScoreDerivative,
            kahaneSumVectorFieldScoreDerivative, finiteChaosVectorTestScoreDerivative,
            hij]
          fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]
  have hresult := finite_gaussian_integration_by_parts_of_absExp_bound
    (PX.prod PY) (fun ω j => match j with
      | Sum.inl l => X ω.1 l
      | Sum.inr l => Y ω.2 l) (independent_product_concat_isCenteredJointlyGaussian PX PY X Y hX hY) k G D (by
      dsimp [G, kahaneSumVectorScore, finiteChaosVectorTestScore]
      fun_prop [kahaneSumVectorField, finiteChaosVectorMass, finiteChaosVectorWeight]) hDmeas c hc M hM (by
      intro z
      exact hGbound z i) (by
      intro z j
      exact hDbound z i j) (by
      intro x d s
      simpa [G, D] using
        kahaneSumVectorScore_directional_hasDerivAt a v γ t F' F'' hF' x d i s)
  assumption

/-- The smooth Kahane interpolation derivative has nonpositive expectation. The stated
integrability conditions are the finite exponential-envelope consequences needed by Gaussian IBP
and by rearranging the finite sums. -/
theorem kahaneSmoothInterpolation_integrand_nonpos_of_gaussian_ibp
    {ΩX ΩY ι : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]
    [Fintype ι] [DecidableEq ι]
    (PX : Measure ΩX) (PY : Measure ΩY)
    (X : ΩX → ι → ℝ) (Y : ΩY → ι → ℝ)
    (hX : IsCenteredJointlyGaussian PX X) (hY : IsCenteredJointlyGaussian PY Y)
    (a vX vY : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (γ t : ℝ)
    (F' F'' : ℝ → ℝ)
    (hF'meas : Measurable F') (hF''meas : Measurable F'')
    (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''nonneg : ∀ x, 0 ≤ x → 0 ≤ F'' x)
    (ht : 0 < t) (ht1 : t < 1)
    (hvX : ∀ i, vX i = DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω i))
    (hvY : ∀ i, vY i = DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω i))
    (hcov : ∀ i j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) ≤
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j))
    (c : Sum ι ι → ℝ) (hc : ∀ k, 0 ≤ c k) (M : ℝ) (hM : 0 ≤ M)
    (hGbound : ∀ z i,
      ‖kahaneSumVectorScore a (fun i => t * vX i + (1 - t) * vY i)
          γ t F' z i‖ ≤ M * Real.exp (∑ k, c k * |z k|))
    (hDbound : ∀ z i k,
      ‖kahaneSumVectorScoreDerivative a (fun i => t * vX i + (1 - t) * vY i)
          γ t F' F'' z i k‖ ≤ M * Real.exp (∑ k, c k * |z k|))
    (hScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => kahaneSumVectorScore a (fun i => t * vX i + (1 - t) * vY i)
        γ t F' (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY))
    (hXScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => X ω.1 i * kahaneSumVectorScore a
        (fun i => t * vX i + (1 - t) * vY i) γ t F'
        (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY))
    (hYScoreInt : ∀ i, Integrable
      (fun ω : ΩX × ΩY => Y ω.2 i * kahaneSumVectorScore a
        (fun i => t * vX i + (1 - t) * vY i) γ t F'
        (fun k => match k with
          | Sum.inl j => X ω.1 j
          | Sum.inr j => Y ω.2 j) i) (PX.prod PY))
    (hFieldDInt : ∀ i j, Integrable
      (fun ω : ΩX × ΩY => kahaneSumVectorFieldScoreDerivative a
        (fun i => t * vX i + (1 - t) * vY i) γ t F' F''
        (fun k => match k with
          | Sum.inl l => X ω.1 l
          | Sum.inr l => Y ω.2 l) i j) (PX.prod PY))
    (hKInt : ∀ i j, Integrable
      (fun ω : ΩX × ΩY => finiteChaosVectorWeight a (fun i => t * vX i + (1 - t) * vY i)
        γ (kahaneSumVectorField t (fun k => match k with
          | Sum.inl l => X ω.1 l
          | Sum.inr l => Y ω.2 l)) i *
        finiteChaosVectorWeight a (fun i => t * vX i + (1 - t) * vY i)
          γ (kahaneSumVectorField t (fun k => match k with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l)) j *
        F'' (finiteChaosVectorMass a (fun i => t * vX i + (1 - t) * vY i) γ
          (kahaneSumVectorField t (fun k => match k with
            | Sum.inl l => X ω.1 l
            | Sum.inr l => Y ω.2 l)))) (PX.prod PY)) :
    ∫ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂(PX.prod PY) ≤ 0 := by
  classical
  let : IsProbabilityMeasure PX := hX.1
  let : IsProbabilityMeasure PY := hY.1
  let μ : Measure (ΩX × ΩY) := PX.prod PY
  let : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let v : ι → ℝ := fun i => t * vX i + (1 - t) * vY i
  let Z : ΩX × ΩY → Sum ι ι → ℝ := fun ω k => match k with
    | Sum.inl i => X ω.1 i
    | Sum.inr i => Y ω.2 i
  let score (ω : ΩX × ΩY) (i : ι) : ℝ :=
    kahaneSumVectorScore a v γ t F' (Z ω) i
  let fieldD (ω : ΩX × ΩY) (i j : ι) : ℝ :=
    kahaneSumVectorFieldScoreDerivative a v γ t F' F'' (Z ω) i j
  let K (ω : ΩX × ΩY) (i j : ι) : ℝ :=
    finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i *
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j *
        F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))
  let Hbar : ι → ι → ℝ := fun i j => γ * ∫ ω, fieldD ω i j ∂μ
  let Kbar : ι → ι → ℝ := fun i j => ∫ ω, K ω i j ∂μ
  let Dbar : ι → ℝ := fun i => ∫ ω, score ω i ∂μ
  let A : ι → ℝ := fun i => γ * ∫ ω, X ω.1 i * score ω i ∂μ
  let B : ι → ℝ := fun i => γ * ∫ ω, Y ω.2 i * score ω i ∂μ
  have hXibp : ∀ i, A i = Real.sqrt t * ∑ j,
      DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) * Hbar i j := by
    intro i
    have hIBP := kahaneSumVectorScore_gaussian_integration_by_parts PX PY X Y hX hY
      a v γ t F' F'' hF'meas hF''meas hF' c hc M hM hGbound hDbound i (Sum.inl i)
    have hsum : (∑ k, DOZZ.gaussianCovariance μ
        (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω k) *
          ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) =
        Real.sqrt t * ∑ j,
          DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
            ∫ ω, fieldD ω i j ∂μ := by
      rw [Fintype.sum_sum_type]
      have hleft : (∑ j, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω (Sum.inl j)) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
              (Sum.inl j) ∂μ) =
          Real.sqrt t * ∑ j,
            DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
              ∫ ω, fieldD ω i j ∂μ := by
        calc
          _ = ∑ j, DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
              (Real.sqrt t * ∫ ω, fieldD ω i j ∂μ) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [gaussianCovariance_product_concat PX PY X Y hX hY
                  (Sum.inl i) (Sum.inl j)]
                simp [fieldD, kahaneSumVectorScoreDerivative,
                  kahaneSumVectorFieldScoreDerivative, integral_const_mul]
          _ = Real.sqrt t * ∑ j,
              DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                ∫ ω, fieldD ω i j ∂μ := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
      have hright : (∑ j, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω (Sum.inr j)) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
              (Sum.inr j) ∂μ) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [gaussianCovariance_product_concat PX PY X Y hX hY (Sum.inl i) (Sum.inr j)]
        simp
      rw [hleft, hright, add_zero]
    calc
      A i = γ * ∫ ω, X ω.1 i * score ω i ∂μ := rfl
      _ = γ * (∑ k, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inl i)) (fun ω => Z ω k) *
          ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) := by
            rw [← hIBP]
      _ = Real.sqrt t * ∑ j,
          DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) * Hbar i j := by
            rw [hsum]
            simp only [Hbar]
            calc
              γ * (Real.sqrt t * ∑ j,
                  DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                    ∫ ω, fieldD ω i j ∂μ) =
                  ∑ j, (γ * Real.sqrt t) *
                    (DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                      ∫ ω, fieldD ω i j ∂μ) := by
                        rw [← mul_assoc, Finset.mul_sum]
              _ = Real.sqrt t * ∑ j,
                  DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j) *
                    (γ * ∫ ω, fieldD ω i j ∂μ) := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro j hj
                        ring
  have hYibp : ∀ i, B i = Real.sqrt (1 - t) * ∑ j,
      DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) * Hbar i j := by
    intro i
    have hIBP := kahaneSumVectorScore_gaussian_integration_by_parts PX PY X Y hX hY
      a v γ t F' F'' hF'meas hF''meas hF' c hc M hM hGbound hDbound i (Sum.inr i)
    have hsum : (∑ k, DOZZ.gaussianCovariance μ
        (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω k) *
          ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) =
        Real.sqrt (1 - t) * ∑ j,
          DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
            ∫ ω, fieldD ω i j ∂μ := by
      rw [Fintype.sum_sum_type]
      have hleft : (∑ j, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω (Sum.inl j)) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
              (Sum.inl j) ∂μ) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [gaussianCovariance_product_concat PX PY X Y hX hY (Sum.inr i) (Sum.inl j)]
        simp
      have hright : (∑ j, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω (Sum.inr j)) *
            ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i
              (Sum.inr j) ∂μ) =
          Real.sqrt (1 - t) * ∑ j,
            DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
              ∫ ω, fieldD ω i j ∂μ := by
        calc
          _ = ∑ j, DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
              (Real.sqrt (1 - t) * ∫ ω, fieldD ω i j ∂μ) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [gaussianCovariance_product_concat PX PY X Y hX hY
                  (Sum.inr i) (Sum.inr j)]
                simp [fieldD, kahaneSumVectorScoreDerivative,
                  kahaneSumVectorFieldScoreDerivative, integral_const_mul]
          _ = Real.sqrt (1 - t) * ∑ j,
              DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                ∫ ω, fieldD ω i j ∂μ := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
      rw [hleft, zero_add, hright]
    calc
      B i = γ * ∫ ω, Y ω.2 i * score ω i ∂μ := rfl
      _ = γ * (∑ k, DOZZ.gaussianCovariance μ
          (fun ω => Z ω (Sum.inr i)) (fun ω => Z ω k) *
          ∫ ω, kahaneSumVectorScoreDerivative a v γ t F' F'' (Z ω) i k ∂μ) := by
            rw [← hIBP]
      _ = Real.sqrt (1 - t) * ∑ j,
          DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) * Hbar i j := by
            rw [hsum]
            simp only [Hbar]
            calc
              γ * (Real.sqrt (1 - t) * ∑ j,
                  DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                    ∫ ω, fieldD ω i j ∂μ) =
                  ∑ j, (γ * Real.sqrt (1 - t)) *
                    (DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                      ∫ ω, fieldD ω i j ∂μ) := by
                        rw [← mul_assoc, Finset.mul_sum]
              _ = Real.sqrt (1 - t) * ∑ j,
                  DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j) *
                    (γ * ∫ ω, fieldD ω i j ∂μ) := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro j hj
                        ring
  have hHessian : ∀ i j, Hbar i j = γ ^ 2 * Kbar i j +
      if i = j then γ ^ 2 * Dbar i else 0 := by
    intro i j
    have hintD := hScoreInt i
    have hintK := hKInt i j
    have hintField := hFieldDInt i j
    have hpoint (ω : ΩX × ΩY) : γ * fieldD ω i j =
        γ ^ 2 * K ω i j + if i = j then γ ^ 2 * score ω i else 0 := by
      simp only [fieldD, kahaneSumVectorFieldScoreDerivative,
        finiteChaosVectorTestScoreDerivative]
      by_cases hij : i = j
      · subst j
        dsimp [score, K, kahaneSumVectorScore, finiteChaosVectorTestScore]
        simp_all
        ring_nf
      · simp only [ite_eq_right hij]
        dsimp [score, K, kahaneSumVectorScore, finiteChaosVectorTestScore]
        ring
    have hintRhs : Integrable (fun ω => γ ^ 2 * K ω i j +
        if i = j then γ ^ 2 * score ω i else 0) μ := by
      by_cases hij : i = j
      · subst j
        have hfun : (fun ω : ΩX × ΩY => γ ^ 2 * K ω i i +
            if i = i then γ ^ 2 * score ω i else 0) =
            fun ω => γ ^ 2 * K ω i i + γ ^ 2 * score ω i := by
          funext ω
          simp
        rw [hfun]
        exact (hintK.const_mul (γ ^ 2)).add (hintD.const_mul (γ ^ 2))
      · simpa [hij] using hintK.const_mul (γ ^ 2)
    calc
      Hbar i j = ∫ ω, γ * fieldD ω i j ∂μ := by
        dsimp [Hbar]
        exact (integral_const_mul γ (fun ω => fieldD ω i j)).symm
      _ = ∫ ω, γ ^ 2 * K ω i j + if i = j then γ ^ 2 * score ω i else 0 ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ hpoint
      _ = γ ^ 2 * Kbar i j + if i = j then γ ^ 2 * Dbar i else 0 := by
        by_cases hij : i = j
        · subst j
          have hfun : (fun ω : ΩX × ΩY => γ ^ 2 * K ω i i +
              if i = i then γ ^ 2 * score ω i else 0) =
              fun ω => γ ^ 2 * K ω i i + γ ^ 2 * score ω i := by
            funext ω
            simp
          rw [hfun]
          rw [integral_add (hintK.const_mul _) (hintD.const_mul _), integral_const_mul,
            integral_const_mul]
          simp [Kbar, Dbar, K, score, v, Z]
          dsimp [μ]
        · have hfun : (fun ω : ΩX × ΩY => γ ^ 2 * K ω i j +
              if i = j then γ ^ 2 * score ω i else 0) =
              fun ω => γ ^ 2 * K ω i j := by
            funext ω
            simp [hij]
          rw [hfun]
          rw [integral_const_mul]
          change γ ^ 2 * (∫ ω, K ω i j ∂μ) =
            γ ^ 2 * Kbar i j + if i = j then γ ^ 2 * Dbar i else 0
          simp [hij, Kbar]
  have hKnonneg : ∀ i j, 0 ≤ Kbar i j := by
    intro i j
    apply integral_nonneg
    intro ω
    have hwi : 0 ≤ finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i :=
      mul_nonneg (ha i) (Real.exp_nonneg _)
    have hwj : 0 ≤ finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j :=
      mul_nonneg (ha j) (Real.exp_nonneg _)
    change 0 ≤ finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i *
      finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) j *
        F'' (finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)))
    exact mul_nonneg (mul_nonneg hwi hwj)
      (hF''nonneg _ (finiteChaosVectorMass_nonneg a v γ ha
        (kahaneSumVectorField t (Z ω))) )
  have hderivIdentity :
      ∫ ω, kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω ∂μ =
        (∑ i, A i) / (2 * Real.sqrt t) -
        (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
        γ ^ 2 / 2 * ∑ i, (vX i - vY i) * Dbar i := by
    have hpoint (ω : ΩX × ΩY) :
        kahaneInterpolatedTestDerivative X Y vX vY a γ F' t ω =
          ∑ i, score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
            γ ^ 2 / 2 * (vX i - vY i)) := by
      rw [kahaneInterpolatedTestDerivative]
      have hmass : kahaneInterpolatedMass X Y vX vY a γ t ω =
          finiteChaosVectorMass a v γ (kahaneSumVectorField t (Z ω)) := by
        simp [kahaneInterpolatedMass, finiteChaosVectorMass, finiteChaosVectorWeight,
          kahaneSumVectorField, Z, v, mul_comm]
      have hweight (i : ι) :
          a i * Real.exp (γ * (Real.sqrt t * X ω.1 i +
            Real.sqrt (1 - t) * Y ω.2 i) -
            γ ^ 2 / 2 * (t * vX i + (1 - t) * vY i)) =
          finiteChaosVectorWeight a v γ (kahaneSumVectorField t (Z ω)) i := by
        simp [finiteChaosVectorWeight, kahaneSumVectorField, Z, v]
      rw [hmass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [score, kahaneSumVectorScore, finiteChaosVectorTestScore]
      rw [hweight i]
      ring
    have htermInt (i : ι) : Integrable (fun ω : ΩX × ΩY =>
        score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
          Y ω.2 i / (2 * Real.sqrt (1 - t))) -
          γ ^ 2 / 2 * (vX i - vY i))) μ := by
      have hX := (hXScoreInt i).const_mul (γ / (2 * Real.sqrt t))
      have hY := (hYScoreInt i).const_mul (γ / (2 * Real.sqrt (1 - t)))
      have hD := (hScoreInt i).const_mul (γ ^ 2 / 2 * (vX i - vY i))
      have hxy := hX.sub hY
      convert hxy.sub hD using 1; ext ω; simp [score]; ring
    have htermEval (i : ι) :
        (∫ ω, score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
          Y ω.2 i / (2 * Real.sqrt (1 - t))) -
          γ ^ 2 / 2 * (vX i - vY i)) ∂μ) =
        A i / (2 * Real.sqrt t) - B i / (2 * Real.sqrt (1 - t)) -
          γ ^ 2 / 2 * (vX i - vY i) * Dbar i := by
      have hpoint' (ω : ΩX × ΩY) :
          score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
            γ ^ 2 / 2 * (vX i - vY i)) =
          (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
            (γ / (2 * Real.sqrt (1 - t)) * (Y ω.2 i * score ω i)) -
            (γ ^ 2 / 2 * (vX i - vY i)) * score ω i := by
        ring
      calc
        _ = ∫ ω, (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i) -
            (γ / (2 * Real.sqrt (1 - t)) * (Y ω.2 i * score ω i)) -
            (γ ^ 2 / 2 * (vX i - vY i)) * score ω i ∂μ := by
              apply integral_congr_ae
              exact ae_of_all μ hpoint'
        _ = (γ / (2 * Real.sqrt t)) * ∫ ω, X ω.1 i * score ω i ∂μ -
            (γ / (2 * Real.sqrt (1 - t)) * ∫ ω, Y ω.2 i * score ω i ∂μ) -
            (γ ^ 2 / 2 * (vX i - vY i)) * ∫ ω, score ω i ∂μ := by
              let hXi : Integrable (fun ω : ΩX × ΩY =>
                  (γ / (2 * Real.sqrt t)) * (X ω.1 i * score ω i)) μ := by
                convert (hXScoreInt i).const_mul (γ / (2 * Real.sqrt t)) using 1
              let hYi : Integrable (fun ω : ΩX × ΩY =>
                  (γ / (2 * Real.sqrt (1 - t))) * (Y ω.2 i * score ω i)) μ := by
                convert (hYScoreInt i).const_mul (γ / (2 * Real.sqrt (1 - t))) using 1
              let hDi : Integrable (fun ω : ΩX × ΩY =>
                  (γ ^ 2 / 2 * (vX i - vY i)) * score ω i) μ := by
                convert (hScoreInt i).const_mul (γ ^ 2 / 2 * (vX i - vY i)) using 1
              calc
                _ = (∫ ω, (γ / (2 * Real.sqrt t) * (X ω.1 i * score ω i) -
                      γ / (2 * Real.sqrt (1 - t)) * (Y ω.2 i * score ω i)) ∂μ) -
                    ∫ ω, (γ ^ 2 / 2 * (vX i - vY i)) * score ω i ∂μ := by
                      exact integral_sub (hXi.sub hYi) hDi
                _ = _ := by
                  rw [integral_sub hXi hYi, integral_const_mul, integral_const_mul,
                    integral_const_mul]
        _ = _ := by simp [A, B, Dbar]; ring
    calc
      _ = ∫ ω, ∑ i, score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
            γ ^ 2 / 2 * (vX i - vY i)) ∂μ := by
              apply integral_congr_ae
              exact ae_of_all μ hpoint
      _ = ∑ i, ∫ ω, score ω i * (γ * (X ω.1 i / (2 * Real.sqrt t) -
            Y ω.2 i / (2 * Real.sqrt (1 - t))) -
            γ ^ 2 / 2 * (vX i - vY i)) ∂μ := by
              exact integral_finsetSum Finset.univ (fun i hi => htermInt i)
      _ = _ := by
        calc
          _ = ∑ i, (A i / (2 * Real.sqrt t) - B i / (2 * Real.sqrt (1 - t)) -
              γ ^ 2 / 2 * (vX i - vY i) * Dbar i) := by
                apply Finset.sum_congr rfl
                intro i hi
                exact htermEval i
          _ = (∑ i, A i) / (2 * Real.sqrt t) -
              (∑ i, B i) / (2 * Real.sqrt (1 - t)) -
              γ ^ 2 / 2 * ∑ i, (vX i - vY i) * Dbar i := by
                rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
                  ← Finset.sum_div, ← Finset.sum_div]
                congr 1
                calc
                  ∑ i, (γ ^ 2 / 2) * (vX i - vY i) * Dbar i =
                      (γ ^ 2 / 2) * ∑ i, (vX i - vY i) * Dbar i := by
                        rw [Finset.mul_sum]
                        apply Finset.sum_congr rfl
                        intro i hi
                        ring
                  _ = _ := rfl
  rw [hderivIdentity]
  have hsign := kahaneInterpolation_derivative_nonpos_of_covariance_order γ t
    (fun i j => DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω j))
    (fun i j => DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω j))
    A B Hbar Kbar Dbar ht ht1 hcov hKnonneg hXibp hYibp hHessian
  have hdiag : (∑ i, (vX i - vY i) * Dbar i) =
      ∑ i, (DOZZ.gaussianCovariance PX (fun ω => X ω i) (fun ω => X ω i) -
        DOZZ.gaussianCovariance PY (fun ω => Y ω i) (fun ω => Y ω i)) * Dbar i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hvX i, hvY i]
  simpa only [hdiag] using hsign

end DOZZ.Proofs

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set Topology
open scoped CompactlySupported

/-! Coordinate transport inputs for admissible GMC versions. -/

/-- Pull a compactly supported continuous test on the target chart back through an open partial
homeomorphism, extending it by zero off the source chart. -/
theorem exists_partialHomeomorph_pullback_test
    (U V : Set ℂ) (φ : OpenPartialHomeomorph ℂ ℂ)
    (hφU : φ.source = U) (hφV : φ.target = V)
    (f : BoundedContinuousFunction ℂ ℝ)
    (hfCompact : HasCompactSupport f)
    (hfV : tsupport f ⊆ V) :
    ∃ g : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport g ∧ tsupport g ⊆ U ∧
        (∀ x ∈ U, g x = f (φ x)) ∧ (∀ x ∉ U, g x = 0) := by
  classical
  let K := φ.symm '' tsupport f
  have hKcompact := hfCompact.image_of_continuousOn (φ.symm.continuousOn.mono (by
      intro y hy
      simpa [hφV] using hfV hy))
  have hKU : K ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    have hySource := φ.map_target (by simpa [hφV] using hfV hy)
    simpa [hφU] using hySource
  have hKclosed := hKcompact.isClosed
  let g : ℂ → ℝ := fun x => if x ∈ U then f (φ x) else 0
  have hsupport : Function.support g ⊆ K := by
    intro x hx
    by_cases hxU : x ∈ U
    · refine ⟨φ x, subset_tsupport f (Function.mem_support.mpr ?_), by
        exact φ.left_inv (by simpa [hφU] using hxU)⟩
      simpa [g, hxU, Function.mem_support] using hx
    · simp [g, hxU] at hx
  have htsupport := closure_minimal hsupport hKclosed
  have hgcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hxU : x ∈ U
    · have hUopen : IsOpen U := by simpa [hφU] using φ.open_source
      have hnear := hUopen.mem_nhds hxU
      have heq : g =ᶠ[𝓝 x] fun y => f (φ y) := by
        filter_upwards [hnear] with y hy
        simp [g, hy]
      exact ((f.continuous.continuousOn.comp (by
        simpa [hφU] using φ.continuousOn) (by
        intro y hy
        have hySource : y ∈ φ.source := by simpa [hφU] using hy
        have hφy := φ.map_source hySource
        assumption)).continuousAt hnear).congr heq.symm
    · have hzero : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(hKclosed.isOpen_compl.mem_nhds (fun hxK => hxU (hKU hxK)))] with y hy
        by_contra hne
        exact hy (hsupport (Function.mem_support.mpr hne))
      exact continuousAt_const.congr hzero.symm
  let gc : C_c(ℂ, ℝ) := ⟨⟨g, hgcont⟩, hKcompact.of_isClosed_subset (isClosed_tsupport g) htsupport⟩
  refine ⟨gc.toBoundedContinuousFunction, ?_, ?_, ?_⟩
  · exact gc.hasCompactSupport
  · exact htsupport.trans hKU
  · constructor
    · intro x hx
      change g x = _
      simp [g, hx]
    · intro x hx
      change g x = 0
      simp [g, hx]

/-- Matching the reference measure and fields makes the two regularized test masses agree under
an open partial homeomorphism. -/
theorem regularizedLogChaosTestMass_coordinate_change
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : Set ℂ) (densU densV : ℂ → ℝ) (εU εV : ℝ)
    (YU YV : Ω → ℝ → ℂ → ℝ)
    (hYU : IsAdmissibleLogRegularization P U densU εU YU)
    (hYV : IsAdmissibleLogRegularization P V densV εV YV)
    (φ : OpenPartialHomeomorph ℂ ℂ) (hφU : φ.source = U) (hφV : φ.target = V)
    (hReference : logRegularizationReference V densV =
      (logRegularizationReference U densU).map φ)
    (hField : ∀ ω ε, ∀ y ∈ V, YV ω ε y = YU ω ε (φ.symm y))
    (γ : ℝ) (f : BoundedContinuousFunction ℂ ℝ)
    (hfCompact : HasCompactSupport f) (hfV : tsupport f ⊆ V) :
    ∃ g : BoundedContinuousFunction ℂ ℝ,
      HasCompactSupport (g : ℂ → ℝ) ∧ tsupport (g : ℂ → ℝ) ⊆ U ∧
      (∀ x ∈ U, g x = f (φ x)) ∧ (∀ x ∉ U, g x = 0) ∧
      ∀ r ω, regularizedLogChaosTestMass P V densV YV γ r ω f =
        regularizedLogChaosTestMass P U densU YU γ r ω g := by
  classical
  obtain ⟨g, hgCompact, hgU, hgOn, hgOff⟩ :=
    exists_partialHomeomorph_pullback_test U V φ hφU hφV f hfCompact hfV
  refine ⟨g, hgCompact, hgU, hgOn, hgOff, ?_⟩
  intro r ω
  let ε : ℝ := Real.exp (-r)
  let μU : Measure ℂ := logRegularizationReference U densU
  let μV : Measure ℂ := logRegularizationReference V densV
  let varU : ℂ → ℝ := fun x => ∫ ω', YU ω' ε x ^ 2 ∂P
  let varV : ℂ → ℝ := fun y => ∫ ω', YV ω' ε y ^ 2 ∂P
  let targetIntegrand : ℂ → ℝ := fun y =>
    f y * Real.exp (γ * YV ω ε y - γ ^ 2 / 2 * varV y)
  let sourceIntegrand : ℂ → ℝ := fun x =>
    g x * Real.exp (γ * YU ω ε x - γ ^ 2 / 2 * varU x)
  have hUmeas : MeasurableSet U := hYU.openChart.measurableSet
  have hVmeas : MeasurableSet V := hYV.openChart.measurableSet
  have hμUrestrict : μU = μU.restrict U := by
    exact logRegularizationReference_restrict_of_subset U U densU hUmeas subset_rfl
  have hφcontU : ContinuousOn φ U := by simpa [hφU] using φ.continuousOn
  have hφae : AEMeasurable φ μU := by
    exact hμUrestrict ▸ hφcontU.aemeasurable hUmeas
  have hsectionV : Measurable (YV ω ε) := by
    exact (hYV.measurableAtScale ε).comp (measurable_const.prodMk measurable_id)
  have hsectionU : Measurable (YU ω ε) := by
    exact (hYU.measurableAtScale ε).comp (measurable_const.prodMk measurable_id)
  have hvarV : Measurable varV := by
    have hsquare : Measurable (fun q : ℂ × Ω => YV q.2 ε q.1 ^ 2) := by
      exact (hYV.measurableAtScale ε).comp measurable_swap |>.pow_const 2
    exact (hsquare.stronglyMeasurable.integral_prod_right').measurable
  have hvarU : Measurable varU := by
    exact (((hYU.measurableAtScale ε).comp measurable_swap |>.pow_const 2).stronglyMeasurable.integral_prod_right').measurable
  have htargetMeas : Measurable targetIntegrand := by
    fun_prop
  have hsourceMeas : Measurable sourceIntegrand := by
    fun_prop
  have hpoint (x : ℂ) (hx : x ∈ U) : targetIntegrand (φ x) = sourceIntegrand x := by
    have hxSource : x ∈ φ.source := by simpa [hφU] using hx
    have hφxV : φ x ∈ V := by
      have h := φ.map_source hxSource
      simpa [hφV] using h
    have hleft : φ.symm (φ x) = x := φ.left_inv hxSource
    have hfield (ω' : Ω) : YV ω' ε (φ x) = YU ω' ε x := by
      rw [hField ω' ε _ hφxV, hleft]
    have hvariance : varV (φ x) = varU x := by
      exact integral_congr_ae (ae_of_all P fun ω' => by
        change _ ^ 2 = YU ω' ε x ^ 2
        rw [hfield ω'])
    simp [targetIntegrand, sourceIntegrand, hgOn x hx, hfield, hvariance]
  have hcompAE : (fun x => targetIntegrand (φ x)) =ᵐ[μU] sourceIntegrand := by
    rw [hμUrestrict]
    filter_upwards [ae_restrict_mem hUmeas] with x hx
    exact hpoint x hx
  change ∫ y, targetIntegrand y ∂μV = ∫ x, sourceIntegrand x ∂μU
  simp [μU, μV, hReference]
  exact Eq.trans (integral_map hφae htargetMeas.aestronglyMeasurable) (integral_congr_ae hcompAE)

end DOZZ.Proofs
