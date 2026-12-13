module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LSeries.ZetaZeros
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import GuthMaynard.NativeSource.GuthMaynard.ZeroDetector
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import GuthMaynard.NativeSource.GuthMaynard.InghamBound
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Topology.Instances.Complex
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import GuthMaynard.NativeSource.GuthMaynard.ZetaBounds
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
public import GuthMaynard.NativeSource.GuthMaynard.Pigeonhole
public import GuthMaynard.NativeSource.GuthMaynard.DirichletPolynomial
public import GuthMaynard.NativeSource.GuthMaynard.Separated
public import GuthMaynard.NativeSource.GuthMaynard.ScaledSeparated
public import GuthMaynard.NativeSource.GuthMaynard.TypeIIContour

@[expose] public section

open Asymptotics Filter MeasureTheory Topology
open Complex Finset
open scoped BigOperators Interval
open Classical

namespace GuthMaynard.NativeMoment

/-!
# Native Type-II fourth-moment reduction

This module implements Maynard--Pratt Lemma 24 for the concrete finite zeta
zero family.  The first layer below performs the multiplicity-preserving
selection of separated ordinates.
-/

set_option maxHeartbeats 800000 in
/-- Exact symmetric tail integral for a negative real power. -/
theorem integral_abs_rpow_compl_Icc {a H : ℝ} (ha : a < -1) (hH : 0 < H) :
    ∫ u : ℝ in (Set.Icc (-H) H)ᶜ, |u| ^ a =
      -2 * H ^ (a + 1) / (a + 1) := by
  have hPosInt : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi H) :=
    integrableOn_Ioi_rpow_of_lt ha hH
  have hNegInt : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Iio (-H)) := by
    have hPosInt' : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi (-(-H))) := by
      simpa only [neg_neg] using hPosInt
    have h : IntegrableOn (fun u : ℝ => (-u) ^ a) (Set.Iio (-H)) := by
      exact hPosInt'.comp_neg_Iio (c := -H)
    apply h.congr_fun
    intro u hu
    change (-u) ^ a = |u| ^ a
    rw [abs_of_neg (lt_trans hu (neg_neg_of_pos hH))]
    simp
  have hPosAbs : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Ioi H) := by
    apply hPosInt.congr_fun
    intro u hu
    change u ^ a = |u| ^ a
    rw [abs_of_pos (hH.trans hu)]
    exact measurableSet_Ioi
  have hDisjoint : Disjoint (Set.Iio (-H)) (Set.Ioi H) := by
    rw [Set.disjoint_left]
    intro u huNeg huPos
    change u < -H at huNeg
    change H < u at huPos
    linarith
  have hCompl : (Set.Icc (-H) H)ᶜ = Set.Iio (-H) ∪ Set.Ioi H := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hu : u < -H
      · exact Or.inl hu
      · exact Or.inr (lt_of_not_ge fun huH => h ⟨le_of_not_gt hu, huH⟩)
    · intro h hu
      rcases h with h | h <;> linarith
  rw [hCompl, setIntegral_union hDisjoint measurableSet_Ioi hNegInt hPosAbs]
  have hNegEq :
      ∫ u : ℝ in Set.Iio (-H), |u| ^ a = ∫ u : ℝ in Set.Ioi H, u ^ a := by
    rw [← integral_Iic_eq_integral_Iio]
    rw [← integral_comp_neg_Ioi H (fun u : ℝ => |u| ^ a)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change |-u| ^ a = u ^ a
    rw [abs_neg, abs_of_pos (hH.trans hu)]
  have hPosEq :
      ∫ u : ℝ in Set.Ioi H, |u| ^ a = ∫ u : ℝ in Set.Ioi H, u ^ a := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change |u| ^ a = u ^ a
    rw [abs_of_pos (hH.trans hu)]
  rw [hNegEq, hPosEq, integral_Ioi_rpow_of_lt ha hH]
  ring

theorem integrableOn_abs_rpow_compl_Icc {a H : ℝ} (ha : a < -1) (hH : 0 < H) :
    IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Icc (-H) H)ᶜ := by
  have hPosInt : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi H) :=
    integrableOn_Ioi_rpow_of_lt ha hH
  have hPosAbs : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Ioi H) := by
    apply hPosInt.congr_fun
    · intro u hu
      change u ^ a = |u| ^ a
      rw [abs_of_pos (hH.trans hu)]
    · exact measurableSet_Ioi
  have hNegAbs : IntegrableOn (fun u : ℝ => |u| ^ a) (Set.Iio (-H)) := by
    have hPosInt' : IntegrableOn (fun u : ℝ => u ^ a) (Set.Ioi (-(-H))) := by
      simpa only [neg_neg] using hPosInt
    have h : IntegrableOn (fun u : ℝ => (-u) ^ a) (Set.Iio (-H)) :=
      hPosInt'.comp_neg_Iio (c := -H)
    apply h.congr_fun
    intro u hu
    change (-u) ^ a = |u| ^ a
    rw [abs_of_neg (lt_trans hu (neg_neg_of_pos hH))]
    simp
  have hCompl : (Set.Icc (-H) H)ᶜ = Set.Iio (-H) ∪ Set.Ioi H := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor
    · intro h
      by_cases hu : u < -H
      · exact Or.inl hu
      · exact Or.inr (lt_of_not_ge fun huH => h ⟨le_of_not_gt hu, huH⟩)
    · intro h hu
      rcases h with h | h <;> linarith
  rw [hCompl]
  exact hNegAbs.union hPosAbs

end GuthMaynard.NativeMoment
