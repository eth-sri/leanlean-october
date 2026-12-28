module

public import DOZZ.ShiftEquations.Strip.Representative
import DOZZ.Brownian.Reflection.RtheorIdentification
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Roots.ChargeGeometry
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import DOZZ.Upsilon.ZeroStructure
import Mathlib.Analysis.Convex.Basic
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Correlations.Tails.WilliamsAuxiliaryLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open Complex Set MeasureTheory

namespace DOZZ.Proofs

variable {γ μ a : ℝ} {U : ℂ → ℂ} (hγ2 : γ < 2) (hγ : 0 < γ) {b c : ℝ} (hμ : 0 < μ)
  (hU : IsUpsilon γ U) (A : Fin 3 → ℂ → ℂ) (h : ExtendedSeiberg3 γ a b c)
  (hs : ∀ n : ℕ, sExp γ a b c ≠ -(n : ℝ))

include hγ2 hγ hμ hU

/-- The normalized formula is meromorphic along every entire analytic charge curve. -/
theorem roots_formula_line_meromorphic (hA : ∀ i, Differentiable ℂ (A i)) :
    MeromorphicOn (fun z  =>
      (μ ^ ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ) /
        Complex.Gamma ((A 0 z + A 1 z + A 2 z - 2 * Q γ) / γ)) *
          dozzFormula γ μ U (A 0 z) (A 1 z) (A 2 z)) univ := by
  intro z _
  have ha i : AnalyticAt ℂ _ z := (hA i).analyticAt z
  have hS : AnalyticAt ℂ (fun w => (_ + _ + A .. - 2 * Q γ) / γ) z :=
    (((ha 0).add (ha 1)).add (ha 2)).sub analyticAt_const |>.div_const
  have hUa (f : _) : AnalyticAt ℂ f z → AnalyticAt ℂ (fun w => U _) z := (hU.1.analyticAt _).comp
  exact ((analyticAt_const.cpow hS (Complex.ofReal_mem_slitPlane.mpr hμ)).meromorphicAt.fun_div
           ((meromorphicAt_complexGamma).comp_analyticAt hS)).fun_mul (((analyticAt_const.cpow (by fun_prop) (Complex.ofReal_mem_slitPlane.mpr (dozzFormula_base_pos hγ hγ2 hμ))).mul (((analyticAt_const.mul (hUa _ (ha 0))).mul (hUa _ (ha 1))).mul (hUa _ (ha 2)))).meromorphicAt.fun_div ((((hUa _ (by fun_prop)).mul
                                                                (hUa _ (by fun_prop))).mul (hUa _ (by fun_prop))).mul (hUa _ (by fun_prop))).meromorphicAt)

include hs

omit hμ in
include h in
/-- Every denominator factor of the DOZZ expression is nonzero at finite extended charges. -/
theorem roots_dozz_denominator_ne_zero :
    U ((a + b + c - 2 * Q γ) / 2) * U ((a + b + c) / 2 - a) *
      U ((a + b + c) / 2 - b) * U ((a + b + c) / 2 - c) ≠ 0 := by
  obtain ⟨ht1, ht2, ht3⟩ := roots_extended_triangle hγ h
  obtain ⟨ha, hb, hc⟩ :=  show 0 < a ∧ 0 < b ∧ 0 < c by
      grind 
  have hu x (hx : 0 < x) (hxQ : x < Q γ) : U x ≠ 0 := by
    simp [hU.2 x hx hxQ]
  have h0 : U ((a + b + c - 2 * Q γ) / 2 : ℝ) ≠ 0 := by
      let w := (a + b + c - 2 * Q γ) / 2
      have hwlo : -(2 / γ) < w := by
        have hb := lt_of_lt_of_le h.2.2.2 (min_le_left ..)
        rw [show -sExp .. = (2 * Q γ - (a + b + c)) / γ by unfold sExp; ring] at hb
        have hb' := (div_lt_iff₀ hγ).mp hb
        have he' :  4 / γ ^ 2  * γ = 4 / γ := by field_simp
        grind
      have hwQ : w < Q γ := by
        have hQ : 0 < Q γ := by unfold Q; positivity
        dsimp only [w]
        linarith only [h.1, h.2.1, h.2.2.1, hQ]
      intro hz
      obtain ⟨m, n, hn | hn⟩ := (IsUpsilon.eq_zero_iff hγ hγ2 hU w).mp hz
      · have he : w = -(m * (γ / 2) + n * (2 / γ)) :=
          Complex.ofReal_inj.mp (by simp_all)
        have hn0 : n = 0 := by
          by_contra hne
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          have hm0 : 0 ≤ (m : ℝ) * (γ / 2) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_right hn1 (show (0 : ℝ) ≤ 2 / γ by positivity)
          grind
        subst n
        apply hs m
        unfold sExp
        grind
      · have he  := Complex.ofReal_inj.mp hn
        have hm0 : 0 ≤ m * (γ / 2) := by positivity
        have hn0 : 0 ≤ n * (2 / γ) := by positivity
        grind
  have h1 := hu ((a + b + c) / 2 - a) (by linarith) (by linarith only [h.2.1, h.2.2.1, ha])
  have h2 := hu ((a + b + c) / 2 - b) (by linarith) (by linarith only [h.1, h.2.2.1, hb])
  have h3 := hu ((a + b + c) / 2 - c) (by linarith) (by linarith only [h.1, h.2.1, hc])
  simp_all

/-- The normalized DOZZ expression is analytic along a charge curve at each finite extended triple. -/
theorem roots_formula_line_analyticAt (z : ℂ) (hA : ∀ i, AnalyticAt ℂ (A i) z) (h0 : A 0 z = a) (h1 : A 1 z = b) (h2 : A 2 z = c) (hα : ExtendedSeiberg3 γ a b c) :
    AnalyticAt ℂ (fun w => (μ ^ ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ) /
      Complex.Gamma ((A 0 w + A 1 w + A 2 w - 2 * Q γ) / γ)) *
        dozzFormula γ μ U (A 0 w) (A 1 w) (A 2 w)) z := by
  have hS : AnalyticAt ℂ (fun w => (_ + _ + A .. - 2 * Q γ) / γ) z :=
    (((hA 0).add (hA 1)).add (hA 2)).sub analyticAt_const |>.div_const
  have hUa (f : _) : AnalyticAt ℂ f z → AnalyticAt ℂ (fun w => U (f w)) z := (hU.1.analyticAt _).comp
  exact (show AnalyticAt ℂ .. by
      exact (analyticAt_const.cpow hS (Complex.ofReal_mem_slitPlane.mpr hμ)).fun_mul ((Complex.differentiable_one_div_Gamma.analyticAt _).comp hS)).mul (((analyticAt_const.cpow (by fun_prop)
                       (Complex.ofReal_mem_slitPlane.mpr (dozzFormula_base_pos hγ hγ2 hμ))).mul (((analyticAt_const.mul (hUa _ (hA 0))).mul (hUa _ (hA 1))).mul (hUa _ (hA 2)))).div ((((hUa _ (by fun_prop)).mul
                                          (hUa _ (by fun_prop))).mul (hUa _ (by fun_prop))).mul (hUa _ (by fun_prop))) (by grind [roots_dozz_denominator_ne_zero]))

omit hγ2 hμ hU hs

include h in
/-- The extended bounds become affine inequalities at fixed positive gamma. -/
theorem roots_extended_linear_bounds :
    2 * Q γ - (a + b + c) < 4 / γ ∧
      2 * Q γ - (a + b + c) < 2 * (Q γ - a) ∧
      2 * Q γ - (a + b + c) < 2 * (Q γ - b) ∧
      2 * Q γ - (a + b + c) < 2 * (Q γ - c) := by
  obtain ⟨h1, h2, h3⟩ := roots_extended_triangle hγ h
  have hb := lt_of_lt_of_le h.2.2.2 (min_le_left ..)
  rw [show -sExp .. = (2 * Q γ - (a + b + c)) / γ by unfold sExp; ring] at hb
  have hb' := (div_lt_iff₀ hγ).mp hb
  have he' :  4 / γ ^ 2  * γ = 4 / γ := by field_simp
  grind

/-- A strict near-Q cube with 3 eta below Q lies in the ordinary Seiberg domain. -/
theorem roots_extended_cube {η : ℝ} (hη : 3 * η < Q γ) (ha : Q γ - η < a) (haQ : a < Q γ) (hb : Q γ - η < b) (hbQ : b < Q γ) (hc : Q γ - η < c) (hcQ : c < Q γ) : ExtendedSeiberg3 γ a b c := by
  have h4 : 0 < 4 / γ := by positivity
  apply extendedSeiberg3_of_lt <;> grind

omit hγ

include hμ hs

/-- On the pole-free locus the complex normalization removes the real Gamma factor exactly. -/
theorem roots_unitVolume_normalization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ) :
     μ ^ (sExp γ a b c : ℂ) / Complex.Gamma (sExp γ a b c)  *
       structureConstant P M γ μ a b c  =
         unitVolumeStructureConstant P M γ a b c  := by
  have hGamma : Complex.Gamma (sExp γ a b c) ≠ 0 := Complex.Gamma_ne_zero  fun n hn =>
    hs n (Complex.ofReal_inj.mp (by grind [Complex.ofReal_neg, Complex.ofReal_natCast])) 
  rw [residue_structureConstant_eq_unitVolume, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.Gamma_ofReal, ← Complex.ofReal_cpow hμ.le]
  field_simp [show (Real.Gamma (sExp γ a b c) : ℂ) ≠ 0 by grind [Complex.Gamma_ofReal]]
  rw [show (μ ^  sExp ..  : ℝ) * ((μ ^ (-sExp ..) : ℝ) : ℂ) = 1 by exact_mod_cast  by simp [← Real.rpow_add hμ] , one_mul]

end DOZZ.Proofs
