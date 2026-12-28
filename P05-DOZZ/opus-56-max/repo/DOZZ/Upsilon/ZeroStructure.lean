module

public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Upsilon.IntegralHolomorphy
public import DOZZ.Upsilon.FullShifts
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Real.Irrational

@[expose] public noncomputable section

open Complex MeasureTheory Set

namespace DOZZ.Proofs

variable {γ : ℝ}

/-- At the midpoint, the defining integrand vanishes pointwise. -/
theorem upsilonLog_center :
    upsilonLog γ (Q γ / 2) = 0 := by
  simp [upsilonLog, upsilonLogIntegrand]

/-- Every entire continuation has the normalization `Υ(Q/2) = 1`. -/
theorem IsUpsilon.center {U : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U) :
    U (Q γ / 2) = 1 := by
  have hQ : 0 < Q γ := by
    unfold Q
    positivity
  have hleft : 0 < (Q γ / 2 : ℂ).re := by
    simp_all
  have hright : (Q γ / 2 : ℂ).re < Q γ := by
    simp_all
  simp [hU.2 _ hleft hright, upsilonLog_center]

end DOZZ.Proofs

section

open Complex Filter Topology

noncomputable section

namespace DOZZ.Proofs

variable {γ : ℝ}

def upsilonBase (γ : ℝ) (z : ℂ) : ℂ := Complex.exp (upsilonLog γ z)

def upsilonStrip (γ : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < Q γ}

theorem upsilonStrip_isOpen (γ : ℝ) : IsOpen (upsilonStrip γ) := (Complex.isOpen_re_gt 0).inter (Complex.isOpen_re_lt _)

def upsilonB (γ : ℝ) : ℂ := ((γ / 2 : ℝ) : ℂ)

def upsilonShiftN (γ : ℝ) (n : ℕ) : ℂ := ((n : ℝ) * (γ / 2) : ℂ)

def upsilonRightFactor (γ : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (upsilonB γ * z) * (Complex.Gamma (1 - upsilonB γ * z))⁻¹ *
    upsilonB γ ^ (1 - (γ : ℂ) * z)

def upsilonLeftFactor (γ : ℝ) (z : ℂ) : ℂ :=
  upsilonB γ ^ ((γ : ℂ) * z - 1) * Complex.Gamma (1 - upsilonB γ * z) *
    (Complex.Gamma (upsilonB γ * z))⁻¹

def upsilonRightChart (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  upsilonBase γ (z - upsilonShiftN γ n) *
    ∏ j ∈ Finset.range n,
      upsilonRightFactor γ (z - upsilonShiftN γ (j + 1))

def upsilonLeftChart (γ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  upsilonBase γ (z + upsilonShiftN γ n) *
    ∏ j ∈ Finset.range n,
      upsilonLeftFactor γ (z + upsilonShiftN γ j)

def upsilonRightDomain (γ : ℝ) (n : ℕ) : Set ℂ :=
  {z | 0 < (z - upsilonShiftN γ n).re ∧ (z - upsilonShiftN γ n).re < Q γ}

def upsilonLeftDomain (γ : ℝ) (n : ℕ) : Set ℂ :=
  {z | 0 < (z + upsilonShiftN γ n).re ∧ (z + upsilonShiftN γ n).re < Q γ}

inductive UpsilonChartIndex where
  | left : ℕ → UpsilonChartIndex
  | right : ℕ → UpsilonChartIndex

def upsilonChartDomain (γ : ℝ) : UpsilonChartIndex → Set ℂ
  | .left n => upsilonLeftDomain γ n
  | .right n => upsilonRightDomain γ n

def upsilonChart (γ : ℝ) : UpsilonChartIndex → ℂ → ℂ
  | .left n => upsilonLeftChart γ n
  | .right n => upsilonRightChart γ n

theorem upsilonShiftN_re (γ : ℝ) (n : ℕ) :
    (upsilonShiftN γ n).re = n * (γ / 2) := by
  simp [upsilonShiftN]

theorem upsilonShiftN_succ (γ : ℝ) (n : ℕ) :
    upsilonShiftN γ (n + 1) = upsilonShiftN γ n + upsilonB γ := by
  simp [upsilonShiftN, upsilonB]
  ring

theorem upsilonRightArg_re (γ : ℝ) (n : ℕ) (z : ℂ) :
    (z - upsilonShiftN γ n).re = z.re - n * (γ / 2) := by
  simp [upsilonShiftN_re]

theorem upsilonLeftArg_re (γ : ℝ) (n : ℕ) (z : ℂ) :
    (z + upsilonShiftN γ n).re = z.re + n * (γ / 2) := by
  simp [upsilonShiftN_re]

theorem upsilon_Q_sub_B (γ : ℝ) : Q γ - γ / 2 = 2 / γ := by
  unfold Q
  ring

theorem upsilonB_ne_zero (hγ : 0 < γ) : upsilonB γ ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  positivity

theorem differentiableAt_upsilonRightFactor
    (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (upsilonRightFactor γ) z := by
  have hbzre : (upsilonB γ * z).re =  γ / 2  * z.re := by
    simp [upsilonB]
  have hArgRe : 0 < (upsilonB γ * z).re := by
    simp_all
  have hOneMinus : DifferentiableAt ℂ
      (fun w  => 1 - upsilonB γ * w) z := by fun_prop
  have hGamma  :=
    Complex.differentiableAt_Gamma (upsilonB γ * z) (by
      intro n hn
      apply  Complex.Gamma_ne_zero_of_re_pos hArgRe 
      grind)
  have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                             (g := fun w : ℂ => (Complex.Gamma w)⁻¹)
                                                             Complex.differentiable_one_div_Gamma.differentiableAt hOneMinus
  have hpow : DifferentiableAt ℂ
      (fun w : ℂ => upsilonB γ ^ (1 - (γ : ℂ) * w)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    grind [upsilonB_ne_zero]
  change DifferentiableAt ℂ
    (fun w => _ *
      _) z
  fun_prop

theorem differentiableAt_upsilonLeftFactor
    (hγ : 0 < γ) {z : ℂ} (hz : z.re < 2 / γ) :
    DifferentiableAt ℂ (upsilonLeftFactor γ) z := by
  have hbzre : (upsilonB γ * z).re =  γ / 2  * z.re := by
    simp [upsilonB]
  have hscale :  γ / 2  * z.re < 1 := by
    have hmul := mul_lt_mul_of_pos_left hz (by positivity)
    grind
  have hArgRe : 0 < (1 - upsilonB γ * z).re := by
    simp_all
  have hlin : DifferentiableAt ℂ (fun w  => upsilonB γ * w) z := by fun_prop
  have hGamma  :=
    Complex.differentiableAt_Gamma (1 - upsilonB γ * z) (by
      intro n hn
      apply  Complex.Gamma_ne_zero_of_re_pos hArgRe 
      grind)
  have hInvGammaComp  := DifferentiableAt.fun_comp' z 
                                                         (g := fun w : ℂ => (Complex.Gamma w)⁻¹)
                                                         Complex.differentiable_one_div_Gamma.differentiableAt hlin
  have hpow : DifferentiableAt ℂ
      (fun w : ℂ => upsilonB γ ^ ((γ : ℂ) * w - 1)) z := by
    apply DifferentiableAt.const_cpow
    · fun_prop
    grind [upsilonB_ne_zero]
  change DifferentiableAt ℂ
    (fun w => _ *
      _) z
  fun_prop

theorem differentiableAt_upsilonChart
    (hγ : 0 < γ) {i : UpsilonChartIndex} {z : ℂ}
    (hbase : DifferentiableOn ℂ (upsilonBase γ) (upsilonStrip γ))
    (hz : z ∈ upsilonChartDomain γ i) :
    DifferentiableAt ℂ (upsilonChart γ i) z := by
  cases i with
  | left n =>
    have hBaseComp : DifferentiableAt ℂ
        (fun w : ℂ => upsilonBase ..) z :=
      DifferentiableAt.fun_comp' z (f := fun w : ℂ => w + upsilonShiftN ..)
        (g := upsilonBase γ) (hbase.differentiableAt ((upsilonStrip_isOpen γ).mem_nhds (by assumption))) (by fun_prop)
    have hProd : DifferentiableAt ℂ
        (fun w : ℂ => ∏ j ∈ Finset.range n,
          upsilonLeftFactor γ (w + upsilonShiftN γ j)) z := by
      have hprod := DifferentiableAt.fun_finsetProd
        (u := Finset.range n)
        (f := fun (j : ℕ) (w : ℂ) => upsilonLeftFactor γ (w + upsilonShiftN γ j))
        (by
          intro j hj
          have hjcast : (j : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
          have hshift : (j : ℝ) * (γ / 2) + γ / 2 ≤ (n : ℝ) * (γ / 2) := by
            nlinarith
          exact DifferentiableAt.fun_comp' z
            
             (differentiableAt_upsilonLeftFactor hγ (by
              rw [upsilonLeftArg_re]
              have hzn := hz.2
              rw [upsilonLeftArg_re] at hzn
              have hQ := upsilon_Q_sub_B γ
              linarith)) (by fun_prop))
      assumption
    change DifferentiableAt ℂ
      (fun w => _ *
        _) z
    fun_prop
  | right n =>
    have hBaseArg  := hz
    have hShiftDiff : DifferentiableAt ℂ
        (fun w  => w - upsilonShiftN γ n) z := by fun_prop
    have hBaseComp  :=
      DifferentiableAt.fun_comp' z 
         (hbase.differentiableAt ((upsilonStrip_isOpen γ).mem_nhds hBaseArg)) hShiftDiff
    have hProd : DifferentiableAt ℂ
        (fun w  => ∏ j ∈ Finset.range n,
          upsilonRightFactor γ (w - upsilonShiftN γ (j + 1))) z := by
      have hprod := DifferentiableAt.fun_finsetProd
        (u := Finset.range n)
        (f := fun (j : ℕ) (w : ℂ) =>
          upsilonRightFactor γ _)
        (by
          intro j hj
          have hjn' : j + 1 ≤ n := Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
          change (z - upsilonShiftN γ n).re > 0 ∧
            (z - upsilonShiftN γ n).re < Q γ at hz
          exact DifferentiableAt.fun_comp' z
            (f := fun w : ℂ => w - upsilonShiftN γ (j + 1))
            (g := upsilonRightFactor γ) (differentiableAt_upsilonRightFactor hγ (by
              rw [upsilonRightArg_re] at hz
              rw [upsilonRightArg_re]
              exact lt_of_lt_of_le hz.1 (by
                gcongr))) (by fun_prop))
      assumption
    change DifferentiableAt ℂ
      (fun w => _ *
        _) z
    fun_prop

theorem upsilonLeftChart_eq_of_overlap_of_le
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hmn : m ≤ n)
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonLeftDomain γ m) (hn : z ∈ upsilonLeftDomain γ n) :
    upsilonLeftChart γ m z = upsilonLeftChart γ n z := by
  have hchain k : ∀ m : ℕ, m ≤ k →
        z ∈ upsilonLeftDomain γ m → z ∈ upsilonLeftDomain γ k →
        upsilonLeftChart γ m z = upsilonLeftChart γ k z := by
      induction k with
      | zero =>
          simp
      | succ k ih =>
          intro m hmle hmDom hkDom
          by_cases hmk : m = k + 1
          · grind
          · have hDomK : z ∈ upsilonLeftDomain γ k := by
                have hmk : m ≤ k :=  by omega 
                change _ ∧
                  _ at hmDom
                change 0 < (z + upsilonShiftN γ  k.succ ).re ∧
                  (z + upsilonShiftN γ  k.succ ).re < _ at hkDom
                change _ ∧
                  _
                have hmkR : (m : ℝ) * (γ / 2) ≤ (k : ℝ) * (γ / 2) := by
                  gcongr
                grind [upsilonLeftArg_re]
            have hadj : upsilonLeftChart γ (k + 1) z = upsilonLeftChart γ k z := by
                let v  := z + upsilonShiftN γ k
                have hv0  := hDomK.1
                have htranslate : z + upsilonShiftN γ (k + 1) = v + upsilonB γ := by
                  rw [upsilonShiftN_succ]
                  ring
                have hvQ : v.re < 2 / γ := by
                  have hupper := hkDom.2
                  rw [htranslate, Complex.add_re, show (upsilonB γ).re = γ / 2 by rfl] at hupper
                  have hQ := upsilon_Q_sub_B γ
                  linarith
                have hrec : upsilonLeftFactor γ v * upsilonBase γ (v + upsilonB γ) = upsilonBase γ v := by
                    calc
                      _ = upsilonLeftFactor γ v * (upsilonRightFactor γ v * upsilonBase γ v) := by
                        grind
                      _ = _ := by
                        rw [← mul_assoc, show upsilonLeftFactor γ v * upsilonRightFactor γ v = 1 by
                            have hbzre : (upsilonB γ * v).re =  γ / 2  * v.re := by
                              simp [upsilonB]
                            have hGamma : Complex.Gamma _ ≠ 0 :=
                              Complex.Gamma_ne_zero_of_re_pos (by
                                nlinarith)
                            have hscale :  γ / 2  * v.re < 1 := by
                              have hmul := mul_lt_mul_of_pos_left hvQ (by positivity)
                              grind
                            have hGamma1 : Complex.Gamma (1 - upsilonB γ * v) ≠ 0 :=
                              Complex.Gamma_ne_zero_of_re_pos (by
                                simp_all)
                            have hGamma' : Complex.Gamma (v * upsilonB γ) ≠ 0 := by
                              grind
                            have hGamma1' : Complex.Gamma (1 - v * upsilonB γ) ≠ 0 := by
                              grind
                            have hpow : upsilonB γ ^ (1 - γ * v) ≠ 0 :=
                              Complex.cpow_ne_zero_iff.mpr (Or.inl (upsilonB_ne_zero hγ))
                            change
                               upsilonB γ ^ ((γ : ℂ) * v - 1) *
                                Complex.Gamma _ *
                                (Complex.Gamma _)⁻¹  *
                              (Complex.Gamma _ *
                                (Complex.Gamma _)⁻¹ *
                                upsilonB γ ^ (1 - (γ : ℂ) * v)) = 1
                            rw [show (γ : ℂ) * v - 1 = -(1 - (γ : ℂ) * v) by ring, Complex.cpow_neg]
                            field_simp, one_mul]
                unfold upsilonLeftChart
                grind [Finset.prod_range_succ]
            grind
  grind

theorem upsilonLeftChart_eq_of_overlap
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonLeftDomain γ m) (hn : z ∈ upsilonLeftDomain γ n) :
    upsilonLeftChart γ m z = upsilonLeftChart γ n z := by
  rcases le_total m n with hmn | hnm
  · apply upsilonLeftChart_eq_of_overlap_of_le <;> assumption
  · exact (upsilonLeftChart_eq_of_overlap_of_le hγ hnm hshift hn hm).symm

theorem upsilonRightChart_eq_of_overlap_of_le
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hmn : m ≤ n)
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonRightDomain γ m) (hn : z ∈ upsilonRightDomain γ n) :
    upsilonRightChart γ m z = upsilonRightChart γ n z := by
  have hchain k : ∀ m : ℕ, m ≤ k →
        z ∈ upsilonRightDomain γ m → z ∈ upsilonRightDomain γ k →
        upsilonRightChart γ m z = upsilonRightChart γ k z := by
      induction k with
      | zero =>
          simp
      | succ k ih =>
          intro m hmle hmDom hkDom
          by_cases hmk : m = k + 1
          · grind
          · have hDomK : z ∈ upsilonRightDomain γ k := by
                have hmk : m ≤ k :=  by omega 
                change _ ∧
                  _ at hmDom
                change 0 < (z - upsilonShiftN γ  k.succ ).re ∧
                  (z - upsilonShiftN γ  k.succ ).re < _ at hkDom
                change _ ∧
                  _
                have hmkR : (m : ℝ) * (γ / 2) ≤ (k : ℝ) * (γ / 2) := by
                  gcongr
                grind [upsilonRightArg_re]
            have hadj : upsilonRightChart γ (k + 1) z = upsilonRightChart γ k z := by
                let v  := z - upsilonShiftN γ (k + 1)
                have htranslate : z - upsilonShiftN γ k = v + upsilonB γ := by
                  grind [upsilonShiftN_succ]
                have hstripShift := hshift v  hkDom.1  (by
                    have hupper := hDomK.2
                    rw [htranslate, Complex.add_re, show (upsilonB γ).re = γ / 2 by rfl] at hupper
                    have hQ := upsilon_Q_sub_B γ
                    linarith)
                unfold upsilonRightChart
                rw [Finset.prod_range_succ]
                grind
            grind
  grind

theorem upsilonRightChart_eq_of_overlap
    (hγ : 0 < γ) {m n : ℕ} {z : ℂ}
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hm : z ∈ upsilonRightDomain γ m) (hn : z ∈ upsilonRightDomain γ n) :
    upsilonRightChart γ m z = upsilonRightChart γ n z := by
  rcases le_total m n with hmn | hnm
  · apply upsilonRightChart_eq_of_overlap_of_le <;> assumption
  · exact (upsilonRightChart_eq_of_overlap_of_le hγ hnm hshift hn hm).symm

theorem upsilonLeftRightChart_eq_of_mem
    (hγ : 0 < γ) {z : ℂ} {m n : ℕ}
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hi : z ∈ upsilonLeftDomain γ m) (hj : z ∈ upsilonRightDomain γ n) :
    upsilonLeftChart γ m z = upsilonRightChart γ n z := by
  have hbase : z ∈ upsilonStrip γ := ⟨by
      change _ ∧ _ at hj
      rw [upsilonRightArg_re] at hj
      nlinarith, by
      change _ ∧
        _ at hi
      rw [upsilonLeftArg_re] at hi
      nlinarith⟩
  have hleft0 : z ∈ upsilonLeftDomain γ 0 := by
    simpa [upsilonLeftDomain, upsilonShiftN, upsilonStrip] using hbase
  have hright0 : z ∈ upsilonRightDomain γ 0 := by
    simpa [upsilonRightDomain, upsilonShiftN, upsilonStrip] using hbase
  have hleft := upsilonLeftChart_eq_of_overlap hγ hshift hi hleft0
  have hright := upsilonRightChart_eq_of_overlap hγ hshift hright0 hj
  simp_all [upsilonLeftChart, upsilonShiftN, upsilonRightChart]

theorem upsilonChart_eq_of_mem
    (hγ : 0 < γ) {z : ℂ} {i j : UpsilonChartIndex}
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    (hi : z ∈ upsilonChartDomain γ i) (hj : z ∈ upsilonChartDomain γ j) :
    upsilonChart γ i z = upsilonChart γ j z := by
  cases i with
  | left m =>
    cases j with
    | left n =>
      exact upsilonLeftChart_eq_of_overlap hγ hshift hi hj
    | right n =>
      exact upsilonLeftRightChart_eq_of_mem hγ hshift hi hj
  | right m =>
    cases j with
    | left n =>
      exact (upsilonLeftRightChart_eq_of_mem hγ hshift hj hi).symm
    | right n =>
      exact upsilonRightChart_eq_of_overlap hγ hshift hi hj

theorem exists_upsilonChartDomain
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) :
    ∃ i , z ∈ upsilonChartDomain γ i := by
  have hb : 0 < γ / 2 := by positivity
  have hQb : γ / 2 < Q γ := by
      unfold Q
      simp_all
  by_cases hzpos : 0 < z.re
  · let y  := z.re / (γ / 2)
    have hy0 : 0 ≤ y := by positivity
    by_cases hylt : y < 1
    · refine ⟨.right 0, ?_⟩
      change _ ∧
        _
      rw [upsilonRightArg_re]
      constructor
      · linarith
      · have hylt' : z.re / (γ / 2) < 1 := by assumption
        have hzlt : z.re < γ / 2 := by
          simpa using (div_lt_iff₀ hb).mp hylt'
        linarith
    · let N  := Nat.floor y
      have hNpos : 1 ≤ N := by
        aesop
      let n  := N - 1
      have hfloor  := Nat.floor_le hy0
      have hfloorlt  := Nat.lt_floor_add_one y
      have hxy : z.re = y * (γ / 2) := by
        grind
      have hscaledLow : ((N : ℝ) - 1) * (γ / 2) < z.re := by
        nlinarith
      have hscaledHigh : z.re < ((N : ℝ) + 1) * (γ / 2) := by
        nlinarith
      refine ⟨.right n, ?_⟩
      change _ ∧
        _
      rw [upsilonRightArg_re, show (n : ℝ) = (N : ℝ) - 1 by grind [Nat.cast_sub]]
      constructor
      · linarith
      · have hQ2 : 2 * (γ / 2) < Q γ := by
          linarith only [ show γ < Q γ by
              unfold Q
              have hb : γ / 2 < 2 / γ := by
                gcongr
              linarith ]
        linarith
  · let y  := -z.re / (γ / 2)
    have hy0 : 0 ≤ y := by
      bound
    let N  := Nat.floor y
    let n  := N + 1
    have hfloor  := Nat.floor_le hy0
    have hfloorlt  := Nat.lt_floor_add_one y
    have hncast : (n : ℝ) = (N : ℝ) + 1 := by grind
    have hxy : z.re = -(y * (γ / 2)) := by
      grind
    have hscaledLow : -z.re < (n : ℝ) * (γ / 2) := by
      nlinarith
    have hscaledHigh : (n : ℝ) * (γ / 2) ≤ y * (γ / 2) + γ / 2 := by
      nlinarith
    refine ⟨.left n, ?_⟩
    change _ ∧
      _
    grind [upsilonLeftArg_re]

def upsilonIndexAt
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) : UpsilonChartIndex :=
  Classical.choose (exists_upsilonChartDomain (γ := γ) hγ hγ2 z)

theorem upsilonIndexAt_mem
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) :
    z ∈ upsilonChartDomain γ (upsilonIndexAt hγ hγ2 z) :=
  Classical.choose_spec (exists_upsilonChartDomain  hγ hγ2 z)

def upsilonContinuationFunction
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2) (z : ℂ) : ℂ :=
  upsilonChart γ (upsilonIndexAt (γ := γ) hγ hγ2 z) z

theorem upsilonContinuation_eq_chart_of_mem
    {γ : ℝ}
    (hγ : 0 < γ) (hγ2 : γ < 2)
    (hshift : ∀ v , 0 < v.re → v.re < 2 / γ →
      upsilonBase γ (v + upsilonB γ) =
        upsilonRightFactor γ v * upsilonBase γ v)
    {z : ℂ} {i : UpsilonChartIndex} (hi : z ∈ upsilonChartDomain γ i) :
    upsilonContinuationFunction (γ := γ) hγ hγ2 z = upsilonChart γ i z := upsilonChart_eq_of_mem hγ hshift
                                                                      (upsilonIndexAt_mem  hγ hγ2 z) hi

/-- Existence of an entire Upsilon function from the defining strip integral and its first shift.
The continuation charts use the reciprocal-Gamma multiplier on the left half-plane. -/
theorem exists_IsUpsilon (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ U , IsUpsilon γ U := by
  apply  show ∀ (hbase : DifferentiableOn ℂ _ _) (hshift : ∀ z : ℂ, 0 < z.re → z.re < 2 / γ → upsilonBase γ (z + upsilonB γ) = upsilonRightFactor γ z * upsilonBase γ z), ∃ U , IsUpsilon γ U by
      intro hbase hshift
      let U  := upsilonContinuationFunction  hγ hγ2
      refine ⟨U, by
          intro z
          have hi  := upsilonIndexAt_mem  hγ hγ2 z
          exact (differentiableAt_upsilonChart hγ hbase hi).congr_of_eventuallyEq (by
              filter_upwards [(show IsOpen (upsilonChartDomain γ (upsilonIndexAt  hγ hγ2 z)) by
                  cases  upsilonIndexAt  hγ hγ2 z  with
                  | left n =>
                    exact isOpen_Ioo.preimage (by fun_prop)
                  | right n =>
                    exact isOpen_Ioo.preimage (by fun_prop)).mem_nhds hi] with w hw
              exact upsilonContinuation_eq_chart_of_mem  hγ hγ2 hshift hw), ?_⟩
      intro z hz0 hzQ
      have hleft0 : z ∈ upsilonLeftDomain γ 0 := by
        simpa [upsilonLeftDomain, upsilonShiftN] using ⟨hz0, hzQ⟩
      calc
        U z = upsilonChart γ (.left 0) z := rfl.trans (upsilonContinuation_eq_chart_of_mem  hγ hγ2 hshift hleft0)
        _ = Complex.exp _ := by
          simp [upsilonChart, upsilonLeftChart, upsilonShiftN, upsilonBase] 
  · intro z hz
    exact differentiable_exp.differentiableAt.comp_differentiableWithinAt z ((upsilonLog_differentiableOn hγ hγ2) z hz)
  · intro z hz0 hzQ
    simpa [upsilonBase, upsilonB, upsilonRightFactor, lFun, div_eq_mul_inv] using  exp_upsilonLog_shift_b hγ hz0 hzQ hγ2

end DOZZ.Proofs

end

end

section

open Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

theorem openStrip_mem_nhds (q : ℝ) (hq : 0 < q) :
    {z  | 0 < z.re ∧ z.re < q} ∈ 𝓝 ((q : ℂ) / 2) := by
  let S : Set ℂ := {z | 0 < z.re ∧ z.re < q}
  exact (show IsOpen S by exact isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by
dsimp [S]
simp_all)

/-- Uniqueness of `Υ_{γ/2}` (identity theorem on the strip). -/
theorem IsUpsilon.unique {U V : ℂ → ℂ} (hγ : 0 < γ) (hU : IsUpsilon γ U)
    (hV : IsUpsilon γ V) : U = V := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hU.1.analyticAt z) (fun z _ => hV.1.analyticAt z) (by
                                  filter_upwards [(openStrip_mem_nhds (Q γ) (by
                                       unfold Q
                                       positivity))] with z hz
                                  exact (hU.2 z hz.1 hz.2).trans (hV.2 z hz.1 hz.2).symm)

/-- Reflection symmetry `Υ(Q - z) = Υ(z)`. -/
theorem IsUpsilon.reflect {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) :
    U (Q γ - z) = U z := by
  have hratio : γ / 2 < 2 / γ := by
    gcongr
  have hγQ : γ < Q γ := by
    unfold Q
    linarith
  let S : Set ℂ := {w | 0 < w.re ∧ w.re < Q γ}
  have hS : S ∈ 𝓝 ((Q γ : ℂ) / 2) := by
    apply openStrip_mem_nhds <;> grind
  have hFunext := AnalyticOnNhd.eq_of_eventuallyEq (fun w _ => (show Differentiable ℂ (fun w  => U ((Q γ) - w)) by
      apply hU.1.comp
      fun_prop).analyticAt w) (fun w _ => hU.1.analyticAt w) (by
      filter_upwards [hS] with w hw
      dsimp [S] at hw
      have hw' : 0 < ((Q γ) - w).re ∧ ((Q γ) - w).re < Q γ := by
        simp_all
      exact ((hU.2 _ hw'.1 hw'.2).trans (by rw [show upsilonLog γ ((Q γ) - w) = upsilonLog γ w by
                                                apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
                                                intro t ht
                                                rw [upsilonLogIntegrand, upsilonLogIntegrand, show (Q γ / 2) - ((Q γ) - w) = -((Q γ / 2) - w) by ring]
                                                simp only [neg_sq, neg_mul, Complex.sinh_neg]])).trans (hU.2 w hw.1 hw.2).symm)
  grind

end DOZZ.Proofs

end

section

open Complex Filter Topology

namespace DOZZ.Proofs

variable {γ : ℝ}

def upsilonB_ZeroStructure (γ : ℝ) : ℂ := ((γ / 2 : ℝ) : ℂ)

def upsilonLeftFactor_ZeroStructure (γ : ℝ) : ℂ → ℂ :=
  (fun z : ℂ => upsilonB_ZeroStructure γ ^ ((γ : ℂ) * z - 1) *
    Complex.Gamma (1 - upsilonB_ZeroStructure γ * z)) *
  (fun z => (Complex.Gamma (upsilonB_ZeroStructure γ * z))⁻¹)

theorem upsilonB_cast (γ : ℝ) : upsilonB_ZeroStructure γ =  γ / 2  := Complex.ofReal_div γ 2

def upsilonShiftN_ZeroStructure (γ : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) * upsilonB_ZeroStructure γ

theorem upsilonShiftN_re_ZeroStructure (γ : ℝ) (n : ℕ) :
    (upsilonShiftN_ZeroStructure γ n).re = n * (γ / 2) := by
  simp [upsilonShiftN_ZeroStructure, upsilonB_ZeroStructure]

theorem upsilonShiftN_succ_ZeroStructure (γ : ℝ) (n : ℕ) :
    upsilonShiftN_ZeroStructure γ (n + 1) = upsilonShiftN_ZeroStructure γ n + upsilonB_ZeroStructure γ := by
  simp [upsilonShiftN_ZeroStructure]
  ring

/-- The derivative at zero is the value one half-period to the right. -/
theorem IsUpsilon.deriv_zero {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) : deriv U 0 = U (γ / 2) := by
  have hFactor0 : upsilonLeftFactor_ZeroStructure γ 0 = 0 := by
    simp [upsilonLeftFactor_ZeroStructure]
  have hProd := (show HasDerivAt (upsilonLeftFactor_ZeroStructure γ) 1 0 by
      have hrecip : HasDerivAt
          (fun z  => (Complex.Gamma (upsilonB_ZeroStructure γ * z))⁻¹) (upsilonB_ZeroStructure γ) 0 := by
        have hRecipAt : HasDerivAt (fun z  => (Complex.Gamma z)⁻¹) 1
            (upsilonB_ZeroStructure γ * (0 : ℂ)) := by
          exact (by
        have hRatio :
            (fun z  => (z * Complex.Gamma z)⁻¹) =ᶠ[𝓝[≠] (0 : ℂ)]
               fun z => z⁻¹ * (Complex.Gamma z)⁻¹  := by
          filter_upwards [ Complex.tendsto_self_mul_Gamma_nhds_zero.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0)) ] with z hz
          ring
        have hDiffSlope : Tendsto
            (fun z  => z⁻¹ • ((Complex.Gamma z)⁻¹ - (Complex.Gamma 0)⁻¹))
            (𝓝[≠] (0 : ℂ)) (𝓝 (1 : ℂ)) := by
          simpa using  (tendsto_congr' hRatio).mp (by simpa using Complex.tendsto_self_mul_Gamma_nhds_zero.inv₀ (by norm_num : (1 : ℂ) ≠ 0)) 
        exact (hasDerivAt_iff_tendsto_slope_zero).mpr (by grind))
        simpa only [Function.comp_def, one_mul] using
          HasDerivAt.comp _ hRecipAt (hasDerivAt_const_mul _ )
      simpa [upsilonLeftFactor_ZeroStructure, Complex.cpow_neg, show upsilonB_ZeroStructure γ ≠ 0 by
          apply Complex.ofReal_ne_zero.mpr
          positivity] using  (show DifferentiableAt ℂ (fun z : ℂ => upsilonB_ZeroStructure γ ^ ((γ : ℂ) * z - 1) * Complex.Gamma (1 - upsilonB_ZeroStructure γ * z)) 0 by
          have hpow : DifferentiableAt ℂ
              (fun z : ℂ => upsilonB_ZeroStructure γ ^ ((γ : ℂ) * z - 1)) 0 := by
            apply DifferentiableAt.const_cpow
            · fun_prop
            simp
          have hGammaComp : DifferentiableAt ℂ
              (fun z : ℂ => Complex.Gamma (1 - upsilonB_ZeroStructure γ * z)) 0 := by
            have hGammaAt : DifferentiableAt ℂ Complex.Gamma
                (1 - upsilonB_ZeroStructure γ * (0 : ℂ)) := by
              simpa using Complex.differentiableAt_Gamma_one
            fun_prop
          fun_prop).hasDerivAt.mul hrecip).mul (DifferentiableAt.fun_comp' 0 (f := fun z : ℂ => z + upsilonB_ZeroStructure γ)
                         (g := U) (hU.1 _) (by fun_prop)).hasDerivAt
  exact ((show HasDerivAt
(upsilonLeftFactor_ZeroStructure γ * fun z  => U (z + upsilonB_ZeroStructure γ))
(U (upsilonB_ZeroStructure γ)) 0 by grind).congr_of_eventuallyEq (by
      filter_upwards [(Complex.isOpen_re_lt (2 / γ)).mem_nhds (by simp_all)] with z hz
      have hFactorEq : upsilonLeftFactor_ZeroStructure γ z * U (z + upsilonB_ZeroStructure γ) = U z := by
        change   _ *
          _ *
          _⁻¹ * U _  = _
        rw [upsilonB_cast]
        simpa using  IsUpsilon.shift_b_reciprocal hγ hγ2 hU z hz 
      simp_all)).deriv.trans (by rw [upsilonB_cast])

theorem IsUpsilon.left_product {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) :
    ∀ N z,
      (∀ j ∈ Finset.range N, (z + upsilonShiftN_ZeroStructure γ j).re < 2 / γ) →
      U z = U (z + upsilonShiftN_ZeroStructure γ N) *
        ∏ j ∈ Finset.range N, upsilonLeftFactor_ZeroStructure γ (z + upsilonShiftN_ZeroStructure γ j) := by
  intro N
  induction N with
  | zero =>
      simp [upsilonShiftN_ZeroStructure]
  | succ N ih =>
      intro z hstage
      rw [← show upsilonLeftFactor_ZeroStructure .. * U _ = U z by
          change   _ *
            _ *
            _⁻¹ * U (z + upsilonB_ZeroStructure γ)  = _
          rw [upsilonB_cast]
          simpa using  IsUpsilon.shift_b_reciprocal hγ hγ2 hU z (by simpa [upsilonShiftN_ZeroStructure] using hstage 0 (by simp)) , ih _ (by
                                                                                                                         intro j hj
                                                                                                                         have h := hstage (j + 1) (by
                                                                                                                             grind)
                                                                                                                         grind [upsilonShiftN_succ_ZeroStructure]), show z + upsilonB_ZeroStructure γ + upsilonShiftN_ZeroStructure .. =
          z + upsilonShiftN_ZeroStructure .. by
          rw [upsilonShiftN_succ_ZeroStructure]
          ring, show  ∏ j ∈ Finset.range N,
            upsilonLeftFactor_ZeroStructure ..  =
          ∏ j ∈ Finset.range N,
            upsilonLeftFactor_ZeroStructure .. by
          apply Finset.prod_congr rfl
          intro j hj
          rw [show z + upsilonB_ZeroStructure γ + upsilonShiftN_ZeroStructure .. =
              z + upsilonShiftN_ZeroStructure .. by
              rw [upsilonShiftN_succ_ZeroStructure]
              ring], Finset.prod_range_succ']
      grind [upsilonShiftN_ZeroStructure]

theorem upsilon_arg_eq_lattice_iff (hγ : 0 < γ) (j n : ℕ) (z : ℂ) :
    upsilonB_ZeroStructure γ * (z + upsilonShiftN_ZeroStructure γ j) = -n ↔
      z = -(j * (γ / 2) + n * (2 / γ) : ℝ) := by
  have hb : upsilonB_ZeroStructure γ ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    positivity
  have hshiftCast : upsilonShiftN_ZeroStructure γ j =
      (((j : ℝ) * (γ / 2) : ℝ) : ℂ) := by
    change ((j : ℝ) : ℂ) * ((γ / 2 : ℝ) : ℂ) = _
    simp
  constructor
  · intro harg
    have hsolve : z = -(n : ℂ) / upsilonB_ZeroStructure γ - upsilonShiftN_ZeroStructure γ j := by
      grind
    rw [neg_div, show (n : ℂ) / upsilonB_ZeroStructure γ =
      (((n : ℝ) / (γ / 2) : ℝ) : ℂ) by
        change ((n : ℝ) : ℂ) / ((γ / 2 : ℝ) : ℂ) = _
        simp, hshiftCast, show (n : ℝ) / (γ / 2) = (n : ℝ) * (2 / γ) by ring] at hsolve
    aesop
  · intro h
    rw [h, hshiftCast, upsilonB_cast]
    push_cast
    field_simp [hγ.ne']
    ring

theorem upsilonLeftFactor_eq_zero_iff (hγ : 0 < γ) {z : ℂ}
    (hz : z.re ≤ 0) :
    upsilonLeftFactor_ZeroStructure γ z = 0 ↔
      ∃ n : ℕ, upsilonB_ZeroStructure γ * z = -n := by
  have hbR : 0 < γ / 2 := by positivity
  have hGamma1 : Complex.Gamma (1 - _ * z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      rw [Complex.sub_re, Complex.one_re, show (upsilonB_ZeroStructure γ * z).re =  γ / 2  * z.re by simp [upsilonB_ZeroStructure]]
      nlinarith)
  have hpow : upsilonB_ZeroStructure γ ^ (γ * z - 1) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by
      apply Complex.ofReal_ne_zero.mpr
      positivity))
  change  _ *
      _  *
      (Complex.Gamma _)⁻¹ = 0 ↔ _
  grind

theorem IsUpsilon.zero_left_iff {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) (hz : z.re ≤ 0) :
    U z = 0 ↔ ∃ m n : ℕ, z = -(m * (γ / 2) + n * (2 / γ) : ℝ) := by
  obtain ⟨N, hEnd0, hEndB⟩ :=  show ∃ N , 0 < (z + upsilonShiftN_ZeroStructure γ N).re ∧ (z + upsilonShiftN_ZeroStructure γ N).re ≤ γ / 2 by
      let y  := -z.re / (γ / 2)
      have hy : 0 ≤ y := by
        bound
      let N  := Nat.floor y + 1
      have hylt : y < N := by
        grind [Nat.lt_floor_add_one]
      have hNle : (N : ℝ) ≤ y + 1 := by
        grind [Nat.floor_le]
      have hzy : z.re = -(y * (γ / 2)) := by
        grind
      have hlow : 0 < z.re + N * (γ / 2) := by
        nlinarith
      have hupp : z.re + N * (γ / 2) ≤ γ / 2 := by
        nlinarith
      refine ⟨N, ?_, ?_⟩
      · grind [Complex.add_re, upsilonShiftN_re_ZeroStructure]
      grind [Complex.add_re, upsilonShiftN_re_ZeroStructure] 
  have hbpos : 0 < γ / 2 := by positivity
  have hStageLe : ∀ j ∈ Finset.range N,
      (z + upsilonShiftN_ZeroStructure γ j).re ≤ 0 := by
    intro j hj
    have hmul := mul_le_mul_of_nonneg_right
      (show (j : ℝ) + 1 ≤ (N : ℝ) by exact_mod_cast  Nat.succ_le_iff.mpr (Finset.mem_range.mp hj) )
      (by positivity)
    grind [Complex.add_re, upsilonShiftN_re_ZeroStructure]
  have hformula := IsUpsilon.left_product hγ hγ2 hU N z (by
      intro j hj
      have hjle := hStageLe j hj
      have hpos : 0 < 2 / γ := by positivity
      linarith)
  have hEndNe : U (z + upsilonShiftN_ZeroStructure γ N) ≠ 0 := by
    rw [hU.2 _ hEnd0 (by
        have hbQ : γ / 2 < Q γ := by
          unfold Q
          simp_all
        linarith)]
    simp
  constructor
  · intro hzero
    obtain ⟨j, hj, hfactor⟩ := Finset.prod_eq_zero_iff.mp ((show U z = 0 ↔
       ∏ j ∈ Finset.range N,
        upsilonLeftFactor_ZeroStructure γ (z + upsilonShiftN_ZeroStructure γ j)  = 0 by grind).mp hzero)
    obtain ⟨n, harg⟩ := (upsilonLeftFactor_eq_zero_iff hγ (hStageLe j hj)).mp hfactor
    have hrep := (upsilon_arg_eq_lattice_iff hγ ..).mp harg
    grind
  · rintro ⟨m, n, hrep⟩
    let y  := -z.re / (γ / 2)
    have hmle : m ≤ y := by
      apply (le_div_iff₀ hbpos).2
      simp_all
    have hmN : m < N := by
      have hEnd0' : 0 < z.re + N * (γ / 2) := by
        grind [Complex.add_re, upsilonShiftN_re_ZeroStructure]
      rw [show z.re = -(y * (γ / 2)) by grind] at hEnd0'
      have hyltNmul : y * (γ / 2) < N * (γ / 2) := by
        linarith
      have hyltN  := lt_of_mul_lt_mul_right hyltNmul hbpos.le
      exact_mod_cast lt_of_le_of_lt hmle hyltN
    have hprod :
         ∏ j ∈ _,
          upsilonLeftFactor_ZeroStructure γ (z + _)  = 0 :=
      Finset.prod_eq_zero_iff.mpr ⟨m, Finset.mem_range.mpr hmN, (upsilonLeftFactor_eq_zero_iff hγ (hStageLe m (by
                                                                                        grind))).2 ⟨n, (upsilon_arg_eq_lattice_iff hγ ..).2 hrep⟩⟩
    grind

/-- The zeros are the two reflected negative reciprocal-Gamma lattices. -/
theorem IsUpsilon.eq_zero_iff {U : ℂ → ℂ} (hγ : 0 < γ) (hγ2 : γ < 2)
    (hU : IsUpsilon γ U) (z : ℂ) :
    U z = 0 ↔ ∃ m n : ℕ, z = -(m * (γ / 2) + n * (2 / γ) : ℝ) ∨
      z = (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) := by
  constructor
  · intro hz
    by_cases hleft : z.re ≤ 0
    · obtain ⟨m, n, hrep⟩ :=
        (IsUpsilon.zero_left_iff hγ hγ2 hU z hleft).mp hz
      grind
    · by_cases hmid : z.re < Q γ
      · have hzexp := hU.2 z (lt_of_not_ge hleft) hmid
        simp_all
      · obtain ⟨m, n, hrep⟩ :=
          (IsUpsilon.zero_left_iff hγ hγ2 hU ((Q γ : ℂ) - z) (by simp_all)).mp (by
            grind [IsUpsilon.reflect])
        have hright : z = (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) := by
          calc
            z = (Q γ : ℂ) - ((Q γ : ℂ) - z) := by ring
            _ = (Q γ : ℂ) -
                 -((m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) : ℝ)  := by grind
            _ = _ := by
              push_cast
              ring
        grind
  · rintro ⟨m, n, hrep | hrep⟩
    · exact (IsUpsilon.zero_left_iff hγ hγ2 hU z (by
          rw [hrep]
          simp only [Complex.neg_re, Complex.ofReal_re]
          have hn : 0 ≤ (m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) := by positivity
          linarith)).2 ⟨m, n, hrep⟩
    · have hreflectRep : (Q γ : ℂ) - z =
          -((m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) : ℝ) := by
        calc
          _ = (Q γ : ℂ) - (Q γ + m * (γ / 2) + n * (2 / γ) : ℝ) := by
            grind
          _ = _ := by
            push_cast
            ring
      exact (IsUpsilon.reflect hγ hγ2 hU z).symm.trans ((IsUpsilon.zero_left_iff hγ hγ2 hU
                                        _ (by
                                          rw [hreflectRep]
                                          simp only [Complex.neg_re, Complex.ofReal_re]
                                          have hn : 0 ≤ (m : ℝ) * (γ / 2) + (n : ℝ) * (2 / γ) := by positivity
                                          linarith)).2
                                        ⟨m, n, hreflectRep⟩)

end DOZZ.Proofs

end
