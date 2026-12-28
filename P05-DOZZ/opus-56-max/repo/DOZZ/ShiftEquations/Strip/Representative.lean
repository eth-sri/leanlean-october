module

public import DOZZ.ShiftEquations.Strip.OriginLimit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.Correlations.ComplexifyNCharges
import Mathlib.Analysis.Complex.CauchyIntegral
public import DOZZ.Statements.FourPoint.GammaHalfMoment
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Topology.DiscreteSubset
import DOZZ.DOZZAlgebra.FormulaShiftB
public import DOZZ.Brownian.Reflection.RtheorIdentification
import DOZZ.Upsilon.ZeroStructure
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Meromorphic.Complex
public import DOZZ.Complex.Basic
public import DOZZ.Statements.ShiftEquations.TwoPoleWindow
public import DOZZ.Statements.Complex.RealUpperTail
public import DOZZ.Statements.GMC.EquatorGFFGMCWeightedCutoffBound

@[expose] public noncomputable section

open Filter Topology Set

namespace DOZZ.Proofs

variable {γ : ℝ} {f : ℂ → ℂ} {h a η ε : ℝ} (hγ : 0 < γ) {δ : ℝ} (hε₁ : γ / 2 < ε)
  (hf : MeromorphicOn f (horizontalStrip h)) (hε₂ : ε < 2 / γ) (hγ2 : γ < 2) (t : ℝ)
  (ha₁ : γ / 4 + ε / 2 < a) (hW : TwoPoleWindow γ η δ) (ha₂ : a < Q γ)

include hγ

/-- Sufficient linear conditions for the extended Seiberg bounds. -/
theorem extendedSeiberg3_of_lt {α₁ α₂ α₃ : ℝ} (h₁ : α₁ < Q γ) (h₂ : α₂ < Q γ) (h₃ : α₃ < Q γ) (h0 : 2 * Q γ - (α₁ + α₂ + α₃) < 4 / γ) (hk₁ : 2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₁)) (hk₂ : 2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₂)) (hk₃ : 2 * Q γ - (α₁ + α₂ + α₃) < 2 * (Q γ - α₃)) :
    ExtendedSeiberg3 γ α₁ α₂ α₃ := by
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [show -sExp .. = (2 * Q γ - (α₁ + α₂ + α₃)) / γ by
      unfold sExp
      ring]
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
  · have h := div_lt_div_of_pos_right h0 hγ
    grind [sq]
  · have h := div_lt_div_of_pos_right hk₁ hγ
    grind
  · have h := div_lt_div_of_pos_right hk₂ hγ
    grind
  · have h := div_lt_div_of_pos_right hk₃ hγ
    grind

include hε₁ hε₂ ha₁ ha₂

/-- The shifted triple `(a - γ/2, ε, a)` is in the extended domain for `γ/4 + ε/2 < a < Q`. -/
theorem extendedSeiberg3_shift : ExtendedSeiberg3 γ (a - γ / 2) ε a := by
  grind [Q, extendedSeiberg3_of_lt]

/-- The raised triple `(a, ε + γ/2, a)` is in the extended domain for `γ/4 + ε/2 < a < Q`. -/
theorem extendedSeiberg3_raise : ExtendedSeiberg3 γ a (ε + γ / 2) a := by
  grind [Q, extendedSeiberg3_of_lt]

omit hγ hε₁ hε₂ ha₁ ha₂

/-- The charge triple `(z - γ/2, ε, z)`. -/
def shiftTriple (γ ε : ℝ) (z : ℂ) : Fin 3 → ℂ := ![z - (γ : ℂ) / 2, (ε : ℂ), z]

/-- The charge triple `(z, ε + γ/2, z)`. -/
def raiseTriple (γ ε : ℝ) (z : ℂ) : Fin 3 → ℂ := ![z, (ε : ℂ) + (γ : ℂ) / 2, z]

theorem differentiable_shiftTriple : Differentiable ℂ (shiftTriple γ ε) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id.sub_const _
  · exact differentiable_const _
  · exact differentiable_id

theorem differentiable_raiseTriple : Differentiable ℂ (raiseTriple γ ε) := by
  rw [differentiable_pi]
  intro i
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const _
  · exact differentiable_id

theorem shiftTriple_ofReal :
    shiftTriple γ ε t = complexifyNCharges ![t - γ / 2, ε, t] := by
  funext i
  fin_cases i <;> simp [shiftTriple, complexifyNCharges]

theorem raiseTriple_ofReal :
    raiseTriple γ ε t = complexifyNCharges ![t, ε + γ / 2, t] := by
  funext i
  fin_cases i <;> simp [raiseTriple, complexifyNCharges]

/-- `lFun` composed with an analytic function is meromorphic. -/
theorem meromorphicAt_lFun_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    MeromorphicAt (fun w => lFun (f w)) z := ((meromorphicAt_complexGamma).comp_analyticAt  hf).fun_div ((meromorphicAt_complexGamma).comp_analyticAt 
                                                           (analyticAt_const.sub hf))

/-- The total shift coefficient vanishes only on a codiscrete exceptional set, when its constant
factor `l(-χ²)` is nonzero. -/
theorem eventually_shiftCoeffA_ne_zero {χ α₂ α₃ : ℂ} (hχ : χ ≠ 0) (h0 : lFun (-χ ^ 2) ≠ 0) :
    ∀ᶠ z in codiscrete ℂ, shiftCoeffA γ χ z α₂ α₃ ≠ 0 := by
  have hχ2  := div_ne_zero hχ two_ne_zero
  filter_upwards [ eventually_affine_lFun_ne_zero  (d := 0) hχ ,  eventually_affine_lFun_ne_zero (c := χ) (d := -χ ^ 2) hχ ,  eventually_affine_lFun_ne_zero (c := -(χ / 2)) (d := χ / 2 * (α₂ + α₃ - χ))
                  (neg_ne_zero.mpr hχ2) ,  eventually_affine_lFun_ne_zero (c := χ / 2)
                      (d := χ / 2 * (α₂ + α₃ - χ - 2 * Q γ)) hχ2 ,  eventually_affine_lFun_ne_zero (c := χ / 2) (d := χ / 2 * (α₂ - α₃ - χ)) hχ2 ,  eventually_affine_lFun_ne_zero (c := χ / 2) (d := χ / 2 * (α₃ - α₂ - χ)) hχ2 ] with z h1 h2 h3 h4 h5 h6
  unfold shiftCoeffA
  grind

/-- An Upsilon is zero-free on the strip `0 < Re z < Q`, where it is an exponential. -/
theorem IsUpsilon.ne_zero_of_re {U : ℂ → ℂ} (hU : IsUpsilon γ U) {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < Q γ) : U z ≠ 0 := by
  simp [hU.2 z h0 h1]

include hγ hγ2 in
/-- The positive real base of the DOZZ power factor. -/
theorem dozzFormula_base_pos {μ : ℝ} (hμ : 0 < μ) :
    0 < dozzBase γ μ * (γ / 2) ^ (2 - γ ^ 2 / 2) :=
  mul_pos (dozzBase_pos hγ hγ2 hμ) (by positivity)

/-- **The shift coefficient is meromorphic in its first charge.** -/
theorem meromorphic_shiftCoeffA {χ α₂ α₃ : ℂ} :
    Meromorphic  fun z => shiftCoeffA γ χ z α₂ α₃  := by
  intro x
  exact ((((MeromorphicAt.const ..).mul (meromorphicAt_lFun_comp   (by fun_prop))).mul (meromorphicAt_lFun_comp   (by fun_prop))).mul (meromorphicAt_lFun_comp 
                           (by fun_prop))).div (((meromorphicAt_lFun_comp
                                      (by fun_prop)).mul (meromorphicAt_lFun_comp
                                             (by fun_prop))).mul (meromorphicAt_lFun_comp
                                                     (by fun_prop)))

include hf

/-- Meromorphy is preserved by a real translation of the variable. -/
theorem MeromorphicOn.comp_add_ofReal : MeromorphicOn (fun z => f (z + t)) (horizontalStrip h) := fun z hz =>
  (hf _ (add_ofReal_mem_horizontalStrip t hz)).comp_analyticAt (g := fun w => w + (t : ℂ))
    (by fun_prop)

/-- Meromorphy is preserved by a reflection of the variable across a real point. -/
theorem MeromorphicOn.comp_ofReal_sub : MeromorphicOn (fun z => f (t - z)) (horizontalStrip h) := fun z hz =>
  (hf _ (by
      have hz' : _ < h := hz
      change _ < h
      simpa using hz')).comp_analyticAt 
    (by fun_prop)

omit hf

/-- Horizontal strips are preconnected. -/
theorem isPreconnected_horizontalStrip : IsPreconnected (horizontalStrip h) := (show Convex ℝ _ by
                                                                             intro x hx y hy a b ha hb hab
                                                                             change |(_ + b • y).im| < h
                                                                             have hx' : _ < h := hx
                                                                             have hy' : _ < h := hy
                                                                             simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
                                                                               Complex.ofReal_im, zero_mul, add_zero]
                                                                             calc |a * x.im + b * y.im| < a * h + b * h := ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])).trans_lt (by
                                                                                     rcases ha.lt_or_eq with ha' | ha'
                                                                                     · nlinarith
                                                                                     nlinarith)
                                                                               _ = h := by grind).isPreconnected

include hγ hγ2

theorem four_div_sq_gt_one : 1 < 4 / γ ^ 2 := by
  rw [one_lt_div (by positivity)]
  nlinarith

omit hγ2 in
/-- The one-insertion error ceiling is positive below the moment ceiling. -/
theorem oneInsertionErrorCeiling_pos {α : ℝ} (hp0 : 0 ≤ reflectionExponent γ α) (hp : reflectionExponent γ α < 4 / γ ^ 2) :
    0 < oneInsertionErrorCeiling γ α := by
  unfold oneInsertionErrorCeiling oneInsertionMomentCeiling
  have h2γ : 0 < 2 / γ ^ 2 := by positivity
  have h1 : _ < min (reflectionExponent γ α + _) _ :=
    lt_min (by linarith) hp
  positivity

/-- **Admissible two-pole windows exist for every small `η`.** -/
theorem exists_twoPoleWindow :
    ∃ η₀ , 0 < η₀ ∧ ∀ η , 0 < η → η < η₀ → ∃ δ , TwoPoleWindow γ η δ := by
  have h4 := four_div_sq_gt_one hγ hγ2
  have hγh : γ / 2 < 2 / γ := by
    gcongr
  have hsq : (2 / γ - γ / 2) * (2 / γ) = 4 / γ ^ 2 - 1 := by
    grind
  set e₀ := min (2 / γ ^ 2) (4 / γ ^ 2 - 1) / (1 + 4 / γ ^ 2) with he₀
  refine ⟨min (min (2 / γ - γ / 2) (min (γ / 4) (1 / (2 * γ)))) (γ * min e₀ (1 / 2) / 8),
    by positivity, ?_⟩
  intro η hη hη₀
  have hη1  :=
    lt_of_lt_of_le hη₀ (min_le_left ..)
  have hη2  := lt_of_lt_of_le hη₀ (min_le_right ..)
  have hηa  := lt_of_lt_of_le hη1 (min_le_left ..)
  have hηb  :=
    lt_of_lt_of_le hη1 ((min_le_right ..).trans (min_le_left ..))
  have hp₂ : reflectionExponent γ (2 / γ + η) = 1 - 2 * η / γ := by
    unfold reflectionExponent Q
    grind
  have hp₃ : reflectionExponent γ (Q γ - η - γ / 2) = 1 + 2 * η / γ := by
    unfold reflectionExponent Q
    grind
  have h2ηγ : 2 * η / γ < 4 / γ ^ 2 - 1 := by
    rw [← hsq, show 2 * η / γ = η * (2 / γ) by ring]
    gcongr
  have h2ηγ' : 2 * η / γ < 1 / 2 := by
    rw [div_lt_iff₀ hγ]
    linarith
  have h2ηγ0 : 0 < 2 * η / γ := by positivity
  have hE₃  :=
    oneInsertionErrorCeiling_pos hγ (by linarith) (by linarith)
  set E₂ := oneInsertionErrorCeiling γ (2 / γ + η) with hE₂def
  set E₃ := oneInsertionErrorCeiling γ (Q γ - η - γ / 2) with hE₃def
  have hmE : min .. ≤ min E₂ (1 / 2) := min_le_min ( by
      unfold oneInsertionErrorCeiling oneInsertionMomentCeiling
      set p := reflectionExponent γ _
      have hk : min (2 / γ ^ 2) (4 / γ ^ 2 - 1) ≤ min (p + 2 / γ ^ 2) (4 / γ ^ 2) - p := by
        grind
      have hk0 : 0 ≤ min _ (4 / γ ^ 2 - 1) := le_min (show 0 < 2 / γ ^ 2 by positivity).le (by linarith)
      bound  : e₀ ≤ oneInsertionErrorCeiling ..) le_rfl
  set sa := 4 / γ - γ - 2 * η with hsa
  set sb := γ - 4 * η with hsb
  set sc := γ * min E₂ (1 / 2) - 4 * η with hsc
  set sd := γ * min E₃ (1 / 2 - η / γ) with hsd
  have h4γ : 4 / γ = 2 * (2 / γ) := by ring
  have hsa0 : 0 < sa := by linarith
  have hsb0 : 0 < sb := by linarith
  have hsc0 : 0 < sc := by
    nlinarith
  have hhalf : 0 < 1 / 2 - η / γ := by
    grind
  have hsd0  := mul_pos hγ (lt_min hE₃ hhalf)
  set δ := min (min sa sb) (min sc sd) / 2 with hδ
  have hδa : δ < sa := by
    grind
  have hδb : δ < sb := by
    grind
  have hδc : δ < sc := by
    grind
  have hδd : δ < sd := by
    grind
  refine ⟨δ, hη, hη1, by positivity, by linarith, by linarith, ?_⟩
  unfold twoInsertionTailCeiling twoInsertionPointLoss
  rw [hp₂, hp₃, show (Q γ - (2 / γ + η)) / γ = 1 / 2 - η / γ by
      unfold Q
      grind, show (Q γ - (Q γ - η - γ / 2)) / γ = 1 / 2 + η / γ by grind, ← hE₂def, ← hE₃def]
  -- the first term
  have hX : (4 * η + δ) / γ < min E₂ (1 / 2) := by
    rw [div_lt_iff₀ hγ, mul_comm]
    linarith
  have hY : δ / γ < min E₃ (1 / 2 - η / γ) := by
    rw [div_lt_iff₀ hγ, mul_comm]
    assumption
  grind

omit hγ2

/-- The moment threshold of the pole of charge `2/γ + η`. -/
theorem reflectionExponent_pole :
    reflectionExponent γ (2 / γ + η) = 1 - 2 * η / γ := by
  grind [reflectionExponent, Q]

omit hγ

include hW

theorem window_eta_pos : 0 < η := hW.1

theorem window_delta_pos : 0 < δ := hW.2.2.1

theorem window_eta_lt_quarter : η < γ / 4 :=
  lt_of_lt_of_le hW.2.1 (by simp)

include hγ hγ2

theorem window_eta_le_two_div : η ≤ 2 / γ := by
  have h := window_eta_lt_quarter hW
  have : γ / 4 ≤ 2 / γ := by
    bound
  linarith

omit hγ2 in
/-- The pole threshold `p = 1 - 2η/γ` is positive on the window. -/
theorem window_threshold_pos :
    0 < 1 - 2 * η / γ := by
  have h := window_eta_lt_quarter hW
  bound

/-- **The window leaves Hölder room**: `(2η + δ)/γ < (1 - 2η/γ)(1 - γ²/4)`. -/
theorem window_holder_room :
    (2 * η + δ) / γ < (1 - 2 * η / γ) * (1 - γ ^ 2 / 4) := by
  have hp0 := window_threshold_pos hγ hW
  have hceil := hW.2.2.2.2.2
  set p : ℝ := 1 - 2 * η / γ with hp
  set a : ℝ := 4 / γ ^ 2 with ha
  have hrefl  := reflectionExponent_pole (η := η) hγ
  have hp1 : p ≤ 1 := by
    have : 0 ≤ 2 * η / γ := div_nonneg (by linarith [window_eta_pos hW]) hγ.le
    linarith
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ (by positivity)]
    nlinarith
  have hMc : oneInsertionMomentCeiling γ (2 / γ + η) ≤ a := by
    rw [oneInsertionMomentCeiling]
    grind
  have hMc0 : 0 ≤ oneInsertionMomentCeiling γ (2 / γ + η) := by
    grind [oneInsertionMomentCeiling]
  have herr : oneInsertionErrorCeiling γ (2 / γ + η) ≤ (a - p) / (1 + a) := by
    rw [oneInsertionErrorCeiling, hrefl, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hceil' : twoInsertionTailCeiling γ (2 / γ + η) (Q γ - η - γ / 2) ≤
      p + (a - p) / (1 + a) := by
    simp_all [twoInsertionTailCeiling, twoInsertionPointLoss]
  have hid : p + (a - p) / (1 + a) - 1 = (p * a - 1) / (1 + a) := by
    grind
  refine (show (2 * η + δ) / γ < (p * a - 1) / (1 + a) by linarith).trans_le ?_
  rw [show γ ^ 2 / 4 = 1 / a by grind, div_le_iff₀ (by linarith), show p * (1 - 1 / a) * (1 + a) = p * a - p / a by grind]
  bound

omit hγ hγ2 hW

/-- Restricting exceptions to a set whose closure stays in the original open domain makes
them globally codiscrete. The closure condition also covers the new boundary. -/
theorem codiscreteWithin_restrict_closure
    {S T : Set ℂ} (hS : IsOpen S) (hTS : closure T ⊆ S)
    {p : ℂ → Prop} (hp : ∀ᶠ z in codiscreteWithin S, p z) :
    ∀ᶠ z in codiscrete ℂ, z ∈ T → p z := by
  apply mem_codiscrete_iff_forall_mem_nhdsNE.mpr
  intro z
  by_cases hz : z ∈ closure T
  · have hzS := hTS hz
    filter_upwards [ eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hp z hzS ,  (show ∀ᶠ w in _, w ∈ S from hS.mem_nhds hzS).filter_mono nhdsWithin_le_nhds ] with w hw hSw _
    grind
  · filter_upwards [ (show ∀ᶠ w in _, _ from
                       isClosed_closure.isOpen_compl.mem_nhds hz).filter_mono nhdsWithin_le_nhds ] with w hw hwT
    grind [subset_closure]

end DOZZ.Proofs
