module

public import CountCore
public import AdjacentZeroDensity
public import DashedInitialActualDensity
public import GuthMaynard.Improvement.CurveUniformization
public import GuthMaynard.Improvement.NativeIngham
public import GuthMaynard.Improvement.WeakShortDensity
public import LaterPairs.NativeSharpRow6
public import LaterPairs.NativeSharpRows78
public import LiteratureDensity.Bounds
public import MathCollab.Density.Stronger.NativeDensity
public import RightSolidActualDensity
public import ThirdZeroDensity
public import TraceAlternatives.NativeCubeRows34
public import TraceAlternatives.NativeUniversalRows45
public import TwoTermZeroDensity
public import WrittenDensity.Uniform

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal
public section
namespace LewkoDensityPalomar

private lemma of_db {σ p q ε : ℝ} (h : Montgomery.WrittenDensity.DensityBound σ p ε)
    (he : p = q := by ring) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (q + ε)) :=
  bound_of_literal (he ▸ Montgomery.WrittenDensity.density_literal h)

private lemma of_unif {a b ε : ℝ} {f g : ℝ → ℝ}
    (h : ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, a ≤ σ → σ ≤ b → 2 ≤ T →
      (MathCollab.Density.zetaDensityCount σ T : ℝ) ≤ C * T ^ (f σ + ε))
    (he : ∀ σ, f σ = g σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, a ≤ σ → σ ≤ b → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (g σ + ε)) := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun σ T hlo hhi hT => ?_⟩
  obtain ⟨F, hF⟩ := exact_zero_set_exists σ T
  have hFeq : F = MathCollab.Density.zetaZeroFinset σ (-T) T := by
    ext ρ; rw [hF, MathCollab.Density.mem_zetaDensityFinset]
    simp only [MathCollab.Density.IsNontrivialZetaZero, and_assoc]
  rw [zeroCount_eq_finset σ T F hF, ← ENNReal.ofReal_natCast, hFeq, ← he σ]
  exact ENNReal.ofReal_le_ofReal (hb σ T hlo hhi hT)

theorem provider_P1 {σ ε : ℝ} (hlo : (1/2 : ℝ) ≤ σ)
    (hhi : σ ≤ (7/10 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((-3/(σ - 2))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_1 hlo hhi hε)

theorem provider_P2 {σ ε : ℝ} (hlo : (7/10 : ℝ) ≤ σ)
    (hhi : σ < (19/25 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((15/(5*σ + 3))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_2 hlo hhi hε)

theorem provider_P3 {σ ε : ℝ} (hlo : (19/25 : ℝ) ≤ σ)
    (hhi : σ < (127/167 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/(8*σ - 2))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_3 hlo hhi hε)

theorem provider_P4 {σ ε : ℝ} (hlo : (127/167 : ℝ) ≤ σ)
    (hhi : σ < (13/17 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((15/(13*σ - 3))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_4 hlo hhi hε)

theorem provider_P5 {σ ε : ℝ} (hlo : (13/17 : ℝ) ≤ σ)
    (hhi : σ < (17/22 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(5*σ - 1))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_5 hlo hhi hε)

theorem provider_P6 {σ ε : ℝ} (hlo : (17/22 : ℝ) ≤ σ)
    (hhi : σ < (41/53 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((2/(9*σ - 6))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_6 hlo hhi hε)

theorem provider_P7 {σ ε : ℝ} (hlo : (41/53 : ℝ) ≤ σ)
    (hhi : σ < (7/9 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/(7*σ - 1))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_7 hlo hhi hε)

theorem provider_P8 {σ ε : ℝ} (hlo : (7/9 : ℝ) ≤ σ)
    (hhi : σ < (1867/2347 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/(16*σ - 8))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_tty_8 hlo hhi hε)

theorem provider_P9 {σ ε : ℝ} (hlo : (23/29 : ℝ) ≤ σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(2*σ))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_kerr6 hlo hhi hε)

theorem provider_P10 {σ ε : ℝ} (hlo : (7/10 : ℝ) < σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(10*σ - 7))*(1-σ)) + ε)) :=
  of_db (Montgomery.LiteratureDensity.source_extra_baseline_full_hb hlo hhi hε)

theorem provider_P11 {σ ε : ℝ} (hlo : (9/13 : ℝ) ≤ σ)
    (hhi : σ ≤ (5/7 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((18/(7*σ+3))*(1-σ)) + ε)) :=
  of_db (GuthMaynard.Improvement.short_density hlo hhi hε)

theorem provider_P12 {σ ε : ℝ} (hlo : (5/7 : ℝ) ≤ σ)
    (hhi : σ ≤ (3/4 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/4)*(1-σ)) + ε)) := by
  refine of_db ?_ rfl
  by_cases hc : σ ≤ (113/153 : ℝ)
  · apply Montgomery.WrittenDensity.density_weaken (Montgomery.RationalMoment.adjacent_density_second hlo hc hε)
    have hA : (12 : ℝ) / (9 * σ - 1) ≤ 9 / 4 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ)
    linarith [show 12 * (1 - σ) / (9 * σ - 1) = 12 / (9 * σ - 1) * (1 - σ) by ring]
  · apply Montgomery.WrittenDensity.density_weaken (Montgomery.RationalMoment.third_density_segment (by linarith) hhi hε)
    have hA : (255 : ℝ) / (153 * σ + 7) ≤ 9 / 4 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    have hp := mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ)
    linarith [show 255 * (1 - σ) / (153 * σ + 7) = 255 / (153 * σ + 7) * (1 - σ) by ring]

theorem provider_P13 {σ ε : ℝ} (hlo : (3/4 : ℝ) < σ)
    (_hhi : σ < (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(2*σ))*(1-σ)) + ε)) :=
  of_db (MathCollab.Density.Stronger.stronger_density_bound_native hlo hε)

theorem provider_P14 {σ ε : ℝ} (hlo : (7/10 : ℝ) ≤ σ)
    (hhi : σ ≤ (5/7 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(8*σ-3))*(1-σ)) + ε)) :=
  if h : σ ≤ (12/17 : ℝ) then of_db (Montgomery.WrittenDensity.source_v7_A_1 hlo h hε)
  else of_db (Montgomery.RationalMoment.two_term_density_first (by linarith) hhi hε)

theorem provider_P15 {σ ε : ℝ} (hlo : (5/7 : ℝ) ≤ σ)
    (hhi : σ ≤ (113/153 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((12/(9*σ-1))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.adjacent_density_second hlo hhi hε)

theorem provider_P16 {σ ε : ℝ} (hlo : (113/153 : ℝ) ≤ σ)
    (hhi : σ ≤ (3/4 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((255/(153*σ+7))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.third_density_segment hlo hhi hε)

theorem provider_P17 {σ ε : ℝ} (hlo : (7/9 : ℝ) ≤ σ)
    (hhi : σ ≤ (29359/37574 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(11*σ-7))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.density_right_solid_first hlo hhi hε)

theorem provider_P18 {σ ε : ℝ} (hlo : (29359/37574 : ℝ) ≤ σ)
    (hhi : σ ≤ (1015/1294 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((4744/(4870*σ-1283))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.density_right_solid_second hlo hhi hε)

theorem provider_P19 {σ ε : ℝ} (hlo : (1015/1294 : ℝ) ≤ σ)
    (hhi : σ ≤ (353/447 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6154/(6354*σ-1693))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.density_right_solid_third hlo hhi hε)

theorem provider_P20 {σ ε : ℝ} (hlo : (353/447 : ℝ) ≤ σ)
    (hhi : σ ≤ (467/586 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3782/(3936*σ-1065))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.density_right_solid_fourth hlo hhi hε)

theorem provider_P21 {σ ε : ℝ} (hlo : (467/586 : ℝ) ≤ σ)
    (hhi : σ ≤ (289/358 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((2168/(2282*σ-631))*(1-σ)) + ε)) :=
  if h : σ ≤ (4/5 : ℝ) then of_db (Montgomery.RationalMoment.RightDetector.density_right_solid_fifth hlo h hε)
  else of_db (Montgomery.RationalMoment.RightDetector.density_dashed_first (by linarith) hhi hε)

theorem provider_P22 {σ ε : ℝ} (hlo : (289/358 : ℝ) ≤ σ)
    (hhi : σ ≤ (163/198 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((566/(606*σ-173))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.density_dashed_second hlo hhi hε)

theorem provider_P23 {σ ε : ℝ} (hlo : (163/198 : ℝ) ≤ σ)
    (hhi : σ ≤ (7873/9370 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((31544/(35670*σ-11203))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.Physical.density_cube_row3 hlo hhi hε)

theorem provider_P24 {σ ε : ℝ} (hlo : (7873/9370 : ℝ) ≤ σ)
    (hhi : σ ≤ (2018/2375 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((1261710/(1447460*σ-465509))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.Physical.density_universal_row4 hlo hhi hε)

theorem provider_P25 {σ ε : ℝ} (hlo : (2018/2375 : ℝ) ≤ σ)
    (hhi : σ ≤ (1959705/2298302 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3066/(3616*σ-1215))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.Physical.density_universal_row5 hlo hhi hε)

theorem provider_P26 {σ ε : ℝ} (hlo : (1959705/2298302 : ℝ) ≤ σ)
    (hhi : σ ≤ (6482825/7570038 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((597962/(729216*σ-257415))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.Physical.density_sharp_row6 hlo hhi hε)

theorem provider_P27 {σ ε : ℝ} (hlo : (6482825/7570038 : ℝ) ≤ σ)
    (hhi : σ ≤ (2905/3354 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((16504356/(20732766*σ-7623595))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.Physical.density_sharp_row7 hlo hhi hε)

theorem provider_P28 {σ ε : ℝ} (hlo : (2905/3354 : ℝ) ≤ σ)
    (hhi : σ ≤ (7/8 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((2172/(2742*σ-1015))*(1-σ)) + ε)) :=
  of_db (Montgomery.RationalMoment.RightDetector.Physical.density_sharp_row8 hlo hhi hε)

theorem uniform_P29 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (7/8 : ℝ) ≤ σ →
      σ ≤ (1 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ ((1086/5537) + ε)) := by
  obtain ⟨C, hC, h⟩ := Montgomery.RationalMoment.RightDetector.Physical.density_sharp_row8
    (σ := (7/8 : ℝ)) (by norm_num) le_rfl hε
  refine of_unif (f := fun _ => 1086/5537) ⟨C, hC, fun σ T hlo _ hT => ?_⟩ (fun _ => rfl)
  refine (show (MathCollab.Density.zetaDensityCount σ T : ℝ) ≤ MathCollab.Density.zetaDensityCount (7/8) T by
    exact_mod_cast MathCollab.Density.zetaDensityCount_mono hlo le_rfl).trans ?_
  convert h T hT using 1; norm_num

theorem uniform_P30 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (19/22 : ℝ) ≤ σ →
      σ ≤ (23/26 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((24/(30*σ-11))*(1-σ)) + ε)) :=
  of_unif (Montgomery.WrittenDensity.uniform_source_oct2_mixed_4 hε) (fun _ => by ring)

theorem uniform_P31 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (23/26 : ℝ) ≤ σ →
      σ ≤ (1 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(σ+3))*(1-σ)) + ε)) :=
  of_unif (Montgomery.WrittenDensity.uniform_source_oct2_mixed_5 hε) (fun _ => by ring)

theorem provider_P29 {σ ε : ℝ} (hlo : (7/8 : ℝ) ≤ σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ ((1086/5537) + ε)) :=
  let ⟨C, hC, h⟩ := uniform_P29 hε; ⟨C, hC, fun T hT => h σ T hlo hhi hT⟩

theorem provider_P30 {σ ε : ℝ} (hlo : (19/22 : ℝ) ≤ σ)
    (hhi : σ ≤ (23/26 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((24/(30*σ-11))*(1-σ)) + ε)) :=
  let ⟨C, hC, h⟩ := uniform_P30 hε; ⟨C, hC, fun T hT => h σ T hlo hhi hT⟩

theorem provider_P31 {σ ε : ℝ} (hlo : (23/26 : ℝ) ≤ σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(σ+3))*(1-σ)) + ε)) :=
  let ⟨C, hC, h⟩ := uniform_P31 hε; ⟨C, hC, fun T hT => h σ T hlo hhi hT⟩

theorem piece_G1 {σ ε : ℝ} (hlo : (1/2 : ℝ) ≤ σ)
    (hhi : σ ≤ (7/10 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((-3/(σ - 2))*(1-σ)) + ε)) :=
  provider_P1 hlo hhi hε

theorem piece_G2 {σ ε : ℝ} (hlo : (7/10 : ℝ) ≤ σ)
    (hhi : σ ≤ (19/25 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((15/(5*σ + 3))*(1-σ)) + ε)) := by
  by_cases hend : σ = (19/25 : ℝ)
  · subst σ; convert provider_P3 (σ := 19/25) le_rfl (by norm_num) hε using 1; norm_num
  · exact provider_P2 hlo (lt_of_le_of_ne hhi hend) hε

theorem piece_G3 {σ ε : ℝ} (hlo : (19/25 : ℝ) ≤ σ)
    (hhi : σ < (127/167 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/(8*σ - 2))*(1-σ)) + ε)) :=
  provider_P3 hlo hhi hε

theorem piece_G4 {σ ε : ℝ} (hlo : (127/167 : ℝ) ≤ σ)
    (hhi : σ < (13/17 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((15/(13*σ - 3))*(1-σ)) + ε)) :=
  provider_P4 hlo hhi hε

theorem piece_G5 {σ ε : ℝ} (hlo : (13/17 : ℝ) ≤ σ)
    (hhi : σ ≤ (17/22 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(5*σ - 1))*(1-σ)) + ε)) := by
  by_cases hend : σ = (17/22 : ℝ)
  · subst σ; convert provider_P6 (σ := 17/22) le_rfl (by norm_num) hε using 1; norm_num
  · exact provider_P5 hlo (lt_of_le_of_ne hhi hend) hε

theorem piece_G6 {σ ε : ℝ} (hlo : (17/22 : ℝ) ≤ σ)
    (hhi : σ < (41/53 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((2/(9*σ - 6))*(1-σ)) + ε)) :=
  provider_P6 hlo hhi hε

theorem piece_G7 {σ ε : ℝ} (hlo : (41/53 : ℝ) ≤ σ)
    (hhi : σ ≤ (7/9 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/(7*σ - 1))*(1-σ)) + ε)) := by
  by_cases hend : σ = (7/9 : ℝ)
  · subst σ; convert provider_P8 (σ := 7/9) le_rfl (by norm_num) hε using 1; norm_num
  · exact provider_P7 hlo (lt_of_le_of_ne hhi hend) hε

theorem piece_G8 {σ ε : ℝ} (hlo : (7/9 : ℝ) ≤ σ)
    (hhi : σ < (23/29 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/(16*σ - 8))*(1-σ)) + ε)) :=
  provider_P8 hlo (by linarith) hε

theorem piece_G9 {σ ε : ℝ} (hlo : (23/29 : ℝ) ≤ σ)
    (hhi : σ ≤ (7/8 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(2*σ))*(1-σ)) + ε)) :=
  provider_P9 hlo (by linarith) hε

theorem piece_G10 {σ ε : ℝ} (hlo : (7/8 : ℝ) ≤ σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(10*σ - 7))*(1-σ)) + ε)) :=
  provider_P10 (by linarith) hhi hε

theorem piece_B1 {σ ε : ℝ} (hlo : (1/2 : ℝ) ≤ σ)
    (hhi : σ ≤ (9/13 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((-3/(σ - 2))*(1-σ)) + ε)) :=
  provider_P1 hlo (by linarith) hε

theorem piece_B2 {σ ε : ℝ} (hlo : (9/13 : ℝ) ≤ σ)
    (hhi : σ ≤ (5/7 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((18/(7*σ+3))*(1-σ)) + ε)) :=
  provider_P11 hlo hhi hε

theorem piece_B3 {σ ε : ℝ} (hlo : (5/7 : ℝ) ≤ σ)
    (hhi : σ ≤ (11/15 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((9/4)*(1-σ)) + ε)) :=
  provider_P12 hlo (by linarith) hε

theorem piece_B4 {σ ε : ℝ} (hlo : (11/15 : ℝ) ≤ σ)
    (hhi : σ ≤ (3/4 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((15/(5*σ + 3))*(1-σ)) + ε)) :=
  provider_P2 (by linarith) (by linarith) hε

theorem piece_B5 {σ ε : ℝ} (hlo : (3/4 : ℝ) < σ)
    (hhi : σ ≤ (7/8 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(2*σ))*(1-σ)) + ε)) :=
  provider_P13 hlo (by linarith) hε

theorem piece_B6 {σ ε : ℝ} (hlo : (7/8 : ℝ) ≤ σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(10*σ - 7))*(1-σ)) + ε)) :=
  provider_P10 (by linarith) hhi hε

theorem piece_O1 {σ ε : ℝ} (hlo : (1/2 : ℝ) ≤ σ)
    (hhi : σ ≤ (9/13 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((-3/(σ - 2))*(1-σ)) + ε)) :=
  provider_P1 hlo (by linarith) hε

theorem piece_O2 {σ ε : ℝ} (hlo : (9/13 : ℝ) ≤ σ)
    (hhi : σ ≤ (12/17 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((18/(7*σ+3))*(1-σ)) + ε)) :=
  provider_P11 hlo (by linarith) hε

theorem piece_O3 {σ ε : ℝ} (hlo : (12/17 : ℝ) ≤ σ)
    (hhi : σ ≤ (5/7 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(8*σ-3))*(1-σ)) + ε)) :=
  provider_P14 (by linarith) hhi hε

theorem piece_O4 {σ ε : ℝ} (hlo : (5/7 : ℝ) ≤ σ)
    (hhi : σ ≤ (113/153 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((12/(9*σ-1))*(1-σ)) + ε)) :=
  provider_P15 hlo hhi hε

theorem piece_O5 {σ ε : ℝ} (hlo : (113/153 : ℝ) ≤ σ)
    (hhi : σ ≤ (3/4 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((255/(153*σ+7))*(1-σ)) + ε)) :=
  provider_P16 hlo hhi hε

theorem piece_O6 {σ ε : ℝ} (hlo : (3/4 : ℝ) < σ)
    (hhi : σ ≤ (7/9 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(2*σ))*(1-σ)) + ε)) :=
  provider_P13 hlo (by linarith) hε

theorem piece_O7 {σ ε : ℝ} (hlo : (7/9 : ℝ) ≤ σ)
    (hhi : σ ≤ (29359/37574 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(11*σ-7))*(1-σ)) + ε)) :=
  provider_P17 hlo hhi hε

theorem piece_O8 {σ ε : ℝ} (hlo : (29359/37574 : ℝ) ≤ σ)
    (hhi : σ ≤ (1015/1294 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((4744/(4870*σ-1283))*(1-σ)) + ε)) :=
  provider_P18 hlo hhi hε

theorem piece_O9 {σ ε : ℝ} (hlo : (1015/1294 : ℝ) ≤ σ)
    (hhi : σ ≤ (353/447 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6154/(6354*σ-1693))*(1-σ)) + ε)) :=
  provider_P19 hlo hhi hε

theorem piece_O10 {σ ε : ℝ} (hlo : (353/447 : ℝ) ≤ σ)
    (hhi : σ ≤ (467/586 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3782/(3936*σ-1065))*(1-σ)) + ε)) :=
  provider_P20 hlo hhi hε

theorem piece_O11 {σ ε : ℝ} (hlo : (467/586 : ℝ) ≤ σ)
    (hhi : σ ≤ (289/358 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((2168/(2282*σ-631))*(1-σ)) + ε)) :=
  provider_P21 hlo hhi hε

theorem piece_O12 {σ ε : ℝ} (hlo : (289/358 : ℝ) ≤ σ)
    (hhi : σ ≤ (163/198 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((566/(606*σ-173))*(1-σ)) + ε)) :=
  provider_P22 hlo hhi hε

theorem piece_O13 {σ ε : ℝ} (hlo : (163/198 : ℝ) ≤ σ)
    (hhi : σ ≤ (7873/9370 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((31544/(35670*σ-11203))*(1-σ)) + ε)) :=
  provider_P23 hlo hhi hε

theorem piece_O14 {σ ε : ℝ} (hlo : (7873/9370 : ℝ) ≤ σ)
    (hhi : σ ≤ (2018/2375 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((1261710/(1447460*σ-465509))*(1-σ)) + ε)) :=
  provider_P24 hlo hhi hε

theorem piece_O15 {σ ε : ℝ} (hlo : (2018/2375 : ℝ) ≤ σ)
    (hhi : σ ≤ (1959705/2298302 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3066/(3616*σ-1215))*(1-σ)) + ε)) :=
  provider_P25 hlo hhi hε

theorem piece_O16 {σ ε : ℝ} (hlo : (1959705/2298302 : ℝ) ≤ σ)
    (hhi : σ ≤ (6482825/7570038 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((597962/(729216*σ-257415))*(1-σ)) + ε)) :=
  provider_P26 hlo hhi hε

theorem piece_O17 {σ ε : ℝ} (hlo : (6482825/7570038 : ℝ) ≤ σ)
    (hhi : σ ≤ (2905/3354 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((16504356/(20732766*σ-7623595))*(1-σ)) + ε)) :=
  provider_P27 hlo hhi hε

theorem piece_O18 {σ ε : ℝ} (hlo : (2905/3354 : ℝ) ≤ σ)
    (hhi : σ ≤ (7/8 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((2172/(2742*σ-1015))*(1-σ)) + ε)) :=
  provider_P28 hlo hhi hε

theorem piece_O19 {σ ε : ℝ} (hlo : (7/8 : ℝ) ≤ σ)
    (hhi : σ ≤ (24139/27578 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ ((1086/5537) + ε)) :=
  provider_P29 hlo (by linarith) hε

theorem piece_O20 {σ ε : ℝ} (hlo : (24139/27578 : ℝ) ≤ σ)
    (hhi : σ ≤ (23/26 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((24/(30*σ-11))*(1-σ)) + ε)) :=
  provider_P30 (by linarith) hhi hε

theorem piece_O21 {σ ε : ℝ} (hlo : (23/26 : ℝ) ≤ σ)
    (hhi : σ ≤ (17/19 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(σ+3))*(1-σ)) + ε)) :=
  provider_P31 hlo (by linarith) hε

theorem piece_O22 {σ ε : ℝ} (hlo : (17/19 : ℝ) ≤ σ)
    (hhi : σ ≤ (1 : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((3/(10*σ - 7))*(1-σ)) + ε)) :=
  provider_P10 (by linarith) hhi hε

theorem global39over17 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (1/2 : ℝ) ≤ σ →
      σ ≤ (1 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((39/17 : ℝ)*(1-σ)) + ε)) := by
  refine of_unif (f := fun σ => (39/17 : ℝ) * (1 - σ)) ?_ (fun _ => rfl)
  refine GuthMaynard.Improvement.density_curve_uniform_on_interval (K := 39/17)
    (by norm_num) (by norm_num) (fun x y _ _ _ => by linarith) (fun σ hlo hhi δ hδ => ?_) hε
  by_cases h1 : σ ≤ (9/13 : ℝ)
  · apply Montgomery.WrittenDensity.density_weaken (GuthMaynard.Improvement.ingham_lower_density σ hlo h1 δ hδ)
    have hA : (3 : ℝ) / (2 - σ) ≤ 39 / 17 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ),
      show 3 * (1 - σ) / (2 - σ) = 3 / (2 - σ) * (1 - σ) by ring]
  by_cases h2 : σ ≤ (5/7 : ℝ)
  · apply Montgomery.WrittenDensity.density_weaken (GuthMaynard.Improvement.short_density (by linarith) h2 hδ)
    have hA : (18 : ℝ) / (7 * σ + 3) ≤ 39 / 17 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ),
      show 18 * (1 - σ) / (7 * σ + 3) = 18 / (7 * σ + 3) * (1 - σ) by ring]
  by_cases h3 : σ ≤ (113/153 : ℝ)
  · apply Montgomery.WrittenDensity.density_weaken (Montgomery.RationalMoment.adjacent_density_second (by linarith) h3 hδ)
    have hA : (12 : ℝ) / (9 * σ - 1) ≤ 39 / 17 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ),
      show 12 * (1 - σ) / (9 * σ - 1) = 12 / (9 * σ - 1) * (1 - σ) by ring]
  by_cases h4 : σ ≤ (3/4 : ℝ)
  · apply Montgomery.WrittenDensity.density_weaken (Montgomery.RationalMoment.third_density_segment (by linarith) h4 hδ)
    have hA : (255 : ℝ) / (153 * σ + 7) ≤ 39 / 17 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ),
      show 255 * (1 - σ) / (153 * σ + 7) = 255 / (153 * σ + 7) * (1 - σ) by ring]
  by_cases h5 : σ < 1
  · apply Montgomery.WrittenDensity.density_weaken (MathCollab.Density.Stronger.stronger_density_bound_native (by linarith) hδ)
    have hA : (3 : ℝ) / (2 * σ) ≤ 39 / 17 := (div_le_div_iff₀ (by linarith) (by norm_num)).2 (by linarith)
    linarith [mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ 1 - σ),
      show 3 * (1 - σ) / (2 * σ) = 3 / (2 * σ) * (1 - σ) by ring]
  exact ⟨1, one_pos, fun T hT => by
    rw [MathCollab.Density.zetaDensityCount_eq_zero_of_one_le (by linarith) T, Nat.cast_zero]; positivity⟩

end LewkoDensityPalomar
