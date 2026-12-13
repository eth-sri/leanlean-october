module
public import CountCore
public import ExtendedHB.ActualDensity
public import ExtendedHB.Detector.Classical
public import ExtendedHB.Detector.Upper
public import ThirdZeroDensity
public import NativeBHBPeakTails

/-!
# Zero density curves

Transfer the native estimates just once, to the full extended-real count.
Among the comparisons we only need to compare the rational coefficients:
`weaken` takes care of the common nonnegative factor and the epsilon loss.
The last two intervals use the trace bound and `far_density` respectively;
no zero-free assertion is required.
-/
@[expose] public section
noncomputable section
namespace LewkoDensityPalomar
open GuthMaynard.Improvement MathCollab.Density.Stronger
open Montgomery.RationalMoment Montgomery.RationalMoment.RightDetector
open Montgomery.RationalMoment.RightDetector.Physical TaoTrudgianYang2025
variable {σ ε : ℝ}

local macro "exponentBound " s:term:max e:term:max p:term:max : term =>
  `(∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → zeroCount $s T ≤ ENNReal.ofReal (C*T^($p+$e)))
local macro "density " s:term:max e:term:max c:term:max : term => `(exponentBound $s $e ($c*(1-$s)))

local macro "dominate " t:term : tactic => `(tactic| refine weaken $t ?_ ?_ ?_ ?_ <;> linarith)

theorem provider_P11 (hl : 9/13 ≤ σ) (hu : σ ≤ 5/7) (he : 0 < ε) :
    density σ ε (18/(7*σ+3)) :=
  transfer (short_density hl hu he)

theorem provider_P15 (hl : 5/7 ≤ σ) (hu : σ ≤ 113/153) (he : 0 < ε) :
    density σ ε (12/(9*σ-1)) :=
  transfer (adjacent_density_second hl hu he)

theorem provider_P16 (hl : 113/153 ≤ σ) (hu : σ ≤ 3/4) (he : 0 < ε) :
    density σ ε (255/(153*σ+7)) :=
  transfer (third_density_segment hl hu he)

/-- All pair curves use linear checks on `a`, `a*σ` after scaling the interval. -/
local macro "pair_segment " pair:term:max h₁:term:max h₂:term:max : tactic => `(tactic|
  (apply transfer
   refine upper_line $pair (by norm_num) (by linarith) (by linarith) (by assumption)
     (by norm_num) (by linarith) ?_
   intro a ha hid
   have := mul_le_mul_of_nonneg_left $h₁ ha.le
   have := mul_le_mul_of_nonneg_left $h₂ ha.le
   refine ⟨by linarith,by linarith,?_⟩
   first | exact .inl ⟨by linarith,by linarith⟩ | exact .inr ⟨by linarith,by linarith,by linarith⟩))

theorem provider_P17 (hl : 7/9 ≤ σ) (hu : σ ≤ 29359/37574) (he : 0 < ε) :
    density σ ε (3/(11*σ-7)) := by
  pair_segment exponentPair_BHB10 hl hu

theorem provider_P18 (hl : 29359/37574 ≤ σ) (hu : σ ≤ 1015/1294) (he : 0 < ε) :
    density σ ε (4744/(4870*σ-1283)) := by
  pair_segment exponentPair_BHB10 hl hu

theorem provider_P19 (hl : 1015/1294 ≤ σ) (hu : σ ≤ 353/447) (he : 0 < ε) :
    density σ ε (6154/(6354*σ-1693)) := by
  pair_segment exponentPair_BHB9 hl hu

theorem provider_P20 (hl : 353/447 ≤ σ) (hu : σ ≤ 467/586) (he : 0 < ε) :
    density σ ε (3782/(3936*σ-1065)) := by
  pair_segment exponentPair_BHB8 hl hu

theorem provider_P21 (hl : 467/586 ≤ σ) (hu : σ ≤ 289/358) (he : 0 < ε) :
    density σ ε (2168/(2282*σ-631)) := by
  pair_segment exponentPair_BHB7 hl hu

theorem provider_P22 (hl : 289/358 ≤ σ) (hu : σ ≤ 163/198) (he : 0 < ε) :
    density σ ε (566/(606*σ-173)) := by
  pair_segment exponentPair_BHB6 hl hu

local macro "averaged_segment " h₁:term:max h₂:term:max : tactic => `(tactic|
  (apply transfer
   refine averaged_line (by linarith) (by linarith) (by assumption) (by norm_num) (by linarith) ?_
   intro a ha hid
   have := mul_le_mul_of_nonneg_left $h₁ ha.le
   have := mul_le_mul_of_nonneg_left $h₂ ha.le
   refine ⟨by linarith,by linarith,?_⟩
   intro g hg hu
   refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
   first | left; linarith | right; linarith))

theorem provider_P23 (hl : 163/198 ≤ σ) (hu : σ ≤ 7873/9370) (he : 0 < ε) :
    density σ ε (31544/(35670*σ-11203)) := by
  averaged_segment hl hu

theorem provider_P24 (hl : 7873/9370 ≤ σ) (hu : σ ≤ 2018/2375) (he : 0 < ε) :
    density σ ε (1261710/(1447460*σ-465509)) := by
  averaged_segment hl hu

theorem provider_P25 (hl : 2018/2375 ≤ σ) (hu : σ ≤ 1959705/2298302) (he : 0 < ε) :
    density σ ε (3066/(3616*σ-1215)) := by
  averaged_segment hl hu

theorem provider_P26 (hl : 1959705/2298302 ≤ σ) (hu : σ ≤ 6482825/7570038) (he : 0 < ε) :
    density σ ε (597962/(729216*σ-257415)) := by
  averaged_segment hl hu

theorem provider_P27 (hl : 6482825/7570038 ≤ σ) (hu : σ ≤ 2905/3354) (he : 0 < ε) :
    density σ ε (16504356/(20732766*σ-7623595)) := by
  averaged_segment hl hu

theorem provider_P28 (hl : 2905/3354 ≤ σ) (hu : σ ≤ 7/8) (he : 0 < ε) :
    density σ ε (2172/(2742*σ-1015)) := by
  averaged_segment hl hu

theorem uniform_P29 (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (7/8 : ℝ) ≤ σ →
      σ ≤ (1 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ ((1086/5537) + ε)) := by
  obtain ⟨C,hC,h⟩ := provider_P28 (σ := 7/8) (by norm_num) le_rfl he
  exact ⟨C,hC,fun σ T hl _ ht => extend hl ht hC le_rfl (by norm_num) (h T ht)⟩

theorem provider_P29 (hl : 7/8 ≤ σ) (hu : σ ≤ 1) (he : 0 < ε) :
    exponentBound σ ε (1086/5537) := by
  obtain ⟨C,hC,h⟩ := uniform_P29 he
  exact ⟨C,hC,fun T => h σ T hl hu⟩

theorem provider_P30 (hl : 19/22 ≤ σ) (hu : σ ≤ 23/26) (he : 0 < ε) :
    density σ ε (24/(30*σ-11)) := by
  pair_segment Averaged.baa hl hu

private theorem last_curve (hl : 17/19 ≤ σ) (hu : σ ≤ 1) (he : 0 < ε) :
    density σ ε (3/(10*σ-7)) := by
  rcases hu.eq_or_lt with rfl|h
  · simpa [Curve,Bound] using (transfer (stronger_density_bound_native (σ := 1) (by norm_num) he))
  exact transfer (far_density hl h he)

theorem provider_P31 (hl : 23/26 ≤ σ) (hu : σ ≤ 1) (he : 0 < ε) :
    density σ ε (6/(σ+3)) := by
  by_cases h : 17/19 ≤ σ
  · dominate (last_curve h hu he)
  pair_segment Averaged.baa hl (le_of_not_ge h)

private theorem strong (hl : 3/4 < σ) (he : 0 < ε) : density σ ε (3/(2*σ)) :=
  transfer (stronger_density_bound_native hl he)

theorem provider_P13 (hl : 3/4 < σ) (_hu : σ < 1) (he : 0 < ε) :
    density σ ε (3/(2*σ)) :=
  strong hl he

theorem provider_P9 (hl : 23/29 ≤ σ) (_hu : σ ≤ 1) (he : 0 < ε) :
    density σ ε (3/(2*σ)) :=
  strong (by linarith) he

theorem provider_P14 (hl : 7/10 ≤ σ) (hu : σ ≤ 5/7) (he : 0 < ε) :
    density σ ε (6/(8*σ-3)) := by
  rcases le_total σ (12/17) with h|h
  · dominate (provider_P11 (by linarith) hu he)
  exact transfer (two_term_density_first h hu he)

theorem provider_P12 (hl : 5/7 ≤ σ) (hu : σ ≤ 3/4) (he : 0 < ε) :
    density σ ε (9/4) := by
  rcases le_total σ (113/153) with h|h
  · dominate (provider_P15 hl h he)
  dominate (provider_P16 h hu he)

theorem provider_P1 (hl : 1/2 ≤ σ) (hu : σ ≤ 7/10) (he : 0 < ε) :
    density σ ε (-3/(σ-2)) := by
  rw [show -3/(σ-2) = 3/(2-σ) by rw [← neg_div_neg_eq 3,neg_sub]]
  by_cases h : σ ≤ 9/13
  · exact transfer (ingham_lower_density σ hl h ε he)
  dominate (provider_P11 (by linarith) (by linarith) he)

theorem piece_G2 (hl : 7/10 ≤ σ) (hu : σ ≤ 19/25) (he : 0 < ε) :
    density σ ε (15/(5*σ+3)) := by
  by_cases h : σ ≤ 5/7
  · dominate (provider_P11 (by linarith) h he)
  by_cases h' : σ ≤ 113/153
  · dominate (provider_P15 (by linarith) h' he)
  by_cases h'' : σ ≤ 3/4
  · dominate (provider_P16 (by linarith) h'' he)
  dominate (strong (by linarith) he)

theorem provider_P2 (hl : 7/10 ≤ σ) (hu : σ < 19/25) (he : 0 < ε) :
    density σ ε (15/(5*σ+3)) :=
  piece_G2 hl hu.le he

theorem provider_P3 (hl : 19/25 ≤ σ) (hu : σ < 127/167) (he : 0 < ε) :
    density σ ε (9/(8*σ-2)) := by
  dominate (strong (by linarith) he)

theorem provider_P4 (hl : 127/167 ≤ σ) (hu : σ < 13/17) (he : 0 < ε) :
    density σ ε (15/(13*σ-3)) := by
  dominate (strong (by linarith) he)

theorem piece_G5 (hl : 13/17 ≤ σ) (hu : σ ≤ 17/22) (he : 0 < ε) :
    density σ ε (6/(5*σ-1)) := by
  dominate (strong (by linarith) he)

theorem provider_P6 (hl : 17/22 ≤ σ) (hu : σ < 41/53) (he : 0 < ε) :
    density σ ε (2/(9*σ-6)) := by
  dominate (strong (by linarith) he)

theorem piece_G7 (hl : 41/53 ≤ σ) (hu : σ ≤ 7/9) (he : 0 < ε) :
    density σ ε (9/(7*σ-1)) := by
  dominate (strong (by linarith) he)

theorem provider_P8 (hl : 7/9 ≤ σ) (hu : σ < 1867/2347) (he : 0 < ε) :
    density σ ε (9/(16*σ-8)) := by
  dominate (strong (by linarith) he)

theorem provider_P5 (hl : 13/17 ≤ σ) (hu : σ < 17/22) (he : 0 < ε) :
    density σ ε (6/(5*σ-1)) :=
  piece_G5 hl hu.le he

theorem provider_P7 (hl : 41/53 ≤ σ) (hu : σ < 7/9) (he : 0 < ε) :
    density σ ε (9/(7*σ-1)) :=
  piece_G7 hl hu.le he

theorem provider_P10 (hl : 7/10 < σ) (hu : σ ≤ 1) (he : 0 < ε) :
    density σ ε (3/(10*σ-7)) := by
  by_cases h : σ ≤ 5/7
  · dominate (provider_P11 (by linarith) h he)
  by_cases h' : σ ≤ 3/4
  · dominate (provider_P12 (by linarith) h' he)
  by_cases h'' : σ ≤ 7/8
  · dominate (strong (by linarith) he)
  by_cases h₁ : σ ≤ 23/26
  · dominate (provider_P30 (by linarith) h₁ he)
  by_cases h₂ : σ ≤ 17/19
  · dominate (provider_P31 (by linarith) hu he)
  exact last_curve (by linarith) hu he

alias piece_G1 := provider_P1

alias piece_G3 := provider_P3

alias piece_G4 := provider_P4

alias piece_G6 := provider_P6

theorem piece_G8 (hl : 7/9 ≤ σ) (hu : σ < 23/29) (he : 0 < ε) :
    density σ ε (9/(16*σ-8)) :=
  provider_P8 hl (by linarith) he

theorem piece_G9 (hl : 23/29 ≤ σ) (hu : σ ≤ 7/8) (he : 0 < ε) :
    density σ ε (3/(2*σ)) :=
  provider_P9 hl (by linarith) he

theorem piece_G10 (hl : 7/8 ≤ σ) (hu : σ ≤ 1) (he : 0 < ε) :
    density σ ε (3/(10*σ-7)) :=
  provider_P10 (by linarith) hu he

theorem piece_B1 (hl : 1/2 ≤ σ) (hu : σ ≤ 9/13) (he : 0 < ε) :
    density σ ε (-3/(σ-2)) :=
  provider_P1 hl (by linarith) he

alias piece_B2 := provider_P11

theorem piece_B3 (hl : 5/7 ≤ σ) (hu : σ ≤ 11/15) (he : 0 < ε) :
    density σ ε (9/4) :=
  provider_P12 hl (by linarith) he

theorem piece_B4 (hl : 11/15 ≤ σ) (hu : σ ≤ 3/4) (he : 0 < ε) :
    density σ ε (15/(5*σ+3)) :=
  provider_P2 (by linarith) (by linarith) he

theorem piece_B5 (hl : 3/4 < σ) (hu : σ ≤ 7/8) (he : 0 < ε) :
    density σ ε (3/(2*σ)) :=
  provider_P13 hl (by linarith) he

alias piece_B6 := piece_G10

alias piece_O1 := piece_B1

theorem piece_O2 (hl : 9/13 ≤ σ) (hu : σ ≤ 12/17) (he : 0 < ε) :
    density σ ε (18/(7*σ+3)) :=
  provider_P11 hl (by linarith) he

theorem piece_O3 (hl : 12/17 ≤ σ) (hu : σ ≤ 5/7) (he : 0 < ε) :
    density σ ε (6/(8*σ-3)) :=
  provider_P14 (by linarith) hu he

alias piece_O4 := provider_P15

alias piece_O5 := provider_P16

theorem piece_O6 (hl : 3/4 < σ) (hu : σ ≤ 7/9) (he : 0 < ε) :
    density σ ε (3/(2*σ)) :=
  provider_P13 hl (by linarith) he

alias piece_O7 := provider_P17

alias piece_O8 := provider_P18

alias piece_O9 := provider_P19

alias piece_O10 := provider_P20

alias piece_O11 := provider_P21

alias piece_O12 := provider_P22

alias piece_O13 := provider_P23

alias piece_O14 := provider_P24

alias piece_O15 := provider_P25

alias piece_O16 := provider_P26

alias piece_O17 := provider_P27

alias piece_O18 := provider_P28

theorem piece_O19 (hl : 7/8 ≤ σ) (hu : σ ≤ 24139/27578) (he : 0 < ε) :
    exponentBound σ ε (1086/5537) :=
  provider_P29 hl (by linarith) he

theorem piece_O20 (hl : 24139/27578 ≤ σ) (hu : σ ≤ 23/26) (he : 0 < ε) :
    density σ ε (24/(30*σ-11)) :=
  provider_P30 (by linarith) hu he

theorem piece_O21 (hl : 23/26 ≤ σ) (hu : σ ≤ 17/19) (he : 0 < ε) :
    density σ ε (6/(σ+3)) :=
  provider_P31 hl (by linarith) he

theorem piece_O22 (hl : 17/19 ≤ σ) (hu : σ ≤ 1) (he : 0 < ε) :
    density σ ε (3/(10*σ-7)) :=
  provider_P10 (by linarith) hu he

theorem global39over17 (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (1/2 : ℝ) ≤ σ →
      σ ≤ (1 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((39/17 : ℝ)*(1-σ)) + ε)) := by
  refine uniform (f := fun σ => 39/17*(1-σ)) he (by fun_prop) ?_
  intro σ hl hu
  have he' : 0 < ε/2 := by positivity
  by_cases h : σ ≤ 9/13
  · dominate (transfer (ingham_lower_density σ hl h _ he'))
  by_cases h' : σ ≤ 5/7
  · dominate (provider_P11 (by linarith) h' he')
  by_cases h'' : σ ≤ 3/4
  · dominate (provider_P12 (by linarith) h'' he')
  dominate (strong (by linarith) he')

theorem uniform_P30 (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (19/22 : ℝ) ≤ σ →
      σ ≤ (23/26 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((24/(30*σ-11))*(1-σ)) + ε)) := by
  refine uniform (f := fun σ => 24/(30*σ-11)*(1-σ)) he ?_ (fun _ hl hu => provider_P30 hl hu (by positivity))
  fun_prop (disch := intros x hx; linarith [hx.1])

theorem uniform_P31 (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, (23/26 : ℝ) ≤ σ →
      σ ≤ (1 : ℝ) → 2 ≤ T →
      zeroCount σ T ≤ ENNReal.ofReal (C * T ^ (((6/(σ+3))*(1-σ)) + ε)) := by
  refine uniform (f := fun σ => 6/(σ+3)*(1-σ)) he ?_ (fun _ hl hu => provider_P31 hl hu (by positivity))
  fun_prop (disch := intros x hx; linarith [hx.1])

end LewkoDensityPalomar
