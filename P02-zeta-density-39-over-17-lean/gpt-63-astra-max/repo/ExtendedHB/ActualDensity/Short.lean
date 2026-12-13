module
public import ExtendedHB.ActualDensity.Transition
public import ExtendedHB.ActualDensity.Sampling
public import ExtendedHB.ActualDensity.Kernel
public import GuthMaynard.Improvement.RealIntegerSource

/-!
# Short polynomials for the extreme right-hand curve

Use exponents to base T. At the lower endpoint `a = 1/(10σ - 7)`
the Gram inequality starts saving at critical-line height `s = a(2σ - 3/2)`.
Apply the same two-term tail used for long detectors, this time on each
translated row. For the very narrow transition where this alone would
not suffice use the energy version of the sampling argument.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density MathCollab.Density.Stronger
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open GuthMaynard.Improvement TaoTrudgianYang2025

private lemma clipped {σ a η T r x : ℝ} (ht : 1 < T) 
    (hs : 17/19 ≤ σ) (hs' : σ < 1) (ha : 0 < a) (hid : a*(10*σ-7) = 1)
    (he : 0 < η) (he' : η ≤ 1/100000) (hx : a ≤ x) (W : Finset ℝ)
    (hr : 3*a*(1-σ)+210*η ≤ r) (hR : (W.card:ℝ) = T^r) (hw : oneSeparated W)
    (hE : 505/1000 ≤ x → x ≤ 55/100 → 154/1000 ≤ r →
      (discreteAdditiveEnergy W:ℝ) ≤ T^(3*r-5/100))
    (f : ℝ → ℝ) (hH : ∀ u, f u ≤ T^(17/100:ℝ))
    (hf : ∀ U : Finset ℝ, oneSeparated U → (∑ u ∈ U, f u) ≤
      T^(a*(2*σ-3/2)-10*η+max (1-6*(a*(2*σ-3/2)-10*η))
        (22/7-20*(a*(2*σ-3/2)-10*η))+2*η)) :
    (∑ t ∈ W, ∑ u ∈ W, f (t-u)) ≤ 2*T^(2*r+x*(2*σ-3/2)-8*η) := by
  have hp : 0 < T := by linarith
  have hmon := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*σ-3/2 by linarith)
  have h1 := mul_le_mul_of_nonneg_left hs ha.le
  have h2 := mul_le_mul_of_nonneg_left hs'.le ha.le
  by_cases h : σ ≤ 898/1000 ∧ x ≤ 55/100
  · have h3 := mul_le_mul_of_nonneg_left h.1 ha.le
    have hE' := hE (by linarith) h.2 (by linarith)
    apply (energy_sample W (K := T^(r-2/100)) (by positivity) (by positivity) hH hf).trans
    rw [two_mul (T^_)]
    apply add_le_add
    · rw [← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le ht.le
      cases le_total (1-6*(a*(2*σ-3/2)-10*η))
        (22/7-20*(a*(2*σ-3/2)-10*η)) with
      | inl h => rw [max_eq_right h]; linarith
      | inr h => rw [max_eq_left h]; linarith
    · apply (mul_le_mul_of_nonneg_left hE' (by positivity)).trans
      rw [← Real.rpow_sub hp,← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le ht.le
      linarith
  · refine (pair_sample W hw hf).trans (le_trans ?_ (le_mul_of_one_le_left (by positivity) (by norm_num)))
    rw [hR,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le ht.le
    rcases le_total (1-6*(a*(2*σ-3/2)-10*η))
      (22/7-20*(a*(2*σ-3/2)-10*η)) with h'|h'
    · rw [max_eq_right h']
      rcases not_and_or.mp h with h|h
      · linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) ha.le]
      · linarith [mul_le_mul_of_nonneg_right hs (ha.le.trans hx)]
    · rw [max_eq_left h']; linarith

private lemma gram_absorb {T C σ a η x r S : ℝ} (hT : 1 < T) (hC : 0 < C)
    (hc : 4*C < T^η) (hs : 17/19 ≤ σ) (hs' : σ < 1) (he : 0 < η)
    (hu : x ≤ 3*a/2+η) (hr : 3*a*(1-σ)+210*η ≤ r)
    (hS : S ≤ 3*T^(2*r+x*(2*σ-3/2)-8*η)) :
    C*((T^x)^2*T^r+(T^x)^(3/2:ℝ)*S) < (T^r)^2*((T^x)^σ*T^(-2*η))^2 := by
  have hp : 0 < T := by linarith
  let P := 2*r + 2*x*σ - 5*η
  have h1 : (T^x)^2*T^r ≤ T^P := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hT.le
    unfold P
    norm_num
    linarith [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hs'.le),
      mul_le_mul_of_nonneg_right hs he.le]
  have h2 : (T^x)^(3/2:ℝ)*S ≤ 3*T^P := by
    apply (mul_le_mul_of_nonneg_left hS (by positivity)).trans
    rw [mul_left_comm,← Real.rpow_mul hp.le,← Real.rpow_add hp]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.rpow_le_rpow_of_exponent_le hT.le
    unfold P; linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le).trans_lt ?_
  convert mul_lt_mul_of_pos_right hc (by positivity : 0 < T^P) using 1
  · ring
  · simp only [← Real.rpow_mul hp.le,← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp,
      Nat.cast_ofNat,P]
    congr 1; ring

theorem far_polynomials {σ a η : ℝ} (hs : 17/19 ≤ σ) (hs' : σ < 1) (ha : 0 < a)
    (hid : a*(10*σ-7) = 1) (he : 0 < η) (he' : η ≤ 1/100000)
    (pair : ExponentPair (7/26) (15/26)) :
    ∀ᶠ T : ℝ in atTop, ∀ (N : ℕ), T^a ≤ (N:ℝ) → (N:ℝ) ≤ T^(3*a/2+η) →
      ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ 1) → ∀ W : Finset ℝ, (∀ t ∈ W, t ∈ Set.Icc T (T+T)) →
      oneSeparated W → (∀ t ∈ W, (N:ℝ)^σ*T^(-2*η) ≤ ‖detectingPolynomial N b t‖) →
      (W.card:ℝ) ≤ T^(3*a*(1-σ)+210*η) := by
  let q := a*(2*σ-3/2)-10*η
  let d := max (1-6*q) (22/7-20*q)
  have hq : 1/8+2*η ≤ q := by
    dsimp [q]; linarith [mul_le_mul_of_nonneg_left hs ha.le]
  have hd : 1+(15/26:ℝ)/(7/26)-(4+(2+4*(15/26))/(7/26))*q ≤ d := by
    convert le_max_right (1-6*q) (22/7-20*q) using 1; ring
  obtain ⟨C,hC,hg⟩ := critical_gram
  filter_upwards [sample_critical he (by linarith) (pair_mass pair (by norm_num) he hq (le_max_left _ _) hd),
    transition hs he he',eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop he).eventually_gt_atTop (4*C)] with T hf hE ht hc
  obtain ⟨f,hm,hH,hL⟩ := hf
  have hT : 1 < T := by linarith
  have hp : 0 < T := by linarith
  intro N hlo hhi b hb W hloc hw hl
  by_contra! hr₀
  have hN : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hlo
  have hW : 0 < (W.card:ℝ) := lt_trans (by positivity) hr₀
  let x := Real.logb T N
  let r := Real.logb T W.card
  have hn : (N:ℝ) = T^x := (Real.rpow_logb hp (by linarith) hN).symm
  have hR : (W.card:ℝ) = T^r := (Real.rpow_logb hp (by linarith) hW).symm
  rw [hn,Real.rpow_le_rpow_left_iff hT] at hlo hhi
  have hr : 3*a*(1-σ)+210*η ≤ r := (Real.rpow_le_rpow_left_iff hT).mp
    (hr₀.le.trans hR.le)
  have h := hg N b W _ hN (fun n _ => hb n) hw (by positivity) hl
  rw [hn,hR] at h
  refine (gram_absorb hT hC hc hs hs' he hhi hr ?_).not_ge h
  have heW := hE b W x r
  have hE' := fun hx hx' hr' => heW hx hx' hr' hR hb hw hloc (by
    rw [← hn]; simpa only [← detectingPolynomial_eq_boundedPolynomial] using hl)
  have hbnd := clipped hT hs hs' ha hid he he' hlo W hr hR hw hE' f hH hL
  have hsum := Finset.sum_le_sum (s := W) fun t ht => Finset.sum_le_sum (s := W) fun u hu =>
    hm (t-u) (abs_le.mpr (by obtain ⟨_,_⟩ := hloc t ht; obtain ⟨_,_⟩ := hloc u hu; constructor <;> linarith))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hR] at hsum
  have h1 : T^r*(T^r*T^(q+η)) ≤ T^(2*r+x*(2*σ-3/2)-8*η) := by
    rw [← Real.rpow_add hp,← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hT.le
    unfold q; linarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*σ-3/2 by linarith)]
  linarith only [h1,hsum,hbnd]

end Montgomery.RationalMoment.RightDetector
