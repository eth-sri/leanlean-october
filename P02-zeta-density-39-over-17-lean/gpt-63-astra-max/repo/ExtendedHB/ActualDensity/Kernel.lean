module
public import MathCollab.Density.Stronger.WeightedCriticalMean
public import MathCollab.Density.ComparisonExpansion
public import MathCollab.Density.DetectorBlockExpansion

/-!
# Critical-line Halász–Montgomery inequality

Insert the detecting polynomial and extend its Gram form by a smooth
nonnegative majorant. The contour formula already used for zero detection,
with the trivial mollifier, also handles these rows at *differences* of
ordinates. This keeps the critical-line mean, not just its Weyl bound.
-/
@[expose] public section
noncomputable section
set_option maxHeartbeats 2500000
open MathCollab.Density MathCollab.Density.Stronger
open Filter MeasureTheory
open scoped ContDiff ComplexConjugate
namespace Montgomery.RationalMoment.RightDetector
open Finset

private def weight (N n : ℕ) : ℝ :=
  comparisonCutoff (n/N : ℝ) * (n/N : ℝ)^(-(3/4) : ℝ)

private lemma weight_nn (N n : ℕ) : 0 ≤ weight N n :=
  mul_nonneg (comparisonCutoff.nonneg _) (by positivity)

private lemma weight_major {N n : ℕ} (hN : 0 < (N:ℝ)) (hn : n ∈ Ioc N (2*N)) :
    1 ≤ 2 * weight N n := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hn
  have h1 : 1 ≤ (n:ℝ)/N := (one_le_div hN).mpr (by exact_mod_cast hl.le)
  have h2 : (n:ℝ)/N ≤ 2 := (div_le_iff₀ hN).mpr (by exact_mod_cast hh)
  rw [weight,comparisonCutoff.one_on _ ⟨h1,by linarith⟩,one_mul,Real.rpow_neg (by linarith),
    ← div_eq_mul_inv,one_le_div (by positivity)]
  exact (Real.rpow_le_self_of_one_le h1 (by norm_num)).trans h2

private lemma trivial_coeff {n : ℕ} (hn : n ≠ 0) : mollifierDirichletCoeff 1 n = 1 := by
  have h : (n.divisors.filter (fun d => d ≤ ⌊(1:ℝ)⌋₊)) = {1} := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.floor_one,mem_singleton]
    exact ⟨fun ⟨⟨hd,_⟩,hle⟩ => le_antisymm hle (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)),
      by rintro rfl; exact ⟨⟨one_dvd _,hn⟩,le_rfl⟩⟩
  rw [mollifierDirichletCoeff,mollifierCoefficient,h]; simp

private def gram (N : ℕ) (v : ℝ) :=
  ∑ n ∈ Icc 1 (5*N), (weight N n : ℂ) * dirichletPhase (n/N : ℝ) v

private lemma gram_eq {N : ℕ} (hN : 0 < (N:ℝ)) (ρ : ℂ) (h : ρ.re = 3/4) :
    gram N (-ρ.im) = (N:ℂ)^ρ * smoothMollifierBlock comparisonCutoff ρ 1 N 0 := by
  rw [smoothMollifierBlock, tsum_eq_sum (s := Icc 1 (5*N)), mul_sum]
  · refine sum_congr rfl fun n hn => ?_
    have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
    have hn0 : 0 < (n:ℝ) := by positivity
    simp only [weight,← h,Complex.ofReal_mul,mul_assoc,← cpow_neg_eq_real_phase (div_pos hn0 hN),
      Complex.ofReal_div, Complex.cpow_neg,Complex.div_cpow_ofReal_nonneg hn0.le hN.le,
      LSeries.term_of_ne_zero hn',trivial_coeff hn',dampedCutoff,
      neg_zero,zero_mul,Real.exp_zero,mul_one]
    simp [div_eq_mul_inv,mul_comm,mul_assoc]
  intro n hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have h5 : 5*N < n := lt_of_not_ge fun hh => hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0,hh⟩)
  have hx : 5 < (n:ℝ)/N := (lt_div_iff₀ hN).mpr (by exact_mod_cast h5)
  have h0 : comparisonCutoff (n/N : ℝ) = 0 := image_eq_zero_of_notMem_tsupport
    (fun h' => hx.not_ge (comparisonCutoff.support h').2)
  simp [dampedCutoff,h0]

private lemma gram_bound :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (N : ℕ) (v : ℝ), 0 < (N:ℝ) →
      ‖gram N v‖ ≤ A*N*(1/(1+|v|)^2) + B*(N:ℝ)^(1/2:ℝ)*weightedCriticalMean 128 (-v) := by
  have h := comparisonCutoff.support
  obtain ⟨A,hA,ha⟩ := uniform_smoothDetectorResidue_bound comparisonCutoff.smooth
    (by norm_num) (by norm_num) h 2
  obtain ⟨B,hB,hb⟩ := uniform_smoothMollifierBlock_mean_bound comparisonCutoff.smooth
    (by norm_num) (by norm_num) h 128 (by norm_num)
  refine ⟨A,B,hA,hB,fun N v hN => ?_⟩
  let ρ : ℂ := ⟨3/4,-v⟩
  have hn : 0 < N := by exact_mod_cast hN
  have hv : v = -ρ.im := (neg_neg _).symm
  have he := (gram_eq hN ρ rfl)
  rw [← hv] at he
  rw [he,norm_mul,Complex.norm_natCast_cpow_of_pos hn]
  refine (mul_le_mul_of_nonneg_left ((hb ρ 1 N 0 le_rfl (show (3:ℝ)/4 < 1 by norm_num)
    zero_le_one hN le_rfl).trans (add_le_add_left (ha ρ 1 N 0 le_rfl
      (show (3:ℝ)/4 ≤ 1 by norm_num) zero_le_one hN le_rfl) _)) (by positivity)).trans ?_
  simp only [ρ,abs_neg,Real.sqrt_one,mul_one]
  rw [Real.rpow_sub hN,Real.rpow_sub hN,Real.rpow_one]
  apply le_of_eq
  field_simp

private lemma insert_bound (N : ℕ) (hN : 0 < (N:ℝ)) (b : ℕ → ℂ)
    (hb : ∀ n ∈ Ioc N (2*N), ‖b n‖ ≤ 1) (W : Finset ℝ) (V : ℝ) (hV : 0 < V)
    (hl : ∀ t ∈ W, V ≤ ‖detectingPolynomial N b t‖) :
    (W.card:ℝ)^2*V^2 ≤ 2*N*∑ t ∈ W, ∑ u ∈ W, ‖gram N (t-u)‖ := by
  let D := detectingPolynomial N b
  let F n := ‖∑ t ∈ W, dirichletPhase (n/N : ℝ) t / D t‖^2
  let E := ∑ n ∈ Icc 1 (5*N), weight N n * F n
  have hD (t) (ht : t ∈ W) : D t ≠ 0 := norm_pos_iff.mp (hV.trans_le (hl t ht))
  have he : (W.card:ℝ)^2 ≤ (N:ℝ)*∑ n ∈ Ioc N (2*N), F n := by
    simpa [F,D] using detecting_insertion_bound W hb hD (fun _ => 1)
  have hf : (∑ n ∈ Ioc N (2*N), F n) ≤ 2*E := by
    rw [show 2*E = ∑ n ∈ Icc 1 (5*N), 2*weight N n*F n by simp [E,mul_sum,mul_assoc]]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_
      fun n _ _ => mul_nonneg (mul_nonneg (by norm_num) (weight_nn _ _)) (sq_nonneg _))
    · exact fun n hn => le_mul_of_one_le_left (sq_nonneg _) (weight_major hN hn)
    · intro n hn
      simp only [mem_Ioc,mem_Icc] at *
      omega
  have hid : (E:ℂ) = ∑ t ∈ W, ∑ u ∈ W, gram N (t-u)/(D t * conj (D u)) := by
    simpa only [sum_singleton,map_one,mul_one,← dirichletPhase_sub,gram] using
      weighted_mode_expansion ({0} : Finset ℕ) (Icc 1 (5*N)) W (weight N)
        (fun n => dirichletPhase (n/N : ℝ)) (fun _ _ => 1) D
  have hE : E * V^2 ≤ ∑ t ∈ W, ∑ u ∈ W, ‖gram N (t-u)‖ := by
    apply (le_div_iff₀ (by positivity)).mp
    refine (le_abs_self E).trans ?_
    rw [← Real.norm_eq_abs,← Complex.norm_real,hid,sum_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    rw [sum_div]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
    rw [norm_div,norm_mul,Complex.norm_conj,sq]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul (hl t ht) (hl u hu) hV.le (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right (he.trans
    (mul_le_mul_of_nonneg_left hf hN.le)) (sq_nonneg V)).trans ?_
  convert mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 2*N) using 1
  ring

theorem critical_gram : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (W : Finset ℝ) (V : ℝ),
    0 < (N:ℝ) → (∀ n ∈ Ioc N (2*N), ‖b n‖ ≤ 1) → oneSeparated W → 0 < V →
    (∀ t ∈ W, V ≤ ‖detectingPolynomial N b t‖) →
    (W.card:ℝ)^2*V^2 ≤ C*((N:ℝ)^2*W.card +
      (N:ℝ)^(3/2:ℝ)*(∑ t ∈ W, ∑ u ∈ W, weightedCriticalMean 128 (t-u))) := by
  obtain ⟨A,B,hA,hB,h⟩ := gram_bound
  have hs := separationMass_nonneg
  refine ⟨1+2*A*separationMass+2*B, by positivity, fun N b W V hN hb hw hV hl => ?_⟩
  have hp := sum_le_sum (s := W) fun t _ => sum_le_sum (s := W) fun u _ => h N (t-u) hN
  simp only [sum_add_distrib,← mul_sum,neg_sub] at hp
  rw [sum_comm (f := fun t u => weightedCriticalMean 128 (u-t))] at hp
  refine (insert_bound N hN b hb W V hV hl).trans
    ((mul_le_mul_of_nonneg_left (hp.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (separated_decay_pairs hw) (by positivity)) _))
      (by positivity)).trans ?_)
  have h3 : (N:ℝ)^(3/2:ℝ) = N*(N:ℝ)^(1/2:ℝ) := by
    rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add hN,Real.rpow_one]
  have hnn : 0 ≤ ∑ t ∈ W, ∑ u ∈ W, weightedCriticalMean 128 (t-u) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => weightedCriticalMean_nonneg _ _
  rw [h3,mul_add,mul_add]
  apply add_le_add
  · convert mul_le_mul_of_nonneg_right (show 2*A*separationMass ≤ 1+2*A*separationMass+2*B by linarith)
      (by positivity : (0:ℝ) ≤ N^2*(W.card:ℝ)) using 1
    ring
  · convert mul_le_mul_of_nonneg_right (show 2*B ≤ 1+2*A*separationMass+2*B by
      linarith [mul_nonneg hA hs]) (mul_nonneg (by positivity : (0:ℝ) ≤ N*(N:ℝ)^(1/2:ℝ)) hnn) using 1
    ring

end Montgomery.RationalMoment.RightDetector
