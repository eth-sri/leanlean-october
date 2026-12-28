module

public import OAI.NumberTheory.DirichletL.Reflection.PoolArithmetic
public import OAI.NumberTheory.DirichletL.Inversion.TerminalWidths

public section

namespace OAI.SevenEighths.InverseReflectedPhase

open CompletedGauss InverseTerminalWidths InverseMoment

open scoped Classical

noncomputable section

variable {ι : Type*} [Fintype ι]

lemma nonresidual_prime_product_width
    (I Q) (hI : I≠0) (hQ : Q≠0) (P : ι→Ideal Eis) [∀ i,(P i).IsMaximal]
    (hcop : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (hpool : ∀ i,P i∣I*Q) (hres : ∀ i,¬P i∣rowResidualPart I Q)
    (Z) (hZ : 1<Z) :
    2*normWidth Z (∏ i,P i)≤normWidth Z (rowPowerfulPart I)+2*normWidth Z Q := by
  have hd := show (∏ i,P i)^2∣rowPowerfulPart I*Q^2 by
      rw [←Finset.prod_pow]
      apply Fintype.prod_dvd_of_coprime (fun i j hij => (hcop hij).pow)
      intro i
      have hp := Ideal.prime_of_isPrime (NeZero.ne (P i)) inferInstance
      by_cases hi : P i∣I
      · exact (nonresidual_prime_square_dvd I Q (P i) hI hp hi (hres i)).trans
          (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (rowMaskPart_dvd I Q) 2))
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ((hp.dvd_mul.mp (hpool i)).resolve_left hi) 2) _
  have hn := QuadraticMainBoundary.norm_le_of_dvd (mul_ne_zero (rowPowerfulPart_ne_zero I) (pow_ne_zero 2 hQ)) hd
  have hp : 0<(Ideal.absNorm (∏ i,P i):ℝ) := actual_ideal_norm_pos _
    (Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (P i)))
  have hpn := actual_ideal_norm_pos _ (rowPowerfulPart_ne_zero I)
  have hqn := actual_ideal_norm_pos Q hQ
  simp only [map_pow,map_mul,Nat.cast_pow,Nat.cast_mul] at hn
  have hh := Real.logb_le_logb_of_le hZ (sq_pos_of_pos hp) hn
  rw [Real.logb_pow,Real.logb_mul hpn.ne' (pow_ne_zero 2 hqn.ne'),Real.logb_pow] at hh
  norm_num at hh
  simpa only [normWidth,map_prod,Nat.cast_prod] using hh

lemma frozenExtracted_width_le (G : PrimeFamily ι)
    (j) (e) (v) (Z) (hZ : 1<Z) :
    normWidth Z (frozenExtracted G j e v)≤normWidth Z (∏ i,G.ideal i) := by
  have hd : reflectionExtractedDivisor G.ideal j e v∣∏ i,G.ideal i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    unfold reflectionExtractedPrime
    split_ifs
    · rfl
    simp
  rw [←frozenExtracted_eq_ideal] at hd
  exact Real.logb_le_logb_of_le hZ (actual_ideal_norm_pos _ (frozenExtracted_ne_zero G j e v)) (QuadraticMainBoundary.norm_le_of_dvd
        (Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (G.ideal i))) hd)
