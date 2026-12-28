module

public import OAI.NumberTheory.DirichletL.Descent.ReopenedBins
public import OAI.NumberTheory.DirichletL.Descent.FirstDyadicFullEnergy

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseMoment

open CompletedGauss CanonicalRowCompletion ConcretePrimeRowBridge FirstPassCubeLabels SecondPassArithmetic JointLogSeparation CompletedHeight

local notation "O"=>ActualEisensteinCubic.O

theorem long_frequency_profile
    {ι:Type*}(p:ι→O)(hp:∀i,p i≠0)
    (V)(A)(hV:∀s,V s≠0→|s|≤A)
    (Z r ξ:ℝ)(hZ:0<Z)(T) :
    frequencyTwist V ξ (columnLog p (Z^r) T)=
      normTwistedSource (radialFromLog V (V.smooth ⊤) A hV) ξ
        (primeProductNorm p T/Z^r) := by
  rw [normTwistedSource,radialFromLog_column p hp V (V.smooth ⊤) A hV _ (Real.rpow_pos_of_pos hZ r)]
  simp only [frequencyTwist_apply,columnLog]

theorem long_cube_progress_with_slack
    (S)(D)
    (Q)
    (Z cutoff V ell eta)(hZ:1<Z)(hlog:1≤eta*Real.log Z)
    (hne:(progressingCubes S D (Z^(cutoff-V)) Q).Nonempty)
    (hupper:∀v∈Q, Ideal.absNorm (cubeIdeal (InitialMeanSquare.outsideSquarefreeIdeals S D) v) ≤
      Real.exp 1*Z^ell) :
    cutoff-eta≤ell+V := by
  linarith [show cutoff-1/Real.log Z≤ell+V by
      obtain ⟨v,hv⟩:=hne
      obtain ⟨hv,hlower⟩:=Finset.mem_filter.mp hv
      have hz := zero_lt_one.trans hZ
      have he:=Real.log_le_log (Real.rpow_pos_of_pos hz _) (hlower.trans (hupper v hv))
      rw [Real.log_rpow hz,Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hz _).ne',
        Real.log_exp,Real.log_rpow hz] at he
      have hh:cutoff-ell-V≤1/Real.log Z:=(le_div_iff₀ (Real.log_pos hZ)).mpr (by nlinarith)
      linarith, (div_le_iff₀ (Real.log_pos hZ)).mpr (by omega)]

theorem short_sum_zero_of_label_large
    (Ψ)(W)(mark)(X Z cutoff V:ℝ)
    (hZ:1≤Z)(hV:cutoff≤V) :
    markedShortCompletedSum Ψ W X (Z^(cutoff-V)) mark=0 := by
  unfold markedShortCompletedSum
  trans ∑' _ : Ideal O,0
  · apply tsum_congr
    intro I
    by_cases hi:I=0
    · subst I
      simp
    rw [ite_eq_right (not_lt.mpr ((show Z^(cutoff-V)≤1 by
        have he:=Real.rpow_le_rpow_of_exponent_le hZ (show cutoff-V≤0 by linarith)
        simpa only [Real.rpow_zero] using he).trans (norm_at_least_one I hi)))]
  · exact tsum_zero
