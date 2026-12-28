module

public import Erdos821.P4Probe.RawKernel
public import Erdos821.P4Probe.CancellationTasks

public section

namespace Erdos821.P4Probe

open Blueprint.Graph

lemma imaginaryPower_eq_mellin (n) (ζ) :
    imaginaryPower n ζ = Blueprint.Analytic.mellin n ζ := by
  unfold imaginaryPower Blueprint.Analytic.mellin
  congr 1
  ring

lemma imaginaryPower_mul (n k) (hn : 0 < n) (hk : 0 < k) (ζ) :
    imaginaryPower (n * k) ζ = imaginaryPower n ζ * imaginaryPower k ζ := by
  unfold imaginaryPower
  rw [← Complex.exp_add]
  congr 1
  simp only [Nat.cast_mul, Real.log_mul (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne') (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne'), Complex.ofReal_add]
  ring

lemma phase_mul_shift (θ C D) :
    phase (θ * (C * D)) = Blueprint.Analytic.e (θ * C * D) := by
  unfold phase Blueprint.Analytic.e
  congr 1
  ring_nf
