module

public import Erdos821.S2.MemoryEdge

public section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph

lemma norm_imaginaryPower (n) (ζ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp, show (ζ * Real.log (↑n) * Complex.I).re = 0 by
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring, Real.exp_zero]
