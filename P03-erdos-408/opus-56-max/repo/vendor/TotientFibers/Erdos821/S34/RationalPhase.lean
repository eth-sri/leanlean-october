module

public import Erdos821.S34.LogMultiplier
public import Erdos821.P5.Basic

public section

namespace Erdos821.S34Core

open Blueprint.Analytic

theorem norm_e (t) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]
