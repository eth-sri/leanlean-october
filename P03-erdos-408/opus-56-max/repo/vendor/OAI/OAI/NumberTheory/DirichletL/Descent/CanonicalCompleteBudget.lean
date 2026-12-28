module

public import OAI.NumberTheory.DirichletL.Descent.CanonicalLongCosts
public import OAI.NumberTheory.DirichletL.Descent.RecursionParameters

public section

namespace OAI.SevenEighths.InverseMoment

theorem actual_complete_height_merge (dshort dlong)(Z F cstar loss Cs Cb A theta:ℝ)
    (hZ:1≤Z)(hcstar:0≤cstar)(hloss:0≤loss)(hCs:0≤Cs)(hCb:0≤Cb)(hA:0≤A):
    Cs*(1+‖theta‖)^dshort*Z^(F-cstar/256)+
      Cb*(1+A)*(1+‖theta‖)^dlong*Z^(F+loss)≤
    (Cs+Cb)*(1+A)*(1+‖theta‖)^ max dshort dlong *Z^(F+loss) := by
  have hp:1≤1+‖theta‖:=by simp
  have hshort:(1+‖theta‖)^dshort≤(1+‖theta‖)^ max dshort dlong :=
    pow_le_pow_right₀ hp (le_max_left _ _)
  have hlong:(1+‖theta‖)^dlong≤(1+‖theta‖)^ max dshort dlong :=
    pow_le_pow_right₀ hp (le_max_right _ _)
  have hs:Z^(F-cstar/256)≤Z^(F+loss):=
    Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  have hs':Cs*(1+‖theta‖)^dshort*Z^(F-cstar/256)≤
      Cs*(1+A)*(1+‖theta‖)^ max dshort dlong *Z^(F+loss):=by
    calc
      _≤Cs*(1+‖theta‖)^ max dshort dlong *Z^(F+loss):=by gcongr
      _≤_:=by
        have hh:Cs≤Cs*(1+A):=by nlinarith
        gcongr
  have hl':Cb*(1+A)*(1+‖theta‖)^dlong*Z^(F+loss)≤
      Cb*(1+A)*(1+‖theta‖)^ max dshort dlong *Z^(F+loss):=by gcongr
  linarith
