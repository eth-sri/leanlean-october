module

public import OAI.NumberTheory.DirichletL.Detector.InitialFubini

@[expose] public noncomputable section

namespace OAI

open MeasureTheory

namespace SevenEighths.ProbePhysical

open ProbeMellinBoundary

def sourceHeightShear : HeightSpace ≃ᵐ HeightSpace where
  toFun p := ((p.1.1+p.1.2,p.1.2),p.2)
  invFun p := ((p.1.1-p.1.2,p.1.2),p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : HeightSpace=>((p.1.1+p.1.2,p.1.2),p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : HeightSpace=>((p.1.1-p.1.2,p.1.2),p.2))
    fun_prop

lemma sourceHeightShear_preserving : MeasurePreserving sourceHeightShear heightMeasure heightMeasure := (measurePreserving_add_prod volume volume).prod (MeasurePreserving.id volume)

lemma sourceMellinWeight_shear (W0 W1) (X Y Z) (t w z) :
    sourceMellinWeight W0 W1 X Y Z (t+1-z) w z=
      X ^(1/2-z)* Z ^t* Y ^(w-1)*Complex.exp (t^2)*
        mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) z*mellin W1 w := by
  simp only [sourceMellinWeight,show t+1-z+z-1=t by ring]
