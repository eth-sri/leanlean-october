module

public import OAI.NumberTheory.DirichletL.Detector.LowNominalGeometry

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbePhysical

section
variable (Z T ell0 : ℝ)

def lowCentralShift  := Real.logb Z T-1-ell0

lemma lowCentralShift_scale (hZ : 1<Z) (hT : 0<T) :
    Z^(1+ell0+lowCentralShift Z T ell0)=T := by
  rw [lowCentralShift,show 1+ell0+(Real.logb Z T-1-ell0)=Real.logb Z T by ring]
  exact Real.rpow_logb (lt_trans zero_lt_one hZ) (ne_of_gt hZ) hT

end

lemma lowCentral_ratio_bounds (Z T ell ε : ℝ) (hZ : 0<Z)
    (hlo : Z^(-ε/2)≤T/Z^(1+ell)) (hhi : T/Z^(1+ell)≤Z^(ε/2)) :
    Z^(1+ell-ε/2)≤T ∧ T≤Z^(1+ell+ε/2) := by
  constructor
  · convert (le_div_iff₀ (Real.rpow_pos_of_pos hZ (1+ell))).mp hlo using 1
    rw [←Real.rpow_add hZ]
    congr 1
    ring
  · convert (div_le_iff₀ (Real.rpow_pos_of_pos hZ (1+ell))).mp hhi using 1
    rw [←Real.rpow_add hZ]
    congr 1
    ring
