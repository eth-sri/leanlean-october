module

public import OAI.NumberTheory.DirichletL.Detector.LowReflectedExponent

public section

namespace OAI.SevenEighths.ProbeLowReflected

open InverseTerminalWidths

theorem compensated_reflected_exponent_with_length (d ell₀ O₀ H A₀ N₀ S₀ B₀ za v ell el θ ε)
    (hd : 0≤d) (_hd1 : d≤1/6) (hε : 0≤ε)
    (hO : -ε≤O₀) (hH : H≤ 5/6-2*d -O₀+ε)
    (hA : 2*A₀≤O₀+ε) (hN : 0≤N₀) (hNA : N₀≤A₀)
    (hS : 0≤S₀) (hB : 0≤B₀) (hell : ell₀≤1/6-d+ε) (hz : za≤ell₀+ε)
    (hv : -ε≤v) (hl : -ε≤ell) (he : -ε≤el) (hθ : |θ|≤ε)
    (hret : v+3*ell+el≤2*H+2*A₀+2*za-1-ell₀-θ-N₀-3*B₀+ε) :
    reflectedExponent O₀ H S₀ B₀ za v ell el
      (2*H+2*A₀+2*za-1-ell₀-θ-N₀-3*B₀)≤5/6-2*d+40*ε := by
  let Td := 2*H+2*A₀+2*za-1-ell₀-θ-N₀-3*B₀
  have hθlo : -ε≤θ := (abs_le.mp hθ).1
  have hθhi : θ≤ε := by grind
  have hcol : v+ell≤H+10*ε := by grind
  have hmax : max H (v+ell)≤H+10*ε := by grind
  have hk := le_max_left 0 (Td-v-3*ell-el)
  by_cases hu : hybridSaving v za=za
  · unfold reflectedExponent
    grind
  · have hhalf := show v/2-ε/2≤hybridSaving v za by
      unfold hybridSaving at *
      grind
    have hquarter := show Td/4≤(v+3*ell+el)/4+max 0 (Td-(v+3*ell+el))/2 by grind
    have hcharge : Td/4-17*ε/12≤
        hybridSaving v za+ell+2*el/3+max 0 (Td-v-3*ell-el)/2 := by
      grind
    have hbound : reflectedExponent O₀ H S₀ B₀ za v ell el Td≤
        O₀/2+H-S₀-B₀+za-Td/4+(10+17/12)*ε := by
      unfold reflectedExponent
      linarith
    grind
