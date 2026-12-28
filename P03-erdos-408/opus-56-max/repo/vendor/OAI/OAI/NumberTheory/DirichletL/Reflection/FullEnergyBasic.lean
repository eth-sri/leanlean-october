module

public import OAI.NumberTheory.DirichletL.Reflection.WholeTail
public import OAI.NumberTheory.DirichletL.Reflection.InactiveEnergy

public section

namespace OAI.SevenEighths.InverseReflectedPhase

lemma row_energy_le_retained {α } (rows) (f g : α→ℂ) (E)
    (hE : 0≤E) (hf : ∀ k∈rows,‖f k-g k‖≤E) :
    ∑ k∈rows,‖f k‖^2 ≤2* ∑ k∈rows,‖g k‖^2 +2*rows.card*E^2 := by
  calc
    _ ≤ _ := Finset.sum_le_sum (fun k hk => show ‖(f k)‖^2≤2*‖(g k)‖^2+2*E^2 by
        have hsq := pow_le_pow_left₀ (norm_nonneg (f k)) (by
            calc
              _ = ‖ g k +(f k - g k)‖ := by congr 1;ring
              _ ≤ ‖(g k)‖+‖ f k -(g k)‖ := norm_add_le _ _
              _ ≤ _ := add_le_add_right (hf k hk) _) 2
        nlinarith [sq_nonneg (‖(g k)‖-E)])
    _ = _ := by simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul];ring
