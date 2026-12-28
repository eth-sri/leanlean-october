module

public import Erdos821.S34.BilinearRestrictions
public import Erdos821.S34.ProductSupport
public import Erdos821.P5.Basic

public section

namespace Erdos821.S34Core

open Blueprint.Analytic

theorem atom_cap_on_range (G) (k)
    (s : Finset (Tuple G k)) (U H : ℝ) (hU : 0 < U) (hH : 0 ≤ H)
    (hlo : ∀ z ∈ s, U / 2 ≤ (product G k z : ℝ))
    (hρ : ∀ n, 0 < n → rho G k n ≤ H / n) :
    ∀ n ∈ s.image (fun z => (product G k z : ℤ)),
      (∑ z, if (product G k z : ℤ) = n then tupleWeight G k z else 0) ≤ 2 * H / U := by
  intro n hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  rw [show (∑ D, if (product G k D : ℤ) = product G k z then tupleWeight G k D else 0) = rho G k (product G k z) by simp only [rho, Int.natCast_inj]]
  calc
    _ ≤ _ := hρ _ (tuple_product_pos G k z)
    _ ≤ _ := div_le_div_of_nonneg_left hH (by linarith) (hlo z hz)
    _ = _ := by field_simp
