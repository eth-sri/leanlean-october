module

public import OAI.NumberTheory.DirichletL.Detector.RayNormalization

public section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.ProbeRaySlots

local notation "Id" => Ideal HeckeFamily.O

lemma annular_power_separation (a b r s : ℝ) (ha : 0<a) (hrs : r<s) :
    ∀ᶠZ : ℝ in atTop,b*Z^r<a*Z^s := by
  filter_upwards [(tendsto_rpow_atTop (show 0<s-r by linarith)).eventually (eventually_gt_atTop (b/a)),eventually_gt_atTop 0] with Z hZ hZ0
  calc
    _ < _ := mul_lt_mul_of_pos_right (show b<a*Z^(s-r) by
        nlinarith [(div_lt_iff₀ ha).mp hZ]) (Real.rpow_pos_of_pos hZ0 _)
    _=a*Z^s := by rw [mul_assoc,←Real.rpow_add hZ0];simp

variable {ι : Type*} [Fintype ι] (C : Set Id) (S : Finset Id) (a b ell : ι→ℝ) (ha : ∀i,0<a i) (hab : ∀i,a i≤b i) (hell : Function.Injective ell)
include ha hab hell

theorem power_pools_eventually_disjoint :
    ∀ᶠZ : ℝ in atTop,∀i j, i≠j→Disjoint (pool C S (a i) (b i) (Z^ ell i))
      (pool C S (a j) (b j) (Z^ ell j)) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases hij : i=j
  · exact Filter.Eventually.of_forall (fun Z hn=>(hn hij).elim)
  rcases lt_or_gt_of_ne (show ell i≠ell j by grind) with hlt|hgt
  · filter_upwards [annular_power_separation _ (b i) (ell i) (ell j) (ha j) hlt,
      eventually_gt_atTop (0:ℝ)] with Z hsep hZ _
    apply Finset.disjoint_left.mpr
    intro P hPi hPj
    have hi := pool_norm_bounds C S (ha i).le (hab i) (Real.rpow_pos_of_pos hZ _) P hPi
    have hj := pool_norm_bounds C S (ha j).le (hab j) (Real.rpow_pos_of_pos hZ _) P hPj
    nlinarith
  · filter_upwards [annular_power_separation _ _ _ _ (ha i) hgt,
      eventually_gt_atTop (0:ℝ)] with Z hsep hZ _
    apply Finset.disjoint_left.mpr
    intro P hPi hPj
    have hi := pool_norm_bounds C S (ha i).le (hab i) (Real.rpow_pos_of_pos hZ _) P hPi
    have hj := pool_norm_bounds C S (ha j).le (hab j) (Real.rpow_pos_of_pos hZ _) P hPj
    nlinarith

theorem power_pool_tuples_eventually_injective :
    ∀ᶠZ : ℝ in atTop,∀P:(∀i,pool C S (a i) (b i) (Z^ ell i)),
      Function.Injective (fun i=>(P i).val) := by
  filter_upwards [power_pools_eventually_disjoint C S a b ell ha hab hell] with Z hZ P
  intro i j heq
  by_contra hn
  exact Finset.disjoint_left.mp (hZ i j hn) (P i).property (by grind)
