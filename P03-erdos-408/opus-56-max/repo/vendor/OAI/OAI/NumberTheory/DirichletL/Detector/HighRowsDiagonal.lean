module

public import OAI.NumberTheory.DirichletL.Detector.LocalSummation

public section

namespace OAI.SevenEighths.ProbeEuler

variable (f : ℕ→ℕ→ℂ) (R : ℂ) (hstep : ∀ r m,f (r+1) (m+1)=R*f r m) (hz : ∀ r,f (r+1) 0=0) (hs : Summable (f 0))
include hstep hz hs

theorem diagonal_recurrence_inner_hasSum (r) : HasSum (f r) (R^r*∑' m,f 0 m) := by
  have he := show ∀ r m,f r m=if r≤m then R^r*f 0 (m-r) else 0 by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro m
        cases m with
        | zero => grind
        | succ m =>
          grind
  simpa only [show ∑ m∈Finset.range r,f r m =0 by
      apply Finset.sum_eq_zero
      grind,zero_add] using (show HasSum (fun m=>f r (m+r)) (R^r*∑' m,f 0 m) by
      convert hs.hasSum.mul_left (R^r) using 1
      grind).sum_range_add

theorem diagonal_recurrence_hasSum (hR : ‖R‖<1) :
    HasSum (fun r=>∑' m,f r m) ((∑' m,f 0 m)/(1-R)) := by
  have he (r : ℕ) := (diagonal_recurrence_inner_hasSum f R hstep hz hs r).tsum_eq
  have hg : HasSum (fun r=>R^r* ∑' m,f 0 m) ((∑' m,f 0 m)/(1-R)) := by
    simpa only [div_eq_mul_inv,mul_comm] using
      (hasSum_geometric_of_norm_lt_one hR).mul_right (∑' m,f 0 m)
  grind
