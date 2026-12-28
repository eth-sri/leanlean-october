module

public import PottsDiscontinuity.SixVertex.InfinityLiftedChoices

/-! # Integer endpoint lifts of admissible defect choices -/

@[expose] public section

open Finset

namespace PottsDiscontinuity.SixVertex

variable {N : ℕ}

@[simp] theorem indexedDefectChoice_ordered (x : Finset (Fin N))
    (d : Fin (defects x).card → Bool) (a : Fin (defects x).card) :
    indexedDefectChoice x d
      ⟨(defects x).orderEmbOfFin rfl a, (defects x).orderEmbOfFin_mem rfl a⟩ = d a := by
  change d ((defects x).orderIsoOfFin rfl |>.symm ((defects x).orderIsoOfFin rfl a)) = d a
  rw [OrderIso.symm_apply_apply]

/-- Cyclic finite endpoint of the indexed left/right move. -/
noncomputable def choiceEndpoint (x : Finset (Fin N))
    (d : Fin (defects x).card → Bool) (a : Fin (defects x).card) : Fin N :=
  if d a then prv ((defects x).orderEmbOfFin rfl a) else nxt ((defects x).orderEmbOfFin rfl a)

/-- Integer endpoint before sorting or cyclic reduction. -/
noncomputable def choiceEndpointLift (x : Finset (Fin N))
    (d : Fin (defects x).card → Bool) (a : Fin (defects x).card) : ℤ :=
  ((defects x).orderEmbOfFin rfl a).val + if d a then -1 else 1

theorem leftStepLift_eq_endpointLift (x : Finset (Fin N))
    (d : Fin (defects x).card → Bool) :
    leftStepLift (orderedDefectLift x) d = fun a => choiceEndpointLift x d a + a.val := by
  grind [leftStepLift, orderedDefectLift, defectCoordinate, choiceEndpointLift]

theorem choiceEndpoint_eq_motion (x : Finset (Fin N)) (d : Fin (defects x).card → Bool)
    (a : Fin (defects x).card) :
    choiceEndpoint x d a = defectMotion (horizontalOfDefectChoice x (indexedDefectChoice x d))
      ((defects x).orderEmbOfFin rfl a) := by
  have hh := horizontalOfDefectChoice_prv x (indexedDefectChoice x d)
    ⟨(defects x).orderEmbOfFin rfl a, by simp⟩
  simp_all [choiceEndpoint, defectMotion]

/-- The local admissibility condition on two canonically indexed neighboring defects. -/
theorem admissible_indexed_succ (x : Finset (Fin N)) (d : Fin (defects x).card → Bool)
    (ha : AdmissibleDefectChoice x (indexedDefectChoice x d))
    (a b : Fin (defects x).card)
    (hab : nxt ((defects x).orderEmbOfFin rfl a) = (defects x).orderEmbOfFin rfl b) :
    d a = false → d b = false := by
  intro hh
  have hc := ha ⟨(defects x).orderEmbOfFin rfl a, by simp⟩ (by
      simp_all) (by
      simp_all)
  simp_all

/-- Actual finite endpoints are injective for every admissible choice. -/
theorem choiceEndpoint_injective {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d)) :
    Function.Injective (choiceEndpoint x d) := by
  intro a b hab
  apply (defects x).orderEmbOfFin rfl |>.injective
  apply (flux_horizontalOfDefectChoice hx _ ha).defectMotion_injective (disjoint_upperOfDefectChoice hx _) (by simp)
    (by simp)
  grind [choiceEndpoint_eq_motion]

/-- Endpoint membership in the actual upper defect set. -/
theorem choiceEndpoint_mem {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d))
    (a : Fin (defects x).card) :
    choiceEndpoint x d a ∈ defects (upperOfHorizontal (horizontalOfDefectChoice x (indexedDefectChoice x d))) := by
  rw [(flux_horizontalOfDefectChoice hx _ ha).defects_eq_image (disjoint_upperOfDefectChoice hx _)]
  grind [orderEmbOfFin_mem, choiceEndpoint_eq_motion]

theorem card_upper_defects_choice {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d)) :
    (defects (upperOfHorizontal (horizontalOfDefectChoice x (indexedDefectChoice x d)))).card =
      (defects x).card := by
  have hf := flux_horizontalOfDefectChoice hx _ ha
  have hd := disjoint_upperOfDefectChoice hx (indexedDefectChoice x d)
  rw [hf.defects_eq_image hd]
  exact card_image_of_injOn (hf.defectMotion_injective hd)

theorem prv_val_zero (i : Fin N) (hi : i.val = 0) : (prv i).val + 1 = N := by
  cases N with
  | zero => omega
  | succ k =>
    simp_all

theorem choiceEndpointLift_bounds (x : Finset (Fin N)) (d : Fin (defects x).card → Bool)
    (a : Fin (defects x).card) : -1 ≤ choiceEndpointLift x d a ∧ choiceEndpointLift x d a ≤ N := by
  grind [choiceEndpointLift]

/-- Exact cyclic reduction of the integer endpoint, with both seam branches explicit. -/
theorem choiceEndpoint_val (x : Finset (Fin N)) (d : Fin (defects x).card → Bool)
    (a : Fin (defects x).card) :
    (choiceEndpoint x d a).val =
      if choiceEndpointLift x d a < 0 then choiceEndpointLift x d a + N
      else if N ≤ choiceEndpointLift x d a then choiceEndpointLift x d a - N
      else choiceEndpointLift x d a := by
  let i := (defects x).orderEmbOfFin rfl a
  have hi := i.isLt
  cases hd : d a
  · grind [nxt_val_of_lt, choiceEndpoint, choiceEndpointLift, nxt_val_wrap]
  by_cases hz : i.val = 0
  · grind [prv_val_zero, choiceEndpoint, choiceEndpointLift]
  grind [prv_val_of_pos, choiceEndpoint, choiceEndpointLift]

theorem choiceEndpointLift_injective {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d)) :
    Function.Injective (choiceEndpointLift x d) := by
  intro a b hab
  have h1 := choiceEndpoint_val x d a
  have h2 := choiceEndpoint_val x d b
  grind [choiceEndpoint_injective]

/-- Valid integer endpoint lifts preserve the strict linear order before reducing modulo N. -/
theorem choiceEndpointLift_strictMono {x : Finset (Fin N)} (hx : NoConsecutiveUp x)
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d)) :
    StrictMono (choiceEndpointLift x d) := by
  intro a b hab
  have hsite := (defects x).orderEmbOfFin rfl |>.strictMono hab
  grind [choiceEndpointLift, choiceEndpointLift_injective, nxt_val_of_lt, admissible_indexed_succ]

private theorem choiceEndpointLift_no_extremes {x : Finset (Fin N)}
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d))
    (a b : Fin (defects x).card) :
    ¬ (choiceEndpointLift x d a = -1 ∧ choiceEndpointLift x d b = N) := by
  grind [choiceEndpointLift, nxt_val_wrap, admissible_indexed_succ]

/-- All endpoints remain in a cyclic interval of length strictly less than N. -/
theorem choiceEndpointLift_span {x : Finset (Fin N)} (hN : 0 < N) (hx : NoConsecutiveUp x)
    (d : Fin (defects x).card → Bool) (ha : AdmissibleDefectChoice x (indexedDefectChoice x d))
    (a b : Fin (defects x).card) : choiceEndpointLift x d b - choiceEndpointLift x d a < N := by
  have h1 := choiceEndpointLift_bounds x d a
  have h2 := choiceEndpointLift_bounds x d b
  have hnot := choiceEndpointLift_no_extremes d ha a b
  have hne : choiceEndpointLift x d b - choiceEndpointLift x d a ≠ N := by
    intro he
    have hfa := choiceEndpoint_val x d a
    have hfb := choiceEndpoint_val x d b
    grind [choiceEndpoint_injective]
  omega

end PottsDiscontinuity.SixVertex
