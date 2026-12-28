module

public import PottsDiscontinuity.SixVertex.InfinityCyclic
public import PottsDiscontinuity.SixVertex.InfinityGround

/-! # Canonical ordering of moved cyclic defect lifts -/

@[expose] public section

open Finset

namespace PottsDiscontinuity.SixVertex

variable {N k : ℕ}

/-- Shift an ordered site's integer coordinate by its label. -/
noncomputable def orderedSiteLift (s : Finset (Fin N)) (hs : s.card = k) : Fin k → ℤ :=
  fun a => (s.orderEmbOfFin hs a).val + a.val

theorem defectGroundWeight_eq_orderedSiteLift (x : Finset (Fin N)) (hs : (defects x).card = k) :
    defectGroundWeight x = sineLiftWeight (N + k) (orderedSiteLift (defects x) hs) := by
  subst k
  rfl

private theorem strictMono_snoc {A : Type*} [Preorder A] {k : ℕ}
    {f : Fin k → A} {a : A} (hf : StrictMono f) (ha : ∀ i, f i < a) :
    StrictMono (Fin.snoc f a) := by
  intro i j hij
  cases i using Fin.lastCases with
  | last => grind
  | cast i =>
    cases j using Fin.lastCases with
    | last => simp_all
    | cast j =>
      simpa  using hf hij

/-- With no seam crossing, the canonical ordered endpoint lift is the labelled lift. -/
theorem sineLiftWeight_canonical_no_wrap (s : Finset (Fin N)) (hs : s.card = k)
    (u : Fin k → ℤ) (hu : StrictMono u) (f : Fin k → Fin N)
    (hmem : ∀ a, f a ∈ s) (hf : ∀ a, (f a).val = u a) :
    sineLiftWeight (N + k) (orderedSiteLift s hs) =
      sineLiftWeight (N + k) fun a => u a + a.val := by
  have he := Finset.orderEmbOfFin_unique hs hmem (by
      intro a b hab
      have hh := hu hab
      grind)
  have hcoord : orderedSiteLift s hs = fun a => u a + a.val := by
    funext a
    simp_all [orderedSiteLift]
  grind

/-- A left seam crossing moves the old first endpoint to the end. The label
change contributes a common translation by minus one, which cancels exactly. -/
theorem sineLiftWeight_canonical_left_wrap {k : ℕ} (hN : 0 < N)
    (s : Finset (Fin N)) (hs : s.card = k + 1) (u : Fin (k + 1) → ℤ)
    (hu : StrictMono u) (h0 : u 0 = -1) (f : Fin (k + 1) → Fin N)
    (hmem : ∀ a, f a ∈ s) (hf0 : ((f 0).val : ℤ) = N - 1)
    (hfs : ∀ a : Fin k, (f a.succ).val = u a.succ)
    (hbound : ∀ a : Fin k, u a.succ < N - 1) :
    sineLiftWeight (N + (k + 1 : ℕ)) (orderedSiteLift s hs) =
      sineLiftWeight (N + (k + 1 : ℕ)) fun a => u a + a.val := by
  let g : Fin _ → Fin N := Fin.snoc (fun a  => f a.succ) (f 0)
  have hgm : StrictMono g := by
    apply strictMono_snoc
    · intro a b hab
      have hab' : a.succ < b.succ := by grind
      have hh := hu hab'
      grind
    grind
  let P : ℤ := N + (k + 1)
  let t : Fin _ → ℤ := fun a => u a + a.val
  have hcoord : orderedSiteLift s hs = fun a => cyclicLiftLeft P t a + (-1) := by
    funext a
    unfold orderedSiteLift
    rw [← congrFun (Finset.orderEmbOfFin_unique hs (by
        intro a
        cases a using Fin.lastCases with
        | last => grind [Fin.snoc_last]
        | cast a => grind [Fin.snoc_castSucc]) hgm) a]
    cases a using Fin.lastCases with
    | cast a =>
      simp  [g, Fin.snoc_castSucc, cyclicLiftLeft, Fin.snoc_castSucc,
        t, hfs, Nat.cast_add, Nat.cast_one]
      ring
    | last =>
      simp  [g, Fin.snoc_last, cyclicLiftLeft, Fin.snoc_last, t, hf0, h0,
        Fin.val_zero, Fin.val_last, Nat.cast_zero, P]
      ring
  rw [hcoord, sineLiftWeight_translate]
  simpa  [P, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] using
    sineLiftWeight_cyclicLiftLeft P (by omega) t

/-- A right seam crossing puts the old last endpoint first. Applying the left
cyclic cut to the canonical lift differs from the original lift by translation one. -/
theorem sineLiftWeight_canonical_right_wrap {k : ℕ} (hN : 0 < N)
    (s : Finset (Fin N)) (hs : s.card = k + 1) (u : Fin (k + 1) → ℤ)
    (hu : StrictMono u) (hlast : u (Fin.last k) = N) (f : Fin (k + 1) → Fin N)
    (hmem : ∀ a, f a ∈ s) (hflast : ((f (Fin.last k)).val : ℤ) = 0)
    (hfs : ∀ a : Fin k, (f a.castSucc).val = u a.castSucc)
    (hbound : ∀ a : Fin k, 0 < u a.castSucc) :
    sineLiftWeight (N + (k + 1 : ℕ)) (orderedSiteLift s hs) =
      sineLiftWeight (N + (k + 1 : ℕ)) fun a => u a + a.val := by
  let g : Fin _ → Fin N := Fin.cons (f (Fin.last k)) fun a  => f a.castSucc
  have hgm : StrictMono g := by
    apply Fin.strictMono_cons.mpr
    constructor
    · grind
    intro a b hab
    have hab' : a.castSucc < b.castSucc := hab
    have hh := hu hab'
    grind
  have he := Finset.orderEmbOfFin_unique hs (by
      intro a
      cases a using Fin.cases with
      | zero => exact hmem _
      | succ a => exact hmem a.castSucc) hgm
  let P : ℤ := N + (k + 1)
  let t : Fin _ → ℤ := fun a => u a + a.val
  have hcoord : cyclicLiftLeft P (orderedSiteLift s hs) = fun a => t a + 1 := by
    funext a
    cases a using Fin.lastCases with
    | cast a =>
      simp  [cyclicLiftLeft, Fin.snoc_castSucc, orderedSiteLift]
      rw [← congrFun he a.succ]
      grind [Fin.cons_succ]
    | last =>
      simp  [cyclicLiftLeft, Fin.snoc_last, orderedSiteLift]
      rw [← congrFun he 0]
      grind [Fin.cons_zero]
  have hc := sineLiftWeight_cyclicLiftLeft P (by omega) (orderedSiteLift s hs)
  rw [hcoord, sineLiftWeight_translate] at hc
  grind [Int.cast_natCast]

end PottsDiscontinuity.SixVertex
