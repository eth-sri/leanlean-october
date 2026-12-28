module

public import Chazelle.Core.SpecNF

/-!
# WP-M (B3′, part 1): the box stretch

Two chains with the same vertex sequence in different host polygons have chain models that
differ only in the box radius (`Chain.radius = coordBound C.P + 1`, a sum over all host
vertices).  They are related by the **box stretch** `φ = σ × σ`, where
`σ x = x + (k - 1) (max (x - B) 0 + min (x + B) 0)`: the identity on `[-B, B]`, affine with slope
`k > 0` outside, so that `σ R = R'` for `k = (R' - B) / (R - B)` (design
`docs/design-downphase.md`, finding M6).

Contents: `stretch` and its algebra (identity inside, the affine pieces, strict monotonicity,
continuity, the inverse `stretch B k⁻¹`, oddness, the radius), the homeomorphism
`stretchHomeo`, and the box image `stretchPt '' box R = box R'`.
-/

namespace Chazelle.Core.BoxT

@[expose] public section

open Set

variable {x R R' : ℝ}

/-- The stretch of the line: the identity on `[-B, B]`, slope `k` outside. -/
noncomputable def stretch (B k x : ℝ) : ℝ := x + (k - 1) * (max (x - B) 0 + min (x + B) 0)

variable {B k : ℝ}

theorem stretch_of_abs_le (_hB : 0 ≤ B) (hx : |x| ≤ B) : stretch B k x = x := by
  unfold stretch
  obtain ⟨h1⟩ := abs_le.1 hx
  grind

section
variable (hB : 0 ≤ B)
include hB

theorem stretch_of_ge (hx : B ≤ x) : stretch B k x = B + (x - B) * k := by
  unfold stretch
  rw [max_eq_left (by linarith), min_eq_right (by linarith)]
  ring

theorem stretch_of_le (hx : x ≤ -B) :
    stretch B k x = -B + (x + B) * k := by
  grind [stretch]

end

theorem continuous_stretch (B k : ℝ) : Continuous (stretch B k) := by
  unfold stretch; fun_prop

section
variable (hB : 0 ≤ B)
include hB

theorem stretch_neg (x : ℝ) : stretch B k (-x) = -stretch B k x := by
  grind [stretch]

/-- The stretch is strictly increasing. -/
theorem stretch_strictMono (hk : 0 < k) : StrictMono (stretch B k) := by
  -- slope at least `min 1 k` between any two points
  have key : ∀ x y, x < y → stretch B k x < stretch B k y := by
    intro x y hxy
    have e : ∀ z, stretch B k z = if z ≤ -B then -B + (z + B) * k else if z ≤ B then z
        else B + (z - B) * k := by
      grind [stretch]
    rw [e x, e y]
    split_ifs <;> nlinarith
  exact key

theorem stretch_inv (hk : 0 < k) (x : ℝ) : stretch B k⁻¹ (stretch B k x) = x := by
  rcases le_total x (-B) with h | h
  · have h1 : stretch B k x ≤ -B := by
      rw [stretch_of_le hB h]; nlinarith
    grind [stretch_of_le]
  · rcases le_total x B with h' | h'
    · grind [stretch]
    · have h1 : B ≤ stretch B k x := by
        rw [stretch_of_ge hB h']; nlinarith
      grind [stretch]

end

/-- The stretch as a homeomorphism of the line. -/
noncomputable def stretchHomeoLine (hB : 0 ≤ B) (hk : 0 < k) : ℝ ≃ₜ ℝ where
  toFun := stretch B k
  invFun := stretch B k⁻¹
  left_inv := stretch_inv hB hk
  right_inv x := by
    have := stretch_inv hB (inv_pos.2 hk) x
    rwa [inv_inv] at this
  continuous_toFun := continuous_stretch B k
  continuous_invFun := continuous_stretch B k⁻¹

/-- **The box stretch** of the plane. -/
noncomputable def stretchPt (B k : ℝ) (p : Point) : Point := (stretch B k p.1, stretch B k p.2)

/-- The box stretch as a homeomorphism of the plane. -/
noncomputable def stretchHomeo (hB : 0 ≤ B) (hk : 0 < k) : Point ≃ₜ Point :=
  (stretchHomeoLine hB hk).prodCongr (stretchHomeoLine hB hk)

theorem stretchPt_of_le (hB : 0 ≤ B) {p : Point} (h1 : |p.1| ≤ B) (h2 : |p.2| ≤ B) :
    stretchPt B k p = p := by
  grind [stretch_of_abs_le, stretchPt]

/-- The slope that maps the radius `R` to `R'`. -/
noncomputable def slope (B R R' : ℝ) : ℝ := (R' - B) / (R - B)

theorem slope_pos (hR : B < R) (hR' : B < R') : 0 < slope B R R' :=
  div_pos (by linarith) (by linarith)

section
variable (hB : 0 ≤ B) (hR : B < R)
include hB hR

theorem stretch_radius :
    stretch B (slope B R R') R = R' := by
  grind [stretch, slope]

/-- The stretch maps the open interval `(-R, R)` onto `(-R', R')`. -/
theorem abs_stretch_lt_iff (hR' : B < R') (x : ℝ) :
    |stretch B (slope B R R') x| < R' ↔ |x| < R := by
  have hm := stretch_strictMono hB (slope_pos hR hR')
  have h1 : stretch B (slope B R R') R = R' := stretch_radius hB hR
  have h2 : stretch B (slope B R R') (-R) = -R' := by grind [stretch_neg]
  have e1 : ∀ x, stretch B (slope B R R') x < R' ↔ x < R := fun x => by
    have := hm.lt_iff_lt (a := x) (b := R); grind
  have e2 : ∀ x, -R' < stretch B (slope B R R') x ↔ -R < x := fun x => by
    have := hm.lt_iff_lt (a := -R) (b := x); grind
  grind

/-- **The box image.** -/
theorem stretchPt_mem_box_iff (hR' : B < R') (p : Point) :
    stretchPt B (slope B R R') p ∈ Chazelle.Chain.box R' ↔ p ∈ Chazelle.Chain.box R := by
  grind [stretchPt, Chain.box, abs_stretch_lt_iff]
