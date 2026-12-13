module

public import PottsDiscontinuity.FK.Lattice
public import PottsDiscontinuity.TorusTopology.CompassWordTurning

/-! Discrete Hopf Umlaufsatz on `ℤ²`: every simple square-lattice cycle has total
signed quarter-turn `+4` or `-4`. -/

@[expose] public section

namespace PottsDiscontinuity.TorusTopology
open SimpleGraph Finset Planar.Medial

/-- Compass label of a directed square-lattice edge: east, north, west, south. -/
def squareDartCompass (d : FK.squareLattice.Dart) : Fin 4 :=
  if d.fst.1 < d.snd.1 then 0 else if d.fst.2 < d.snd.2 then 1
  else if d.snd.1 < d.fst.1 then 2 else 3

/-- Ordered geometric directions of every edge of a lattice walk. -/
def squareWalkCompassDirections {u v : ℤ × ℤ} (p : FK.squareLattice.Walk u v) :
    List (Fin 4) := p.darts.map squareDartCompass

/-- Signed quarter-turn sum, including the last-to-first edge pair. -/
def squareWalkCyclicTurn {u : ℤ × ℤ} (p : FK.squareLattice.Walk u u) : ℤ :=
  ((squareWalkCompassDirections p).zipWith primalCompassQuarterTurn
    ((squareWalkCompassDirections p).rotate 1)).sum

section HopfUmlaufsatz

private def dirOf (u v : ℤ × ℤ) : Fin 4 :=
  if u.1 < v.1 then 0 else if u.2 < v.2 then 1 else if v.1 < u.1 then 2 else 3

private def dirVec : Fin 4 → ℤ × ℤ
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | 3 => (0, -1)

private def isUnit (u : ℤ × ℤ) : Prop :=
  u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1)

private def toC (p : ℤ × ℤ) : ℂ := (p.1 : ℝ) + (p.2 : ℝ) * Complex.I

private noncomputable def dtheta (a b : ℂ) : ℝ := Complex.arg (b / a)

@[simp] private lemma toC_re (p : ℤ × ℤ) : (toC p).re = p.1 := by simp [toC]
@[simp] private lemma toC_im (p : ℤ × ℤ) : (toC p).im = p.2 := by simp [toC]

private lemma toC_add (a b : ℤ × ℤ) : toC (a + b) = toC a + toC b := by
  simp only [toC, Prod.fst_add, Prod.snd_add, Int.cast_add, Complex.ofReal_add]; ring

private lemma toC_sub (a b : ℤ × ℤ) : toC (a - b) = toC a - toC b := by
  simp only [toC, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Complex.ofReal_sub]; ring

private lemma toC_ne_zero {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : toC p ≠ 0 := by
  intro h
  have h1 : (p.1 : ℝ) = 0 := by simpa [toC] using congrArg Complex.re h
  have h2 : (p.2 : ℝ) = 0 := by simpa [toC] using congrArg Complex.im h
  exact hp (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))

private lemma dtheta_mul_left {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    dtheta (c * a) (c * b) = dtheta a b := by
  simp [dtheta, mul_div_mul_left _ _ hc]

private lemma dtheta_eq_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : -Real.pi < b.arg - a.arg) (h2 : b.arg - a.arg ≤ Real.pi) :
    dtheta a b = b.arg - a.arg := by
  have h : b / a = ((‖b‖ / ‖a‖ : ℝ) : ℂ) *
      (Complex.cos (b.arg - a.arg : ℝ) + Complex.sin (b.arg - a.arg : ℝ) * Complex.I) := by
    rw [← Complex.exp_mul_I]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b, ← Complex.norm_mul_exp_arg_mul_I a]
    rw [mul_div_mul_comm, ← Complex.exp_sub]
    push_cast; ring_nf
  have hr : 0 < ‖b‖ / ‖a‖ := div_pos (norm_pos_iff.mpr hb) (norm_pos_iff.mpr ha)
  rw [dtheta, h, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩]

private lemma dtheta_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    dtheta a b = b.arg - a.arg := by
  have ha' : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hb' : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  rw [abs_lt] at ha' hb'
  exact dtheta_eq_sub (fun h => by simp [h] at ha) (fun h => by simp [h] at hb)
    (by linarith) (by linarith)

private lemma dtheta_of_uhp {a b : ℂ}
    (ha : 0 < a.im ∨ a.im = 0 ∧ 0 < a.re) (hb : 0 < b.im ∨ b.im = 0 ∧ 0 < b.re) :
    dtheta a b = b.arg - a.arg := by
  have hmem : ∀ z : ℂ, 0 < z.im ∨ z.im = 0 ∧ 0 < z.re →
      z ≠ 0 ∧ 0 ≤ z.arg ∧ z.arg < Real.pi := by
    intro z hz
    rcases hz with him | ⟨him, hre⟩
    · exact ⟨fun h => by simp [h] at him, Complex.arg_nonneg_iff.mpr him.le,
        Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')⟩
    · exact ⟨fun h => by simp [h] at hre, Complex.arg_nonneg_iff.mpr him.ge,
        Complex.arg_lt_pi_iff.mpr (Or.inl hre.le)⟩
  obtain ⟨ha0, ha1, ha2⟩ := hmem a ha
  obtain ⟨hb0, hb1, hb2⟩ := hmem b hb
  exact dtheta_eq_sub ha0 hb0 (by linarith) (by linarith)

private lemma arg_one_add_I : (1 + Complex.I).arg = Real.pi / 4 := by
  have h : (1 + Complex.I) = ((Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.cos (Real.pi / 4 : ℝ) + Complex.sin (Real.pi / 4 : ℝ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.I_re, add_zero, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_zero, Real.cos_pi_div_four]
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    · simp only [Complex.add_im, Complex.one_im, Complex.I_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.I_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_one, Real.sin_pi_div_four]
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [h, Complex.arg_real_mul _ (by positivity),
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

private lemma arg_one_sub_I : (1 - Complex.I).arg = -(Real.pi / 4) := by
  have h : (1 - Complex.I) = ((Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.cos (-(Real.pi / 4) : ℝ) + Complex.sin (-(Real.pi / 4) : ℝ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.I_re, sub_zero, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.add_re, Complex.I_im,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_zero, Real.cos_neg, Real.cos_pi_div_four,
        add_zero]
      rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
    · simp only [Complex.sub_im, Complex.one_im, Complex.I_im, zero_sub, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.add_im, Complex.I_re,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_one, Real.sin_neg, Real.sin_pi_div_four,
        zero_add]
      rw [mul_neg, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [h, Complex.arg_real_mul _ (by positivity),
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

private lemma dtheta_one_I :
    dtheta 1 (1 + Complex.I) + dtheta (1 + Complex.I) Complex.I = Real.pi / 2 := by
  have h1 : Complex.I / (1 + Complex.I) = ((1 / 2 : ℝ) : ℂ) * (1 + Complex.I) := by
    have hne : (1 + Complex.I : ℂ) ≠ 0 := by intro h; simpa using congrArg Complex.re h
    rw [div_eq_iff hne]; push_cast; ring_nf; simp [Complex.I_sq]
  simp only [dtheta, div_one, h1, Complex.arg_real_mul _ (by positivity : (0 : ℝ) < 1 / 2),
    arg_one_add_I]
  ring

private lemma dtheta_one_neg_I :
    dtheta 1 (1 - Complex.I) + dtheta (1 - Complex.I) (-Complex.I) = -(Real.pi / 2) := by
  have h1 : (-Complex.I) / (1 - Complex.I) = ((1 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    have hne : (1 - Complex.I : ℂ) ≠ 0 := by intro h; simpa using congrArg Complex.re h
    rw [div_eq_iff hne]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  simp only [dtheta, div_one, h1, Complex.arg_real_mul _ (by positivity : (0 : ℝ) < 1 / 2),
    arg_one_sub_I]
  ring

private lemma dtheta_step_cancel {A u : ℤ × ℤ} (hu : isUnit u)
    (hA : A ≠ (0, 0)) (hAu : A + u ≠ (0, 0)) :
    dtheta (toC A) (toC (A + u)) + dtheta (toC (A + u)) (toC A) = 0 := by
  have hmul : ∀ x : ℤ, 0 ≤ x * (x + 1) := fun x => by rcases le_or_gt 0 x with h | h <;> nlinarith
  have hmul' : ∀ x : ℤ, 0 ≤ x * (x - 1) := fun x => by rcases le_or_gt 1 x with h | h <;> nlinarith
  have hdot : (0 : ℤ) < A.1 * (A.1 + u.1) + A.2 * (A.2 + u.2) := by
    rcases hu with rfl | rfl | rfl | rfl
    · have h1 := hmul A.1; have h2 := sq_nonneg A.2
      simp only [Prod.fst_add, Prod.snd_add, ne_eq, Prod.ext_iff, not_and] at hA hAu ⊢
      rcases eq_or_ne A.1 0 with h | h
      · have : A.2 ≠ 0 := hA h
        nlinarith [mul_self_pos.mpr this]
      · rcases eq_or_ne (A.1 + 1) 0 with h' | h'
        · have : A.2 ≠ 0 := by simpa using hAu h'
          nlinarith [mul_self_pos.mpr this]
        · have : 0 < A.1 * (A.1 + 1) := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero h h'))
          nlinarith
    · have h1 := hmul' A.1; have h2 := sq_nonneg A.2
      simp only [Prod.fst_add, Prod.snd_add, ne_eq, Prod.ext_iff, not_and] at hA hAu ⊢
      rcases eq_or_ne A.1 0 with h | h
      · have : A.2 ≠ 0 := hA h
        nlinarith [mul_self_pos.mpr this]
      · rcases eq_or_ne (A.1 - 1) 0 with h' | h'
        · have : A.2 ≠ 0 := by have := hAu (by omega); omega
          nlinarith [mul_self_pos.mpr this]
        · have : 0 < A.1 * (A.1 - 1) := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero h h'))
          nlinarith
    · have h1 := hmul A.2; have h2 := sq_nonneg A.1
      simp only [Prod.fst_add, Prod.snd_add, ne_eq, Prod.ext_iff, not_and] at hA hAu ⊢
      rcases eq_or_ne A.2 0 with h | h
      · have : A.1 ≠ 0 := fun h1 => hA h1 h
        nlinarith [mul_self_pos.mpr this]
      · rcases eq_or_ne (A.2 + 1) 0 with h' | h'
        · have : A.1 ≠ 0 := fun h1 => hAu (by omega) h'
          nlinarith [mul_self_pos.mpr this]
        · have : 0 < A.2 * (A.2 + 1) := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero h h'))
          nlinarith
    · have h1 := hmul' A.2; have h2 := sq_nonneg A.1
      simp only [Prod.fst_add, Prod.snd_add, ne_eq, Prod.ext_iff, not_and] at hA hAu ⊢
      rcases eq_or_ne A.2 0 with h | h
      · have : A.1 ≠ 0 := fun h1 => hA h1 h
        nlinarith [mul_self_pos.mpr this]
      · rcases eq_or_ne (A.2 - 1) 0 with h' | h'
        · have : A.1 ≠ 0 := fun h1 => hAu (by omega) (by omega)
          nlinarith [mul_self_pos.mpr this]
        · have : 0 < A.2 * (A.2 - 1) := lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero h h'))
          nlinarith
  have hre : 0 < (toC (A + u) / toC A).re := by
    rw [Complex.div_re, toC_re, toC_im, toC_re, toC_im]
    have hden : 0 < Complex.normSq (toC A) := Complex.normSq_pos.mpr (toC_ne_zero hA)
    have hnum : (0 : ℝ) < (A.1 : ℝ) * ((A + u).1 : ℝ) + (A.2 : ℝ) * ((A + u).2 : ℝ) := by
      exact_mod_cast hdot
    have : ((A + u).1 : ℝ) * (A.1 : ℝ) / Complex.normSq (toC A) +
        ((A + u).2 : ℝ) * (A.2 : ℝ) / Complex.normSq (toC A) =
        ((A.1 : ℝ) * ((A + u).1 : ℝ) + (A.2 : ℝ) * ((A + u).2 : ℝ)) / Complex.normSq (toC A) := by ring
    rw [this]; exact div_pos hnum hden
  have harg_ne : (toC (A + u) / toC A).arg ≠ Real.pi := by
    have hlt := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).2
    linarith [Real.pi_pos]
  rw [dtheta, dtheta, show toC A / toC (A + u) = (toC (A + u) / toC A)⁻¹ from (inv_div _ _).symm,
    Complex.arg_inv, ite_eq_right_iff.mpr (fun h => absurd h harg_ne)]
  ring

private lemma square_dtheta {A u w : ℤ × ℤ} (hu : isUnit u) (hw : isUnit w)
    (hA : A ≠ (0, 0)) (hAu : A + u ≠ (0, 0)) (hAw : A + w ≠ (0, 0)) (hAuw : A + u + w ≠ (0, 0)) :
    dtheta (toC A) (toC (A + u)) + dtheta (toC (A + u)) (toC (A + u + w)) =
    dtheta (toC A) (toC (A + w)) + dtheta (toC (A + w)) (toC (A + u + w)) := by
  by_cases heq : u = w
  · subst heq; rfl
  by_cases hopp : u = -w
  · subst hopp
    have h1 : A + -w + w = A := by ext <;> simp
    rw [h1, dtheta_step_cancel hu hA hAu, dtheta_step_cancel hw hA hAw]
  have hsep : (0 < A.1 ∧ 0 < (A + u).1 ∧ 0 < (A + w).1 ∧ 0 < (A + u + w).1) ∨
      (A.1 < 0 ∧ (A + u).1 < 0 ∧ (A + w).1 < 0 ∧ (A + u + w).1 < 0) ∨
      (0 < A.2 ∧ 0 < (A + u).2 ∧ 0 < (A + w).2 ∧ 0 < (A + u + w).2) ∨
      (A.2 < 0 ∧ (A + u).2 < 0 ∧ (A + w).2 < 0 ∧ (A + u + w).2 < 0) := by
    have hperp : ((u.1 = 1 ∨ u.1 = -1) ∧ u.2 = 0 ∧ w.1 = 0 ∧ (w.2 = 1 ∨ w.2 = -1)) ∨
        (u.1 = 0 ∧ (u.2 = 1 ∨ u.2 = -1) ∧ (w.1 = 1 ∨ w.1 = -1) ∧ w.2 = 0) := by
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> simp_all
    simp only [Prod.fst_add, Prod.snd_add, ne_eq, Prod.ext_iff, not_and] at hA hAu hAw hAuw ⊢
    rcases hperp with ⟨hu1, hu2, hw1, hw2⟩ | ⟨hu1, hu2, hw1, hw2⟩
    · by_cases hx : 0 < A.1 ∧ 0 < A.1 + u.1
      · left; omega
      · by_cases hx' : A.1 < 0 ∧ A.1 + u.1 < 0
        · right; left; omega
        · by_cases hy : 0 < A.2 ∧ 0 < A.2 + w.2
          · right; right; left; omega
          · right; right; right; omega
    · by_cases hx : 0 < A.1 ∧ 0 < A.1 + w.1
      · left; omega
      · by_cases hx' : A.1 < 0 ∧ A.1 + w.1 < 0
        · right; left; omega
        · by_cases hy : 0 < A.2 ∧ 0 < A.2 + u.2
          · right; right; left; omega
          · right; right; right; omega
  have htrans : ∀ c : ℂ, c ≠ 0 →
      0 < (c * toC A).re → 0 < (c * toC (A + u)).re →
      0 < (c * toC (A + w)).re → 0 < (c * toC (A + u + w)).re →
      dtheta (toC A) (toC (A + u)) + dtheta (toC (A + u)) (toC (A + u + w)) =
      dtheta (toC A) (toC (A + w)) + dtheta (toC (A + w)) (toC (A + u + w)) := by
    intro c hc h1 h2 h3 h4
    rw [← dtheta_mul_left hc (toC A) (toC (A + u)),
      ← dtheta_mul_left hc (toC (A + u)) (toC (A + u + w)),
      ← dtheta_mul_left hc (toC A) (toC (A + w)),
      ← dtheta_mul_left hc (toC (A + w)) (toC (A + u + w)),
      dtheta_of_re_pos h1 h2, dtheta_of_re_pos h2 h4,
      dtheta_of_re_pos h1 h3, dtheta_of_re_pos h3 h4]
    ring
  rcases hsep with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact htrans 1 one_ne_zero (by simp; exact_mod_cast h1) (by simp; exact_mod_cast h2)
      (by simp; exact_mod_cast h3) (by simp; exact_mod_cast h4)
  · have hneg : ∀ p : ℤ × ℤ, p.1 < 0 → 0 < ((-1 : ℂ) * toC p).re := fun p hp => by
      simp only [neg_mul, one_mul, Complex.neg_re, toC_re, Left.neg_pos_iff]; exact_mod_cast hp
    exact htrans (-1) (by norm_num) (hneg _ h1) (hneg _ h2) (hneg _ h3) (hneg _ h4)
  · have himp : ∀ p : ℤ × ℤ, 0 < p.2 → 0 < ((-Complex.I) * toC p).re := fun p hp => by
      simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, toC_im, neg_neg]; exact_mod_cast hp
    exact htrans (-Complex.I) (by simp [Complex.I_ne_zero]) (himp _ h1) (himp _ h2) (himp _ h3) (himp _ h4)
  · have himn : ∀ p : ℤ × ℤ, p.2 < 0 → 0 < (Complex.I * toC p).re := fun p hp => by
      simp only [Complex.I_mul_re, toC_im, Left.neg_pos_iff]; exact_mod_cast hp
    exact htrans Complex.I Complex.I_ne_zero (himn _ h1) (himn _ h2) (himn _ h3) (himn _ h4)

private lemma adj_iff_dirVec {u v : ℤ × ℤ} :
    FK.squareLattice.Adj u v ↔ ∃ d : Fin 4, v = u + dirVec d := by
  rw [FK.squareLattice_adj_iff]
  constructor
  · intro h
    rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
    have : (vx = ux + 1 ∧ vy = uy) ∨ (vx = ux ∧ vy = uy + 1) ∨
        (vx = ux - 1 ∧ vy = uy) ∨ (vx = ux ∧ vy = uy - 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by ext <;> simp [dirVec]⟩
    · exact ⟨1, by ext <;> simp [dirVec]⟩
    · exact ⟨2, by ext <;> simp [dirVec, sub_eq_add_neg]⟩
    · exact ⟨3, by ext <;> simp [dirVec, sub_eq_add_neg]⟩
  · rintro ⟨d, rfl⟩; fin_cases d <;> simp [dirVec]

private lemma adj_isUnit {u v : ℤ × ℤ} (h : FK.squareLattice.Adj u v) : isUnit (v - u) := by
  obtain ⟨d, rfl⟩ := adj_iff_dirVec.mp h
  rw [add_sub_cancel_left]
  fin_cases d <;> simp [isUnit, dirVec]

private lemma dirOf_add_dirVec (u : ℤ × ℤ) (d : Fin 4) : dirOf u (u + dirVec d) = d := by
  fin_cases d <;> simp [dirOf, dirVec]

private lemma add_dirVec_dirOf {u v : ℤ × ℤ} (h : FK.squareLattice.Adj u v) :
    u + dirVec (dirOf u v) = v := by
  obtain ⟨d, rfl⟩ := adj_iff_dirVec.mp h; rw [dirOf_add_dirVec]

private lemma sub_eq_dirVec {u v : ℤ × ℤ} (h : FK.squareLattice.Adj u v) :
    v - u = dirVec (dirOf u v) :=
  sub_eq_of_eq_add' (add_dirVec_dirOf h).symm

private lemma dirOf_symm {u v : ℤ × ℤ} (h : FK.squareLattice.Adj u v) :
    dirOf v u = dirOf u v + 2 := by
  obtain ⟨d, rfl⟩ := adj_iff_dirVec.mp h
  rw [dirOf_add_dirVec]; fin_cases d <;> simp [dirOf, dirVec]

private lemma turn_rev {a b : Fin 4} (h : b ≠ a + 2) :
    primalCompassQuarterTurn (b + 2) (a + 2) = -primalCompassQuarterTurn a b := by
  fin_cases a <;> fin_cases b <;> simp_all [primalCompassQuarterTurn]

private lemma diag_step (d₁ d₂ : Fin 4) (h : d₂ ≠ d₁ + 2) :
    dtheta (toC (dirVec d₁)) (toC (dirVec d₁ + dirVec d₂)) +
    dtheta (toC (dirVec d₁ + dirVec d₂)) (toC (dirVec d₂)) =
    (Real.pi / 2) * (primalCompassQuarterTurn d₁ d₂ : ℝ) := by
  have hc : ∀ d : Fin 4, toC (dirVec d) = Complex.I ^ d.val := by
    intro d; fin_cases d <;> simp [dirVec, toC]
  set c : ℂ := Complex.I ^ d₁.val
  have hne : c ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  rw [toC_add, hc d₁, hc d₂]
  have h1 : d₁ = d₂ ∨ d₂ = d₁ + 1 ∨ d₂ = d₁ + 3 := by
    fin_cases d₁ <;> fin_cases d₂ <;> simp_all
  rcases h1 with rfl | rfl | rfl
  · rw [compassQuarterTurn_self, Int.cast_zero, mul_zero]
    have hmul : c + c = c * 2 := by ring
    calc dtheta c (c + c) + dtheta (c + c) c
        = dtheta (c * 1) (c * 2) + dtheta (c * 2) (c * 1) := by rw [mul_one, hmul]
      _ = dtheta 1 2 + dtheta 2 1 := by rw [dtheta_mul_left hne, dtheta_mul_left hne]
      _ = 0 := by
          simp only [dtheta, div_one, one_div]
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_inv,
            Complex.arg_ofReal_of_nonneg (by positivity),
            Complex.arg_ofReal_of_nonneg (by positivity), add_zero]
  · have hturn : primalCompassQuarterTurn d₁ (d₁ + 1) = 1 := by fin_cases d₁ <;> decide
    have hpow : Complex.I ^ (d₁ + 1 : Fin 4).val = c * Complex.I := by
      simp only [c]; fin_cases d₁ <;> simp [pow_succ]
    rw [hturn, Int.cast_one, mul_one, hpow]
    calc dtheta c (c + c * Complex.I) + dtheta (c + c * Complex.I) (c * Complex.I)
        = dtheta (c * 1) (c * (1 + Complex.I)) + dtheta (c * (1 + Complex.I)) (c * Complex.I) := by
            rw [mul_one]; congr 2 <;> ring
      _ = dtheta 1 (1 + Complex.I) + dtheta (1 + Complex.I) Complex.I := by
            rw [dtheta_mul_left hne, dtheta_mul_left hne]
      _ = Real.pi / 2 := dtheta_one_I
  · have hturn : primalCompassQuarterTurn d₁ (d₁ + 3) = -1 := by fin_cases d₁ <;> decide
    have hpow : Complex.I ^ (d₁ + 3 : Fin 4).val = c * (-Complex.I) := by
      simp only [c]; fin_cases d₁ <;> simp [pow_succ]
    rw [hturn, Int.cast_neg, Int.cast_one, mul_neg_one, hpow]
    calc dtheta c (c + c * -Complex.I) + dtheta (c + c * -Complex.I) (c * -Complex.I)
        = dtheta (c * 1) (c * (1 - Complex.I)) + dtheta (c * (1 - Complex.I)) (c * -Complex.I) := by
            rw [mul_one]; congr 2 <;> ring
      _ = dtheta 1 (1 - Complex.I) + dtheta (1 - Complex.I) (-Complex.I) := by
            rw [dtheta_mul_left hne, dtheta_mul_left hne]
      _ = -(Real.pi / 2) := dtheta_one_neg_I

private lemma hopf_canonical (n : ℕ) (hn : 3 ≤ n) (v : ℕ → ℤ × ℤ)
    (hper : ∀ i, v (i + n) = v i)
    (hinj : ∀ i j, i < n → j < n → v i = v j → i = j)
    (hadj : ∀ i, FK.squareLattice.Adj (v i) (v (i + 1)))
    (hmin : ∀ i, i < n → i ≠ 0 → (v 0).2 < (v i).2 ∨ (v 0).2 = (v i).2 ∧ (v 0).1 < (v i).1)
    (hv1 : v 1 = v 0 + (1, 0)) (hvn : v (n - 1) = v 0 + (0, 1)) :
    ∑ i ∈ Finset.range n,
      primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2))) = 4 := by
  let F : ℕ → ℕ → ℂ := fun i j => toC (v j - v i)
  let H : ℕ → ℕ → ℝ := fun i j => dtheta (F i j) (F (i + 1) j)
  let V : ℕ → ℕ → ℝ := fun i j => dtheta (F i j) (F i (j + 1))
  have hv_ne : ∀ i j, i < j → j ≤ n → (i, j) ≠ (0, n) → v j - v i ≠ (0, 0) := by
    intro i j hij hjn hne h0
    have heq : v j = v i := sub_eq_zero.mp h0
    rcases lt_or_eq_of_le hjn with hlt | hjeq
    · exact absurd (hinj j i hlt (by omega) heq) (by omega)
    · have h0' : v n = v 0 := by simpa using hper 0
      rw [hjeq, h0'] at heq
      exact hne (Prod.ext (hinj 0 i (by omega) (by omega) heq).symm hjeq)
  have hsq : ∀ i j, i + 1 < j → j < n → (i, j + 1) ≠ (0, n) →
      H i j + V (i + 1) j = V i j + H i (j + 1) := by
    intro i j hij hjn hne
    have hu : isUnit (v (j + 1) - v j) := adj_isUnit (hadj j)
    have hw : isUnit (v i - v (i + 1)) := adj_isUnit (hadj i).symm
    have h1 : (v j - v i) + (v (j + 1) - v j) = v (j + 1) - v i := by abel
    have h2 : (v j - v i) + (v i - v (i + 1)) = v j - v (i + 1) := by abel
    have h3 : (v j - v i) + (v (j + 1) - v j) + (v i - v (i + 1)) = v (j + 1) - v (i + 1) := by abel
    have hs := square_dtheta hu hw
      (hv_ne i j (by omega) (by omega) (by intro h; simp at h; omega))
      (by rw [h1]; exact hv_ne i (j + 1) (by omega) (by omega) hne)
      (by rw [h2]; exact hv_ne (i + 1) j (by omega) (by omega) (by intro h; simp at h))
      (by rw [h3]; exact hv_ne (i + 1) (j + 1) (by omega) (by omega) (by intro h; simp at h))
    rw [h3, h1, h2] at hs
    exact hs.symm
  have hrow : ∀ a b j, a ≤ b → b < j → j < n → (a = 0 → j + 1 < n) →
      (∑ i ∈ Finset.Ico a b, H i j) + V b j = V a j + ∑ i ∈ Finset.Ico a b, H i (j + 1) := by
    intro a b j hab hbj hjn ha0
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak]
      have hsqk := hsq k j (by omega) hjn (by intro h; simp at h; omega)
      linarith [ih (by omega)]
  have hdiag_ind : ∀ m, 1 ≤ m → m ≤ n - 1 →
      ∑ i ∈ Finset.range (m - 1), (V i (i + 1) + H i (i + 2)) =
      (∑ j ∈ Finset.Ico 1 m, V 0 j) + ∑ i ∈ Finset.range (m - 1), H i m := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = k := by omega
      rw [hk1, Finset.sum_Ico_succ_top hk, show k = (k - 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have hrk := hrow 0 (k - 1) k (Nat.zero_le _) (by omega) (by omega) (fun _ => by omega)
      simp only [Nat.Ico_zero_eq_range] at hrk
      rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
      linarith
  have hfull : ∑ i ∈ Finset.range (n - 1), (V i (i + 1) + H i (i + 2)) =
      (∑ j ∈ Finset.Ico 1 (n - 1), V 0 j) + H 0 (n - 1) + V 1 (n - 1) +
      ∑ i ∈ Finset.Ico 1 (n - 1), H i n := by
    rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ,
      show n - 2 = (n - 1) - 1 by omega, hdiag_ind (n - 1) (by omega) le_rfl]
    have hsplit : ∑ i ∈ Finset.range (n - 2), H i (n - 1) =
        H 0 (n - 1) + ∑ i ∈ Finset.Ico 1 (n - 2), H i (n - 1) := by
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ 1) (by omega : 1 ≤ n - 2)]
      simp
    have hlast_row := hrow 1 (n - 2) (n - 1) (by omega) (by omega) (by omega) (by omega)
    rw [show n - 1 + 1 = n by omega] at hlast_row
    have htop : ∑ i ∈ Finset.Ico 1 (n - 2 + 1), H i n =
        (∑ i ∈ Finset.Ico 1 (n - 2), H i n) + H (n - 2) n :=
      Finset.sum_Ico_succ_top (by omega) _
    rw [show n - 1 - 1 = n - 2 by omega] at *
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at *
    linarith
  have huhp : ∀ k, 1 ≤ k → k ≤ n - 1 → 0 < (F 0 k).im ∨ (F 0 k).im = 0 ∧ 0 < (F 0 k).re := by
    intro k hk1 hkn
    simp only [F, toC_im, toC_re, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    rcases hmin k (by omega) (by omega) with h | ⟨h1, h2⟩
    · left; have : ((v 0).2 : ℝ) < ((v k).2 : ℝ) := by exact_mod_cast h
      linarith
    · right; refine ⟨by rw [h1]; ring, ?_⟩
      have : ((v 0).1 : ℝ) < ((v k).1 : ℝ) := by exact_mod_cast h2
      linarith
  have hF01 : F 0 1 = 1 := by simp [F, hv1, toC]
  have hF0n1 : F 0 (n - 1) = Complex.I := by simp [F, hvn, toC]
  have hleft : ∑ j ∈ Finset.Ico 1 (n - 1), V 0 j = Real.pi / 2 := by
    have hterm : ∀ j ∈ Finset.Ico 1 (n - 1), V 0 j = (F 0 (j + 1)).arg - (F 0 j).arg := by
      intro j hj; simp only [Finset.mem_Ico] at hj
      exact dtheta_of_uhp (huhp j hj.1 (by omega)) (huhp (j + 1) (by omega) (by omega))
    rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_sub (fun j => (F 0 j).arg) (by omega : 1 ≤ n - 1),
      hF0n1, hF01, Complex.arg_I, Complex.arg_one, sub_zero]
  have htop : ∑ i ∈ Finset.Ico 1 (n - 1), H i n = Real.pi / 2 := by
    have hFn : ∀ i, F i n = -F 0 i := by
      intro i
      have h0n : v n = v 0 := by simpa using hper 0
      simp only [F, h0n, toC_sub]; ring
    have hterm : ∀ i ∈ Finset.Ico 1 (n - 1), H i n = (F 0 (i + 1)).arg - (F 0 i).arg := by
      intro i hi; simp only [Finset.mem_Ico] at hi
      change dtheta (F i n) (F (i + 1) n) = _
      rw [hFn i, hFn (i + 1), show -F 0 i = (-1 : ℂ) * F 0 i by ring,
        show -F 0 (i + 1) = (-1 : ℂ) * F 0 (i + 1) by ring,
        dtheta_mul_left (by norm_num : (-1 : ℂ) ≠ 0)]
      exact dtheta_of_uhp (huhp i hi.1 (by omega)) (huhp (i + 1) (by omega) (by omega))
    rw [Finset.sum_congr rfl hterm, Finset.sum_Ico_sub (fun i => (F 0 i).arg) (by omega : 1 ≤ n - 1),
      hF0n1, hF01, Complex.arg_I, Complex.arg_one, sub_zero]
  have hcorner : H 0 (n - 1) + V 1 (n - 1) = Real.pi / 2 := by
    have h0n : v n = v 0 := by simpa using hper 0
    have hF1n1 : F 1 (n - 1) = Complex.I * (1 + Complex.I) := by
      simp only [F, hv1, hvn, toC, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      apply Complex.ext <;> simp
    have hF1n : F 1 n = Complex.I * Complex.I := by
      simp only [F, h0n, hv1, toC, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      apply Complex.ext <;> simp
    have hV1 : V 1 (n - 1) = dtheta (F 1 (n - 1)) (F 1 n) := by
      simp only [V, show n - 1 + 1 = n by omega]
    rw [hV1]
    change dtheta (F 0 (n - 1)) (F 1 (n - 1)) + dtheta (F 1 (n - 1)) (F 1 n) = Real.pi / 2
    rw [hF0n1, hF1n1, hF1n]
    calc dtheta Complex.I (Complex.I * (1 + Complex.I)) +
          dtheta (Complex.I * (1 + Complex.I)) (Complex.I * Complex.I)
        = dtheta (Complex.I * 1) (Complex.I * (1 + Complex.I)) +
          dtheta (Complex.I * (1 + Complex.I)) (Complex.I * Complex.I) := by rw [mul_one]
      _ = dtheta 1 (1 + Complex.I) + dtheta (1 + Complex.I) Complex.I := by
          rw [dtheta_mul_left Complex.I_ne_zero, dtheta_mul_left Complex.I_ne_zero]
      _ = Real.pi / 2 := dtheta_one_I
  have hdiag_val : ∀ i ∈ Finset.range (n - 1),
      V i (i + 1) + H i (i + 2) =
      (Real.pi / 2) * (primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2))) : ℝ) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    have he1 : v (i + 1) - v i = dirVec (dirOf (v i) (v (i + 1))) := sub_eq_dirVec (hadj i)
    have he2 : v (i + 2) - v (i + 1) = dirVec (dirOf (v (i + 1)) (v (i + 2))) := sub_eq_dirVec (hadj (i + 1))
    have he12 : v (i + 2) - v i = dirVec (dirOf (v i) (v (i + 1))) + dirVec (dirOf (v (i + 1)) (v (i + 2))) := by
      rw [← he1, ← he2]; abel
    have hnouturn : dirOf (v (i + 1)) (v (i + 2)) ≠ dirOf (v i) (v (i + 1)) + 2 := by
      intro h
      have h0 : v (i + 2) - v i = (0, 0) := by
        rw [he12, h]; generalize dirOf (v i) (v (i + 1)) = d; fin_cases d <;> simp [dirVec]
      exact hv_ne i (i + 2) (by omega) (by omega) (by intro h'; simp at h'; omega) h0
    change dtheta (toC (v (i + 1) - v i)) (toC (v (i + 2) - v i)) +
      dtheta (toC (v (i + 2) - v i)) (toC (v (i + 2) - v (i + 1))) = _
    rw [he1, he2, he12]
    exact diag_step _ _ hnouturn
  have hsum_real : (Real.pi / 2) *
      ((∑ i ∈ Finset.range (n - 1),
        primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2))) : ℤ) : ℝ) =
      3 * (Real.pi / 2) := by
    rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_congr rfl hdiag_val, hfull, hleft, htop]
    linarith
  have hsum_int : ∑ i ∈ Finset.range (n - 1),
      primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2))) = 3 := by
    have : ((∑ i ∈ Finset.range (n - 1),
        primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2))) : ℤ) : ℝ) = 3 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hlast : primalCompassQuarterTurn (dirOf (v (n - 1)) (v n)) (dirOf (v n) (v (n + 1))) = 1 := by
    have h0n : v n = v 0 := by simpa using hper 0
    have h1n : v (n + 1) = v 1 := by simpa [add_comm] using hper 1
    rw [h0n, h1n, hvn, hv1]
    simp [dirOf, primalCompassQuarterTurn]
  rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ, hsum_int,
    show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega, hlast]
  norm_num

private lemma mod_succ_of_lt {i n : ℕ} (hi : i % n < n - 1) : (i + 1) % n = i % n + 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]

private lemma mod_succ_of_eq {i n : ℕ} (hn : 0 < n) (hi : i % n = n - 1) : (i + 1) % n = 0 := by
  rcases eq_or_ne n 1 with rfl | h1
  · exact Nat.mod_one _
  · rw [Nat.add_mod, hi, Nat.mod_eq_of_lt (by omega : 1 < n), show n - 1 + 1 = n by omega, Nat.mod_self]

private lemma mod_add_inj {i j k n : ℕ} (hi : i < n) (hj : j < n)
    (h : (i + k) % n = (j + k) % n) : i = j := by
  have hme : i ≡ j [MOD n] := Nat.ModEq.add_right_cancel' k h
  rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hme
  exact hme

private lemma sum_range_shift (n k : ℕ) (hn : 0 < n) (f : ℕ → ℤ) (hf : ∀ i, f (i + n) = f i) :
    ∑ i ∈ Finset.range n, f (i + k) = ∑ i ∈ Finset.range n, f i := by
  have hmod : ∀ i, f (i % n) = f i := by
    intro i
    have h : ∀ q r, f (r + q * n) = f r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [show r + (q + 1) * n = (r + q * n) + n by ring, hf, ih]
    conv_rhs => rw [← Nat.mod_add_div i n, mul_comm]
    exact (h (i / n) (i % n)).symm
  refine Finset.sum_nbij (fun i => (i + k) % n) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    exact mod_add_inj hi hj heq
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    refine ⟨(j + (n - k % n)) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    have hkn : k % n < n := Nat.mod_lt _ hn
    calc ((j + (n - k % n)) % n + k) % n
        = ((j + (n - k % n)) % n + k % n) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (j + (n - k % n) + k % n) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (j + n) % n := by congr 1; omega
      _ = j := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · intro i _; exact (hmod (i + k)).symm

private lemma periodic_turnSum_eq (n : ℕ) (hn : 3 ≤ n) (v : ℕ → ℤ × ℤ)
    (hper : ∀ i, v (i + n) = v i)
    (hinj : ∀ i j, i < n → j < n → v i = v j → i = j)
    (hadj : ∀ i, FK.squareLattice.Adj (v i) (v (i + 1))) :
    let S := ∑ i ∈ Finset.range n,
      primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2)))
    S = 4 ∨ S = -4 := by
  intro S
  have hper_mod : ∀ i, v (i % n) = v i := by
    intro i
    have h : ∀ q r, v (r + q * n) = v r := by
      intro q r; induction q with
      | zero => simp
      | succ q ih => rw [show r + (q + 1) * n = (r + q * n) + n by ring, hper, ih]
    conv_rhs => rw [← Nat.mod_add_div i n, mul_comm]
    exact (h (i / n) (i % n)).symm
  let ltLex : ℤ × ℤ → ℤ × ℤ → Prop := fun a b => a.2 < b.2 ∨ a.2 = b.2 ∧ a.1 < b.1
  have hmin_ex : ∃ k < n, ∀ i < n, i ≠ k → ltLex (v k) (v i) := by
    have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨k0, hk0, hminy⟩ := Finset.exists_min_image (Finset.range n) (fun i => (v i).2) hne
    let A := (Finset.range n).filter (fun i => (v i).2 = (v k0).2)
    have hAne : A.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨hk0, rfl⟩⟩
    obtain ⟨k, hk, hminx⟩ := Finset.exists_min_image A (fun i => (v i).1) hAne
    simp only [A, Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨k, hk.1, fun i hi hik => ?_⟩
    have hy : (v k).2 ≤ (v i).2 := by rw [hk.2]; exact hminy i (Finset.mem_range.mpr hi)
    rcases lt_or_eq_of_le hy with hlt | heq
    · exact Or.inl hlt
    · right; refine ⟨heq, lt_of_le_of_ne ?_ ?_⟩
      · exact hminx i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, heq.symm.trans hk.2⟩)
      · intro hx; exact hik (hinj i k hi hk.1 (Prod.ext hx.symm heq.symm))
  obtain ⟨k, hk, hkmin⟩ := hmin_ex
  let w : ℕ → ℤ × ℤ := fun i => v (i + k)
  have hw_per : ∀ i, w (i + n) = w i := fun i => by
    simp only [w, show i + n + k = (i + k) + n by omega, hper]
  have hw_inj : ∀ i j, i < n → j < n → w i = w j → i = j := by
    intro i j hi hj heq
    have := hinj ((i + k) % n) ((j + k) % n) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (by rw [hper_mod, hper_mod]; exact heq)
    exact mod_add_inj hi hj this
  have hw_adj : ∀ i, FK.squareLattice.Adj (w i) (w (i + 1)) := fun i => by
    simp only [w, show i + 1 + k = (i + k) + 1 by omega]; exact hadj (i + k)
  have hw_min : ∀ i, i < n → i ≠ 0 → ltLex (w 0) (w i) := by
    intro i hi hi0
    have hmod : (i + k) % n ≠ k := fun h => by
      have : (i + k) % n = (0 + k) % n := by rw [h, zero_add, Nat.mod_eq_of_lt hk]
      exact hi0 (mod_add_inj hi (by omega) this)
    simpa [w, hper_mod] using hkmin ((i + k) % n) (Nat.mod_lt _ (by omega)) hmod
  have hS_eq : S = ∑ i ∈ Finset.range n,
      primalCompassQuarterTurn (dirOf (w i) (w (i + 1))) (dirOf (w (i + 1)) (w (i + 2))) := by
    let f : ℕ → ℤ := fun i =>
      primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2)))
    have hf : ∀ i, f (i + n) = f i := fun i => by
      simp only [f, show i + n + 1 = (i + 1) + n by omega,
        show i + n + 2 = (i + 2) + n by omega, hper]
    have hsw := (sum_range_shift n k (by omega) f hf).symm
    refine hsw.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [f, w, show i + 1 + k = i + k + 1 by omega, show i + 2 + k = i + k + 2 by omega]
  have hnbr : ∀ j, j < n → j ≠ 0 → FK.squareLattice.Adj (w 0) (w j) →
      w j = w 0 + (1, 0) ∨ w j = w 0 + (0, 1) := by
    intro j hj hj0 ha
    obtain ⟨d, hd⟩ := adj_iff_dirVec.mp ha
    have hlex := hw_min j hj hj0
    rw [hd] at hlex ⊢
    fin_cases d <;> simp [dirVec, ltLex] at hlex ⊢
  have h1 := hnbr 1 (by omega) (by omega) (hw_adj 0)
  have hn1 : FK.squareLattice.Adj (w 0) (w (n - 1)) := by
    have := (hw_adj (n - 1)).symm
    rw [show n - 1 + 1 = n by omega, show w n = w 0 by simpa using hw_per 0] at this
    exact this
  have h2 := hnbr (n - 1) (by omega) (by omega) hn1
  have h12 : w 1 ≠ w (n - 1) := fun h => absurd (hw_inj 1 (n - 1) (by omega) (by omega) h) (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) h12
  · left; rw [hS_eq]; exact hopf_canonical n hn w hw_per hw_inj hw_adj hw_min h1 h2
  · right
    let u : ℕ → ℤ × ℤ := fun i => w (n - i % n)
    have hu_mod : ∀ i, w (i % n) = w i := by
      intro i
      have h : ∀ q r, w (r + q * n) = w r := by
        intro q r; induction q with
        | zero => simp
        | succ q ih => rw [show r + (q + 1) * n = (r + q * n) + n by ring, hw_per, ih]
      conv_rhs => rw [← Nat.mod_add_div i n, mul_comm]
      exact (h (i / n) (i % n)).symm
    have hu_per : ∀ i, u (i + n) = u i := fun i => by simp [u]
    have hu_0 : u 0 = w 0 := by simpa [u] using hw_per 0
    have hu_val : ∀ i, i < n → i ≠ 0 → u i = w (n - i) := fun i hi hi0 => by
      simp [u, Nat.mod_eq_of_lt hi]
    have hu_inj : ∀ i j, i < n → j < n → u i = u j → i = j := by
      intro i j hi hj heq
      by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
      · omega
      · rw [hi0, hu_0, hu_val j hj hj0] at heq
        exact absurd (hw_inj 0 (n - j) (by omega) (by omega) heq) (by omega)
      · rw [hj0, hu_0, hu_val i hi hi0] at heq
        exact absurd (hw_inj (n - i) 0 (by omega) (by omega) heq) (by omega)
      · rw [hu_val i hi hi0, hu_val j hj hj0] at heq
        have := hw_inj (n - i) (n - j) (by omega) (by omega) heq; omega
    have hu_adj : ∀ i, FK.squareLattice.Adj (u i) (u (i + 1)) := by
      intro i
      have hlt : i % n < n := Nat.mod_lt _ (by omega)
      by_cases hlast : i % n = n - 1
      · have h1' : (i + 1) % n = 0 := mod_succ_of_eq (by omega) hlast
        simp only [u, hlast, h1', Nat.sub_zero, show n - (n - 1) = 1 by omega]
        rw [show w n = w 0 by simpa using hw_per 0]
        exact (hw_adj 0).symm
      · have h1' : (i + 1) % n = i % n + 1 := mod_succ_of_lt (by omega)
        simp only [u, h1']
        have := (hw_adj (n - (i % n + 1))).symm
        rwa [show n - (i % n + 1) + 1 = n - i % n by omega] at this
    have hu_min : ∀ i, i < n → i ≠ 0 → ltLex (u 0) (u i) := fun i hi hi0 => by
      rw [hu_0, hu_val i hi hi0]; exact hw_min (n - i) (by omega) (by omega)
    have hu1 : u 1 = u 0 + (1, 0) := by rw [hu_0, hu_val 1 (by omega) (by omega)]; exact h2
    have hun : u (n - 1) = u 0 + (0, 1) := by
      rw [hu_0, hu_val (n - 1) (by omega) (by omega), show n - (n - 1) = 1 by omega]; exact h1
    have hu_sum := hopf_canonical n hn u hu_per hu_inj hu_adj hu_min hu1 hun
    let gu : ℕ → ℤ := fun i =>
      primalCompassQuarterTurn (dirOf (u i) (u (i + 1))) (dirOf (u (i + 1)) (u (i + 2)))
    let gw : ℕ → ℤ := fun i =>
      primalCompassQuarterTurn (dirOf (w i) (w (i + 1))) (dirOf (w (i + 1)) (w (i + 2)))
    have hgu_per : ∀ i, gu (i + n) = gu i := fun i => by
      simp only [gu, show i + n + 1 = (i + 1) + n by omega,
        show i + n + 2 = (i + 2) + n by omega, hu_per]
    have hneg : ∑ i ∈ Finset.range n, gu i = -S := by
      rw [hS_eq, ← sum_range_shift n (n - 1) (by omega) gu hgu_per,
        ← Finset.sum_range_reflect gw n, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have h0 : u (i + (n - 1)) = w (n - 1 - i + 2) := by
        have hmod : (i + (n - 1)) % n = if i = 0 then n - 1 else i - 1 := by
          rcases eq_or_ne i 0 with rfl | h0
          · simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h0),
              show i + (n - 1) = (i - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        simp only [u, hmod]
        rcases eq_or_ne i 0 with rfl | h0
        · rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), show n - (n - 1) = 1 by omega,
            show n - 1 - 0 + 2 = 1 + n by omega, hw_per]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]; congr 1; omega
      have h1' : u (i + (n - 1) + 1) = w (n - 1 - i + 1) := by
        rw [show i + (n - 1) + 1 = i + n by omega, hu_per]
        simp only [u, Nat.mod_eq_of_lt hi]
        congr 1; omega
      have h2' : u (i + (n - 1) + 2) = w (n - 1 - i) := by
        rw [show i + (n - 1) + 2 = (i + 1) + n by omega, hu_per]
        rcases eq_or_ne i (n - 1) with rfl | hlast
        · simp only [u, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self, Nat.sub_zero, Nat.sub_self]
          simpa using hw_per 0
        · simp only [u, Nat.mod_eq_of_lt (by omega : i + 1 < n)]; congr 1; omega
      have hnou : dirOf (w (n - 1 - i + 1)) (w (n - 1 - i + 2)) ≠
          dirOf (w (n - 1 - i)) (w (n - 1 - i + 1)) + 2 := by
        intro h
        have hv : w (n - 1 - i + 2) = w (n - 1 - i) := by
          have ha1 := sub_eq_dirVec (hw_adj (n - 1 - i))
          have ha2 := sub_eq_dirVec (hw_adj (n - 1 - i + 1))
          have hsum : w (n - 1 - i + 2) - w (n - 1 - i) =
              dirVec (dirOf (w (n - 1 - i)) (w (n - 1 - i + 1))) +
              dirVec (dirOf (w (n - 1 - i + 1)) (w (n - 1 - i + 2))) := by rw [← ha1, ← ha2]; abel
          rw [h] at hsum
          have hz : dirVec (dirOf (w (n - 1 - i)) (w (n - 1 - i + 1))) +
              dirVec (dirOf (w (n - 1 - i)) (w (n - 1 - i + 1)) + 2) = (0, 0) := by
            generalize dirOf (w (n - 1 - i)) (w (n - 1 - i + 1)) = d; fin_cases d <;> simp [dirVec]
          rw [hz] at hsum; exact sub_eq_zero.mp hsum
        have heq := hw_inj ((n - 1 - i + 2) % n) ((n - 1 - i) % n)
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by rw [hu_mod, hu_mod]; exact hv)
        have h2mod : ((n - 1 - i) + 2) % n = ((n - 1 - i) + 0) % n := by simpa using heq
        have := mod_add_inj (by omega : 2 < n) (by omega : 0 < n) (by simpa [add_comm] using h2mod)
        omega
      simp only [gu, gw, h0, h1', h2']
      rw [dirOf_symm (hw_adj (n - 1 - i + 1)), dirOf_symm (hw_adj (n - 1 - i)), turn_rev hnou]
    linarith
  · exact absurd (h1.trans h2.symm) h12

private lemma walk_dirs_eq {u v : ℤ × ℤ} (p : FK.squareLattice.Walk u v) :
    squareWalkCompassDirections p =
      (List.range p.length).map (fun i => dirOf (p.getVert i) (p.getVert (i + 1))) := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    simp only [squareWalkCompassDirections, Walk.darts_cons, List.map_cons, Walk.length_cons,
      List.range_succ_eq_map, List.map_map, Function.comp_def] at ih ⊢
    exact congrArg₂ List.cons (by simp [squareDartCompass, dirOf]) (by simpa [Walk.getVert_cons_succ] using ih)

theorem squareWalkCyclicTurn_eq_four_or_neg_four {u : ℤ × ℤ}
    (p : FK.squareLattice.Walk u u) (hp : p.IsCycle) :
    squareWalkCyclicTurn p = 4 ∨ squareWalkCyclicTurn p = -4 := by
  let n := p.length
  have hn : 3 ≤ n := hp.three_le_length
  let v : ℕ → ℤ × ℤ := fun i => p.getVert (i % n)
  have hper : ∀ i, v (i + n) = v i := fun i => by simp [v]
  have hinj : ∀ i j, i < n → j < n → v i = v j → i = j := by
    intro i j hi hj heq
    simp only [v, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hlen : p.support.tail.length = n := by simp [n]
    have hget : ∀ k (hk : k < n), p.getVert k =
        if h0 : k = 0 then u else p.support.tail[k - 1]'(by rw [hlen]; omega) := by
      intro k hk
      cases k with
      | zero => simp
      | succ k =>
        rw [Walk.getVert_eq_support_getElem p (by omega)]
        simp [List.getElem_tail]
    have hlast : p.support.tail[n - 1]'(by rw [hlen]; omega) = u := by
      have h1 : p.support[p.length]'(by simp) = u := by
        rw [← Walk.getVert_eq_support_getElem p le_rfl, Walk.getVert_length]
      have h2 : p.support.tail[n - 1]'(by rw [hlen]; omega) = p.support[n - 1 + 1]'(by simp [n]; omega) :=
        List.getElem_tail (l := p.support) (i := n - 1) (h := by rw [hlen]; omega)
      rw [h2]; convert h1 using 2; omega
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · rw [hi0, hget 0 (by omega), hget j hj, dite_eq_left_iff.mpr (fun h => absurd rfl h),
        dite_eq_right_iff.mpr (fun h => absurd h hj0)] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp (hlast.trans heq); omega
    · rw [hj0, hget 0 (by omega), hget i hi, dite_eq_left_iff.mpr (fun h => absurd rfl h),
        dite_eq_right_iff.mpr (fun h => absurd h hi0)] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp (heq.trans hlast.symm); omega
    · rw [hget i hi, hget j hj, dite_eq_right_iff.mpr (fun h => absurd h hi0),
        dite_eq_right_iff.mpr (fun h => absurd h hj0)] at heq
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
  have hadj : ∀ i, FK.squareLattice.Adj (v i) (v (i + 1)) := by
    intro i
    have hlt : i % n < n := Nat.mod_lt _ (by omega)
    by_cases hlast : i % n = n - 1
    · have h1 : (i + 1) % n = 0 := mod_succ_of_eq (by omega) hlast
      simp only [v, hlast, h1, Walk.getVert_zero]
      have h2 := p.adj_getVert_succ (i := n - 1) (by omega)
      rwa [show n - 1 + 1 = p.length by omega, Walk.getVert_length] at h2
    · have h1 : (i + 1) % n = i % n + 1 := mod_succ_of_lt (by omega)
      simp only [v, h1]
      exact p.adj_getVert_succ hlt
  have hdirs : squareWalkCompassDirections p =
      (List.range n).map (fun i => dirOf (v i) (v (i + 1))) := by
    rw [walk_dirs_eq]
    refine List.map_congr_left fun i hi => ?_
    simp only [List.mem_range] at hi
    have hlt : i < n := hi
    simp only [v, Nat.mod_eq_of_lt hlt]
    by_cases hlast : i = n - 1
    · subst hlast
      rw [show n - 1 + 1 = n by omega, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hturn : squareWalkCyclicTurn p = ∑ i ∈ Finset.range n,
      primalCompassQuarterTurn (dirOf (v i) (v (i + 1))) (dirOf (v (i + 1)) (v (i + 2))) := by
    let g : ℕ → Fin 4 := fun i => dirOf (v i) (v (i + 1))
    have hg : g n = g 0 := by
      have h0n : v n = v 0 := by simpa using hper 0
      simp only [g, h0n, show n + 1 = 1 + n by omega, hper, zero_add]
    have hrot : ((List.range n).map g).rotate 1 = (List.range n).map (fun i => g (i + 1)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hk]
      conv_lhs => rw [List.range_succ_eq_map, List.map_cons, List.rotate_cons_succ, List.rotate_zero]
      rw [List.range_succ, List.map_append, List.map_singleton]
      simp only [List.map_map, Function.comp_def]
      rw [show k + 1 = n from hk.symm, hg]
    unfold squareWalkCyclicTurn
    rw [hdirs, hrot, List.zipWith_map]
    simp only [List.zipWith_self]
    have hsum : ∀ (f : ℕ → ℤ) (m : ℕ), ((List.range m).map f).sum = ∑ k ∈ Finset.range m, f k := by
      intro f m; induction m with
      | zero => simp
      | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]
    exact hsum (fun i => primalCompassQuarterTurn (g i) (g (i + 1))) n
  rw [hturn]
  exact periodic_turnSum_eq n hn v hper hinj hadj

end HopfUmlaufsatz

end PottsDiscontinuity.TorusTopology
