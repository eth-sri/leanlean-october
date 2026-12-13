module

public import Erdos821.P3Clean.CutoffNorm

/-! Density factors for the tilted active labels and their fresh integrations. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def activeDensity (F : FixedData) (n : ℕ) {M : ℕ} (a : P.BigLabels M) : ℝ :=
  bigProductMass (fun _ p => (baselinePrime F n p.val)⁻¹) a

def freshDensity (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a : P.BigLabels <| J + F.ell) : ℝ :=
  bigFreshMass ν (fun _ p => (baselinePrime F n p.val)⁻¹) a

theorem tiltedIdealMass_density (F : FixedData) (n : ℕ) {M : ℕ} (a : P.BigLabels M) :
    tiltedIdealMass F n a = P.idealMass a * activeDensity F n a := by
  unfold tiltedIdealMass PrimeGroups.idealMass activeDensity bigProductMass
  simp only [tiltedMu_eq_mu_mul, Finset.prod_mul_distrib]

theorem tiltedFreshMass_density (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a : P.BigLabels <| J + F.ell) :
    tiltedFreshMass F n ν a = ν.freshMass a * freshDensity F n ν a := by
  unfold tiltedFreshMass Pattern.freshMass freshDensity bigFreshMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : ν.shared g.val i
  · simp only [ite_eq_left hi, one_mul]
  · simp only [ite_eq_right hi, tiltedMu_eq_mu_mul]

theorem activeDensity_pos (F : FixedData) (n : ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < activeDensity F n a := by
  unfold activeDensity bigProductMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  bound

theorem freshDensity_pos (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (a : P.BigLabels <| J + F.ell) : 0 < freshDensity F n ν a := by
  unfold freshDensity bigFreshMass
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact zero_lt_one
  · bound

theorem density_reversal (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a b : P.BigLabels <| J + F.ell) (h : ν.matchesBig a b) :
    activeDensity F n a * freshDensity F n ν b =
      activeDensity F n b * freshDensity F n ν a :=
  bigFreshMass_reversal ν (fun _ p => (baselinePrime F n p.val)⁻¹) a b h

theorem bigProductMass_actBig {M : ℕ}
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (p : P.BigPermutations M) (a : P.BigLabels M) :
    bigProductMass mu (P.actBig p a) = bigProductMass mu a := by
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (p g) fun i => mu g <| a g i

theorem activeDensity_actBig (F : FixedData) (n : ℕ) {M : ℕ}
    (p : P.BigPermutations M) (a : P.BigLabels M) :
    activeDensity F n (P.actBig p a) = activeDensity F n a :=
  bigProductMass_actBig _ p a

theorem tiltedIdealMass_actBig (F : FixedData) (n : ℕ) {M : ℕ}
    (p : P.BigPermutations M) (a : P.BigLabels M) :
    tiltedIdealMass F n (P.actBig p a) = tiltedIdealMass F n a :=
  bigProductMass_actBig (fun g q => tiltedMu F P n g.val q) p a

end

/-! Shared density factors cancel under the square-root identification. -/

section
open Erdos821.Blueprint.Graph

theorem sqrt_density_balance (A B P Q : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hP : 0 < P) (hQ : 0 < Q) (h : A * Q = B * P) :
    Real.sqrt A / Real.sqrt B * Q = Real.sqrt P * Real.sqrt Q := by
  have hx : 0 ≤ Real.sqrt A / Real.sqrt B * Q :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _) hQ.le
  apply sq_eq_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _) |>.mp
  grind

theorem normalizedFreshDensityFactor (F : FixedData) (P : PrimeGroups) (n : ℕ)
    {J m : ℕ} (ν : Pattern P J F.ell m) (a b : P.BigLabels <| J + F.ell)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (h : ν.matchesBig a b) :
    Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) * tiltedFreshMass F n ν b =
      ν.freshMass b * (Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b)) := by
  rw [tiltedFreshMass_density]
  have he := sqrt_density_balance
    (activeDensity F n a) (activeDensity F n b) (freshDensity F n ν a) (freshDensity F n ν b)
    (activeDensity_pos F n hb a) (activeDensity_pos F n hb b)
    (freshDensity_pos F n ν hb a) (freshDensity_pos F n ν hb b)
    <| density_reversal F n ν a b h
  grind

end

/-! Uniform bounds for the fresh density factors. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem bigFreshMass_bounds {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (mu : (g : P.BigGroup) → P.Prime g.val → ℝ) (eps : ℝ) (he : 0 ≤ eps)
    (hmu : ∀ g p, 1 ≤ mu g p ∧ mu g p ≤ 1 + eps) (a : P.BigLabels <| J + ell) :
    1 ≤ bigFreshMass ν mu a ∧
      bigFreshMass ν mu a ≤ (1 + eps) ^ ((J + ell) * Fintype.card P.BigGroup) := by
  have hlo (g : P.BigGroup) (i : Fin <| J + ell) :
      1 ≤ (if ν.shared g.val i then (1 : ℝ) else mu g <| a g i) := by
    split_ifs
    · exact le_rfl
    · exact hmu g _ |>.1
  have hhi (g : P.BigGroup) (i : Fin <| J + ell) :
      (if ν.shared g.val i then (1 : ℝ) else mu g <| a g i) ≤ 1 + eps := by
    split_ifs
    · linarith
    · exact hmu g _ |>.2
  have hlg (g : P.BigGroup) : 1 ≤
      ∏ i : Fin (J + ell), if ν.shared g.val i then (1 : ℝ) else mu g <| a g i := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin <| J + ell => (1 : ℝ))
        (fun _ _ => zero_le_one) fun i _ => hlo g i)
  refine ⟨?_, ?_⟩
  · simpa only [Finset.prod_const_one, bigFreshMass] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : P.BigGroup => (1 : ℝ))
        (fun _ _ => zero_le_one) fun g _ => hlg g)
  have hg (g : P.BigGroup) :
      (∏ i : Fin (J + ell), if ν.shared g.val i then (1 : ℝ) else mu g <| a g i) ≤
        (1 + eps) ^ (J + ell) := le_of_le_of_eq (Finset.prod_le_prod₀
        (fun i _ => zero_le_one.trans <| hlo g i) fun i _ => hhi g i) <| by simp
  exact le_of_le_of_eq (Finset.prod_le_prod₀
      (fun g _ => Finset.prod_nonneg fun i _ => zero_le_one.trans <| hlo g i) fun g _ => hg g) <| by simp only [Finset.prod_const, Finset.card_univ, ← pow_mul]

variable (F : FixedData) (P : PrimeGroups) (n : ℕ) {J m : ℕ} (ν : Pattern P J F.ell m) (eps : ℝ)
  (he : 0 ≤ eps)
  (hmu : ∀ g : P.BigGroup, ∀ p : P.Prime g.val,
    1 ≤ (baselinePrime F n p.val)⁻¹ ∧ (baselinePrime F n p.val)⁻¹ ≤ 1 + eps)
include he hmu

theorem freshDensity_bounds (a : P.BigLabels <| J + F.ell) :
    1 ≤ freshDensity F n ν a ∧
      freshDensity F n ν a ≤ (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) :=
  bigFreshMass_bounds ν (fun _ p => (baselinePrime F n p.val)⁻¹) eps he hmu a

theorem freshSqrtFactor_bounds (a b : P.BigLabels <| J + F.ell) :
    1 ≤ Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ∧
      Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ≤
        (1 + eps) ^ ((J + F.ell) * Fintype.card P.BigGroup) := by
  obtain ⟨ha0, ha1⟩ := freshDensity_bounds F P n ν eps he hmu a
  obtain ⟨hb0, hb1⟩ := freshDensity_bounds F P n ν eps he hmu b
  have hsa : 1 ≤ Real.sqrt (freshDensity F n ν a) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha0
  have hsb : 1 ≤ Real.sqrt (freshDensity F n ν b) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hb0
  refine ⟨by nlinarith, ?_⟩
  exact le_of_le_of_eq (mul_le_mul (Real.sqrt_le_sqrt ha1) (Real.sqrt_le_sqrt hb1)
        (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _)
    <| Real.mul_self_sqrt <| pow_nonneg (by linarith) _

end

/-! The finite coefficient supremum used by the literal pattern-mass hypothesis. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m)

section
variable (v : Fin A.patternCount)

def patternAmplitude : ℝ :=
  sSup <| Set.range fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖A.pattern v |>.coefficient z.1 z.2.1 z.2.2‖

theorem coefficient_norm_le_amplitude
    (a b : P.BigLabels <| J + F.ell) (u : P.BigAux J) :
    ‖A.pattern v |>.coefficient a b u‖ ≤ patternAmplitude A v := by
  apply le_csSup (Set.finite_range _).bddAbove
  exact ⟨(a, b, u), rfl⟩

theorem patternAmplitude_nonneg :
    0 ≤ patternAmplitude A v := by
  classical
  let T := P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J
  cases isEmpty_or_nonempty T with
  | inl h =>
    let := h
    have hr : Set.range (fun z : T => ‖A.pattern v |>.coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      ext x
      simp
    change 0 ≤ sSup (Set.range fun z : T => ‖A.pattern v |>.coefficient z.1 z.2.1 z.2.2‖)
    rw [hr]
    simp
  | inr h =>
    obtain ⟨a, b, u⟩ := h.some
    exact norm_nonneg _ |>.trans <| coefficient_norm_le_amplitude A v a b u

end

theorem sum_patternAmplitude :
    (∑ v : Fin A.patternCount, patternAmplitude A v) = A.patternMass := rfl

end

/-! Absolute control of signed ideal choices with a bounded local factor. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def idealMultiplierRaw (A : Model F P J m) (theta : ℝ)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (a b : P.BigLabels <| J + F.ell) : ℂ :=
  ∑ v : Fin A.patternCount, ∑ u : P.BigAux J,
    if A.pattern v |>.matchesBig a b then
      ((A.pattern v).bigAuxMass u * (A.pattern v).freshMass b : ℝ) *
        (A.pattern v).coefficient a b u * imaginaryPower (A.pattern v |>.DBig a u) A.zeta *
        phase (theta * (A.pattern v |>.DBig a u : ℝ)) * w v a b u else 0

theorem phase_norm (theta : ℝ) : ‖phase theta‖ = 1 := by
  have h2 : Complex.im (2 : ℂ) = 0 := rfl
  simp only [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    h2, mul_zero, zero_mul, mul_one, add_zero, sub_zero, Real.exp_zero]

section
variable (ν : Pattern P J F.ell m)

theorem freshMass_nonneg (b : P.BigLabels <| J + F.ell) :
    0 ≤ ν.freshMass b := by
  apply Finset.prod_nonneg
  intro g _
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact zero_le_one
  · exact mu_pos g.val _ |>.le

theorem bigAuxMass_nonneg (u : P.BigAux J) :
    0 ≤ ν.bigAuxMass u := by
  apply Finset.prod_nonneg
  intro g _
  apply Finset.prod_nonneg
  intro i _
  exact mu_pos g.val _ |>.le

end

theorem idealMultiplierRaw_sub_one (A : Model F P J m) (theta : ℝ)
    (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
    (a b : P.BigLabels <| J + F.ell) :
    idealMultiplierRaw A theta w a b - A.idealRaw theta a b =
      idealMultiplierRaw A theta (fun v a b u => w v a b u - 1) a b := by
  simp only [idealMultiplierRaw, Model.idealRaw, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (A.pattern v).matchesBig a b
  · simp only [ite_eq_left h, mul_sub, mul_one]
  · simp only [ite_eq_right h, sub_self]

end

/-! Auxiliary-coordinate marginals and a uniform collision union bound. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem productMass_coordinate_sum {I : Type*} [Fintype I] [DecidableEq I]
    {alpha : I → Type*} [∀ i, Fintype <| alpha i] (mu : ∀ i, alpha i → ℝ)
    (hmu : ∀ i, (∑ x, mu i x) = 1) (i : I) (f : alpha i → ℝ) :
    (∑ a : ∀ j, alpha j, productMass mu a * f (a i)) = ∑ x, mu i x * f x := by
  let w (j : I) (x : alpha j) : ℝ := mu j x * if h : j = i then f (h ▸ x) else 1
  have hp (a : ∀ j, alpha j) : productMass mu a * f (a i) = ∏ j, w j (a j) := by
    simp only [w, Finset.prod_mul_distrib]
    congr 1
    symm
    trans (if h : i = i then f (h ▸ a i) else 1)
    · simp
    · simp
  simp only [hp]
  rw [← Fintype.prod_sum w]
  calc
    _ = ∑ x, w i x := by
      apply Finset.prod_eq_single i
      · intro j _ hji
        simp only [w, dite_eq_right hji, mul_one, hmu]
      simp
    _ = _ := by simp [w]

variable {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)

theorem bigAuxMass_marginal
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) (g : P.BigGroup) (i : Fin J)
    (q : P.Prime g.val) :
    (∑ u : P.BigAux J, ν.bigAuxMass u * (if u g i = q then 1 else 0)) = P.mu g.val q := by
  have h := productMass_coordinate_sum
    (P.mu ·.1.val)
    (fun z => mu_sum z.1.val <| hV z.1) (g, i) (if · = q then 1 else 0)
  have hs := Equiv.sum_comp (flattenBigLabels P J)
    fun u => productMass (fun z : P.BigGroup × Fin J => P.mu z.1.val) u *
      (if u (g, i) = q then 1 else 0)
  have hh := hs.trans h
  simp only [productMass, Fintype.prod_prod_type, flattenBigLabels, Equiv.coe_fn_mk] at hh
  change (∑ u : P.BigAux J, ν.bigAuxMass u * (if u g i = q then 1 else 0)) =
    (∑ x : P.Prime g.val, P.mu g.val x * (if x = q then 1 else 0)) at hh
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hh

theorem bigBan_indicator_le (a b : P.BigLabels <| J + ell) (u : P.BigAux J) :
    (if bigBan ν a b u then (0 : ℝ) else 1) ≤
      ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + ell),
        ((if u g i = a g j then (1 : ℝ) else 0) + (if u g i = b g j then 1 else 0)) := by
  have hn (g : P.BigGroup) (i : Fin J) (j : Fin <| J + ell) :
      0 ≤ (if u g i = a g j then (1 : ℝ) else 0) + (if u g i = b g j then 1 else 0) := by
    positivity
  by_cases h : bigBan ν a b u
  · simp only [ite_eq_left h]
    positivity
  · simp only [ite_eq_right h]
    unfold bigBan at h
    push Not at h
    obtain ⟨g, i, _, j, hbad⟩ := h
    have hs : 1 ≤ (if u g i = a g j then (1 : ℝ) else 0) +
        (if u g i = b g j then 1 else 0) := by
      by_cases ha : u g i = a g j
      · grind
      · grind
    exact hs.trans <| Finset.single_le_sum (fun z _ => hn g i z) (Finset.mem_univ j) |>.trans
      <| Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun t _ => hn g z t)
        (Finset.mem_univ i) |>.trans
        <| Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun t _ =>
          Finset.sum_nonneg fun s _ => hn z t s) <| Finset.mem_univ g

theorem bigAuxMass_ban_probability
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) (atom : ℝ)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (a b : P.BigLabels <| J + ell) :
    (∑ u : P.BigAux J, ν.bigAuxMass u * (if bigBan ν a b u then 0 else 1)) ≤
      (Fintype.card P.BigGroup : ℝ) * J * (J + ell) * (2 * atom) := by
  have hn (u : P.BigAux J) : 0 ≤ ν.bigAuxMass u := Finset.prod_nonneg fun g _ => Finset.prod_nonneg fun i _ => mu_pos g.val (u g i) |>.le
  calc
    _ ≤ ∑ g : P.BigGroup, ∑ i : Fin J, ∑ j : Fin (J + ell),
        (P.mu g.val (a g j) + P.mu g.val (b g j)) :=
      le_of_le_of_eq (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (bigBan_indicator_le ν a b u)
        <| hn u) <| by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp only [mul_add, Finset.sum_add_distrib]
      rw [bigAuxMass_marginal ν hV, bigAuxMass_marginal ν hV]
    _ ≤ ∑ _ : P.BigGroup, ∑ _ : Fin J, ∑ _ : Fin (J + ell), 2 * atom := by
      apply Finset.sum_le_sum
      intro g _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      grind
    _ = _ := by simp <;> ring

end

/-! Averages of local multiplier magnitudes suffice for the ideal Schur estimate. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

variable (A : Model F P J m) (theta delta : ℝ) (hd : 0 ≤ delta)
  (w : Fin A.patternCount → P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → P.BigAux J → ℂ)
  (hw : ∀ v a b, (∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖) ≤ delta)
include hw

theorem idealMultiplierRaw_norm_le_average (a b : P.BigLabels <| J + F.ell) :
    ‖idealMultiplierRaw A theta w a b‖ ≤
      ∑ v : Fin A.patternCount, delta * patternAmplitude A v *
        (if A.pattern v |>.matchesBig a b then A.pattern v |>.freshMass b else 0) := by
  unfold idealMultiplierRaw
  refine norm_sum_le _ _ |>.trans <| Finset.sum_le_sum ?_
  intro v _
  by_cases h : (A.pattern v).matchesBig a b
  · simp only [ite_eq_left h]
    calc
      _ ≤ ∑ u : P.BigAux J, (A.pattern v).bigAuxMass u * ‖w v a b u‖ *
          (patternAmplitude A v * (A.pattern v).freshMass b) :=
        le_trans (norm_sum_le _ _) <| by
        apply Finset.sum_le_sum
        intro u _
        have hu := bigAuxMass_nonneg (A.pattern v) u
        have hf := freshMass_nonneg (A.pattern v) b
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hu, abs_of_nonneg hf, imaginaryPower_norm, phase_norm, mul_one]
        have hh := mul_le_mul_of_nonneg_left (coefficient_norm_le_amplitude A v a b u)
          <| mul_nonneg (mul_nonneg hu hf) <| norm_nonneg <| w v a b u
        linarith
      _ ≤ delta * (patternAmplitude A v * (A.pattern v).freshMass b) :=
        le_of_eq_of_le (by rw [Finset.sum_mul]) <| mul_le_mul_of_nonneg_right (hw v a b)
          <| mul_nonneg (patternAmplitude_nonneg A v) <| freshMass_nonneg (A.pattern v) b
      _ = _ := by ring
  · simp only [ite_eq_right h, Finset.sum_const_zero, norm_zero, mul_zero, le_refl]

include hd in
theorem normBound_idealMultiplierRaw_average
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0) :
    NormBound P.idealMass (idealMultiplierRaw A theta w) <| delta * A.patternMass := by
  let R (v : Fin A.patternCount) (a b : P.BigLabels <| J + F.ell) : ℝ :=
    if A.pattern v |>.matchesBig a b then A.pattern v |>.freshMass b else 0
  have hm (a : P.BigLabels <| J + F.ell) : 0 ≤ P.idealMass a := by
    apply Finset.prod_nonneg
    intro g _
    exact Finset.prod_nonneg fun i _ => mu_pos g.val _ |>.le
  have hR (v : Fin A.patternCount) (a b : P.BigLabels <| J + F.ell) : 0 ≤ R v a b := by
    unfold R
    split_ifs
    · apply freshMass_nonneg
    · exact le_refl 0
  have hrow (v : Fin A.patternCount) (a : P.BigLabels <| J + F.ell) := bigFreshMass_row_sum (A.pattern v) (fun g p => P.mu g.val p)
      (fun g => mu_sum g.val <| hV g) a
  have hrev (v : Fin A.patternCount) (a b : P.BigLabels <| J + F.ell) :
      P.idealMass a * R v a b = P.idealMass b * R v b a := by
    have hs : (A.pattern v).matchesBig a b ↔ (A.pattern v).matchesBig b a := by
      unfold Pattern.matchesBig
      exact forall_congr' fun g => forall_congr' fun i => imp_congr_right fun _ => eq_comm
    by_cases h : (A.pattern v).matchesBig a b
    · simp only [R, ite_eq_left h, ite_eq_left <| hs.mp h]
      apply bigFreshMass_reversal <;> assumption
    · grind
  have h := normBound_probability_mixture P.idealMass R (delta * patternAmplitude A ·)
    (idealMultiplierRaw A theta w) hm hR
    (fun v => mul_nonneg hd <| patternAmplitude_nonneg A v) hrow hrev
    <| idealMultiplierRaw_norm_le_average A theta delta w hw
  simpa only [← Finset.mul_sum, sum_patternAmplitude] using h

end

/-! Density normalization and the quantitative signed ideal comparison. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

def cleanBigMultiplier (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a b : P.BigLabels <| J + F.ell) (u : P.BigAux J) : ℂ :=
  (Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) : ℝ) *
    (if bigBan ν a b u then 1 else 0)

theorem cleanBigMultiplier_average_error (F : FixedData) (n : ℕ)
    (ν : Pattern P J F.ell m) (D atom : ℝ) (hD : 1 ≤ D)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ a b, 1 ≤ Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ∧
      Real.sqrt (freshDensity F n ν a) * Real.sqrt (freshDensity F n ν b) ≤ D)
    (a b : P.BigLabels <| J + F.ell) :
    (∑ u : P.BigAux J, ν.bigAuxMass u * ‖cleanBigMultiplier F n ν a b u - 1‖) ≤
      D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom)) := by
  have hs := hsqrt a b
  have hp (u : P.BigAux J) : ‖cleanBigMultiplier F n ν a b u - 1‖ ≤
      D - 1 + D * (if bigBan ν a b u then (0 : ℝ) else 1) := by
    by_cases h : bigBan ν a b u
    · simp only [cleanBigMultiplier, ite_eq_left h, mul_one, mul_zero, add_zero]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      grind
    · simp only [cleanBigMultiplier, ite_eq_right h, mul_zero, zero_sub, norm_neg, norm_one, mul_one]
      linarith
  calc
    _ ≤ D - 1 + D * ∑ u : P.BigAux J, ν.bigAuxMass u *
        (if bigBan ν a b u then (0 : ℝ) else 1) :=
      le_of_le_of_eq (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hp u) <| bigAuxMass_nonneg ν u) <| by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, bigAuxMass_sum ν hV,
        one_mul, mul_left_comm, ← Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (bigAuxMass_ban_probability ν hV atom hatom a b) <| zero_le_one.trans hD) _

theorem normalizedTiltedBannedRaw_forward (A : Model F P J m) (n : ℕ) (theta : ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    densityNormalizedKernel (activeDensity F n) (tiltedBannedRaw A n theta true) =
      idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n <| A.pattern v) := by
  funext a b
  simp only [densityNormalizedKernel, tiltedBannedRaw, idealMultiplierRaw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases hm : (A.pattern v).matchesBig a b
  · by_cases hban : bigBan (A.pattern v) a b u
    · have hg : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u := ⟨hm, hban⟩
      simp only [ite_eq_left hm, ite_eq_left hg, cleanBigMultiplier, ite_eq_left hban,
        mul_one, bigSignedCoefficient, ite_true]
      have hc : ((Real.sqrt (activeDensity F n a) / Real.sqrt (activeDensity F n b) *
          tiltedFreshMass F n (A.pattern v) b : ℝ) : ℂ) =
          (A.pattern v |>.freshMass b : ℂ) *
            (Real.sqrt (freshDensity F n (A.pattern v) a) *
              Real.sqrt (freshDensity F n (A.pattern v) b) : ℝ) := by
        exact_mod_cast (normalizedFreshDensityFactor F P n (A.pattern v) a b hb hm)
      simp only [Complex.ofReal_mul, Complex.ofReal_div] at hc ⊢
      grind
    · have hg : ¬ ((A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u) := fun h => hban h.2
      simp only [ite_eq_left hm, ite_eq_right hg, cleanBigMultiplier, ite_eq_right hban, mul_zero]
  grind

theorem densityNormalizedKernel_averageBig (n : ℕ)
    (K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ) :
    densityNormalizedKernel (activeDensity F n) (averageBigKernel K) =
      averageBigKernel (densityNormalizedKernel (activeDensity F n) K) := by
  funext a b
  simp only [densityNormalizedKernel, averageBigKernel, activeDensity_actBig,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem averageBigKernel_sub (K H : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ) :
    averageBigKernel (fun a b => K a b - H a b) =
      fun a b => averageBigKernel K a b - averageBigKernel H a b := by
  funext a b
  simp only [averageBigKernel, Finset.sum_sub_distrib, mul_sub]

theorem normBound_tiltedBannedKernel_forward (A : Model F P J m) (n : ℕ) (theta C D atom : ℝ)
    (hD : 1 ≤ D) (hat : 0 ≤ atom)
    (hV : ∀ g : P.BigGroup, P.V g.val ≠ 0)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (hatom : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, P.mu g.val p ≤ atom)
    (hsqrt : ∀ v : Fin A.patternCount, ∀ a b,
      1 ≤ Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ∧
        Real.sqrt (freshDensity F n (A.pattern v) a) * Real.sqrt (freshDensity F n (A.pattern v) b) ≤ D)
    (hideal : NormBound P.idealMass (A.idealKernel theta) C) :
    NormBound (tiltedIdealMass F n) (tiltedBannedKernel A n theta true)
      <| C + (D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))) *
        A.patternMass := by
  let delta := D - 1 + D * ((Fintype.card P.BigGroup : ℝ) * J * (J + F.ell) * (2 * atom))
  have herr := normBound_idealMultiplierRaw_average A theta delta (by unfold delta; positivity)
    (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1)
    (fun v a b => cleanBigMultiplier_average_error F n (A.pattern v) D atom hD hV hatom
      (hsqrt v) a b) hV
  have havg := normBound_averageBigKernel P.idealMass _ _
    (bigProductMass_actBig fun g q => P.mu g.val q) herr
  have he : averageBigKernel
      (idealMultiplierRaw A theta fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1) =
      fun a b => densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) a b -
        A.idealKernel theta a b := by
    have hraw : idealMultiplierRaw A theta
        (fun v a b u => cleanBigMultiplier F n (A.pattern v) a b u - 1) =
        fun a b => idealMultiplierRaw A theta (fun v => cleanBigMultiplier F n <| A.pattern v) a b -
          A.idealRaw theta a b := by
      funext a b
      exact idealMultiplierRaw_sub_one A theta (fun v => cleanBigMultiplier F n <| A.pattern v) a b |>.symm
    rw [hraw, averageBigKernel_sub, ← normalizedTiltedBannedRaw_forward A n theta hb, ← densityNormalizedKernel_averageBig]
    rfl
  rw [he] at havg
  have hadd := Erdos821.S2Core.normBound_add P.idealMass (A.idealKernel theta) _ C
    (delta * A.patternMass) hideal havg
  have ht := normBound_density_identification P.idealMass (activeDensity F n)
    (tiltedBannedKernel A n theta true) _ (activeDensity_pos F n hb) <| by
      have hk : (fun a b => A.idealKernel theta a b +
          (densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) a b -
            A.idealKernel theta a b)) =
          densityNormalizedKernel (activeDensity F n) (tiltedBannedKernel A n theta true) := by
        funext a b
        ring
      rw [hk] at hadd
      exact hadd
  simpa only [← tiltedIdealMass_density] using ht

end

/-! The backward signed big kernel is the weighted adjoint at opposite frequency. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

theorem phase_star (theta : ℝ) : star (phase theta) = phase (-theta) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_neg, map_ofNat]
  congr 1
  ring

theorem bigBan_comm (ν : Pattern P J F.ell m) (a b : P.BigLabels <| J + F.ell) (u : P.BigAux J) :
    bigBan ν a b u ↔ bigBan ν b a u := by
  unfold bigBan
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right
    fun _ => forall_congr' fun _ => and_comm

theorem tiltedIdealMass_pos (F : FixedData) (n : ℕ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    {M : ℕ} (a : P.BigLabels M) : 0 < tiltedIdealMass F n a := Finset.prod_pos fun g _ => Finset.prod_pos fun i _ =>
    tiltedMu_pos F P n g.val (a g i) <| hb g _

theorem tiltedFreshMass_reversal (F : FixedData) (n : ℕ) (ν : Pattern P J F.ell m)
    (a b : P.BigLabels <| J + F.ell) (h : ν.matchesBig a b) :
    tiltedIdealMass F n a * tiltedFreshMass F n ν b =
      tiltedIdealMass F n b * tiltedFreshMass F n ν a :=
  bigFreshMass_reversal ν (fun g q => tiltedMu F P n g.val q) a b h

theorem tiltedBannedRaw_backward (A : Model F P J m) (n : ℕ) (theta : ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    tiltedBannedRaw A n theta false =
      weightedAdjoint (tiltedIdealMass F n) (tiltedBannedRaw A n (-theta) true) := by
  funext a b
  simp only [tiltedBannedRaw, weightedAdjoint, star_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  have hmatches : (A.pattern v).matchesBig a b ↔ (A.pattern v).matchesBig b a := by
    unfold Pattern.matchesBig
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => eq_comm
  have hg :=
    and_congr hmatches <| bigBan_comm (A.pattern v) a b u
  by_cases h : (A.pattern v).matchesBig a b ∧ bigBan (A.pattern v) a b u
  · have hs (t : ℝ) : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
    rw [ite_eq_left h, ite_eq_left <| hg.mp h]
    simp only [bigSignedCoefficient, Bool.false_eq_true, ite_false, ite_true]
    simp only [star_mul, phase_star, hs]
    rw [← DBig_eq_of_matches (A.pattern v) a b u h.1]
    have hr : tiltedIdealMass F n b / tiltedIdealMass F n a * tiltedFreshMass F n (A.pattern v) a =
        tiltedFreshMass F n (A.pattern v) b := by
      have hm := tiltedIdealMass_pos F n hb a |>.ne'
      rw [div_mul_eq_mul_div]
      apply div_eq_iff hm |>.mpr
      simpa only [mul_comm] using tiltedFreshMass_reversal F n (A.pattern v) a b h.1 |>.symm
    have hc := congrArg Complex.ofReal hr
    simp only [Complex.ofReal_mul, Complex.ofReal_div] at hc
    simp only [neg_mul, neg_neg, Complex.ofReal_mul, Complex.ofReal_div]
    calc
      _ = (A.pattern v |>.bigAuxMass u : ℂ) * (tiltedFreshMass F n (A.pattern v) b : ℂ) *
          star ((A.pattern v).coefficient b a u * imaginaryPower (A.pattern v |>.DBig a u) A.zeta) *
          phase (theta * (A.pattern v |>.DBig a u : ℝ)) := by simp only [star_mul]
      _ = _ := by rw [← hc]; simp only [star_mul]; ring
  grind

theorem weightedAdjoint_averageBig (mass : P.BigLabels (J + F.ell) → ℝ)
    (K : P.BigLabels (J + F.ell) → P.BigLabels (J + F.ell) → ℂ)
    (hm : ∀ p : P.BigPermutations <| J + F.ell, ∀ a, mass (P.actBig p a) = mass a) :
    weightedAdjoint mass (averageBigKernel K) = averageBigKernel (weightedAdjoint mass K) := by
  funext a b
  simp only [weightedAdjoint, averageBigKernel, star_mul, star_sum, Finset.mul_sum, hm]
  rw [show star (bigSymmetryFactor P <| J + F.ell) = bigSymmetryFactor P (J + F.ell) by
    simp only [bigSymmetryFactor, map_inv₀, map_pow, Complex.star_def, Complex.conj_natCast], Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem tiltedBannedKernel_backward (A : Model F P J m) (n : ℕ) (theta : ℝ)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) :
    tiltedBannedKernel A n theta false =
      weightedAdjoint (tiltedIdealMass F n) (tiltedBannedKernel A n (-theta) true) := by
  change averageBigKernel (tiltedBannedRaw A n theta false) =
    weightedAdjoint (tiltedIdealMass F n) (averageBigKernel <| tiltedBannedRaw A n (-theta) true)
  rw [tiltedBannedRaw_backward A n theta hb,
    weightedAdjoint_averageBig _ _ <| tiltedIdealMass_actBig F n]

end Erdos821.P3Clean
