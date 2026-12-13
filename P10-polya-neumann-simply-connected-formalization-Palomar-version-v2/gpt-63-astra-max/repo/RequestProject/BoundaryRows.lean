module

public import RequestProject.Herglotz

/-!
# Comparing transport with a full sequence of plane-wave coefficients

We need only a Lipschitz curve. Insert the half-line transport in the
bilateral system, with **half the usual mass at the endpoint**: if `x = Wv`,
put `b₀ = x₀/√2`, `bⱼ = xⱼ` for `j > 0` and zero for `j < 0`. Take a
Herglotz wave with precisely these coefficients at the initial point.

The difference `X` between its coefficients on the curve and `b` has zero
initial data, with forcing only at rows `±1`, proportional to `b₀`. Thus all
rows, irrespective of the size of the starting vector, are controlled by
the L¹ norm of `b₀`. In particular the zeroth difference is Lipschitz with
this control. There is no estimate on the *derivative* of the observation.
-/

@[expose] public section

noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace Interval

local notation "L" => (2 * π)
local notation "r" => (Real.sqrt 2 : ℂ)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)

/-- Size of a boundary function for the integral estimates. -/
def arcNorm (f : ℝ → ℂ) : ℝ := ∫ t in (0:ℝ)..L, ‖f t‖

lemma arcNorm_nonneg (f) : 0 ≤ arcNorm f :=
  intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => norm_nonneg _

private lemma gronwall_rows {X : ℤ → ℝ → ℂ} {f : ℝ → ℂ} (hf : Lip f) {B : ℝ} (hB : 0 < B)
    (hx : ∀ j, Lip (X j)) (hz : ∀ j, X j 0 = 0)
    (hb : ∃ b, ∀ j, ∀ t ∈ J, ‖X j t‖ ≤ b)
    (hd : ∀ j, ∀ᵐ t, t ∈ J →
      ∀ m, (∀ i, ‖X i t‖ ≤ m) → ‖deriv (X j) t‖ ≤ B * (m + ‖f t‖)) :
    ∀ j, ∀ t ∈ J, ‖X j t‖ ≤ 2 * B * Real.exp (2 * B * L) * arcNorm f := by
  obtain ⟨b, hb⟩ := hb
  let S := {x : ℝ | ∃ j, ∃ t ∈ J, x = ‖X j t‖ / Real.exp (2 * B * t)}
  have h1 (t : ℝ) (ht : t ∈ J) : 1 ≤ Real.exp (2 * B * t) :=
    Real.one_le_exp (by have := ht.1; positivity)
  have hS : BddAbove S := by
    refine ⟨b, ?_⟩
    rintro _ ⟨j, t, ht, rfl⟩
    exact (div_le_self (norm_nonneg _) (h1 _ ht)).trans (hb j t ht)
  let M := sSup S
  have hM (j) (t) (ht : t ∈ J) : ‖X j t‖ ≤ M * Real.exp (2 * B * t) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (le_csSup hS ⟨j, t, ht, rfl⟩)
  have hs : (0:ℝ) ∈ S := ⟨0, 0, ⟨le_rfl, Real.two_pi_pos.le⟩, by simp [hz]⟩
  have hm : 0 ≤ M := le_csSup hS hs
  have bound : M ≤ M / 2 + B * arcNorm f := by
    refine csSup_le ⟨0, hs⟩ ?_
    rintro _ ⟨j, t, ht, rfl⟩
    rw [div_le_iff₀ (Real.exp_pos _), ← sub_zero (X j t), ← hz j,
      ← (hx j).ftc ⟨le_rfl, Real.two_pi_pos.le⟩ ht]
    have ie : IntervalIntegrable (fun s => Real.exp (2 * B * s)) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i : IntervalIntegrable (fun x => ‖f x‖) volume 0 t := hf.int.norm.mono_set (by
      rw [uIcc_of_le Real.two_pi_pos.le, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
      (((ie.const_mul M).add i).const_mul B)).trans ?_
    · filter_upwards [hd j] with s hd hs
      have h : s ∈ J := ⟨hs.1.le, hs.2.trans ht.2⟩
      exact hd h _ fun i => hM i _ h
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ie.const_mul M) i,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.exp
        (by positivity : 2 * B ≠ 0), integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    have hi : (∫ s in (0:ℝ)..t, ‖f s‖) ≤ arcNorm f :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => norm_nonneg _) hf.int.norm
    have h' := mul_le_mul_of_nonneg_left (h1 t ht) (mul_nonneg hB.le (arcNorm_nonneg f))
    field_simp
    rw [mul_comm B (2 : ℝ)]
    nlinarith
  intro j t ht
  calc
    _ ≤ _ := hM j t ht
    _ ≤ (2 * B * arcNorm f) * Real.exp (2 * B * L) := by gcongr <;> linarith [ht.2]
    _ = _ := by ring

lemma planeWave_add (k : ℝ) (z w : ℂ) (φ : ℝ) :
    planeWave k (z + w) φ = planeWave k z φ * planeWave k w φ := by
  unfold planeWave
  rw [← Complex.exp_add]
  congr 1
  rw [add_mul, Complex.add_re]
  push_cast
  ring

/-- Moving the base point of the Herglotz coefficients into the density. -/
lemma herglotzCoeff_shift (k : ℝ) (a : ℝ → ℂ) (m : ℤ) (z : ℂ) :
    herglotzCoeff k (fun φ => a φ * planeWave k (-z) φ) m z = herglotzCoeff k a m 0 := by
  unfold herglotzCoeff
  congr 2
  funext φ
  have h := planeWave_add k (-z) z φ
  rw [neg_add_cancel] at h
  rw [mul_assoc (a φ), ← h]

lemma root_sq : r * r = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma root_ne : r ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

def row (j : ℤ) : Ell2 →L[ℂ] ℂ :=
  if j = 0 then r⁻¹ • innerSL ℂ (basisVec 0)
  else if 0 < j then innerSL ℂ (basisVec j.toNat) else 0

lemma row_apply (j : ℤ) (v : Ell2) : row j v =
    if j = 0 then v 0 / r else if 0 < j then v j.toNat else 0 := by
  unfold row; split_ifs <;> simp [basisVec, inner_single, div_eq_inv_mul]

lemma row_pos (n : ℕ) (v : Ell2) : row (((n+1:ℕ):ℤ)) v = v (n+1) := by
  rw [row_apply, ite_eq_right (by omega), ite_eq_left (by omega), Int.toNat_natCast]

lemma row_le (j) (v : Ell2) : ‖row j v‖ ≤ ‖v‖ := by
  rw [row_apply]; split_ifs
  · rw [norm_div]
    refine (div_le_self (norm_nonneg _) ?_).trans (lp.norm_apply_le_norm (by simp) v _)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.le_sqrt (by norm_num)
      (by norm_num)]; norm_num
  · exact lp.norm_apply_le_norm (by simp) v _
  · simp

/-- Herglotz data matching all the rows at a point. -/
lemma exists_match (k : ℝ) (z : ℂ) (v : Ell2) :
    ∃ a, IsDirDensity a ∧ ∀ j, herglotzCoeff k a j z = row j v := by
  have : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let c : ℤ → ℂ := fun j => row j v
  have hcs : Summable fun m => ‖c m‖ ^ 2 := by
    apply Summable.of_nat_of_neg
    · refine (summable_sq v).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      cases n with
      | zero => exact pow_le_pow_left₀ (norm_nonneg _) (by
          simp only [c, row_apply, Nat.cast_zero, ite_true, norm_div]
          apply div_le_self (norm_nonneg _)
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) _
      | succ n => exact le_of_eq (by dsimp only [c]; rw [row_pos])
    · apply (summable_of_ne_finset_zero (s := {0}))
      intro n hn; simp [c, row_apply, show n ≠ 0 by simpa using hn]
  have hcm : Memℓp c 2 := by
    rw [memℓp_gen_iff (by simp)]
    simpa [two_toReal] using hcs
  set f : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) _) :=
    fourierBasis.repr.symm ⟨c, hcm⟩ with hf
  have hfc : ∀ m, fourierCoeff f m = c m := fun m => by
    rw [← fourierBasis_repr, hf, LinearIsometryEquiv.apply_symm_apply]
  have hfm : MemLp (f : AddCircle (2 * π) → ℂ) 2 :=
    memLp_haarAddCircle_iff.mp (Lp.memLp f)
  have ha : IsDirDensity fun φ : ℝ => (f : AddCircle (2 * π) → ℂ) φ := by
    have := hfm.comp_measurePreserving (AddCircle.measurePreserving_mk (2 * π) 0)
    rw [zero_add] at this
    exact this
  refine ⟨fun φ => f (φ : ℝ) * planeWave k (-z) φ, ha.of_le (ha.aestronglyMeasurable.mul
    (continuous_planeWave k (-z)).aestronglyMeasurable)
    (Eventually.of_forall fun φ => by rw [norm_mul, norm_planeWave, mul_one]), fun j => ?_⟩
  rw [herglotzCoeff_shift, herglotzCoeff_zero_eq_fourierCoeff, hfc]

variable {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Op} {v : Ell2} {a : ℝ → ℂ}

lemma lip_row (hW : IsTransport γ E W) (v) (j) :
    Lip (fun t => row j (W t v)) := by
  exact ⟨_, ((row j).comp (ContinuousLinearMap.apply ℂ Ell2 v)).lipschitzWith.comp_lipschitzOnWith hW.lip.choose_spec⟩

lemma row_ode (E t : ℝ) (u : Ell2) (j : ℤ) :
    row j (transportCoeff γ E t u) = -(Complex.I * Real.sqrt E / 2) *
      (deriv γ t * (row (j+1) u - (if j = -1 then row 0 u else 0)) +
        conj (deriv γ t) * (row (j-1) u + (if j = 1 then row 0 u else 0))) := by
  have hr := root_ne
  rcases j with (_|_|n) | (_|n)
  · norm_num [row_apply, transportCoeff_apply_coord, shiftWeight]; field_simp; rfl
  · norm_num [row_apply, transportCoeff_apply_coord, shiftWeight, show Int.toNat 1 = 1 from rfl, show Int.toNat 2 = 2 from rfl]
    have : r * u 0 = u 0 / r + u 0 / r := by field_simp; ring_nf; rw [sq, root_sq]; ring
    erw [show (shiftN u : ℕ → ℂ) (Int.toNat 1) = r * u 0 from rfl, this]
    erw [show Int.toNat 1 + 1 = Int.toNat 2 from rfl]; ring
  · have h : Int.ofNat (n.succ.succ) = ((n+2:ℕ) : ℤ) := rfl
    rw [h, show ((n+2:ℕ):ℤ) - 1 = ((n+1:ℕ):ℤ) by omega,
        show ((n+2:ℕ):ℤ) + 1 = ((n+3:ℕ):ℤ) by omega, row_pos, row_pos, row_pos,
        ite_eq_right (by omega), ite_eq_right (by omega), transportCoeff_apply_coord, shiftN_apply_succ]
    simp only [shiftWeight, Nat.succ_ne_zero, ite_false]; ring
  · norm_num [row_apply]
  · have h : Int.negSucc (n + 1) + 1 < 0 := by omega
    simp [row_apply, h.ne, h.not_gt, show Int.negSucc (n+1) ≠ -1 by omega]

def obs (W : ℝ → Op) (v : Ell2) (t : ℝ) := row 0 (W t v)
def waveTr (γ : ℝ → ℂ) (E : ℝ) (a : ℝ → ℂ) := herglotzCoeff (Real.sqrt E) a 0 ∘ γ
def diffRow (γ : ℝ → ℂ) (E : ℝ) (W : ℝ → Op) (a : ℝ → ℂ) (v : Ell2) (j : ℤ) (t : ℝ) :=
  herglotzCoeff (Real.sqrt E) a j (γ t) - row j (W t v)

lemma lip_coeff (hK : LipschitzWith K γ) (ha : IsDirDensity a) (E : ℝ) (j) :
    Lip (herglotzCoeff (Real.sqrt E) a j ∘ γ) := by
  obtain ⟨_, hi⟩ := lipschitzWith_herglotzCoeff ha.intervalIntegrable (Real.sqrt E) j
  exact ⟨_, (hi.comp hK).lipschitzOnWith⟩

lemma lip_diff (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (ha : IsDirDensity a)
    (v : Ell2) (j) : Lip (diffRow γ E W a v j) :=
  (lip_coeff hK ha E j).sub (lip_row hW v j)

lemma row_ae (hW : IsTransport γ E W) (v : Ell2) :
    ∀ᵐ t, t ∈ J → ∀ j, HasDerivAt (fun s => row j (W s v))
      (row j (transportCoeff γ E t (W t v))) t := by
  filter_upwards [hW.ae] with t hd h j
  let Φ := ((row j).comp (ContinuousLinearMap.apply ℂ Ell2 v)).restrictScalars ℝ
  exact Φ.hasFDerivAt.comp_hasDerivAt t (hd h)

lemma coeff_ae (hK : LipschitzWith K γ) (ha : IsDirDensity a) (k : ℝ) :
    ∀ᵐ t, ∀ j, HasDerivAt (herglotzCoeff k a j ∘ γ) (-(Complex.I * k / 2) *
      (deriv γ t * herglotzCoeff k a (j+1) (γ t) +
        conj (deriv γ t) * herglotzCoeff k a (j-1) (γ t))) t := by
  filter_upwards [hK.ae_differentiableAt] with t ht j
  rw [← fderiv_herglotzCoeff_apply ha.intervalIntegrable]
  exact (differentiable_herglotzCoeff ha.intervalIntegrable k j _).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt

lemma conormal_approx (hK : LipschitzWith K γ) (ha : IsDirDensity a) (E : ℝ) :
    ∀ᵐ t, herglotzConormal (Real.sqrt E) a γ t + Complex.I * deriv (waveTr γ E a) t =
      Real.sqrt E * conj (deriv γ t) * herglotzCoeff (Real.sqrt E) a (-1) (γ t) := by
  filter_upwards [coeff_ae hK ha (Real.sqrt E)] with t h
  rw [herglotzConormal_eq ha.intervalIntegrable, waveTr, (h 0).deriv, zero_add, zero_sub]
  ring_nf; rw [Complex.I_sq]; ring

private lemma diff_ode (hK : LipschitzWith K γ) (hW : IsTransport γ E W) (ha : IsDirDensity a)
    (v : Ell2) (j : ℤ) :
    ∀ᵐ t, t ∈ J → deriv (diffRow γ E W a v j) t = -(Complex.I * Real.sqrt E / 2) *
      (deriv γ t * (diffRow γ E W a v (j+1) t + (if j = -1 then obs W v t else 0)) +
        conj (deriv γ t) * (diffRow γ E W a v (j-1) t - (if j = 1 then obs W v t else 0))) := by
  filter_upwards [row_ae hW v, coeff_ae hK ha (Real.sqrt E)] with t hd hc ht
  unfold diffRow obs
  erw [((hc j).sub (hd ht j)).deriv, row_ode]; ring

private lemma pair_bound (hK : LipschitzWith K γ) (E t : ℝ) {x y : ℂ} {m : ℝ} (hx : ‖x‖ ≤ m)
    (hy : ‖y‖ ≤ m) :
    ‖-(Complex.I * Real.sqrt E / 2) * (deriv γ t * x + conj (deriv γ t) * y)‖ ≤
      Real.sqrt E * K * m := by
  rw [norm_mul, norm_neg, norm_div, show ‖(2:ℂ)‖ = 2 by norm_num, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have := norm_deriv_le_of_lipschitzWith hK t
  calc _ ≤ (Real.sqrt E / 2) * (K * m + K * m) := by gcongr
       _ = _ := by ring

/-- Simultaneous estimates with the observation or the Dirichlet trace as data. -/
theorem controlRows (hK : LipschitzWith K γ) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : ℝ} {W : ℝ → Op} {a : ℝ → ℂ} {v : Ell2},
      Real.sqrt E ≤ R → IsTransport γ E W → IsDirDensity a →
      (∀ j, herglotzCoeff (Real.sqrt E) a j (γ 0) = row j v) →
      ∀ f, f = obs W v ∨ f = waveTr γ E a →
      (∀ t ∈ J, ‖diffRow γ E W a v 0 t‖ ≤ C * arcNorm f) ∧
      (∀ᵐ t, t ∈ J → ‖deriv (diffRow γ E W a v 0) t‖ ≤ Real.sqrt E * (C * arcNorm f)) ∧
      (∀ᵐ t, t ∈ J → ‖herglotzConormal (Real.sqrt E) a γ t +
        Complex.I * deriv (waveTr γ E a) t‖ ≤ Real.sqrt E * (C * arcNorm f)) := by
  let B := R * (K + 1) * 2
  let D := 2 * B * Real.exp (2 * B * L)
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(K + 1) * D, by positivity, ?_⟩
  intro E W a v hk hW ha hm f hf
  let X := diffRow γ E W a v
  have h0 (j) : X j 0 = 0 := by simp [X, diffRow, hm, hW.zero]
  have hi : Lip f := hf.elim (fun h => h.symm ▸ lip_row hW v 0)
    (fun h => h.symm ▸ lip_coeff hK ha E 0)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW.lip.cont.clm_apply (g := fun _ => v)
    continuousOn_const)
  have hbd : ∃ b, ∀ j, ∀ t ∈ J, ‖X j t‖ ≤ b := by
    refine ⟨L⁻¹ * arcNorm a + M, fun j t ht => (norm_sub_le _ _).trans ?_⟩
    exact add_le_add (norm_herglotzCoeff_le _ _ _) ((row_le j _).trans (hM _ ht))
  have bound : ∀ j, ∀ t ∈ J, ‖X j t‖ ≤ D * arcNorm f := by
    refine gronwall_rows hi hB (lip_diff hK hW ha v) h0 hbd fun j => ?_
    filter_upwards [diff_ode hK hW ha v j] with t hd ht m h
    have hm0 := (norm_nonneg _).trans (h 0)
    have ho : ‖obs W v t‖ ≤ m + ‖f t‖ := by
      rcases hf with rfl|rfl
      · exact le_add_of_nonneg_left hm0
      · have hi := (norm_sub_le (waveTr γ E a t) (X 0 t)).trans (add_le_add le_rfl (h 0))
        simpa [waveTr, X, diffRow, obs, add_comm] using hi
    have hb (p : Prop) [Decidable p] : ‖if p then obs W v t else 0‖ ≤ m + ‖f t‖ := by
      split; exact ho; rw [norm_zero]; positivity
    rw [hd ht]
    refine (pair_bound hK E t (m := m + (m + ‖f t‖))
      ((norm_add_le _ _).trans (add_le_add (h _) (hb _)))
      ((norm_sub_le _ _).trans (add_le_add (h _) (hb _)))).trans ?_
    unfold B
    rw [mul_assoc _ 2]
    gcongr <;> linarith [norm_nonneg (f t)]
  have hac := arcNorm_nonneg f
  have hb : Real.sqrt E * K * (D * arcNorm f) ≤ Real.sqrt E * ((K + 1) * D * arcNorm f) := by
    rw [mul_assoc, mul_assoc ((K:ℝ) + 1)]; gcongr; linarith
  refine ⟨fun t ht => (bound 0 t ht).trans ?_, ?_, ?_⟩
  · gcongr; exact le_mul_of_one_le_left hD.le (by simp)
  · filter_upwards [diff_ode hK hW ha v 0] with t hd ht
    rw [hd ht]; norm_num only [show (0:ℤ) ≠ -1 by decide, show (0:ℤ) ≠ 1 by decide,
      ite_false, add_zero, sub_zero]
    exact (pair_bound hK _ _ (bound _ t ht) (bound _ t ht)).trans hb
  · filter_upwards [conormal_approx hK ha E] with t h ht
    rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_conj]
    refine le_trans ?_ hb
    have ht' := bound (-1) t ht
    norm_num [X, diffRow, row_apply] at ht'
    have := norm_deriv_le_of_lipschitzWith hK t
    gcongr

end PolyaNeumann
end
