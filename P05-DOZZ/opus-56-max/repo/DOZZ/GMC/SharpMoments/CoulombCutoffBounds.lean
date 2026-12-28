module

public import DOZZ.GMC.SharpMoments.CoulombCutoffDefs
public import DOZZ.GMC.SharpMoments.SeibergWeight
public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel
public import DOZZ.Statements.FourPoint.FourPointSExp

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable (partition : GMCChartPartition) {t : ℝ} {N : ℕ} {m : ℝ} (a : Fin N → ℝ) {D Zs : ℝ}
  (e : Fin N → ℝ) {y L : ℝ} (α : Fin N → ℝ) {g : ℝ} (γ : ℝ) {ρs : ℝ} {x : ℂ} {δ R0 eg Ri : ℝ}
  (z : Fin N → ℂ) {r E : ℝ} (hm1 : 1 ≤ m) (hD : 0 < D) (αinf : ℝ) (htm : t ≤ m) (hL : 1 ≤ L)
  (hZs : 0 ≤ Zs) (hR0 : 0 ≤ R0) (hE : 0 ≤ E) (ha : ∀ j, L⁻¹ ≤ a j ∧ a j ≤ L) (hρs : 0 < ρs)
  (hx : x ≠ 0) (hδ : 0 < δ) (hg : L⁻¹ ≤ g ∧ g ≤ L) (hδ1 : δ ≤ 1) (hρs1 : ρs ≤ 1) (hRi : 1 ≤ Ri)
  (he : ∀ j, |e j| ≤ E) (heg : |eg| ≤ E)

include hx

/-- The single-chart weight is at most the sum of bounds for the two chart weights, each needed
only where the corresponding partition function does not vanish. -/
theorem coulombCutoffBound_weight_le {A B : ℝ≥0∞} (hf : partition.finiteWeight x ≠ 0 → coulombCutoffFiniteWeight γ α z αinf r x ≤ A) (hi : partition.infinityWeight x⁻¹ ≠ 0 →
      coulombCutoffInfinityWeight γ α z αinf r x⁻¹ ≤ B) :
    coulombCutoffWeight partition γ α z αinf r x ≤ A + B := by
  obtain ⟨h1, h2⟩ :=  show (partition.finiteWeight x : ℝ≥0∞) ≤ 1 ∧ (partition.infinityWeight x⁻¹ : ℝ≥0∞) ≤ 1 by
      have h :  partition.finiteWeight x  + (partition.infinityWeight x⁻¹ : ℝ≥0∞) = 1 := by
        exact_mod_cast partition.sum_one x hx
      grind [le_self_add, le_add_self] 
  refine add_le_add ?_ ?_
  · by_cases h0 : partition.finiteWeight x = 0
    · simp_all
    · exact (mul_le_mul' h1 (hf h0)).trans_eq (one_mul _)
  · by_cases h0 : partition.infinityWeight x⁻¹ = 0
    · simp_all
    · exact (mul_le_mul' h2 (hi h0)).trans_eq (one_mul _)

/-- The inverted-chart root base in the original variable. -/
theorem coulombCutoffBound_inv_root_base {z : ℂ} :
    normPlus x⁻¹ / (‖1 - z * x⁻¹‖ + δ) = normPlus x / (‖x - z‖ + δ * ‖x‖) := by
  have hn  := norm_pos_iff.mpr hx
  rw [normPlus_inv_identity hx, show ‖1 - z * x⁻¹‖ = ‖x - z‖ / ‖x‖ by
      rw [← norm_div]
      field_simp, div_add' _ _ _ hn.ne', div_div_div_cancel_right₀ hn.ne']

/-- The inverted-chart base at infinity in the original variable. -/
theorem coulombCutoffBound_inv_infty_base :
    normPlus x⁻¹ / (‖x⁻¹‖ + δ) = normPlus x / (1 + δ * ‖x‖) := by
  rw [normPlus_inv_identity hx, show ‖x⁻¹‖ + δ = (1 + δ * ‖x‖) / ‖x‖ by
      rw [norm_inv]
      field_simp, div_div_div_cancel_right₀ (by positivity)]

/-- The inverted-chart weight at `x⁻¹` in the original variable `x`. -/
theorem coulombCutoffBound_infinityWeight_inv :
    coulombCutoffInfinityWeight γ α z αinf r x⁻¹ =
      (∏ k, ENNReal.rpow
          (ENNReal.ofReal (normPlus x / (‖x - z k‖ + Real.exp (-r) * ‖x‖))) (γ * α k)) *
        ENNReal.rpow (ENNReal.ofReal (normPlus x / (1 + Real.exp (-r) * ‖x‖))) (γ * αinf) := by
  grind [coulombCutoffInfinityWeight, coulombCutoffBound_inv_infty_base, coulombCutoffBound_inv_root_base]

omit hx

include hL

/-- A single power with base in `[L⁻¹, L]` and exponent of size at most `E`. -/
theorem coulombCutoffBound_rpow_le {e : ℝ} (hy1 : L⁻¹ ≤ y) (hy2 : y ≤ L) (he : |e| ≤ E) : ENNReal.rpow (ENNReal.ofReal y) e ≤ ENNReal.ofReal (L ^ E) :=
  (ennreal_rpow_ofReal_le_of_mem_Icc hL hy1 hy2 e).trans
    (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL he))

include hE

/-- A product over a subset of `Fin N` of powers with bases in `[L⁻¹, L]`. -/
theorem coulombCutoffBound_prod_le (s : Finset (Fin N)) (h : ∀ j ∈ s, L⁻¹ ≤ a j ∧ a j ≤ L) (he : ∀ j ∈ s, |e j| ≤ E) :
    ∏ j ∈ s, ENNReal.rpow (ENNReal.ofReal (a j)) (e j) ≤
      ENNReal.ofReal (L ^ (N * E)) := by
  refine (coulombWeight_prod_le s hL a e h).trans (ENNReal.ofReal_le_ofReal ?_)
  refine Real.rpow_le_rpow_of_exponent_le hL ?_
  calc _ ≤ s.card * E := (Finset.sum_le_sum he).trans_eq (by simp)
    _ ≤ N * E := by
      refine mul_le_mul_of_nonneg_right ?_ hE
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin N)

include ha hg he heg

/-- A product of bounded powers times the factor at infinity: upper bound. -/
theorem coulombCutoffBound_form_le :
    (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg ≤
      ENNReal.ofReal (L ^ (N * E + E)) := (mul_le_mul' (coulombCutoffBound_prod_le a e hL hE Finset.univ (fun j _ => ha j) fun j _ => he j) (coulombCutoffBound_rpow_le hL hg.1 hg.2 heg)).trans_eq (coulombWeight_ofReal_rpow_mul (by positivity))

omit hE

/-- A product of bounded powers times the factor at infinity: lower bound. -/
theorem coulombCutoffBound_form_ge :
    ENNReal.ofReal (L ^ (-(N * E + E))) ≤
      (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg := by
  calc _
      = ENNReal.ofReal (L ^ (-(N * E))) * ENNReal.ofReal (L ^ (-E)) := by
        grind [coulombWeight_ofReal_rpow_mul, neg_add]
    _ ≤ _ := mul_le_mul' (by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (coulombWeight_prod_ge Finset.univ hL a e fun j _ => ha j)
      refine Real.rpow_le_rpow_of_exponent_le hL ?_
      rw [neg_le_neg_iff]
      exact (Finset.sum_le_sum fun j _ => he j).trans_eq (by simp))
        ((ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg heg))).trans
           (ennreal_ofReal_le_rpow_ofReal_of_mem_Icc hL hg.1 hg.2 eg))

omit ha

include hE hD in
/-- A product of bounded powers times the factor at infinity, with one root factor singled out:
the root factor contributes the softened root singularity. -/
theorem coulombCutoffBound_rootForm_le {c : ℝ} {k : Fin N} (hak : a k = c / D) (hc : L⁻¹ ≤ c ∧ c ≤ L) (ha : ∀ j, j ≠ k → L⁻¹ ≤ a j ∧ a j ≤ L) :
    (∏ j, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) * ENNReal.rpow (ENNReal.ofReal g) eg ≤
      ENNReal.ofReal (L ^ (N * E + E + E)) * ENNReal.rpow (ENNReal.ofReal D) (-e k) := by
  have hLpos  := lt_of_lt_of_le one_pos hL
  have hP : ∏ j ∈ Finset.univ.erase k, ENNReal.rpow .. ≤
      ENNReal.ofReal _ :=
    coulombCutoffBound_prod_le a e hL hE _ (fun j hj => ha j (Finset.ne_of_mem_erase hj)) fun j _ => he j
  have hC := coulombCutoffBound_rpow_le hL hc.1 hc.2 (he k)
  have hG := coulombCutoffBound_rpow_le hL hg.1 hg.2 heg
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hak,
    (fun e => coulombWeight_rpow_ofReal_div hD e (lt_of_lt_of_le (inv_pos.mpr hLpos) hc.1))]
  generalize ENNReal.rpow _ (-e k) = R
  calc _ = (ENNReal.rpow (ENNReal.ofReal c) (e k) *
          (∏ j ∈ Finset.univ.erase k, ENNReal.rpow (ENNReal.ofReal (a j)) (e j)) *
            ENNReal.rpow (ENNReal.ofReal g) eg) * R := by ring
    _ ≤ (ENNReal.ofReal (L ^ E) * ENNReal.ofReal (L ^ (N * E)) *
          ENNReal.ofReal (L ^ E)) * R := by gcongr
    _ = (ENNReal.ofReal (L ^ (N * E)) * ENNReal.ofReal (L ^ E) *
          ENNReal.ofReal (L ^ E)) * R := by ring
    _ = _ := by simp [coulombWeight_ofReal_rpow_mul hLpos]

omit hL hg he heg

/-- The softening `e^{-r}` for `r ≥ 0` lies in `(0, 1]`. -/
theorem coulombCutoffBound_exp_neg_mem (hr : 0 ≤ r) :
    0 < Real.exp (-r) ∧ Real.exp (-r) ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)⟩

/-- Each root has norm at most the sum of the norms. -/
theorem coulombCutoffBound_norm_le {N : ℕ} {z : Fin N → ℂ} {Zs : ℝ} (hz : ∑ j, ‖z j‖ ≤ Zs)
    (j : Fin N) : ‖z j‖ ≤ Zs :=
  (Finset.single_le_sum  (fun i _ => norm_nonneg _)
    (Finset.mem_univ j)).trans hz

include hρs1 in
/-- A point near the root `z k` is at distance between `ρs` and `2 Zs + 1` from every other
root. -/
theorem coulombCutoffBound_root_dist {zj zk : ℂ} (hzj : ‖zj‖ ≤ Zs) (hsep : 2 * ρs ≤ ‖zj - zk‖) (hd : ‖x - zk‖ < ρs) (hzk : ‖zk‖ ≤ Zs) :
    ρs ≤ ‖x - zj‖ ∧ ‖x - zj‖ ≤ 2 * Zs + 1 := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub zj x zk
  rw [norm_sub_rev zj x] at h1
  have h2 := norm_sub_le x zj
  have h3 := norm_sub_norm_le x zk
  grind

include hD in
/-- The root factor: the power of the softened distance is the singular power. -/
theorem coulombCutoffBound_root_rpow (a : ℝ) :
    ENNReal.rpow (ENNReal.ofReal D) (-(γ * a)) = ENNReal.ofReal (D ^ (-γ * a)) := by
  grind [coulombWeight_rpow_ofReal, neg_mul]

include hL in
/-- A point `y ≥ 1` below `L ≥ 1` lies in `[L⁻¹, L]`. -/
theorem coulombCutoffBound_mem_of_one_le (hy1 : 1 ≤ y) (hyL : y ≤ L) :
    L⁻¹ ≤ y ∧ y ≤ L :=
  ⟨(inv_le_one_of_one_le₀ hL).trans hy1, hyL⟩

/-- Enlarging `L` enlarges the interval `[L⁻¹, L]`. -/
theorem coulombCutoffBound_mem_mono {L' : ℝ} (hL : 0 < L) (hLL' : L ≤ L') (h : L⁻¹ ≤ y ∧ y ≤ L) : L'⁻¹ ≤ y ∧ y ≤ L' :=
  ⟨(inv_anti₀ hL hLL').trans h.1, h.2.trans hLL'⟩

include hm1 htm hδ hδ1 in
/-- The base at infinity of the inverted chart lies between `1/2` and `normPlus`. -/
theorem coulombCutoffBound_infty_base_mem (ht0 : 0 ≤ t) : 2⁻¹ ≤ m / (1 + δ * t) ∧ m / (1 + δ * t) ≤ m := by
  have hδt  := mul_le_of_le_one_left ht0 hδ1
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  bound

include hm1 htm hδ hRi in
/-- The numerator constant of the root factor in the inverted chart. -/
theorem coulombCutoffBound_root_numer {d M : ℝ} (hmM : m ≤ M) (hd : 0 ≤ d) (ht : Ri⁻¹ ≤ t) :
    1 ≤ m * (d + δ) / (d + δ * t) ∧ m * (d + δ) / (d + δ * t) ≤ M * Ri := by
  have hRipos  := lt_of_lt_of_le one_pos hRi
  have ht0  := lt_of_lt_of_le (inv_pos.mpr hRipos) ht
  have hRit : 1 ≤ Ri * t := (mul_inv_cancel₀ hRipos.ne').symm.trans_le (mul_le_mul_of_nonneg_left ht hRipos.le)
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : d + δ ≤ Ri * (d + δ * t) := by
      nlinarith
    nlinarith

/-- Quotient bounds for the exterior: `t` against a point within `Zs` of `t` and `2 t + Zs`. -/
theorem coulombCutoffBound_ext_quot {v : ℝ} (ht : 2 * Zs ≤ t) (ht0 : 0 < t) (hv1 : t - Zs ≤ v) (hv2 : v ≤ 2 * t + Zs) :
    (5 / 2)⁻¹ ≤ t / v ∧ t / v ≤ 5 / 2 := by
  constructor
  · rw [le_div_iff₀ (by linarith), show (5 / 2 : ℝ)⁻¹ = 2 / 5 by norm_num]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith

include hδ hδ1 in
/-- The factor at infinity of the inverted chart in the exterior. -/
theorem coulombCutoffBound_exterior_last {e : ℝ} (ht : 1 ≤ t) (he : |e| ≤ E) :
    ENNReal.rpow (ENNReal.ofReal (t / (1 + δ * t))) e ≤
      ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (t ^ max e 0) := by
  obtain ⟨hy1, hy2⟩ := coulombCutoffBound_infty_base_mem ht le_rfl hδ hδ1 (lt_of_lt_of_le one_pos ht).le
  have hy0  :=
    lt_of_lt_of_le (inv_pos.mpr two_pos) hy1
  rw [ fun e => coulombWeight_rpow_ofReal e hy0 , ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total 0 e with he0 | he0
  · rw [max_eq_left he0]
    exact (Real.rpow_le_rpow hy0.le hy2 he0).trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (Real.one_le_rpow one_le_two ((abs_nonneg e).trans he)) (by positivity)))
  · rw [max_eq_right he0, Real.rpow_zero, mul_one]
    exact ((Real.rpow_le_rpow_of_nonpos (by norm_num) hy1 he0).trans_eq (by grind [Real.inv_rpow, Real.rpow_neg])).trans (Real.rpow_le_rpow_of_exponent_le one_le_two
 ((neg_le_abs e).trans he))

include hR0 in
/-- The norm on the fixed exterior disk. -/
theorem coulombCutoffBound_ball_norm (hx : x ∈ Metric.ball ( (R0 + 1 : ℝ)  : ℂ) (1 / 8)) :
    R0 + 7 / 8 < ‖x‖ ∧ ‖x‖ < R0 + 9 / 8 := by
  grind [Metric.mem_ball, dist_eq_norm, norm_sub_norm_le, Complex.norm_real, Real.norm_of_nonneg, norm_sub_rev]

include hx in
/-- On the support of the inverted partition function, a bound on `‖x⁻¹‖` is a lower bound on
`‖x‖`. -/
theorem coulombCutoffBound_le_norm_of_inv (hRi : 0 < Ri) (h : ‖x⁻¹‖ ≤ Ri) : Ri⁻¹ ≤ ‖x‖ := by
  rw [norm_inv] at h
  exact (inv_le_comm₀ (norm_pos_iff.mpr hx) hRi).1 h

include hE hZs

include hρs1 hRi hρs in
/-- Near a finite root the single-chart weight is the softened root singularity times a bounded
factor, uniformly over bounded parameters. -/
theorem coulombCutoffWeight_le_root (hsupp : ∀ u, partition.infinityWeight u ≠ 0 → ‖u‖ ≤ Ri) :
    ∃ C , 0 ≤ C ∧ ∀ γ α z αinf r (k : Fin N)
      x, 0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      (∀ j, j ≠ k → 2 * ρs ≤ ‖z j - z k‖) → x ∈ Metric.ball (z k) ρs → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤
        ENNReal.ofReal C * ENNReal.ofReal ((‖x - z k‖ + Real.exp (-r)) ^ (-γ * α k)) := by
  obtain ⟨L, hLρ, hL3, hLRi⟩ := (show ∃ L , Zs + 1 ≤ L * ρs ∧ 3 * Zs + 3 ≤ L ∧ (Zs + 1) * Ri ≤ L by
      refine ⟨(3 * Zs + 3) * Ri / ρs, ?_, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hρs.ne']
        nlinarith
      · rw [le_div_iff₀ hρs]
        bound
      · rw [le_div_iff₀ hρs]
        have hZ1 : 0 ≤ Zs + 1 := by positivity
        have hRi0 : 0 ≤ Ri := by positivity
        linarith only [mul_nonneg hZ1 hRi0, mul_nonneg (mul_nonneg hZ1 hRi0) (sub_nonneg.2 hρs1)])
  have hLpos : 0 < L := by linarith
  refine ⟨L ^ (N * E + E + E) + L ^ (N * E + E + E), by positivity, ?_⟩
  intro γ α z αinf r k x hr hz hα hαinf hsep hx hx0
  have key := coulombCutoffBound_weight_le (r := r) partition α γ z αinf hx0 (fun _ => (show coulombCutoffFiniteWeight γ α z αinf r x ≤ ENNReal.ofReal (L ^ ((N : ℝ) * E + E + E)) * ENNReal.ofReal _ by
      have hL2 : 2 * Zs + 2 ≤ L := (by linarith)
      have hzj := coulombCutoffBound_norm_le hz
      have hd : ‖x - z k‖ < ρs := by grind [Metric.mem_ball, dist_eq_norm]
      have hm1 : 1 ≤ normPlus x := le_max_left _ _
      have hmM : normPlus x ≤ Zs + 1 := max_le (by linarith) (by
          grind [norm_sub_norm_le])
      obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
      have hL1 : 1 ≤ L := by linarith
      have hDk : 0 < ‖x - z k‖ + Real.exp (-r) := by positivity
      have hc  :=
        coulombCutoffBound_mem_of_one_le hL1 hm1 (by linarith)
      rw [← coulombCutoffBound_root_rpow γ hDk _]
      exact coulombCutoffBound_rootForm_le _ _ hDk hL1 hE hc hα hαinf rfl hc (by
          intro j hj
          obtain ⟨h1, h3⟩ := coulombCutoffBound_root_dist hρs1 (hzj j) (hsep j hj) hd (hzj k)
          exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM hLρ (by linarith) (by linarith) hL2))) fun h => (show coulombCutoffInfinityWeight γ α z αinf r _ ≤ ENNReal.ofReal (L ^ ((N : ℝ) * E + E + E)) * ENNReal.ofReal _ by
      have ht0  := lt_of_lt_of_le (by positivity) (coulombCutoffBound_le_norm_of_inv hx0 (by positivity) (hsupp _ h))
      have hzj := coulombCutoffBound_norm_le hz
      have hd : ‖x - z k‖ < ρs := by grind [Metric.mem_ball, dist_eq_norm]
      have hm1 : 1 ≤ normPlus x := le_max_left _ _
      have htm : ‖x‖ ≤ normPlus x := le_max_right _ _
      have hmM : normPlus x ≤ Zs + 1 := max_le (by linarith) (by
          grind [norm_sub_norm_le])
      obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
      have hδt  := mul_le_of_le_one_left ht0.le hδ1
      have hδt0  := mul_pos hδ ht0
      have hL1 : 1 ≤ L := by linarith
      have hDk : 0 < ‖x - z k‖ + Real.exp (-r) := by positivity
      obtain ⟨hc1, hc2⟩ := coulombCutoffBound_root_numer (d := ‖x - z k‖) (δ := Real.exp _) hm1 htm hδ hRi hmM (norm_nonneg _) (coulombCutoffBound_le_norm_of_inv hx0 (by positivity) (hsupp _ h))
      obtain ⟨hg1, hg2⟩ := coulombCutoffBound_infty_base_mem hm1 htm hδ hδ1 ht0.le
      rw [coulombCutoffBound_infinityWeight_inv (r := r) α γ z αinf (norm_pos_iff.mp ht0), ← coulombCutoffBound_root_rpow γ hDk _]
      exact coulombCutoffBound_rootForm_le _ _ hDk hL1 hE ⟨(inv_anti₀ two_pos (by linarith)).trans hg1, by linarith⟩ hα hαinf (by field_simp) (coulombCutoffBound_mem_of_one_le hL1 hc1 (hc2.trans hLRi)) (by
          intro j hj
          obtain ⟨h1, h3⟩ := coulombCutoffBound_root_dist hρs1 (hzj j) (hsep j hj) hd (hzj k)
          exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM hLρ (by linarith) (by linarith) hL3))
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)] at key
  assumption

include hρs1 hR0 hρs in
/-- Away from the roots, on a bounded set, the single-chart weight is bounded. -/
theorem coulombCutoffWeight_le_bulk :
    ∃ C , 0 ≤ C ∧ ∀ γ (α : Fin N → ℝ) z αinf r x,
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E →
      ‖x‖ ≤ R0 → (∀ k, ρs ≤ ‖x - z k‖) → x ≠ 0 →
      coulombCutoffWeight partition γ α z αinf r x ≤ ENNReal.ofReal C := by
  obtain ⟨L, hLρ, hLB⟩ :=  show ∃ L , 1 + R0 ≤ L * ρs ∧ 2 * R0 + Zs + 2 ≤ L by
      refine ⟨(2 * R0 + Zs + 2) / ρs, ?_, ?_⟩
      · rw [div_mul_cancel₀ _ hρs.ne']
        linarith
      bound 
  have hLpos : 0 < L := by linarith
  refine ⟨L ^ (N * E + E) + L ^ (N * E + E), by positivity, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hxR hxz hx0
  have key := coulombCutoffBound_weight_le (r := r) partition α γ z αinf hx0 (fun _ =>  show coulombCutoffFiniteWeight γ α z αinf r x ≤ ENNReal.ofReal (L ^ ((N : ℝ) * E + E)) by
      have hzj := coulombCutoffBound_norm_le hz
      have hm1 : 1 ≤ normPlus x := le_max_left ..
      have hmM : normPlus x ≤ 1 + R0 := max_le (by linarith) (by linarith)
      obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
      exact coulombCutoffBound_form_le _ _ (by linarith) hE (by
          intro j
          have h3 : ‖x - z j‖ ≤ R0 + Zs := by
            grind [norm_sub_le]
          exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM hLρ (by grind) (by linarith) hLB) (coulombCutoffBound_mem_of_one_le (by linarith) hm1 (by linarith)) hα hαinf ) fun _ =>  show coulombCutoffInfinityWeight γ α z αinf r _ ≤ ENNReal.ofReal _ by
      have hzj := coulombCutoffBound_norm_le hz
      have ht0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hm1 : 1 ≤ normPlus x := le_max_left ..
      have hmM : normPlus x ≤ 1 + R0 := max_le (by linarith) (by linarith)
      obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
      have hδt  := mul_le_of_le_one_left ht0.le hδ1
      have hδt0  := mul_pos hδ ht0
      have hL2 : 2 ≤ L := by linarith
      obtain ⟨hg1, hg2⟩ := coulombCutoffBound_infty_base_mem hm1 (le_max_right ..) hδ hδ1 ht0.le
      rw [coulombCutoffBound_infinityWeight_inv (r := r) α γ z αinf hx0]
      exact coulombCutoffBound_form_le _ _ (by linarith) hE (by
          intro j
          have h3 : ‖x - z j‖ ≤ R0 + Zs := by
            grind [norm_sub_le]
          exact coulombWeight_quot_bounds hρs hρs1 hm1 hmM hLρ (by grind) (by linarith) hLB) ⟨(inv_anti₀ two_pos hL2).trans hg1, by linarith⟩ hα hαinf 
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at key
  assumption

/-- Far out the single-chart weight is at most a constant times the power at infinity. -/
theorem coulombCutoffWeight_le_exterior (hR0 : 2 * Zs + 2 ≤ R0) (hsuppf : ∀ x, partition.finiteWeight x ≠ 0 → ‖x‖ < R0) :
    ∃ C , 0 ≤ C ∧ ∀ γ (α : Fin N → ℝ) z αinf r x,
      0 ≤ r → ∑ j, ‖z j‖ ≤ Zs → (∀ j, |γ * α j| ≤ E) → |γ * αinf| ≤ E → R0 ≤ ‖x‖ →
      coulombCutoffWeight partition γ α z αinf r x ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0) := by
  refine ⟨(5 / 2) ^ (N * E) * 2 ^ E, by positivity, ?_⟩
  intro γ α z αinf r x hr hz hα hαinf hxR
  have key := coulombCutoffBound_weight_le (r := r) (A := 0) (B := ENNReal.ofReal ((5 / 2 : ℝ) ^ ((N : ℝ) * E)) *
      (ENNReal.ofReal (2 ^ E) * ENNReal.ofReal (‖x‖ ^ max (γ * αinf) 0))) partition α γ z αinf (norm_pos_iff.mp (by linarith)) (fun h => absurd (hsuppf x h) (not_lt.2 hxR)) fun _ => (by
      have hzj := coulombCutoffBound_norm_le hz
      have ht0 : 0 < ‖x‖ := by linarith
      have hx0  := norm_pos_iff.mp ht0
      have hnp : normPlus x = _ := max_eq_right (by linarith)
      obtain ⟨hδ, hδ1⟩ := coulombCutoffBound_exp_neg_mem hr
      have hδt  := mul_le_of_le_one_left ht0.le hδ1
      have hδt0  := mul_pos hδ ht0
      have ha j : ((5 / 2 : ℝ))⁻¹ ≤ ‖x‖ / (‖x - z j‖ + Real.exp (-r) * ‖x‖) ∧
          ‖x‖ / (‖x - z j‖ + Real.exp (-r) * ‖x‖) ≤ 5 / 2 := by
        have h1 := norm_sub_norm_le x (z j)
        have h2 := norm_sub_le x (z j)
        exact coulombCutoffBound_ext_quot (Zs := Zs) (by linarith) ht0
          (by grind)
          (by grind)
      rw [coulombCutoffBound_infinityWeight_inv (r := r) α γ z αinf hx0, hnp]
      exact mul_le_mul' (coulombCutoffBound_prod_le _ _ (by norm_num) hE Finset.univ (fun j _ => ha j) fun j _ => hα j)
        (coulombCutoffBound_exterior_last hδ hδ1 (by linarith) hαinf))
  rw [zero_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at key
  assumption

end DOZZ.Proofs
