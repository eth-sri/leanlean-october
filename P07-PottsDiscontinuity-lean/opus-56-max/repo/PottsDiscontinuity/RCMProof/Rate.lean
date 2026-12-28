module

public import PottsDiscontinuity.Analysis.Identity44
public import PottsDiscontinuity.RC.Adapter
public import PottsDiscontinuity.Duality.FreeAssociation
public import PottsDiscontinuity.RCMProof.BetheRatio
public import PottsDiscontinuity.TorusExploration.FiniteTailBound
public import PottsDiscontinuity.TorusRC.FreeBoxes

/-! # The correlation length of the critical free random-cluster measure

On the `N × N` torus the probability of `r` vertical windings is `(Λ_r / Λ_0) ^ N` up to a factor
exponential in `N` which does not depend on `r`. Comparing with the two-point function and letting `r → ∞`
gives the exact rate. -/

@[expose] public section

open MeasureTheory Filter Topology PottsDiscontinuity.TorusRC PottsDiscontinuity.SixVertex PottsDiscontinuity.CorrLength

namespace PottsDiscontinuity.RCMProof

variable {q : Set.Ici (1 : ℝ)} (hq : 4 < q.val) {μ : Measure FK.LatticeConfiguration}
  (hμ : IsRCInfiniteVolumeLimit (FK.criticalParameters q).toP (FK.criticalParameters q).toQ 0 μ)

/-- Large even `r` makes additive constants irrelevant. -/
theorem le_of_forall_even {a b C : ℝ} (h : ∀ r : ℕ, Even r → 1 ≤ r → r * a ≤ C + r * b) : a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 hab)] at hn
  have := h (2 * (n + 1)) (even_two_mul _) (by omega)
  push_cast at this
  nlinarith

attribute [local instance] FK.configurationMeasurableSpace

theorem box_connection_eq (θ : FK.Parameters) (r : ℕ) (u v : FK.BoxVertex (0, 0) r) :
    (FK.boxProbabilityMeasure θ (0, 0) r).toMeasure.real (connectionEvent u.val v.val) =
      (FK.measure (FK.boxGraph (0, 0) r) θ (.free ∅)).real (FK.connectivityEvent _ u v) := by
  change (((FK.law (FK.boxGraph (0, 0) r) θ (.free ∅)).map (FK.boxConfiguration (0, 0) r)).toMeasure _).toReal = _
  rw [PMF.toMeasure_map_apply _ _ _ measurable_from_top (connectionEvent_isMeasurableSet _ _)]
  exact congrArg (fun E => ENNReal.toReal (PMF.toMeasure _ E)) (Set.ext fun A => boxConfiguration_connection_iff _ r A u v)

include hμ in
theorem exists_box_connection (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (h : t < μ.real (connectionEvent (0, 0) (n, n))) :
    ∃ m, ∃ h : n ≤ m, t < (FK.measure (FK.boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)).real
      (FK.connectivityEvent _ ⟨(0, 0), by simp [FK.mem_latticeBox]⟩ ⟨(n, n), by simp [FK.mem_latticeBox]; omega⟩) := by
  rw [Duality.free_limit_eq_selected _ μ hμ] at h
  have hw : Tendsto (fun r => FK.boxProbabilityMeasure (FK.criticalParameters q) (0, 0) r) atTop
      (𝓝 (Classical.choose (FK.freeBoxLimit_existsUnique (FK.criticalParameters q)))) :=
    (Classical.choose_spec (FK.freeBoxLimit_existsUnique _)).1 (fun _ => (0, 0)) (fun r => r)
      FK.origin_latticeBox_nested FK.origin_latticeBox_exhaustive
  obtain ⟨m, hm, hnm⟩ := ((open_probability_eventually_gt _ _ hw _ (connectionEvent_isOpen _ _) t ht h).and (eventually_ge_atTop n)).exists
  exact ⟨m, hnm, hm.trans_eq (box_connection_eq (FK.criticalParameters q) m ⟨(0, 0), by simp [FK.mem_latticeBox]⟩
    ⟨(n, n), by simp [FK.mem_latticeBox]; omega⟩)⟩

variable {R : ℝ} (hR : ∀ r : ℕ, Even r → 1 ≤ r → Tendsto (fun i : ℕ => Lambda (√(2 + √q.val)) (4 * i) r /
  Lambda (√(2 + √q.val)) (4 * i) 0) atTop (𝓝 (Real.exp (-r * R))))

include hq hR

omit hq in
theorem tendsto_log_ratio {r : ℕ} (hr : Even r) (hr1 : 1 ≤ r) : Tendsto (fun i : ℕ => Real.log (Lambda (√(2 + √q.val)) (4 * i) r /
    Lambda (√(2 + √q.val)) (4 * i) 0)) atTop (𝓝 (-r * R)) := by
  simpa [Function.comp_def] using (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp (hR r hr hr1)

include hμ

/-- The two-point function decays at least at the rate given by the transfer matrix. -/
theorem connection_le {n : ℕ} (hn : Odd n) :
    (1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2 * μ.real (connectionEvent (0, 0) (n, n)) ≤ Real.exp (-(2 * n * R)) := by
  have hq0 : 0 < q.val := by linarith
  have hc : (0 : ℝ) < (1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2 := by positivity
  by_contra! h
  rw [← div_lt_iff₀' hc] at h
  obtain ⟨t, ht, ht'⟩ := exists_between h
  obtain ⟨m, hnm, hm⟩ := exists_box_connection hμ n ((div_pos (Real.exp_pos _) hc).le.trans ht.le) ht'
  have hx := (div_lt_iff₀' hc).1 (ht.trans hm)
  set x := (1 / ((1 + q.val ^ 2) * (n + 1) ^ 2)) ^ 2 * (FK.measure (FK.boxGraph (0, 0) m) (torusRCFKParameters q) (.free ∅)).real _
  have hx0 := (Real.exp_pos _).trans hx
  refine absurd ((Real.lt_log_iff_exp_lt hx0).2 hx) (not_lt.2 (le_of_forall_even (C := 2 * n * Real.log (2 * q.val)) fun r hr hr1 => ?_))
  have hn0 := hn.pos
  have hlim : Tendsto (fun j : ℕ => (2 * Real.log q.val + Real.log (2 * q.val)) / ((2 * r : ℕ) * j : ℝ) + 2 * n * Real.log (2 * q.val) +
      2 * n * Real.log (Lambda (√(2 + √q.val)) (4 * (n * r * j)) r / Lambda (√(2 + √q.val)) (4 * (n * r * j)) 0)) atTop
      (𝓝 (0 + 2 * n * Real.log (2 * q.val) + 2 * n * (-r * R))) := by
    refine (Tendsto.add_const _ ?_).add (((tendsto_log_ratio hR hr hr1).comp (tendsto_id.const_mul_atTop' (by positivity))).const_mul _)
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine (ge_of_tendsto hlim ((eventually_ge_atTop (n + 1 + 2 * m)).mono fun j hj => ?_)).trans_eq (by ring)
  have hj0 : 0 < j := by omega
  have hN : Even (4 * (n * r * j)) := ⟨2 * (n * r * j), by ring⟩
  have hNp : 0 < 4 * (n * r * j) := by positivity
  have h₀ : j ≤ n * r * j := Nat.le_mul_of_pos_left j (by positivity)
  have h₁ : (n : ℤ) + 1 + 2 * m ≤ 2 * n * j := by
    have : (n : ℤ) + 1 + 2 * m ≤ j := by exact_mod_cast hj
    nlinarith [show (1 : ℤ) ≤ n by exact_mod_cast hn0]
  have h₂ := loops_probability_ge hN hNp q (by omega) (k := 2 * r * j) (r := r) (W := 4 * n * j) (c := 2 * n * j) hn hnm (by ring)
    (by push_cast; ring) ⟨2 * n * j, by ring⟩ ⟨n * j, by ring⟩ h₁ (by linarith) (by omega)
  have hr' : r ≤ 4 * (n * r * j) / 2 := by
    have : r * 1 ≤ r * (n * j) := Nat.mul_le_mul_left r (Nat.mul_pos hn0 hj0)
    have : r * (n * j) = n * r * j := by ring
    omega
  have h₃ := probability_le_sector_ratio hN hNp q hq hr' _ fun A hA => hA
  have hL₀ := Lambda_pos (c := √(2 + √q.val)) (by positivity) (Nat.zero_le (4 * (n * r * j) / 2))
  have hL := Lambda_pos (c := √(2 + √q.val)) (by positivity) hr'
  generalize Lambda (√(2 + √q.val)) (4 * (n * r * j)) r = l at *
  generalize Lambda (√(2 + √q.val)) (4 * (n * r * j)) 0 = l₀ at *
  have h₄ : x ^ (r * (2 * r * j)) ≤ q.val ^ 2 * ((2 * q.val) ^ (4 * (n * r * j) + 1) * (l / l₀) ^ (4 * (n * r * j))) := by
    rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (pow_pos hL₀ _)]
    refine (mul_le_mul_of_nonneg_right h₂ (pow_nonneg hL₀.le _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
  have h₅ := Real.log_le_log (pow_pos hx0 _) h₄
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow] at h₅
  push_cast at h₅ ⊢
  have hk : (0 : ℝ) < 2 * r * j := by positivity
  refine le_of_mul_le_mul_left (h₅.trans_eq' ?_ |>.trans_eq ?_) hk
  · ring
  · field_simp
    ring

/-- The inverse correlation length is the logarithmic rate of the transfer matrix. -/
theorem diagonal_rate : Tendsto (fun n : ℕ => -Real.log (μ.real (connectionEvent (0, 0) (diagonalSite n))) / n) atTop (𝓝 R) := by
  have hq0 : 0 < q.val := by linarith
  obtain ⟨ξ, h⟩ := RC.exists_rate (P := RC.ofFK (FK.criticalParameters q))
  simp only [← RC.real_connection hμ] at h
  have hD (n : ℕ) : 0 < μ.real (connectionEvent (0, 0) (diagonalSite n)) := (RC.dg_pos (n / 2)).trans_eq (RC.real_connection hμ _ _).symm
  have h₁ : R ≤ ξ := by
    have hn : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop := tendsto_atTop_mono (fun j => by change j ≤ _; omega) tendsto_id
    have h₁ := (h.comp (tendsto_id.const_mul_atTop' two_pos)).comp hn
    have h₂ := ((((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul 2).add
      (tendsto_const_nhds (x := Real.log (1 + q.val ^ 2)).div_atTop tendsto_natCast_atTop_atTop)).comp hn
    have h₃ := h₁.add h₂
    rw [mul_zero, add_zero, add_zero] at h₃
    refine ge_of_tendsto' h₃ fun j => ?_
    have h₄ := connection_le hq hμ hR (n := 2 * j + 1) ⟨j, rfl⟩
    have h₅ := hD (2 * (2 * j + 1))
    rw [show diagonalSite (2 * (2 * j + 1)) = (((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ)) by simp [diagonalSite]] at h₅
    have h₆ := (Real.log_le_iff_le_exp (mul_pos (by positivity) h₅)).2 h₄
    rw [Real.log_mul (by positivity) h₅.ne', Real.log_pow, one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at h₆
    simp only [Function.comp_apply, id_eq, pow_one,
      show diagonalSite (2 * (2 * j + 1)) = (((2 * j + 1 : ℕ) : ℤ), ((2 * j + 1 : ℕ) : ℤ)) by simp [diagonalSite]]
    push_cast at h₆ ⊢
    rw [show (1 : ℝ) * (2 * j + 1 + 1) + -1 = 2 * j + 1 by ring]
    have hj : (0 : ℝ) < 2 * j + 1 := by positivity
    generalize (2 * j + 1 : ℝ) = v at *
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hj)
    field_simp
    linarith
  have h₂ : ξ ≤ R := by
    refine le_of_forall_even (C := Real.log (2 * q.val) - Real.log (1 - (rcCriticalParameter q).val) + ξ) fun r hr hr1 => ?_
    have hp : 0 < 1 - (rcCriticalParameter q).val := sub_pos.2 (criticalParameter_lt_one q)
    have hN : Tendsto (fun i : ℕ => 4 * (i + 1)) atTop atTop := tendsto_atTop_mono (fun i => by change i ≤ _; omega) tendsto_id
    have h₁ := h.comp (tendsto_atTop_mono (f := id) (g := fun i : ℕ => 2 * (4 * (i + 1) - 1)) (fun i => by simp only [id]; omega) tendsto_id)
    have h₂ := (((tendsto_const_nhds (x := Real.log (2 * q.val))).add (tendsto_const_nhds (x := Real.log (2 * q.val)).div_atTop
      tendsto_natCast_atTop_atTop)).sub_const (Real.log (1 - (rcCriticalParameter q).val))).add
        (((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul (2 * r : ℝ)) |>.comp hN
    have h₃ : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have h₄ := le_of_tendsto_of_tendsto (((tendsto_log_ratio hR hr hr1).comp (tendsto_add_atTop_nat 1)))
      (h₂.sub ((h₁.mul (h₃.comp hN)).const_mul (r - 1 : ℝ))) ((eventually_ge_atTop r).mono fun i hi => ?_)
    · linarith
    have hNe : Even (4 * (i + 1)) := ⟨2 * (i + 1), by ring⟩
    have hNp : 0 < 4 * (i + 1) := by omega
    have h₅ := (sector_ratio_le_probability hNe hNp q hq (r := r) (by omega)).trans (mul_le_mul_of_nonneg_left
      (TorusExploration.windingTail_probability_le hNe hNe (by omega) (by omega) q μ hμ r hr1) (by
        have := Lambda_pos (c := √(2 + √q.val)) (by positivity) (Nat.zero_le (4 * (i + 1) / 2)); positivity))
    have hL₀ := Lambda_pos (c := √(2 + √q.val)) (by positivity) (Nat.zero_le (4 * (i + 1) / 2))
    have hL := Lambda_pos (c := √(2 + √q.val)) (by positivity) (show r ≤ 4 * (i + 1) / 2 by omega)
    have hD' := hD (2 * (4 * (i + 1) - 1))
    simp only [Function.comp_apply, pow_one]
    generalize Lambda (√(2 + √q.val)) (4 * (i + 1)) r = l at *
    generalize Lambda (√(2 + √q.val)) (4 * (i + 1)) 0 = l₀ at *
    generalize μ.real (connectionEvent (0, 0) (diagonalSite (2 * (4 * (i + 1) - 1)))) = D at *
    have hNR : ((2 * (4 * (i + 1) - 1) : ℕ) : ℝ) = 2 * ((4 * (i + 1) : ℕ) - 1) := by push_cast [show 1 ≤ 4 * (i + 1) by omega]; ring
    rw [hNR]
    have hN1 : (1 : ℝ) < (4 * (i + 1) : ℕ) := by exact_mod_cast (show 1 < 4 * (i + 1) by omega)
    generalize 4 * (i + 1) = N at *
    have h₆ : (l / l₀) ^ N ≤ (2 * q.val) ^ (N + 1) * ((N : ℝ) ^ (2 * r) / (1 - (rcCriticalParameter q).val) ^ N * √D ^ (r - 1)) := by
      rw [div_pow, div_le_iff₀ (pow_pos hL₀ _)]
      exact h₅.trans_eq (by ring)
    have h₇ := Real.log_le_log (by positivity) h₆
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div (x := (N : ℝ) ^ (2 * r)) (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_sqrt hD'.le] at h₇
    push_cast [hr1] at h₇
    have hN1' : (N : ℝ) - 1 ≠ 0 := by linarith
    refine le_of_mul_le_mul_left (h₇.trans_eq ?_) (show (0 : ℝ) < N by linarith)
    field_simp
    ring
  rwa [le_antisymm h₁ h₂]

omit hq hμ hR in
/-- The rate (1.2), with its positivity. -/
theorem rc_rate {q : ℝ} (hq : 4 < q) {lam : ℝ} (hlam : 0 < lam) (hcosh : Real.cosh lam = √q / 2) :
    ∃ S : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ k / k * Real.tanh (k * lam)) atTop (𝓝 S) ∧ 0 < lam + 2 * S ∧
      Tendsto (fun n : ℕ => -Real.log (RC.pr (RC.ofFK (FK.criticalParameters ⟨q, Set.mem_Ici.2 (by linarith)⟩)) (0, 0) (diagonalSite n)) / n) atTop
        (𝓝 (lam + 2 * S)) := by
  obtain ⟨S, -, hS, -, hpos, -⟩ := identity44 lam hlam
  have hμ := (RC.isRCInfiniteVolumeLimit_iff (P := RC.ofFK (FK.criticalParameters ⟨q, Set.mem_Ici.2 (by linarith)⟩)) (i := 0)).2 rfl
  refine ⟨S, hS, hpos, (diagonal_rate hq hμ fun r hr hr1 => ?_).congr fun n => by rw [RC.real_connection hμ]⟩
  obtain ⟨S', hS', h⟩ := Lambda_ratio_tendsto hq hr hr1
  rw [← hcosh, Real.arcosh_cosh hlam.le] at hS' h
  rwa [tendsto_nhds_unique hS hS']

end PottsDiscontinuity.RCMProof
