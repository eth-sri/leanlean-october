module

public import AnalyticESC.Main.Example

@[expose] public section

namespace AnalyticESC

open Set Metric Filter Topology MeasureTheory
open Challenge (exampleMaps)

def wordCylinder {N : ℕ} (w : List (Fin N)) : Set (ℕ → Fin N) :=
  {ω | ∀ k : Fin w.length, ω k = w[k]}

namespace IFS

variable {N : ℕ} {ε : ℝ} (Φ : IFS N ε)

noncomputable def supDeriv (w : List (Fin N)) : ℝ := ⨆ x : I, ‖deriv (Φ.comp w) x‖

theorem pressureSum_eq (t : ℝ) (n : ℕ) :
    Φ.pressureSum t n = ∑ w : Fin n → Fin N, Φ.supDeriv (List.ofFn w) ^ t := rfl

theorem measurable_natProj : Measurable Φ.natProj := Φ.continuous_natProj.measurable

theorem sum_measureReal_wordCylinder (ν : Measure (ℕ → Fin N)) [IsFiniteMeasure ν] (n : ℕ)
    (S : Finset (Fin n → Fin N)) :
    ∑ v ∈ S, ν.real (wordCylinder (List.ofFn v)) = ν.real ((fun (ω : ℕ → Fin N) (k : Fin n) => ω k) ⁻¹' ↑S) := by
  have hpre : Measurable fun (ω : ℕ → Fin N) (k : Fin n) => ω k := Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)
  rw [← map_measureReal_apply hpre .of_discrete, ← sum_measureReal_singleton]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [show wordCylinder (List.ofFn v) = (fun (ω : ℕ → Fin N) (k : Fin n) => ω k) ⁻¹' {v} from Set.ext fun ω => by
      simp only [wordCylinder, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff]
      exact ⟨fun h k => by simpa using h ⟨k, by simp⟩, fun h k => by simpa using h ⟨k, by simpa using k.2⟩⟩,
    map_measureReal_apply hpre .of_discrete]

theorem sum_measureReal_wordCylinder_univ (ν : Measure (ℕ → Fin N)) [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ v : Fin n → Fin N, ν.real (wordCylinder (List.ofFn v)) = 1 := by
  rw [sum_measureReal_wordCylinder, Finset.coe_univ, preimage_univ, probReal_univ]

theorem norm_deriv_le_supDeriv (w : List (Fin N)) {x : ℝ} (hx : x ∈ I) :
    ‖deriv (Φ.comp w) x‖ ≤ Φ.supDeriv w :=
  le_ciSup (f := fun x : I => ‖deriv (Φ.comp w) ((x : ℝ) : ℂ)‖)
    ⟨Φ.cmax ^ w.length, by rintro _ ⟨y, rfl⟩; exact Φ.norm_deriv_comp_le w (Φ.cl y.2)⟩ ⟨x, hx⟩

theorem supDeriv_le (w : List (Fin N)) : Φ.supDeriv w ≤ Φ.cmax ^ w.length :=
  ciSup_le fun x => Φ.norm_deriv_comp_le w (Φ.cl x.2)

theorem cmin_pow_le_supDeriv (w : List (Fin N)) : Φ.cmin ^ w.length ≤ Φ.supDeriv w :=
  (Φ.cmin_pow_le_norm_deriv_comp w (Φ.cl (left_mem_Icc.2 zero_le_one))).trans
    (Φ.norm_deriv_le_supDeriv w (left_mem_Icc.2 zero_le_one))

theorem supDeriv_pos (hN : 0 < N) (w : List (Fin N)) : 0 < Φ.supDeriv w :=
  (pow_pos (Φ.cmin_pos hN) _).trans_le (Φ.cmin_pow_le_supDeriv w)

theorem exists_pressure_zero (hN : 0 < N) :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ t, Tendsto (fun n : ℕ => Real.log (Φ.pressureSum t n) / n) atTop (𝓝 0) ↔ t = s := by
  have hcmin := Φ.cmin_pos hN
  have hcmax : 0 < Φ.cmax := hcmin.trans_le (Φ.cmin_le_cmax hN)
  set lmin := Real.log Φ.cmin; set lmax := Real.log Φ.cmax
  have hlmax : lmax < 0 := Real.log_neg hcmax Φ.cmax_lt_one
  have hlmin : lmin ≤ lmax := Real.log_le_log hcmin (Φ.cmin_le_cmax hN)
  have hPpos : ∀ t n, 0 < Φ.pressureSum t n := fun t n =>
    Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (Φ.supDeriv_pos hN _) t) ⟨fun _ => ⟨0, hN⟩, Finset.mem_univ _⟩
  have hP0_ge : ∀ n, 0 ≤ Real.log (Φ.pressureSum 0 n) := fun n =>
    Real.log_nonneg (by simpa [Φ.pressureSum_eq] using one_le_pow₀ (by exact_mod_cast hN : (1 : ℝ) ≤ N))
  have hlog_add : ∀ t {h : ℝ}, 0 ≤ h → ∀ n,
      Real.log (Φ.pressureSum t n) + n * (h * lmin) ≤ Real.log (Φ.pressureSum (t + h) n) ∧
        Real.log (Φ.pressureSum (t + h) n) ≤ Real.log (Φ.pressureSum t n) + n * (h * lmax) := fun t {h} hh n => by
    have hlog : ∀ {c : ℝ}, 0 < c → Real.log (Φ.pressureSum t n * (c ^ n) ^ h) = Real.log (Φ.pressureSum t n) + n * (h * Real.log c) := fun {c} hc => by
      rw [Real.log_mul (hPpos t n).ne' (by positivity), Real.log_rpow (pow_pos hc n), Real.log_pow]; ring
    have hEq : Φ.pressureSum (t + h) n = ∑ v : Fin n → Fin N, Φ.supDeriv (List.ofFn v) ^ t * Φ.supDeriv (List.ofFn v) ^ h :=
      Finset.sum_congr rfl fun v _ => Real.rpow_add (Φ.supDeriv_pos hN _) _ _
    rw [← hlog hcmin, ← hlog hcmax]
    refine ⟨Real.log_le_log (mul_pos (hPpos t n) (by positivity)) ?_, Real.log_le_log (hPpos (t + h) n) ?_⟩ <;>
      rw [hEq, Φ.pressureSum_eq, Finset.sum_mul] <;>
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hh) (Real.rpow_nonneg (Φ.supDeriv_pos hN _).le _)
    · positivity
    · simpa using Φ.cmin_pow_le_supDeriv (List.ofFn v)
    · exact (Φ.supDeriv_pos hN _).le
    · simpa using Φ.supDeriv_le (List.ofFn v)
  set a : ℝ → ℕ → ℝ := fun t n => Real.log (Φ.pressureSum t n) / n
  set P : ℝ → ℝ := fun t => limUnder atTop (a t)
  have hP : ∀ t, 0 ≤ t → Tendsto (a t) atTop (𝓝 (P t)) := fun t ht => tendsto_nhds_limUnder <| by
    have hsub : Subadditive fun n => Real.log (Φ.pressureSum t n) := fun m n => by
      rw [← Real.log_mul (hPpos t m).ne' (hPpos t n).ne']
      refine Real.log_le_log (hPpos t _) ?_
      rw [Φ.pressureSum_eq, Φ.pressureSum_eq, Φ.pressureSum_eq, Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (Fin.appendEquiv m n).sum_comp]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [show Fin.appendEquiv m n p = Fin.append p.1 p.2 from funext (Fin.appendEquiv_apply m n p),
        List.ofFn_fin_append, ← Real.mul_rpow (Φ.supDeriv_pos hN _).le (Φ.supDeriv_pos hN _).le]
      exact Real.rpow_le_rpow (Φ.supDeriv_pos hN _).le (ciSup_le fun x => by
        have hu := Φ.norm_deriv_le_supDeriv (List.ofFn p.1) (Φ.re_comp_mem_I (List.ofFn p.2) x.2)
        rw [Φ.deriv_comp_append _ _ (Φ.cl x.2), norm_mul, Φ.comp_ofReal _ x.2]
        exact mul_le_mul hu (Φ.norm_deriv_le_supDeriv _ x.2) (norm_nonneg _) ((norm_nonneg _).trans hu)) ht
    refine ⟨hsub.lim, hsub.tendsto_lim ⟨t * lmin, ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, div_zero]; exact mul_nonpos_of_nonneg_of_nonpos ht (hlmin.trans_lt hlmax).le
    · have h1 := (hlog_add 0 ht n).1; rw [zero_add] at h1
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']; nlinarith [hP0_ge n]
  have hmono : ∀ t h, 0 ≤ t → 0 ≤ h → P t + h * lmin ≤ P (t + h) ∧ P (t + h) ≤ P t + h * lmax := fun t h ht hh => by
    have hev : ∀ᶠ n : ℕ in atTop, a t n + h * lmin ≤ a (t + h) n ∧ a (t + h) n ≤ a t n + h * lmax :=
      (eventually_ge_atTop 1).mono fun n hn => by
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        obtain ⟨h1, h2⟩ := hlog_add t hh n
        simp only [a, div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
        exact ⟨by linarith, by linarith⟩
    exact ⟨le_of_tendsto_of_tendsto ((hP t ht).add_const _) (hP (t + h) (by linarith)) (hev.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (hP (t + h) (by linarith)) ((hP t ht).add_const _) (hev.mono fun _ h => h.2)⟩
  have hP0 : 0 ≤ P 0 := ge_of_tendsto' (hP 0 le_rfl) fun n => div_nonneg (hP0_ge n) n.cast_nonneg
  have hcont : ContinuousOn P (Ici 0) := (LipschitzOnWith.of_dist_le' (K := -lmin) fun x hx y hy => by
    rw [Real.dist_eq, Real.dist_eq]
    wlog hxy : x ≤ y generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x]; exact this y hy x hx (le_of_not_ge hxy)
    obtain ⟨h1, h2⟩ := hmono x (y - x) hx (sub_nonneg.2 hxy); rw [add_sub_cancel] at h1 h2
    rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_le]; constructor <;> nlinarith).continuousOn
  set T := P 0 / -lmax
  have hT : 0 ≤ T := div_nonneg hP0 (by linarith)
  have hPT : P T ≤ 0 := by
    have h2 := (hmono 0 T le_rfl hT).2
    rw [zero_add, show T * lmax = -P 0 by dsimp only [T]; field_simp [hlmax.ne]] at h2; linarith
  obtain ⟨s, hs, hPs⟩ : (0 : ℝ) ∈ P '' Icc 0 T := intermediate_value_Icc' hT (hcont.mono fun _ hx => hx.1) ⟨hPT, hP0⟩
  refine ⟨s, hs.1, fun t => ⟨fun h => ?_, fun e => e ▸ hPs ▸ hP s hs.1⟩⟩
  rcases lt_or_ge t 0 with ht | ht
  · exfalso
    have hev : ∀ᶠ n : ℕ in atTop, t * lmax ≤ a t n := (eventually_ge_atTop 1).mono fun n hn => by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 := (hlog_add t (by linarith : 0 ≤ -t) n).2; rw [add_neg_cancel] at h2
      dsimp only [a]; rw [le_div_iff₀ hn']; nlinarith [hP0_ge n]
    linarith [ge_of_tendsto h hev, mul_pos_of_neg_of_neg ht hlmax]
  · have hPt : P t = 0 := tendsto_nhds_unique (hP t ht) h
    by_contra hts
    rcases lt_or_gt_of_ne hts with hts | hts
    · have := (hmono t (s - t) ht (sub_nonneg.2 hts.le)).2; rw [add_sub_cancel] at this; nlinarith
    · have := (hmono s (t - s) hs.1 (sub_nonneg.2 hts.le)).2; rw [add_sub_cancel] at this; nlinarith

end IFS

theorem exampleIFS_norm_deriv (i : Fin 3) {x : ℝ} (hx : x ∈ I) :
    ‖deriv (exampleIFS.f i) x‖ = ![1 / 8, 1 / 8, 1 / 16] i + ![0, 1 / 16, 1 / 16] i * x := by
  change ‖deriv (exampleMaps i) x‖ = _
  rw [exampleMaps_deriv, show ((![1 / 8, 1 / 8, 1 / 16] i : ℝ) : ℂ) + ((![0, 1 / 16, 1 / 16] i : ℝ) : ℂ) * x =
      ((![1 / 8, 1 / 8, 1 / 16] i + ![0, 1 / 16, 1 / 16] i * x : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by fin_cases i <;> simp <;> linarith [hx.1])]

theorem exampleIFS_step (i : Fin 3) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ‖deriv (exampleIFS.f i) a‖ ≤ Real.exp |a - b| * ‖deriv (exampleIFS.f i) b‖ :=
  (by rw [exampleIFS_norm_deriv i ha, exampleIFS_norm_deriv i hb]
      fin_cases i <;> simp <;> nlinarith [le_abs_self (a - b), abs_nonneg (a - b), hb.1] :
    ‖deriv (exampleIFS.f i) a‖ ≤ (|a - b| + 1) * ‖deriv (exampleIFS.f i) b‖).trans
    (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (norm_nonneg _))

theorem exampleIFS_distortion (w : List (Fin 3)) {y : ℝ} (hy : y ∈ I) :
    exampleIFS.supDeriv w ≤ Real.exp (5 / 4) * ‖deriv (exampleIFS.comp w) y‖ := by
  set Φ := exampleIFS
  have hdist : ∀ (w : List (Fin 3)) {a b : ℝ}, a ∈ I → b ∈ I →
      ‖deriv (Φ.comp w) a‖ ≤ Real.exp (5 / 4 * (1 - (1 / 5 : ℝ) ^ w.length)) * ‖deriv (Φ.comp w) b‖ := fun w => by
    induction w with
    | nil => intros; simp
    | cons i v ih =>
      intro a b ha hb
      rw [Φ.deriv_comp_cons i v (Φ.cl ha), Φ.deriv_comp_cons i v (Φ.cl hb), norm_mul, norm_mul, Φ.comp_ofReal v ha, Φ.comp_ofReal v hb]
      have hsub : |(Φ.comp v a).re - (Φ.comp v b).re| ≤ (1 / 5 : ℝ) ^ v.length :=
        (Φ.abs_re_comp_sub_le_pow v ha hb).trans (pow_le_pow_left₀ Φ.cmax_nonneg exampleIFS_cmax_lt.le _)
      have h1 := (exampleIFS_step i (Φ.re_comp_mem_I v ha) (Φ.re_comp_mem_I v hb)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hsub) (norm_nonneg _))
      refine (mul_le_mul h1 (ih ha hb) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.exp_add, List.length_cons, pow_succ]; congr 2; ring
  exact ciSup_le fun x => (hdist w x.2 hy).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5) w.length])) (norm_nonneg _))

theorem example_localDim {s C₁ C₂ : ℝ} (hs : 0 ≤ s) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {ν : Measure (ℕ → Fin 3)} [IsProbabilityMeasure ν]
    (hG : ∀ w : List (Fin 3), C₁ * exampleIFS.supDeriv w ^ s ≤ ν.real (wordCylinder w) ∧
      ν.real (wordCylinder w) ≤ C₂ * exampleIFS.supDeriv w ^ s) :
    Tendsto (fun r => Real.log ((ν.map exampleIFS.natProj).real (closedBall 0 r)) / Real.log r)
      (𝓝[>] 0) (𝓝 (s - 1 / 3)) := by
  set Φ := exampleIFS; set D := Real.exp (5 / 4)
  have hD : 0 < D := Real.exp_pos _
  have h0 : ∀ {w : List (Fin 3)}, (∀ i ∈ w, i ≠ 2) →
      Φ.comp w ((0 : ℝ) : ℂ) = 0 ∧ ‖deriv (Φ.comp w) ((0 : ℝ) : ℂ)‖ = (1 / 8 : ℝ) ^ w.length ∧
      ∀ {x : ℝ}, x ∈ I → (1 / 8 : ℝ) ^ w.length * x ≤ (Φ.comp w x).re := fun {w} hw => by
    induction w with
    | nil => exact ⟨by simp, by simp, fun {_} _ => by simp⟩
    | cons i u ih =>
      have hi : i = 0 ∨ i = 1 := by have := hw i (List.mem_cons_self ..); omega
      obtain ⟨ih1, ih2, ih3⟩ := ih fun j hj => hw j (List.mem_cons_of_mem _ hj)
      have hf0 : Φ.f i 0 = 0 := by rcases hi with rfl | rfl <;> simp [Φ, exampleIFS, exampleMaps]
      have hd0 : ‖deriv (Φ.f i) 0‖ = 1 / 8 := by
        rw [← Complex.ofReal_zero, exampleIFS_norm_deriv i (left_mem_Icc.2 zero_le_one)]
        rcases hi with rfl | rfl <;> norm_num
      rw [Φ.deriv_comp_cons i u (Φ.cl (left_mem_Icc.2 zero_le_one)), norm_mul, List.length_cons, pow_succ']
      refine ⟨by show Φ.f i (Φ.comp u ((0 : ℝ) : ℂ)) = 0; rw [ih1, hf0], by rw [ih1, hd0, ih2], fun {x} hx => ?_⟩
      set y := (Φ.comp u x).re
      have hy : y / 8 ≤ (Φ.f i y).re := by
        rcases hi with rfl | rfl
        · change y / 8 ≤ ((y : ℂ) / 8).re; simp
        · change y / 8 ≤ ((y : ℂ) / 8 + (y : ℂ) ^ 2 / 32).re; simp [sq]; nlinarith [sq_nonneg y]
      show _ ≤ (Φ.f i (Φ.comp u x)).re; rw [Φ.comp_ofReal u hx]; linarith [ih3 hx]
  have hsup : ∀ {w : List (Fin 3)}, (∀ i ∈ w, i ≠ 2) →
      (1 / 8 : ℝ) ^ w.length ≤ Φ.supDeriv w ∧ Φ.supDeriv w ≤ D * (1 / 8 : ℝ) ^ w.length := fun {w} hw => by
    have h1 := Φ.norm_deriv_le_supDeriv w (left_mem_Icc.2 zero_le_one)
    have h2 := exampleIFS_distortion w (left_mem_Icc.2 zero_le_one)
    change Φ.supDeriv w ≤ D * ‖deriv (Φ.comp w) ((0 : ℝ) : ℂ)‖ at h2
    rw [(h0 hw).2.1] at h1 h2; exact ⟨h1, h2⟩
  let W (n : ℕ) : Finset (Fin n → Fin 3) := Fintype.piFinset fun _ => ({0, 1} : Finset (Fin 3))
  have hmemW : ∀ {n : ℕ} {v : Fin n → Fin 3}, v ∈ W n ↔ ∀ k, v k ≠ 2 := fun {n v} => by
    rw [Fintype.mem_piFinset]; exact forall_congr' fun k => by generalize v k = i; revert i; decide
  have hne2 : ∀ {n : ℕ} {v : Fin n → Fin 3}, v ∈ W n → ∀ i ∈ List.ofFn v, i ≠ 2 := fun hv i hi => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hi; exact hmemW.1 hv k
  set ρ : ℝ := 2 * (1 / 8 : ℝ) ^ s
  have hρ : 0 < ρ := mul_pos two_pos (Real.rpow_pos_of_pos (by norm_num) s)
  have hsum : ∀ n, C₁ * ρ ^ n ≤ ∑ v ∈ W n, ν.real (wordCylinder (List.ofFn v)) ∧
      ∑ v ∈ W n, ν.real (wordCylinder (List.ofFn v)) ≤ C₂ * D ^ s * ρ ^ n := fun n => by
    have hterm : ∀ v ∈ W n, C₁ * ((1 / 8 : ℝ) ^ s) ^ n ≤ ν.real (wordCylinder (List.ofFn v)) ∧
        ν.real (wordCylinder (List.ofFn v)) ≤ C₂ * D ^ s * ((1 / 8 : ℝ) ^ s) ^ n := fun v hv => by
      obtain ⟨h1, h2⟩ := hsup (hne2 hv); rw [List.length_ofFn] at h1 h2
      have hy : (0 : ℝ) < (1 / 8) ^ n := by positivity
      have ha := Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 8) s n
      have hr1 : ((1 / 8 : ℝ) ^ s) ^ n ≤ Φ.supDeriv (List.ofFn v) ^ s := ha ▸ Real.rpow_le_rpow hy.le h1 hs
      have hr2 : Φ.supDeriv (List.ofFn v) ^ s ≤ D ^ s * ((1 / 8 : ℝ) ^ s) ^ n :=
        (Real.rpow_le_rpow (hy.trans_le h1).le h2 hs).trans_eq (by rw [Real.mul_rpow hD.le hy.le, ← ha])
      exact ⟨(mul_le_mul_of_nonneg_left hr1 hC₁.le).trans (hG _).1,
        (hG _).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hr2 hC₂.le)⟩
    have hcard : (W n).card = 2 ^ n := by simp [W, Fintype.card_piFinset]
    have hs1 := Finset.sum_le_sum fun v hv => (hterm v hv).1
    have hs2 := Finset.sum_le_sum fun v hv => (hterm v hv).2
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hs1 hs2; push_cast at hs1 hs2
    exact ⟨(by dsimp only [ρ]; rw [mul_pow]; ring : _ = (2 : ℝ) ^ n * _).trans_le hs1, hs2.trans_eq (by dsimp only [ρ]; rw [mul_pow]; ring)⟩
  have hlow : ∀ n, C₁ * ρ ^ n ≤ ν.real (Φ.natProj ⁻¹' closedBall 0 (D * (1 / 8 : ℝ) ^ n)) := fun n => by
    refine (hsum n).1.trans (IFS.sum_measureReal_wordCylinder ν n (W n) ▸ measureReal_mono fun ω hω => ?_)
    set y := Φ.natProj fun j => ω (j + n); set w := List.ofFn fun j : Fin n => ω j
    have hy : y ∈ I := Φ.attractor_subset_I ⟨_, rfl⟩
    rw [mem_preimage, mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (Φ.attractor_subset_I ⟨ω, rfl⟩).1]
    change Φ.natProj ω ≤ _; rw [Φ.natProj_eq_comp_prefix ω n]
    have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := fun t : ℝ => (Φ.comp w t).re) (C := Φ.supDeriv w)
      (fun t ht => (hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (Φ.cl ht))).differentiableAt)
      (fun t ht => by rw [(hasDerivAt_re_ofReal (Φ.differentiableAt_comp w (Φ.cl ht))).deriv, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (Φ.norm_deriv_le_supDeriv w ht))
      (left_mem_Icc.2 zero_le_one) hy
    rw [show (Φ.comp w ((0 : ℝ) : ℂ)).re = 0 by rw [(h0 (hne2 hω)).1]; rfl, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hy.1] at hmv
    exact ((le_abs_self _).trans hmv).trans ((mul_le_of_le_one_right (Φ.supDeriv_pos (by norm_num) w).le hy.2).trans
      (by simpa [w] using (hsup (hne2 hω)).2))
  have hup : ∀ n r, r < 29 / 32 * (1 / 8 : ℝ) ^ n → ν.real (Φ.natProj ⁻¹' closedBall 0 r) ≤ C₂ * D ^ s * ρ ^ (n + 1) := fun n r hr => by
    refine (measureReal_mono fun ω hω => ?_).trans (IFS.sum_measureReal_wordCylinder ν (n + 1) (W (n + 1)) ▸ (hsum (n + 1)).2)
    rw [mem_preimage, mem_closedBall, Real.dist_eq, sub_zero] at hω
    have key : ∀ k ≤ n, ω k ≠ 2 := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk h2
        have hw : ∀ i ∈ List.ofFn (fun j : Fin k => ω j), i ≠ 2 := fun i hi => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi; exact ih j j.2 (j.2.trans_le hk).le
        let σ : ℕ → Fin 3 := fun j => ω (j + k)
        have h29 : 29 / 32 ≤ Φ.natProj σ := by
          rw [Φ.natProj_eq_comp_prefix σ 1, show (List.ofFn fun j : Fin 1 => σ j) = [2] by simp [σ, h2]]
          set z := Φ.natProj fun j => σ (j + 1)
          change 29 / 32 ≤ ((z : ℂ) / 16 + (z : ℂ) ^ 2 / 32 + 29 / 32).re
          simp [sq]; nlinarith [(Φ.attractor_subset_I ⟨fun j => σ (j + 1), rfl⟩).1]
        have hge : 29 / 32 * (1 / 8 : ℝ) ^ k ≤ Φ.natProj ω := by
          rw [Φ.natProj_eq_comp_prefix ω k]
          refine le_trans ?_ ((h0 hw).2.2 (Φ.attractor_subset_I ⟨σ, rfl⟩))
          rw [List.length_ofFn]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) k]
        have : (1 / 8 : ℝ) ^ n ≤ (1 / 8) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        linarith [(le_abs_self _).trans hω]
    rw [mem_preimage, Finset.mem_coe, hmemW]; exact fun k => key k (Nat.lt_succ_iff.1 k.2)
  have hD8 : D ≤ 8 := (Real.exp_le_exp.2 (by norm_num : (5 / 4 : ℝ) ≤ 2)).trans <| by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set a := C₁ * ρ ^ 3; set b := C₂ * D ^ s * ρ
  have ha : 0 < a := mul_pos hC₁ (pow_pos hρ 3)
  have hb : 0 < b := mul_pos (mul_pos hC₂ (Real.rpow_pos_of_pos hD s)) hρ
  set L := Real.log (1 / 8 : ℝ); set lρ := Real.log ρ
  have hL : L < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hd : s - 1 / 3 = lρ / L := by
    have h8 : L = -(3 * Real.log 2) := by
      dsimp only [L]; rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    dsimp only [lρ, ρ]; rw [Real.log_mul two_ne_zero (by positivity), Real.log_rpow (by norm_num),
      show Real.log (1 / 8 : ℝ) = L from rfl, h8]
    have := (Real.log_pos one_lt_two).ne'; field_simp; ring
  rw [hd, tendsto_iff_norm_sub_tendsto_zero]
  set K := |Real.log a| + |Real.log b| + 2 * |lρ|
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := K)).div_atTop (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 8)] with r ⟨hr0, hr⟩
  set m := (ν.map Φ.natProj).real (closedBall 0 r); set lr := Real.log r
  have hlr : lr ≠ 0 := (Real.log_neg hr0 (by linarith)).ne
  rw [Real.norm_eq_abs, show Real.log m / lr - lρ / L = (Real.log m - lρ / L * lr) / lr by field_simp, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hr0 (by linarith) (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by simp [h] at hk1; linarith
  have hpow : (0 : ℝ) < (1 / 8) ^ n := by positivity
  have hm_eq : m = ν.real (Φ.natProj ⁻¹' closedBall 0 r) := map_measureReal_apply Φ.measurable_natProj measurableSet_closedBall
  have h1 : a * ρ ^ n ≤ m := by
    rw [hm_eq]; exact (show a * ρ ^ n = C₁ * ρ ^ (n + 3) by dsimp only [a]; ring).trans_le
      ((hlow (n + 3)).trans (measureReal_mono (preimage_mono (closedBall_subset_closedBall (by rw [pow_succ, pow_succ] at hk1; rw [pow_add]; nlinarith)))))
  have h2 : m ≤ b * ρ ^ n := by
    rw [hm_eq]; exact (hup n r (by rw [pow_succ] at hk2; nlinarith)).trans_eq (by dsimp only [b]; ring)
  have hρn := pow_pos hρ n
  have hl1 := Real.log_le_log (mul_pos ha hρn) h1
  have hl2 := Real.log_le_log ((mul_pos ha hρn).trans_le h1) h2
  rw [Real.log_mul ha.ne' hρn.ne', Real.log_pow] at hl1
  rw [Real.log_mul hb.ne' hρn.ne', Real.log_pow] at hl2
  have hr1 := Real.log_lt_log (pow_pos (by norm_num) _) hk1
  have hr2 := Real.log_le_log hr0 hk2
  rw [Real.log_pow] at hr1 hr2; push_cast at hr1 hr2
  set t := lr / L
  have ht1 : (n : ℝ) + 1 ≤ t := (le_div_iff_of_neg hL).2 (by linarith)
  have ht2 : t ≤ n + 2 := (div_le_iff_of_neg hL).2 (by linarith)
  rw [show lρ / L * lr = lρ * t by simp only [t]; ring]
  have hB : -(2 * |lρ|) ≤ (n - t) * lρ ∧ (n - t) * lρ ≤ 2 * |lρ| :=
    abs_le.1 (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _))
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)],
    by linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]⟩

end AnalyticESC
