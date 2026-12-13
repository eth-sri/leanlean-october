module

public import AnalyticESC.Separation
public import AnalyticESC.Gibbs

@[expose] public section

/-!
# The three-map example: separation and local dimension
-/

noncomputable section
open Challenge Set Filter Topology MeasureTheory Real Metric
namespace AnalyticESC

/-! ## The three polynomial maps
-/

lemma poly_deriv (i : Fin 3) : deriv (exampleMaps i) =
    ![fun _ : ℂ => 1/8, fun z => 1/8 + z/16, fun z => 1/16 + z/16] i := by
  fin_cases i <;> funext z <;>
    simp (disch := fun_prop) [exampleMaps, deriv_div_const, deriv_fun_pow] <;> ring

lemma poly_bounds (i : Fin 3) {x : ℝ} (hx : x ∈ I) :
    1/16 ≤ ‖deriv (exampleMaps i) x‖ ∧ ‖deriv (exampleMaps i) x‖ < 1/5 := by
  rw [← Complex.abs_re_eq_norm.mpr (show (deriv (exampleMaps i) x).im = 0 by
    fin_cases i <;> norm_num [poly_deriv])]
  fin_cases i <;> norm_num [poly_deriv] <;> grind [abs_eq_max_neg]

/-- The range and two gauges (linear and quadratic) under a single step. -/
private lemma step (i : Fin 3) {x} (hx : x ∈ I) :
    let y := (exampleMaps i x).re
    y ∈ I ∧ x/8 ≤ y ∧ (y ≤ 1/8 → i ≠ 2) ∧ (i ≠ 2 → y + y^2 ≤ (x+x^2)/8) := by
  obtain ⟨h0,h1⟩ := hx
  have h : x^2 ≤ x := by nlinarith
  have := pow_le_pow_left₀ (sq_nonneg _) h 2
  fin_cases i <;> norm_num [exampleMaps,I,sq] <;> repeat' constructor
  all_goals nlinarith

lemma poly_class : ∃ ε > 0, (∀ i, InClass ε (exampleMaps i)) ∧ cmax ε exampleMaps < 1/5 := by
  refine buildIFS (f := exampleMaps) isOpen_univ (by simp) ⟨1/5,by norm_num⟩ ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> simp [exampleMaps] <;> fun_prop
  · intro i x _; fin_cases i <;> norm_num [exampleMaps, sq]
  · exact fun i x hx => (step i hx).1
  · intro i x hx
    have b := poly_bounds i hx
    exact ⟨norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) b.1), b.2⟩

def poly : IFS 3 :=
  ⟨exampleMaps,_, poly_class.choose_spec.1, poly_class.choose_spec.2.1⟩

lemma poly_max : poly.cmax < 1/5 := poly_class.choose_spec.2.2

lemma poly_sesc : SESC exampleMaps := by
  apply (poly.criterion zero_le_one ?_ ?_).1
  · intro i x
    simp [IFS.D,poly]
    have h := (poly_bounds i x.2).1
    rw [div_le_one (lt_of_lt_of_le (by norm_num) h)]
    apply le_trans _ h
    fin_cases i <;> norm_num [poly_deriv,deriv_div_const]
  · intro i j e
    refine ⟨⟨0,unitInterval.zero_mem⟩, lt_of_lt_of_le (b := 1/2) ?_ ?_⟩
    · rw [div_lt_iff₀ (sub_pos.mpr poly.cmax_lt_one)]
      linarith [poly_max]
    · fin_cases i <;> fin_cases j <;> norm_num [IFS.D,poly,poly_deriv,deriv_div_const] <;> exact (e rfl).elim

/-!
## Mass at the left endpoint of the polynomial example

The addresses starting with `n` binary symbols give `2ⁿ` cylinders.
All their maps fix zero with derivative `8⁻ⁿ` there. Two extra binary
symbols suffice to fit inside the first grid cell, while every address
mapping into the closed ball has at least `n` such symbols.
-/

private def W (n : ℕ) : Finset (Block 3 n) := Fintype.piFinset fun _ => Finset.univ.erase 2

private lemma bin {n} {v : Block 3 n} : v ∈ W n ↔ ∀ i, v i ≠ 2 := by
  simp [W,Fintype.mem_piFinset]

private lemma deriv0 {v : Word 3} (h : 2 ∉ v) : poly.comp v 0 = 0 ∧
    ‖poly.jac v 0‖ = (1/8:ℝ) ^ v.length := by
  induction v with
  | nil => simp
  | cons i v ih =>
    erw [poly.deriv_append [i] v (poly.mem unitInterval.zero_mem)]
    simp [show poly.f = exampleMaps from rfl,poly_deriv]
    fin_cases i <;> simp_all [exampleMaps,pow_succ]

private lemma geometry n (w : Addr 3) :
    (poly.natProj w ≤ (1/8)^n → cut n w ∈ W n) ∧
    (cut n w ∈ W n → poly.natProj w + poly.natProj w ^ 2 ≤ 2 * (1/8)^n) := by
  induction n generalizing w with
  | zero =>
    obtain ⟨l,u⟩ := poly.proj w
    simp [bin]; nlinarith
  | succ n ih =>
    let y := shift w 1
    have e : cut (n+1) w ∈ W (n+1) ↔ w 0 ≠ 2 ∧ cut n y ∈ W n := by
      rw [bin,bin,Fin.forall_fin_succ]; rfl
    rw [e, show poly.natProj w = (exampleMaps (w 0) (poly.natProj y)).re from poly.splitProj _ 1, pow_succ]
    obtain ⟨_,a,b,c⟩ := step (w 0) (poly.proj y)
    have := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num) (n := n)
    specialize ih y
    grind

lemma cell_sub (r : Scale) : Ico (0:ℝ) r.val ⊆ closedBall 0 r.val := by
  rw [Real.closedBall_eq_Icc]; have := r.2.1; grind

/-- The limit is the same for the ball and the first grid cell. -/
lemma mass {s : ℝ} (hs : 0 ≤ s) (hz : Tendsto (pressureRatio exampleMaps s) atTop (𝓝 0))
    {ν : Measure (Addr 3)} [IsProbabilityMeasure ν] (hg : IsGibbsMeasure (potential exampleMaps s) ν)
    (S : Scale → Set ℝ) (h : ∀ r, Ico 0 r.val ⊆ S r ∧ S r ⊆ closedBall 0 r.val) :
    (∀ r, 0 < (ν.map poly.natProj).real (S r)) ∧
    Tendsto (fun r => logRatio ((ν.map poly.natProj).real (S r)) r) scaleZero (𝓝 (s-1/3)) := by
  obtain ⟨a,ha,b,hb,g⟩ := poly.cylinders (by decide) hs hz hg
  let ρ := 2 * (1/8 : ℝ)^s
  have hp : 0 < ρ := by unfold ρ; positivity
  have est n : ν.real (cut n ⁻¹' (W n : Set _)) ∈ Icc (a*ρ^n) (b*ρ^n) := by
    have e := g n (W n) (fun _ => (1/8)^n) (by
      intro v hv
      have h : (2 : Fin 3) ∉ List.ofFn v := by simpa using bin.mp hv
      exact ⟨⟨0,unitInterval.zero_mem⟩,by simpa using (deriv0 h).2⟩)
    simpa [W,Fintype.card_piFinset,Finset.card_erase_of_mem,-one_div, ρ, mul_pow,
      rpow_pow_comm (by norm_num : (0:ℝ) ≤ 1/8)] using e
  have hd : s - 1/3 = log ρ / log (1/8) := by
    unfold ρ
    rw [log_mul (by norm_num) (by positivity), log_rpow (by norm_num),one_div (8:ℝ),log_inv,
      show (8 : ℝ) = 2^3 by norm_num,log_pow]
    push_cast
    have := log_pos one_lt_two
    field_simp; ring
  rw [hd]
  -- Divide the two logarithms by the index of the geometric scale.
  obtain ⟨hl,hlt⟩ : (1:ℝ)/8 ∈ Ioo 0 1 := by norm_num
  choose n hn hn' using fun r : Scale => exists_nat_pow_near_of_lt_one r.2.1 r.2.2.le hl hlt
  have tn : Tendsto n scaleZero atTop := by
    have t : Tendsto (Subtype.val : Scale → ℝ) scaleZero (𝓝[>] 0) := tendsto_comap
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [t (Ioo_mem_nhdsGT (pow_pos hl k))] with r hr
    have e := (pow_right_strictAnti₀ hl hlt).lt_iff_gt.mp ((hn r).trans hr.2)
    omega
  refine (growth tn (mul_pos ha (pow_pos hp 2)) hb hp
    (f := fun r => (ν.map poly.natProj).real (S r)) ?_).elim fun p t => ?_
  swap
  · have u := (growth tn hl one_pos hl (f := Subtype.val) fun r => by
      simpa [pow_succ'] using And.intro (hn r).le (hn' r)).2
    refine ⟨p,(t.div u (log_neg hl hlt).ne).congr' ?_⟩
    filter_upwards [tn.eventually_ne_atTop 0] with r hr
    exact div_div_div_cancel_right₀ (by positivity) _ _
  intro r
  have hr := hn r
  have hr' := hn' r
  obtain ⟨l,u⟩ := h r
  constructor
  · grw [← measureReal_mono l]
    rw [map_measureReal_apply poly.contProj.measurable measurableSet_Ico,
      mul_assoc, ← pow_add, add_comm 2]
    refine (est _).1.trans (measureReal_mono fun w hw => ?_)
    have t := (geometry (n r+2) w).2 hw
    rw [pow_succ _ (n r+1)] at t
    exact ⟨(poly.proj w).1, by nlinarith [r.2.1]⟩
  · grw [measureReal_mono u]
    rw [map_measureReal_apply poly.contProj.measurable measurableSet_closedBall]
    refine le_trans (measureReal_mono fun w hw => ?_) (est _).2
    apply (geometry (n r) w).1
    rw [mem_preimage,Real.closedBall_eq_Icc] at hw
    grind

end AnalyticESC
