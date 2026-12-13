/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Correlations.SeparatedTail.CutoffBound
public import DOZZ.Correlations.Tails.OneInsertionTail
public import DOZZ.FourPoint.Dual.MassComparison
public import Mathlib.Topology.Compactness.Compact

public section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped _root_.ENNReal _root_.NNReal

/-! Uniform real-power estimates for the square-root sum-tail sandwich. -/

/-- A half-scale change costs one uniform power of two, also for negative decay orders. -/
theorem sumtail_rpow_half_bound (T t x r : ℝ) (hT : 0 ≤ T) (hr : r ≤ T)
    (hx : 0 < x) (ht : x/2 ≤ t) (htx : t ≤ x) :
    t^(-r) ≤ 2^T*x^(-r) := by
  by_cases h : 0 ≤ r
  · refine le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) ht (by linarith)) ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr) (Real.rpow_nonneg hx.le _))
    rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    grind
  · refine (Real.rpow_le_rpow (by linarith) htx ?_).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hx.le _) (Real.one_le_rpow (by norm_num) hT))
    linarith

/-- The square-root shift stays inside the positive half-scale chart. -/
theorem sumtail_sqrt_shift_bounds (x : ℝ) (hx : 4 ≤ x) :
    1 ≤ Real.sqrt x ∧ x/2 ≤ x-Real.sqrt x ∧ x-Real.sqrt x ≤ x := by
  have hsq := Real.sq_sqrt (by linarith)
  have hs := Real.sqrt_nonneg x
  have hs2 : Real.sqrt x ≤ x/2 := by nlinarith
  exact ⟨by nlinarith, by linarith, by linarith⟩

/-- The main power changes by an error of order `x^(-p-1/2)`. -/
theorem sumtail_power_sqrt_shift (T p x : ℝ) (hp : 0 < p) (hpT : p ≤ T) (hx : 4 ≤ x) :
    |(x-Real.sqrt x)^(-p)-x^(-p)| ≤ T*2^(T+1)*x^(-p-1/2) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨_,ht,htx⟩ := sumtail_sqrt_shift_bounds x hx
  have hb := dual_negative_power_lipschitz p _ _ x hp
    (by positivity) ht (by linarith)
  conv at hb => rhs; rhs; equals Real.sqrt x => simp
  have hh := sumtail_rpow_half_bound (T+1) (x/2) x (p+1)
    (by linarith) (by linarith) hx0 le_rfl (by linarith)
  refine le_trans hb ?_
  refine le_of_le_of_eq (b := T*(2^(T+1)*x^(-p-1))*Real.sqrt x) ?_ ?_
  · refine mul_le_mul_of_nonneg_right (mul_le_mul hpT ?_ (Real.rpow_nonneg (by positivity) _)
      (by linarith)) (Real.sqrt_nonneg x)
    grind
  rw [Real.sqrt_eq_rpow]
  calc
    _ = T*2^(T+1)*(x^(-p-1)*x^(1/2 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hx0]; congr 2; ring

/-- A shifted one-point approximation retains the exact variable ceiling with slack. -/
theorem sumtail_shifted_one_error (Ptail : ℝ → ℝ) (T p e d θ β C H c x : ℝ)
    (hp : 0 < p) (hpT : p ≤ T) (he : e ≤ 1) (hd : 0 ≤ d) (hdθ : d ≤ θ)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hc : |c| ≤ H) (hx : 4 ≤ x)
    (hβe : β ≤ p+e) (hβs : β ≤ p+1/2)
    (herr : |Ptail (x-Real.sqrt x)-c*(x-Real.sqrt x)^(-p)| ≤
      C*(x-Real.sqrt x)^(-p-e+d)) :
    |Ptail (x-Real.sqrt x)-c*x^(-p)| ≤
      (C+H*T)*2^(T+1)*x^(-β+θ) := by
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨_,ht,htx⟩ := sumtail_sqrt_shift_bounds x hx
  have hh := sumtail_rpow_half_bound (T+1) (x-Real.sqrt x) x (p+e-d)
    (by linarith) (by linarith) (by linarith) ht htx
  have hr1 := Real.rpow_le_rpow_of_exponent_le hx1 (show -p-e+d ≤ -β+θ by linarith)
  have hr2 := Real.rpow_le_rpow_of_exponent_le hx1 (show -p-1/2 ≤ -β+θ by linarith)
  have hT := hp.le.trans hpT
  have hshift := sumtail_power_sqrt_shift T p x hp hpT hx
  trans |Ptail (x-Real.sqrt x)-c*(x-Real.sqrt x)^(-p)|+
    |c*((x-Real.sqrt x)^(-p)-x^(-p))|
  · grind
  trans C*(2^(T+1)*x^(-p-e+d))+H*(T*2^(T+1)*x^(-p-1/2))
  · simpa using add_le_add (herr.trans (mul_le_mul_of_nonneg_left (by
      have hexp : -(p+e-d) = -p-e+d := by ring
      simpa only [hexp] using hh) hC))
      (mul_le_mul hc hshift (abs_nonneg _) hH)
  refine le_of_le_of_eq (b := C*(2^(T+1)*x^(-β+θ))+H*(T*2^(T+1)*x^(-β+θ))) ?_ ?_
  · gcongr
  ring

/-! The joint exceedance powers preserve the exact ceiling `DOZZ.twoInsertionTailCeiling`. -/

/-- One large and one square-root threshold gives the sharp joint remainder order. -/
theorem sumtail_joint_half_sqrt_power (T p q ε β θ x : ℝ)
    (hT : 0 ≤ T) (hpT : p ≤ T) (hε : 0 ≤ ε) (hεθ : 3*ε/2 ≤ θ)
    (hβ : β ≤ p+q/2) (hx : 4 ≤ x) :
    (x/2)^(-p+ε)*(Real.sqrt x)^(-q+ε) ≤ 2^T*x^(-β+θ) := by
  have hx0 : 0 < x := by linarith
  have hp := sumtail_rpow_half_bound T _ x (p-ε) hT
    (by linarith) hx0 le_rfl (by linarith)
  rw [show -(p-ε) = -p+ε by ring] at hp
  trans 2^T*x^(-p-q/2+3*ε/2)
  · refine le_of_le_of_eq (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, mul_assoc, ← Real.rpow_add hx0]
    congr 2
    ring
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)

/-! The sharp sum-tail estimate from the proved event sandwiches. -/

/-- The source's lower inclusion-exclusion and upper half-threshold bounds retain all six
ceiling constraints. The constant is independent of the particular exponents below `T`. -/
theorem sumtail_real_sum_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A B : Ω → ℝ) (hB : AEMeasurable B P) (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω)
    (T p2 p3 e2 e3 d ε β θ C H D c2 c3 : ℝ)
    (hp2 : 0 < p2) (hp3 : 0 < p3) (hp2T : p2 ≤ T) (hp3T : p3 ≤ T)
    (he2 : e2 ≤ 1) (he3 : e3 ≤ 1) (hd : 0 ≤ d) (hdθ : d ≤ θ)
    (hε : 0 ≤ ε) (hεθ : 2*ε ≤ θ) (hC : 0 ≤ C) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hc2 : |c2| ≤ H) (hc3 : |c3| ≤ H)
    (hβe2 : β ≤ p2+e2) (hβe3 : β ≤ p3+e3)
    (hβs2 : β ≤ p2+1/2) (hβs3 : β ≤ p3+1/2)
    (hβj2 : β ≤ p2+p3/2) (hβj3 : β ≤ p3+p2/2)
    (hone2 : ∀ x : ℝ, 1 ≤ x → |P.real {ω | x < A ω}-c2*x^(-p2)| ≤ C*x^(-p2-e2+d))
    (hone3 : ∀ x : ℝ, 1 ≤ x → |P.real {ω | x < B ω}-c3*x^(-p3)| ≤ C*x^(-p3-e3+d))
    (hjoint : ∀ u v : ℝ, 1 ≤ u → 1 ≤ v →
      P.real {ω | u < A ω ∧ v < B ω} ≤ D*u^(-p2+ε)*v^(-p3+ε)) :
    ∀ x : ℝ, 1 ≤ x → |P.real {ω | x < A ω+B ω}-(c2*x^(-p2)+c3*x^(-p3))| ≤
      ((1+2*H)*4^(T+1)+(2*C+D+2*((C+H*T)*2^(T+1))+2*D*2^T))*x^(-β+θ) := by
  have hT : 0 ≤ T := hp2.le.trans hp2T
  have hθ := hd.trans hdθ
  have hCs : 0 ≤ (1+2*H)*4^(T+1) := by positivity
  intro x hx
  have hx0 : 0 < x := by linarith
  have hpow : 0 ≤ x^(-β+θ) := Real.rpow_nonneg hx0.le _
  by_cases hx4 : 4 ≤ x
  · have hxt : 1 ≤ x-Real.sqrt x := by
      have := (sumtail_sqrt_shift_bounds x hx4).2.1
      linarith only [hx4,this]
    have hxhalf : 1 ≤ x/2 := by linarith
    have hxsqrt := (sumtail_sqrt_shift_bounds x hx4).1
    have he2x : |P.real {ω | x < A ω}-c2*x^(-p2)| ≤ C*x^(-β+θ) :=
      (hone2 x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC)
    have he3x : |P.real {ω | x < B ω}-c3*x^(-p3)| ≤ C*x^(-β+θ) :=
      (hone3 x hx).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC)
    have hs2 := sumtail_shifted_one_error (P.real {ω | · < A ω}) T p2 e2 d θ β C H c2 x
      hp2 hp2T he2 hd hdθ hC hH hc2 hx4 hβe2 hβs2 (hone2 _ hxt)
    have hs3 := sumtail_shifted_one_error (P.real {ω | · < B ω}) T p3 e3 d θ β C H c3 x
      hp3 hp3T he3 hd hdθ hC hH hc3 hx4 hβe3 hβs3 (hone3 _ hxt)
    have hεθ' : 3*ε/2 ≤ θ := by linarith
    have hj1 : P.real {ω | x/2 < A ω ∧ Real.sqrt x < B ω} ≤ D*2^T*x^(-β+θ) := by
      have hb := hjoint _ _ hxhalf hxsqrt
      refine le_of_le_of_eq (b := D*(2^T*x^(-β+θ))) ?_ ?_
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (sumtail_joint_half_sqrt_power T p2 p3 ε β θ x hT hp2T hε hεθ' hβj2 hx4) hD)
        simpa [mul_assoc] using hb
      ring
    have hj2 : P.real {ω | Real.sqrt x < A ω ∧ x/2 < B ω} ≤ D*2^T*x^(-β+θ) := by
      refine le_of_le_of_eq (b := D*(2^T*x^(-β+θ))) ?_ ?_
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (sumtail_joint_half_sqrt_power T p3 p2 ε β θ x hT hp3T hε hεθ' hβj3 hx4) hD)
        convert hjoint _ _ hxsqrt hxhalf using 1
        ring
      ring
    have herr : |P.real {ω | x < A ω+B ω}-(c2*x^(-p2)+c3*x^(-p3))| ≤
        (2*C+D+2*((C+H*T)*2^(T+1))+2*D*2^T)*x^(-β+θ) := by
      apply abs_le.mpr
      constructor <;> nlinarith only [(two_mass_tail_sandwich P A B hB hA0 hB0 x (Real.sqrt x)).1,(two_mass_tail_half_threshold P A B x (Real.sqrt x)),(abs_le.mp he2x).1,(abs_le.mp he3x).1,(abs_le.mp hs2).2,(abs_le.mp hs3).2,(by
        have sumtail_joint_equal_power : x^(-p2+ε)*x^(-p3+ε) ≤ x^(-β+θ) := by
          rw [← Real.rpow_add (by linarith : 0 < x)]
          exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
        calc
          _ ≤ D*(x^(-p2+ε)*x^(-p3+ε)) := by simpa [mul_assoc] using hjoint x x hx hx
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (sumtail_joint_equal_power) hD),hj1,hj2,
        mul_nonneg hCs hpow, mul_nonneg hC hpow, mul_nonneg hD hpow,
        mul_nonneg (show 0 ≤ (C+H*T)*2^(T+1) by positivity) hpow,
        mul_nonneg (show 0 ≤ D*2^T by positivity) hpow]
    exact herr.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCs) hpow)
  · have hsmall : 1 ≤ 4^(T+1)*x^(-β+θ) := by
      /- A bounded error on the initial interval is absorbed without changing the ceiling. -/
      have hT : 0 ≤ (T+1) := by positivity
      have hβ : β ≤ (T+1) := by linarith
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (calc
        _ ≤ x^(-(T+1)) := Real.rpow_le_rpow_of_nonpos (by linarith) (le_of_not_ge hx4) (by linarith)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (Real.rpow_pos_of_pos (by norm_num) _).le)
      rw [← Real.rpow_add (by norm_num)]; simp
    have hp2one : x^(-p2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    have hp3one : x^(-p3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    have hcoef3 : |c3*x^(-p3)| ≤ H := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact (mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hx0.le _)).trans
        (by bound)
    refine le_trans (abs_sub _ _) ?_
    trans 1+(H+H)
    · refine add_le_add
        (by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
        ((abs_add_le _ _).trans (add_le_add ?_ hcoef3))
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact (mul_le_mul_of_nonneg_right hc2 (Real.rpow_nonneg hx0.le _)).trans
        (by bound)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpow)
    nlinarith only [hsmall,hH]

/-! Recover a point-dependent error ceiling from uniform strict-exponent estimates. -/

/-- Compact localization keeps the variable ceiling, losing only the prescribed slack. -/
theorem sumtail_uniform_variable_rate
    {A S : Type*} [TopologicalSpace A] (K : Set A) (hK : IsCompact K)
    (e p : A → ℝ) (he : ContinuousOn e K) (hepos : ∀ a ∈ K, 0 < e a)
    (err : A → S → ℝ → ℝ)
    (hfixed : ∀ L : Set A, IsCompact L → L ⊆ K →
      ∀ η : ℝ, 0 < η → (∀ a ∈ L, η < e a) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ L, ∀ s : S, ∀ x : ℝ, 1 ≤ x →
          err a s x ≤ C*x^(-p a-η))
    (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ K, ∀ s : S, ∀ x : ℝ, 1 ≤ x →
      err a s x ≤ C*x^(-p a-e a+d) := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hec : Continuous (fun a : K => e a) := continuousOn_iff_continuous_domRestrict.mp he
  let δ (i : K) := min (d/4) (e i/4)
  have hδ (i : K) : 0 < δ i := lt_min (by positivity) (by grind)
  let η (i : K) := e i-2*δ i
  have hη (i : K) : 0 < η i := by
    have hp := hepos i i.2
    linarith only [(min_le_right (d/4) (e i/4)),hp]
  let V (i : K) : Set K := {a | |e a-e i| ≤ δ i}
  let L (i : K) : Set A := Subtype.val '' V i
  have hLc (i : K) : IsCompact (L i) := by
    exact (isClosed_le (hec.sub continuous_const).abs continuous_const).isCompact.image continuous_subtype_val
  have hLs (i : K) : L i ⊆ K := by rintro _ ⟨a,_,rfl⟩; exact a.2
  have hηe (i : K) (a : A) (ha : a ∈ L i) : η i < e a := by
    obtain ⟨b,hb,rfl⟩ := ha
    change _ ≤ _ at hb
    have hh := (abs_le.mp hb).1
    linarith only [hh,(hδ i)]
  have hlocal (i : K) := hfixed _ (hLc i) (hLs i) _ (hη i) (hηe i)
  choose C hC hCb using hlocal
  let U (i : K) : Set K := {a | |e a-e i| < δ i}
  have hU (i : K) : IsOpen (U i) := isOpen_lt (hec.sub continuous_const).abs continuous_const
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover U hU (by
    intro a _
    exact mem_iUnion.mpr ⟨a,by simpa [U,sub_self,abs_zero,mem_ofPred_eq] using hδ a⟩)
  refine ⟨∑ i ∈ I, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  intro a ha s x hx
  let aa : K := ⟨a,ha⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hI (mem_univ aa))
  obtain ⟨hiI,hui⟩ := mem_iUnion.mp hi
  change _ < δ i at hui
  have hla : a ∈ L i := ⟨aa,hui.le,rfl⟩
  exact (hCb i a hla s x hx).trans (mul_le_mul
    (Finset.single_le_sum (fun j _ => hC j) hiI) (Real.rpow_le_rpow_of_exponent_le hx (by
      have hh := (abs_le.mp hui.le).2
      have hhδ := min_le_left (d/4) (e i/4)
      dsimp [η,δ] at *
      linarith only [hh,hhδ,hd]))
    (Real.rpow_nonneg (by linarith) _) (Finset.sum_nonneg (fun j _ => hC j)))

/-! The literal ceiling `DOZZ.twoInsertionTailCeiling` of the two-insertion tail and its five
available remainder exponents. -/

theorem sumtail_one_error_continuousOn (γ : ℝ) (K : Set ℝ) (hγ : 0 < γ)
    (hK : ∀ α ∈ K, γ/2 < α ∧ α < Q γ) :
    ContinuousOn (oneInsertionErrorCeiling γ) K := by
  have hp : Continuous (reflectionExponent γ) := by unfold reflectionExponent; fun_prop
  have hm : Continuous (oneInsertionMomentCeiling γ) := by
    exact (hp.add continuous_const).min continuous_const
  apply (hm.sub hp).continuousOn.div (continuous_const.add hm).continuousOn
  intro α hα
  obtain ⟨hpa,hpb⟩ := residue_critical_order_bounds γ α hγ (hK α hα).1 (hK α hα).2
  have hmp : 0 < oneInsertionMomentCeiling γ α := lt_min (by positivity) (by positivity)
  change 1+oneInsertionMomentCeiling γ α ≠ 0
  positivity

theorem sumtail_one_error_lt_one (γ α : ℝ) (hγ : 0 < γ)
    (hα : γ/2 < α) (hαQ : α < Q γ) : oneInsertionErrorCeiling γ α < 1 := by
  obtain ⟨hp,hpb⟩ := residue_critical_order_bounds γ α hγ hα hαQ
  have hm : 0 < oneInsertionMomentCeiling γ α := lt_min (by positivity) (by positivity)
  apply (div_lt_one (by linarith)).mpr
  linarith

/-- The ceiling is bounded by each one-point error, both shift errors and both joint errors. -/
theorem sumtail_ceiling_bounds (γ α2 α3 : ℝ) :
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α2+oneInsertionErrorCeiling γ α2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α3+oneInsertionErrorCeiling γ α3 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α2+1/2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α3+1/2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α2+reflectionExponent γ α3/2 ∧
    twoInsertionTailCeiling γ α2 α3 ≤ reflectionExponent γ α3+reflectionExponent γ α2/2 := by
  have he (α : ℝ) : (Q γ-α)/γ = reflectionExponent γ α/2 := by
    unfold reflectionExponent
    ring
  have hl := min_le_left (reflectionExponent γ α2+twoInsertionPointLoss γ α2 α3)
    (reflectionExponent γ α3+twoInsertionPointLoss γ α3 α2)
  have hr := min_le_right (reflectionExponent γ α2+twoInsertionPointLoss γ α2 α3)
    (reflectionExponent γ α3+twoInsertionPointLoss γ α3 α2)
  change twoInsertionTailCeiling γ α2 α3 ≤ _ at hl hr
  have loss (α αo : ℝ) : twoInsertionPointLoss γ α αo ≤ oneInsertionErrorCeiling γ α ∧
      twoInsertionPointLoss γ α αo ≤ 1/2 ∧
      twoInsertionPointLoss γ α αo ≤ reflectionExponent γ αo/2 := ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (by rw [← he]; exact min_le_left _ _)⟩
  refine ⟨hl.trans (add_le_add le_rfl (loss α2 α3).1),
    hr.trans (add_le_add le_rfl (loss α3 α2).1),
    hl.trans (add_le_add le_rfl (loss α2 α3).2.1),
    hr.trans (add_le_add le_rfl (loss α3 α2).2.1),
    hl.trans (add_le_add le_rfl (loss α2 α3).2.2),
    hr.trans (add_le_add le_rfl (loss α3 α2).2.2)⟩

/-! The literal one-insertion input yields variable-rate estimates for one common witness. -/

/-- Localizing only the charge compact set retains the common physical reflection coefficient. -/
theorem sumtail_uniform_one_tail_for_common_witness
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ)
    (hone : ∀
    (Kz : Set ℂ) (_hKz : IsCompact Kz) (_hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (_hKα : IsCompact Kα)
    (_hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (_hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound),
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧
        ∀ η : ℝ, 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x →
              |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
                oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) *
                  Real.rpow x (-reflectionExponent γ α)| ≤
                C * Real.rpow x (-reflectionExponent γ α - η) )
    (Kz : Set ℂ) (hKz : IsCompact Kz) (hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (hKα : IsCompact Kα) (hα : ∀ α ∈ Kα, γ/2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound)
    (B : ℝ → Ω → BrownianPath × BrownianPath) (Z : Ω → Measure ℝ)
    (hB : ∀ α ∈ Kα, IsReflectionData P γ α (B α) Z)
    (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x →
      |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
        oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z)*x^(-reflectionExponent γ α)| ≤
      C*x^(-reflectionExponent γ α-oneInsertionErrorCeiling γ α+d) := by
  let S := {q : ℂ × (ℂ → ℝ) // q.1 ∈ Kz ∧ q.2 ∈ Family q.1}
  let err (α : ℝ) (s : S) (x : ℝ) :=
    |(P {ω | ENNReal.ofReal x < localSingularMass M s.1.2 s.1.1 γ α ω}).toReal -
      oneInsertionTailCoefficient γ α s.1.1 (s.1.2 s.1.1) (reflectionBarR P γ α (B α) Z)*x^(-reflectionExponent γ α)|
  have hfixed : ∀ L : Set ℝ, IsCompact L → L ⊆ Kα → ∀ η : ℝ, 0 < η →
      (∀ α ∈ L, η < oneInsertionErrorCeiling γ α) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ α ∈ L, ∀ s : S, ∀ x : ℝ, 1 ≤ x →
        err α s x ≤ C*x^(-reflectionExponent γ α-η) := by
    intro L hL hLK η hη hηL
    obtain ⟨B',Z',_hsource,hB',happrox⟩ := hone Kz hKz hz L hL
      (fun α hαL => hα α (hLK hαL)) Family radius supBound derivBound lowerBound hFamily
    obtain ⟨C,hC,hCb⟩ := happrox η hη hηL
    refine ⟨C,hC,?_⟩
    intro α hαL s x hx
    have hb := hCb _ s.2.1 α hαL _ s.2.2 x hx
    rw [reflectionBarR_eq_of_isReflectionData P P γ α (B' α) Z' (B α) Z
      (hB' α hαL) (hB α (hLK hαL))] at hb
    simpa only [err,Real.rpow_eq_pow] using hb
  obtain ⟨C,hC,hCb⟩ := sumtail_uniform_variable_rate Kα hKα _
    _ (sumtail_one_error_continuousOn γ Kα hγ hα)
    (fun α ha => residue_oneInsertionErrorCeiling_pos γ α hγ (hα α ha).1 (hα α ha).2)
    err hfixed d hd
  refine ⟨C,hC,?_⟩
  intro z hz α hα F hF x hx
  exact hCb α hα ⟨(z,F),hz,hF⟩ x hx

/-! Prove finiteness before translating the extended-mass sum and the joint events. -/

theorem sumtail_localMass_ae_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (F : ℂ → ℝ) (z : ℂ) (α S : ℝ) (hα : γ/2 < α ∧ α < Q γ)
    (hF : ∀ x, |F x| ≤ S) : ∀ᵐ ω ∂P, localSingularMass M F z γ α ω ≠ ⊤ := by
  obtain ⟨hp,hpT⟩ := residue_critical_order_bounds γ α hγ hα.1 hα.2
  have ha : 0 < reflectionExponent γ α/2 := by positivity
  filter_upwards [(separatedTail_weighted_mass_ae_finite P X hX γ hγ hγ2 M hM α _ hα.2 ha (lt_min (by linarith) (by linarith)) z)] with ω hω
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
    (separatedTail_localSingularMass_le M F z γ α _ ENNReal.ofReal_ne_top
      (fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hF x))) ω)

theorem sumtail_extended_event_eq_real
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : Ω → ℝ≥0∞)
    (hf : ∀ᵐ ω ∂P, W ω ≠ ⊤) (x : ℝ) (hx : 0 ≤ x) :
    P.real {ω | ENNReal.ofReal x < W ω} = P.real {ω | x < (W ω).toReal} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hf] with ω hω
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hx hω)

/-! `DOZZ.twoInsertion_tail_sum_uniform` reduced to precisely the one-insertion input
`DOZZ.oneInsertion_tail_uniform`, with its full ceiling retained. -/

/-- The sole hypothesis is the literal uniform one-insertion conclusion (the statement
`DOZZ.oneInsertion_tail_uniform`). The joint-tail inequality
`DOZZ.separatedSingularMass_joint_tail`, all localization and power estimates, and the common
reflection witness are supplied here. -/
theorem sumtail_twoInsertion_tail_sum_uniform_of_oneInsertion_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Distr)
    (M : Ω → Measure ℂ) (γ : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2)
    (hX : IsEquatorGFF P X) (hM : IsGMCOf P X γ M)
    (K2 K3 : Set ℂ) (hK2 : IsCompact K2) (hK3 : IsCompact K3)
    (hpos2 : ∀ z ∈ K2, 2 ≤ ‖z‖) (hpos3 : ∀ z ∈ K3, 2 ≤ ‖z‖)
    (hsep : ∀ z2 ∈ K2, ∀ z3 ∈ K3, 3 ≤ ‖z2 - z3‖)
    (A2 A3 : Set ℝ) (hA2 : IsCompact A2) (hA3 : IsCompact A3)
    (hα2 : ∀ α ∈ A2, γ / 2 < α ∧ α < Q γ)
    (hα3 : ∀ α ∈ A3, γ / 2 < α ∧ α < Q γ)
    (F2s F3s : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (hF2 : UniformPositiveC1Family K2 F2s radius supBound derivBound lowerBound)
    (hF3 : UniformPositiveC1Family K3 F3s radius supBound derivBound lowerBound)
    (hone : ∀
    (Kz : Set ℂ) (_hKz : IsCompact Kz) (_hz : ∀ z ∈ Kz, 2 ≤ ‖z‖)
    (Kα : Set ℝ) (_hKα : IsCompact Kα)
    (_hα : ∀ α ∈ Kα, γ / 2 < α ∧ α < Q γ)
    (Family : ℂ → Set (ℂ → ℝ)) (radius supBound derivBound lowerBound : ℝ)
    (_hFamily : UniformPositiveC1Family Kz Family radius supBound derivBound lowerBound),
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α ∈ Kα, IsReflectionData P γ α (B α) Z) ∧
        ∀ η : ℝ, 0 < η → (∀ α ∈ Kα, η < oneInsertionErrorCeiling γ α) →
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ z ∈ Kz, ∀ α ∈ Kα, ∀ F ∈ Family z, ∀ x : ℝ, 1 ≤ x →
              |(P {ω | ENNReal.ofReal x < localSingularMass M F z γ α ω}).toReal -
                oneInsertionTailCoefficient γ α z (F z) (reflectionBarR P γ α (B α) Z) *
                  Real.rpow x (-reflectionExponent γ α)| ≤
                C * Real.rpow x (-reflectionExponent γ α - η) ) :
    ∃ B : ℝ → Ω → BrownianPath × BrownianPath, ∃ Z : Ω → Measure ℝ,
      IsSourceLateralProjection P X γ M Z ∧
        (∀ α, (α ∈ A2 ∨ α ∈ A3) → IsReflectionData P γ α (B α) Z) ∧
        ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 ≤ C ∧
          ∀ z2 ∈ K2, ∀ z3 ∈ K3, ∀ α2 ∈ A2, ∀ α3 ∈ A3,
            ∀ F2 ∈ F2s z2, ∀ F3 ∈ F3s z3, ∀ x : ℝ, 1 ≤ x →
              |(P {ω | ENNReal.ofReal x <
                  localSingularMass M F2 z2 γ α2 ω + localSingularMass M F3 z3 γ α3 ω}).toReal -
                (oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z) *
                    Real.rpow x (-reflectionExponent γ α2) +
                  oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z) *
                    Real.rpow x (-reflectionExponent γ α3))| ≤
                C * Real.rpow x (-(twoInsertionTailCeiling γ α2 α3 - θ)) := by
  classical
  let _ : IsProbabilityMeasure P := hX.1
  let Kz := K2 ∪ K3
  let Kα := A2 ∪ A3
  have hαK (α : ℝ) (ha : α ∈ Kα) : γ/2 < α ∧ α < Q γ := by
    rcases ha with ha | ha
    · exact hα2 α ha
    · exact hα3 α ha
  let Family (z : ℂ) : Set (ℂ → ℝ) := {F | (z ∈ K2 ∧ F ∈ F2s z) ∨ (z ∈ K3 ∧ F ∈ F3s z)}
  have hzK (z : ℂ) (hz : z ∈ Kz) : 2 ≤ ‖z‖ := by
    rcases hz with hz | hz
    · exact hpos2 z hz
    · exact hpos3 z hz
  obtain ⟨B,Z,hsource,hBall⟩ := exists_source_reflection_witness P X M γ hγ hγ2 hX hM
  have hBK (α : ℝ) (ha : α ∈ Kα) := hBall α (hαK α ha).2
  refine ⟨B,Z,hsource,hBK,?_⟩
  intro θ hθ
  let d := θ/4
  have hd : 0 < d := by positivity
  obtain ⟨C,hC,hCb⟩ := sumtail_uniform_one_tail_for_common_witness P X M γ hγ hone
    Kz (hK2.union hK3) hzK Kα (hA2.union hA3) hαK
    Family radius supBound derivBound lowerBound (by
      refine ⟨hF2.1,hF2.2.1,hF2.2.2.1,hF2.2.2.2.1,?_⟩
      intro z _ F hF
      change _ ∨ _ at hF
      rcases hF with hF | hF
      · exact hF2.2.2.2.2 z hF.1 F hF.2
      · exact hF3.2.2.2.2 z hF.1 F hF.2) B Z hBK d hd
  let H := 1+C
  have hpcont : Continuous (reflectionExponent γ) := by unfold reflectionExponent; fun_prop
  obtain ⟨m,hm,hmK⟩ := (hA2.union hA3).exists_forall_le' hpcont.continuousOn
    (fun α ha => (residue_critical_order_bounds γ α hγ (hαK α ha).1 (hαK α ha).2).1)
  let ε := min (θ/4) (m/2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεK (α : ℝ) (ha : α ∈ Kα) : ε < reflectionExponent γ α := by
    have hb := min_le_right (θ/4) (m/2)
    have hh := hmK α ha
    linarith only [hb,hh,hm]
  obtain ⟨D,hD,hDb⟩ := DOZZ.separatedSingularMass_joint_tail P X M γ hγ hγ2 hX hM
    K2 K3 hK2 hK3 hpos2 hpos3 hsep A2 A3 hA2 hA3 hα2 hα3
    F2s F3s radius supBound derivBound lowerBound hF2 hF3 ε hε
    (fun α ha => hεK α (Or.inl ha)) (fun α ha => hεK α (Or.inr ha))
  let T := 4/γ^2
  refine ⟨(1+2*H)*4^(T+1)+(2*C+D+2*((C+H*T)*2^(T+1))+2*D*2^T),by positivity,?_⟩
  intro z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem F2 hF2mem F3 hF3mem x hx
  let W2 := localSingularMass M F2 z2 γ α2
  let W3 := localSingularMass M F3 z3 γ α3
  let c2 := oneInsertionTailCoefficient γ α2 z2 (F2 z2) (reflectionBarR P γ α2 (B α2) Z)
  let c3 := oneInsertionTailCoefficient γ α3 z3 (F3 z3) (reflectionBarR P γ α3 (B α3) Z)
  have hf3 := hF3.2.2.2.2 z3 hz3 F3 hF3mem
  have hfin2 := sumtail_localMass_ae_finite P X M γ hγ hγ2 hX hM
    F2 z2 α2 supBound (hα2 α2 hα2mem) (fun x => ((hF2.2.2.2.2 z2 hz2 F2 hF2mem).2.1 x).2)
  have hfin3 := sumtail_localMass_ae_finite P X M γ hγ hγ2 hX hM
    F3 z3 α3 supBound (hα3 α3 hα3mem) (fun x => (hf3.2.1 x).2)
  have hone2 (t : ℝ) (ht : 1 ≤ t) :
      |P.real {ω | t < (W2 ω).toReal}-c2*t^(-reflectionExponent γ α2)| ≤
        C*t^(-reflectionExponent γ α2-oneInsertionErrorCeiling γ α2+d) := by
    have hb := hCb z2 (Or.inl hz2) α2 (Or.inl hα2mem) F2 (Or.inl ⟨hz2,hF2mem⟩) t ht
    change |P.real {ω | ENNReal.ofReal t < W2 ω}-c2*t^(-reflectionExponent γ α2)| ≤ _ at hb
    rw [sumtail_extended_event_eq_real P W2 hfin2 t (by linarith)] at hb
    exact hb
  have hone3 (t : ℝ) (ht : 1 ≤ t) :
      |P.real {ω | t < (W3 ω).toReal}-c3*t^(-reflectionExponent γ α3)| ≤
        C*t^(-reflectionExponent γ α3-oneInsertionErrorCeiling γ α3+d) := by
    have hb := hCb z3 (Or.inr hz3) α3 (Or.inr hα3mem) F3 (Or.inr ⟨hz3,hF3mem⟩) t ht
    change |P.real {ω | ENNReal.ofReal t < W3 ω}-c3*t^(-reflectionExponent γ α3)| ≤ _ at hb
    rw [sumtail_extended_event_eq_real P W3 hfin3 t (by linarith)] at hb
    exact hb
  have hcoeff (c p e : ℝ) (W : Ω → ℝ≥0∞)
      (hb : |P.real {ω | 1 < (W ω).toReal}-c*1^(-p)| ≤ C*1^(-p-e+d)) : |c| ≤ H := by
    simp only [Real.one_rpow,mul_one] at hb
    have hh := abs_le.mp hb
    have hn : 0 ≤ P.real {ω | 1 < (W ω).toReal} := measureReal_nonneg
    have hp : P.real {ω | 1 < (W ω).toReal} ≤ 1 := measureReal_le_one
    dsimp [H]
    apply abs_le.mpr
    constructor <;> linarith only [hh.1,hh.2,hn,hp]
  have hjoint (u v : ℝ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
      P.real {ω | u < (W2 ω).toReal ∧ v < (W3 ω).toReal} ≤
        D*u^(-reflectionExponent γ α2+ε)*v^(-reflectionExponent γ α3+ε) := by
    have hb := hDb z2 hz2 z3 hz3 α2 hα2mem α3 hα3mem F2 hF2mem F3 hF3mem u v hu hv
    conv at hb => lhs; equals P.real {ω | u < (W2 ω).toReal ∧ v < (W3 ω).toReal} =>
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [hfin2,hfin3] with ω h2 h3
      exact propext (and_congr (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) h2)
        (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) h3))
    simpa only [Real.rpow_eq_pow] using hb
  obtain ⟨hp2,hp2T⟩ := residue_critical_order_bounds γ α2 hγ (hα2 α2 hα2mem).1 (hα2 α2 hα2mem).2
  obtain ⟨hp3,hp3T⟩ := residue_critical_order_bounds γ α3 hγ (hα3 α3 hα3mem).1 (hα3 α3 hα3mem).2
  obtain ⟨hb2,hb3,hs2,hs3,hj2,hj3⟩ := sumtail_ceiling_bounds γ α2 α3
  have hb := sumtail_real_sum_error P (fun ω => (W2 ω).toReal) (fun ω => (W3 ω).toReal)
    (ENNReal.measurable_toReal.comp_aemeasurable (localSingularMass_aemeasurable P X hX γ hγ hγ2 M hM F3 hf3.1 z3 α3))
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    T _ _ _ _ d ε (twoInsertionTailCeiling γ α2 α3) θ C H D c2 c3
    hp2 hp3 hp2T.le hp3T.le
    (sumtail_one_error_lt_one γ α2 hγ (hα2 α2 hα2mem).1 (hα2 α2 hα2mem).2).le
    (sumtail_one_error_lt_one γ α3 hγ (hα3 α3 hα3mem).1 (hα3 α3 hα3mem).2).le
    hd.le (by dsimp [d]; linarith only [hθ]) hε.le (by
      have hb := min_le_left (θ/4) (m/2)
      linarith only [hb,hθ]) hC (by linarith only [hC]) hD (hcoeff c2 _ _ W2 (hone2 1 le_rfl)) (hcoeff c3 _ _ W3 (hone3 1 le_rfl)) hb2 hb3 hs2 hs3 hj2 hj3 hone2 hone3 hjoint x hx
  conv at hb => lhs; rhs; lhs; equals P.real {ω | ENNReal.ofReal x < W2 ω+W3 ω} =>
    symm
    rw [sumtail_extended_event_eq_real P _ (by
      filter_upwards [hfin2,hfin3] with ω h2 h3
      exact ENNReal.add_ne_top.mpr ⟨h2,h3⟩) x (by linarith)]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hfin2,hfin3] with ω h2 h3
    rw [ENNReal.toReal_add h2 h3]
  have he : -(twoInsertionTailCeiling γ α2 α3-θ) = -twoInsertionTailCeiling γ α2 α3+θ := by ring
  simpa [W2,W3,c2,c3,Measure.real,Real.rpow_eq_pow,he] using hb

/-! Proof of `DOZZ.twoInsertion_tail_sum_uniform` ([KRV, Lemma 7.3]), with every input supplied by
the one-insertion theorem `DOZZ.oneInsertion_tail_uniform` and the separated joint-tail inequality
`DOZZ.separatedSingularMass_joint_tail`. -/

end DOZZ.Proofs
