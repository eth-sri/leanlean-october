module

public import OAI.NumberTheory.DirichletL.PrimeRows.PhysicalBound
public import OAI.NumberTheory.DirichletL.Detector.HighAbsolute

public section

namespace OAI

open scoped Classical

namespace SevenEighths.ProbeHighRowFamily

open HeckeInverseAmplification ProbePhysical ActualEisensteinCubic

local notation "O" => HeckeFamily.O

lemma freeRow_count (R : Finset FreeRow) (H : ℝ) (hH : 1≤H)
    (hR : ∀u∈R,((Ideal.span {u.val}:Ideal O).absNorm:ℝ)≤H) :
    (R.card:ℝ)≤128*H := by
  have hc := DescentFiberCost.finite_element_count_real (R.image Subtype.val) H hH (by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    rw [eisEmbedding_norm_sq_eq_absNorm_span]
    grind)
  rwa [Finset.card_image_of_injective R Subtype.val_injective] at hc

lemma frequencyWeight_ideal_norm (z) (u : FreeRow) :
    ‖frequencyWeight z ⟨u.val,u.property.1⟩‖=
      ((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(-z.re) := by
  unfold frequencyWeight elementNorm
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
        (Ideal.span_singleton_eq_bot.not.mpr u.property.1))),Complex.neg_re]

lemma dyadic_weighted_rows (a r C U) (hC : 0≤C) (hU : 1≤U)
    (R)
    (hR : ∀u∈R,U≤((Ideal.span {u.val}:Ideal O).absNorm:ℝ) ∧
      (Ideal.span {u.val}:Ideal O).absNorm ≤2*U)
    (F : FreeRow→ℝ) (hF : ∀u∈R,F u≤C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^a)
    (z : ℂ) (hz : z.re=r) :
    ∑u∈R,‖frequencyWeight z ⟨u.val,u.property.1⟩‖*F u ≤
      256*C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(1+a-r) := by
  have hU0 : 0<U := by linarith
  have hA := ProbeSelectedPrimeSums.annularPower_nonneg 1 2 (a-r) (by norm_num)
  calc
    _ ≤ ∑u∈R,C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(a-r) := by
      apply Finset.sum_le_sum
      intro u hu
      have hN : 0<((Ideal.span {u.val}:Ideal O).absNorm:ℝ) := by grind
      rw [frequencyWeight_ideal_norm,hz]
      calc
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left (hF u hu) (Real.rpow_nonneg hN.le _)
        _ = C*((Ideal.span {u.val}:Ideal O).absNorm:ℝ)^(a-r) := by
          rw [show a-r= -r +a by ring,Real.rpow_add hN]
          ring
        _ ≤ _ := by
          nlinarith [ProbeSelectedPrimeSums.annular_rpow 1 2 U ((Ideal.span {u.val}:Ideal O).absNorm:ℝ) (a-r) (by norm_num) (by norm_num) hU0 (by grind) (hR u hu).2]
    _ = (R.card:ℝ)*(C*ProbeSelectedPrimeSums.annularPower 1 2 (a-r)*U^(a-r)) := by simp
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (show (R.card:ℝ)≤256*U by
          linarith [freeRow_count R _ (by linarith) (fun u hu=>(hR u hu).2)]) (by positivity)
    _ = _ := by
      have hp : U*U^(a-r)=U^(1+a-r) := by
        rw [show 1+a-r=1+(a-r) by ring,Real.rpow_add hU0,Real.rpow_one]
      grind
