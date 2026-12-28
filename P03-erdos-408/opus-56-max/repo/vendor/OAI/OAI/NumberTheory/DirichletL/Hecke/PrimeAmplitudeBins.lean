module

public import OAI.NumberTheory.DirichletL.Hecke.PrimeRay
public import OAI.NumberTheory.DirichletL.Hecke.DetectorSlotSelection

@[expose] public noncomputable section

namespace OAI

open Set

namespace SevenEighths.HeckePrimeAmplitudeBins

section
variable (P cap mesh : ℝ) (Q : ℂ)

def amplitude  :=
  if Q=0 then 0 else min cap (max 0 (mesh* ⌊Real.log ‖Q‖/(mesh*Real.log P)⌋))

theorem amplitude_bounds (hcap : 0≤cap) :
    0≤amplitude P cap mesh Q ∧ amplitude P cap mesh Q≤cap := by
  unfold amplitude
  grind

end

def labels (cap mesh)  :=
  insert 0 (insert cap ((Finset.Icc 0 ⌈cap/mesh⌉).image (fun n : ℤ => mesh*(n : ℝ))))

theorem amplitude_mem_labels (P cap mesh) (Q) (hm : 0<mesh) :
    amplitude P cap mesh Q∈labels cap mesh := by
  by_cases hQ : Q=0
  · simp [amplitude,hQ,labels]
  let n : ℤ := ⌊Real.log ‖Q‖/(mesh*Real.log P)⌋
  rw [show amplitude P cap mesh Q=min cap (max 0 (mesh*n)) by
      simp only [amplitude,ite_eq_right hQ]
      rfl]
  by_cases hc : cap≤max 0 (mesh*n)
  · rw [min_eq_left hc]
    simp [labels]
  rw [min_eq_right (le_of_not_ge hc)]
  by_cases hn : mesh*n≤0
  · rw [max_eq_left hn]
    simp [labels]
  rw [max_eq_right (lt_of_not_ge hn).le]
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  apply Finset.mem_image.mpr
  refine ⟨n,Finset.mem_Icc.mpr ⟨?_,?_⟩,rfl⟩
  · exact_mod_cast show 0≤(n : ℝ) by nlinarith
  · exact_mod_cast (show n≤cap/mesh by
        apply (le_div_iff₀ hm).mpr
        grind).trans (Int.le_ceil _)

theorem squared_spike (U w cap mesh) (Q) (hU : 1<U) (hw : 0<w)
    (hm : 0<mesh) (hg : 0<amplitude (U^w) cap mesh Q) :
    U^(2*w*amplitude (U^w) cap mesh Q)≤‖Q‖^2 := by
  have hb := show (U ^ w)^ amplitude (U ^ w) cap mesh Q ≤‖Q‖ by
      have hP := (Real.one_lt_rpow hU hw)
      have hQ : Q≠0 := by intro h; simp [amplitude,h] at hg
      have hl := Real.log_pos hP
      let n : ℤ := ⌊Real.log ‖Q‖/(mesh*Real.log (U ^ w))⌋
      have hpos : 0<mesh*n := by
        have hmin : amplitude (U ^ w) cap mesh Q≤max 0 (mesh*n) := by
          simp only [amplitude,ite_eq_right hQ]
          grind
        grind
      have hn' := (le_div_iff₀ (mul_pos hm hl)).mp (show n≤Real.log ‖Q‖/(mesh*Real.log (U ^ w)) from Int.floor_le _)
      have hb : amplitude (U ^ w) cap mesh Q*Real.log (U ^ w)≤Real.log ‖Q‖ := by
        rw [show amplitude (U ^ w) cap mesh Q=min cap (mesh*n) by
            simp only [amplitude,ite_eq_right hQ]
            grind]
        nlinarith [mul_le_mul_of_nonneg_right (min_le_right cap (mesh*n)) hl.le]
      apply (Real.log_le_log_iff (by positivity) (norm_pos_iff.mpr hQ)).mp
      rwa [Real.log_rpow (by linarith)]
  convert (sq_le_sq₀ (Real.rpow_nonneg (Real.rpow_nonneg (by linarith) _) _) (norm_nonneg _)).mpr hb using 1
  rw [←Real.rpow_natCast,←Real.rpow_mul (Real.rpow_nonneg (by linarith) _),
    ←Real.rpow_mul (by linarith)]
  congr 1
  ring
