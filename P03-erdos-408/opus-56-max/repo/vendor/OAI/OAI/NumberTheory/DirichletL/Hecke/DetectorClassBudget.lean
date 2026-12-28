module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorBatch
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationBudget

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.HeckeDetectorClassBudget

open HeckeDetectorFiberPartition HeckeDetectorWitnessRows

def alphabetBound (mesh)  := 2+(⌈(1/2 : ℝ)/mesh⌉+1 : ℤ).toNat

theorem bin_card_le {Slot } (slots : Finset Slot) (cap mesh)
    (hcap : cap≤1/2) (hm : 0<mesh) :
    Fintype.card (BinLabel slots cap mesh)≤ alphabetBound mesh ^slots.card := by
  simpa  using
    Nat.pow_le_pow_left (by
        have hceil : ⌈cap/mesh⌉≤⌈ 1/2 /mesh⌉ :=
          by gcongr
        have h1 := Finset.card_insert_le 0
          (insert cap ((Finset.Icc (0 : ℤ) ⌈cap/mesh⌉).image (fun n : ℤ => mesh*n)))
        have h2 := Finset.card_insert_le cap
          ((Finset.Icc (0 : ℤ) ⌈cap/mesh⌉).image (fun n : ℤ => mesh*n))
        have h3 := Finset.card_image_le (s:=Finset.Icc 0 ⌈cap/mesh⌉)
          (f:=fun n => mesh*n)
        have h4 := Finset.card_le_card (show Finset.Icc (0 : ℤ) ⌈cap/mesh⌉ ⊆ Finset.Icc (0 : ℤ) ⌈(1/2 : ℝ)/mesh⌉ by grind)
        simp only [Int.card_Icc,sub_zero] at h4 h3
        unfold HeckePrimeAmplitudeBins.labels alphabetBound
        omega) slots.card

theorem dyadic_cost_eventually (η : ℝ) (hη : 0<η) :
    ∃ K,0≤K ∧ ∀ᶠ U : ℝ in atTop,(dyadicLength U : ℝ)^2≤K*U^η := by
  let K := 625/ Real.log 2 ^2
  have hK : 0≤K := by positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη).bound (by norm_num : (0 : ℝ)<1)
  refine ⟨K,hK,?_⟩
  filter_upwards [hlog,eventually_ge_atTop (2 : ℝ)] with U hlog hU
  calc
    _ ≤ _ := HeckeDetectorBudget.source_pair_count_bound U hU
    _ = _ := by unfold K Real.logb; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (show Real.log U ^2≤U^η by
        simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log U)),
          abs_of_nonneg (Real.rpow_nonneg (show 0<U by linarith).le _),one_mul] using hlog) hK
