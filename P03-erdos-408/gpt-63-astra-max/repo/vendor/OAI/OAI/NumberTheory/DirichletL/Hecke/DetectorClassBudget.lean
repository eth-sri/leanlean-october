module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorFiberPartition

@[expose] public noncomputable section

namespace OAI.SevenEighths.HeckeDetectorBatch
open scoped Classical
open HeckeFamily HeckeInverseAmplification HeckeDetectorRawFiber HeckeDetectorFiberPartition
open HeckeDetectorSupportedWitness HeckeDetectorWitnessRows HeckeDetectorPhysicalSelection

structure Batch (M : Ideal O) (H : Subgroup (O ⧸ M)ˣ) (Label Slot : Type*)
    (U a ε tstar T allowance : ℝ) (i : ℕ) where
  rows : Finset FreeRow
  family : FreeRow→Label→Character
  witness : ∀ u,SupportedWitness (family u) U a ε tstar T allowance i
  row_norm : ∀ u∈rows,𝒩 ⟮u.val⟯≤U
  data : Label→RowData
  reverse : Label→Bool
  row_coeff : ∀ u∈rows,∀ j,∀ I : Ideal O,idealCoeff (family u j) I=
    if reverse j then starRingEnd ℂ <| idealCoeff (data j |>.character ⟨u.val,u.property.1⟩) I
    else idealCoeff (data j |>.character ⟨u.val,u.property.1⟩) I
  slots : Finset Slot
  profile : Slot→ℝ→ℂ
  upper : Slot→ℝ
  widths : Slot→ℝ
  external : Slot→ℂ
  mesh : ℝ
  binWidth : ℝ
  mesh_nonneg : 0≤mesh
  binWidth_pos : 0<binWidth
  widths_pos : ∀ s∈slots,0<widths s
  widths_mesh : ∀ s∈slots,widths s≤mesh
  supply : 7/37≤∑ s∈slots,widths s

variable {M : Ideal O} {H : Subgroup (O ⧸ M)ˣ} {Label Slot : Type*}
  {U a ε tstar T allowance : ℝ} {i : ℕ}

section
variable (B : Batch M H Label Slot U a ε tstar T allowance i)

abbrev Batch.Bin :=
  BinLabel B.slots ((2*a-1)/2) B.binWidth

variable (bin : B.Bin) (j : Label) (J K : Fin <| dyadicLength U)

def Batch.fiberRows : Finset FreeRow :=
  fiber B.rows B.family U a ε tstar T allowance i B.witness B.slots B.binWidth B.binWidth_pos B.widths
    (physical M H (fun u : FreeRow => u.val) B.profile B.upper B.widths B.external U) bin j J K

def Batch.fiber
    (hne : B.fiberRows bin j J K |>.Nonempty) : Fiber M H Label Slot U a ε tstar T allowance i :=
  toFiber M H B.rows B.family U a ε tstar T allowance i B.witness B.row_norm B.data B.reverse
    B.row_coeff B.slots B.profile B.upper B.widths B.external B.mesh B.binWidth B.mesh_nonneg
    B.binWidth_pos B.widths_pos B.widths_mesh B.supply bin j J K hne

end

variable [Fintype Label] (B : Batch M H Label Slot U a ε tstar T allowance i)

theorem Batch.card_eq_sum_fibers :
    B.rows.card=∑ bin : B.Bin, ∑ j : Label, ∑ J : Fin (dyadicLength U), ∑ K : Fin (dyadicLength U),
      (B.fiberRows bin j J K).card :=
  HeckeDetectorFiberPartition.card_eq_sum_fibers B.rows B.family U a ε tstar T allowance i B.witness
    B.slots B.binWidth B.binWidth_pos B.widths
    <| physical M H (fun u => u.val) B.profile B.upper B.widths B.external U

theorem Batch.card_bound (C : ℝ) (exponent : B.Bin→ℝ) (hC : 0≤C) (hU : 0<U)
    (hfiber : ∀ bin j J K,∀ hne : B.fiberRows bin j J K |>.Nonempty,
      (B.fiber bin j J K hne |>.rows.card : ℝ)≤C*U^exponent bin) :
    (B.rows.card : ℝ)≤(Fintype.card Label : ℝ)*(dyadicLength U : ℝ)^2*C*
      ∑ bin : B.Bin,U^exponent bin := by
  have he : (B.rows.card : ℝ)=∑ bin : B.Bin, ∑ j : Label,
      ∑ J : Fin (dyadicLength U), ∑ K : Fin (dyadicLength U),
        (B.fiberRows bin j J K |>.card : ℝ) := by exact_mod_cast B.card_eq_sum_fibers
  rw [he]
  calc
    _ ≤ ∑ bin : B.Bin, ∑ j : Label, ∑ J : Fin (dyadicLength U), ∑ K : Fin (dyadicLength U),
        C*U^exponent bin := by
      apply Finset.sum_le_sum
      intro bin _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro J _
      apply Finset.sum_le_sum
      intro K _
      by_cases hn : (B.fiberRows bin j J K).Nonempty
      · exact hfiber bin j J K hn
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
        simp only [Finset.card_empty,Nat.cast_zero]
        positivity
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp_rw [←mul_assoc]
      rw [←Finset.mul_sum]
      ring

end OAI.SevenEighths.HeckeDetectorBatch

namespace OAI.SevenEighths.HeckeDetectorClassBudget
open scoped Classical
open Filter HeckeDetectorFiberPartition HeckeDetectorWitnessRows

def alphabetBound (mesh : ℝ) : ℕ := 2+(⌈(1/2 : ℝ)/mesh⌉+1 : ℤ).toNat

section
variable {Slot : Type*} (slots : Finset Slot) (cap mesh : ℝ) (hcap : cap≤1/2) (hm : 0<mesh)
include hcap hm

theorem labels_card_le :
    (HeckePrimeAmplitudeBins.labels cap mesh).card≤alphabetBound mesh := by
  have hsub : Finset.Icc (0 : ℤ) ⌈cap/mesh⌉ ⊆ Finset.Icc (0 : ℤ) ⌈(1/2 : ℝ)/mesh⌉ := fun n hn => Finset.mem_Icc.mpr ⟨Finset.mem_Icc.mp hn |>.1,Finset.mem_Icc.mp hn |>.2.trans <| Int.ceil_mono <| div_le_div_of_nonneg_right hcap hm.le⟩
  have h1 := Finset.card_insert_le (0 : ℝ)
    <| insert cap <| Finset.Icc (0 : ℤ) ⌈cap/mesh⌉ |>.image fun n : ℤ => mesh*(n : ℝ)
  have h2 := Finset.card_insert_le cap
    <| Finset.Icc (0 : ℤ) ⌈cap/mesh⌉ |>.image fun n : ℤ => mesh*(n : ℝ)
  have h3 := Finset.card_image_le (s:=Finset.Icc (0 : ℤ) ⌈cap/mesh⌉)
    (f:=fun n : ℤ => mesh*(n : ℝ))
  have h4 := Finset.card_le_card hsub
  simp only [Int.card_Icc,sub_zero] at h4 h3
  unfold HeckePrimeAmplitudeBins.labels alphabetBound
  omega

theorem bin_card_le :
    Fintype.card (BinLabel slots cap mesh)≤alphabetBound mesh^slots.card := by
  simpa only [BinLabel,Fintype.card_fun,Fintype.card_coe] using
    Nat.pow_le_pow_left (labels_card_le cap mesh hcap hm) slots.card

end

theorem dyadic_cost_eventually (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ U : ℝ in atTop,(dyadicLength U : ℝ)^2≤K*U^η := by
  let K := 625/Real.log 2^2
  have hK : 0≤K := by positivity
  have hlog := isLittleO_log_rpow_rpow_atTop (2 : ℝ) hη |>.bound (by norm_num : (0 : ℝ)<1)
  refine ⟨K,hK,?_⟩
  filter_upwards [hlog,eventually_ge_atTop (2 : ℝ)] with U hlog hU
  have hUp : 0<U := by linarith
  have hs : Real.log U^2≤U^η := by
    simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg <| sq_nonneg <| Real.log U,
      abs_of_nonneg <| Real.rpow_nonneg hUp.le _,one_mul] using hlog
  exact le_trans (HeckeDetectorBudget.source_pair_count_bound U hU) <| le_of_eq_of_le (by unfold K Real.logb; ring) <| mul_le_mul_of_nonneg_left hs hK

end OAI.SevenEighths.HeckeDetectorClassBudget
