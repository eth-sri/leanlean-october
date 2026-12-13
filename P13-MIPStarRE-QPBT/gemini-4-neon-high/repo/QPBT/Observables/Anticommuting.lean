module

public import QPBT.Algebra.SelfDualBasisTheorems
public import QPBT.Test.PauliBasisTest

@[expose] public section

namespace MIPStarRE.QPBT

open MIPStarRE.LDT

noncomputable section

abbrev PauliTuple (P : AdmissibleParams) :=
  (Fin P.m → PauliScalar P) × (Fin P.m → PauliScalar P) × PauliScalar P × PauliScalar P

def IsAnticommuting {P : AdmissibleParams} (ω : PauliTuple P) : Prop :=
  gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ≠ 0

def IsCommuting {P : AdmissibleParams} (ω : PauliTuple P) : Prop :=
  gammaValue P ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 = 0

noncomputable instance instDecidablePredPauliTupleIsAnticommuting (P : AdmissibleParams) :
    DecidablePred (@IsAnticommuting P) := Classical.decPred _

noncomputable instance instDecidablePredPauliTupleIsCommuting (P : AdmissibleParams) :
    DecidablePred (@IsCommuting P) := Classical.decPred _

def anticommProb (P : AdmissibleParams) : ℝ :=
  ((Finset.univ.filter (@IsAnticommuting P)).card : ℝ) / Fintype.card (PauliTuple P)

def commProb (P : AdmissibleParams) : ℝ :=
  ((Finset.univ.filter (@IsCommuting P)).card : ℝ) / Fintype.card (PauliTuple P)

private theorem gammaValue_eq_trace_prod (P : AdmissibleParams)
    (uX uZ : Fin P.m → PauliScalar P) (rX rZ : PauliScalar P) :
    gammaValue P uX uZ rX rZ =
      fixedBinTrace P.model (rZ * (rX * ∏ i : Fin P.m, (1 + uX i + uZ i))) := by
  haveI : CharP (PauliScalar P) 2 :=
    (Algebra.charP_iff (ZMod 2) (PauliScalar P) 2).mp (ZMod.charP 2)
  unfold gammaValue; congr 1
  rw [← sum_indicatorVec_mul_indicatorVec uX uZ]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private theorem two_mul_card_anticommuting (P : AdmissibleParams) :
    2 * (Finset.univ.filter (@IsAnticommuting P)).card =
      P.q ^ (P.m + 1) * (P.q - 1) ^ (P.m + 1) := by
  classical
  haveI : CharP (PauliScalar P) 2 :=
    (Algebra.charP_iff (ZMod 2) (PauliScalar P) 2).mp (ZMod.charP 2)
  have h2 : (2 : PauliScalar P) = 0 := CharTwo.two_eq_zero
  have hK : Fintype.card (PauliScalar P) = P.q := @FieldModel.card P.q P.model.toFieldModel
  set N := (Finset.univ.filter (fun a : PauliScalar P => fixedBinTrace P.model a ≠ 0)).card with hNdef
  have hN : 2 * N = P.q := by
    have hpos : 0 < P.model.basisDim := by obtain ⟨j, hj⟩ := P.model.basisDimOdd; omega
    let b := P.model.basis ⟨0, hpos⟩
    have hb : fixedBinTrace P.model b = 1 := fixedFieldModel_trace_basis_eq_one P.model ⟨0, hpos⟩
    have hadd : ∀ x y : PauliScalar P,
        fixedBinTrace P.model (x + y) = fixedBinTrace P.model x + fixedBinTrace P.model y :=
      fun x y => by simp [fixedBinTrace, binTrace]
    have himg : (Finset.univ.filter (fun a : PauliScalar P => fixedBinTrace P.model a = 0)).image (· + b) =
        Finset.univ.filter (fun a : PauliScalar P => fixedBinTrace P.model a ≠ 0) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c, hc, rfl⟩; rw [hadd, hc, hb]; simp
      · intro ha
        refine ⟨a + b, ?_, by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
        have h1 : fixedBinTrace P.model a = 1 := by
          revert ha; generalize fixedBinTrace P.model a = t; revert t; decide
        rw [hadd, h1, hb]; decide
    have hcard : (Finset.univ.filter (fun a : PauliScalar P => fixedBinTrace P.model a = 0)).card = N := by
      rw [hNdef, ← himg, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h)]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun a : PauliScalar P => fixedBinTrace P.model a = 0)
    simp only [Finset.card_univ, hK, ← ne_eq] at hsplit; omega
  have hinner : ∀ c : PauliScalar P,
      (∑ r : PauliScalar P, if fixedBinTrace P.model (r * c) ≠ 0 then (1 : ℕ) else 0) =
        if c = 0 then 0 else N := fun c => by
    by_cases hc : c = 0
    · subst hc; simp [fixedBinTrace, binTrace]
    · rw [if_neg hc, hNdef, Finset.card_filter]
      exact Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun _ => rfl
  have hnzcard : (Finset.univ.filter (fun x : PauliScalar P => x ≠ 0)).card = P.q - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hK]
  have hmid : ∀ dd : PauliScalar P,
      (∑ rX : PauliScalar P, if rX * dd = 0 then (0 : ℕ) else N) =
        if dd = 0 then 0 else (P.q - 1) * N := fun dd => by
    by_cases hd : dd = 0
    · subst hd; simp
    · have hcong : ∀ rX : PauliScalar P, (if rX * dd = 0 then (0 : ℕ) else N) = if rX = 0 then 0 else N :=
        fun rX => by by_cases hr : rX = 0 <;> simp [hr, hd]
      rw [if_neg hd, Finset.sum_congr rfl fun rX _ => hcong rX, Finset.sum_ite]
      simp [← ne_eq, hnzcard]
  have hDcard : ∀ uX : Fin P.m → PauliScalar P,
      (Finset.univ.filter (fun uZ : Fin P.m → PauliScalar P =>
        (∏ i : Fin P.m, (1 + uX i + uZ i)) ≠ 0)).card = (P.q - 1) ^ P.m := fun uX => by
    have hset : Finset.univ.filter (fun uZ : Fin P.m → PauliScalar P =>
          (∏ i : Fin P.m, (1 + uX i + uZ i)) ≠ 0) =
        Fintype.piFinset (fun i : Fin P.m => Finset.univ.erase (1 + uX i)) := by
      ext uZ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_erase, and_true, Finset.prod_eq_zero_iff, not_exists, not_and, ne_eq]
      exact ⟨fun h i hi => h i (by rw [hi]; linear_combination (1 + uX i) * h2),
        fun h i hi => h i (by linear_combination hi - (1 + uX i) * h2)⟩
    rw [hset, Fintype.card_piFinset]
    simp [Finset.card_erase_of_mem, Finset.card_univ, hK]
  have hcount : (Finset.univ.filter (@IsAnticommuting P)).card =
      P.q ^ P.m * ((P.q - 1) ^ P.m * ((P.q - 1) * N)) := by
    rw [Finset.card_filter]; simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ _uX : Fin P.m → PauliScalar P, (P.q - 1) ^ P.m * ((P.q - 1) * N) := by
          refine Finset.sum_congr rfl fun uX _ => ?_
          rw [show (P.q - 1) ^ P.m * ((P.q - 1) * N) =
              ∑ uZ : Fin P.m → PauliScalar P,
                if (∏ i : Fin P.m, (1 + uX i + uZ i)) = 0 then 0 else (P.q - 1) * N by
            rw [Finset.sum_ite]; simp [← ne_eq, hDcard uX]]
          refine Finset.sum_congr rfl fun uZ _ => ?_
          rw [← hmid (∏ i : Fin P.m, (1 + uX i + uZ i))]
          refine Finset.sum_congr rfl fun rX _ => ?_
          rw [← hinner (rX * ∏ i : Fin P.m, (1 + uX i + uZ i))]
          exact Finset.sum_congr rfl fun rZ _ => by simp [IsAnticommuting, gammaValue_eq_trace_prod]
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; simp [hK]
  rw [hcount, show 2 * (P.q ^ P.m * ((P.q - 1) ^ P.m * ((P.q - 1) * N))) =
      P.q ^ P.m * ((P.q - 1) ^ P.m * ((P.q - 1) * (2 * N))) by ring, hN, pow_succ, pow_succ]; ring

private theorem anticommProb_eq (P : AdmissibleParams) :
    anticommProb P = (1 - (P.q : ℝ)⁻¹) ^ (P.m + 1) / 2 := by
  have hq2 : 2 ≤ P.q := P.hq.two_le
  have hqR : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (by omega : 0 < P.q)
  have hcast : ((2 * (Finset.univ.filter (@IsAnticommuting P)).card : ℕ) : ℝ) =
      ((P.q ^ (P.m + 1) * (P.q - 1) ^ (P.m + 1) : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_anticommuting P
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ P.q), Nat.cast_one, Nat.cast_ofNat] at hcast
  have hcard : Fintype.card (PauliTuple P) = P.q ^ P.m * (P.q ^ P.m * (P.q * P.q)) := by
    simp [PauliTuple, Fintype.card_prod, @FieldModel.card P.q P.model.toFieldModel]
  rw [anticommProb, show ((Finset.univ.filter (@IsAnticommuting P)).card : ℝ) =
      (P.q : ℝ) ^ (P.m + 1) * ((P.q : ℝ) - 1) ^ (P.m + 1) / 2 by linarith,
    hcard, show (1 : ℝ) - (P.q : ℝ)⁻¹ = ((P.q : ℝ) - 1) / (P.q : ℝ) by field_simp, div_pow]
  push_cast; field_simp; ring

theorem commProb_ge_half (P : AdmissibleParams) : 1 / 2 ≤ commProb P := by
  classical
  have hq2 : 2 ≤ P.q := P.hq.two_le
  have hqR : (2 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq2
  have hpos : (0 : ℝ) < (Fintype.card (PauliTuple P) : ℝ) := by
    have hq : 0 < P.q := by omega
    have hcard : Fintype.card (PauliTuple P) = P.q ^ P.m * (P.q ^ P.m * (P.q * P.q)) := by
      simp [PauliTuple, Fintype.card_prod, @FieldModel.card P.q P.model.toFieldModel]
    exact_mod_cast (hcard ▸ Nat.mul_pos (pow_pos hq _) (Nat.mul_pos (pow_pos hq _) (Nat.mul_pos hq hq)))
  have hsum : (Finset.univ.filter (@IsCommuting P)).card + (Finset.univ.filter (@IsAnticommuting P)).card =
      Fintype.card (PauliTuple P) := by
    rw [show Finset.univ.filter (@IsAnticommuting P) = Finset.univ.filter (fun ω => ¬ @IsCommuting P ω) from
      Finset.filter_congr fun _ _ => by simp [IsAnticommuting, IsCommuting]]
    exact Finset.card_filter_add_card_filter_not _
  have hcomp : commProb P = 1 - anticommProb P := by
    have hs : ((Finset.univ.filter (@IsCommuting P)).card : ℝ) +
        ((Finset.univ.filter (@IsAnticommuting P)).card : ℝ) = (Fintype.card (PauliTuple P) : ℝ) := by
      exact_mod_cast hsum
    rw [commProb, anticommProb, eq_sub_iff_add_eq, ← add_div, hs, div_self hpos.ne']
  have h0 : (0 : ℝ) ≤ 1 - (P.q : ℝ)⁻¹ := by
    have : (P.q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
  have hle : (1 - (P.q : ℝ)⁻¹) ^ (P.m + 1) ≤ 1 :=
    pow_le_one₀ h0 (by have : (0 : ℝ) ≤ (P.q : ℝ)⁻¹ := (by positivity); linarith)
  rw [hcomp, anticommProb_eq]; linarith

theorem anticommProb_ge_of_m_le_q (P : AdmissibleParams) (hmq : P.m ≤ P.q) :
    (2 : ℝ) ^ (-4 : ℤ) ≤ anticommProb P := by
  have hq2 : 2 ≤ P.q := P.hq.two_le
  have hqR : (2 : ℝ) ≤ (P.q : ℝ) := by exact_mod_cast hq2
  have h0 : (0 : ℝ) ≤ 1 - (P.q : ℝ)⁻¹ := by
    have : (P.q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith
  have h1 : (1 : ℝ) - (P.q : ℝ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ (P.q : ℝ)⁻¹ := (by positivity); linarith
  have hmain : (1 : ℝ) / 8 ≤ (1 - (P.q : ℝ)⁻¹) ^ (P.m + 1) := by
    rcases P.hq.eq_two_or_eight_dvd with hq | ⟨j, hj⟩
    · rw [show (1 : ℝ) - (P.q : ℝ)⁻¹ = 1 / 2 by rw [hq]; norm_num]
      exact (show (1 : ℝ) / 8 = (1 / 2 : ℝ) ^ 3 by norm_num).le.trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    · have hj1 : 1 ≤ j := by omega
      have hbern : (7 : ℝ) / 8 ≤ (1 - (P.q : ℝ)⁻¹) ^ j := by
        have hb := one_add_mul_le_pow (a := -(P.q : ℝ)⁻¹) (by linarith) j
        have hrw : (1 : ℝ) + (j : ℝ) * (-(P.q : ℝ)⁻¹) = 7 / 8 := by
          rw [hj]; push_cast; field_simp; ring
        rwa [hrw, show (1 : ℝ) + -(P.q : ℝ)⁻¹ = 1 - (P.q : ℝ)⁻¹ by ring] at hb
      have hpow : ((7 : ℝ) / 8) ^ 9 ≤ (1 - (P.q : ℝ)⁻¹) ^ (9 * j) := by
        rw [mul_comm, pow_mul]; gcongr
      have hstep := pow_le_pow_of_le_one h0 h1 (show P.m + 1 ≤ 9 * j by omega)
      linarith [show (1 : ℝ) / 8 ≤ ((7 : ℝ) / 8) ^ 9 by norm_num]
  rw [anticommProb_eq, show (2 : ℝ) ^ (-4 : ℤ) = 1 / 8 / 2 by norm_num]; linarith

def anticommTupleDist (P : AdmissibleParams) : Distribution (PauliTuple P) :=
  Distribution.uniformOnFinset (Finset.univ.filter (@IsAnticommuting P))

def commTupleDist (P : AdmissibleParams) : Distribution (PauliTuple P) :=
  Distribution.uniformOnFinset (Finset.univ.filter (@IsCommuting P))

theorem anticommTupleDist_isProbability (P : AdmissibleParams) :
    (anticommTupleDist P).IsProbability := by
  refine Distribution.uniformOnFinset_isProbability _ ?_
  rw [← Finset.card_pos]
  have hq2 : 2 ≤ P.q := P.hq.two_le
  have hcount := two_mul_card_anticommuting P
  have hpos : 0 < P.q ^ (P.m + 1) * (P.q - 1) ^ (P.m + 1) :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  omega

theorem commTupleDist_isProbability (P : AdmissibleParams) :
    (commTupleDist P).IsProbability :=
  Distribution.uniformOnFinset_isProbability _ ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change gammaValue P 0 0 0 0 = 0
    rw [gammaValue_eq_trace_prod]; simp [fixedBinTrace, binTrace]⟩⟩

end

end MIPStarRE.QPBT
