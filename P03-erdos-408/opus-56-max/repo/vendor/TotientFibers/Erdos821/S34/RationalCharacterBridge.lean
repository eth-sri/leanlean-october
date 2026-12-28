module

public import Erdos821.P4Rat.RationalFourier
public import Erdos821.P4Rat.PrimitiveInduction
public import Erdos821.S34.RationalCharacterTasks

public section

namespace Erdos821.S34Core

theorem rationalFourierTask_proof : RationalFourierTask :=
  by
      intro r u hr
      have hr_pos : 0 < r := by omega
      have hNe : NeZero r := ⟨by omega⟩
      have hphi_pos := Nat.totient_pos.mpr hr_pos
      have hphi_neC : (r.totient : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hphi_pos
      have hNeExp : NeZero (Monoid.exponent ((ZMod r)ˣ)) :=
        ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
      refine ⟨Erdos821.P4Rat.rf_coeff r u, ?_, ?_⟩
      · -- L1 bound
        have hnorm_c : ∀ ψ, ‖Erdos821.P4Rat.rf_coeff r u ψ‖
            = (r.totient : ℝ)⁻¹ * ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ v.val)‖ := by
          intro ψ
          unfold Erdos821.P4Rat.rf_coeff
          simp
        have hbound := OAI.LargePrimeGaps.character_transform_bound
          (q := r) (Erdos821.P4Rat.rf_unitPhase r u)
        rw [show ∑ v : (ZMod r)ˣ, ‖Erdos821.P4Rat.rf_unitPhase r u v‖ ^ 2 = (r.totient : ℝ) by
            simp [show ∀ v : (ZMod r)ˣ, ‖Erdos821.P4Rat.rf_unitPhase r u v‖ ^ 2 = 1 by
                intro v
                rw [Erdos821.P4Rat.rf_unitPhase_norm, one_pow], ZMod.card_units_eq_totient]] at hbound
        have hstar_inv : ∀ (ψ : DirichletCharacter ℂ r) (v : (ZMod r)ˣ),
            Erdos821.P4Rat.rf_unitPhase r u v * star (ψ v.val)
              = Erdos821.P4Rat.rf_unitPhase r u v * ψ⁻¹ v.val := by
          intro ψ v
          rw [MulChar.star_apply']
        have hS_eq : ∑ ψ : DirichletCharacter ℂ r,
              ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ v.val)‖ ^ 2
            = ∑ ψ : DirichletCharacter ℂ r,
              ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * ψ⁻¹ v.val‖ ^ 2 := by
          apply Finset.sum_congr rfl
          grind
        have hBij : ∑ ψ : DirichletCharacter ℂ r,
              ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * ψ⁻¹ v.val‖ ^ 2
            = ∑ ψ : DirichletCharacter ℂ r,
              ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * ψ v.val‖ ^ 2 :=
          Fintype.sum_bijective (fun ψ => ψ⁻¹)
            inv_involutive.bijective _ _ (fun _ => rfl)
        have hS_le : ∑ ψ : DirichletCharacter ℂ r,
              ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ v.val)‖ ^ 2
            ≤ (r.totient : ℝ) * (r.totient : ℝ) := by
          linarith
        have hCS : (∑ ψ : DirichletCharacter ℂ r, ‖Erdos821.P4Rat.rf_coeff r u ψ‖) ^ 2
            ≤ Fintype.card (DirichletCharacter ℂ r)
              * ∑ ψ : DirichletCharacter ℂ r, ‖Erdos821.P4Rat.rf_coeff r u ψ‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        rw [show Fintype.card (DirichletCharacter ℂ r) = r.totient by
            rw [← Nat.card_eq_fintype_card]
            exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r] at hCS
        have hsum_c_le1 : ∑ ψ : DirichletCharacter ℂ r, ‖Erdos821.P4Rat.rf_coeff r u ψ‖ ^ 2 ≤ 1 := by
          rw [show ∑ ψ : DirichletCharacter ℂ r, ‖Erdos821.P4Rat.rf_coeff r u ψ‖ ^ 2 = (r.totient : ℝ) ⁻¹ ^ 2 * ∑ ψ : DirichletCharacter ℂ r, ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ (v.val : ZMod r))‖ ^ 2 by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              grind]
          have hle : (r.totient : ℝ) ⁻¹ ^ 2 * ∑ ψ : DirichletCharacter ℂ r,
              ‖∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ v.val)‖ ^ 2
              ≤ (r.totient : ℝ) ⁻¹ ^ 2 * ((r.totient : ℝ) * (r.totient : ℝ)) :=
            by gcongr
          have heq : (r.totient : ℝ) ⁻¹ ^ 2 * ((r.totient : ℝ) * (r.totient : ℝ)) = 1 := by
            field_simp
          grind
        exact (Real.le_sqrt (by positivity) (le_of_lt (by exact_mod_cast hphi_pos))).mpr (by nlinarith)
      · -- reconstruction
        intro n hn
        let un : (ZMod r)ˣ := ((ZMod.isUnit_iff_coprime n r).mpr hn).unit
        have hun : (un.val : ZMod r) = n := IsUnit.unit_spec _
        have hf_un : Erdos821.P4Rat.rf_unitPhase r u un = Erdos821.Blueprint.Analytic.e (u * n / r) := by
          unfold Erdos821.P4Rat.rf_unitPhase
          rw [show un.val.val = n % r by
              rw [hun]
              simp]
          exact (show Erdos821.Blueprint.Analytic.e ((u : ℝ) * (n : ℝ) / (r : ℝ)) = Erdos821.Blueprint.Analytic.e ((u : ℝ) * ((n % r : ℕ) : ℝ) / (r : ℝ)) by
              have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
              have hcast : n = ((n / r : ℕ) : ℝ) * (r : ℝ) + ((n % r : ℕ) : ℝ) := by
                exact_mod_cast (show n / r * r + n % r = n by
                    rw [mul_comm]
                    exact Nat.div_add_mod n r).symm
              have hk : (u * (n / r : ℕ) : ℤ) = u * ((n / r : ℕ) : ℝ) := by
                rw [Int.cast_mul, Int.cast_natCast]
              rw [show u * n / (r : ℝ) = u * ((n % r : ℕ) : ℝ) / (r : ℝ) + (u * (n / r : ℕ) : ℤ) by grind]
              exact Erdos821.P4Rat.rf_e_add_int _ _).symm
        have hRHS : ∑ ψ : DirichletCharacter ℂ r, Erdos821.P4Rat.rf_coeff r u ψ * ψ n
            = ∑ ψ : DirichletCharacter ℂ r, Erdos821.P4Rat.rf_coeff r u ψ * ψ (un.val : ZMod r) := by
          grind
        rw [hRHS]
        have hswap : ∑ ψ : DirichletCharacter ℂ r, Erdos821.P4Rat.rf_coeff r u ψ * ψ un.val
            = (r.totient : ℂ)⁻¹ * ∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v *
              ∑ ψ : DirichletCharacter ℂ r, star (ψ v.val) * ψ un.val := by
          simp_rw [show ∀ ψ : DirichletCharacter ℂ r, Erdos821.P4Rat.rf_coeff r u ψ * ψ (un.val : ZMod r) = ((r.totient : ℕ) : ℂ)⁻¹ * ((∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ (v.val : ZMod r))) * ψ (un.val : ZMod r)) by
              intro ψ
              unfold Erdos821.P4Rat.rf_coeff
              ring, ← Finset.mul_sum]
          simp_rw [show ∀ ψ : DirichletCharacter ℂ r, (∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ (v.val : ZMod r))) * ψ (un.val : ZMod r) = ∑ v : (ZMod r)ˣ, Erdos821.P4Rat.rf_unitPhase r u v * star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r) by
              intro ψ
              exact Finset.sum_mul _ _ _]
          rw [Finset.sum_comm]
          apply congrArg
          apply Finset.sum_congr rfl
          intro v _
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum]
        rw [hswap]
        simp_rw [show ∀ v : (ZMod r)ˣ, ∑ ψ : DirichletCharacter ℂ r, star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r) = if v.val = un.val then (r.totient : ℂ) else 0 by
            intro v
            have h1 : ∀ ψ : DirichletCharacter ℂ r,
                star (ψ (v.val : ZMod r)) * ψ (un.val : ZMod r)
                  = ψ ((v.val : ZMod r)⁻¹) * ψ (un.val : ZMod r) := by
              intro ψ
              rw [show star (ψ (v.val : ZMod r)) = ψ ((v.val : ZMod r)⁻¹) by simpa [RCLike.star_def] using OAI.LargePrimeGaps.conj_character_unit (q := r) ψ v]
            simp_rw [h1]
            exact DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
              (a := (v.val : ZMod r)) v.isUnit (un.val : ZMod r)]
        have hcollapse : ∑ v : (ZMod r)ˣ,
              Erdos821.P4Rat.rf_unitPhase r u v * (if v.val = un.val then (r.totient : ℂ) else 0)
            = Erdos821.P4Rat.rf_unitPhase r u un * (r.totient : ℂ) := by
          have hEq := Finset.sum_eq_single un (fun v _ hv => (show ∀ v : (ZMod r)ˣ, v ≠ un → Erdos821.P4Rat.rf_unitPhase r u v * (if v.val = un.val then (r.totient : ℂ) else 0) = 0 by
              intro v hv
              have hne : ¬ v.val = un.val := fun heq => hv (Units.ext heq)
              grind) v hv) (absurd (Finset.mem_univ un))
          grind
        grind
