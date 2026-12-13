module

public import ThreeSumApsp.Programs.LightModel
public import ThreeSumApsp.Programs.Sec3.Theorem21a.Convolution.Host

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

theorem claim_VW13_Theorem_4_3 : Claim.VW13_Theorem_4_3 lightModel := by
  have hsq : ∀ {N : ℕ}, 1 ≤ N → ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := fun {N} hN => by
    rw [← Real.sqrt_eq_rpow]
    have : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
    push_cast; linarith
  have hbigO : IsBigOPow (fun N : ℕ => ((Nat.sqrt N + 1 : ℕ) : ℝ)) (1 / 2) :=
    Asymptotics.IsBigO.of_bound 2 (Filter.eventually_ge_atTop 1 |>.mono fun N hN => by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]; exact hsq hN)
  let c3Own : ℕ → ℕ := fun N => c3Time (fun _ _ => 0) N 0
  let s : Scale ℕ (Fin 1) := .ofBases (1 ≤ ·) (fun _ N => 2 * (N : ℝ) ^ (1 / 2 : ℝ)) fun _ _ hN =>
    le_trans (by exact_mod_cast Nat.le_add_left 1 (Nat.sqrt _)) (hsq hN)
  have hside : s.SoftO (fun N => Nat.sqrt N + 1) _ := .of_le_base 0 fun _ hN => hsq hN
  have hown : s.SoftO c3Own ![3] := by unfold c3Own c3Time c3RoundTime convFillTime; growth [hside, hside.of_le fun N _ => Nat.le_succ (Nat.sqrt N)]
  obtain ⟨C, hC, hle⟩ := hown.dominated fun _ _ => rfl
  refine ⟨3, fun N => (C * 8) * (N : ℝ) ^ (3 / 2 : ℝ), fun N => 2 * ((Nat.sqrt N + 1 : ℕ) : ℝ),
    fun N => Nat.sqrt N + 1, by norm_num, IsBigOPow.isPowLittleO (Asymptotics.isBigO_const_mul_self _ _ _),
    hbigO.const_mul_left 2, hbigO, fun _ _ => Nat.le_add_left 1 _, fun T hT => isHost_c3.solvedIn hT fun Tn hTn N U u hN hU hu => ?_⟩
  have hownN : (c3Own N : ℝ) ≤ (C * 8) * (N : ℝ) ^ (3 / 2 : ℝ) := (hle N hN).trans_eq (by
    have hpow : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 3 = (N : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul N.cast_nonneg]; norm_num
    simp only [Scale.mon, s, Scale.ofBases, Fin.prod_univ_one, Matrix.cons_val_zero, mul_pow, hpow]; ring)
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hsolver : (Tn (Nat.sqrt N + 1) (2 * U + 1) : ℝ) ≤ T (Nat.sqrt N + 1) (3 * u) :=
    hTn _ _ _ (by omega) (by omega) (by push_cast; linarith)
  have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
  rw [show c3Time Tn N U = c3Own N + 2 * (Nat.sqrt N + 1) * Tn (Nat.sqrt N + 1) (2 * U + 1) by unfold c3Own c3Time c3RoundTime; ring]
  push_cast
  exact add_le_add (hownN.trans (le_mul_of_one_le_right (by positivity) (by linarith)))
    (mul_le_mul_of_nonneg_left hsolver (by positivity))

end Light.Sec3
