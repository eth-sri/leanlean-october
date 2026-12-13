import HK.Systems

/-! The remaining five-agent orbit comes from a plane in a three-dimensional linear system. -/
namespace HK

local notation "cubic" x => 60*x^3 - 47*x^2 + 9*x - 1 = 0

theorem sbi5_root_exists : ∃ ρ : ℝ, 57/100 < ρ ∧ ρ < 29/50 ∧ cubic ρ := by
  simp_rw [← and_assoc]
  apply intermediate_value_Ioo <;> norm_num
  fun_prop

attribute [local simp] Fin.forall_fin_succ sbi5Offset sbi5_x0 Function.iterate_succ_apply'

section
variable (ρ : ℝ) (l : 57/100 < ρ) (u : ρ < 29/50)

local notation "Z" => sbi5Offset ρ
local notation "X" => traj Model.sbi sbi5_r (sbi5_x0 ρ)

include l u

theorem bound t : ∀ i, |Z t i| ≤ (2/3)^t / 3 := by
  induction t <;> simp_all [abs_le, pow_succ] <;> grind

theorem i5 : Orbit .sbi sbi5_r (sbi5_x0 ρ) (fun t => sbi5_lim + sbi5Lift (Z t))
    tables _t {0,1,3} 0…4 (insert 0 2…4) := by
  verifyOrbit bound ρ l u

local notation "orbit" => i5 ρ l u

corollary sbi5_trajectory Orbit.form orbit
corollary sbi5_neighbors Orbit.table orbit
corollary sbi5_digraph_constant Orbit.constant orbit

theorem sbi5_tendsto : X ⟶ₜ sbi5_lim := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm ?_ (@tendsto_pow_atTop_nhds_zero_of_abs_lt_one (2/3) (by norm_num))
  intro t
  have := bound ρ l u t
  simp_all [↓Orbit.form orbit, pi_norm_le_iff_of_nonempty]
  grind

variable (hp : cubic ρ)
include hp

local grind_pattern mul_nonneg_iff_of_pos_left => c*b
local grind_pattern mul_pos_iff_of_pos_left => a*b

theorem sbi5_oscillates_every_five t i (hi : i ∈ 1…3) :
    Crosses X i (sbi5_lim i) t := by
  suffices signs : ∀ j, Crosses Z j 0 t by
    fin_cases hi <;> simp [↓Orbit.form orbit, -sbi5Offset, signs]
  -- Factoring off the cubic's real root gives the quadratic X² - A X + B.
  let A := 47/60 - ρ
  let B := 3/20 - ρ*A
  have R k : ∀ i, Z k.succ.succ i = A * Z k.succ i - B * Z k i := by
    induction k <;> simp_all <;> grind
  have : A*A < 2*B := by
    dsimp +zetaDelta
    nlinarith
  have : ∀ i, Z t i ≠ 0 ∨ Z t.succ i ≠ 0 := by
    induction t
    · norm_num
      linarith
    grind
  intro i
  -- Multiply the quadratic by X² + A X + B. The odd powers cancel,
  -- and all three remaining coefficients are strictly positive.
  have : Z (t+4) i + (2*B-A*A)*Z t.succ.succ i + B*B*Z t i = 0 := by grind -zetaDelta
  grind
corollary complexBad unstable (sbi5_tendsto ρ l u) 1
  (sbi5_oscillates_every_five ρ l u hp · 1 (by simp))
corollary sbi5_not_fixedFrom (complexBad ρ l u hp).1
corollary sbi5_not_pseudoStableAfter (complexBad ρ l u hp).2
end

corollary five sbi5_root_exists.elim fun ρ ⟨l, u, hp⟩ => (i5 ρ l u).reject (complexBad ρ l u hp)

corollary not_conjecture23_sbi_five five.1
corollary not_theorem64iv_sbi_five five.2.1
