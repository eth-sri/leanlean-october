import HK.Basic
import Mathlib.Tactic.Convert

/-! Verifying the tables and the action of each row by finite arithmetic. -/
namespace HK
open Real
set_option maxHeartbeats 400000

-- The two extreme agents only listen to themselves in every example.
-- Specify the interior rows in order; restore both singleton rows here.
scoped macro:max "tables " t:ident rows:term:arg+ : term =>
  `(fun $t => (![{0}, $rows,*, {$(Lean.quote rows.size.succ):term}] : _))

local notation "qC" => (-1/6 : ℝ)

/-- Supply bounds for the table test. After evaluating the finite vectors,
`grind` checks the inequalities; the means require only polynomial identities. -/
scoped macro "verifyOrbit " bounds:term : tactic => `(tactic| (
  try refine ⟨?_, $bounds, by grind, 1, by simp_all⟩
  constructor
  · simp [funext_iff] <;> grind
  intro t
  rw [and_iff_left_of_imp ?_]
  · have b := $bounds
    try have b := powers b
    specialize b t
    simp [funext_iff, Finset.ext_iff, neighbors, Model.bound, mem_ite, ↓abs_le, -one_div,
      ↓inv_goldenRatio, goldenConj] at *
    and_intros <;>
      first
      | grind [pow_nonneg, pow_le_one₀]
      | intros
        nlinarith
  · intro e u
    funext i
    simp [adjMatrix, Matrix.mulVec, dotProduct, ite_mul, ↓e]
    fin_cases i <;> try split_ifs
    all_goals simp [Finset.sum_insert, pow_succ] <;> grind))

attribute [local simp] sbiRate sbi6Rate sbc5Rate goldenRatio sbc5Family_x0 Fin.forall_fin_succ equiTopologyDistance Fin.exists_fin_succ Set.ofPred_or

theorem rates : Rate qC ∧ Rate sbiRate ∧ Rate sbi6Rate ∧ Rate sbc5Rate := by
  norm_num [lt_div_iff₀, div_lt_iff₀, lt_sub_comm, sqrt_lt', lt_sqrt]
  linarith [sqrt_two_lt_three_halves]

local notation:max "along" v:arg => (· * v ·)

theorem c7 : Mode .sbc sbc7_r sbc7_x0 sbc7_lim qC along sbc7_v
    tables t 0…2 1…4 (if Even t then {3} else 2…4) 2…5 4…6 := by verifyOrbit rates.1

theorem i7 : Mode .sbi sbi7_r sbi7_x0 sbi7_lim sbiRate (· / 2 * sbi_v ·)
    tables t 0…3 1…4 (if Even t then 1…5 else 2…4) 2…5 3…6 := by verifyOrbit rates.2.1

theorem c6 : Mode .sbc sbc6_r sbc6_x0 sbc6_lim qC along sbc6_v
    tables _t 0…2 0…3 2…5 3…5 := by verifyOrbit rates.1

theorem i7b : Mode .sbi sbi7b_r sbi7b_x0 sbi7b_lim sbiRate along sbi_v
    tables _t 0…3 1…4 2…4 2…5 3…6 := by verifyOrbit rates.2.1

theorem i6 : Mode .sbi sbi6_r sbi6_x0 sbi6_lim sbi6Rate along sbi6_v
    tables _t 0…3 0…4 (insert 0 2…5) 2…5 := by
  verifyOrbit rates.2.2.1

local notation "path5" => tables _t 0…2 1…3 2…4

section
variable (δ : ℝ) (h : 0 < δ) (d : δ ≤ 1)
include h d

theorem family :
    Mode .sbc (sbc5Family_r δ) (sbc5Family_x0 δ) sbc5_lim sbc5Rate (· * δ * sbc5_v ·) path5 := by
  have := mul_lt_mul_of_pos_left sqrt_two_lt_three_halves h
  have := lt_mul_of_one_lt_right h one_lt_sqrt_two
  verifyOrbit rates.2.2.2

corollary sbc5Family_closed_form (family δ h d).form
corollary sbc5Family_neighbors (family δ h d).table
end

theorem c5 : Mode .sbc sbc5_r sbc5_x0 sbc5_lim sbc5Rate along sbc5_v path5 := by
  convert family 1 one_pos le_rfl using 1 <;> norm_num [funext_iff, sub_eq_add_neg]

theorem sbc5_near_homogeneous (ε : ℝ) (hε : 0 < ε) :
    ∃ r x₀ : Opinions 5,
      AllPos r ∧ (∀ i j, r i < (1+ε)*r j) ∧ r 0 < r 1 ∧
      (∀ t, proximityDigraph .sbc r (traj .sbc r x₀ t) = proximityDigraph .sbc r x₀) ∧
      traj .sbc r x₀ ⟶ₜ sbc5_lim ∧
      Unstable (traj .sbc r x₀) := by
  obtain ⟨δ, a, b⟩ := exists_pos_mul_lt hε (1+ε)
  have e := family δ a (by nlinarith)
  refine ⟨_, _, e.start.2, ?_, ?_, e.constant, e.conv, e.bad⟩
  all_goals
    norm_num
    and_intros <;> nlinarith

/-! ### Margins at the four original limits -/

theorem equiTopologyDistance_pos :
    AllPos (equiTopologyDistance sbc6_r sbc6_lim) ∧
    AllPos (equiTopologyDistance sbi7b_r sbi7b_lim) := by
  norm_num

theorem equiTopologyDistance_eq_zero :
    (∀ i ∈ 2…4, equiTopologyDistance sbc7_r sbc7_lim i = 0) ∧
    ∀ i ∈ ({1, 3, 5} : Finset _), equiTopologyDistance sbi7_r sbi7_lim i = 0 := by
  norm_num

/-! The two spectator systems use two rates. -/
theorem c9 : Orbit .sbc sbc9_r sbc9_x0
    (fun t => (![0, 20 + 2*qC^t, 40 - 3*qC^t, 100 + 3*qC^t, 120 - 2*qC^t,
      140, 210 + 12/11 * (qC^t - (1/5)^t), 280, 300] : _))
    tables _t 0…2 0…3 2…5 3…5 {5} 4…8 {7} := by
  verifyOrbit rates.1

theorem i8 : Orbit .sbi sbi8_r sbi8_x0
    (fun t => (![0, 60 + goldenRatio⁻¹ * ((1/4)^t - sbiRate^t), 70 + sbiRate^t,
      100 - goldenRatio*sbiRate^t, 110, 120 + goldenRatio*sbiRate^t, 150 - sbiRate^t, 220] : _))
    tables _t {0,1,2,4} (insert 0 2…4) 2…5 3…5 3…6 4…7 := by
  verifyOrbit rates.2.1

corollary sbc9_closed_form c9.form
corollary sbc9_neighbors c9.table
corollary sbi8_closed_form i8.form
corollary sbi8_neighbors i8.table

variable (t : ℕ) (ht : 1 ≤ t)
include ht

theorem spectators : traj .sbc sbc9_r sbc9_x0 t 6 < 210 ∧ 60 < traj .sbi sbi8_r sbi8_x0 t 1 := by
  norm_num [↓c9.form, ↓i8.form, -sbiRate, ↓inv_goldenRatio, mul_neg_iff, goldenConj_neg, goldenConj_neg.not_gt]
  constructor <;>
    apply lt_of_abs_lt <;> rw [abs_pow] <;> gcongr <;> grind [rates]

corollary sbc9_spectator_lt (spectators t ht).1
corollary sbi8_spectator_gt (spectators t ht).2
