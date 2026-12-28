module

public import OAI.NumberTheory.DirichletL.Moments.AmplifiedRetainedRadius

public section

namespace OAI.SevenEighths.CenteredMomentCommonRadiusSaving

open CenteredMomentDescentLedger CenteredMomentFirstAmplificationChoice CenteredMomentAmplifiedRetainedRadius

local notation "O" => ActualEisensteinCubic.O

section
variable (c d x w q wo B sigma branch delta reserve ell : ℝ)

theorem common_saving_identity :
    firstSaving c (d+x) w q wo B
      (x+max (d-c-2*w+wo) 0+branch*sigma+delta+reserve) ell =
      c/6+5*d/6+w/3+q/6+wo+B-5*max (d-c-2*w+wo) 0/6-
        5*branch*sigma/6-5*(delta+reserve)/6+ell := by
  unfold firstSaving
  ring

theorem common_saving_lower
    (hc : 0≤c) (hw : 0≤w) (hq : 0≤q) (hwo : 0≤wo) (hB : 0≤B)
    (hallow : 3*c-5*d≤6*B+q) :
    2*(c+w)/3-max (w/3-wo) 0-5*branch*sigma/6-5*(delta+reserve)/6+ell≤
      firstSaving c (d+x) w q wo B
        (x+max (d-c-2*w+wo) 0+branch*sigma+delta+reserve) ell := by
  grind [common_saving_identity]

end

section
variable (c d x q B sigma delta reserve : ℝ)

theorem main_saving_lower
    (hc : 0≤c) (hq : 0≤q) (hB : 0≤B) (hallow : 3*c-5*d≤6*B+q) :
    2*c/3-4*sigma/3-5*(delta+reserve)/6≤
      firstSaving c (d+x) 0 q 0 B
        (x+max (d-c) 0+2*sigma+delta+reserve) (sigma/3) := by
  have hh := common_saving_lower c d x 0 q 0 B sigma 2 delta reserve (sigma/3)
    hc (by norm_num) hq (by norm_num) hB hallow
  grind

theorem error_saving_lower (l)
    (hc : 0≤c) (hq : 0≤q) (hB : 0≤B) (hallow : 3*c-5*d≤6*B+q)
    (hl : 0≤l) (hu : l≤sigma/3) (k : ℕ) (hk : k=1 ∨ k=6 ∨ k=7) :
    2*(c+ k *l)/3-3*sigma/2-5*(delta+reserve)/6≤
      firstSaving c (d+x) (k *l) q (if k=6 then 0 else l) B
        (x+max (d-c-2*(k *l)+ if k=6 then 0 else l) 0+
          sigma+delta+reserve) 0 := by
  have hh := common_saving_lower c d x _ q _
    B sigma 1 delta reserve 0 hc (show 0≤k*l by positivity) hq (show 0≤ if k=6 then 0 else l by positivity) hB hallow
  simp only [one_mul,add_zero] at hh
  linarith [show max ((k:ℝ)*l /3- if k=6 then 0 else l) 0≤2*sigma/3 by
      rcases hk with rfl|rfl|rfl <;> norm_num only [Nat.cast_ofNat,ite_false,ite_true,
        one_mul,sub_zero] <;> apply max_le <;> linarith]

end

variable (Z d K0 c sigma delta reserve j : ℝ) (hZ : 1<Z)
include hZ

theorem main_radius_gain :
    Real.logb Z (mainCommonRadius Z d K0 c sigma delta reserve)-j=
      K0-j +max (d-c) 0+2*sigma+delta+reserve := by
  rw [mainCommonRadius,Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne']
  ring

theorem error_radius_gain
    (p) (k) :
    Real.logb Z (errorCommonRadius Z d K0 c sigma delta reserve p k)-j=
      K0-j +max (d-c-2*errorRemoval p Z k+errorMoving p Z k) 0+
        sigma+delta+reserve := by
  rw [errorCommonRadius,Real.logb_rpow (zero_lt_one.trans hZ) hZ.ne']
  ring
