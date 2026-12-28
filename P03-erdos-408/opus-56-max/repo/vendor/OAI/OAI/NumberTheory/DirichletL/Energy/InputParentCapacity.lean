module

public import OAI.NumberTheory.DirichletL.Energy.OriginalSource
public import OAI.NumberTheory.DirichletL.Energy.Bands

public section

namespace OAI.SevenEighths.CenteredMomentEnergyInputParentCapacity

open CenteredMomentEnergyBands CenteredMomentCommonRadialData CenteredMomentAmplificationChildInput

variable {ι:Type*} [Fintype ι]

lemma raw_log_le_length (Z X)(hZ:1<Z)(hX:0<X):
    Real.logb Z X≤length Z X :=
  Real.logb_le_logb_of_le hZ hX (le_max_right _ _)

lemma postmask_length_le (Z X D)(hZ:1<Z)(hD:1≤D):
    length Z (max 1 X/D)≤length Z X := by
  rw [show length Z (max 1 X/D)=length Z X-min (Real.logb Z D) (length Z X) by
      have hp:0<max 1 X:=by positivity
      have hd:0<D:=zero_lt_one.trans_le hD
      rw [show length Z (Max.max 1 X / D)=max 0 (Real.logb Z (Max.max 1 X / D)) by
          by_cases hx:1≤ Max.max 1 X / D
          · rw [length,max_eq_right hx,max_eq_right (Real.logb_nonneg hZ hx)]
          · have hh := le_of_not_ge hx
            rw [length,max_eq_left hh,Real.logb_one,max_eq_left (by simpa using Real.logb_le_logb_of_le hZ (div_pos hp hd) hh)],Real.logb_div hp.ne' hd.ne']
      change max 0 (length Z X-Real.logb Z D)=_
      grind]
  linarith [le_min (Real.logb_nonneg hZ hD) (length_nonneg Z X hZ)]

variable (s : Input ι) (Z : ℝ)

theorem input_volume_log:
    Real.logb Z (volume s)=Real.logb Z s.X₁+Real.logb Z s.X₂+
      ∑i,Real.logb Z (s.P i) := by
  rw [volume,Real.logb_mul (mul_pos s.X₁_pos s.X₂_pos).ne'
    (Finset.prod_pos (fun i _=>s.P_pos i)).ne',
    Real.logb_mul s.X₁_pos.ne' s.X₂_pos.ne',
    Real.logb_prod _ _ (fun i _=>(s.P_pos i).ne')]

variable (κ M : ℝ) (hZ : 1<Z)
include hZ

theorem input_affine_capacity
    (hcap:length Z s.X₁+length Z s.X₂+6*κ* ∑i,Real.logb Z (s.P i) ≤M):
    Real.logb Z (volume s)+(6*κ-1)* ∑i,Real.logb Z (s.P i) ≤M := by
  rw [input_volume_log]
  nlinarith [raw_log_le_length Z s.X₁ hZ s.X₁_pos, raw_log_le_length Z s.X₂ hZ s.X₂_pos]

theorem original_volume_cap(hk:1/6≤κ)
    (hP:∀i,1≤s.P i)
    (hcap:length Z s.X₁+length Z s.X₂+6*κ* ∑i,Real.logb Z (s.P i) ≤M):
    volume s≤Z^M := by
  have hh:=input_affine_capacity s Z κ M hZ hcap
  have hn:0≤∑i,Real.logb Z (s.P i):=
    Finset.sum_nonneg (fun i _=>Real.logb_nonneg hZ (hP i))
  have hp:0≤(6*κ-1)* ∑i,Real.logb Z (s.P i) :=by nlinarith
  exact (Real.logb_le_iff_le_rpow hZ (volume_pos s)).mp (by linarith)
