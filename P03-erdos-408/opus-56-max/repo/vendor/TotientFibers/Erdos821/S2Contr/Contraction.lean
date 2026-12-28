module

public import Erdos821.S2.ContractionTask
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.NormNum.RealSqrt

public section

open Filter Erdos821.Blueprint.Graph

noncomputable section

namespace Erdos821.S2Contr

theorem normBound_mono {α : Type*} {mass : α → ℝ} {K }
    {C D } (hCD : C ≤ D) (hK : NormBound mass K C) :
    NormBound mass K D := by
  intro s t f g
  calc
    _ ≤ _ := hK s t f g
    _ ≤ _ := by
      gcongr

private theorem log_choose_tendsto (ell) (hell : 0 < ell) :
    Tendsto (fun J => Real.log (Nat.choose (J + ell) ell)) atTop atTop := by
  have hsucc : Tendsto (fun J => J + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.eventually_ge_atTop b] with J hJ
    omega
  apply Filter.tendsto_atTop_mono ?_ (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hsucc))
  intro J
  change Real.log (J + 1 : ℕ) ≤
    Real.log (Nat.choose (J + ell) ell)
  apply Real.log_le_log
  · positivity
  · exact_mod_cast by
      induction J with
      | zero => simp
      | succ J ih =>
        have hrec : Nat.choose (J + 1 + ell) ell =
            Nat.choose (J + ell) (ell - 1) + Nat.choose (J + ell) ell := by
          calc
            _ =
                Nat.choose (J + ell).succ (ell - 1).succ := by
                  grind
            _ = _ := Nat.choose_succ_succ _ _
            _ = _ := by grind
        have hpos : 0 < Nat.choose (J + ell) (ell - 1) :=
          Nat.choose_pos (by omega)
        omega

private theorem rpow_mono_exp {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hxpos := lt_of_lt_of_le zero_lt_one hx
  rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hxpos]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left hab (Real.log_nonneg hx)

private theorem gap_two_bound (x G : ℝ) (hx : 4 ≤ x) :
    4 * x ^ (-G - 2) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  have hxpos : 0 < x := by linarith
  have hx2 : 8 ≤ x ^ 2 := by nlinarith
  have hpow2 : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    simp
  have hadd : x ^ (-G - 2) = x ^ (-G) * x ^ (-2 : ℝ) := by
    rw [show -G - 2 = -G + -2 by ring, Real.rpow_add hxpos]
  calc
    _ = 4 / x ^ 2 * x ^ (-G) := by
      grind
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (by
          apply (div_le_iff₀ (by positivity)).2
          nlinarith) (Real.rpow_nonneg hxpos.le _)

private theorem clean_decay_bound (G Eid Cs x : ℝ) (hL : 4 ≤ x)
    (hEid : G + Cs + 4 ≤ Eid) :
    2 * x ^ (-Eid + Cs) ≤ (1 / 2 : ℝ) * x ^ (-G) := by
  calc
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (rpow_mono_exp (by linarith) (by linarith)) (by norm_num)
    _ ≤ _ := show 2 * x ^ (-G - 4) ≤ (1 / 2 : ℝ) * x ^ (-G) by
        have hxpos : 0 < x := by linarith
        have hx2 : 8 ≤ x ^ 2 := by nlinarith
        have hx4 : 4 ≤ x ^ 4 := by
          nlinarith
        have hpow4 : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
          simp
        have hadd : x ^ (-G - 4) = x ^ (-G) * x ^ (-4 : ℝ) := by
          rw [show -G - 4 = -G + -4 by ring, Real.rpow_add hxpos]
        calc
          _ = 2 / x ^ 4 * x ^ (-G) := by
            grind
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right (by
                apply (div_le_iff₀ (by positivity)).2
                nlinarith) (Real.rpow_nonneg hxpos.le _)

theorem WholeEdgeContractionTask_proof (F) (r) :
    Erdos821.S2Core.WholeEdgeContractionTask F r := by
  intro hRare hClean G hG
  obtain ⟨Cs, hCleanBound⟩ := hClean
  let Eid : ℝ := max 1 (G + Cs + 4)
  have hEid : 0 < Eid := by positivity
  have hEidLower : G + Cs + 4 ≤ Eid := le_max_right _ _
  refine ⟨Eid, hEid, ?_⟩
  intro m C₁
  obtain ⟨Ca, hRareBound⟩ := hRare m C₁
  have hChoose := log_choose_tendsto F.ell
    (lt_of_lt_of_le (by norm_num : 0 < (1 : ℕ)) F.ell_pos)
  let Jgain : ℝ := 2 / F.c₀ * (Ca + G + 4)
  have hJEventually : ∀ᶠ J : ℕ in atTop,
      Jgain ≤ Real.log (Nat.choose (J + F.ell) F.ell : ℝ) :=
    Filter.tendsto_atTop.1 hChoose Jgain
  obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.1 hJEventually
  obtain ⟨xScale, hScale⟩ := Filter.eventually_atTop.1 (show ∀ᶠ x : ℝ in atTop, 4 ≤ L x by simpa [L] using Filter.tendsto_atTop.1 Real.tendsto_log_atTop (4 : ℝ))
  refine ⟨J₀, ?_⟩
  intro J hJ C₂
  obtain ⟨xRare, hRareX⟩ := hRareBound J C₂
  obtain ⟨xClean, hCleanX⟩ := hCleanBound m C₁ J C₂ Eid hEid
  refine ⟨max xScale (max xRare xClean), ?_⟩
  intro x hx P hP A hA hk hk' hIdeal theta i
  have hxScale := hScale x (le_trans (le_max_left _ _) hx)
  have hCleanAt := hCleanX x (show xClean ≤ x by
      apply le_trans _ hx
      simp) P hP A hA hk hk' hIdeal theta i
  have hrareConst := show 2 * L x ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J) ≤ (1 / 2 : ℝ) * L x ^ (-G) by
      have hsmall := hP.1
      have hgain : Ca + G + 3 < F.c₀ / 2 * Real.log (Nat.choose (J + F.ell) F.ell : ℝ) := (by
            have h := hJ₀ J hJ
            have hc₀ : 0 < F.c₀ := F.c₀_pos
            have hscaled : Ca + G + 4 ≤ F.c₀ / 2 *
                Real.log (Nat.choose (J + F.ell) F.ell) := by
              calc
                _ = _ := by
                  dsimp [Jgain]
                  field_simp [ne_of_gt hc₀]
                _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
            linarith)
      let c : ℝ := Nat.choose (J + F.ell) F.ell
      let d : ℝ := F.c₀ / 2 * Real.log c
      have hLpos : 0 < L x := by linarith
      have hcut : (memoryCutoff x : ℝ) ≤ 2 * L x ^ (2 : ℕ) := by
        have hceil : (memoryCutoff x : ℝ) < L x ^ (2 : ℕ) + 1 := by
          simpa only [memoryCutoff] using
            Nat.ceil_lt_add_one (sq_nonneg (L x))
        nlinarith
      have hO : L x ^ (F.c₀ * Real.log c) ≤ omissionNumber F P J := by
        simpa [c] using by
            let c : ℕ := Nat.choose (J + F.ell) F.ell
            have hcposN : 0 < c := by
              exact Nat.choose_pos (by omega)
            have hlogc : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr hcposN)
            have hlogO : Real.log (omissionNumber F P J) =
                P.smallGroups.card * Real.log c := by
              simp [omissionNumber, c, Nat.cast_pow, Real.log_pow]
            rw [Real.rpow_def_of_pos hLpos]
            calc
              _ ≤
                  _ :=
                Real.exp_le_exp.mpr (by
                    rw [show Real.log (L x) = T x by rfl, hlogO]
                    nlinarith)
              _ = _ := Real.exp_log (by
                  unfold omissionNumber
                  positivity)
      have hratio : Real.sqrt (memoryCutoff x /
          omissionNumber F P J) ≤ Real.sqrt 2 * L x / L x ^ d := by
        calc
          _ ≤ _ := Real.sqrt_le_sqrt (by gcongr)
          _ = _ := show Real.sqrt (2 * L x ^ (2 : ℕ) / L x ^ (F.c₀ * Real.log c)) = Real.sqrt 2 * L x / L x ^ d by rw [Real.sqrt_div (by positivity), show Real.sqrt (2 * L x ^ 2) = Real.sqrt 2 * L x by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs,
                abs_of_pos hLpos], show Real.sqrt (L x ^ (F.c₀ * Real.log c)) = L x ^ d by
                    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]
                    grind]
      have hcombine : L x ^ Ca * (Real.sqrt 2 * L x / L x ^ d) =
          Real.sqrt 2 * L x ^ (Ca + 1 - d) := by
        calc
          _ = Real.sqrt 2 * (L x ^ Ca * L x ^ (1 : ℝ)) / L x ^ d := by
            rw [Real.rpow_one]
            ring
          _ = Real.sqrt 2 * L x ^ (Ca + 1) / L x ^ d := by
            rw [← Real.rpow_add hLpos]
          _ = _ := by rw [Real.rpow_sub hLpos]; ring
      calc
        _
            ≤ 2 * L x ^ Ca * (Real.sqrt 2 * L x / L x ^ d) := by
              gcongr
        _ = 2 * Real.sqrt 2 * L x ^ (Ca + 1 - d) := by
          grind
        _ ≤ _ := by
          calc
            _ ≤ _ :=
              mul_le_mul_of_nonneg_right (by
                  have hs : Real.sqrt 2 ≤ 2 := by
                    simp
                  nlinarith) (Real.rpow_nonneg hLpos.le _)
            _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_mono_exp (by linarith) (by grind)) (by norm_num)
        _ ≤ _ := gap_two_bound _ G hxScale
  have hcleanConst := clean_decay_bound G Eid Cs _ hxScale hEidLower
  let keep : P.MemoryState (J + F.ell) → Prop :=
    fun s => P.memorySize s ≤ memoryCutoff x
  let Kclean : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .clean
      (fun _ _ _ => 1))
  let Kdirty : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .dirty
      (fun _ _ _ => 1))
  let Kall : P.MemoryState (J + F.ell) → P.MemoryState (J + F.ell) → ℂ :=
    projectKernel keep (Erdos821.S2Core.memoryEdgeKernel A (N x) r.rho theta i .all
      (fun _ _ _ => 1))
  have hTargetNorm := normBound_mono (show 2 * L x ^ (-Eid + Cs) + 2 * L x ^ Ca * Real.sqrt (memoryCutoff x / omissionNumber F P J) ≤ L x ^ (-G) by linarith) (Erdos821.S2Core.normBound_add (P.memoryMass F J (N x)) Kclean Kdirty
        (2 * L x ^ (-Eid + Cs))
        (2 * L x ^ Ca * Real.sqrt (memoryCutoff x / omissionNumber F P J))
        (by simpa  using hCleanAt) (by simpa  using (hRareX x (by
                apply le_trans _ hx
                simp) P hP A hA hk hk' theta i
              (fun _ _ _ => 1) (by simp))))
  change NormBound (P.memoryMass F J (N x)) Kall (L x ^ (-G))
  rwa [show Kall = fun s t => Kclean s t + Kdirty s t by
      funext s t
      simp only [Kall, Kclean, Kdirty]
      by_cases hkeep : keep s ∧ keep t
      · simp only [projectKernel, ite_eq_left hkeep]
        exact Erdos821.S2Core.memoryEdgeKernel_all A (N x) r.rho theta i
              (fun _ _ _ => 1) s t
      · simp [projectKernel, hkeep]]
