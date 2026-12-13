module

public import ThreeSumApsp.Programs.Sec3.Theorem17.Host.Text
public import ThreeSumApsp.Programs.Sec3.Theorem17.TimeBound.Terms

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

theorem obeysBound17_hostTime (D g : ℕ → ℕ) {Dfun Gfun tD tG : ℕ → ℕ} (hDf : ∀ n, Dfun n = D n)
    (hGf : ∀ n, 1 ≤ n → Gfun (D n) = g n) (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) :
    ObeysBound17 strassen D g (hostTime Dfun Gfun tD tG) := by
  let restBound : CostParams → ℝ := fun θ => (θ.n : ℝ) * θ.g * ((θ.n : ℝ) ^ 2 / Real.sqrt θ.D) + budget θ
  let toRest : ∀ {t}, Steps t budget → Steps t restBound := fun h => h.mono_right fun _ _ => le_add_of_nonneg_left (by positivity)
  have hinst : Steps (fun θ => 4 * θ.n * θ.g) fun θ => (θ.n : ℝ) * θ.g :=
    (Steps.const_mul (Dominated.refl _ _)).mul (Dominated.refl _ _)
  have hscans : Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g) * (falsePositiveBound θ.n θ.U θ.D + 1)) budget := by
    have hone : ∀ θ : CostParams, θ.Hyp → 1 ≤ Real.sqrt θ.D / θ.g := fun _ hθ => (one_le_div hθ.g_pos).2 hθ.hgD
    have hpiece : Steps (fun θ => pieceSizeNat θ.D θ.g) fun θ => Real.sqrt θ.D / θ.g :=
      Dominated.of_le_const_mul (C := 2) (by norm_num) fun θ hθ => by
        have hlt : (pieceSizeNat θ.D θ.g : ℝ) * θ.g < (Nat.sqrt θ.D : ℝ) + θ.g := by
          exact_mod_cast Nat.ceilDiv_mul_lt (a := Nat.sqrt θ.D) hθ.hg
        rw [← mul_div_assoc, le_div_iff₀ hθ.g_pos]; linarith [Real.nat_sqrt_le_real_sqrt (a := θ.D), hθ.hgD]
    have hsc : Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g)) fun θ => Real.sqrt θ.D / θ.g :=
      (hpiece.const_mul.add (.const hone)).add (.const hone)
    have hfp : Steps (fun θ => falsePositiveBound θ.n θ.U θ.D + 1) fun θ => θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n / Real.sqrt θ.D := by
      have hc0 : 0 ≤ Hashing.falsePositiveConst := zero_le_one.trans Hashing.one_le_falsePositiveConst
      refine Steps.add (Dominated.of_le_const_mul hc0 fun θ hθ =>
        (Nat.floor_le (by have := zero_le_one.trans (one_le_kappaOf θ.n θ.U); have := hθ.one_le_log; positivity)).trans ?_) (.const fun θ hθ => ?_)
      · have hkl : kappaOf θ.n θ.U ≤ θ.κ := by
          rcases Nat.eq_zero_or_pos θ.U with hU | hU
          · simp [kappaOf, hU, hθ.hκ]
          · exact kappaOf_le (le_trans (by norm_num) hθ.sixteen_le_n) hU hθ.hκ hθ.hUn
        have := hθ.one_le_log; gcongr
      · rw [one_le_div hθ.sqrt_pos]
        exact le_trans (by simpa [mon_eq] using hθ.sqrt_le_n : Real.sqrt θ.D ≤ mon 1 0 0 θ)
          ((Scale.mon_le_mon (e' := ![3, 0, 1]) (by decide) hθ).trans_eq (by change mon 3 0 1 θ = _; rw [mon_eq]; ring))
    exact (hsc.mul hfp).mono_right fun θ hθ => le_trans (le_of_eq (by
      have := hθ.sqrt_pos; have := hθ.g_pos; unfold termScans; field_simp)) (termScans_le_budget θ)
  have hwr : Steps (fun θ => 4 * θ.n * θ.g * tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) budget :=
    (hinst.mul (steps_of_softO (by unfold tWrites; growth [steps_tWriteX, steps_tWriteY] : StepsMon _ 1 2 0))).mono_right fun θ hθ =>
      le_trans (le_of_eq (by simp only [termBuild, mon_eq, pow_zero, mul_one, pow_one, Real.sq_sqrt θ.D.cast_nonneg]; ring))
        (termBuild_le_budget hθ)
  have hans : Steps (fun θ => tAnswers (queryCapNat θ.n θ.D)) fun θ => (θ.n : ℝ) ^ 2 / Real.sqrt θ.D :=
    Steps.add (Steps.const_mul (Dominated.of_le fun _ hθ => cast_queryCapNat_le hθ))
      (.const fun _ hθ => (one_le_div hθ.sqrt_pos).2 (hθ.sqrt_le_n.trans (le_self_pow₀ hθ.one_le_n two_ne_zero)))
  have hrest : Steps (fun θ => hostSetup tD tG θ.n θ.D + hostMain (fun _ => 0) θ.n θ.U θ.D θ.g) restBound :=
    toRest ((hD.add hG).add (by growth [steps_sqrt] : StepsMon _ 0 1 0).withinBuild |>.add (Scale.SoftO.const _).withinBuild) |>.add <|
      toRest steps_chooseTime
      |>.add (toRest steps_tQueryCapNat.withinBuild)
      |>.add (toRest steps_tCeilDiv_piece.withinBuild)
      |>.add (toRest steps_tCeilDiv_num.withinBuild)
      |>.add (toRest steps_tBitLen.withinScans)
      |>.add (toRest steps_tDblTable.withinScans)
      |>.add (toRest ((Scale.SoftO.const _).mul steps_tResidues).withinScans)
      |>.add (toRest steps_tClasses.withinBuild)
      |>.add (toRest steps_tChunks.withinBuild)
      |>.add (toRest hwr
        |>.mul_add ((toRest (Scale.SoftO.const 0).withinBuild).mono_left fun _ _ => by simp [supTime])
        |>.mul_add ((hinst.mul hans).mono_right fun _ hθ => le_add_of_nonneg_right (budget_nonneg hθ))
        |>.add (toRest hscans)
        |>.add (toRest (Scale.SoftO.const _).withinBuild))
      |>.add (toRest (Scale.SoftO.const _).withinBuild)
  obtain ⟨C, hC, hsteps⟩ := hrest
  refine ⟨C, hC, fun Tn T hT n U κ h16 hDn hg1 hg hκ hU => ?_⟩
  have hθ : CostParams.Hyp ⟨n, D n, g n, U, κ⟩ := ⟨h16, hDn, hg1, hg, hκ, hU⟩
  have hns : ¬ SmallCase n (D n) (g n) := by
    have : g n ≤ Nat.sqrt (D n) := Nat.le_sqrt'.2 (by exact_mod_cast (Real.le_sqrt (g n).cast_nonneg (D n).cast_nonneg).1 hg)
    unfold SmallCase; omega
  have hsolver : ((supTime Tn n (D n) (queryCapNat n (D n)) : ℕ) : ℝ) ≤ T n (D n) (queryCapNat n (D n)) := by
    obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (queryCapNat n (D n) + 1)) ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (fun w => Tn [n, D n, w])
    rw [supTime, hsup]; exact hT n (D n) w _ hθ.one_le_n_nat hθ.one_le_D_nat (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw))
  have hteq : hostTime Dfun Gfun tD tG Tn n U = 4 * n * g n * supTime Tn n (D n) (queryCapNat n (D n)) +
      (hostSetup tD tG n (D n) + hostMain (fun _ => 0) n U (D n) (g n)) := by
    rw [hostTime, hDf n, hGf n hθ.one_le_n_nat, if_neg hns, hostMain, hostMain, hostLoopBound, hostLoopBound, show supTime (fun _ => 0) n (D n) (queryCapNat n (D n)) = 0 by simp [supTime]]; ring
  have hst := hsteps _ hθ
  rw [queryCapNat_eq n hθ.one_le_D_nat] at hsolver hteq
  rw [hteq]
  push_cast at hst ⊢
  have hq : 0 ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n))) := by positivity
  calc 4 * (n : ℝ) * g n * (supTime Tn n (D n) (queryCap n (D n)) : ℝ) + ((hostSetup tD tG n (D n) : ℝ) + hostMain (fun _ => 0) n U (D n) (g n))
      ≤ 4 * (n : ℝ) * g n * T n (D n) (queryCap n (D n)) + C * restBound ⟨n, D n, g n, U, κ⟩ := by gcongr
    _ ≤ bound17 strassen D g C T n κ := by unfold bound17 restBound budget; linarith

end Light.Sec3
