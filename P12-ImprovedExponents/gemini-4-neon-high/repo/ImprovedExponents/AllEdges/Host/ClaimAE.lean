module

public import ImprovedExponents.AllEdges.Host.ProgramAE
public import ImprovedExponents.AllEdges.Model
public import ImprovedExponents.HostMid.Defs
public import ImprovedExponents.Pipeline.Claims

@[expose] public section

namespace ImprovedExponents.AllEdges

open Light Light.Sec3 ThreeSumApsp ThreeSumApsp.Spec HostMid ParamRoutines

noncomputable def extraAE (n D g : ℕ) : ℕ :=
  4 * n * g * (49 * queryCapNat n D) + tScanCallAE (pieceSizeNat D g) * (n * n)
    + fillTime (n * n) + copyTime (n * n) + 32

theorem midHostRat_ae : MidHostRat lightModelAE := by
  intro a b c d hb hd hab hcd
  let D := paramDRat a b; let g := paramGRatOf a b c d
  let pk := paramPackRat a b c d hb hd hab hcd
  refine (hostBound_iff_claim17Mid _ _ _ _).2 (claim17MidAE_of_host strassen D g _ _
    (hostAE_of_paramProcs pk.procD pk.procG pk.D_pos pk.polyD pk.polyG pk.polyWD pk.polyWG) ?_)
  obtain ⟨C₀, hC₀, hbound⟩ := obeysBound17Mid_hostTime D g pk.D_eq pk.G_eq pk.stepsD.withinBuild pk.stepsG.withinBuild
  have hps : StepsMon (fun θ => pieceSizeNat θ.D θ.g) 0 1 0 :=
    steps_sqrt.of_le fun θ _ => pieceSizeNat_le_sqrt θ.D θ.g
  have hsc : StepsMon (fun θ => tScanCallAE (pieceSizeNat θ.D θ.g) * (θ.n * θ.n)) 2 1 0 := by
    unfold tScanCallAE tScan; growth [steps_n, hps]
  have hfl : StepsMon (fun θ => fillTime (θ.n * θ.n)) 2 0 0 := by unfold fillTime; growth [steps_n]
  have hcp : StepsMon (fun θ => copyTime (θ.n * θ.n)) 2 0 0 := by unfold copyTime; growth [steps_n]
  have hans : Steps (fun θ => 4 * θ.n * θ.g * (49 * queryCapNat θ.n θ.D))
      fun θ => (θ.n : ℝ) * θ.g * ((θ.n : ℝ) ^ 2 / Real.sqrt θ.D) :=
    ((Steps.const_mul (Dominated.refl _ _)).mul (Dominated.refl _ _)).mul
      (Steps.const_mul (Dominated.of_le fun _ hθ => cast_queryCapNat_le hθ))
  have hrest : Steps (fun θ => extraAE θ.n θ.D θ.g)
      fun θ => (θ.n : ℝ) * θ.g * ((θ.n : ℝ) ^ 2 / Real.sqrt θ.D) + budget θ :=
    (hans.mono_right fun _ hθ => le_add_of_nonneg_right (budget_nonneg hθ))
    |>.add (hsc.withinBuild.mono_right fun _ _ => le_add_of_nonneg_left (by positivity))
    |>.add (hfl.withinBuild.mono_right fun _ _ => le_add_of_nonneg_left (by positivity))
    |>.add (hcp.withinBuild.mono_right fun _ _ => le_add_of_nonneg_left (by positivity))
    |>.add ((Scale.SoftO.const _).withinBuild.mono_right fun _ _ => le_add_of_nonneg_left (by positivity))
  obtain ⟨C₁, hC₁, hextra⟩ := hrest
  refine ⟨2 * C₀ + C₁, by positivity, fun Tn T hT n U κ h16 hDn hg1 hg hκ hU => ?_⟩
  have hθ : CostParams.Hyp ⟨n, D n, g n, U, κ⟩ := ⟨h16, hDn, hg1, hg, hκ, hU⟩
  have hn1 : 1 ≤ n := hθ.one_le_n_nat; have hD1 : 1 ≤ D n := hθ.one_le_D_nat
  have hs : ¬ SmallCase n (D n) (g n) := by
    have hgD : g n ≤ Nat.sqrt (D n) :=
      Nat.le_sqrt'.2 (by exact_mod_cast (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1 hg)
    unfold SmallCase; omega
  have hsolver : ((supTime Tn n (midSize (D n) (g n)) (queryCapNat n (D n)) : ℕ) : ℝ) ≤
      T n (midSize (D n) (g n)) (queryCapNat n (D n)) := by
    obtain ⟨w, hw, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (queryCapNat n (D n) + 1))
      ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ (fun w => Tn [n, midSize (D n) (g n), w])
    rw [supTime, hsup]
    exact hT _ _ _ _ hn1 (one_le_midSize h16 hg1) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw))
  have hzero := hbound (fun _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ _ _ _ => by simp) n U κ h16 hDn hg1 hg hκ hU
  have hex := hextra ⟨n, D n, g n, U, κ⟩ hθ
  have hle : hostTimeAE pk.Dfun pk.Gfun pk.tD pk.tG (fun _ => 0) n U
      ≤ 2 * hostTime' pk.Dfun pk.Gfun pk.tD pk.tG (fun _ => 0) n U + extraAE n (D n) (g n) := by
    unfold hostTimeAE hostCoreTime hostTime' hostTime extraAE
    rw [pk.D_eq n, pk.G_eq n hn1, if_neg hs, if_neg hs]
    unfold hostMainAE hostMain hostLoopBoundAE hostLoopBound
    have hsup0 : ∀ m d c, supTime (fun _ => 0) m d c = 0 := fun _ _ _ => by simp [supTime]
    rw [hsup0, hsup0]
    generalize pieceSizeNat (D n) (g n) = q; generalize queryCapNat n (D n) = cap
    generalize falsePositiveBound n U (D n) = F; generalize 4 * n * g n = A
    have h1 : A * (tWrites n (D n) q + 0 + tAnswersAE cap) ≤
        A * (tWrites n (D n) q + 0 + tAnswers cap) + A * (49 * cap) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by unfold tAnswersAE tAnswers; omega)
    have h2 : tScanCallAE q * (F + n * n) ≤ 2 * (tScanCall q * (F + 1)) + tScanCallAE q * (n * n) := by
      rw [Nat.mul_add]
      refine Nat.add_le_add_right ?_ _
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (by unfold tScanCallAE tScanCall tScan; omega) (Nat.le_succ F)
    dsimp only [D, g] at h1; omega
  have heq : hostTimeAE pk.Dfun pk.Gfun pk.tD pk.tG Tn n U =
      4 * n * g n * supTime Tn n (midSize (D n) (g n)) (queryCapNat n (D n))
      + hostTimeAE pk.Dfun pk.Gfun pk.tD pk.tG (fun _ => 0) n U := by
    unfold hostTimeAE hostCoreTime; rw [pk.D_eq n, pk.G_eq n hn1, if_neg hs, if_neg hs]
    unfold hostMainAE hostLoopBoundAE
    have hsup0 : supTime (fun _ => 0) n (midSize (D n) (g n)) (queryCapNat n (D n)) = 0 := by
      simp [supTime]
    rw [hsup0]; ring
  have hcalls := mul_le_mul_of_nonneg_left hsolver (show (0 : ℝ) ≤ 4 * (n : ℝ) * g n by positivity)
  have hquery : 0 ≤ C₁ * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n))) := by positivity
  rw [heq]; rw [queryCapNat_eq n hD1] at hcalls ⊢
  have hle' : ((hostTimeAE pk.Dfun pk.Gfun pk.tD pk.tG (fun _ => 0) n U : ℕ) : ℝ)
      ≤ 2 * (hostTime' pk.Dfun pk.Gfun pk.tD pk.tG (fun _ => 0) n U : ℕ) +
        (extraAE n (D n) (g n) : ℕ) := by exact_mod_cast hle
  simp only [bound17Mid, budget] at hzero hex ⊢; push_cast
  linarith [hcalls, hle', hzero, hex, hquery]

end ImprovedExponents.AllEdges
