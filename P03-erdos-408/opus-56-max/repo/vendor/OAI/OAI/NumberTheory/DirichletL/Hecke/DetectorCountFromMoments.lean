module

public import OAI.NumberTheory.DirichletL.Hecke.DetectorRawBranches

public section

namespace OAI

open Set Filter

open scoped ContDiff

namespace SevenEighths.HeckeDetectorCountFromMoments

open HeckeFamily HeckeDetectorRawFiber HeckeDetectorBranchBudget HeckeDetectorRowCount

theorem count_from_raw_moments
    (M) [NeZero M] (H)
    (hH : RayOrthogonality.globalUnits M≤H) (S : Finset (Ideal O))
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀ y,0≤φ y) (hφne : φ≠0)
    (a₀ b₀ B₀) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀) (hB₀ : 0<B₀)
    (hφs : Function.support φ⊆Ioo a₀ b₀) (hφB : ∀ y,φ y≤B₀)
    (εm) (hεm : 0<εm) :
    ∃ c κ K₀ : ℝ,0<c ∧ c≤1 ∧ 0<κ ∧ 0≤K₀ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (a ε tstar T allowance Δ ν C height : ℝ) (i : ℕ),
      1<U → 51/100<a → 2*a-1≤5/6 → 0≤ε → ε≤1/1000 →
      1≤tstar → tstar≤3/2 → 0≤Δ → Δ≤1/8 → 0<ν → 0≤C → 0≤height →
      2*Real.pi*allowance+(3*i : ℕ)*T≤height →
      ∀ {Label Slot : Type*} (F : Fiber M H Label Slot U a ε tstar T allowance i),
      Moments F Δ c κ C height εm →
      F.rows.card ≤fiberConstant C height K₀*
        U^(max (shortExponent (2*a-1) (F.q/(2*a-1)) tstar) (longExponent (2*a-1) tstar)+
          Δ/4+159*ε+εm+F.mesh+7*ν) := by
  obtain ⟨c,κ,K₀,hc,hc1,hκ,hK,hamp⟩ := HeckeDetectorNoSlotInverseCount.no_slot_inverse_count
    M H hH S φ hφ hφc hφp hφ0 hφne a₀ b₀ B₀ ha₀ hab₀ hB₀ hφs hφB 2 εm (by norm_num) hεm
  refine ⟨c,κ,K₀,hc,hc1,hκ,hK,?_⟩
  filter_upwards [hamp] with U hamp
  intro a ε tstar T allowance Δ ν C height i hU ha hδcap hε hεsmall ht ht' hΔ hΔ' hν hC hh hf
    Label Slot F moments
  let δ := 2*a-1
  let x := F.q/δ
  have hδ : 0<δ := by linarith
  have ha' : 1/2≤a := by linarith
  have hδ1 : δ≤1 := by dsimp [δ]; linarith
  obtain ⟨hq0,hqδ⟩ := F.mean_bounds ha'
  have hx := div_nonneg hq0 hδ.le
  have hx' : x≤1/2 := (div_le_iff₀ hδ).mpr (by dsimp [δ]; linarith)
  have hqx : δ*x=F.q := by dsimp [x]; field_simp
  have hgeom := F.lengths hU
  obtain ⟨hconst,hconstP,hconstI,hconstI0⟩ := fiberConstant_bounds C height K₀ hC hh hK
  have promote (C' p q : ℝ) (hC' : C'≤fiberConstant C height K₀)
      (hb : F.rows.card≤C'*U^p) (hpq : p≤q) :
      F.rows.card≤fiberConstant C height K₀*U^q := hb.trans ((mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg (zero_lt_one.trans hU).le _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hU.le hpq) hconst))
  have hp0 := F.plain_unmarked_count moments hU (by linarith) hC hh hf
  convert count_bound_of_source_branches F.rows.card (fiberConstant C height K₀) U δ x Δ
        tstar F.r F.m (commonLoss ε εm F.mesh ν) ν ε hconst hU.le hδ.le hδcap hx hx' hΔ hΔ'
        ht ht' hν.le hε hgeom.1 hgeom.2.1 (by
            apply promote _ _ _ hconstI0 (hamp F.rows F.family a ε tstar T allowance i hU ha'
                  _ F.label F.left F.right F.fixed_label F.fixed_left F.fixed_right
                  (show 0≤F.r by linarith) (show F.r≤2 by linarith) F.rowData F.reverse C height hC hh hf F.row_norm F.row_coeff moments.inverse_raw)
            exact no_slot_inverse_loss F.r δ ε εm F.mesh ν hε F.mesh_nonneg hν.le) (by
            apply promote _ _ _ hconstP hp0
            exact no_slot_plain_loss F.m δ ε εm F.mesh ν hε hgeom.2.2.1 F.mesh_nonneg hν.le) (by
            intro hr hr1 hv
            obtain ⟨hz,hz',hcap1,hcap2⟩ := inverse_requested_capacity F.r ν hr hr1 hν hv
            apply promote _ _ _ hconstI (F.inverse_marked_count moments hU ha' hC hh hf ((1-F.r)/2-ν) hz hz' hcap1 hcap2)
            have hl := inverse_marked_loss F.r δ x ε εm F.mesh ν hδ.le hδ1 hx hx' hε F.mesh_nonneg hν.le
            rwa [hqx] at hl) (by
            intro hr hm hv
            obtain ⟨hz,hz',hcap⟩ := show 0≤(1-2*F.m)/(9/2+12*Δ)-ν ∧ (1-2*F.m)/(9/2+12*Δ)-ν≤7/37 ∧ 2*F.m+6*(3/4+2*Δ)*((1-2*F.m)/(9/2+12*Δ)-ν)≤1 by
                have hcross := crossing_bounds hx hx' ht ht'
                have hd : 0<9/2+12*Δ := by linarith
                have hc : (1-2*F.m)/(9/2+12*Δ)≤7/37 := (div_le_iff₀ hd).mpr (by nlinarith)
                refine ⟨by linarith,by linarith,?_⟩
                rw [show 6*(3/4+2*Δ)=9/2+12*Δ by ring,mul_sub,mul_div_cancel₀ _ hd.ne']
                nlinarith
            apply promote _ _ _ hconstP (F.plain_marked_count moments hU ha' hΔ hC hh hf
                  ((1-2*F.m)/(9/2+12*Δ)-ν) hz hz' hcap)
            simpa only [hqx] using show 1-2*δ*F.m-2*(δ*x)*((1-2*F.m)/(9/2+12*Δ)-ν)+4*ε+δ*F.mesh+εm≤ 1-2*δ*F.m-2*(δ*x)*(1-2*F.m)/(9/2+12*Δ)+commonLoss ε εm F.mesh ν by
                have hm := mul_le_mul_of_nonneg_right hδ1 F.mesh_nonneg
                have hn := mul_le_mul_of_nonneg_right (show 2*(δ*x)≤1 by nlinarith) hν.le
                unfold commonLoss
                grind) using 1; congr 2
  unfold commonLoss
  ring
