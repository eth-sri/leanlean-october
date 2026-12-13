module

public import HypoellipticAleksandrov.Parabolic.KrylovEstimate.Assembly
public import HypoellipticAleksandrov.Parabolic.SourceLocalHarnackScaling

/-! # Harnack comparison for classical solutions on the unit cylinder -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic

open KrylovEstimate Set MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-- The same jet approximation as in the maximum principle suffices for Harnack:
keep the original coefficient and bound the residual by the uniform jet error. -/
theorem exists_local_parabolic_harnack
    d (hd : 1 ≤ d) lam (hlam : 0 < lam) Lam (hlamLam : lam ≤ Lam) :
    ∃ hBox, 0 < hBox ∧ ∀ U B u t0 (v0 : PDE.Vec d) r,
      IsOpen U → 0 < r → parabolicClosedBox 2 r (t0 - r ^ 2) v0 ⊆ U →
      IsContinuousCoefficientOn B U → HasLowerEllipticityOn lam B U →
      HasUpperEllipticityOn Lam B U → IsScalarC12On u U → IsNonnegativeOn u U →
      (∀ z ∈ U, scalarTimeDerivative u z =
        matrixContraction (coefficientAt B z) (scalarSpatialHessian u z)) →
      ∀ v ∈ velocityCube v0 (r / 2), hBox * u (t0, v0) ≤ u (t0 + r ^ 2, v) := by
  obtain ⟨hBox, C, hh0, _, hC, hsource⟩ :=
    exists_source_local_parabolic_harnack d hd lam hlam Lam hlamLam
  refine ⟨hBox, hh0, ?_⟩
  intro U B u t0 v0 r hU hr hKU hB hLower hUpper hu hn heq v hv
  let K := parabolicClosedBox 2 r (t0 - r ^ 2) v0
  have hK : IsCompact K := isCompact_parabolicClosedBox _ _ _ _
  have hstart : (t0, v0) ∈ K := by
    rw [mem_parabolicClosedBox_iff]
    refine ⟨by nlinarith, by nlinarith, fun i => ?_⟩
    simpa using hr.le
  have hend : (t0 + r ^ 2, v) ∈ K := by
    rw [mem_parabolicClosedBox_iff]
    exact ⟨by nlinarith, by nlinarith, fun i => (hv i).le.trans (by linarith)⟩
  let L := C * r ^ ((d : ℝ) / (d + 1 : ℝ))
  have hL : 0 ≤ L := by unfold L; positivity
  have htotal : ContinuousOn (fun z => ∑ i, ∑ j, |coefficientAt B z i j|) K := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hB)).abs).mono hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn htotal
  have hM0 := (norm_nonneg _).trans (hM _ hstart)
  apply le_of_forall_pos_le_add
  intro ε hε
  let k := parabolicLpNormOn d (fun _ => 1) K
  obtain ⟨δ, hδ, hδε, hsmall⟩ := small_tolerance (by linarith : 0 < ε / 3)
    (add_nonneg zero_le_one hM0) (mul_nonneg hL ENNReal.toReal_nonneg)
  obtain ⟨w, hw, hj⟩ := exists_smooth_scalar_jet_close hU hK hKU u hu hδ
  let F := residual (coefficientAt B) w
  have hF := continuousOn_residual (coefficientAt B) w hB (isScalarC12On_of_contDiff_two hw U)
  have hb (z) (hz : z ∈ K) : |F z| ≤ δ * (1 + M) := by
    have h := residual_difference_le (coefficientAt B z) u w z hδ.le
      ((le_abs_self _).trans (hM z hz)) (hj z hz).2.1 (hj z hz).2.2.2
    simpa only [F, KrylovEstimate.residual, heq z (hKU hz), sub_self, sub_zero] using h
  have herr : L * parabolicLpNormOn d F K ≤ ε / 3 := by
    let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    let e := δ * (1 + M)
    have he : 0 ≤ e := by unfold e; positivity
    refine (mul_le_mul_of_nonneg_left ?_ hL).trans (by rwa [← mul_assoc, mul_comm L, mul_assoc])
    have hmono := ENNReal.toReal_mono
      (memLp_const (μ := volume.restrict K) (p := parabolicExponent d) e).eLpNorm_ne_top
      (eLpNorm_mono_ae ((hF.mono hKU).aestronglyMeasurable hK.measurableSet)
        (ae_restrict_of_forall_mem hK.measurableSet (fun z hz => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg he] using hb z hz)))
    refine hmono.trans_eq ?_
    simpa only [Pi.smul_def, smul_eq_mul, mul_one, coe_nnnorm, Real.norm_eq_abs,
      abs_of_nonneg he] using! lpNorm_const_smul e (fun _ => (1 : ℝ))
        (volume.restrict K) (p := parabolicExponent d)
  have hh := hsource K U B (fun z => w z + δ) F t0 v0 r hr hK hKU hU
    (Subset.refl _) hB (hw.add contDiff_const).contDiffOn hF
    (fun z hz => by linarith [(abs_le.mp (hj z hz).1).1, hn z (hKU hz)])
    (fun z hz => hLower z (hKU hz)) (fun z hz => hUpper z (hKU hz)) (by
      intro z _
      rw [parabolicOperator_add_const]
      exact (scalar_residual_eq_parabolicOperator (coefficientAt B) w hw z).symm) v hv
  apply (mul_le_mul_of_nonneg_left (show u (t0, v0) ≤ w (t0, v0) + δ from by
    linarith [(abs_le.mp (hj _ hstart).1).1]) hh0.le).trans
  exact hh.trans (by linarith only [hδε, herr, (abs_le.mp (hj _ hend).1).2])

/-! # Equal-time Harnack links inside the open unit cylinder -/

section
variable {d : ℕ} {w : PDE.Vec d} (hw : w ∈ PDE.euclideanBall (0 : PDE.Vec d) (1 / 2 : ℝ))
include hw

private theorem normSq_lt_quarter_of_mem_halfBall :
    PDE.vecNormSq w < 1 / 4 := by
  norm_num [PDE.euclideanBall, PDE.euclideanSqDist] at hw ⊢
  exact hw

private theorem coordinate_lt_half_of_mem_halfBall i :
    |w i| < 1 / 2 := by
  apply abs_lt_of_sq_lt_sq (by nlinarith [((PDE.sq_apply_le_vecNormSq w i).trans_lt
    (normSq_lt_quarter_of_mem_halfBall hw))]) (by norm_num)

end

/-- A fixed number of links reaches every upper point without crossing the terminal time. -/
theorem unitCylinder_harnack_link_geometry
    d (hd : 1 ≤ d) (P P' : TimeVelocity d)
    (hP : P ∈ Ioo (1 / 4) (1 / 2) ×ˢ
      PDE.euclideanBall 0 (1 / 2))
    (hP' : P' ∈ Ioo (3 / 4) 1 ×ˢ
      PDE.euclideanBall 0 (1 / 2)) :
    let m : ℕ := 256 * d
    let dt : ℝ := (P'.1 - P.1) / m
    let r : ℝ := Real.sqrt dt
    let t : ℕ → ℝ := fun k => P.1 + k * dt
    let v : ℕ → PDE.Vec d := fun k =>
      P.2 + (k / (m : ℝ)) • (P'.2 - P.2)
    0 < m ∧ 0 < r ∧ (t 0, v 0) = P ∧ (t m, v m) = P' ∧
    (∀ k < m, t (k + 1) = t k + r ^ 2) ∧
    (∀ k < m, parabolicClosedBox 2 r (t k - r ^ 2) (v k) ⊆
      Ioo 0 1 ×ˢ PDE.euclideanBall 0 1) ∧
    (∀ k < m, v (k + 1) ∈ velocityCube (v k) (r / 2)) := by
  let m := 256 * d
  let dt := (P'.1 - P.1) / (m : ℝ)
  let r := Real.sqrt dt
  let t : ℕ → ℝ := fun k => P.1 + (k : ℝ) * dt
  let v : ℕ → PDE.Vec d := fun k =>
    P.2 + ((k : ℝ) / (m : ℝ)) • (P'.2 - P.2)
  change 0 < m ∧ 0 < r ∧ (t 0, v 0) = P ∧ (t m, v m) = P' ∧ _
  have hdreal : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hm : 256 ≤ m := by dsimp [m]; omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 256) hm
  have hmreal : (256 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmd : (m : ℝ) = 256 * (d : ℝ) := by simp [m]
  have hgap0 : 1 / 4 < P'.1 - P.1 := by linarith [hP.1.2, hP'.1.1]
  have hgap1 : P'.1 - P.1 < 1 := by linarith [hP.1.1, hP'.1.2]
  have hdt : 0 < dt := div_pos (by linarith) hmpos
  have hmul : (m : ℝ) * dt = P'.1 - P.1 := by
    dsimp [dt]
    field_simp
  have hrsq : r ^ 2 = dt := Real.sq_sqrt hdt.le
  have hr : 0 < r := Real.sqrt_pos.mpr hdt
  have hdtSmall : dt < 1 / 256 := by nlinarith
  have hdSmall : (d : ℝ) * dt < 1 / 256 := by nlinarith
  have htstep : ∀ k : ℕ, t (k + 1) = t k + r ^ 2 := by
    intro k
    simp only [t, Nat.cast_add, Nat.cast_one, hrsq]
    ring
  have hvstep : ∀ k : ℕ, v (k + 1) - v k = (1 / (m : ℝ)) • (P'.2 - P.2) := by
    intro k
    ext i
    simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  have hcenter : ∀ k ≤ m,
      v k ∈ PDE.euclideanBall (0 : PDE.Vec d) (1 / 2 : ℝ) := by
    intro k hk
    have hb : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one₀ hmpos).mpr (by exact_mod_cast hk)
    have hconv := (PDE.convex_euclideanBall (0 : PDE.Vec d) (1 / 2 : ℝ))
      hP.2 hP'.2 (by linarith : 0 ≤ 1 - (k : ℝ) / (m : ℝ)) (div_nonneg (Nat.cast_nonneg _) hmpos.le)
      (by ring : (1 - (k : ℝ) / (m : ℝ)) + (k : ℝ) / (m : ℝ) = 1)
    convert hconv using 1
    ext i
    simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hrecip : 1 / (m : ℝ) < r / 2 := by
    have hsquare : ((m : ℝ) * r) ^ 2 = (m : ℝ) * (P'.1 - P.1) := by
      calc
        ((m : ℝ) * r) ^ 2 = (m : ℝ) * ((m : ℝ) * dt) := by rw [mul_pow, hrsq]; ring
        _ = _ := by rw [hmul]
    have hlarge : 2 < (m : ℝ) * r := by
      have hpos := mul_pos hmpos hr
      have hprod := mul_lt_mul_of_pos_left hgap0 hmpos
      nlinarith
    apply (div_lt_iff₀ hmpos).mpr
    nlinarith
  refine ⟨by omega, hr, ?_, ?_, fun k _ => htstep k, ?_, ?_⟩
  · simp [t, v]
  · apply Prod.ext
    · linarith
    · simp [v, div_self hmpos.ne', one_smul]
  · intro k hk w hw
    rcases w with ⟨s, w⟩
    rw [mem_parabolicClosedBox_iff] at hw
    have hkreal : (k : ℝ) ≤ (m : ℝ) - 1 := by
      have hs : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
      push_cast at hs
      linarith
    have htk0 : P.1 ≤ t k := by
      dsimp [t]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hdt.le)
    have htk1 : t k + dt ≤ P'.1 := by
      have hle := mul_le_mul_of_nonneg_right hkreal hdt.le
      dsimp [t]
      nlinarith
    have hnorm := normSq_lt_quarter_of_mem_halfBall (hcenter k (Nat.le_of_lt hk))
    have hdisp := vecNormSq_sub_le_natCast_mul_sq_of_mem_velocityClosedCube hw.2.2
    rw [hrsq] at hdisp
    have hsum := PDE.vecNormSq_add_le (v k) (w - v k)
    rw [add_sub_cancel] at hsum
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hrsq] at hw
      linarith [hP.1.1, hw.1]
    · rw [hrsq] at hw
      linarith [hP'.1.2, hw.2.1]
    · change PDE.euclideanSqDist w 0 < 1 ^ 2
      simpa [PDE.euclideanSqDist] using (show PDE.vecNormSq w < 1 by nlinarith)
  · intro k _ i
    have hcoord0 := coordinate_lt_half_of_mem_halfBall hP.2 i
    have hcoord1 := coordinate_lt_half_of_mem_halfBall hP'.2 i
    have hcoord : |P'.2 i - P.2 i| < 1 := by
      have hab := abs_sub_le (P'.2 i) 0 (P.2 i)
      simp only [sub_zero, zero_sub, abs_neg] at hab
      linarith
    have hstepi := congrFun (hvstep k) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hstepi
    rw [hstepi, abs_mul, abs_of_pos (one_div_pos.mpr hmpos)]
    calc
      (1 / (m : ℝ)) * |P'.2 i - P.2 i| < (1 / (m : ℝ)) * 1 :=
        mul_lt_mul_of_pos_left hcoord (one_div_pos.mpr hmpos)
      _ = 1 / (m : ℝ) := mul_one _
      _ < r / 2 := hrecip

/-! # The classical parabolic Harnack inequality on the unit cylinder -/

/-- Every nonnegative C¹,² solution satisfies the unit-cylinder Harnack comparison. -/
theorem parabolic_harnack_unit_cylinder
    N (hN : 1 ≤ N) lam (hlam : 0 < lam)
    Lam (hlamLam : lam ≤ Lam) :
    ∃ h, 0 < h ∧
      ∀ B u,
        IsContinuousCoefficientOn B
          (Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1) →
        (∀ z ∈ Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1,
          (coefficientAt B z).IsSymm) →
        HasLowerEllipticityOn lam B
          (Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1) →
        HasUpperEllipticityOn Lam B
          (Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1) →
        IsScalarC12On u
          (Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1) →
        IsNonnegativeOn u
          (Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1) →
        (∀ z ∈ Set.Ioo 0 1 ×ˢ PDE.euclideanBall 0 1,
          scalarTimeDerivative u z =
            matrixContraction (coefficientAt B z) (scalarSpatialHessian u z)) →
        ∀ P ∈ Set.Ioo (1 / 4) (1 / 2) ×ˢ
            PDE.euclideanBall 0 (1 / 2),
          ∀ P' ∈ Set.Ioo (3 / 4) 1 ×ˢ
              PDE.euclideanBall (0 : PDE.Vec N) (1 / 2),
            h * u P ≤ u P' := by
  obtain ⟨hBox, hh0, hlocal⟩ :=
    exists_local_parabolic_harnack N hN lam hlam Lam hlamLam
  refine ⟨hBox ^ (256 * N), pow_pos hh0 _, ?_⟩
  intro B u hB hSymm hLower hUpper hu huNonneg heq P hP P' hP'
  let U := Ioo (0 : ℝ) 1 ×ˢ PDE.euclideanBall (0 : PDE.Vec N) 1
  let m := 256 * N
  let dt := (P'.1 - P.1) / (m : ℝ)
  let r := Real.sqrt dt
  let t : ℕ → ℝ := fun k => P.1 + (k : ℝ) * dt
  let v : ℕ → PDE.Vec N := fun k =>
    P.2 + ((k : ℝ) / (m : ℝ)) • (P'.2 - P.2)
  have hgeom := unitCylinder_harnack_link_geometry N hN P P' hP hP'
  change 0 < m ∧ 0 < r ∧ (t 0, v 0) = P ∧ (t m, v m) = P' ∧
    (∀ k < m, t (k + 1) = t k + r ^ 2) ∧
    (∀ k < m, parabolicClosedBox 2 r (t k - r ^ 2) (v k) ⊆ U) ∧
    (∀ k < m, v (k + 1) ∈ velocityCube (v k) (r / 2)) at hgeom
  obtain ⟨_hm, hr, hstart, hend, htstep, hboxes, hvstep⟩ := hgeom
  have hchain : ∀ k ≤ m, hBox ^ k * u P ≤ u (t k, v k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [hstart]
    | succ k ih =>
      intro hk
      have hkm := Nat.lt_of_succ_le hk
      have hlink := hlocal U B u (t k) (v k) r (isOpen_Ioo.prod (PDE.isOpen_euclideanBall _ _)) hr (hboxes k hkm)
        hB hLower hUpper hu huNonneg heq (v (k + 1)) (hvstep k hkm)
      rw [← htstep k hkm] at hlink
      calc
        hBox ^ (k + 1) * u P = hBox * (hBox ^ k * u P) := by ring
        _ ≤ hBox * u (t k, v k) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hkm)) hh0.le
        _ ≤ u (t (k + 1), v (k + 1)) := hlink
  simpa [hend] using hchain m le_rfl

end HypoellipticAleksandrov.Parabolic
