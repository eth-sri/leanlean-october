module

public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationIterationSteps
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockTaylor
public import HypoellipticAleksandrov.KineticAleksandrov.Holder.PropagationBlockBoundary
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Holder
open PDE Real

section
variable (d : ℕ)

/-- The explicit source constant propagates along the original C-one-one skeleton. -/
theorem propagation_explicit (hd : 1 ≤ d) (lam Lam H T0 T1 kx kv : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hH : 0 < H)
    (hkx : 0 < kx) (hkv : 0 < kv) (hT0 : 0 < T0) (hT1 : T0 ≤ T1)
    (p C_A : ℝ) (_hp : 1 ≤ p) (A : FullKineticCoefficient d)
    (hA : FullElliptic lam Lam A) (O : Set (KineticPoint d)) (_hO : IsOpen O)
    (tminus : ℝ) (P : KineticPoint d) (_hPO : P ∈ O)
    (hTP0 : T0 ≤ P.time - tminus) (hTP1 : P.time - tminus ≤ T1)
    (x v : ℝ → Vec d) (hsk : IsSkeleton x v H (-T0) (P.time - tminus))
    (hxP : x (P.time - tminus) = P.position) (hvP : v (P.time - tminus) = P.velocity)
    (htube : corridor tminus (-T0) (P.time - tminus) kx kv x v ⊆ O)
    (ell : ℝ) (hell : 0 ≤ ell) (u : KineticPoint d → ℝ)
    (hnonneg : ∀ Q ∈ O, 0 ≤ u Q) (hu : IsAdmissibleSupersolution A O p C_A u)
    (hinitial : ∀ Q ∈ corridor tminus (-T0) (P.time - tminus) kx kv x v,
      Q.time ≤ tminus → ell ≤ u Q) :
    (barrierGamma (barrierL d lam Lam H T1)) ^
      Nat.ceil (T1 / stepSize d lam Lam H T0 T1 kx kv) * ell ≤ u P := by
  let TP := P.time - tminus
  let hs := stepSize d lam Lam H T0 T1 kx kv
  let L := barrierL d lam Lam H T1
  let C := L * sqrt lam / 8
  have hhs : 0 < hs := stepSize_pos hH.le hT0 hkx hkv
  have hhsTP : hs ≤ TP := by
    have he := (propagation_step_time hH.le hhs (le_refl hs)).2
    linarith only [he, hTP0, hhs]
  obtain ⟨hn, hh, hhstar, hhalf, hnstar, hnTP⟩ :=
    propagation_ceiling_steps hhs hhsTP hTP1
  let n := Nat.ceil (TP / hs)
  let h := TP / (n : ℝ)
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hC : 0 < C := div_pos (mul_pos hL (sqrt_pos.mpr hlam)) (by norm_num)
  let eps := min (kx / 2) (min (kv / 2)
    (min (C * (hs / 2) ^ (3 / 2 : ℝ)) (C * sqrt (hs / 2))))
  have heps : 0 < eps := by dsimp only [eps]; positivity
  obtain ⟨y, w, hy, hw, hkin, hLip, hclose⟩ :=
    smooth_skeleton_approx x v H (-T0) TP (by linarith only [hT0, hTP0])
      hH.le hsk eps heps
  have hepsx : eps ≤ kx / 2 := min_le_left _ _
  have hepsv : eps ≤ kv / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hepspx : eps ≤ C * (hs / 2) ^ (3 / 2 : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hepspv : eps ≤ C * sqrt (hs / 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcontain := corridor_half_subset_of_approximation tminus (-T0) TP kx kv eps
    x v y w hepsx hepsv hclose
  have hfinal := hclose TP ⟨by linarith only [hTP0, hT0], le_rfl⟩
  have hposition : vecEuclideanNorm (P.position - y TP) ≤ C * h ^ (3 / 2 : ℝ) := by
    rw [vecEuclideanNorm_sub_comm, ← hxP]
    apply hfinal.1.le.trans (hepspx.trans ?_)
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hhalf (by norm_num)) hC.le
  have hvelocity : vecEuclideanNorm (P.velocity - w TP) ≤ C * sqrt h := by
    rw [vecEuclideanNorm_sub_comm, ← hvP]
    exact hfinal.2.le.trans
      (hepspv.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hhalf) hC.le))
  have hendpoint := propagation_smooth_endpoint hd hlam hLam hH.le hT0 hT1 hkx hkv
    hh hhstar hell n hn hnTP A hA O tminus hy hw hkin hLip (hcontain.trans htube)
    u hnonneg hu (fun Q hQ ht => hinitial Q (hcontain hQ) ht) P
    (by dsimp only [TP]; ring) hposition hvelocity
  have hg := barrierGamma_bounds hL
  have hpow := pow_le_pow_of_le_one hg.1.le hg.2.le hnstar
  exact (mul_le_mul_of_nonneg_right hpow hell).trans hendpoint

/-- The source propagation constant is uniform over coefficients, domains and skeletons. -/
theorem propagation (hd : 1 ≤ d) (lam Lam : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (H kx kv T0 T1 : ℝ) (hH : 0 < H) (hkx : 0 < kx)
    (hkv : 0 < kv) (hT0 : 0 < T0) (hT1 : T0 ≤ T1) :
  ∃ cprop : ℝ, 0 < cprop ∧ cprop ≤ 1 ∧
    ∀ (p C_A : ℝ), 1 ≤ p →
    ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
    ∀ O : Set (KineticPoint d), IsOpen O →
    ∀ (tminus : ℝ) (P : KineticPoint d), P ∈ O →
      T0 ≤ P.time-tminus → P.time-tminus ≤ T1 →
    ∀ x v : ℝ → Vec d,
      IsSkeleton x v H (-T0) (P.time-tminus) →
      x (P.time-tminus) = P.position → v (P.time-tminus) = P.velocity →
      corridor tminus (-T0) (P.time-tminus) kx kv x v ⊆ O →
    ∀ ell : ℝ, 0 ≤ ell →
    ∀ u : KineticPoint d → ℝ,
      (∀ Q ∈ O, 0 ≤ u Q) → IsAdmissibleSupersolution A O p C_A u →
      (∀ Q ∈ corridor tminus (-T0) (P.time-tminus) kx kv x v,
        Q.time ≤ tminus → ell ≤ u Q) → cprop*ell ≤ u P := by
  let L := barrierL d lam Lam H T1
  let hs := stepSize d lam Lam H T0 T1 kx kv
  have hL : 0 < L := barrierL_pos hd hlam hLam (hT0.le.trans hT1)
  have hg := barrierGamma_bounds hL
  refine ⟨(barrierGamma L) ^ Nat.ceil (T1 / hs), pow_pos hg.1 _,
    pow_le_one₀ hg.1.le hg.2.le, ?_⟩
  intro p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial
  exact propagation_explicit d hd lam Lam H T0 T1 kx kv hlam hLam hH hkx hkv hT0 hT1
    p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial

/-- The dimensional substitution preserves the source barrier height and width. -/
theorem propagation_barrier_scaling (lam Lam b : ℝ) {T : ℝ} (hT : 0 < T) :
    barrierL d lam Lam (b / sqrt T) T = barrierL d lam Lam b 1 ∧
      barrierW d lam Lam (b / sqrt T) T = barrierW d lam Lam b 1 := by
  have hs := (sqrt_pos.mpr hT).ne'
  have he : (b / sqrt T) ^ 2 * T = b ^ 2 := by
    rw [div_pow]
    calc
      _ = (b ^ 2 / (sqrt T) ^ 2) * (sqrt T) ^ 2 := by
        rw [sq_sqrt hT.le]
      _ = b ^ 2 := div_mul_cancel₀ _ (pow_ne_zero 2 hs)
  have hmul := div_mul_cancel₀ b hs
  have hL : barrierL d lam Lam (b / sqrt T) T = barrierL d lam Lam b 1 := by
    unfold barrierL XiStar
    rw [mul_assoc 2 ((b / sqrt T) ^ 2) T, he]
    simp only [mul_one]
  refine ⟨hL, ?_⟩
  unfold barrierW
  rw [hL]
  have he' : 2 * (b / sqrt T) * sqrt T = 2 * b := by
    rw [mul_assoc, hmul]
  rw [he']
  simp only [sqrt_one, mul_one]

/-- Both dimensional tube coefficients equal their normalized counterparts. -/
theorem propagation_tube_scaling (lam Lam b : ℝ) {T : ℝ} (hT : 0 < T) :
    velocityTubeConstant d lam Lam (b / sqrt T) T =
        velocityTubeConstant d lam Lam b 1 ∧
      positionTubeConstant d lam Lam (b / sqrt T) T =
        positionTubeConstant d lam Lam b 1 := by
  have hW := (propagation_barrier_scaling d lam Lam b hT).2
  have hs := (sqrt_pos.mpr hT).ne'
  have he := div_mul_cancel₀ b hs
  constructor
  · unfold velocityTubeConstant
    rw [hW]
    simp only [sqrt_one, mul_one]
    have hm : b / sqrt T * barrierW d lam Lam b 1 ^ 2 * sqrt T =
        b * barrierW d lam Lam b 1 ^ 2 := by
      calc
        _ = (b / sqrt T * sqrt T) * barrierW d lam Lam b 1 ^ 2 := by ring
        _ = _ := by rw [he]
    rw [hm]
  · unfold positionTubeConstant
    rw [hW]
    simp only [sqrt_one, mul_one]
    have hm : b / sqrt T * barrierW d lam Lam b 1 ^ 4 * sqrt T =
        b * barrierW d lam Lam b 1 ^ 4 := by
      calc
        _ = (b / sqrt T * sqrt T) * barrierW d lam Lam b 1 ^ 4 := by ring
        _ = _ := by rw [he]
    rw [hm]

/-- The complete source step restriction scales linearly with the terminal time. -/
theorem propagation_step_scaling (lam Lam a b cx cv : ℝ)
    (hb : 0 ≤ b) (hcx : 0 ≤ cx) {T : ℝ} (hT : 0 < T) :
    stepSize d lam Lam (b / sqrt T) (a * T) T
      (cx * T ^ (3 / 2 : ℝ)) (cv * sqrt T) =
      T * stepSize d lam Lam b a 1 cx cv := by
  have hW := (propagation_barrier_scaling d lam Lam b hT).2
  obtain ⟨hc1, hc2⟩ := propagation_tube_scaling d lam Lam b hT
  obtain ⟨_, hc2pos⟩ := tubeConstants_pos (d := d) (lam := lam) (Lam := Lam) (T1 := 1) hb
  have htime : a * T / barrierW d lam Lam b 1 ^ 2 =
      T * (a / barrierW d lam Lam b 1 ^ 2) := by ring
  have hvel : (cv * sqrt T / (2 * velocityTubeConstant d lam Lam b 1)) ^ 2 =
      T * (cv / (2 * velocityTubeConstant d lam Lam b 1)) ^ 2 := by
    rw [div_pow, mul_pow, sq_sqrt hT.le]
    ring
  have hpos : (cx * T ^ (3 / 2 : ℝ) / (2 * positionTubeConstant d lam Lam b 1)) ^
      (2 / 3 : ℝ) = T * (cx / (2 * positionTubeConstant d lam Lam b 1)) ^ (2 / 3 : ℝ) := by
    have he : cx * T ^ (3 / 2 : ℝ) / (2 * positionTubeConstant d lam Lam b 1) =
        (cx / (2 * positionTubeConstant d lam Lam b 1)) * T ^ (3 / 2 : ℝ) := by ring
    rw [he, mul_rpow (div_nonneg hcx (by positivity))
      (rpow_nonneg hT.le _), ← rpow_mul hT.le]
    norm_num
    ring
  unfold stepSize
  rw [hW, hc1, hc2, htime, hvel, hpos]
  rw [mul_min_of_nonneg _ _ hT.le, mul_min_of_nonneg _ _ hT.le]

/-- The propagation constant depends only on the source dimensionless parameters. -/
theorem propagation_dimensionless (hd : 1 ≤ d) (lam Lam a0 b0 cx cv : ℝ)
    (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (ha0 : 0 < a0) (ha01 : a0 ≤ 1)
    (hb0 : 0 < b0) (hcx : 0 < cx) (hcv : 0 < cv) :
  ∃ cprop : ℝ, 0 < cprop ∧ cprop ≤ 1 ∧
    ∀ T1 : ℝ, 0 < T1 →
    ∀ (p C_A : ℝ), 1 ≤ p →
    ∀ A : FullKineticCoefficient d, FullElliptic lam Lam A →
    ∀ O : Set (KineticPoint d), IsOpen O →
    ∀ (tminus : ℝ) (P : KineticPoint d), P ∈ O →
      a0*T1 ≤ P.time-tminus → P.time-tminus ≤ T1 →
    ∀ x v : ℝ → Vec d,
      IsSkeleton x v (b0/sqrt T1) (-a0*T1) (P.time-tminus) →
      x (P.time-tminus) = P.position → v (P.time-tminus) = P.velocity →
      corridor tminus (-a0*T1) (P.time-tminus)
        (cx*T1^(3/2 : ℝ)) (cv*sqrt T1) x v ⊆ O →
    ∀ ell : ℝ, 0 ≤ ell →
    ∀ u : KineticPoint d → ℝ,
      (∀ Q ∈ O, 0 ≤ u Q) → IsAdmissibleSupersolution A O p C_A u →
      (∀ Q ∈ corridor tminus (-a0*T1) (P.time-tminus)
          (cx*T1^(3/2 : ℝ)) (cv*sqrt T1) x v,
        Q.time ≤ tminus → ell ≤ u Q) → cprop*ell ≤ u P := by
  let L := barrierL d lam Lam b0 1
  let hs := stepSize d lam Lam b0 a0 1 cx cv
  have hL : 0 < L := barrierL_pos hd hlam hLam (by norm_num)
  have hg := barrierGamma_bounds hL
  refine ⟨(barrierGamma L) ^ Nat.ceil (1 / hs), pow_pos hg.1 _,
    pow_le_one₀ hg.1.le hg.2.le, ?_⟩
  intro T1 hT1 p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v hsk hxP hvP htube
    ell hell u hnonneg hu hinitial
  have hsqrt : 0 < sqrt T1 := sqrt_pos.mpr hT1
  have hkx : 0 < cx * T1 ^ (3 / 2 : ℝ) :=
    mul_pos hcx (rpow_pos_of_pos hT1 _)
  have hkv : 0 < cv * sqrt T1 := mul_pos hcv hsqrt
  have hH := div_pos hb0 hsqrt
  have hT0 := mul_pos ha0 hT1
  have hT01 : a0 * T1 ≤ T1 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha01 hT1.le
  have hbarrier := (propagation_barrier_scaling d lam Lam b0 hT1).1
  have hstep := propagation_step_scaling d lam Lam a0 b0 cx cv hb0.le hcx.le hT1
  have hratio : T1 / (T1 * hs) = 1 / hs := by
    field_simp
  have hconstant :
      (barrierGamma (barrierL d lam Lam (b0 / sqrt T1) T1)) ^
        Nat.ceil (T1 / stepSize d lam Lam (b0 / sqrt T1) (a0 * T1) T1
          (cx * T1 ^ (3 / 2 : ℝ)) (cv * sqrt T1)) =
      (barrierGamma L) ^ Nat.ceil (1 / hs) := by
    rw [hbarrier, hstep, hratio]
  have hresult := propagation_explicit d hd lam Lam (b0 / sqrt T1) (a0 * T1) T1
    (cx * T1 ^ (3 / 2 : ℝ)) (cv * sqrt T1) hlam hLam hH hkx hkv hT0 hT01
    p C_A hp A hA O hO tminus P hPO hTP0 hTP1 x v
    (by simpa only [neg_mul] using hsk) hxP hvP
    (by simpa only [neg_mul] using htube) ell hell u hnonneg hu
    (by simpa only [neg_mul] using hinitial)
  rw [hconstant] at hresult
  exact hresult

end

end HypoellipticAleksandrov.KineticAleksandrov.Holder
