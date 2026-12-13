module

public import QPBT.Games.ErrorFunctions
public import QPBT.Test.LowDegreeGameMeasurements
public import QPBT.Test.SoundnessDefs
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

namespace MIPStarRE.QPBT

theorem rpow_quarter_nonneg (x : ℝ) : 0 ≤ Real.rpow x (1 / 4 : ℝ) := by
  rcases lt_or_ge x 0 with hx | hx
  · change 0 ≤ x ^ (1 / 4 : ℝ)
    rw [Real.rpow_def_of_neg hx, show (1 / 4 : ℝ) * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
    positivity
  · exact Real.rpow_nonneg hx _

theorem sqrt_deficit_bound_le (m δP δQ : ℝ) (hm : 1 ≤ m) (hP : 0 ≤ δP) (hQ : 0 ≤ δQ) :
    Real.sqrt (2 * Real.sqrt (4 * m ^ 2 * δP) + 2 * Real.sqrt (4 * δQ)) ≤
      2 * Real.sqrt m * (Real.rpow δP (1 / 4 : ℝ) + Real.rpow δQ (1 / 4 : ℝ)) := by
  have h1 : Real.sqrt (4 * m ^ 2 * δP) = 2 * m * Real.sqrt δP := by
    rw [Real.sqrt_mul (by positivity), show (4 * m ^ 2 : ℝ) = (2 * m) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have h2 : Real.sqrt (4 * δQ) = 2 * Real.sqrt δQ := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
  have hPa : 0 ≤ 2 * (2 * m * Real.sqrt δP) := by positivity
  have hQa : 0 ≤ 2 * (2 * Real.sqrt δQ) := by positivity
  have hsq : Real.sqrt (2 * (2 * m * Real.sqrt δP) + 2 * (2 * Real.sqrt δQ)) ≤
      Real.sqrt (2 * (2 * m * Real.sqrt δP)) + Real.sqrt (2 * (2 * Real.sqrt δQ)) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sq_sqrt hPa, Real.sq_sqrt hQa, Real.sqrt_nonneg (2 * (2 * m * Real.sqrt δP)),
      Real.sqrt_nonneg (2 * (2 * Real.sqrt δQ))]
  have hPb : Real.sqrt (2 * (2 * m * Real.sqrt δP)) = 2 * Real.sqrt m * δP ^ (1 / 4 : ℝ) := by
    rw [show 2 * (2 * m * Real.sqrt δP) = 2 ^ 2 * m * Real.sqrt δP by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), hq δP hP]
  have hQb : Real.sqrt (2 * (2 * Real.sqrt δQ)) = 2 * δQ ^ (1 / 4 : ℝ) := by
    rw [show 2 * (2 * Real.sqrt δQ) = 2 ^ 2 * Real.sqrt δQ by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), hq δQ hQ]
  rw [h1, h2]; simp only [Real.rpow_eq_pow]
  have hsm : 1 ≤ Real.sqrt m := by simpa using Real.sqrt_le_sqrt hm
  nlinarith [Real.rpow_nonneg hQ (1 / 4 : ℝ)]

theorem exists_conditioned_polynomial_bound (pointError : ℝ → ℝ)
    (hpoint : IsPolyErr pointError) (constant : ℝ) (hconstant : 1 ≤ constant)
    (pastingError : ℝ → ℝ → ℝ) (hpasting : IsPolyErr₂ pastingError) :
    ∃ lineError : ℝ → ℝ → ℝ, IsPolyErr₂ lineError ∧
      ∀ error ratio mass : ℝ, 0 ≤ error → 0 ≤ ratio →
        1 / 2 ≤ mass → mass ≤ 1 →
        min 1 (mass * pastingError ratio
          ((8 * pointError error + constant * (error + Real.sqrt error)) / mass) + ratio) ≤
          lineError error ratio := by
  obtain ⟨Cp, ap, hCp, hap, hp⟩ := hpoint
  obtain ⟨Cg, ar, am, hCg, har, ham, hg⟩ := hpasting
  let s := min ap (1 / 2 : ℝ); let fr := min ar 1
  let M := 8 * Cp + 2 * constant; let K := (2 * M) ^ am; let C := Cg * (1 + K) + 1
  have hs : 0 < s := lt_min hap (by norm_num)
  have hfr : 0 < fr := lt_min har zero_lt_one
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨fun e r => C * (e ^ (s * am) + r ^ fr),
    ⟨C, s * am, fr, hC, mul_pos hs ham, hfr, fun e r he hr =>
      ⟨mul_nonneg (by linarith) (by positivity), le_rfl⟩⟩, fun e r m he hr hm hm1 => ?_⟩
  have heb := Real.rpow_nonneg he (s * am); have hrb := Real.rpow_nonneg hr fr
  by_cases h1 : e ≤ 1 ∧ r ≤ 1
  · rcases h1 with ⟨he1, hr1⟩
    have hpe := hp e he; simp only [Real.rpow_eq_pow] at hpe
    have hmn : 0 ≤ 8 * pointError e + constant * (e + Real.sqrt e) := by
      have := hpe.1; positivity
    have hle1 : e ^ ap ≤ e ^ s := Real.rpow_le_rpow_of_exponent_ge' he he1 hs.le (min_le_left _ _)
    have hle2 : e ≤ e ^ s := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' he he1 hs.le
        (show s ≤ 1 from (min_le_right _ _).trans (by norm_num))
    have hle3 : Real.sqrt e ≤ e ^ s := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge' he he1 hs.le (min_le_right _ _)
    have hdiv : (8 * pointError e + constant * (e + Real.sqrt e)) / m ≤ 2 * M * e ^ s :=
      (div_le_iff₀ (by linarith)).mpr (by
        have hsum : 8 * pointError e + constant * (e + Real.sqrt e) ≤ M * e ^ s := by
          dsimp [M]; nlinarith [hpe.2]
        nlinarith [mul_nonneg (show 0 ≤ m - 1 / 2 by linarith) (mul_nonneg hM (Real.rpow_nonneg he s))])
    have hdivp : ((8 * pointError e + constant * (e + Real.sqrt e)) / m) ^ am ≤ K * e ^ (s * am) :=
      (Real.rpow_le_rpow (div_nonneg hmn (by linarith)) hdiv ham.le).trans_eq
        (by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg he _), ← Real.rpow_mul he])
    have hrp : r ^ ar ≤ r ^ fr := Real.rpow_le_rpow_of_exponent_ge' hr hr1 hfr.le (min_le_left _ _)
    have hrl : r ≤ r ^ fr := by simpa using Real.rpow_le_rpow_of_exponent_ge' hr hr1 hfr.le (min_le_right _ _)
    have hgv := hg r ((8 * pointError e + constant * (e + Real.sqrt e)) / m) hr (div_nonneg hmn (by linarith))
    simp only [Real.rpow_eq_pow] at hgv
    refine (min_le_right _ _).trans ?_
    have hmle : m * pastingError r _ ≤ pastingError r _ := mul_le_of_le_one_left hgv.1 hm1
    have hgv2 : pastingError r _ ≤ Cg * (r ^ fr + K * e ^ (s * am)) :=
      hgv.2.trans (mul_le_mul_of_nonneg_left (add_le_add hrp hdivp) (by linarith))
    dsimp [C]; nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ Cg by linarith) hK) hrb,
      mul_nonneg (show 0 ≤ Cg by linarith) heb]
  · refine (min_le_left _ _).trans ?_
    have : 1 ≤ e ^ (s * am) + r ^ fr := by
      rcases not_and_or.mp h1 with h | h
      · linarith [Real.one_le_rpow (le_of_not_ge h) (mul_pos hs ham).le]
      · linarith [Real.one_le_rpow (le_of_not_ge h) hfr.le]
    nlinarith [mul_nonneg (show 0 ≤ C - 1 by linarith) (add_nonneg heb hrb)]

theorem exists_combining_polynomial_bound (pointError : ℝ → ℝ)
    (hpoint : IsPolyErr pointError) (lineError : ℝ → ℝ → ℝ)
    (hline : IsPolyErr₂ lineError) (constant : ℝ) (hconstant : 0 ≤ constant) :
    ∃ combinedError : ℝ → ℝ → ℝ, IsPolyErr₂ combinedError ∧
      ∀ error ratio dimension : ℝ, 0 ≤ error → 0 ≤ ratio → 1 ≤ dimension →
        min 1 (constant * ((pointError error) ^ (1 / 2 : ℝ) + Real.sqrt dimension *
          ((lineError error ratio) ^ (1 / 4 : ℝ) + (pointError error) ^ (1 / 4 : ℝ) +
            error ^ (1 / 4 : ℝ)))) ≤ dimension * combinedError error ratio := by
  obtain ⟨Cp, ap, hCp, hap, hp⟩ := hpoint
  obtain ⟨Cl, ae, ar, hCl, hae, har, hl⟩ := hline
  let b := min (ap / 4) (min (ae / 4) (1 / 4 : ℝ))
  let K := Cp ^ (1 / 2 : ℝ) + Cl ^ (1 / 4 : ℝ) + Cp ^ (1 / 4 : ℝ) + 1
  let C := 1 + constant * K
  have hb : 0 < b := by dsimp [b]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨fun e r => C * (e ^ b + r ^ (ar / 4)),
    ⟨C, b, ar / 4, hC, hb, by positivity, fun e r he hr =>
      ⟨mul_nonneg (by linarith) (by positivity), le_rfl⟩⟩, fun e r d he hr hd => ?_⟩
  have heb := Real.rpow_nonneg he b; have hrb := Real.rpow_nonneg hr (ar / 4)
  by_cases he1 : e ≤ 1
  · have hpe := hp e he; have hle := hl e r he hr
    have hpr (p : ℝ) (hp0 : 0 ≤ p) (hsm : b ≤ ap * p) : (pointError e) ^ p ≤ Cp ^ p * e ^ b :=
      ((Real.rpow_le_rpow hpe.1 hpe.2 hp0).trans_eq
        (by rw [Real.rpow_eq_pow, Real.mul_rpow (by linarith) (Real.rpow_nonneg he _),
          ← Real.rpow_mul he])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge' he he1 hb.le hsm) (by positivity))
    have hp4 := hpr (1 / 4) (by norm_num) (by have := min_le_left (ap / 4) (min (ae / 4) (1 / 4 : ℝ)); linarith)
    have hp2 := hpr (1 / 2) (by norm_num) (by have := min_le_left (ap / 4) (min (ae / 4) (1 / 4 : ℝ)); linarith)
    have hl4 : (lineError e r) ^ (1 / 4 : ℝ) ≤ Cl ^ (1 / 4 : ℝ) * (e ^ b + r ^ (ar / 4)) := by
      calc _ ≤ (Cl * (e ^ ae + r ^ ar)) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hle.1 hle.2 (by norm_num)
        _ = Cl ^ (1 / 4 : ℝ) * (e ^ ae + r ^ ar) ^ (1 / 4 : ℝ) := Real.mul_rpow (by linarith) (by positivity)
        _ ≤ Cl ^ (1 / 4 : ℝ) * ((e ^ ae) ^ (1 / 4 : ℝ) + (r ^ ar) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow (Real.rpow_nonneg he ae)
              (Real.rpow_nonneg hr ar) (by norm_num) (by norm_num)) (by positivity)
        _ ≤ _ := by
            rw [← Real.rpow_mul he, ← Real.rpow_mul hr]
            refine mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow_of_exponent_ge' he he1 hb.le ?_)
              (by simp [div_eq_mul_inv])) (by positivity)
            have := (min_le_right (ap / 4) (min (ae / 4) (1 / 4 : ℝ))).trans (min_le_left _ _); linarith
    have he4 : e ^ (1 / 4 : ℝ) ≤ e ^ b :=
      Real.rpow_le_rpow_of_exponent_ge' he he1 hb.le ((min_le_right _ _).trans (min_le_right _ _))
    have hsd : Real.sqrt d ≤ d := by nlinarith [Real.sq_sqrt (by linarith : 0 ≤ d), Real.sqrt_nonneg d]
    have hsum : (pointError e) ^ (1 / 2 : ℝ) + Real.sqrt d *
        ((lineError e r) ^ (1 / 4 : ℝ) + (pointError e) ^ (1 / 4 : ℝ) + e ^ (1 / 4 : ℝ)) ≤
        d * (K * (e ^ b + r ^ (ar / 4))) := by
      have hrnn : 0 ≤ (lineError e r) ^ (1 / 4 : ℝ) + (pointError e) ^ (1 / 4 : ℝ) + e ^ (1 / 4 : ℝ) :=
        add_nonneg (add_nonneg (Real.rpow_nonneg hle.1 _) (Real.rpow_nonneg hpe.1 _)) (Real.rpow_nonneg he _)
      have hsc := mul_le_mul hsd (add_le_add (add_le_add hl4 hp4) he4) hrnn (by linarith)
      have h2 := mul_le_mul_of_nonneg_left hp2 (by linarith : 0 ≤ d)
      dsimp [K]; nlinarith [Real.rpow_nonneg hpe.1 (1 / 2 : ℝ),
        mul_nonneg (by linarith : 0 ≤ d) (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Cp) (1 / 2 : ℝ)) hrb),
        mul_nonneg (by linarith : 0 ≤ d) (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Cp) (1 / 4 : ℝ)) hrb),
        mul_nonneg (by linarith : 0 ≤ d) hrb]
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hsum hconstant).trans ?_)
    dsimp [C]; nlinarith [mul_nonneg (by linarith : 0 ≤ d) (add_nonneg heb hrb)]
  · refine (min_le_left _ _).trans ?_
    have h1 := Real.one_le_rpow (le_of_not_ge he1) hb.le
    have h2 : 1 ≤ C * (e ^ b + r ^ (ar / 4)) := by nlinarith [mul_nonneg (show 0 ≤ C - 1 by linarith) (add_nonneg heb hrb)]
    nlinarith [mul_nonneg (show 0 ≤ d - 1 by linarith) (by linarith : 0 ≤ C * (e ^ b + r ^ (ar / 4)))]

theorem exists_global_pair_error_bound (pointError : ℝ → ℝ)
    (hpoint : IsPolyErr pointError) (combinedError : ℝ → ℝ → ℝ)
    (hcombined : IsPolyErr₂ combinedError)
    (combineConstant soundnessConstant soundnessPower finalScale : ℝ)
    (hcombineConstant : 0 ≤ combineConstant) (hsoundnessConstant : 1 ≤ soundnessConstant)
    (hsoundnessPower : 0 < soundnessPower) (hsoundnessPowerOne : soundnessPower ≤ 1)
    (hfinalScale : 0 ≤ finalScale) :
    ∃ finalConstant finalPower : ℝ, 1 < finalConstant ∧ 0 < finalPower ∧ finalPower < 1 ∧
      ∀ (params : AdmissibleParams) (error : ℝ), 0 ≤ error →
        min 1 (finalScale *
          (deltaLd soundnessConstant soundnessPower
              (combineConstant * (params.m : ℝ) *
                combinedError error ((params.m * params.d : ℕ) / (params.q : ℝ)) + error)
              params.q (2 * params.m + 2) params.d 1 +
            Real.sqrt (pointError error) + ((params.m * params.d : ℕ) / (params.q : ℝ)))) ≤
          deltaQld finalConstant finalPower error params.m params.d params.q := by
  obtain ⟨Cp, ap, hCp, hap, hp⟩ := hpoint
  obtain ⟨Cl, ae, ar, hCl, hae, har, hl⟩ := hcombined
  let b := min (1 / 2 : ℝ) (min soundnessPower (min (ae * soundnessPower)
    (min (ar * soundnessPower) (ap / 2))))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb_half : b ≤ 1 / 2 := min_le_left _ _
  have hb_s : b ≤ soundnessPower := (min_le_right _ _).trans (min_le_left _ _)
  have hb_e : b ≤ ae * soundnessPower := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb_r : b ≤ ar * soundnessPower :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb_p : b ≤ ap / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let lg := soundnessPower + ar * soundnessPower
  let gr := soundnessConstant + lg + 1
  let lc := soundnessConstant * (4 : ℝ) ^ soundnessConstant * ((combineConstant * Cl) ^ soundnessPower + 2)
  let cf := finalScale * (lc + Real.sqrt Cp + 1)
  let A := cf + gr + 2
  have hlg : 0 ≤ lg := by dsimp [lg]; positivity
  have hgr : 1 ≤ gr := by dsimp [gr]; linarith
  have hlc : 0 ≤ lc := by dsimp [lc]; positivity
  have hcf : 0 ≤ cf := by dsimp [cf]; positivity
  have hA : 1 < A := by dsimp [A]; linarith
  refine ⟨A, b, hA, hb, by linarith, fun params e he => ?_⟩
  let N : ℝ := ((params.m * params.d : ℕ) : ℝ)
  let N' : ℝ := (((2 * params.m + 2) * params.d : ℕ) : ℝ)
  let r : ℝ := N / (params.q : ℝ)
  let E := e ^ b + (params.q : ℝ) ^ (-b) + (2 : ℝ) ^ (-(b * N))
  have hm : (1 : ℝ) ≤ params.m := by exact_mod_cast params.one_le_m
  have hd : (1 : ℝ) ≤ params.d := by exact_mod_cast params.hd
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.mul_pos params.one_le_m params.hd
  have hq : (1 : ℝ) ≤ params.q := by
    obtain ⟨k, _, hqk⟩ := params.hq; rw [hqk]; exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  have hN0 : 0 ≤ N := by linarith
  have hq0 : 0 ≤ (params.q : ℝ) := by linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hEe : e ^ b ≤ E := by dsimp [E]; linarith [Real.rpow_nonneg hq0 (-b), Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b * N))]
  have hEq : (params.q : ℝ) ^ (-b) ≤ E := by dsimp [E]; linarith [Real.rpow_nonneg he b, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b * N))]
  change min 1 (finalScale * (deltaLd soundnessConstant soundnessPower
    (combineConstant * (params.m : ℝ) * combinedError e r + e) params.q (2 * params.m + 2) params.d 1 +
    Real.sqrt (pointError e) + r)) ≤ A * N ^ A * E
  by_cases he1 : e ≤ 1
  · have hem (p : ℝ) (h : b ≤ p) : e ^ p ≤ e ^ b := Real.rpow_le_rpow_of_exponent_ge' he he1 hb.le h
    have hqm (p : ℝ) (h : b ≤ p) : (params.q : ℝ) ^ (-p) ≤ (params.q : ℝ) ^ (-b) :=
      Real.rpow_le_rpow_of_exponent_le hq (neg_le_neg h)
    have hNlg : 1 ≤ N ^ lg := Real.one_le_rpow hN hlg
    have hcomb := hl e r he hr
    have hpoly : (combinedError e r) ^ soundnessPower ≤ Cl ^ soundnessPower * (N ^ (ar * soundnessPower) * E) := by
      have hps : e ^ (ae * soundnessPower) + r ^ (ar * soundnessPower) ≤ N ^ (ar * soundnessPower) * E := by
        have hreq : r ^ (ar * soundnessPower) = N ^ (ar * soundnessPower) * (params.q : ℝ) ^ (-(ar * soundnessPower)) := by
          dsimp [r]; rw [Real.div_rpow hN0 hq0, div_eq_mul_inv, Real.rpow_neg hq0]
        rw [hreq]
        have h1 := (hem _ hb_e).trans (le_mul_of_one_le_left (Real.rpow_nonneg he _)
          (Real.one_le_rpow hN (mul_nonneg har.le hsoundnessPower.le)))
        have h2 := mul_le_mul_of_nonneg_left (hqm _ hb_r) (Real.rpow_nonneg hN0 (ar * soundnessPower))
        dsimp [E]; nlinarith [mul_nonneg (Real.rpow_nonneg hN0 (ar * soundnessPower))
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(b * N)))]
      calc _ ≤ (Cl * (e ^ ae + r ^ ar)) ^ soundnessPower := Real.rpow_le_rpow hcomb.1 hcomb.2 hsoundnessPower.le
        _ = Cl ^ soundnessPower * (e ^ ae + r ^ ar) ^ soundnessPower := Real.mul_rpow (by linarith) (by positivity)
        _ ≤ Cl ^ soundnessPower * (e ^ (ae * soundnessPower) + r ^ (ar * soundnessPower)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _)
            simpa only [← Real.rpow_mul he, ← Real.rpow_mul hr] using
              Real.rpow_add_le_add_rpow (Real.rpow_nonneg he ae) (Real.rpow_nonneg hr ar)
                hsoundnessPower.le hsoundnessPowerOne
        _ ≤ _ := mul_le_mul_of_nonneg_left hps (Real.rpow_nonneg (by linarith) _)
    have hmN : (params.m : ℝ) ≤ N := by dsimp [N]; push_cast; nlinarith
    have hprod : (combineConstant * (params.m : ℝ) * combinedError e r) ^ soundnessPower ≤
        (combineConstant * Cl) ^ soundnessPower * N ^ lg * E := by
      rw [Real.mul_rpow (by positivity) hcomb.1]
      refine (mul_le_mul (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hmN hcombineConstant) hsoundnessPower.le)
        hpoly (Real.rpow_nonneg hcomb.1 _) (by positivity)).trans_eq ?_
      dsimp [lg]; rw [Real.mul_rpow hcombineConstant hN0, Real.mul_rpow hcombineConstant (by linarith),
        Real.rpow_add (by linarith : 0 < N)]; ring
    have hN' : N ≤ N' ∧ N' ≤ 4 * N := by dsimp [N, N']; push_cast; constructor <;> nlinarith only [hm, hd]
    have hbr : (combineConstant * (params.m : ℝ) * combinedError e r + e) ^ soundnessPower +
        (params.q : ℝ) ^ (-soundnessPower) + (2 : ℝ) ^ (-(soundnessPower * N')) ≤
        ((combineConstant * Cl) ^ soundnessPower + 2) * N ^ lg * E := by
      have h1 := (Real.rpow_add_le_add_rpow (mul_nonneg (mul_nonneg hcombineConstant (by positivity)) hcomb.1) he
        hsoundnessPower.le hsoundnessPowerOne).trans (add_le_add hprod ((hem _ hb_s).trans hEe))
      have h2 : (2 : ℝ) ^ (-(soundnessPower * N')) ≤ (2 : ℝ) ^ (-(b * N)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg
          ((mul_le_mul_of_nonneg_right hb_s hN0).trans (mul_le_mul_of_nonneg_left hN'.1 hsoundnessPower.le)))
      have h3 : (params.q : ℝ) ^ (-soundnessPower) + (2 : ℝ) ^ (-(soundnessPower * N')) ≤ E := by
        dsimp [E]; exact (add_le_add (hqm _ hb_s) h2).trans (by linarith only [Real.rpow_nonneg he b])
      have h4 := mul_le_mul_of_nonneg_right hNlg hE
      linarith only [h1, h3, h4]
    have hld : deltaLd soundnessConstant soundnessPower
        (combineConstant * (params.m : ℝ) * combinedError e r + e) params.q (2 * params.m + 2) params.d 1 ≤
        lc * N ^ (soundnessConstant + lg) * E := by
      have hs0 : 0 ≤ soundnessConstant := zero_le_one.trans hsoundnessConstant
      have hpre : soundnessConstant * N' ^ soundnessConstant ≤
          soundnessConstant * ((4 : ℝ) ^ soundnessConstant * N ^ soundnessConstant) :=
        mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (hN0.trans hN'.1) hN'.2 hs0).trans_eq
          (Real.mul_rpow (by norm_num) hN0)) hs0
      have heq : deltaLd soundnessConstant soundnessPower
          (combineConstant * (params.m : ℝ) * combinedError e r + e) params.q (2 * params.m + 2) params.d 1 =
          soundnessConstant * N' ^ soundnessConstant *
            ((combineConstant * (params.m : ℝ) * combinedError e r + e) ^ soundnessPower +
              (params.q : ℝ) ^ (-soundnessPower) + (2 : ℝ) ^ (-(soundnessPower * N'))) := by
        simp only [deltaLd, N', Nat.mul_one, Real.rpow_eq_pow, Nat.mul_comm params.d (2 * params.m + 2)]
      rw [heq]; refine (mul_le_mul hpre hbr
        (add_nonneg (add_nonneg (Real.rpow_nonneg (add_nonneg (mul_nonneg (mul_nonneg hcombineConstant (by positivity)) hcomb.1) he) _)
          (Real.rpow_nonneg hq0 _)) (Real.rpow_nonneg (by norm_num) _))
        (by positivity)).trans_eq ?_
      dsimp [lc]; rw [Real.rpow_add (zero_lt_one.trans_le hN) soundnessConstant lg]; ring
    have hrt : Real.sqrt (pointError e) ≤ Real.sqrt Cp * E := by
      calc _ ≤ Real.sqrt (Cp * e ^ ap) := Real.sqrt_le_sqrt (hp e he).2
        _ = Real.sqrt Cp * e ^ (ap / 2) := by
            rw [Real.sqrt_mul (zero_le_one.trans hCp)]; congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul he]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hem _ hb_p).trans hEe) (Real.sqrt_nonneg _)
    have hrb : r ≤ N * E := by
      dsimp [r]; rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left ((hqm 1 (hb_half.trans (by norm_num))).trans hEq) hN0
    have hld' := hld.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (le_add_of_nonneg_right zero_le_one)) hlc) hE)
    have hrt' := hrt.trans (le_mul_of_one_le_left (mul_nonneg (Real.sqrt_nonneg _) hE)
      (Real.one_le_rpow hN (zero_le_one.trans hgr)))
    have hrb' := hrb.trans (mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hgr) hE)
    have hfin : finalScale * _ ≤ cf * N ^ gr * E :=
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hld' hrt') hrb') hfinalScale).trans_eq
        (by dsimp [cf]; ring)
    have hcfA : cf ≤ A := by dsimp [A]; linarith only [hgr]
    have hgrA : gr ≤ A := by dsimp [A]; linarith only [hcf]
    exact (min_le_right _ _).trans (hfin.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hcfA (Real.rpow_le_rpow_of_exponent_le hN hgrA)
        (Real.rpow_nonneg hN0 gr) (zero_le_one.trans hA.le)) hE))
  · exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hA.le (Real.one_le_rpow hN (zero_le_one.trans hA.le)))
      ((Real.one_le_rpow (le_of_not_ge he1) hb.le).trans hEe))

end MIPStarRE.QPBT
