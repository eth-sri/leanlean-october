module

public import ImprovedExponents.Pipeline.Claims
public import ImprovedExponents.Pipeline.Choose
public import ImprovedExponents.Pipeline.Solved
public import ImprovedExponents.Total.Explicit
public import ImprovedExponents.Total.Uniform
public import ImprovedExponents.Total.Lop
public import ImprovedExponents.AllEdges.EtFromAe

@[expose] public section

namespace ImprovedExponents

open ThreeSumApsp ThreeSumApsp.Spec Light Light.Sec3 Light.Sec4 ParamRoutines

theorem allSolved_of_explicitFrom {δ : ℝ} {e : ℕ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ExplicitFrom lightModel δ e) : AllSolved δ :=
  allSolved_of_uniform hδ1 h
    (exactTriangleUniform_of_explicitFrom lightModel e hδ0 hδ1 h AllEdges.claim_bruteForce_ae
      closure_chooseBySize fun _ _ hle hT => SolvedIn.mono hT hle)

theorem lopClaim_of_thinClaim_light {ε γ q : ℝ} (hthin : ThinClaim lightModel ε γ q) (hγ : 0 ≤ γ)
    (hq : 0 ≤ q) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) : LopClaim lightModel ε (min γ 1) q :=
  lopClaim_of_thinClaim lightModel (le_min hγ zero_le_one) hq
    (by nlinarith [min_le_right γ 1, le_min hγ zero_le_one])
    (hthin.mono_gamma (min_le_left _ _)) claim_lopCountFromThinProduct claim_lopDetectFromCount

theorem explicitFrom_of_thinClaim_mid {ε γ q δ : ℝ} {σ e : ℚ}
    (hthin : ThinClaim lightModel ε γ q) (hγ : 0 ≤ γ) (hq : 0 ≤ q) (hε : ε ≤ 1 / 2)
    (hσ1 : (1 / 2 : ℝ) < σ) (hσ2 : (σ : ℝ) < 1) (he0 : (0 : ℝ) < e) (he : (e : ℝ) < ε)
    (hδ0 : 0 ≤ δ) (hsmall : 3 * (σ : ℝ) * e + δ ≤ 19 / 100)
    (hδ : δ < (e : ℝ) * min (2 * (σ : ℝ) - 1) (min γ (σ - q) - (2 * (σ : ℝ) - 1)))
    (M : DetTimeModel) (hM : M.lopDetect = lightModel.lopDetect) (hhost : MidHostRat M) :
    ExplicitFrom M δ 1 := by
  set d : ℚ := 2 * σ * e
  set η : ℚ := (2 * σ - 1) / (2 * σ)
  have hdR : (d : ℝ) = 2 * σ * e := by push_cast [d]; ring
  have hηR : (η : ℝ) = (2 * σ - 1) / (2 * σ) := by push_cast [η]; ring
  have hd0R : (0 : ℝ) < d := by rw [hdR]; positivity
  have hη0R : (0 : ℝ) < η := by rw [hηR]; exact div_pos (by linarith) (by linarith)
  have hη1R : (η : ℝ) < 1 / 2 := by rw [hηR, div_lt_iff₀ (by linarith)]; linarith
  have hd0 : 0 < d := by exact_mod_cast hd0R
  have hη0 : 0 < η := by exact_mod_cast hη0R
  have hone : 1 - (η : ℝ) = 1 / (2 * σ) := by rw [hηR]; field_simp; ring
  have hlop : LopClaim M ε (min γ 1) q := by
    obtain ⟨C, Td, hTd, hb⟩ := lopClaim_of_thinClaim_light hthin hγ hq (he0.le.trans he.le) hε
    exact ⟨C, Td, hM ▸ hTd, hb⟩
  have hd1 : (d : ℝ) < 1 := by rw [hdR]; nlinarith
  have hab : d.num.toNat ≤ 2 * d.den := by
    have := mul_num_lt_mul_den hd0.le (k := 1) (l := 1) (by norm_num) (by push_cast; linarith); omega
  have hcd : η.num.toNat ≤ 3 * η.den := by
    have := mul_num_lt_mul_den hη0.le (k := 1) (l := 2) (by norm_num) (by push_cast; linarith); omega
  have h1 : (d : ℝ) * η = e * (2 * σ - 1) := by rw [hdR, hηR]; field_simp
  have h2 : (d : ℝ) * (min γ 1 * (1 - η)) = e * min γ 1 := by rw [hone, hdR]; field_simp
  have h3 : (d : ℝ) * (1 / 2 - q * (1 - η)) = e * (σ - q) := by rw [hone, hdR]; field_simp
  have hkey : (d : ℝ) * min (η : ℝ) (min (min γ 1 * (1 - η)) (1 / 2 - q * (1 - η)) - η)
      = e * min (2 * (σ : ℝ) - 1) (min γ (σ - q) - (2 * (σ : ℝ) - 1)) := by
    rw [mul_min_of_nonneg _ _ hd0R.le, mul_sub, mul_min_of_nonneg _ _ hd0R.le, h1, h2, h3,
      ← mul_min_of_nonneg _ _ he0.le, ← mul_sub, ← mul_min_of_nonneg _ _ he0.le,
      min_assoc, min_eq_right (by linarith : (σ : ℝ) - q ≤ 1)]
  exact explicitFrom_mid M (D := paramDRat d.num.toNat d.den)
    (g := paramGRatOf d.num.toNat d.den η.num.toNat η.den) hd0R hη0R hη1R
    (le_min hγ zero_le_one) hq hδ0 (by rw [hdR]; linarith)
    (fun _ => by rw [rat_eq_div hd0.le]; rfl) (fun _ => by rw [rat_eq_div hη0.le]; rfl)
    (hhost d.num.toNat d.den η.num.toNat η.den d.den_pos η.den_pos hab hcd) hlop
    (by rw [hone, hdR]; convert he using 1; field_simp) (by rwa [hkey])

end ImprovedExponents
