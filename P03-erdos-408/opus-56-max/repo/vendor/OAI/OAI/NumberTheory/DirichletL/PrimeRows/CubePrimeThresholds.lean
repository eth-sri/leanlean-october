module

public import OAI.NumberTheory.DirichletL.Detector.RayPoolGood
public import OAI.NumberTheory.DirichletL.Detector.HighRowsCentralLower

public section

namespace OAI

open Filter

namespace SevenEighths.ProbeHighRowFamily

open HeckeFamily ProbeRaySlots

theorem central_pool_good_eventually (η : Character) (e c b dmin rmin : ℝ)
    (he : 0<e) (hc : 0<c) (hcb : c≤b) (hd : 0<dmin) (hr : 0<rmin) :
    ∀ᶠ Z : ℝ in atTop,∀(C : Set (Ideal O)) (S : Finset (Ideal O)) (d r : ℝ),dmin≤d → rmin≤r →
      ∀P∈pool C S c b ((Z^d)^r),P.val∉S ∧ IsCoprime P.val η.modulus ∧
        (480:ℝ)≤P.val.absNorm ∧ 198*(P.val.absNorm:ℝ)^(-10*e)≤1/2 := by
  obtain ⟨Q0,hQ0,hsmall⟩ := show ∃Q0 : ℝ,480≤Q0 ∧ ∀Q : ℝ,Q0≤Q→198*Q^(-10*e)≤1/2 by
      obtain ⟨Q0,hQ0⟩ := Filter.eventually_atTop.mp ((show Tendsto (fun Q : ℝ=>198*Q^(-10*e)) atTop (nhds 0) by
          simpa  using
            (tendsto_rpow_neg_atTop (by positivity)).const_mul 198).eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)))
      refine ⟨max 480 Q0,le_max_left _ _,?_⟩
      grind
  have ht := (tendsto_rpow_atTop (mul_pos hd hr)).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop Q0),
    ht.eventually (eventually_gt_atTop (η.modulus.absNorm:ℝ))] with Z hZ hQ hη
  intro C S d r hdd hrr P hP
  have hD : 0<(Z^d)^r := by positivity
  have hle : c*Z^(dmin*rmin)≤c*(Z^d)^r := by
    rw [←Real.rpow_mul (zero_lt_one.trans_le hZ).le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hZ
      (mul_le_mul hdd hrr hr.le (hd.trans_le hdd).le)) hc.le
  have hl := (pool_norm_bounds C S hc.le hcb hD P hP).1
  have hq : Q0≤(P.val.absNorm:ℝ) := by linarith
  exact ⟨(mem_pool C S c b _ P).mp hP |>.2.2.2,
    prime_coprime_of_norm_gt η P (hη.trans_le (hle.trans (by linarith))),hQ0.trans hq,hsmall _ hq⟩
