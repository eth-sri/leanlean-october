module

public import OAI.NumberTheory.DirichletL.Descent.GlobalRetainedGatesRadius

public section

namespace OAI.SevenEighths.InverseMomentGlobalRetainedGates

open InverseMoment InverseFirstPriorityParents InverseWholePriorityRetainedSource InverseInitialArithmetic InverseSecondUniformCutoff FirstPassCubeLabels SecondPassArithmetic InverseSecondSourceBlocks

open ConcreteTraceCRT (eisEmbedding)

local notation "O" => ActualEisensteinCubic.O

variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] {Jo : ℕ}

variable (p : ι→O) (hp : ∀i,p i≠0) [∀i,(Ideal.span {p i}).IsMaximal]

include hp in

theorem supported_outer_caps
    (extra : CubeCoordinates ι→Finset ι) (original : Finset (Source ι Jo))
    (negative : Bool) (J : Finset σ) (lists) (pool)
    (Z delta eta L Y tau b X Lcol LY Lcap : ℝ)
    (hZ : 1≤Z) (hL : 0≤L) (hY : 0<Y) (hLc : L≤Z^Lcol) (hYi : Y⁻¹≤Z^LY)
    (hgeom : b*X≤Z^Lcap) (hphysical : delta+eta+2*Lcol+tau+LY≤Lcap) :
    ∀x∈supportedRetainedSource p extra original negative J lists pool
      (fun G E=>uniformSecondRadius p Z delta eta G E L Y (Z^tau)) b X,
      ∀i,outerNorms p x i≤Z^Lcap := by
  intro x hx i
  have hm := (mem_unifiedSource p pool _ _ x).mp (supported_subset p extra original negative J lists pool _ b X hx)
  have hg := (geometrySource_gate p _ b X x hx).trans hgeom
  have hG := (le_mul_of_one_le_right (primeProductNorm_pos p hp _).le (primeProductNorm_ge_one p hp _)).trans hg
  fin_cases i
  · exact hG
  · exact (primeProductNorm_mono p hp hm.2.2.1).trans hG
  · exact (le_mul_of_one_le_left (primeProductNorm_pos p hp _).le (primeProductNorm_ge_one p hp _)).trans hg
  · exact (show ‖eisEmbedding x.second.frequency‖^2≤‖eisEmbedding (OAI.SevenEighths.InverseMoment.actualSecondMultiplier p x *x.second.frequency)‖^2 by
      rw [map_mul,norm_mul,mul_pow]
      nlinarith [element_norm_ge_one (OAI.SevenEighths.InverseMoment.actualSecondMultiplier p x) (actualSecondMultiplier_ne_zero p x)]).trans
      (((mem_nonzeroChildFrequencyBall _ (actualSecondMultiplier_ne_zero p x) _ _).mp hm.2.2.2.2).2.trans ((show uniformSecondRadius p Z delta eta x.second.sourceCommon x.second.divisor L Y (Z^tau)≤ Z^(delta+eta+2*Lcol+tau+LY) by
          have hZ := (zero_lt_one.trans_le hZ)
          have hs : (primeProductNorm p x.second.divisor/primeProductNorm p x.second.sourceCommon)^2≤1 := pow_le_one₀ (by exact div_nonneg (primeProductNorm_pos p hp x.second.divisor).le (primeProductNorm_pos p hp x.second.sourceCommon).le) ((div_le_one (primeProductNorm_pos p hp x.second.sourceCommon)).mpr (primeProductNorm_mono p hp hm.2.2.1))
          unfold uniformSecondRadius
          rw [div_eq_mul_inv]
          calc
            _ ≤ Z^(delta+eta)*1*(Z^Lcol)^2*Z^tau*Z^LY := by gcongr
            _ = _ := by
              rw [mul_one,←Real.rpow_mul_natCast hZ.le]
              repeat rw [←Real.rpow_add hZ]
              ring).trans
        (Real.rpow_le_rpow_of_exponent_le hZ hphysical)))
