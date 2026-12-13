module

public import OAI.NumberTheory.DirichletL.Detector.SpectralWeights
public import OAI.NumberTheory.DirichletL.Detector.ZeroIndex

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeEuler
open scoped Classical
open ActualEisensteinCubic CompletedGauss ConcretePrimeRowBridge ProbePrimePower
variable (p : Eis) (hp : Prime p) [(⟮p⟯ : EisIdeal).IsMaximal]
  (hg : goodLambda ∉ ⟮p⟯) (hc : ringChar (Eis ⧸ ⟮p⟯) ≠ 2)

def sourceScalar (t k j : ℕ) : ℂ :=
  if t=0 then
    if k=0 then 1 else (actualSextic ⟮p⟯ hg ^ k) <| Ideal.Quotient.mk _ <| p^j
  else positiveScalar p hp.ne_zero (actualSextic ⟮p⟯ hg) (t-1) k j

variable (eta a x w z : ℂ)

section
variable (e l k m : ℕ)

def sourcePrincipalTerm : ℂ :=
  sourceWeightedScalar (Ideal.absNorm ⟮p⟯) eta a
    (localGamma p hp.ne_zero hg 1) (star <| localGamma p hp.ne_zero hg 3)
    (actualSextic ⟮p⟯ hg <| -1) x w z
    (sourceScalar p hp hg (e+3*l) k <| 6*m) e l k m

lemma sourcePrincipalTerm_pos (ht : e+3*l≠0) :
    sourcePrincipalTerm p hp hg eta a x w z e l k m =
      principalMarkedTerm p hp hg eta a
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-x)) ((Ideal.absNorm ⟮p⟯:ℂ)^(-w))
        (coordV (Ideal.absNorm ⟮p⟯) z) e l k m := by
  unfold sourcePrincipalTerm
  rw [sourceWeightedScalar_actual p hp hg]
  simp only [sourceScalar, ht, ite_false, principalMarkedTerm, coordV, Complex.ofReal_natCast]

end

lemma sourcePrincipalTerm_zero (k m : ℕ) :
    sourcePrincipalTerm p hp hg eta a x w z 0 0 k m =
      zeroIndexTerm p (actualSextic ⟮p⟯ hg)
        ((Ideal.absNorm ⟮p⟯:ℂ)^(-w))
        (coordV (Ideal.absNorm ⟮p⟯) z) k m := by
  unfold sourcePrincipalTerm
  rw [sourceWeightedScalar_actual p hp hg]
  simp only [weightedScalar, localCubePhase, sourceScalar, zeroIndexTerm, coordV,
    mul_zero, add_zero, pow_zero,  one_mul, zero_mul, Nat.choose_zero_succ,
    ite_true, Complex.ofReal_natCast]

def sourcePrincipalSeries : ℂ :=
  ∑ e : Fin 2, ∑' l, ∑' k, ∑' m, sourcePrincipalTerm p hp hg eta a x w z e.val l k m

variable (hV : ‖coordV (Ideal.absNorm ⟮p⟯) z‖<1)
  (hR : ‖coordR (Ideal.absNorm ⟮p⟯) (a^2) x z‖<1)
  (hW : ‖coordW (Ideal.absNorm ⟮p⟯) 1 w‖<1)
include hV hR hW

include hc in
lemma sourcePrincipalSeries_eq :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    sourcePrincipalSeries p hp hg eta a x w z =
      principalFullSeries p hp hg eta a ((Q:ℂ)^(-x)) ((Q:ℂ)^(-w)) (coordV Q z) := by
  dsimp only
  simp only [Complex.ofReal_natCast]
  let X := (Ideal.absNorm ⟮p⟯:ℂ)^(-x)
  let W := (Ideal.absNorm ⟮p⟯:ℂ)^(-w)
  let V := coordV (Ideal.absNorm ⟮p⟯) z
  have hQ : 0 < 𝒩 ⟮p⟯ := by
    exact_mod_cast Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
      <| Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero
  have hr : ‖evenRatio (Ideal.absNorm ⟮p⟯) a X V‖<1 := by
    have he := evenRatio_eq_coordR _ hQ a x z
    simp only [Complex.ofReal_natCast] at he
    change ‖evenRatio _ a _ _‖<1
    rw [he]
    exact hR
  have hW' : ‖W‖<1 := by simpa only [W, coordW, one_mul, Complex.ofReal_natCast] using hW
  have he :=
    principalInner_even_hasSum p hp hg hc eta a X W V hV hr |>.summable
  have h0 : (∑' k, ∑' m, sourcePrincipalTerm p hp hg eta a x w z 0 · k m) =
      (fun l => principalInner p hp hg eta a X W V 0 l +
        if l=0 then zeroIndexSeries p (actualSextic ⟮p⟯ hg) W V else 0) := by
    funext l
    by_cases hl : l=0
    · subst l
      simp only [sourcePrincipalTerm_zero, principalInner_zero p hp hg,  ite_true,
        zero_add, zeroIndexSeries, W, V]
    · rw [ite_eq_right hl, add_zero]
      apply tsum_congr
      intro k
      apply tsum_congr
      intro m
      exact sourcePrincipalTerm_pos p hp hg eta a x w z 0 l k m <| by omega
  have h1 : (∑' k, ∑' m, sourcePrincipalTerm p hp hg eta a x w z 1 · k m) =
      principalInner p hp hg eta a X W V 1 := by
    funext l
    apply tsum_congr
    intro k
    apply tsum_congr
    intro m
    exact sourcePrincipalTerm_pos p hp hg eta a x w z 1 l k m <| by omega
  unfold sourcePrincipalSeries principalFullSeries principalMarkedSeries
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [h0, h1, he.tsum_add (hasSum_ite_eq 0 _).summable, tsum_ite_eq,
    zeroIndexSeries_eq p hp _ W V hW' hV]
  ring

include hc in

theorem sourcePrincipalSeries_euler_identity
    (hD : 1-coordD (Ideal.absNorm ⟮p⟯) eta 1 x ≠ 0) :
    let Q : ℝ := Ideal.absNorm ⟮p⟯
    sourcePrincipalSeries p hp hg eta a x w z =
      (1-coordD Q eta 1 x) / ((1-coordV Q z)*(1-coordW Q 1 w)) *
        unramifiedClosed Q (a^2) eta 1 x w z := by
  rw [sourcePrincipalSeries_eq p hp hg hc eta a x w z hV hR hW]
  apply principalFullSeries_euler_identity <;> assumption

end OAI.SevenEighths.ProbeEuler
