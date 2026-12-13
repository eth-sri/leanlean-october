module

public import OAI.NumberTheory.DirichletL.Dictionary.InverseUniformScale

@[expose] public noncomputable section

namespace OAI.SevenEighths.DetectorDictionaryInverseUniform
open scoped Classical ContDiff ComplexConjugate
open Set HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorDyadicProfiles
open HeckeDetectorRowwisePolynomial CenteredMomentDetectorDictionary

lemma logTest_apply (W : ℝ→ℂ) (n : ℕ) (x : ℝ) :
    logTest W n x=(Real.log x:ℂ)^n*W x := by
  induction n with
  | zero => simp [logTest]
  | succ n ih => simp only [logTest,logProfile,ih,pow_succ];ring

section
variable (reverse : Bool) (n : ℕ) (V W : ℝ→ℂ)

def baseProfile (R : ℝ) : ℝ→ℂ :=
  logTest (orientedProfile reverse <| ratioProfile V W R) n

lemma baseProfile_support (R : ℝ) :
    Function.support (baseProfile reverse n V W R)⊆Function.support W := by
  apply logTest_support _ _ |>.trans
  cases reverse
  · exact ratioProfile_support V W R
  · rw [orientedProfile,ite_eq_left rfl,conjugate_profile_support]
    exact ratioProfile_support V W R

lemma baseProfile_smooth (R a b : ℝ)
    (ha : 0<a) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hs : Function.support W⊆Icc a b) : ContDiff ℝ ∞ <| baseProfile reverse n V W R := by
  apply logTest_smooth _ n a b ha
  · cases reverse
    · exact ratioProfile_support V W R |>.trans hs
    · rw [orientedProfile,ite_eq_left rfl,conjugate_profile_support]
      exact ratioProfile_support V W R |>.trans hs
  · have hv : ContDiff ℝ ∞ <| ratioProfile V W R :=
      hV.comp (by fun_prop) |>.mul hW
    cases reverse
    · exact hv
    · exact conjugate_profile_smooth _ hv

def inverseLogFamily (p : ℝ×ℝ) (x : ℝ) : ℂ :=
  Real.exp (-p.1*x) • ((x:ℂ)^n*
    (orientedProfile reverse V (p.2*Real.exp x)*orientedProfile reverse W (Real.exp x)))

lemma inverseLogFamily_smooth (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ <| Function.uncurry <| inverseLogFamily reverse n V W := by
  have hv : ContDiff ℝ ∞ <| orientedProfile reverse V := by
    cases reverse
    · exact hV
    · exact conjugate_profile_smooth _ hV
  have hw : ContDiff ℝ ∞ <| orientedProfile reverse W := by
    cases reverse
    · exact hW
    · exact conjugate_profile_smooth _ hW
  unfold inverseLogFamily Function.uncurry
  exact (by fun_prop : ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ=>Real.exp <| -p.1.1*p.2)).smul
    <| Complex.ofRealCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ∞ (fun p : (ℝ×ℝ)×ℝ=>p.2)) |>.pow n |>.mul
      <| hv.comp (by fun_prop) |>.mul <| hw.comp <| by fun_prop

lemma inverseLogFamily_eq (p : ℝ×ℝ) (x : ℝ) :
    inverseLogFamily reverse n V W p x=realInterpolatedLog (baseProfile reverse n V W p.2) p x := by
  unfold inverseLogFamily realInterpolatedLog baseProfile
  rw [logTest_apply,Real.log_exp]
  cases reverse <;> simp [orientedProfile,ratioProfile,map_mul]

lemma inverseLogFamily_support (a b : ℝ)
    (ha : 0<a) (hs : Function.support W⊆Icc a b) (p : ℝ×ℝ) :
    Function.support (inverseLogFamily reverse n V W p)⊆Icc (-(|Real.log a|+|Real.log b|)) (|Real.log a|+|Real.log b|) := by
  rw [funext <| inverseLogFamily_eq reverse n V W p]
  exact realInterpolatedLog_support _ a b ha (baseProfile_support reverse n V W p.2 |>.trans hs) p

end
open scoped SchwartzMap Topology
open JointLogSeparation

section
variable (reverse : Bool) (n : ℕ) (V W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hV : ContDiff ℝ ∞ V)
  (hW : ContDiff ℝ ∞ W) (hs : Function.support W⊆Icc a b)

section
variable (p : ℝ×ℝ)

def inverseLogSchwartz : 𝒮ℂ :=
  realInterpolatedLogSchwartz (baseProfile reverse n V W p.2) a b ha
    (baseProfile_support reverse n V W p.2 |>.trans hs)
    (baseProfile_smooth reverse n V W p.2 a b ha hV hW hs) p

lemma inverseLogSchwartz_apply (x : ℝ) :
    inverseLogSchwartz reverse n V W a b ha hV hW hs p x=inverseLogFamily reverse n V W p x := by
  rw [inverseLogSchwartz,realInterpolatedLogSchwartz_apply,inverseLogFamily_eq]

end

def inverseSchwartz (R σ t : ℝ) : 𝒮ℂ :=
  interpolatedProfile (baseProfile reverse n V W R) a b ha
    (baseProfile_support reverse n V W R |>.trans hs)
    (baseProfile_smooth reverse n V W R a b ha hV hW hs) σ t

lemma inverseSchwartz_apply (R σ t x : ℝ) :
    inverseSchwartz reverse n V W a b ha hV hW hs R σ t x=
      twistProfile (baseProfile reverse n V W R) σ t x :=
  interpolatedProfile_apply _ _ _ _ _ _ _ _ _

theorem inverseSchwartz_operator_uniform (Rmax : ℝ)
    (op : 𝒮ℂ→L[ℝ]𝒮ℂ) (S : Finset (ℕ×ℕ)) :
    ∃J : ℕ,∃C : ℝ,0<C ∧ ∀R∈Icc (0:ℝ) Rmax,∀σ∈Icc (0:ℝ) 1,∀t : ℝ,
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (op <| inverseSchwartz reverse n V W a b ha hV hW hs R σ t)≤C*(1+‖t‖)^J := by
  obtain ⟨T,A,hA,hcontrol⟩ := EisensteinSchwartzPoisson.schwartzCLM_finite_seminorm_control
    (op.comp <| CompletedHeight.fixedLogReturnCLM a b ha) S
  obtain ⟨J,B,hB,hbound⟩ := compact_family_frequencyTwist
    (inverseLogFamily reverse n V W) (inverseLogFamily_smooth reverse n V W hV hW)
    (|Real.log a|+|Real.log b|) (by positivity) (inverseLogFamily_support reverse n V W a b ha hs)
    (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) Rmax) (isCompact_Icc.prod isCompact_Icc)
    (inverseLogSchwartz reverse n V W a b ha hV hW hs)
    (inverseLogSchwartz_apply reverse n V W a b ha hV hW hs) T
  refine ⟨J,A*B,mul_pos hA hB,?_⟩
  intro R hR σ hσ t
  have hheight : ‖t/(2*Real.pi)‖≤‖t‖ := by
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact div_le_self (norm_nonneg _) <| by linarith [Real.pi_gt_three]
  have hh := hcontrol <| frequencyTwist (inverseLogSchwartz reverse n V W a b ha hV hW hs (σ,R)) <| t/(2*Real.pi)
  change S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (op <| inverseSchwartz reverse n V W a b ha hV hW hs R σ t)≤_ at hh
  apply hh.trans
  have hb : T.sup (schwartzSeminormFamily ℝ ℝ ℂ)
      (frequencyTwist (inverseLogSchwartz reverse n V W a b ha hV hW hs (σ,R)) <| t/(2*Real.pi))≤B*(1+‖t‖)^J :=
    hbound (σ,R) ⟨hσ,hR⟩ (t/(2*Real.pi)) |>.trans
      <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) J) hB.le
  exact mul_le_mul_of_nonneg_left hb hA.le |>.trans_eq <| by ring

end
open HeckeDetectorProfiles

def sourceOperator (scaled : Bool) : 𝒮ℂ→L[ℝ]𝒮ℂ :=
  if scaled then scaleCLM else ContinuousLinearMap.id ℝ _

section
variable (reverse : Bool) (n : ℕ)

def inverseDetectorSchwartz (R σ t : ℝ) : 𝒮ℂ :=
  inverseSchwartz reverse n cutoff positiveAnnular (1/4) (9/4) (by norm_num)
    (cutoff.smooth ⊤) positiveAnnular_smooth positiveAnnular_support R σ t

lemma inverseDetectorSchwartz_apply (R σ t x : ℝ) :
    inverseDetectorSchwartz reverse n R σ t x=
      twistProfile (baseProfile reverse n cutoff positiveAnnular R) σ t x :=
  inverseSchwartz_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _

end

section
variable (scaled reverse : Bool) (n : ℕ)

def inverseDetectorTest (R σ t : ℝ) : 𝒮ℂ :=
  sourceOperator scaled <| inverseDetectorSchwartz reverse n R σ t

lemma inverseDetectorTest_apply (R σ t x : ℝ) :
    inverseDetectorTest scaled reverse n R σ t x=
      if scaled then scaleProfile (twistProfile (baseProfile reverse n cutoff positiveAnnular R) σ t) x
      else twistProfile (baseProfile reverse n cutoff positiveAnnular R) σ t x := by
  cases scaled
  · apply inverseDetectorSchwartz_apply
  · change scaleCLM (inverseDetectorSchwartz reverse n R σ t) x=_
    rw [scaleCLM_apply,funext <| inverseDetectorSchwartz_apply reverse n R σ t]
    rfl

end

theorem inverseDetectorTest_uniform (S : Finset (ℕ×ℕ)) :
    ∃J : ℕ,∃C : ℝ,0<C ∧ ∀scaled reverse : Bool,∀n : ℕ,n≤2→
      ∀R∈Icc (0:ℝ) 4,∀σ∈Icc (0:ℝ) 1,∀t : ℝ,
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (inverseDetectorTest scaled reverse n R σ t)≤C*(1+‖t‖)^J := by
  choose degree C hC hb using fun q : Bool×Bool×Fin 3=>inverseSchwartz_operator_uniform
    q.2.1 q.2.2.val cutoff positiveAnnular (1/4) (9/4) (by norm_num)
    (cutoff.smooth ⊤) positiveAnnular_smooth positiveAnnular_support 4 (sourceOperator q.1) S
  let J := (Finset.univ : Finset (Bool×Bool×Fin 3)).sup degree
  have hsum : 0≤∑q : Bool×Bool×Fin 3,C q := Finset.sum_nonneg fun q _=>hC q |>.le
  refine ⟨J,1+∑q : Bool×Bool×Fin 3,C q,by linarith,?_⟩
  intro scaled reverse n hn R hR σ hσ t
  let q : Bool×Bool×Fin 3 := (scaled,reverse,⟨n,by omega⟩)
  have hCq : C q≤1+∑q : Bool×Bool×Fin 3,C q := by
    have hh := Finset.single_le_sum (fun q (_ : q∈(Finset.univ : Finset (Bool×Bool×Fin 3)))=>hC q |>.le) <| Finset.mem_univ q
    linarith
  have he := hb q R hR σ hσ t
  change S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (inverseDetectorTest scaled reverse n R σ t)≤_ at he
  exact he.trans <| mul_le_mul hCq (pow_le_pow_right₀ (by linarith [norm_nonneg t]) <| Finset.le_sup <| Finset.mem_univ q)
    (by positivity) <| by linarith

end OAI.SevenEighths.DetectorDictionaryInverseUniform
