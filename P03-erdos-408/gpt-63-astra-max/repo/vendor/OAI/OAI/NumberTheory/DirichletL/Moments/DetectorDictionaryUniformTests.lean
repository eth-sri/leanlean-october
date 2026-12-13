module

public import OAI.NumberTheory.DirichletL.Moments.DetectorDictionary
public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationRowwise

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentDetectorDictionary
open scoped Classical ContDiff ComplexConjugate
open HeckeInverseAmplification HeckeDetectorCoefficientTransfer HeckeDetectorRowwisePolynomial
open HeckeDetectorDyadicProfiles

lemma logTest_eq_iterate (W : ℝ→ℂ) (n : ℕ) : logTest W n=(logProfile^[n]) W := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [logTest,Function.iterate_succ_apply',ih]

section
variable (reverse : Bool) (n : ℕ) (σ t : ℝ)

theorem detector_profile_support :
    Function.support (twistProfile (orientedProfile reverse <| (logProfile^[n]) positiveAnnular) σ t)
      ⊆Set.Icc (1/4) (9/4) := by
  apply oriented_twist_support reverse _ σ t |>.trans
  rw [←logTest_eq_iterate]
  exact logTest_support positiveAnnular n |>.trans positiveAnnular_support

theorem detector_profile_smooth :
    ContDiff ℝ ∞ <| twistProfile (orientedProfile reverse <| (logProfile^[n]) positiveAnnular) σ t := by
  apply twistProfile_smooth _ σ t (1/4) (9/4) <| by norm_num
  · cases reverse <;> simp only [orientedProfile,ite_true]
    · rw [←logTest_eq_iterate]
      exact logTest_support positiveAnnular n |>.trans positiveAnnular_support
    · rw [conjugate_profile_support,←logTest_eq_iterate]
      exact logTest_support positiveAnnular n |>.trans positiveAnnular_support
  · have hw := logTest_smooth positiveAnnular n (1/4) (9/4) (by norm_num)
      positiveAnnular_support positiveAnnular_smooth
    rw [logTest_eq_iterate] at hw
    cases reverse
    · exact hw
    · exact conjugate_profile_smooth _ hw

end
open scoped SchwartzMap Topology
open Set

section
variable (F : ℝ×ℝ→ℝ→ℂ) (hF : ContDiff ℝ ∞ <| Function.uncurry F) (L : ℝ) (hL : 0≤L)
  (hs : ∀p,Function.support (F p)⊆Icc (-L) L) (J : Set (ℝ×ℝ)) (hJ : IsCompact J)
  (G : ℝ×ℝ→𝒮ℂ) (hG : ∀p x,G p x=F p x)
include hF hL hs hJ hG

theorem compact_family_seminorm (k n : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p∈J,SchwartzMap.seminorm ℝ k n (G p)≤C := by
  obtain ⟨M,hM⟩ := (hJ.prod isCompact_Icc).bddAbove_image (section_iteratedDeriv_smooth F hF n).continuous.norm.continuousOn
  refine ⟨1+L^k*(|M|+1),by positivity,?_⟩
  intro p hp
  apply SchwartzMap.seminorm_le_bound' ℝ k n _ <| by positivity
  intro x
  rw [funext <| hG p]
  by_cases hx : x∈Icc (-L) L
  · have hnorm : ‖iteratedDeriv n (F p) x‖≤|M|+1 := by
      exact (hM (Set.mem_image_of_mem _ <| show (p,x)∈J×ˢIcc (-L) L from ⟨hp,hx⟩)).trans <| by linarith [le_abs_self M]
    have hxp : ‖x‖^k≤L^k := by
      apply pow_le_pow_left₀ <| norm_nonneg _
      simpa only [Real.norm_eq_abs,abs_le,Set.mem_Icc] using hx
    exact (mul_le_mul hxp hnorm (norm_nonneg _) (pow_nonneg hL k)).trans <| by linarith
  · have hout : iteratedDeriv n (F p) x=0 := by
      by_contra hn
      have hh := (CubicReflectionKernel.tsupport_iteratedDeriv_subset (F p) n) <| (subset_tsupport <| iteratedDeriv n <| F p) hn
      exact hx <| (closure_minimal (hs p) isClosed_Icc) hh
    rw [hout,norm_zero,mul_zero]
    positivity

variable (S : Finset (ℕ×ℕ))

theorem compact_family_finite_seminorm :
    ∃C : ℝ,0<C ∧ ∀p∈J,S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (G p)≤C := by
  choose C hC hb using fun z : ℕ×ℕ=>compact_family_seminorm F hF L hL hs J hJ G hG z.1 z.2
  have hsum : 0≤∑z∈S,C z := Finset.sum_nonneg fun z _=>hC z |>.le
  refine ⟨1+∑z∈S,C z,by linarith,?_⟩
  intro p hp
  apply Seminorm.finset_sup_apply_le <| by linarith
  intro z hz
  apply hb z p hp |>.trans
  have hh := Finset.single_le_sum (fun z (_ : z∈S)=>hC z |>.le) hz
  linarith

theorem compact_family_frequencyTwist :
    ∃n : ℕ,∃C : ℝ,0<C ∧ ∀p∈J,∀t : ℝ,
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (JointLogSeparation.frequencyTwist (G p) t)≤C*(1+‖t‖)^n := by
  let S' := S.biUnion fun z=> Finset.range (z.2+1) |>.image fun i=>(z.1,i)
  obtain ⟨B,hB,hbound⟩ := compact_family_finite_seminorm F hF L hL hs J hJ G hG S'
  let c : ℕ×ℕ→ℝ := fun z=>(2:ℝ)^z.2*(1+2*Real.pi)^z.2*((z.2+1)*B)
  have hc (z : ℕ×ℕ) : 0≤c z := by dsimp [c];positivity
  have hsum : 0≤∑z∈S,c z := Finset.sum_nonneg fun z _=>hc z
  refine ⟨S.sup Prod.snd,1+∑z∈S,c z,by linarith,?_⟩
  intro p hp t
  apply Seminorm.finset_sup_apply_le <| by positivity
  intro z hz
  have hd : JointLogSeparation.derivativeSeminormSum (G p) z.1 z.2≤(z.2+1)*B := by
    unfold JointLogSeparation.derivativeSeminormSum
    calc
      _≤∑i∈Finset.range <| z.2+1,B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : (z.1,i)∈S' := Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
        exact Seminorm.le_finset_sup_apply hi' |>.trans <| hbound p hp
      _=_ := by simp
  have hzC : c z≤1+∑z∈S,c z := by
    have hh := Finset.single_le_sum (fun z (_ : z∈S)=>hc z) hz
    linarith
  have hb : SchwartzMap.seminorm ℝ z.1 z.2 (JointLogSeparation.frequencyTwist (G p) t)≤c z*(1+‖t‖)^z.2 := by
    apply JointLogSeparation.frequencyTwist_seminorm_polynomial (G p) t z.1 z.2 |>.trans
    dsimp only [c]
    gcongr
  exact hb.trans <| mul_le_mul hzC
    (pow_le_pow_right₀ (by linarith [norm_nonneg t]) <| Finset.le_sup hz) (by positivity) <| by linarith

end

section
variable (W : ℝ→ℂ)

def realInterpolatedLog (p : ℝ×ℝ) (x : ℝ) : ℂ :=
  Real.exp (-p.1*x) • W (Real.exp x)

lemma realInterpolatedLog_smooth (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ <| Function.uncurry <| realInterpolatedLog W := by
  unfold realInterpolatedLog Function.uncurry
  fun_prop

variable (a b : ℝ) (ha : 0<a) (hs : Function.support W⊆Icc a b)
include ha hs

lemma realInterpolatedLog_support (p : ℝ×ℝ) :
    Function.support (realInterpolatedLog W p)⊆Icc (-(|Real.log a|+|Real.log b|)) (|Real.log a|+|Real.log b|) := by
  intro x hx
  have hw : W (Real.exp x)≠0 := fun hw => hx <| by simp [realInterpolatedLog,hw]
  have hlo : Real.log a≤x := by simpa only [Real.log_exp] using Real.log_le_log ha (hs hw).1
  have hhi : x≤Real.log b := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos x) (hs hw).2
  grind

variable (hW : ContDiff ℝ ∞ W)

section
variable (p : ℝ×ℝ)

def realInterpolatedLogSchwartz : 𝒮ℂ :=
  CubicReflectionKernel.logSchwartz (twistProfile W p.1 0) a b ha
    (twistProfile_support _ _ _ |>.trans hs) <| twistProfile_smooth W p.1 0 a b ha hs hW

lemma realInterpolatedLogSchwartz_apply (x : ℝ) :
    realInterpolatedLogSchwartz W a b ha hs hW p x=realInterpolatedLog W p x := by
  rw [realInterpolatedLogSchwartz,CubicReflectionKernel.logSchwartz_apply]
  unfold twistProfile realInterpolatedLog
  rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne',
    ←Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp]
  simp only [HeckeDyadic.shift,Complex.ofReal_zero,zero_mul,sub_zero]
  change W (Real.exp x)*Complex.exp ((x:ℂ)*-(p.1:ℂ))=
    ((Real.exp <| -p.1*x:ℝ):ℂ)*W (Real.exp x)
  rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  ring

end

def interpolatedProfile (σ t : ℝ) : 𝒮ℂ :=
  CenteredMomentLattice.normPowerProfile (twistProfile W σ 0) a b ha
    (twistProfile_support _ _ _ |>.trans hs) (twistProfile_smooth W σ 0 a b ha hs hW) t

lemma interpolatedProfile_apply (σ t x : ℝ) :
    interpolatedProfile W a b ha hs hW σ t x=twistProfile W σ t x := by
  rw [interpolatedProfile,CenteredMomentLattice.normPowerProfile_apply]
  unfold twistProfile
  by_cases hw : W x=0
  · simp [hw]
  · calc
      _=W x*((x:ℂ)^(Complex.I*t)*(x:ℂ)^(-HeckeDyadic.shift σ 0)) := by ring
      _=W x*(x:ℂ)^(Complex.I*t-HeckeDyadic.shift σ 0) := by
        rw [←Complex.cpow_add _ _ <| Complex.ofReal_ne_zero.mpr (ha.trans_le (hs hw).1).ne'];rfl
    congr 2;unfold HeckeDyadic.shift;simp only [Complex.ofReal_zero,zero_mul,sub_zero];ring

end
open JointLogSeparation

section
variable (W : ℝ→ℂ)

theorem interpolatedProfile_uniform (a b : ℝ) (ha : 0<a)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (S : Finset (ℕ×ℕ)) :
    ∃n : ℕ,∃C : ℝ,0<C ∧ ∀σ∈Icc (0:ℝ) 1,∀t : ℝ,
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (interpolatedProfile W a b ha hs hW σ t)≤C*(1+‖t‖)^n := by
  obtain ⟨T,A,hA,hcontrol⟩ := EisensteinSchwartzPoisson.schwartzCLM_finite_seminorm_control
    (CompletedHeight.fixedLogReturnCLM a b ha) S
  obtain ⟨n,B,hB,hbound⟩ := compact_family_frequencyTwist
    (realInterpolatedLog W) (realInterpolatedLog_smooth W hW)
    (|Real.log a|+|Real.log b|) (by positivity) (realInterpolatedLog_support W a b ha hs)
    (Icc (0:ℝ) 1 ×ˢ ({0}:Set ℝ)) (isCompact_Icc.prod isCompact_singleton)
    (realInterpolatedLogSchwartz W a b ha hs hW) (realInterpolatedLogSchwartz_apply W a b ha hs hW) T
  refine ⟨n,A*B,mul_pos hA hB,?_⟩
  intro σ hσ t
  have hheight : ‖t/(2*Real.pi)‖≤‖t‖ := by
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact div_le_self (norm_nonneg _) <| by linarith [Real.pi_gt_three]
  have hh := hcontrol <| frequencyTwist (realInterpolatedLogSchwartz W a b ha hs hW (σ,0)) <| t/(2*Real.pi)
  apply hh.trans
  have hb : T.sup (schwartzSeminormFamily ℝ ℝ ℂ)
      (frequencyTwist (realInterpolatedLogSchwartz W a b ha hs hW (σ,0)) <| t/(2*Real.pi))≤B*(1+‖t‖)^n :=
    hbound (σ,0) ⟨hσ,rfl⟩ (t/(2*Real.pi)) |>.trans
    <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hB.le
  exact mul_le_mul_of_nonneg_left hb hA.le |>.trans_eq <| by ring

lemma twistProfile_zero : twistProfile W 0 0=W := by
  funext x
  simp [twistProfile,HeckeDyadic.shift]

end

section
variable (reverse : Bool) (n : ℕ)

lemma oriented_detector_log_support :
    Function.support (orientedProfile reverse <| (logProfile^[n]) positiveAnnular)⊆Icc (1/4) (9/4) := by
  simpa only [twistProfile_zero] using detector_profile_support reverse n 0 0

lemma oriented_detector_log_smooth :
    ContDiff ℝ ∞ <| orientedProfile reverse <| (logProfile^[n]) positiveAnnular := by
  simpa only [twistProfile_zero] using detector_profile_smooth reverse n 0 0

def detectorSchwartz (σ t : ℝ) : 𝒮ℂ :=
  interpolatedProfile (orientedProfile reverse <| (logProfile^[n]) positiveAnnular) (1/4) (9/4)
    (by norm_num) (oriented_detector_log_support reverse n) (oriented_detector_log_smooth reverse n) σ
      <| orientedFrequency reverse t

lemma detectorSchwartz_apply (σ t x : ℝ) :
    detectorSchwartz reverse n σ t x=
      twistProfile (orientedProfile reverse <| (logProfile^[n]) positiveAnnular) σ (orientedFrequency reverse t) x :=
  interpolatedProfile_apply _ _ _ _ _ _ _ _ _

end

theorem detectorSchwartz_uniform (S : Finset (ℕ×ℕ)) :
    ∃J : ℕ,∃C : ℝ,0<C ∧ ∀reverse : Bool,∀n : ℕ,n≤2→∀σ∈Icc (0:ℝ) 1,∀t : ℝ,
      S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (detectorSchwartz reverse n σ t)≤C*(1+‖t‖)^J := by
  choose degree C hC hb using fun q : Bool×Fin 3=>interpolatedProfile_uniform
    (orientedProfile q.1 <| (logProfile^[q.2.val]) positiveAnnular) (1/4) (9/4)
    (by norm_num) (oriented_detector_log_support q.1 q.2.val) (oriented_detector_log_smooth q.1 q.2.val) S
  let J := (Finset.univ : Finset (Bool×Fin 3)).sup degree
  have hsum : 0≤∑q : Bool×Fin 3,C q := Finset.sum_nonneg fun q _=>hC q |>.le
  refine ⟨J,1+∑q : Bool×Fin 3,C q,by linarith,?_⟩
  intro reverse n hn σ hσ t
  let q : Bool×Fin 3 := (reverse,⟨n,by omega⟩)
  have hCq : C q≤1+∑q : Bool×Fin 3,C q := by
    have hh := Finset.single_le_sum (fun q (_ : q∈(Finset.univ : Finset (Bool×Fin 3)))=>hC q |>.le) <| Finset.mem_univ q
    linarith
  have he := hb q σ hσ <| orientedFrequency reverse t
  rw [show ‖orientedFrequency reverse t‖=‖t‖ by cases reverse <;> simp [orientedFrequency]] at he
  change S.sup (schwartzSeminormFamily ℝ ℝ ℂ) (detectorSchwartz reverse n σ t)≤_ at he
  exact he.trans <| mul_le_mul hCq (pow_le_pow_right₀ (by linarith [norm_nonneg t]) <| Finset.le_sup <| Finset.mem_univ q)
    (by positivity) <| by linarith

end OAI.SevenEighths.CenteredMomentDetectorDictionary
