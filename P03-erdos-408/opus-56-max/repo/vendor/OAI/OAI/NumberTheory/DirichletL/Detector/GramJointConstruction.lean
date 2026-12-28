module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.Detector.GramLatticeDecay
public import OAI.NumberTheory.DirichletL.Detector.GramAnnularLattice

@[expose] public noncomputable section

namespace OAI

open Filter Set

open scoped SchwartzMap ContDiff

namespace ProbeGramJointConstruction

open ProbeGramLatticeDecay EisensteinSchwartzPoisson

section
variable (z : Joint)

def q1  := ‖z.fst‖^2

def q2  := ‖z.snd‖^2

end

lemma q1_smooth : ContDiff ℝ ∞ q1 :=
  (WithLp.fstL 2 ℝ ℂ ℂ).contDiff.norm_sq ℂ

lemma q2_smooth : ContDiff ℝ ∞ q2 :=
  (WithLp.sndL 2 ℝ ℂ ℂ).contDiff.norm_sq ℂ

section
variable (a b : ℝ) (ha : 0<a) (z : Joint)

def log1  :=
  CompletedHeight.patchedLog a b ha (q1 z)

def log2  :=
  CompletedHeight.patchedLog a b ha (q2 z)

def phase  :=
  log1 a b ha z - log2 a b ha z

def rootScale  :=
  Real.exp (-(log1 a b ha z + log2 a b ha z)/2)

end

def amplitude (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (z)  :=
  W (q1 z)*star (W (q2 z))*Complex.exp (- (log1 a b ha z+log2 a b ha z))

section
variable (a b : ℝ) (ha : 0<a)

lemma patchedLog_smooth :
    ContDiff ℝ ∞ (CompletedHeight.patchedLog a b ha) :=
  contDiff_id.add (CompletedHeight.logCorrection_smooth a b ha)

lemma log1_smooth : ContDiff ℝ ∞ (log1 a b ha) :=
  (patchedLog_smooth a b ha).comp q1_smooth

lemma log2_smooth : ContDiff ℝ ∞ (log2 a b ha) :=
  (patchedLog_smooth a b ha).comp q2_smooth

lemma phase_smooth : ContDiff ℝ ∞ (phase a b ha) :=
  (log1_smooth a b ha).sub (log2_smooth a b ha)

lemma rootScale_smooth : ContDiff ℝ ∞ (rootScale a b ha) :=
  (((log1_smooth a b ha).add (log2_smooth a b ha)).neg.div_const 2).exp

end

section
variable (W : ℝ→ℂ)

lemma amplitude_smooth (hW : ContDiff ℝ ∞ W) (a b) (ha : 0<a) :
    ContDiff ℝ ∞ (amplitude W a b ha) := by
  unfold amplitude
  simpa  using
    ((hW.comp q1_smooth).mul (Complex.conjCLE.contDiff.comp (hW.comp q2_smooth))).mul
      ((Complex.ofRealCLM.contDiff.comp ((log1_smooth a b ha).add (log2_smooth a b ha))).neg.cexp)

section
variable (U : 𝓢(ℝ,ℂ))

def rawProfile (v T : ℝ) (z)  :=
  W (q1 z)* q1 z ^(-1+ v *Complex.I) *
    star (W (q2 z)* q2 z ^(-1+ v *Complex.I))*
    paperRadialFourier U (T/(q1 z*q2 z))

def patchedProfile (a b : ℝ) (ha : 0<a)
    (v T) (z)  :=
  amplitude W a b ha z * FourierBridge.logPhase (v/(2*Real.pi)) (phase a b ha z) *
    paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z)

end

lemma patchedProfile_smooth (hW : ContDiff ℝ ∞ W) (U)
    (a b) (ha : 0<a) (v T) :
    ContDiff ℝ ∞ (patchedProfile W U a b ha v T) := ((amplitude_smooth W hW a b ha).mul (by
      unfold FourierBridge.logPhase
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (phase_smooth a b ha))).mul contDiff_const).cexp)).mul (((paperFourierRayCLM U).smooth (⊤)).comp (contDiff_const.mul (rootScale_smooth a b ha)))

section
variable (U : 𝓢(ℝ,ℂ))

section
variable (v T : ℝ) (z : Joint)

lemma rawProfile_zero_left
    (hz : W (q1 z)=0) : rawProfile W U v T z=0 := by simp [rawProfile,hz]

lemma rawProfile_zero_right
    (hz : W (q2 z)=0) : rawProfile W U v T z=0 := by simp [rawProfile,hz]

end

section
variable (a b : ℝ) (ha : 0<a) (v T : ℝ) (z : Joint)

lemma patchedProfile_zero_left (hz : W (q1 z)=0) : patchedProfile W U a b ha v T z=0 := by
  simp [patchedProfile,amplitude,hz]

lemma patchedProfile_zero_right (hz : W (q2 z)=0) : patchedProfile W U a b ha v T z=0 := by
  simp [patchedProfile,amplitude,hz]

end

end

end

section
variable (b : ℝ)

def sourceCompact : Set Joint := Metric.closedBall 0 (1+2*b)

lemma sourceCompact_isCompact : IsCompact (sourceCompact b) :=
  isCompact_closedBall _ _

end

lemma support_amplitude (W) (a b) (ha : 0<a)
    (hs : Function.support W⊆Icc a b) :
    Function.support (amplitude W a b ha)⊆{z | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b} := by
  intro z hz
  have h1 : W (q1 z)≠0 := fun h => hz (by simp [amplitude,h])
  have h2 : W (q2 z)≠0 := fun h => hz (by simp [amplitude,h])
  exact ⟨(hs h1).1,(hs h1).2,(hs h2).1,(hs h2).2⟩

lemma annulus_subset_sourceCompact (a b) (ha : 0<a) (hab : a<b) :
    {z : Joint | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b}⊆sourceCompact b := by
  intro z hz
  change dist z 0≤1+2*b
  rw [dist_zero_right]
  nlinarith [hz.2.1, hz.2.2.2, show ‖z‖^2 = q1 z + q2 z from WithLp.prod_norm_sq_eq_of_L2 z]

lemma norm_power_pair (v x y : ℝ) (hx : 0<x) (hy : 0<y) :
    x ^(-1+ v *Complex.I)*star ((y:ℂ)^(-1+ v *Complex.I)) =
      Complex.exp (- (Real.log x+Real.log y))*
        FourierBridge.logPhase (v/(2*Real.pi)) (Real.log x-Real.log y) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ←Complex.ofReal_log hx.le,←Complex.ofReal_log hy.le]
  simp only [Complex.star_def,←Complex.exp_conj,map_mul,map_add,map_neg,map_one,
    Complex.conj_ofReal,Complex.conj_I]
  unfold FourierBridge.logPhase
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have hpi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

lemma sqrt_reciprocal_product (T x y) (hT : 0≤T) (hx : 0<x) (hy : 0<y) :
    Real.sqrt (T/(x*y))=Real.sqrt T*Real.exp (-(Real.log x+Real.log y)/2) := by
  have he : Real.exp (-(Real.log x+Real.log y)/2)^2=(x*y)⁻¹ := by
    rw [←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(-(Real.log x+Real.log y)/2)=-(Real.log x+Real.log y) by ring,
      Real.exp_neg,Real.exp_add,Real.exp_log hx,Real.exp_log hy]
  have hr : (Real.sqrt T*Real.exp (-(Real.log x+Real.log y)/2))^2=T/(x*y) := by
    grind
  nlinarith [Real.sqrt_nonneg (T/(x*y)), mul_nonneg (Real.sqrt_nonneg T) (Real.exp_pos (-(Real.log x+Real.log y)/2)).le, Real.sq_sqrt (div_nonneg hT (mul_pos hx hy).le)]

variable (W : ℝ→ℂ)

theorem rawProfile_eq_patchedProfile (U)
    (a b) (ha : 0<a) (hs : Function.support W⊆Icc a b)
    (v T) (hT : 0≤T) (z) :
    rawProfile W U v T z=patchedProfile W U a b ha v T z := by
  by_cases h1 : W (q1 z)=0
  · grind [rawProfile_zero_left, patchedProfile_zero_left]
  by_cases h2 : W (q2 z)=0
  · grind [rawProfile_zero_right, patchedProfile_zero_right]
  have hx := ha.trans_le (hs h1).1
  have hy := ha.trans_le (hs h2).1
  have hl1 : log1 a b ha z=Real.log (q1 z) := CompletedHeight.patchedLog_eq_log a b ha _ (hs h1)
  have hl2 : log2 a b ha z=Real.log (q2 z) := CompletedHeight.patchedLog_eq_log a b ha _ (hs h2)
  have hker : paperRadialFourier U (T/(q1 z*q2 z)) =
      paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) := by
    rw [paperRadialFourier_eq_ray]
    change paperFourierRayCLM U (Real.sqrt (T/(q1 z*q2 z))) = _
    rw [sqrt_reciprocal_product T _ _ hT hx hy]
    simp only [rootScale,hl1,hl2]
  unfold rawProfile patchedProfile amplitude phase
  rw [hker,hl1,hl2]
  simp only [star_mul]
  grind [norm_power_pair]

def amplitudeSchwartz (a b) (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)  :=
  (HasCompactSupport.of_support_subset_isCompact (sourceCompact_isCompact b)
      ((support_amplitude W a b ha hs).trans (annulus_subset_sourceCompact a b ha hab))).toSchwartzMap (amplitude_smooth W hW a b ha)

variable (U : 𝓢(ℝ,ℂ)) (a b : ℝ)

lemma support_rawProfile (hs : Function.support W⊆Icc a b) (v T) :
    Function.support (rawProfile W U v T)⊆{z | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b} := by
  intro z hz
  have h1 := fun h => hz (rawProfile_zero_left W U v T z h)
  have h2 := fun h => hz (rawProfile_zero_right W U v T z h)
  exact ⟨(hs h1).1,(hs h1).2,(hs h2).1,(hs h2).2⟩

def jointProfile (ha : 0<a) (hab : a<b)
    (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v T : ℝ) (hT : 0≤T) : 𝓢(Joint,ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact (sourceCompact_isCompact b)
      ((support_rawProfile W U a b hs v T).trans (annulus_subset_sourceCompact a b ha hab))).toSchwartzMap
    (by
        have he : rawProfile W U v T=patchedProfile W U a b ha v T :=
          funext (rawProfile_eq_patchedProfile W U a b ha hs v T hT)
        grind [patchedProfile_smooth])

variable (ha : 0<a) (hab : a<b) (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W) (v T : ℝ) (hT : 0≤T)

@[simp] theorem jointProfile_apply (z : Joint) :
    jointProfile W U a b ha hab hs hW v T hT z=rawProfile W U v T z := rfl

theorem jointProfile_annularSupport :
    ProbeGramAnnularLattice.AnnularSupport a b (jointProfile W U a b ha hab hs hW v T hT) :=
  support_rawProfile W U a b hs v T
