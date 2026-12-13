module

public import OAI.NumberTheory.DirichletL.Detector.GramAnnularLattice

@[expose] public noncomputable section

namespace OAI.ProbeGramJointConstruction
open Set
open scoped Classical SchwartzMap ContDiff Topology
open ProbeGramLatticeDecay EisensteinSchwartzPoisson

def q1 (z : Joint) : ℝ := ‖z.fst‖^2
def q2 (z : Joint) : ℝ := ‖z.snd‖^2

lemma q1_smooth : ContDiff ℝ ∞ q1 :=
  WithLp.fstL 2 ℝ ℂ ℂ |>.contDiff.norm_sq ℂ

lemma q2_smooth : ContDiff ℝ ∞ q2 :=
  WithLp.sndL 2 ℝ ℂ ℂ |>.contDiff.norm_sq ℂ

lemma norm_sq_eq (z : Joint) : ‖z‖^2 = q1 z + q2 z :=
  WithLp.prod_norm_sq_eq_of_L2 z

section
variable (a b : ℝ) (ha : 0<a) (z : Joint)

def log1 : ℝ :=
  CompletedHeight.patchedLog a b ha <| q1 z

def log2 : ℝ :=
  CompletedHeight.patchedLog a b ha <| q2 z

def phase : ℝ :=
  log1 a b ha z - log2 a b ha z

def rootScale : ℝ :=
  Real.exp <| -(log1 a b ha z + log2 a b ha z)/2

end

def amplitude (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (z : Joint) : ℂ :=
  W (q1 z)*star (W <| q2 z)*Complex.exp (-((log1 a b ha z+log2 a b ha z):ℂ))

section
variable (a b : ℝ) (ha : 0<a)

lemma patchedLog_smooth :
    ContDiff ℝ ∞ <| CompletedHeight.patchedLog a b ha :=
  contDiff_id.add <| CompletedHeight.logCorrection_smooth a b ha

lemma log1_smooth : ContDiff ℝ ∞ <| log1 a b ha :=
  patchedLog_smooth a b ha |>.comp q1_smooth

lemma log2_smooth : ContDiff ℝ ∞ <| log2 a b ha :=
  patchedLog_smooth a b ha |>.comp q2_smooth

lemma phase_smooth : ContDiff ℝ ∞ <| phase a b ha :=
  log1_smooth a b ha |>.sub <| log2_smooth a b ha

lemma rootScale_smooth : ContDiff ℝ ∞ <| rootScale a b ha :=
  log1_smooth a b ha |>.add (log2_smooth a b ha) |>.neg.div_const 2 |>.exp

lemma rootScale_pos (z : Joint) : 0<rootScale a b ha z :=
  Real.exp_pos _

end

section
variable (W : ℝ→ℂ)

lemma amplitude_smooth (hW : ContDiff ℝ ∞ W) (a b : ℝ) (ha : 0<a) :
    ContDiff ℝ ∞ <| amplitude W a b ha := by
  unfold amplitude
  have h1 := hW.comp q1_smooth
  have h2 := hW.comp q2_smooth
  have hl := (log1_smooth a b ha).add <| log2_smooth a b ha
  simpa using (h1.mul (Complex.conjCLE.contDiff.comp h2)).mul
      ((Complex.ofRealCLM.contDiff.comp hl).neg.cexp)

section
variable (U : 𝒮ℂ) (a b : ℝ) (ha : 0<a) (v T : ℝ) (z : Joint)

def rawProfile : ℂ :=
  W (q1 z)*(q1 z:ℂ)^(-1+(v:ℂ)*Complex.I)*
    star (W (q2 z)*(q2 z:ℂ)^(-1+(v:ℂ)*Complex.I))*
    paperRadialFourier U (T/(q1 z*q2 z))

def patchedProfile : ℂ :=
  amplitude W a b ha z * FourierBridge.logPhase (v/(2*Real.pi)) (phase a b ha z) *
    paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z)

end

lemma patchedProfile_smooth (hW : ContDiff ℝ ∞ W) (U : 𝒮ℂ)
    (a b : ℝ) (ha : 0<a) (v T : ℝ) :
    ContDiff ℝ ∞ <| patchedProfile W U a b ha v T := by
  have h1 := amplitude_smooth W hW a b ha
  have h2 := phase_smooth a b ha
  have h3 := rootScale_smooth a b ha
  have h4 := paperFourierRayCLM U |>.smooth (⊤ : ℕ∞)
  exact h1.mul (by
    unfold FourierBridge.logPhase
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul h2) |>.mul contDiff_const |>.cexp) |>.mul <| h4.comp <| contDiff_const.mul h3

variable (U : 𝒮ℂ)

section
variable (v T : ℝ) (z : Joint)

lemma rawProfile_zero_left
    (hz : W (q1 z)=0) : rawProfile W U v T z=0 := by simp [rawProfile,hz]

lemma rawProfile_zero_right
    (hz : W (q2 z)=0) : rawProfile W U v T z=0 := by simp [rawProfile,hz]

end

variable (a b : ℝ) (ha : 0<a) (v T : ℝ) (z : Joint)

lemma patchedProfile_zero_left (hz : W (q1 z)=0) : patchedProfile W U a b ha v T z=0 := by
  simp [patchedProfile,amplitude,hz]

lemma patchedProfile_zero_right (hz : W (q2 z)=0) : patchedProfile W U a b ha v T z=0 := by
  simp [patchedProfile,amplitude,hz]

end

def sourceCompact (b : ℝ) : Set Joint := Metric.closedBall 0 <| 1+2*b

lemma sourceCompact_isCompact (b : ℝ) : IsCompact <| sourceCompact b :=
  isCompact_closedBall _ _

section
variable (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a)
include ha

lemma support_amplitude (hs : Function.support W⊆Icc a b) :
    Function.support (amplitude W a b ha)⊆{z | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b} := by
  intro z hz
  have h1 : W (q1 z)≠0 := fun h => hz <| by simp [amplitude,h]
  have h2 : W (q2 z)≠0 := fun h => hz <| by simp [amplitude,h]
  exact ⟨hs h1 |>.1,hs h1 |>.2,hs h2 |>.1,hs h2 |>.2⟩

lemma annulus_subset_sourceCompact (hab : a<b) :
    {z : Joint | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b}⊆sourceCompact b := by
  intro z hz
  change dist z 0≤1+2*b
  rw [dist_zero_right]
  have hn := norm_sq_eq z
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖-1),hz.2.1,hz.2.2.2]

end

section
variable (W : ℝ→ℂ) (a b : ℝ) (ha : 0<a) (hab : a<b) (hs : Function.support W⊆Icc a b)
include hab hs

lemma tsupport_amplitude_subset :
    tsupport (amplitude W a b ha)⊆sourceCompact b := closure_minimal (support_amplitude W a b ha hs |>.trans
    <| annulus_subset_sourceCompact a b ha hab) Metric.isClosed_closedBall

lemma amplitude_hasCompactSupport : HasCompactSupport <| amplitude W a b ha :=
  HasCompactSupport.of_support_subset_isCompact (sourceCompact_isCompact b)
    <| support_amplitude W a b ha hs |>.trans <| annulus_subset_sourceCompact a b ha hab

end

lemma norm_power_pair (v x y : ℝ) (hx : 0<x) (hy : 0<y) :
    (x:ℂ)^(-1+(v:ℂ)*Complex.I)*star ((y:ℂ)^(-1+(v:ℂ)*Complex.I)) =
      Complex.exp (-((Real.log x+Real.log y):ℂ))*
        FourierBridge.logPhase (v/(2*Real.pi)) (Real.log x-Real.log y) := by
  rw [Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hx.ne',
    Complex.cpow_def_of_ne_zero <| Complex.ofReal_ne_zero.mpr hy.ne', ←Complex.ofReal_log hx.le,←Complex.ofReal_log hy.le]
  simp only [Complex.star_def,←Complex.exp_conj,map_mul,map_add,map_neg,map_one,
    Complex.conj_ofReal,Complex.conj_I]
  unfold FourierBridge.logPhase
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  field_simp <;> ring

lemma sqrt_reciprocal_product (T x y : ℝ) (hT : 0≤T) (hx : 0<x) (hy : 0<y) :
    Real.sqrt (T/(x*y))=Real.sqrt T*Real.exp (-(Real.log x+Real.log y)/2) := by
  have he : Real.exp (-(Real.log x+Real.log y)/2)^2=(x*y)⁻¹ := by
    rw [←Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-(Real.log x+Real.log y)/2)=-(Real.log x+Real.log y) by ring,
      Real.exp_neg,Real.exp_add,Real.exp_log hx,Real.exp_log hy]
  have hl := Real.sq_sqrt <| div_nonneg hT (mul_pos hx hy).le
  have hr : (Real.sqrt T*Real.exp (-(Real.log x+Real.log y)/2))^2=T/(x*y) := by
    rw [mul_pow,Real.sq_sqrt hT,he,div_eq_mul_inv]
  nlinarith [Real.sqrt_nonneg (T/(x*y)),Real.sqrt_nonneg T,
    Real.exp_pos (-(Real.log x+Real.log y)/2),mul_nonneg (Real.sqrt_nonneg T)
      (Real.exp_pos <| -(Real.log x+Real.log y)/2).le]

variable (W : ℝ→ℂ)

section
variable (U : 𝒮ℂ) (a b : ℝ) (ha : 0<a) (hab : a<b) (hs : Function.support W⊆Icc a b)
include hs

theorem rawProfile_eq_patchedProfile (v T : ℝ) (hT : 0≤T) (z : Joint) :
    rawProfile W U v T z=patchedProfile W U a b ha v T z := by
  by_cases h1 : W (q1 z)=0
  · rw [rawProfile_zero_left W U v T z h1,patchedProfile_zero_left W U a b ha v T z h1]
  by_cases h2 : W (q2 z)=0
  · rw [rawProfile_zero_right W U v T z h2,patchedProfile_zero_right W U a b ha v T z h2]
  have hx := ha.trans_le (hs h1).1
  have hy := ha.trans_le (hs h2).1
  have hl1 : log1 a b ha z=Real.log (q1 z) := CompletedHeight.patchedLog_eq_log a b ha _ <| hs h1
  have hl2 : log2 a b ha z=Real.log (q2 z) := CompletedHeight.patchedLog_eq_log a b ha _ <| hs h2
  have hker : paperRadialFourier U (T/(q1 z*q2 z)) =
      paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) := by
    rw [paperRadialFourier_eq_ray]
    change paperFourierRayCLM U (Real.sqrt <| T/(q1 z*q2 z)) = _
    rw [sqrt_reciprocal_product T _ _ hT hx hy]
    simp only [rootScale,hl1,hl2]
  unfold rawProfile patchedProfile amplitude phase
  rw [hker,hl1,hl2]
  simp only [star_mul]
  calc
    _ = W (q1 z)*star (W <| q2 z)*
        ((q1 z:ℂ)^(-1+(v:ℂ)*Complex.I)*star ((q2 z:ℂ)^(-1+(v:ℂ)*Complex.I)))*
        paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) := by ring
    _ = _ := by rw [norm_power_pair v _ _ hx hy];ring

def amplitudeSchwartz (hW : ContDiff ℝ ∞ W) : 𝓢(Joint,ℂ) :=
  amplitude_hasCompactSupport W a b ha hab hs |>.toSchwartzMap <| amplitude_smooth W hW a b ha

end

variable (U : 𝒮ℂ) (a b : ℝ)

lemma rawProfile_smooth (ha : 0<a) (hs : Function.support W⊆Icc a b) (hW : ContDiff ℝ ∞ W)
    (v T : ℝ) (hT : 0≤T) : ContDiff ℝ ∞ <| rawProfile W U v T := by
  rw [funext <| rawProfile_eq_patchedProfile W U a b ha hs v T hT]
  apply patchedProfile_smooth <;> assumption

lemma support_rawProfile (hs : Function.support W⊆Icc a b) (v T : ℝ) :
    Function.support (rawProfile W U v T)⊆{z | a≤q1 z ∧ q1 z≤b ∧ a≤q2 z ∧ q2 z≤b} := by
  intro z hz
  have h1 := fun h => hz <| rawProfile_zero_left W U v T z h
  have h2 := fun h => hz <| rawProfile_zero_right W U v T z h
  exact ⟨hs h1 |>.1,hs h1 |>.2,hs h2 |>.1,hs h2 |>.2⟩

variable (ha : 0<a) (hab : a<b) (hs : Function.support W⊆Icc a b)
include ha hab hs

lemma rawProfile_hasCompactSupport (v T : ℝ) :
    HasCompactSupport <| rawProfile W U v T :=
  HasCompactSupport.of_support_subset_isCompact (sourceCompact_isCompact b)
    <| support_rawProfile W U a b hs v T |>.trans <| annulus_subset_sourceCompact a b ha hab

variable (hW : ContDiff ℝ ∞ W) (v T : ℝ) (hT : 0≤T)

def jointProfile : 𝓢(Joint,ℂ) :=
  rawProfile_hasCompactSupport W U a b ha hab hs v T |>.toSchwartzMap
    <| rawProfile_smooth W U a b ha hs hW v T hT

@[simp] theorem jointProfile_apply (z : Joint) :
    jointProfile W U a b ha hab hs hW v T hT z=rawProfile W U v T z := rfl

theorem jointProfile_factorization (z : Joint) :
    jointProfile W U a b ha hab hs hW v T hT z=
      amplitude W a b ha z * FourierBridge.logPhase (v/(2*Real.pi)) (phase a b ha z) *
        paperFourierRayCLM U (Real.sqrt T*rootScale a b ha z) :=
  rawProfile_eq_patchedProfile W U a b ha hs v T hT z

theorem jointProfile_annularSupport :
    ProbeGramAnnularLattice.AnnularSupport a b <| jointProfile W U a b ha hab hs hW v T hT :=
  support_rawProfile W U a b hs v T

end OAI.ProbeGramJointConstruction

namespace OAI.ProbeGramJointProfile
open scoped Classical SchwartzMap ContDiff
open Set FourierBridge ProbeGramLatticeDecay EisensteinSchwartzPoisson

section
variable (B n : ℕ) (g : 𝒮ℂ)

def rayControl : ℝ :=
  Finset.Iic (2*B+n,n) |>.sup (schwartzSeminormFamily ℝ ℝ ℂ) g

lemma rayControl_nonneg :
    0 ≤ rayControl B n g := apply_nonneg _ _

end

lemma mul_derivative_bound {f g : Joint → ℂ} (n : ℕ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Joint)
    {C D : ℝ} (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ C)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 2^n*C*D := by
  calc
    _ ≤ ∑ i ∈ Finset.range <| n+1, (n.choose i : ℝ) * C * D :=
      le_trans (norm_iteratedFDeriv_mul_le hf hg x <| by simp) <| by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hfb i <| Finset.mem_range_succ_iff.mp hi) <| by positivity)
        (hgb (n-i) <| Nat.sub_le _ _) (norm_nonneg _) <| by positivity
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast

lemma compact_derivatives {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set Joint} (hK : IsCompact K) {f : Joint → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ n, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
  have hb (i : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ D := by
    obtain ⟨D, hD⟩ := hK.bddAbove_image
      (hf.continuous_iteratedFDeriv <| by exact_mod_cast le_top).norm.continuousOn
    exact ⟨D, fun x hx => hD <| Set.mem_image_of_mem _ hx⟩
  choose D hD using hb
  refine ⟨1 + ∑ i ∈ Finset.range <| n+1, |D i|, by
    have hn : 0 ≤ ∑ i ∈ Finset.range <| n+1, |D i| := by positivity
    linarith, ?_⟩
  intro i hi x hx
  have hs : |D i| ≤ ∑ j ∈ Finset.range <| n+1, |D j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg <| D j) <| Finset.mem_range.mpr <| by omega
  exact hD i x hx |>.trans <| le_abs_self _ |>.trans <| by linarith

lemma compact_positive_margin {K : Set Joint} (hK : IsCompact K)
    {h : Joint → ℝ} (hc : Continuous h) (hp : ∀ x ∈ K, 0 < h x) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ x ∈ K, m ≤ h x := by
  by_cases hne : K.Nonempty
  · obtain ⟨x, hx, hm⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨min 1 <| h x, lt_min zero_lt_one <| hp x hx, min_le_left _ _,
      fun y hy => min_le_right _ _ |>.trans <| hm hy⟩
  · exact ⟨1, zero_lt_one, le_rfl, fun x hx => False.elim <| hne ⟨x,hx⟩⟩

lemma scaled_argument_derivative {h : Joint → ℝ} (hh : ContDiff ℝ ∞ h)
    {D R : ℝ} (hD : 1 ≤ D) (hR : 0 ≤ R) (i : ℕ) (hi : 1 ≤ i)
    (x : Joint) (hb : ‖iteratedFDeriv ℝ i h x‖ ≤ D) :
    ‖iteratedFDeriv ℝ i (R*h ·) x‖ ≤ (D^2*(1+R))^i := by
  have he : iteratedFDeriv ℝ i (R*h ·) x = R • iteratedFDeriv ℝ i h x :=
    by simpa only [smul_eq_mul] using
      (iteratedFDeriv_const_smul_apply' (a := R) (i := i) (x := x)
        ((hh.of_le (by exact_mod_cast le_top)).contDiffAt))
  rw [he, norm_smul, Real.norm_of_nonneg hR]
  have hDi : D ≤ D^i := le_of_eq_of_le (by simp) <| pow_le_pow_right₀ hD hi
  have hRi := calc R ≤ 1+R := by linarith
         _ = (1+R)^1 := by simp
         _ ≤ _ := pow_le_pow_right₀ (by linarith) hi
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hR
    _ ≤ _ := mul_le_mul hRi hDi (by linarith) <| by positivity
    _ ≤ _ := by
      rw [mul_pow, pow_two, mul_pow]
      have hhD : 1 ≤ D^i := one_le_pow₀ hD
      nlinarith [mul_nonneg (show 0 ≤ (1+R)^i by positivity)
        (show 0 ≤ (D^i)^2-D^i by nlinarith)]

lemma normalized_phase_derivative (v x : ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (logPhase <| v/(2*Real.pi)) x‖ = |v|^i := by
  rw [JointLogSeparation.logPhase_iteratedFDeriv_norm, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*Real.pi), Real.norm_eq_abs]
  congr 1
  field_simp

lemma phase_derivative_bound {φ : Joint → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {D : ℝ} (hD : 1 ≤ D) (n j : ℕ) (hj : j ≤ n)
    (x : Joint) (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i φ x‖ ≤ D) (v : ℝ) :
    ‖iteratedFDeriv ℝ j (fun y => logPhase (v/(2*Real.pi)) <| φ y) x‖ ≤
      (n.factorial : ℝ)*D^n*(1+|v|)^n := by
  have hcomp := norm_iteratedFDeriv_comp_le (JointLogSeparation.logPhase_temperate <| v/(2*Real.pi)).1
    hφ (n := j) (by simp) x (C := (1+|v|)^n) (D := D)
  have hc : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (logPhase <| v/(2*Real.pi)) <| φ x‖ ≤
      (1+|v|)^n := by
    intro i hi
    rw [normalized_phase_derivative]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith : |v| ≤ 1+|v|) i |>.trans
      <| pow_le_pow_right₀ (by linarith [abs_nonneg v]) <| hi.trans hj
  have hd : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i φ x‖ ≤ D^i := fun i hi hij => hb i (hij.trans hj) |>.trans <| by
      bound
  calc
    _ ≤ (n.factorial : ℝ)*(1+|v|)^n*D^n :=
      le_trans (hcomp hc hd) <| by
      gcongr
    _ = _ := by ring

lemma kernel_derivative_bound {h : Joint → ℝ} (hh : ContDiff ℝ ∞ h)
    {D m R : ℝ} (hD : 1 ≤ D) (hm : 0 < m) (hm1 : m ≤ 1) (hR : 0 ≤ R)
    (B n j : ℕ) (hj : j ≤ n) (x : Joint)
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i h x‖ ≤ D) (hl : m ≤ h x)
    (g : 𝒮ℂ) :
    ‖iteratedFDeriv ℝ j (fun y => g <| R*h y) x‖ ≤
      (n.factorial : ℝ)*2^(2*B+n)*(D^2)^n/m^(2*B+n)*rayControl B n g /
        (1+R)^(2*B) := by
  have hu := mul_nonneg hR <| hm.le.trans hl
  have hden : 0 < (1+R*h x)^(2*B+n) := by positivity
  have hcomp : ‖iteratedFDeriv ℝ j (fun y => g <| R*h y) x‖ ≤
      (j.factorial : ℝ)*(2^(2*B+n)*rayControl B n g/(1+R*h x)^(2*B+n))*
        (D^2*(1+R))^j := by
    apply norm_iteratedFDeriv_comp_le (g.smooth ⊤) (contDiff_const.mul hh) (by simp) x
    · intro i hi
      apply le_div_iff₀ hden |>.mpr
      have hd := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (2*B+n,n)) (k := 2*B+n) (n := i) le_rfl (hi.trans hj) g <| R*h x
      change (1+‖R*h x‖)^(2*B+n) * ‖iteratedFDeriv ℝ i g <| R*h x‖ ≤
        2^(2*B+n)*rayControl B n g at hd
      rw [Real.norm_of_nonneg hu] at hd
      simpa only [mul_comm] using hd
    · intro i hi hij
      exact scaled_argument_derivative hh hD hR i hi x <| hb i <| hij.trans hj
  have habs := FourierBridge.derivative_scale_absorption R (R*h x) m D
    (2^(2*B+n)*rayControl B n g) (2*B) n j hR hm (by linarith)
    (mul_nonneg (by positivity) <| rayControl_nonneg _ _ _) hu (by
      nlinarith [mul_nonneg hR (sub_nonneg.mpr hl)]) hj
  have hbound : m^(2*B+n)*(1+R)^(2*B)*
      ‖iteratedFDeriv ℝ j (fun y => g <| R*h y) x‖ ≤
      (n.factorial : ℝ)*(2^(2*B+n)*rayControl B n g)*(D^2)^n := by
    calc
      _ ≤ (j.factorial : ℝ)*(2^(2*B+n)*rayControl B n g)*(D^2)^j :=
        le_trans (mul_le_mul_of_nonneg_left hcomp <| by positivity) habs
      _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
            <| mul_nonneg (by positivity) <| rayControl_nonneg _ _ _)
          (pow_le_pow_right₀ (one_le_pow₀ hD) hj) (by positivity)
          <| mul_nonneg (by positivity) <| mul_nonneg (by positivity) <| rayControl_nonneg _ _ _
  apply le_div_iff₀ (by positivity : 0 < (1+R)^(2*B)) |>.mpr
  rw [div_mul_eq_mul_div]
  apply le_div_iff₀ (by positivity : 0 < m^(2*B+n)) |>.mpr
  convert hbound using 1 <;> ring

section
variable (n : ℕ) (A : 𝓢(Joint, ℂ))

def amplitudeControl : ℝ :=
  Finset.Iic (0,n) |>.sup (schwartzSeminormFamily ℝ Joint ℂ) A

lemma amplitudeControl_nonneg :
    0 ≤ amplitudeControl n A := apply_nonneg _ _

end

lemma amplitude_derivative_bound (n i : ℕ) (hi : i ≤ n)
    (A : 𝓢(Joint, ℂ)) (x : Joint) :
    ‖iteratedFDeriv ℝ i A x‖ ≤ amplitudeControl n A := by
  have hp : schwartzSeminormFamily ℝ Joint ℂ (0, i) ≤
      (Finset.Iic (0,n)).sup (schwartzSeminormFamily ℝ Joint ℂ) :=
    Finset.le_sup <| Finset.mem_Iic.mpr ⟨le_rfl, hi⟩
  have hz : ‖iteratedFDeriv ℝ i A x‖ ≤ SchwartzMap.seminorm ℝ 0 i A := by
    simpa using SchwartzMap.le_seminorm ℝ 0 i A x
  exact hz.trans <| Seminorm.le_def.mp hp A

theorem compact_profile_seminorm
    {K : Set Joint} (hK : IsCompact K) {φ h : Joint → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    (hhpos : ∀ x ∈ K, 0 < h x) (B k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : 𝓢(Joint, ℂ)), tsupport (A : Joint → ℂ) ⊆ K →
      ∀ (g : 𝒮ℂ) (v R : ℝ), 0 ≤ R →
      ∀ (F : 𝓢(Joint, ℂ)),
      (∀ x, F x = A x * logPhase (v/(2*Real.pi)) (φ x) * g (R*h x)) →
      SchwartzMap.seminorm ℝ k n F ≤
        C*amplitudeControl n A*rayControl B n g*(1+|v|)^n/(1+R)^(2*B) := by
  obtain ⟨Dφ, hDφ, hbφ⟩ := compact_derivatives hK hφ n
  obtain ⟨Dh, hDh, hbh⟩ := compact_derivatives hK hh n
  obtain ⟨m, hm, hm1, hml⟩ := compact_positive_margin hK hh.continuous hhpos
  obtain ⟨L0, hL0⟩ := hK.bddAbove_image (continuous_norm.continuousOn : ContinuousOn (‖·‖) K)
  let D := max Dφ Dh
  let L := max 1 L0
  have hD : 1 ≤ D := hDφ.trans <| le_max_left _ _
  have hL : 1 ≤ L := le_max_left _ _
  let Cg := (n.factorial : ℝ)*2^(2*B+n)*(D^2)^n/m^(2*B+n)
  let Cp := (n.factorial : ℝ)*D^n
  refine ⟨L^k*2^n*2^n*Cp*Cg, by positivity, ?_⟩
  intro A hA g v R hR F hF
  have hp : ContDiff ℝ ∞ fun y => logPhase (v/(2*Real.pi)) <| φ y :=
    JointLogSeparation.logPhase_temperate _ |>.1.comp hφ
  have hg : ContDiff ℝ ∞ fun y => g <| R*h y :=
    g.smooth ⊤ |>.comp <| contDiff_const.mul hh
  have hFfun := funext hF
  have hFs : tsupport (F : Joint → ℂ) ⊆ K := by
    rw [hFfun]
    exact tsupport_mul_subset_left.trans tsupport_mul_subset_left |>.trans hA
  have hAn := amplitudeControl_nonneg n A
  have hgn := rayControl_nonneg B n g
  apply SchwartzMap.seminorm_le_bound ℝ k n F <| by positivity
  intro x
  by_cases hx : x ∈ K
  · have hxb : ‖x‖ ≤ L := hL0 (mem_image_of_mem _ hx) |>.trans <| le_max_right _ _
    have hpbd (j : ℕ) (hj : j ≤ n) :=
      phase_derivative_bound hφ hD n j hj x
        (fun i hi => hbφ i hi x hx |>.trans <| le_max_left _ _) v
    have hgbd (j : ℕ) (hj : j ≤ n) :=
      kernel_derivative_bound hh hD hm hm1 hR B n j hj x
        (fun i hi => hbh i hi x hx |>.trans <| le_max_right _ _) (hml x hx) g
    have hap (j : ℕ) (hj : j ≤ n) :
        ‖iteratedFDeriv ℝ j (fun y => A y * logPhase (v/(2*Real.pi)) (φ y)) x‖ ≤
          2^n*amplitudeControl n A*(Cp*(1+|v|)^n) := le_trans (mul_derivative_bound j (A.smooth ⊤) hp x hAn (by positivity)
            (fun i hi => amplitude_derivative_bound n i (hi.trans hj) A x)
            fun i hi => hpbd i <| hi.trans hj)
        <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hAn) <| by positivity
    have hb := mul_derivative_bound n (A.smooth ⊤ |>.mul hp) hg x
      (C := 2^n*amplitudeControl n A*(Cp*(1+|v|)^n))
      (D := Cg*rayControl B n g/(1+R)^(2*B)) (by positivity) (by positivity) hap hgbd
    rw [hFfun]
    exact le_of_le_of_eq (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxb _) hb (norm_nonneg _) <| by positivity) <| by ring
  · rw [show iteratedFDeriv ℝ n (F : Joint → ℂ) x = 0 by
        apply Function.notMem_support.mp
        intro hx'
        exact hx <| hFs <| support_iteratedFDeriv_subset n hx', norm_zero, mul_zero]
    positivity

section
variable (B : ℕ) {n N : ℕ} (hn : n ≤ N)
include hn

lemma amplitudeControl_mono (A : 𝓢(Joint, ℂ)) :
    amplitudeControl n A ≤ amplitudeControl N A := Seminorm.le_def.mp (Finset.sup_mono <| by
    gcongr) A

lemma rayControl_mono (g : 𝒮ℂ) :
    rayControl B n g ≤ rayControl B N g := Seminorm.le_def.mp (Finset.sup_mono <| by
    gcongr) g

end

def heightOrder (H : Finset (ℕ × ℕ)) : ℕ := H.sup Prod.snd

theorem compact_profile_finite
    {K : Set Joint} (hK : IsCompact K) {φ h : Joint → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    (hhpos : ∀ x ∈ K, 0 < h x) (B : ℕ) (H : Finset (ℕ × ℕ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : 𝓢(Joint, ℂ)), tsupport (A : Joint → ℂ) ⊆ K →
      ∀ (g : 𝒮ℂ) (v R : ℝ), 0 ≤ R →
      ∀ (F : 𝓢(Joint, ℂ)),
      (∀ x, F x = A x * logPhase (v/(2*Real.pi)) (φ x) * g (R*h x)) →
      sourceControl H F ≤
        C*amplitudeControl (heightOrder H) A*rayControl B (heightOrder H) g*
          (1+|v|)^heightOrder H/(1+R)^(2*B) := by
  have hc (p : ℕ × ℕ) := compact_profile_seminorm hK hφ hh hhpos B p.1 p.2
  choose C hC hbound using hc
  let D := 1+∑ p ∈ H, C p
  have hD : 0 < D := by
    have hs : 0 ≤ ∑ p ∈ H, C p := Finset.sum_nonneg fun p _ => hC p |>.le
    dsimp [D]
    linarith
  refine ⟨D, hD, ?_⟩
  intro A hA g v R hR F hF
  have hAn := amplitudeControl_nonneg (heightOrder H) A
  have hgn := rayControl_nonneg B (heightOrder H) g
  apply Seminorm.finset_sup_apply_le <| by positivity
  intro p hp
  have hn : p.2 ≤ heightOrder H := Finset.le_sup hp
  have hCD : C p ≤ D := by
    have hs := Finset.single_le_sum (fun p _ => hC p |>.le) hp
    dsimp [D]
    linarith
  exact hbound p A hA g v R hR F hF |>.trans (by
    apply div_le_div_of_nonneg_right _ <| by positivity
    apply mul_le_mul
    · exact mul_le_mul
        (mul_le_mul hCD (amplitudeControl_mono hn A)
          (amplitudeControl_nonneg _ _) hD.le)
        (rayControl_mono B hn g) (rayControl_nonneg _ _ _) <| by positivity
    · exact pow_le_pow_right₀ (by linarith [abs_nonneg v]) hn
    · positivity
    · positivity)

lemma sqrt_decay_absorption (T : ℝ) (hT : 0 ≤ T) (B : ℕ) :
    (1+T)^B ≤ (1+Real.sqrt T)^(2*B) := by
  have hbase : 1+T ≤ (1+Real.sqrt T)^2 := by
    nlinarith [Real.sq_sqrt hT, Real.sqrt_nonneg T]
  exact le_of_le_of_eq (pow_le_pow_left₀ (by positivity) hbase B) <| by rw [pow_mul]

theorem compact_fourier_profile_finite
    {K : Set Joint} (hK : IsCompact K) {φ h : Joint → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hh : ContDiff ℝ ∞ h)
    (hhpos : ∀ x ∈ K, 0 < h x) (B : ℕ) (H : Finset (ℕ × ℕ)) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (A : 𝓢(Joint, ℂ)), tsupport (A : Joint → ℂ) ⊆ K →
      ∀ (U : 𝒮ℂ) (v T : ℝ), 0 ≤ T →
      ∀ (F : 𝓢(Joint, ℂ)),
      (∀ x, F x = A x * logPhase (v/(2*Real.pi)) (φ x) *
        paperFourierRayCLM U (Real.sqrt T*h x)) →
      sourceControl H F ≤ C*amplitudeControl (heightOrder H) A*
        S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^heightOrder H/(1+T)^B := by
  obtain ⟨D, hD, hbound⟩ := compact_profile_finite hK hφ hh hhpos B H
  obtain ⟨S, E, hE, hEbound⟩ := schwartzCLM_finite_seminorm_control
    paperFourierRayCLM <| Finset.Iic (2*B+heightOrder H,heightOrder H)
  refine ⟨S, D*E, by positivity, ?_⟩
  intro A hA U v T hT F hF
  have hAn := amplitudeControl_nonneg (heightOrder H) A
  have hg := hEbound U
  change rayControl B (heightOrder H) (paperFourierRayCLM U) ≤
    E*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U at hg
  calc
    _ ≤ D*amplitudeControl (heightOrder H) A*
        (E*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U)*
        (1+|v|)^heightOrder H/(1+Real.sqrt T)^(2*B) :=
      le_trans (hbound A hA (paperFourierRayCLM U) v (Real.sqrt T) (Real.sqrt_nonneg _) F hF) <| by
      gcongr
    _ ≤ _ := le_of_le_of_eq (div_le_div_of_nonneg_left (by positivity) (by positivity) <| sqrt_decay_absorption T hT B) <| by ring

open ProbeGramJointConstruction

variable (a b : ℝ) (ha : 0 < a) (hab : a < b) (B : ℕ) (H : Finset (ℕ × ℕ))

theorem jointProfile_homogeneous :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 < C ∧
      ∀ (W : ℝ → ℂ) (hs : Function.support W ⊆ Icc a b) (hW : ContDiff ℝ ∞ W)
        (U : 𝒮ℂ) (v T : ℝ) (hT : 0 ≤ T),
      sourceControl H (jointProfile W U a b ha hab hs hW v T hT) ≤
        C*amplitudeControl (heightOrder H) (amplitudeSchwartz W a b ha hab hs hW)*
          S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*
          (1+|v|)^heightOrder H/(1+T)^B := by
  obtain ⟨S, C, hC, hb⟩ := compact_fourier_profile_finite
    (sourceCompact_isCompact b) (phase_smooth a b ha) (rootScale_smooth a b ha)
    (fun z _ => rootScale_pos a b ha z) B H
  refine ⟨S, C, hC, ?_⟩
  intro W hs hW U v T hT
  exact hb (amplitudeSchwartz W a b ha hab hs hW)
    (tsupport_amplitude_subset W a b ha hab hs) U v T hT
    (jointProfile W U a b ha hab hs hW v T hT)
    <| jointProfile_factorization W U a b ha hab hs hW v T hT

theorem jointProfile_uniform_degree :
    ∃ (J : ℕ) (S : Finset (ℕ × ℕ)),
      ∀ (W : ℝ → ℂ) (hs : Function.support W ⊆ Icc a b) (hW : ContDiff ℝ ∞ W),
      ∃ C : ℝ, 0 < C ∧ ∀ (U : 𝒮ℂ) (v T : ℝ) (hT : 0 ≤ T),
        sourceControl H (jointProfile W U a b ha hab hs hW v T hT) ≤
          C*S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U*(1+|v|)^J/(1+T)^B := by
  obtain ⟨S, C, hC, hb⟩ := jointProfile_homogeneous a b ha hab B H
  refine ⟨heightOrder H, S, ?_⟩
  intro W hs hW
  let A := amplitudeControl (heightOrder H) <| amplitudeSchwartz W a b ha hab hs hW
  have hA : 0 ≤ A := amplitudeControl_nonneg _ _
  refine ⟨C*(1+A), by positivity, ?_⟩
  intro U v T hT
  have hU : 0 ≤ S.sup (schwartzSeminormFamily ℝ ℝ ℂ) U := apply_nonneg _ _
  exact hb W hs hW U v T hT |>.trans <| by
    gcongr <;> linarith

end OAI.ProbeGramJointProfile
