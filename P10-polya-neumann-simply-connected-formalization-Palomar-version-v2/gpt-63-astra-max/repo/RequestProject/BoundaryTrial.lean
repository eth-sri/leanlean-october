module

public import RequestProject.Reconstruction

/-!
# Boundary trials

A datum for a rank test is a transport vector, with a matching full wave.
We measure it in the H¹ norm of the wave, *not* the norm of the initial
sequence. `Fit` gives the compactness estimates in this normalization.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace Interval

local notation "L" => (2 * π)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)
variable {Ω : Set ℂ} {γ : ℝ → ℂ}

structure Trial (hγ : IsBoundaryParam Ω γ) where
  E : ℝ
  W : ℝ → Op
  v : Ell2
  a : ℝ → ℂ
  hE : 0 ≤ E
  hW : IsTransport γ E W
  ha : IsDirDensity a
  start : ∀ j, herglotzCoeff (Real.sqrt E) a j (γ 0) = row j v

variable {hγ : IsBoundaryParam Ω γ}
namespace Trial

variable (t : Trial hγ)

def u (hb : Bornology.IsBounded Ω) := herglotzWaveH1 hb t.ha (Real.sqrt t.E)
def b := observations t.hW t.v
def x := diffRow γ t.E t.W t.a t.v 0
def d := t.W L t.v - t.v
def flux := (⟪t.v, t.W L t.v⟫_ℂ).im

lemma lip : Lip t.x := lip_diff hγ.lipschitz.choose_spec t.hW t.ha _ _
lemma x_zero : t.x 0 = 0 := by simp [x, diffRow, t.hW.zero, t.start]
lemma x_end : ‖t.x L‖ ≤ ‖t.d‖ := by
  rw [x, diffRow, hγ.periodic.eq, t.start, norm_sub_rev, ← map_sub]
  exact row_le _ _

variable (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
local notation "Tr" => h1BoundaryTrace hb hL hγ

lemma b_eq : t.b = Tr (t.u hb) - t.lip.vec := by
  rw [u, trace_wave hb hL hγ t.ha t.E, show t.lip.vec = _ from
    Lip.vec_sub (lip_coeff hγ.lipschitz.choose_spec t.ha t.E 0)
      (lip_obs t.hW t.v), sub_sub_cancel]; rfl

lemma arc_le : arcNorm (waveTr γ t.E t.a) ≤ arcSize * ‖Tr (t.u hb)‖ := by
  rw [u, trace_wave hb hL hγ t.ha t.E]
  exact (lip_coeff hγ.lipschitz.choose_spec t.ha t.E 0).arc_le

structure Fit (C : ℝ) : Prop where
  hx : ∀ s ∈ J, ‖t.x s‖ ≤ C * ‖Tr (t.u hb)‖
  hx' : ∀ s ∈ J, ‖t.x s‖ ≤ C * ‖t.b‖
  hd : ∀ᵐ s, s ∈ J → ‖deriv t.x s‖ ≤ Real.sqrt t.E * (C * ‖Tr (t.u hb)‖)
  hg : ∀ᵐ s, s ∈ J → ‖herglotzConormal (Real.sqrt t.E) t.a γ s +
    Complex.I * deriv (waveTr γ t.E t.a) s‖ ≤ Real.sqrt t.E * (C * ‖Tr (t.u hb)‖)

theorem fit_uniform (hγ : IsBoundaryParam Ω γ) {R : ℝ} (hR : 0 < R) :
    ∃ C, 0 ≤ C ∧ ∀ t : Trial hγ, Real.sqrt t.E ≤ R → t.Fit hb hL C := by
  obtain ⟨C, hC, h⟩ := controlRows hγ.lipschitz.choose_spec R hR
  have hA : 0 ≤ arcSize := norm_nonneg _
  refine ⟨C * arcSize, by positivity, fun t ht => ?_⟩
  have hc := h ht t.hW t.ha t.start
  obtain ⟨hx,hd,hg⟩ := hc _ (.inr rfl)
  have hh := mul_le_mul_of_nonneg_left (t.arc_le hb hL) hC.le
  have hb' := mul_le_mul_of_nonneg_left (lip_obs t.hW t.v).arc_le hC.le
  rw [← mul_assoc] at hh hb'
  have hk := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg t.E)
  exact ⟨fun s hs => (hx _ hs).trans hh, fun s hs => ((hc _ (.inl rfl)).1 _ hs).trans hb',
    hd.mono fun _ h s => (h s).trans hk, hg.mono fun _ h s => (h s).trans hk⟩

/-- Upper bound on the part of the energy not accounted for by the flux. -/
def mass (hγ : IsBoundaryParam Ω γ) (C E : ℝ) (u : NeumannH1 Ω) : ℝ :=
  (1 + E) * ‖h1Value Ω u‖ ^ 2 + Real.sqrt E * (C * ‖h1BoundaryTrace hb hL hγ u‖) *
    (C * ‖h1BoundaryTrace hb hL hγ u‖ * L + arcSize * ‖h1BoundaryTrace hb hL hγ u‖)

variable {t hb hL} {C : ℝ}
lemma Fit.energy (h : t.Fit hb hL C) :
    ‖t.u hb‖ ^ 2 ≤ mass hb hL hγ C t.E (t.u hb) + t.flux := by
  have hx : arcNorm t.x ≤ C * ‖Tr (t.u hb)‖ * L := by
    have h' := intervalIntegral.integral_mono_on Real.two_pi_pos.le t.lip.int.norm
      intervalIntegrable_const h.hx
    simpa only [arcNorm, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm L] using h'
  apply (energy_control hb hL hγ t.hE t.hW t.ha t.start h.hd h.hg).trans
  unfold mass flux
  rw [add_right_comm]
  have := (norm_nonneg _).trans (h.hx 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hx
    (t.arc_le hb hL)) (by positivity))) le_rfl

lemma lip_test (hγ : IsBoundaryParam Ω γ) (f : smoothTraceTests) : Lip (fun s => f (γ s)) := by
  obtain ⟨_, hf⟩ := f.property.lipschitz
  exact ⟨_, (hf.comp hγ.lipschitz.choose_spec).lipschitzOnWith⟩

lemma Fit.test (h : t.Fit hb hL C) (f : smoothTraceTests) :
    ‖⟪smoothTraceH1 Ω f, h1HelmholtzForm Ω t.E (t.u hb)⟫_ℂ‖ ≤
      Real.sqrt t.E * (C * ‖Tr (t.u hb)‖) * arcNorm (fun s => f (γ s)) +
        (lip_test hγ f).choose * (arcSize * ‖Tr (t.u hb)‖) := by
  have hz := lip_test hγ f
  have hz' : Tr (smoothTraceH1 Ω f) = hz.vec := h1BoundaryTrace_smooth hb hL hγ f
  have hi := byParts (herglotzConormal_memLp_boundary hγ t.ha (Real.sqrt t.E))
    (lip_coeff hγ.lipschitz.choose_spec t.ha t.E 0) hz h.hg hz.deriv_bound
  simp only [Function.comp_apply, hγ.periodic.eq, sub_self, mul_zero, sub_zero] at hi
  rw [u, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    (h1HelmholtzForm_isSelfAdjoint Ω t.E).star_eq, ← inner_conj_symm, Complex.norm_conj,
    wave_green hb t.ha hL hγ t.hE, hz']
  exact hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (t.arc_le hb hL) hz.choose.coe_nonneg))

lemma herglotzCoeff_smul_density (a : ℝ → ℂ) (c : ℂ) (k : ℝ) (m : ℤ) (z : ℂ) :
    herglotzCoeff k (c • a) m z = c * herglotzCoeff k a m z := by
  unfold herglotzCoeff
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : (fun φ : ℝ => Complex.exp (-((m : ℂ) * φ * Complex.I)) *
      (c * a φ * planeWave k z φ)) = fun φ : ℝ => c *
        (Complex.exp (-((m : ℂ) * φ * Complex.I)) * (a φ * planeWave k z φ)) := by
    funext φ; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

variable (t)

def scale (c : ℂ) : Trial hγ where
  E := t.E
  W := t.W
  v := c • t.v
  a := c • t.a
  hE := t.hE
  hW := t.hW
  ha := t.ha.const_smul c
  start j := by rw [herglotzCoeff_smul_density, t.start, map_smul, smul_eq_mul]

lemma u_scale (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (c : ℂ) :
    (t.scale c).u hb = c • t.u hb := by
  apply h1Value_injective ho
  rw [map_smul, u, u, herglotzWaveH1,herglotzWaveH1,h1Value_smoothTraceH1,
    h1Value_smoothTraceH1, ← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  rw [Pi.smul_apply, (waveTest_eq hb t.ha _ (subset_closure hz)).eq_of_nhds,
    (waveTest_eq hb (t.scale c).ha _ (subset_closure hz)).eq_of_nhds]
  exact herglotzCoeff_smul_density _ _ _ _ _

lemma b_scale (c : ℂ) : (t.scale c).b = c • t.b := map_smul (observations t.hW) c t.v

lemma d_scale (c : ℂ) : (t.scale c).d = c • t.d := by
  change t.W L (c • t.v) - _ = _
  rw [map_smul, d, smul_sub]; rfl

lemma flux_scale (c : ℂ) : (t.scale c).flux = ‖c‖^2 * t.flux := by
  simp only [scale, flux, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
    Complex.mul_conj']
  rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]

end Trial
end PolyaNeumann
end
