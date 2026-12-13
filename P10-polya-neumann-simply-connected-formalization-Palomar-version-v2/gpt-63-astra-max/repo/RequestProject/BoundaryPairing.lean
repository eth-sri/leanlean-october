module

public import RequestProject.BoundaryRows
public import RequestProject.NeumannHerglotzBoundary

/-!
# The endpoint term in the energy

The conormal is `g = -i h' + p` where `p` is controlled by `controlRows`.
For any initial datum, the pairing of `g` with the observation `b` is an
endpoint pairing. When the full rows match, integration by parts against
`h - b` cancels the boundary term due to the special zeroth row exactly.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace Interval

local notation "L" => (2 * π)
local notation "r" => (Real.sqrt 2 : ℂ)
local notation "J" => Icc (0 : ℝ) L
local notation "Op" => (Ell2 →L[ℂ] Ell2)
local notation "σ" => volume.restrict (Ioc (0 : ℝ) L)

lemma Lip.mem {f : ℝ → ℂ} (h : Lip f) : IsDirDensity f := by
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cont
  refine MemLp.of_bound (h.cont.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx using hm _ (Ioc_subset_Icc_self hx)

def Lip.vec {f : ℝ → ℂ} (h : Lip f) : BoundaryL2 := h.mem.toLp f

lemma Lip.vec_sub {f g : ℝ → ℂ} (hf : Lip f) (hg : Lip g) :
    (hf.sub hg).vec = hf.vec - hg.vec := MemLp.toLp_sub hf.mem hg.mem

def arcSize : ℝ := ‖(memLp_const (μ := σ) (p := 2) (1:ℝ)).toLp _‖

lemma Lip.arc_le {f : ℝ → ℂ} (h : Lip f) : arcNorm f ≤ arcSize * ‖h.vec‖ := by
  have hc := memLp_const (μ := σ) (p := 2) (1:ℝ)
  have hi : arcNorm f = ⟪hc.toLp _, h.mem.norm.toLp _⟫_ℝ := by
    rw [arcNorm, intervalIntegral.integral_of_le Real.two_pi_pos.le, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hc.coeFn_toLp, h.mem.norm.coeFn_toLp] with t h1 h2
    rw [h1, h2]; simp
  rw [hi]
  refine (real_inner_le_norm _ _).trans_eq ?_
  unfold arcSize Lip.vec
  simp only [Lp.norm_toLp, eLpNorm_norm f h.mem.aestronglyMeasurable]

lemma Lip.deriv_bound {f : ℝ → ℂ} (hf : Lip f) : ∀ᵐ t, t ∈ J → ‖deriv f t‖ ≤ hf.choose := by
  filter_upwards [ae_Ioo] with t h ht
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (h ht).1 (h ht).2) hf.choose_spec

lemma byParts {g h z : ℝ → ℂ} (hg : IsDirDensity g) (hh : Lip h) (hz : Lip z)
    {P M : ℝ} (hp : ∀ᵐ t, t ∈ J → ‖g t + Complex.I * deriv h t‖ ≤ P)
    (hm : ∀ᵐ t, t ∈ J → ‖deriv z t‖ ≤ M) :
    ‖⟪hg.toLp g, hz.vec⟫_ℂ - Complex.I * (conj (h L) * z L - conj (h 0) * z 0)‖ ≤
      P * arcNorm z + M * arcNorm h := by
  let y := fun t => conj (h t) * z t
  have hy : Lip y := hh.star.mul hz
  have hi : IntervalIntegrable (fun t => conj (g t) * z t) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr
      (integrable_conj_mul_of_memLp hg hz.mem)
  have he : ⟪hg.toLp g, hz.vec⟫_ℂ = ∫ t in (0:ℝ)..L, conj (g t) * z t := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]; exact inner_toLp_pair hg hz.mem
  change ‖_ - Complex.I * (y L - y 0)‖ ≤ _
  rw [he, ← hy.ftc ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨Real.two_pi_pos.le, le_rfl⟩,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi (hy.int_deriv.const_mul _), arcNorm, arcNorm,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hz.int.norm.const_mul P) (hh.int.norm.const_mul M)]
  refine intervalIntegral.norm_integral_le_of_norm_le Real.two_pi_pos.le ?_
    ((hz.int.norm.const_mul P).add (hh.int.norm.const_mul M))
  filter_upwards [hp, hm, hh.differentiable, hz.differentiable] with t hp hm h1 h2 ht
  have hx := Ioc_subset_Icc_self ht
  have hy' : deriv y t = conj (deriv h t) * z t + conj (h t) * deriv z t :=
    ((h1 hx).hasDerivAt.star.mul (h2 hx).hasDerivAt).deriv
  rw [hy', show conj (g t) * z t - Complex.I * (conj (deriv h t) * z t +
      conj (h t) * deriv z t) = conj (g t + Complex.I * deriv h t) * z t -
        deriv z t * (Complex.I * conj (h t)) by simp only [map_add, map_mul, Complex.conj_I]; ring]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj, Complex.norm_I, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hp hx) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (hm hx) (norm_nonneg _))

variable {γ : ℝ → ℂ} {K : NNReal} {E : ℝ} {W : ℝ → Op} {v : Ell2} {a : ℝ → ℂ} {Ω : Set ℂ}

lemma lip_obs (hW : IsTransport γ E W) (v : Ell2) : Lip (obs W v) :=
  lip_row hW v 0

def observations (hW : IsTransport γ E W) : Ell2 →ₗ[ℂ] BoundaryL2 where
  toFun v := (lip_obs hW v).vec
  map_add' v w := by
    have he : obs W (v+w) = obs W v + obs W w := by ext; simp [obs]
    unfold Lip.vec; simp only [he]; exact MemLp.toLp_add _ _
  map_smul' c v := by
    have he : obs W (c • v) = c • obs W v := by ext; simp [obs]
    unfold Lip.vec; simp only [he, RingHom.id_apply]; exact MemLp.toLp_const_smul _ _

/-- If the first row vanishes, its derivative kills the next row and so on. -/
lemma obs_injective (hγ : IsBoundaryParam Ω γ) (hE : 0 < E) (hW : IsTransport γ E W)
    (v : Ell2) (hv : observations hW v = 0) : v = 0 := by
  obtain ⟨c,hc,hs⟩ := hγ.speed
  obtain ⟨_,hK⟩ := hγ.lipschitz
  let Z (j : ℤ) := ∀ t ∈ J, row j (W t v) = 0
  have hz (j) (h : ∀ᵐ t ∂σ, row j (W t v) = 0) : Z j := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
    exact fun _ ht => Measure.eqOn_Icc_of_ae_eq volume Real.two_pi_pos.ne h
      (lip_row hW v j).cont continuousOn_const ht
  have h0 : Z 0 := by
    have h : observations hW v =ᵐ[σ] obs W v := (lip_obs hW v).mem.coeFn_toLp
    rw [hv] at h
    exact hz _ (h.symm.trans (Lp.coeFn_zero ℂ 2 σ))
  have hn (n : ℕ) : Z n ∧ Z (n-1) := by
    induction n with
    | zero => exact ⟨h0,fun t _ => by simp [row_apply]⟩
    | succ n ih =>
      rw [Nat.cast_succ,add_sub_cancel_right]
      refine ⟨hz _ ?_,ih.1⟩
      filter_upwards [ae_restrict_of_ae (row_ae hW v),ae_restrict_of_ae hs,
        ae_restrict_of_ae ae_Ioo,ae_restrict_mem measurableSet_Ioc] with t hd hs hi ht
      have ht := Ioc_subset_Icc_self ht
      have he := (hd ht (n:ℤ)).unique ((hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (Icc_mem_nhds (hi ht).1 (hi ht).2) (fun x h => ih.1 x h)))
      have hd : deriv γ t ≠ 0 := norm_pos_iff.mp (hc.trans_le hs)
      simpa [row_ode,h0 t ht,ih.2 t ht,hd, (Real.sqrt_pos.mpr hE).ne'] using he
  apply lp.ext; funext n
  have h := (hn n).1 0 (left_mem_Icc.mpr Real.two_pi_pos.le)
  cases n with
  | zero => simpa [hW.zero,row_apply,div_eq_zero_iff,root_ne] using h
  | succ n => rw [row_pos,hW.zero] at h; exact h

/-- The sum of the row pairings telescopes. The current across the last
edge tends to zero, leaving only the conormal at the first row. -/
lemma obs_pairing (hγ : IsBoundaryParam Ω γ) (hW : IsTransport γ E W) (v : Ell2)
    (ha : IsDirDensity a) :
    ⟪herglotzConormalL2 hγ ha (Real.sqrt E), observations hW v⟫_ℂ =
      -Complex.I * ⟪herglotzVec ha (Real.sqrt E) (γ 0), W L v - v⟫_ℂ := by
  obtain ⟨K,hK⟩ := hγ.lipschitz
  let k := Real.sqrt E
  let c := -(Complex.I * k / 2)
  let X (j : ℤ) (t) := row j (W t v)
  let A (j : ℤ) (t) := herglotzCoeff k a j (γ t)
  let P (n : ℕ) (t) := conj (A n t) * X n t
  let T (j : ℤ) t := c * (deriv γ t * conj (A j t) * X (j+1) t -
    conj (deriv γ t) * conj (A (j+1) t) * X j t)
  let B t := c * (conj (deriv γ t) * conj (A 1 t) * X 0 t)
  let G t := conj (herglotzConormal k a γ t) * obs W v t
  have hp (n) : Lip (P n) := (lip_coeff hK ha E _).star.mul (lip_row hW v _)
  have hi : Integrable G σ := integrable_conj_mul_of_memLp
    (herglotzConormal_memLp_boundary hγ ha k) (lip_obs hW v).mem
  have he : ∀ᵐ t ∂σ, ∀ n : ℕ,
      (∑ j ∈ Finset.range (n+2), deriv (P j) t) - Complex.I * G t = T (n+1) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (row_ae hW v),
      ae_restrict_of_ae (coeff_ae hK ha k)] with t ht hx hy n
    have hj (j : ℕ) : deriv (P j) t = T (((j+1:ℕ):ℤ)-1) t - T ((j:ℤ)-1) t + if j = 1 then B t else 0 := by
      have hu := ((hy j).star.mul (hx (Ioc_subset_Icc_self ht) j)).deriv
      change deriv (P j) t = conj _ * _ + conj _ * _ at hu
      rw [hu,row_ode,Nat.cast_succ,add_sub_cancel_right]
      simp only [Function.comp_apply,T,A,X,B,c,Complex.conj_I,map_neg,map_div₀,map_mul,map_add,
        Complex.conj_ofReal,Complex.conj_conj, map_ofNat,show (j:ℤ) ≠ -1 by omega,ite_false,
        show (j:ℤ) = 1 ↔ j = 1 by omega, k]
      split <;> first | subst j; norm_num; ring | ring
    simp_rw [hj,Finset.sum_add_distrib]
    rw [Finset.sum_range_sub (fun j : ℕ => T ((j:ℤ)-1) t)]
    have hb : 1 ∈ Finset.range (n+2) := Finset.mem_range.mpr (by omega)
    have h1 : (n+2:ℕ) - (1:ℤ) = n+1 := by omega
    simp only [Finset.sum_ite_eq',hb,ite_true,h1,Nat.cast_zero,zero_sub]
    have hm : X (-1) t = 0 := by simp [X,row_apply]
    simp only [T,B,G,herglotzConormal_eq ha.intervalIntegrable, hm,neg_add_cancel,A,X,obs,c,
      map_div₀,map_mul,map_sub,map_ofNat,Complex.conj_ofReal,Complex.conj_conj]
    ring
  let D := W L v - v
  let Y := herglotzVec ha k (γ 0)
  have hd (j : ℕ) : ∫ t in Ioc 0 L, deriv (P j) t = ⟪Y j,D j⟫_ℂ := by
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
      (hp _).ftc ⟨le_rfl,Real.two_pi_pos.le⟩ ⟨Real.two_pi_pos.le,le_rfl⟩]
    simp only [P,A,X,
      hγ.periodic.eq,hW.zero,ContinuousLinearMap.one_apply,← mul_sub,← map_sub]
    cases j with
    | zero => simp [Y,D,row_apply,herglotzSeq,mul_comm,mul_div_assoc',div_mul_eq_mul_div]
    | succ n => rw [row_pos]; exact (RCLike.inner_apply' _ _).symm
  have hi' j : Integrable (deriv (P j)) σ := (hp j).int_deriv.1
  have hI n : Integrable (fun t => T (↑(n:ℕ)+1) t) σ :=
    ((integrable_finsetSum (Finset.range (n+2)) (fun j _ => hi' j)).sub
      (hi.const_mul Complex.I)).congr (he.mono fun t h => h n)
  have hsum (n : ℕ) : (∫ t in Ioc 0 L, T (n+1) t) =
      (∑ j ∈ Finset.range (n+2), ⟪Y j,D j⟫_ℂ) - Complex.I * ∫ t in Ioc 0 L, G t := by
    simp_rw [← hd]
    rw [← integral_finsetSum _ (fun j _ => hi' j), ← integral_const_mul,
      ← integral_sub (integrable_finsetSum _ (fun j _ => hi' j)) (hi.const_mul _)]
    exact integral_congr_ae (he.mono fun t h => (h n).symm)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW.lip.cont.clm_apply
    (g := fun _ => v) continuousOn_const)
  have htail : Tendsto (fun n : ℕ => ∫ t in Ioc 0 L, T (n+1) t) atTop (𝓝 0) := by
    let C := L⁻¹ * arcNorm a
    rw [show (0:ℂ) = ∫ _ in Ioc 0 L, (0:ℂ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖c‖*(K*C*M + K*C*M))
      (fun n => (hI n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hx (j) : ‖X j t‖ ≤ M := (row_le j _).trans (hM t (Ioc_subset_Icc_self ht))
      have ha (j) : ‖A j t‖ ≤ C := norm_herglotzCoeff_le _ _ _
      have h := norm_deriv_le_of_lipschitzWith hK t
      have : 0 ≤ C := (norm_nonneg _).trans (ha 0)
      have : 0 ≤ M := (norm_nonneg _).trans (hx 0)
      unfold T; rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (norm_sub_le _ _).trans
      simp only [norm_mul, Complex.norm_conj]; gcongr <;> first | exact ha _ | exact hx _
    refine Eventually.of_forall fun t => ?_
    have h (u : Ell2) : Tendsto (fun n : ℕ => u (n+1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using! ((summable_sq u).tendsto_atTop_zero.sqrt.comp (tendsto_add_atTop_nat 1))
    have hx : Tendsto (fun n : ℕ => X (n+1) t) atTop (𝓝 0) := by
      simpa only [X,← Nat.cast_succ,row_pos] using! h (W t v)
    have hy : Tendsto (fun n : ℕ => conj (A (n+1) t)) atTop (𝓝 0) := by
      simpa [herglotzSeq,A] using (h (herglotzVec ha k (γ t))).star
    have hx' := hx.comp (tendsto_add_atTop_nat 1)
    have hy' := hy.comp (tendsto_add_atTop_nat 1)
    simpa only [T,Function.comp_def,Nat.cast_add,Nat.cast_one,mul_zero,sub_self] using!
      ((((hy.const_mul (deriv γ t)).mul hx').sub ((hy'.const_mul (conj (deriv γ t))).mul hx)).const_mul c)
  simp_rw [hsum] at htail
  have h0 := tendsto_nhds_unique (((lp.hasSum_inner (𝕜 := ℂ) Y D).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).sub_const (Complex.I * ∫ t in Ioc 0 L, G t)) htail
  rw [sub_eq_zero] at h0
  change _ = -Complex.I * ⟪Y,D⟫_ℂ
  rw [h0,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  exact inner_toLp_pair (herglotzConormal_memLp_boundary hγ ha k) (lip_obs hW v).mem

lemma match_vec (ha : IsDirDensity a) {k : ℝ} {z : ℂ}
    (hm : ∀ j, herglotzCoeff k a j z = row j v) :
    herglotzVec ha k z = v - (row 0 v / r) • basisVec 0 := by
  apply lp.ext
  funext n
  simp only [herglotzVec_apply, herglotzSeq, hm, lp.coeFn_sub, Pi.sub_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero =>
    simp [basisVec, row_apply]
    rw [div_div, root_sq]; ring
  | succ n => simp [basisVec]; exact_mod_cast row_pos n v

lemma obs_cancel (hγ : IsBoundaryParam Ω γ) (hW : IsTransport γ E W) (ha : IsDirDensity a)
    (hm : ∀ j, herglotzCoeff (Real.sqrt E) a j (γ 0) = row j v) :
    let hh := lip_coeff hγ.lipschitz.choose_spec ha E 0
    let hz := lip_diff hγ.lipschitz.choose_spec hW ha v 0
    let z := diffRow γ E W a v 0
    let h := waveTr γ E a
    let g := herglotzConormalL2 hγ ha (Real.sqrt E)
    ⟪g, hz.vec⟫_ℂ - Complex.I * (conj (h L) * z L - conj (h 0) * z 0) =
      ⟪g, hh.vec⟫_ℂ + Complex.I * ⟪v, W L v - v⟫_ℂ := by
  dsimp only
  rw [show (lip_diff hγ.lipschitz.choose_spec hW ha v 0).vec = (lip_coeff hγ.lipschitz.choose_spec ha E 0).vec -
      observations hW v from Lip.vec_sub (lip_coeff hγ.lipschitz.choose_spec ha E 0) (lip_obs hW v), inner_sub_right, obs_pairing hγ hW v ha,
    match_vec ha hm, inner_sub_left, inner_smul_left, inner_sub_right]
  simp only [waveTr, diffRow, Function.comp_apply, hγ.periodic.eq, hm, hW.zero,
    ContinuousLinearMap.one_apply, sub_self, mul_zero, sub_zero, map_div₀, Complex.conj_ofReal,
    basisVec, inner_single, row_apply, ite_true, lp.coeFn_sub, Pi.sub_apply]
  ring

lemma trace_wave (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (ha : IsDirDensity a) (E : ℝ) :
    h1BoundaryTrace hb hL hγ (herglotzWaveH1 hb ha (Real.sqrt E)) =
      (lip_coeff hγ.lipschitz.choose_spec ha E 0).vec := by
  rw [herglotzWaveH1, h1BoundaryTrace_smooth]
  refine MemLp.toLp_congr (smoothTraceBoundary_memLp hγ _) (lip_coeff hγ.lipschitz.choose_spec ha E 0).mem
    (Eventually.of_forall fun t => ?_)
  exact (waveTest_eq hb ha _ (frontier_subset_closure (hγ.mem_frontier t))).eq_of_nhds

lemma energy_pairing (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (ha : IsDirDensity a) (hE : 0 ≤ E) :
    let u := herglotzWaveH1 hb ha (Real.sqrt E)
    (⟪herglotzConormalL2 hγ ha (Real.sqrt E), (lip_coeff hγ.lipschitz.choose_spec ha E 0).vec⟫_ℂ).re =
      ‖u‖ ^ 2 - (1 + E) * ‖h1Value Ω u‖ ^ 2 := by
  dsimp only
  rw [← trace_wave hb hL hγ ha E, ← wave_green hb ha hL hγ hE, h1HelmholtzForm_inner, h1_norm_sq]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.conj_ofReal, Complex.ofReal_re]
  ring

theorem energy_control (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (hE : 0 ≤ E) (hW : IsTransport γ E W) (ha : IsDirDensity a)
    (hm : ∀ j, herglotzCoeff (Real.sqrt E) a j (γ 0) = row j v)
    {P : ℝ} (hp : ∀ᵐ t, t ∈ J → ‖deriv (diffRow γ E W a v 0) t‖ ≤ P)
    (hg : ∀ᵐ t, t ∈ J → ‖herglotzConormal (Real.sqrt E) a γ t +
          Complex.I * deriv (waveTr γ E a) t‖ ≤ P) :
    let u := herglotzWaveH1 hb ha (Real.sqrt E)
    ‖u‖ ^ 2 ≤ (1 + E) * ‖h1Value Ω u‖ ^ 2 + (⟪v, W L v⟫_ℂ).im +
      P * (arcNorm (diffRow γ E W a v 0) + arcNorm (waveTr γ E a)) := by
  have h := byParts (herglotzConormal_memLp_boundary hγ ha (Real.sqrt E))
    (lip_coeff hγ.lipschitz.choose_spec ha E 0) (lip_diff hγ.lipschitz.choose_spec hW ha v 0) hg hp
  have he := obs_cancel hγ hW ha hm
  dsimp only at he ⊢
  erw [he] at h
  have hh := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.add_re, energy_pairing hb hL hγ ha hE, Complex.I_mul_re, inner_sub_right,
    Complex.sub_im, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_im] at hh
  unfold waveTr
  linarith

end PolyaNeumann
end
