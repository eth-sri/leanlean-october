module

public import OAI.NumberTheory.DirichletL.CubicSieve.LogarithmicTargets

@[expose] public noncomputable section

namespace OAI.CubicEisenstein

open MulChar Filter Asymptotics MeasureTheory Real Finset Complex ShortDraftLatticeCount Ideal Set

open scoped Topology Classical ContDiff

section

section
variable (a b : ℝ)

def cuspTransition (v)  := Real.smoothTransition ((v-a)/(b-a))

lemma cuspTransition_contDiff : ContDiff ℝ ∞ (cuspTransition a b) := by
  unfold cuspTransition
  fun_prop

section
variable (v : ℝ) (hab : a<b)
include hab

lemma cuspTransition_zero (hv : v≤a) : cuspTransition a b v=0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_pos.mpr hab).le)

lemma cuspTransition_one (hv : b≤v) : cuspTransition a b v=1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))

lemma cuspTransition_derivatives (hv : v<a ∨ b<v) :
    deriv (cuspTransition a b) v=0 ∧ deriv (deriv (cuspTransition a b)) v=0 := by
  rcases hv with hv | hv
  · have heq : cuspTransition a b =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hv] with x hx
      exact cuspTransition_zero a b x hab hx.le
    exact ⟨heq.deriv_eq.trans (deriv_const _ _),heq.deriv.deriv_eq.trans (by simp)⟩
  · have heq : cuspTransition a b =ᶠ[𝓝 v] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hv] with x hx
      exact cuspTransition_one a b x hab hx.le
    exact ⟨heq.deriv_eq.trans (deriv_const _ _),heq.deriv.deriv_eq.trans (by simp)⟩

end

end

section
variable (s : ℂ) (v : ℝ)

def positiveHeightPower  := logRatioPower s v 1

lemma positiveHeightPower_eq_cpow (hv : 0<v) :
    positiveHeightPower s v= v ^s := by
  simpa only [positiveHeightPower,div_one] using logRatioPower_eq_cpow s hv (by norm_num : (0:ℝ)<1)

end

lemma positiveHeightPower_hasDerivAt (s) (v) (hv : v≠0) :
    HasDerivAt (positiveHeightPower s) (positiveHeightPower s v*s/ v) v := by
  convert hasDerivAt_logRatioPower s (hasDerivAt_id v) (hasDerivAt_const v 1) hv one_ne_zero using 1
  · rfl
  · simp [positiveHeightPower,div_eq_mul_inv]

section
variable (a b : ℝ) (s : ℂ) (v : ℝ)

def cuspSeedProfile  :=
  cuspTransition a b v *positiveHeightPower s v

lemma cuspSeedProfile_zero (hab : a<b) (hv : v≤a) :
    cuspSeedProfile a b s v=0 := by simp [cuspSeedProfile,cuspTransition_zero a b v hab hv]

end

lemma cuspSeedProfile_hasDerivAt (a b) (s) (v) (hv : v≠0) :
    HasDerivAt (cuspSeedProfile a b s)
      (deriv (cuspTransition a b) v *positiveHeightPower s v+
        cuspTransition a b v *(positiveHeightPower s v*s/ v)) v := (((cuspTransition_contDiff a b).differentiable (by simp) v).hasDerivAt.ofReal_comp).mul
    (positiveHeightPower_hasDerivAt s v hv)

section
variable (a b : ℝ) (s : ℂ) (v : ℝ)

def cuspSeedDefectProfile  :=
  positiveHeightPower s v*(v ^2* deriv (deriv (cuspTransition a b)) v +
    (2*s-1)* v * deriv (cuspTransition a b) v)

lemma cuspSeedProfile_laplace_defect (hv : v≠0) :
    v ^2*deriv (deriv (cuspSeedProfile a b s)) v-
      v *deriv (cuspSeedProfile a b s) v-s*(s-2)*cuspSeedProfile a b s v=
        cuspSeedDefectProfile a b s v := by
  rw [(cuspSeedProfile_hasDerivAt a b s v hv).deriv,(show HasDerivAt (deriv (cuspSeedProfile a b s)) (((deriv (deriv (cuspTransition a b)) v:ℝ):ℂ)*positiveHeightPower s v+ 2*((deriv (cuspTransition a b) v:ℝ):ℂ)*(positiveHeightPower s v*s/(v:ℂ))+ (cuspTransition a b v:ℂ)*(positiveHeightPower s v*s*(s-1)/(v:ℂ)^2)) v by
      have hχ := ((cuspTransition_contDiff a b).differentiable (by simp) v).hasDerivAt.ofReal_comp
      have hH := positiveHeightPower_hasDerivAt s v hv
      apply HasDerivAt.congr_of_eventuallyEq _ (show deriv (cuspSeedProfile a b s) =ᶠ[𝓝 v] fun x => (deriv (cuspTransition a b) x:ℝ)*positiveHeightPower s x+ cuspTransition a b x *deriv (positiveHeightPower s) x by
          filter_upwards [eventually_ne_nhds hv] with x hx
          rw [(cuspSeedProfile_hasDerivAt a b s x hx).deriv,(positiveHeightPower_hasDerivAt s x hx).deriv])
      convert (((((contDiff_infty_iff_deriv.mp (cuspTransition_contDiff a b)).2).differentiable
            (by simp) v).hasDerivAt.ofReal_comp).mul hH).add (hχ.mul (show HasDerivAt (deriv (positiveHeightPower s)) (positiveHeightPower s v*s*(s-1)/(v:ℂ)^2) v by
                convert hasDerivAt_deriv_logRatioPower s id (fun _ => 1) (fun _ => 1) (fun _ => 0) v 0 0
                  hasDerivAt_id (fun x => hasDerivAt_const x 1)
                  (hasDerivAt_const v 1) (hasDerivAt_const v 0) hv one_ne_zero using 1
                · rfl
                · simp only [id_eq,zero_mul,mul_one,sub_self,sub_zero,one_pow,div_one,
                    Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
                    Complex.ofReal_zero,positiveHeightPower]
                  ring)) using 1
      · rw [hH.deriv]
        ring).deriv]
  unfold cuspSeedDefectProfile cuspSeedProfile
  field_simp [Complex.ofReal_ne_zero.mpr hv]
  ; ring

lemma cuspSeedDefectProfile_zero (hab : a<b) (hv : v<a ∨ b<v) :
    cuspSeedDefectProfile a b s v=0 := by
  obtain ⟨h₁,h₂⟩ := cuspTransition_derivatives a b v hab hv
  simp [cuspSeedDefectProfile,h₁,h₂]

end

section
variable (u : Fin 2 → ℂ)

def rowHeight (p : SpatialCoordinates)  :=
  p 2 / quadraticHeightDenominator (Complex.normSq (u 0)) (u 0*star (u 1)).re
    (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) (p 0) (p 1) (p 2)

lemma rowHeight_pos (hu : u≠0) (p) (hp : 0<p 2) :
    0<rowHeight u p := div_pos hp (row_denominator_pos u hu p hp)

lemma rowHeight_eq_transformedHeight (p) :
    rowHeight u p=transformedHeight (p 0 + p 1 *Complex.I) (p 2) u := by
  rw [transformedHeight,heightDenominator_eq_quadratic]
  rfl

end

lemma cosetHeight_upperPoint_rowHeight (r) (p) (hp : 0<p 2) :
    cosetHeight r (upperPoint (p 0 + p 1 *Complex.I) (p 2) hp)=rowHeight (embeddedRow r) p := by
  change (rowEnergy (rowOperator (upperSection (p 0 + p 1 *Complex.I) (p 2) hp) (embeddedRow r)))⁻¹=_
  rw [rowEnergy_upperSection,inv_div,heightDenominator_eq_quadratic]
  rfl

lemma rowHeight_contDiffAt (u) (hu : u≠0) (p) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (rowHeight u) p := (show ContDiffAt ℝ ∞ (fun q => q 2) p by fun_prop).div (by
      unfold quadraticHeightDenominator
      fun_prop)
    (row_denominator_pos u hu p hp).ne'

lemma rowSmoothPower_eq_height (s) (u) (hu : u≠0)
    (p) (hp : 0<p 2) : rowSmoothPower s u p= rowHeight u p ^s :=
  logRatioPower_eq_cpow s hp (row_denominator_pos u hu p hp)

lemma locally_finite_high_rows (p) (hp : 0<p 2) :
    ∃U : Set SpatialCoordinates, IsOpen U ∧ p∈U ∧ ∃S : Finset CuspCosets,
      ∀q∈U, 0<q 2 ∧ ∀r∉S,rowHeight (embeddedRow r) q<1 := by
  obtain ⟨U,hU,hpU,M₀,M₁,M₂,hM₀,hM₁,hM₂,hbound⟩ :=
    spatial_summable_derivative_bounds 3 (by norm_num) p hp
  refine ⟨U,hU,hpU,(Filter.eventually_cofinite.mp (hM₀.tendsto_cofinite_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))).toFinset,?_⟩
  intro q hq
  refine ⟨(hbound q hq).1,?_⟩
  intro r hr
  have hrM : M₀ r<1 := by simpa  using hr
  have hnorm := ((hbound q hq).2 r).1
  rw [show ‖smoothSummand 3 r q‖= rowHeight (embeddedRow r) q ^3 by
      have hp := (hbound q hq).1
      rw [smoothSummand,rowSmoothPower_eq_height 3 _ (embeddedRow_ne_zero r) q hp,norm_mul,norm_inv,
        norm_cosetCharacter,inv_one,one_mul, show (3:ℂ)=(3:ℕ) by norm_num,Complex.cpow_natCast,norm_pow,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (rowHeight_pos _ (embeddedRow_ne_zero r) q hp)]] at hnorm
  nlinarith [sq_nonneg (rowHeight (embeddedRow r) q-1), (rowHeight_pos _ (embeddedRow_ne_zero r) q (hbound q hq).1).le]

section
variable (F : ℝ → ℂ)

def heightPoincareField (p)  :=
  ∑'r : CuspCosets,(cosetCharacter r)⁻¹*F (rowHeight (embeddedRow r) p)

section
variable (hzero : ∀v≤1,F v=0)
include hzero

lemma heightPoincareField_contDiffAt
    (hF : ∀v,0<v→ContDiffAt ℝ ∞ F v) (p) (hp : 0<p 2) :
    ContDiffAt ℝ ∞ (heightPoincareField F) p := by
  obtain ⟨S,hS⟩ := show ∃S : Finset CuspCosets, heightPoincareField F =ᶠ[𝓝 p] fun q => ∑r∈S,(cosetCharacter r)⁻¹*F (rowHeight (embeddedRow r) q) by
      obtain ⟨U,hU,hpU,S,hrows⟩ := locally_finite_high_rows p hp
      refine ⟨S,?_⟩
      filter_upwards [hU.mem_nhds hpU] with q hq
      apply tsum_eq_sum
      grind
  apply ContDiffAt.congr_of_eventuallyEq _ hS
  apply ContDiffAt.sum
  intro r hr
  exact contDiffAt_const.mul ((hF _ (rowHeight_pos _ (embeddedRow_ne_zero r) p hp)).comp p
    (rowHeight_contDiffAt _ (embeddedRow_ne_zero r) p hp))

lemma heightPoincareField_eq_cuspCorrection
    (p) (hp : 0<p 2) :
    heightPoincareField F p=cuspCutoffCorrection 1 F
      (upperPoint (p 0 + p 1 *Complex.I) (p 2) hp) := by
  unfold heightPoincareField cuspCutoffCorrection
  apply tsum_congr
  intro r
  rw [cuspCutoffTerm,cosetHeight_upperPoint_rowHeight]
  grind

end

end

open CubicKubota

lemma positiveHeightPower_contDiffAt (s) (v) (hv : v≠0) :
    ContDiffAt ℝ ∞ (positiveHeightPower s) v := by
  unfold positiveHeightPower logRatioPower
  simpa  using (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp v (Real.contDiffAt_log.mpr hv))).cexp

variable (a b : ℝ) (s : ℂ)

lemma cuspSeedProfile_contDiffAt (v) (hv : 0<v) :
    ContDiffAt ℝ ∞ (cuspSeedProfile a b s) v :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp v (cuspTransition_contDiff a b).contDiffAt).mul
    (positiveHeightPower_contDiffAt s v hv.ne')

lemma cuspSeedDefectProfile_continuous (ha : 0<a) (hab : a<b) :
    Continuous (cuspSeedDefectProfile a b s) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v<a
  · exact continuousAt_const.congr (show cuspSeedDefectProfile a b s =ᶠ[𝓝 v] fun _ => (0:ℂ) by
        filter_upwards [Iio_mem_nhds hv] with x hx
        exact cuspSeedDefectProfile_zero a b s x hab (Or.inl hx)).symm
  · exact (show ContDiffAt ℝ ∞ (cuspSeedDefectProfile a b s) v by
      have hχ₁ : ContDiff ℝ ∞ (deriv (cuspTransition a b)) :=
        (contDiff_infty_iff_deriv.mp (cuspTransition_contDiff a b)).2
      have hid : ContDiffAt ℝ ∞ (fun x : ℝ => (x:ℂ)) v := Complex.ofRealCLM.contDiff.contDiffAt
      exact (positiveHeightPower_contDiffAt s v (lt_of_lt_of_le ha (le_of_not_gt hv)).ne').mul
        (((hid.pow 2).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp v (show ContDiff ℝ ∞ (deriv (deriv (cuspTransition a b))) by fun_prop).contDiffAt)).add ((contDiffAt_const.mul hid).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp v hχ₁.contDiffAt)))).continuousAt

def smoothCuspSeed  :=
  cuspCutoffCorrection 1 (cuspSeedProfile a b s)

def smoothCuspSeedDefect  :=
  cuspCutoffCorrection 1 (cuspSeedDefectProfile a b s)

lemma smoothCuspSeed_automorphy (M) (w) :
    smoothCuspSeed a b s (complexMatrix M • w)=complexCharacter M*smoothCuspSeed a b s w :=
  cuspCutoffCorrection_automorphy 1 le_rfl _ M w

end

section
variable (u : Fin 2 → ℂ)

def rowLogHeight (p : SpatialCoordinates)  :=
  Real.log (p 2)-Real.log (quadraticHeightDenominator (Complex.normSq (u 0))
    (u 0*star (u 1)).re (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) (p 0) (p 1) (p 2))

lemma exp_rowLogHeight (hu : u≠0) (p) (hp : 0<p 2) :
    Real.exp (rowLogHeight u p)=rowHeight u p := by
  rw [rowLogHeight,Real.exp_sub,Real.exp_log hp,Real.exp_log (row_denominator_pos u hu p hp)]
  rfl

end

lemma hasDerivAt_deriv_log_ratio (f g df dg : ℝ → ℝ) (x ddf ddg)
    (hf : ∀t,HasDerivAt f (df t) t) (hg : ∀t,HasDerivAt g (dg t) t)
    (hdf : HasDerivAt df ddf x) (hdg : HasDerivAt dg ddg x)
    (hf0 : f x≠0) (hg0 : g x≠0) :
    HasDerivAt (deriv (fun t => Real.log (f t)-Real.log (g t)))
      ((ddf*f x-df x*df x)/ f x ^2-(ddg*g x-dg x*dg x)/ g x ^2) x := ((hdf.div (hf x) hf0).sub (hdg.div (hg x) hg0)).congr_of_eventuallyEq (by
      filter_upwards [((hf x).continuousAt.eventually_ne hf0).and ((hg x).continuousAt.eventually_ne hg0)] with t ht
      exact (((hf t).log ht.1).sub ((hg t).log ht.2)).deriv)

lemma rowLogHeight_hasDerivAt (u) (hu : u≠0)
    (p : SpatialCoordinates) (hp : 0<p 2) (j) :
    HasDerivAt (fun t => rowLogHeight u (Function.update p j t)) (rowLogD u p j) (p j) := by
  let A := Complex.normSq (u 0)
  let B := (u 0*star (u 1)).re
  let C := -(u 0*star (u 1)).im
  let D := Complex.normSq (u 1)
  have hq := (row_denominator_pos u hu p hp).ne'
  fin_cases j
  · simpa [rowLogHeight,rowLogD,spatialLogD,heightLogDx,Function.update,A,B,C,D,Pi.sub_def] using! ((hasDerivAt_const (p 0) (p 2)).log hp.ne').sub
            ((quadraticHeightDenominator_hasDerivAt_x A B C D (p 0) (p 1) (p 2)).log hq)
  · simpa [rowLogHeight,rowLogD,spatialLogD,heightLogDy,Function.update,A,B,C,D,Pi.sub_def] using! ((hasDerivAt_const (p 1) (p 2)).log hp.ne').sub
            ((quadraticHeightDenominator_hasDerivAt_y A B C D (p 0) (p 1) (p 2)).log hq)
  · simpa [rowLogHeight,rowLogD,spatialLogD,heightLogDv,Function.update,A,B,C,D,Pi.sub_def] using! ((hasDerivAt_id (p 2)).log hp.ne').sub
            ((quadraticHeightDenominator_hasDerivAt_v A B C D (p 0) (p 1) (p 2)).log hq)

lemma complex_profile_second_chain (F : ℝ → ℂ) (g) (x dg ddg : ℝ) (dF ddF : ℂ)
    (hg : HasDerivAt g dg x) (hdg : HasDerivAt (deriv g) ddg x)
    (hF : HasDerivAt F dF (g x)) (hdF : HasDerivAt (deriv F) ddF (g x))
    (hlocal : ∀ᶠy in 𝓝 x,DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ F (g y)) :
    HasDerivAt (deriv (fun y => F (g y))) (ddF* dg ^2+dF* ddg) x := by
  apply HasDerivAt.congr_of_eventuallyEq _ (by
      filter_upwards [hlocal] with y hy
      exact (hy.2.hasDerivAt.scomp y hy.1.hasDerivAt).deriv)
  convert hdg.smul (hdF.scomp x hg) using 1
  · rfl
  · simp only [Function.comp_apply,hg.deriv,hF.deriv,Complex.real_smul]
    ring

lemma positiveProfile_differentiable (F : ℝ → ℂ)
    (hF : ∀v,0<v→ContDiffAt ℝ ∞ F v) (v : ℝ) (hv : 0<v) :
    DifferentiableAt ℝ F v ∧ DifferentiableAt ℝ (deriv F) v :=
  ⟨(hF v hv).differentiableAt (by simp),
    ((hF v hv).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)⟩

lemma positiveProfile_exp_derivatives (F : ℝ → ℂ)
    (hF : ∀v,0<v→ContDiffAt ℝ ∞ F v) (t) :
    HasDerivAt (fun y => F (Real.exp y))
      (deriv F (Real.exp t)* Real.exp t) t ∧
    HasDerivAt (deriv (fun y => F (Real.exp y)))
      (deriv (deriv F) (Real.exp t)* Real.exp t ^2+
        deriv F (Real.exp t)* Real.exp t) t := by
  have hdf := positiveProfile_differentiable F hF (Real.exp t) (Real.exp_pos t)
  constructor
  · simpa only [Complex.real_smul,mul_comm,Function.comp_def] using! hdf.1.hasDerivAt.scomp t (Real.hasDerivAt_exp t)
  · apply complex_profile_second_chain F Real.exp t (Real.exp t) (Real.exp t)
      (deriv F (Real.exp t)) (deriv (deriv F) (Real.exp t)) (Real.hasDerivAt_exp t)
      (by simpa  using Real.hasDerivAt_exp t) hdf.1.hasDerivAt hdf.2.hasDerivAt
    exact Filter.Eventually.of_forall (fun y =>
      ⟨Real.differentiable_exp y,(positiveProfile_differentiable F hF _ (Real.exp_pos y)).1⟩)

lemma rowProfile_axis_derivatives (F)
    (hF : ∀v,0<v→ContDiffAt ℝ ∞ F v) (u) (hu : u≠0)
    (p) (hp : 0<p 2) (j) :
    HasDerivAt (axisSlice (fun q => F (rowHeight u q)) p j)
      (deriv F (rowHeight u p)* rowHeight u p * rowLogD u p j) (p j) ∧
    HasDerivAt (deriv (axisSlice (fun q => F (rowHeight u q)) p j))
      (deriv (deriv F) (rowHeight u p)* rowHeight u p ^2* rowLogD u p j ^2+
       deriv F (rowHeight u p)* rowHeight u p *
        (rowLogD u p j ^2+ rowLogDD u p j)) (p j) := by
  let g : ℝ → ℝ := fun t => rowLogHeight u (Function.update p j t)
  let G : ℝ → ℂ := fun t => F (Real.exp t)
  have hg := rowLogHeight_hasDerivAt u hu p hp j
  have hdg : HasDerivAt (deriv g) (rowLogDD u p j) (p j) := show HasDerivAt (deriv (fun t => rowLogHeight u (Function.update p j t))) (rowLogDD u p j) (p j) by
      let A := Complex.normSq (u 0)
      let B := (u 0*star (u 1)).re
      let C := -(u 0*star (u 1)).im
      let D := Complex.normSq (u 1)
      have hq := (row_denominator_pos u hu p hp).ne'
      fin_cases j
      · simpa [rowLogHeight,rowLogDD,spatialLogDD,heightLogDxx,Function.update,A,B,C,D,Pi.sub_def] using! hasDerivAt_deriv_log_ratio _
                _ _
                _ _ 0 _
                (fun t => hasDerivAt_const t (p 2))
                (fun t => quadraticHeightDenominator_hasDerivAt_x A B C D t (p 1) (p 2))
                (hasDerivAt_const (p 0) 0)
                (by simpa  using ((hasDerivAt_id (p 0)).const_mul A |>.add_const B).const_mul 2)
                hp.ne' hq
      · simpa [rowLogHeight,rowLogDD,spatialLogDD,heightLogDyy,Function.update,A,B,C,D,Pi.sub_def] using! hasDerivAt_deriv_log_ratio _
                _ _
                _ _ 0 (2*A)
                (fun t => hasDerivAt_const t (p 2))
                (fun t => quadraticHeightDenominator_hasDerivAt_y A B C D (p 0) t (p 2))
                (hasDerivAt_const (p 1) 0)
                (by simpa  using ((hasDerivAt_id (p 1)).const_mul A |>.add_const C).const_mul 2)
                hp.ne' hq
      · simpa [rowLogHeight,rowLogDD,spatialLogDD,heightLogDvv,Function.update,A,B,C,D,div_eq_mul_inv] using hasDerivAt_deriv_log_ratio id
                _ (fun _ => 1)
                (fun t => 2*A*t) _ 0 (2*A)
                hasDerivAt_id
                (quadraticHeightDenominator_hasDerivAt_v A B C D (p 0) (p 1))
                (hasDerivAt_const (p 2) 1)
                (by simpa  using (hasDerivAt_id (p 2)).const_mul (2*A))
                hp.ne' hq
  have hexp : Real.exp (g (p j))=rowHeight u p := by rw [show g (p j)=rowLogHeight u p by simp [g,Function.update_eq_self],exp_rowLogHeight u hu p hp]
  have hG := positiveProfile_exp_derivatives F hF (g (p j))
  have hnear : ∀ᶠt in 𝓝 (p j),0<(Function.update p j t) 2 :=
    ((continuous_apply 2).comp (continuous_axis_update p j)).continuousAt.eventually_const_lt
      (by grind)
  have heq : axisSlice (fun q => F (rowHeight u q)) p j =ᶠ[𝓝 (p j)] fun t => G (g t) := by
    filter_upwards [hnear] with t ht
    change F _=F _
    rw [exp_rowLogHeight u hu _ ht]
  constructor
  · apply HasDerivAt.congr_of_eventuallyEq _ heq
    convert hG.1.scomp (p j) hg using 1
    · rfl
    · simp only [Complex.real_smul,hexp]
      ring
  · have hh := complex_profile_second_chain G g _ _ _
      _ _ hg hdg hG.1 hG.2 (by
          filter_upwards [hnear] with y hy
          constructor
          · simpa  using (rowLogHeight_hasDerivAt u hu _ hy j).differentiableAt
          · exact (positiveProfile_exp_derivatives F hF _).1.differentiableAt)
    apply HasDerivAt.congr_of_eventuallyEq _ heq.deriv
    grind

lemma rowLog_eikonal (u) (hu : u≠0) (p) (hp : 0<p 2) :
    p 2 ^2*(rowLogD u p 0 ^2+ rowLogD u p 1 ^2+ rowLogD u p 2 ^2)=1 := heightLog_eikonal _ _ _ _ _ _ _ (complex_row_quadratic_relation (u 0) (u 1)) hp.ne'
    (row_denominator_pos u hu p hp).ne'

theorem rowProfile_laplacian (F) (hF : ∀v,0<v→ContDiffAt ℝ ∞ F v)
    (u) (hu : u≠0) (p) (hp : 0<p 2) :
    axisLaplacian (fun q => F (rowHeight u q)) p=
      rowHeight u p ^2*deriv (deriv F) (rowHeight u p)- rowHeight u p *deriv F (rowHeight u p) := by
  have hp2 := rowProfile_axis_derivatives F hF u hu p hp 2
  unfold axisLaplacian
  rw [Fin.sum_univ_three,(rowProfile_axis_derivatives F hF u hu p hp 0).2.deriv,(rowProfile_axis_derivatives F hF u hu p hp 1).2.deriv,hp2.2.deriv,hp2.1.deriv]
  have hE := congrArg (fun r : ℝ => (r:ℂ)) (rowLog_eikonal u hu p hp)
  have hD := congrArg (fun r : ℝ => (r:ℂ)) (show p 2 ^2*(rowLogDD u p 0+rowLogDD u p 1+rowLogDD u p 2)- p 2 *rowLogD u p 2= -2 from heightLog_laplacian _ _ _ _ _ _ _ (complex_row_quadratic_relation (u 0) (u 1)) hp.ne'
      (row_denominator_pos u hu p hp).ne')
  push_cast at hE hD
  linear_combination
    (deriv (deriv F) (rowHeight u p)* rowHeight u p ^2+
      deriv F (rowHeight u p)* rowHeight u p)*hE+
    deriv F (rowHeight u p)* rowHeight u p *hD

lemma axisLaplacian_congr_eventuallyEq (f g) (p)
    (heq : f =ᶠ[𝓝 p] g) : axisLaplacian f p=axisLaplacian g p := by
  have haxis (j : Fin 3) : axisSlice f p j =ᶠ[𝓝 (p j)] axisSlice g p j := heq.comp_tendsto (by simpa  using show Tendsto (Function.update p j) (𝓝 (p j)) (𝓝 (Function.update p j (p j))) from (continuous_axis_update p j).continuousAt)
  unfold axisLaplacian
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun j _ => (haxis j).deriv.deriv_eq)
  · rw [(haxis 2).deriv_eq]

lemma axisLaplacian_const_mul (c) (f) (p) :
    axisLaplacian (fun q => c*f q) p=c*axisLaplacian f p := by
  unfold axisLaplacian
  simp only [Fin.sum_univ_three]
  unfold axisSlice
  simp only [deriv_const_mul_field',deriv_const_mul_field]
  ring

lemma axisLaplacian_finset_sum {ι } (S) (f : ι → SpatialCoordinates → ℂ)
    (hreg : ∀i∈S,∀q,0<q 2→∀j : Fin 3,
      DifferentiableAt ℝ (axisSlice (f i) q j) (q j) ∧
      DifferentiableAt ℝ (deriv (axisSlice (f i) q j)) (q j))
    (p) (hp : 0<p 2) :
    axisLaplacian (fun q => ∑i∈S,f i q) p=∑i∈S,axisLaplacian (f i) p := by
  have hpair (j : Fin 3) :
      deriv (axisSlice (fun q => ∑i∈S,f i q) p j) (p j)=∑i∈S,deriv (axisSlice (f i) p j) (p j) ∧
      deriv (deriv (axisSlice (fun q => ∑i∈S,f i q) p j)) (p j)=
        ∑i∈S,deriv (deriv (axisSlice (f i) p j)) (p j) := by
    have hfirst (x : ℝ) (hx : 0<(Function.update p j x) 2) :
        HasDerivAt (axisSlice (fun q => ∑i∈S,f i q) p j)
          (∑i∈S,deriv (axisSlice (f i) p j) x) x := by
      have hi (i : ι) (hiS : i∈S) : DifferentiableAt ℝ (axisSlice (f i) p j) x := by
        simpa only [axisSlice_update,Function.update_self] using (hreg i hiS _ hx j).1
      convert HasDerivAt.sum (fun i hiS => (hi i hiS).hasDerivAt) using 1
      ext y
      simp only [axisSlice,Finset.sum_apply]
    exact ⟨(hfirst _ (by grind)).deriv,(show HasDerivAt (deriv (axisSlice (fun q => ∑i∈S,f i q) p j)) (∑i∈S,deriv (deriv (axisSlice (f i) p j)) (p j)) (p j) by
        apply (HasDerivAt.sum (fun i hiS => (hreg i hiS p hp j).2.hasDerivAt)).congr_of_eventuallyEq
        filter_upwards [show deriv (axisSlice (fun q => ∑i∈S,f i q) p j) =ᶠ[𝓝 (p j)] fun x => ∑i∈S,deriv (axisSlice (f i) p j) x by
            filter_upwards [show ∀ᶠx in 𝓝 (p j),0<(Function.update p j x) 2 from ((continuous_apply 2).comp (continuous_axis_update p j)).continuousAt.eventually_const_lt
                  (by grind)] with x hx
            exact (hfirst x hx).deriv] with x hx
        simpa  using hx).deriv⟩
  unfold axisLaplacian
  simp_rw [(hpair _).1,(hpair _).2]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,Finset.sum_sub_distrib]
