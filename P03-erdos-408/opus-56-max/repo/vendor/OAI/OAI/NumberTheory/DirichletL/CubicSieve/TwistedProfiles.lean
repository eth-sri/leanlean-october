module

public import OAI.NumberTheory.DirichletL.QuadraticSieve.TruncatedSecondTransfer

@[expose] public noncomputable section

namespace OAI

open MulChar Filter MeasureTheory Real Finset Complex ShortDraftLatticeCount Set

namespace CubicEisenstein

open scoped MatrixGroups

abbrev UpperCoordinates := {p : ℂ × ℝ // 0 < p.2}

def coordinateSection (w : UpperCoordinates)  :=
  upperSection w.1.1 w.1.2 w.2

lemma continuous_coordinate_inverse_operator :
    Continuous (fun w => rowOperator (coordinateSection w)⁻¹) := by
  have hne : ∀ w : UpperCoordinates, (Real.sqrt w.1.2 : ℂ) ≠ 0 := fun w =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w.2).ne'
  apply continuous_clm_apply.mpr
  intro u
  apply continuous_pi
  intro i
  change Continuous (fun w =>
    Matrix.vecMul u (Matrix.adjugate (coordinateSection w : Matrix (Fin 2) (Fin 2) ℂ)) i)
  fun_prop

lemma continuous_coordinate_rowBound :
    Continuous (fun w => rowBound (coordinateSection w)) :=
  continuous_const.mul (continuous_const.add continuous_coordinate_inverse_operator.norm)

lemma coordinate_summable_majorant (C a b) (hC : 0 < C)
    (ha : 2 < a) (hb : 2 < b) :
    ∃ M : CuspCosets → ℝ, Summable M ∧ (∀ x,0 ≤ M x) ∧
      ∀ p : UpperCoordinates × ℂ,
        rowBound (coordinateSection p.1) ≤ C → a ≤ p.2.re → p.2.re ≤ b →
        ∀ x, ‖summand (coordinateSection p.1) p.2 x‖ ≤ M x := by
  let weight (t : ℝ) (x : CuspCosets) :=
    C^(2*t)*‖rowCoordinates (cosetRow x)‖^(-(2*t))
  have hsum (t : ℝ) (ht : 2<t) : Summable (weight t) := ((summable_integer_four_rpow (2*t) (by linarith)).comp_injective (rowCoordinates_injective.comp cosetRow_injective)).mul_left _
  refine ⟨fun x => weight a x + weight b x,(hsum a ha).add (hsum b hb),?_,?_⟩
  · intro x
    positivity
  · intro p hbound hpa hpb x
    apply (show ‖summand (coordinateSection p.1) p.2 x‖ ≤ ‖summand (coordinateSection p.1) (a : ℂ) x‖ + ‖summand (coordinateSection p.1) (b : ℂ) x‖ by
        simp only [norm_summand, Complex.ofReal_re]
        have hq := rowEnergy_pos _ (rowOperator_ne_zero (coordinateSection p.1) _ (embeddedRow_ne_zero x))
        by_cases hq1 : 1 ≤ rowEnergy (rowOperator (coordinateSection p.1) (embeddedRow x))
        · exact (Real.rpow_le_rpow_of_exponent_le hq1 (neg_le_neg hpa)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg hq.le _))
        · exact (Real.rpow_le_rpow_of_exponent_ge hq (le_of_not_ge hq1)
              (neg_le_neg hpb)).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg hq.le _))).trans
    apply add_le_add
    · apply (norm_summand_bound (coordinateSection p.1) a (by positivity) x).trans
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (rowBound_pos _).le hbound (by positivity)) (by positivity)
    · apply (norm_summand_bound (coordinateSection p.1) b (by positivity) x).trans
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (rowBound_pos _).le hbound (by positivity)) (by positivity)

theorem upperEisenstein_joint_continuousAt (p : UpperCoordinates × ℂ)
    (hp : 2 < p.2.re) :
    ContinuousAt (fun q : UpperCoordinates × ℂ =>
      upperEisenstein q.1.1.1 q.1.1.2 q.1.2 q.2) p :=
  by
      let a : ℝ := (2+p.2.re)/2
      let b : ℝ := p.2.re+1
      let C : ℝ := rowBound (coordinateSection p.1)+1
      let region : Set (UpperCoordinates × ℂ) := {q |
        rowBound (coordinateSection q.1) < C ∧ a < q.2.re ∧ q.2.re < b}
      obtain ⟨M,hM,hMnonneg,hbound⟩ := coordinate_summable_majorant C a b (by
          linarith [rowBound_pos (coordinateSection p.1)]) (by grind) (by linarith)
      have hmem : p ∈ region := by
        grind
      exact ((show ContinuousOn (fun q : UpperCoordinates × ℂ => ∑' x : CuspCosets, summand (coordinateSection q.1) q.2 x) region by
          apply continuousOn_tsum (fun x => (show Continuous (fun p : UpperCoordinates × ℂ => summand (coordinateSection p.1) p.2 x) by
              simp only [coordinateSection,summand_upperSection]
              apply continuous_const.mul
              apply Continuous.cpow
              · apply Complex.continuous_ofReal.comp
                apply (show Continuous (fun p : UpperCoordinates × ℂ => p.1.1.2) by fun_prop).div
                · unfold heightDenominator
                  fun_prop
                · intro p
                  exact (heightDenominator_pos _ _ p.1.2 _ (embeddedRow_ne_zero x)).ne'
              · exact continuous_snd
              · intro p
                exact Complex.ofReal_mem_slitPlane.mpr (div_pos p.1.2
                  (heightDenominator_pos _ _ p.1.2 _ (embeddedRow_ne_zero x)))).continuousOn) hM
          intro x q hq
          grind) p hmem).continuousAt ((show IsOpen region by
          exact (isOpen_lt (continuous_coordinate_rowBound.comp continuous_fst) continuous_const).inter
            ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
              (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const))).mem_nhds hmem)

end CubicEisenstein

namespace CubicEisenstein

section
variable (s : ℂ)

def logRatioPower (v q)  :=
  Complex.exp (s * (Real.log v - Real.log q : ℝ))

lemma logRatioPower_eq_cpow {v q } (hv : 0<v) (hq : 0<q) :
    logRatioPower s v q = (v/q : ℝ) ^s := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hv hq).ne'),
    ← Complex.ofReal_log (div_pos hv hq).le, Real.log_div hv.ne' hq.ne']
  unfold logRatioPower
  congr 1
  ring

end

lemma hasDerivAt_logRatioPower (s) {f g : ℝ → ℝ} {x f' g' }
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (hf0 : f x ≠ 0) (hg0 : g x ≠ 0) :
    HasDerivAt (fun t => logRatioPower s (f t) (g t))
      (logRatioPower s (f x) (g x) * s * (f'/f x-g'/g x : ℝ)) x := by
  convert (((hf.log hf0).sub (hg.log hg0)).ofReal_comp.const_mul s).cexp using 1 <;>
    dsimp [logRatioPower] ; ring

lemma hasDerivAt_deriv_logRatioPower (s) (f g df dg : ℝ → ℝ) (x ddf ddg)
    (hf : ∀t, HasDerivAt f (df t) t) (hg : ∀t, HasDerivAt g (dg t) t)
    (hdf : HasDerivAt df ddf x) (hdg : HasDerivAt dg ddg x)
    (hf0 : f x ≠ 0) (hg0 : g x ≠ 0) :
    HasDerivAt (deriv (fun t => logRatioPower s (f t) (g t)))
      (logRatioPower s (f x) (g x) *
        (s^2 * (df x/f x-dg x/g x : ℝ) ^2 +
         s * ((ddf*f x-df x*df x)/ f x ^2 -
           (ddg*g x-dg x*dg x)/ g x ^2 : ℝ))) x := by
  apply HasDerivAt.congr_of_eventuallyEq _ (by
      filter_upwards [((hf x).continuousAt.eventually_ne hf0).and ((hg x).continuousAt.eventually_ne hg0)] with t ht
      exact (hasDerivAt_logRatioPower s (hf t) (hg t) ht.1 ht.2).deriv)
  convert ((hasDerivAt_logRatioPower s (hf x) (hg x) hf0 hg0).mul_const s).mul (((hdf.div (hf x) hf0).sub (hdg.div (hg x) hg0)).ofReal_comp) using 1 ;
    simp only [Pi.sub_apply,Pi.div_apply] ; ring

section
variable (A B C D x y v : ℝ)

def quadraticHeightDenominator  :=
  A*(x^2+y^2+v^2)+2*(B*x+C*y)+D

lemma quadraticHeightDenominator_hasDerivAt_x :
    HasDerivAt (fun t => quadraticHeightDenominator A B C D t y v)
      (2*(A*x+B)) x := by
  convert (((((hasDerivAt_id x).pow 2).add_const (y^2)).add_const (v^2)).const_mul A).add
    ((((hasDerivAt_id x).const_mul B).add_const (C*y)).const_mul 2) |>.add_const D using 1 <;>
    dsimp [quadraticHeightDenominator] ; ring

lemma quadraticHeightDenominator_hasDerivAt_y :
    HasDerivAt (fun t => quadraticHeightDenominator A B C D x t v)
      (2*(A*y+C)) y := by
  convert (((((hasDerivAt_id y).pow 2).const_add (x^2)).add_const (v^2)).const_mul A).add
    ((((hasDerivAt_id y).const_mul C).const_add (B*x)).const_mul 2) |>.add_const D using 1 <;>
    dsimp [quadraticHeightDenominator] ; ring

lemma quadraticHeightDenominator_hasDerivAt_v :
    HasDerivAt (fun t => quadraticHeightDenominator A B C D x y t)
      (2*A*v) v := by
  convert ((((hasDerivAt_id v).pow 2).const_add (x^2+y^2)).const_mul A).add_const
    (2*(B*x+C*y)+D) using 1 <;> dsimp [quadraticHeightDenominator] <;> ring_nf

end

def spatialHeightPower (s) (A B C D x y v)  :=
  logRatioPower s v (quadraticHeightDenominator A B C D x y v)

section
variable (A B C D x y v : ℝ)

def heightLogDx  :=
  -(2*(A*x+B)/quadraticHeightDenominator A B C D x y v)

def heightLogDy  :=
  -(2*(A*y+C)/quadraticHeightDenominator A B C D x y v)

def heightLogDv  :=
  1/v - 2*A*v/quadraticHeightDenominator A B C D x y v

def heightLogDxx  :=
  -((2*A*quadraticHeightDenominator A B C D x y v -
    2*(A*x+B) *(2*(A*x+B)))/ quadraticHeightDenominator A B C D x y v ^2)

def heightLogDyy  :=
  -((2*A*quadraticHeightDenominator A B C D x y v -
    2*(A*y+C) *(2*(A*y+C)))/ quadraticHeightDenominator A B C D x y v ^2)

def heightLogDvv  :=
  -(1/v^2) - (2*A*quadraticHeightDenominator A B C D x y v -
    2*A*v *(2*A*v))/ quadraticHeightDenominator A B C D x y v ^2

section
variable (hrel : A*D=B^2+C^2)
include hrel

lemma quadraticHeight_gradient_square :
    (A*x+B)^2 + (A*y+C)^2 + (A*v)^2 =
      A*quadraticHeightDenominator A B C D x y v := by
  unfold quadraticHeightDenominator
  grind

section
variable (hv : v≠0) (hq : quadraticHeightDenominator A B C D x y v≠0)
include hv hq

lemma heightLog_eikonal :
    v^2 * (heightLogDx A B C D x y v ^2 +
      heightLogDy A B C D x y v ^2 + heightLogDv A B C D x y v ^2) = 1 := by
  calc
    _ = 1 + 4*v^2/ quadraticHeightDenominator A B C D x y v ^2 *
        ((A*x+B)^2+(A*y+C)^2+(A*v)^2 - A*quadraticHeightDenominator A B C D x y v) := by
      unfold heightLogDx heightLogDy heightLogDv
      grind
    _ = 1 := by grind [quadraticHeight_gradient_square]

lemma heightLog_laplacian :
    v^2 * (heightLogDxx A B C D x y v +
      heightLogDyy A B C D x y v + heightLogDvv A B C D x y v) -
      v*heightLogDv A B C D x y v = -2 := by
  calc
    _ = -2 + 4*v^2/ quadraticHeightDenominator A B C D x y v ^2 *
        ((A*x+B)^2+(A*y+C)^2+(A*v)^2 - A*quadraticHeightDenominator A B C D x y v) := by
      unfold heightLogDxx heightLogDyy heightLogDvv heightLogDv
      grind
    _ = _ := by grind [quadraticHeight_gradient_square]

end

end

end

def hyperbolicLaplacian (f : ℝ → ℝ → ℝ → ℂ) (x y v)  :=
  v ^2 * (deriv (deriv (fun t => f t y v)) x +
    deriv (deriv (fun t => f x t v)) y + deriv (deriv (f x y)) v) -
    v *deriv (f x y) v

theorem spatialHeightPower_eigenfunction (s) (A B C D x y v)
    (hrel : A*D=B^2+C^2) (hv : v≠0)
    (hq : quadraticHeightDenominator A B C D x y v≠0) :
    hyperbolicLaplacian (spatialHeightPower s A B C D) x y v =
      s*(s-2)*spatialHeightPower s A B C D x y v := by
  have he : v^2 * (heightLogDx A B C D x y v ^2 +
      heightLogDy A B C D x y v ^2 + (heightLogDv A B C D x y v : ℂ)^2) = 1 := by
    exact_mod_cast heightLog_eikonal A B C D x y v hrel hv hq
  have hl : (v:ℂ)^2 * (heightLogDxx A B C D x y v +
      heightLogDyy A B C D x y v + heightLogDvv A B C D x y v) -
      (v:ℂ)*(heightLogDv A B C D x y v : ℂ) = -2 := by
    exact_mod_cast heightLog_laplacian A B C D x y v hrel hv hq
  unfold hyperbolicLaplacian
  rw [show deriv (deriv (fun t => spatialHeightPower s A B C D t y v)) x = spatialHeightPower s A B C D x y v * (s^2*(heightLogDx A B C D x y v : ℂ)^2 + s*(heightLogDxx A B C D x y v : ℂ)) by
      have h := hasDerivAt_deriv_logRatioPower s (fun _ => v)
        (fun t => quadraticHeightDenominator A B C D t y v) (fun _ => 0)
        (fun t => 2*(A*t+B)) x 0 (2*A)
        (fun t => hasDerivAt_const t v)
        (fun t => quadraticHeightDenominator_hasDerivAt_x A B C D t y v)
        (hasDerivAt_const x 0) (by simpa  using ((hasDerivAt_id x).const_mul A |>.add_const B).const_mul 2)
        hv hq
      simpa only [spatialHeightPower,heightLogDx,heightLogDxx,zero_div,zero_sub,zero_mul,sub_zero] using h.deriv,
    show deriv (deriv (fun t => spatialHeightPower s A B C D x t v)) y = spatialHeightPower s A B C D x y v * (s^2*(heightLogDy A B C D x y v : ℂ)^2 + s*(heightLogDyy A B C D x y v : ℂ)) by
        have h := hasDerivAt_deriv_logRatioPower s (fun _ => v)
          (fun t => quadraticHeightDenominator A B C D x t v) (fun _ => 0)
          (fun t => 2*(A*t+C)) y 0 (2*A)
          (fun t => hasDerivAt_const t v)
          (fun t => quadraticHeightDenominator_hasDerivAt_y A B C D x t v)
          (hasDerivAt_const y 0) (by simpa  using ((hasDerivAt_id y).const_mul A |>.add_const C).const_mul 2)
          hv hq
        simpa only [spatialHeightPower,heightLogDy,heightLogDyy,zero_div,zero_sub,zero_mul,sub_zero] using h.deriv,
    show deriv (deriv (spatialHeightPower s A B C D x y)) v = spatialHeightPower s A B C D x y v * (s^2*(heightLogDv A B C D x y v : ℂ)^2 + s*(heightLogDvv A B C D x y v : ℂ)) by
        change deriv (deriv (fun t => logRatioPower s t
          (quadraticHeightDenominator A B C D x y t))) v = _
        simpa only [spatialHeightPower,heightLogDv,heightLogDvv,zero_mul,zero_sub,one_mul,neg_div] using (hasDerivAt_deriv_logRatioPower s (fun t => t)
              _ (fun _ => 1)
              (fun t => 2*A*t) v 0 (2*A)
              hasDerivAt_id
              (quadraticHeightDenominator_hasDerivAt_v A B C D x y)
              (hasDerivAt_const v 1) (by simpa  using (hasDerivAt_id v).const_mul (2*A))
              hv hq).deriv,
    show deriv (spatialHeightPower s A B C D x y) v = spatialHeightPower s A B C D x y v * s * (heightLogDv A B C D x y v : ℂ) from (hasDerivAt_logRatioPower s (hasDerivAt_id v)
        (quadraticHeightDenominator_hasDerivAt_v A B C D x y v) hv hq).deriv]
  grind

lemma complex_row_quadratic_relation (c d) :
    Complex.normSq c * Complex.normSq d = (c*star d).re^2 + (-(c*star d).im)^2 := by
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.star_def,
    Complex.conj_re,Complex.conj_im]
  ring

lemma heightDenominator_eq_quadratic (u) (x y v : ℝ) :
    heightDenominator ((x:ℂ)+(y:ℂ)*Complex.I) v u =
      quadraticHeightDenominator (Complex.normSq (u 0)) ((u 0*star (u 1)).re)
        (-(u 0*star (u 1)).im) (Complex.normSq (u 1)) x y v := by
  unfold heightDenominator quadraticHeightDenominator
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

def actualHeightPower (s : ℂ) (u) (x y v : ℝ)  :=
  (transformedHeight (x + y *Complex.I) v u : ℂ)^s

lemma hyperbolicLaplacian_const_mul (c) (f) (x y v) :
    hyperbolicLaplacian (fun x y v => c*f x y v) x y v =
      c*hyperbolicLaplacian f x y v := by
  unfold hyperbolicLaplacian
  simp only [deriv_const_mul_field',deriv_const_mul_field]
  ring

lemma eigenfunction_summand_eq_actual_series (s) (r)
    (x y v) (hv : 0<v) :
    (cosetCharacter r)⁻¹ * actualHeightPower s (embeddedRow r) x y v =
      summand (upperSection (x + y *Complex.I) v hv) s r := by
  rw [summand_upperSection]
  rfl
