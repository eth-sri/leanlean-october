module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator

/-! # Interior regularity by the sum-of-squares criterion

For a uniformly elliptic spatial diffusion, the rows of its square root already
span every spatial direction. The corrected drift supplies the time direction:
no brackets beyond the generators are needed. -/

@[expose] public noncomputable section
namespace HypoellipticAleksandrov.Parabolic.Interior
open MeasureTheory Set Filter KineticAleksandrov KineticAleksandrov.Evolution
open scoped MatrixOrder Matrix.Norms.Elementwise

variable {d : ℕ}

/-- Spatial differentiation on space-time. -/
def D (i : Fin d) (f : TimeVelocity d → ℝ) (z : TimeVelocity d) :=
  fderiv ℝ f z (0, PDE.basisVec i)

variable {f g : TimeVelocity d → ℝ}
theorem smoothD (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i) : ContDiff ℝ (⊤ : ℕ∞) (D i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem D_mul (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) i z :
    D i (fun w => f w * g w) z = D i f z * g z + f z * D i g z := by
  simp only [D, fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z),
    add_apply, smul_apply, smul_eq_mul]
  ring

theorem D_sub (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) i z :
    D i (fun w => f w - g w) z = D i f z - D i g z := by
  simp only [D, fderiv_fun_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z),
    sub_apply]

theorem D_sum {F : Fin d → TimeVelocity d → ℝ} (h : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) i z :
    D i (fun w => ∑ j, F j w) z = ∑ j, D i (F j) z := by
  simp only [D, fderiv_fun_sum (fun j _ => (h j).differentiable (by simp) z),
    sum_apply]

/-- The flux and full formal adjoint of the parabolic operator. -/
def flux (A : CoefficientField d) (b : ℝ → PDE.Vec d → PDE.Vec d)
    (φ : TimeVelocity d → ℝ) (j : Fin d) (z : TimeVelocity d) :=
  (∑ i, D i (fun p => φ p * A p.1 p.2 i j) z) - φ z * b z.1 z.2 j

def adj (A : CoefficientField d) (b : ℝ → PDE.Vec d → PDE.Vec d)
    (φ : TimeVelocity d → ℝ) (z : TimeVelocity d) :=
  -timeDerivative φ z + ∑ j, D j (flux A b φ j) z

def Weak (U : Set (TimeVelocity d)) (A : CoefficientField d)
    (b : ℝ → PDE.Vec d → PDE.Vec d) (F u : TimeVelocity d → ℝ) :=
  ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ z in U, u z * adj A b φ z) = ∫ z in U, F z * φ z

variable {A : CoefficientField d} {b : ℝ → PDE.Vec d → PDE.Vec d}
    {φ : TimeVelocity d → ℝ}

theorem smoothEntry (hA : IsSmoothCoefficient A) (i j) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => A z.1 z.2 i j) :=
  (contDiff_apply ℝ ℝ j).comp ((contDiff_apply ℝ (Fin d → ℝ) i).comp hA)

private abbrev E (d : ℕ) := PDE.Vec (d + 1)

private def unpack (d : ℕ) : E d ≃L[ℝ] TimeVelocity d :=
  LinearEquiv.toContinuousLinearEquiv
    { (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).toEquiv with
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

private theorem unpack_apply (x : E d) : unpack d x = (x 0, fun i => x i.succ) := by
  change (x 0, fun i => x ((0 : Fin (d+1)).succAbove i)) = _
  rw [Fin.succAbove_zero]

private theorem unpack_zero : unpack d (PDE.basisVec 0) = (1, 0) := by
  ext <;> simp [unpack_apply, PDE.basisVec]

private theorem unpack_succ (i : Fin d) : unpack d (PDE.basisVec i.succ) = (0, PDE.basisVec i) := by
  ext <;> simp [unpack_apply, PDE.basisVec, Pi.single_apply]

private theorem div_unpack (V : E d → E d) (u : TimeVelocity d → ℝ)
    (v : TimeVelocity d → PDE.Vec d) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => v z i))
    (he : ∀ x, unpack d (V x) = (u (unpack d x), v (unpack d x))) (x) :
    euclideanDivergence V x = timeDerivative u (unpack d x) +
      ∑ i, D i (fun z => v z i) (unpack d x) := by
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := by
    rw [show V = fun x => (unpack d).symm (u (unpack d x), v (unpack d x)) from
      funext fun x => by rw [← he, ContinuousLinearEquiv.symm_apply_apply]]
    exact (unpack d).symm.contDiff.comp ((hu.prodMk (contDiff_pi.mpr hv)).comp (unpack d).contDiff)
  have h (k : Fin (d+1)) (w) (e : ∀ x, V x k = w (unpack d x))
      (hw : ContDiff ℝ (⊤ : ℕ∞) w) :
      fderiv ℝ V x (PDE.basisVec k) k = fderiv ℝ w (unpack d x) (unpack d (PDE.basisVec k)) := by
    have h₁ := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d+1) => ℝ) k).hasFDerivAt.comp x
      (hV.differentiable (by simp) x).hasFDerivAt)
    change HasFDerivAt (fun y => V y k) _ x at h₁
    rw [funext e] at h₁
    exact congrArg (fun q : E d →L[ℝ] ℝ => q (PDE.basisVec k)) (h₁.unique
      ((hw.differentiable (by simp) _).hasFDerivAt.comp x (unpack d).hasFDerivAt))
  unfold euclideanDivergence
  rw [Fin.sum_univ_succ, h 0 u (fun y => congrArg Prod.fst (he y)) hu,
    unpack_zero]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h i.succ (fun p => v p i) (fun y => congrArg (fun p => p.2 i) (he y)) (hv i), unpack_succ]
  rfl

section
variable (β : Fin d → Fin d → TimeVelocity d → ℝ) (b : ℝ → PDE.Vec d → PDE.Vec d)

private def drift (z : TimeVelocity d) (j : Fin d) :=
  b z.1 z.2 j - ∑ k, ∑ i, β k i z * D i (β k j) z

private def fields : Fin (d+1) → E d → E d :=
  Fin.cons (fun x => (unpack d).symm (1, drift β b (unpack d x)))
    (fun k x => (unpack d).symm (0, fun j => β k j (unpack d x)))

private def rowDiv (φ : TimeVelocity d → ℝ) (k : Fin d) (z : TimeVelocity d) :=
  ∑ i, D i (fun p => φ p * β k i p) z

variable (hβ : ∀ k i, ContDiff ℝ (⊤ : ℕ∞) (β k i))
  (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
  (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)

include hβ hb in
private theorem smoothDrift (j : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => drift β b z j) :=
  ((contDiff_apply ℝ ℝ j).comp hb).sub (ContDiff.sum fun k _ =>
    ContDiff.sum fun i _ => (hβ k i).mul (smoothD (hβ k j) i))

include hβ hb in
private theorem smoothFields (k) : ContDiff ℝ (⊤ : ℕ∞) (fields β b k) := by
  cases k using Fin.cases with
  | zero =>
    simp only [fields, Fin.cons_zero]
    exact (unpack d).symm.contDiff.comp ((contDiff_const.prodMk
      (contDiff_pi.mpr (smoothDrift β b hβ hb))).comp (unpack d).contDiff)
  | succ k =>
    simp only [fields, Fin.cons_succ]
    exact (unpack d).symm.contDiff.comp ((contDiff_const.prodMk
      (contDiff_pi.mpr (hβ k))).comp (unpack d).contDiff)

include hβ hφ in
private theorem smoothRowDiv (k) : ContDiff ℝ (⊤ : ℕ∞) (rowDiv β φ k) :=
  ContDiff.sum fun i _ => smoothD (hφ.mul (hβ k i)) i

include hβ hφ in
private theorem rowIdentity (k) (x : E d) :
    euclideanDivergence (fun y => φ (unpack d y) • fields β b k.succ y) x =
      rowDiv β φ k (unpack d x) := by
  rw [div_unpack _ (fun _ => 0) (fun z j => φ z * β k j z) contDiff_const
    (fun j => hφ.mul (hβ k j)) (fun y => by simp [fields, funext_iff])]
  simp [timeDerivative, rowDiv]

include hβ hφ in
private theorem flux_eq
    (he : ∀ z i j, ∑ k, β k i z * β k j z = A z.1 z.2 i j) (j) :
    flux A b φ j = fun z => (∑ k, rowDiv β φ k z * β k j z) - φ z * drift β b z j := by
  funext z
  have h (i) : D i (fun p => φ p * A p.1 p.2 i j) z =
      ∑ k, (D i (fun p => φ p * β k i p) z * β k j z +
        φ z * (β k i z * D i (β k j) z)) := by
    rw [show (fun p : TimeVelocity d => φ p * A p.1 p.2 i j) =
      fun p => ∑ k, φ p * β k i p * β k j p from funext fun p => by
        rw [← he p]; simp [Finset.mul_sum, mul_assoc]]
    rw [D_sum (F := fun k p => φ p * β k i p * β k j p)
      (fun k => (hφ.mul (hβ k i)).mul (hβ k j))]
    exact Finset.sum_congr rfl fun k _ =>
      (D_mul (hφ.mul (hβ k i)) (hβ k j) i z).trans (by simp [mul_assoc])
  simp only [flux, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i k => β k i z * D i (β k j) z)]
  simp only [← Finset.sum_mul, drift, rowDiv]
  ring

include hβ hb hφ in
private theorem adjoint_eq
    (he : ∀ z i j, ∑ k, β k i z * β k j z = A z.1 z.2 i j) x :
    hormanderAdjointTest (fields β b) (fun _ => 0) (φ ∘ unpack d) x =
      adj A b φ (unpack d x) := by
  let z := unpack d x
  have h₀ := div_unpack (fun y => φ (unpack d y) • fields β b 0 y)
    φ (fun p j => φ p * drift β b p j) hφ
    (fun j => hφ.mul (smoothDrift β b hβ hb j)) (fun y => by simp [fields, funext_iff]) x
  have h₁ (k : Fin d) : euclideanDivergence
      (fun y => euclideanDivergence (fun q => φ (unpack d q) • fields β b k.succ q) y •
        fields β b k.succ y) x =
      ∑ j, D j (fun p => rowDiv β φ k p * β k j p) z := by
    simp_rw [rowIdentity β b hβ hφ k]
    exact rowIdentity β b hβ (smoothRowDiv β hβ hφ k) k x
  have hf (j) : D j (flux A b φ j) z =
      (∑ k, D j (fun p => rowDiv β φ k p * β k j p) z) -
        D j (fun p => φ p * drift β b p j) z := by
    have hs (k) := (smoothRowDiv β hβ hφ k).mul (hβ k j)
    rw [flux_eq β b hβ hφ he, D_sub (ContDiff.sum fun k _ => hs k)
      (hφ.mul (smoothDrift β b hβ hb j)), D_sum (F := fun k p => rowDiv β φ k p * β k j p) hs]
  simp only [hormanderAdjointTest, Function.comp_apply, h₀, h₁, zero_mul, add_zero,
    adj, show unpack d x = z from rfl, hf, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun k j => D j (fun p => rowDiv β φ k p * β k j p) z)]
  ring

private theorem span (hpos : ∀ z, (Matrix.of fun k i => β k i z).PosDef) (U : Set (E d)) :
    LieAlgebraSpansOn U (fields β b) := by
  intro x _
  let W := Submodule.span ℝ (range (fun w => LieWord.eval (fields β b) w x))
  have hX (i) : fields β b i x ∈ W := Submodule.subset_span ⟨.generator i, rfl⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, ha⟩ := exists_row_combination (hpos (unpack d x))
    ((unpack d y).2 - (unpack d y).1 • drift β b (unpack d x))
  have e : y = (unpack d y).1 • fields β b 0 x + ∑ k, a k • fields β b k.succ x := by
    apply (unpack d).injective
    ext j
    · simp [map_sum, fields, Prod.fst_sum]
    · simpa [fields, Prod.snd_sum, map_sum, Finset.sum_apply] using (sub_eq_iff_eq_add'.mp (ha j).symm)
  rw [e]
  exact W.add_mem (W.smul_mem _ (hX 0)) (W.sum_mem fun k _ => W.smul_mem _ (hX k.succ))
end

/-- A distributional solution with smooth data has a smooth representative.
This applies to both energy solutions and locally uniform limits. -/
theorem smooth_rep {U : Set (TimeVelocity d)} (hU : IsOpen U)
    {lam} (hl : 0 < lam) (hlo : HasLowerEllipticity lam A)
    (hA : IsSmoothCoefficient A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) (fun z : TimeVelocity d => b z.1 z.2))
    {F u} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hu : IntegrableOn u U) (hw : Weak U A b F u) :
    ∃ w, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[volume.restrict U] w := by
  let β := fun k i z => CFC.sqrt (coefficientAt A z) k i
  have hp (z) : (coefficientAt A z).PosDef := hlo.posDef hl _ _
  have hs :=
    contDiff_sqrt_entry (coefficientAt A) (smoothEntry hA) hp
  have he (z : TimeVelocity d) (i j) : ∑ k, β k i z * β k j z = A z.1 z.2 i j := by
    simpa [Matrix.mul_apply, β, coefficientAt] using congrFun (congrFun
      ((congrArg (· * CFC.sqrt (coefficientAt A z)) ((posDef_sqrt (hp z)).isHermitian.isSymm)).trans
        (CFC.sqrt_mul_sqrt_self (coefficientAt A z) (hp z).posSemidef.nonneg)) i) j
  let e := unpack d
  let V := e ⁻¹' U
  have hm : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hw' : HasWeakHormanderEquation V (fields β b) (fun _ => 0) (F ∘ e) (u ∘ e) := by
    refine ⟨((hm.integrableOn_comp_preimage hem).mpr hu).locallyIntegrableOn,
      (hF.comp e.contDiff).contDiffOn, ?_⟩
    intro ψ hψ hc hsub
    let φ := ψ ∘ e.symm
    have hφ := hψ.comp e.symm.contDiff
    have hφc : HasCompactSupport φ := hc.comp_homeomorph e.toHomeomorph.symm
    have hφU : tsupport φ ⊆ U := by
      intro z hz
      have hz' := hsub (tsupport_comp_subset_preimage ψ e.symm.continuous hz)
      change e (e.symm z) ∈ U at hz'
      simpa using hz'
    have eq : hormanderAdjointTest (fields β b) (fun _ => 0) ψ = adj A b φ ∘ e := by
      funext x
      simpa only [Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.comp_id,
        Function.comp_apply, φ, e] using adjoint_eq β b hs hb hφ he x
    rw [eq, show ψ = φ ∘ e by ext; simp [φ]]
    exact (hm.setIntegral_preimage_emb hem (fun z => u z * adj A b φ z) U).trans
      ((hw φ hφ hφc hφU).trans (hm.setIntegral_preimage_emb hem (fun z => F z * φ z) U).symm)
  obtain ⟨w, hws, heq⟩ := exists_smooth_aeRepresentative_of_hormander (hU.preimage e.continuous)
    _ _ _ _ (fun k => (smoothFields β b hs hb k).contDiffOn)
    (span β b (fun z => posDef_sqrt (hp z)) V) contDiffOn_const hw'
  refine ⟨w ∘ e.symm, hws.comp e.symm.contDiff.contDiffOn (fun z hz =>
    show e (e.symm z) ∈ U by simpa), ?_⟩
  rw [← (hm.restrict_preimage_emb hem U).map_eq, Filter.EventuallyEq, hem.ae_map_iff]
  filter_upwards [heq] with x hx
  simpa using hx

end HypoellipticAleksandrov.Parabolic.Interior
