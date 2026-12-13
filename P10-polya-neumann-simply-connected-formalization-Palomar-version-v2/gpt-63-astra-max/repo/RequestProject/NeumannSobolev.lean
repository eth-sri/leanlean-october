module

public import RequestProject.ReconTrace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# A form core for the variational bound

It suffices to produce *trial spaces* in H¹. We use just the completion
of smooth restrictions in the graph norm. Every element has a weak
gradient, and there is no need for an extension or density theorem on Ω.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace PolyaNeumann

/-- Value and both weak derivatives, with the Hilbert sum norm. -/
abbrev H1Jet (Ω : Set ℂ) := PiLp 2 (fun _ : Fin 3 => L2 Ω)

/-- The smooth functions used to construct the trace are compactly supported
in the whole plane; they need not vanish on the boundary of the domain. -/
def smoothTraceTests : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | TestFunction univ f}
  zero_mem' := by
    refine ⟨contDiff_const, ?_, subset_univ _⟩
    exact HasCompactSupport.zero
  add_mem' := fun hf hg => hf.add hg
  smul_mem' := fun c f hf => by
    change TestFunction univ (fun z => c * f z)
    exact hf.const_mul c

instance smoothTraceTestsCoeFun : CoeFun smoothTraceTests (fun _ => ℂ → ℂ) :=
  ⟨fun f => f.1⟩

lemma smoothTraceTests_memLp (Ω : Set ℂ) (f : smoothTraceTests) :
    MemLp (f : ℂ → ℂ) 2 (volume.restrict Ω) :=
  f.property.memLp' 2

lemma smoothTraceTests_memLp_deriv (Ω : Set ℂ) (f : smoothTraceTests)
    (i : Fin 2) : MemLp (fun z => fderiv ℝ (f : ℂ → ℂ) z (coordDir i)) 2
      (volume.restrict Ω) :=
  (f.property.dirD (coordDir i)).memLp' 2


/-- A smooth function can be cut off without changing any of its jets on Ω̄. -/
theorem smooth_cut {Ω : Set ℂ} (hb : Bornology.IsBounded Ω) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ∃ f : smoothTraceTests, ∀ z ∈ closure Ω, (f : ℂ → ℂ) =ᶠ[𝓝 z] φ := by
  obtain ⟨R,hR⟩ := hb.closure.subset_ball (0:ℂ)
  obtain ⟨χ,hχ,hc,h1⟩ := exists_cutoff_one_on_ball (max R 1) (by positivity)
  refine ⟨⟨fun z => (χ z : ℂ)*φ z, (Complex.ofRealCLM.contDiff.comp hχ).mul hφ,
    (hc.comp_left Complex.ofReal_zero).mul_right, subset_univ _⟩, fun z hz => ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (hR hz)] with w hw
  rw [h1 _ (Metric.ball_subset_closedBall (Metric.ball_subset_ball (le_max_left _ _) hw)),
    Complex.ofReal_one,one_mul]

lemma TestFunction.lipschitz {Ω : Set ℂ} {f : ℂ → ℂ} (hf : TestFunction Ω f) : ∃ K, LipschitzWith K f :=
  ContDiff.lipschitzWith_of_hasCompactSupport hf.2.1 hf.1 (by simp)

def smoothJet (Ω : Set ℂ) : smoothTraceTests →ₗ[ℂ] H1Jet Ω where
  toFun f := WithLp.toLp 2 (Fin.cons ((smoothTraceTests_memLp Ω f).toLp _)
    (fun i => (smoothTraceTests_memLp_deriv Ω f i).toLp _))
  map_add' f g := by
    apply PiLp.ext; intro i; induction i using Fin.cases with
    | zero => exact MemLp.toLp_add (smoothTraceTests_memLp Ω f) (smoothTraceTests_memLp Ω g)
    | succ i =>
      change (smoothTraceTests_memLp_deriv Ω (f+g) i).toLp _ =
        (smoothTraceTests_memLp_deriv Ω f i).toLp _ + (smoothTraceTests_memLp_deriv Ω g i).toLp _
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show ((f+g : smoothTraceTests) : ℂ → ℂ) = (f : ℂ → ℂ) + g from rfl,
        fderiv_add (f.property.1.differentiable (by simp) x) (g.property.1.differentiable (by simp) x)]
      rfl
  map_smul' c f := by
    apply PiLp.ext; intro i; induction i using Fin.cases with
    | zero => exact MemLp.toLp_const_smul c (smoothTraceTests_memLp Ω f)
    | succ i =>
      change (smoothTraceTests_memLp_deriv Ω (c • f) i).toLp _ =
        c • (smoothTraceTests_memLp_deriv Ω f i).toLp _
      rw [← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [show ((c • f : smoothTraceTests) : ℂ → ℂ) = c • (f : ℂ → ℂ) from rfl,
        fderiv_const_smul (f.property.1.differentiable (by simp) x)]
      rfl

abbrev NeumannH1 (Ω : Set ℂ) := (smoothJet Ω).range.topologicalClosure

instance (Ω : Set ℂ) : CompleteSpace (NeumannH1 Ω) :=
  (smoothJet Ω).range.isClosed_topologicalClosure.completeSpace_coe

def h1Value (Ω : Set ℂ) : NeumannH1 Ω →L[ℂ] L2 Ω :=
  (PiLp.proj 2 (fun _ : Fin 3 => L2 Ω) 0).comp (NeumannH1 Ω).subtypeL

def h1Gradient (Ω : Set ℂ) (i : Fin 2) : NeumannH1 Ω →L[ℂ] L2 Ω :=
  (PiLp.proj 2 (fun _ : Fin 3 => L2 Ω) i.succ).comp (NeumannH1 Ω).subtypeL

def smoothTraceH1 (Ω : Set ℂ) : smoothTraceTests →ₗ[ℂ] NeumannH1 Ω :=
  (smoothJet Ω).codRestrict _ fun f => subset_closure (Set.mem_range_self f)

theorem dense_smooth (Ω : Set ℂ) : DenseRange (smoothTraceH1 Ω) :=
  ((denseRange_inclusion_iff subset_closure).2 subset_rfl).comp
    (Set.rangeFactorization_surjective (f := smoothJet Ω)).denseRange (continuous_inclusion _)

@[simp] theorem h1Value_smoothTraceH1 (Ω : Set ℂ) (f : smoothTraceTests) :
    h1Value Ω (smoothTraceH1 Ω f) =
      (smoothTraceTests_memLp Ω f).toLp (f : ℂ → ℂ) := rfl

@[simp] theorem h1Gradient_smoothTraceH1 (Ω : Set ℂ) (f : smoothTraceTests) (i : Fin 2) :
    h1Gradient Ω i (smoothTraceH1 Ω f) =
      (smoothTraceTests_memLp_deriv Ω f i).toLp
        (fun z => fderiv ℝ (f : ℂ → ℂ) z (coordDir i)) := rfl

lemma inner_conj_test_toLp {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφ : TestFunction univ φ) (u : L2 Ω) :
    ⟪(hφ.conj.memLp' 2).toLp (fun z => conj (φ z)), u⟫_ℂ =
      ∫ z in Ω, u z * φ z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hφ.conj.memLp' 2 (μ := volume.restrict Ω)).coeFn_toLp] with z hz
  simp only [RCLike.inner_apply, hz, Complex.conj_conj]

theorem h1Value_weakGradient (Ω : Set ℂ) (u : NeumannH1 Ω) :
    IsWeakGradient Ω (h1Value Ω u) (fun i => h1Gradient Ω i u) := by
  intro φ hφ i
  change (∫ z in Ω, h1Value Ω u z * dirD φ (coordDir i) z) = -∫ z in Ω, h1Gradient Ω i u z * φ z
  rw [← inner_conj_test_toLp (hφ.dirD _).univ', ← inner_conj_test_toLp hφ.univ']
  refine (dense_smooth Ω).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
  rw [inner_conj_test_toLp (hφ.dirD _).univ', inner_conj_test_toLp hφ.univ', h1Value_smoothTraceH1, h1Gradient_smoothTraceH1]
  erw [integral_congr_ae (((smoothTraceTests_memLp Ω f).coeFn_toLp).mul (EventuallyEq.refl _ (dirD φ (coordDir i)))),
    integral_congr_ae (((smoothTraceTests_memLp_deriv Ω f i).coeFn_toLp).mul (EventuallyEq.refl _ φ))]
  simp only [Pi.mul_apply]
  have hout : ∀ w ∉ Ω, w ∉ tsupport φ := fun w hw h => hw (hφ.2.2 h)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      simp [dirD, fderiv_of_notMem_tsupport (𝕜 := ℝ) (hout w hw)]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
      simp [image_eq_zero_of_notMem_tsupport (hout w hw)])]
  exact smooth_ibp f.property.1 hφ _

theorem h1Value_injective {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    Function.Injective (h1Value Ω) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  apply Subtype.ext
  apply PiLp.ext
  intro i
  refine Fin.cases hu (fun i => ?_) i
  let g := h1Gradient Ω i u
  have h0 := ae_eq_zero_of_integral_mul_test hΩ (locallyIntegrable_indicator_L2 hΩ.measurableSet g)
    (fun φ hφ => by
      simp_rw [← indicator_mul_left]
      rw [integral_indicator hΩ.measurableSet]
      have h := h1Value_weakGradient Ω u φ hφ i
      rw [hu] at h
      unfold g; erw [← neg_eq_zero, ← h]
      exact integral_eq_zero_of_ae ((Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).mono
        fun z hz => mul_eq_zero_of_left hz _))
  apply Lp.ext
  filter_upwards [h0, Lp.coeFn_zero ℂ 2 (volume.restrict Ω), ae_restrict_mem hΩ.measurableSet]
    with w hw hz hwΩ
  rw [indicator_of_mem hwΩ] at hw
  exact hw.trans hz.symm

theorem h1_inner (Ω : Set ℂ) (u v : NeumannH1 Ω) :
    ⟪u, v⟫_ℂ = ⟪h1Value Ω u, h1Value Ω v⟫_ℂ +
      ∑ i, ⟪h1Gradient Ω i u, h1Gradient Ω i v⟫_ℂ := by
  change ⟪(u : H1Jet Ω), (v : H1Jet Ω)⟫_ℂ = _
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  rfl

theorem h1_norm_sq (Ω : Set ℂ) (u : NeumannH1 Ω) :
    ‖u‖ ^ 2 = ‖h1Value Ω u‖ ^ 2 + ∑ i, ‖h1Gradient Ω i u‖ ^ 2 := by
  have h := h1_inner Ω u u
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact Complex.ofReal_injective (by push_cast; exact h)

end PolyaNeumann
end
