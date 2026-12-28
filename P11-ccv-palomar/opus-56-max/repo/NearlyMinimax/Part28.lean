module

public import Mathlib
public import NearlyMinimax.PaperGoals
public import NearlyMinimax.Part06
public import NearlyMinimax.Part07
public import NearlyMinimax.Part27
public import RoughRegime.Part01

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace NearlyMinimax.LiftL2
section
attribute [local instance] Classical.propDecidable
section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrable independent factors have an integrable finite product. -/
theorem independent_finset_product_integrable [IsProbabilityMeasure μ]
     [DecidableEq ι] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hint : ∀ i, Integrable (Y i) μ) (s) :
    Integrable (fun ω => ∏ i ∈ s, Y i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpfun : ∏ j ∈ s, Y j = fun ω => ∏ j ∈ s, Y j ω := by
      funext ω
      simp
    have hprod := (hind.indepFun_finsetProd_of_notMem hmeas hi).symm.integrable_mul
      (hint i) (by measurability)
    measurability

/-- The product of independent `L²` factors remains in `L²`. Independence
prevents the need for higher moments as the number of factors grows. -/
theorem independent_finset_product_memLp_two [IsProbabilityMeasure μ]
     [DecidableEq ι] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hL2 : ∀ i, MemLp (Y i) 2 μ) (s) :
    MemLp (fun ω => ∏ i ∈ s, Y i ω) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (by fun_prop)).2
  have hsqind : iIndepFun (fun i ω => Y i ω ^ 2) μ :=
    hind.comp (fun _ => fun y => y ^ 2) (by fun_prop)
  simpa [Finset.prod_pow] using independent_finset_product_integrable hsqind
    (by fun_prop) (fun i => (hL2 i).integrable_sq) s

/-- A coordinate monomial uses one square-integrable coordinate from each
of distinct independent observations. -/
theorem coordinate_monomial_memLp_two [IsProbabilityMeasure μ]
     (e : Fin r ↪ Fin n) (σ : Fin r → Fin p)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (fun ω => ∏ i, X (e i) ω (σ i)) 2 μ := by
  have heind := hind.precomp e.injective
  exact independent_finset_product_memLp_two (heind.comp (fun i => fun v => v (σ i))
      (by fun_prop))
    (by fun_prop)
    (by tauto) Finset.univ

/-- Products of two coordinate monomials are integrable even when their
observation index sets overlap: each observation contributes at most twice. -/
theorem coordinate_monomial_pair_integrable [IsProbabilityMeasure μ]
     (e : Fin r ↪ Fin n) (f : Fin t ↪ Fin n)
    (σ : Fin r → Fin p) (τ : Fin t → Fin p)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    Integrable (fun ω => (∏ i, X (e i) ω (σ i)) *
      ∏ i, X (f i) ω (τ i)) μ := ((coordinate_monomial_memLp_two e σ X hind hmeas hL2).integrable_mul
      (coordinate_monomial_memLp_two f τ X hind hmeas hL2)).congr
    (Filter.Eventually.of_forall fun ω => rfl)

/-- A centered coordinate used at just one observation slot annihilates the
whole expectation. Pair integrability is provided by the previous theorem. -/
theorem coordinate_product_integral_eq_zero [IsProbabilityMeasure μ]
     [Fintype A]
    (s : A → Fin n) (σ : A → Fin p) (X : Fin n → Ω → Fin p → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0)
    (k) (hk : ∀ i, s i = s k → i = k) :
    ∫ ω, ∏ i, X (s i) ω (σ i) ∂μ = 0 := by
  classical
  rw [(by
    classical
    let F : Fin n → (Fin p → ℝ) → ℝ := fun j v => ∏ i : A with s i = j, v (σ i)
    have hF : ∀ j, Measurable (F j) := by fun_prop
    have hfun : (fun ω => ∏ i, X (s i) ω (σ i)) =
        fun ω => ∏ j, F j (X j ω) := by
      funext ω
      rw [← Finset.prod_fiberwise _ s
        _]
      apply Finset.prod_congr rfl
      intro j _
      apply Finset.prod_congr rfl
      grind
    rw [hfun]
    exact (hind.comp F hF).integral_fun_prod_eq_prod_integral
      (by fun_prop) : ∫ ω, ∏ i, X (s i) ω (σ i) ∂μ =
    ∏ j : Fin n, ∫ ω, ∏ i : A with s i = j, X j ω (σ i) ∂μ)]
  apply Finset.prod_eq_zero (Finset.mem_univ (s k))
  have hfilter : Finset.univ.filter fun i => s i = s k = {k} := by
    grind
  simp_all

/-- Finite coordinate expansion of any multilinear map. -/
theorem multilinear_coordinate_expansion
    (H : MultilinearMap ℝ _ ℝ)
    (v : Fin r → Fin p → ℝ) :
    H v = ∑ σ : Fin r → Fin p,
      H (fun i => Pi.single (σ i) 1) * ∏ i, v i (σ i) := by
  classical
  have hv : v = fun i => ∑ a : Fin p, v i a • Pi.single a 1 := by
    funext i a
    simp [Pi.single_apply]
  calc
    _ = _ := congrArg H hv
    _ = _ := H.map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [H.map_smul_univ]
      ring

/-- A multilinear kernel applied to distinct independent `L²` observations
is itself square integrable, with no pointwise bound on the observations. -/
theorem multilinear_kernel_memLp_two [IsProbabilityMeasure μ]
     (H : MultilinearMap ℝ _ ℝ)
    (e : Fin r ↪ Fin n) (X : Fin n → Ω → Fin p → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (fun ω => H fun i => X (e i) ω) 2 μ := by
  have hexp : (fun ω => H fun i => X (e i) ω) =
      fun ω => ∑ σ : Fin r → Fin p,
        H (fun i => Pi.single (σ i) 1) * ∏ i, X (e i) ω (σ i) := by
    funext ω
    exact multilinear_coordinate_expansion H _
  rw [hexp]
  exact memLp_finsetSum Finset.univ fun σ _ =>
    (coordinate_monomial_memLp_two e σ X hind hmeas hL2).const_mul _

/-- Two such kernels have an integrable product, including all possible
index overlaps. This discharges the integrability needed to expand covariance. -/
theorem multilinear_kernel_pair_integrable [IsProbabilityMeasure μ]
    (H G : MultilinearMap ℝ _ ℝ)
    (e : Fin r ↪ Fin n) (f : Fin t ↪ Fin n)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    Integrable (fun ω => H (fun i => X (e i) ω) * G fun i => X (f i) ω) μ := ((multilinear_kernel_memLp_two H e X hind hmeas hL2).integrable_mul
      (multilinear_kernel_memLp_two G f X hind hmeas hL2)).congr
    (Filter.Eventually.of_forall fun ω => rfl)

/-- Exact orthogonality of degenerate kernels on different observation sets,
with genuine finite second moments in place of pointwise boundedness. -/
theorem multilinear_kernel_pair_integral_eq_zero_left [IsProbabilityMeasure μ]
    (H G : MultilinearMap ℝ _ ℝ)
    (e : Fin r ↪ Fin n) (f : Fin t ↪ Fin n)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0)
    (k) (hk : e k ∉ Set.range f) :
    ∫ ω, H (fun i => X (e i) ω) * G fun i => X (f i) ω ∂μ = 0 := by
  classical
  have hexp ω : H (fun i => (fun j => X j ω) (e i)) * G (fun i => (fun j => X j ω) (f i)) =
    ∑ σ : Fin r → Fin p, ∑ τ : Fin t → Fin p,
      H (fun i => Pi.single (σ i) 1) * G (fun i => Pi.single (τ i) 1) *
      ((∏ i, (fun j => X j ω) (e i) (σ i)) * ∏ i, (fun j => X j ω) (f i) (τ i)) := by
    classical
    rw [multilinear_coordinate_expansion H, multilinear_coordinate_expansion G,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.mul_sum]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro σ _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro τ _
      rw [integral_const_mul,
        (by
          have h := coordinate_product_integral_eq_zero (Sum.elim e f) (Sum.elim σ τ)
            X hind hmeas hmean (Sum.inl k) (by grind)
          simp_all : ∫ ω, (∏ i, X (e i) ω (σ i)) * ∏ i, X (f i) ω (τ i) ∂μ = 0),
        mul_zero]
    · intro τ _
      exact (coordinate_monomial_pair_integrable e f σ τ X hind hmeas hL2).const_mul _
  · intro σ _
    exact integrable_finsetSum _ fun τ _ =>
      (coordinate_monomial_pair_integrable e f σ τ X hind hmeas hL2).const_mul _

/-- Ordered distinct-observation kernel sum. -/
def kernelSum
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  fun ω => ∑ e : Fin r ↪ Fin n, H fun i => X (e i) ω

/-- Distinct-observation kernel sums are genuinely square integrable. -/
theorem kernelSum_memLp_two [IsProbabilityMeasure μ]
     (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (kernelSum H X) 2 μ :=
  memLp_finsetSum Finset.univ fun e _ => multilinear_kernel_memLp_two H e X hind hmeas hL2

/-- Positive-order kernel sums have mean zero. -/
theorem kernelSum_integral_eq_zero [IsProbabilityMeasure μ]
     (hr : 0 < r)
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    ∫ ω, kernelSum H X ω ∂μ = 0 := by
  unfold kernelSum
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun e _ => (by
    have hexp ω := multilinear_coordinate_expansion H fun i => X (e i) ω
    simp_rw [hexp]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro σ _
      rw [integral_const_mul,
        coordinate_product_integral_eq_zero e σ X hind hmeas hmean ⟨0, hr⟩
          (by simp), mul_zero]
    · intro σ _
      exact ((coordinate_monomial_memLp_two e σ X hind hmeas hL2).integrable
        (by norm_num)).const_mul _)
  · exact fun e _ => (multilinear_kernel_memLp_two H e X hind hmeas hL2).integrable
      (by norm_num)

/-- Exact covariance expansion into the pairs with equal observation ranges.
This is the probabilistic foundation of the factorial-lift variance identity. -/
theorem kernelSum_covariance_same_range [IsProbabilityMeasure μ]
     (hr : 0 < r) (ht : 0 < t)
    (H G)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    covariance (kernelSum H X) (kernelSum G X) μ =
      ∑ e : Fin r ↪ Fin n, ∑ f : Fin t ↪ Fin n with Set.range e.toFun = Set.range f.toFun,
        ∫ ω, H (fun i => X (e i) ω) * G fun i => X (f i) ω ∂μ := by
  classical
  unfold covariance
  rw [kernelSum_integral_eq_zero hr H X hind hmeas hL2 hmean,
    kernelSum_integral_eq_zero ht G X hind hmeas hL2 hmean]
  simp
  unfold kernelSum
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_finsetSum]
    · symm
      apply Finset.sum_subset (by simp)
      intro f _ hf
      classical
      by_cases hsub : Set.range e ⊆ Set.range f
      · have hnot : ¬ Set.range f ⊆ Set.range e := by grind
        obtain ⟨j, hj, hje⟩ := Set.not_subset.mp hnot
        obtain ⟨k, rfl⟩ := hj
        simpa [mul_comm] using
          multilinear_kernel_pair_integral_eq_zero_left G H f e X hind hmeas hL2 hmean k hje
      · obtain ⟨j, hj, hjf⟩ := Set.not_subset.mp hsub
        obtain ⟨k, rfl⟩ := hj
        exact multilinear_kernel_pair_integral_eq_zero_left H G e f X hind hmeas hL2 hmean k hjf
    · exact fun f _ => multilinear_kernel_pair_integrable H G e f X hind hmeas hL2
  · exact fun e _ => integrable_finsetSum _ fun f _ =>
      multilinear_kernel_pair_integrable H G e f X hind hmeas hL2

/-- Equal observation ranges differ by a permutation of the kernel slots. -/
lemma same_range_exists_perm (e f : Fin r ↪ Fin n)
    (hef : Set.range f = Set.range e) :
    ∃ σ : Equiv.Perm _, ∀ i, e (σ i) = f i := by
  refine ⟨(Equiv.ofInjective f f.injective).trans
    ((Set.equivOfEq hef).trans (Equiv.ofInjective e e.injective).symm), fun i => ?_⟩
  exact Equiv.apply_ofInjective_symm e.injective _

/-- Kernel sums of different positive orders are exactly orthogonal. -/
theorem kernelSum_covariance_different_orders [IsProbabilityMeasure μ]
     (hr : 0 < r) (ht : 0 < t) (hrt : r ≠ t)
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (G : MultilinearMap ℝ (fun _ : Fin t => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    covariance (kernelSum H X) (kernelSum G X) μ = 0 := by
  rw [kernelSum_covariance_same_range hr ht H G X hind hmeas hL2 hmean]
  apply Finset.sum_eq_zero
  intro e _
  have hfilter : Finset.univ.filter fun f : Fin t ↪ Fin n =>
      Set.range e.toFun = Set.range f.toFun = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact hrt ((by
      have h := Fintype.card_congr ((Equiv.ofInjective e e.injective).trans
        ((Set.equivOfEq ((Finset.mem_filter.mp hf).2)).trans (Equiv.ofInjective f f.injective).symm))
      simp_all))
  grind

/-- The normalization appearing in the centered Taylor lift. -/
def kernelStatistic
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  fun ω => (r.factorial * (n.descFactorial r : ℝ))⁻¹ *
    kernelSum H.toMultilinearMap X ω

/-- Exact variance of one centered symmetric factorial-lift term, with finite
second moments and no pointwise boundedness restriction. -/
theorem kernelStatistic_variance [IsProbabilityMeasure μ]
     (hr : 0 < r) (hrn H)
    (hsym : ∀ (σ : Equiv.Perm (Fin r)) v, H (fun i => v (σ i)) = H v)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    variance (kernelStatistic H X) μ =
      (r.factorial * (n.descFactorial r : ℝ))⁻¹ *
        ∫ ω, H (fun i => X (Fin.castLEEmb hrn i) ω) ^ 2 ∂μ := by
  unfold kernelStatistic
  rw [variance_const_mul, ← covariance_self
    (kernelSum_memLp_two H.toMultilinearMap X hind hmeas hL2).aemeasurable,
    (by
      rw [kernelSum_covariance_same_range hr hr H.toMultilinearMap H.toMultilinearMap
        X hind hmeas hL2 hmean]
      have hs (e : Fin r ↪ Fin n) :
          ∑ f : Fin r ↪ Fin n with Set.range e.toFun = Set.range f.toFun,
            ∫ ω, H (fun i => X (e i) ω) * H fun i => X (f i) ω ∂μ =
          r.factorial * ∫ ω, H (fun i => X ((Fin.castLEEmb hrn) i) ω) * H fun i => X ((Fin.castLEEmb hrn) i) ω ∂μ := by
        have hfilterEq : Finset.univ.filter fun f =>
            Set.range e.toFun = Set.range f.toFun =
            Finset.univ.filter fun f : Fin r ↪ Fin n =>
            Set.range f.toFun = Set.range e.toFun := by
          grind
        rw [hfilterEq]
        calc
          _ = _ := by
            apply Finset.sum_congr rfl
            intro f hf
            have multilinear_pair_integral_same_range : ∫ ω, H (fun i => X (e i) ω) * H fun i => X (f i) ω ∂μ =
              ∫ ω, H (fun i => X ((Fin.castLEEmb hrn) i) ω) * H fun i => X ((Fin.castLEEmb hrn) i) ω ∂μ := by
              obtain ⟨σ, hσ⟩ := same_range_exists_perm e f ((Finset.mem_filter.mp hf).2)
              have hG ω : H (fun i => X (f i) ω) = H fun i => X (e i) ω := by
                calc
                  _ = _ :=
                    by grind
                  _ = _ := hsym σ _
              simp_rw [hG]
              exact ((IdentDistrib.pi (by tauto)
                (hind.precomp e.injective) (hind.precomp (Fin.castLEEmb hrn).injective)).comp (H.cont.mul H.cont).measurable).integral_eq
            exact multilinear_pair_integral_same_range
          _ = _ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [← Fintype.card_subtype, (by
              classical
              have embedding_range_comp_perm (σ : Equiv.Perm _) : Set.range (σ.toEmbedding.trans e) = Set.range e := by simp
              rw [← Fintype.card_congr (Equiv.ofBijective (fun σ => ⟨σ.toEmbedding.trans e, embedding_range_comp_perm σ⟩) (by
                constructor
                · intro σ τ h
                  apply Equiv.ext
                  intro i
                  apply e.injective
                  exact congrArg (fun f => f.val i) h
                · intro f
                  obtain ⟨σ, hσ⟩ := same_range_exists_perm e f.val f.property
                  refine ⟨σ, ?_⟩
                  apply Subtype.ext
                  exact Function.Embedding.ext hσ)), Fintype.card_perm, Fintype.card_fin] : Fintype.card {f : Fin r ↪ Fin n // Set.range f.toFun = Set.range e.toFun} = r.factorial)]
      change ∑ e : Fin r ↪ Fin n,
        ∑ f : Fin r ↪ Fin n with Set.range e.toFun = Set.range f.toFun,
          ∫ ω, H _ * H _ ∂μ = _
      simp_rw [hs]
      simp
      ring : covariance (kernelSum H.toMultilinearMap X) (kernelSum H.toMultilinearMap X) μ =
      n.descFactorial r * r.factorial *
        ∫ ω, H (fun i => X ((Fin.castLEEmb hrn) i) ω) * H fun i => X ((Fin.castLEEmb hrn) i) ω ∂μ)]
  grind

/-- The finite centered-kernel expansion of a polynomial lift. -/
def centeredKernelExpansion (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ
      (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  fun ω => c + ∑ r, kernelStatistic (H r) X ω

theorem kernelStatistic_memLp_two [IsProbabilityMeasure μ]
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (kernelStatistic H X) 2 μ :=
  (kernelSum_memLp_two H.toMultilinearMap X hind hmeas hL2).const_mul _

theorem centeredKernelExpansion_memLp_two [IsProbabilityMeasure μ]
     (c)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ
      _ ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (centeredKernelExpansion c H X) 2 μ :=
  (memLp_const c).add (memLp_finsetSum Finset.univ fun r _ =>
    kernelStatistic_memLp_two _ X hind hmeas hL2)

theorem centeredKernelExpansion_expectation [IsProbabilityMeasure μ]
     (c)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ
      _ ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    ∫ ω, centeredKernelExpansion c H X ω ∂μ = c := by
  unfold centeredKernelExpansion
  rw [integral_add (integrable_const c) ((memLp_finsetSum Finset.univ fun r _ =>
      kernelStatistic_memLp_two (H r) X hind hmeas hL2).integrable (by norm_num)), integral_const,
    integral_finsetSum Finset.univ fun r _ =>
      (kernelStatistic_memLp_two _ X hind hmeas hL2).integrable (by norm_num)]
  have hz : ∑ r : Fin R, ∫ ω, kernelStatistic _ X ω ∂μ = 0 :=
    Finset.sum_eq_zero fun r _ => (by
      unfold kernelStatistic
      rw [integral_const_mul,
        kernelSum_integral_eq_zero (Nat.succ_pos r.val) (H r).toMultilinearMap X hind hmeas hL2 hmean, mul_zero] : ∫ ω, kernelStatistic (H r) X ω ∂μ = 0)
  simp_all

/-- Exact centered Taylor variance series under the original paper's finite
second-moment hypothesis, without restricting the responses to a bounded set. -/
theorem centeredKernelExpansion_variance [IsProbabilityMeasure μ]
     (c H)
    (hsym : ∀ r (σ : Equiv.Perm _) v,
      H r (fun i => v (σ i)) = H r v)
    (X : Fin n → Ω → Fin p → ℝ) (hR : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    variance (centeredKernelExpansion c H X) μ =
      ∑ r : Fin R, ((r.val + 1).factorial *
        (n.descFactorial (r.val + 1) : ℝ))⁻¹ *
        ∫ ω, H r (fun i => X
          (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ := by
  have hstats r := kernelStatistic_memLp_two (H r) X hind hmeas hL2
  unfold centeredKernelExpansion
  rw [variance_const_add (memLp_finsetSum Finset.univ (by tauto)).aestronglyMeasurable c, variance_fun_sum hstats]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · rw [covariance_self (hstats r).aemeasurable]
    exact kernelStatistic_variance (by omega)
      _ _ (hsym r) X hind hmeas hid hL2 hmean
  · intro t _ htr
    unfold kernelStatistic
    rw [covariance_const_mul_left, covariance_const_mul_right]
    rw [kernelSum_covariance_different_orders (by omega) (by omega) (by
      omega)
      _ _ X hind hmeas hL2 hmean]
    ring
  simp

/-- Centering preserves all the actual probability and moment hypotheses. -/
theorem centerObservations_l2 [IsProbabilityMeasure μ]
     (X : Fin n → Ω → Fin p → ℝ) (m)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a) :
    iIndepFun (fun j ω => X j ω - m) μ ∧
      (∀ j, Measurable fun ω => X j ω - m) ∧
      (∀ i j, IdentDistrib (fun ω => X i ω - m) (fun ω => X j ω - m) μ μ) ∧
      (∀ j a, MemLp (fun ω => X j ω a - m a) 2 μ) ∧
      ∀ j a, ∫ ω, X j ω a - m a ∂μ = 0 := by
  refine ⟨hind.comp (fun _ => fun v => v - m)
      (by fun_prop),
    by fun_prop,
    fun i j => (hid i j).comp (measurable_id.sub_const m),
    fun j a => (hL2 j a).sub (memLp_const _), ?_⟩
  intro j a
  rw [integral_sub ((hL2 j a).integrable (by norm_num)) (by fun_prop), hmean]
  simp

/-- The supplied coefficient lift is the centered Taylor expansion. This
uses only the imported algebraic lift identity, which has no boundedness premise. -/
theorem polynomialLift_centering_l2
    (F) (X : Fin n → Ω → Fin p → ℝ) (m)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n) :
    RoughRegime.Upper.polynomialLift F X =
      centeredKernelExpansion (MvPolynomial.eval m F)
        (fun r : Fin R => iteratedFDeriv ℝ _ (fun x => MvPolynomial.eval x F) m)
        fun j ω => X j ω - m := by
  rw [RoughRegime.LiftTranslation.polynomialLift_eq_centeredDerivativeLift F X m hdeg hRn]
  rfl

/-- Independent copies of possibly different coordinatewise `L²` vectors have
an integrable squared multilinear kernel. -/
theorem product_kernel_square_integrable_l2 [IsProbabilityMeasure μ]
     (H : ContinuousMultilinearMap ℝ _ ℝ)
    (A : Fin r → Ω → Fin p → ℝ) (hm : ∀ i, Measurable (A i))
    (hL2 : ∀ i a, MemLp (fun ω => A i ω a) 2 μ) :
    Integrable (fun ω => H (fun i => A i (ω i)) ^ 2)
      (Measure.pi fun _ => μ) := by
  let X : Fin r → (Fin r → Ω) → Fin p → ℝ := fun i ω => A i (ω i)
  exact (multilinear_kernel_memLp_two H.toMultilinearMap (Function.Embedding.refl _) X
    (iIndepFun_pi (by fun_prop)) (by fun_prop) (by
    intro i a
    exact (hL2 i a).comp_measurePreserving (measurePreserving_eval _ i))).integrable_sq

/-- Centering each slot of an independent multilinear kernel contracts its
squared norm. Only finite second moments are required. -/
theorem multilinear_iid_centering_square_le_l2 {Ω } [MeasurableSpace Ω]
    (μ) [IsProbabilityMeasure μ]
    (H : ContinuousMultilinearMap ℝ _ ℝ)
    (X : Ω → Fin p → ℝ) (hm : Measurable X)
    (hL2 : ∀ a, MemLp (fun ω => X ω a) 2 μ)
    (m) (hmean : ∀ a, ∫ ω, X ω a ∂μ = m a) :
    ∫ ω, H (fun j => X (ω j) - m) ^ 2 ∂Measure.pi (fun _ => μ) ≤
      ∫ ω, H (fun j => X (ω j)) ^ 2 ∂Measure.pi fun _ : Fin r => μ := by
  induction r with
  | zero =>
    apply le_of_eq
    congr 1
    funext ω
    congr 2
    funext j
    exact Fin.elim0 j
  | succ r ih =>
    let Y := fun ω => X ω - m
    have hY : Measurable Y := hm.sub measurable_const
    have hYlp := fun a =>
      (hL2 a).sub (memLp_const (m a))
    have kernel_cons_square_integrable_l2 (A B : Ω → Fin p → ℝ) (hA : Measurable A) (hB : Measurable B) (hL2A : ∀ a, MemLp (fun ω => A ω a) 2 μ) (hL2B : ∀ a, MemLp (fun ω => B ω a) 2 μ) : Integrable (fun xy =>
      H (Fin.cons (A xy.1) fun j => B (xy.2 j)) ^ 2)
      (μ.prod (Measure.pi fun _ : Fin r => μ)) := by
      let C : Fin (r + 1) → Ω → Fin p → ℝ := Fin.cons A fun _ => B
      have hf := product_kernel_square_integrable_l2 H C (by
        intro i
        cases i using Fin.cases <;> simp [C, hA, hB]) (by
        intro i a
        cases i using Fin.cases
        all_goals tauto)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Ω) 0
      have he := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0
      apply ((he.symm e).integrable_comp_of_integrable hf).congr
      exact Filter.Eventually.of_forall fun xy => by
        apply congrArg fun z => z ^ 2
        apply congrArg H
        funext i
        cases i using Fin.cases <;> simp [C, e]
    have hc := kernel_cons_square_integrable_l2 Y Y hY hY hYlp hYlp
    have hmix := kernel_cons_square_integrable_l2 X Y hm hY hL2 hYlp
    have integral_pi_succ_l2 (f : (Fin _ → Ω) → ℝ) (hf : Integrable f (Measure.pi fun _ => μ)) : ∫ x, f x ∂Measure.pi (fun _ => μ) =
      ∫ x, ∫ y, f (Fin.cons x y) ∂Measure.pi fun _ : Fin r => μ ∂μ := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Ω) 0
      have he := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0
      rw [← (he.symm e).integral_comp' f]
      change ∫ x, (f ∘ e.symm) x ∂μ.prod _ = _
      rw [integral_prod _ ((he.symm e).integrable_comp_of_integrable hf)]
      aesop
    calc
      _ = _ := by
        rw [integral_pi_succ_l2 _ (product_kernel_square_integrable_l2 H (fun _ => Y) (by fun_prop) (by tauto))]
        congr 1
        funext x
        congr 1
        funext y
        congr 2
        funext j
        cases j using Fin.cases <;> simp
      _ = ∫ y, ∫ x, H (Fin.cons (Y x) fun j => Y (y j)) ^ 2
          ∂μ ∂Measure.pi _ := integral_integral_swap hc
      _ ≤ _ := by
        apply integral_mono_ae hc.integral_prod_right hmix.integral_prod_right
        exact Filter.Eventually.of_forall fun y => by
          have linear_centering_square_le_l2 (L : (Fin p → ℝ) →L[ℝ] ℝ) : ∫ ω, L (X ω - m) ^ 2 ∂μ ≤ ∫ ω, L (X ω) ^ 2 ∂μ := by
            obtain ⟨hi, hvector⟩ := (by
              have hi := integrable_pi_iff.mpr fun a =>
                (hL2 a).integrable (by norm_num)
              refine ⟨hi, ?_⟩
              funext a
              exact ((ContinuousLinearMap.proj a : (Fin p → ℝ) →L[ℝ] ℝ).integral_comp_comm hi).symm.trans (hmean a) : Integrable X μ ∧ ∫ ω, X ω ∂μ = m)
            have hLX : Measurable fun ω => L _ := L.continuous.measurable.comp hm
            have hml : ∫ ω, L (X ω) ∂μ = L m := by
              rw [L.integral_comp_comm hi, hvector]
            have hv := variance_le_expectation_sq (μ := μ) hLX.aestronglyMeasurable
            rw [variance_eq_integral hLX.aemeasurable, hml] at hv
            simp_all
          exact linear_centering_square_le_l2 ((ContinuousMultilinearMap.apply ℝ _ ℝ
              fun j => Y (y j)).comp H.curryLeft)
      _ = _ := (integral_integral_swap hmix).symm
      _ ≤ _ := by
        apply integral_mono_ae hmix.integral_prod_left (kernel_cons_square_integrable_l2 X X hm hm hL2 hL2).integral_prod_left
        exact Filter.Eventually.of_forall fun x => ih (H.curryLeft (X x))
      _ = _ := by
        rw [integral_pi_succ_l2 _ (product_kernel_square_integrable_l2 H (fun _ => X) (by fun_prop) (by tauto))]
        congr 1
        funext x
        congr 1
        funext y
        congr 2
        funext j
        cases j using Fin.cases <;> simp

/-- The `L²` contraction transfers from independent product copies to actual
i.i.d. observations on an arbitrary probability space. -/
theorem independent_centering_square_le_l2 {Ω } [MeasurableSpace Ω]
    (μ) [IsProbabilityMeasure μ]
    (H : ContinuousMultilinearMap ℝ _ ℝ)
    (X : Fin r → Ω → Fin p → ℝ) (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ i a, MemLp (fun ω => X i ω a) 2 μ)
    (m) (hmean : ∀ i a, ∫ ω, X i ω a ∂μ = m a) :
    ∫ ω, H (fun i => X i ω - m) ^ 2 ∂μ ≤ ∫ ω, H (fun i => X i ω) ^ 2 ∂μ := by
  by_cases hr : r = 0
  · subst r
    apply le_of_eq
    congr 1
    funext ω
    congr 2
    funext i
    exact Fin.elim0 i
  · let j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hcopy : Measurable fun ω : Fin r → Ω => fun i => X j (ω i) :=
      by fun_prop
    have hjointLaw : IdentDistrib (fun ω => fun i => X i ω)
        (fun ω => fun i => X j (ω i)) μ (Measure.pi fun _ => μ) := by
      refine ⟨(measurable_pi_iff.mpr hm).aemeasurable, hcopy.aemeasurable, ?_⟩
      rw [hind.map_fun_eq_pi_map (by fun_prop),
        Measure.pi_map_pi (by fun_prop)]
      congr 1
      funext i
      exact (hid i j).map_eq
    have hc : Measurable fun v : Fin r → Fin p → ℝ => H (fun i => v i - m) ^ 2 :=
      by fun_prop
    have hcEq : ∫ ω, H (fun i => X i ω - m) ^ 2 ∂μ =
        ∫ ω, H (fun i => X j (ω i) - m) ^ 2 ∂Measure.pi fun _ => μ := (hjointLaw.comp hc).integral_eq
    have huEq : ∫ ω, H (fun i => X i ω) ^ 2 ∂μ =
        ∫ ω, H (fun i => X j (ω i)) ^ 2 ∂Measure.pi fun _ => μ := (hjointLaw.comp (H.coe_continuous.measurable.pow_const 2)).integral_eq
    rw [hcEq, huEq]
    exact multilinear_iid_centering_square_le_l2 μ H _ (hm j) (hL2 j) m (hmean j)

/-- The actual coefficient lift is square integrable under coordinatewise `L²`. -/
theorem polynomialLift_memLp_two_l2 [IsProbabilityMeasure μ]
     (F)
    (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (RoughRegime.Upper.polynomialLift F X) 2 μ := by
  rw [polynomialLift_centering_l2 F X m hdeg hRn]
  exact centeredKernelExpansion_memLp_two _ _ _
    (hind.comp (fun _ => fun v => v - m)
      (by fun_prop))
    (by fun_prop)
    fun j a => (hL2 j a).sub (memLp_const _)

/-- The coefficient lift is unbiased at the actual population mean. -/
theorem polynomialLift_expectation_l2 [IsProbabilityMeasure μ]
     (F)
    (X : Fin n → Ω → Fin p → ℝ) (m)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a) :
    ∫ ω, RoughRegime.Upper.polynomialLift F X ω ∂μ = MvPolynomial.eval m F := by
  obtain ⟨hi, hm, _, hlp, hzero⟩ := centerObservations_l2 X m hind hmeas hid hL2 hmean
  rw [polynomialLift_centering_l2 F X m hdeg hRn]
  exact centeredKernelExpansion_expectation _ _ _ hi hm hlp hzero

/-- A positive lower bound on each available observation count bounds the
whole descending factorial. -/
theorem descFactorial_lower_bound {n R k : ℕ} (hRn : R ≤ n) (hkR : k ≤ R)
     (hΛ : 0 ≤ Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1) :
    Λ ^ k ≤ n.descFactorial k := by
  have hkn : k ≤ n + 1 := by omega
  have hcast : (n + 1 - k : ℕ) = (n : ℝ) + 1 - k := by
    simp_all
  have hRk : (k : ℝ) ≤ R := by gcongr
  have hbase : Λ ≤ (n + 1 - k : ℕ) := by linarith
  calc
    _ ≤ ((n + 1 - k : ℕ) : ℝ) ^ k := by gcongr
    _ ≤ _ := by exact_mod_cast Nat.pow_sub_le_descFactorial n k

/-- The denominator comparison in U6 for every `0 < Λ ≤ n - degree + 1`. -/
theorem polynomialLift_variance_le_raw_power_l2 [IsProbabilityMeasure μ]
     (F)
    (X : Fin n → Ω → Fin p → ℝ) (m)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a)
    (Λ) (hΛ : 0 < Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1) :
    variance (RoughRegime.Upper.polynomialLift F X) μ ≤
      ∑ r : Fin R, ((r.val + 1).factorial * Λ ^ (r.val + 1))⁻¹ *
        ∫ ω, iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m
          (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hRn) i) ω) ^ 2 ∂μ := by
  apply ((by
    rw [(by
      obtain ⟨hi, hm, hid', hlp, hzero⟩ := centerObservations_l2 X m hind hmeas hid hL2 hmean
      rw [polynomialLift_centering_l2 F X m hdeg hRn]
      apply centeredKernelExpansion_variance _ _ ?_ _ hRn hi hm hid' hlp hzero
      intro r σ v
      exact (AnalyticOnNhd.eval_mvPolynomial F).analyticOn.iteratedFDeriv_comp_perm v σ : variance (RoughRegime.Upper.polynomialLift F X) μ =
      ∑ r : Fin R, ((r.val + 1).factorial *
        (n.descFactorial (r.val + 1) : ℝ))⁻¹ *
        ∫ ω, iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m
          (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hRn) i) ω - m) ^ 2 ∂μ)]
    apply Finset.sum_le_sum
    intro r _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact independent_centering_square_le_l2 μ _ _
      (by fun_prop) (hind.precomp (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hRn)).injective)
      (by tauto) (by tauto) m
      fun i a => hmean _ a : variance (RoughRegime.Upper.polynomialLift F X) μ ≤
    ∑ r : Fin R, ((r.val + 1).factorial *
      (n.descFactorial (r.val + 1) : ℝ))⁻¹ *
      ∫ ω, iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m
        (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hRn) i) ω) ^ 2 ∂μ)).trans
  apply Finset.sum_le_sum
  intro r _
  have hb := descFactorial_lower_bound hRn (Nat.succ_le_of_lt r.isLt) hΛ.le hΛn
  gcongr
end

end

end NearlyMinimax.LiftL2

namespace NearlyMinimax.LocalizationL2
section
variable {W E : Type*} [MeasurableSpace W]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {M : Measure W} [IsFiniteMeasure M]

/-- The finite-measure Cauchy bound, proved by integrating a nonnegative square. -/
theorem integral_sq_le_mass_mul_integral_sq (hf : MemLp f 2 M) :
    (∫ w, f w ∂M) ^ 2 ≤ M.real Set.univ * ∫ w, f w ^ 2 ∂M := by
  let a := ∫ w, f w ∂M
  let b := M.real Set.univ
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  by_cases hb0 : b = 0
  · have hM0 := by
      simpa using (measureReal_eq_zero_iff).mp hb0
    simp_all
  · have hi := hf.integrable (by norm_num)
    have hi2 := hf.integrable_sq
    have heq : ∫ w, (f w - a / b) ^ 2 ∂M =
        ∫ w, f w ^ 2 ∂M - 2 * (a / b) * a + b * (a / b) ^ 2 := by
      have hfalg : (fun w => (f w - a / b) ^ 2) =
          fun w => f w ^ 2 - 2 * (a / b) * f w + (a / b) ^ 2 := by
        grind
      rw [hfalg]
      have ha := integral_add (hi2.sub (hi.const_mul (2 * (a / b))))
        (by fun_prop : Integrable (fun _ => (a / b) ^ 2) M)
      have hs := integral_sub hi2 (hi.const_mul (2 * (a / b)))
      simp only [Pi.sub_apply] at ha hs
      rw [ha, hs, integral_const_mul, integral_const]
      rfl
    have hnon : 0 ≤ ∫ w, f w ^ 2 ∂M - 2 * (a / b) * a + b * (a / b) ^ 2 := by
      rw [← heq]
      positivity
    have hid : b * (∫ w, f w ^ 2 ∂M - 2 * (a / b) * a + b * (a / b) ^ 2) =
        b * ∫ w, f w ^ 2 ∂M - a ^ 2 := by
      grind
    nlinarith

/-- Integration of a Hilbert-valued `L²` field is bounded by its mass and energy. -/
theorem norm_integral_sq_le_mass_mul_integral_norm_sq {f : W → E} (hf : MemLp f 2 M) :
    ‖∫ w, f w ∂M‖ ^ 2 ≤ M.real Set.univ * ∫ w, ‖f w‖ ^ 2 ∂M := by
  have hn := norm_integral_le_integral_norm (f := f) (μ := M)
  have hsq : ‖∫ w, f w ∂M‖ ^ 2 ≤ (∫ w, ‖f w‖ ∂M) ^ 2 :=
    by gcongr
  exact hsq.trans (integral_sq_le_mass_mul_integral_sq hf.norm)

section Hilbert

lemma inner_integral_right (x : E) {N : Measure W}
    (hf : Integrable f N) :
    ⟪x, ∫ w, f w ∂N⟫ = ∫ w, ⟪x, f w⟫ ∂N :=
  ((innerSL ℝ x).integral_comp_comm hf).symm

/-- Integrating over a measurable finite partition is summing the block integrals. -/
theorem integral_eq_sum_fibers (b) (hb : Measurable b)
    {f : W → E} (hf : Integrable f M) :
    ∫ w, f w ∂M = ∑ c : Fin q, ∫ w in {v | b v = c}, f w ∂M := by
  classical
  have hB : ∀ c, MeasurableSet {v | b v = c} := by measurability
  have hi :=
    fun c => hf.indicator (hB c)
  calc
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun w => by
        change f w = ∑ c : Fin q, {v | b v = c}.indicator f w
        rw [Finset.sum_eq_single (b w)]
        all_goals grind [Set.indicator]
    _ = _ :=
      integral_finsetSum _ (by fun_prop)
    _ = _ := Finset.sum_congr rfl fun c _ => integral_indicator (hB c)

/-- A uniformly `L²` bounded kernel field times an `L²` weight is an `L²`
Bochner field. Here the Hilbert norm is the kernel's observation `L²` norm. -/
theorem weighted_field_memLp_two (ν : W → ℝ) (hν : MemLp ν 2 M)
    (K : W → E) (hK : AEStronglyMeasurable K M)
    (C) (hC : 0 ≤ C) (hbound : ∀ᵐ w ∂M, ‖K w‖ ≤ C) :
    MemLp (fun w => ν w • K w) 2 M := by
  apply (hν.const_mul C).of_le (hν.aestronglyMeasurable.smul hK)
  filter_upwards [hbound] with w hw
  calc
    _ = _ := norm_smul _ _
    _ ≤ ‖ν w‖ * C := by gcongr
    _ = _ := by rw [norm_mul, Real.norm_of_nonneg hC]; ring

end Hilbert

section ObservationKernels
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Disjoint raw observation supports imply orthogonality of the actual `L²`
kernel elements; the supports need only be disjoint almost everywhere. -/
theorem toLp_inner_eq_zero_of_disjoint {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hdisjoint : ∀ᵐ ω ∂μ, f ω * g ω = 0) :
    ⟪hf.toLp f, hg.toLp g⟫ = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp, hdisjoint] with ω hfω hgω hω
  rw [hfω, hgω]
  simpa [mul_comm] using hω

end ObservationKernels
/-- The block estimate summed over kernel orders, allowing each order to live
in its own observation Hilbert space. This is U6's second localized inequality. -/
theorem weighted_kernel_series_localization_bound
    {H : Fin D → Type*} [∀ r, NormedAddCommGroup (H r)]
    [∀ r, InnerProductSpace ℝ (H r)] [∀ r, CompleteSpace (H r)]
    (b : W → Fin q) (hb : Measurable b)
    (ν) (hν : MemLp ν 2 M)
    (K : (r : Fin D) → W → H r)
    (hK : ∀ r, AEStronglyMeasurable (K r) M)
    (C : Fin D → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hbound : ∀ r, ∀ᵐ w ∂M, ‖K r w‖ ≤ C r)
    (horth : ∀ r w v, b w ≠ b v → inner ℝ (K r w) (K r v) = 0)
    (δ : Fin D → ℝ) (hδ : ∀ r, 0 ≤ δ r)
    (L) (hL : ∀ c, M.real {w | b w = c} ≤ L) :
    ∑ r : Fin D, δ r * ‖∫ w, ν w • K r w ∂M‖ ^ 2 ≤
      L * ∫ w, ν w ^ 2 * ∑ r : Fin D, δ r * ‖K r w‖ ^ 2 ∂M := by
  have hi : ∀ r, Integrable (fun w => ν w ^ 2 * ‖K r w‖ ^ 2) M := by
    intro r
    simpa [norm_smul, mul_pow] using (weighted_field_memLp_two ν hν _ (hK r) _ (hC r) (hbound r)).norm.integrable_sq
  have heq : ∫ w, ν w ^ 2 * ∑ r : Fin D, δ r * ‖K r w‖ ^ 2 ∂M =
      ∑ r : Fin D, δ r * ∫ w, ν w ^ 2 * ‖K r w‖ ^ 2 ∂M := by
    simp_rw [Finset.mul_sum]
    have hfalg : (fun w => ∑ r : Fin D, ν w ^ 2 * (δ r * ‖K r w‖ ^ 2)) =
        fun w => ∑ r : Fin D, δ r * (ν w ^ 2 * ‖K r w‖ ^ 2) := by
      grind
    rw [hfalg, integral_finsetSum _ (by fun_prop)]
    simp_rw [integral_const_mul]
  exact LE.le.trans_eq (by
      apply Finset.sum_le_sum
      intro r _
      exact mul_le_mul_of_nonneg_left
        ((by
          have hlp := weighted_field_memLp_two ν hν (K r) (hK r) (C r) (hC r) (hbound r)
          have hweightedorth : ∀ w v, b w ≠ b v → ⟪ν w • (K r) w, ν v • (K r) v⟫ = 0 := by
            intro w v hwv
            rw [real_inner_smul_left, real_inner_smul_right, (horth r) w v hwv]
            ring
          simpa [norm_smul, mul_pow] using (by
            have hB : ∀ c, MeasurableSet {w' | b w' = c} := fun c => measurableSet_eq_fun hb measurable_const
            have hKint := hlp.integrable (by norm_num)
            have hnormint := hlp.norm.integrable_sq
            have finite_block_integral_bound (N : Fin q → Measure W) [∀ c, IsFiniteMeasure (N c)] (F : Fin q → W → (H r)) (hF : ∀ c, MemLp (F c) 2 (N c)) (hweightedorth : ∀ c d, c ≠ d → ∀ᵐ v ∂N d, ∀ᵐ w' ∂N c, ⟪F c w', F d v⟫ = 0) (hL : ∀ c, (N c).real Set.univ ≤ L) : ‖∑ c : Fin q, ∫ w', F c w' ∂N c‖ ^ 2 ≤
              L * ∑ c : Fin q, ∫ w', ‖F c w'‖ ^ 2 ∂N c := by
              let I := fun c => ∫ w', F c w' ∂N c
              have hIorth : ∀ c d, c ≠ d → ⟪I c, I d⟫ = 0 := fun c d hcd =>
                (by
                  rw [inner_integral_right _ (((hF d).integrable (by norm_num)))]
                  apply integral_eq_zero_of_ae
                  filter_upwards [(by tauto)] with v hv
                  calc
                    _ = _ := real_inner_comm _ _
                    _ = _ := inner_integral_right _ (((hF c).integrable (by norm_num)))
                    _ = 0 := integral_eq_zero_of_ae (hv.mono fun w' hw => by
                      change ⟪(F d) v, (F c) w'⟫ = 0
                      rw [real_inner_comm, hw]))
              have hsum : ‖∑ c : Fin q, I c‖ ^ 2 = ∑ c : Fin q, ‖I c‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, sum_inner]
                congr! with c
                rw [inner_sum, Finset.sum_eq_single c]
                · simp
                all_goals grind
              rw [hsum, Finset.mul_sum]
              gcongr with c
              exact (norm_integral_sq_le_mass_mul_integral_norm_sq (hF c)).trans
                (mul_le_mul_of_nonneg_right (hL c) (by positivity))
            have hsum := finite_block_integral_bound (fun c => M.restrict {w' | b w' = c})
              (fun _ => (fun w => ν w • (K r) w)) (fun c => hlp.restrict _) (fun c d hcd => by
                filter_upwards [ae_restrict_mem (hB d)] with v hv
                filter_upwards [ae_restrict_mem (hB c)] with w' hw
                grind)
               (by simp_all)
            grind [integral_eq_sum_fibers] : ‖∫ w, (fun w => ν w • (K r) w) w ∂M‖ ^ 2 ≤ L * ∫ w, ‖(fun w => ν w • (K r) w) w‖ ^ 2 ∂M))) (hδ r)) (by rw [heq, Finset.mul_sum]; grind)
end

end NearlyMinimax.LocalizationL2

namespace NearlyMinimax.FieldLiftCovariance
section
variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {M : Measure W}

abbrev KernelMap (p k) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin p → ℝ) ℝ

/-- The actual raw kernel is a continuous linear function of its
multilinear coefficient map, with values in the observation L² space.
The finite coordinate expansion proves this even for unbounded features. -/
def rawKernelOperator {n p k } (e : Fin k ↪ Fin n)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) : KernelMap p k →L[ℝ] Lp ℝ 2 μ :=
  ∑ σ : Fin k → Fin p,
    (ContinuousMultilinearMap.apply ℝ (fun _ => Fin p → ℝ) ℝ
      fun i => Pi.single (σ i) 1).smulRight
      ((LiftL2.coordinate_monomial_memLp_two e σ X hind hmeas hL2).toLp
        _)

/-- This operator is precisely the real raw kernel, modulo almost-everywhere equality. -/
theorem raw_kernel_operator_eq_toLp (e)
    (X : Fin n → Ω → Fin p → ℝ) (hind hmeas)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) (H : KernelMap p k) :
    rawKernelOperator e X hind hmeas hL2 H =
      (LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e X hind hmeas hL2).toLp
        fun ω => H _ := by
  classical
  have heq : rawKernelOperator e X hind hmeas hL2 H =
      ∑ σ : Fin k → Fin p, H (fun i => Pi.single (σ i) 1) •
        (LiftL2.coordinate_monomial_memLp_two e σ X hind hmeas hL2).toLp
          _ := by
    simp [rawKernelOperator]
  rw [heq]
  apply Lp.ext
  have hterms : ∀ᵐ ω ∂μ, ∀ σ : Fin k → Fin p,
      (H (fun i => Pi.single (σ i) 1) •
        ((LiftL2.coordinate_monomial_memLp_two e σ X hind hmeas hL2).toLp
          (fun ω => ∏ i, X (e i) ω (σ i)))) ω =
        H (fun i => Pi.single (σ i) 1) * ∏ i, X (e i) ω (σ i) := by
    apply Filter.eventually_all.mpr
    intro σ
    filter_upwards [Lp.coeFn_smul (H fun i => Pi.single (σ i) 1)
      ((LiftL2.coordinate_monomial_memLp_two e σ X hind hmeas hL2).toLp
        _),
      (LiftL2.coordinate_monomial_memLp_two e σ X hind hmeas hL2).coeFn_toLp] with ω hs hp
    simp_all
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    fun σ => H (fun i => Pi.single (σ i) 1) •
      (LiftL2.coordinate_monomial_memLp_two e σ X hind hmeas hL2).toLp
        _, hterms,
    (LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e X hind hmeas hL2).coeFn_toLp]
    with ω hs ht hH
  change (LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e X hind hmeas hL2).toLp
    (fun ω => H _) ω = H _ at hH
  rw [hs, hH]
  calc
    _ = _ :=
      Finset.sum_congr rfl fun σ _ => ht σ
    _ = _ :=
      (LiftL2.multilinear_coordinate_expansion H.toMultilinearMap _).symm

/-- The genuine raw-kernel energy equals the operator's squared Hilbert norm. -/
theorem raw_kernel_operator_norm_sq (e)
    (X : Fin n → Ω → Fin p → ℝ) (hind hmeas)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) (H : KernelMap p k) :
    ‖rawKernelOperator e X hind hmeas hL2 H‖ ^ 2 =
      ∫ ω, H (fun i => X (e i) ω) ^ 2 ∂μ := by
  rw [raw_kernel_operator_eq_toLp]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(LiftL2.multilinear_kernel_memLp_two H.toMultilinearMap e X hind hmeas hL2).coeFn_toLp] with ω' hω
  simp_all

/-- A weighted factorial-lift term is integrable in its coefficient field. -/
theorem weighted_kernel_statistic_integrable
    (X : Fin n → Ω → Fin p → ℝ) (ν : W → ℝ) (H : W → KernelMap p k)
    (hH : Integrable (fun w => ν w • H w) M) (ω) :
    Integrable (fun w => ν w * LiftL2.kernelStatistic (H w) X ω) M := by
  classical
  let d := (k.factorial * (n.descFactorial k : ℝ))⁻¹
  have hi (e : Fin k ↪ Fin n) : Integrable (fun w => ν w * H w fun i => X (e i) ω) M := (ContinuousMultilinearMap.apply ℝ _ ℝ
        _).integrable_comp hH
  have hsum := integrable_finsetSum Finset.univ fun e _ => (hi e).const_mul d
  convert hsum using 1
  funext w
  simp [LiftL2.kernelStatistic, LiftL2.kernelSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  dsimp [d]
  ring

/-- Actual spatial integration commutes with finite factorial averaging. -/
theorem kernel_statistic_integral_commute
    (X : Fin n → Ω → Fin p → ℝ) (ν : W → ℝ) (H : W → KernelMap p k)
    (hH : Integrable (fun w => ν w • H w) M) (ω) :
    ∫ w, ν w * LiftL2.kernelStatistic (H w) X ω ∂M =
      LiftL2.kernelStatistic (∫ w, ν w • H w ∂M) X ω := by
  classical
  let d := (k.factorial * (n.descFactorial k : ℝ))⁻¹
  have hi (e : Fin k ↪ Fin n) : Integrable (fun w => ν w * H w fun i => X (e i) ω) M := (ContinuousMultilinearMap.apply ℝ _ ℝ
        _).integrable_comp hH
  have heval v :
      (∫ w, ν w • H w ∂M) v = ∫ w, ν w * H w v ∂M := by
    rw [ContinuousMultilinearMap.integral_apply hH]
    rfl
  have halg : (fun w => ν w * LiftL2.kernelStatistic (H w) X ω) =
      (fun w => d * ∑ e : Fin k ↪ Fin n, ν w * H w (fun i => X (e i) ω)) := by
    funext w
    simp [LiftL2.kernelStatistic, LiftL2.kernelSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    dsimp [d]
    ring
  rw [halg, integral_const_mul, integral_finsetSum _ fun e _ => hi e]
  change d * ∑ e : Fin k ↪ Fin n, ∫ w, ν w * H w _ ∂M =
    d * ∑ e : Fin k ↪ Fin n, (∫ w, ν w • H w ∂M) _
  grind

/-- Spatial integration commutes with the entire centered Taylor lift. -/
theorem centered_expansion_integral_commute
    (X : Fin n → Ω → Fin p → ℝ) (ν : W → ℝ)
    (H : W → (r : Fin R) → KernelMap p _)
    (hH : ∀ r, Integrable (fun w => ν w • H w r) M) (ω) :
    ∫ w, ν w * LiftL2.centeredKernelExpansion 0 (H w) X ω ∂M =
      LiftL2.centeredKernelExpansion 0 (fun r => ∫ w, ν w • H w r ∂M) X ω := by
  simp [LiftL2.centeredKernelExpansion, Finset.mul_sum]
  rw [integral_finsetSum _ fun r _ => weighted_kernel_statistic_integrable X ν _ (hH r) ω]
  exact Finset.sum_congr rfl fun r _ => kernel_statistic_integral_commute X ν _ (hH r) ω

/-- Symmetry of the genuine multilinear fields is preserved by integration. -/
theorem integrated_kernel_symmetric
    (ν : W → ℝ) (H : W → KernelMap p k)
    (hH : Integrable (fun w => ν w • H w) M)
    (hsym : ∀ w (σ : Equiv.Perm _) v,
      H w (fun i => v (σ i)) = H w v)
    (σ : Equiv.Perm _) (v) :
    (∫ w, ν w • H w ∂M) (fun i => v (σ i)) = (∫ w, ν w • H w ∂M) v := by
  rw [ContinuousMultilinearMap.integral_apply hH,
    ContinuousMultilinearMap.integral_apply hH]
  simp_all

/-- U6's second spatial inequality for actual raw kernels. Distinct spatial
blocks are checked before centering; their L² orthogonality is proved from
disjoint raw support. This gains the block mass, without bounding responses. -/
theorem integrated_centered_lift_variance_localized [IsFiniteMeasure M]
    (H : W → (r : Fin R) → KernelMap p (r.val + 1))
    (ν) (hν : MemLp ν 2 M)
    (hH : ∀ r, Integrable (fun w => ν w • H w r) M)
    (hHmeas : ∀ r, AEStronglyMeasurable (fun w => H w r) M)
    (hsym : ∀ w r (σ : Equiv.Perm _) v,
      H w r (fun i => v (σ i)) = H w r v)
    (X m) (hR : R ≤ n)
    (hind hmeas)
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a)
    (Λ) (hΛ : 0 < Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1)
    (b : W → Fin q) (hb : Measurable b)
    (C : Fin R → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hbound : ∀ r, ∀ᵐ w ∂M,
      ‖rawKernelOperator (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR))
        X hind hmeas hL2 (H w r)‖ ≤ C r)
    (hdisjoint : ∀ r w v, b w ≠ b v → ∀ᵐ ω ∂μ,
      H w r (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) *
      H v r (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) = 0)
    (L) (hL : ∀ c, M.real {w | b w = c} ≤ L) :
    variance (fun ω => ∫ w,
      ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) μ ≤
      L * ∫ w, ν w ^ 2 * ∑ r : Fin R,
        ((r.val + 1).factorial * Λ ^ (r.val + 1))⁻¹ *
          ∫ ω, H w r (fun i => X
            (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ ∂M := by
  let e (r : Fin R) := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR)
  let K r w := rawKernelOperator (e r) X hind hmeas hL2 (H w r)
  let δ (r : Fin R) := ((r.val + 1).factorial * Λ ^ (r.val + 1))⁻¹
  have hKmeas r :=
    (rawKernelOperator (e r) X hind hmeas hL2).continuous.comp_aestronglyMeasurable (hHmeas r)
  have horth r w v (h : b w ≠ b v) : ⟪rawKernelOperator (Fin.castLEEmb (LE.le.trans (Nat.succ_le_of_lt r.isLt) hR)) X hind hmeas hL2 (H w r),
      rawKernelOperator (Fin.castLEEmb (LE.le.trans (Nat.succ_le_of_lt r.isLt) hR)) X hind hmeas hL2 (H v r)⟫ = 0 :=
    by simpa [raw_kernel_operator_eq_toLp] using LocalizationL2.toLp_inner_eq_zero_of_disjoint _ _ (by tauto)
  have heq r :
      ∫ ω, (∫ w, ν w • H w r ∂M) (fun i => X (e r i) ω) ^ 2 ∂μ =
        ‖∫ w, ν w • K r w ∂M‖ ^ 2 := by
    rw [← raw_kernel_operator_norm_sq _ X hind hmeas hL2,
      (by
        rw [← (rawKernelOperator (e r) X hind hmeas hL2).integral_comp_comm (hH r)]
        simp : rawKernelOperator (e r) X hind hmeas hL2 (∫ w, ν w • (fun w => H w r) w ∂M) =
        ∫ w, ν w • rawKernelOperator (e r) X hind hmeas hL2 ((fun w => H w r) w) ∂M)]
  have hfirst' := by
    apply ((by
      have heq : (fun ω => ∫ w,
          ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) =
          LiftL2.centeredKernelExpansion 0 (fun r => ∫ w, ν w • H w r ∂M)
            fun j ω => X j ω - m := by
        funext ω
        exact centered_expansion_integral_commute _ ν H hH ω
      rw [heq]
      obtain ⟨hi, hm, hid', hlp, hzero⟩ := LiftL2.centerObservations_l2 X m
        hind hmeas hid hL2 hmean
      rw [LiftL2.centeredKernelExpansion_variance 0 (fun r => ∫ (w : W), ν w • H w r ∂M) ((fun r => integrated_kernel_symmetric ν _ (hH r)
          fun w => hsym w r)) _ hR hi hm hid' hlp hzero]
      apply Finset.sum_le_sum
      intro r' _
      have hc := LiftL2.independent_centering_square_le_l2 μ ((fun r => ∫ (w : W), ν w • H w r ∂M) r')
        _ (by fun_prop) (hind.precomp (Fin.castLEEmb ((Nat.succ_le_of_lt r'.isLt).trans hR)).injective)
        (by tauto) (by tauto) m
        fun i a => hmean _ a
      have hb := LiftL2.descFactorial_lower_bound hR (Nat.succ_le_of_lt r'.isLt) hΛ.le hΛn
      gcongr : variance (fun ω => ∫ w,
      ν w * LiftL2.centeredKernelExpansion 0 (H w) (fun j ω => X j ω - m) ω ∂M) μ ≤
      ∑ r : Fin R, ((r.val + 1).factorial * Λ ^ (r.val + 1))⁻¹ *
        ∫ ω, (∫ w, ν w • H w r ∂M)
          (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ)).trans
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro r _
    exact congrArg _ (heq r)
  apply hfirst'.trans
  convert LocalizationL2.weighted_kernel_series_localization_bound b hb ν hν K hKmeas
    C hC hbound horth δ fun r => by positivity L hL using 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun w => by
    grind [raw_kernel_operator_norm_sq])
end

end NearlyMinimax.FieldLiftCovariance

namespace NearlyMinimax
abbrev PilotBasisIndex (q d ℓ) := (Fin q × PolynomialBox d ℓ) × Bool

def pilotGlobalMonomial (γ : PolynomialBox d ℓ) (x : Covariate d) :=
  ∏ i, x i ^ (γ i).val

/-- A fixed global coordinate: a cell indicator times a monomial, optionally
multiplied by the observed response. Local anchored features are linear
combinations of this finite basis. -/
def pilotBasisFeature (cell : Covariate d → Fin q)
    (a : PilotBasisIndex q d ℓ) (z : Observation d) :=
  if cell z.1 = a.1.1 then pilotGlobalMonomial a.1.2 z.1 * if a.2 then z.2 else 1 else 0

theorem pilotBasisFeature_measurable (cell)
    (hc : Measurable cell) (a : PilotBasisIndex q d ℓ) :
    Measurable (pilotBasisFeature cell a) := by
  apply Measurable.ite
  · measurability
  · exact (((continuous_finset_prod Finset.univ (fun i _ => (continuous_apply i).pow _))).measurable.comp measurable_fst).mul
      (by measurability)
  fun_prop

/-- The actual covariate marginal proves cube membership for observations. -/
theorem observationLaw_cube_ae (C θ) (hθ : Admissible C θ) :
    ∀ᵐ z ∂observationLaw θ, z.1 ∈ unitCube d :=
  (observationLaw_fst_measurePreserving C θ hθ).quasiMeasurePreserving.ae
    (designLaw_cube_ae θ)

/-- Every global pilot coordinate is genuinely L² under the original model. -/
theorem pilotBasisFeature_memLp_two (C θ) (hθ : Admissible C θ)
    (cell) (hc : Measurable cell) (a : PilotBasisIndex q d ℓ) :
    MemLp (pilotBasisFeature cell a) 2 (observationLaw θ) := by
  let := observationLaw_isProbability C θ hθ
  have hy := (observationLaw_response_memLp_two C θ hθ).norm
  apply ((memLp_const (1 : ℝ)).add hy).mono' (pilotBasisFeature_measurable cell hc a).aestronglyMeasurable
  filter_upwards [observationLaw_cube_ae C θ hθ] with z hz
  apply ((by
    have hmono : |pilotGlobalMonomial a.1.2 z.1| ≤ 1 := by
      unfold pilotGlobalMonomial
      rw [Finset.abs_prod]
      simp
      have hcoord i : |z.1 i| ≤ 1 := by
        rw [abs_of_nonneg (hz i).1]
        exact (hz i).2
      exact (Finset.prod_le_prod₀ (by simp)
            fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hcoord i) _).trans_eq (by simp)
    by_cases h : cell z.1 = a.1.1
    · rw [pilotBasisFeature, if_pos h, abs_mul]
      simp [h]
      cases a.2
      · simpa using by grind
      · simpa using (mul_le_mul_of_nonneg_right hmono (abs_nonneg z.2)).trans (by linarith)
    · simp [pilotBasisFeature, h] : |pilotBasisFeature cell a z| ≤
    (Prod.fst ⁻¹' {x | cell x = a.1.1}).indicator
      (fun z : Observation d => 1 + |z.2|) z)).trans
  by_cases h : cell z.1 = a.1.1 <;> simp [h] <;> positivity

/-- Coordinate indexing compatible with the paper's finite-dimensional
polynomial lift; this is an exact reindexing of the global basis. -/
def pilotRawVector (cell : Covariate d → Fin q) (z : Observation d) :
    Fin (Fintype.card (PilotBasisIndex q d ℓ)) → ℝ :=
  fun a => pilotBasisFeature cell ((Fintype.equivFin _).symm a) z

section
open Matrix MvPolynomial
/-- The exact centered scaled feature as a polynomial in the observation covariates. -/
def dyadicFeaturePolynomial (j) (x : Covariate d)
    (γ : AnchoredIndex d ℓ) :=
  ∏ i, (C (2 ^ j) * (X i - C (x i))) ^ (γ.val i).val

/-- Coefficientwise continuity of a polynomial family; this does not require
choosing an auxiliary topology on the infinite polynomial ring. -/
def PolynomialCoefficientContinuous {X σ } [TopologicalSpace X]
    (P : X → MvPolynomial σ ℝ) := ∀ e, Continuous fun x => (P x).coeff e

theorem polynomialCoefficientContinuous_const {X σ } [TopologicalSpace X]
    (P : MvPolynomial σ ℝ) : PolynomialCoefficientContinuous fun _ : X => P :=
  fun _ => continuous_const

theorem polynomialCoefficientContinuous_C {X σ : Type*} [TopologicalSpace X]
    [DecidableEq σ] (g) (hg : Continuous g) :
    PolynomialCoefficientContinuous (fun x => C (g x) : X → MvPolynomial σ ℝ) := by
  intro e
  by_cases he : 0 = e
  · measurability
  · simp [he]
    fun_prop

theorem polynomialCoefficientContinuous_mul {X σ } [TopologicalSpace X]
    [DecidableEq σ] (P Q : X → MvPolynomial σ ℝ)
    (hP : PolynomialCoefficientContinuous P) (hQ : PolynomialCoefficientContinuous Q) :
    PolynomialCoefficientContinuous fun x => P x * Q x := by
  intro e
  simp [coeff_mul]
  apply continuous_finset_sum
  intro v hv
  exact (hP v.1).mul (hQ v.2)

theorem polynomialCoefficientContinuous_sub {X σ } [TopologicalSpace X]
    (P Q : X → MvPolynomial σ ℝ)
    (hP : PolynomialCoefficientContinuous P) (hQ : PolynomialCoefficientContinuous Q) :
    PolynomialCoefficientContinuous fun x => P x - Q x := by
  intro e
  exact (hP e).sub (hQ e)

theorem polynomialCoefficientContinuous_pow {X σ } [TopologicalSpace X]
    [DecidableEq σ] (P : X → MvPolynomial σ ℝ)
    (hP : PolynomialCoefficientContinuous P) (n) :
    PolynomialCoefficientContinuous fun x => P x ^ n := by
  induction n with
  | zero => exact polynomialCoefficientContinuous_const 1
  | succ n hn =>
    exact polynomialCoefficientContinuous_mul _ _ hn hP

theorem polynomialCoefficientContinuous_prod {X σ ι } [TopologicalSpace X]
    [DecidableEq σ] (s) (P : ι → X → MvPolynomial σ ℝ)
    (hP : ∀ i ∈ s, PolynomialCoefficientContinuous (P i)) :
    PolynomialCoefficientContinuous fun x => ∏ i ∈ s, P i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialCoefficientContinuous_const]
  | @insert i s hi hs =>
    simp_rw [Finset.prod_insert hi]
    exact polynomialCoefficientContinuous_mul _ _ (hP i (Finset.mem_insert_self i s))
      (hs (fun j hj => hP j (Finset.mem_insert_of_mem hj)))

/-- All actual anchor-dependent coefficients used in a factorial lift are Borel. -/
theorem dyadicFeaturePolynomial_coeff_continuous (j)
    (γ : AnchoredIndex d ℓ) (e) :
    Continuous fun x => (dyadicFeaturePolynomial j x γ).coeff e := by
  apply polynomialCoefficientContinuous_prod Finset.univ
    _ ?_ e
  intro i hi
  apply polynomialCoefficientContinuous_pow
  apply polynomialCoefficientContinuous_mul
  · exact polynomialCoefficientContinuous_const _
  · apply polynomialCoefficientContinuous_sub
    · exact polynomialCoefficientContinuous_const _
    · exact polynomialCoefficientContinuous_C _ (continuous_apply i)

end

section
open scoped ContDiff
def euclideanCoordinates (d) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Covariate d :=
  PiLp.continuousLinearEquiv 2 ℝ _

def euclideanPoint (x : Covariate d) :=
  (euclideanCoordinates d).symm x

def euclideanExtension (F : Covariate d → ℝ) :=
  F ∘ euclideanCoordinates d

@[simp] theorem euclideanCoordinates_apply (x i) : euclideanCoordinates d x i = x i := rfl

@[simp] theorem euclideanPoint_apply (x) (i : Fin d) :
    euclideanPoint x i = x i := rfl

@[simp] theorem euclideanCoordinates_point (x) :
    euclideanCoordinates d (euclideanPoint x) = x :=
  by rfl

theorem euclideanCoordinates_norm (x) :
    euclideanNorm (euclideanCoordinates d x) = ‖x‖ := by
  rw [euclideanNorm, EuclideanSpace.norm_eq]
  simp

theorem euclideanPoint_norm (x : Covariate d) :
    ‖euclideanPoint x‖ = euclideanNorm x := by
  rw [← euclideanCoordinates_norm, euclideanCoordinates_point]

theorem euclideanExtension_contDiffOn {d ℓ : ℕ} {U F } (hf : ContDiffOn ℝ ℓ F U)
    (hcube : unitCube d ⊆ U) :
    ContDiffOn ℝ ℓ (euclideanExtension F) (RoughRegime.Model.cube d) := by
  apply (hf.comp_continuousLinearMap (euclideanCoordinates d).toContinuousLinearMap).mono
  tauto

/-- The manuscript's actual open-domain sum norm implies the related
ordered-coordinate closed-cube norm, with the explicit harmless factor two. -/
theorem euclideanExtension_mem_holderBall (C : ModelConstants d)
    (F) (hf : ContDiffOn ℝ C.order F C.domain)
    (hNorm : holderNorm C.domain F C.order C.alpha ≤ ENNReal.ofReal C.holderBound) :
    euclideanExtension F ∈ RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound) := by
  have euclideanExtension_mem_holderBall_of_coordinate_bounds (hb : ∀ q ≤ C.order, ∀ σ : Fin q → Fin d, ∀ x ∈ C.domain,
      |iteratedFDeriv ℝ q F x fun j => Pi.single (σ j) 1| ≤ C.holderBound) (hm : ∀ σ : Fin C.order → Fin d, ∀ x ∈ C.domain, ∀ y ∈ C.domain,
      |iteratedFDeriv ℝ C.order F x (fun j => Pi.single (σ j) 1) -
        iteratedFDeriv ℝ C.order F y fun j => Pi.single (σ j) 1| ≤
          C.holderBound * euclideanNorm (x - y) ^ C.alpha) : euclideanExtension F ∈ RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound) := by
    have horder : RoughRegime.Model.holderOrder C.smoothness = C.order := C.order_eq.symm
    have halpha : RoughRegime.Model.holderExponent C.smoothness = C.alpha := by
      grind [RoughRegime.Model.holderExponent, ModelConstants.alpha]
    have euclideanExtension_coordinateDerivative {q : ℕ} (U) (hU : IsOpen U) (hf : ContDiffOn ℝ C.order F U) (hcube : unitCube d ⊆ U) (hq : q ≤ C.order) (σ) (x : EuclideanSpace ℝ _) (hx : x ∈ RoughRegime.Model.cube d) : RoughRegime.Model.coordinateDerivative (euclideanExtension F) q σ x =
      iteratedFDeriv ℝ q F (euclideanCoordinates d x)
        fun j => Pi.single (σ j) 1 := by
      have hqf : ContDiffOn ℝ q F U := hf.of_le (by gcongr)
      have hopen : IsOpen (euclideanCoordinates d ⁻¹' U) :=
        by tauto
      have hat : ContDiffAt ℝ q (euclideanExtension F) x :=
        (hqf.comp_continuousLinearMap (euclideanCoordinates d).toContinuousLinearMap).contDiffAt (hopen.mem_nhds (hcube hx))
      rw [(by
        unfold RoughRegime.Model.coordinateDerivative
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (RoughRegime.Model.uniqueDiffOn_cube d) hat hx] : RoughRegime.Model.coordinateDerivative (euclideanExtension F) q σ x =
        iteratedFDeriv ℝ q (euclideanExtension F) x fun j => EuclideanSpace.single (σ j) 1)]
      have he := (euclideanCoordinates d).iteratedFDerivWithin_comp_right
        F uniqueDiffOn_univ (x := x) (mem_univ _) q
      simp [iteratedFDerivWithin_univ] at he
      rw [show euclideanExtension F = F ∘ euclideanCoordinates d by rfl, he]
      rfl
    have hsup : RoughRegime.Model.derivativeSup (euclideanExtension F)
        (RoughRegime.Model.holderOrder C.smoothness) ≤ ENNReal.ofReal C.holderBound := by
      rw [horder]
      apply iSup_le; intro q
      apply iSup_le; intro hq
      apply iSup_le; intro σ
      apply iSup_le; intro x
      apply iSup_le; intro hx
      rw [euclideanExtension_coordinateDerivative C.domain C.domain_open hf
        C.cube_subset hq σ x hx]
      exact ENNReal.ofReal_le_ofReal (hb q hq σ _ (C.cube_subset hx))
    have hsem : RoughRegime.Model.holderSeminorm (euclideanExtension F) C.smoothness ≤
        ENNReal.ofReal C.holderBound := by
      unfold RoughRegime.Model.holderSeminorm
      rw [horder, halpha]
      apply iSup_le; intro σ
      apply iSup_le; intro x
      apply iSup_le; intro hx
      apply iSup_le; intro y
      apply iSup_le; intro hy
      apply iSup_le; intro hxy
      apply ENNReal.ofReal_le_ofReal
      have hmod := hm σ _ (C.cube_subset hx) _ (C.cube_subset hy)
      change |iteratedFDeriv ℝ C.order F _
          _ -
        iteratedFDeriv ℝ C.order F _
          _| ≤
        C.holderBound * euclideanNorm (euclideanCoordinates d x - euclideanCoordinates d y) ^
          C.alpha at hmod
      rw [euclideanExtension_coordinateDerivative C.domain C.domain_open hf
        C.cube_subset le_rfl σ x hx,
        euclideanExtension_coordinateDerivative C.domain C.domain_open hf
        C.cube_subset le_rfl σ y hy]
      have hnorm : euclideanNorm (euclideanCoordinates d x - euclideanCoordinates d y) =
          ‖x - y‖ := by rw [← map_sub, euclideanCoordinates_norm]
      rw [hnorm] at hmod
      exact (div_le_iff₀ (Real.rpow_pos_of_pos
        (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _)).2 hmod
    change RoughRegime.Model.holderNorm _ C.smoothness ≤ _
    unfold RoughRegime.Model.holderNorm
    rw [if_pos ⟨C.smoothness_pos, by
      rw [horder]
      exact euclideanExtension_contDiffOn hf C.cube_subset⟩]
    calc
      _ ≤ _ := add_le_add hsup hsem
      _ = _ := by
        rw [← ENNReal.ofReal_add C.holderBound_pos.le C.holderBound_pos.le]
        ring
  apply euclideanExtension_mem_holderBall_of_coordinate_bounds
  · intro q hq σ x hx
    let γ : Fin d → Fin _ := fun i =>
      ⟨(List.ofFn σ).count i,
        lt_of_le_of_lt (by simpa using List.count_le_length (l := List.ofFn σ))
          (Nat.lt_succ_of_le hq)⟩
    rw [iteratedFDeriv_coordinates_eq_multiPartial C.domain C.domain_open F C.order q hf hq σ x hx]
    exact holderNorm_derivative_bound C.domain F C.order C.alpha C.holderBound C.holderBound_pos.le hNorm γ
      (by simpa [γ, coordinate_counts_sum] using hq) x hx
  · intro σ x hx y hy
    exact ordered_coordinate_modulus C.domain C.domain_open F C.order C.alpha C.holderBound
      C.holderBound_pos.le hf hNorm σ x y hx hy

/-- Concrete polynomial in the original covariates, obtained from the true
multivariate Taylor coefficients after the Euclidean coordinate transport. -/
def modelTaylorPolynomial (C : ModelConstants d) (F : Covariate d → ℝ)
    (x) :=
  RoughRegime.Model.holderTaylorPolynomial (euclideanExtension F) C.order (euclideanPoint x)

theorem modelTaylorPolynomial_degree (C F) (x : Covariate d) :
    (modelTaylorPolynomial C F x).totalDegree ≤ C.order :=
  RoughRegime.Model.holderTaylorPolynomial_degree _ _ _

/-- Taylor approximation from the transported regularity. The final model
bridge establishes membership from the original sum of mixed partial norms. -/
theorem modelTaylorPolynomial_error_of_holderBall (C F)
    (hf : euclideanExtension F ∈
      RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound))
    (x y) (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      d ^ C.order * (2 * C.holderBound) / C.order.factorial *
        euclideanNorm (y - x) ^ C.smoothness := by
  have herr := RoughRegime.Model.holderTaylorPolynomial_error _
    C.smoothness _
    (mul_nonneg (by norm_num) C.holderBound_pos.le) hf
    (euclideanPoint x) (euclideanPoint y) hx hy
  have horder : RoughRegime.Model.holderOrder C.smoothness = C.order := C.order_eq.symm
  rw [horder] at herr
  have hdiff : euclideanPoint y - euclideanPoint x = euclideanPoint (y - x) :=
    by rfl
  rw [hdiff, euclideanPoint_norm] at herr
  exact herr

/-- The original model's regularity gives the genuine multivariate Taylor
remainder uniformly on the design cube, in every finite smoothness order. -/
theorem modelTaylorPolynomial_error (C F) (hf : ContDiffOn ℝ C.order F C.domain)
    (hNorm : holderNorm C.domain F C.order C.alpha ≤ ENNReal.ofReal C.holderBound)
    (x y) (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) :
    |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      d ^ C.order * (2 * C.holderBound) / C.order.factorial *
        euclideanNorm (y - x) ^ C.smoothness :=
  by grind [modelTaylorPolynomial_error_of_holderBall, euclideanExtension_mem_holderBall]

/-- The approximation factor depends only on dimension and smoothness order,
and retains the norm radius as a separate multiplicative factor. -/
def taylorErrorFactor (C : ModelConstants d) :=
  2 * d ^ C.order / C.order.factorial *
    Real.sqrt d ^ C.smoothness

theorem taylorErrorFactor_pos (C : ModelConstants d) :
    0 < taylorErrorFactor C := by
  have hd : 0 < (d : ℝ) := by exact_mod_cast C.dimension_pos
  unfold taylorErrorFactor
  positivity

theorem modelTaylorPolynomial_cell_error_of_holderBall
    (C F)
    (hf : euclideanExtension F ∈
      RoughRegime.Model.holderBall C.smoothness (2 * C.holderBound))
    (x y) (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    (h) (hh : 0 ≤ h) (hxy : ∀ i, |y i - x i| ≤ h) :
    |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      taylorErrorFactor C * C.holderBound * h ^ C.smoothness := by
  have hr := euclideanNorm_le_coordinate_radius _ h hh hxy
  calc
    _ ≤ _ := (by
      have herr := RoughRegime.Model.holderTaylorPolynomial_error _
        C.smoothness _
        (mul_nonneg (by norm_num) C.holderBound_pos.le) hf
        (euclideanPoint x) (euclideanPoint y) hx hy
      have horder : RoughRegime.Model.holderOrder C.smoothness = C.order := C.order_eq.symm
      rw [horder] at herr
      have hdiff : euclideanPoint y - euclideanPoint x = euclideanPoint (y - x) :=
        by rfl
      rw [hdiff, euclideanPoint_norm] at herr
      exact herr)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by unfold euclideanNorm; positivity) hr C.smoothness_pos.le) (div_nonneg (mul_nonneg (by simp)
      (mul_nonneg (by norm_num) C.holderBound_pos.le)) (Nat.cast_nonneg _))
    _ = _ := by
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hh]
      unfold taylorErrorFactor
      ring

theorem modelTaylorPolynomial_cell_error (C F) (hf : ContDiffOn ℝ C.order F C.domain)
    (hNorm : holderNorm C.domain F C.order C.alpha ≤ ENNReal.ofReal C.holderBound)
    (x y) (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    (h) (hh : 0 ≤ h) (hxy : ∀ i, |y i - x i| ≤ h) :
    |F y - MvPolynomial.eval y (modelTaylorPolynomial C F x)| ≤
      taylorErrorFactor C * C.holderBound * h ^ C.smoothness :=
  by grind [modelTaylorPolynomial_cell_error_of_holderBall, euclideanExtension_mem_holderBall]

end

/-- Pair mass of an equal-volume partition with `K` cells. -/
def partitionPairMass [Fintype ι] (p : ι → ℝ) :=
  Fintype.card ι * ∑ i, p i ^ 2

end NearlyMinimax
