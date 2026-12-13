module

public import Mathlib
public import RoughRegime.LiftTranslation

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical

namespace NearlyMinimax.LiftL2

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem independent_finset_product_integrable [IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] {Y : ι → Ω → ℝ}
    (hind : iIndepFun Y μ) (hmeas : ∀ i, Measurable (Y i))
    (hint : ∀ i, Integrable (Y i) μ) (s : Finset ι) :
    Integrable (fun ω => ∏ i ∈ s, Y i ω) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpfun : (∏ j ∈ s, Y j) = fun ω => ∏ j ∈ s, Y j ω := funext fun ω => by simp
    have hprod := (hind.indepFun_finsetProd_of_notMem hmeas hi).symm.integrable_mul
      (hint i) (hpfun ▸ ih)
    simpa only [Finset.prod_insert hi, hpfun, Pi.mul_def] using hprod

theorem coordinate_monomial_memLp_two [IsProbabilityMeasure μ]
    {n p r : ℕ} (e : Fin r ↪ Fin n) (σ : Fin r → Fin p)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (fun ω => ∏ i, X (e i) ω (σ i)) 2 μ := by
  have hm : ∀ i, Measurable fun ω => X (e i) ω (σ i) :=
    fun i => (measurable_pi_apply (σ i)).comp (hmeas (e i))
  refine (memLp_two_iff_integrable_sq (Finset.measurable_prod _ fun i _ => hm i).aestronglyMeasurable).2 ?_
  have hsqind : iIndepFun (fun i ω => X (e i) ω (σ i) ^ 2) μ :=
    ((hind.precomp e.injective).comp (fun i v => v (σ i)) fun i => measurable_pi_apply (σ i)).comp
      (fun _ y => y ^ 2) fun _ => measurable_id.pow_const 2
  simpa only [Finset.prod_pow] using independent_finset_product_integrable hsqind
    (fun i => (hm i).pow_const 2) (fun i => (hL2 (e i) (σ i)).integrable_sq) Finset.univ

private lemma coordinate_product_integral_eq_zero [IsProbabilityMeasure μ]
    {A : Type*} [Fintype A] {n p : ℕ}
    (s : A → Fin n) (σ : A → Fin p) (X : Fin n → Ω → Fin p → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0)
    (k : A) (hk : ∀ i, s i = s k → i = k) :
    (∫ ω, ∏ i, X (s i) ω (σ i) ∂μ) = 0 := by
  let F : Fin n → (Fin p → ℝ) → ℝ := fun j v => ∏ i : A with s i = j, v (σ i)
  have hF : ∀ j, Measurable (F j) := fun j => Finset.measurable_prod _ fun i _ => measurable_pi_apply (σ i)
  have hfun : (fun ω => ∏ i, X (s i) ω (σ i)) = fun ω => ∏ j, F j (X j ω) := funext fun ω => by
    dsimp [F]
    rw [← Finset.prod_fiberwise Finset.univ s fun i => X (s i) ω (σ i)]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hfind : iIndepFun (fun j ω => F j (X j ω)) μ := hind.comp F hF
  rw [hfun, hfind.integral_fun_prod_eq_prod_integral fun j => ((hF j).comp (hmeas j)).aestronglyMeasurable]
  refine Finset.prod_eq_zero (Finset.mem_univ (s k)) ?_
  have hf : Finset.univ.filter (fun i : A => s i = s k) = {k} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hk i, fun h => h ▸ rfl⟩
  simpa [F, hf] using hmean (s k) (σ k)

theorem multilinear_coordinate_expansion {p r : ℕ}
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (v : Fin r → Fin p → ℝ) :
    H v = ∑ σ : Fin r → Fin p, H (fun i => Pi.single (σ i) 1) * ∏ i, v i (σ i) := by
  have hv : v = fun i => ∑ a : Fin p, v i a • (Pi.single a (1 : ℝ) : Fin p → ℝ) :=
    funext fun i => funext fun a => by simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [H.map_sum]
  exact Finset.sum_congr rfl fun σ _ => by rw [H.map_smul_univ]; simp only [smul_eq_mul, mul_comm]

theorem multilinear_kernel_memLp_two [IsProbabilityMeasure μ]
    {n p r : ℕ} (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (e : Fin r ↪ Fin n) (X : Fin n → Ω → Fin p → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (fun ω => H fun i => X (e i) ω) 2 μ := by
  rw [show (fun ω => H fun i => X (e i) ω) =
      fun ω => ∑ σ : Fin r → Fin p, H (fun i => Pi.single (σ i) 1) * ∏ i, X (e i) ω (σ i) from
    funext fun ω => multilinear_coordinate_expansion H _]
  exact memLp_finsetSum Finset.univ fun σ _ => (coordinate_monomial_memLp_two e σ X hind hmeas hL2).const_mul _

def kernelSum {n p r : ℕ}
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  fun ω => ∑ e : Fin r ↪ Fin n, H fun i => X (e i) ω

def kernelStatistic {n p r : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  fun ω => ((r.factorial : ℝ) * (n.descFactorial r : ℝ))⁻¹ * kernelSum H.toMultilinearMap X ω

def centeredKernelExpansion {n p R : ℕ} (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) : Ω → ℝ :=
  fun ω => c + ∑ r, kernelStatistic (H r) X ω

private lemma kernelSum_memLp_two [IsProbabilityMeasure μ] {n p r : ℕ}
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j)) (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (kernelSum H X) 2 μ :=
  memLp_finsetSum Finset.univ fun e _ => multilinear_kernel_memLp_two H e X hind hmeas hL2

private lemma kernelSum_integral_eq_zero [IsProbabilityMeasure μ] {n p r : ℕ} (hr : 0 < r)
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j)) (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    (∫ ω, kernelSum H X ω ∂μ) = 0 := by
  unfold kernelSum
  rw [integral_finsetSum _ fun e _ => (multilinear_kernel_memLp_two H e X hind hmeas hL2).integrable one_le_two]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hexp (ω : Ω) := multilinear_coordinate_expansion H (fun i => X (e i) ω)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun σ _ => ((coordinate_monomial_memLp_two e σ X hind hmeas hL2).integrable one_le_two).const_mul _]
  exact Finset.sum_eq_zero fun σ _ => by
    rw [integral_const_mul, coordinate_product_integral_eq_zero e σ X hind hmeas hmean ⟨0, hr⟩ (fun _ hi => e.injective hi), mul_zero]

private lemma kernelSum_covariance_same_range [IsProbabilityMeasure μ] {n p r t : ℕ}
    (hr : 0 < r) (ht : 0 < t)
    (H : MultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (G : MultilinearMap ℝ (fun _ : Fin t => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j)) (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    covariance (kernelSum H X) (kernelSum G X) μ =
      ∑ e : Fin r ↪ Fin n, ∑ f : Fin t ↪ Fin n with Set.range e.toFun = Set.range f.toFun,
        ∫ ω, H (fun i => X (e i) ω) * G (fun i => X (f i) ω) ∂μ := by
  have hint (e : Fin r ↪ Fin n) (f : Fin t ↪ Fin n) :
      Integrable (fun ω => H (fun i => X (e i) ω) * G (fun i => X (f i) ω)) μ :=
    ((multilinear_kernel_memLp_two H e X hind hmeas hL2).integrable_mul
      (multilinear_kernel_memLp_two G f X hind hmeas hL2)).congr (Filter.Eventually.of_forall fun _ => rfl)
  have horth_left : ∀ {r' t' : ℕ} (H' : MultilinearMap ℝ (fun _ : Fin r' => Fin p → ℝ) ℝ)
      (G' : MultilinearMap ℝ (fun _ : Fin t' => Fin p → ℝ) ℝ)
      (e : Fin r' ↪ Fin n) (f : Fin t' ↪ Fin n) (k : Fin r'), e k ∉ Set.range f →
      (∫ ω, H' (fun i => X (e i) ω) * G' (fun i => X (f i) ω) ∂μ) = 0 := fun {r' t'} H' G' e f k hk => by
    have hexp (ω : Ω) : H' (fun i => X (e i) ω) * G' (fun i => X (f i) ω) =
        ∑ σ : Fin r' → Fin p, ∑ τ : Fin t' → Fin p,
          (H' (fun i => Pi.single (σ i) 1) * G' (fun i => Pi.single (τ i) 1)) *
          ((∏ i, X (e i) ω (σ i)) * ∏ i, X (f i) ω (τ i)) := by
      rw [multilinear_coordinate_expansion H', multilinear_coordinate_expansion G', Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    have hci (σ : Fin r' → Fin p) (τ : Fin t' → Fin p) :
        Integrable (fun ω => (∏ i, X (e i) ω (σ i)) * ∏ i, X (f i) ω (τ i)) μ :=
      ((coordinate_monomial_memLp_two e σ X hind hmeas hL2).integrable_mul
        (coordinate_monomial_memLp_two f τ X hind hmeas hL2)).congr (Filter.Eventually.of_forall fun _ => rfl)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => (hci σ τ).const_mul _]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [integral_finsetSum _ fun τ _ => (hci σ τ).const_mul _]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [integral_const_mul]
    have h0 := coordinate_product_integral_eq_zero (Sum.elim e f) (Sum.elim σ τ) X hind hmeas hmean (Sum.inl k)
      (fun i hi => by cases i with | inl i => exact congrArg Sum.inl (e.injective hi) | inr i => exact (hk ⟨i, hi⟩).elim)
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr] at h0
    rw [h0, mul_zero]
  unfold covariance
  rw [kernelSum_integral_eq_zero hr H X hind hmeas hL2 hmean,
    kernelSum_integral_eq_zero ht G X hind hmeas hL2 hmean]
  simp only [sub_zero]; unfold kernelSum
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => hint e f]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_finsetSum _ fun f _ => hint e f]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
  have hef : Set.range e ≠ Set.range f := by simpa using hf
  by_cases hsub : Set.range e ⊆ Set.range f
  · obtain ⟨_, ⟨k, rfl⟩, hke⟩ := Set.not_subset.mp fun h => hef (Set.Subset.antisymm hsub h)
    simpa only [mul_comm] using horth_left G H f e k hke
  · obtain ⟨_, ⟨k, rfl⟩, hkf⟩ := Set.not_subset.mp hsub
    exact horth_left H G e f k hkf

theorem centeredKernelExpansion_memLp_two [IsProbabilityMeasure μ] {n p R : ℕ} (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j)) (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (centeredKernelExpansion c H X) 2 μ :=
  (memLp_const c).add (memLp_finsetSum Finset.univ fun r _ =>
    (kernelSum_memLp_two (H r).toMultilinearMap X hind hmeas hL2).const_mul _)

theorem centeredKernelExpansion_expectation [IsProbabilityMeasure μ] {n p R : ℕ} (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (X : Fin n → Ω → Fin p → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ j, Measurable (X j)) (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    (∫ ω, centeredKernelExpansion c H X ω ∂μ) = c := by
  unfold centeredKernelExpansion
  have hst (r : Fin R) : Integrable (kernelStatistic (H r) X) μ :=
    ((kernelSum_memLp_two (H r).toMultilinearMap X hind hmeas hL2).const_mul _).integrable one_le_two
  rw [integral_add (integrable_const c) (integrable_finsetSum _ fun r _ => hst r),
    integral_const, integral_finsetSum _ fun r _ => hst r]
  have hz : (∑ r : Fin R, ∫ ω, kernelStatistic (H r) X ω ∂μ) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      unfold kernelStatistic
      rw [integral_const_mul, kernelSum_integral_eq_zero (Nat.succ_pos _) _ X hind hmeas hL2 hmean, mul_zero]
  simp [hz]

theorem centeredKernelExpansion_variance [IsProbabilityMeasure μ] {n p R : ℕ} (c : ℝ)
    (H : (r : Fin R) → ContinuousMultilinearMap ℝ (fun _ : Fin (r.val + 1) => Fin p → ℝ) ℝ)
    (hsym : ∀ r (σ : Equiv.Perm (Fin (r.val + 1))) v, H r (fun i => v (σ i)) = H r v)
    (X : Fin n → Ω → Fin p → ℝ) (hR : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = 0) :
    variance (centeredKernelExpansion c H X) μ =
      ∑ r : Fin R, (((r.val + 1).factorial : ℝ) * (n.descFactorial (r.val + 1) : ℝ))⁻¹ *
        ∫ ω, H r (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hR) i) ω) ^ 2 ∂μ := by
  have hstats (r : Fin R) : MemLp (kernelStatistic (H r) X) 2 μ :=
    (kernelSum_memLp_two (H r).toMultilinearMap X hind hmeas hL2).const_mul _
  unfold centeredKernelExpansion
  rw [variance_const_add (memLp_finsetSum Finset.univ fun r _ => hstats r).aestronglyMeasurable c,
    variance_fun_sum hstats]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [covariance_self (hstats r).aemeasurable]
    unfold kernelStatistic
    let k := r.val + 1
    have hkn : k ≤ n := (Nat.succ_le_of_lt r.isLt).trans hR
    let e₀ := Fin.castLEEmb hkn
    rw [variance_const_mul, ← covariance_self (kernelSum_memLp_two (H r).toMultilinearMap X hind hmeas hL2).aemeasurable,
      kernelSum_covariance_same_range (Nat.succ_pos _) (Nat.succ_pos _) (H r).toMultilinearMap (H r).toMultilinearMap X hind hmeas hL2 hmean]
    have hperm (e f : Fin k ↪ Fin n) (hef : Set.range f = Set.range e) :
        ∃ σ : Equiv.Perm (Fin k), ∀ i, e (σ i) = f i :=
      ⟨(Equiv.ofInjective f f.injective).trans ((Set.equivOfEq hef).trans (Equiv.ofInjective e e.injective).symm),
        fun i => Equiv.apply_ofInjective_symm e.injective _⟩
    have hs (e : Fin k ↪ Fin n) :
        (∑ f : Fin k ↪ Fin n with Set.range e.toFun = Set.range f.toFun,
          ∫ ω, H r (fun i => X (e i) ω) * H r (fun i => X (f i) ω) ∂μ) =
        (k.factorial : ℝ) * ∫ ω, H r (fun i => X (e₀ i) ω) ^ 2 ∂μ := by
      have hfeq : Finset.univ.filter (fun f : Fin k ↪ Fin n => Set.range e.toFun = Set.range f.toFun) =
          Finset.univ.filter (fun f : Fin k ↪ Fin n => Set.range f.toFun = Set.range e.toFun) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
      rw [hfeq]
      have hterm : ∀ f ∈ Finset.univ.filter (fun f : Fin k ↪ Fin n => Set.range f.toFun = Set.range e.toFun),
          (∫ ω, H r (fun i => X (e i) ω) * H r (fun i => X (f i) ω) ∂μ) =
            ∫ ω, H r (fun i => X (e₀ i) ω) ^ 2 ∂μ := fun f hf => by
        obtain ⟨σ, hσ⟩ := hperm e f (Finset.mem_filter.mp hf).2
        have hH (ω : Ω) : H r (fun i => X (f i) ω) = H r (fun i => X (e i) ω) := by
          rw [show (fun i => X (f i) ω) = fun i => X (e (σ i)) ω from funext fun i => by rw [hσ]]
          exact hsym r σ (fun i => X (e i) ω)
        simp_rw [hH, ← pow_two]
        exact ((IdentDistrib.pi (fun i => hid (e i) (e₀ i)) (hind.precomp e.injective)
          (hind.precomp e₀.injective)).comp ((H r).cont.pow 2).measurable).integral_eq
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype]
      have hbij : Function.Bijective (fun σ : Equiv.Perm (Fin k) =>
          (⟨σ.toEmbedding.trans e, by ext j; exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩⟩ :
            {f : Fin k ↪ Fin n // Set.range f.toFun = Set.range e.toFun})) :=
        ⟨fun σ τ h => Equiv.ext fun i => e.injective (congrArg (fun f => f.val i) h),
          fun f => let ⟨σ, hσ⟩ := hperm e f.val f.property; ⟨σ, Subtype.ext (Function.Embedding.ext hσ)⟩⟩
      rw [← Fintype.card_congr (Equiv.ofBijective _ hbij), Fintype.card_perm, Fintype.card_fin]
    change _ * (∑ e : Fin k ↪ Fin n, ∑ f : Fin k ↪ Fin n with Set.range e.toFun = Set.range f.toFun,
      ∫ ω, H r (fun i => X (e i) ω) * H r (fun i => X (f i) ω) ∂μ) = _
    simp_rw [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin]
    have hfac : ((r.val + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r.val + 1)
    have hdesc : (n.descFactorial (r.val + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne'
    dsimp only [k, e₀]; field_simp
  · intro t _ htr
    unfold kernelStatistic
    rw [covariance_const_mul_left, covariance_const_mul_right,
      kernelSum_covariance_same_range (Nat.succ_pos _) (Nat.succ_pos _) _ _ X hind hmeas hL2 hmean]
    have hrt : r.val + 1 ≠ t.val + 1 := fun h => htr (Fin.ext (by omega))
    have hzero : ∀ e : Fin (r.val + 1) ↪ Fin n,
        Finset.univ.filter (fun f : Fin (t.val + 1) ↪ Fin n => Set.range e.toFun = Set.range f.toFun) = ∅ := fun e =>
      Finset.eq_empty_iff_forall_notMem.mpr fun f hf => hrt <| by
        have := Fintype.card_congr ((Equiv.ofInjective e e.injective).trans
          ((Set.equivOfEq (Finset.mem_filter.mp hf).2).trans (Equiv.ofInjective f f.injective).symm))
        simpa using this
    rw [Finset.sum_eq_zero fun e _ => by rw [hzero e, Finset.sum_empty]]
    ring
  · exact fun h => (h (Finset.mem_univ r)).elim

theorem centerObservations_l2 [IsProbabilityMeasure μ] {n p : ℕ}
    (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a) :
    iIndepFun (fun j ω => X j ω - m) μ ∧
      (∀ j, Measurable fun ω => X j ω - m) ∧
      (∀ i j, IdentDistrib (fun ω => X i ω - m) (fun ω => X j ω - m) μ μ) ∧
      (∀ j a, MemLp (fun ω => X j ω a - m a) 2 μ) ∧
      (∀ j a, ∫ ω, X j ω a - m a ∂μ = 0) :=
  ⟨hind.comp (fun _ v => v - m) (fun _ => measurable_id.sub_const m),
    fun j => (hmeas j).sub_const m,
    fun i j => (hid i j).comp (measurable_id.sub_const m),
    fun j a => (hL2 j a).sub (memLp_const (m a)),
    fun j a => by rw [integral_sub ((hL2 j a).integrable one_le_two) (integrable_const _), integral_const, hmean]; simp⟩

omit [MeasurableSpace Ω] in
theorem polynomialLift_centering_l2 {n p R : ℕ}
    (F : MvPolynomial (Fin p) ℝ) (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n) :
    RoughRegime.Upper.polynomialLift F X =
      centeredKernelExpansion (MvPolynomial.eval m F)
        (fun r : Fin R => iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m)
        (fun j ω => X j ω - m) := by
  rw [RoughRegime.LiftTranslation.polynomialLift_eq_centeredDerivativeLift F X m hdeg hRn]; rfl

theorem polynomialLift_memLp_two_l2 [IsProbabilityMeasure μ] {n p R : ℕ}
    (F : MvPolynomial (Fin p) ℝ) (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ) :
    MemLp (RoughRegime.Upper.polynomialLift F X) 2 μ := by
  rw [polynomialLift_centering_l2 F X m hdeg hRn]
  exact centeredKernelExpansion_memLp_two _ _ _
    (hind.comp (fun _ v => v - m) fun _ => measurable_id.sub_const m)
    (fun j => (hmeas j).sub_const m) (fun j a => (hL2 j a).sub (memLp_const (m a)))

theorem polynomialLift_expectation_l2 [IsProbabilityMeasure μ] {n p R : ℕ}
    (F : MvPolynomial (Fin p) ℝ) (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a) :
    (∫ ω, RoughRegime.Upper.polynomialLift F X ω ∂μ) = MvPolynomial.eval m F := by
  obtain ⟨hi, hm, _, hlp, hzero⟩ := centerObservations_l2 X m hind hmeas hid hL2 hmean
  rw [polynomialLift_centering_l2 F X m hdeg hRn]
  exact centeredKernelExpansion_expectation _ _ _ hi hm hlp hzero

private lemma product_kernel_square_integrable_l2 [IsProbabilityMeasure μ] {p r : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (A : Fin r → Ω → Fin p → ℝ) (hm : ∀ i, Measurable (A i))
    (hL2 : ∀ i a, MemLp (fun ω => A i ω a) 2 μ) :
    Integrable (fun ω : Fin r → Ω => H (fun i => A i (ω i)) ^ 2) (Measure.pi fun _ => μ) :=
  (multilinear_kernel_memLp_two H.toMultilinearMap (Function.Embedding.refl _)
    (fun i (ω : Fin r → Ω) => A i (ω i)) (iIndepFun_pi fun i => (hm i).aemeasurable)
    (fun i => (hm i).comp (measurable_pi_apply i))
    (fun i a => (hL2 i a).comp_measurePreserving (measurePreserving_eval (fun _ : Fin r => μ) i))).integrable_sq

private lemma multilinear_iid_centering_square_le_l2 (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p r : ℕ} (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Ω → Fin p → ℝ) (hm : Measurable X) (hL2 : ∀ a, MemLp (fun ω => X ω a) 2 μ)
    (m : Fin p → ℝ) (hmean : ∀ a, ∫ ω, X ω a ∂μ = m a) :
    (∫ ω, H (fun j => X (ω j) - m) ^ 2 ∂Measure.pi fun _ : Fin r => μ) ≤
      ∫ ω, H (fun j => X (ω j)) ^ 2 ∂Measure.pi fun _ : Fin r => μ := by
  induction r with
  | zero => exact le_of_eq (by congr 1; funext ω; congr 2; funext j; exact Fin.elim0 j)
  | succ r ih =>
    let Y : Ω → Fin p → ℝ := fun ω => X ω - m
    have hY : Measurable Y := hm.sub measurable_const
    have hYlp : ∀ a, MemLp (fun ω => Y ω a) 2 μ := fun a => (hL2 a).sub (memLp_const (m a))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => Ω) 0
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0
    have hcons : ∀ (A B : Ω → Fin p → ℝ), Measurable A → Measurable B →
        (∀ a, MemLp (fun ω => A ω a) 2 μ) → (∀ a, MemLp (fun ω => B ω a) 2 μ) →
        Integrable (fun xy : Ω × (Fin r → Ω) => H (Fin.cons (A xy.1) fun j => B (xy.2 j)) ^ 2)
          (μ.prod (Measure.pi fun _ : Fin r => μ)) := fun A B hA hB hLA hLB => by
      let C : Fin (r + 1) → Ω → Fin p → ℝ := Fin.cons A fun _ => B
      have hC : ∀ i, Measurable (C i) := fun i => by cases i using Fin.cases <;> simp [C, hA, hB]
      have hLC : ∀ i a, MemLp (fun ω => C i ω a) 2 μ := fun i a => by
        cases i using Fin.cases
        · simpa [C] using hLA a
        · simpa [C] using hLB a
      refine ((he.symm e).integrable_comp_of_integrable (product_kernel_square_integrable_l2 H C hC hLC)).congr
        (Filter.Eventually.of_forall fun xy => ?_)
      change H (fun i => C i (e.symm xy i)) ^ 2 = _
      congr 2; funext i; cases i using Fin.cases <;> simp [C, e]
    have hpi : ∀ (A : Ω → Fin p → ℝ), Measurable A → (∀ a, MemLp (fun ω => A ω a) 2 μ) →
        (∫ ω, H (fun j => A (ω j)) ^ 2 ∂Measure.pi fun _ : Fin (r + 1) => μ) =
          ∫ x, ∫ y, H (Fin.cons (A x) fun j => A (y j)) ^ 2 ∂Measure.pi (fun _ : Fin r => μ) ∂μ := fun A hA hLA => by
      have hf := product_kernel_square_integrable_l2 H (fun _ => A) (fun _ => hA) (fun _ => hLA)
      rw [← (he.symm e).integral_comp' (fun ω => H (fun j => A (ω j)) ^ 2)]
      change (∫ xy, ((fun ω => H (fun j => A (ω j)) ^ 2) ∘ e.symm) xy ∂μ.prod (Measure.pi fun _ : Fin r => μ)) = _
      rw [integral_prod _ ((he.symm e).integrable_comp_of_integrable hf)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
      dsimp only [Function.comp_def]; congr 2; funext j; cases j using Fin.cases <;> simp [e]
    have hc := hcons Y Y hY hY hYlp hYlp
    have hmix := hcons X Y hm hY hL2 hYlp
    have hu := hcons X X hm hm hL2 hL2
    have hXi : Integrable X μ := integrable_pi_iff.mpr fun a => (hL2 a).integrable one_le_two
    have hXv : (∫ ω, X ω ∂μ) = m := funext fun a =>
      ((ContinuousLinearMap.proj a : (Fin p → ℝ) →L[ℝ] ℝ).integral_comp_comm hXi).symm.trans (hmean a)
    calc _ = ∫ x, ∫ y, H (Fin.cons (Y x) fun j => Y (y j)) ^ 2 ∂Measure.pi (fun _ : Fin r => μ) ∂μ := hpi Y hY hYlp
      _ = ∫ y, ∫ x, H (Fin.cons (Y x) fun j => Y (y j)) ^ 2 ∂μ ∂Measure.pi (fun _ : Fin r => μ) := integral_integral_swap hc
      _ ≤ ∫ y, ∫ x, H (Fin.cons (X x) fun j => Y (y j)) ^ 2 ∂μ ∂Measure.pi (fun _ : Fin r => μ) :=
        integral_mono_ae hc.integral_prod_right hmix.integral_prod_right (Filter.Eventually.of_forall fun y => by
          let L : (Fin p → ℝ) →L[ℝ] ℝ :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin p → ℝ) ℝ fun j => Y (y j)).comp H.curryLeft
          have hLX : Measurable fun ω => L (X ω) := L.continuous.measurable.comp hm
          have hv := variance_le_expectation_sq (μ := μ) hLX.aestronglyMeasurable
          rw [variance_eq_integral hLX.aemeasurable, L.integral_comp_comm hXi, hXv] at hv
          simp_rw [← map_sub] at hv
          simpa only [L, Y, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
            ContinuousMultilinearMap.curryLeft_apply, Pi.pow_apply] using hv)
      _ = ∫ x, ∫ y, H (Fin.cons (X x) fun j => Y (y j)) ^ 2 ∂Measure.pi (fun _ : Fin r => μ) ∂μ := (integral_integral_swap hmix).symm
      _ ≤ ∫ x, ∫ y, H (Fin.cons (X x) fun j => X (y j)) ^ 2 ∂Measure.pi (fun _ : Fin r => μ) ∂μ :=
        integral_mono_ae hmix.integral_prod_left hu.integral_prod_left (Filter.Eventually.of_forall fun x => by
          simpa only [ContinuousMultilinearMap.curryLeft_apply] using ih (H.curryLeft (X x)))
      _ = _ := (hpi X hm hL2).symm

theorem independent_centering_square_le_l2 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {p r : ℕ}
    (H : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin p → ℝ) ℝ)
    (X : Fin r → Ω → Fin p → ℝ) (hm : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ i a, MemLp (fun ω => X i ω a) 2 μ)
    (m : Fin p → ℝ) (hmean : ∀ i a, ∫ ω, X i ω a ∂μ = m a) :
    (∫ ω, H (fun i => X i ω - m) ^ 2 ∂μ) ≤ ∫ ω, H (fun i => X i ω) ^ 2 ∂μ := by
  by_cases hr : r = 0
  · subst r; exact le_of_eq (by congr 1; funext ω; congr 2; funext i; exact Fin.elim0 i)
  · let j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hjointLaw : IdentDistrib (fun ω i => X i ω) (fun ω : Fin r → Ω => fun i => X j (ω i))
        μ (Measure.pi fun _ => μ) :=
      ⟨(measurable_pi_iff.mpr hm).aemeasurable,
        (measurable_pi_iff.mpr fun i => (hm j).comp (measurable_pi_apply i)).aemeasurable, by
        rw [hind.map_fun_eq_pi_map fun i => (hm i).aemeasurable, Measure.pi_map_pi fun _ => (hm j).aemeasurable]
        congr 1; funext i; exact (hid i j).map_eq⟩
    have hc : Measurable (fun v : Fin r → Fin p → ℝ => H (fun i => v i - m) ^ 2) :=
      (H.coe_continuous.measurable.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply i).sub measurable_const)).pow_const 2
    rw [show (∫ ω, H (fun i => X i ω - m) ^ 2 ∂μ) = _ from (hjointLaw.comp hc).integral_eq,
      show (∫ ω, H (fun i => X i ω) ^ 2 ∂μ) = _ from (hjointLaw.comp (H.coe_continuous.measurable.pow_const 2)).integral_eq]
    exact multilinear_iid_centering_square_le_l2 μ H (X j) (hm j) (hL2 j) m (hmean j)

theorem descFactorial_lower_bound {n R k : ℕ} (hRn : R ≤ n) (hkR : k ≤ R)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1) :
    Λ ^ k ≤ (n.descFactorial k : ℝ) := by
  have hbase : Λ ≤ ((n + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have : (k : ℝ) ≤ R := by exact_mod_cast hkR
    linarith
  exact (pow_le_pow_left₀ hΛ hbase k).trans (by exact_mod_cast Nat.pow_sub_le_descFactorial n k)

theorem polynomialLift_variance_le_raw_power_l2 [IsProbabilityMeasure μ]
    {n p R : ℕ} (F : MvPolynomial (Fin p) ℝ) (X : Fin n → Ω → Fin p → ℝ) (m : Fin p → ℝ)
    (hdeg : F.totalDegree ≤ R) (hRn : R ≤ n)
    (hind : iIndepFun X μ) (hmeas : ∀ j, Measurable (X j))
    (hid : ∀ i j, IdentDistrib (X i) (X j) μ μ)
    (hL2 : ∀ j a, MemLp (fun ω => X j ω a) 2 μ)
    (hmean : ∀ j a, ∫ ω, X j ω a ∂μ = m a)
    (Λ : ℝ) (hΛ : 0 < Λ) (hΛn : Λ ≤ (n : ℝ) - R + 1) :
    variance (RoughRegime.Upper.polynomialLift F X) μ ≤
      ∑ r : Fin R, (((r.val + 1).factorial : ℝ) * Λ ^ (r.val + 1))⁻¹ *
        ∫ ω, (iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m
          (fun i => X (Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hRn) i) ω)) ^ 2 ∂μ := by
  obtain ⟨hi, hm, hid', hlp, hzero⟩ := centerObservations_l2 X m hind hmeas hid hL2 hmean
  rw [polynomialLift_centering_l2 F X m hdeg hRn,
    centeredKernelExpansion_variance _ _ (fun _ σ v => (AnalyticOnNhd.eval_mvPolynomial F).analyticOn.iteratedFDeriv_comp_perm v σ) _ hRn hi hm hid' hlp hzero]
  refine Finset.sum_le_sum fun r _ => ?_
  let e := Fin.castLEEmb ((Nat.succ_le_of_lt r.isLt).trans hRn)
  have h1 := independent_centering_square_le_l2 μ
    (iteratedFDeriv ℝ (r.val + 1) (fun x => MvPolynomial.eval x F) m)
    (fun i => X (e i)) (fun i => hmeas (e i))
    (hind.precomp e.injective) (fun i j => hid (e i) (e j)) (fun i a => hL2 (e i) a) m (fun i a => hmean (e i) a)
  have hb := descFactorial_lower_bound hRn (Nat.succ_le_of_lt r.isLt) hΛ.le hΛn
  have hfac : 0 < ((r.val + 1).factorial : ℝ) := by positivity
  have hpow : 0 < Λ ^ (r.val + 1) := pow_pos hΛ _
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans <|
    mul_le_mul_of_nonneg_right ((inv_le_inv₀ (mul_pos hfac (hpow.trans_le hb)) (mul_pos hfac hpow)).2
      (mul_le_mul_of_nonneg_left hb hfac.le)) (integral_nonneg fun _ => sq_nonneg _)

end NearlyMinimax.LiftL2
