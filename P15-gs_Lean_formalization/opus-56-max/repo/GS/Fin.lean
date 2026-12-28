import GS.Alg
open Matrix Polynomial NormedSpace Filter Topology
open scoped ContDiff
namespace GS
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) 𝕜

theorem cd_tr {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] {f : G → G} (h : ContDiff ℝ ⊤ f) (e : F →ₗ[ℝ] G) (e' : G →ₗ[ℝ] F) :
    ContDiff ℝ ⊤ fun x => e' (f (e x)) := e'.toContinuousLinearMap.contDiff.comp (h.comp e.toContinuousLinearMap.contDiff)

section
open scoped Matrix.Norms.Operator
theorem exp_cd_op : ContDiff ℝ ⊤ (exp : M → M) := 
  let _ := NormedAlgebra.restrictScalars ℚ ℝ M
  contDiff_iff_contDiffAt.2 fun x => (exp_analytic x).contDiffAt

theorem exp_orbit {𝒜 : StarSubalgebra ℝ (M × M)} {x u : M × M} (P : M) (h : x ∈ 𝒜 ∧ star x = -x) (hu : u ∈ 𝒜) (hu' : u ∈ unitary (M × M)) :
    ∃ v ∈ 𝒜, v ∈ unitary (M × M) ∧ v.1 * P * star v.2 = exp x.1 * (u.1 * P * star u.2) * exp (-x.2) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ M
  have h2 : star x.2 = -x.2 := congrArg Prod.snd h.2
  have e : ((exp x.1, exp x.2) : M × M) = exp x := Prod.ext (Prod.fst_exp x).symm (Prod.snd_exp x).symm
  have a := Unitary.mem_iff.1 (exp_unit (congrArg Prod.fst h.2))
  have b := Unitary.mem_iff.1 (exp_unit h2)
  refine ⟨(exp x.1, exp x.2) * u, mul_mem (e ▸ NormedSpace.exp_mem (s := 𝒜) (Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule 𝒜.toSubalgebra)) h.1) hu,
    mul_mem (Unitary.mem_iff.2 ⟨Prod.ext a.1 b.1, Prod.ext a.2 b.2⟩) hu', ?_⟩
  change exp x.1 * u.1 * P * star (exp x.2 * u.2) = _
  rw [star_mul, star_eq_conjTranspose (exp _), ← exp_conjTranspose, ← star_eq_conjTranspose, h2]
  simp only [mul_assoc]

theorem de' (u v L : M →ₗ[ℝ] M) (A : M) (hL : ∀ x, L x = u x * A + A * v x) : HasFDerivAt (fun x => exp (u x) * A * exp (v x)) L.toContinuousLinearMap 0 :=
  (de u.toContinuousLinearMap v.toContinuousLinearMap A hL).hasFDerivAt

theorem cpt (𝒜 : StarSubalgebra ℝ (M × M)) : IsCompact {u : M × M | u ∈ 𝒜 ∧ u ∈ unitary (M × M)} := by
  have h : IsCompact (Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1 : Set M) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine (h.prod h).of_isClosed_subset ((Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule 𝒜.toSubalgebra)).inter isClosed_unitary) fun u hu => ?_
  have ⟨h1, h2⟩ := Unitary.mem_iff.1 hu.2
  exact ⟨fun i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (Unitary.mem_iff.2 ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩) i j),
    fun i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (Unitary.mem_iff.2 ⟨congrArg Prod.snd h1, congrArg Prod.snd h2⟩) i j)⟩

theorem orb {𝒜 : StarSubalgebra ℝ (M × M)} {p θ : M × M →ₗ[ℝ] M × M} (hp : ∀ x, p x = x ↔ x ∈ 𝒜 ∧ star x = -x) (hpp : ∀ x, p (p x) = p x)
    (hθ : ∀ x, p (θ x) = θ x) {P X : M} (hX : ∀ x, (p x - θ x).1 * X = X * (p x - θ x).2) {t : Set M} (ht : ∀ᶠ x in 𝓝 0, exp (θ x).1 * X * exp (-(θ x).2) ∈ t) :
    ∀ᶠ Y in 𝓝 X, (∃ u ∈ 𝒜, u ∈ unitary (M × M) ∧ u.1 * P * star u.2 = Y) → Y ∈ t :=
  @orbit_nhds M _ _ _ _ ⟨continuous_id.matrix_conjTranspose⟩ _ 𝒜 (cpt 𝒜) (Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule 𝒜.toSubalgebra)) p.toContinuousLinearMap θ.toContinuousLinearMap hp hpp hθ P X hX t ht
end
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem exp_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ fun x => (exp (f x) : M) :=
  (@cd_tr M M _ _ Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace _ _ _ exp_cd_op .id .id).comp hf
theorem mul_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → M} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) : ContDiff ℝ ⊤ fun x => (f x * g x : M) :=
  (LinearMap.mul ℝ M).toContinuousBilinearMap.isBoundedBilinearMap.contDiff.comp (hf.prodMk hg)
theorem ct_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ fun x => ((f x)ᴴ : M) :=
  (conjTransposeLinearEquiv (Fin n) (Fin n) ℝ 𝕜).toLinearMap.toContinuousLinearMap.contDiff.comp hf

theorem orbit_geom (𝒜 : StarSubalgebra ℝ (M × M)) (P : M) :
    GSPalomar.EmbeddedGeometry (fun A B : M => frob A B) {X | ∃ u ∈ 𝒜, u ∈ unitary (M × M) ∧ u.1 * P * star u.2 = X} fun X Z => ∃ x ∈ 𝒜, star x = -x ∧ Tl X x = Z := by
  obtain ⟨p, f, hp, hpp, H⟩ := alg 𝒜 P
  let w (X : M) : Module.End ℝ M := aeval (NN p X) f
  let θ X Z := p (Tr X (w X Z))
  have cp : ContDiff ℝ ⊤ p := p.toContinuousLinearMap.contDiff
  have cT : ContDiff ℝ ⊤ fun q : M × M => Tr q.1 q.2 := (mul_cd contDiff_snd (ct_cd contDiff_fst)).prodMk (mul_cd (ct_cd contDiff_fst) contDiff_snd).neg
  have cN : ContDiff ℝ ⊤ fun q : M × M => NN p q.1 q.2 := (mul_cd (cp.comp cT).fst contDiff_fst).add (mul_cd contDiff_fst (cp.comp cT).snd).neg
  have cw : ContDiff ℝ ⊤ fun q : M × M => w q.1 q.2 := by
    refine f.induction_on (motive := fun g => ContDiff ℝ ⊤ fun q : M × M => aeval (NN p q.1) g q.2) (fun a => ?_) (fun g h hg hh => ?_) fun k a h => ?_
    · simpa [Algebra.algebraMap_eq_smul_one] using contDiff_snd.const_smul a
    · simpa using hg.add hh
    · have := h.comp (contDiff_fst.prodMk cN)
      have s (N : Module.End ℝ M) Y : aeval N (C a * .X ^ (k + 1)) Y = aeval N (C a * .X ^ k) (N Y) := by rw [pow_succ, ← mul_assoc, aeval_mul, aeval_X]; rfl
      simp only [s]
      exact this
  have cθ : ContDiff ℝ ⊤ fun q : M × M => θ q.1 q.2 := cp.comp (cT.comp (contDiff_fst.prodMk cw))
  let r (X Z : M) : M := exp (θ X Z).1 * X * exp (-(θ X Z).2)
  let π (X : M) : M →L[ℝ] M := (NN p X ∘ₗ w X).toContinuousLinearMap
  have hr : ContDiff ℝ ⊤ fun q : M × M => r q.1 q.2 := mul_cd (mul_cd (exp_cd cθ.fst) contDiff_fst) (exp_cd cθ.snd.neg)
  have hπ := cN.comp (contDiff_fst.prodMk cw)
  refine geom (E := LinearMap.range (NN p P)) (r := r) (π := π) hr hπ ?_ (fun X => by simp [r, θ]) ?_ ?_ ?_ ?_ ⟨fun A h => frob_pos (h A), fun A h => frob_pos (h A)⟩ ?_
  · rintro _ ⟨u, hu, hu', rfl⟩ Z
    exact exp_orbit P ((hp _).1 (hpp _)) hu hu'
  · intro X
    exact de' (.fst .. ∘ₗ p ∘ₗ Tr X ∘ₗ w X) (-.snd .. ∘ₗ p ∘ₗ Tr X ∘ₗ w X) (NN p X ∘ₗ w X) X fun Z => congrArg ((θ X Z).1 * X + ·) (mul_neg ..).symm
  · rintro _ ⟨u, hu, hu', rfl⟩
    refine ⟨(.mulLeft ℝ u.1 ∘ₗ .mulRight ℝ (star u.2) ∘ₗ Submodule.subtype _).toContinuousLinearMap, 
      ((NN p P).rangeRestrict ∘ₗ w P ∘ₗ .mulLeft ℝ (star u.1) ∘ₗ .mulRight ℝ u.2).toContinuousLinearMap, fun ⟨e, y, he⟩ => Subtype.ext ?_, fun Z => ?_⟩
    · have ⟨h1, h2⟩ := Unitary.mem_iff.1 hu'
      have h3 : star u.1 * (u.1 * (e * star u.2) * u.2) = e := by
        rw [mul_assoc, ← mul_assoc, show star u.1 * u.1 = 1 from congrArg Prod.fst h1, one_mul, mul_assoc, show star u.2 * u.2 = 1 from congrArg Prod.snd h1, mul_one]
      change NN p P (w P (star u.1 * (u.1 * (e * star u.2) * u.2))) = e
      rw [h3, ← he]
      have := (H 1 (one_mem _) (one_mem _)).2.2 (Tr P y)
      simp at this
      exact this
    · change u.1 * (NN p P (w P (star u.1 * (Z * u.2))) * star u.2) = _
      rw [← mul_assoc, ← mul_assoc]
      exact ((H u hu hu').1 Z).symm
  · rintro X hX t ht
    obtain ⟨u, hu, hu', rfl⟩ := id hX
    set X := u.1 * P * star u.2
    have h2 := (H u hu hu').2.2
    refine eventually_nhdsWithin_iff.2 (orb (P := P) (X := X) hp hpp (θ := p ∘ₗ Tr X ∘ₗ w X ∘ₗ Tl X ∘ₗ p) (fun x => hpp _) (fun x => add_neg_eq_zero.1 ?_) ?_)
    · change Tl X (p x - _) = 0
      rw [map_sub, sub_eq_zero]
      exact (h2 x).symm
    · filter_upwards [((Tl X ∘ₗ p).toContinuousLinearMap.continuous.tendsto' 0 0 (map_zero _)).eventually ht] with x hx
      have : r X (π X (Tl X (p x))) ∈ t := hx
      rwa [show π X _ = _ from h2 x] at this
  · rintro _ ⟨u, hu, hu', rfl⟩ Z
    exact ⟨fun ⟨x, h1, h2, h⟩ => by rw [← h, ← (hp x).2 ⟨h1, h2⟩]; exact (H u hu hu').2.2 x, fun h => ⟨_, ((hp _).1 (hpp _)).1, ((hp _).1 (hpp _)).2, h⟩⟩
  · rintro _ ⟨u, hu, hu', rfl⟩ Z Y
    exact (H u hu hu').2.1 _ _
end GS
