import GS.G1
open Set Filter Topology
open scoped Manifold ContDiff

namespace GS

theorem geom {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set F} {B : LinearMap.BilinForm ℝ F} {D : F → F → Prop} {r : F → F → F} {π : F → F →L[ℝ] F}
    (hr : ContDiff ℝ ⊤ fun p : F × F => r p.1 p.2) (hπ : ContDiff ℝ ⊤ fun p : F × F => π p.1 p.2)
    (hrS : ∀ X ∈ S, ∀ Z, r X Z ∈ S) (hr0 : ∀ X, r X 0 = X) (hrd : ∀ X, HasFDerivAt (r X) (π X) 0)
    (hE : ∀ X ∈ S, ∃ (j : E →L[ℝ] F) (q : F →L[ℝ] E), (∀ e, q (j e) = e) ∧ ∀ Z, j (q Z) = π X Z)
    (hLT : ∀ X ∈ S, 𝓝[S] X ≤ map (fun Z => r X (π X Z)) (𝓝 0)) (hD : ∀ X ∈ S, ∀ Z, D X Z ↔ π X Z = Z)
    (hB : B.Nondegenerate) (hip : ∀ X ∈ S, ∀ Z Y, B (Z - π X Z) (π X Y) = 0) :
    GSPalomar.EmbeddedGeometry (fun X Y => B X Y) S D := by
  let ρ : (F →L[ℝ] ℝ) →L[ℝ] F := ((B.toDual hB).symm.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap
  choose! j q hqj hjq using hE
  have hj' X (hX : X ∈ S) e : π X (j X e) = j X e := by rw [← hjq X hX, hqj X hX]
  let φ (X : S) (e : E) : F := r X (j X e)
  have hφ X : ContDiff ℝ ⊤ (φ X) := by
    have : ContDiff ℝ ⊤ fun e => (X.1, j X e) := by fun_prop
    exact hr.comp this
  have hφ0 X : φ X 0 = X := by simp [φ, hr0]
  have hj (X : S) : HasFDerivAt (φ X) (j X) 0 :=
    (HasFDerivAt.comp (g := r X) (0 : E) (by simpa using hrd X.1) (j X.1).hasFDerivAt).congr_fderiv (by ext e; exact hj' X X.2 e)
  have hN (X : S) : 𝓝[S] X.1 ≤ map (φ X) (𝓝 0) := (hLT X X.2).trans (by
    rw [funext fun Z => congrArg (r X) (hjq X X.2 Z).symm]
    exact (map_map (m := q X) (m' := φ X)).symm.trans_le (map_mono ((q X.1).continuous.tendsto' _ _ (map_zero _))))
  choose C ψ h1 h2 h3 h4 h5 using fun X : S => exists_chart (hφ X) (fun e => hrS X X.2 _) (hφ0 X) (hj X) (hqj X X.2) (hN X)
  let _ : ChartedSpace E S := ⟨range C, C, h1, fun X => mem_range_self X⟩
  have hm : IsManifold (𝓶 E) ⊤ S := isManifold_of_contDiffOn _ _ _ (by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    refine ContDiffOn.congr (f := fun e => ψ Y (φ X e)) (fun e he => ?_) fun e he => ?_
    · have : ContDiffAt ℝ ⊤ (ψ Y) ((C X).symm e : F) := h4 Y _ he.1.2
      rw [h5] at this
      exact (this.comp e (hφ X).contDiffAt).contDiffWithinAt
    · change C Y ((C X).symm e) = _
      rw [h3, h5])
  have hv : ContMDiff (𝓶 E) (𝓶 F) ⊤ (fun X : S => X.val) := fun X => by
    refine contMDiffAt_iff.2 ⟨continuous_subtype_val.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ ⊤ (fun e => ((C X).symm e : F)) _ _
    rw [funext (h5 X)]
    exact (hφ X).contDiffAt.contDiffWithinAt
  have hd (X : S) : mfderiv (𝓶 E) (𝓶 F) (fun X : S => X.val) X = j X := by
    rw [(hv.mdifferentiableAt (by simp)).mfderiv]
    change fderivWithin ℝ (fun e => ((C X).symm e : F)) (range id) (C X X) = _
    rw [funext (h5 X), h2, range_id, fderivWithin_univ, (hj X).fderiv]
  have into {M H G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H} [TopologicalSpace M] [ChartedSpace H M] {g : M → S}
      (hg : ContMDiff I (𝓶 F) ⊤ fun m => (g m).1) : ContMDiff I (𝓶 E) ⊤ g := fun m => by
    refine contMDiffAt_iff_target.2 ⟨(hg.continuous.subtype_mk fun m => (g m).2).continuousAt, ?_⟩
    change ContMDiffAt I (𝓶 E) ⊤ (fun m' => C (g m) (g m')) m
    simp only [h3]
    exact (h4 (g m) (g m) (h1 _)).contMDiffAt.comp m hg.contMDiffAt
  have hp := hπ.contMDiff.comp ((hv.comp contMDiff_fst).prodMk_space (contMDiff_snd (I := 𝓶 E) (J := 𝓶 F) (M := S)))
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, hm, hv, fun X => ?_, fun X Z => ?_, ⟨fun p => π p.1 p.2, hp, fun X Z => ⟨(hD X X.2 _).2 ?_, fun Y hY => ?_⟩⟩, ?_, fun f hf => ⟨fun X => q X (ρ (fderiv ℝ f X)), fun X₀ => ?_, fun X v => ?_⟩⟩
  · rw [hd]
    exact Function.LeftInverse.injective (hqj X X.2)
  · rw [hd, hD X X.2, ← hjq X X.2]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨e, h⟩ => by rw [← h]; exact congrArg _ (hqj X X.2 e)⟩
  · exact (congrArg (π X) (hjq X X.2 Z).symm).trans ((hj' X X.2 _).trans (hjq X X.2 Z))
  · rw [← (hD X X.2 Y).1 hY]
    exact hip X X.2 Z Y
  · have ht := (contMDiff_snd_tangentBundle_modelSpace F (𝓶 F)).comp (hv.contMDiff_tangentMap (m := ⊤) le_top)
    refine ⟨fun p => ⟨φ p.1 p.2, hrS _ p.1.2 _⟩, into ((hr.contMDiff.comp ((hv.comp (Bundle.contMDiff_proj (TangentSpace (𝓶 E) (M := S)))).prodMk_space ht)).congr fun p => ?_), fun X => Subtype.ext (hφ0 X), fun X => ?_⟩
    · change _ = r p.1 (mfderiv (𝓶 E) (𝓶 F) (fun X : S => X.val) p.1 p.2)
      rw [hd]
      rfl
    · have hr : ContMDiff (𝓶 E) (𝓶 E) ⊤ fun v : E => (⟨φ X v, hrS _ X.2 _⟩ : S) := into (hφ X).contMDiff
      have h := mfderiv_comp (0 : E) (hv.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
      have h' : mfderiv (𝓶 E) (𝓶 F) ((fun X : S => X.val) ∘ fun v : E => (⟨φ X v, hrS _ X.2 _⟩ : S)) 0 = j X := by
        rw [mfderiv_eq_fderiv]; exact (hj X).fderiv
      rw [h', hd] at h
      ext v
      have key (w : E) : q X (j (φ X 0) w) = w := by rw [hφ0, hqj X X.2]
      exact (((hqj X X.2 v).symm.trans congr(q X ($h v))).trans (key _)).symm
  · refine (Bundle.contMDiffAt_section _).2 ?_
    have hw : ContMDiff (𝓶 E) (𝓶 F) ∞ fun X : S => π X (ρ (fderiv ℝ f X)) :=
      (hp.of_le (by simp)).comp (contMDiff_id.prodMk ((ρ.contDiff.comp (hf.fderiv_right (m := ∞) (by simp))).contMDiff.comp (hv.of_le (by simp))))
    have hψ : ContMDiffAt (𝓶 E) (𝓶 (F →L[ℝ] E)) ∞ (fun X : S => fderiv ℝ (ψ X₀) X) X₀ :=
      ((h4 X₀ X₀ (h1 X₀)).fderiv_right (m := ∞) (by simp)).contMDiffAt.comp X₀ (hv.of_le (by simp)).contMDiffAt
    refine (hψ.clm_apply hw.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(C X₀).open_source.mem_nhds (h1 X₀)] with X hX
    have a1 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓶 E) (x₀ := X₀) (x := X) hX
    have a2 : mfderiv (𝓶 E) (𝓶 E) (extChartAt (𝓶 E) X₀) X = (fderiv ℝ (ψ X₀) X).comp (j X) := by
      have a3 : (extChartAt (𝓶 E) X₀ : S → E) = ψ X₀ ∘ fun X : S => X.1 := funext (h3 X₀)
      rw [a3]
      refine (mfderiv_comp X ((h4 X₀ X hX).contMDiffAt.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))).trans ?_
      rw [hd, mfderiv_eq_fderiv]
      rfl
    rw [a2] at a1
    have a3 := congr($a1 (q X (ρ (fderiv ℝ f X))))
    rw [Bundle.Trivialization.continuousLinearMapAt_apply, Bundle.Trivialization.coe_linearMapAt_of_mem _ (by simp; exact hX)] at a3
    refine a3.trans ?_
    rw [← hjq X X.2]
    rfl
  · rw [hd]
    have hf' : mfderiv (𝓶 E) (𝓶 ℝ) (fun Y : S => f Y) X = (fderiv ℝ f X).comp (j X) := by
      refine (mfderiv_comp X (hf.contMDiff.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))).trans ?_
      rw [hd, mfderiv_eq_fderiv]
      rfl
    rw [hf']
    have := hip X X.2 (ρ (fderiv ℝ f X)) (j X v)
    rw [hj' X X.2, map_sub, LinearMap.sub_apply, show B (ρ _) _ = _ from LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) .., sub_eq_zero, ← hjq X X.2] at this
    exact this.symm
end GS
