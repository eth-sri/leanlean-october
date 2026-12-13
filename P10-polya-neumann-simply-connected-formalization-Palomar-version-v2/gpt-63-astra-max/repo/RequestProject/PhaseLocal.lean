module

public import RequestProject.ArcRank
public import RequestProject.CutTrace

/-!
# Counting by the negative phase

Place the logarithmic cut inside the empty arc at the central energy.
In a neighbourhood, the entire variation of the phase is then just
the number of eigenvalues on this arc. This also works at zero.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate InnerProductSpace
local notation "L" => (2 * π)
local notation "Op" => (Ell2 →L[ℂ] Ell2)

variable {Ω : Set ℂ} {γ : ℝ → ℂ} {e a ε : ℝ}

private lemma small_cut {U : Op} (hU : Diagonal U)
    (ha : 0 < a) (hf : (arc a U).Finite) : ∃ ε, 0 < ε ∧ ε ≤ a ∧ ε < L ∧
      arc ε U = ∅ ∧ Complex.exp (ε * Complex.I) ∉ spectrum ℂ U := by
  have he : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i ∈ arc a U, x < argNeg (eigVal U i) + L := by
    apply hf.eventually_all.mpr
    intro i _
    exact gt_mem_nhds (by linarith [(argNeg_mem (eigVal U i)).1])
  obtain ⟨ε, hε, hsmall, h⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds (lt_min ha Real.pi_pos)).filter_mono nhdsWithin_le_nhds)).and
      (he.filter_mono nhdsWithin_le_nhds) : ∀ᶠ x in 𝓝[>] (0:ℝ),
        (x ∈ Ioi (0:ℝ) ∧ x < min a π) ∧ _).exists.imp (fun _ hx => and_assoc.mp hx)
  change 0 < ε at hε
  obtain ⟨hεa,hπ⟩ := lt_min_iff.mp hsmall
  have hgap (i : EigIdx U) : ε < argNeg (eigVal U i) + L :=
    (lt_or_ge (argNeg (eigVal U i) + L) a).elim (h i) hεa.trans_le
  let z := Complex.exp (ε * Complex.I)
  have hz : z.arg = ε := (Complex.arg_exp_mul_I ε).trans
    ((toIocMod_eq_self _).mpr ⟨by linarith,by linarith⟩)
  have hn : z ≠ 1 := by intro h; rw [h, Complex.arg_one] at hz; exact hε.ne hz
  refine ⟨ε,hε,hεa.le,by linarith,eq_empty_of_forall_notMem (fun i => (hgap i).not_gt), ?_⟩
  intro hm
  obtain ⟨i,hi⟩ := hU.exists_index hm hn
  change eigVal U i = z at hi
  have := hgap i
  simp [hi,argNeg,hz,hε.not_ge] at this

private lemma stable_cut {K : NNReal} (hK : LipschitzWith K γ) {z : ℂ}
    (hn : z ∉ spectrum ℂ (monodromyAt γ e)) :
    ∃ r > 0, ∀ E ∈ Metric.ball e r, ∀ w ∈ spectrum ℂ (monodromyAt γ E), r ≤ ‖w-z‖ := by
  have hc : Continuous fun q : ℝ × ℂ => algebraMap ℂ Op q.2 - monodromyAt γ q.1 :=
    ((continuous_algebraMap ℂ Op).comp continuous_snd).sub ((continuous_monodromyAt hK).comp continuous_fst)
  obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp ((Units.isOpen.preimage hc).mem_nhds
    (x := (e,z)) (spectrum.notMem_iff.mp hn))
  refine ⟨δ,hd,?_⟩
  intro E hE w hw
  by_contra! hlt
  apply spectrum.mem_iff.mp hw
  exact h (show (E,w) ∈ Metric.ball (e,z) δ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm w]
    exact ⟨hE,hlt⟩)

private lemma area (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω) (hγ : IsBoundaryParam Ω γ) :
    ∫ t in (0:ℝ)..L, areaDensity γ t = 2 * (volume Ω).toReal := by
  obtain ⟨p,hp⟩ := smooth_cut hb (φ := fun z => conj (z - γ 0))
    (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const))
  obtain ⟨_,hK⟩ := p.property.lipschitz
  have hd : EqOn (dbar p) (fun _ => (1:ℂ)) Ω := by
    intro z hz
    rw [dbar,(hp z (subset_closure hz)).fderiv_eq (𝕜 := ℝ)]
    change (fderiv ℝ (fun z => star (z-γ 0)) z 1 + _)/2 = (1:ℂ)
    have he : fderiv ℝ (fun z : ℂ => conj z) z = Complex.conjCLE.toContinuousLinearMap :=
      Complex.conjCLE.hasFDerivAt.fderiv
    norm_num [fderiv_sub_const, he,Complex.I_mul_I]
  have he (t : ℝ) : areaDensity γ t = Complex.imCLM (p (γ t) * deriv γ t) := by
    rw [(hp _ (frontier_subset_closure (hγ.mem_frontier t))).eq_of_nhds]; rfl
  simp_rw [he]
  rw [Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_comp_mul_deriv
    hγ.lipschitz.choose_spec hK.continuous), integral_boundary_eq_dbar hL hγ p.property,
    setIntegral_congr_fun hL.1.1.measurableSet hd, setIntegral_const]
  simp [Complex.real_smul,Measure.real]

private lemma arc_sum {U : Op} (hf : (arc ε U).Finite)
    (hs : Summable (fun p : EigIdx U => argCut ε (eigVal U p))) :
    HasSum (fun p : EigIdx U => argNeg (eigVal U p)) (cutPhaseSum ε U - (arc ε U).ncard * L) := by
  have h (p : EigIdx U) (hp : p ∉ hf.toFinset) : argCut ε (eigVal U p) - argNeg (eigVal U p) = 0 := by
    rw [hf.mem_toFinset] at hp; erw [argCut, ite_eq_right hp, sub_self]
  have hd : HasSum _ _ := hasSum_sum_of_ne_finset_zero (f := fun p : EigIdx U => argCut ε (eigVal U p) - argNeg (eigVal U p)) h
  rw [Finset.sum_congr rfl (g := fun _ => L) (fun p hp => by
    erw [argCut, ite_eq_left (hf.mem_toFinset.mp hp)]; ring), Finset.sum_const, nsmul_eq_mul,
    ← ncard_eq_toFinset_card _ hf] at hd
  simpa only [sub_sub_cancel,cutPhaseSum] using hs.hasSum.sub hd

theorem local_phase (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (he : 0 ≤ e) :
    Summable (fun i => argNeg (eigVal (monodromyAt γ e) i)) ∧
      ∀ᶠ E in 𝓝 e, 0 ≤ E → phaseValue Ω γ E ∈
        Icc (phaseValue Ω γ e) (phaseValue Ω γ e + Module.finrank ℂ (modes Ω e)) := by
  obtain ⟨_,hK⟩ := hγ.lipschitz
  obtain ⟨δ,hd,a,ha,hrank⟩ := arc_rank (hb := hb) (hL := hL) (hγ := hγ) he
  obtain ⟨ε,hε,hεa,hεπ,h0,hcut⟩ := small_cut (diagonal_monodromy hK hγ.periodic.eq he) ha
    (hrank e he (by simpa) a le_rfl).1
  obtain ⟨r,hr,h⟩ := stable_cut hK hcut
  let s := Ici (0:ℝ) ∩ Metric.ball e r
  have he' : e ∈ s := ⟨he,Metric.mem_ball_self hr⟩
  obtain ⟨hs,ht⟩ := cut_phase hK hγ.periodic.eq hεπ (lt_min Real.pi_pos (lt_min hε hr))
    ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
    (s := s) ((convex_Ici _).inter (convex_ball _ _)) (fun _ hx => hx.1)
    (fun E hE => gap_of_dist hε hεπ (fun z hz => ((min_le_right _ _).trans
      (min_le_right _ _)).trans (h E hE.2 z hz)) (diagonal_monodromy hK hγ.periodic.eq hE.1))
  rw [area hb hL hγ] at ht
  have hm := arc_sum (show (arc ε (monodromyAt γ e)).Finite by rw [h0]; exact finite_empty) (hs e he')
  refine ⟨hm.summable, ?_⟩
  filter_upwards [Metric.ball_mem_nhds e hr, Metric.ball_mem_nhds e hd] with E hEr hEd hE
  obtain ⟨hf,hb⟩ := hrank E hE (by rwa [Metric.mem_ball, Real.dist_eq] at hEd) ε hεa
  have hE' : E ∈ s := ⟨hE,hEr⟩
  have hv : phaseValue Ω γ E = phaseValue Ω γ e + (arc ε (monodromyAt γ E)).ncard := by
    rw [phaseValue,phaseValue,hm.tsum_eq,(arc_sum hf (hs E hE')).tsum_eq,h0,ncard_empty,Nat.cast_zero]
    field_simp; linarith [ht e he' E hE']
  rw [hv]
  exact ⟨le_add_of_nonneg_right (by positivity),add_le_add le_rfl (by exact_mod_cast hb)⟩

theorem phase_strict (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (he : 0 < e) :
    (volume Ω).toReal * e / (4 * π) < phaseValue Ω γ e := by
  obtain ⟨i,hi⟩ := nonempty_spectrum (hb := hb) (hL := hL) (hγ := hγ) he
  have hn : argNeg (eigVal (monodromyAt γ e) i) ≠ 0 := by
    intro h
    have heq := exp_argNeg (norm_eigVal _ i)
    simp [h,hi.symm] at heq
  have ht := (local_phase hb hL hγ he.le).1.tsum_lt_tsum (g := fun _ => 0) (fun _ => (argNeg_mem _).2)
    (i := i) (lt_of_le_of_ne (argNeg_mem _).2 hn) summable_zero
  rw [tsum_zero] at ht
  unfold phaseValue; field_simp; linarith

theorem phase_zero (hγ : IsBoundaryParam Ω γ) : phaseValue Ω γ 0 = 0 := by
  obtain ⟨_,hK⟩ := hγ.lipschitz
  have h := diagonal_monodromy hK hγ.periodic.eq (show (0:ℝ) ≤ 0 from le_rfl)
  rw [monodromyAt_zero hK] at h
  have hz (i) : eigVal 1 i = 1 :=
    smul_left_injective ℂ ((eigVec 1).orthonormal.ne_zero i) ((h.apply i).symm.trans (one_smul ℂ _).symm)
  rw [phaseValue,monodromyAt_zero hK]; simp [hz]

end PolyaNeumann
end
