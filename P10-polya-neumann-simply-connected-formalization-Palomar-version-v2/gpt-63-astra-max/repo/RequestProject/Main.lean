module

public import RequestProject.PhaseLocal
public import RequestProject.BoundaryConnected

/-!
# The strict Neumann Pólya inequalities

We work throughout on the given Lipschitz domain. Propagate trial spaces
rather than eigenvalue counts. At energy `e`, the local increase of the
phase is at most the dimension of the kernel of the Helmholtz form.
Adjoining this kernel to the trial space preserves the variational bound
and suffices to continue to the right.
-/

@[expose] public section
noncomputable section
namespace PolyaNeumann
open MeasureTheory Set Filter Topology Module
open scoped Real InnerProductSpace

variable {Ω : Set ℂ} {γ : ℝ → ℂ} {e : ℝ}

private lemma form (u : NeumannH1 Ω) : (⟪u,h1HelmholtzForm Ω e u⟫_ℂ).re =
    (∑ i, ‖h1Gradient Ω i u‖^2) - e * ‖h1Value Ω u‖^2 := by
  conv_rhs => rw [← Complex.ofReal_re ((∑ i, ‖h1Gradient Ω i u‖^2) - _)]
  congr 1
  rw [h1HelmholtzForm_inner]
  simp only [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Trial space of dimension at least the phase, at an energy strictly below `e`. -/
private def Ready (Ω : Set ℂ) (γ : ℝ → ℂ) (e : ℝ) : Prop :=
  ∃ r < e, ∃ S : Submodule ℂ (NeumannH1 Ω), FiniteDimensional ℂ S ∧
    phaseValue Ω γ e ≤ finrank ℂ S ∧ ∀ u ∈ S, (⟪u,h1HelmholtzForm Ω r u⟫_ℂ).re ≤ 0

private lemma advance (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (h : Ready Ω γ e) {E} (hlt : e < E)
    (hp : phaseValue Ω γ E ≤ phaseValue Ω γ e + finrank ℂ (modes Ω e)) : Ready Ω γ E := by
  obtain ⟨r,hr,S,hS,hd,hs⟩ := h
  have hK := modes_finite hb hL e
  have hneg (u) (hu : u ∈ S) (hn : u ≠ 0) : (⟪u,h1HelmholtzForm Ω e u⟫_ℂ).re < 0 := by
    have hv : h1Value Ω u ≠ 0 := (map_ne_zero_iff _ (h1Value_injective hL.1.1)).mpr hn
    have := hs u hu
    rw [form] at this ⊢
    exact lt_of_lt_of_le (sub_lt_sub_left (mul_lt_mul_of_pos_right hr (by positivity)) _) this
  have hdj : Disjoint S (modes Ω e) := by
    refine Submodule.disjoint_def.mpr (fun u hu hk => by_contra fun hn => ?_)
    have := hneg u hu hn
    rw [show h1HelmholtzForm Ω e u = 0 from hk] at this; simp at this
  refine ⟨e,hlt,S ⊔ modes Ω e,inferInstance, ?_, ?_⟩
  · have hdim := S.finrank_sup_add_finrank_inf_eq (modes Ω e)
    rw [hdj.eq_bot] at hdim
    simp at hdim
    rw [hdim,Nat.cast_add]; exact hp.trans (add_le_add hd le_rfl)
  · intro u hu
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    change h1HelmholtzForm Ω e w = 0 at hw
    have heq : ⟪w,h1HelmholtzForm Ω e v⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        (h1HelmholtzForm_isSelfAdjoint Ω e).star_eq,hw,inner_zero_left]
    rw [map_add,hw,add_zero,inner_add_left,heq,add_zero]
    by_cases hn : v = 0
    · simp [hn]
    exact (hneg v hv hn).le

private lemma ready (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hγ : IsBoundaryParam Ω γ) (he : 0 ≤ e) : Ready Ω γ e := by
  by_contra h
  let B := {x : ℝ | 0 ≤ x ∧ ¬ Ready Ω γ x}
  have hB : B.Nonempty := ⟨e,he,h⟩
  let b := sInf B
  have hb0 : 0 ≤ b := le_csInf hB (fun _ hx => hx.1)
  have hb' {x} (hx : x ∈ B) : b ≤ x := csInf_le ⟨0,fun _ hy => hy.1⟩ hx
  obtain ⟨δ,hd,hp⟩ := Metric.eventually_nhds_iff.mp (local_phase hb hL hγ hb0).2
  have hw : Ready Ω γ b := by
    rcases hb0.eq_or_lt with h0|h0
    · rw [← h0]
      exact ⟨-1,by norm_num,⊥,inferInstance,by simp [phase_zero hγ],by simp⟩
    obtain ⟨x,hx,hxb⟩ := exists_between (max_lt h0 (sub_lt_self b hd))
    obtain ⟨hx0,hx'⟩ := max_lt_iff.mp hx
    have hxw : Ready Ω γ x := by_contra fun h => hxb.not_ge (hb' ⟨hx0.le,h⟩)
    obtain ⟨r,hr,S,hS,hn,hs⟩ := hxw
    exact ⟨r,hr.trans hxb,S,hS,(hp (y := x) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
      hx0.le).1.trans hn,hs⟩
  obtain ⟨y,hy,hy'⟩ := exists_lt_of_csInf_lt hB (lt_add_of_pos_right b hd)
  apply hy.2
  rcases (hb' hy).eq_or_lt with hby|hby
  · rwa [← hby]
  exact advance hb hL hw hby (hp (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hby)]; linarith) hy.1).2

private lemma trial_spaces (hb : Bornology.IsBounded Ω) (hL : IsLipschitzDomain Ω)
    (hsc : SimplyConnectedSpace Ω) (he : 0 < e) :
    ∃ n : ℕ, (volume Ω).toReal * e / (4 * π) < n ∧
      ∀ j < n, neumannEigenvalue Ω j < ENNReal.ofReal e := by
  obtain ⟨γ,hγ⟩ := exists_boundaryParam hb hL hsc
  obtain ⟨r,hr,S,hS,hn,hs⟩ := ready hb hL hγ he.le
  refine ⟨finrank ℂ S,(phase_strict hb hL hγ he).trans_le hn,fun j hj => ?_⟩
  let F := (h1Value Ω).toLinearMap.domRestrict S
  have hF : Function.Injective F := (h1Value_injective hL.1.1).comp Subtype.val_injective
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (show j+1 ≤ finrank ℂ S from hj)
  have hdim : finrank ℂ (Submodule.span ℂ (range (F ∘ v))) = j+1 := by
    rw [finrank_span_eq_card (hv.map' F (LinearMap.ker_eq_bot.mpr hF)),Fintype.card_fin]
  refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff he).mpr hr)
  unfold neumannEigenvalue
  refine (iInf₂_le (Submodule.span ℂ (range (F ∘ v))) hdim).trans ?_
  refine iSup_le fun u => iSup_le fun hu => iSup_le fun hne => ?_
  have hsub : Submodule.span ℂ (range (F ∘ v)) ≤ F.range :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨v i,rfl⟩)
  obtain ⟨w,rfl⟩ := hsub hu
  change h1Value Ω w.val ≠ 0 at hne
  apply (rayleigh_le hne (h1Value_weakGradient Ω w.val)).trans
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr
    (sub_nonpos.mp (by rw [← form]; exact hs w w.2)))

theorem strict_neumann_polya (Ω : Set ℂ) (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) (j : ℕ) (hj : 1 ≤ j) :
    volume Ω * neumannEigenvalue Ω j < ENNReal.ofReal (4 * π * j) := by
  have hv := (hL.1.1.measure_pos volume hL.1.2.nonempty).ne'
  have hp := ENNReal.toReal_pos hv hb.measure_lt_top.ne
  let e := 4 * π * j / (volume Ω).toReal
  have he : 0 < e := by unfold e; positivity
  obtain ⟨n,hn,h⟩ := trial_spaces hb hL hsc he
  have hvol : (volume Ω).toReal * e = 4 * π * j := by unfold e; field_simp
  rw [hvol,mul_div_cancel_left₀ _ (by positivity : (4:ℝ)*π ≠ 0)] at hn
  rw [← hvol,ENNReal.ofReal_mul hp.le, ENNReal.ofReal_toReal hb.measure_lt_top.ne]
  exact ENNReal.mul_lt_mul_right hv hb.measure_lt_top.ne (h j (by exact_mod_cast hn))

theorem strict_neumann_polya_count (Ω : Set ℂ) (hb : Bornology.IsBounded Ω)
    (hL : IsLipschitzDomain Ω) (hsc : SimplyConnectedSpace Ω) (E : ℝ) (hE : 0 < E) :
    volume Ω * ENNReal.ofReal E / ENNReal.ofReal (4 * π) <
      (neumannCount Ω (ENNReal.ofReal E) : ENNReal) := by
  obtain ⟨n,hn,h⟩ := trial_spaces hb hL hsc hE
  have hcard : (n : ℕ∞) ≤ neumannCount Ω (ENNReal.ofReal E) := by
    simpa only [encard_coe_eq_coe_finsetCard,Finset.card_range,neumannCount] using Set.encard_le_encard (show ↑(Finset.range n) ⊆
      {j | neumannEigenvalue Ω j < ENNReal.ofReal E} from fun j hj => h _ (Finset.mem_range.mp hj))
  have ht := ENat.toENNReal_le.mpr hcard
  rw [ENat.toENNReal_coe,← ENNReal.ofReal_natCast] at ht
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  refine lt_of_eq_of_lt ?_ (((ENNReal.ofReal_lt_ofReal_iff hp).mpr hn).trans_le ht)
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 4 * π),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb.measure_lt_top.ne]

end PolyaNeumann
end
