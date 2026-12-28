module
public import VaughtConjecture.Knight.ExpansionDomainBF
public import VaughtConjecture.Knight.ConstructedTerminalCountability
public import VaughtConjecture.Knight.ConstructedTerminalLoss
public import VaughtConjecture.DomainSeparation
public import InfinitaryLogic.Descriptive.Polish
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.SetTheory.Cardinal.Continuum
@[expose] public section
/-!
# Exact spectrum and thinness

The expansion domains lose countably many and at least one class at every countable level.  Two
codes which survive at all countable levels are isomorphic, so there are exactly `ℵ₁` classes; and a
perfect set of codes contains two distinct isomorphic codes.
-/
namespace VaughtConjecture.Knight.ExpansionDomainEndpoint
open FirstOrder Language Cardinal StoppingRankFiltration ExpansionDomain ConstructedSpectrumEndpoint

theorem core_subsingleton : (⋂ ξ < (aleph 1).ord, domain ξ).Subsingleton := by
  intro p hp q hq
  obtain ⟨c, rfl⟩ := modelClass_surjective p
  obtain ⟨d, rfl⟩ := modelClass_surjective q
  simp only [Set.mem_iInter] at hp hq
  by_contra hne
  have : T2Space knightLang.StructureSpace := inferInstanceAs (T2Space (_ → Bool))
  obtain ⟨x, rfl | rfl, y, rfl | rfl, hxy, h⟩ := exists_iso_of_bfEquiv (P := {c.1, d.1})
    (Set.toFinite _).isClosed fun η hη => ⟨c.1, .inl rfl, d.1, .inr rfl,
      fun h => hne (congrArg modelClass (Subtype.ext h)), codesMatch_of_mem_domain (hp η hη) (hq η hη)⟩
  exacts [hxy rfl, hne (modelClass_eq_of_iso h), hne (modelClass_eq_of_iso h).symm, hxy rfl]

theorem mk_isoClasses : #(Quotient (isoSetoid knightSentence)) = aleph 1 :=
  (mk_congr isoClassEquiv).trans (DomainSeparation.mk_eq_aleph_one_of_countable_core domain
    domain_antitone (fun _ => compl_countable countableTerminalFibres) core_subsingleton.countable
      cofinal_losses)

theorem exists_iso_of_perfect {P : Set knightLang.StructureSpace} (hP : Perfect P)
    (hne : P.Nonempty) (hm : P ⊆ ModelsOf knightSentence) :
    ∃ c ∈ P, ∃ d ∈ P, c ≠ d ∧ (structureIsoSetoid knightLang).r c d := by
  by_contra! hno
  have hunc : ¬ Countable P := fun _ => by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable knightLang.StructureSpace
    obtain ⟨f, hf, -, hi⟩ := hP.exists_nat_bool_injection hne
    have : Countable (ℕ → Bool) := (hi.codRestrict fun x => hf ⟨x, rfl⟩).countable
    have h : #(ℕ → Bool) ≤ ℵ₀ := mk_le_aleph0_iff.mpr this
    rw [mk_arrow, mk_bool, mk_nat, lift_ofNat, lift_aleph0, two_power_aleph0] at h
    exact h.not_gt aleph0_lt_continuum
  let f (c : P) : Classes := modelClass ⟨c.1, hm c.2⟩
  have hf : Function.Injective f := fun c d h => Subtype.ext <| by
    by_contra hcd
    exact hno c.1 c.2 d.1 d.2 hcd (isoSetoid_r_iff.mp (Quotient.exact (isoClassEquiv.injective h)))
  obtain ⟨c, hc, d, hd, hcd, h⟩ := exists_iso_of_bfEquiv hP.closed fun η hη => by
    have : (f ⁻¹' domain η).Nontrivial := by
      by_contra ht
      refine hunc (Set.countable_univ_iff.mp ?_)
      rw [← Set.union_compl_self (f ⁻¹' domain η)]
      exact (Set.not_nontrivial_iff.mp ht).countable.union
        ((compl_countable countableTerminalFibres hη).preimage hf)
    obtain ⟨c, hc, d, hd, hcd⟩ := this
    exact ⟨c.1, c.2, d.1, d.2, Subtype.coe_ne_coe.mpr hcd, codesMatch_of_mem_domain hc hd⟩
  exact hno c hc d hd hcd h

end VaughtConjecture.Knight.ExpansionDomainEndpoint
