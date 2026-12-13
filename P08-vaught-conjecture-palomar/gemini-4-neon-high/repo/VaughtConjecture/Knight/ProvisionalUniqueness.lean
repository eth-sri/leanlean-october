module

public import VaughtConjecture.Knight.Terminal

@[expose] public section

namespace VaughtConjecture.Knight.StageType

open TypeTower Value ExtOrd

variable {α : Ordinal.{0}} {n : ℕ}

theorem ProvisionalBand.exists_ordinal {p : S α n} {Xi : Cell p.scheme.scheme} {i : ℕ}
    (htop : p.label Xi = ⊤) (hcap : ¬ p.ProvisionalCap Xi)
    {Θ : Cell p.scheme.scheme} (hXiΘ : GradedLe (p.scheme.scheme.cell Xi) (p.scheme.scheme.cell Θ))
    (hsc : p.scheme.scheme.scope Θ = Finset.univ) (hgr : p.scheme.scheme.grade Θ = p.topGrade)
    (hΘtop : p.label Θ = ⊤)
    (heq : p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩ = extVisibilityReplace (p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩) p.topGrade i) :
    ∃ β : Ordinal.{0}, p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩ = ofOrd β ∧
      finitePart β < p.topGrade ∧ i = finitePart β := by
  have hnotself : extVisibilityReplace (p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩) p.topGrade p.topGrade ≠
      p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩ := fun h =>
    hcap ⟨Θ, hXiΘ, ⟨Xi, hXiΘ⟩, hsc, hgr, hΘtop, htop, le_of_eq h⟩
  rcases ExtOrd.cases (p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩) with hbot | htop' | ⟨β, hβ⟩
  · exact absurd rfl (hbot ▸ hnotself)
  · exact absurd rfl (htop' ▸ hnotself)
  · rw [hβ, extVisibilityReplace_ofOrd] at hnotself heq
    have hfp : finitePart β < p.topGrade := by
      by_contra hge; exact hnotself (congrArg ofOrd ((visibilityReplace_self_iff β _).mpr (not_lt.mp hge)))
    have hβeq : β = limitPart β + (i : Ordinal) := by
      have h0 := ofOrd_inj.mp heq; unfold visibilityReplace ordinalReplace at h0; rwa [ite_eq_left hfp] at h0
    exact ⟨β, hβ, hfp, Nat.cast_injective (add_left_cancel (hβeq.symm.trans (decomposition β).symm))⟩

theorem ProvisionalBand.unique {p : S α n} {Xi : Cell p.scheme.scheme}
    (htop : p.label Xi = ⊤) (hcap : ¬ p.ProvisionalCap Xi) {i i' : ℕ}
    (h : p.ProvisionalBand Xi i) (h' : p.ProvisionalBand Xi i') : i = i' := by
  obtain ⟨Θ, hXiΘ, hsc, hgr, hΘtop, heq⟩ := h
  obtain ⟨Θ', hXiΘ', hsc', hgr', hΘ'top, heq'⟩ := h'
  have hΘΘ' : GradedLe (p.scheme.scheme.cell Θ) (p.scheme.scheme.cell Θ') :=
    ⟨by change p.scheme.scheme.scope Θ ⊆ p.scheme.scheme.scope Θ'; rw [hsc']; exact Finset.subset_univ _,
     (hgr.trans hgr'.symm).le⟩
  set K := p.topGrade
  set a := p.scheme.rows.E Θ ⟨Xi, hXiΘ⟩
  set a' := p.scheme.rows.E Θ' ⟨Xi, hXiΘ'⟩
  set x := p.scheme.rows.E Θ' ⟨Θ, hΘΘ'⟩
  have ha'x : a' < x := by
    by_contra hle
    have hself : x = extVisibilityReplace x K K := hgr ▸ p.scheme.rows.orderly Θ' ⟨Θ, hΘΘ'⟩
    exact hcap ⟨Θ', hXiΘ', ⟨Θ, hΘΘ'⟩, hsc', hgr', hΘ'top, hΘtop, hself ▸ not_lt.mp hle⟩
  obtain ⟨g, σ, hganti, -, -, -, hσ5, hloc⟩ := (p.scheme.consistent Θ').locality ⟨Θ, hΘΘ'⟩
  have hxle : x ≤ g K := by
    have h0 := hloc ⟨Θ, GradedLe.refl _⟩
    change min x x = min _ (g (p.scheme.scheme.grade Θ)) at h0
    rw [min_self, hgr] at h0; exact h0.le.trans (min_le_right _ _)
  have hgle : g K ≤ g (p.scheme.scheme.grade Xi) :=
    (hXiΘ.2.trans_eq hgr).lt_or_eq.elim (hganti _ _) fun h => h ▸ le_rfl
  have hlocΞ := hloc ⟨Xi, hXiΘ⟩
  change min a' x = min (σ a) (g (p.scheme.scheme.grade Xi)) at hlocΞ
  rw [min_eq_left ha'x.le] at hlocΞ
  have ha'σ : a' = σ a := (le_total (σ a) (g (p.scheme.scheme.grade Xi))).elim
    (fun hle => by rwa [min_eq_left hle] at hlocΞ)
    (fun hle => absurd (by rwa [min_eq_right hle] at hlocΞ) (ha'x.trans_le (hxle.trans hgle)).ne)
  obtain ⟨β, -, hfp, hi⟩ := ProvisionalBand.exists_ordinal htop hcap hXiΘ hsc hgr hΘtop heq
  obtain ⟨β', hβ', hfp', hi'⟩ := ProvisionalBand.exists_ordinal htop hcap hXiΘ' hsc' hgr' hΘ'top heq'
  have h5 := hσ5 a K (ha'σ ▸ ha'x.le.trans hxle) i (hi ▸ hfp).le
  rw [← heq, ← ha'σ, show a' = ofOrd β' from hβ', extVisibilityReplace_ofOrd] at h5
  have h0 := ofOrd_inj.mp h5; unfold visibilityReplace ordinalReplace at h0; rw [ite_eq_left hfp'] at h0
  have : i = finitePart β' := Nat.cast_injective (add_left_cancel (h0.symm.trans (decomposition β').symm))
  omega

theorem IsProvisionalValue.unique {p : S α n} {Xi : Cell p.scheme.scheme} {v v' : ExtOrd}
    (h : p.IsProvisionalValue Xi v) (h' : p.IsProvisionalValue Xi v') : v = v' := by
  rcases h with ⟨hne, rfl⟩ | ⟨htop, hcap, rfl⟩ | ⟨htop, hcap, i, hband, rfl⟩ <;>
    rcases h' with ⟨hne', rfl⟩ | ⟨htop', hcap', rfl⟩ | ⟨htop', hcap', i', hband', rfl⟩ <;>
    first | rfl | exact absurd htop' hne | exact absurd htop hne' | exact absurd hcap hcap' | exact absurd hcap' hcap |
      rw [ProvisionalBand.unique htop hcap hband hband']

theorem isProvisionalValue_iff {p : S α n} {Xi : Cell p.scheme.scheme} {v : ExtOrd} :
    p.IsProvisionalValue Xi v ↔ v = p.someProvisionalValue Xi :=
  ⟨fun h => h.unique (isProvisionalValue_someProvisionalValue p Xi),
    fun h => h ▸ isProvisionalValue_someProvisionalValue p Xi⟩

end VaughtConjecture.Knight.StageType
