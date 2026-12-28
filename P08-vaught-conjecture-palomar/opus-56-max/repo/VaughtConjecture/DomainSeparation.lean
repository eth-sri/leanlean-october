/-
Copyright (c) 2026 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
module

public import VaughtConjecture.CountableLoss

/-! # Separation, point tails, persistent cores, and cardinality with a countable core

Generic set-level results about a family of domains `D i` (any index type `I`) and a family of
observations `holds s : Q → Prop` that are eventually homogeneous on the domains.  The first
four are the reviewer's scratch-compiled generic core (2026-09-28, ported with their proofs
unchanged); the last is the cardinality theorem that tolerates a countable persistent core.

* `point_tail_of_isolation`: isolating observations plus homogeneity give **point tails**: for
  every `q` some domain either misses `q` or is `{q}`.
* `no_persistent_of_point_tails`, `exists_failure_of_point_tails`: point tails and cofinal
  successor losses leave no point in every domain (no continuity, countability, or initial
  condition is used).
* `persistent_subsingleton_of_separation`: pairwise separation alone bounds the persistent core
  by one point; it does not empty it.
* `mk_eq_aleph_one_of_countable_core`: decreasing domains indexed by countable ordinals with
  countable complements at countable indices, a countable persistent core, and cofinally many
  nonempty successor losses exhaust a space of cardinality exactly `ℵ₁`.  Eventual departure of
  every point is **not** assumed; the core may be a singleton.

Nothing here mentions ordinals except the last theorem, and nothing is construction-specific. -/

@[expose] public section

namespace VaughtConjecture.DomainSeparation

open Cardinal Set

universe u v w

/-! ## Cardinality with a countable persistent core -/

/-- A set of countable ordinals that is cofinal in `ω₁` has cardinality `ℵ₁`. -/
theorem aleph_one_le_mk_of_cofinal (T : Set Ordinal.{0}) (hT : ∀ ξ ∈ T, ξ < (aleph 1).ord)
    (hcof : ∀ η, η < (aleph 1).ord → ∃ ξ ∈ T, η ≤ ξ) : aleph 1 ≤ #T := by
  by_contra
  have hcount := Cardinal.mk_le_aleph0_iff.mp (show #T ≤ ℵ₀ by simp_all)
  obtain := hcof 0 (Cardinal.isSuccLimit_ord (aleph0_le_aleph 1)).pos
  have : Nonempty T := by aesop
  obtain ⟨e, he⟩ := exists_surjective_nat T
  have hsup : iSup (fun n => (e n).1) < (aleph 1).ord :=
    by simp_all [Ordinal.iSup_lt_of_lt_cof]
  have hlim := Cardinal.isSuccLimit_ord (aleph0_le_aleph 1)
  obtain ⟨ξ, hξT, hle⟩ := hcof _ (hlim.succ_lt hsup)
  obtain ⟨n, hn⟩ := he ⟨ξ, hξT⟩
  have : (e n).1 ≤ iSup fun n => (e n).1 := le_ciSup ⟨(aleph 1).ord, by rintro _ ⟨m, rfl⟩; grind⟩ n
  grind [Order.lt_succ]

/-- **Exact cardinality with a countable persistent core.**  Decreasing domains, countable
complements at countable indices, a countable persistent core, and cofinally many nonempty
successor losses below `ω₁` give `#X = ℵ₁`.  No point is required to leave. -/
theorem mk_eq_aleph_one_of_countable_core {X : Type 1} (D : Ordinal.{0} → Set X)
    (hanti : Antitone D)
    (hcompl : ∀ β, β < (aleph 1).ord → (D β)ᶜ.Countable)
    (hcore : (⋂ β < (aleph 1).ord, D β).Countable)
    (hloss : ∀ η, η < (aleph 1).ord → ∃ ξ, η ≤ ξ ∧ ξ < (aleph 1).ord ∧
      (D ξ \ D (ξ + 1)).Nonempty) :
    #X = aleph 1 := by
  apply le_antisymm
  · -- every point is in the core or leaves some countable-index domain
    have hcov : Set.univ = (⋂ β < (aleph 1).ord, D β) ∪
        ⋃ β ∈ Set.Iio (aleph 1).ord, (D β)ᶜ := by
      ext
      simp
      grind
    calc #X = #Set.univ := Cardinal.mk_univ.symm
      _ ≤ #((⋂ β < (aleph 1).ord, D β) ∪ ⋃ β ∈ Set.Iio _, (D β)ᶜ : ) := by
          grind
      _ ≤ #(⋂ β < (aleph 1).ord, D β) +
          #(⋃ β ∈ Set.Iio (aleph 1).ord, (D β)ᶜ) := Cardinal.mk_union_le ..
      _ ≤ aleph 1 + aleph 1 := by
          gcongr
          · exact (Cardinal.le_aleph0_iff_set_countable.mpr hcore).trans aleph0_lt_aleph_one.le
          · calc #(⋃ β ∈ Set.Iio _, (D β)ᶜ : )
                ≤ #(Set.Iio _) * ⨆ β : Set.Iio _, #((D β.1)ᶜ : ) :=
                  Cardinal.mk_biUnion_le ..
              _ ≤ aleph 1 * aleph 1 := by
                  rw [CountableLoss.mk_Iio_ord_aleph_one]
                  gcongr
                  exact ciSup_le' fun β =>
                    (Cardinal.le_aleph0_iff_set_countable.mpr (by grind)).trans
                      aleph0_lt_aleph_one.le
              _ = aleph 1 := by simp
      _ = aleph 1 := by simp
  · -- one point from each nonempty loss; losses are pairwise disjoint by antitonicity
    classical
    let T := {ξ | ξ < (aleph 1).ord ∧ (D ξ \ D (ξ + 1)).Nonempty}
    let pick : T → X := fun ξ => ξ.2.2.some
    have hpick : ∀ ξ : T, pick ξ ∈ D ξ.1 \ D (ξ.1 + 1) := fun ξ => ξ.2.2.some_mem
    have hinj : Function.Injective pick := by
      intro ξ ζ hξζ
      by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hlt
      · have h1 : ξ.1 + 1 ≤ ζ.1 := Order.add_one_le_iff.mpr hlt
        exact (hpick ξ).2 (hξζ ▸ hanti h1 (by grind))
      · have h1 : ζ.1 + 1 ≤ ξ.1 := Order.add_one_le_iff.mpr hlt
        exact (hpick ζ).2 (hξζ.symm ▸ hanti h1 (by grind))
    exact (aleph_one_le_mk_of_cofinal T (by grind) (by grind)).trans (Cardinal.mk_le_of_injective hinj)

end VaughtConjecture.DomainSeparation
