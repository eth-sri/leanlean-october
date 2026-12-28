module

public import OAI.NumberTheory.DirichletL.ConductorPresentation

@[expose] public section

namespace OAI.SevenEighths.ResidueCharacter

open scoped Classical

noncomputable section

variable {A : Type*} [CommRing A]

section
variable {M L : Ideal A} (hML : M ≤ L) (χ : MulChar (A ⧸ L) ℂ)

def inflate :
    MulChar (A ⧸ M) ℂ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp
    (Units.map (Ideal.Quotient.factor hML).toMonoidHom))

theorem inflate_apply
    (x) :
    inflate hML χ x = if IsUnit x then χ (Ideal.Quotient.factor hML x) else 0 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simpa  using show inflate hML χ u = χ (Ideal.Quotient.factor hML (u : A ⧸ M)) from MulChar.ofUnitHom_coe _ u
  · simp only [hx, ite_false, MulChar.map_nonunit _ hx]

theorem inflate_mk (a) :
    inflate hML χ (Ideal.Quotient.mk M a) =
      if IsUnit (Ideal.Quotient.mk M a) then χ (Ideal.Quotient.mk L a) else 0 := by
  simpa only [Ideal.Quotient.factor_mk] using inflate_apply hML χ (Ideal.Quotient.mk M a)

theorem inflate_global_units
    (hχ : ∀ u : Aˣ, χ (Ideal.Quotient.mk L u) = 1) :
    ∀ u : Aˣ, inflate hML χ (Ideal.Quotient.mk M u) = 1 := by
  intro u
  rw [inflate_mk]
  simp only [u.isUnit.map (Ideal.Quotient.mk M), ite_true, hχ]

end

variable (I J : Ideal A)

theorem isUnit_mk_inf_iff (a) :
    IsUnit (Ideal.Quotient.mk (I ⊓ J) a) ↔
      IsUnit (Ideal.Quotient.mk I a) ∧ IsUnit (Ideal.Quotient.mk J a) := by
  constructor
  · intro h
    constructor
    · simpa  using
        h.map (Ideal.Quotient.factor inf_le_left)
    · simpa  using
        h.map (Ideal.Quotient.factor inf_le_right)
  · rintro ⟨hI, hJ⟩
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hI
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hJ
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    apply isUnit_iff_exists_inv.mpr
    refine ⟨Ideal.Quotient.mk (I ⊓ J) (b + c - a * b * c), ?_⟩
    rw [← map_mul]
    apply (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr
    rw [show a * (b + c - a * b * c) - 1 = -((a * b - 1) * (a * c - 1)) by ring]
    exact ⟨I.neg_mem (I.mul_mem_right _ ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (by simpa  using hb))), J.neg_mem (J.mul_mem_left _ ((Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp (by simpa  using hc)))⟩

variable (χ : MulChar (A ⧸ I) ℂ) (ψ : MulChar (A ⧸ J) ℂ)

def product :
    MulChar (A ⧸ I ⊓ J) ℂ :=
  inflate inf_le_left χ * inflate inf_le_right ψ

theorem product_mk
    (a) :
    product I J χ ψ (Ideal.Quotient.mk (I ⊓ J) a) =
      χ (Ideal.Quotient.mk I a) * ψ (Ideal.Quotient.mk J a) := by
  rw [product, MulChar.mul_apply, inflate_mk, inflate_mk]
  by_cases ha : IsUnit (Ideal.Quotient.mk (I ⊓ J) a)
  · grind
  · simp only [ha, ite_false, zero_mul]
    by_cases hI : IsUnit (Ideal.Quotient.mk I a)
    · rw [MulChar.map_nonunit _ (show ¬ IsUnit (Ideal.Quotient.mk J a) by grind [isUnit_mk_inf_iff]), mul_zero]
    · rw [MulChar.map_nonunit _ hI, zero_mul]

theorem product_global_units
    (hχ : ∀ u : Aˣ, χ (Ideal.Quotient.mk I u) = 1)
    (hψ : ∀ u : Aˣ, ψ (Ideal.Quotient.mk J u) = 1) :
    ∀ u : Aˣ, product I J χ ψ (Ideal.Quotient.mk (I ⊓ J) u) = 1 := by
  intro u
  rw [product_mk, hχ, hψ, one_mul]
