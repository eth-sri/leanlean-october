module

public import OAI.NumberTheory.DirichletL.Inversion.InitialFibers
public import OAI.NumberTheory.DirichletL.Descent.Fibers
public import OAI.NumberTheory.DirichletL.Descent.Sharp

@[expose] public section

namespace OAI.SevenEighths.InverseMoment

open CompletedGauss CanonicalQuadraticSieve SevenEighths.InverseInitialFibers IdealMobiusDivisorSum

open scoped Classical

noncomputable section

abbrev InitialChild := Ideal Eis × Ideal Eis × Eis

def initialChild {J } (x : InitialTuple J) : InitialChild :=
  (idealQuotient x.divisor x.common, x.divisor * x.residual,
    primaryGenerator x.divisor * x.frequency)

structure InitialSourceValid {J : ℕ} (x : InitialTuple J) : Prop where
  common_ne_zero : x.common ≠ 0
  residual_ne_zero : x.residual ≠ 0
  divisor_good : primaryGenerator x.divisor ≠ 0
  divisor_dvd : x.divisor ∣ x.common
  assigned_dvd : ∀ i, (x.assigned i).val ∣ x.common * x.residual

section
variable {J : ℕ}

section
variable (x : InitialTuple J) (hx : InitialSourceValid x)
include hx

theorem initialChild_valid :
    Valid x (initialChild x).1 (initialChild x).2.1 (initialChild x).2.2 := by
  have ht : idealQuotient x.divisor x.common * x.divisor = x.common := by
    rw [mul_comm, idealQuotient_mul hx.divisor_dvd]
  refine ⟨ht, rfl, hx.divisor_good, rfl, ?_⟩
  intro i
  change (x.assigned i).val ∣ idealQuotient x.divisor x.common * (x.divisor * x.residual)
  rw [← mul_assoc, ht]
  exact hx.assigned_dvd i

theorem initialChild_nonzero :
    (initialChild x).1 ≠ 0 ∧ (initialChild x).2.1 ≠ 0 := by
  constructor
  · intro ht
    have he := (initialChild_valid x hx).common_eq
    rw [ht, zero_mul] at he
    exact hx.common_ne_zero he.symm
  · exact mul_ne_zero (by
      intro he
      exact hx.divisor_good (by simp [he])) hx.residual_ne_zero

end

def initialQuotientSet (source : Finset (InitialTuple J))  :=
  source.image (fun x => (initialChild x).1)

end

def initialDivisorWeight (J) (c : InitialChild)  :=
  (idealDivisors c.2.1).card ^ (J + 1) * ((idealDivisors c.1).card : ℝ) ^ J

variable {J : ℕ} (source : Finset (InitialTuple J)) (hsource : ∀ x ∈ source, InitialSourceValid x)
include hsource

theorem initialChild_fiber_weight (c)
    (ht : c.1 ≠ 0) (hf : c.2.1 ≠ 0) (w : InitialTuple J → ℝ)
    (hw : ∀ x ∈ source, w x ≤ 1) :
    ∑ x ∈ source with initialChild x = c, w x ≤ initialDivisorWeight J c := by
  calc
    _ ≤ _ :=
      Finset.sum_le_sum (fun x hx => hw x (Finset.mem_filter.mp hx).1)
    _ = (source.filter (fun x => initialChild x = c)).card := by simp
    _ ≤ _ := by
      have hh := show ({x ∈ source | OAI.SevenEighths.InverseMoment.initialChild x = c}).card ≤ (idealDivisors c.2.1).card^(J+1) * (idealDivisors c.1).card^J by
          have hT : ∀ x ∈ {x ∈ source | OAI.SevenEighths.InverseMoment.initialChild x = c}, Valid x c.1 c.2.1 c.2.2 := (show ∀ x ∈ source.filter (fun x => initialChild x = c), Valid x c.1 c.2.1 c.2.2 by grind [initialChild_valid])
          apply (show ({x ∈ source | OAI.SevenEighths.InverseMoment.initialChild x = c}).card ≤ (idealDivisors c.2.1).card * (idealDivisors (c.1*c.2.1)).card^J by
              let D := idealDivisors c.2.1
              let E := idealDivisors (c.1*c.2.1)
              let encode (x : ({x ∈ source | OAI.SevenEighths.InverseMoment.initialChild x = c})) : D × (Fin J → E) :=
                (⟨x.val.divisor, (mem_idealDivisors hf).mpr (divisor_dvd (hT x.val x.property))⟩,
                  fun i => ⟨(x.val.assigned i).val,
                    (mem_idealDivisors (mul_ne_zero ht hf)).mpr ((hT x.val x.property).assigned_dvd i)⟩)
              simpa  using Fintype.card_le_of_injective encode (by
                    intro x y hxy
                    apply Subtype.ext
                    apply valid_key_injective c.1 c.2.1 c.2.2 hf (hT x.val x.property) (hT y.val y.property)
                    · grind
                    · funext i
                      apply Subtype.ext
                      exact congrArg (fun z => z.val) (congrFun (congrArg Prod.snd hxy) i))).trans
          calc
            _ ≤ _ :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (divisor_card_mul_le c.1 c.2.1 ht hf) J)
            _ = _ := by ring
      dsimp only [initialDivisorWeight]
      exact_mod_cast hh

theorem initial_energy_projection
    (labels : Finset (Ideal Eis)) (rows)
    (hlabels : ∀ f ∈ labels, f ≠ 0)
    (hchild : ∀ x ∈ source, (initialChild x).2.1 ∈ labels ∧ (initialChild x).2.2 ∈ rows)
    (w : InitialTuple J → ℝ) (hw : ∀ x ∈ source, w x ≤ 1) (F : InitialChild → ℂ) :
    ∑ x ∈ source, w x * ‖F (initialChild x)‖ ^ 2 ≤
      ∑ t ∈ initialQuotientSet source, ((idealDivisors t).card : ℝ) ^ J *
        ∑ f ∈ labels, ((idealDivisors f).card : ℝ) ^ (J + 1) *
          ∑ k ∈ rows, ‖F (t, f, k)‖ ^ 2 := by
  apply (fiber_energy_bound source (initialQuotientSet source ×ˢ labels ×ˢ rows)
        initialChild w (initialDivisorWeight J) (fun c => ‖F c‖ ^ 2) (by
            intro x hx
            exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
              Finset.mem_product.mpr (hchild x hx)⟩)
        (fun _ _ => sq_nonneg _) (by
            intro c hc
            obtain ⟨ht, hfk⟩ := Finset.mem_product.mp hc
            obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
            grind [initialChild_nonzero, initialChild_fiber_weight])).trans_eq
  simp only [Finset.sum_product, initialDivisorWeight, Finset.mul_sum]
  grind
