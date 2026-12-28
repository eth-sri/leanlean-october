module

public import OAI.NumberTheory.DirichletL.Reflection.OriginalMask

@[expose] public section

namespace OAI.SevenEighths.InverseReflectedPhase

open ActualEisensteinCubic CompletedGauss

noncomputable section

section
variable (rows : Finset (Ideal Eis)) (R Q : Ideal Eis)

def originalResidualRows : Finset (Ideal Eis) :=
  (representativeRowFiber rows R Q).image (fun I => rowResidualPart I Q)

lemma originalResidualRows_reconstruct
    (hrows : ∀ I∈rows, I≠0) (K) (hK : K∈originalResidualRows rows R Q) :
    reconstructFiberRow R Q K∈representativeRowFiber rows R Q ∧
      rowResidualPart (reconstructFiberRow R Q K) Q=K := by
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hK
  have he := reconstructFiberRow_of_original rows R Q I hI (hrows I (Finset.mem_filter.mp hI).1)
  grind

end

theorem original_fiber_sum_reindex {M } [AddCommMonoid M]
    (rows) (R Q)
    (hrows : ∀ I∈rows, I≠0) (f : Ideal Eis→M) :
    ∑ I∈representativeRowFiber rows R Q,f I =
      ∑ K∈originalResidualRows rows R Q,f (reconstructFiberRow R Q K) := by
  rw [originalResidualRows,Finset.sum_image (by
      intro R hI J hJ he
      obtain ⟨hIS,hIA,hIT⟩ := Finset.mem_filter.mp hI
      obtain ⟨hJS,hJA,hJT⟩ := Finset.mem_filter.mp hJ
      calc
        R = _ := (row_powerful_mask_residual_product R Q (hrows R hIS)).symm
        _ = _ := by grind
        _ = J := row_powerful_mask_residual_product J Q (hrows J hJS))]
  apply Finset.sum_congr rfl
  intro I hI
  rw [reconstructFiberRow_of_original rows R Q I hI (hrows I (Finset.mem_filter.mp hI).1)]

theorem original_fiber_energy_reindex (rows) (R Q)
    (hrows : ∀ I∈rows, I≠0) (f : Ideal Eis→ℂ) :
    ∑ I∈representativeRowFiber rows R Q,‖f I‖^2 =
      ∑ K∈originalResidualRows rows R Q,‖f (reconstructFiberRow R Q K)‖^2 :=
  by grind [original_fiber_sum_reindex]
