module

public import Erdos821.P3Clean.Structure
public import Erdos821.P3Clean.Contractions

/-! The damping factors of a literal clean edge. -/

@[expose] public noncomputable section

namespace Erdos821.P3Clean

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {P : PrimeGroups} {F : FixedData}

section
variable {M : ℕ}

def pendingDamping (rho : ℝ) (s : P.MemoryState M)  :=
  rho ^ ∑ g : P.BigGroup, (zeroMemoryIndices (s.2.2 g)).card

section
variable (r : MemoryParameters F) (s : P.MemoryState M)

theorem pendingDamping_nonneg :
    0 ≤ pendingDamping r.rho s := pow_nonneg r.rho_pos.le _

theorem pendingDamping_le_one :
    pendingDamping r.rho s ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le

end

end

section
variable {J m : ℕ} (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)

theorem edgeChoiceCoefficient_rho (s t) (c) :
    edgeChoiceCoefficient A n rho theta i s t c =
      pendingDamping rho s * edgeChoiceCoefficient A n 1 theta i s t c *
        pendingDamping rho t := by
  simp only [edgeChoiceCoefficient]
  rw [show rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 = pendingDamping rho (permuteActive c.1 s) * rawEdgeWeight A n 1 (A.pattern c.2.2.1) c.2.2.2.1 (permuteActive c.1 s) (permuteActive c.2.1 t) c.2.2.2.2 * pendingDamping rho (permuteActive c.2.1 t) by
      simp only [rawEdgeWeight, one_pow, mul_one, pendingDamping, pow_add]
      ring]
  simp only [Complex.ofReal_mul]
  change (pendingDamping rho s : ℂ) * _ * pendingDamping rho t * _ * _ = _
  ring

theorem memoryEdgeKernel_rho (mode)
    (phi)
    (s t) :
    memoryEdgeKernel A n rho theta i mode phi s t =
      pendingDamping rho s * memoryEdgeKernel A n 1 theta i mode phi s t *
        pendingDamping rho t := by
  classical
  have hc (c : EdgeChoice A s) :
      (if edgeChoiceValid A mode i s t c then
        edgeChoiceCoefficient A n rho theta i s t c * phi s t c else 0) =
      pendingDamping rho s *
        (if edgeChoiceValid A mode i s t c then
          edgeChoiceCoefficient A n 1 theta i s t c * phi s t c else 0) *
        pendingDamping rho t := by
    grind [edgeChoiceCoefficient_rho]
  simp only [memoryEdgeKernel]
  simp_rw [hc]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

end

theorem memoryMass_nonneg (J n)
    (hV : ∀ g, 0 < P.V g)
    (hb : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val)
    (s) : 0 ≤ P.memoryMass F J n s := by
  classical
  have ht (g : P.BigGroup) (p : P.Prime g.val) : 0 ≤ tiltedMu F P n g.val p := by
    unfold tiltedMu
    apply inv_nonneg.mpr
    exact (mul_pos (mul_pos (hV g.val)
      (by exact_mod_cast (P.prime g.val p.val p.property).pos)) (hb g p)).le
  have hg (g : P.BigGroup) : 0 ≤ P.groupMemoryMass F n g.val (s.2.2 g) := by
    unfold PrimeGroups.groupMemoryMass
    apply div_nonneg
    · apply Multiset.prod_nonneg
      intro z hz
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hz
      grind
    · positivity
  unfold PrimeGroups.memoryMass
  split_ifs
  · apply mul_nonneg
    · apply mul_nonneg
      · apply mul_nonneg
        · positivity
        · exact Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
      · exact Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun i _ => ht g _))
    · exact Finset.prod_nonneg (fun g _ => hg g)
  positivity
