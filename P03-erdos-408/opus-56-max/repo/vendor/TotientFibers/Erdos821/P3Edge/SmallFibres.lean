module

public import Erdos821.P3Edge.SmallDamp
public import Erdos821.P3Edge.SmallFresh
public import Erdos821.P3Edge.TransferBounds

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.P3Edge

open Erdos821.Blueprint.Graph Erdos821.S2Core

variable {F : FixedData} {P : PrimeGroups} {g : P.Group}

def smallPrefixFibre (J ell) (y : (p : P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g)  :=
  Finset.univ.filter (fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j, a (Fin.castAdd ell j) = d j)

variable (F : FixedData) (J : ℕ)

section
variable (g : P.SmallGroup)

/-- Per-small-group damped weight. -/
def smallGroupWeight
    (y : (p : P.Prime g.val) → ZMod p.val)  :=
  P.V g.val ^ (-(F.ell : ℤ)) *
    F.q ^ (((Finset.univ.filter (fun p => y p = 0)).card -
      (J + (F.ell : ℝ))) / 2)

lemma smallGroupWeight_nonneg
    (hV : 0 < P.V g.val) (y) :
    0 ≤ smallGroupWeight F J g y := by
  unfold smallGroupWeight
  exact mul_nonneg (zpow_nonneg hV.le _) (Real.rpow_nonneg F.q_pos.le _)

end

/-- The product of `smallGroupWeight` over all small groups equals
`smallTargetFactor F * smallDamping F J y`. -/
lemma prod_smallGroupWeight_eq (y) :
    ∏ g : P.SmallGroup, smallGroupWeight F J g (y g) =
      smallTargetFactor (P := P) F * smallDamping F J y := by
  unfold smallGroupWeight smallTargetFactor smallDamping smallOmega
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos F.q_pos]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Nat.cast_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Unconditional bound on the small-group fiber sum for one small group `g`. -/
lemma smallPrefixFibre_sum_le (m) (Csmall0)
    (hCsmall0 : ∀ Y, F.ell ≤ Y →
      Y ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0)
    (g) (hVlo : F.vMin ≤ P.V g.val)
    (y) (d) :
    (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) ≤
      max 1 (max 1 (F.vMin⁻¹ ^ (F.ell + m)) * Csmall0) := by
  classical
  rw [show (∑ b : Fin (J + F.ell) → P.Prime g.val, if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) = (smallPrefixFibre J F.ell y d).card * smallGroupWeight F J g y by rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]]
  rcases Finset.eq_empty_or_nonempty (smallPrefixFibre J F.ell y d) with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  · obtain ⟨hd, hy, hZ⟩ := show Function.Injective d ∧ (∀ j, y (d j) = 0) ∧ J + F.ell ≤ (Finset.univ.filter (fun p : P.Prime (↑g) => y p = 0)).card by
      classical
      obtain ⟨a, ha⟩ := hne
      obtain ⟨hinj, hzero, hprefix⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        grind
      · intro j
        rw [← hprefix j]
        exact hzero _
      · rw [← show (Finset.univ.image a).card = J + F.ell by
            rw [Finset.card_image_of_injective _ hinj]
            simp]
        apply Finset.card_le_card
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩
    set Z := (Finset.univ.filter (fun p => y p = 0)).card
    have hY : F.ell ≤ Z - J := by omega
    have hexp_eq : (Z - (J + F.ell)) / 2 =
        ((Z - J - F.ell : ℕ) : ℝ) / 2 := by
      have h1 : Z - J - F.ell = Z - (J + F.ell) := Nat.sub_sub Z J F.ell
      rw [h1, Nat.cast_sub hZ, Nat.cast_add]
    calc _
        ≤ _ :=
          mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (by
              classical
              let Z := Finset.univ.filter (fun p => y p = 0)
              let D := Finset.univ.image d
              let B := Z \ D
              let suffix : {a // a ∈ smallPrefixFibre J F.ell y d} → Fin F.ell ↪ {p // p ∈ B} :=
                fun a => {
                  toFun := fun i => ⟨a.val (Fin.natAdd J i), by
                    obtain ⟨ha, hzero, hprefix⟩ := (Finset.mem_filter.mp a.property).2
                    apply Finset.mem_sdiff.mpr
                    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
                    intro hp
                    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
                    have hv := congrArg Fin.val (show Fin.castAdd F.ell j = Fin.natAdd J i from ha ((hprefix j).trans hj))
                    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
                    omega⟩
                  inj' := by
                    intro i j hij
                    obtain ⟨ha, _, _⟩ := (Finset.mem_filter.mp a.property).2
                    have hh := ha (congrArg Subtype.val hij)
                    apply Fin.ext
                    have hv := congrArg Fin.val hh
                    simp only [Fin.val_natAdd] at hv
                    omega
                }
              have hinj : Function.Injective suffix := by
                intro a b hab
                apply Subtype.ext
                funext i
                refine Fin.addCases (fun j => ((((Finset.mem_filter.mp a.property).2).2.2 j).trans (((Finset.mem_filter.mp b.property).2).2.2 j).symm)) (fun j => (congrArg Subtype.val (congrArg (fun f => f j) hab))) i

              have hc := Fintype.card_le_of_injective suffix hinj
              simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, show B.card = Z.card - J by rw [Finset.card_sdiff_of_subset (by
                  intro p hp
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
                  grind), show D.card = J by
                  rw [Finset.card_image_of_injective _ hd]
                  simp]] using hc))
                (descFactorial_le_pow (Z - J) F.ell)) (smallGroupWeight_nonneg F J g (lt_of_lt_of_le F.vMin_pos hVlo) y)
      _ = P.V g.val ^ (-(F.ell : ℤ)) *
          (((Z - J : ℕ) : ℝ) ^ F.ell *
            F.q ^ (((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2)) := by
          unfold smallGroupWeight
          ring
      _ ≤ _ := by
          apply mul_le_mul (Vinv_pow_le F.vMin_pos (P.V g.val) hVlo F.ell (Nat.le_add_right _ _)) (show (Z - J : ℕ) ^ F.ell * F.q ^ (((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2) ≤ Csmall0 by grind)
          · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg F.q_pos.le _)
          positivity
      _ ≤ _ := le_max_right _ _
