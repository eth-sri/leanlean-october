module

public import Mathlib.Analysis.Complex.Norm
public import Erdos821.S34.CellSup
public import Erdos821.S34.OwnedLeafProofs
public import Erdos821.P4Frame.Frame
public import Erdos821.P5.MomentNumerics

@[expose] public noncomputable section

namespace Erdos821.S34Core
open scoped Classical

def frameCellMass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (j : κ) : ℝ :=
  ∑ x, if cell x = j then w x else 0

section
variable {α κ γ : Type*} [Fintype α] [Fintype γ] [DecidableEq κ] (w : α → ℝ) (cell : α → κ)
  (χ : γ → α → ℂ) (ξ : ℝ)

def frameCellKernel (D X : α) : ℂ :=
  if cell D = cell X ∧ ξ ≤ frameCellMass w cell (cell X) then
    (frameCellMass w cell <| cell X : ℂ)⁻¹ * ∑ c, star (χ c D) * χ c X
  else 0

def frameCellApply (f : α → ℂ) (X : α) : ℂ :=
  ∑ D, (w D : ℂ) * frameCellKernel w cell χ ξ D X * f D

end

def weightedFrameNorm {α : Type*} [Fintype α] (w : α → ℝ) (f : α → ℂ) : ℝ :=
  Real.sqrt <| ∑ x, w x * ‖f x‖ ^ 2

/-- §3 conditional frame estimate. Weights need not have total mass one.
There is no cell-count cost: distinct cells are orthogonal blocks.
Suggested route: weighted vectors sqrt(w x) χ(c,x) / sqrt(cell mass),
then OAI.LargePrimeGaps.norm_sum_smul_sq_le_gram and gram_large_sieve
(OAI.NumberTheory.PrimeGaps.AdditiveSieve, prebuilt). -/
def CellFrameTask : Prop :=
  ∀ (α κ γ : Type) [Fintype α] [Fintype κ] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ),
    (∀ x, 0 ≤ w x) → (∀ c x, ‖χ c x‖ ≤ 1) → 0 < ξ → 0 ≤ δ →
    (∀ j : κ, ξ ≤ frameCellMass w cell j → ∀ c d : γ, c ≠ d →
      ‖∑ x, if cell x = j then (w x : ℂ) * star (χ c x) * χ d x else 0‖ ≤ δ) →
    ∀ f : α → ℂ,
      weightedFrameNorm w (frameCellApply w cell χ ξ f) ≤
        (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f

theorem group_law_sum (G : S34.Core.PrimeGroups) (g : Fin G.size)
    (hV : 0 < S34.Core.mass G g) :
    (∑ p : S34.Core.Label G g, S34.Core.mu G g p.val) = 1 := by
  simp only [S34.Core.mu, one_div, mul_inv_rev]
  rw [← Finset.sum_mul]
  have hs : (∑ p : S34.Core.Label G g, (p.val : ℝ)⁻¹) = S34.Core.mass G g := by
    change (∑ p : ↥(G.primes g), (p.val : ℝ)⁻¹) = _
    simp [S34.Core.mass, one_div]
    exact Finset.sum_attach (G.primes g) fun p => (p : ℝ)⁻¹
  rw [hs, mul_inv_cancel₀ hV.ne']

theorem tuple_law_sum (G : S34.Core.PrimeGroups) (k : Fin G.size → ℕ)
    (hV : ∀ g, 0 < S34.Core.mass G g) :
    (∑ z : S34.Core.Tuple G k, S34.Core.tupleWeight G k z) = 1 := by
  have hrow (g : Fin G.size) :
      (∑ row : Fin (k g) → S34.Core.Label G g, ∏ j, S34.Core.mu G g (row j).val) = 1 := Eq.trans (Fintype.prod_sum fun _j : Fin <| k g => fun p : S34.Core.Label G g => S34.Core.mu G g p.val).symm <| by simp [group_law_sum G g <| hV g]
  change (∑ z : ∀ g, Fin (k g) → S34.Core.Label G g,
    ∏ g, ∏ j, S34.Core.mu G g (z g j).val) = 1
  exact Eq.trans (Fintype.prod_sum fun g => fun row : Fin (k g) → S34.Core.Label G g =>
        ∏ j, S34.Core.mu G g (row j).val).symm <| by simp only [hrow, Finset.prod_const_one]

theorem discarded_cell_mass {α κ : Type*} [Fintype α] [DecidableEq κ]
    (w : α → ℝ) (cell : α → κ) (ξ : ℝ) (hξ : 0 ≤ ξ) :
    (∑ x, if frameCellMass w cell (cell x) < ξ then w x else 0) ≤
      (Finset.univ.image cell |>.card : ℝ) * ξ := by
  rw [Erdos821.S34.Proofs.sum_filter_partition Finset.univ cell]
  calc
    _ ≤ ∑ _ ∈ Finset.univ.image cell, ξ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : frameCellMass w cell j < ξ
      · calc
          _ = ∑ x ∈ Finset.univ.filter (cell · = j), w x := by
            apply Finset.sum_congr rfl
            intro x hx
            simp_all
          _ ≤ ξ := le_of_eq_of_le (by rw [Finset.sum_filter]; rfl) hj.le
      · have hz : (∑ x ∈ Finset.univ.filter (cell · = j),
            if frameCellMass w cell (cell x) < ξ then w x else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          simp [Finset.mem_filter.mp hx |>.2, hj]
        rw [hz]
        exact hξ
    _ = _ := by simp

open Blueprint.Analytic

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ) (Q : ℕ) (h ξ : ℝ)

theorem kernel_log_localization (hh : 0 < h) (D X : ℕ)
    (hne : cellKernel G k Q h ξ D X ≠ 0) :
    |Real.log D - Real.log X| < h := by
  have heq : cell h D = cell h X := by
    unfold cellKernel at hne
    split_ifs at hne with hc
    · exact hc.1
    · exact False.elim <| hne rfl
  have hDlo := Int.floor_le <| Real.log D / h
  have hDhi := Int.lt_floor_add_one <| Real.log D / h
  have hXlo := Int.floor_le <| Real.log X / h
  have hXhi := Int.lt_floor_add_one <| Real.log X / h
  change ⌊Real.log D / h⌋ = ⌊Real.log X / h⌋ at heq
  rw [heq] at hDlo hDhi
  have hDlo' := le_div_iff₀ hh |>.mp hDlo
  have hDhi' := div_lt_iff₀ hh |>.mp hDhi
  have hXlo' := le_div_iff₀ hh |>.mp hXlo
  have hXhi' := div_lt_iff₀ hh |>.mp hXhi
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem kernel_l1_bound (hξ : 0 < ξ) (X : ℕ) :
    (∑ D : Tuple G k, tupleWeight G k D * ‖cellKernel G k Q h ξ (product G k D) X‖) ≤
      (Q : ℝ) ^ 2 := by
  let ν := cellMass G k h <| cell h X
  have hw (D : Tuple G k) : 0 ≤ tupleWeight G k D :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k D
  by_cases hret : ξ ≤ ν
  · have hν := hξ.trans_le hret
    have hpoint (D : Tuple G k) :
        ‖cellKernel G k Q h ξ (product G k D) X‖ ≤
          if cell h (product G k D) = cell h X then (Q : ℝ) ^ 2 / ν else 0 := by
      by_cases hm : cell h (product G k D) = cell h X
      · rw [ite_eq_left hm, show cellKernel G k Q h ξ (product G k D) X =
            cellKernel G k Q h ν (product G k D) X by
            simp [cellKernel, hm, show ξ ≤ cellMass G k h (cell h X) from hret, ν]]
        apply cell_kernel_sup_proof <;> assumption
      · simp [cellKernel, hm]
    calc
      _ ≤ _ :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hpoint D) <| hw D
      _ = _ :=
        Eq.trans (by
        dsimp [ν, cellMass]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        split_ifs <;> ring) <| div_mul_cancel₀ _ hν.ne'
  · have hz (D : Tuple G k) : cellKernel G k Q h ξ (product G k D) X = 0 := by
      simp only [cellKernel]
      simp only [show ¬ ξ ≤ cellMass G k h (cell h X) from hret, and_false, ite_false]
    simp only [hz, norm_zero, mul_zero, Finset.sum_const_zero]
    positivity

end

theorem cellFrameTask_proof : CellFrameTask :=
  Erdos821.P4Frame.CellFrameTask_proof

/-- A frame acts on its finite set of occupied cells, even when the cell
index type itself is infinite. -/
theorem frame_any_cell {α κ γ : Type} [Fintype α] [Fintype γ] [DecidableEq κ]
    (w : α → ℝ) (c : α → κ) (χ : γ → α → ℂ) (ξ δ : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hχ : ∀ a x, ‖χ a x‖ ≤ 1)
    (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : κ, ξ ≤ frameCellMass w c j → ∀ a b : γ, a ≠ b →
      ‖∑ x, if c x = j then (w x : ℂ) * star (χ a x) * χ b x else 0‖ ≤ δ)
    (f : α → ℂ) :
    weightedFrameNorm w (frameCellApply w c χ ξ f) ≤
      (1 + (Fintype.card γ : ℝ) * δ / ξ) * weightedFrameNorm w f := by
  let cells := Finset.univ.image c
  let c' : α → ↥cells := fun x => ⟨c x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  have heq (x : α) (j : ↥cells) : c' x = j ↔ c x = j.val := Subtype.ext_iff
  have hm (j : ↥cells) : frameCellMass w c' j = frameCellMass w c j.val := by
    simp only [frameCellMass, heq]
  have hk (D X : α) : frameCellKernel w c' χ ξ D X = frameCellKernel w c χ ξ D X := by
    simp only [frameCellKernel, hm, heq]
    rfl
  have hg (j : ↥cells) (hj : ξ ≤ frameCellMass w c' j)
      (a b : γ) (hab : a ≠ b) :
      ‖∑ x, if c' x = j then (w x : ℂ) * star (χ a x) * χ b x else 0‖ ≤ δ := by
    simp only [heq]
    exact hgram j.val (by rwa [hm] at hj) a b hab
  have ht := cellFrameTask_proof α ↥cells γ w c' χ ξ δ hw hχ hξ hδ hg f
  rwa [show frameCellApply w c' χ ξ f = frameCellApply w c χ ξ f by
    funext X
    simp only [frameCellApply, hk]] at ht

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ)

def cellApply (Q : ℕ)
    (h ξ : ℝ) (f : Tuple G k → ℂ) (X : Tuple G k) : ℂ :=
  expect G k fun D => cellKernel G k Q h ξ (product G k D) (product G k X) * f D

theorem cell_operator_norm (Q : ℕ)
    (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k fun z => if cell h (product G k z) = j then
        star (charValue χ <| product G k z) * charValue ψ (product G k z) else 0‖ ≤ δ)
    (f : Tuple G k → ℂ) :
    tupleNorm G k (cellApply G k Q h ξ f) ≤
      (1 + (Q : ℝ) ^ 2 * δ / ξ) * tupleNorm G k f := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h <| product G k z
  let χ := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val <| product G k z
  have hw (z : Tuple G k) :=
    Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) k z
  have hg (j : ℤ) (hj : ξ ≤ frameCellMass w c j)
      (a b : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ z, if c z = j then (w z : ℂ) * star (χ a z) * χ b z else 0‖ ≤ δ := by
    have ht := hgram j hj a.val a.property b.val b.property fun he => hab <| Subtype.ext he
    simpa only [expect, w, c, χ, mul_ite, mul_zero, mul_assoc] using ht
  have hf := frame_any_cell w c χ ξ δ hw
    (fun a z => primitiveCharacterTask_proof.2 Q a.val <| product G k z) hξ hδ hg f
  have hk (D X : Tuple G k) : frameCellKernel w c χ ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧
        ξ ≤ cellMass G k h (cell h <| product G k X) then
      (cellMass G k h <| cell h <| product G k X : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val <| product G k D) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        fun a => star (charValue a <| product G k D) * charValue a (product G k X)
    · rfl
  rw [show frameCellApply w c χ ξ f = cellApply G k Q h ξ f by
    funext X
    simp only [frameCellApply, cellApply, expect, hk, w, mul_assoc]] at hf
  have hc : (Fintype.card ↥(primitiveCharacters Q) : ℝ) ≤ (Q : ℝ) ^ 2 := by
    simpa only [Fintype.card_coe] using (show (primitiveCharacters Q |>.card : ℝ) ≤ (Q : ℝ) ^ 2 by
      exact_mod_cast primitiveCharacterTask_proof.1 Q)
  exact le_trans hf <| by
      apply mul_le_mul_of_nonneg_right _ <| Real.sqrt_nonneg _
      gcongr

section
variable (z : Tuple G k)

theorem tuple_product_pos :
    0 < product G k z := by
  apply Finset.prod_pos
  intro g _
  apply Finset.prod_pos
  intro j _
  exact G.prime g (z g j).val (z g j).property |>.pos

theorem log_tuple_product :
    Real.log (product G k z) = ∑ g, ∑ j, Real.log (z g j).val := by
  simp only [product, Nat.cast_prod]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro g _
    rw [Real.log_prod]
    intro j _
    exact_mod_cast G.prime g (z g j).val (z g j).property |>.ne_zero
  · intro g _
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact_mod_cast G.prime g (z g j).val (z g j).property |>.ne_zero

end

theorem slot_count_bound (m : ℕ)
    (hk : bigSlots G k m) : (∑ g, k g) ≤ m * G.big.card := by
  calc
    _ ≤ ∑ _g ∈ G.big, m :=
      le_of_eq_of_le (by
      symm
      apply Finset.sum_subset <| Finset.subset_univ _
      intro g _ hg
      apply hk.2 g |>.2
      simpa [PrimeGroups.big] using hg) <| Finset.sum_le_sum fun g _ => hk.2 g |>.1
    _ = _ := by simp [mul_comm]

end

theorem log_product_bounds (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hL : 0 ≤ L x) (hG : Admissible P x G) (k : Fin G.size → ℕ) (m : ℕ)
    (hk : bigSlots G k m) (z : Tuple G k) :
    L x ^ P.c ≤ Real.log (product G k z) ∧
      Real.log (product G k z) ≤ (m : ℝ) * P.C₀ * T x * L x ^ P.d := by
  have hlabel (g : Fin G.size) (j : Fin <| k g) :
      L x ^ P.c ≤ Real.log (z g j).val ∧ Real.log (z g j).val ≤ L x ^ P.d := by
    have hbig : g ∉ G.small := by
      intro hg
      have hz := hk.2 g |>.2 hg
      have hj := j.isLt
      omega
    have hp := hG.2.2.2.1 g (z g j).val (z g j).property
    rw [ite_eq_right hbig] at hp
    have hpos : (0 : ℝ) < (z g j).val := by
      exact_mod_cast G.prime g (z g j).val (z g j).property |>.pos
    constructor
    · simpa using Real.log_le_log (Real.exp_pos _) hp.1
    · simpa using Real.log_le_log hpos hp.2
  rw [log_tuple_product]
  have hnonneg (g : Fin G.size) (j : Fin <| k g) : 0 ≤ Real.log (z g j).val :=
    Real.log_natCast_nonneg _
  constructor
  · have hex : ∃ g, 0 < k g := by
      by_contra! h
      have hz : (∑ g, k g) = 0 := Finset.sum_eq_zero fun g _ => Nat.eq_zero_of_le_zero <| h g
      have hspos := hk.1
      omega
    obtain ⟨g, hg⟩ := hex
    let j : Fin <| k g := ⟨0, hg⟩
    exact hlabel g j |>.1.trans <| Finset.single_le_sum (fun j _ => hnonneg g j)
      (Finset.mem_univ j) |>.trans <| Finset.single_le_sum (f := fun g => ∑ j, Real.log (z g j).val)
        (fun g _ => Finset.sum_nonneg fun j _ => hnonneg g j) <| Finset.mem_univ g
  · calc
      _ ≤ (∑ g, (k g : ℝ)) * L x ^ P.d :=
        le_of_le_of_eq (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ => hlabel g j |>.2) <| by simp [← Finset.sum_mul]
      _ ≤ (m : ℝ) * (G.big.card : ℝ) * L x ^ P.d := by
        apply mul_le_mul_of_nonneg_right _ <| Real.rpow_nonneg hL _
        exact_mod_cast slot_count_bound G k m hk
      _ ≤ _ := by
        have hb := hG.2.1.2
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hd : 0 ≤ L x ^ P.d := Real.rpow_nonneg hL _
        nlinarith [mul_le_mul_of_nonneg_left hb hm,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm) hd]

def unitPhase (t : ℝ) : ℂ := Complex.exp <| Complex.I * t

theorem norm_unitPhase (t : ℝ) : ‖unitPhase t‖ = 1 := by
  simp [unitPhase, Complex.norm_exp]

theorem unitPhase_add (s t : ℝ) : unitPhase (s + t) = unitPhase s * unitPhase t := by
  simp only [unitPhase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem norm_unitPhase_sub (s t : ℝ) : ‖unitPhase s - unitPhase t‖ ≤ |s - t| := by
  rw [show unitPhase s - unitPhase t = unitPhase t * (unitPhase (s - t) - 1) by
    rw [mul_sub, ← unitPhase_add]
    congr 1
    · congr 1
      ring
    · ring, norm_mul, norm_unitPhase, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))

section
variable (ζ β v : ℝ)

def logMultiplier : ℂ := unitPhase <| ζ * v + 2 * Real.pi * β * Real.exp v
theorem norm_logMultiplier : ‖logMultiplier ζ β v‖ = 1 := norm_unitPhase _

end

theorem exp_difference_bound (u v H : ℝ) (hu : u ≤ H) (hv : v ≤ H) :
    |Real.exp v - Real.exp u| ≤ Real.exp H * |v - u| := by
  have hb : ∀ t ∈ Set.Iic H, ‖deriv Real.exp t‖ ≤ Real.exp H := by
    intro t ht
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos <| Real.exp_pos t]
    exact Real.exp_le_exp.mpr ht
  exact (Convex.norm_image_sub_le_of_norm_deriv_le
      (fun t (_ht : t ∈ Set.Iic H) => Real.differentiableAt_exp) hb
      (convex_Iic H) hu hv)

theorem logMultiplier_difference (ζ β u v H : ℝ) (hu : u ≤ H) (hv : v ≤ H) :
    ‖logMultiplier ζ β v - logMultiplier ζ β u‖ ≤
      (|ζ| + 2 * Real.pi * |β| * Real.exp H) * |v - u| := by
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hβ : 0 ≤ 2 * Real.pi * |β| := by positivity
  calc
    _ ≤ |ζ * (v - u) + 2 * Real.pi * β * (Real.exp v - Real.exp u)| :=
      le_of_le_of_eq (norm_unitPhase_sub _ _) <| by congr 1; ring
    _ ≤ |ζ| * |v - u| + 2 * Real.pi * |β| * |Real.exp v - Real.exp u| :=
      le_of_le_of_eq (abs_add_le _ _) <| by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hπ]
    _ ≤ _ := le_of_le_of_eq (add_le_add (le_refl _) <| mul_le_mul_of_nonneg_left (exp_difference_bound u v H hu hv) hβ) <| by ring

section
variable {α κ γ : Type} [Fintype α] [Fintype γ] [DecidableEq κ] (w : α → ℝ) (c : α → κ)
  (χ : γ → α → ℂ)

theorem frame_apply_expansion
    (ξ : ℝ) (X : α) (b : γ) (hret : ξ ≤ frameCellMass w c (c X)) :
    frameCellApply w c χ ξ (χ b) X =
      ∑ a, (frameCellMass w c <| c X : ℂ)⁻¹ * χ a X *
        (∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0) := by
  unfold frameCellApply
  calc
    _ = ∑ D, ∑ a, (frameCellMass w c <| c X : ℂ)⁻¹ * χ a X *
        (if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0) := by
      apply Finset.sum_congr rfl
      intro D _
      by_cases hD : c D = c X
      · simp only [frameCellKernel, hD, hret, and_self, ite_true,
          Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        ring
      · simp [frameCellKernel, hD]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

theorem frame_reproduction (ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hχ : ∀ a x, ‖χ a x‖ ≤ 1) (X : α) (b : γ)
    (hret : ξ ≤ frameCellMass w c (c X))
    (hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (χ b D) * χ b D else 0) = (frameCellMass w c <| c X : ℂ))
    (hgram : ∀ a : γ, a ≠ b →
      ‖∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0‖ ≤ δ) :
    ‖frameCellApply w c χ ξ (χ b) X - χ b X‖ ≤ (Fintype.card γ : ℝ) * δ / ξ := by
  letI := Classical.decEq γ
  let ν := frameCellMass w c <| c X
  let F := fun a : γ => (ν : ℂ)⁻¹ * χ a X *
    (∑ D, if c D = c X then (w D : ℂ) * star (χ a D) * χ b D else 0)
  have hν := hξ.trans_le hret
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hb : F b = χ b X := by
    change (ν : ℂ)⁻¹ * χ b X *
      (∑ D, if c D = c X then (w D : ℂ) * star (χ b D) * χ b D else 0) = χ b X
    rw [hdiag]
    change (ν : ℂ)⁻¹ * χ b X * (ν : ℂ) = χ b X
    field_simp
  have heq : frameCellApply w c χ ξ (χ b) X - χ b X = ∑ a ∈ Finset.univ.erase b, F a := by
    rw [frame_apply_expansion w c χ ξ X b hret]
    change (∑ a, F a) - χ b X = _
    rw [← Finset.sum_erase_add _ _ <| Finset.mem_univ b, hb, add_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ ∑ _a ∈ Finset.univ.erase b, δ / ξ :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro a ha
      have hab := Finset.mem_erase.mp ha |>.1
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]
      calc
        _ ≤ ξ⁻¹ * δ :=
          le_trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hχ a X) <| inv_nonneg.mpr hν.le) (hgram a hab)
          (norm_nonneg _) <| by positivity) <| by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by
            simpa only [one_div] using one_div_le_one_div_of_le hξ hret) hδ
        _ = _ := by ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.erase b |>.card : ℝ) ≤ (Fintype.card γ : ℝ) := by
        exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := b))
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right hc <| div_nonneg hδ hξ.le
        _ = _ := by ring

end

section
variable (G : PrimeGroups) (k : Fin G.size → ℕ)

section
variable (Q : ℕ) (h ξ : ℝ)

theorem cellKernel_star (D X : ℕ) :
    star (cellKernel G k Q h ξ D X) = cellKernel G k Q h ξ X D := by
  by_cases hc : cell h D = cell h X
  · unfold cellKernel
    rw [hc]
    simp only [true_and]
    split_ifs
    · simp [mul_comm]
    · simp
  · simp [cellKernel, hc, Ne.symm hc]

variable (f : Tuple G k → ℂ)

def cellTransposeApply (D : Tuple G k) : ℂ :=
  expect G k fun X => cellKernel G k Q h ξ (product G k D) (product G k X) * f X

theorem cellTransposeApply_eq :
    cellTransposeApply G k Q h ξ f = fun D => star <| cellApply G k Q h ξ (fun X => star <| f X) D := by
  funext D
  simp only [cellTransposeApply, cellApply, expect, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  apply Finset.sum_congr rfl
  intro X _
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    congrArg ((tupleWeight G k X : ℂ) * · * f X) (cellKernel_star G k Q h ξ (product G k X) <| product G k D).symm

end

theorem tupleNorm_star (f : Tuple G k → ℂ) :
    tupleNorm G k (fun X => star <| f X) = tupleNorm G k f := by
  simp only [tupleNorm, norm_star]

theorem cell_transpose_operator_norm (Q : ℕ)
    (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ χ ∈ primitiveCharacters Q, ∀ ψ ∈ primitiveCharacters Q, χ ≠ ψ →
      ‖expect G k fun z => if cell h (product G k z) = j then
        star (charValue χ <| product G k z) * charValue ψ (product G k z) else 0‖ ≤ δ)
    (f : Tuple G k → ℂ) :
    tupleNorm G k (cellTransposeApply G k Q h ξ f) ≤
      (1 + (Q : ℝ) ^ 2 * δ / ξ) * tupleNorm G k f := by
  rw [cellTransposeApply_eq, tupleNorm_star]
  simpa only [tupleNorm_star] using cell_operator_norm G k Q h ξ δ hξ hδ hgram fun X => star <| f X

end

theorem occupied_cell_count {α : Type*} [Fintype α] (n : α → ℕ)
    (h H : ℝ) (hh : 0 < h) (hH : 0 ≤ H)
    (hn : ∀ x, Real.log (n x) ≤ H) :
    (Finset.univ.image (fun x => cell h <| n x) |>.card : ℝ) ≤ H / h + 1 := by
  have hfloor := Int.floor_nonneg.mpr <| div_nonneg hH hh.le
  have hs : Finset.univ.image (fun x => cell h <| n x) ⊆ Finset.Icc 0 ⌊H / h⌋ := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hj
    apply Finset.mem_Icc.mpr
    constructor
    · exact Int.floor_nonneg.mpr <| div_nonneg (Real.log_natCast_nonneg _) hh.le
    · exact Int.floor_mono <| div_le_div_of_nonneg_right (hn x) hh.le
  have hc : (Finset.Icc (0 : ℤ) ⌊H / h⌋ |>.card : ℝ) = (⌊H / h⌋ : ℝ) + 1 := by
    have ht := Int.card_Icc_of_le (a := (0 : ℤ)) (b := ⌊H / h⌋) <| by omega
    simp only [sub_zero] at ht
    exact_mod_cast ht
  exact le_trans (by exact_mod_cast Finset.card_le_card hs) <| le_of_eq_of_le hc <| by linarith [Int.floor_le (H / h)]

theorem product_cell_count (P : Geometry) (x : ℝ) (G : PrimeGroups)
    (hL : 0 ≤ L x) (hT : 0 ≤ T x) (hG : Admissible P x G)
    (k : Fin G.size → ℕ) (m : ℕ) (hk : bigSlots G k m)
    (h : ℝ) (hh : 0 < h) :
    (Finset.univ.image (fun z : Tuple G k => cell h <| product G k z) |>.card : ℝ) ≤
      (m : ℝ) * P.C₀ * T x * L x ^ P.d / h + 1 := by
  apply occupied_cell_count (product G k) h _ hh
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
      P.positive.2.1.le) hT) <| Real.rpow_nonneg hL _
  · exact fun z => log_product_bounds P x G hL hG k m hk z |>.2

open Filter

theorem eventually_power_le_label_scale (A c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, L x ^ A ≤ ε * Real.exp (L x ^ c) := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have ht := tendsto_rpow_atTop hc |>.comp hL
  have ho := isLittleO_rpow_exp_atTop (A / c) |>.comp_tendsto ht
  have hb := ho.bound hε
  filter_upwards [hb, hL.eventually_gt_atTop 0] with x hx hLx
  have he : (L x ^ c) ^ (A / c) = L x ^ A := by
    rw [← Real.rpow_mul hLx.le]
    congr 1
    field_simp
  change ‖(L x ^ c) ^ (A / c)‖ ≤ ε * ‖Real.exp <| L x ^ c‖ at hx
  rw [he] at hx
  simpa only [Real.norm_eq_abs, abs_of_pos <| Real.rpow_pos_of_pos hLx A,
    abs_of_pos <| Real.exp_pos _] using hx

theorem eventually_log_count_bound (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * T x + 1 ≤ L x := by
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop
  have hsmall := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1) |>.comp_tendsto hL
  have hε : 0 < 1 / (2 * (C + 1)) := by positivity
  filter_upwards [hsmall.bound hε, hL.eventually_ge_atTop 2] with x hx hLx
  have ht : 0 ≤ T x := Real.log_nonneg (by linarith : 1 ≤ L x)
  have hLpos : 0 < L x := by linarith
  have hb : T x ≤ 1 / (2 * (C + 1)) * L x := by
    change ‖T x‖ ≤ 1 / (2 * (C + 1)) * ‖L x ^ (1 : ℝ)‖ at hx
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_pos hLpos] using hx
  have hm := le_div_iff₀ (by positivity : 0 < 2 * (C + 1)) |>.mp <| by
    simpa only [one_div_mul_eq_div] using hb
  nlinarith

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by simp [e, Complex.norm_exp]

theorem rational_phase_split (n θ β ζ : ℝ) (u : ℤ) (r : ℕ)
    (hn : 0 < n) (hθ : θ = (u : ℝ) / r + β) :
    mellin n ζ * e (θ * n) = logMultiplier ζ β (Real.log n) * e ((u : ℝ) * n / r) := by
  unfold Blueprint.Analytic.mellin e logMultiplier unitPhase
  rw [Real.exp_log hn, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [hθ]
  push_cast
  ring

theorem tuple_product_coprime (G : PrimeGroups) (k : Fin G.size → ℕ)
    (r : ℕ) (hr : 0 < r)
    (hp : ∀ g, 0 < k g → ∀ p ∈ G.primes g, r < p) (z : Tuple G k) :
    Nat.Coprime (product G k z) r := by
  unfold product
  apply Nat.coprime_prod_left_iff.mpr
  intro g _
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  exact Nat.coprime_of_lt_prime hr.ne' (hp g (by have hj := j.isLt; omega) (z g j).val (z g j).property)
    <| G.prime g (z g j).val (z g j).property

theorem charValue_norm_of_coprime {Q : ℕ} (χ : CharacterIndex Q) (n : ℕ)
    (hn : Nat.Coprime n <| χ.1.val + 1) : ‖charValue χ n‖ = 1 := by
  have hu := ZMod.isUnit_iff_coprime n (χ.1.val + 1) |>.mpr hn
  exact χ.2.unit_norm_eq_one hu.unit

theorem cell_character_reproduction (G : PrimeGroups) (k : Fin G.size → ℕ)
    (Q : ℕ) (h ξ δ : ℝ) (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q)
    (hunit : ∀ z : Tuple G k, Nat.Coprime (product G k z) <| χ.1.val + 1)
    (hgram : ∀ j : ℤ, ξ ≤ cellMass G k h j →
      ∀ ψ ∈ primitiveCharacters Q, ψ ≠ χ →
      ‖expect G k fun z => if cell h (product G k z) = j then
        star (charValue ψ <| product G k z) * charValue χ (product G k z) else 0‖ ≤ δ)
    (X : Tuple G k) (hret : ξ ≤ cellMass G k h (cell h <| product G k X)) :
    ‖cellApply G k Q h ξ (fun z => charValue χ <| product G k z) X -
        charValue χ (product G k X)‖ ≤ (Q : ℝ) ^ 2 * δ / ξ := by
  let w := tupleWeight G k
  let c := fun z : Tuple G k => cell h <| product G k z
  let chars := fun a : ↥(primitiveCharacters Q) => fun z : Tuple G k =>
    charValue a.val <| product G k z
  let b : ↥(primitiveCharacters Q) := ⟨χ, hχ⟩
  have hdiag : (∑ D, if c D = c X then
      (w D : ℂ) * star (chars b D) * chars b D else 0) = (frameCellMass w c <| c X : ℂ) := by
    simp only [frameCellMass, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro D _
    have hs : star (chars b D) * chars b D = 1 := by
      change star (charValue χ <| product G k D) * charValue χ (product G k D) = 1
      simp only [Complex.star_def, Complex.conj_mul', charValue_norm_of_coprime χ (product G k D) <| hunit D]
      norm_num
    split_ifs
    · rw [mul_assoc, hs, mul_one]
    · simp
  have hg (a : ↥(primitiveCharacters Q)) (hab : a ≠ b) :
      ‖∑ D, if c D = c X then (w D : ℂ) * star (chars a D) * chars b D else 0‖ ≤ δ := by
    simpa only [expect, w, c, chars, b, mul_ite, mul_zero, mul_assoc] using
      hgram (c X) hret a.val a.property fun he => hab <| Subtype.ext he
  have ht := frame_reproduction w c chars ξ δ hξ hδ
    (fun a D => primitiveCharacterTask_proof.2 Q a.val <| product G k D) X b hret hdiag hg
  have hk (D : Tuple G k) : frameCellKernel w c chars ξ D X =
      cellKernel G k Q h ξ (product G k D) (product G k X) := by
    unfold frameCellKernel
    change (if c D = c X ∧ ξ ≤ cellMass G k h (c X) then
      (cellMass G k h <| c X : ℂ)⁻¹ *
        ∑ a : ↥(primitiveCharacters Q), star (charValue a.val <| product G k D) *
          charValue a.val (product G k X) else 0) = _
    unfold cellKernel
    change (if cell h (product G k D) = cell h (product G k X) ∧ ξ ≤ cellMass G k h (cell h <| product G k X) then _ else _) = _
    split_ifs
    · congr 1
      exact Finset.sum_coe_sort (primitiveCharacters Q)
        fun a => star (charValue a <| product G k D) * charValue a (product G k X)
    · rfl
  rw [show frameCellApply w c chars ξ (chars b) X =
      cellApply G k Q h ξ (fun z => charValue χ <| product G k z) X by
    simp only [frameCellApply, cellApply, expect, hk, w, chars, b, mul_assoc]] at ht
  apply ht.trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
    simpa only [Fintype.card_coe] using (show (primitiveCharacters Q |>.card : ℝ) ≤ (Q : ℝ) ^ 2 by
      exact_mod_cast primitiveCharacterTask_proof.1 Q)) hδ) hξ.le

end Erdos821.S34Core
