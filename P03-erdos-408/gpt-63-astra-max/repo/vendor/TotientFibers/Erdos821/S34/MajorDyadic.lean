module

public import Erdos821.S34.MajorPointwise

@[expose] public noncomputable section

namespace Erdos821.S34Core

section
open scoped Classical
attribute [local instance] Classical.propDecidable

theorem weighted_event_pairing {α : Type} [Fintype α]
    (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (event : α → Prop) (F : α → ℂ) :
    ‖∑ x, if event x then (w x : ℂ) * F x else 0‖ ≤
      Real.sqrt (∑ x, if event x then w x else 0) * weightedFrameNorm w F := by
  let v := fun x => if event x then w x else 0
  have hv (x : α) : 0 ≤ v x := by dsimp [v]; split_ifs <;> first | exact hw x | exact le_rfl
  have hc := Erdos821.S34.Proofs.norm_weighted_sum_sq v hv F
  have he : (∑ x, v x * ‖F x‖ ^ 2) ≤ ∑ x, w x * ‖F x‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro x _
    dsimp [v]
    split_ifs
    · rfl
    · simpa using mul_nonneg (hw x) <| sq_nonneg ‖F x‖
  have hm : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hv x
  have he0 : 0 ≤ ∑ x, w x * ‖F x‖ ^ 2 := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) <| sq_nonneg _
  have hsq := hc.trans <| mul_le_mul_of_nonneg_left he hm
  have hn : ‖∑ x, (v x : ℂ) * F x‖ ≤ Real.sqrt ((∑ x, v x) * (∑ x, w x * ‖F x‖ ^ 2)) := by
    have hs := Real.sq_sqrt <| mul_nonneg hm he0
    nlinarith [Real.sqrt_nonneg ((∑ x, v x) * (∑ x, w x * ‖F x‖ ^ 2))]
  rw [Real.sqrt_mul hm] at hn
  simpa only [v, apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, weightedFrameNorm] using hn

variable {α β : Type} [Fintype α] [Fintype β] (w : α → ℝ) (v : β → ℝ) (hw : ∀ x, 0 ≤ w x)
  (hv : ∀ y, 0 ≤ v y) (hwprob : ∑ x, w x = 1) (hvprob : ∑ y, v y = 1) (EA : α → Prop)
  (EB : β → Prop) (raw comparison : α → β → ℂ) (E : ℝ) (hE : 0 ≤ E) (hraw : ∀ x y, ‖raw x y‖ ≤ 1)
  (hzero : ∀ x y, EA x ∨ EB y → comparison x y = 0)
  (hpoint : ∀ x y, ¬ EA x → ¬ EB y → ‖raw x y - comparison x y‖ ≤ E) (f : β → ℂ) (g : α → ℂ)
include hw hv hwprob hvprob

theorem independent_event_pairing (R : α → β → ℂ) (hR : ∀ x y, ‖R x y‖ ≤ 1) :
    ‖∑ x, ∑ y, if EA x ∨ EB y then
      (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y else 0‖ ≤
      Real.sqrt ((∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0)) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let W := fun p : α × β => w p.1 * v p.2
  let F := fun p : α × β => star (f p.2) * g p.1 * R p.1 p.2
  have hW (p : α × β) : 0 ≤ W p := mul_nonneg (hw p.1) <| hv p.2
  have hmass : (∑ p : α × β, if EA p.1 ∨ EB p.2 then W p else 0) ≤
      (∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0) := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ x, ∑ y, ((if EA x then w x else 0) * v y + w x * (if EB y then v y else 0)) := by
        apply Finset.sum_le_sum
        intro x _
        apply Finset.sum_le_sum
        intro y _
        dsimp [W]
        by_cases ha : EA x <;> by_cases hb : EB y <;>
          simp [ha, hb, mul_nonneg (hw x) <| hv y]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [hwprob, hvprob]
        ring
  have henergy : (∑ p : α × β, W p * ‖F p‖ ^ 2) ≤
      (∑ x, w x * ‖g x‖ ^ 2) * (∑ y, v y * ‖f y‖ ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    change w x * v y * ‖star (f y) * g x * R x y‖ ^ 2 ≤
      w x * ‖g x‖ ^ 2 * (v y * ‖f y‖ ^ 2)
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow]
    have hs : ‖R x y‖ ^ 2 ≤ 1 := by nlinarith [hR x y, norm_nonneg (R x y)]
    convert (mul_le_mul_of_nonneg_left hs
      <| mul_nonneg (mul_nonneg (hw x) <| hv y) <| mul_nonneg (sq_nonneg ‖f y‖) <| sq_nonneg ‖g x‖) using 1 <;> ring
  have ht := weighted_event_pairing W hW (fun p => EA p.1 ∨ EB p.2) F
  have hmask : (∑ p : α × β, @ite ℝ (EA p.1 ∨ EB p.2)
      (Classical.propDecidable _) (W p) 0) =
      ∑ p : α × β, if EA p.1 ∨ EB p.2 then W p else 0 := by
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : EA p.1 ∨ EB p.2 <;> simp [hp]
  rw [hmask] at ht
  have hnorm : weightedFrameNorm W F ≤ weightedFrameNorm w g * weightedFrameNorm v f := by
    unfold weightedFrameNorm
    exact le_of_le_of_eq (Real.sqrt_le_sqrt henergy)
      <| Real.sqrt_mul (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) <| sq_nonneg _) _
  have hb := ht.trans <| mul_le_mul (Real.sqrt_le_sqrt hmass) hnorm
    (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _
  simp only [Fintype.sum_prod_type, W, F, Complex.ofReal_mul] at hb
  convert hb using 1 <;>
    simp only [mul_assoc]

include hE hraw hzero hpoint in
theorem finite_comparison_of_pointwise :
    ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x *
        (raw x y - comparison x y)‖ ≤
      (Real.sqrt ((∑ x, if EA x then w x else 0) + (∑ y, if EB y then v y else 0)) + E) *
        weightedFrameNorm w g * weightedFrameNorm v f := by
  let R := fun x y => if EA x ∨ EB y then 0 else raw x y - comparison x y
  have hR (x : α) (y : β) : ‖R x y‖ ≤ E := by
    dsimp [R]
    split_ifs with he
    · simpa using hE
    · bound
  have hbad := independent_event_pairing w v hw hv hwprob hvprob EA EB f g raw hraw
  have hgood := independent_pairing_bound w v hw hv hwprob hvprob f g R E hE hR
  change ‖∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y‖ ≤
    E * weightedFrameNorm w g * weightedFrameNorm v f at hgood
  have heq : (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * (raw x y - comparison x y)) =
      (∑ x, ∑ y, if EA x ∨ EB y then
        (w x : ℂ) * (v y : ℂ) * star (f y) * g x * raw x y else 0) +
      (∑ x, ∑ y, (w x : ℂ) * (v y : ℂ) * star (f y) * g x * R x y) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : EA x ∨ EB y
    · simp [R, he, hzero x y he]
    · simp [R, he]
  rw [heq]
  convert (norm_add_le _ _ |>.trans <| add_le_add hbad hgood) using 1; ring

end

section
open scoped Classical
open Blueprint.Analytic

theorem sum_triple_reorder {α β γ M : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid M] (F : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm) Finset.sum_comm

theorem finite_character_kernel_integral {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (w : α → ℝ) (v : β → ℝ) (K : α → ℂ) (H : β → ℂ)
    (coeff : γ → ℂ) (χ : γ → α → ℂ) (ψ : γ → β → ℂ) :
    (∑ D, ∑ E, (w D : ℂ) * (v E : ℂ) * K D * H E *
      (∑ c, coeff c * χ c D * ψ c E)) =
      ∑ c, coeff c * (∑ D, (w D : ℂ) * K D * χ c D) *
        (∑ E, (v E : ℂ) * H E * ψ c E) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_triple_reorder]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  apply Finset.sum_congr rfl
  intro D _
  ring

theorem rational_kernel_reproduction (hfourier : RationalFourierTask)
    (hind : PrimitiveInductionTask) (G : PrimeGroups) (a b : Fin G.size → ℕ)
    (Q r : ℕ) (u : ℤ) (h ξ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : Tuple G a) (Y : Tuple G b)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ <| product G a D) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ <| product G b E) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖expect G a (fun D => expect G b fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
        e ((u : ℝ) * (product G a D * product G b E) / r)) -
      e ((u : ℝ) * (product G a X * product G b Y) / r)‖ ≤
        3 * ε * Real.sqrt (r.totient : ℝ) := by
  obtain ⟨coeff, hcoeff, hexp⟩ := hfourier r u hr
  let A := fun ψ : DirichletCharacter ℂ r =>
    expect G a fun D => cellKernel G a Q h ξ (product G a D) (product G a X) * ψ (product G a D : ZMod r)
  let B := fun ψ : DirichletCharacter ℂ r =>
    expect G b fun E => cellKernel G b Q h ξ (product G b E) (product G b Y) * ψ (product G b E : ZMod r)
  let vA := fun ψ : DirichletCharacter ℂ r => ψ (product G a X : ZMod r)
  let vB := fun ψ : DirichletCharacter ℂ r => ψ (product G b Y : ZMod r)
  have ha (ψ : DirichletCharacter ℂ r) : ‖A ψ - vA ψ‖ ≤ ε := by
    obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
    have he (D : Tuple G a) := hψ _ <| hcopA D
    simpa only [cellApply, A, vA, he] using (hrepA χ hχ)
  have hb (ψ : DirichletCharacter ℂ r) : ‖B ψ - vB ψ‖ ≤ ε := by
    obtain ⟨χ, hχ, hψ⟩ := hind Q r hr hrQ ψ
    have he (E : Tuple G b) := hψ _ <| hcopB E
    simpa only [cellApply, B, vB, he] using (hrepB χ hχ)
  have hphase (D : Tuple G a) (E : Tuple G b) :
      e ((u : ℝ) * (product G a D * product G b E) / r) =
        ∑ ψ, coeff ψ * ψ (product G a D : ZMod r) * ψ (product G b E : ZMod r) := by
    simpa only [Nat.cast_mul, map_mul, mul_assoc] using (hexp (product G a D * product G b E) <| hcopA D |>.mul_left <| hcopB E)
  have hraw := hphase X Y
  have hintegral : expect G a (fun D => expect G b fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
      e ((u : ℝ) * (product G a D * product G b E) / r)) = ∑ ψ, coeff ψ * A ψ * B ψ := by
    simp only [hphase, expect, Finset.mul_sum]
    have ht := finite_character_kernel_integral (tupleWeight G a) (tupleWeight G b)
      (fun D => cellKernel G a Q h ξ (product G a D) <| product G a X)
      (fun E => cellKernel G b Q h ξ (product G b E) <| product G b Y)
      coeff (fun ψ D => ψ (product G a D : ZMod r)) fun ψ E => ψ (product G b E : ZMod r)
    simpa only [A, B, expect, Finset.mul_sum, mul_assoc] using ht
  rw [hintegral, hraw]
  exact finite_character_reproduction_error coeff vA vB A B ε hε hε1
    (fun ψ => ψ.norm_le_one _) (fun ψ => ψ.norm_le_one _) ha hb |>.trans
      <| mul_le_mul_of_nonneg_left hcoeff <| by positivity

section
variable (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q : ℕ)

section
variable (h ξ U V S β ζ : ℝ) (u : ℤ) (r : ℕ) (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
  (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S) (hβ : |β| * (U * V) ≤ 2 * S)
include hh hh2 hU hV hS hβ

theorem dyadic_log_multiplier_error (X D : Tuple G a) (Y E : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hK : cellKernel G a Q h ξ (product G a D) (product G a X) ≠ 0)
    (hH : cellKernel G b Q h ξ (product G b E) (product G b Y) ≠ 0) :
    ‖logMultiplier ζ β (Real.log <| product G a D * product G b E) -
        logMultiplier ζ β (Real.log <| product G a X * product G b Y)‖ ≤
      2 * h * (|ζ| + 64 * Real.pi * S) := by
  have hD := kernel_dyadic_localization G a Q h ξ U hh hh2 _ _
    (tuple_product_pos G a D) (tuple_product_pos G a X) hX.1 hX.2 hK
  have hE := kernel_dyadic_localization G b Q h ξ V hh hh2 _ _
    (tuple_product_pos G b E) (tuple_product_pos G b Y) hY.1 hY.2 hH
  have ppos (k : Fin G.size → ℕ) (z : Tuple G k) : (0 : ℝ) < product G k z := by
    exact_mod_cast tuple_product_pos G k z
  have hprodD : (product G a D : ℝ) * product G b E ≤ 16 * (U * V) := by
    have ht := mul_le_mul hD.2 hE.2 (ppos b E).le (by positivity : 0 ≤ 4 * U)
    nlinarith
  have hprodX : (product G a X : ℝ) * product G b Y ≤ 16 * (U * V) := by
    have ht := mul_le_mul hX.2 hY.2 (ppos b Y).le (by positivity : 0 ≤ 2 * U)
    nlinarith
  have htop : 0 < 16 * (U * V) := by positivity
  have hlogD :=
    Real.log_le_log (mul_pos (ppos a D) <| ppos b E) hprodD
  have hlogX :=
    Real.log_le_log (mul_pos (ppos a X) <| ppos b Y) hprodX
  have hlogdist : |Real.log (product G a D * product G b E) -
      Real.log (product G a X * product G b Y)| ≤ 2 * h := by
    rw [Real.log_mul (ppos a D).ne' (ppos b E).ne', Real.log_mul (ppos a X).ne' (ppos b Y).ne']
    have hlA := kernel_log_localization G a Q h ξ hh _ _ hK |>.le
    have hlB := kernel_log_localization G b Q h ξ hh _ _ hH |>.le
    calc
      _ = |Real.log (product G a D) - Real.log (product G a X) +
        (Real.log (product G b E) - Real.log (product G b Y))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have hcoeff : |ζ| + 2 * Real.pi * |β| * Real.exp (Real.log <| 16 * (U * V)) ≤
      |ζ| + 64 * Real.pi * S := by
    rw [Real.exp_log htop]
    have ht := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 32 * Real.pi)
    nlinarith
  have ht := logMultiplier_difference ζ β _ _ (Real.log <| 16 * (U * V)) hlogX hlogD
  have he := mul_le_mul hcoeff hlogdist (abs_nonneg _) (by positivity : 0 ≤ |ζ| + 64 * Real.pi * S)
  linarith

include hξ in
theorem dyadic_multiplier_freeze (X : Tuple G a) (Y : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V) :
    ‖expect G a fun D => expect G b fun E =>
      cellKernel G a Q h ξ (product G a D) (product G a X) *
      cellKernel G b Q h ξ (product G b E) (product G b Y) *
      (logMultiplier ζ β (Real.log <| product G a D * product G b E) -
        logMultiplier ζ β (Real.log <| product G a X * product G b Y)) *
      e ((u : ℝ) * (product G a D * product G b E) / r)‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
  have hwa := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have ht := kernel_multiplier_freeze (tupleWeight G a) (tupleWeight G b) hwa (Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b)
    (fun D => cellKernel G a Q h ξ (product G a D) <| product G a X)
    (fun E => cellKernel G b Q h ξ (product G b E) <| product G b Y)
    (fun D E => logMultiplier ζ β <| Real.log <| product G a D * product G b E)
    (fun D E => e <| (u : ℝ) * (product G a D * product G b E) / r)
    (logMultiplier ζ β <| Real.log <| product G a X * product G b Y)
    (2 * h * (|ζ| + 64 * Real.pi * S)) ((Q : ℝ) ^ 2) ((Q : ℝ) ^ 2)
    (by positivity) (sq_nonneg _)
    (kernel_l1_bound G a Q h ξ hξ _) (kernel_l1_bound G b Q h ξ hξ _)
    (fun D E => norm_e _ |>.le)
    fun D E hK hH => dyadic_log_multiplier_error G a b Q h ξ U V S β ζ hh hh2 hU hV hS hβ X D Y E hX hY hK hH
  convert ht using 1
  · simp only [expect, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D _
    apply Finset.sum_congr rfl
    intro E _
    ring
  · ring

end

def comparisonScalar (h ξ θ ζ : ℝ) (X : Tuple G a) (Y : Tuple G b) : ℂ :=
  expect G a fun D => expect G b fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * tuplePhase G a b θ ζ D E

end

theorem major_retained_comparison (hfourier : RationalFourierTask) (hind : PrimitiveInductionTask)
    (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ ε : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 0 < U) (hV : 0 < V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (X : Tuple G a) (Y : Tuple G b)
    (hX : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hY : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V)
    (hcopA : ∀ D : Tuple G a, Nat.Coprime (product G a D) r)
    (hcopB : ∀ E : Tuple G b, Nat.Coprime (product G b E) r)
    (hrepA : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G a Q h ξ (fun D => charValue χ <| product G a D) X - charValue χ (product G a X)‖ ≤ ε)
    (hrepB : ∀ χ ∈ primitiveCharacters Q,
      ‖cellApply G b Q h ξ (fun E => charValue χ <| product G b E) Y - charValue χ (product G b Y)‖ ≤ ε) :
    ‖tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt (r.totient : ℝ) := by
  let rational := fun D : Tuple G a => fun E : Tuple G b =>
    e <| (u : ℝ) * (product G a D * product G b E) / r
  let M := fun D : Tuple G a => fun E : Tuple G b =>
    logMultiplier ζ β <| Real.log <| product G a D * product G b E
  let I := expect G a fun D => expect G b fun E =>
    cellKernel G a Q h ξ (product G a D) (product G a X) *
    cellKernel G b Q h ξ (product G b E) (product G b Y) * rational D E
  have hsplit (D : Tuple G a) (E : Tuple G b) : tuplePhase G a b θ ζ D E = M D E * rational D E := by
    simpa only [tuplePhase, M, rational, mul_assoc] using
      rational_phase_split ((product G a D : ℝ) * product G b E) θ β ζ u r (mul_pos (by exact_mod_cast tuple_product_pos G a D) <| by exact_mod_cast tuple_product_pos G b E) hθ
  have hfreeze_eq : comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I =
      expect G a (fun D => expect G b fun E =>
        cellKernel G a Q h ξ (product G a D) (product G a X) *
        cellKernel G b Q h ξ (product G b E) (product G b Y) *
        (M D E - M X Y) * rational D E) := by
    simp only [comparisonScalar, I, expect, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro D _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro E _
    rw [hsplit]
    ring
  have hfreeze : ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ ≤
      (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) := by
    rw [hfreeze_eq]
    exact dyadic_multiplier_freeze G a b Q h ξ U V S β ζ u r hh hh2 hξ hU hV hS hβ X Y hX hY
  have hrepro :=
    rational_kernel_reproduction hfourier hind G a b Q r u h ξ ε hr hrQ hε hε1 X Y hcopA hcopB hrepA hrepB
  have heq : tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y =
      M X Y * (rational X Y - I) - (comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I) := by
    rw [hsplit]
    ring
  rw [heq]
  have hnM : ‖M X Y‖ = 1 := norm_logMultiplier _ _ _
  calc
    _ ≤ _ := norm_sub_le _ _
    _ = ‖I - rational X Y‖ + ‖comparisonScalar G a b Q h ξ θ ζ X Y - M X Y * I‖ := by
      rw [norm_mul, hnM, one_mul, norm_sub_rev]
  linarith [hrepro, hfreeze]

end
open scoped Classical
open Blueprint.Analytic
attribute [local instance] Classical.propDecidable

section
variable (G : PrimeGroups)

section
variable (k : Fin G.size → ℕ)

def occupiedProductCells (h : ℝ) : ℕ :=
  Finset.univ.image (fun z : Tuple G k => cell h <| product G k z) |>.card

theorem discarded_tuple_mass_bound (h ξ : ℝ) (hξ : 0 ≤ ξ) :
    (∑ z, if cellMass G k h (cell h <| product G k z) < ξ then tupleWeight G k z else 0) ≤
      (occupiedProductCells G k h : ℝ) * ξ := by
  apply discarded_cell_mass <;> assumption

end

variable (a b : Fin G.size → ℕ) (Q : ℕ) (h ξ θ ζ : ℝ)

theorem comparisonScalar_zero_discarded (X : Tuple G a) (Y : Tuple G b)
    (hdisc : cellMass G a h (cell h <| product G a X) < ξ ∨
      cellMass G b h (cell h <| product G b Y) < ξ) :
    comparisonScalar G a b Q h ξ θ ζ X Y = 0 := by
  rcases hdisc with ha | hb
  · simp [comparisonScalar, cellKernel, expect, not_le_of_gt ha]
  · simp [comparisonScalar, cellKernel, expect, not_le_of_gt hb]

theorem comparison_error_scalar_pairing (f : Tuple G b → ℂ) (g : Tuple G a → ℂ) :
    comparisonError G a b Q h ξ θ ζ f g =
      ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X *
        (tuplePhase G a b θ ζ X Y - comparisonScalar G a b Q h ξ θ ζ X Y) := by
  simp only [comparisonError, comparisonScalar, tuplePhase, expect, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  apply Finset.sum_congr rfl
  intro Y _
  ring

end

theorem dyadic_major_comparison (hfourier : RationalFourierTask) (hind : PrimitiveInductionTask)
    (G : PrimeGroups) (a b : Fin G.size → ℕ) (Q r : ℕ) (u : ℤ)
    (h ξ U V S θ β ζ δ : ℝ) (hr : 1 ≤ r) (hrQ : r ≤ Q)
    (hh : 0 < h) (hh2 : h ≤ Real.log 2) (hξ : 0 < ξ)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hS : 0 ≤ S)
    (hθ : θ = (u : ℝ) / r + β) (hβ : |β| * (U * V) ≤ 2 * S)
    (hδ : 0 ≤ δ) (hε1 : (Q : ℝ) ^ 2 * δ / ξ ≤ 1)
    (hMass : ∀ g, 0 < mass G g)
    (hPrimeA : ∀ g, 0 < a g → ∀ p ∈ G.primes g, Q < p)
    (hPrimeB : ∀ g, 0 < b g → ∀ p ∈ G.primes g, Q < p)
    (hGramA : ∀ j χ ψ, χ ∈ primitiveCharacters Q → ψ ∈ primitiveCharacters Q → χ ≠ ψ →
      ‖expect G a fun z => if cell h (product G a z) = j then
        star (charValue χ <| product G a z) * charValue ψ (product G a z) else 0‖ ≤ δ)
    (hGramB : ∀ j χ ψ, χ ∈ primitiveCharacters Q → ψ ∈ primitiveCharacters Q → χ ≠ ψ →
      ‖expect G b fun z => if cell h (product G b z) = j then
        star (charValue χ <| product G b z) * charValue ψ (product G b z) else 0‖ ≤ δ)
    (f : Tuple G b → ℂ) (g : Tuple G a → ℂ)
    (hg : ∀ X, g X ≠ 0 → U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U)
    (hf : ∀ Y, f Y ≠ 0 → V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V) :
    ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
      (Real.sqrt (((occupiedProductCells G a h : ℝ) + occupiedProductCells G b h) * ξ) +
        (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) +
        3 * ((Q : ℝ) ^ 2 * δ / ξ) * Real.sqrt (Q : ℝ)) * tupleNorm G b f * tupleNorm G a g := by
  let EA := fun X : Tuple G a => cellMass G a h (cell h <| product G a X) < ξ
  let EB := fun Y : Tuple G b => cellMass G b h (cell h <| product G b Y) < ξ
  let valid := fun X : Tuple G a => fun Y : Tuple G b =>
    (U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U) ∧
    V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V
  let raw := fun X Y => if valid X Y then tuplePhase G a b θ ζ X Y else 0
  let comp := fun X Y => if valid X Y then comparisonScalar G a b Q h ξ θ ζ X Y else 0
  let ε := (Q : ℝ) ^ 2 * δ / ξ
  let E := (Q : ℝ) ^ 4 * (2 * h * (|ζ| + 64 * Real.pi * S)) + 3 * ε * Real.sqrt (Q : ℝ)
  have hε : 0 ≤ ε := div_nonneg (mul_nonneg (sq_nonneg _) hδ) hξ.le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have cop (k : Fin G.size → ℕ) (hp : ∀ g, 0 < k g → ∀ p ∈ G.primes g, Q < p)
      (s : ℕ) (hs : 1 ≤ s) (hsQ : s ≤ Q) (z : Tuple G k) : Nat.Coprime (product G k z) s := by
    apply tuple_product_coprime G k s (by omega) _ z
    intro g hg p hpg
    exact lt_of_le_of_lt hsQ <| hp g hg p hpg
  have repA (X : Tuple G a) (hX : ¬ EA X) (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q) :
      ‖cellApply G a Q h ξ (fun D => charValue χ <| product G a D) X - charValue χ (product G a X)‖ ≤ ε := by
    apply cell_character_reproduction G a Q h ξ δ hξ hδ χ hχ
    · intro D
      have hl := χ.1.isLt
      exact cop a hPrimeA (χ.1.val + 1) (by omega) (by omega) D
    · intro j _ ψ hψ hne
      exact hGramA j ψ χ hψ hχ hne
    · exact le_of_not_gt hX
  have repB (Y : Tuple G b) (hY : ¬ EB Y) (χ : CharacterIndex Q) (hχ : χ ∈ primitiveCharacters Q) :
      ‖cellApply G b Q h ξ (fun D => charValue χ <| product G b D) Y - charValue χ (product G b Y)‖ ≤ ε := by
    apply cell_character_reproduction G b Q h ξ δ hξ hδ χ hχ
    · intro D
      have hl := χ.1.isLt
      exact cop b hPrimeB (χ.1.val + 1) (by omega) (by omega) D
    · intro j _ ψ hψ hne
      exact hGramB j ψ χ hψ hχ hne
    · exact le_of_not_gt hY
  have hraw (X : Tuple G a) (Y : Tuple G b) : ‖raw X Y‖ ≤ 1 := by
    dsimp [raw]
    split_ifs
    · simp only [tuplePhase, norm_mul, Erdos821.P5Core.norm_mellin, norm_e, one_mul, le_refl]
    · simp
  have hzero (X : Tuple G a) (Y : Tuple G b) (hd : EA X ∨ EB Y) : comp X Y = 0 := by
    dsimp [comp]
    split_ifs
    · exact comparisonScalar_zero_discarded G a b Q h ξ θ ζ X Y hd
    · rfl
  have hpoint (X : Tuple G a) (Y : Tuple G b) (hX : ¬ EA X) (hY : ¬ EB Y) : ‖raw X Y - comp X Y‖ ≤ E := by
    by_cases hv : valid X Y
    · simp only [raw, comp, ite_eq_left hv]
      have ht := major_retained_comparison hfourier hind G a b Q r u h ξ U V S θ β ζ ε hr hrQ
        hh hh2 hξ (by linarith) (by linarith) hS hθ hβ hε hε1 X Y hv.1 hv.2
        (cop a hPrimeA r hr hrQ) (cop b hPrimeB r hr hrQ) (repA X hX) <| repB Y hY
      apply ht.trans
      have htot : (r.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le r |>.trans hrQ
      exact add_le_add (le_refl _) <| mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htot) <| by positivity
    · simp only [raw, comp, ite_eq_right hv, sub_self, norm_zero]
      exact hE
  have hprobA : (∑ X, tupleWeight G a X) = 1 := tuple_law_sum (coreGroups G) a hMass
  have hprobB : (∑ Y, tupleWeight G b Y) = 1 := tuple_law_sum (coreGroups G) b hMass
  have hwA := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) a
  have hwB := Erdos821.S34.Proofs.tupleWeight_nonneg (coreGroups G) b
  have ht := finite_comparison_of_pointwise (tupleWeight G a) (tupleWeight G b) hwA hwB hprobA hprobB
    EA EB raw comp E hE hraw hzero hpoint f g
  have heq : comparisonError G a b Q h ξ θ ζ f g =
      ∑ X, ∑ Y, (tupleWeight G a X : ℂ) * (tupleWeight G b Y : ℂ) * star (f Y) * g X * (raw X Y - comp X Y) := by
    rw [comparison_error_scalar_pairing]
    apply Finset.sum_congr rfl
    intro X _
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hx : U ≤ (product G a X : ℝ) ∧ (product G a X : ℝ) ≤ 2 * U
    · by_cases hy : V ≤ (product G b Y : ℝ) ∧ (product G b Y : ℝ) ≤ 2 * V
      · simp [raw, comp, valid, hx, hy]
      · have hz : f Y = 0 := by by_contra hn; exact hy <| hf Y hn
        simp [hz]
    · have hz : g X = 0 := by by_contra hn; exact hx <| hg X hn
      simp [hz]
  rw [← heq] at ht
  change ‖comparisonError G a b Q h ξ θ ζ f g‖ ≤
    (Real.sqrt ((∑ X, if EA X then tupleWeight G a X else 0) + (∑ Y, if EB Y then tupleWeight G b Y else 0)) + E) *
      tupleNorm G a g * tupleNorm G b f at ht
  have hmass := add_le_add (discarded_tuple_mass_bound G a h ξ hξ.le) <| discarded_tuple_mass_bound G b h ξ hξ.le
  have hmass' : (∑ X, if EA X then tupleWeight G a X else 0) + (∑ Y, if EB Y then tupleWeight G b Y else 0) ≤
      ((occupiedProductCells G a h : ℝ) + occupiedProductCells G b h) * ξ := by
    convert hmass using 1; ring
  have hn := ht.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add (Real.sqrt_le_sqrt hmass') <| le_refl E) <| tuple_norm_nonneg G a g)
    <| tuple_norm_nonneg G b f
  convert hn using 1; dsimp [E, ε]; ring

end Erdos821.S34Core
