module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Erdos408.OneSided.Decomposition.LiftSum

/-!
# Collision probabilities of independent draws

Independent draws `z_e ∈ S_e` with laws `w_e` (nonnegative, of total mass one), so that a
tuple `z` has probability `∏_e w_e(z_e)`. If every atom has mass at most `ε`, then a
prescribed value at one coordinate, and a coincidence of two coordinates, each have
probability at most `ε`. These bound the shared labels and the pad collisions of PD §4.9.
-/

@[expose] public section

namespace Erdos408.OneSided

section
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section
variable {f : ι → ℝ} (h0 : ∀ e, 0 ≤ f e) (h1 : ∀ e, f e ≤ 1)
include h0 h1

/-- A product of factors in `[0, 1]` is at most any one of them. -/
theorem prod_le_of_mem_of_le_one (c : ι) :
    ∏ e, f e ≤ f c := by
  rw [← mul_prod_erase univ f <| mem_univ c]
  exact mul_le_of_le_one_right (h0 c) <| prod_le_one₀ (fun e _ => h0 e) fun e _ => h1 e

/-- A product of factors in `[0, 1]` is at most the product of any two of them. -/
theorem prod_le_mul_of_le_one {c c' : ι}
    (hcc : c ≠ c') : ∏ e, f e ≤ f c * f c' := by
  rw [← mul_prod_erase univ f <| mem_univ c,
    ← mul_prod_erase _ f <| mem_erase.2 ⟨hcc.symm, mem_univ c'⟩, ← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (h0 c) <| h0 c')
    <| prod_le_one₀ (fun e _ => h0 e) fun e _ => h1 e

end
variable {S : ι → Finset ℕ} {w : ι → ℕ → ℝ}

/-- The draws have total mass one. -/
theorem sum_piFinset_prod_eq_one (hw : ∀ e, ∑ y ∈ S e, w e y = 1) :
    ∑ z ∈ Fintype.piFinset S, ∏ e, w e (z e) = 1 := by
  rw [← prod_univ_sum, prod_eq_one fun e _ => hw e]

/-- The law of the draws restricted coordinatewise: the factor at `e` is the mass of the
values satisfying `T e`. -/
theorem sum_piFinset_prod_ite (T : ι → ℕ → Prop) [∀ e, DecidablePred <| T e] :
    ∑ z ∈ Fintype.piFinset S, ∏ e, (if T e <| z e then w e <| z e else 0) =
      ∏ e, ∑ y ∈ S e, if T e y then w e y else 0 :=
  (prod_univ_sum S fun e y => if T e y then w e y else 0).symm

variable (hw0 : ∀ e, ∀ y ∈ S e, 0 ≤ w e y) (hw : ∀ e, ∑ y ∈ S e, w e y = 1)
include hw0 hw

omit [Fintype ι] [DecidableEq ι] in
/-- A coordinatewise restricted mass lies in `[0, 1]`. -/
theorem sum_ite_mem_Icc (T : ι → ℕ → Prop) [∀ e, DecidablePred <| T e] (e : ι) :
    0 ≤ ∑ y ∈ S e, (if T e y then w e y else 0) ∧
      ∑ y ∈ S e, (if T e y then w e y else 0) ≤ 1 := by
  refine ⟨sum_nonneg fun y hy => ?_, (hw e).symm ▸ sum_le_sum fun y hy => ?_⟩
  · grind
  · grind

variable {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ e, ∀ y ∈ S e, w e y ≤ ε)
include hε

include hε0 in
/-- A prescribed value at one coordinate has probability at most `ε`. -/
theorem sum_piFinset_ite_eq_le (c : ι) (v : ℕ) :
    ∑ z ∈ Fintype.piFinset S, (if z c = v then ∏ e, w e (z e) else 0) ≤ ε := by
  -- the indicator is the product of the coordinatewise indicators
  have hterm : ∀ z : ι → ℕ, (if z c = v then ∏ e, w e (z e) else 0) =
      ∏ e, (if (e = c → z e = v) then w e <| z e else 0) := by
    intro z
    by_cases hz : z c = v
    · simp_all
    · rw [ite_eq_right hz]
      exact prod_eq_zero (mem_univ c) (ite_eq_right fun h => hz <| h rfl) |>.symm
  simp_rw [hterm]
  refine sum_piFinset_prod_ite (S := S) (w := w) (fun e y => e = c → y = v) |>.trans_le ?_
  have hI := sum_ite_mem_Icc hw0 hw fun e y => e = c → y = v
  refine prod_le_of_mem_of_le_one (fun e => hI e |>.1) (fun e => hI e |>.2) c |>.trans ?_
  simp only [forall_const]
  rw [sum_ite_eq']
  split_ifs with hv
  · exact hε c v hv
  · exact hε0

/-- A coincidence of two coordinates has probability at most `ε`. -/
theorem sum_piFinset_ite_eq_eq_le {c c' : ι} (hcc : c ≠ c') :
    ∑ z ∈ Fintype.piFinset S, (if z c = z c' then ∏ e, w e (z e) else 0) ≤ ε := by
  -- split by the common value `v`
  have hsplit : ∀ z ∈ Fintype.piFinset S, (if z c = z c' then ∏ e, w e (z e) else 0) =
      ∑ v ∈ S c, ∏ e, (if (e = c ∨ e = c' → z e = v) then w e <| z e else 0) := by
    intro z hz
    have hterm : ∀ v, ∏ e, (if (e = c ∨ e = c' → z e = v) then w e <| z e else 0) =
        if v = z c then (if z c = z c' then ∏ e, w e (z e) else 0) else 0 := by
      intro v
      by_cases hv : v = z c
      · subst hv
        by_cases hzz : z c = z c'
        · grind
        · rw [ite_eq_left rfl, ite_eq_right hzz]
          exact prod_eq_zero (mem_univ c')
            <| ite_eq_right fun h => hzz (h <| Or.inr rfl).symm
      · rw [ite_eq_right hv]
        exact prod_eq_zero (mem_univ c) <| ite_eq_right fun h => hv (h <| Or.inl rfl).symm
    simp_rw [hterm]
    rw [sum_ite_eq' (S c) <| z c, ite_eq_left <| Fintype.mem_piFinset.1 hz c]
  rw [sum_congr rfl hsplit, sum_comm]
  -- each common value `v` has probability `w_c(v) w_{c'}(v) ≤ ε w_c(v)`
  calc _
      ≤ ∑ v ∈ S c, w c v * ε := by
        refine sum_le_sum fun v hv => ?_
        refine sum_piFinset_prod_ite (S := S) (w := w)
          (fun e y => e = c ∨ e = c' → y = v) |>.trans_le ?_
        have hI := sum_ite_mem_Icc hw0 hw fun e y => e = c ∨ e = c' → y = v
        refine prod_le_mul_of_le_one (fun e => hI e |>.1) (fun e => hI e |>.2) hcc |>.trans ?_
        simp only [true_or, or_true, forall_const]
        rw [sum_ite_eq' <| S c, ite_eq_left hv]
        refine mul_le_mul_of_nonneg_left ?_ <| hw0 c v hv
        rw [sum_ite_eq']
        split_ifs with hv'
        · exact hε c' v hv'
        grind
    _ = ε := by rw [← sum_mul, hw c, one_mul]

end

/-!
# Shared labels and pad collisions

Label tuples and pads drawn independently with the harmonic laws `μ_i(p) = 1/(p V_i)`.

* Two label tuples share a prime with probability at most `K² ε`, where `ε` bounds every
  atom `μ_i(p)` (PD Lemma 1.2 and `mem:unshared-collisions`).
* The pads fail to be distinct and disjoint from the labels with probability at most
  `((KJ)² + 2KJ) ε` (PD §4.9).
-/

section
open Finset
variable {K : ℕ}

/-- The probability `∏_i μ_i(p_i)` of a label tuple. -/
noncomputable def labelWeight (x : ℝ) (d : Data K) (p : Fin K → ℕ) : ℝ :=
  ∏ i, 1 / ((p i : ℝ) * harmonicMass (band x <| d.a i))

section
variable {S : Finset ℕ} (hS : 0 < harmonicMass S)
include hS

/-- Each harmonic law has total mass one. -/
theorem sum_one_div_mul_harmonicMass :
    ∑ y ∈ S, 1 / ((y : ℝ) * harmonicMass S) = 1 := by
  calc _ = ∑ y ∈ S, 1 / (y : ℝ) * (harmonicMass S)⁻¹ :=
        sum_congr rfl fun y _ => by ring
    _ = harmonicMass S * (harmonicMass S)⁻¹ := by rw [← sum_mul]; rfl
    _ = 1 := mul_inv_cancel₀ hS.ne'

/-- The atoms of a harmonic law are nonnegative. -/
theorem one_div_mul_harmonicMass_nonneg (y : ℕ) :
    0 ≤ 1 / ((y : ℝ) * harmonicMass S) := by
  positivity

end

section
variable {x : ℝ} {d : Data K} (hV : ∀ i, 0 < harmonicMass (band x <| d.a i))
include hV

/-- The label tuples have total mass one. -/
theorem sum_labelWeight :
    ∑ p ∈ d.labels x, labelWeight x d p = 1 := by
  unfold labelWeight Data.labels
  exact sum_piFinset_prod_eq_one fun i => sum_one_div_mul_harmonicMass <| hV i

/-- The pads have total mass one. -/
theorem sum_padWeight (J : ℕ) : ∑ z ∈ padSet x d J, padWeight x d z = 1 := by
  exact sum_piFinset_prod_eq_one (S := fun c : Fin K × Fin J => band x <| d.a c.1)
    (w := fun c y => 1 / ((y : ℝ) * harmonicMass (band x <| d.a c.1)))
    fun c => sum_one_div_mul_harmonicMass <| hV c.1

end

open scoped Classical in
/-- **Shared labels.** Two independent label tuples share a prime with probability at most
`K² ε`. -/
theorem sum_labelWeight_shared_le {x : ℝ} {d : Data K}
    (hV : ∀ i, 0 < harmonicMass (band x <| d.a i)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x <| d.a i, 1 / ((y : ℝ) * harmonicMass (band x <| d.a i)) ≤ ε) :
    ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
        (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p') ≤ K ^ 2 * ε := by
  have hw0 : ∀ p, 0 ≤ labelWeight x d p := fun p =>
    prod_nonneg fun i _ => one_div_mul_harmonicMass_nonneg (hV i) _
  -- a shared prime is some coincidence `p_i = p'_{i'}`
  have hind : ∀ p p' : Fin K → ℕ,
      (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p') ≤
        ∑ i, ∑ i', labelWeight x d p *
          (if p' i' = p i then labelWeight x d p' else 0) := by
    intro p p'
    split_ifs with hU
    · exact sum_nonneg fun i _ => sum_nonneg fun i' _ =>
        mul_nonneg (hw0 p) <| by split_ifs <;> simp [hw0]
    · unfold Unshared at hU
      push Not at hU
      obtain ⟨i, i', hii⟩ := hU
      refine le_trans ?_ <| single_le_sum (fun i _ => sum_nonneg fun i' _ =>
        mul_nonneg (hw0 p) <| by split_ifs <;> simp [hw0]) <| mem_univ i
      refine le_trans ?_ <| single_le_sum (f := fun i' => labelWeight x d p *
        (if p' i' = p i then labelWeight x d p' else 0)) (fun i' _ =>
          mul_nonneg (hw0 p) <| by split_ifs <;> simp [hw0]) <| mem_univ i'
      rw [ite_eq_left hii.symm]
  calc _ ≤ ∑ p ∈ d.labels x, labelWeight x d p * ∑ i, ∑ i',
          ∑ p' ∈ d.labels x, (if p' i' = p i then labelWeight x d p' else 0) :=
      le_of_le_of_eq (sum_le_sum fun p _ => sum_le_sum fun p' _ => hind p p') <| by
        refine sum_congr rfl fun p _ => ?_
        simp only [mul_sum]
        exact sum_sum_sum_comm _ _ _ _ |>.symm
    _ ≤ ∑ p ∈ d.labels x, labelWeight x d p * ∑ _i : Fin K, ∑ _i' : Fin K, ε := by
        refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
          sum_le_sum fun i' _ => ?_) <| hw0 p
        exact sum_piFinset_ite_eq_le (fun i y _ => one_div_mul_harmonicMass_nonneg (hV i) y)
          (fun i => sum_one_div_mul_harmonicMass <| hV i) hε0 hε i' <| p i
    _ = _ := by
        rw [← sum_mul, sum_labelWeight hV, one_mul]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

open scoped Classical in
/-- **Pad collisions.** The pads fail to be distinct and disjoint from the labels with
probability at most `((KJ)² + 2KJ) ε`. -/
theorem sum_padWeight_bad_le {x : ℝ} {d : Data K}
    (hV : ∀ i, 0 < harmonicMass (band x <| d.a i)) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x <| d.a i, 1 / ((y : ℝ) * harmonicMass (band x <| d.a i)) ≤ ε)
    (J : ℕ) (p p' : Fin K → ℕ) :
    ∑ z ∈ padSet x d J, (if GoodPads p p' z then 0 else padWeight x d z) ≤
      ((K * J : ℕ) ^ 2 + 2 * (K * J : ℕ)) * ε := by
  set μ := padWeight x d (J := J)
  have hw0 : ∀ z, 0 ≤ μ z := fun z =>
    prod_nonneg fun c _ => one_div_mul_harmonicMass_nonneg (hV c.1) _
  have hite : ∀ (P : Prop) [Decidable P] (z : Fin K × Fin J → ℕ), 0 ≤ if P then μ z else 0 :=
    fun P _ z => by split_ifs <;> simp [hw0]
  -- a failure is a coincidence of two pads, or of a pad with a label
  have hind : ∀ z, (if GoodPads p p' z then 0 else μ z) ≤
      ∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) +
        ∑ c, (if z c = p c.1 then μ z else 0) + ∑ c, (if z c = p' c.1 then μ z else 0) := by
    intro z
    have h₁ : 0 ≤ ∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) :=
      sum_nonneg fun c _ => sum_nonneg fun c' _ => by split_ifs <;> simp [hw0]
    have h₂ : 0 ≤ ∑ c, (if z c = p c.1 then μ z else 0) := sum_nonneg fun c _ => hite _ z
    have h₃ : 0 ≤ ∑ c, (if z c = p' c.1 then μ z else 0) := sum_nonneg fun c _ => hite _ z
    split_ifs with hG
    · linarith
    · unfold GoodPads at hG
      rw [not_and_or] at hG
      rcases hG with hinj | hlab
      · obtain ⟨c, c', hzz, hcc⟩ : ∃ c c', z c = z c' ∧ c ≠ c' := by
          by_contra hno
          push Not at hno
          apply hinj <;> assumption
        have : μ z ≤ ∑ c, ∑ c', (if c ≠ c' then (if z c = z c' then μ z else 0) else 0) := by
          refine le_trans ?_ <| single_le_sum (fun c _ => sum_nonneg fun c' _ => by
            split_ifs <;> simp [hw0]) <| mem_univ c
          refine le_trans ?_ <| single_le_sum (f := fun c' => if c ≠ c' then
            (if z c = z c' then μ z else 0) else 0) (fun c' _ => by
              split_ifs <;> simp [hw0]) <| mem_univ c'
          rw [ite_eq_left hcc, ite_eq_left hzz]
        linarith
      · push Not at hlab
        obtain ⟨c, hc⟩ := hlab
        by_cases hcp : z c = p c.1
        · have : μ z ≤ ∑ c, (if z c = p c.1 then μ z else 0) := by
            refine le_trans ?_ <| single_le_sum (f := fun c => if z c = p c.1 then μ z else 0)
              (fun c _ => hite _ z) <| mem_univ c
            rw [ite_eq_left hcp]
          linarith
        · have : μ z ≤ ∑ c, (if z c = p' c.1 then μ z else 0) := by
            refine le_trans ?_ <| single_le_sum (f := fun c => if z c = p' c.1 then μ z else 0)
              (fun c _ => hite _ z) <| mem_univ c
            rw [ite_eq_left <| hc hcp]
          linarith
  have hw0' : ∀ (c : Fin K × Fin J), ∀ y ∈ band x <| d.a c.1,
      0 ≤ 1 / ((y : ℝ) * harmonicMass (band x <| d.a c.1)) :=
    fun c y _ => one_div_mul_harmonicMass_nonneg (hV c.1) y
  have hw1 : ∀ c : Fin K × Fin J, ∑ y ∈ band x <| d.a c.1,
      1 / ((y : ℝ) * harmonicMass (band x <| d.a c.1)) = 1 :=
    fun c => sum_one_div_mul_harmonicMass <| hV c.1
  have hεc : ∀ (c : Fin K × Fin J), ∀ y ∈ band x <| d.a c.1,
      1 / ((y : ℝ) * harmonicMass (band x <| d.a c.1)) ≤ ε := fun c => hε c.1
  calc _ ≤ ∑ c, ∑ c', (if c ≠ c' then ∑ z ∈ padSet x d J, (if z c = z c' then μ z else 0)
            else 0) +
          ∑ c, ∑ z ∈ padSet x d J, (if z c = p c.1 then μ z else 0) +
          ∑ c, ∑ z ∈ padSet x d J, (if z c = p' c.1 then μ z else 0) :=
      le_of_le_of_eq (sum_le_sum fun z _ => hind z) <| by
        rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_comm (s := padSet x d J),
          sum_comm (s := padSet x d J)]
        congr 2
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun c' _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ _c : Fin K × Fin J, ∑ _c' : Fin K × Fin J, ε + ∑ _c : Fin K × Fin J, ε +
          ∑ _c : Fin K × Fin J, ε := by
        gcongr with c _ c' _ c _ c _
        · split_ifs with hcc
          · exact sum_piFinset_ite_eq_eq_le hw0' hw1 hεc hcc
          · exact hε0
        · exact sum_piFinset_ite_eq_le hw0' hw1 hε0 hεc c <| p c.1
        · exact sum_piFinset_ite_eq_le hw0' hw1 hε0 hεc c <| p' c.1
    _ = _ := by
        simp <;> ring

end

/-!
# The decomposition at one `x`

For coprime label products the raw equations are `t = b - a` (Lemma 1.3), so the pair error
is the coprime-pair error of the lift. Then
`Q_Y - Q_Y^maj - ∑_k 2^{-k} ⟨f, 𝒯 f⟩_{2^k}` is the shared-label part plus the pad-collision
part. With `|E(a, b)| ≤ B` for `a, b ∈ (Y, 4Y)`, `∏V_i⁻² η(a/Y) η(b/Y) ≤ 16 Y² μ(p) μ(p')`,
and the collision probabilities, it is at most `16 Y² B (K² + (KJ)² + 2KJ) ε`.
-/

/-! ### Lemma 1.3 -/

open Finset Real
variable {K : ℕ}

/-- Label tuples sharing no prime have coprime products. -/
theorem coprime_prod_of_unshared {x : ℝ} {d : Data K} {p p' : Fin K → ℕ}
    (hp : p ∈ d.labels x) (hp' : p' ∈ d.labels x) (hU : Unshared p p') :
    Nat.Coprime (∏ i, p i) <| ∏ i, p' i :=
  Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun i' _ =>
    Nat.coprime_primes (mem_filter.1 <| mem_band_of_mem_labels hp i).2
      (mem_filter.1 <| mem_band_of_mem_labels hp' i').2 |>.2 <| hU i i'

open scoped Classical in
/-- **Lemma 1.3.** For coprime `a, b ∈ (0, 4Y)` and `mn, rs ≥ 2`,
`[∃ h ≥ 1 : mn - 1 = ah, rs - 1 = bh] = ψ(t/Y) [t = b - a]` with `t = bmn - ars`. -/
theorem ite_exists_eq {a b m n r s : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a) {Y : ℝ}
    (hY : 0 < Y) (ha4 : (a : ℝ) < 4 * Y) (hb4 : (b : ℝ) < 4 * Y) (hmn : 2 ≤ m * n)
    (hrs : 2 ≤ r * s) :
    (if ∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h then (1 : ℂ) else 0) =
      ((plateau <| ((b * m * n - a * r * s : ℤ) : ℝ) / Y : ℝ) : ℂ) *
        (if (b * m * n - a * r * s : ℤ) = (b : ℤ) - a then 1 else 0) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le <| show 1 ≤ m * n by omega
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le <| show 1 ≤ r * s by omega
  have ht : (b * m * n - a * r * s : ℤ) = b * u - a * v + b - a := by
    have hu' : ((m * n : ℕ) : ℤ) = 1 + u := by exact_mod_cast hu
    have hv' : ((r * s : ℕ) : ℤ) = 1 + v := by exact_mod_cast hv
    push_cast at hu' hv'
    linear_combination (b : ℤ) * hu' - (a : ℤ) * hv'
  -- the equation `t = b - a` is `bu = av`, which for coprime `a, b` is `u = ah`, `v = bh`
  have hiff : (∃ h, 1 ≤ h ∧ m * n - 1 = a * h ∧ r * s - 1 = b * h) ↔
      (b * m * n - a * r * s : ℤ) = (b : ℤ) - a := by
    rw [ht, hu, hv, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨h, -, rfl, rfl⟩
      push_cast
      ring
    · intro heq
      have hbu : b * u = a * v := by
        have : (b * u : ℤ) = a * v := by linarith
        exact_mod_cast this
      obtain ⟨h, rfl⟩ : a ∣ u := hab.dvd_of_dvd_mul_left ⟨v, hbu⟩
      refine ⟨h, ?_, rfl, ?_⟩
      · grind
      · exact Nat.eq_of_mul_eq_mul_left ha (by rw [← hbu]; ring) |>.symm
  by_cases heq : (b * m * n - a * r * s : ℤ) = (b : ℤ) - a
  · rw [ite_eq_left <| hiff.2 heq, ite_eq_left heq, mul_one, heq]
    -- `|b - a| < 4Y`, so the plateau is one
    have hψ : plateau ((((b : ℤ) - a : ℤ) : ℝ) / Y) = 1 := by
      unfold plateau
      refine smoothTransition.one_of_one_le ?_
      have : |(((b : ℤ) - a : ℤ) : ℝ) / Y| ≤ 4 := by
        rw [abs_div, abs_of_pos hY, div_le_iff₀ hY, abs_le]
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
      linarith
    rw [hψ, Complex.ofReal_one]
  grind

open scoped Classical in
/-- For unshared label tuples with products in `(0, 4Y)`, the pair error is the coprime-pair
error of the lift, once `mn ≥ 2` on the support. -/
theorem liftError_eq_pairError (A₀ : ℝ) {C CX alo ahi g x : ℝ} {d : Data K}
    (hd : Admissible C CX alo ahi g x d) (hHm : 2 ≤ d.Hm) (hHn : 1 ≤ d.Hn) {Y : ℝ}
    (hY : 0 < Y) {p p' : Fin K → ℕ} (hp : p ∈ d.labels x) (hp' : p' ∈ d.labels x)
    (hU : Unshared p p') (ha4 : ((∏ i, p i : ℕ) : ℝ) < 4 * Y)
    (hb4 : ((∏ i, p' i : ℕ) : ℝ) < 4 * Y) :
    liftError A₀ x d Y p p' = pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) := by
  have hab := coprime_prod_of_unshared hp hp' hU
  have ha : 0 < ∏ i, p i := prod_pos fun i _ => mem_filter.1 (mem_band_of_mem_labels hp i) |>.2.pos
  -- `mn ≥ 2` when `α_m β_n ≠ 0`
  have hmn : ∀ m n : ℕ, d.α m ≠ 0 → d.β n ≠ 0 → 2 ≤ m * n := by
    intro m n hm hn
    have h₁ : (2 : ℝ) ≤ m := hHm.trans (hd.α_supp m hm).1
    have h₂ : (1 : ℝ) ≤ n := hHn.trans (hd.β_supp n hn).1
    have : (2 : ℝ) ≤ m * n := by nlinarith
    exact_mod_cast this
  unfold liftError pairError
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun s _ => ?_
  by_cases hc : d.α m * star (d.α r) * d.β n * star (d.β s) = 0
  · rw [hc, zero_mul, zero_mul, mul_zero]
  have hm : d.α m ≠ 0 := fun h => hc <| by rw [h]; ring
  have hr : d.α r ≠ 0 := fun h => hc <| by rw [h]; simp
  have hn : d.β n ≠ 0 := fun h => hc <| by rw [h]; ring
  rw [ite_exists_eq hab ha hY ha4 hb4 (hmn m n hm hn) <| hmn r s hr fun h => hc <| by rw [h]; simp, majorWeight]
  unfold liftDet
  push_cast
  ring

/-! ### The bound at one `x` -/

/-- `μ(p) = (∏ p_i)⁻¹ ∏V_i⁻¹`. -/
theorem labelWeight_eq (x : ℝ) (d : Data K) (p : Fin K → ℕ) :
    labelWeight x d p = ((∏ i, p i : ℕ) : ℝ)⁻¹ * (d.bandMass x)⁻¹ := by
  simp [labelWeight, Data.bandMass, prod_mul_distrib, prod_inv_distrib]
  ring

/-- `η(b/Y) ≤ 4Y/b`. -/
theorem dyadicBump_le_div {Y : ℝ} (hY : 0 < Y) (b : ℕ) :
    dyadicBump (b / Y) ≤ 4 * Y / b := by
  by_cases hη : dyadicBump (b / Y) = 0
  · rw [hη]
    positivity
  obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hη
  have hb : (0 : ℝ) < b := by
    by_contra hb
    rw [show (b : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) b], zero_div] at h₁
    linarith
  rw [div_lt_iff₀ hY] at h₂
  rw [le_div_iff₀ hb]
  linarith [dyadicBump_le_one (b / Y), mul_le_mul_of_nonneg_right (dyadicBump_le_one <| b / Y)
    hb.le]

/-- `∏V_i⁻² η(a/Y) η(b/Y) ≤ 16 Y² μ(p) μ(p')`. -/
theorem mul_dyadicBump_le {x : ℝ} {d : Data K} (hV : 0 < d.bandMass x) {Y : ℝ} (hY : 0 < Y)
    (p p' : Fin K → ℕ) :
    (d.bandMass x)⁻¹ ^ 2 * (dyadicBump ((∏ i, p i : ℕ) / Y) *
        dyadicBump ((∏ i, p' i : ℕ) / Y)) ≤
      16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') := by
  rw [labelWeight_eq, labelWeight_eq]
  have h₁ := dyadicBump_le_div hY <| ∏ i, p i
  have h₂ := dyadicBump_le_div hY <| ∏ i, p' i
  calc _
      ≤ (d.bandMass x)⁻¹ ^ 2 * (4 * Y / (∏ i, p i : ℕ) * (4 * Y / (∏ i, p' i : ℕ))) := by
        gcongr
        exact dyadicBump_nonneg _
    _ = _ := by ring

open scoped Classical in
/-- **The decomposition at one `x`.** With `|E(a, b)| ≤ B` for label products
`a, b ∈ (Y, 4Y)`, atoms at most `ε`, and every pad product below `2^{N + 1}`,
`|Q_Y - Q_Y^maj - ∑_{k ≤ N} 2^{-k} ⟨f, 𝒯 f⟩_{2^k}| ≤ 16 Y² B (K² + (KJ)² + 2KJ) ε`. -/
theorem norm_square_decomposition_le (q A₀ : ℝ) {C CX alo ahi g x : ℝ} {d : Data K}
    (hd : Admissible C CX alo ahi g x d)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
    (hrough : ∀ i, ∀ r ∈ band x <| d.a i, ∀ m : ℕ, m ≠ 0 → IsRough x m → ¬ r ∣ m)
    (hHm : 2 ≤ d.Hm) (hHn : 1 ≤ d.Hn) (hV : ∀ i, 0 < harmonicMass (band x <| d.a i))
    {Y : ℝ} (hY : 1 ≤ Y) (hYW : ∀ p ∈ d.labels x, Y < (∏ i, p i : ℕ) → 5 * Y ≤ roughLevel x)
    {N : ℕ} (hN : ∀ z ∈ padSet x d <| padCount x, ∏ c, z c < 2 ^ (N + 1)) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hε : ∀ i, ∀ y ∈ band x <| d.a i, 1 / ((y : ℝ) * harmonicMass (band x <| d.a i)) ≤ ε)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x, Y < (∏ i, p i : ℕ) → Y < (∏ i, p' i : ℕ) →
      ((∏ i, p i : ℕ) : ℝ) < 4 * Y → ((∏ i, p' i : ℕ) : ℝ) < 4 * Y →
      ‖pairError A₀ x d Y (∏ i, p i) <| ∏ i, p' i‖ ≤ B) :
    ‖cauchySquare x d Y - majorSquare A₀ x d Y -
        ∑ k ∈ range <| N + 1, ((2 : ℂ) ^ k)⁻¹ * rowPairing q A₀ x d Y (2 ^ k)‖ ≤
      16 * Y ^ 2 * B * ((K : ℝ) ^ 2 + (((K * padCount x : ℕ) : ℝ) ^ 2 +
        2 * (K * padCount x : ℕ))) * ε := by
  have hV' : 0 < d.bandMass x := prod_pos fun i _ => hV i
  have hY0 : 0 < Y := by linarith
  set c : ℝ := ((K * padCount x : ℕ) : ℝ) ^ 2 + 2 * (K * padCount x : ℕ)
  set bad : (Fin K → ℕ) → (Fin K → ℕ) → ℝ := fun p p' =>
    ∑ z ∈ padSet x d <| padCount x, if GoodPads p p' z then 0 else padWeight x d z
  have hw0 : ∀ p, 0 ≤ labelWeight x d p := fun p =>
    prod_nonneg fun i _ => one_div_mul_harmonicMass_nonneg (hV i) _
  have hμ0 : ∀ z : Fin K × Fin (padCount x) → ℕ, 0 ≤ padWeight x d z := fun z =>
    prod_nonneg fun c _ => one_div_mul_harmonicMass_nonneg (hV c.1) _
  have hbad0 : ∀ p p', 0 ≤ bad p p' := fun p p' =>
    sum_nonneg fun z _ => by split_ifs <;> simp [hμ0]
  -- the good pads have mass `1 - bad`
  -- one pair of label tuples
  have key : ∀ p ∈ d.labels x, ∀ p' ∈ d.labels x,
      (d.bandMass x)⁻¹ ^ 2 * ‖((dyadicBump ((∏ i, p i : ℕ) / Y) *
          dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) *
          pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) -
        (if Unshared p p' then
          ((dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y) : ℝ) : ℂ) *
            ∑ z ∈ padSet x d <| padCount x,
              if GoodPads p p' z then (padWeight x d z : ℂ) * liftError A₀ x d Y p p' else 0
        else 0)‖ ≤
      16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') *
        (bad p p' + if Unshared p p' then 0 else 1) := by
    intro p hp p' hp'
    set η := dyadicBump ((∏ i, p i : ℕ) / Y) * dyadicBump ((∏ i, p' i : ℕ) / Y)
    have hη0 : 0 ≤ η := mul_nonneg (dyadicBump_nonneg _) <| dyadicBump_nonneg _
    have hR0 : 0 ≤ 16 * Y ^ 2 * B * (labelWeight x d p * labelWeight x d p') *
        (bad p p' + if Unshared p p' then 0 else 1) := by
      have := hbad0 p p'
      have : (0 : ℝ) ≤ if Unshared p p' then 0 else 1 := by split_ifs <;> norm_num
      have := hw0 p
      have := hw0 p'
      positivity
    by_cases hη : η = 0
    · simp [*]
    -- the label products lie in `(Y, 4Y)`
    have hab : ∀ {b : ℕ}, dyadicBump (b / Y) ≠ 0 → Y < b ∧ (b : ℝ) < 4 * Y := by
      intro b hb
      obtain ⟨h₁, h₂⟩ := lt_of_dyadicBump_ne_zero hb
      rw [one_lt_div hY0] at h₁
      rw [div_lt_iff₀ hY0] at h₂
      exact ⟨h₁, h₂⟩
    have hpY := hab <| left_ne_zero_of_mul hη
    have hp'Y := hab <| right_ne_zero_of_mul hη
    have hE := hB p hp p' hp' hpY.1 hp'Y.1 hpY.2 hp'Y.2
    have hVη := mul_dyadicBump_le hV' hY0 p p'
    by_cases hU : Unshared p p'
    · -- coprime labels: the difference is the bad-pad part
      rw [show (if Unshared p p' then (0 : ℝ) else 1) = 0 from ite_eq_left hU, add_zero,
        ite_eq_left hU, liftError_eq_pairError A₀ hd hHm hHn hY0 hp hp' hU hpY.2 hp'Y.2]
      have hsum : ∑ z ∈ padSet x d <| padCount x, (if GoodPads p p' z then
          (padWeight x d z : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) else 0) =
          ((1 - bad p p' : ℝ) : ℂ) * pairError A₀ x d Y (∏ i, p i) (∏ i, p' i) := by
        rw [← show ∀ p p', ∑ z ∈ padSet x d <| padCount x,
      (if GoodPads p p' z then padWeight x d z else 0) = 1 - bad p p' by
          intro p p'
          rw [← sum_padWeight hV <| padCount x, eq_sub_iff_add_eq, ← sum_add_distrib]
          exact sum_congr rfl fun z _ => by split_ifs <;> simp, Complex.ofReal_sum, sum_mul]
        exact sum_congr rfl fun z _ => by split_ifs <;> simp
      rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, ← sub_mul, ← Complex.ofReal_sub,
        show η - η * (1 - bad p p') = η * bad p p' by ring, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg <| mul_nonneg hη0 <| hbad0 p p']
      calc _
          = (d.bandMass x)⁻¹ ^ 2 * η * bad p p' *
              ‖pairError A₀ x d Y (∏ i, p i) <| ∏ i, p' i‖ := by ring
        _ ≤ 16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') * bad p p' * B := mul_le_mul (mul_le_mul_of_nonneg_right hVη <| hbad0 p p') hE (norm_nonneg _)
              <| mul_nonneg (mul_nonneg (by positivity) <| mul_nonneg (hw0 p) <| hw0 p')
                <| hbad0 p p'
        _ = _ := by ring
    · -- shared labels: the whole term
      rw [show (if Unshared p p' then (0 : ℝ) else 1) = 1 from ite_eq_right hU,
        ite_eq_right hU, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hη0]
      calc _
          = (d.bandMass x)⁻¹ ^ 2 * η * ‖pairError A₀ x d Y (∏ i, p i) <| ∏ i, p' i‖ := by
            ring
        _ ≤ 16 * Y ^ 2 * (labelWeight x d p * labelWeight x d p') * B := by
            gcongr
            exact mul_nonneg (by positivity) <| mul_nonneg (hw0 p) <| hw0 p'
        _ ≤ _ := by
            nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * Y ^ 2)
              hB0) <| mul_nonneg (hw0 p) <| hw0 p') (hbad0 p p')]
  -- assemble
  rw [cauchySquare_sub_majorSquare, ← sum_liftTerm_eq q A₀ hd hdisj hrough (by linarith)
    (by linarith) hV' hY hYW hN, sum_liftTerm_eq_sum_labels, ← mul_sub, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| by positivity]
  calc _
      ≤ ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x, 16 * Y ^ 2 * B *
          (labelWeight x d p * labelWeight x d p') *
          (bad p p' + if Unshared p p' then 0 else 1) := by
        refine mul_le_mul_of_nonneg_left (norm_sum_le _ _ |>.trans <| sum_le_sum fun p _ =>
          norm_sum_le _ _) (by positivity) |>.trans ?_
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        rw [mul_sum]
        exact sum_le_sum fun p' hp' => key p hp p' hp'
    _ = 16 * Y ^ 2 * B * (∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          labelWeight x d p * labelWeight x d p' * bad p p' +
        ∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          (if Unshared p p' then 0 else labelWeight x d p * labelWeight x d p')) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun p' _ => ?_
        split_ifs <;> ring
    _ ≤ 16 * Y ^ 2 * B * (∑ p ∈ d.labels x, ∑ p' ∈ d.labels x,
          labelWeight x d p * labelWeight x d p' * (c * ε) + K ^ 2 * ε) := by
        gcongr with p _ p' _
        · exact mul_nonneg (hw0 p) <| hw0 p'
        · apply sum_padWeight_bad_le <;> assumption
        · exact sum_labelWeight_shared_le hV hε0 hε
    _ = _ := by
        simp_rw [← sum_mul, ← mul_sum, sum_labelWeight hV, mul_one]
        rw [sum_labelWeight hV]
        ring

end Erdos408.OneSided
