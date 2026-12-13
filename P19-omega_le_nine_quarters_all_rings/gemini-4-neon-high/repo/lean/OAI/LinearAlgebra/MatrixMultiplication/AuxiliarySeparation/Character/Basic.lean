module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic

public section

@[expose] section

namespace OAI.MatrixMultiplication.AuxiliarySeparation

noncomputable section

open Filter Real Finset
open scoped BigOperators Classical Topology

abbrev Tensor (K X Y Z : Type*) := X → Y → Z → K

namespace Tensor

variable {K X Y Z X' Y' Z' : Type*}

def rankOne (a : X → ℤ) (b : Y → ℤ) (c : Z → ℤ) : Tensor ℤ X Y Z :=
  fun x y z => a x * b y * c z

def RankAtMost (T : Tensor ℤ X Y Z) (r : ℕ) : Prop :=
  ∃ (a : Fin r → X → ℤ) (b : Fin r → Y → ℤ) (c : Fin r → Z → ℤ),
    T = fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z

def restrict [CommSemiring K] [Fintype X] [Fintype Y] [Fintype Z]
    (A : X' → X → K) (B : Y' → Y → K) (C : Z' → Z → K) (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x' y' z' => ∑ x, ∑ y, ∑ z, A x' x * B y' y * C z' z * T x y z

def product {U V W : Type*} (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) :
    Tensor ℤ (X × U) (Y × V) (Z × W) :=
  fun x y z => T x.1 y.1 z.1 * S x.2 y.2 z.2

def directSum [Zero K] {ι : Type*} [DecidableEq ι] (T : ι → Tensor K X Y Z) :
    Tensor K (ι × X) (ι × Y) (ι × Z) :=
  fun x y z => if x.1 = y.1 ∧ x.1 = z.1 then T x.1 x.2 y.2 z.2 else 0

def power [CommMonoid K] (T : Tensor K X Y Z) (n : ℕ) :
    Tensor K (Fin n → X) (Fin n → Y) (Fin n → Z) :=
  fun x y z => ∏ i, T (x i) (y i) (z i)

def pullback (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) (T : Tensor K X Y Z) : Tensor K X' Y' Z' :=
  fun x y z => T (fx x) (fy y) (fz z)

def cyclic (T : Tensor ℤ X Y Z) : Tensor ℤ Y Z X := fun y z x => T x y z

def dotPairing (U : Type*) [DecidableEq U] : Tensor ℤ U U Unit :=
  fun i j _ => if i = j then 1 else 0

def matrixCoefficients (A B C : Type*) [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Tensor ℤ (A × B) (B × C) (C × A) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

theorem rankAtMost_sum_rankOne {ι : Type*} [Fintype ι]
    (a : ι → X → ℤ) (b : ι → Y → ℤ) (c : ι → Z → ℤ) :
    RankAtMost (fun x y z => ∑ i, rankOne (a i) (b i) (c i) x y z) (Fintype.card ι) := by
  let e := (Fintype.equivFin ι).symm
  exact ⟨a ∘ e, b ∘ e, c ∘ e, by funext x y z; exact (e.sum_comp fun i => rankOne (a i) (b i) (c i) x y z).symm⟩

theorem pullback_eq_restrict [Fintype X] [Fintype Y] [Fintype Z]
    (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) (T : Tensor ℤ X Y Z) :
    pullback fx fy fz T = restrict (fun x' x => if x = fx x' then 1 else 0)
      (fun y' y => if y = fy y' then 1 else 0) (fun z' z => if z = fz z' then 1 else 0) T := by
  funext x y z; simp [pullback, restrict, ite_mul, mul_ite]

end Tensor

abbrev matrixMultiplicationTensor (a b c : ℕ) :
    Tensor ℤ (Fin a × Fin b) (Fin b × Fin c) (Fin c × Fin a) :=
  Tensor.matrixCoefficients (Fin a) (Fin b) (Fin c)

theorem le_of_eventually_pow_le_const_mul_pow {a b C : ℝ} (ha : 0 ≤ a)
    (h : ∀ᶠ j : ℕ in atTop, b ^ j ≤ C * a ^ j) : b ≤ a := by
  by_contra hba; push Not at hba
  have hb : 0 < b := ha.trans_lt hba
  have hlim : Tendsto (fun j : ℕ => C * (a / b) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).2 hba)).const_mul C
  have h1 : ∀ᶠ j : ℕ in atTop, 1 ≤ C * (a / b) ^ j := by
    filter_upwards [h] with j hj
    simpa only [div_self (pow_ne_zero j hb.ne'), mul_div_assoc, div_pow] using
      (div_le_div_iff_of_pos_right (pow_pos hb j)).2 hj
  linarith [ge_of_tendsto hlim h1]

theorem le_of_eventually_pow_le_rpow {a b C α : ℝ} (ha : 0 ≤ a) (hα : 0 ≤ α)
    (h : ∀ᶠ j : ℕ in atTop, b ^ j ≤ C * ((j : ℝ) + 1) ^ α * a ^ j) : b ≤ a := by
  have hstep (δ : ℝ) (hδ : 0 < δ) : b ≤ exp (α * δ) * a := by
    apply le_of_eventually_pow_le_const_mul_pow (C := max C 0 * (δ⁻¹ ^ α * exp (α * δ))) (by positivity)
    filter_upwards [h] with j hj
    have hx : (j : ℝ) + 1 ≤ δ⁻¹ * exp (δ * ((j : ℝ) + 1)) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hδ]; linarith [add_one_le_exp (δ * ((j : ℝ) + 1))]
    have hrp : ((j : ℝ) + 1) ^ α ≤ (δ⁻¹ ^ α * exp (α * δ)) * exp (α * δ) ^ j := by
      have h1 := rpow_le_rpow (by positivity) hx hα
      rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul] at h1
      convert h1 using 1; rw [← exp_nat_mul, mul_assoc, ← exp_add]; congr 2; ring
    calc b ^ j ≤ max C 0 * ((j : ℝ) + 1) ^ α * a ^ j := hj.trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C 0 * ((δ⁻¹ ^ α * exp (α * δ)) * exp (α * δ) ^ j) * a ^ j := by gcongr
      _ = max C 0 * (δ⁻¹ ^ α * exp (α * δ)) * (exp (α * δ) * a) ^ j := by rw [mul_pow]; ring
  exact ge_of_tendsto (by simpa using ((continuous_exp.tendsto 0).comp
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul α)).mul_const a)
    (Eventually.of_forall fun n => hstep _ (by positivity))

theorem rpow_exponent_le_of_nat_bound {a b C : ℝ}
    (hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ a ≤ C * (n : ℝ) ^ b) : a ≤ b :=
  (rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp <|
    le_of_eventually_pow_le_const_mul_pow (by positivity) <| Eventually.of_forall fun j => by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)] using
        hbound (2 ^ j) (Nat.one_le_pow j 2 (by decide))

def unitTensor : Tensor ℤ PUnit PUnit PUnit := fun _ _ _ => 1

def scalarTensor (r : ℕ) : Tensor ℤ (Fin r) (Fin r) (Fin r) :=
  fun i j k => if i = j ∧ i = k then 1 else 0

def sumTensor {X Y Z U V W : Type*}
    (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W) : Tensor ℤ (X ⊕ U) (Y ⊕ V) (Z ⊕ W)
  | .inl x, .inl y, .inl z => T x y z
  | .inr u, .inr v, .inr w => S u v w
  | _, _, _ => 0

def sharedFirstTensor {M : ℕ} {X Y Z : Type*} (B : Fin M → Tensor ℤ X Y Z) :
    Tensor ℤ X (Fin M × Y) (Fin M × Z) :=
  fun x y z => if y.1 = z.1 then B y.1 x y.2 z.2 else 0

structure Character where
  value : {X Y Z : Type} → [Fintype X] → [Fintype Y] → [Fintype Z] → Tensor ℤ X Y Z → ℝ
  nonneg : ∀ {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor ℤ X Y Z), 0 ≤ value T
  map_one : value unitTensor = 1
  map_directSum : ∀ {ι X Y Z : Type} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Y] [Fintype Z] (T : ι → Tensor ℤ X Y Z),
    value (Tensor.directSum T) = ∑ i, value (T i)
  map_product : ∀ {X Y Z U V W : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype V] [Fintype W] (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W),
    value (Tensor.product T S) = value T * value S
  monotone : ∀ {X Y Z X' Y' Z' : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z']
    (T : Tensor ℤ X Y Z) (A : X' → X → ℤ) (B : Y' → Y → ℤ) (C : Z' → Z → ℤ),
    value (Tensor.restrict A B C T) ≤ value T

namespace Character

variable (χ : Character)
variable {X Y Z X' Y' Z' : Type}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']

theorem value_pullback_le (T : Tensor ℤ X Y Z) (fx : X' → X) (fy : Y' → Y) (fz : Z' → Z) :
    χ.value (Tensor.pullback fx fy fz T) ≤ χ.value T := by
  rw [Tensor.pullback_eq_restrict]; exact χ.monotone T _ _ _

theorem value_reindex (T : Tensor ℤ X Y Z) (ex : X' ≃ X) (ey : Y' ≃ Y) (ez : Z' ≃ Z) :
    χ.value (Tensor.pullback ex ey ez T) = χ.value T :=
  le_antisymm (χ.value_pullback_le T ex ey ez) <| by
    have h := χ.value_pullback_le (Tensor.pullback ex ey ez T) ex.symm ey.symm ez.symm
    rwa [show Tensor.pullback ex.symm ey.symm ez.symm (Tensor.pullback ex ey ez T) = T by
      funext x y z; simp [Tensor.pullback]] at h

@[simp] theorem value_scalarTensor (r : ℕ) : χ.value (scalarTensor r) = r := by
  let e := (Equiv.prodPUnit (Fin r)).symm
  change χ.value (Tensor.pullback e e e (Tensor.directSum fun _ : Fin r => unitTensor)) = r
  rw [χ.value_reindex, χ.map_directSum]; simp [χ.map_one]

theorem one_le_value_of_coefficient_one {T : Tensor ℤ X Y Z} (hT : ∃ x y z, T x y z = 1) :
    1 ≤ χ.value T := by
  obtain ⟨x, y, z, hxyz⟩ := hT
  rw [← χ.map_one, show unitTensor = Tensor.restrict
    (fun (_ : PUnit) x' => if x' = x then 1 else 0)
    (fun (_ : PUnit) y' => if y' = y then 1 else 0)
    (fun (_ : PUnit) z' => if z' = z then 1 else 0) T by
      funext i j k; simp [Tensor.restrict, unitTensor, ite_mul, mul_ite, hxyz]]
  exact χ.monotone T _ _ _

theorem value_pos_of_coefficient_one {T : Tensor ℤ X Y Z} (x : X) (y : Y) (z : Z)
    (h : T x y z = 1) : 0 < χ.value T :=
  zero_lt_one.trans_le (χ.one_le_value_of_coefficient_one ⟨x, y, z, h⟩)

theorem value_pi {n : ℕ} (B : Fin n → Tensor ℤ X Y Z) :
    χ.value (fun (x : Fin n → X) (y : Fin n → Y) (z : Fin n → Z) => ∏ i, B i (x i) (y i) (z i)) =
      ∏ i, χ.value (B i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero, ← χ.map_one, ← χ.value_reindex _
      (Equiv.equivPUnit (Fin 0 → X)) (Equiv.equivPUnit (Fin 0 → Y)) (Equiv.equivPUnit (Fin 0 → Z))]
    rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih, ← χ.map_product, ← χ.value_reindex _
      (Fin.consEquiv fun _ : Fin (n + 1) => X).symm (Fin.consEquiv fun _ : Fin (n + 1) => Y).symm
      (Fin.consEquiv fun _ : Fin (n + 1) => Z).symm]
    congr 1; funext x y z; simp [Tensor.pullback, Tensor.product, Fin.consEquiv, Fin.prod_univ_succ, Fin.tail]

@[simp] theorem value_power (T : Tensor ℤ X Y Z) (n : ℕ) :
    χ.value (Tensor.power T n) = χ.value T ^ n := by
  unfold Tensor.power; simpa using χ.value_pi (fun _ : Fin n => T)

theorem value_sharedFirstTensor_le_sum {M : ℕ} (B : Fin M → Tensor ℤ X Y Z) (ly : Y → Fin M) (lz : Z → Fin M)
    (hsupport : ∀ i x y z, B i x y z ≠ 0 → ly y = i ∧ lz z = i) :
    χ.value (sharedFirstTensor B) ≤ χ.value (∑ i, B i) := by
  rw [show sharedFirstTensor B = Tensor.restrict (fun x x' => if x' = x then 1 else 0)
      (fun y y' => if y' = y.2 ∧ ly y' = y.1 then 1 else 0)
      (fun z z' => if z' = z.2 ∧ lz z' = z.1 then 1 else 0) (∑ i, B i) by
    funext x y z
    simp [Tensor.restrict, ite_and, ite_mul, mul_ite, sharedFirstTensor]
    split_ifs with h1 h3 h2 h3 h2
    · exact (sum_eq_single y.1 (fun i _ hi => by by_contra h; exact hi ((hsupport i x y.2 z.2 h).1.symm.trans h2)) fun h => (h (mem_univ _)).elim).symm
    · by_contra h; exact h2 (hsupport y.1 x y.2 z.2 h).1
    · by_contra h; exact h3 (h1 ▸ (hsupport y.1 x y.2 z.2 h).2)
    · exact (sum_eq_zero fun i _ => by by_contra h; obtain ⟨a, b⟩ := hsupport i x y.2 z.2 h; exact h1 (h2.symm.trans (a.trans (b.symm.trans h3)))).symm
    · rfl
    · rfl]
  exact χ.monotone _ _ _ _

def cyclicCharacter : Character where
  value T := χ.value (Tensor.cyclic T)
  nonneg T := χ.nonneg (Tensor.cyclic T)
  map_one := χ.map_one
  map_directSum T := by
    rw [show Tensor.cyclic (Tensor.directSum T) = Tensor.directSum (fun i => Tensor.cyclic (T i)) by
      funext x y z; simp only [Tensor.cyclic, Tensor.directSum]; split_ifs <;> grind, χ.map_directSum]
  map_product T S := χ.map_product (Tensor.cyclic T) (Tensor.cyclic S)
  monotone T A B C := by
    rw [show Tensor.cyclic (Tensor.restrict A B C T) = Tensor.restrict B C A (Tensor.cyclic T) by
      funext y z x; simp only [Tensor.cyclic, Tensor.restrict]
      rw [sum_comm]; refine sum_congr rfl fun j _ => ?_; rw [sum_comm]; simp only [mul_left_comm, mul_comm]]
    exact χ.monotone (Tensor.cyclic T) B C A

def pZ : ℝ := log (χ.value (Tensor.dotPairing (Fin 2))) / log 2
def pY : ℝ := χ.cyclicCharacter.pZ
def pX : ℝ := χ.cyclicCharacter.cyclicCharacter.pZ

private theorem positiveMultiplicative_eq_rpow
    {f : ℕ → ℝ} (hpos : ∀ n, 0 < n → 0 < f n)
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m * f n)
    (hmono : MonotoneOn f (Set.Ioi 0)) {n : ℕ} (hn : 0 < n) :
    f n = (n : ℝ) ^ (log (f 2) / log 2) := by
  set p := log (f 2) / log 2
  have hf1 : f 1 = 1 := by nlinarith [hmul 1 1 one_pos one_pos, hpos 1 one_pos]
  have hpow {m : ℕ} (hm : 0 < m) (k : ℕ) : f (m ^ k) = f m ^ k := by
    induction k with | zero => simpa using hf1 | succ k ih => rw [pow_succ, hmul _ _ (pow_pos hm k) hm, ih, pow_succ]
  have h2p : (2 : ℝ) ^ p = f 2 := by
    rw [rpow_def_of_pos two_pos, mul_div_cancel₀ _ (log_pos one_lt_two).ne', exp_log (hpos 2 (by decide))]
  have hp0 : 0 ≤ p := div_nonneg (log_nonneg (by simpa [hf1] using hmono (a := 1) (b := 2) (by decide) (by decide) (by decide))) (log_nonneg one_le_two)
  have hstep (k : ℕ) : f n ^ k ≤ f 2 * ((n : ℝ) ^ p) ^ k ∧ ((n : ℝ) ^ p) ^ k ≤ f 2 * f n ^ k := by
    obtain ⟨m, hlow, hupp⟩ := exists_nat_pow_near (Nat.one_le_pow k n hn) (by decide : 1 < 2)
    have hfl : f 2 ^ m ≤ f n ^ k := by rw [← hpow (by decide), ← hpow hn]; exact hmono (pow_pos (by decide : 0 < 2) m) (pow_pos hn k) hlow
    have hfu : f n ^ k ≤ f 2 ^ (m + 1) := by rw [← hpow hn, ← hpow (by decide)]; exact hmono (pow_pos hn k) (pow_pos (by decide : 0 < 2) _) hupp.le
    have hnl : f 2 ^ m ≤ ((n : ℝ) ^ p) ^ k := by
      rw [← h2p, rpow_pow_comm two_pos.le, rpow_pow_comm (Nat.cast_nonneg n)]
      exact rpow_le_rpow (by positivity) (by exact_mod_cast hlow) hp0
    have hnu : ((n : ℝ) ^ p) ^ k ≤ f 2 ^ (m + 1) := by
      rw [← h2p, rpow_pow_comm two_pos.le, rpow_pow_comm (Nat.cast_nonneg n)]
      exact rpow_le_rpow (by positivity) (by exact_mod_cast hupp.le) hp0
    rw [pow_succ'] at hfu hnu
    exact ⟨hfu.trans (mul_le_mul_of_nonneg_left hnl (hpos 2 (by decide)).le),
      hnu.trans (mul_le_mul_of_nonneg_left hfl (hpos 2 (by decide)).le)⟩
  exact le_antisymm
    (le_of_eventually_pow_le_const_mul_pow (by positivity) (Eventually.of_forall fun k => (hstep k).1))
    (le_of_eventually_pow_le_const_mul_pow (hpos n hn).le (Eventually.of_forall fun k => (hstep k).2))

theorem value_dotPairing {m : ℕ} (hm : 0 < m) :
    χ.value (Tensor.dotPairing (Fin m)) = (m : ℝ) ^ χ.pZ :=
  positiveMultiplicative_eq_rpow (f := fun m => χ.value (Tensor.dotPairing (Fin m)))
    (fun _ hn => χ.value_pos_of_coefficient_one ⟨0, hn⟩ ⟨0, hn⟩ () (by simp [Tensor.dotPairing]))
    (fun m n _ _ => by
      rw [← χ.map_product, ← χ.value_reindex _ finProdFinEquiv.symm finProdFinEquiv.symm (Equiv.prodUnique Unit Unit).symm]
      congr 1; funext x y z
      simp only [Tensor.pullback, Tensor.product, Tensor.dotPairing, ite_zero_mul_ite_zero, one_mul, ← Prod.ext_iff, Equiv.apply_eq_iff_eq])
    (fun _ _ _ _ hmn => by
      convert χ.value_pullback_le (Tensor.dotPairing (Fin _)) (Fin.castLE hmn) (Fin.castLE hmn) id
      funext x y z; simp [Tensor.pullback, Tensor.dotPairing]) hm

theorem value_cyclic_cyclic_dotPairing {m : ℕ} (hm : 0 < m) :
    χ.value (Tensor.cyclic (Tensor.cyclic (Tensor.dotPairing (Fin m)))) = (m : ℝ) ^ χ.pX :=
  χ.cyclicCharacter.cyclicCharacter.value_dotPairing hm

theorem value_matrixMultiplication {m : ℕ} (hm : 0 < m) :
    χ.value (matrixMultiplicationTensor m m m) = (m : ℝ) ^ (χ.pX + χ.pY + χ.pZ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [rpow_add hm', rpow_add hm', ← χ.value_cyclic_cyclic_dotPairing hm,
    ← show χ.value (Tensor.cyclic _) = (m : ℝ) ^ χ.pY from χ.cyclicCharacter.value_dotPairing hm,
    ← χ.value_dotPairing hm, ← χ.map_product, ← χ.map_product,
    ← χ.value_reindex _
      ⟨fun x => (((), x.1), x.2), fun x => (x.1.2, x.2), fun _ => rfl, fun _ => rfl⟩
      ⟨fun y => ((y.2, ()), y.1), fun y => (y.2, y.1.1), fun _ => rfl, fun _ => rfl⟩
      ⟨fun z => ((z.1, z.2), ()), fun z => (z.1.1, z.1.2), fun _ => rfl, fun _ => rfl⟩]
  congr 1; funext x y z
  simp only [Tensor.pullback, Tensor.product, Tensor.cyclic, Tensor.dotPairing,
    matrixMultiplicationTensor, Tensor.matrixCoefficients]
  split_ifs <;> simp_all

end Character
end
end OAI.MatrixMultiplication.AuxiliarySeparation
