module

/- Adapted from OpenAI's matrix multiplication formalization (Apache 2.0). -/
public import OAI.LinearAlgebra.MatrixMultiplication.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# A multiplicative supporting functional

We only need the **monoid** of finite tensors. Minimize a monotone
submultiplicative majorant of the desired growth on one ray. Taking roots
makes the minimizer power-multiplicative; shifting along rays then gives
full multiplicativity. No cancellation or nonvanishing assumption is needed.
-/

public section
@[expose] noncomputable section

namespace OAI.MatrixMultiplication.AuxiliarySeparation
open scoped NNReal

section
variable {S : Type*} [CommMonoid S] [Preorder S] [MulLeftMono S]

structure Bound (t : S) (r : ℝ≥0) (f : S → ℝ≥0) : Prop where
  mono : Monotone f
  mul (x y) : f (x * y) ≤ f x * f y
  pow (n : ℕ) : r^n ≤ f (t^n)

theorem supporting (t : S) (r : ℝ≥0) (F : S → ℝ≥0) (one : F 1 ≤ 1)
    (B : Bound t r F) : ∃ f : S →*o ℝ≥0, f ≤ F ∧ r ≤ f t := by
  -- Take the pointwise infimum along a chain. Directedness lets us
  -- estimate both factors using the same member of the chain.
  obtain ⟨f, hf, h, min⟩ := zorn_ge_nonempty₀ {f | Bound t r f} (by
    intro c hc chain g hg
    have : Nonempty c := ⟨g, hg⟩
    refine ⟨fun x => ⨅ i : c, i.val x, ⟨?_, ?_, ?_⟩, fun h hh x => ciInf_le' _ (⟨h, hh⟩ : c)⟩
    · exact fun _ _ e => ciInf_mono (OrderBot.bddBelow _) fun i => (hc i.property).mono e
    · intro x y
      apply NNReal.le_iInf_mul_iInf; intro i j
      obtain ⟨k, hk, p, q⟩ := chain.directedOn _ i.property _ j.property
      exact ciInf_le_of_le' (⟨k, hk⟩ : c) (((hc hk).mul x y).trans (mul_le_mul' (p x) (q y)))
    · exact fun n => le_ciInf fun i => (hc i.property).pow n)
    F B
  have unit : f 1 = 1 := le_antisymm ((hf 1).trans one) (by simpa using h.pow 0)
  have sub (x : S) (n : ℕ) : f (x^n) ≤ f x ^ n := by
    induction n with
    | zero => simp [unit]
    | succ n ih => rw [pow_succ, pow_succ]; exact (h.mul _ _).trans (mul_le_mul' ih le_rfl)

  -- Taking nth roots after restricting to nth powers preserves the bound on the ray.
  have powers (x : S) (n : ℕ) : f (x^n) = f x ^ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [unit]
    let g y := f (y^n) ^ (n : ℝ)⁻¹
    have eq (y) : g y ^ n = f (y^n) := NNReal.rpow_inv_natCast_pow _ hn
    apply le_antisymm (sub x n)
    rw [← eq]
    refine pow_le_pow_left' (min (y := g) ⟨fun _ _ p => ?_, ?_, ?_⟩ ?_ x) _
    all_goals
      repeat intro
      apply le_of_pow_le_pow_left₀ hn zero_le
      simp only [mul_pow, eq, ← pow_mul]
    · exact h.mono (pow_le_pow_left' p _)
    · exact h.mul _ _
    · exact h.pow _
    · exact sub _ _

  -- If the lower bound persists after multiplication by powers of a,
  -- the infimum over normalized shifts is another candidate for the minimum.
  have shift (a : S) (p : ∀ n k : ℕ, r^n * f (a^k) ≤ f (t^n * a^k))
      (x : S) : f (x * a) = f x * f a := by
    apply le_antisymm (h.mul _ _)
    rcases eq_zero_or_pos (f a) with e | e
    · simp [e]
    let g y := ⨅ n : ℕ, f (y * a^n) / f a ^ n
    have low : f ≤ g := by
      apply min
      · refine ⟨?_, ?_, ?_⟩
        · exact fun _ _ q => ciInf_mono (OrderBot.bddBelow _) fun n =>
            div_le_div_of_nonneg_right (h.mono (mul_le_mul' q le_rfl)) zero_le
        · intro y z
          apply NNReal.le_iInf_mul_iInf; intro n m
          apply ciInf_le_of_le' (n + m)
          rw [div_mul_div_comm, pow_add, pow_add, mul_mul_mul_comm]
          exact div_le_div_of_nonneg_right (h.mul _ _) zero_le
        · intro n; apply le_ciInf; intro k
          rw [le_div_iff₀ (pow_pos e k), ← powers]
          exact p _ _
      · intro y; exact ciInf_le_of_le' 0 (by simp)
    simpa using (le_div_iff₀ (pow_pos e 1)).mp ((low x).trans (ciInf_le' _ 1))

  -- First shift by powers of t, then by arbitrary elements.
  refine ⟨⟨⟨⟨f, unit⟩, ?_⟩, h.mono⟩, hf, by simpa using! h.pow 1⟩
  intro x y
  apply shift
  intro i j
  rw [mul_comm (t^i), shift (t^i) ?_, mul_comm]
  · exact mul_le_mul' le_rfl (h.pow i)
  intro n k; rw [← pow_mul, ← pow_add, powers _ (n + i * k), pow_add, powers]
  exact mul_le_mul' ((h.pow n).trans_eq (powers _ _)) le_rfl

end

/-! ## Symmetric characters of the tensor monoid -/

open Foundation Tensor TensorMonoid

def dot (m : ℕ) : Tensor ℤ Unit (Fin m) (Fin m) :=
  fun _ i j => if i = j then 1 else 0

/-- Lift a permutation of the axes. Units and products are preserved
by reduction on representatives. -/
local macro "permute_axes " F:term : term => `({
    toFun := ($F).antisymmetrization
    monotone' := ($F).antisymmetrization.monotone
    map_one' := rfl
    map_mul' := Quotient.ind₂ fun _ _ => rfl })

def cycle : TensorClass ℤ →*o TensorClass ℤ :=
  let F : Presentation ℤ →o Presentation ℤ := ⟨fun A => rep (fun y z x => A.t x y z), by
    rintro T S ⟨a, b, c, e⟩
    refine ⟨b, c, a, ?_⟩
    funext y z x
    simp only [rep, e, restrict, Fintype.sum_prod_type,
      mul_comm, mul_left_comm, mul_assoc]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := S.X))]⟩
  permute_axes F

def swap : TensorClass ℤ →*o TensorClass ℤ :=
  let F : Presentation ℤ →o Presentation ℤ := ⟨fun A => rep (fun x z y => A.t x y z), by
    rintro T S ⟨a, b, c, e⟩
    refine ⟨a, c, b, ?_⟩
    funext x z y
    simp only [rep, e, restrict, Fintype.sum_prod_type,
      mul_comm, mul_assoc]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := S.Y))]⟩
  permute_axes F

/-- Normalization on a single dot product is enough. The polynomial
bound on diagonals is just to dispose of subexponential overheads. -/
structure Character where
  f : TensorClass ℤ →*o ℝ≥0
  p : ℝ
  pos : 0 ≤ p
  small (n : ℕ) : f (diag n) ≤ (n : ℝ≥0)^p
  two : f (classOf (dot 2)) = 2
  sym12 (x) : f (swap (cycle x)) = f x
  sym23 (x) : f (swap x) = f x

namespace Character

variable {X Y Z U V W : Type} (χ : Character)
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]

variable (T : Tensor ℤ X Y Z) (S : Tensor ℤ U V W)

def value := χ.f (classOf T)

theorem mul :
    χ.value (product T S) = χ.value T * χ.value S := map_mul χ.f (classOf T) (classOf S)

variable {S} in
theorem pull (f : U → X) (g : V → Y) (h : W → Z)
    (e : ∀ x y z, S x y z = T (f x) (g y) (h z) := by intros; rfl) :
    χ.value S ≤ χ.value T :=
  χ.f.monotone' (select T f g h e)

theorem class_word {n : ℕ} (B : Fin n → Tensor ℤ X Y Z) :
    classOf (word B) = ∏ i, classOf (B i) := by
  induction n with
  | zero =>
    rw [Fin.prod_univ_zero]
    relabel (Equiv.ofUnique _ Unit); rfl
  | succ n ih =>
    rw [Fin.prod_univ_succ, ← ih]
    relabel (Fin.consEquiv (fun _ : Fin (n + 1) => _)).symm
    simp only [word, Fin.prod_univ_succ]; rfl

theorem pow (n : ℕ) : χ.value (power T n) = χ.value T ^ n := by
  simp [value, power, class_word]

end Character

/-- A putative violation gives a normalized, symmetric character
whose diagonal growth exponent is strictly less than 4 / 3. -/
theorem witness (h : 9 / 4 < exactRankExponent ℤ) :
    ∃ χ : Character, χ.p * 3 < 4 := by
  let r := (2 : ℝ≥0)^exactRankExponent ℤ
  let a := dot 2
  let D := classOf a
  -- Matrix multiplication is a product of three cyclic dot products.
  -- In the nth power the row, column and inner indices are binary words.
  let T := product a (product (fun y z x => a x y z) (fun z x y => a x y z))
  obtain ⟨f, hf, e⟩ := supporting (D * (cycle D * cycle (cycle D))) r (fun x => rank x)
    (by exact_mod_cast rank_le (K := ℤ) (map_one diag).symm.le) ⟨
    fun _ _ h => Nat.cast_le.mpr (rank_le (h.trans (le_rank _))), by
      intro x y
      exact_mod_cast rank_le ((mul_le_mul' (le_rank x) (le_rank y)).trans_eq (map_mul diag _ _).symm), by
        intro n
        let e : Fin (2^n) ≃ (Fin n → Fin 2) := Fintype.equivOfCardEq (by simp)
        have l : classOf (matrixTensor (K := ℤ) (2^n)) ≤ classOf (power T n) := by
          refine select (power T n) (fun x i => ((), e x.2 i, e x.1 i))
            (fun y i => (e y.2 i, e y.1 i, ()))
            (fun z i => (e z.1 i, (), e z.2 i)) ?_
          intro x y z
          simp only [one_mul, power, word, product, dot, matrixTensor, T, a, Fintype.prod_boole,
            ite_zero_mul_ite_zero, forall_and, ← funext_iff, e.injective.eq_iff, and_left_comm]
        simp [power, Character.class_word] at l
        apply le_trans _ (Nat.cast_le.mpr (rank_le (l.trans (le_rank _))))
        rw [← NNReal.coe_le_coe]
        simpa [exactMatrixRank, r, Real.rpow_pow_comm zero_le_two] using
          rank_pow (K := ℤ) (one_le_pow₀ one_le_two : 1 ≤ 2^n)⟩
  -- Multiply over the six permutations of the axes.
  let F := f * (f.comp cycle * f.comp (cycle.comp cycle))
  let G := F * F.comp swap
  have gap : r^2 ≤ G D := by
    have sd : swap D = D := by relabel (.refl _); grind [dot]
    change _ ≤ F D * F (swap D)
    rw [sd, ← sq]
    exact pow_le_pow_left' (by simpa [F] using e) _
  -- Normalize the binary dot product to 2. Since its unnormalized value
  -- exceeds 2^(9 / 2), the normalizing power is strictly less than 2 / 9.
  obtain ⟨s, ⟨hs, hs'⟩, eq⟩ : ∃ s ∈ Set.Ioo (0 : ℝ) (2 / 9), G D ^ s = 2 := by
    have a : 0 < G D := lt_of_lt_of_le (by positivity) gap
    refine intermediate_value_Ioo (f := (G D ^ ·)) (by norm_num)
      (fun _ _ => Filter.Tendsto.nnrpow tendsto_const_nhds continuousWithinAt_id (.inl a.ne'))
      ⟨by norm_num, ?_⟩
    refine lt_of_lt_of_le ?_ (NNReal.rpow_le_rpow gap (by norm_num))
    unfold r
    rw [← NNReal.rpow_mul_natCast, ← NNReal.rpow_mul]
    simpa using NNReal.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by linarith : 1 < exactRankExponent ℤ * 2 * (2 / 9))
  let R : ℝ≥0 →*o ℝ≥0 := ⟨NNReal.rpowMonoidHom s, NNReal.monotone_rpow_of_nonneg hs.le⟩
  refine ⟨⟨R.comp G, (6 : ℕ) * s, by positivity, ?_, eq, ?_, ?_⟩, by push_cast; linarith⟩
  · intro n
    rw [NNReal.rpow_natCast_mul]
    apply NNReal.monotone_rpow_of_nonneg hs.le (a := G (diag n))
    have q : f (diag n) ≤ n := (hf _).trans (Nat.cast_le.mpr (rank_le le_rfl))
    have d : cycle (diag n) = diag n := by relabel (.refl _); grind [delta]
    have t : swap (diag n) = diag n := by relabel (.refl _); grind [delta]
    simp [G, F, d, t]
    apply le_trans _ (pow_le_pow_left' q _); exact le_of_eq (by ring)
  · refine Quotient.ind fun a => congrArg R ?_
    change G (swap (cycle (classOf a.t))) = G (classOf a.t)
    simp [G, F]; ring!
  · exact Quotient.ind fun a => congrArg R (mul_comm (F (swap _)) (F _))

end OAI.MatrixMultiplication.AuxiliarySeparation
