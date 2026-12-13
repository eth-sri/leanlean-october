module

/- Integral variant of the convolution argument in OpenAI's matrix
multiplication proof, using Sela Navot's adjugate interpolation (Apache 2.0). -/

public import Mathlib.LinearAlgebra.Vandermonde
public import OAI.LinearAlgebra.MatrixMultiplication.AuxiliarySeparation.Character.Existence

/-! # Interpolation over ℤ[X]

Take the interpolation nodes to be **powers of X**. The determinant is then
monic, so even after tensoring many copies the multiplier can be removed by
taking one coefficient, with no division. Only the *total* coefficient
indices on the three legs matter: the overhead is quadratic, not exponential.
-/

public section
@[expose] noncomputable section

namespace OAI.MatrixMultiplication.AuxiliarySeparation
open scoped NNReal
open Foundation Tensor TensorMonoid
open Finset hiding restrict

/-- Keep the last (identically zero) output coordinate for uniform indexing. -/
def convolution (a b : ℕ) : Tensor ℤ (Fin a) (Fin b) (Fin (a + b)) :=
  fun i j k => if i.val + j.val = k.val then 1 else 0

variable {X Y Z : Type} {m : ℕ}

namespace Character
variable (χ : Character)

section
open Polynomial

/-- The extra coordinate costs at most one more interpolation node. -/
theorem conv_le (a b : ℕ) : χ.value (convolution a b) ≤ χ.f (diag (a + b)) := by
  let m := a + b
  let v (r : Fin m) := (X : ℤ[X]) ^ r.val
  let M := Matrix.vandermonde v
  have monic : M.det.Monic := by
    rw [Matrix.det_vandermonde]
    refine monic_prod_of_monic _ _ fun i _ => monic_prod_of_monic _ _ fun j hj => ?_
    apply monic_X_pow_sub
    simpa [v] using mem_Ioi.mp hj
  have interp (i : Fin a) (j : Fin b) (k : Fin m) :
      ∑ r, v r ^ i.val * v r ^ j.val * M.adjugate k r =
        M.det * Polynomial.C (convolution a b i j k) := by
    let t : Fin m := ⟨i.val + j.val, by omega⟩
    simpa [Matrix.mul_apply, M, Matrix.vandermonde, Matrix.one_apply, ← pow_add,
      mul_comm, t, convolution, Fin.ext_iff, eq_comm, apply_ite] using
      Matrix.ext_iff.mpr (Matrix.adjugate_mul M) k t
  apply le_of_powers (((M.det.natDegree : ℝ≥0) + 1)^((2 : ℕ) * χ.p)) ((2 : ℕ) * χ.p)
  intro n
  let d := (M.det ^ n).natDegree
  -- Extract coefficient d after taking the product of the n identities.
  -- J indexes both antidiagonals from expanding this coefficient.
  let J := Σ p : ↥(antidiagonal d), ↥(antidiagonal p.val.1)
  rw [← χ.pow]
  refine le_trans (OrderHomClass.mono χ.f ((le_diag _ (Fintype.equivFin (J × (Fin n → Fin m)))).mpr
    ⟨fun r x => (∏ i, v (r.2 i) ^ (x i).val).coeff r.1.2.val.1,
     fun r y => (∏ i, v (r.2 i) ^ (y i).val).coeff r.1.2.val.2,
     fun r z => (∏ i, M.adjugate (z i) (r.2 i)).coeff r.1.1.val.2, ?_⟩)) ?_
  · intro x y z
    have h := Fintype.prod_sum (fun (i : Fin n) (r : Fin m) =>
      v r ^ (x i).val * v r ^ (y i).val * M.adjugate (z i) r)
    simp_rw [interp] at h
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← map_prod] at h
    have u := congrArg (fun P => P.coeff d) h
    rw [coeff_mul_C, (monic.pow n).coeff_natDegree, one_mul] at u
    simpa only [J, prod_mul_distrib, power, word, Fintype.sum_prod_type_right, Fintype.sum_sigma,
      finsetSum_coeff, coeff_mul,
      Finset.sum_mul, ← sum_coe_sort (antidiagonal _)] using! u
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, map_mul, map_pow,
      ← NNReal.mul_rpow, NNReal.rpow_natCast_mul]
    have := χ.pos
    apply mul_le_mul' _ le_rfl
    apply (χ.small _).trans
    gcongr
    norm_cast
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ (d + 1) ?_).trans ?_
    · intro p _; simpa using (Finset.HasAntidiagonal.antidiagonal.fst_le p.property)
    · simp [d, monic.natDegree_pow, ← sq, ← mul_pow]; gcongr; nlinarith

end

/-! ## Separating branches sharing the first leg

Two uses of ordinary convolution suffice: the first imposes the phase
constraint `g + u = h + v`; another, of linear size on tensor powers,
selects zero total weight. This works with integers throughout. -/

variable [Fintype X] [Fintype Y] [Fintype Z]

/-- If every supported term has nonnegative weight, taking just the
zero-weight terms cannot increase a character. -/
theorem filter_le (T : Tensor ℤ X Y Z) (a : X → ℕ) (b : Y → ℕ) (c : Z → ℕ)
    (h : ∀ x y z, T x y z ≠ 0 → c z ≤ a x + b y) :
    χ.value (fun x y z => if c z = a x + b y then T x y z else 0) ≤ χ.value T := by
  -- In a power it suffices to check the equality of the total weights:
  -- all summands of the difference are nonnegative on the support.
  let L := univ.sup a + univ.sup b + univ.sup c
  apply le_of_powers ((2 * (L + 1 : ℝ≥0))^χ.p) χ.p
  intro n
  let r := n * L + 1
  have bd {U : Type} [Fintype U] (f : U → ℕ) (q : univ.sup f ≤ L) (x : Fin n → U) :
      ∑ i, f (x i) < r := by
    apply Nat.lt_succ_of_le
    simpa using sum_le_card_nsmul univ (fun i => f (x i)) L fun _ _ => (le_sup (mem_univ _)).trans q
  rw [← χ.pow]
  refine (χ.pull (product (power T n) (convolution r r))
    (fun x => (x, ⟨_, bd a (by omega) x⟩))
    (fun y => (y, ⟨_, bd b (by omega) y⟩))
    (fun z => (z, ⟨_, (bd c (by omega) z).trans_le (Nat.le_add_right _ r)⟩)) ?_).trans ?_
  · intro x y z
    simp only [power, word, Fintype.prod_ite_zero, product, convolution, mul_ite,
      mul_one, mul_zero, ← sum_add_distrib]
    by_cases p : ∏ i, T (x i) (y i) (z i) = 0
    · simp [p]
    have e := sum_eq_sum_iff_of_le (s := univ) fun i hi =>
      h (x i) (y i) (z i) (prod_ne_zero_iff.mp p i hi)
    simp at e
    simp only [← e, eq_comm]
  · rw [χ.mul, χ.pow, ← NNReal.mul_rpow, mul_comm]
    apply mul_le_mul' _ le_rfl
    apply ((χ.conv_le r r).trans (χ.small _)).trans
    have := χ.pos
    gcongr
    unfold r; norm_cast; nlinarith

/-- On the convolution support the weight is the square `(g - h)²`. -/
private lemma square {g h u v : ℕ} (eq : g + u = h + v) :
    h^2 + 2 * h * v ≤ g^2 + 2 * h * u ∧
    (h^2 + 2 * h * v = g^2 + 2 * h * u ↔ g = h ∧ u = v) := by
  rcases eq_or_ne g h with rfl | t
  · simp_all
  simp [t]
  constructor <;> nlinarith [sq_pos_of_ne_zero (by omega : (g : ℤ) - h ≠ 0)]

/-- `S` contains `m` copies of `T` with disjoint second and third legs. -/
theorem separate {U V W : Type} [Fintype U] [Fintype V] [Fintype W]
    (hm : 0 < m) (S : Tensor ℤ U V W) (T : Tensor ℤ X Y Z)
    (a : Fin m → X → U) (b : Fin m → Y → V) (c : Fin m → Z → W)
    (on : ∀ i x y z, S (a i x) (b i y) (c i z) = T x y z)
    (off : ∀ i j l x y z, S (a i x) (b j y) (c l z) ≠ 0 → j = l) :
    m * χ.value T ≤ 2 * χ.f (diag 2) * χ.value S := by
  -- The largest binary cube fitting into the tags has size at least m / 2.
  obtain ⟨n, hn, l⟩ := exists_nat_pow_near hm Nat.one_lt_two
  obtain ⟨e⟩ : Nonempty ((Fin n → Fin 2) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  rw [pow_succ'] at l
  refine (mul_le_mul' (show (m : ℝ≥0) ≤ 2 * 2^n by exact_mod_cast l.le) le_rfl).trans ?_
  rw [mul_assoc, mul_assoc, mul_comm (2^n : ℝ≥0)]
  apply mul_le_mul' le_rfl
  rw [← show χ.value (dot 2) = 2 from χ.two, ← χ.pow]
  refine (mul_le_mul' le_rfl (χ.pull (dot m) (fun _ => ()) e e ?_)).trans ?_
  · simp [power, word, dot, Fintype.prod_boole, ← funext_iff]

  -- Restrict S ⊗ convolution(m, m) and take a zero-weight slice to get
  -- delta(m) ⊗ T ⊗ dot(m). Cancel delta(m) against the interpolation bound.
  let A := product S (convolution m m)
  let f (x : Fin m × X × Unit) := (a x.1 x.2.1, x.1)
  let g (y : Fin m × Y × Fin m) := (b y.1 y.2.1, y.2.2)
  let k (z : Fin m × Z × Fin m) := (c z.1 z.2.1,
    (⟨z.1.val + z.2.2.val, by omega⟩ : Fin (m + m)))
  have p := χ.filter_le (fun x y z => A (f x) (g y) (k z)) (fun x => x.1.val^2)
    (fun y => 2 * y.1.val * y.2.2.val) (fun z => z.1.val^2 + 2 * z.1.val * z.2.2.val) (by
      intro x y z he
      have q := @square x.1 z.1 y.2.2 z.2.2
      grind [product, convolution])
  let u (_ : Unit) : Fin m := ⟨0, hm⟩
  have pos : χ.f 1 ≤ χ.value (delta (Fin m)) := χ.pull (delta (Fin m)) u u u
  rw [map_one] at pos
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le pos)
  rw [← χ.mul, ← χ.mul]
  refine (le_of_eq ?_).trans (p.trans ((χ.pull A f g k).trans ?_))
  · apply congrArg χ.value
    funext x y z
    have q := @square x.1 z.1 y.2.2 z.2.2
    grind [delta, product, dot, convolution, Fin.ext_iff]
  · rw [χ.mul, mul_comm, ← mul_assoc]
    apply mul_le_mul' _ le_rfl
    simpa only [← mul_two, map_mul] using! χ.conv_le m m

/-! ## The tag inequality without entropy limits

In a tensor power, group the words by their multiplicities. Within a group,
all tensors agree up to a permutation of the factors, so the separation
estimate applies to the whole group. There are polynomially many groups.
-/

/-- Blocks with triangular support between the second and third legs.
Keep only the terms with equal tags, then separate the resulting copies. -/
theorem triangular (S : Tensor ℤ X (Fin m × Y) (Fin m × Z))
    (h : ∀ x y z, S x y z ≠ 0 → z.1.val ≤ y.1.val) :
    ∑ i, χ.value (fun x y z => S x (i, y) (i, z)) ≤ χ.value S := by
  let B i x y z := S x (i, y) (i, z)
  let F x y z := if z.1.val = 0 + y.1.val then S x y z else 0
  refine le_trans (a := ∑ i, χ.value (B i)) (b := χ.value F) ?_
    (χ.filter_le S (fun _ => 0) (fun y => y.1.val) (fun z => z.1.val) (by simpa using h))
  apply le_of_powers (2 * χ.f (diag 2)) m
  intro n
  let counts (w : Fin n → Fin m) a : Fin (n + 1) :=
    ⟨Fintype.card {i // w i = a}, by simpa using Fintype.card_subtype_le (fun i => w i = a)⟩
  let T w := word (n := n) (B ∘ w)
  let cost := 2 * χ.f (diag 2) * χ.value F^n
  have group t :
      ∑ w : {w // counts w = t}, χ.value (T w.val) ≤ cost := by
    let I := {w // counts w = t}
    rcases isEmpty_or_nonempty I with h | hw
    · simp [I]
    obtain ⟨w, _, hw'⟩ := exists_max_image univ (fun u : I => χ.value (T u.val)) univ_nonempty
    let e := (Fintype.equivFin I).symm
    -- For each letter, match its occurrences in u to its occurrences in w.
    let σ (u : I) := Equiv.ofFiberEquiv (f := u.val) (g := w.val) fun j =>
      Fintype.equivOfCardEq (congrArg Fin.val (congrFun (u.property.trans w.property.symm) j))
    apply (sum_le_card_nsmul univ _ _ hw').trans
    rw [card_univ, nsmul_eq_mul]
    unfold cost
    rw [← χ.pow]
    refine χ.separate Fintype.card_pos _ _ (fun i x => x ∘ σ (e i))
      (fun i y j => ((e i).val j, y (σ (e i) j))) (fun i z j => ((e i).val j, z (σ (e i) j))) ?_ ?_
    · intro i x y z
      simpa only [σ, Equiv.ofFiberEquiv_map, power, word, T, B, F,
        zero_add, ite_true, Function.comp_apply] using!
        (σ (e i)).prod_comp (fun j => B (w.val j) (x j) (y j) (z j))
    · intro i j l x y z ne
      simp [power, word, F, prod_ne_zero_iff] at ne
      exact e.injective (Subtype.ext (funext fun k => Fin.ext (ne k).1.symm))
  rw [show (∑ i, χ.value (B i))^n = ∑ w, χ.value (T w) by
    simpa [value, T, class_word] using
      Fintype.prod_sum (fun _ : Fin n => fun i => χ.value (B i)), ← Fintype.sum_fiberwise counts]
  simpa [NNReal.rpow_natCast, cost, mul_left_comm, mul_assoc] using
    sum_le_card_nsmul univ _ cost fun t _ => group t

/-! ## Triangular blocks of convolution

Each diagonal block may use different pullbacks in all three coordinates.
We may therefore allow duplicate coordinates to give the blocks equal sizes.
-/

def P (a b : ℕ) : ℝ := χ.value (convolution a b)

theorem symmetry (a b : ℕ) : χ.P a b = χ.P b a := by
  unfold P value
  rw [← χ.sym12 (classOf (convolution b a))]
  congr 2
  apply reindex (.refl _) (.refl _) (finCongr (add_comm a b))
  intros; simp [convolution, add_comm]

/-- The left and right intervals give two translated copies, and the
middle interval one more, with the last two legs exchanged. -/
theorem triple (a : ℕ) : 3 * χ.P a a ≤ χ.P a (4 * a - 1) := by
  unfold P
  norm_cast
  let d (i : Fin 3) := if i = 0 then 0 else 3 * a - 1
  let f (y : Fin 3 × Fin (a + a)) : Fin (4 * a - 1) :=
    ⟨if y.1 = 2 then a + y.2.val else d y.1 + min y.2.val (a - 1), by grind⟩
  let g (z : Fin 3 × Fin (a + a)) : Fin (a + (4 * a - 1)) :=
    ⟨if z.1 = 2 then (2 * a - 1) + min z.2.val (a - 1) else d z.1 + z.2.val, by grind⟩
  let S x y z := convolution a (4 * a - 1) x (f y) (g z)
  refine le_trans ?_ ((χ.triangular S (by grind [convolution])).trans (χ.pull _ id f g))
  refine le_trans (b := ∑ _ : Fin 3, χ.value (convolution a a)) (by simp) (sum_le_sum fun i _ => ?_)
  by_cases hi : i = 2
  · refine (χ.sym23 (classOf (convolution a a))).symm.le.trans ?_
    refine χ.pull _ Fin.rev id (Fin.castLE (by omega)) ?_
    grind [convolution]

  · refine χ.pull _ id (Fin.castLE (by omega)) id ?_
    grind [convolution]

/-- On two copies of polynomial multiplication, use the quotient `(A, B) ↦ A + X B`
and kernel `C ↦ (-X C, C)` on the second input and on the output. -/
private lemma diff (a e : ℕ) :
    χ.P a (e + 3) - χ.P a (e + 2) ≤ χ.P a (e + 2) - χ.P a (e + 1) := by
  rw [sub_le_sub_iff, ← two_mul, add_comm]
  unfold P
  norm_cast
  let add (x : Fin a) (y : Fin (e + 2)) : Fin (a + (e + 2)) := ⟨x.val + y.val, by omega⟩
  let T := product (dot 2) (convolution a (e + 2))
  let c (y : Fin (e + 3)) : Fin (e + 1) := ⟨min y.val e, by omega⟩
  let q (y : Fin (e + 3)) : Fin 2 × Fin (e + 2) :=
    (if y.val < e + 2 then 0 else 1, ⟨min y.val (e + 1), by omega⟩)
  let g (z : Fin 2 × Fin (a + (e + 3))) (t : Fin 2 × Fin (a + (e + 2))) : ℤ :=
    if z.1 = 0 then (if t.1 = 1 ∧ t.2.val = z.2.val then 1 else 0)
    else (if t.1.val + t.2.val = z.2.val then 1 else 0)
  let S x (y : Fin 2 × Fin (e + 3)) z :=
    if y.1 = 0 then g z (1, add x (c y.2).castSucc) - g z (0, add x (c y.2).succ)
      else g z ((q y.2).1, add x (q y.2).2)
  have low : χ.value S ≤ χ.value T := by
    let f (y : Fin 2 × Fin (e + 3)) u : ℤ :=
      if y.1 = 0 then (if u = (1, (c y.2).castSucc) then 1 else 0) -
        (if u = (0, (c y.2).succ) then 1 else 0) else (if u = q y.2 then 1 else 0)
    have formula x y z : T ((), x) y z = if z = (y.1, add x y.2) then 1 else 0 := by
      grind [product, dot, convolution, Fin.ext_iff]
    refine χ.f.monotone' ⟨fun x u => if u = ((), x) then 1 else 0, f, g, ?_⟩
    funext x y z
    unfold rep restrict
    rw [Fintype.sum_prod_type]
    simp [ite_mul, sum_ite_irrel]
    rw [Fintype.sum_prod_type]
    by_cases h : y.1 = 0 <;> simp [formula, S, f, h, mul_ite, sub_mul, ite_mul, sum_sub_distrib]
  have h := χ.triangular S (by grind)
  rw [Fin.sum_univ_two] at h
  refine (add_le_add ?_ ?_).trans (h.trans (low.trans_eq ?_))
  · refine χ.pull _ id (Fin.castLE (by omega)) (Fin.castLE (by omega)) ?_
    grind [convolution]
  · refine χ.pull _ id id id ?_
    grind [convolution]
  · rw [χ.mul, show χ.value (dot 2) = 2 from χ.two]

/-- The first difference at the diagonal bounds the average difference
out to the triple-copy construction. Here the diagonal size is `k + 1`. -/
private theorem tangent (k : ℕ) :
    2 * χ.P (k + 1) (k + 1) ≤ (3 * (k : ℝ) + 2) * (χ.P (k + 1) (k + 2) - χ.P (k + 1) (k + 1)) := by
  let n := k + 1
  have d : Antitone (fun j => χ.P n (k + (j + 1) + 1) - χ.P n (k + j + 1)) :=
    antitone_nat_of_succ_le fun i => χ.diff n (k + i)
  have e := sum_le_card_nsmul (range (3 * k + 2)) _ _ fun i _ => d (Nat.zero_le i)
  simp [sum_range_sub (fun j => χ.P n (k + j + 1)), nsmul_eq_mul,
    show k + (3 * k + 2) + 1 = 4 * n - 1 by omega] at e
  linarith! [χ.triple n]

/-- Consecutive tangent bounds give a multiplicative recurrence; cubing
its rational factor suffices to compare with `n⁴`. -/
private theorem growth (k : ℕ) : ((k : ℝ) + 1)^4 ≤ χ.P (k + 1) (k + 1) ^ 3 := by
  induction k with
  | zero =>
    let u (_ : Unit) : Fin 1 := 0
    have w : χ.f 1 ≤ χ.value (convolution 1 1) := χ.pull (convolution 1 1) u u (fun _ : Unit => 0)
    simpa [P] using NNReal.coe_le_coe.mpr (pow_le_pow_left' w 3)
  | succ k ih =>
    have a := χ.tangent (k + 1)
    have b := χ.diff (k + 2) k
    rw [χ.symmetry (k + 2) (k + 1)] at b
    push_cast at a ⊢
    let t := 3 * (k : ℝ) + 2
    have inc : (t + 2) * (t + 3) * χ.P (k + 1) (k + 1) ≤ (t + 1) * t * χ.P (k + 2) (k + 2) := by
      linear_combination t * a + t * (t + 3) * b + (t + 3) * χ.tangent k
    apply le_of_mul_le_mul_left _ (show 0 < ((t + 1) * t)^3 by positivity)
    have c := pow_le_pow_left₀ (by unfold P; positivity) inc 3
    linear_combination (norm := (rw [← neg_nonneg]; unfold t; ring_nf; positivity))
      c + ((t + 2) * (t + 3))^3 * ih

theorem diagonal : 4 ≤ χ.p * 3 := by
  apply rpow_exponent_le_of_nat_bound (C := 2^(χ.p * 3))
  intro n hn
  have h : χ.P n n ≤ (2 * n : ℝ)^χ.p := by
    simpa [P, two_mul] using NNReal.coe_le_coe.mpr ((χ.conv_le n n).trans (χ.small _))
  rw [← Real.mul_rpow zero_le_two (by positivity), Real.rpow_ofNat,
    Real.rpow_mul (by positivity), Real.rpow_ofNat]
  cases n with
  | zero => omega
  | succ k =>
    push_cast at h ⊢
    exact (χ.growth k).trans (pow_le_pow_left₀ (NNReal.coe_nonneg _) h _)

end Character

/-- The exact integer coefficient exponent, with no change of base ring. -/
theorem Integral.exactRankExponent_int_le_nine_quarters : exactRankExponent ℤ ≤ 9 / 4 := by
  by_contra! h
  obtain ⟨χ, p⟩ := witness h
  exact p.not_ge χ.diagonal

end OAI.MatrixMultiplication.AuxiliarySeparation
