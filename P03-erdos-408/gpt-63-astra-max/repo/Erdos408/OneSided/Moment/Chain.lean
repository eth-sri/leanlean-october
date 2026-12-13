module

public import Mathlib.Algebra.BigOperators.Intervals
public import Erdos408.OneSided.Moment.PathExpansion.Average
public import Erdos408.OneSided.Moment.PathExpansion.Hermitian
public import Erdos408.OneSided.Memory.Ghost
public import Erdos408.OneSided.Memory.Partition

/-!
# The primewise identity

PD §4 (`mem:prime-factor`, `mem:orphan-identity`, `mem:prefix`, `mem:suffix`;
`blueprint/one_sided_type_ii.md` §5.5, M1). Fix a prime `p` and a path of visits
`j = 0, …, N` with lines `L_j ∈ {0, …, p}` (the lines `[z_j]_p`), damping defects
`η'_j = 1 - q_j`, and the set `A` of visits where `p` is active. Averaged over a uniform
line `ℓ ∈ {0, …, p}`, the factor of `p` is
`E = (p + 1)⁻¹ ∑_ℓ ∏_{j ∈ A} [ℓ = L_j] ∏_{j ∉ A} (1 - η'_j [ℓ = L_j])`.

* `primeFactor_eq_orphan`: with `A = ∅`,
  `E = b' + (p + 1)⁻¹ ∑_{a < c} η'_a η'_c [L_a = L_c] ∏_{a < j < c} (1 - η'_j [L_j = L_a])`,
  where `b' = 1 - (p + 1)⁻¹ ∑_j η'_j`. Expand the product over subsets. The empty and
  singleton subsets give `b'`. A larger subset is grouped by its first and last element
  `a < c`, and summing its internal part gives the product.
* `primeFactor_eq_active`: with `A ≠ ∅` and all active lines equal to `L*`,
  `E = (p + 1)⁻¹ ∏_{j ∉ A} (1 - η'_j [L_j = L*])`. If two active lines differ, `E = 0`.
* `prod_one_sub_eq_prefix`: the finite telescoping identity
  `∏_{j < a} (1 - x_j) = 1 - ∑_{h < a} x_h ∏_{h < j < a} (1 - x_j)`, which attaches at most
  one ghost to each end of an active interval.
-/

@[expose] public noncomputable section

namespace Erdos408.OneSided

section
open Finset

/-- The averaged factor of one prime: `(p + 1)⁻¹ ∑_ℓ ∏_{j ∈ A} [ℓ = L_j] ∏_{j ∉ A}
(1 - η'_j [ℓ = L_j])`, over visits `j ∈ range (N + 1)`. -/
noncomputable def primeFactor (p N : ℕ) (L : ℕ → ℕ) (η' : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ((p : ℝ) + 1)⁻¹ * ∑ ℓ ∈ range <| p + 1,
    (∏ j ∈ A, if ℓ = L j then (1 : ℝ) else 0) *
      ∏ j ∈ range (N + 1) |>.filter (· ∉ A), (1 - η' j * if ℓ = L j then 1 else 0)

end

/-!
# The path expansion of the line average

Step S1 of the memory argument (`blueprint/one_sided_type_ii.md` §11). At a real root, the
lines enter the root moment only in two ways: through the validity of states (list primes
must hit) and through the damping `q^{(ω - KM)/2}` at each end of each edge. Write
`𝒜_ℓ(s, s') = A⁰(s, s') d_ℓ(z) d_ℓ(z')`, where `A⁰` is the line-free operator: the edge
operator of `freeRootModel`, where every prime divides, at `q = 1`. The kernel `A⁰` is
Hermitian: reversing an edge negates `t`, swaps the last-slot products, and conjugates the
arc integral. Expanding `(𝒜𝒜ᴴ)^R` into paths `s₀, …, s_N`, `N = 2R`, the line-dependent
factor of a path is `∏_j [valid_ℓ(s_j)] q_j^{ω_ℓ(z_j) - KM}`. Here `q_0 = q_N = √q` and
`q_j = q` otherwise. This factor is `∏_p ∏_j λ_{p,j}(ℓ_p)`, with `λ_{p,j}(ℓ) = [ℓ = [z_j]_p]`
when `p` is active at `j` and `1 - η'_j [ℓ = [z_j]_p]` otherwise; its factor at `p` is
`lineFactor`. This is the expansion at fixed lines, `rootMoment_eq_sum_lineFactor`. Since the
lines are independent and uniform, the average factors over the band primes into
`primeFactor`s (`lineAverage_rootMoment_eq`).

The generic pieces are in `PathExpansion/`: the path expansion of matrix powers and the
restriction along an injection (`Paths.lean`), the Hermitian row operation and the damping
factorization (`Hermitian.lean`), and averages of products over the lines (`Average.lean`).
The edge factorization is `rootModel_edgeOp_eq`, and the line weights along a path give the
line factors in `prod_lineWeight_eq`.
-/

section
open Finset Real
open scoped Matrix
variable {K : ℕ}

/-- The line-free model at a real root: the positions of `rootModel`, with every prime
dividing. -/
def freeRootModel (d : Data K) (Y d₀ u v r : ℝ) : PosModel where
  Pos := ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)
  det z z' := z.1.1 * z'.1.2 - z.1.2 * z'.1.1
  FirstDvd _ _ := True
  ratio z := tau r (complement z.1) / tau r z.1

/-- The damping defect `η'_j = 1 - q_j`, with `q_j = √q` at the ends `j = 0, N` and `q` in
between. -/
def dampDefect (q : ℝ) (N j : ℕ) : ℝ := if j = 0 ∨ j = N then 1 - Real.sqrt q else 1 - q

/-- The line-free weight `∏_{j < N} A⁰(s_j, s_{j+1})` of a path. -/
def pathWeight (A₀ x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) {N : ℕ}
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) : ℂ :=
  ∏ j : Fin N, (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ (path j.castSucc) (path j.succ)

/-- The visits where the prime `p` is in the active lists. -/
def activeSet {M : PosModel} {x : ℝ} {d : Data K} {N : ℕ} (p : ℕ)
    (path : Fin (N + 1) → M.State x d) : Finset ℕ :=
  (univ.filter fun j : Fin <| N + 1 => ∃ i h, (path j).1.2 i h = p).map Fin.valEmbedding

section
variable {d : Data K} {Y d₀ u v r x : ℝ} {N : ℕ}

/-- The lines `[z_j]_p` along a path, extended by `0` past the end. -/
def pathLines (p : ℕ)
    (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) (j : ℕ) : ℕ :=
  if h : j < N + 1 then lineOf p (path ⟨j, h⟩).1.1.1 else 0

variable (q : ℝ) (p : ℕ) (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d)

/-- The factor `λ_p(ℓ)` of the prime `p` along a path at the line `ℓ`:
`∏_{j active} [ℓ = [z_j]_p] ∏_{j inactive} (1 - η'_j [ℓ = [z_j]_p])`, over the visits
`j = 0, …, N`. Its average over `ℓ ∈ {0, …, p}` is `primeFactor`. -/
def lineFactor (l : ℕ) : ℝ :=
  (∏ j ∈ activeSet p path, if l = pathLines p path j then 1 else 0) *
    ∏ j ∈ range (N + 1) |>.filter (· ∉ activeSet p path),
      (1 - dampDefect q N j * if l = pathLines p path j then 1 else 0)

/-- `primeFactor` is the average of `lineFactor` over the lines. -/
theorem primeFactor_eq_sum_lineFactor :
    primeFactor p N (pathLines p path) (dampDefect q N) (activeSet p path) =
      ((p : ℝ) + 1)⁻¹ * ∑ l ∈ range <| p + 1, lineFactor q p path l :=
  rfl

end

/-! ### The root states among the line-free states -/

section Root
variable {d : Data K} {Y d₀ u v r x : ℝ}

section
variable (ℓ : ℕ → ℕ)

/-- A line-free state is a state of `rootModel` at the lines `ℓ` when its list primes all hit:
`[z]_p = ℓ_p`. -/
def RootValid (s : freeRootModel d Y d₀ u v r |>.State x d) : Prop :=
  ∀ i h, lineOf (s.1.2 i h) s.1.1.1 = ℓ (s.1.2 i h)

/-- The inclusion of the states of `rootModel` into the line-free states. -/
def toFree (s : rootModel d Y d₀ u v r ℓ |>.State x d) :
    freeRootModel d Y d₀ u v r |>.State x d :=
  ⟨s.1, by
    classical
    exact mem_filter.2 ⟨mem_filter.1 s.2 |>.1, fun _ _ => trivial⟩⟩

/-- The inclusion of the root states is injective. -/
theorem toFree_injective :
    Function.Injective <| toFree (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ :=
  fun _ _ h => Subtype.ext <| Subtype.mk.inj h

/-- The image of the root states is the valid line-free states. -/
theorem mem_range_toFree_iff (s : freeRootModel d Y d₀ u v r |>.State x d) :
    s ∈ Set.range (toFree ℓ) ↔ RootValid ℓ s := by
  classical
  constructor
  · rintro ⟨s, rfl⟩
    exact mem_filter.1 s.2 |>.2
  · intro hs
    exact ⟨⟨s.1, mem_filter.2 ⟨mem_filter.1 s.2 |>.1, hs⟩⟩, rfl⟩

end

open scoped Classical in
/-- The validity indicator `[valid_ℓ]` of a line-free state. -/
def validInd (ℓ : ℕ → ℕ) (s : freeRootModel d Y d₀ u v r |>.State x d) : ℂ :=
  if RootValid ℓ s then 1 else 0

open scoped Classical in
/-- The line weight `[valid_ℓ] q^{(ω_ℓ(z) - KM)/2}` of a line-free state. -/
def lineWeight (q : ℝ) (ℓ : ℕ → ℕ) (s : freeRootModel d Y d₀ u v r |>.State x d) : ℂ :=
  if RootValid ℓ s then
    ((q ^ (((rootModel d Y d₀ u v r ℓ |>.bandCount x d s.1.1 : ℝ) - K * (padCount x + 1)) / 2) :
      ℝ) : ℂ)
  else 0

/-- The inclusion keeps the position and the lists. -/
theorem toFree_val (ℓ : ℕ → ℕ) (s : rootModel d Y d₀ u v r ℓ |>.State x d) :
    (toFree ℓ s).1 = s.1 :=
  rfl

/-- The determinant of the line-free model. -/
theorem freeRootModel_det (z z' : freeRootModel d Y d₀ u v r |>.Pos) :
    (freeRootModel d Y d₀ u v r).det z z' = z.1.1 * z'.1.2 - z.1.2 * z'.1.1 :=
  rfl

section
variable (ℓ : ℕ → ℕ)

/-- The root states are valid. -/
theorem rootValid_toFree (s : rootModel d Y d₀ u v r ℓ |>.State x d) :
    RootValid ℓ <| toFree ℓ s :=
  mem_range_toFree_iff ℓ _ |>.1 ⟨s, rfl⟩

variable (s s' : rootModel d Y d₀ u v r ℓ |>.State x d)

/-- `𝒢` of the root model is the restriction of the line-free `𝒢`. -/
theorem goodOp_toFree :
    (rootModel d Y d₀ u v r ℓ).goodOp x d Y d₀ s s' =
      (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ (toFree ℓ s) (toFree ℓ s') := by
  simp only [PosModel.goodOp, Matrix.diagonal_apply, toFree_injective ℓ |>.eq_iff]
  rfl

/-- `𝒮` of the root model is the restriction of the line-free `𝒮`. -/
theorem symOp_toFree :
    (rootModel d Y d₀ u v r ℓ).symOp x d s s' =
      (freeRootModel d Y d₀ u v r).symOp x d (toFree ℓ s) (toFree ℓ s') :=
  rfl

end

/-- `𝒯` of the root model is the restriction of the line-free `𝒯` at `q = 1`, weighted by the
line weights at both ends. -/
theorem rowOp_toFree {q : ℝ} (hq : 0 < q) (A₀ : ℝ) (ℓ : ℕ → ℕ)
    (s s' : rootModel d Y d₀ u v r ℓ |>.State x d) :
    (rootModel d Y d₀ u v r ℓ).rowOp q A₀ x d Y d₀ s s' =
      (Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).rowOp 1 A₀ x d Y d₀ *
        Matrix.diagonal (lineWeight q ℓ) : Matrix _ _ ℂ) (toFree ℓ s) (toFree ℓ s') := by
  classical
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, PosModel.rowOp_eq_damp _ hq]
  simp only [lineWeight, rootValid_toFree, ite_true, toFree_val]
  congr 2
  simp only [PosModel.rowOp, one_rpow]
  rfl

/-- Permuting the lists within their groups preserves validity. -/
theorem rootValid_iff_of_perm (ℓ : ℕ → ℕ) {s s' : freeRootModel d Y d₀ u v r |>.State x d}
    (hpos : s.1.1 = s'.1.1) (σ : Fin K → Equiv.Perm (Fin <| padCount x + 1))
    (hσ : ∀ i, s'.1.2 i = s.1.2 i ∘ σ i) : RootValid ℓ s' ↔ RootValid ℓ s := by
  simp only [RootValid, ← hpos, hσ, Function.comp_apply]
  exact ⟨fun h i k => by simpa using h i <| σ i |>.symm k, fun h i k => h i <| σ i k⟩

section
variable (q : ℝ) (ℓ : ℕ → ℕ)

/-- The line weights commute with `𝒮`. -/
theorem symOp_mul_lineWeight :
    (freeRootModel d Y d₀ u v r).symOp x d * Matrix.diagonal (lineWeight q ℓ) =
      Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).symOp x d := by
  classical
  ext s s'
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : s.1.1 = s'.1.1 ∧
      ∃ σ : Fin K → Equiv.Perm (Fin <| padCount x + 1), ∀ i, s'.1.2 i = s.1.2 i ∘ σ i
  · obtain ⟨hpos, σ, hσ⟩ := h
    rw [show lineWeight q ℓ s' = lineWeight q ℓ s by
      simp only [lineWeight, rootValid_iff_of_perm ℓ hpos σ hσ, ← hpos], mul_comm]
  · simp only [PosModel.symOp, h, ite_false, zero_mul, mul_zero]

/-- The line weights commute with `𝒢`. -/
theorem goodOp_mul_lineWeight :
    (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ * Matrix.diagonal (lineWeight q ℓ) =
      Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).goodOp x d Y d₀ := by
  simp only [PosModel.goodOp, Matrix.diagonal_mul_diagonal, mul_comm]

/-- The validity indicator is one on the support of the line weights. -/
theorem validInd_mul_lineWeight :
    Matrix.diagonal (validInd (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ) * Matrix.diagonal (lineWeight q ℓ) = Matrix.diagonal (lineWeight q ℓ) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  simp only [validInd, lineWeight]
  split_ifs <;> simp

/-- The validity indicator is one on the support of the line weights, on the right. -/
theorem lineWeight_mul_validInd :
    Matrix.diagonal (lineWeight q ℓ) * Matrix.diagonal (validInd (d := d) (Y := Y) (d₀ := d₀)
      (u := u) (v := v) (r := r) (x := x) ℓ) = Matrix.diagonal (lineWeight q ℓ) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  simp only [validInd, lineWeight]
  split_ifs <;> simp

end

/-- `𝒜_ℓ(s, s') = d_ℓ(z) A⁰(s, s') d_ℓ(z')` on the root states, with `A⁰` the line-free `𝒜`
at `q = 1`. -/
theorem rootModel_edgeOp_eq {q : ℝ} (hq : 0 < q) (A₀ : ℝ) (ℓ : ℕ → ℕ)
    (s s' : rootModel d Y d₀ u v r ℓ |>.State x d) :
    (rootModel d Y d₀ u v r ℓ).edgeOp q A₀ x d Y d₀ s s' =
      (Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ *
        Matrix.diagonal (lineWeight q ℓ) : Matrix _ _ ℂ) (toFree ℓ s) (toFree ℓ s') := by
  have hv : ∀ s : rootModel d Y d₀ u v r ℓ |>.State x d, validInd ℓ (toFree ℓ s) = 1 := fun s => by
    rw [validInd, ite_eq_left <| rootValid_toFree ℓ s]
  have hv₀ : ∀ k ∉ Set.range (toFree (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ), validInd ℓ k = 0 := fun k hk => by
    rw [validInd, ite_eq_right <| mt (mem_range_toFree_iff ℓ k).2 hk]
  -- step: restrict the five factors, with the validity indicator between them
  have hι := toFree_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x) ℓ
  have h₂ := mul_apply_eq_restrict hι hv hv₀ (mul_apply_eq_restrict hι hv hv₀ (goodOp_toFree ℓ) <| symOp_toFree ℓ) <| rowOp_toFree hq A₀ ℓ
  have h₃ := mul_apply_eq_restrict hι hv hv₀ h₂ <| symOp_toFree ℓ
  rw [PosModel.edgeOp, mul_apply_eq_restrict hι hv hv₀ h₃ <| goodOp_toFree ℓ, edge_restrict_eq (goodOp_mul_lineWeight q ℓ)
    (symOp_mul_lineWeight q ℓ) (validInd_mul_lineWeight q ℓ) <| lineWeight_mul_validInd q ℓ]
  rfl

/-! ### The line weights of valid states -/

/-- The inactive hits of a state: the band primes outside the lists with `[z]_p = ℓ_p`. -/
def inactiveHits (ℓ : ℕ → ℕ) (s : (freeRootModel d Y d₀ u v r).State x d) : ℕ :=
  (((bandPrimes x d).filter fun p => ¬∃ i h, s.1.2 i h = p).filter
    fun p => ℓ p = lineOf p s.1.1.1).card

section
variable (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
include hdisj

/-- With disjoint bands, the list primes of a state are `KM` distinct band primes. -/
theorem card_filter_listed (s : (freeRootModel d Y d₀ u v r).State x d) :
    ((bandPrimes x d).filter fun p => ∃ i h, s.1.2 i h = p).card = K * (padCount x + 1) := by
  classical
  have hs := (freeRootModel d Y d₀ u v r).mem_lists s
  -- step: the listed band primes are the union of the groups
  have hunion : ((bandPrimes x d).filter fun p => ∃ i h, s.1.2 i h = p) =
      univ.biUnion fun i => univ.image <| s.1.2 i := by
    ext p
    simp only [bandPrimes, mem_filter, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨fun h => h.2, fun ⟨i, h, hp⟩ => ⟨⟨i, hp ▸ mem_band_of_mem_lists hs i h⟩, i, h, hp⟩⟩
  rw [hunion, card_biUnion fun i _ j _ hij => (hdisj i j hij).mono
    (image_subset_iff.2 fun h _ => mem_band_of_mem_lists hs i h)
    <| image_subset_iff.2 fun h _ => mem_band_of_mem_lists hs j h]
  simp only [card_image_of_injective _ <| injective_of_mem_lists hs _, card_univ,
    Fintype.card_fin, sum_const, smul_eq_mul]

/-- For a valid state, `ω_ℓ(z) = KM + #(inactive hits)`. -/
theorem bandCount_eq
    (ℓ : ℕ → ℕ) {s : (freeRootModel d Y d₀ u v r).State x d} (hs : RootValid ℓ s) :
    (rootModel d Y d₀ u v r ℓ).bandCount x d s.1.1 = inactiveHits ℓ s + K * (padCount x + 1) := by
  classical
  -- step: `ω_ℓ` counts the hitting band primes
  have hω : (rootModel d Y d₀ u v r ℓ).bandCount x d s.1.1 =
      ((bandPrimes x d).filter fun p => ℓ p = lineOf p s.1.1.1).card := by
    simp only [PosModel.bandCount]
    rw [bandPrimes, filter_biUnion, card_biUnion fun i _ j _ hij =>
      (hdisj i j hij).mono (filter_subset _ _) <| filter_subset _ _]
    refine sum_congr rfl fun i _ => congrArg card <| filter_congr fun p _ => ?_
    exact eq_comm
  -- step: split by listing; the listed primes all hit
  have hlisted : (((bandPrimes x d).filter fun p => ℓ p = lineOf p s.1.1.1).filter
      fun p => ∃ i h, s.1.2 i h = p) = (bandPrimes x d).filter fun p => ∃ i h, s.1.2 i h = p := by
    rw [filter_comm]
    refine filter_true_of_mem fun p hp => ?_
    obtain ⟨i, h, rfl⟩ := (mem_filter.1 hp).2
    exact (hs i h).symm
  rw [hω, ← card_filter_add_card_filter_not (∃ i h, s.1.2 i h = ·), hlisted,
    card_filter_listed hdisj s, inactiveHits, filter_comm, add_comm]

end

/-- The line weight of a valid state is `√q^{#(inactive hits)}`. -/
theorem lineWeight_of_valid {q : ℝ} (hq : 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j)) (ℓ : ℕ → ℕ)
    {s : freeRootModel d Y d₀ u v r |>.State x d} (hs : RootValid ℓ s) :
    lineWeight q ℓ s = ((Real.sqrt q ^ inactiveHits ℓ s : ℝ) : ℂ) := by
  rw [lineWeight, ite_eq_left hs, bandCount_eq hdisj ℓ hs]
  push_cast
  rw [show ((inactiveHits ℓ s : ℝ) + K * (padCount x + 1) - K * (padCount x + 1)) / 2 =
    (1 / 2 : ℝ) * inactiveHits ℓ s by ring, rpow_mul hq.le, ← sqrt_eq_rpow, rpow_natCast]
  norm_cast

open scoped Classical in
/-- The factor of a visit at a state, over the band primes: `[ℓ_p = [z]_p]` for the listed
primes and `1 - (1 - Q) [ℓ_p = [z]_p]` for the others. It is `[valid_ℓ] Q^{#(inactive hits)}`. -/
theorem prod_visit_eq (ℓ : ℕ → ℕ) (s : freeRootModel d Y d₀ u v r |>.State x d)
    {A : ℕ → Prop} [DecidablePred A] (hA : ∀ p, A p ↔ ∃ i h, s.1.2 i h = p) {L : ℕ → ℕ}
    (hL : ∀ p, L p = lineOf p s.1.1.1) {η Q : ℝ} (hη : η = 1 - Q) :
    ∏ p ∈ bandPrimes x d, (if A p then (if ℓ p = L p then (1 : ℝ) else 0)
      else 1 - η * if ℓ p = L p then 1 else 0) =
      if RootValid ℓ s then Q ^ inactiveHits ℓ s else 0 := by
  classical
  -- step: the inactive primes contribute `Q` per hit
  have hvisit : ∀ p, (if A p then (if ℓ p = L p then (1 : ℝ) else 0)
      else 1 - η * if ℓ p = L p then 1 else 0) =
      if ∃ i h, s.1.2 i h = p then (if ℓ p = lineOf p s.1.1.1 then 1 else 0)
      else if ℓ p = lineOf p s.1.1.1 then Q else 1 := fun p => by
    grind
  unfold inactiveHits
  simp only [hvisit]
  rw [prod_ite, prod_boole, prod_ite, prod_const, prod_const_one, mul_one, boole_mul]
  -- step: the listed primes all hit exactly when the state is valid
  refine if_congr ⟨fun h i k => ?_, fun h p hp => ?_⟩ rfl rfl
  · refine h _ (mem_filter.2 ⟨?_, i, k, rfl⟩) |>.symm
    exact mem_biUnion.2 ⟨i, mem_univ _,
      mem_band_of_mem_lists (freeRootModel d Y d₀ u v r |>.mem_lists s) i k⟩
  · obtain ⟨i, k, rfl⟩ := mem_filter.1 hp |>.2
    exact h i k |>.symm

/-! ### The line factor of a path -/

section
variable {M : PosModel} {N : ℕ} (p : ℕ) (path : Fin (N + 1) → M.State x d)

/-- `p` is active at the visit `j` when it is in the lists of the `j`-th state. -/
theorem mem_activeSet
    (j : Fin <| N + 1) : (j : ℕ) ∈ activeSet p path ↔ ∃ i h, (path j).1.2 i h = p := by
  simp [activeSet, Fin.val_inj]

/-- The active visits are visits. -/
theorem activeSet_subset :
    activeSet p path ⊆ range (N + 1) := by
  intro j hj
  obtain ⟨j, -, rfl⟩ := mem_map.1 hj
  exact mem_range.2 j.2

end

section
variable {N : ℕ} (q : ℝ) (p : ℕ) (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d)

/-- The line `[z_j]_p` at a visit `j ≤ N`. -/
theorem pathLines_val
    (j : Fin <| N + 1) : pathLines p path j = lineOf p (path j).1.1.1 := by
  simp [pathLines, j.isLt]

/-- `lineFactor` as a product over all visits. -/
theorem lineFactor_eq_prod (l : ℕ) :
    lineFactor q p path l = ∏ j ∈ range <| N + 1, if j ∈ activeSet p path then
      (if l = pathLines p path j then 1 else 0)
      else 1 - dampDefect q N j * if l = pathLines p path j then 1 else 0 := by
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 <| activeSet_subset p path, lineFactor]

end

/-- The line weights along a path give the line factors: interior visits carry both half
weights `√q^h`, the ends one. -/
theorem prod_lineWeight_eq {q : ℝ} (hq : 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j)) {N : ℕ} (hN : 0 < N)
    (ℓ : ℕ → ℕ) (path : Fin (N + 1) → (freeRootModel d Y d₀ u v r).State x d) :
    ∏ j : Fin N, lineWeight q ℓ (path j.castSucc) * lineWeight q ℓ (path j.succ) =
      ((∏ p ∈ bandPrimes x d, lineFactor q p path (ℓ p) : ℝ) : ℂ) := by
  -- step: collect the two half weights at each visit
  have hends : ∏ j : Fin N, lineWeight q ℓ (path j.castSucc) * lineWeight q ℓ (path j.succ) =
      ∏ j : Fin (N + 1), (if j ≠ Fin.last N then lineWeight q ℓ <| path j else 1) *
        (if j ≠ 0 then lineWeight q ℓ <| path j else 1) := by
    rw [prod_mul_distrib, prod_mul_distrib]
    congr 1
    · rw [Fin.prod_univ_castSucc]
      simp
    · rw [Fin.prod_univ_succ]
      simp
  rw [hends]
  simp only [lineFactor_eq_prod]
  rw [prod_comm, prod_range, Complex.ofReal_prod]
  refine prod_congr rfl fun j _ => ?_
  -- step: the factor of the visit `j`
  have hη : dampDefect q N j = 1 - if (j : ℕ) = 0 ∨ (j : ℕ) = N then Real.sqrt q else q := by
    unfold dampDefect
    split_ifs <;> ring
  rw [prod_visit_eq ℓ (path j) (mem_activeSet · path j) (pathLines_val · path j)
    hη]
  have hlast : Fin.last N ≠ 0 := Fin.ext_iff.not.2 <| by simp; omega
  by_cases hs : RootValid ℓ (path j)
  · rw [lineWeight_of_valid hq hdisj ℓ hs, ite_eq_left hs]
    by_cases h0 : j = 0
    · simp [h0, hlast.symm]
    by_cases hl : j = Fin.last N
    · simp [hl, hlast]
    -- step: an interior visit carries `√q^h √q^h = q^h`
    rw [ite_eq_left hl, ite_eq_left h0, ite_eq_right (by
      rintro (h | h)
      · exact h0 <| Fin.ext h
      · exact hl <| Fin.ext h), ← Complex.ofReal_mul, ← mul_pow,
      Real.mul_self_sqrt hq.le]
  · rw [lineWeight, ite_eq_right hs, ite_eq_right hs]
    by_cases hj : j = 0
    · simp [hj, hlast.symm]
    · simp [hj]

/-- The line weights are real. -/
theorem star_lineWeight (q : ℝ) (ℓ : ℕ → ℕ) :
    star (lineWeight (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r) (x := x) q ℓ) =
      lineWeight q ℓ := by
  funext s
  rw [Pi.star_apply, lineWeight]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

/-- With disjoint bands, `d_ℓ A⁰ d_ℓ` is Hermitian. -/
theorem conjTranspose_lineEdge (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
    (q A₀ : ℝ) (ℓ : ℕ → ℕ) :
    (Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ *
      Matrix.diagonal (lineWeight q ℓ))ᴴ =
      Matrix.diagonal (lineWeight q ℓ) * (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ *
        Matrix.diagonal (lineWeight q ℓ) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose,
    star_lineWeight, PosModel.conjTranspose_edgeOp _ (fun P Q => by
      rw [freeRootModel_det, freeRootModel_det]
      ring) hdisj, mul_assoc]

end Root

variable {q A₀ x : ℝ} (hq : 0 < q) {d : Data K} {Y d₀ u v r : ℝ} (hR : 0 < momentPower x)
  (hdisj : ∀ i j, i ≠ j → Disjoint (band x <| d.a i) (band x <| d.a j))
include hq hR hdisj

/-- **S1 at fixed lines**: with disjoint bands, the root moment at the lines `ℓ` is
`σ ∑_paths A⁰-weight ∏_p λ_p(ℓ_p)`, over the paths of line-free states from `e₁` to `e₁` with
`N = 2R` edges. -/
theorem rootMoment_eq_sum_lineFactor (ℓ : ℕ → ℕ) :
    rootMoment q A₀ x d Y d₀ u v r ℓ =
      (stateMass x d : ℂ) *
        ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
          (if (path 0).1.1.1 = (1, 0) ∧ (path <| Fin.last _).1.1.1 = (1, 0) then (1 : ℂ) else 0) *
            pathWeight A₀ x d Y d₀ u v r path *
            ∏ p ∈ bandPrimes x d, (lineFactor q p path <| ℓ p : ℂ) := by
  set B : Matrix _ _ ℂ := Matrix.diagonal (lineWeight q ℓ) *
    (freeRootModel d Y d₀ u v r).edgeOp 1 A₀ x d Y d₀ * Matrix.diagonal (lineWeight q ℓ) with hB
  have hι := toFree_injective (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x) ℓ
  have hA := rootModel_edgeOp_eq (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
    (x := x) hq A₀ ℓ
  -- step: `𝒜_ℓ` is Hermitian, so `(𝒜_ℓ 𝒜_ℓᴴ)^R = 𝒜_ℓ^N`
  have hAH : (rootModel d Y d₀ u v r ℓ |>.edgeOp q A₀ x d Y d₀)ᴴ =
      (rootModel d Y d₀ u v r ℓ).edgeOp q A₀ x d Y d₀ := by
    ext s s'
    rw [Matrix.conjTranspose_apply, hA, hA, ← Matrix.conjTranspose_apply B,
      conjTranspose_lineEdge hdisj]
  -- step: `d_ℓ A⁰ d_ℓ` vanishes off the valid states
  have hw₀ : ∀ k ∉ Set.range (toFree (d := d) (Y := Y) (d₀ := d₀) (u := u) (v := v) (r := r)
      (x := x) ℓ), lineWeight q ℓ k = 0 := fun k hk => by
    rw [lineWeight, ite_eq_right <| mt (mem_range_toFree_iff ℓ k).2 hk]
  have hrow : ∀ k ∉ Set.range (toFree ℓ), ∀ j, B k j = 0 := fun k hk j => by
    rw [hB, Matrix.mul_diagonal, Matrix.diagonal_mul, hw₀ k hk, zero_mul, zero_mul]
  have hcol : ∀ k ∉ Set.range (toFree ℓ), ∀ i, B i k = 0 := fun k hk i => by
    rw [hB, Matrix.mul_diagonal, hw₀ k hk, mul_zero]
  -- step: the weight of a path splits into `A⁰` and the line factors
  have hpath : ∀ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
      ∏ j : Fin (2 * momentPower x), B (path j.castSucc) (path j.succ) =
        pathWeight A₀ x d Y d₀ u v r path *
          ∏ p ∈ bandPrimes x d, (lineFactor q p path <| ℓ p : ℂ) := fun path => by
    rw [← Complex.ofReal_prod, ← prod_lineWeight_eq hq hdisj (by omega) ℓ path, pathWeight,
      ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  by_cases h₀ : ((1 : ℤ), (0 : ℤ)) ∈ rootPositions (d₀ * Y * d.Hm) d.Hn u v r
  · simp only [rootMoment, h₀, ↓reduceDIte]
    simp only [PosModel.moment]
    rw [hAH, ← sq, ← pow_mul]
    congr 1
    -- step: expand into paths of line-free states
    set g : (freeRootModel d Y d₀ u v r).State x d → (freeRootModel d Y d₀ u v r).State x d → ℂ :=
      fun b b' => if b.1.1.1 = (1, 0) ∧ b'.1.1.1 = (1, 0) then 1 else 0
    have hpaths : ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
        (if (path 0).1.1.1 = (1, 0) ∧ (path <| Fin.last _).1.1.1 = (1, 0) then (1 : ℂ) else 0) *
          pathWeight A₀ x d Y d₀ u v r path *
          ∏ p ∈ bandPrimes x d, (lineFactor q p path <| ℓ p : ℂ) =
        ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
          g (path 0) (path <| Fin.last _) *
            ∏ j : Fin (2 * momentPower x), B (path j.castSucc) (path j.succ) :=
      sum_congr rfl fun path _ => by rw [mul_assoc, hpath]
    rw [hpaths, ← sum_mul_pow_apply B _ g,
      ← sum_mul_pow_apply_eq_restrict hι hA hrow hcol (by omega) g]
    -- step: the endpoint condition at `e₁`, read on the line-free states
    refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
    change _ = (if s.1.1.1 = (1, 0) ∧ s'.1.1.1 = (1, 0) then (1 : ℂ) else 0) * _
    by_cases h : s.1.1.1 = (1, 0) ∧ s'.1.1.1 = (1, 0)
    · rw [ite_eq_left_of_eq_true _ _ <| eq_true ⟨Subtype.ext h.1, Subtype.ext h.2⟩,
        ite_eq_left h, one_mul]
    · rw [ite_eq_right_of_eq_false _ _ <| eq_false fun h' => h ⟨congrArg Subtype.val h'.1,
        congrArg Subtype.val h'.2⟩, ite_eq_right h, zero_mul]
  · -- step: without `e₁`, no path starts at `e₁`
    simp only [rootMoment, h₀, ↓reduceDIte]
    rw [sum_eq_zero fun path _ => ?_, mul_zero]
    rw [ite_eq_right fun h : (path 0).1.1.1 = (1, 0) ∧ _ => h₀ <| h.1 ▸ (path 0).1.1.2, zero_mul,
      zero_mul]

/-- **S1, the path expansion**: with disjoint bands, the line average of the root moment is
`σ ∑_paths A⁰-weight ∏_p primeFactor_p`, over the paths of line-free states from `e₁` to
`e₁` with `N = 2R` edges. -/
theorem lineAverage_rootMoment_eq :
    lineAverage x d (rootMoment q A₀ x d Y d₀ u v r) =
      (stateMass x d : ℂ) *
        ∑ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
          (if (path 0).1.1.1 = (1, 0) ∧ (path <| Fin.last _).1.1.1 = (1, 0) then (1 : ℂ) else 0) *
            pathWeight A₀ x d Y d₀ u v r path *
            ∏ p ∈ bandPrimes x d,
              (primeFactor p (2 * momentPower x) (pathLines p path)
                (dampDefect q <| 2 * momentPower x) <| activeSet p path : ℂ) := by
  -- step: each `primeFactor` is the line average of `lineFactor`
  have hprime : ∀ path : Fin (2 * momentPower x + 1) → (freeRootModel d Y d₀ u v r).State x d,
      ∏ p ∈ bandPrimes x d, (primeFactor p (2 * momentPower x) (pathLines p path)
        (dampDefect q <| 2 * momentPower x) <| activeSet p path : ℂ) =
      lineAverage x d fun ℓ => ∏ p ∈ bandPrimes x d, (lineFactor q p path <| ℓ p : ℂ) :=
    fun path => by
      rw [lineAverage_prod x d fun p l => (lineFactor q p path l : ℂ)]
      refine prod_congr rfl fun p _ => ?_
      rw [primeFactor_eq_sum_lineFactor]
      push_cast
      rfl
  -- step: average the path expansion at fixed lines
  rw [funext <| rootMoment_eq_sum_lineFactor (A₀ := A₀) (d := d) (Y := Y) (d₀ := d₀) (u := u)
    (v := v) (r := r) hq hR hdisj]
  simp only [hprime, lineAverage, mul_sum]
  rw [sum_comm]
  ring

end

/-!
# The memory chain

The operators of PD §4 at a real root (`blueprint/one_sided_type_ii.md` §12), as choice
operators on chain states.

* A chain state has a position `z`, active lists `act` and a memory `S` of size at most the
  cap `B`. The memory is a multiplicity function on particles `(p, ℓ)`, with `p` a band prime
  and `ℓ ≤ p`.
* The ghost `chainGhost j` is the ghost operation of `Memory/Ghost.lean` at the current
  position, with `del = -η'_j/ρ`, `surv = q_j/ρ²` and `cre(p, ℓ) = -η'_j V(p)/ρ`.
* The edge `chainEdge` makes these choices:
  - a source symmetrization;
  - the groups whose unshared source prime is stored as `(p, [z]_p)`;
  - a target `z'`;
  - for each group, a new label, either a promoted pending particle (weight `S(x)/V`) or a
    fresh prime (weight `ν(p)`, a birth);
  - a target symmetrization.

  The coefficient carries `ρ^{hits}` at both ends and the line-free kernel `κ` of the row
  operation, together with the ban, distinctness of the target lists, the pad dyad,
  `D ∣ det`, and goodness at both ends.

PD's global birth distinctness is not a local restriction, so it is imposed on the expanded
history. A history is a ghost choice at each of the `N + 1` visits and an edge choice at
each of the `N` edges; `chainProduct_eq_sum_history` expands `𝒢₀ ℰ 𝒢₁ ⋯ ℰ 𝒢_N` into
histories. Its births sit at fixed addresses (`BirthAddr`): the initial slots, the fresh
labels of each edge, and the batch indices of each ghost.

The memory identity S3, `lineAverage_rootMoment_eq_chain` in `Moment/Chain/Identity.lean`, is
`𝔼_ℓ rootMoment = (∏_p b'_p) ∑ [𝐛_init] w(history) [𝐛_fin]`, over histories with distinct
births and with the cap `B` the number of band primes.
-/

open Finset
variable {K : ℕ}

section Chain
variable (q A₀ x : ℝ) (d : Data K) (Y d₀ u v r : ℝ) (B : ℕ)

/-- The particles `(p, ℓ)`: a band prime `p` and a line `ℓ ≤ p`. -/
def particles : Finset (ℕ × ℕ) :=
  bandPrimes x d |>.biUnion fun p => range (p + 1) |>.image fun ℓ => (p, ℓ)

/-- The particle type. -/
abbrev Particle := ↥(particles x d)

/-- The harmonic mass of the band containing `p` (for disjoint bands, `V_i` when `p ∈ 𝒫_i`). -/
def primeMass (p : ℕ) : ℝ :=
  ∑ i, if p ∈ band x (d.a i) then harmonicMass <| band x <| d.a i else 0

/-- The baseline `b'_p = 1 - (p + 1)⁻¹ ∑_{j ≤ N} η'_j`. -/
def baseline (N p : ℕ) : ℝ := 1 - ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range <| N + 1, dampDefect q N j

/-- The birth weight `ν(p) = 1 / (V(p) (p + 1) b'_p)`. -/
def primeWeight (N p : ℕ) : ℝ := 1 / (primeMass x d p * ((p : ℝ) + 1) * baseline q N p)

/-- The pending weight `ρ = q^{1/8}`: `0 < ρ < 1` and `ρ² > √q`. -/
def pendingWeight : ℝ := q ^ᵣ (1 / 8)

/-- The memory cap: with distinct births no more particles than band primes are pending. -/
def memCap : ℕ := bandPrimes x d |>.card

/-- The chain states: a position, active lists, and a memory of size at most `B`. -/
abbrev ChainState :=
  ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × ↥(lists x d <| padCount x) ×
    MemState (Particle x d) B

/-- The measure of a chain state: `∏_{i,h} ν(act_{i,h})` times the memory weight. -/
def chainMeasure (N : ℕ) (s : ChainState x d Y d₀ u v r B) : ℝ :=
  (∏ i, ∏ h, primeWeight q x d N (s.2.1.1 i h)) *
    memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) s.2.2.1

section
variable (z : ℤ × ℤ)

/-- The number of pending particles hitting `z`, with multiplicity. -/
def pendingHits (S : Particle x d → ℕ) : ℕ :=
  ∑ xp, if lineOf xp.1.1 z = xp.1.2 then S xp else 0

/-- The particle hits the position `z`: its line is `[z]_p`. -/
def HitsAt (xp : Particle x d) : Prop := lineOf xp.1.1 z = xp.1.2

end

instance (z : ℤ × ℤ) : DecidablePred <| HitsAt x d z := fun _ => inferInstanceAs (Decidable (_ = _))

open scoped Classical in
/-- The ghost coefficient: `ghostCoef` at the current position with `del = -η'_j/ρ`,
`surv = q_j/ρ²`, `cre(p, ℓ) = -η'_j V(p)/ρ` and particle measure `ν(p)`; zero unless the choice
is admissible. -/
def chainGhostCoef (N j : ℕ) (s : ChainState x d Y d₀ u v r B)
    (c : (Particle x d → ℕ) × (Particle x d → ℕ)) : ℂ :=
  ghostCoef (HitsAt x d s.1.1) (fun xp : Particle x d => primeWeight q x d N xp.1.1)
      (-dampDefect q N j / pendingWeight q) ((1 - dampDefect q N j) / pendingWeight q ^ 2)
    (fun xp : Particle x d => -dampDefect q N j * primeMass x d xp.1.1 / pendingWeight q)
    B s.2.2 c

/-- The output of a ghost choice: delete `D` and create the batch. -/
def chainGhostOut (s : ChainState x d Y d₀ u v r B)
    (c : (Particle x d → ℕ) × (Particle x d → ℕ)) : ChainState x d Y d₀ u v r B :=
  (s.1, s.2.1, ghostOut (HitsAt x d s.1.1) B s.2.2 c)

/-- An edge choice: the source symmetrization, the stored groups, the target, a new label
`(prime, promoted?)` per group, and the target symmetrization. -/
abbrev EdgeChoice :=
  (Fin K → Equiv.Perm (Fin <| padCount x + 1)) × Finset (Fin K) ×
    ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) ×
    (Fin K → Equiv.Perm (Fin <| padCount x + 1))

/-- The edge choices: the new label of group `i` is a prime of `𝒫_i`. -/
def edgeChoices : Finset <| EdgeChoice x d Y d₀ u v r :=
  univ ×ˢ univ ×ˢ univ ×ˢ (Fintype.piFinset fun i => band x (d.a i) ×ˢ univ) ×ˢ univ

section Edge
variable {x d Y d₀ u v r B}

section
variable (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r)

/-- The source lists reordered by the source symmetrization. -/
def edgeSrc :
    Lists K <| padCount x := fun i h => s.2.1.1 i <| c.1 i h

/-- The target lists: the copied pads and the new labels, reordered by `σ'`. -/
def edgeTgt :
    Lists K <| padCount x := fun i h =>
  let h' := c.2.2.2.2 i h
  if h' = Fin.last _ then c.2.2.2.1 i |>.1 else edgeSrc s c i h'

end

section
variable (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) (i : Fin K)

/-- The particle promoted in group `i`: the new label with its line at the target. -/
def edgePromoted : ℕ × ℕ :=
  (c.2.2.2.1 i |>.1, lineOf (c.2.2.2.1 i).1 c.2.2.1.1)

/-- The particle stored from group `i`: the unshared source prime with its line at the
source. -/
def edgeStored :
    ℕ × ℕ :=
  (edgeSrc s c i <| Fin.last _, lineOf (edgeSrc s c i <| Fin.last _) s.1.1)

end

open scoped Classical in
/-- The memory after the edge: promoted particles removed, stored particles added. -/
def edgeMem (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) :
    Particle x d → ℕ := fun xp =>
  s.2.2.1 xp - (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card +
    (c.2.1.filter fun i => edgeStored s c i = xp.1).card

variable (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r)

/-- The pad product `D` of the edge. -/
def edgePad : ℕ :=
  ∏ i, ∏ h : Fin (padCount x), edgeSrc s c i h.castSucc

/-- The determinant `det(z, z')`. -/
def edgeDet : ℤ :=
  s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1

end Edge

/-- An edge choice at `s` is admissible:
* the target lists are valid lists;
* the new labels avoid every source label (the cross-edge ban);
* the pad product lies in `[d₀, 2d₀)` and divides `det(z, z')`;
* both ends pass the good-state tests;
* every promoted particle is pending and hits the target, and every stored particle is a
  particle;
* the new memory respects the cap. -/
def EdgeValid (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) : Prop :=
  edgeTgt s c ∈ lists x d (padCount x) ∧
    (∀ i i' h, (c.2.2.2.1 i).1 ≠ s.2.1.1 i' h) ∧
    d₀ ≤ (edgePad s c : ℝ) ∧ (edgePad s c : ℝ) < 2 * d₀ ∧ (edgePad s c : ℤ) ∣ edgeDet s c ∧
    (GoodFirst Y d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 ∧
      GoodSecond x d d₀ (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1) ∧
    (GoodFirst Y d₀ (tau r (complement c.2.2.1.1) / tau r c.2.2.1.1) (edgeTgt s c) ∧
      GoodSecond x d d₀ (tau r (complement c.2.2.1.1) / tau r c.2.2.1.1) (edgeTgt s c)) ∧
    (∀ i, (c.2.2.2.1 i).2 = true → ∃ xp : Particle x d, xp.1 = edgePromoted c i ∧
      1 ≤ s.2.2.1 xp) ∧
    (∀ i ∈ c.2.1, edgeStored s c i ∈ particles x d) ∧
    edgeMem s c ∈ memStates B

open scoped Classical in
/-- The edge coefficient:
`M!^{-2K} ρ^{hits(S, z)} ρ^{hits(S', z')} ∏_i w_i κ(t; b, a)`, where
* `w_i` is `S(x_i)/V(p_i)` for a promotion and `ν(p_i)` for a fresh prime;
* `κ(t; b, a) = (d₀/D) η(b/Y) η(a/Y) ψ(t/Y) {[t = b - a] - ∫_𝔐 e(θ(t - b + a))}` with
  `t = det/D`.

It is zero unless the choice is admissible. -/
def chainEdgeCoef (N : ℕ) (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) : ℂ :=
  if EdgeValid x d Y d₀ u v r B s c then
    let D := edgePad s c
    let b := ∏ i, edgeSrc s c i (Fin.last _)
    let a := ∏ i, (c.2.2.2.1 i).1
    let t := edgeDet s c / D
    (((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
        pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
        (∏ i, if c.2.2.2.1 i |>.2 then
          (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
            primeMass x d (c.2.2.2.1 i).1
        else primeWeight q x d N (c.2.2.2.1 i).1) *
        (d₀ / D) * dyadicBump (b / Y) * dyadicBump (a / Y) * plateau (t / Y) : ℝ) : ℂ) *
      ((if t = (b : ℤ) - a then 1 else 0) - arcIntegral A₀ x Y (t - b + a))
  else 0

open scoped Classical in
/-- The output of an edge choice. -/
def chainEdgeOut (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) :
    ChainState x d Y d₀ u v r B :=
  if h : EdgeValid x d Y d₀ u v r B s c then
    (c.2.2.1, ⟨edgeTgt s c, h.1⟩, ⟨edgeMem s c, h.2.2.2.2.2.2.2.2.2⟩)
  else s

/-- The edge operation `ℰ`. -/
def chainEdge (N : ℕ) :
    (ChainState x d Y d₀ u v r B → ℂ) → ChainState x d Y d₀ u v r B → ℂ :=
  choiceOp (edgeChoices x d Y d₀ u v r) (chainEdgeCoef q A₀ x d Y d₀ u v r B N)
    <| chainEdgeOut x d Y d₀ u v r B

open scoped Classical in
/-- The initial vector: at `e₁`, with empty memory. -/
def chainInit (s : ChainState x d Y d₀ u v r B) : ℂ :=
  if s.1.1 = (1, 0) ∧ memSize s.2.2.1 = 0 then 1 else 0

/-- A ghost choice `(D, n)`: the deleted and the created multiplicities. -/
abbrev GhostChoice := (Particle x d → ℕ) × (Particle x d → ℕ)

/-- A history of `𝒢₀ ℰ 𝒢₁ ⋯ ℰ 𝒢_N`: a ghost choice at each visit and an edge choice at each
edge. -/
abbrev History (N : ℕ) := (Fin (N + 1) → GhostChoice x d) × (Fin N → EdgeChoice x d Y d₀ u v r)

/-- The histories whose choices are drawn from the choice sets of the operators. -/
def histories (N : ℕ) : Finset <| History x d Y d₀ u v r N :=
  Fintype.piFinset (fun _ => multBox B ×ˢ multBox B) ×ˢ
    Fintype.piFinset fun _ => edgeChoices x d Y d₀ u v r

section
variable {N : ℕ} (s : ChainState x d Y d₀ u v r B) (h : History x d Y d₀ u v r N)

variable {x d Y d₀ u v r B} in
/-- The state at visit `j` of the history `h` from `s`, before its ghost. -/
def chainVisit :
    Fin (N + 1) → ChainState x d Y d₀ u v r B :=
  Fin.induction s fun j t =>
    chainEdgeOut x d Y d₀ u v r B (chainGhostOut x d Y d₀ u v r B t <| h.1 j.castSucc) <| h.2 j

variable {x d Y d₀ u v r B} in
/-- The final state of the history `h` from `s`. -/
def chainEnd :
    ChainState x d Y d₀ u v r B :=
  chainGhostOut x d Y d₀ u v r B (chainVisit s h <| Fin.last N) <| h.1 <| Fin.last N

variable {x d Y d₀ u v r B} in
/-- The weight of the history `h` from `s`: the product of its ghost and edge
coefficients. -/
def chainWeight : ℂ :=
  (∏ j : Fin (N + 1), chainGhostCoef q x d Y d₀ u v r B N j (chainVisit s h j) (h.1 j)) *
    ∏ j : Fin N, chainEdgeCoef q A₀ x d Y d₀ u v r B N
      (chainGhostOut x d Y d₀ u v r B (chainVisit s h j.castSucc) <| h.1 j.castSucc) (h.2 j)

end

/-- The birth addresses: the initial slots, the label of each group at each edge, and the
first `B` batch indices of each ghost. -/
abbrev BirthAddr (N : ℕ) :=
  (Fin K × Fin (padCount x + 1)) ⊕ (Fin N × Fin K) ⊕ (Fin (N + 1) × Fin B)

/-- The primes of a ghost batch, with multiplicity, in increasing order. -/
def batchPrimes (n : Particle x d → ℕ) : List ℕ :=
  (∑ xp : Particle x d, Multiset.replicate (n xp) xp.1.1).sort (· ≤ ·)

variable {x d Y d₀ u v r B} in
/-- The births of the history `h` from `s`: the prime born at each address, or `none` if the
address is not performed (a promoted label, or a batch index beyond the batch). -/
def births {N : ℕ} (s : ChainState x d Y d₀ u v r B) (h : History x d Y d₀ u v r N) :
    BirthAddr (K := K) x B N → Option ℕ
  | .inl (i, k) => some (s.2.1.1 i k)
  | .inr (.inl (j, i)) => if (h.2 j).2.2.2.1 i |>.2 then none else some (h.2 j |>.2.2.2.1 i).1
  | .inr (.inr (j, k)) => (batchPrimes x d (h.1 j).2)[k.1]?

open scoped Classical in
/-- The history sum `∑_s μ(s) 𝐛(s) ∑_h w(s, h) 𝐛(end(s, h))` over the histories with distinct
births, with memory cap `B`; here `𝐛` is `chainInit`, the indicator of `e₁` with empty
memory. -/
def distinctSum (N : ℕ) : ℂ :=
  ∑ s, (chainMeasure q x d Y d₀ u v r B N s : ℂ) * chainInit x d Y d₀ u v r B s *
    ∑ h ∈ histories x d Y d₀ u v r B N |>.filter fun h => BirthsDistinct <| births s h,
      chainWeight q A₀ s h * chainInit x d Y d₀ u v r B (chainEnd s h)

end Chain

end Erdos408.OneSided
