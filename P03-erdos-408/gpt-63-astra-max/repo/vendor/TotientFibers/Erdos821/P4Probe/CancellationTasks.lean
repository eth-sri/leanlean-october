module

public import Mathlib.Analysis.Complex.Norm
public import Erdos821.Blueprint.Ideal
public import Erdos821.P4Char.Basic
public import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section

namespace Erdos821.P4Probe

section
open scoped Classical

abbrev ProbeSample {s : ℕ} (α : Fin s → Type) (M : ℕ) :=
  ∀ g, Fin M → α g

section
variable {s M : ℕ} {α : Fin s → Type}

def sampleWeight (w : ∀ g, α g → ℝ) (x : ProbeSample α M) : ℝ :=
  ∏ g, ∏ i, w g (x g i)

def sampleSqNorm [∀ g, Fintype <| α g]
    (w : ∀ g, α g → ℝ) (f : ProbeSample α M → ℂ) : ℝ :=
  ∑ x, sampleWeight w x * ‖f x‖ ^ 2

def replaceCoords
    (I : Finset (Fin s × Fin M)) (x y : ProbeSample α M) : ProbeSample α M :=
  fun g i => if (g, i) ∈ I then y g i else x g i

variable [∀ g, Fintype <| α g] (w : ∀ g, α g → ℝ)

def averageCoords (I : Finset (Fin s × Fin M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) : ℂ :=
  ∑ y, (sampleWeight w y : ℂ) * f (replaceCoords I x y)

/-- Projection onto components involving every coordinate in I, after
averaging the disjoint tail. This is ∏(1-E_i) E_tail, expressed finitely. -/
def fullProbeComponent (tail I : Finset (Fin s × Fin M))
    (f : ProbeSample α M → ℂ) (x : ProbeSample α M) : ℂ :=
  ∑ U ∈ I.powerset, (-1 : ℂ) ^ U.card * averageCoords w (tail ∪ U) f x

end

/-- Pure finite weighted symmetry estimate used at eq:ideal-full-component.
All labels in a row have the same probability law. The source vector may
couple every row; resolve joint cardinality tuples rather than assuming it
is a tensor product. Genuine scalar Hoeffding bounds are in S34/Hoeffding. -/
def SymmetricFullComponentTask : Prop :=
  ∀ (s J ell m : ℕ) (α : Fin s → Type) [∀ g, Fintype <| α g]
    (w : ∀ g, α g → ℝ) (block : Finset <| Fin s)
    (f : ProbeSample α (J + ell) → ℂ),
    (∀ g x, 0 ≤ w g x) → (∀ g, ∑ x, w g x = 1) →
    1 ≤ m → 1 ≤ ell → m ≤ J →
    (m + ell) * (m + ell - 1) ≤ J + ell →
    (∀ (π : Fin s → Equiv.Perm (Fin <| J + ell)) x,
      f (fun g i => x g <| π g i) = f x) →
    let tail := Finset.univ.filter fun z : Fin s × Fin (J + ell) => J ≤ z.2.val
    let I := Finset.univ.filter
      fun z : Fin s × Fin (J + ell) => z.1 ∈ block ∧ z.2.val < m
    sampleSqNorm w (fullProbeComponent w tail I f) ≤
      (2 * (ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ block.card * sampleSqNorm w f

end

section
open scoped Classical
open Blueprint.Graph
variable {P : PrimeGroups} {J ell m : ℕ}

lemma selectedProduct_aux_ext (ν : Pattern P J ell m)
    (block : P.BigGroup → Bool) (side : Bool) (u v : P.BigAux J)
    (huv : ∀ g i, i ∈ ν.changed g.val → u g i = v g i) :
    selectedProduct ν block side u = selectedProduct ν block side v := by
  unfold selectedProduct
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with h
  · rw [huv g i h.2]
  · rfl

def ProbeChoice (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :=
  {c : P.BigGroup → Finset (Fin m) //
    ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (c g).Nonempty}

instance (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    Fintype <| ProbeChoice P m block :=
  inferInstanceAs (Fintype {c : P.BigGroup → Finset (Fin m) //
    ∀ side : Bool, ∃ g : P.BigGroup, block g = side ∧ (c g).Nonempty})

section
variable (hj : m ≤ J) (c : P.BigGroup → Finset (Fin m))

def liftChoice (g : P.Group) : Finset <| Fin J :=
  if hg : P.big g = true then (c ⟨g, hg⟩).image (Fin.castLE hj) else ∅

@[simp] lemma liftChoice_big (g : P.BigGroup) :
    liftChoice hj c g.val = (c g).image (Fin.castLE hj) := by
  simp [liftChoice, g.property]

variable (g : P.Group)

lemma liftChoice_small (hg : P.big g = false) : liftChoice hj c g = ∅ := by
  simp [liftChoice, hg]

lemma liftChoice_bound : (liftChoice hj c g).card ≤ m := by
  unfold liftChoice
  split_ifs
  · exact Finset.card_image_le.trans <| by simpa using Finset.card_le_univ <| c ⟨g, by assumption⟩
  · simp

lemma liftChoice_probe (i : Fin J) (hi : i ∈ liftChoice hj c g) : i.val < m := by
  unfold liftChoice at hi
  split_ifs at hi with hg
  · grind
  · simp at hi

end

def rawPattern (P : PrimeGroups) (J ell m : ℕ) : Pattern P J ell m where
  changed := fun _ => ∅
  small := by intros; rfl
  bound := by intros; simp
  coefficient := fun _ _ _ => 1
  coefficient_aux_ext := by intros; rfl

section
variable (hj : m ≤ J)

def choiceBase (c : P.BigGroup → Finset (Fin m)) :
    Pattern P J ell m where
  changed := liftChoice hj c
  small := liftChoice_small hj c
  bound := liftChoice_bound hj c
  coefficient := fun _ _ _ => 0
  coefficient_aux_ext := by intros; rfl

def signedPattern (block : P.BigGroup → Bool)
    (Q : ℕ) (h ξ : ℝ) (c : ProbeChoice P m block) : Pattern P J ell m :=
  let ν : Pattern P J ell m := choiceBase hj c.val
  { ν with
    coefficient := fun a b u =>
      -((-1 : ℂ) ^ (∑ g, (ν.changed g).card)) *
      selectedKernel ν block false Q h ξ (selectedProduct ν block false u)
        (selectedEndpoint ν block false b) *
      selectedKernel ν block true Q h ξ (selectedProduct ν block true u)
        (selectedEndpoint ν block true a)
    coefficient_aux_ext := by
      intro a b u v huv
      rw [selectedProduct_aux_ext ν block false u v huv,
        selectedProduct_aux_ext ν block true u v huv] }

end

def probeFamily (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) : Family F P J m where
  count := Fintype.card <| Option <| ProbeChoice P m block
  pattern := fun v =>
    match (Fintype.equivFin <| Option <| ProbeChoice P m block).symm v with
    | none => rawPattern P J F.ell m
    | some c => signedPattern hj block Q h ξ c

theorem probeFamily_residual (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) :
    probeFamily F P J m hj block Q h ξ |>.Residual Q h ξ := by
  let e := Fintype.equivFin <| Option <| ProbeChoice P m block
  refine ⟨e none, block, ?_, ?_, ?_⟩
  · simp [probeFamily, e, rawPattern]
  · simp [probeFamily, e, rawPattern]
  · intro v hv
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp <| by
      intro he
      apply hv
      apply e.symm.injective
      simpa using he
    have hp : (probeFamily F P J m hj block Q h ξ).pattern v =
        signedPattern hj block Q h ξ c := by
      change (match e.symm v with
        | none => rawPattern P J F.ell m
        | some c => signedPattern hj block Q h ξ c) = _
      rw [hc]
    rw [hp]
    refine ⟨?_, ?_, ?_⟩
    · intro g i hi
      apply liftChoice_probe <;> assumption
    · intro side
      obtain ⟨g, hg, hc⟩ := c.property side
      refine ⟨g, hg, ?_⟩
      simpa [signedPattern, choiceBase] using hc.image <| Fin.castLE hj
    · intro a b u
      rfl

end

section
open scoped Classical
open Blueprint.Graph

def analyticGroups (P : PrimeGroups) : Blueprint.Analytic.PrimeGroups where
  size := P.count
  primes := P.primes
  small := P.smallGroups
  prime := P.prime
  disjoint := P.disjoint

/-- Uniform finite comparison hypothesis. No limiting or admissibility
assumption enters the finite cancellation lemma. -/
def LocalComparison (P : PrimeGroups) (m Q : ℕ) (h ξ ζ ε : ℝ) : Prop :=
  let G := analyticGroups P
  ∀ a b, Blueprint.Analytic.bigSlots G a m → Blueprint.Analytic.bigSlots G b m →
    ∀ (α : ℝ) (f : Blueprint.Analytic.Tuple G b → ℂ)
      (g : Blueprint.Analytic.Tuple G a → ℂ),
      ‖Blueprint.Analytic.comparisonError G a b Q h ξ α ζ f g‖ ≤
        ε * Blueprint.Analytic.tupleNorm G b f * Blueprint.Analytic.tupleNorm G a g

/-- Pure finite all-pattern cancellation, conditional on the independent
symmetric projection task. Use asymmetric freed coordinates, condition on
all shared labels, and apply LocalComparison with α=θ*C. Sum the two full
exceptions before norms; their costs are sqrt(theta^block-size), with no
subset count. At most 3^(m*#big-groups) triples pay the comparison error.
The target is the literal Graph idealKernel, including both permutation
averages; all unselected auxiliary labels integrate to one. -/
def FiniteProbeCancellationTask : Prop :=
  SymmetricFullComponentTask →
  ∀ (F : FixedData) (P : PrimeGroups) (J m : ℕ) (hj : m ≤ J)
    (block : P.BigGroup → Bool) (Q : ℕ) (h ξ θ ζ ε : ℝ),
    (∀ g, 0 < P.V g) → 1 ≤ m →
    (m + F.ell) * (m + F.ell - 1) ≤ J + F.ell →
    0 ≤ ε → LocalComparison P m Q h ξ ζ ε →
    let beta := 2 * (F.ell : ℝ) ^ F.ell / (m : ℝ) ^ F.ell
    let b₁ := Finset.univ.filter (fun g : P.BigGroup => block g = false) |>.card
    let b₂ := Finset.univ.filter (fun g : P.BigGroup => block g = true) |>.card
    NormBound (P.idealMass (M := J + F.ell))
      (probeFamily F P J m hj block Q h ξ |>.model 1 ζ |>.idealKernel θ)
      (Real.sqrt (beta ^ b₁) + Real.sqrt (beta ^ b₂) +
        (3 : ℝ) ^ (m * Fintype.card P.BigGroup) * ε)

section
variable {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m) (hj : m ≤ J)
  (block : P.BigGroup → Bool) (side : Bool) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
include hξ

lemma selectedKernel_bound (D X : ℕ) :
    ‖selectedKernel ν block side Q h ξ D X‖ ≤ (Q : ℝ) ^ 2 / ξ := by
  let v := selectedCellMass ν block side h <| Blueprint.Analytic.cell h X
  have hs : ‖∑ χ ∈ Blueprint.Analytic.primitiveCharacters Q,
      star (Blueprint.Analytic.charValue χ D) * Blueprint.Analytic.charValue χ X‖ ≤
      (Q : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _χ ∈ Blueprint.Analytic.primitiveCharacters Q, (1 : ℝ) :=
        le_trans (norm_sum_le _ _) <| by
        apply Finset.sum_le_sum
        intro χ _
        simpa using mul_le_mul (Erdos821.P4Char.norm_part Q χ D)
          (Erdos821.P4Char.norm_part Q χ X) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ _ := by
        simpa using Nat.cast_le (α := ℝ) |>.mpr <| Erdos821.P4Char.count_part Q
  unfold selectedKernel
  dsimp only
  split_ifs with hc
  · have hv := hξ.trans_le hc.2
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv]
    exact le_trans
      (mul_le_mul_of_nonneg_left hs <| inv_nonneg.mpr hv.le)
      <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (inv_le_inv₀ hv hξ |>.mpr hc.2) <| sq_nonneg _) <| by ring
  · simp only [norm_zero]
    positivity

lemma signedPattern_bound
    (c : ProbeChoice P m block) (a b : P.BigLabels <| J + ell) (u : P.BigAux J) :
    ‖signedPattern hj block Q h ξ c |>.coefficient a b u‖ ≤
      ((Q : ℝ) ^ 2 / ξ) ^ 2 := by
  dsimp [signedPattern]
  rw [norm_mul, norm_mul, norm_neg, norm_pow]
  norm_num only [norm_neg, norm_one, one_pow, one_mul]
  simpa [pow_two] using mul_le_mul
    (selectedKernel_bound (choiceBase hj c.val) block false Q h ξ hξ _ _)
    (selectedKernel_bound (choiceBase hj c.val) block true Q h ξ hξ _ _)
    (norm_nonneg _) <| by positivity

end

lemma probeChoice_card_le (P : PrimeGroups) (m : ℕ) (block : P.BigGroup → Bool) :
    Fintype.card (ProbeChoice P m block) ≤ 2 ^ (m * Fintype.card P.BigGroup) := le_of_le_of_eq (Fintype.card_subtype_le _) <| by simp [Fintype.card_pi, ← pow_mul]

lemma probeFamily_count_le (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) :
    (probeFamily F P J m hj block Q h ξ).count ≤
      2 ^ (m * Fintype.card P.BigGroup) + 1 := by
  simpa [probeFamily, Fintype.card_option] using
    Nat.add_le_add_right (probeChoice_card_le P m block) 1

lemma sSup_range_le_nonneg {α : Type*} (f : α → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ a, f a ≤ C) : sSup (Set.range f) ≤ C := by
  rcases Set.range f |>.eq_empty_or_nonempty with he | hn
  · simp [he, hC]
  · exact csSup_le hn <| by simp_all

lemma probeFamily_patternMass_le (F : FixedData) (P : PrimeGroups) (J m : ℕ)
    (hj : m ≤ J) (block : P.BigGroup → Bool) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ) :
    (probeFamily F P J m hj block Q h ξ |>.model 1 0).patternMass ≤
      ((2 : ℝ) ^ (m * Fintype.card P.BigGroup) + 1) *
        max 1 (((Q : ℝ) ^ 2 / ξ) ^ 2) := by
  let C := max 1 <| ((Q : ℝ) ^ 2 / ξ) ^ 2
  have hC : 0 ≤ C := le_trans (by norm_num) <| le_max_left ..
  have hp (v : Fin (probeFamily F P J m hj block Q h ξ).count)
      (a b : P.BigLabels <| J + F.ell) (u : P.BigAux J) :
      ‖probeFamily F P J m hj block Q h ξ |>.pattern v |>.coefficient a b u‖ ≤ C := by
    dsimp [probeFamily]
    split
    · simp only [rawPattern, norm_one]
      exact le_max_left ..
    · exact signedPattern_bound hj block Q h ξ hξ _ a b u |>.trans <| le_max_right ..
  calc
    _ ≤ ∑ _v : Fin (probeFamily F P J m hj block Q h ξ).count, C := by
      apply Finset.sum_le_sum
      intro v _
      exact sSup_range_le_nonneg _ C hC fun z => hp v z.1 z.2.1 z.2.2
    _ = (probeFamily F P J m hj block Q h ξ |>.count : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast probeFamily_count_le F P J m hj block Q h ξ) hC

end
open Blueprint.Graph
attribute [local instance] Classical.propDecidable

section
variable (P : PrimeGroups)

section
variable (g : P.Group) (hV : 0 < P.V g)
include hV

lemma graph_mu_pos (p : P.Prime g) : 0 < P.mu g p := by
  exact inv_pos.mpr <| mul_pos hV <| by exact_mod_cast P.prime g p.val p.property |>.pos

lemma graph_mu_sum :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  have hs : ∑ p : P.Prime g, (p.val : ℝ)⁻¹ = P.V g := by
    change (∑ p ∈ P.primes g |>.attach, (p.val : ℝ)⁻¹) =
      ∑ p ∈ P.primes g, (p : ℝ)⁻¹
    exact Finset.sum_attach (P.primes g) fun p => (p : ℝ)⁻¹
  simp only [PrimeGroups.mu, mul_inv_rev]
  rw [← Finset.sum_mul, hs, mul_inv_cancel₀ hV.ne']

end

variable (M : ℕ) (hV : ∀ g, 0 < P.V g)
include hV

lemma idealMass_pos (a : P.BigLabels M) : 0 < P.idealMass a := by
  apply Finset.prod_pos
  intro g _
  exact Finset.prod_pos fun i _ => graph_mu_pos P g.val (hV g.val) <| a g i

lemma idealMass_sum :
    ∑ a : P.BigLabels M, P.idealMass a = 1 := by
  unfold PrimeGroups.idealMass
  trans ∏ g : P.BigGroup, ∑ a : Fin M → P.Prime g.val, ∏ i, P.mu g.val (a i)
  · exact Fintype.prod_sum (fun (g : P.BigGroup) (a : Fin M → P.Prime g.val) =>
      ∏ i, P.mu g.val (a i)) |>.symm
  apply Finset.prod_eq_one
  intro g _
  trans ∏ _i : Fin M, ∑ a : P.Prime g.val, P.mu g.val a
  · exact Fintype.prod_sum (fun (_i : Fin M) (a : P.Prime g.val) => P.mu g.val a) |>.symm
  · simp only [graph_mu_sum P g.val <| hV g.val, Finset.prod_const_one]

end

lemma bigAuxMass_sum {P : PrimeGroups} {J ell m : ℕ} (ν : Pattern P J ell m)
    (hV : ∀ g, 0 < P.V g) : ∑ u : P.BigAux J, ν.bigAuxMass u = 1 :=
  idealMass_sum P J hV

lemma idealMass_act (P : PrimeGroups) {M : ℕ} (π : P.BigPermutations M)
    (a : P.BigLabels M) : P.idealMass (P.actBig π a) = P.idealMass a := by
  unfold PrimeGroups.idealMass PrimeGroups.actBig
  apply Finset.prod_congr rfl
  intro g _
  exact Equiv.prod_comp (π g) fun i => P.mu g.val <| a g i

section
variable {β : Type*}

/-- Weighted Cauchy–Schwarz for conditional L2 norms on shared labels. -/
lemma weighted_sqrt_cauchy [Fintype β]
    (w a b : β → ℝ) (hw : ∀ z, 0 ≤ w z) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) :
    (∑ z, w z * Real.sqrt (a z) * Real.sqrt (b z)) ≤
      Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun z => w z * Real.sqrt (a z) * Real.sqrt (b z))
    (f := fun z => w z * a z) (g := fun z => w z * b z)
    (fun z _ => mul_nonneg (hw z) <| ha z)
    (fun z _ => mul_nonneg (hw z) <| hb z)
    fun z _ => le_of_eq <| by
      grind
  have hsa : 0 ≤ ∑ z, w z * a z := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) <| ha z
  have hsq : (Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z)) ^ 2 =
      (∑ z, w z * a z) * (∑ z, w z * b z) := by
    rw [mul_pow, Real.sq_sqrt hsa, Real.sq_sqrt <| Finset.sum_nonneg fun z _ => mul_nonneg (hw z) <| hb z]
  have hn : 0 ≤ Real.sqrt (∑ z, w z * a z) * Real.sqrt (∑ z, w z * b z) := by positivity
  nlinarith

lemma weighted_pair_le [Fintype β]
    (w : β → ℝ) (hw : ∀ z, 0 ≤ w z) (f g multiplier : β → ℂ)
    (hm : ∀ z, ‖multiplier z‖ ≤ 1) :
    ‖∑ z, (w z : ℂ) * star (f z) * g z * multiplier z‖ ≤
      Real.sqrt (∑ z, w z * ‖f z‖ ^ 2) * Real.sqrt (∑ z, w z * ‖g z‖ ^ 2) := by
  have hcs := weighted_sqrt_cauchy w (‖f ·‖ ^ 2) (‖g ·‖ ^ 2)
    hw (fun _ => sq_nonneg _) fun _ => sq_nonneg _
  calc
    _ ≤ ∑ z, w z * ‖f z‖ * ‖g z‖ :=
      le_trans (norm_sum_le _ _) <| by
      apply Finset.sum_le_sum
      intro z _
      simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg <| hw z]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hm z)
        <| mul_nonneg (mul_nonneg (hw z) <| norm_nonneg _) <| norm_nonneg _
    _ ≤ _ := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg <| norm_nonneg _] using hcs

def finiteRestrict (s : Finset β) (f : β → ℂ) (z : β) : ℂ :=
  if z ∈ s then f z else 0

variable [Fintype β] (w : β → ℝ)

lemma finiteRestrict_sqNorm (s : Finset β) (f : β → ℂ) :
    (∑ z, w z * ‖finiteRestrict s f z‖ ^ 2) = ∑ z ∈ s, w z * ‖f z‖ ^ 2 := by
  simp only [finiteRestrict, apply_ite, norm_zero]
  simp

lemma normBound_of_full_pair (K : β → β → ℂ) (C : ℝ)
    (hK : ∀ f g : β → ℂ,
      ‖∑ a, ∑ b, (w a : ℂ) * star (f a) * K a b * g b‖ ≤
        C * Real.sqrt (∑ a, w a * ‖f a‖ ^ 2) * Real.sqrt (∑ b, w b * ‖g b‖ ^ 2)) :
    NormBound w K C := by
  intro s t f g
  have h := hK (finiteRestrict s f) <| finiteRestrict t g
  rw [finiteRestrict_sqNorm, finiteRestrict_sqNorm] at h
  have hp : (∑ a, ∑ b, (w a : ℂ) * star (finiteRestrict s f a) * K a b * finiteRestrict t g b) =
      ∑ a ∈ s, ∑ b ∈ t, (w a : ℂ) * star (f a) * K a b * g b := by
    simp only [finiteRestrict, apply_ite, star_zero, ite_mul, mul_zero, zero_mul]
    simp
  rw [hp] at h
  exact h

end

section
variable (P : PrimeGroups) (J ell : ℕ)

def splitBigLabels :
    P.BigLabels (J + ell) ≃ P.BigLabels J × P.BigLabels ell where
  toFun a := (fun g i => a g <| Fin.castAdd ell i, fun g i => a g <| Fin.natAdd J i)
  invFun a := fun g => Fin.addCases (a.1 g) <| a.2 g
  left_inv a := by
    funext g i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv a := by
    apply Prod.ext <;> funext g i <;> simp

lemma idealMass_split (a : P.BigLabels <| J + ell) :
    P.idealMass a = P.idealMass ((splitBigLabels P J ell a).1) *
      P.idealMass ((splitBigLabels P J ell a).2) := by
  unfold PrimeGroups.idealMass
  simp only [Fin.prod_univ_add]
  rw [Finset.prod_mul_distrib]
  rfl

end

section
variable {P : PrimeGroups}

section
variable {J ell m : ℕ}

lemma raw_shared_iff (g : P.Group) (i : Fin <| J + ell) :
    (rawPattern P J ell m).shared g i ↔ i.val < J := by
  constructor
  · rintro ⟨j, hj, _⟩
    exact (congrArg Fin.val hj) ▸ j.isLt
  · intro hi
    refine ⟨⟨i.val, hi⟩, ?_, ?_⟩
    · apply Fin.ext
      rfl
    · simp [rawPattern]

lemma raw_matches_prefix (a b : P.BigLabels <| J + ell) :
    (rawPattern P J ell m).matchesBig a b ↔
      (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1 := by
  constructor
  · intro h
    funext g j
    exact h g (Fin.castAdd ell j) <| raw_shared_iff g.val _ |>.mpr j.isLt
  · intro h g i hi
    let j : Fin J := ⟨i.val, (raw_shared_iff g.val i |>.mp hi)⟩
    have he : Fin.castAdd ell j = i := by apply Fin.ext; rfl
    have hv := congrFun (congrFun h g) j
    assumption

lemma raw_freshMass_tail (b : P.BigLabels <| J + ell) :
    (rawPattern P J ell m).freshMass b = P.idealMass ((splitBigLabels P J ell b).2) := by
  unfold Pattern.freshMass PrimeGroups.idealMass
  apply Finset.prod_congr rfl
  intro g _
  rw [Fin.prod_univ_add]
  rw [show (∏ i : Fin J, if (rawPattern P J ell m).shared g.val <| Fin.castAdd ell i
      then (1 : ℝ) else P.mu g.val <| b g <| Fin.castAdd ell i) = 1 by
    apply Finset.prod_eq_one
    intro i _
    rw [ite_eq_left <| (raw_shared_iff g.val _).mpr i.isLt], one_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [ite_eq_right <| by
    rw [raw_shared_iff]
    change ¬J + i.val < J
    omega]
  rfl

end

def prefixProduct {J : ℕ} (a : P.BigLabels J) : ℕ :=
  ∏ g, ∏ i, (a g i).val

lemma raw_DBig_prefix {J ell m : ℕ}
    (a : P.BigLabels <| J + ell) (u : P.BigAux J) :
    (rawPattern P J ell m).DBig a u = prefixProduct ((splitBigLabels P J ell a).1) := by
  rfl

end

lemma finite_schur {β : Type*} [Fintype β] (mass : β → ℝ) (K : β → β → ℂ) (C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hC : 0 ≤ C)
    (hrow : ∀ a, ∑ b, ‖K a b‖ ≤ C)
    (hcol : ∀ b, ∑ a, mass a * ‖K a b‖ ≤ C * mass b) :
    NormBound mass K C := by
  apply normBound_of_full_pair
  intro f g
  let w : β × β → ℝ := fun z => mass z.1 * ‖K z.1 z.2‖
  have hw : ∀ z, 0 ≤ w z := fun z => mul_nonneg (hm z.1) <| norm_nonneg _
  have hu : (∑ z : β × β, w z * ‖f z.1‖ ^ 2) ≤ C * ∑ a, mass a * ‖f a‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ mass a * ‖f a‖ ^ 2 * C :=
        le_of_eq_of_le (by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring) <| mul_le_mul_of_nonneg_left (hrow a) <| mul_nonneg (hm a) <| sq_nonneg _
      _ = _ := by ring
  have hv : (∑ z : β × β, w z * ‖g z.2‖ ^ 2) ≤ C * ∑ b, mass b * ‖g b‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    exact le_of_eq_of_le (by rw [Finset.sum_mul]) <| le_of_le_of_eq (mul_le_mul_of_nonneg_right (hcol b) <| sq_nonneg _) <| by ring
  have hcs := weighted_sqrt_cauchy w (‖f ·.1‖ ^ 2) (‖g ·.2‖ ^ 2)
    hw (fun _ => sq_nonneg _) fun _ => sq_nonneg _
  have hnorm : ‖∑ a, ∑ b, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
      ∑ z : β × β, w z * Real.sqrt (‖f z.1‖ ^ 2) * Real.sqrt (‖g z.2‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg <| norm_nonneg _]
    exact le_of_le_of_eq (norm_sum_le _ _ |>.trans <| Finset.sum_le_sum fun a _ => norm_sum_le _ _) <| by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg <| hm a, w]
        ring
  have hNG : 0 ≤ ∑ b, mass b * ‖g b‖ ^ 2 :=
    Finset.sum_nonneg fun b _ => mul_nonneg (hm b) <| sq_nonneg _
  calc
    _ ≤ Real.sqrt (C * ∑ a, mass a * ‖f a‖ ^ 2) *
        Real.sqrt (C * ∑ b, mass b * ‖g b‖ ^ 2) :=
      le_trans (hnorm.trans hcs) <| mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv) (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _
    _ = _ := by
      rw [Real.sqrt_mul hC, Real.sqrt_mul hC]
      grind

section
variable (P : PrimeGroups) (J ell : ℕ)

def rawTransition (a b : P.BigLabels <| J + ell) : ℝ :=
  if (splitBigLabels P J ell a).1 = (splitBigLabels P J ell b).1
    then P.idealMass ((splitBigLabels P J ell b).2) else 0

variable (hV : ∀ g, 0 < P.V g)
include hV

lemma rawTransition_nonneg
    (a b : P.BigLabels <| J + ell) : 0 ≤ rawTransition P J ell a b := by
  unfold rawTransition
  split_ifs
  · exact idealMass_pos P ell hV _ |>.le
  · exact le_rfl

lemma rawTransition_row
    (a : P.BigLabels <| J + ell) : ∑ b, rawTransition P J ell a b = 1 := by
  trans ∑ z : P.BigLabels J × P.BigLabels ell,
    if (splitBigLabels P J ell a).1 = z.1 then P.idealMass z.2 else 0
  · apply Fintype.sum_equiv <| splitBigLabels P J ell
    intro b
    rfl
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
    exact idealMass_sum P ell hV

lemma rawTransition_column (b : P.BigLabels <| J + ell) :
    (∑ a, P.idealMass a * rawTransition P J ell a b) = P.idealMass b := by
  trans ∑ z : P.BigLabels J × P.BigLabels ell,
    P.idealMass z.1 * P.idealMass z.2 *
      (if z.1 = (splitBigLabels P J ell b).1 then P.idealMass ((splitBigLabels P J ell b).2) else 0)
  · apply Fintype.sum_equiv <| splitBigLabels P J ell
    intro a
    rw [idealMass_split P J ell a]
    rfl
  · rw [Fintype.sum_prod_type]
    simp_rw [mul_ite, mul_zero]
    simp
    rw [← Finset.sum_mul, ← Finset.mul_sum, idealMass_sum P ell hV, mul_one]
    exact (idealMass_split P J ell b).symm

end

lemma imaginaryPower_norm (n : ℕ) (ζ : ℝ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, mul_one, Real.exp_zero]

lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

section
variable (P : PrimeGroups) (J ell : ℕ)

def rawPrefixKernel (θ ζ : ℝ)
    (a b : P.BigLabels <| J + ell) : ℂ :=
  (rawTransition P J ell a b : ℂ) *
    imaginaryPower (prefixProduct ((splitBigLabels P J ell a).1)) ζ *
    phase (θ * prefixProduct ((splitBigLabels P J ell a).1))

variable (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ)
include hV

lemma rawPrefixKernel_norm (a b : P.BigLabels <| J + ell) :
    ‖rawPrefixKernel P J ell θ ζ a b‖ = rawTransition P J ell a b := by
  simp only [rawPrefixKernel, norm_mul, imaginaryPower_norm, phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| rawTransition_nonneg P J ell hV a b]

lemma rawPrefixKernel_normBound :
    NormBound (P.idealMass (M := J + ell)) (rawPrefixKernel P J ell θ ζ) 1 := by
  apply finite_schur _ _ 1 (fun a => idealMass_pos P (J + ell) hV a |>.le) <| by norm_num
  · intro a
    simp only [rawPrefixKernel_norm P J ell hV θ ζ]
    exact rawTransition_row P J ell hV a |>.le
  · intro b
    simp only [rawPrefixKernel_norm P J ell hV θ ζ, one_mul]
    exact rawTransition_column P J ell hV b |>.le

end

variable (F : FixedData) (P : PrimeGroups) (J m : ℕ)

def rawFamily : Family F P J m where
  count := 1
  pattern := fun _ => rawPattern P J F.ell m

variable (hV : ∀ g, 0 < P.V g) (θ ζ : ℝ)
include hV

lemma rawModel_idealRaw_eq (a b : P.BigLabels <| J + F.ell) :
    (rawFamily F P J m |>.model 1 ζ).idealRaw θ a b = rawPrefixKernel P J F.ell θ ζ a b := by
  have hcoef (u : P.BigAux J) : (rawPattern P J F.ell m).coefficient a b u = 1 := rfl
  have hs : (∑ u : P.BigAux J, (rawPattern P J F.ell m |>.bigAuxMass u : ℂ)) = 1 := by
    exact_mod_cast bigAuxMass_sum (rawPattern P J F.ell m) hV
  dsimp only [rawFamily, Family.model, Model.idealRaw]
  simp only [Fin.sum_univ_one, raw_matches_prefix, raw_freshMass_tail, raw_DBig_prefix, hcoef, mul_one]
  unfold rawPrefixKernel rawTransition
  by_cases hp : (splitBigLabels P J F.ell a).1 = (splitBigLabels P J F.ell b).1
  · simp only [hp, ite_true, Complex.ofReal_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hs, one_mul]
  · simp [hp]

lemma rawModel_normBound :
    NormBound (P.idealMass (M := J + F.ell))
      (((rawFamily F P J m).model 1 ζ).idealRaw θ) 1 := by
  rw [show (((rawFamily F P J m).model 1 ζ).idealRaw θ) =
      rawPrefixKernel P J F.ell θ ζ by
    funext a b
    exact rawModel_idealRaw_eq F P J m hV θ ζ a b]
  apply rawPrefixKernel_normBound <;> assumption

end Erdos821.P4Probe
