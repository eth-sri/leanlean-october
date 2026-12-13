module

public import Mathlib.Algebra.Order.Star.Real
public import Erdos821.Leaves.Arith
public import Erdos821.Blueprint.Transference
public import Erdos821.S2.ResiduePaths
public import Erdos821.S2.HistoryFinite

/-! Schur bounds on arbitrary state spaces, proved on finite supports. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

section
open Erdos821.Blueprint.Graph

variable {α : Type*}

section
variable (mass w : α → ℝ)

theorem finite_support_schur (K : α → α → ℂ) (R C : ℝ)
    (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ a (t : Finset α), ∑ b ∈ t, ‖K a b‖ * w b ≤ R * w a)
    (hcol : ∀ b (s : Finset α), ∑ a ∈ s, mass a * ‖K a b‖ * w a ≤ C * mass b * w b) :
    NormBound mass K <| Real.sqrt <| R * C := by
  classical
  have hK (a b : α) : 0 ≤ ‖K a b‖ := norm_nonneg _
  intro s t f g
  let U := ∑ a ∈ s, mass a * ‖f a‖ ^ 2
  let V := ∑ b ∈ t, mass b * ‖g b‖ ^ 2
  let S := s.product t
  let rho (u : α × α) : ℝ := mass u.1 * ‖K u.1 u.2‖ * ‖f u.1‖ * ‖g u.2‖
  let F (u : α × α) : ℝ := mass u.1 * ‖K u.1 u.2‖ * w u.2 / w u.1 * ‖f u.1‖ ^ 2
  let G (u : α × α) : ℝ := mass u.1 * ‖K u.1 u.2‖ * w u.1 / w u.2 * ‖g u.2‖ ^ 2
  have hU : 0 ≤ U := Finset.sum_nonneg fun a _ => mul_nonneg (hm a) <| sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun b _ => mul_nonneg (hm b) <| sq_nonneg _
  have hF (u : α × α) : 0 ≤ F u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) <| hK u.1 u.2)
      (hw u.2).le) (hw u.1).le) <| sq_nonneg _
  have hG (u : α × α) : 0 ≤ G u :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hm u.1) <| hK u.1 u.2)
      (hw u.1).le) (hw u.2).le) <| sq_nonneg _
  have hsq (u : α × α) : rho u ^ 2 = F u * G u := by
    dsimp only [rho, F, G]
    field_simp [ne_of_gt <| hw u.1, ne_of_gt <| hw u.2]
  have hrowT (a : α) := hrow a t
  have hcolS (b : α) := hcol b s
  have hFs := calc
      _ = _ := Finset.sum_product s t F
      _ ≤ R * U :=
        le_of_le_of_eq (by
        apply Finset.sum_le_sum
        intro a _
        calc
          _ ≤ mass a * ‖f a‖ ^ 2 / w a * (R * w a) :=
            le_of_eq_of_le (by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _
            ring) <| mul_le_mul_of_nonneg_left (hrowT a) <| div_nonneg (mul_nonneg (hm a) <| sq_nonneg _) (hw a).le
          _ = _ := by
            field_simp [ne_of_gt <| hw a]) (Finset.mul_sum s (fun a => mass a * ‖f a‖ ^ 2) R).symm
  have hGs := calc
      _ = ∑ b ∈ t, ∑ a ∈ s, G (a, b) := Eq.trans (Finset.sum_product s t G) Finset.sum_comm
      _ ≤ C * V :=
        le_of_le_of_eq (by
        apply Finset.sum_le_sum
        intro b _
        calc
          _ ≤ ‖g b‖ ^ 2 / w b * (C * mass b * w b) :=
            le_of_eq_of_le (by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring) <| mul_le_mul_of_nonneg_left (hcolS b) <| div_nonneg (sq_nonneg _) (hw b).le
          _ = _ := by
            field_simp [ne_of_gt <| hw b]) (Finset.mul_sum t (fun b => mass b * ‖g b‖ ^ 2) C).symm
  have hcs :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun u _ => hF u) (fun u _ => hG u) fun u _ => hsq u |>.le
  have hnormEntry (a b : α) :
      ‖(mass a : ℂ) * star (f a) * K a b * g b‖ = rho (a, b) := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| hm a]
    dsimp only [rho]
    ring
  have hnorm :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ≤
        ∑ u ∈ S, rho u := le_of_le_of_eq
      (le_trans (norm_sum_le _ _) <| Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      <| Eq.trans (by simp only [hnormEntry]) (Finset.sum_product s t rho).symm
  have hpos : 0 ≤ ∑ u ∈ S, rho u := Finset.sum_nonneg fun u _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hm u.1) <| hK u.1 u.2) <| norm_nonneg _) <| norm_nonneg _
  let B := Real.sqrt (R * C) * Real.sqrt U * Real.sqrt V
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) <| Real.sqrt_nonneg _)
    <| Real.sqrt_nonneg _
  have hBsq : B ^ 2 = R * U * (C * V) := by
    dsimp only [B]
    simp only [mul_pow, Real.sq_sqrt <| mul_nonneg hR hC, Real.sq_sqrt hU, Real.sq_sqrt hV]
    ring
  have hfinal :
      ‖∑ a ∈ s, ∑ b ∈ t, (mass a : ℂ) * star (f a) * K a b * g b‖ ^ 2 ≤ B ^ 2 := le_trans
      (le_trans (sq_le_sq₀ (norm_nonneg _) hpos |>.mpr hnorm) hcs)
      <| le_of_le_of_eq (mul_le_mul hFs hGs
        (Finset.sum_nonneg fun u _ => hG u) <| mul_nonneg hR hU) hBsq.symm
  exact sq_le_sq₀ (norm_nonneg _) hB |>.mp hfinal

/-- A countable Schur certificate also controls arbitrary local restrictions
and phases that are dominated by the original absolute matrix entries. -/
theorem weightedBounds_domination
    (K H : α → α → ℂ) (C : ℝ) (hm : ∀ a, 0 ≤ mass a) (hw : ∀ a, 0 < w a)
    (hC : 0 ≤ C) (hH : WeightedBounds mass w H C)
    (hKH : ∀ a b, ‖K a b‖ ≤ ‖H a b‖) : NormBound mass K C := by
  have hb := finite_support_schur mass w K C C hm hw hC hC
  have hrow (a : α) (t : Finset α) : ∑ b ∈ t, ‖K a b‖ * w b ≤ C * w a := le_trans
      (Finset.sum_le_sum
        fun b _ => mul_le_mul_of_nonneg_right (hKH a b) (hw b).le)
      <| le_trans
        (hH.1 a |>.1.sum_le_tsum t
        fun b _ => mul_nonneg (norm_nonneg _) (hw b).le)
        (hH.1 a).2
  have hcol (b : α) (s : Finset α) : ∑ a ∈ s, mass a * ‖K a b‖ * w a ≤ C * mass b * w b := le_trans
      (Finset.sum_le_sum
        fun a _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hKH a b) <| hm a) (hw a).le)
      <| le_trans
        (hH.2 b |>.1.sum_le_tsum s
        fun a _ => mul_nonneg (mul_nonneg (hm a) <| norm_nonneg _) (hw a).le)
        (hH.2 b).2
  simpa only [Real.sqrt_mul_self hC] using hb hrow hcol

end

theorem normBound_add (mass : α → ℝ) (K H : α → α → ℂ) (C D : ℝ)
    (hK : NormBound mass K C) (hH : NormBound mass H D) :
    NormBound mass (fun a b => K a b + H a b) <| C + D := by
  intro s t f g
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  exact le_trans (norm_add_le _ _) <| le_of_le_of_eq (add_le_add (hK s t f g) <| hH s t f g) <| by ring

end

/-! The exponential memory-cutoff gain absorbs every fixed path cost. -/

section
open Erdos821.Blueprint.Graph

def TailAbsorptionTask : Prop :=
  ∀ Ccap Cpath E : ℝ, 0 < Ccap → 0 ≤ Cpath → 0 < E →
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ cap : ℕ,
      (cap : ℝ) ≤ Ccap * (N x : ℝ) * T x →
      (2 : ℝ) ^ ((cap : ℤ) - (memoryCutoff x : ℤ)) *
          L x ^ (Cpath * (N x + 1 : ℕ)) ≤
        L x ^ (-E * (N x : ℝ))

end

/-! Unshared active entries cannot be factors of the dilation step. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {P : PrimeGroups} {J ell m : ℕ}

theorem prime_group_eq {g h : P.Group} (p : P.Prime g) (q : P.Prime h) (he : p.val = q.val) : g = h := by
  by_contra hgh
  exact Finset.disjoint_left.mp (P.disjoint g h hgh) p.property <| he.symm ▸ q.property

variable (ν : Pattern P J ell m) (a b : P.Labels <| J + ell) (u : P.Aux J)

theorem source_label_dvd_D_iff
    (hinj : ∀ g, Function.Injective <| a g) (hban : ν.ban a b u) (g : P.Group) (i : Fin <| J + ell) :
    (a g i).val ∣ ν.D a u ↔ ν.shared g i := by
  constructor
  · intro hd
    have hp := P.prime g (a g i).val (a g i).property
    unfold Pattern.D at hd
    obtain ⟨h, _, hd⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hd
    obtain ⟨j, _, hd⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hd
    by_cases hj : j ∈ ν.changed h
    · rw [ite_eq_left hj] at hd
      have he := Nat.prime_dvd_prime_iff_eq hp (P.prime h _ (u h j).property) |>.mp hd
      have hg := prime_group_eq (a g i) (u h j) he
      subst h
      exact False.elim <| hban g j hj i |>.1 <| Subtype.ext he.symm
    · rw [ite_eq_right hj] at hd
      have he := Nat.prime_dvd_prime_iff_eq hp (P.prime h _ (a h <| ν.slot j).property) |>.mp hd
      have hg := prime_group_eq (a g i) (a h <| ν.slot j) he
      subst h
      exact ⟨j, hinj g (Subtype.ext he) |>.symm, hj⟩
  · rintro ⟨j, hj, hc⟩
    rw [← hj]
    have h1 := Finset.dvd_prod_of_mem
      (fun j => if j ∈ ν.changed g then u g j |>.val else a g (ν.slot j) |>.val)
      <| Finset.mem_univ j
    have h2 := Finset.dvd_prod_of_mem
      (fun h => ∏ j : Fin J,
        if j ∈ ν.changed h then u h j |>.val else a h (ν.slot j) |>.val)
      <| Finset.mem_univ g
    simpa only [ite_eq_right hc, Pattern.D] using h1.trans h2

theorem compatible_D_eq (hc : ν.compatible a b) : ν.D a u = ν.D b u := by
  unfold Pattern.D
  apply Finset.prod_congr rfl
  intro g _
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ ν.changed g
  · simp only [ite_eq_left hj]
  · simp only [ite_eq_right hj]
    exact congrArg Subtype.val <| hc g (ν.slot j) ⟨j, rfl, hj⟩

theorem target_label_dvd_D_iff
    (hinj : ∀ g, Function.Injective <| b g) (hcompat : ν.compatible a b)
    (hban : ν.ban a b u) (g : P.Group) (i : Fin <| J + ell) :
    (b g i).val ∣ ν.D a u ↔ ν.shared g i := by
  rw [compatible_D_eq ν a b u hcompat]
  apply source_label_dvd_D_iff ν b a u hinj
  intro h j hj i
  exact ⟨hban h j hj i |>.2, hban h j hj i |>.1⟩

/-- A repeated active prime across one physical step must occupy the same
canonical shared slot. This prevents an immediate new-store promotion. -/
theorem active_both_shared
    (hinjA : ∀ g, Function.Injective <| a g) (hinjB : ∀ g, Function.Injective <| b g)
    (hcompat : ν.compatible a b) (hban : ν.ban a b u)
    (g : P.Group) (i j : Fin <| J + ell) (he : a g i = b g j)
    (n k : ℤ) (hn : (a g i |>.val : ℤ) ∣ n)
    (hn' : (a g i |>.val : ℤ) ∣ n + k * (ν.D a u : ℤ))
    (hk : ¬ (a g i |>.val : ℤ) ∣ k) :
    ν.shared g i ∧ ν.shared g j ∧ i = j := by
  have hdZ := active_both_divides_step (a g i).val n k (ν.D a u) (P.prime g (a g i).val (a g i).property) hn hn' hk
  have hshared := source_label_dvd_D_iff ν a b u hinjA hban g i |>.mp <| by exact_mod_cast hdZ
  have hij := hinjB g <| hcompat g i hshared |>.symm.trans he
  exact ⟨hshared, hij ▸ hshared, hij⟩

end

/-! Frozen independently verifiable P3 helper tasks. -/

section
open Erdos821.Blueprint.Graph

/-- Source §2 ghost joint-integral / adjoint identity, with numerical multiplicities.
The scale is one normally and two in the memory-tail majorant. -/
def GhostAdjointTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F),
    (∀ g, 0 < P.V g) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    ∀ (d : ℝ), d = 1 ∨ d = 2 → ∀ i : Fin <| n + 1,
    ∀ s t : P.MemoryState <| J + F.ell,
      P.memoryMass F J n s * absoluteScaledMemoryGhostKernel F J n r.rho d i s t =
        P.memoryMass F J n t * ghostReversalFactor d t s *
          absoluteScaledMemoryGhostKernel F J n r.rho d i t s

/-- Absolute ghost row bounds for both factorial adjoint directions.
Convergence is part of the task; divergent real tsums must not supply a bound. -/
def GhostRowsTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J n : ℕ) (r : MemoryParameters F),
    (∀ g, 0 < P.V g ∧ P.V g ≤ F.vMax) →
    (∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 < baselinePrime F n p.val) →
    (∀ g : P.BigGroup, (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2) →
    ∀ (d : ℝ), (d = 1 ∨ d = 2) → ∀ i : Fin <| n + 1,
    ∀ s : P.MemoryState <| J + F.ell,
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
        P.memoryWeight r.v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ≤
        (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card * P.memoryWeight r.v s ∧
      Summable (fun t => ghostReversalFactor d s t *
        absoluteScaledMemoryGhostKernel F J n r.rho d i s t * P.memoryWeight r.v t) ∧
      (∑' t, ghostReversalFactor d s t * absoluteScaledMemoryGhostKernel F J n r.rho d i s t *
        P.memoryWeight r.v t) ≤
        (Real.exp <| 4 * max 1 F.vMax * r.v / r.rho) ^ P.bigGroups.card * P.memoryWeight r.v s

/-- Source §2 endpoint consequence on the literal physical kernels.
Both premises are arguments, not uses of their unproved blueprint declarations. -/
def PairingFromMomentTask : Prop :=
  AbsolutePhysicalBounds → TransferenceEstimate → TransferencePairing

end

/-! Frozen statements of the three edge estimates in source §2. -/

section
open Erdos821.Blueprint.Graph

variable (F : FixedData) (r : MemoryParameters F)

/-- Absolute kernels before any combination of signed local choices.
The exponent is independent of J. This includes both countable summability claims. -/
def MemoryEdgeAbsoluteTask : Prop :=
  ∀ (m : ℕ) (C₁ : ℝ), ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ,
    ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
    ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
    ∀ (theta : ℝ) (i : Fin <| N x),
      WeightedBounds (P.memoryMass F J <| N x) (P.memoryWeight r.v)
        (fun s t => (absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℂ))
        <| L x ^ Ca

/-- The truncation gain from averaging small source omissions in rows and
small target omissions in columns. Local multipliers are allowed before sums. -/
def MemoryRareTask : Prop :=
  ∀ (m : ℕ) (C₁ : ℝ), ∃ Ca : ℝ, ∀ J : ℕ, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
    ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
    ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
    0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
    ∀ (theta : ℝ) (i : Fin <| N x),
    ∀ phi : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ,
    (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J <| N x)
        (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
          <| memoryEdgeKernel A (N x) r.rho theta i .dirty phi)
        (2 * L x ^ Ca * Real.sqrt ((memoryCutoff x : ℝ) / omissionNumber F P J))

/-- Signed clean norm. Cs is chosen before m, C₁, J and Eid.
No arbitrary choice multiplier is admitted here: it could destroy cancellation. -/
def MemoryCleanTask : Prop :=
  ∃ Cs : ℝ, ∀ (m : ℕ) (C₁ : ℝ) (J : ℕ) (C₂ Eid : ℝ), 0 < Eid → ∃ x₀ : ℝ,
    ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
    ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
    0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
    (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) <| L x ^ (-Eid)) →
    ∀ (theta : ℝ) (i : Fin <| N x),
      NormBound (P.memoryMass F J <| N x)
        (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
          <| memoryEdgeKernel A (N x) r.rho theta i .clean fun _ _ _ => 1)
        <| 2 * L x ^ (-Eid + Cs)

end

/-! Quantifier-preserving parameter choice for whole truncated edge contraction. -/

section
open Erdos821.Blueprint.Graph

def WholeEdgeContractionTask (F : FixedData) (r : MemoryParameters F) : Prop :=
  MemoryRareTask F r → MemoryCleanTask F r →
  ∀ G : ℝ, 0 < G → ∃ Eid : ℝ, 0 < Eid ∧
    ∀ (m : ℕ) (C₁ : ℝ), ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ C₂ : ℝ, ∃ x₀ : ℝ,
      ∀ x ≥ x₀, ∀ P : PrimeGroups, P.Admissible F x →
      ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
      0 < |A.k| → (|A.k| : ℝ) ≤ L x ^ C₂ →
      (∀ theta : ℝ, NormBound P.idealMass (A.idealKernel theta) <| L x ^ (-Eid)) →
      ∀ (theta : ℝ) (i : Fin <| N x),
        NormBound (P.memoryMass F J <| N x)
          (projectKernel (fun s => P.memorySize s ≤ memoryCutoff x)
            <| memoryEdgeKernel A (N x) r.rho theta i .all fun _ _ _ => 1)
          <| L x ^ (-G)

end

/-! The finite physical path expansion before CRT replaces the root residue. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

def closedPhysicalExpression {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n : ℕ) (z : ℤ) : ℂ :=
  ∑ Q : ResiduePath A n,
    if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
      (P.markMass <| J + F.ell : ℂ) * (∏ i : Fin n, Q.edgeCoefficient 0 i) *
        (P.pathFactor n (visitQ F.q n) Q.offset Q.active z : ℂ)
    else 0

def PhysicalPathExpansionTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m r : ℕ) (A : Model F P J m),
    0 < r → ∀ z : ℤ,
      A.rootMoment r z = (closedPhysicalExpression A (2 * r) z).re

end

/-! Finite root averaging preserves the relative CRT error term by term. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

theorem finite_average_product {α β : Type*} [Fintype α] (s : Finset β)
    (d : ℝ) (c : α → ℂ) (f : β → α → ℝ) :
    (d : ℂ) * (∑ z ∈ s, ∑ a : α, c a * (f z a : ℂ)) =
      ∑ a : α, c a * ((d * ∑ z ∈ s, f z a : ℝ) : ℂ) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m) (n : ℕ)

def closedPathCoefficient (Q : ResiduePath A n) : ℂ :=
  if Q.Valid ∧ Q.offset (Fin.last n) = 0 then
    (P.markMass <| J + F.ell : ℂ) * ∏ i : Fin n, Q.edgeCoefficient 0 i
  else 0

def closedResidueExpression : ℂ :=
  ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
    (P.residueExpectation n (visitQ F.q n) Q.offset Q.active : ℂ)

def closedAbsoluteResidueExpression : ℝ :=
  ∑ Q : ResiduePath A n, ‖closedPathCoefficient A n Q‖ *
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active

theorem closedPhysicalExpression_eq :
    ∀ z, closedPhysicalExpression A n z =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q *
        (P.pathFactor n (visitQ F.q n) Q.offset Q.active z : ℂ) := by
  intro z
  apply Finset.sum_congr rfl
  intro Q _
  by_cases h : Q.Valid ∧ Q.offset (Fin.last n) = 0 <;>
    simp [closedPathCoefficient, h]

theorem closed_replacement_bound (X epsilon : ℝ)
    (hreplace : ∀ Q : ResiduePath A n, Q.Valid →
      |(dyad X |>.card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor n (visitQ F.q n) Q.offset Q.active z -
        P.residueExpectation n (visitQ F.q n) Q.offset Q.active| ≤
      epsilon * P.residueExpectation n (visitQ F.q n) Q.offset Q.active) :
    ‖Complex.ofReal ((dyad X |>.card : ℝ)⁻¹) *
        (∑ z ∈ dyad X, closedPhysicalExpression A n z) - closedResidueExpression A n‖ ≤
      epsilon * closedAbsoluteResidueExpression A n := by
  let avg (Q : ResiduePath A n) : ℝ := (dyad X |>.card : ℝ)⁻¹ *
    ∑ z ∈ dyad X, P.pathFactor n (visitQ F.q n) Q.offset Q.active z
  let res (Q : ResiduePath A n) : ℝ :=
    P.residueExpectation n (visitQ F.q n) Q.offset Q.active
  have he : Complex.ofReal ((dyad X |>.card : ℝ)⁻¹) *
        (∑ z ∈ dyad X, closedPhysicalExpression A n z) - closedResidueExpression A n =
      ∑ Q : ResiduePath A n, closedPathCoefficient A n Q * ((avg Q - res Q : ℝ) : ℂ) := by
    simp_rw [closedPhysicalExpression_eq]
    rw [finite_average_product]
    unfold closedResidueExpression
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    simp only [Complex.ofReal_sub]
    ring
  rw [he]
  calc
    _ ≤ ∑ Q : ResiduePath A n,
        ‖closedPathCoefficient A n Q‖ * (epsilon * res Q) :=
      le_trans (norm_sum_le _ _) (by
      apply Finset.sum_le_sum
      intro Q _
      by_cases hv : Q.Valid ∧ Q.offset (Fin.last n) = 0
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        bound
      · simp only [closedPathCoefficient, ite_eq_right hv, norm_zero, zero_mul, le_refl])
    _ = _ := by
      unfold closedAbsoluteResidueExpression
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      ring

end

/-! The physical expansion and relative CRT error give a root-moment comparison. -/

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ} (A : Model F P J m)

variable (hPath : PhysicalPathExpansionTask) (r : ℕ) (hr : 0 < r)
include hPath hr

theorem averagedMoment_eq_closed (X : ℝ) :
    A.averagedMoment r X =
      (Complex.ofReal ((dyad X |>.card : ℝ)⁻¹) *
        ∑ z ∈ dyad X, closedPhysicalExpression A (2 * r) z).re := by
  unfold Model.averagedMoment
  simp_rw [hPath F P J m r A hr]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp [dyad, div_eq_mul_inv, mul_comm]

theorem averagedMoment_replacement_bound (X epsilon : ℝ)
    (hreplace : ∀ Q : ResiduePath A <| 2 * r, Q.Valid →
      |(dyad X |>.card : ℝ)⁻¹ * ∑ z ∈ dyad X,
          P.pathFactor (2 * r) (visitQ F.q <| 2 * r) Q.offset Q.active z -
        P.residueExpectation (2 * r) (visitQ F.q <| 2 * r) Q.offset Q.active| ≤
      epsilon * P.residueExpectation (2 * r) (visitQ F.q <| 2 * r) Q.offset Q.active) :
    |A.averagedMoment r X - (closedResidueExpression A <| 2 * r).re| ≤
      epsilon * closedAbsoluteResidueExpression A (2 * r) := by
  rw [averagedMoment_eq_closed A hPath r hr X]
  have hn := closed_replacement_bound A (2 * r) X epsilon hreplace
  have hreal := Complex.abs_re_le_norm
    <| Complex.ofReal ((dyad X |>.card : ℝ)⁻¹) *
      (∑ z ∈ dyad X, closedPhysicalExpression A (2 * r) z) -
      closedResidueExpression A (2 * r)
  exact hreal.trans hn

end

/-! The memory tail from doubled original ghost births and absolute rows. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

/-- The finite mass at the initial empty-memory boundary. Absolute values
allow the structural tail estimate to use only its explicit row hypotheses. -/
def initialMemoryBoundaryMass {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (_A : Model F P J m) (n : ℕ) : ℝ :=
  ∑ y : P.SmallResidues, ∑ a : P.Labels (J + F.ell),
    |P.memoryMass F J n (y, a, fun _ => 0)|

/-- No signed edge norm, CRT statement or lifespan identity is an input.
The integer exponent retains the store capacity when B is larger than it. -/
def MemoryTailTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n : ℕ) (A : Model F P J m)
    (rho v theta CG CE : ℝ),
    1 ≤ v → 0 ≤ CG → 0 ≤ CE →
    (∀ (i : Fin <| n + 1) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteScaledMemoryGhostKernel F J n rho 2 i s t *
        P.memoryWeight v t) ≤ CG * P.memoryWeight v s) →
    (∀ (i : Fin n) (s : P.MemoryState <| J + F.ell),
      Summable (fun t => absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ∧
      (∑' t, absoluteMemoryEdgeKernel A n rho theta i .all s t *
        P.memoryWeight v t) ≤ CE * P.memoryWeight v s) →
    ∀ B : ℕ,
      (∑' H : MemoryHistory A n,
        if H.Valid ∧ H.DistinctBirths ∧ ¬ H.Truncated B then ‖H.Weight rho theta‖ else 0) ≤
        (2 : ℝ) ^ (((n * ((J + F.ell) * Fintype.card P.BigGroup) : ℕ) : ℤ) - (B : ℤ)) *
          CG ^ (n + 1) * CE ^ n * initialMemoryBoundaryMass A n

end

/-! Equality phases affect only the local operations containing their births. -/

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

def lowRankHistoryExpression {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset <| Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B) : ℂ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
      H.Weight rho theta else 0

def LowRankMemoryTask : Prop :=
  ∀ (F : FixedData) (P : PrimeGroups) (J m n B : ℕ) (A : Model F P J m)
    (rho theta CG CE CA : ℝ), 0 ≤ CG → 0 < CE → CE ≤ CA →
    (∀ s : P.MemoryState <| J + F.ell, 0 ≤ P.memoryMass F J n s) →
    (∀ (i : Fin <| n + 1)
      (phi : (s t : P.MemoryState <| J + F.ell) → GhostChoice s t → ℂ),
      (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J n)
        (projectKernel (fun s => P.memorySize s ≤ B)
          <| memoryGhostKernel F J n rho i phi) CG) →
    (∀ (i : Fin n)
      (phi : (s t : P.MemoryState <| J + F.ell) → EdgeChoice A s → ℂ),
      (∀ s t c, ‖phi s t c‖ ≤ 1) →
      NormBound (P.memoryMass F J n)
        (projectKernel (fun s => P.memorySize s ≤ B)
          <| memoryEdgeKernel A n rho theta i .all phi) CA) →
    (∀ i : Fin n,
      NormBound (P.memoryMass F J n)
        (projectKernel (fun s => P.memorySize s ≤ B)
          <| memoryEdgeKernel A n rho theta i .all fun _ _ _ => 1) CE) →
    ∀ pi : Finset <| Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B,
      BirthCollection pi →
      ‖lowRankHistoryExpression A n B rho theta pi‖ ≤
        initialMemoryBoundaryMass A n * CG ^ (n + 1) * CE ^ n *
          (CA / CE) ^ (2 * birthRank pi)

end

/-! Chronological dependent births retain their reciprocal-prime savings. -/

open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

def highRankHistoryExpression {F : FixedData} {P : PrimeGroups} {J m : ℕ}
    (A : Model F P J m) (n B : ℕ) (rho theta : ℝ)
    (pi : Finset <| Finset <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) n B) : ℝ :=
  ∑' H : MemoryHistory A n,
    if H.Valid ∧ H.Truncated B ∧ birthEvent (H.performedFin B) (H.valueFin B) pi then
      ‖H.Weight rho theta‖ else 0

def HighRankMemoryTask (F : FixedData) (r : MemoryParameters F) : Prop :=
  GhostRowsTask → MemoryEdgeAbsoluteTask F r →
  ∀ (m : ℕ) (C₁ : ℝ), ∃ Ch : ℝ, 0 ≤ Ch ∧ ∀ J : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ P : PrimeGroups,
    P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ L x ^ C₁ →
    ∀ theta : ℝ,
    ∀ pi : Finset <| Finset
      <| Fin <| Fintype.card <| BirthAddress P (J + F.ell) (N x) <| memoryCutoff x,
      BirthCollection pi →
      highRankHistoryExpression A (N x) (memoryCutoff x) r.rho theta pi ≤
        L x ^ (Ch * (N x + 1 : ℕ)) *
          (C / Real.exp (L x ^ F.c)) ^ birthRank pi

end Erdos821.S2Core
