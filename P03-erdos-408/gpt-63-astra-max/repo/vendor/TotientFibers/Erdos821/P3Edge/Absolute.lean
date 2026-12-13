module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Erdos821.S2.PhysicalCompatibility
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Ring.IsFormallyReal

@[expose] public noncomputable section

namespace Erdos821.P3Edge

section
attribute [local instance] Classical.propDecidable

-- Finite set of multisets with bounded card over a finite alphabet.
lemma finite_multiset_bounded (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :
    Set.Finite {z : Multiset α | z.card ≤ N} := by
  classical
  -- Work with subtype
  let S : Set <| Multiset α := {z | z.card ≤ N}
  suffices h : Finite S by exact h
  -- Inject counts into finite pi type
  let F := (a : α) → Fin (N + 1)
  have hFinF : Finite F := inferInstance
  let f : S → F := fun z a =>
    ⟨z.val.count a, Nat.lt_succ_of_le <| le_trans (Multiset.count_le_card a z.val) z.property⟩
  have hfinj : Function.Injective f := by
    intro ⟨z1, h1⟩ ⟨z2, h2⟩ heq
    simp only [S, Set.mem_ofPred_eq] at h1 h2
    -- heq : f ⟨z1,h1'⟩ = f ⟨z2,h2'⟩, need counts equal
    have hcount : ∀ a : α, z1.count a = z2.count a := by
      intro a
      have h : f ⟨z1, h1⟩ a = f ⟨z2, h2⟩ a := by rw [heq]
      simp only [f] at h
      exact congrArg Fin.val h
    -- Multisets determined by counts
    simp [show z1 = z2 by
      ext a
      exact hcount a]
  exact Finite.of_injective f hfinj

lemma pow_groups_le_rpow (C : ℝ) (hC : 0 < C) (cardGroups : ℕ) (C0 L K : ℝ)
    (_hC0 : 0 < C0) (hL1 : 1 < L) (hK0 : 0 ≤ K) (hK : C0 * Real.log C ≤ K)
    (hcard : (cardGroups : ℝ) ≤ C0 * Real.log L) :
    C ^ cardGroups ≤ L ^ K := by
  classical
  have hLpos := lt_trans zero_lt_one hL1
  have hlogL_nonneg := le_of_lt <| Real.log_pos hL1
  by_cases hC1 : 1 ≤ C
  · -- C ≥ 1, log C ≥ 0, use exp monotonic with card bound (preserves direction since log C ≥ 0)
    have hlogC_nonneg := Real.log_nonneg hC1
    have hCpow_eq : C ^ cardGroups = Real.exp (Real.log C * (cardGroups : ℝ)) := by
      have h1 : C ^ (cardGroups : ℝ) = Real.exp (Real.log C * (cardGroups : ℝ)) :=
        (Real.rpow_def_of_pos hC _).symm ▸ rfl
      -- Actually rpow_def: C^(card:ℝ) (rpow) = exp(log C * card). And rpow_natCast: C^(card:ℝ) (rpow) = C^card (Nat pow). Good!
      rw [Real.rpow_natCast C cardGroups] at h1
      -- h1 : C^card (Nat) = exp(...)? Wait h1 after rw? Let's be careful:
      -- h1 originally: C^(card:ℝ) (rpow) = exp(...). h2: C^(card:ℝ) (rpow) = C^card (Nat). So rw h2 at h1 replaces LHS rpow with Nat pow? Actually h1 LHS is rpow, h2 LHS is rpow, RHS Nat pow. rw h2 at h1 replaces rpow in h1 with Nat pow, giving Nat pow = exp. Good!
      exact h1
    -- Actually rpow_def: L^K = exp(log L * K). Need K*log L vs log L*K? Same via mul_comm. Good!
    rw [hCpow_eq, show L ^ K = Real.exp (K * Real.log L) by
      have h1 : L ^ K = Real.exp (Real.log L * K) := Real.rpow_def_of_pos hLpos K
      rw [mul_comm] at h1
      exact h1]
    apply Real.exp_le_exp.mpr
    -- Need log C * card ≤ K * log L
    nlinarith
  · -- C < 1 (with 0<C<1), bound LHS ≤1 ≤ RHS (since K≥0, L>1 ⇒ L^K ≥1)
    push Not at hC1
    have hLHS_le_one : C ^ cardGroups ≤ (1:ℝ) := pow_le_one₀ hC.le <| le_of_lt hC1
    have hRHS_ge_one : (1:ℝ) ≤ L ^ K := by
      -- 1^K =1 ≤ L^K since 1≤L and 0≤K (rpow monotonic in base? Need Real.one_le_rpow?)
      have h2 : (1:ℝ) ^ K ≤ L ^ K := Real.rpow_le_rpow zero_le_one hL1.le hK0
      rwa [Real.one_rpow K] at h2
    linarith

end

section
attribute [local instance] Classical.propDecidable
variable {α : Type*} [Fintype α] [DecidableEq α]

-- Finite set of multisets of fixed card over a finite alphabet.

-- Multiset factorial denominator.
def multFact (z : Multiset α) : ℝ :=
  ∏ u ∈ z.toFinset, (z.count u |>.factorial : ℝ)

omit [Fintype α] in
lemma multFact_pos (z : Multiset α) : 0 < multFact z := by
  unfold multFact
  apply Finset.prod_pos
  intro u _
  positivity

end

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable

section
variable (q : ℝ) (hq0 : 0 < q) (F : FixedData) (n : ℕ) (i : Fin <| n + 1)

include hq0 in
lemma visitQ_pos :
    0 < visitQ q n i := by
  unfold visitQ
  split
  · exact Real.sqrt_pos.mpr hq0
  · exact hq0

lemma eta_lt_one : eta F n i < 1 := by
  unfold eta
  have h := visitQ_pos F.q F.q_pos n i
  linarith

end

lemma fresh_sum_eq {α : Type*} [Fintype α] [DecidableEq α] (mu : α → ℝ) (k : ℕ) :
    ∑ p : Fin k → α, ∏ i, mu (p i) = (∑ a, mu a) ^ k := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset α))
    fun _ : Fin k => mu
  have lhs : (∏ _i : Fin k, ∑ _j : α, mu _j) = (∑ a, mu a) ^ k := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have rhs : (∑ x ∈ Fintype.piFinset fun _ : Fin k => (Finset.univ : Finset α), ∏ i, mu (x i))
      = ∑ p : Fin k → α, ∏ i, mu (p i) := by
    rw [Fintype.piFinset_univ]
  -- h1 : ∏ i, ∑ j∈univ, mu j = ∑ x∈piFinset, ...
  -- lhs/rhs convert to match h1 (up to ∑ j∈univ vs ∑ j, which are defeq as both sum over univ)
  linarith

lemma norm_imaginaryPower (n : ℕ) (ζ : ℝ) : ‖imaginaryPower n ζ‖ = 1 := by
  unfold imaginaryPower
  rw [Complex.norm_exp]
  rw [show (ζ * Real.log (↑n : ℝ) * Complex.I).re = 0 by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring, Real.exp_zero]

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

end

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

lemma mu_pos_of_V_pos (g : P.Group) (hV : 0 < P.V g) (p : P.Prime g) :
    0 < P.mu g p := by
  unfold PrimeGroups.mu
  have hp : 0 < (p.val : ℝ) := by
    exact_mod_cast P.prime g p.val p.property |>.pos
  positivity

lemma mu_sum_eq_one (g : P.Group) (hV : P.V g ≠ 0) :
    ∑ p : P.Prime g, P.mu g p = 1 := by
  have h1 : ∑ p : P.Prime g, P.mu g p
      = ∑ p ∈ P.primes g, (P.V g * (p : ℝ))⁻¹ := by
    apply Finset.sum_bij fun p _ => p.val
    · simp
    · simp
    · simp
    · intro p _
      rfl
  rw [h1]
  simp_rw [mul_inv, ← Finset.mul_sum]
  exact inv_mul_cancel₀ <| by
    have : P.V g = ∑ p ∈ P.primes g, (p : ℝ)⁻¹ := rfl
    rwa [this] at hV

/-- Free-label integrations collapse to one, uniformly in J. -/
lemma auxMass_sum_eq_one (ν : Pattern P J F.ell m) (hV : ∀ g, P.V g ≠ 0) :
    ∑ u : P.Aux J, ν.auxMass u = 1 := by
  classical
  simp only [Pattern.auxMass]
  -- Do it in two stages: groups outer, slots inner via fresh_sum_eq.
  have hstep := fun g =>
    fresh_sum_eq (P.mu g) J
  have h2 : (∑ u : P.Aux J, ∏ g : P.Group, ∏ i : Fin J, P.mu g (u g i))
      = ∏ g : P.Group, ∑ w : Fin J → P.Prime g, ∏ i : Fin J, P.mu g (w i) := by
    have h3 := Finset.prod_univ_sum (fun g => (Finset.univ : Finset (Fin J → P.Prime g)))
      fun (g : P.Group) => fun w : Fin J → P.Prime g => ∏ i : Fin J, P.mu g (w i)
    have lhs : (∏ _g : P.Group, ∑ _w : Fin J → P.Prime _, ∏ _i : Fin J, P.mu _ _) =
        ∏ g : P.Group, ∑ w : Fin J → P.Prime g, ∏ i : Fin J, P.mu g (w i) := rfl
    have rhs : (∑ x ∈ Fintype.piFinset fun _ : P.Group => (Finset.univ : Finset (Fin J → P.Prime _)),
        ∏ g : P.Group, ∏ i : Fin J, P.mu g (x g i))
        = ∑ u : P.Aux J, ∏ g : P.Group, ∏ i : Fin J, P.mu g (u g i) := by
      rw [Fintype.piFinset_univ]
    have h3' := h3
    rw [lhs, rhs] at h3'
    exact h3'.symm
  rw [h2]
  simp_rw [hstep, mu_sum_eq_one _ <| hV _, one_pow, Finset.prod_const_one]

open Erdos821.S2Core

variable (A : Model F P J m) {n : ℕ} (i : Fin n)

section
variable (s : P.MemoryState <| J + F.ell) (c : EdgeChoice A s)

def targetSmall : P.SmallResidues :=
  translateSmallResidues
    (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
    (Erdos821.S2Core.permuteActive c.1 s).1

def targetMem (g : P.BigGroup) : P.Memory (g : P.Group) :=
  translateMemory
    (edgeDelta A (A.pattern c.2.2.1) (edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
    <| deleteMemoryIndices (Erdos821.S2Core.permuteActive c.1 s |>.2.2 g) (retrievedIndices c.2.2.2.2 g) +
      storedMemory (Erdos821.S2Core.permuteActive c.1 s |>.2.1 (g : P.Group)) (c.2.2.2.2.1 g)

end

variable (s t : P.MemoryState <| J + F.ell) (c : EdgeChoice A s)
  (h : edgeChoiceValid A .all i s t c)
include h

lemma valid_target_small :
    t.1 = targetSmall A i s c := by
  have h2 : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
      (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [edgeChoiceValid] using h.1
  have h3 := h2.2.2.2.2.1
  exact h3

lemma valid_target_mem (g : P.BigGroup) :
    t.2.2 g = targetMem A i s c g := by
  have h2 : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
      (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [edgeChoiceValid] using h.1
  have hmem := h2.2.2.2.2.2 g |>.2.2.2.2
  exact hmem

end

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {x : ℝ}

/-- Logarithmic scale exceeds one from `x ≥ 3`. -/
lemma one_lt_L (hx : 3 ≤ x) : 1 < L x := by
  unfold L
  exact lt_of_eq_of_lt (Real.log_exp 1).symm <| lt_of_lt_of_le (Real.log_lt_log (Real.exp_pos 1) <| lt_trans Real.exp_one_lt_d9 <| by norm_num) <| Real.log_le_log (by norm_num) hx

lemma V_pos_of_adm {x : ℝ} (hP : P.Admissible F x) (g : P.Group) : 0 < P.V g :=
  lt_of_lt_of_le F.vMin_pos ((hP.2.2.2.2.1 g).1)

/-- Big primes are large: from admissibility. -/
lemma big_prime_ge {x : ℝ} (hP : P.Admissible F x)
    (g : P.BigGroup) (p : P.Prime g.val) : Real.exp (L x ^ F.c) ≤ (p.val : ℝ) := by
  have h := hP.2.2.2.2.2 g.val p.val p.property
  -- hP.2.2.2 : ∀ g p, p ∈ primes g → if big g then ... ; g.val has big = true
  grind

/-- `N x + 1` grows at most linearly in `L x` once `1 ≤ L x`. -/
lemma Nx_add_one_le (hx : 1 ≤ L x) : ((N x + 1 : ℕ) : ℝ) ≤ 5 * L x := by
  have hrpow52 : L x ^ ((52 : ℝ) / 100) ≤ L x := by
    exact le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le hx <| by norm_num)
      <| Real.rpow_one _
  have hR : ((R x : ℕ) : ℝ) ≤ L x ^ ((52 : ℝ) / 100) + 1 := by
    have h := Nat.ceil_lt_add_one (a := L x ^ ((52 : ℝ) / 100))
      <| Real.rpow_nonneg (le_trans zero_le_one hx) <| (52 : ℝ) / 100
    -- h : ↑⌈(Lx)^0.52⌉₊ < (Lx)^0.52 + 1 ; R x is exactly that ceil
    simpa [R] using le_of_lt h
  have hN : ((N x : ℕ) : ℝ) ≤ 4 * L x := by
    rw [show ((N x : ℕ) : ℝ) = 2 * ((R x : ℕ) : ℝ) by simp [N]]
    calc _ ≤ 2 * (L x ^ ((52 : ℝ) / 100) + 1) := by
            apply mul_le_mul_of_nonneg_left hR <| by norm_num
      _ ≤ 2 * (L x + 1) := by
            linarith [hrpow52]
    linarith [hx]
  push_cast
  linarith [hN, hx]

/-- Exponential of a positive power dominates: single Taylor term. -/
lemma exp_ge_pow_div (y : ℝ) (hy : 0 ≤ y) (k : ℕ) :
    y ^ k / (k.factorial : ℝ) ≤ Real.exp y := by
  have hnn : ∀ i ∈ Finset.range <| k + 1, (0:ℝ) ≤ y ^ i / (i.factorial : ℝ) := by
    intro i _
    apply div_nonneg <| pow_nonneg hy _
    positivity
  exact le_trans (Finset.single_le_sum hnn <| Finset.mem_range.mpr <| Nat.lt_succ_self k)
    <| Real.sum_le_exp_of_nonneg hy <| k + 1

/-- Fixed-data constant: how many Taylor terms dominate `L x`. -/
def taylorTerms (F : FixedData) : ℕ := ⌈2 / F.c⌉₊ + 1

lemma taylorTerms_pos_c (F : FixedData) : 0 < F.c :=
  lt_trans (lt_trans F.a_pos F.ab) F.bc

lemma taylorTerms_mul (F : FixedData) :
    2 ≤ F.c * (taylorTerms F : ℝ) := by
  have hc := taylorTerms_pos_c F
  unfold taylorTerms
  have h1 : (2 / F.c : ℝ) ≤ ((⌈2 / F.c⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : ((⌈2 / F.c⌉₊ : ℕ) : ℝ) ≤ ((⌈2 / F.c⌉₊ + 1 : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    omega
  have h3 : F.c * (2 / F.c) = 2 := by field_simp
  nlinarith

/-- For large `L x`, primes exceed twice the auxiliary sum. -/
lemma exp_pow_ge_ten_mul (hx : 1 ≤ L x)
    (hL : 10 * (taylorTerms F |>.factorial : ℝ) ≤ L x) :
    10 * L x ≤ Real.exp (L x ^ F.c) := by
  set k := taylorTerms F with hk
  have hterm := exp_ge_pow_div (L x ^ F.c) (Real.rpow_nonneg (le_trans zero_le_one hx) _) k
  -- ((Lx)^c)^k = (Lx)^(c*k), and c*k ≥ 2 so (Lx)^(c*k) ≥ (Lx)^2
  have hpow : (L x ^ F.c) ^ k = L x ^ (F.c * (k : ℝ)) := by
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul <| le_trans zero_le_one hx]
  have hL2 :=
    Real.rpow_le_rpow_of_exponent_le hx <| taylorTerms_mul F
  have hL2eq : L x ^ (2:ℝ) = L x * L x := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, pow_two]
  have hkpos : (0:ℝ) < (k.factorial : ℝ) := by positivity
  have hLx_pos := lt_of_lt_of_le zero_lt_one hx
  have hterm2 : L x ^ (F.c * k) / (k.factorial : ℝ) ≤ Real.exp (L x ^ F.c) := by
    have h2 : (L x ^ F.c) ^ k / (k.factorial : ℝ) ≤ Real.exp (L x ^ F.c) := by
      linarith [(exp_ge_pow_div (L x ^ F.c)
        (Real.rpow_nonneg (le_of_lt hLx_pos) _) k)]
    rwa [hpow] at h2
  have hstep : L x ^ (2:ℝ) / (k.factorial : ℝ) ≤ Real.exp (L x ^ F.c) := by
    exact le_trans (by
      gcongr) hterm2
  have hfin : 10 * L x ≤ L x * L x / (k.factorial : ℝ) := by
    rw [le_div_iff₀ hkpos]
    nlinarith [(mul_le_mul_of_nonneg_right hL <| le_of_lt hLx_pos)]
  exact le_trans hfin <| le_of_eq_of_le (by rw [hL2eq]) hstep

/-- Auxiliary sum is at most `n+1`. -/
lemma eta_sum_le (n : ℕ) : ∑ i : Fin (n + 1), eta F n i ≤ ((n + 1 : ℕ) : ℝ) := by
  have h := Finset.sum_le_card_nsmul Finset.univ (eta F n) (1:ℝ)
    fun i _ => le_of_lt <| eta_lt_one F n i
  simpa using h

/-- Baseline is at least one half for large `x`. -/
lemma baseline_ge_half {x : ℝ} (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n : ℕ) (hn : n = N x)
    (hL : 10 * (taylorTerms F |>.factorial : ℝ) ≤ L x)
    (g : P.BigGroup) (p : P.Prime g.val) :
    (1:ℝ)/2 ≤ baselinePrime F n p.val := by
  have hS : ∑ i : Fin (n + 1), eta F n i ≤ 5 * L x := by
    have h1 : ∑ i : Fin (n + 1), eta F n i ≤ ((n + 1 : ℕ) : ℝ) := eta_sum_le n
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 5 * L x := by
      rw [hn]; exact Nx_add_one_le hx1
    linarith
  have hpge := big_prime_ge hP g p
  have hexp := exp_pow_ge_ten_mul hx1 hL
  have hSp : (∑ i : Fin (n + 1), eta F n i) / (p.val : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ <| lt_of_lt_of_le (Real.exp_pos _) hpge]
    linarith
  have hdiv : ((p.val : ℝ))⁻¹ * (∑ i : Fin (n + 1), eta F n i)
      = (∑ i : Fin (n + 1), eta F n i) / (p.val : ℝ) := by
    rw [div_eq_mul_inv, mul_comm]
  rw [← show (1:ℝ) - 1/2 = 1/2 by norm_num]
  unfold baselinePrime
  linarith

/-- Tilted densities are positive for large `x`. -/
lemma tiltedMu_pos {x : ℝ} (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n : ℕ) (hn : n = N x)
    (hL : 10 * (taylorTerms F |>.factorial : ℝ) ≤ L x)
    (g : P.BigGroup) (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
  unfold tiltedMu
  apply inv_pos.mpr
  apply mul_pos
  · apply mul_pos
    · exact V_pos_of_adm hP g.val
    · exact_mod_cast P.prime g.val p.val p.property |>.pos
  · have hb := baseline_ge_half hx1 hP n hn hL g p
    linarith

/-- Fresh tilted mass per big group is at most two for large `x`. -/
lemma tiltedMu_sum_le_two {x : ℝ} (hx1 : 1 ≤ L x)
    (hP : P.Admissible F x) (n : ℕ) (hn : n = N x)
    (hL : 10 * (taylorTerms F |>.factorial : ℝ) ≤ L x)
    (g : P.BigGroup) : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2 := by
  have hb :=
    baseline_ge_half hx1 hP n hn hL g
  have hinv : ∀ p : P.Prime g.val, (baselinePrime F n p.val)⁻¹ ≤ 2 := by
    intro p
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
    exact inv_le_inv₀ (lt_of_lt_of_le (by norm_num) <| hb p) (by norm_num) |>.mpr <| hb p
  calc _
      = ∑ p : P.Prime g.val, P.mu g.val p * (baselinePrime F n p.val)⁻¹ := by
        apply Finset.sum_congr rfl
        intro p _
        unfold tiltedMu PrimeGroups.mu
        rw [mul_inv]
    _ ≤ ∑ _p : P.Prime g.val, P.mu g.val _p * 2 := by
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left <| hinv p
        exact mu_pos_of_V_pos g.val (V_pos_of_adm hP g.val) p |>.le
    _ = 2 := by
        rw [← Finset.sum_mul, mu_sum_eq_one g.val <| ne_of_gt <| V_pos_of_adm hP g.val,
          one_mul]

end
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (A : Model F P J m) {n : ℕ} (i : Fin n)

def mkTarget (s : P.MemoryState <| J + F.ell) :
    EdgeChoice A s × P.Labels (J + F.ell) → P.MemoryState (J + F.ell) :=
  fun p => (targetSmall A i s p.1, p.2, fun g => targetMem A i s p.1 g)

lemma mkTarget_eq (s t : P.MemoryState <| J + F.ell) (c : EdgeChoice A s)
    (h : edgeChoiceValid A .all i s t c) :
    t = mkTarget A i s (c, t.2.1) := by
  have h3 : t.2.2 = targetMem A i s c := by
    funext g
    exact valid_target_mem A i s t c h g
  simp only [mkTarget]
  apply Prod.ext
  · exact valid_target_small A i s t c h
  · apply Prod.ext
    · rfl
    · exact h3

lemma row_valid_set_finite (s : P.MemoryState <| J + F.ell) :
    Set.Finite {t : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  classical
  exact Set.finite_univ.image _ |>.subset <| by
    intro t ht
    obtain ⟨c, hc⟩ := ht
    exact ⟨(c, t.2.1), Set.mem_univ _, mkTarget_eq A i s t c hc |>.symm⟩

end

section
variable (r : MemoryParameters F) (z : P.MemoryState <| J + F.ell)

lemma memoryWeight_pos :
    0 < P.memoryWeight r.v z := by
  exact pow_pos (lt_trans zero_lt_one r.v_gt) _

lemma memoryWeight_nonneg :
    0 ≤ P.memoryWeight r.v z :=
  memoryWeight_pos r z |>.le

end

section
variable (A : Model F P J m) (n : ℕ) (rho theta : ℝ) (i : Fin n)
  (s t : P.MemoryState <| J + F.ell)

lemma absoluteMemoryEdgeKernel_nonneg :
    0 ≤ absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  unfold absoluteMemoryEdgeKernel
  apply mul_nonneg <| edgeSymmetryFactor_nonneg P _
  apply Finset.sum_nonneg
  intro c _
  split_ifs with hc
  · exact norm_nonneg _
  positivity

lemma norm_cast_absolute :
    ‖((absoluteMemoryEdgeKernel A n rho theta i .all s t : ℝ) : ℂ)‖ =
      absoluteMemoryEdgeKernel A n rho theta i .all s t := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg <| absoluteMemoryEdgeKernel_nonneg A n rho theta i s t]

end

lemma edgeSymmetryFactor_pos (P : PrimeGroups) (M : ℕ) :
    0 < edgeSymmetryFactor P M := by
  unfold edgeSymmetryFactor
  have hcard : 0 < (Fintype.card <| P.Permutations M : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  positivity

lemma edgeSymmetryFactor_ne_zero (P : PrimeGroups) (M : ℕ) :
    edgeSymmetryFactor P M ≠ 0 :=
  ne_of_gt <| edgeSymmetryFactor_pos P M

section
variable (A : Model F P J m)

lemma absKernel_eq (n : ℕ) (rho theta : ℝ) (i : Fin n)
    (s t : P.MemoryState <| J + F.ell) :
    absoluteMemoryEdgeKernel A n rho theta i .all s t =
      edgeSymmetryFactor P (J + F.ell) * ∑ c : EdgeChoice A s,
        if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := rfl

variable {n : ℕ} (rho theta : ℝ) (i : Fin n) (s : P.MemoryState <| J + F.ell)

lemma row_kernel_support_subset :
    {t | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} ⊆
      {t | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [absKernel_eq] at ht
  have hsum : (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 := by
    intro h0
    apply ht
    rw [h0, mul_zero]
  by_contra hnone
  push Not at hnone
  have hall : ∀ c : EdgeChoice A s, (if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    intro c
    simp [hnone c]
  exact hsum <| by
    simp [hall]

lemma row_kernel_set_finite :
    Set.Finite {t | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := row_valid_set_finite A i s |>.subset <| row_kernel_support_subset A rho theta i s

end

lemma row_summable (F : FixedData) (r : MemoryParameters F)
    (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (s : P.MemoryState <| J + F.ell) :
    Summable fun t => ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t := by
  classical
  have hfin := row_kernel_set_finite A r.rho theta i s
  have hsup : Function.support (fun t => ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) ⊆
      {t | absoluteMemoryEdgeKernel A n r.rho theta i .all s t ≠ 0} := by
    intro t ht
    simp only [Function.support, Set.mem_ofPred_eq] at ht ⊢
    intro h0
    apply ht
    rw [h0]
    simp
  have hfin2 :=
    hfin.subset hsup
  exact summable_of_hasFiniteSupport hfin2

lemma card_le_of_valid (s t b c M : ℕ) (hb : b ≤ M)
    (h : t = s - b + c) : s ≤ t + M := by
  omega

section
variable (A : Model F P J m) {n : ℕ}

lemma source_card_bound (i : Fin n)
    (s t : P.MemoryState <| J + F.ell) (c : EdgeChoice A s)
    (h : edgeChoiceValid A .all i s t c) (g : P.BigGroup) :
    (s.2.2 g).card ≤ (t.2.2 g).card + (J + F.ell) := by
  have h2 : rawEdgeValid A (A.pattern c.2.2.1) (edgeForward i) c.2.2.2.1
      (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 := by
    simpa [edgeChoiceValid] using h.1
  have hcard := rawEdgeValid_memory_card A (A.pattern c.2.2.1) (edgeForward i)
    c.2.2.2.1 (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2 h2 g
  -- hcard : (permute t).2.2 g card = (permute s).2.2 g card - ... + ...
  -- permute preserves memories definitionally
  have ht : (Erdos821.S2Core.permuteActive c.2.1 t |>.2.2 g).card = (t.2.2 g).card := rfl
  have hs : (Erdos821.S2Core.permuteActive c.1 s |>.2.2 g).card = (s.2.2 g).card := rfl
  rw [ht, hs] at hcard
  -- B, C cards ≤ J+ell
  have hb : (c.2.2.2.2.2.1 g).card ≤ J + F.ell := by
    calc (c.2.2.2.2.2.1 g).card ≤ Fintype.card (Fin <| J + F.ell) := Finset.card_le_univ _
      _ = J + F.ell := Fintype.card_fin _
  have hc : (c.2.2.2.2.1 g).card ≤ J + F.ell := by
    calc (c.2.2.2.2.1 g).card ≤ Fintype.card (Fin <| J + F.ell) := Finset.card_le_univ _
      _ = J + F.ell := Fintype.card_fin _
  -- hcard : tcard = scard - bcard + ccard
  exact card_le_of_valid _ _ _ _ _ hb hcard

-- Column valid set is finite via bounded memories.
lemma col_valid_set_finite (i : Fin n)
    (t : P.MemoryState <| J + F.ell) :
    Set.Finite {s : P.MemoryState (J + F.ell) | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  classical
  let bound := fun g => (t.2.2 g).card + (J + F.ell)
  have hmem_fin : ∀ g : P.BigGroup, Set.Finite {z : P.Memory (g : P.Group) | z.card ≤ bound g} := fun g => finite_multiset_bounded (P.Particle (g : P.Group)) <| bound g
  have hpi :=
    Set.Finite.pi hmem_fin
  have hsmall : Set.Finite (Set.univ : Set P.SmallResidues) := Set.finite_univ
  have hlabels : Set.Finite (Set.univ : Set (P.Labels <| J + F.ell)) := Set.finite_univ
  have hprod_labels :=
    hlabels.prod hpi
  have hprod :=
    hsmall.prod hprod_labels
  exact hprod.subset <| by
    intro s hs
    obtain ⟨c, hc⟩ := hs
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_pi, Set.mem_ofPred_eq, true_and] at ⊢
    intro g _
    have hb := source_card_bound A i s t c hc g
    simp only [bound] at hb ⊢
    exact hb

variable (rho theta : ℝ) (i : Fin n) (t : P.MemoryState <| J + F.ell)

lemma col_kernel_support_subset :
    {s | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} ⊆
      {s | ∃ c : EdgeChoice A s, edgeChoiceValid A .all i s t c} := by
  intro s hs
  simp only [Set.mem_ofPred_eq] at hs ⊢
  rw [absKernel_eq] at hs
  have hsum : (∑ c : EdgeChoice A s, if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 := by
    intro h0
    apply hs
    rw [h0, mul_zero]
  by_contra hnone
  push Not at hnone
  have hall : ∀ c : EdgeChoice A s, (if edgeChoiceValid A .all i s t c then ‖edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    intro c
    simp [hnone c]
  exact hsum <| by
    simp [hall]

lemma col_kernel_set_finite :
    Set.Finite {s | absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := col_valid_set_finite A i t |>.subset <| col_kernel_support_subset A rho theta i t

end

lemma col_summable (F : FixedData) (r : MemoryParameters F)
    (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (t : P.MemoryState <| J + F.ell) :
    Summable fun s => P.memoryMass F J n s * ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s := by
  classical
  have hfin := col_kernel_set_finite A r.rho theta i t
  have hsup : Function.support (fun s => P.memoryMass F J n s * ‖((absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v s) ⊆
      {s | absoluteMemoryEdgeKernel A n r.rho theta i .all s t ≠ 0} := by
    intro s hs
    simp only [Function.support, Set.mem_ofPred_eq] at hs ⊢
    intro h0
    apply hs
    rw [h0]
    simp
  have hfin2 :=
    hfin.subset hsup
  exact summable_of_hasFiniteSupport hfin2

end Erdos821.P3Edge
