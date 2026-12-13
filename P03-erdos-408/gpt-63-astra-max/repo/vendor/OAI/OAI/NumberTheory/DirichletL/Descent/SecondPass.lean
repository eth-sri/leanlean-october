module

public import OAI.NumberTheory.DirichletL.Descent.HybridBound
public import OAI.NumberTheory.DirichletL.CubicSieve.Sharp
public import OAI.NumberTheory.DirichletL.Inversion.SecondFibers
public import OAI.NumberTheory.DirichletL.Descent.GeneratorTransport

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section
open scoped Classical
open CanonicalQuadraticSieve CompletedGauss

section
variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem hybrid_sharp_cubic_factor :
    ∃ C : ℝ, 0 < C ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ L →
      (K * N * B) ^ (ε / 2) * CubicSieve.sieveNorm N (2 * L) ≤
        C * (K * N * B * L) ^ ε * (N + L + (N * L) ^ᵣ (2 / 3)) := by
  obtain ⟨C, hC, hb⟩ := CubicSieve.sieveNorm_sharp (ε / 2) <| by positivity
  refine ⟨2 * C * (2 : ℝ) ^ (ε / 2), by positivity, ?_⟩
  intro K N B L hK hN hB hL
  let Q := K * N * B * L
  have hQ0 : 0 < Q := by dsimp only [Q]; positivity
  have hKNB : K * N * B ≤ Q := le_mul_of_one_le_right (by positivity) hL
  have hNL : N * L ≤ Q := by
    have hh := le_mul_of_one_le_left (by positivity : 0 ≤ N * L) <| one_le_mul_of_one_le_of_one_le hK hB
    convert hh using 1 ; dsimp only [Q] ; ring
  have hdouble (t : ℝ) : (N * (2 * L)) ^ t = (2 : ℝ) ^ t * (N * L) ^ t := by
    rw [show N * (2 * L) = 2 * (N * L) by ring, Real.mul_rpow (by norm_num) <| by positivity]
  have h23 : (2 : ℝ) ^ᵣ (2 / 3) ≤ 2 := le_of_le_of_eq (Real.rpow_le_rpow_of_exponent_le (by norm_num) <| by norm_num) <| Real.rpow_one _
  have hshape : N + 2 * L + (N * (2 * L)) ^ᵣ (2 / 3) ≤
      2 * (N + L + (N * L) ^ᵣ (2 / 3)) := by
    rw [hdouble]
    have hh := mul_le_mul_of_nonneg_right h23 <| Real.rpow_nonneg (by positivity : 0 ≤ N * L) (2 / 3 : ℝ)
    linarith
  have hcost : (K * N * B) ^ (ε / 2) * (N * L) ^ (ε / 2) ≤ Q ^ ε := by
    calc
      _ ≤ Q ^ (ε / 2) * Q ^ (ε / 2) := by
        gcongr
      _ = _ := by rw [← Real.rpow_add hQ0]; simp
  calc
    _ ≤ (K * N * B) ^ (ε / 2) *
        (C * (N * (2 * L)) ^ (ε / 2) * (2 * (N + L + (N * L) ^ᵣ (2 / 3)))) :=
      le_trans (mul_le_mul_of_nonneg_left (hb N (2 * L) hN <| by linarith) <| Real.rpow_nonneg (by positivity) _) <| by
      gcongr
    _ = 2 * C * (2 : ℝ) ^ (ε / 2) *
        ((K * N * B) ^ (ε / 2) * (N * L) ^ (ε / 2)) * (N + L + (N * L) ^ᵣ (2 / 3)) := by
      rw [hdouble]
      ring
  gcongr

theorem hybridRow_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ K N B L : ℝ, 1 ≤ K → 1 ≤ N → 1 ≤ B → 1 ≤ L →
    ∀ (rows nset bset Pset : EisIdeals)
      (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ),
      (∀ k ∈ rows, Admissible k ∧ 𝒩 k ≤ K) →
      (∀ n ∈ nset, CubicSieve.Admissible n ∧ 𝒩 n ≤ N) →
      (∀ b ∈ bset, primaryGenerator b ≠ 0 ∧ 𝒩 b ≤ B) →
      (∀ P ∈ Pset, CubicSieve.Admissible P ∧ L ≤ 𝒩 P ∧
        𝒩 P ≤ 2 * L) →
      (∀ P ∈ Pset, ‖a P‖ ≤ 1) → (∀ n ∈ nset, ∀ b ∈ bset, ‖beta n b‖ ≤ 1) →
      (∑ k ∈ rows, ‖hybridRow Pset nset bset a beta k‖ ^ 2) ≤
      C * (K * N * B * L) ^ ε * (K + N * B) * B * (N + L + (N * L) ^ᵣ (2 / 3)) := by
  obtain ⟨C0, hC0, he⟩ := hybridRow_energy_sieve_norm (ε / 2) <| by positivity
  obtain ⟨C1, hC1, hc⟩ := hybrid_sharp_cubic_factor ε hε
  refine ⟨C0 * C1, mul_pos hC0 hC1, ?_⟩
  intro K N B L hK hN hB hL rows nset bset Pset a beta hrows hn hb hP ha hbeta
  apply he K N B L hK hN hB rows nset bset Pset a beta hrows hn hb hP ha hbeta |>.trans
  convert (mul_le_mul_of_nonneg_left (hc K N B L hK hN hB hL)
    <| show 0 ≤ C0 * (K + N * B) * B by positivity) using 1 <;> ring

end
open SevenEighths.InverseInitialFibers IdealMobiusDivisorSum

abbrev InitialChild := EisIdeal × EisIdeal × Eis

def initialChild {J : ℕ} (x : InitialTuple J) : InitialChild :=
  (idealQuotient x.divisor x.common, x.divisor * x.residual,
    primaryGenerator x.divisor * x.frequency)

structure InitialSourceValid {J : ℕ} (x : InitialTuple J) : Prop where
  common_ne_zero : x.common ≠ 0
  residual_ne_zero : x.residual ≠ 0
  divisor_good : primaryGenerator x.divisor ≠ 0
  divisor_dvd : x.divisor ∣ x.common
  assigned_dvd : ∀ i, (x.assigned i).val ∣ x.common * x.residual

section
variable {J : ℕ}

section
variable (x : InitialTuple J) (hx : InitialSourceValid x)
include hx

theorem initialChild_valid :
    Valid x (initialChild x).1 (initialChild x).2.1 (initialChild x).2.2 := by
  have ht : idealQuotient x.divisor x.common * x.divisor = x.common := by
    rw [mul_comm, idealQuotient_mul hx.divisor_dvd]
  refine ⟨ht, rfl, hx.divisor_good, rfl, ?_⟩
  intro i
  change (x.assigned i).val ∣ idealQuotient x.divisor x.common * (x.divisor * x.residual)
  rw [← mul_assoc, ht]
  exact hx.assigned_dvd i

theorem initialChild_nonzero :
    (initialChild x).1 ≠ 0 ∧ (initialChild x).2.1 ≠ 0 := by
  have hD : x.divisor ≠ 0 := fun he => hx.divisor_good <| by simp [he]
  constructor
  · intro ht
    have he := initialChild_valid x hx |>.common_eq
    rw [ht, zero_mul] at he
    exact hx.common_ne_zero he.symm
  · exact mul_ne_zero hD hx.residual_ne_zero

end

def initialQuotientSet (source : Finset <| InitialTuple J) : EisIdeals :=
  source.image fun x => initialChild x |>.1

end

def initialDivisorWeight (J : ℕ) (c : InitialChild) : ℝ :=
  (idealDivisors c.2.1 |>.card : ℝ) ^ (J + 1) * (idealDivisors c.1 |>.card : ℝ) ^ J

section
variable {J : ℕ} (source : Finset <| InitialTuple J)
  (hsource : ∀ x ∈ source, InitialSourceValid x)
include hsource

theorem initialChild_fiber_weight (c : InitialChild)
    (ht : c.1 ≠ 0) (hf : c.2.1 ≠ 0) (w : InitialTuple J → ℝ)
    (hw : ∀ x ∈ source, w x ≤ 1) :
    (∑ x ∈ source with initialChild x = c, w x) ≤ initialDivisorWeight J c := by
  have hvalid : ∀ x ∈ source.filter (initialChild · = c), Valid x c.1 c.2.1 c.2.2 := by
    intro x hx
    obtain ⟨hxs, he⟩ := Finset.mem_filter.mp hx
    simpa only [he] using initialChild_valid x <| hsource x hxs
  calc
    _ ≤ (source.filter (fun x => initialChild x = c) |>.card : ℝ) :=
      le_of_le_of_eq (Finset.sum_le_sum fun x hx => hw x (Finset.mem_filter.mp hx).1) <| by simp
    _ ≤ _ := by
      have hh := valid_tuple_card_le_separated _ c.1 c.2.1 c.2.2 ht hf hvalid
      dsimp only [initialDivisorWeight]
      exact_mod_cast hh

theorem initial_energy_projection
    (labels : EisIdeals) (rows : Finset Eis)
    (hlabels : ∀ f ∈ labels, f ≠ 0)
    (hchild : ∀ x ∈ source, (initialChild x).2.1 ∈ labels ∧ (initialChild x).2.2 ∈ rows)
    (w : InitialTuple J → ℝ) (hw : ∀ x ∈ source, w x ≤ 1) (F : InitialChild → ℂ) :
    (∑ x ∈ source, w x * ‖F <| initialChild x‖ ^ 2) ≤
      ∑ t ∈ initialQuotientSet source, (idealDivisors t |>.card : ℝ) ^ J *
        ∑ f ∈ labels, (idealDivisors f |>.card : ℝ) ^ (J + 1) *
          ∑ k ∈ rows, ‖F (t, f, k)‖ ^ 2 := by
  have hmaps : ∀ x ∈ source, initialChild x ∈ initialQuotientSet source ×ˢ (labels ×ˢ rows) := fun x hx => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      Finset.mem_product.mpr <| hchild x hx⟩
  have he := fiber_energy_bound source (initialQuotientSet source ×ˢ (labels ×ˢ rows))
    initialChild w (initialDivisorWeight J) (‖F ·‖ ^ 2) hmaps
    (fun _ _ => sq_nonneg _) <| by
      intro c hc
      obtain ⟨ht, hfk⟩ := Finset.mem_product.mp hc
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ht
      have ht0 : c.1 ≠ 0 := he ▸ (initialChild_nonzero x <| hsource x hx).1
      exact initialChild_fiber_weight source hsource c ht0
        (hlabels c.2.1 (Finset.mem_product.mp hfk).1) w hw
  apply he.trans_eq
  simp only [Finset.sum_product, initialDivisorWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro k hk
  ring

end
open SevenEighths.InverseSecondFibers

abbrev SecondChild := OuterTriple × EisIdeal × Eis

def secondChild {Jo Jn : ℕ} (x : SecondTuple Jo Jn) : SecondChild :=
  (x.outer, x.core 0 * x.core 1 * x.core 2 * x.commonResidual,
    primaryGenerator (x.core 7) * primaryGenerator (x.core 2) * x.frequency)

def secondDivisorWeight (K : ℕ) (c : SecondChild) : ℝ :=
  (idealDivisors c.2.1 |>.card : ℝ) ^ (9 + 4*K) *
    (idealDivisors c.1.q0 |>.card : ℝ) ^ (5 + 2*K) *
    (idealDivisors c.1.quotient |>.card : ℝ) ^ (2*K) *
    (idealDivisors c.1.residual |>.card : ℝ) ^ (2*K)

end
open scoped Classical
open FirstPassCubeLabels
open ConcreteTraceCRT (eisEmbedding)
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
  (p : ι → Eis) (hp : ∀ i, p i ≠ 0) [MaximalSpans p]
  (hcop : CoprimeSpans p)
  (hg : ∀ i, ConcretePrimeRowBridge.goodLambda ∉ ⟮p i⟯)

def canonicalMarkedSplit (F V A : Finset ι) (Ψ : Eis →* ℂ) (m r c d e k : Eis)
    (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ)
    (W : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∑ J ∈ slots.powerset, primeMark J lists a (A ∪ V) *
    finiteCanonicalMarkedRow p hp hcop hg F Ψ (m * r)
      (c * e * ∏ i ∈ V, p i) (d * e * k)
      (slots \ J) (fun i => lists i \ A) a W (X / primeProductNorm p V)

end OAI.SevenEighths.InverseMoment
