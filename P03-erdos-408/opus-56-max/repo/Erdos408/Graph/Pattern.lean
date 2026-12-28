module

public import Erdos408.Graph.Labels

/-!
# One pattern of the physical operator

For one pattern `ν` of an upstream model with `k = 1`, the pairing of its term
of `physicalRaw` (`patternRaw`), between endpoints of the position alone, is
`GraphTransference`'s `patternPairing` (`rawPairing_eq`). Term by term:

* upstream physical states, compatibility, the ban, and `D` are the
  conditions and edge product of `patternPairing` on the label values;
* the state mass `∏ V_g^{-M}` and target mass `∏ V_g^{-t_g}` are its weights,
  and the auxiliary mass integrates out the unchanged slots (`sum_trim`);
* the damping `q^{(ω(n) - M s)/2}` is `√q^{ω(n) - M s}`, as `ω(n) ≥ M s` on
  physical states;
* `imaginaryPower D ζ` is `D^{iζ}`, as `D ≥ 1`;
* the target position `n' = n + D` is the only one in the sum over `S'` that
  contributes, and it lies in `S'` unless `g` vanishes there.
-/

@[expose] public section

namespace Erdos408.Graph

open Erdos821.Blueprint.Graph

open scoped Classical

variable {G : PrimeGroups}

section

variable {M J m : ℕ}

/-! ### Upstream conditions on label values -/

/-- An upstream state is physical when the label values are. -/
lemma physical_iff (n : ℕ) (a) :
    G.physical M (n : ℤ) a ↔ ∀ g, Function.Injective (vals a g) ∧ ∀ i, vals a g i ∣ n := by
  refine forall_congr' fun g => and_congr ?_ (forall_congr' fun _ => Int.natCast_dvd_natCast)
  exact (Function.Injective.of_comp_iff Subtype.val_injective (a g)).symm

section
variable (ν : Pattern G J 1 m) (a b : G.Labels (J + 1))

/-- Upstream compatibility: the label values agree in the shared slots. -/
lemma compatible_iff :
    ν.compatible a b ↔
      ∀ g, ∀ i, i ∉ ν.changed g → vals b g i.castSucc = vals a g i.castSucc := by
  constructor
  · intro h g i hi
    exact congrArg Subtype.val (h g i.castSucc ⟨i, rfl, hi⟩).symm
  · rintro h g _ ⟨j, rfl, hj⟩
    exact Subtype.ext (h g j hj).symm

/-- The upstream ban: the trimmed auxiliary values avoid both lists. -/
lemma ban_iff (u) :
    ν.ban a b u ↔ ∀ g, ∀ i ∈ ν.changed g, ∀ j,
      trim ν.changed u g i ≠ vals a g j ∧ trim ν.changed u g i ≠ vals b g j := by
  refine forall_congr' fun g => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => ?_
  rw [show trim ν.changed u g i = (u g i).val from ite_eq_left hi]
  exact and_congr (not_congr Subtype.ext_iff) (not_congr Subtype.ext_iff)

end

/-- Upstream's `ω` is `groupPrimeCount`. -/
lemma omega_eq (n : ℕ) : G.omega (n : ℤ) = groupPrimeCount G.primes n := by
  simp only [PrimeGroups.omega, PrimeGroups.omegaGroup, groupPrimeCount, primeCount,
    Int.natCast_dvd_natCast]

/-- On physical states, upstream's damping is `√q₀^{ω(n) - M s}`. -/
lemma damping_eq {F : FixedData} (hF : F.ell = 1) (A : Model F G J m) (n)
    (hn : (J + 1) * G.count ≤ groupPrimeCount G.primes n) :
    A.damping (n : ℤ) = Real.sqrt F.q ^ (groupPrimeCount G.primes n - (J + 1) * G.count) := by
  rw [Model.damping, omega_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul F.q_pos.le, Nat.cast_sub hn, hF]
  push_cast
  ring_nf

end

section
variable {F : FixedData} {J m : ℕ} (A : Model F G J m)

/-! ### One pattern of upstream's pairing -/

/-- The term of pattern `v` in upstream's `physicalRaw false`. -/
noncomputable def patternRaw
    (v) (z z' : A.State)  :=
  if G.physical (J + F.ell) z.1 z.2 ∧ G.physical (J + F.ell) z'.1 z'.2 then
    ∑ u : G.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * (A.pattern v).D z.2 u then
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass * A.damping z.1 *
            A.damping z'.1 : ℝ) *
          ((A.pattern v).coefficient (G.restrictBig z.2) (G.restrictBig z'.2)
              (fun g => u g.val) *
            imaginaryPower ((A.pattern v).D z.2 u) A.zeta)
      else 0
  else 0

/-- Upstream's `physicalRaw false` is the sum of its pattern terms. -/
lemma physicalRaw_eq_sum (z z') :
    A.physicalRaw false z z' = ∑ v, patternRaw A v z z' := by
  unfold Model.physicalRaw patternRaw
  simp only [Bool.false_eq_true, ite_false]
  split_ifs <;> simp

/-- The pairing of pattern `v`'s term between `f` on `S` and `g` on `S'`, as a
sum over states. -/
noncomputable def rawPairing
    (v) (S S' : Finset ℕ) (f g : ℕ → ℂ)  :=
  ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ n' ∈ S', ∑ b : G.Labels (J + F.ell),
    A.stateMass (n, a) * star (f n) *
      patternRaw A v (n, a) (n', b) * g n'

end

/-! ### `patternPairing` as a sum over all lists -/

/-- The summand of `patternPairing` at source `(n, p)`, target list `p'` and
auxiliary labels `a`, without the auxiliary mass, and `0` off its support. -/
noncomputable def pairTerm {ι } [Fintype ι] [DecidableEq ι] (P)
    (q₀) {J } (C)
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (f g : ℕ → ℂ) (n) (p p') (a)  :=
  if (∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n) ∧
      (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
      ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
        ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j then
    (∏ h, (harmonicMass (P h))⁻¹ ^ (J + 1) * (harmonicMass (P h))⁻¹ ^ ((C h).card + 1)) *
      starRingEnd ℂ (f n) * K p p' a * edgeProduct C p a ^ (ζ * Complex.I) *
      (Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
        Real.sqrt q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) -
          (J + 1) * Fintype.card ι) : ℝ) *
      g (n + edgeProduct C p a)
  else 0

/-- `patternPairing` sums `pairTerm` against the auxiliary mass over all lists
and auxiliary labels. -/
lemma patternPairing_eq_sum {ι } [Fintype ι] [DecidableEq ι] (P)
    (q₀) {J } (C : ι → Finset (Fin J))
    (K) (ζ)
    (S) (f g) :
    patternPairing P q₀ C K ζ S f g =
      ∑ n ∈ S, ∑ p ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => P h),
        ∑ a ∈ auxLabels P C,
          ∑ p' ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => P h),
            pairTerm P q₀ C K ζ f g n p p' a *
              ((∏ h, ∏ i ∈ C h, (harmonicMass (P h) * a h i)⁻¹ : ℝ) : ℂ) := by
  unfold patternPairing physicalLists
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : ∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n
  · rw [ite_eq_left hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p' _ => ?_
    unfold pairTerm
    by_cases hp' : (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
        ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
          ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j
    · rw [ite_eq_left hp', ite_eq_left ⟨hp, hp'⟩]
      simp only [Finset.prod_mul_distrib]
      push_cast
      ring
    grind
  · rw [ite_eq_right hp]
    refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun p' _ => ?_).symm
    unfold pairTerm
    grind

/-- Summing over upstream labels and auxiliary labels against the auxiliary
mass is summing over lists and `auxLabels` against the free-slot mass. -/
lemma sum_labels_aux {J } (C) (hV : ∀ g, G.V g ≠ 0)
    (Φ : (Fin G.count → Fin (J + 1) → ℕ) → (Fin G.count → Fin (J + 1) → ℕ) →
      (Fin G.count → Fin J → ℕ) → ℂ) :
    ∑ a : G.Labels (J + 1), ∑ b : G.Labels (J + 1), ∑ u : G.Aux J,
        Φ (vals a) (vals b) (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ) =
      ∑ p ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => G.primes h),
        ∑ w ∈ auxLabels G.primes C,
          ∑ p' ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ : Fin (J + 1) => G.primes h),
            Φ p p' w * ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ) := by
  calc _ = _ :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          show ∑ u : G.Aux J, (Φ _ _) (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ) = ∑ w ∈ auxLabels G.primes C, (Φ _ _) w * ((∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ : ℝ) : ℂ) by
              have hmem : ∀ u : G.Aux J, trim C u ∈ auxLabels G.primes C := by
                intro u
                simp only [auxLabels, Fintype.mem_piFinset]
                intro g i
                by_cases hi : i ∈ C g <;> simp [trim, hi]
              calc _
                  = ∑ u : G.Aux J, ∑ w ∈ auxLabels G.primes C,
                      (Φ _ _) w * (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0 : ℝ) := by
                    refine Finset.sum_congr rfl fun u _ => ?_
                    simp_rw [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero]
                    rw [Finset.sum_ite_eq, ite_eq_left (hmem u)]
                _ = _ := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun w hw => ?_
                    rw [← Finset.mul_sum, ← Complex.ofReal_sum, show ∑ u : G.Aux J, (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) = ∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ by
                        have hw' : ∀ g i, w g i ∈ if i ∈ C g then G.primes g else {1} := fun g i =>
                          Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hw g) i
                        have hsplit : ∀ u : G.Aux J, (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) =
                            ∏ g, ∏ i, if (if i ∈ C g then (u g i).val else 1) = w g i then G.mu g (u g i)
                              else 0 := by
                          intro u
                          by_cases h : trim C u = w
                          · rw [ite_eq_left h]
                            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
                            exact (ite_eq_left (congrFun (congrFun h g) i)).symm
                          · rw [ite_eq_right h]
                            obtain ⟨g, i, hgi⟩ : ∃ g i, trim C u g i ≠ w g i := by
                              simpa only [funext_iff, not_forall] using h
                            exact (Finset.prod_eq_zero (Finset.mem_univ g)
                              (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hgi))).symm
                        simp_rw [hsplit]
                        rw [← Fintype.prod_sum (fun g (y : Fin J → G.Prime g) => ∏ i,
                          if (if i ∈ C g then (y i).val else 1) = w g i then G.mu g (y i) else 0)]
                        refine Finset.prod_congr rfl fun g _ => ?_
                        rw [← Fintype.prod_sum (fun i y =>
                          (if (if i ∈ C g then y.val else 1) = w g i then G.mu g y else 0))]
                        have hC := Finset.prod_ite_mem Finset.univ (C g)
                          fun i => (harmonicMass (G.primes g) * w g i)⁻¹
                        rw [Finset.univ_inter] at hC
                        rw [← hC]
                        · refine Finset.prod_congr rfl fun i _ => ?_
                          by_cases hi : i ∈ C g
                          · have hwi : w g i ∈ G.primes g := by grind
                            rw [ite_eq_left hi]
                            simp only [ite_eq_left hi]
                            rw [Fintype.sum_eq_single ⟨w g i, hwi⟩ fun x hx => ite_eq_right fun h => hx (Subtype.ext h)]
                            simp [PrimeGroups.mu, V_eq_harmonicMass]
                          · rw [ite_eq_right hi]
                            simp only [ite_eq_right hi, show w g i = 1 by grind, ite_true]
                            rw [show ∑ j : G.Prime g, G.mu g j = ∑ p ∈ G.primes g, (G.V g * p)⁻¹ from Finset.sum_coe_sort (G.primes g) fun p => (G.V g * p)⁻¹]
                            simp_rw [mul_inv]
                            rw [← Finset.mul_sum]
                            exact inv_mul_cancel₀ (hV g)]
    _ = _ :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ =>
          sum_vals fun p' => Φ _ p' w *
            ∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹) ?_
        exact sum_vals fun p => ∑ w ∈ auxLabels G.primes C,
          ∑ p' ∈ Fintype.piFinset (fun h => Fintype.piFinset fun _ => G.primes h),
            Φ p p' w * ∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹

/-! ### Weights -/

/-- `imaginaryPower D ζ` is `D^{iζ}` for `D ≠ 0`. -/
lemma imaginaryPower_eq {D } (hD : D ≠ 0) (ζ) :
    imaginaryPower D ζ = D ^ (ζ * Complex.I) := by
  rw [imaginaryPower, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hD),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]
  ring_nf

/-- The mark mass `∏ V_g^{-M}`. -/
lemma markMass_eq (M) : G.markMass M = ∏ g, (harmonicMass (G.primes g))⁻¹ ^ M := by
  simp [PrimeGroups.markMass, V_eq_harmonicMass, zpow_neg, inv_pow]

/-- The physical target mass `∏ V_g^{-t_g}`, `t_g = |C g| + 1`. -/
lemma physicalTargetMass_eq {J m } (ν : Pattern G J 1 m) :
    ν.physicalTargetMass = ∏ g, (harmonicMass (G.primes g))⁻¹ ^ ((ν.changed g).card + 1) := by
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Pattern.t, V_eq_harmonicMass, zpow_neg, zpow_natCast, inv_pow, add_comm]

section

variable {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}
  {J m : ℕ}

/-! ### The identity -/

/-- Upstream physical lists have `ω(n) ≥ M s`. -/
lemma le_groupPrimeCount_of_physical {M n : ℕ} {a }
    (h : G.physical M n a) : M * G.count ≤ groupPrimeCount G.primes n := by
  have := show M * Fintype.card (Fin G.count) ≤ groupPrimeCount G.primes n by
      have hp := ((physical_iff n a).mp h)
      rw [groupPrimeCount, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun g _ => ?_
      have := Finset.card_le_card_of_injOn (s := Finset.univ)
        (t := (G.primes g).filter (· ∣ n)) ((fun g i => ↑(a g i)) g)
        (fun i _ => Finset.mem_filter.mpr ⟨(fun g i => (a g i).property) g i, (hp g).2 i⟩) ((hp g).1.injOn)
      simpa [primeCount] using this
  rwa [Fintype.card_fin] at this

/-- The pairing of pattern `v`'s term is `patternPairing` with its changed
slots, for a kernel `K` that agrees with its coefficient on label values, when
`g` vanishes off `S'`. -/
theorem rawPairing_eq (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (ζ) (v)
    (K)
    (hK : ∀ a b u, (B.pattern v).coefficient (G.restrictBig a) (G.restrictBig b)
      (fun g => u g.val) = K (vals a) (vals b) (trim (B.pattern v).changed u))
    (hV : ∀ g, G.V g ≠ 0) (S S') (f g) (hg : ∀ n ∉ S', g n = 0) :
    rawPairing (B.model 1 ζ) v S S' f g =
      patternPairing G.primes q₀ (B.pattern v).changed K ζ S f g := by
  rw [patternPairing_eq_sum]
  unfold rawPairing
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sum_labels_aux (B.pattern v).changed hV
    (pairTerm G.primes q₀ (B.pattern v).changed K ζ f g n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- expand the pattern term over the auxiliary labels
  simp_rw [show ∀ n' : ℕ, patternRaw (B.model 1 ζ) v ((n : ℤ), a) (n', b) = ∑ u : G.Aux J, if G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) n' b then if (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u ∧ n' = n + 1 * ((B.pattern v).D a u : ℤ) then (B.pattern v).auxMass u * (B.pattern v).physicalTargetMass * (B.model 1 ζ).damping n * (B.model 1 ζ).damping n' * ((B.pattern v).coefficient (G.restrictBig a) (G.restrictBig b) (fun g => u g.val) * imaginaryPower ((B.pattern v).D a u) ζ) else 0 else 0 by
      intro n'
      unfold patternRaw
      split_ifs <;> simp [Family.model], Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hE := show (B.pattern v).D a u = edgeProduct (B.pattern v).changed (vals a) (trim (B.pattern v).changed u) by
      refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ (B.pattern v).changed g
      · simp [trim, hi]
      · simp only [hi, ite_false, vals]
        rfl
  set N := n + edgeProduct (B.pattern v).changed (vals a) (trim (B.pattern v).changed u)
    with hN
  rw [Finset.sum_eq_single N (fun n' _ hn' => ?_) (fun hN' => ?_)]
  · unfold pairTerm
    have hiff : ((∀ h, Function.Injective (vals a h) ∧ ∀ i, vals a h i ∣ n) ∧
        (∀ h, Function.Injective (vals b h) ∧ ∀ i, vals b h i ∣ N) ∧
        ∀ h, (∀ i, i ∉ (B.pattern v).changed h → vals b h i.castSucc = vals a h i.castSucc) ∧
          ∀ i ∈ (B.pattern v).changed h, ∀ j, trim (B.pattern v).changed u h i ≠ vals a h j ∧
            trim (B.pattern v).changed u h i ≠ vals b h j) ↔
        G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (N : ℤ) b ∧
          (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u := by
      rw [physical_iff, physical_iff, compatible_iff, ban_iff]
      grind
    by_cases hc : G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (N : ℤ) b ∧
        (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u
    · rw [ite_eq_left ⟨hc.1, hc.2.1⟩,
        ite_eq_left ⟨hc.2.2.1, hc.2.2.2, by omega⟩,
        ite_eq_left (hiff.mpr hc), Model.stateMass, ite_eq_left hc.1,
        damping_eq rfl _ n (le_groupPrimeCount_of_physical hc.1),
        damping_eq rfl _ N (le_groupPrimeCount_of_physical hc.2.1), hK,
        imaginaryPower_eq (by rw [hE]; exact (show 0 < edgeProduct ((B.pattern v).changed) (vals a) (trim ((B.pattern v).changed) u) by
            refine Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => ?_
            by_cases hi : i ∈ ((B.pattern v).changed) g
            · simp only [trim, hi, ite_true]
              exact (G.prime g _ (u g i).property).pos
            · simp only [hi, ite_false]
              exact (G.prime g _ (a g i.castSucc).property).pos).ne'), hE, markMass_eq,
        physicalTargetMass_eq, Fintype.card_fin]
      simp only [Pattern.auxMass, Finset.prod_mul_distrib, starRingEnd_apply]
      push_cast
      ring
    · rw [ite_eq_right (mt hiff.mp hc), zero_mul]
      grind
  · grind
  grind
