module

public import Erdos408.Hypotheses
public import Erdos821.Blueprint.Ideal
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star

/-!
# Encoding the active groups as upstream data

`GraphTransference` takes its groups as `P : ι → Finset ℕ` with a `Finset` of
big groups, and its constants as reals. Upstream (totient-fibers-lean4, the
modules `Erdos821.*`) takes them as a `PrimeGroups` indexed by `Fin count`
with a Boolean flag, and a `FixedData`. For groups indexed by `Fin n`:

* `fixedData` puts the exponents `.27 < .36 < .39 < .46` of PD (6.1), one final
  slot, damping `q₀`, and the group constants, with `C₀` and `v₊` raised to `1`
  where upstream needs them positive;
* `primeGroups` flags the big groups;
* `admissible` and `intervalBigGroups_primeGroups` are upstream's
  `Admissible` and `intervalBigGroups` from `GraphTransference`'s premises.
-/

@[expose] public section

namespace Erdos408.Graph

section
open Erdos821.Blueprint.Graph

/-- The fixed data of PD (6.1): exponents `.27, .36, .39, .46`, one final slot,
damping `q₀`, and the group constants. Upstream needs `C₀, v₊ > 0`, so they are
raised to `1`, which only weakens the admissibility conditions. -/
noncomputable abbrev fixedData (q₀ c₀ C₀ vlo vhi : ℝ) (hq₀ : 0 < q₀) (hq₁ : q₀ < 1)
    (hc₀ : 0 < c₀) (hvlo : 0 < vlo) : FixedData where
  a := 0.27
  b := 0.36
  c := 0.39
  d := 0.46
  c₀ := c₀
  C₀ := max C₀ 1
  vMin := vlo
  vMax := max vhi 1
  q := q₀
  ell := 1
  a_pos := by norm_num
  ab := by norm_num
  bc := by norm_num
  cd := by norm_num
  d_lt := by norm_num
  c₀_pos := hc₀
  C₀_pos := lt_max_of_lt_right one_pos
  vMin_pos := hvlo
  vMax_pos := lt_max_of_lt_right one_pos
  q_pos := hq₀
  q_lt := hq₁
  ell_pos := le_rfl

/-- The groups `P : Fin n → Finset ℕ` with the big ones flagged. -/
abbrev primeGroups {n : ℕ} (P : Fin n → Finset ℕ) (big : Finset <| Fin n)
    (hP : ∀ g p, p ∈ P g → p.Prime) (hd : ∀ g h, g ≠ h → Disjoint (P g) (P h)) :
    PrimeGroups where
  count := n
  primes := P
  big g := decide (g ∈ big)
  prime := hP
  disjoint := hd

section
variable {a b : ℝ} {p : ℕ}

/-- The members of `primesIcc a b` are primes in `[a, b]`. -/
lemma mem_primesIcc (hp : p ∈ primesIcc a b) :
    p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ b := by
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.2, Nat.ceil_le.mp hp.1.1, Nat.le_floor_iff' hp.2.ne_zero |>.mp hp.1.2⟩

/-- `p ∈ primesIcc a b` exactly when `p` is a prime in `[a, b]`. -/
lemma mem_primesIcc_iff :
    p ∈ primesIcc a b ↔ p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ b := by
  refine ⟨mem_primesIcc, fun ⟨hp, ha, hb⟩ => ?_⟩
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.ceil_le.mpr ha, Nat.le_floor_iff' hp.ne_zero |>.mpr hb⟩, hp⟩

end

section
variable {n : ℕ} {P : Fin n → Finset ℕ} {big : Finset <| Fin n}
  {hP : ∀ g p, p ∈ P g → p.Prime} {hd : ∀ g h, g ≠ h → Disjoint (P g) (P h)}

/-- The small groups are those outside `big`. -/
lemma smallGroups_primeGroups :
    (primeGroups P big hP hd).smallGroups = Finset.univ \ big := by
  ext g
  change g ∈ Finset.univ.filter (fun g => decide (g ∈ big) = false) ↔ _
  simp

/-- The big groups are those of `big`. -/
lemma bigGroups_primeGroups : (primeGroups P big hP hd).bigGroups = big := by
  ext g
  change g ∈ Finset.univ.filter (fun g => decide (g ∈ big) = true) ↔ _
  simp

/-- Upstream's group mass is the harmonic mass. -/
lemma V_primeGroups (g : Fin n) : (primeGroups P big hP hd).V g = harmonicMass (P g) := by
  simp [PrimeGroups.V, harmonicMass]

/-- The big groups of `primeGroups` are intervals of primes when each `P g`,
`g ∈ big`, is a `primesIcc`. -/
lemma intervalBigGroups_primeGroups (h : ∀ g ∈ big, ∃ y z : ℝ, P g = primesIcc y z) :
    intervalBigGroups <| primeGroups P big hP hd := by
  rintro ⟨g, hg⟩
  obtain ⟨y, z, hyz⟩ := h g <| by simpa [primeGroups] using hg
  exact ⟨y, z, fun p => by simp only [hyz]; exact mem_primesIcc_iff⟩

/-- `GraphTransference`'s premises on the groups make `primeGroups` admissible
for `fixedData`. -/
lemma admissible {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀}
    {hvlo : 0 < vlo} {x : ℝ} (hT : 0 ≤ Real.log (Real.log x))
    (hs₁ : c₀ * Real.log (Real.log x) ≤ (Finset.univ \ big).card)
    (hs₂ : ((Finset.univ \ big).card : ℝ) ≤ C₀ * Real.log (Real.log x))
    (hb₁ : c₀ * Real.log (Real.log x) ≤ big.card)
    (hb₂ : (big.card : ℝ) ≤ C₀ * Real.log (Real.log x))
    (hV : ∀ g, vlo ≤ harmonicMass (P g) ∧ harmonicMass (P g) ≤ vhi)
    (hsmall : ∀ g ∉ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.27))
      (Real.exp (Real.log x ^ᵣ 0.36)))
    (hbig : ∀ g ∈ big, P g ⊆ primesIcc (Real.exp (Real.log x ^ᵣ 0.39))
      (Real.exp (Real.log x ^ᵣ 0.46))) :
    primeGroups P big hP hd |>.Admissible (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) x := by
  have hC : C₀ * Real.log (Real.log x) ≤ max C₀ 1 * Real.log (Real.log x) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hT
  refine ⟨?_, ?_, ?_, ?_, fun g => ?_, fun g p hp => ?_⟩
  · rw [smallGroups_primeGroups]; exact hs₁
  · rw [smallGroups_primeGroups]; exact hs₂.trans hC
  · rw [bigGroups_primeGroups]; exact hb₁
  · rw [bigGroups_primeGroups]; exact hb₂.trans hC
  · rw [V_primeGroups]
    exact ⟨hV g |>.1, hV g |>.2.trans <| le_max_left _ _⟩
  · change if decide (g ∈ big) = true then _ else _
    by_cases hg : g ∈ big
    · rw [ite_eq_left <| decide_eq_true hg]
      exact mem_primesIcc (hbig g hg hp) |>.2
    · rw [ite_eq_right <| by simpa using hg]
      exact mem_primesIcc (hsmall g hg hp) |>.2

end

end

/-!
# Subtype labels against `ℕ`-valued lists

Upstream labels are functions `g ↦ Fin M → {p // p ∈ P g}`, and its auxiliary
labels fill every one of the first `J` slots. `GraphTransference` uses
`ℕ`-valued lists, and auxiliary labels only in the free slots `C g`, with `1`
elsewhere. Summing over upstream labels is summing over their values
(`sum_vals`). Summing over upstream auxiliary labels against their mass
`∏ μ_g` integrates out the slots outside `C g`, since `∑_p μ_g(p) = 1`
(`sum_trim`).
-/

section
open Erdos821.Blueprint.Graph
variable {G : PrimeGroups}

/-- The values of upstream labels, as `ℕ`-valued lists. -/
def vals {M : ℕ} (a : G.Labels M) : Fin G.count → Fin M → ℕ :=
  fun g i => a g i |>.val

/-- Upstream auxiliary labels trimmed to the slots `C g`: their values there,
and `1` elsewhere. -/
def trim {J : ℕ} (C : Fin G.count → Finset (Fin J)) (u : G.Aux J) :
    Fin G.count → Fin J → ℕ :=
  fun g i => if i ∈ C g then u g i |>.val else 1

/-- Upstream's group mass is the harmonic mass. -/
lemma V_eq_harmonicMass (g : G.Group) : G.V g = harmonicMass (G.primes g) := by
  simp [PrimeGroups.V, harmonicMass]

/-- Summing over upstream labels is summing over their values. -/
lemma sum_vals {M : ℕ} {R : Type*} [AddCommMonoid R] (Φ : (Fin G.count → Fin M → ℕ) → R) :
    ∑ a : G.Labels M, Φ (vals a) =
      ∑ p ∈ Fintype.piFinset fun g => Fintype.piFinset fun _ : Fin M => G.primes g, Φ p := by
  refine Finset.sum_bij' (fun a _ => vals a)
    (fun p hp g i => ⟨p g i, Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hp g) i⟩)
    (fun a _ => ?_) (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl
  simp only [Fintype.mem_piFinset]
  exact fun g i => a g i |>.property

variable {J : ℕ} (C : Fin G.count → Finset (Fin J)) (hV : ∀ g, G.V g ≠ 0)
include hV

/-- The mass of the upstream auxiliary labels trimming to `w ∈ auxLabels`:
the slots outside `C g` integrate to one. -/
lemma sum_mass_trim_eq {w : Fin G.count → Fin J → ℕ} (hw : w ∈ auxLabels G.primes C) :
    ∑ u : G.Aux J, (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) =
      ∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ := by
  have hw' := fun g i =>
    Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hw g) i
  -- the indicator of `trim C u = w` is a product over the slots
  have hsplit : ∀ u : G.Aux J, (if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) =
      ∏ g, ∏ i, (if (if i ∈ C g then u g i |>.val else 1) = w g i then G.mu g <| u g i
        else 0) := by
    intro u
    by_cases h : trim C u = w
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
      exact ite_eq_left (congrFun (congrFun h g) i) |>.symm
    · rw [ite_eq_right h]
      obtain ⟨g, i, hgi⟩ : ∃ g i, trim C u g i ≠ w g i := by
        simpa only [funext_iff, not_forall] using h
      exact Finset.prod_eq_zero (Finset.mem_univ g)
        (Finset.prod_eq_zero (Finset.mem_univ i) <| ite_eq_right hgi) |>.symm
  simp_rw [hsplit]
  rw [← Fintype.prod_sum fun g (y : Fin J → G.Prime g) => ∏ i,
    (if (if i ∈ C g then y i |>.val else 1) = w g i then G.mu g <| y i else 0)]
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [← Fintype.prod_sum fun i (y : G.Prime g) =>
    (if (if i ∈ C g then y.val else 1) = w g i then G.mu g y else 0)]
  have hC := Finset.prod_ite_mem Finset.univ (C g)
    fun i => (harmonicMass (G.primes g) * w g i)⁻¹
  rw [Finset.univ_inter] at hC
  rw [← hC]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ C g
    · have hwi : w g i ∈ G.primes g := by simpa [hi] using hw' g i
      rw [ite_eq_left hi]
      simp only [ite_eq_left hi]
      rw [Fintype.sum_eq_single ⟨w g i, hwi⟩ fun x hx => ite_eq_right fun h => hx <| Subtype.ext h]
      simp [PrimeGroups.mu, V_eq_harmonicMass]
    · have hwi : w g i = 1 := by simpa [hi] using hw' g i
      rw [ite_eq_right hi]
      simp only [ite_eq_right hi, hwi, ite_true]
      have hsum : ∑ j : G.Prime g, G.mu g j = ∑ p ∈ G.primes g, (G.V g * p)⁻¹ :=
        Finset.sum_coe_sort (G.primes g) fun p : ℕ => (G.V g * p)⁻¹
      rw [hsum]
      simp_rw [mul_inv]
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ <| hV g

/-- Summing over upstream auxiliary labels against their mass `∏ μ_g`, for a
function of the labels in the slots `C g`, is summing over `auxLabels` against
`∏_{i ∈ C g} μ_g`. -/
lemma sum_trim (Φ : (Fin G.count → Fin J → ℕ) → ℂ) :
    ∑ u : G.Aux J, Φ (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ) =
      ∑ w ∈ auxLabels G.primes C,
        Φ w * ((∏ g, ∏ i ∈ C g, (harmonicMass (G.primes g) * w g i)⁻¹ : ℝ) : ℂ) := by
  have hmem : ∀ u : G.Aux J, trim C u ∈ auxLabels G.primes C := by
    intro u
    simp only [auxLabels, Fintype.mem_piFinset]
    intro g i
    by_cases hi : i ∈ C g <;> simp [trim, hi]
  calc _
      = ∑ u : G.Aux J, ∑ w ∈ auxLabels G.primes C,
          Φ w * (((if trim C u = w then ∏ g, ∏ i, G.mu g (u g i) else 0) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [apply_ite fun r : ℝ => (r : ℂ), Complex.ofReal_zero, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left <| hmem u]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_mass_trim_eq C hV hw]

end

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

/-! ### Upstream conditions on label values -/

section
open Erdos821.Blueprint.Graph
open scoped Classical
variable {G : PrimeGroups}

section Conditions
variable {M J m : ℕ}

/-- An upstream state is physical when the label values are. -/
lemma physical_iff (n : ℕ) (a : G.Labels M) :
    G.physical M (n : ℤ) a ↔ ∀ g, Function.Injective (vals a g) ∧ ∀ i, vals a g i ∣ n := by
  refine forall_congr' fun g => and_congr ?_ <| forall_congr' fun _ => Int.natCast_dvd_natCast
  exact Function.Injective.of_comp_iff Subtype.val_injective (a g) |>.symm

section
variable (ν : Pattern G J 1 m)

section
variable (a b : G.Labels <| J + 1)

/-- Upstream compatibility: the label values agree in the shared slots. -/
lemma compatible_iff :
    ν.compatible a b ↔
      ∀ g, ∀ i : Fin J, i ∉ ν.changed g → vals b g i.castSucc = vals a g i.castSucc := by
  constructor
  · intro h g i hi
    exact congrArg Subtype.val (h g i.castSucc ⟨i, rfl, hi⟩).symm
  · rintro h g _ ⟨j, rfl, hj⟩
    exact Subtype.ext (h g j hj).symm

/-- The upstream ban: the trimmed auxiliary values avoid both lists. -/
lemma ban_iff (u : G.Aux J) :
    ν.ban a b u ↔ ∀ g, ∀ i ∈ ν.changed g, ∀ j,
      trim ν.changed u g i ≠ vals a g j ∧ trim ν.changed u g i ≠ vals b g j := by
  refine forall_congr' fun g => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun j => ?_
  rw [show trim ν.changed u g i = (u g i).val from ite_eq_left hi]
  exact and_congr (not_congr Subtype.ext_iff) <| not_congr Subtype.ext_iff

end

/-- Upstream's `D` is the edge product of the label values. -/
lemma D_eq (a : G.Labels <| J + 1) (u : G.Aux J) :
    ν.D a u = edgeProduct ν.changed (vals a) (trim ν.changed u) := by
  simp only [Pattern.D, edgeProduct]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ν.changed g
  · simp [trim, hi]
  · simp only [hi, ite_false, vals]
    rfl

end

/-- The edge product of upstream labels is positive. -/
lemma edgeProduct_pos {C : Fin G.count → Finset (Fin J)} (a : G.Labels <| J + 1)
    (u : G.Aux J) : 0 < edgeProduct C (vals a) (trim C u) := by
  refine Finset.prod_pos fun g _ => Finset.prod_pos fun i _ => ?_
  by_cases hi : i ∈ C g
  · simp only [trim, hi, ite_true]
    exact G.prime g _ (u g i).property |>.pos
  · simp only [hi, ite_false]
    exact G.prime g _ (a g i.castSucc).property |>.pos

/-- Upstream's `ω` is `groupPrimeCount`. -/
lemma omega_eq (n : ℕ) : G.omega (n : ℤ) = groupPrimeCount G.primes n := by
  simp only [PrimeGroups.omega, PrimeGroups.omegaGroup, groupPrimeCount, primeCount,
    Int.natCast_dvd_natCast]

/-- On physical lists, `ω(n) ≥ M s`. -/
lemma le_groupPrimeCount {ι : Type*} [Fintype ι] {P : ι → Finset ℕ} {n : ℕ}
    {p : ι → Fin M → ℕ} (hmem : ∀ g i, p g i ∈ P g)
    (hp : ∀ g, Function.Injective (p g) ∧ ∀ i, p g i ∣ n) :
    M * Fintype.card ι ≤ groupPrimeCount P n := by
  rw [groupPrimeCount, mul_comm, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun g _ => ?_
  simpa [primeCount] using (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin M)))
    (t := (P g).filter (· ∣ n)) (p g)
    (fun i _ => Finset.mem_filter.mpr ⟨hmem g i, (hp g).2 i⟩) ((hp g).1.injOn))

/-- On physical states, upstream's damping is `√q₀^{ω(n) - M s}`. -/
lemma damping_eq {F : FixedData} (hF : F.ell = 1) (A : Model F G J m) (n : ℕ)
    (hn : (J + 1) * G.count ≤ groupPrimeCount G.primes n) :
    A.damping (n : ℤ) = Real.sqrt F.q ^ (groupPrimeCount G.primes n - (J + 1) * G.count) := by
  rw [Model.damping, omega_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul F.q_pos.le, Nat.cast_sub hn, hF]
  push_cast
  ring_nf

end Conditions

/-! ### One pattern of upstream's pairing -/

section
variable {F : FixedData} {J m : ℕ} (A : Model F G J m)

/-- The term of pattern `v` in upstream's `physicalRaw false`. -/
noncomputable def patternRaw (v : Fin A.patternCount) (z z' : A.State) : ℂ :=
  if G.physical (J + F.ell) z.1 z.2 ∧ G.physical (J + F.ell) z'.1 z'.2 then
    ∑ u : G.Aux J,
      if (A.pattern v).compatible z.2 z'.2 ∧ (A.pattern v).ban z.2 z'.2 u ∧
          z'.1 = z.1 + A.k * (A.pattern v |>.D z.2 u : ℤ) then
        ((A.pattern v).auxMass u * (A.pattern v).physicalTargetMass * A.damping z.1 *
            A.damping z'.1 : ℝ) *
          ((A.pattern v).coefficient (G.restrictBig z.2) (G.restrictBig z'.2)
              (fun g => u g.val) *
            imaginaryPower (A.pattern v |>.D z.2 u) A.zeta)
      else 0
  else 0

/-- Upstream's `physicalRaw false` is the sum of its pattern terms. -/
lemma physicalRaw_eq_sum (z z' : A.State) :
    A.physicalRaw false z z' = ∑ v, patternRaw A v z z' := by
  unfold Model.physicalRaw patternRaw
  simp only [Bool.false_eq_true, ite_false]
  split_ifs <;> simp

/-- The pairing of pattern `v`'s term between `f` on `S` and `g` on `S'`, as a
sum over states. -/
noncomputable def rawPairing
    (v : Fin A.patternCount) (S S' : Finset ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ n' ∈ S', ∑ b : G.Labels (J + F.ell),
    (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
      patternRaw A v ((n : ℤ), a) ((n' : ℤ), b) * g n'

end

/-! ### `patternPairing` as a sum over all lists -/

/-- The summand of `patternPairing` at source `(n, p)`, target list `p'` and
auxiliary labels `a`, without the auxiliary mass, and `0` off its support. -/
noncomputable def pairTerm {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (f g : ℕ → ℂ) (n : ℕ) (p p' : ι → Fin (J + 1) → ℕ) (a : ι → Fin J → ℕ) : ℂ :=
  if (∀ h, Function.Injective (p h) ∧ ∀ i, p h i ∣ n) ∧
      (∀ h, Function.Injective (p' h) ∧ ∀ i, p' h i ∣ n + edgeProduct C p a) ∧
      ∀ h, (∀ i, i ∉ C h → p' h i.castSucc = p h i.castSucc) ∧
        ∀ i ∈ C h, ∀ j, a h i ≠ p h j ∧ a h i ≠ p' h j then
    ((∏ h, (harmonicMass <| P h)⁻¹ ^ (J + 1) * (harmonicMass <| P h)⁻¹ ^ ((C h).card + 1) :
        ℝ) : ℂ) *
      starRingEnd ℂ (f n) * K p p' a * (edgeProduct C p a : ℂ) ^ ((ζ : ℂ) * Complex.I) *
      ((Real.sqrt q₀ ^ (groupPrimeCount P n - (J + 1) * Fintype.card ι) *
        Real.sqrt q₀ ^ (groupPrimeCount P (n + edgeProduct C p a) -
          (J + 1) * Fintype.card ι) : ℝ) : ℂ) *
      g (n + edgeProduct C p a)
  else 0

/-- `patternPairing` sums `pairTerm` against the auxiliary mass over all lists
and auxiliary labels. -/
lemma patternPairing_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    (q₀ : ℝ) {J : ℕ} (C : ι → Finset (Fin J))
    (K : (ι → Fin (J + 1) → ℕ) → (ι → Fin (J + 1) → ℕ) → (ι → Fin J → ℕ) → ℂ) (ζ : ℝ)
    (S : Finset ℕ) (f g : ℕ → ℂ) :
    patternPairing P q₀ C K ζ S f g =
      ∑ n ∈ S, ∑ p ∈ Fintype.piFinset fun h => Fintype.piFinset fun _ : Fin <| J + 1 => P h,
        ∑ a ∈ auxLabels P C,
          ∑ p' ∈ Fintype.piFinset fun h => Fintype.piFinset fun _ : Fin <| J + 1 => P h,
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
    simp [*]

/-- Summing over upstream labels and auxiliary labels against the auxiliary
mass is summing over lists and `auxLabels` against the free-slot mass. -/
lemma sum_labels_aux {J : ℕ} (C : Fin G.count → Finset (Fin J)) (hV : ∀ g, G.V g ≠ 0)
    (Φ : (Fin G.count → Fin (J + 1) → ℕ) → (Fin G.count → Fin (J + 1) → ℕ) →
      (Fin G.count → Fin J → ℕ) → ℂ) :
    ∑ a : G.Labels (J + 1), ∑ b : G.Labels (J + 1), ∑ u : G.Aux J,
        Φ (vals a) (vals b) (trim C u) * ((∏ g, ∏ i, G.mu g (u g i) : ℝ) : ℂ) =
      ∑ p ∈ Fintype.piFinset fun h => Fintype.piFinset fun _ : Fin <| J + 1 => G.primes h,
        ∑ w ∈ auxLabels G.primes C,
          ∑ p' ∈ Fintype.piFinset fun h => Fintype.piFinset fun _ : Fin <| J + 1 => G.primes h,
            Φ p p' w * ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ) := by
  calc _ = ∑ a : G.Labels (J + 1), ∑ w ∈ auxLabels G.primes C, ∑ b : G.Labels (J + 1),
          Φ (vals a) (vals b) w *
            ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ) :=
      Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          sum_trim C hV <| Φ (vals a) <| vals b) <| Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ =>
          sum_vals fun p' => Φ (vals a) p' w *
            ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ)) ?_
        exact sum_vals fun p => ∑ w ∈ auxLabels G.primes C,
          ∑ p' ∈ Fintype.piFinset fun h => Fintype.piFinset fun _ : Fin <| J + 1 => G.primes h,
            Φ p p' w * ((∏ h, ∏ i ∈ C h, (harmonicMass (G.primes h) * w h i)⁻¹ : ℝ) : ℂ)

/-! ### Weights -/

/-- `imaginaryPower D ζ` is `D^{iζ}` for `D ≠ 0`. -/
lemma imaginaryPower_eq {D : ℕ} (hD : D ≠ 0) (ζ : ℝ) :
    imaginaryPower D ζ = (D : ℂ) ^ ((ζ : ℂ) * Complex.I) := by
  rw [imaginaryPower, Complex.cpow_def_of_ne_zero <| Nat.cast_ne_zero.mpr hD,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log <| Nat.cast_nonneg _]
  ring_nf

/-- The mark mass `∏ V_g^{-M}`. -/
lemma markMass_eq (M : ℕ) : G.markMass M = ∏ g, (harmonicMass <| G.primes g)⁻¹ ^ M := by
  simp [PrimeGroups.markMass, V_eq_harmonicMass, zpow_neg, inv_pow]

/-- The physical target mass `∏ V_g^{-t_g}`, `t_g = |C g| + 1`. -/
lemma physicalTargetMass_eq {J m : ℕ} (ν : Pattern G J 1 m) :
    ν.physicalTargetMass = ∏ g, (harmonicMass <| G.primes g)⁻¹ ^ ((ν.changed g).card + 1) := by
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Pattern.t, V_eq_harmonicMass, zpow_neg, zpow_natCast, inv_pow, add_comm]

/-! ### The identity -/

section Identity
variable {q₀ c₀ C₀ vlo vhi : ℝ} {hq₀ : 0 < q₀} {hq₁ : q₀ < 1} {hc₀ : 0 < c₀} {hvlo : 0 < vlo}
  {J m : ℕ}

/-- Upstream physical lists have `ω(n) ≥ M s`. -/
lemma le_groupPrimeCount_of_physical {M n : ℕ} {a : G.Labels M}
    (h : G.physical M (n : ℤ) a) : M * G.count ≤ groupPrimeCount G.primes n := by
  have := le_groupPrimeCount (P := G.primes) (fun g i => a g i |>.property)
    <| physical_iff n a |>.mp h
  rwa [Fintype.card_fin] at this

/-- The pairing of pattern `v`'s term is `patternPairing` with its changed
slots, for a kernel `K` that agrees with its coefficient on label values, when
`g` vanishes off `S'`. -/
theorem rawPairing_eq (B : Family (fixedData q₀ c₀ C₀ vlo vhi hq₀ hq₁ hc₀ hvlo) G J m)
    (ζ : ℝ) (v : Fin B.count)
    (K : (Fin G.count → Fin (J + 1) → ℕ) → (Fin G.count → Fin (J + 1) → ℕ) →
      (Fin G.count → Fin J → ℕ) → ℂ)
    (hK : ∀ a b u, (B.pattern v).coefficient (G.restrictBig a) (G.restrictBig b)
      (fun g => u g.val) = K (vals a) (vals b) (trim (B.pattern v).changed u))
    (hV : ∀ g, G.V g ≠ 0) (S S' : Finset ℕ) (f g : ℕ → ℂ) (hg : ∀ n ∉ S', g n = 0) :
    rawPairing (B.model 1 ζ) v S S' f g =
      patternPairing G.primes q₀ (B.pattern v).changed K ζ S f g := by
  rw [patternPairing_eq_sum]
  unfold rawPairing
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← sum_labels_aux (B.pattern v).changed hV
    <| pairTerm G.primes q₀ (B.pattern v).changed K ζ f g n]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- expand the pattern term over the auxiliary labels
  have hraw : ∀ n' : ℕ, patternRaw (B.model 1 ζ) v ((n : ℤ), a) ((n' : ℤ), b) =
      ∑ u : G.Aux J,
        if G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (n' : ℤ) b then
          (if (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u ∧
              (n' : ℤ) = n + 1 * ((B.pattern v).D a u : ℤ) then
            (((B.pattern v).auxMass u * (B.pattern v).physicalTargetMass *
                (B.model 1 ζ).damping n * (B.model 1 ζ).damping n' : ℝ) : ℂ) *
              ((B.pattern v).coefficient (G.restrictBig a) (G.restrictBig b)
                  (fun g => u g.val) *
                imaginaryPower ((B.pattern v).D a u) ζ)
          else 0)
        else 0 := by
    intro n'
    unfold patternRaw
    split_ifs <;> simp [Family.model]
  simp_rw [hraw, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hE := D_eq (B.pattern v) a u
  set N := n + edgeProduct (B.pattern v).changed (vals a) (trim (B.pattern v).changed u)
    with hN
  rw [Finset.sum_eq_single N (fun n' _ hn' => ?_) fun hN' => ?_]
  · unfold pairTerm
    have hiff : ((∀ h, Function.Injective (vals a h) ∧ ∀ i, vals a h i ∣ n) ∧
        (∀ h, Function.Injective (vals b h) ∧ ∀ i, vals b h i ∣ N) ∧
        ∀ h, (∀ i, i ∉ (B.pattern v).changed h → vals b h i.castSucc = vals a h i.castSucc) ∧
          ∀ i ∈ (B.pattern v).changed h, ∀ j, trim (B.pattern v).changed u h i ≠ vals a h j ∧
            trim (B.pattern v).changed u h i ≠ vals b h j) ↔
        G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (N : ℤ) b ∧
          (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u := by
      rw [physical_iff, physical_iff, compatible_iff, ban_iff]
      exact and_congr Iff.rfl <| and_congr Iff.rfl forall_and
    by_cases hc : G.physical (J + 1) (n : ℤ) a ∧ G.physical (J + 1) (N : ℤ) b ∧
        (B.pattern v).compatible a b ∧ (B.pattern v).ban a b u
    · rw [ite_eq_left ⟨hc.1, hc.2.1⟩,
        ite_eq_left ⟨hc.2.2.1, hc.2.2.2, by omega⟩,
        ite_eq_left <| hiff.mpr hc, Model.stateMass, ite_eq_left hc.1,
        damping_eq rfl _ n <| le_groupPrimeCount_of_physical hc.1,
        damping_eq rfl _ N <| le_groupPrimeCount_of_physical hc.2.1, hK,
        imaginaryPower_eq <| by rw [hE]; exact (edgeProduct_pos a u).ne', hE, markMass_eq,
        physicalTargetMass_eq, Fintype.card_fin]
      simp only [Pattern.auxMass, Finset.prod_mul_distrib, starRingEnd_apply]
      push_cast
      ring
    grind
  · grind
  · rw [hg N hN', mul_zero]

end Identity

end

/-!
# Upstream's pairing for endpoints of the position alone

Upstream's `Model.pairing X t f g` pairs a function `f` of the position on the
dyad `[X, 2X)` with a function `g` of the state on `t`, through the
symmetrized kernel `physicalKernel`. For `f` the extension by zero of a
function on `S ⊆ [X, 2X)` (`extend`), `t = S' × (all labels)` (`targets`) and
`g` a function of the position:

* the average over slot permutations drops out, since the state mass is
  permutation invariant and both label sums are complete (`sum_physicalKernel`);
* so the pairing is the sum over patterns of `rawPairing` (`pairing_eq_sum`);
* and upstream's norms are the physical norms (`normOn_extend`,
  `normOn_targets`).
-/

open Erdos821.Blueprint.Graph
open scoped Classical
variable {G : PrimeGroups}

/-- The extension of `f` from `S ⊆ ℕ` to `ℤ` by zero. -/
noncomputable def extend (S : Finset ℕ) (f : ℕ → ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n ∧ n.toNat ∈ S then f n.toNat else 0

/-- The states at the positions of `S'`, with all labels. -/
noncomputable def targets {F : FixedData} {J m : ℕ} (A : Model F G J m) (S' : Finset ℕ) :
    Finset A.State :=
  (S'.map Nat.castEmbedding) ×ˢ Finset.univ

/-! ### Permutations of the slots -/

section
variable {M : ℕ} (π : G.Permutations M)

/-- Permuting the slots of each group, as an equivalence of labels. -/
def actEquiv : G.Labels M ≃ G.Labels M where
  toFun := G.act π
  invFun := G.act fun g => (π g)⁻¹
  left_inv a := by funext g i; simp [PrimeGroups.act]
  right_inv a := by funext g i; simp [PrimeGroups.act]

/-- Physical states are invariant under slot permutations. -/
lemma physical_act (n : ℤ) (a : G.Labels M) :
    G.physical M n (G.act π a) ↔ G.physical M n a :=
  forall_congr' fun g => and_congr (EquivLike.injective_comp (π g) <| a g)
    (π g |>.surjective.forall (p := fun i => (a g i |>.val : ℤ) ∣ n)).symm

end

section
variable {F : FixedData} {J m : ℕ} (A : Model F G J m)

/-- The state mass is invariant under slot permutations. -/
lemma stateMass_act
    (π : G.Permutations <| J + F.ell) (n : ℤ) (a : G.Labels <| J + F.ell) :
    A.stateMass (n, G.act π a) = A.stateMass (n, a) := by
  simp only [Model.stateMass, physical_act]

/-- Against the state mass and complete label sums, the symmetrized kernel
pairs as the raw kernel. -/
lemma sum_physicalKernel (n n' : ℤ) (s t : ℂ) :
    ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass (n, a) : ℂ) * s * A.physicalKernel false (n, a) (n', b) * t =
      ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', b) * t := by
  -- each pair of permutations contributes the unpermuted sum
  have hperm : ∀ π τ : G.Permutations <| J + F.ell,
      ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, G.act π a) (n', G.act τ b) * t =
        ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', b) * t := by
    intro π τ
    calc _ = ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, G.act π a) : ℂ) * s *
            A.physicalRaw false (n, G.act π a) (n', G.act τ b) * t := by
          simp only [stateMass_act]
      _ = ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', G.act τ b) * t :=
          Equiv.sum_comp (actEquiv π) fun a => ∑ b : G.Labels (J + F.ell),
            (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', G.act τ b) * t
      _ = _ := Finset.sum_congr rfl fun a _ => Equiv.sum_comp (actEquiv τ) fun b =>
          (A.stateMass (n, a) : ℂ) * s * A.physicalRaw false (n, a) (n', b) * t
  calc _ = ∑ ab : G.Labels (J + F.ell) × G.Labels (J + F.ell),
          ∑ πτ : G.Permutations (J + F.ell) × G.Permutations (J + F.ell),
            ((Fintype.card <| G.Permutations <| J + F.ell : ℂ) ^ 2)⁻¹ *
              ((A.stateMass (n, ab.1) : ℂ) * s *
                A.physicalRaw false (n, G.act πτ.1 ab.1) (n', G.act πτ.2 ab.2) * t) := by
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun ab _ => ?_
        rw [Model.physicalKernel, ← Fintype.sum_prod_type', Finset.mul_sum, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun πτ _ => ?_
        ring
    _ = ∑ πτ : G.Permutations (J + F.ell) × G.Permutations (J + F.ell),
          ((Fintype.card <| G.Permutations <| J + F.ell : ℂ) ^ 2)⁻¹ *
            ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
              (A.stateMass (n, a) : ℂ) * s *
                A.physicalRaw false (n, G.act πτ.1 a) (n', G.act πτ.2 b) * t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun πτ _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ = _ := by
        simp_rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
          ← mul_assoc]
        rw [Nat.cast_mul, ← pow_two, mul_inv_cancel₀ <| pow_ne_zero 2 <| Nat.cast_ne_zero.mpr Fintype.card_ne_zero, one_mul]

end

/-! ### The pairing -/

/-- Upstream's pairing of `extend S f` with a function `g` of the position on
`targets S'` is the sum of the pattern pairings. -/
theorem pairing_eq_sum {F : FixedData} {J m : ℕ} (A : Model F G J m) (X : ℝ)
    (S S' : Finset ℕ) (f g : ℕ → ℂ) (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) :
    A.pairing X (targets A S') (extend S f) (g ·.1.toNat) =
      ∑ v, rawPairing A v S S' f g := by
  unfold Model.pairing
  -- the positions of the dyad outside `S` do not contribute
  rw [← Finset.sum_subset (M := ℂ) (s₁ := S.map Nat.castEmbedding)]
  rotate_left
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨h₁, h₂⟩ := hS k hk
    rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · intro n _ hn
    simp [show extend S f n = 0 by
      refine ite_eq_right fun h => hn <| Finset.mem_map.mpr ⟨n.toNat, h.2, ?_⟩
      simp [Int.toNat_of_nonneg h.1]]
  rw [Finset.sum_map]
  calc _ = ∑ n ∈ S, ∑ n' ∈ S', ∑ a : G.Labels (J + F.ell), ∑ b : G.Labels (J + F.ell),
        (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
          A.physicalKernel false ((n : ℤ), a) ((n' : ℤ), b) * g n' := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [show extend S f (Nat.castEmbedding n) = f n by
          simp [extend, hn]]
        unfold targets
        simp_rw [Finset.sum_product, Finset.sum_map]
        exact Finset.sum_comm
    _ = ∑ n ∈ S, ∑ a : G.Labels (J + F.ell), ∑ n' ∈ S', ∑ b : G.Labels (J + F.ell), ∑ v,
        (A.stateMass ((n : ℤ), a) : ℂ) * star (f n) *
          patternRaw A v ((n : ℤ), a) ((n' : ℤ), b) * g n' :=
      Eq.trans (Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ =>
          sum_physicalKernel A n n' _ _) <| by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        simp_rw [physicalRaw_eq_sum, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
        symm
        unfold rawPairing
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n' _ => ?_
        rw [Finset.sum_comm]

/-! ### Norms -/

variable {F : FixedData} {J m : ℕ} (A : Model F G J m)

/-- The state mass at a position, summed over labels, is the number of
physical lists times `∏ V_g^{-M}`. -/
lemma sum_stateMass (n : ℕ) :
    ∑ a : G.Labels (J + F.ell), A.stateMass ((n : ℤ), a) =
      (physicalLists G.primes (J + F.ell) n).card *
        ∏ g, (harmonicMass <| G.primes g)⁻¹ ^ (J + F.ell) := by
  simp only [Model.stateMass, physical_iff]
  rw [sum_vals fun p => if ∀ g, Function.Injective (p g) ∧ ∀ i, p g i ∣ n then
    G.markMass <| J + F.ell else 0, markMass_eq, physicalLists, Finset.card_filter,
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

/-- Upstream's norm of `extend S f` on the dyad is the physical norm. -/
lemma normOn_extend (X : ℝ)
    (S : Finset ℕ) (f : ℕ → ℂ) (hS : ∀ n ∈ S, X ≤ n ∧ (n : ℝ) < 2 * X) :
    A.normOn (Finset.Ico ⌈X⌉ ⌈2 * X⌉ |>.product Finset.univ) (extend S f ·.1) =
      Real.sqrt (physicalNormSq G.primes (J + F.ell) S f) := by
  unfold Model.normOn
  congr 1
  rw [Finset.product_eq_sprod, Finset.sum_product,
    ← Finset.sum_subset (M := ℝ) (s₁ := S.map Nat.castEmbedding)]
  rotate_left
  · intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨h₁, h₂⟩ := hS k hk
    rw [Finset.mem_Ico, Int.ceil_le, Int.lt_ceil]
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
  · intro n _ hn
    simp [show extend S f n = 0 by
      refine ite_eq_right fun h => hn <| Finset.mem_map.mpr ⟨n.toNat, h.2, ?_⟩
      simp [Int.toNat_of_nonneg h.1]]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [show extend S f (Nat.castEmbedding n) = f n by
    simp [extend, hn], ← Finset.sum_mul]
  rw [show (Nat.castEmbedding n : ℤ) = (n : ℤ) from rfl, sum_stateMass]
  ring

/-- Upstream's norm of a function of the position on `targets S'` is the
physical norm. -/
lemma normOn_targets (S' : Finset ℕ)
    (g : ℕ → ℂ) :
    A.normOn (targets A S') (g ·.1.toNat) =
      Real.sqrt (physicalNormSq G.primes (J + F.ell) S' g) := by
  unfold Model.normOn targets
  congr 1
  rw [Finset.sum_product, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [show (Nat.castEmbedding n : ℤ) = (n : ℤ) from rfl, Int.toNat_natCast,
    ← Finset.sum_mul]
  rw [sum_stateMass]
  ring

end Erdos408.Graph
