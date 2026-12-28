module

public import Erdos408.Hypotheses
public import Erdos821.Blueprint.Ideal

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
abbrev primeGroups {n } (P : Fin n → Finset ℕ) (big : Finset (Fin n))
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
    p.Prime ∧ a ≤ p ∧ p ≤ b := by
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc] at hp
  exact ⟨hp.2, Nat.ceil_le.mp hp.1.1, (Nat.le_floor_iff' hp.2.ne_zero).mp hp.1.2⟩

/-- `p ∈ primesIcc a b` exactly when `p` is a prime in `[a, b]`. -/
lemma mem_primesIcc_iff :
    p ∈ primesIcc a b ↔ p.Prime ∧ a ≤ p ∧ p ≤ b := by
  refine ⟨mem_primesIcc, fun ⟨hp, ha, hb⟩ => ?_⟩
  rw [primesIcc, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨Nat.ceil_le.mpr ha, (Nat.le_floor_iff' hp.ne_zero).mpr hb⟩, hp⟩

end

section

variable {n : ℕ} {P : Fin n → Finset ℕ} {big : Finset (Fin n)}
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
