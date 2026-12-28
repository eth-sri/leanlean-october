module

public import Erdos821.Blueprint.Classical
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

@[expose] public section

open Filter

namespace Erdos821.P4Cell

open Blueprint Blueprint.Analytic

noncomputable section

/-- §3 ideal-character-cell, with harmonic SW supplied as a hypothesis.
Use the common lcm modulus of two distinct primitive characters, whose
quotient is nonprincipal. Condition on all but one selected big group;
the log cell and the prime group restrict that label to an interval.
Apply HarmonicCharacters, divide by the group mass, and average the other
labels. Precision is absolute and uniform in the cell width/location.
Use no owned blueprint placeholder. -/
def CharacterCellTask : Prop :=
  HarmonicCharacters → ∀ (P : Geometry) (m : ℕ) (qexp D : ℝ),
    0 < qexp → 0 < D → ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop,
      ∀ G : PrimeGroups, Admissible P x G → ∀ k, bigSlots G k m →
      ∀ (Q : ℕ) (h : ℝ) (j : ℤ) (χ ψ : CharacterIndex Q),
        (Q : ℝ) ≤ L x ^ qexp → 0 < h → χ ∈ primitiveCharacters Q →
        ψ ∈ primitiveCharacters Q → χ ≠ ψ →
        ‖expect G k (fun z => if cell h (product G k z) = j then
          star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0)‖ ≤
          K * L x ^ (-D)

private def level {Q : ℕ} (χ : CharacterIndex Q) : ℕ := χ.1.val + 1

/-- The quotient character after both characters have been lifted to their common level. -/
private noncomputable def cellQuotient {Q : ℕ} (χ ψ : CharacterIndex Q) :
    DirichletCharacter ℂ (Nat.lcm (level χ) (level ψ)) :=
  (DirichletCharacter.changeLevel (Nat.dvd_lcm_left _ _) χ.2)⁻¹ *
    DirichletCharacter.changeLevel (Nat.dvd_lcm_right _ _) ψ.2

private lemma primitive_of_mem {Q : ℕ} {χ : CharacterIndex Q}
    (hχ : χ ∈ primitiveCharacters Q) : χ.2.IsPrimitive := by
  classical
  exact (Finset.mem_filter.mp hχ).2

private lemma cellQuotient_ne_one {Q : ℕ} {χ ψ : CharacterIndex Q}
    (hχ : χ ∈ primitiveCharacters Q) (hψ : ψ ∈ primitiveCharacters Q)
    (hne : χ ≠ ψ) : cellQuotient χ ψ ≠ 1 := by
  intro hq
  let n := level χ
  let m := level ψ
  let : NeZero (Nat.lcm n m) := ⟨ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  have hEq :
      DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2 =
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2 := by
    let A := DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2
    let B := DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2
    have hq' : A⁻¹ * B = 1 := hq
    calc
      A = A * 1 := by simp
      _ = A * (A⁻¹ * B) := by grind
      _ = B := by group
  have hCond := congrArg DirichletCharacter.conductor hEq
  have hlevels : n = m := by
    have hnprim : χ.2.conductor = n := primitive_of_mem hχ
    have hmprim : ψ.2.conductor = m := primitive_of_mem hψ
    have hCondχ :
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2).conductor = χ.2.conductor :=
      χ.2.conductor_changeLevel (Nat.dvd_lcm_left n m)
    have hCondψ :
        (DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2).conductor = ψ.2.conductor :=
      ψ.2.conductor_changeLevel (Nat.dvd_lcm_right n m)
    omega
  apply hne
  cases χ with
  | mk a c =>
    cases ψ with
    | mk b d =>
      have hab' : a = b := Fin.ext (by simpa [n, m, level] using congrArg (fun q : ℕ => q - 1) hlevels)
      subst b
      have hcd : c = d := by
        let : NeZero (Nat.lcm (a.val + 1) (a.val + 1)) :=
          ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
        exact DirichletCharacter.changeLevel_injective
          (Nat.dvd_lcm_left (a.val + 1) (a.val + 1)) (by exact hEq)
      subst d
      rfl

private lemma cellQuotient_eval {Q : ℕ} (χ ψ : CharacterIndex Q) (a : ℕ) :
    cellQuotient χ ψ (a : ZMod (Nat.lcm (level χ) (level ψ))) =
      star (charValue χ a) * charValue ψ a := by
  classical
  let n := level χ
  let m := level ψ
  let r := Nat.lcm n m
  let : NeZero r := ⟨Nat.ne_of_gt (Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _))⟩
  by_cases ha : IsUnit (a : ZMod r)
  · have hac : a.Coprime r := (ZMod.isUnit_iff_coprime a r).mp ha
    change
      ((DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2)⁻¹ *
        DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2)
          (a : ZMod r) = _
    rw [MulChar.mul_apply, ← MulChar.star_apply', show DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2 (a : ZMod r) = χ.2 a by
        calc
          _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_left n m) χ.2
              (ha.unit : ZMod r) := by simp
          _ = _ := (DirichletCharacter.changeLevel_eq_cast_of_dvd χ.2
                (Nat.dvd_lcm_left n m) ha.unit)
          _ = _ := by
            congr 1
            calc
              _ = ZMod.cast (a : ZMod r) := by
                simp
              _ = _ := ZMod.cast_natCast (Nat.dvd_lcm_left n m) a, show DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2 (a : ZMod r) = ψ.2 (a : ZMod m) by
        have h := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ.2
          (Nat.dvd_lcm_right n m) ha.unit
        calc
          _ = DirichletCharacter.changeLevel (Nat.dvd_lcm_right n m) ψ.2
              (ha.unit : ZMod r) := by simp
          _ = ψ.2 (ZMod.cast (ha.unit : ZMod r)) := h
          _ = ψ.2 (a : ZMod m) := by
            congr 1
            calc
              _ = ZMod.cast (a : ZMod r) := by
                simp
              _ = _ := ZMod.cast_natCast (Nat.dvd_lcm_right n m) a]
    rfl
  · rcases not_and_or.mp (show ¬ (a.Coprime n ∧ a.Coprime m) by
        intro h
        exact ha ((ZMod.isUnit_iff_coprime a r).2 <|
          Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul n m) (Nat.Coprime.mul_right h.1 h.2))) with hn | hm
    · have hχ : ¬ IsUnit (a : ZMod n) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hq : cellQuotient χ ψ (a : ZMod r) = 0 := by
        exact MulChar.map_nonunit (cellQuotient χ ψ) ha
      simp [hq, show charValue χ a = 0 by exact MulChar.map_nonunit χ.2 hχ]
    · have hψ : ¬ IsUnit (a : ZMod m) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hq : cellQuotient χ ψ (a : ZMod r) = 0 := by
        exact MulChar.map_nonunit (cellQuotient χ ψ) ha
      simp [hq, show charValue ψ a = 0 from MulChar.map_nonunit ψ.2 hψ]

private abbrev Coordinate (G : PrimeGroups) (k : Fin G.size → ℕ) :=
  Σ g, Fin (k g)

private def coordinateEquiv (G : PrimeGroups) (k : Fin G.size → ℕ) :
    Tuple G k ≃ (∀ i : Coordinate G k, Label G i.1) :=
  (Equiv.piCurry (fun g (_ : Fin (k g)) => Label G g)).symm

private def splitCoordinate (G : PrimeGroups) (k : Fin G.size → ℕ)
    (i₀ : Coordinate G k) :
    Tuple G k ≃ Label G i₀.1 ×
      (∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :=
  (coordinateEquiv G k).trans
    (Equiv.piSplitAt i₀ (fun i : Coordinate G k => Label G i.1))

private def restWeight {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) : ℝ :=
  ∏ i, mu G i.1.1 (y i).val

private def restProduct {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) : ℕ :=
  ∏ i, (y i).val

private lemma product_coordinate {G : PrimeGroups} {k : Fin G.size → ℕ}
    (z : Tuple G k) :
    product G k z = ∏ i : Coordinate G k, (coordinateEquiv G k z i).val := by
  classical
  simp [product, coordinateEquiv, Finset.prod_sigma']
  rfl

private lemma tupleWeight_coordinate {G : PrimeGroups} {k : Fin G.size → ℕ}
    (z : Tuple G k) :
    tupleWeight G k z = ∏ i : Coordinate G k,
      mu G i.1 (coordinateEquiv G k z i).val := by
  classical
  simp [tupleWeight, coordinateEquiv, Finset.prod_sigma']
  rfl

private lemma tupleWeight_split {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (p : Label G i₀.1)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    tupleWeight G k ((splitCoordinate G k i₀).symm (p, y)) =
      mu G i₀.1 p.val * restWeight i₀ y := by
  classical
  rw [tupleWeight_coordinate]
  let f : Coordinate G k → ℝ := fun i =>
    mu G i.1 (((Equiv.piSplitAt i₀ (fun i => Label G i.1)).symm
      (p, y) i).val)
  calc
    _ = _ := by
      symm
      exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    _ = _ := by
      have hfirst : f i₀ = mu G i₀.1 p.val := by simp [f, Equiv.piSplitAt]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, f i = restWeight i₀ y := by
        rw [Finset.prod_subtype (s := Finset.univ.erase i₀)
          (p := fun i => i ≠ i₀) (F := inferInstance)
          (by grind)]
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, Equiv.piSplitAt, i.property]
      grind

private lemma product_split {G : PrimeGroups} {k : Fin G.size → ℕ}
    (i₀ : Coordinate G k) (p : Label G i₀.1)
    (y : ∀ i : {i : Coordinate G k // i ≠ i₀}, Label G i.1.1) :
    product G k ((splitCoordinate G k i₀).symm (p, y)) =
      restProduct i₀ y * p.val := by
  classical
  rw [product_coordinate]
  let f : Coordinate G k → ℕ := fun i =>
    (((Equiv.piSplitAt i₀ (fun i => Label G i.1)).symm
      (p, y) i).val)
  calc
    _ = _ := by
      symm
      exact Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)
    _ = _ := by
      have hfirst : f i₀ = p.val := by simp [f, Equiv.piSplitAt]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, f i = restProduct i₀ y := by
        rw [Finset.prod_subtype (s := Finset.univ.erase i₀)
          (p := fun i => i ≠ i₀) (F := inferInstance)
          (by grind)]
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, Equiv.piSplitAt, i.property]
      grind

private lemma labelWeight_sum {G : PrimeGroups} (g : Fin G.size)
    (hmass : 0 < mass G g) :
    ∑ p : Label G g, mu G g p.val = 1 := by
  classical
  have hrecip : ∑ p : Label G g, (p.val : ℝ)⁻¹ = mass G g := by
    simpa [mass, Label] using
      (Finset.sum_attach (G.primes g) fun p => (p : ℝ)⁻¹)
  have hm0 : mass G g ≠ 0 := ne_of_gt hmass
  calc
    _ =
        ∑ p : Label G g, (mass G g)⁻¹ * (p.val : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpPrime := G.prime g p.val p.property
      have hp0 : (p.val : ℝ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
      simp [mu, div_eq_mul_inv]
      field_simp
    _ = (mass G g)⁻¹ * ∑ p : Label G g, (p.val : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
    _ = 1 := by grind

private lemma cell_mul_eq_iff_band (h : ℝ) (j : ℤ) (a p : ℕ)
    (hh : 0 < h) (ha : 0 < a) (hp : 0 < p) :
    cell h (a * p) = j ↔
      Real.exp ((j : ℝ) * h) / (a : ℝ) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ) := by
  have haR : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hprod : 0 < ((a * p : ℕ) : ℝ) := by positivity
  rw [cell, Int.floor_eq_iff]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hhi' : Real.log ((a * p : ℕ) : ℝ) < ((j + 1 : ℤ) : ℝ) * h := by
      simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hh).mp hhi
    constructor
    · apply (div_le_iff₀ haR).2
      calc
        Real.exp ((j : ℝ) * h) ≤ Real.exp (Real.log ((a * p : ℕ) : ℝ)) :=
          Real.exp_le_exp.mpr ((le_div_iff₀ hh).mp hlo)
        _ = ((a * p : ℕ) : ℝ) := Real.exp_log hprod
        _ = (p : ℝ) * (a : ℝ) := by grind
    · apply (lt_div_iff₀ haR).2
      calc
        _ = a * (p : ℝ) := by ring
        _ = ((a * p : ℕ) : ℝ) := by simp
        _ = Real.exp (Real.log ((a * p : ℕ) : ℝ)) := (Real.exp_log hprod).symm
        _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := Real.exp_lt_exp.mpr hhi'
  · rintro ⟨hlo, hhi⟩
    constructor
    · apply (le_div_iff₀ hh).2
      have hmul : Real.exp ((j : ℝ) * h) ≤ ((a * p : ℕ) : ℝ) := by
        calc
          Real.exp ((j : ℝ) * h) ≤ (a : ℝ) * (p : ℝ) := by
            nlinarith [(div_le_iff₀ haR).1 hlo]
          _ = ((a * p : ℕ) : ℝ) := by simp
      have hmul' : Real.exp ((j : ℝ) * h) ≤ Real.exp (Real.log ((a * p : ℕ) : ℝ)) := by
        calc
          Real.exp ((j : ℝ) * h) ≤ ((a * p : ℕ) : ℝ) := hmul
          _ = Real.exp (Real.log ((a * p : ℕ) : ℝ)) := (Real.exp_log hprod).symm
      simpa using (Real.exp_le_exp.mp hmul')
    ·
      simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hh).2 (show Real.log ((a * p : ℕ) : ℝ) < ((j + 1 : ℤ) : ℝ) * h by exact Real.exp_lt_exp.mp (by
              calc
                _ = ((a * p : ℕ) : ℝ) := Real.exp_log hprod
                _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := (by
                    calc
                      _ = (a : ℝ) * (p : ℝ) := by simp
                      _ < Real.exp (((j + 1 : ℤ) : ℝ) * h) := by
                        nlinarith [(lt_div_iff₀ haR).1 hhi])))

private lemma nat_mem_Icc_ceil_floor (lo hi : ℝ) (hhi : 0 ≤ hi) (p : ℕ) :
    p ∈ Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊ ↔ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi := by
  simp [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff hhi]

private lemma cell_group_interval_set_eq {G : PrimeGroups} (g : Fin G.size)
    (a : ℕ) (h : ℝ) (j : ℤ) (loGroup hiGroup lowerPrime upperPrime lo hi : ℝ)
    (hgroup : ∀ p, p ∈ G.primes g ↔ p.Prime ∧ loGroup ≤ (p : ℝ) ∧ (p : ℝ) ≤ hiGroup)
    (hprimeLower : ∀ p, p ∈ G.primes g → lowerPrime ≤ (p : ℝ))
    (hprimeUpper : ∀ p, p ∈ G.primes g → (p : ℝ) ≤ upperPrime)
    (ha : 0 < a) (hh : 0 < h) (hhiNonneg : 0 ≤ hi)
    (hlo : lo = max loGroup (max lowerPrime
      (Real.exp ((j : ℝ) * h) / (a : ℝ))))
    (hhi : hi = min hiGroup (min upperPrime
      ((Nat.ceil (Real.exp (((j + 1 : ℤ) : ℝ) * h) / (a : ℝ)) - 1 : ℕ) : ℝ))) :
    (G.primes g).filter (fun p => cell h (a * p) = j) =
      (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime := by
  classical
  let upperCell := Real.exp ((j + 1 : ℤ) * h) / a
  let lastNat := Nat.ceil upperCell - 1
  have hupperCell : 0 < upperCell := by
    positivity
  have hceil_of_lt {p : ℕ} (hp : (p : ℝ) < upperCell) : p < Nat.ceil upperCell := by
    exact Nat.lt_ceil.mpr hp
  have hp_le_last {p : ℕ} (hp : (p : ℝ) < upperCell) : p ≤ lastNat := by
    grind
  have hlastNat_lt {p : ℕ} (hp : p ≤ lastNat) : (p : ℝ) < upperCell := by
    exact lt_of_le_of_lt (Nat.cast_le.mpr hp) (by
        rw [Nat.cast_sub (Nat.one_le_ceil_iff.mpr hupperCell)]
        simpa [sub_lt_iff_lt_add] using Nat.ceil_lt_add_one hupperCell.le)
  ext p
  simp only [Finset.mem_filter]
  rw [nat_mem_Icc_ceil_floor lo hi hhiNonneg p]
  constructor
  · rintro ⟨hpgroup, hcell⟩
    have hpinfo := (hgroup p).mp hpgroup
    rcases hpinfo with ⟨hpprime, hpLoGroup, hpHiGroup⟩
    have hpBounds := cell_mul_eq_iff_band h j a p hh ha (Nat.Prime.pos hpprime) |>.mp hcell
    have hpLo : lo ≤ (p : ℝ) := by
      grind
    have hpHi : (p : ℝ) ≤ hi := by
      rw [hhi]
      apply le_min
      · exact hpHiGroup
      · apply le_min
        · grind
        · exact_mod_cast hp_le_last hpBounds.2
    grind
  · rintro ⟨⟨hpLo, hpHi⟩, hpprime⟩
    rw [hlo] at hpLo
    rcases max_le_iff.mp hpLo with ⟨hpLoGroup, hpLower⟩
    rcases max_le_iff.mp hpLower with ⟨hpLowerPrime, hpCellLower⟩
    rw [hhi] at hpHi
    rcases le_min_iff.mp hpHi with ⟨hpHiGroup, hpUpper⟩
    rcases le_min_iff.mp hpUpper with ⟨hpUpperPrime, hpLast⟩
    have hpLast' : p ≤ lastNat := by exact_mod_cast hpLast
    have hpCellUpper : (p : ℝ) < upperCell := hlastNat_lt hpLast'
    have hpgroup : p ∈ G.primes g := by grind
    have hcell := (cell_mul_eq_iff_band h j a p hh ha (Nat.Prime.pos hpprime)).mpr
      ⟨hpCellLower, hpCellUpper⟩
    grind

theorem CharacterCellTask_proof : CharacterCellTask := by
  intro H P m qexp D hqexp hD
  obtain ⟨K0, hK0, hHEvent⟩ := H P.c 1 _ D (by
      rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
      linarith) (by norm_num) (show 0 < 2 * qexp by positivity) hD
  have hvmin := P.positive.2.2.1
  refine ⟨K0 / P.vmin, div_pos hK0 hvmin, ?_⟩
  have hLarge : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x :=
    Filter.eventually_atTop.2 ⟨Real.exp 1, fun _ hx => hx⟩
  filter_upwards [hHEvent, hLarge] with x hHarm hxLarge
  have hlogx : 1 ≤ L x := by
    unfold L
    rw [← Real.log_exp 1]
    gcongr
  have hdle1 : P.d ≤ 1 := by
    rcases P.ordered with ⟨ha, hab, hbc, hcd, hd⟩
    linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxLarge
  have hExpUpper : Real.exp (L x ^ P.d) ≤ x := by
    calc
      _ ≤ _ := Real.exp_le_exp.mpr (Real.rpow_le_self_of_one_le hlogx hdle1)
      _ = x := Real.exp_log hxpos
  intro G hG k hk Q h j χ ψ hQ hwidth hχ hψ hne
  have hactive : ∃ g : Fin G.size, 0 < k g := by
    have hsumPos := hk.1
    by_contra hnone
    have hzero : ∀ g : Fin G.size, k g = 0 := by
      grind
    have hsum : (∑ g : Fin G.size, k g) = 0 := by
      apply Finset.sum_eq_zero
      grind
    omega
  obtain ⟨g, hgk⟩ := hactive
  have hgsmall : g ∉ G.small := by
    intro hgs
    have hkzero := (hk.2 g).2 hgs
    omega
  let i0 : Coordinate G k := ⟨g, ⟨0, hgk⟩⟩
  have hmassAll : ∀ g : Fin G.size, 0 < mass G g := by
    intro g
    exact lt_of_lt_of_le hvmin (hG.2.2.1 g).1
  let e := splitCoordinate G k i0
  have hrestMass : ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
      restWeight i0 y = 1 := by
          classical
          let e := splitCoordinate G k i0
          have htotal : ∑ z : Tuple G k, tupleWeight G k z = 1 := by
              classical
              calc
                (∑ z : Tuple G k, tupleWeight G k z) =
                    ∏ g : Fin G.size,
                      ∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val := by
                  unfold tupleWeight
                  exact (Fintype.prod_sum
                    (κ := fun g => Fin (k g) → Label G g)
                    (f := fun g f => ∏ j, mu G g (f j).val)).symm
                _ = 1 := by
                  calc
                    _ = ∏ g : Fin G.size, (1 : ℝ) := by
                      apply Finset.prod_congr rfl
                      intro g hg
                      classical
                      calc
                        (∑ f : Fin (k g) → Label G g, ∏ j, mu G g (f j).val) =
                          _ := by
                            exact (Fintype.sum_pow (fun p : Label G g => mu G g p.val) (k g)).symm
                        _ = 1 := by rw [labelWeight_sum g (hmassAll g)]; simp
                    _ = 1 := by simp
          have hfactor :
              (∑ z : Tuple G k, tupleWeight G k z) =
                (∑ p : Label G i0.1, mu G i0.1 p.val) *
                  ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1), restWeight i0 y := by
            calc
              _ =
                  ∑ xy : Label G i0.1 ×
                      (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
                    tupleWeight G k (e.symm xy) := by
                exact Fintype.sum_equiv e (fun z => tupleWeight G k z)
                  (fun xy => tupleWeight G k (e.symm xy)) (by simp)
              _ = ∑ xy : Label G i0.1 ×
                      (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
                    mu G i0.1 xy.1.val * restWeight i0 xy.2 := by
                apply Finset.sum_congr rfl
                intro xy hxy
                exact tupleWeight_split i0 xy.1 xy.2
              _ = _ := by
                rw [Fintype.sum_prod_type]
                exact (Finset.sum_mul_sum Finset.univ Finset.univ
                  (fun p : Label G i0.1 => mu G i0.1 p.val)
                  (restWeight i0)).symm
          have hlabel := labelWeight_sum i0.1 (hmassAll i0.1)
          grind
  let F : Tuple G k → ℂ := fun z =>
    if cell h (product G k z) = j then
      star (charValue χ (product G k z)) * charValue ψ (product G k z) else 0
  have hsplit :
      expect G k F =
        ∑ xy : Label G g ×
            (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
          (restWeight i0 xy.2 : ℂ) *
            (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
              (mu G g xy.1.val : ℂ) * cellQuotient χ ψ
                (restProduct i0 xy.2 * xy.1.val) else 0) := by
    calc
      expect G k F =
          ∑ z : Tuple G k, (tupleWeight G k z : ℂ) * F z := rfl
      _ = ∑ xy : Label G g ×
              (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
            (tupleWeight G k (e.symm xy) : ℂ) * F (e.symm xy) := by
        exact Fintype.sum_equiv e
          (fun z => (tupleWeight G k z : ℂ) * F z)
          (fun xy => (tupleWeight G k (e.symm xy) : ℂ) * F (e.symm xy))
          (by simp)
      _ = ∑ xy : Label G g ×
              (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
            (restWeight i0 xy.2 : ℂ) *
              (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
                (mu G g xy.1.val : ℂ) *
                  cellQuotient χ ψ (restProduct i0 xy.2 * xy.1.val) else 0) := by
        apply Finset.sum_congr rfl
        intro xy hxy
        change
          (tupleWeight G k ((splitCoordinate G k i0).symm xy)) *
            (if cell h (product G k ((splitCoordinate G k i0).symm xy)) = j then
              star (charValue χ (product G k ((splitCoordinate G k i0).symm xy))) *
                charValue ψ (product G k ((splitCoordinate G k i0).symm xy)) else 0) = _
        rw [tupleWeight_split, product_split]
        by_cases hc : cell h (restProduct i0 xy.2 * xy.1.val) = j
        · simp only [ite_eq_left hc]
          rw [← cellQuotient_eval χ ψ (restProduct i0 xy.2 * xy.1.val)]
          push_cast
          ring
        grind
  have hsplitOuter :
      (∑ xy : Label G g ×
          (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
        (restWeight i0 xy.2 : ℂ) *
          (if cell h (restProduct i0 xy.2 * xy.1.val) = j then
            (mu G g xy.1.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 xy.2 * xy.1.val) else 0)) =
        ∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
          (restWeight i0 y : ℂ) *
            ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
              (mu G g p.val : ℂ) *
                cellQuotient χ ψ (restProduct i0 y * p.val) else 0 := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro y hy
    rw [Finset.mul_sum]
  have hinner (y : ∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1) :
      ‖∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
        (mu G g p.val : ℂ) *
          cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ ≤
        (K0 / P.vmin) * L x ^ (-D) := by
    classical
    let n := level χ
    let m := level ψ
    let r := Nat.lcm n m
    let q := cellQuotient χ ψ
    have hrpos : 0 < r := Nat.lcm_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hrone : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hrpos.ne'
    have hmass := (hG.2.2.1 g).1
    have hvmin := P.positive.2.2.1
    have hmassPos := lt_of_lt_of_le hvmin hmass
    obtain ⟨loGroup, hiGroup, hgroup⟩ := hG.2.2.2.2 g (by simp [PrimeGroups.big, hgsmall])
    obtain ⟨p₀, hp₀⟩ := show (G.primes g).Nonempty by
        by_contra hne'
        have hempty : G.primes g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        have : mass G g = 0 := by simp [mass, hempty]
        linarith
    have hhiGroupNonneg : 0 ≤ hiGroup := by
      grind
    let upperCell := Real.exp ((j + 1 : ℤ) * h) / (Erdos821.P4Cell.restProduct i0 y)
    let lastNat := Nat.ceil upperCell - 1
    let lo := max loGroup (max (Real.exp (L x ^ P.c)) (Real.exp (j * h) / (Erdos821.P4Cell.restProduct i0 y)))
    let hi := min hiGroup (min (Real.exp (L x ^ P.d)) lastNat)
    have hhiNonneg : 0 ≤ hi := by
      positivity
    have hIntervalSet := cell_group_interval_set_eq g (Erdos821.P4Cell.restProduct i0 y) h j loGroup hiGroup
      _ _ lo hi hgroup
      (by
          intro p hp
          have h := hG.2.2.2.1 g p hp
          grind) (by
          intro p hp
          have h := hG.2.2.2.1 g p hp
          grind) (by
              classical
              unfold restProduct
              apply Finset.prod_pos
              intro i hi
              exact Nat.Prime.pos (G.prime i.1.1 (y i).val (y i).property)) hwidth hhiNonneg rfl rfl
    let S : Finset ℕ := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime
    have hμ (p : Label G g) :
        (mu G g p.val : ℂ) = (mass G g : ℂ)⁻¹ * (p.val : ℂ)⁻¹ := by
      have hm0 : (mass G g : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hmassPos
      have hp0 : (p.val : ℂ) ≠ 0 := by exact_mod_cast (G.prime g p.val p.property).ne_zero
      simp [mu]
      ring
    have hqmul (p : ℕ) : q _ =
        q (Erdos821.P4Cell.restProduct i0 y) * q p := map_mul q _ _
    let c : ℂ := (mass G g : ℂ)⁻¹ * q (Erdos821.P4Cell.restProduct i0 y)
    let f (p : ℕ) : ℂ := q p * mellin p 0 / (p : ℂ)
    have hterm (p : Label G g) :
        (mu G g p.val : ℂ) * q ((Erdos821.P4Cell.restProduct i0 y) * p.val) = c * f p.val := by
      rw [hμ p, hqmul p.val]
      dsimp [c, f]
      simp only [show mellin p.val 0 = 1 by simp [Erdos821.Blueprint.Analytic.mellin], div_eq_mul_inv]
      ring
    have hsum :
        (∑ p : Label G g, if cell h ((Erdos821.P4Cell.restProduct i0 y) * p.val) = j then
            (mu G g p.val : ℂ) * q ((Erdos821.P4Cell.restProduct i0 y) * p.val) else 0) =
          c * ∑ p ∈ S, f p := by
      calc
        _ = ∑ p : Label G g, c * (if cell h ((Erdos821.P4Cell.restProduct i0 y) * p.val) = j then f p.val else 0) := by
          apply Finset.sum_congr rfl
          intro p hp
          by_cases hc : cell h ((Erdos821.P4Cell.restProduct i0 y) * p.val) = j
          · simp only [ite_eq_left hc]
            exact hterm p
          · simp [hc]
        _ = c * ∑ p : Label G g, if cell h ((Erdos821.P4Cell.restProduct i0 y) * p.val) = j then f p.val else 0 := by
          rw [Finset.mul_sum]
        _ = c * ∑ p ∈ G.primes g, if cell h ((Erdos821.P4Cell.restProduct i0 y) * p) = j then f p else 0 := by
          congr 1
          simpa [Label] using (Finset.sum_attach (G.primes g)
            (fun p => if cell h ((Erdos821.P4Cell.restProduct i0 y) * p) = j then f p else 0))
        _ = _ := by
          rw [← Finset.sum_filter]
        _ = _ := by rw [show (G.primes g).filter (fun p => cell h ((Erdos821.P4Cell.restProduct i0 y) * p) = j) = S by omega]
    by_cases hlohi : lo ≤ hi
    · rw [hsum]
      calc
        _ = _ := norm_mul _ _
        _ ≤ _ :=
          mul_le_mul (show ‖c‖ ≤ P.vmin⁻¹ by
              rw [norm_mul, show ‖(mass G g : ℂ)⁻¹‖ = (mass G g)⁻¹ by simp [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmassPos]]
              calc
                _ ≤ _ :=
                  mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one q _) (by positivity)
                _ ≤ P.vmin⁻¹ := by
                  simpa using one_div_le_one_div_of_le hvmin hmass) (hHarm lo hi 0 r q (by
                          dsimp [lo]
                          simp) hlohi (by simpa using (by grind))
                          hrone (by have hlcm : Nat.lcm (level χ) (level ψ) ≤ level χ * level ψ :=
                                      Nat.le_of_dvd (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.lcm_dvd_mul _ _)
                                    calc
                                      _ ≤ (level χ) * (level ψ : ℝ) := by
                                        exact_mod_cast hlcm
                                      _ ≤ Q * (Q : ℝ) := by exact_mod_cast (Nat.mul_le_mul (Nat.succ_le_of_lt χ.1.is_lt) (Nat.succ_le_of_lt ψ.1.is_lt))
                                      _ = (Q : ℝ) ^ 2 := by ring
                                      _ ≤ (L x ^ qexp) ^ 2 := by gcongr
                                      _ = L x ^ (2 * qexp) := by
                                        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hlogx)]
                                        ring_nf) (cellQuotient_ne_one hχ hψ hne) (by simp; positivity)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hsum, show S = ∅ by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hpint := (nat_mem_Icc_ceil_floor lo hi hhiNonneg p).mp (Finset.mem_filter.mp hp).1
          exact (not_le_of_gt (lt_of_not_ge hlohi)) (hpint.1.trans hpint.2)]
      simp
      positivity
  have htermNorm (y : ∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1) :
      ‖(restWeight i0 y : ℂ) *
        (∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
          (mu G g p.val : ℂ) *
            cellQuotient χ ψ (restProduct i0 y * p.val) else 0)‖ ≤
        restWeight i0 y * ((K0 / P.vmin) * L x ^ (-D)) := by
    have hnonneg := show 0 ≤ restWeight i0 y by
        classical
        unfold restWeight
        apply Finset.prod_nonneg
        intro i hi
        exact one_div_nonneg.mpr (mul_nonneg (le_of_lt (hmassAll i.1.1)) (Nat.cast_nonneg _))
    rw [norm_mul]
    rw [show ‖(restWeight i0 y : ℂ)‖ = restWeight i0 y by simp [Complex.norm_real, abs_of_nonneg hnonneg]]
    exact mul_le_mul_of_nonneg_left (hinner y) hnonneg
  rw [hsplit, hsplitOuter]
  calc
    ‖∑ y : (∀ i : {i : Coordinate G k // i ≠ i0}, Label G i.1.1),
        (restWeight i0 y : ℂ) *
          ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
            (mu G g p.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ ≤
      ∑ y, ‖(restWeight i0 y : ℂ) *
          ∑ p : Label G g, if cell h (restProduct i0 y * p.val) = j then
            (mu G g p.val : ℂ) *
              cellQuotient χ ψ (restProduct i0 y * p.val) else 0‖ := norm_sum_le _ _
    _ ≤ ∑ y, restWeight i0 y * ((K0 / P.vmin) * L x ^ (-D)) := by
      apply Finset.sum_le_sum
      grind
    _ = _ := by
      rw [← Finset.sum_mul, hrestMass]
      simp
