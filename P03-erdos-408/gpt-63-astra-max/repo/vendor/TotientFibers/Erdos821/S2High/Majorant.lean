module

public import Erdos821.S2.PhysicalCompatibility

@[expose] public noncomputable section

namespace Erdos821.S2High

section
open Erdos821.Blueprint.Graph

variable (F : FixedData)

theorem eta_bounds (n : ℕ) (i : Fin <| n + 1) :
    0 ≤ eta F n i ∧ eta F n i ≤ 1 := by
  have hsqrt_nonneg : 0 ≤ Real.sqrt F.q := Real.sqrt_nonneg _
  have hsqrt_lt_one : Real.sqrt F.q < 1 := by
    simpa only [Real.sqrt_one] using (Real.sqrt_lt_sqrt F.q_pos.le F.q_lt)
  have hq_nonneg := F.q_pos.le
  unfold eta visitQ
  split_ifs <;> constructor <;> nlinarith [F.q_lt]

theorem baselinePrime_eq_sum_div (n p : ℕ) :
    baselinePrime F n p = 1 - (∑ i : Fin (n + 1), eta F n i) / (p : ℝ) := by
  unfold baselinePrime
  congr 1
  ring

theorem baselinePrime_bounds_of_cutoff (P : PrimeGroups) (x : ℝ)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp (L x ^ F.c) / 2)
    (g : P.BigGroup) (p : P.Prime g.val) :
    1 / 2 ≤ baselinePrime F n p.val ∧ baselinePrime F n p.val ≤ 1 := by
  rcases hP with ⟨_, _, _, _, hV, hPrime⟩
  have hpRange := hPrime g.val p.val p.property
  simp only [g.property, ite_true] at hpRange
  have hpstar := hpRange.1
  have hpPos : 0 < (p.val : ℝ) := by
    exact_mod_cast P.prime g.val p.val p.property |>.pos
  let e := ∑ i : Fin (n + 1), eta F n i
  have he : 0 ≤ e := by
    dsimp [e]
    exact Finset.sum_nonneg fun i _ => eta_bounds F n i |>.1
  have heLe : e ≤ (n + 1 : ℝ) := by
    dsimp [e]
    exact le_of_le_of_eq (Finset.sum_le_sum fun i _ => eta_bounds F n i |>.2) <| by simp
  have hbaseEq : baselinePrime F n p.val = 1 - e / (p.val : ℝ) := by
    dsimp [e]
    rw [baselinePrime_eq_sum_div]
  have hdivNonneg := div_nonneg he hpPos.le
  have hdivLe : e / (p.val : ℝ) ≤ 1 / 2 :=
    div_le_iff₀ hpPos |>.2 <| by nlinarith
  rw [hbaseEq]
  constructor <;> linarith

end

section
open Erdos821.Blueprint.Graph
variable {P : PrimeGroups} {J ell m : ℕ}

section
variable (ν : Pattern P J ell m)

def coefficientSup : ℝ :=
  sSup <| Set.range fun z : P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J =>
    ‖ν.coefficient z.1 z.2.1 z.2.2‖

theorem coefficientSup_nonneg : 0 ≤ coefficientSup ν := by
  classical
  let α := P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J
  by_cases hα : Nonempty α
  · obtain ⟨z⟩ := hα
    exact norm_nonneg _ |>.trans <| le_csSup (Set.finite_range _).bddAbove ⟨z, rfl⟩
  · have hRange : Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    unfold coefficientSup
    rw [hRange]
    simp

def majorantPattern : Pattern P J ell m :=
  { ν with
    coefficient := fun _ _ _ => (coefficientSup ν : ℂ)
    coefficient_aux_ext := by
      intro a b u v huv
      rfl }

theorem majorantPattern_sup :
    sSup (Set.range fun z : P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J =>
      ‖majorantPattern ν |>.coefficient z.1 z.2.1 z.2.2‖) = coefficientSup ν := by
  classical
  let α := P.BigLabels (J + ell) × P.BigLabels (J + ell) × P.BigAux J
  have hnorm : ‖(coefficientSup ν : ℂ)‖ = coefficientSup ν := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg <| coefficientSup_nonneg ν]
  by_cases hα : Nonempty α
  · have hRange : Set.range (fun _ : α => ‖(coefficientSup ν : ℂ)‖) =
        {coefficientSup ν} := by
      apply Set.ext
      intro y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · grind
      · intro hy
        subst y
        obtain ⟨z⟩ := hα
        exact ⟨z, hnorm⟩
    change sSup (Set.range fun z => ‖(coefficientSup ν : ℂ)‖) = coefficientSup ν
    rw [hRange]
    simp
  · have hRange : Set.range (fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    have hMajRange : Set.range (fun z : α => ‖(coefficientSup ν : ℂ)‖) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      rcases hy with ⟨z, _⟩
      exact hα ⟨z⟩
    change sSup (Set.range fun z => ‖(coefficientSup ν : ℂ)‖) =
      sSup (Set.range fun z : α => ‖ν.coefficient z.1 z.2.1 z.2.2‖)
    rw [hMajRange, hRange]

end

variable {F : FixedData} (A : Model F P J m)

def majorantModel : Model F P J m :=
  { A with pattern := fun i => majorantPattern <| A.pattern i }

theorem majorantModel_patternMass :
    (majorantModel A).patternMass = A.patternMass := by
  classical
  simp only [Model.patternMass, majorantModel]
  apply Finset.sum_congr rfl
  intro i hi
  apply majorantPattern_sup

end

section
open Erdos821.Blueprint.Graph

section
variable (P : PrimeGroups) (g : P.BigGroup)

lemma reciprocalPrime_sum_eq_V :
    (∑ p : P.Prime g.val, (p.val : ℝ)⁻¹) = P.V g.val := by
  classical
  exact Finset.sum_attach (P.primes g.val) fun p => (p : ℝ)⁻¹

lemma reciprocalTilt_sum_eq_one (hV : 0 < P.V g.val) :
    (∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹) = 1 := by
  calc
    _ =
        ∑ p : P.Prime g.val, (P.V g.val)⁻¹ * (p.val : ℝ)⁻¹ := by
      ring
    _ = (P.V g.val)⁻¹ * ∑ p : P.Prime g.val, (p.val : ℝ)⁻¹ := by
      rw [← Finset.mul_sum]
  rw [reciprocalPrime_sum_eq_V, inv_mul_cancel₀ hV.ne']

end

section
variable (F : FixedData) (P : PrimeGroups)

section
variable (n : ℕ) (g : P.BigGroup) (p : P.Prime g.val)

theorem tiltedMu_factor :
    tiltedMu F P n g.val p =
      (P.V g.val * (p.val : ℝ))⁻¹ * (baselinePrime F n p.val)⁻¹ := by
  unfold tiltedMu
  ring

theorem tiltedMu_atom_bound (Pstar : ℝ)
    (hV : F.vMin ≤ P.V g.val) (hp : Pstar ≤ (p.val : ℝ))
    (hPstarPos : 0 < Pstar) (hbase : 1 / 2 ≤ baselinePrime F n p.val) :
    tiltedMu F P n g.val p ≤ 2 / (F.vMin * Pstar) := by
  have hVpos := lt_of_lt_of_le F.vMin_pos hV
  have hpPos : 0 < (p.val : ℝ) := by
    exact_mod_cast P.prime g.val p.val p.property |>.pos
  have hden := calc
      _ ≤ P.V g.val * (Pstar * (1 / 2)) := by
        calc
          F.vMin * Pstar * (1 / 2) = F.vMin * (Pstar * (1 / 2)) := by ring
          _ ≤ _ :=
            mul_le_mul_of_nonneg_right hV <| mul_nonneg hPstarPos.le <| by norm_num
      _ ≤ P.V g.val * ((p.val : ℝ) * baselinePrime F n p.val) := by
        gcongr
      _ = P.V g.val * (p.val : ℝ) * baselinePrime F n p.val := by ring
  exact le_of_eq_of_le (by
          simp [tiltedMu, mul_assoc]) <| le_of_le_of_eq (one_div_le_one_div_of_le (mul_pos (mul_pos F.vMin_pos hPstarPos) <| by norm_num) hden) <| by ring

end

variable (x : ℝ) (n : ℕ) (hP : P.Admissible F x)
  (hcut : (n + 1 : ℝ) ≤ Real.exp (L x ^ F.c) / 2) (g : P.BigGroup)
include hP hcut

theorem tiltedMu_group_mass_bounds :
    (∀ p : P.Prime g.val, 0 < tiltedMu F P n g.val p ∧
      tiltedMu F P n g.val p ≤ 2 / (F.vMin * Real.exp (L x ^ F.c))) ∧
    1 ≤ (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ∧
      (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ≤ 2 := by
  have hAdm := hP
  rcases hP with ⟨_, _, _, _, hV, hPrime⟩
  have hVmin := hV g.val |>.1
  have hVpos := lt_of_lt_of_le F.vMin_pos hVmin
  have hBase (p : P.Prime g.val) := baselinePrime_bounds_of_cutoff F P x n hAdm hcut g p
  have hPstar (p : P.Prime g.val) :
      Real.exp (L x ^ F.c) ≤ (p.val : ℝ) := by
    have h := hPrime g.val p.val p.property
    simp only [g.property, ite_true] at h
    exact h.1
  have hpos (p : P.Prime g.val) : 0 < tiltedMu F P n g.val p := by
    rw [tiltedMu_factor F P n g p]
    have hpPos : 0 < (p.val : ℝ) := by
      exact_mod_cast P.prime g.val p.val p.property |>.pos
    exact mul_pos (inv_pos.mpr <| mul_pos hVpos hpPos)
      <| inv_pos.mpr <| lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) (hBase p).1
  have hAtom (p : P.Prime g.val) := tiltedMu_atom_bound F P n g p
    (Real.exp <| L x ^ F.c) hVmin (hPstar p) (Real.exp_pos _) (hBase p).1
  have hfactor (p : P.Prime g.val) :
      tiltedMu F P n g.val p =
        (P.V g.val * (p.val : ℝ))⁻¹ * (baselinePrime F n p.val)⁻¹ :=
    tiltedMu_factor F P n g p
  have hInvLower (p : P.Prime g.val) :
      1 ≤ (baselinePrime F n p.val)⁻¹ := by
    simpa using one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num : 0 < (1 / 2 : ℝ)) (hBase p).1) (hBase p).2
  have hInvUpper (p : P.Prime g.val) :
      (baselinePrime F n p.val)⁻¹ ≤ 2 := by
    simpa using (one_div_le_one_div_of_le
      (by norm_num : 0 < (1 / 2 : ℝ)) (hBase p).1)
  have hmuBaseNonneg (p : P.Prime g.val) :
      0 ≤ (P.V g.val * (p.val : ℝ))⁻¹ := by positivity
  constructor
  · grind
  constructor
  · calc
      1 = ∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹ :=
        reciprocalTilt_sum_eq_one P g hVpos |>.symm
      _ ≤ _ :=
        Finset.sum_le_sum fun p _ => by
          rw [hfactor p]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (hInvLower p) <| hmuBaseNonneg p
  · calc
      _ ≤
          ∑ p : P.Prime g.val, 2 * (P.V g.val * (p.val : ℝ))⁻¹ :=
        Finset.sum_le_sum fun p _ => by
          rw [hfactor p]
          calc
            (P.V g.val * (p.val : ℝ))⁻¹ * (baselinePrime F n p.val)⁻¹ ≤
                (P.V g.val * (p.val : ℝ))⁻¹ * 2 :=
              mul_le_mul_of_nonneg_left (hInvUpper p) <| hmuBaseNonneg p
            _ = _ := by ring
      _ = 2 := by
        trans 2 * ∑ p : P.Prime g.val, (P.V g.val * (p.val : ℝ))⁻¹
        · rw [← Finset.mul_sum]
        · rw [reciprocalTilt_sum_eq_one P g hVpos]; ring

theorem tiltedMu_power_sum_bound (k : ℕ) (hk : 1 ≤ k) :
    (∑ p : P.Prime g.val, tiltedMu F P n g.val p ^ k) ≤
      2 * (2 / (F.vMin * Real.exp (L x ^ F.c))) ^ (k - 1) := by
  have hm := tiltedMu_group_mass_bounds F P x n hP hcut g
  let a := 2 / (F.vMin * Real.exp (L x ^ F.c))
  have haPos : 0 < a := by dsimp [a]; exact div_pos two_pos <| mul_pos F.vMin_pos <| Real.exp_pos _
  have ha := haPos.le
  calc
    _ ≤
        ∑ p : P.Prime g.val, a ^ (k - 1) * tiltedMu F P n g.val p := by
      apply Finset.sum_le_sum
      intro p hp
      have hp0 := hm.1 p |>.1.le
      have hpA : tiltedMu F P n g.val p ≤ a := by
        simpa [a] using hm.1 p |>.2
      exact le_of_eq_of_le (Eq.trans (congrArg (tiltedMu F P n g.val p ^ ·)
                <| Nat.sub_add_cancel hk).symm rfl)
        <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hpA _) hp0
    _ ≤ a ^ (k - 1) * 2 :=
      le_of_eq_of_le (by
      rw [← Finset.mul_sum]) <| mul_le_mul_of_nonneg_left hm.2.2 <| pow_nonneg ha _
    _ = _ := by
      ring

end

def birthAddressGroup {P : PrimeGroups} {M n B : ℕ} :
    Erdos821.S2Core.BirthAddress P M n B → P.BigGroup
  | .inl (g, _) => g
  | .inr (.inl (_, g, _)) => g
  | .inr (.inr (_, g, _)) => g

theorem addressValue_mem_group {F : FixedData} {P : PrimeGroups} {J m n B : ℕ}
    {A : Model F P J m} (H : Erdos821.S2Core.MemoryHistory A n)
    (a : Erdos821.S2Core.BirthAddress P (J + F.ell) n B)
    (hperf : H.addressPerformed B a) :
    H.addressValue B a ∈ P.primes (birthAddressGroup a).val := by
  cases a with
  | inl gh =>
      rcases gh with ⟨g, h⟩
      exact (H.before 0).2.1 g.val h |>.property
  | inr tail =>
      cases tail with
      | inl igh =>
          rcases igh with ⟨i, g, h⟩
          exact Erdos821.S2Core.permuteActive (H.edge i).2.1 (H.before i.succ) |>.2.1 g.val h |>.property
      | inr igh =>
          rcases igh with ⟨i, g, h⟩
          have hh : h.val < (H.ghost i |>.2.1 g).val := hperf
          simp [Erdos821.S2Core.MemoryHistory.addressValue, hh, birthAddressGroup]

theorem big_groups_eq_of_common_prime {P : PrimeGroups} (g h : P.BigGroup) (p : ℕ)
    (hg : p ∈ P.primes g.val) (hh : p ∈ P.primes h.val) : g = h := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint g.val h.val <| by
    intro he
    apply hne
    exact Subtype.ext he) hg hh

theorem tiltedMass_avoiding_finite_set_ge_half (F : FixedData) (P : PrimeGroups) (x : ℝ)
    (n : ℕ) (hP : P.Admissible F x)
    (hcut : (n + 1 : ℝ) ≤ Real.exp (L x ^ F.c) / 2)
    (g : P.BigGroup) (forbidden : Finset <| P.Prime g.val) (m : ℕ)
    (hcard : forbidden.card ≤ m)
    (hsmall : m * (2 / (F.vMin * Real.exp (L x ^ F.c))) ≤ 1 / 2) :
    (∑ p ∈ Finset.univ.filter fun p : P.Prime g.val => p ∉ forbidden,
      tiltedMu F P n g.val p) ≥ 1 / 2 := by
  classical
  have hm := tiltedMu_group_mass_bounds F P x n hP hcut g
  let a := 2 / (F.vMin * Real.exp (L x ^ F.c))
  have hden : 0 < F.vMin * Real.exp (L x ^ F.c) :=
    mul_pos F.vMin_pos <| Real.exp_pos _
  have ha := div_pos two_pos hden |>.le
  have htotal := hm.2.1
  have hbad : (∑ p ∈ forbidden, tiltedMu F P n g.val p) ≤ m * a := by
    calc
      _ ≤ ∑ p ∈ forbidden, a :=
        Finset.sum_le_sum fun p hp => hm.1 p |>.2
      _ = (forbidden.card : ℝ) * a := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ha
  have hbad' : (∑ p ∈ forbidden, tiltedMu F P n g.val p) ≤ 1 / 2 := by
    calc
      _ ≤ (m : ℝ) * a := hbad
      _ = m * (2 / (F.vMin * Real.exp (L x ^ F.c))) := rfl
      _ ≤ _ := hsmall
  have hsplit : (∑ p : P.Prime g.val, tiltedMu F P n g.val p) =
      (∑ p ∈ Finset.univ.filter fun p : P.Prime g.val => p ∈ forbidden,
        tiltedMu F P n g.val p) +
      ∑ p ∈ Finset.univ.filter fun p : P.Prime g.val => p ∉ forbidden,
        tiltedMu F P n g.val p := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ) (p := fun p : P.Prime g.val => p ∈ forbidden)]
  have hfilter : Finset.univ.filter (fun p : P.Prime g.val => p ∈ forbidden) = forbidden := by
    ext p
    simp
  grind

variable {a : ℕ} (B : Finset <| Fin a) (hB : B.Nonempty)

def birthBlockPivot : Fin a :=
  Classical.choose hB

theorem birthBlockPivot_mem :
    birthBlockPivot B hB ∈ B := Classical.choose_spec hB

end

section
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m n B : ℕ} {A : Model F P J m}

abbrev BirthAddressFin (P : PrimeGroups) (M n B : ℕ) :=
  Fin <| Fintype.card <| Erdos821.S2Core.BirthAddress P M n B

section
variable (pi : Finset <| Finset <| BirthAddressFin P (J + F.ell) n B) (hpi : BirthCollection pi)

section
variable (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi})

def blockPivotIndex :
    BirthAddressFin P (J + F.ell) n B :=
  birthBlockPivot C.val <| Finset.card_pos.mp <| by
    have hcard := hpi.1 C.val C.property
    omega

def blockPivotGroup :
    P.BigGroup :=
  birthAddressGroup <| Fintype.equivFin
    (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) |>.symm <| blockPivotIndex pi hpi C

end

def PivotAssignment :=
  (C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi}) →
    P.Prime (blockPivotGroup pi hpi C)

end

variable (H : Erdos821.S2Core.MemoryHistory A n)
  (pi : Finset <| Finset <| BirthAddressFin P (J + F.ell) n B) (hpi : BirthCollection pi)

def PivotCompatible (values : PivotAssignment pi hpi) : Prop :=
  ∀ C : {C : Finset (BirthAddressFin P (J + F.ell) n B) // C ∈ pi},
    ∀ j ∈ C.val,
      H.addressPerformed B (Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) |>.symm j) ∧
      H.addressValue B (Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) |>.symm j) = (values C).val

theorem birthEvent_iff_exists_pivotAssignment :
    birthEvent (H.performedFin B) (H.valueFin B) pi ↔
      ∃ values : PivotAssignment pi hpi, PivotCompatible H pi hpi values := by
  classical
  constructor
  · intro he
    let values : PivotAssignment pi hpi := fun C =>
      ⟨H.valueFin B <| blockPivotIndex pi hpi C, by
        have hpivotMem : blockPivotIndex pi hpi C ∈ C.val := birthBlockPivot_mem _ _
        have haddr : H.addressPerformed B <| Fintype.equivFin
            (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) |>.symm
              <| blockPivotIndex pi hpi C := by
          simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (he C.val C.property |>.1 hpivotMem)
        exact addressValue_mem_group H _ haddr⟩
    refine ⟨values, ?_⟩
    intro C j hj
    have haddr : H.addressPerformed B <| Fintype.equivFin
        (Erdos821.S2Core.BirthAddress P (J + F.ell) n B) |>.symm j := by
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using (he C.val C.property |>.1 hj)
    have hEq :=
      he C.val C.property |>.2 j hj (blockPivotIndex pi hpi C) <| birthBlockPivot_mem _ _
    refine ⟨haddr, ?_⟩
    exact hEq
  · rintro ⟨values, hv⟩
    intro C hC
    constructor
    · intro j hj
      simpa [Erdos821.S2Core.MemoryHistory.performedFin] using hv ⟨C, hC⟩ j hj |>.1
    · intro i hi j hj
      have hiEq : H.valueFin B i = (values ⟨C, hC⟩).val := by
        simpa [Erdos821.S2Core.MemoryHistory.valueFin] using hv ⟨C, hC⟩ i hi |>.2
      have hjEq : H.valueFin B j = (values ⟨C, hC⟩).val := by
        simpa [Erdos821.S2Core.MemoryHistory.valueFin] using hv ⟨C, hC⟩ j hj |>.2
      exact hiEq.trans hjEq.symm

end
open Erdos821.Blueprint.Graph
variable {F : FixedData} {P : PrimeGroups} {J m n B : ℕ} {A : Model F P J m}
local notation "PivotAddrFin" => BirthAddressFin P (J + F.ell) n B
local notation "PivotAddr" => Erdos821.S2Core.BirthAddress P (J + F.ell) n B

abbrev PivotBlocks (pi : Finset <| Finset PivotAddrFin) := {C : Finset PivotAddrFin // C ∈ pi}

def performedAddressSet (pi : Finset <| Finset PivotAddrFin) : Finset PivotAddrFin :=
  pi.biUnion id

def blockContaining (pi : Finset <| Finset PivotAddrFin)
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi) : PivotBlocks pi := by
  classical
  let h := Finset.mem_biUnion.mp hj
  exact ⟨Classical.choose h, Classical.choose_spec h |>.1⟩

theorem blockContaining_mem (pi : Finset <| Finset PivotAddrFin)
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi) :
    j ∈ (blockContaining pi j hj).val := by
  classical
  exact Classical.choose_spec (Finset.mem_biUnion.mp hj) |>.2

theorem blockContaining_eq (pi : Finset <| Finset PivotAddrFin) (hpi : BirthCollection pi)
    (j : PivotAddrFin) (hj : j ∈ performedAddressSet pi)
    (C : Finset PivotAddrFin) (hC : C ∈ pi) (hjC : j ∈ C) :
    blockContaining pi j hj = ⟨C, hC⟩ := by
  apply Subtype.ext
  by_contra hne
  exact (Finset.disjoint_left.mp (hpi.2 (blockContaining pi j hj).property hC hne) <| blockContaining_mem pi j hj) hjC

end Erdos821.S2High
