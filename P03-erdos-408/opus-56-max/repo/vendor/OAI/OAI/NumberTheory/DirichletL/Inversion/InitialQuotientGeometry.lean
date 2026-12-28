module

public import OAI.NumberTheory.DirichletL.Inversion.InitialArithmetic
public import OAI.NumberTheory.DirichletL.Descent.TripleMass
public import OAI.NumberTheory.DirichletL.Descent.Basic

@[expose] public noncomputable section

namespace OAI

open IdealMobiusDivisorSum SevenEighths.InverseMoment SevenEighths.InverseInitialArithmetic

open scoped Classical

namespace SevenEighths.InverseInitialQuotientGeometry

variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)

section
variable {J : ℕ}

def sourceWeight (A : Source (ι:=ι) J → ℂ) (ψC ψd : ℝ → ℂ)
    (Z B θ : ℝ) (x : Source (ι:=ι) J)  :=
  A x * ψC (Ideal.absNorm (sourceIdeal p x.common) /Z^B) *
    ψd (Ideal.absNorm (sourceIdeal p x.divisor) /Z^θ)

section
variable (S : Finset (Source (ι:=ι) J))

def retained
    (A : Source (ι:=ι) J → ℂ) (ψC ψd) (Z B θ)  :=
  S.filter (fun x => sourceWeight p A ψC ψd Z B θ x ≠ 0)

def quotientSet  :=
  S.image (fun x => sourceIdeal p (x.common\x.divisor))

end

end

variable (hp : ∀ i, p i ≠ 0) [∀ i, (Ideal.span {p i}).IsMaximal]

section
variable {J : ℕ} (S : Finset (Source (ι:=ι) J))

include hp in
omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem quotientSet_nonzero :
    ∀ t ∈ quotientSet p S, t ≠ 0 := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact sourceIdeal_ne_zero p hp _

include hp in
omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem retained_quotient_bound
    (A : Source (ι:=ι) J → ℂ) (ψC ψd)
    (aC bC ad bd Z B θ η) (hZ : 0 < Z)
    (hC : Function.support ψC ⊆ Set.Icc aC bC)
    (hd : Function.support ψd ⊆ Set.Icc ad bd)
    (hCup : bC ≤ Z^η) (hdlo : Z^(-η) ≤ ad)
    (hdiv : ∀ x ∈ S, x.divisor ⊆ x.common) :
    ∀ t ∈ quotientSet p (retained p S A ψC ψd Z B θ),
      Ideal.absNorm t ≤ Z^(B-θ+2*η) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  have hw := show (Ideal.absNorm (sourceIdeal p x.common) : ℝ) ≤ bC*Z^B ∧ ad*Z^θ ≤ (Ideal.absNorm (sourceIdeal p x.divisor) : ℝ) by
      have hn := (Finset.mem_filter.mp hx).2
      exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hZ _)).mp (hC ((mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2)).2,
        (le_div_iff₀ (Real.rpow_pos_of_pos hZ _)).mp (hd ((mul_ne_zero_iff.mp hn).2)).1⟩
  rw [show (Ideal.absNorm (sourceIdeal p (x.common\x.divisor)) : ℝ) = (Ideal.absNorm (sourceIdeal p x.common) : ℝ)/Ideal.absNorm (sourceIdeal p x.divisor) by
      have he : sourceIdeal p x.divisor * sourceIdeal p (x.common\x.divisor) = sourceIdeal p x.common := by
        rw [←sourceIdeal_union p x.divisor (x.common\x.divisor) Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (hdiv x (Finset.mem_filter.mp hx).1)]
      have hn := congrArg (fun I => (Ideal.absNorm I : ℝ)) he
      simp only [map_mul,Nat.cast_mul] at hn
      have hd : (Ideal.absNorm (sourceIdeal p x.divisor) : ℝ) ≠ 0 := by
        exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr (sourceIdeal_ne_zero p hp _)
      grind]
  calc
    _ ≤ _ := div_le_div₀ (by positivity) (show Ideal.absNorm (sourceIdeal p x.common) ≤ Z^(B+η) by
        apply (hw.1.trans (mul_le_mul_of_nonneg_right hCup (Real.rpow_pos_of_pos hZ _).le)).trans_eq
        rw [←Real.rpow_add hZ]
        congr 1
        ring) (Real.rpow_pos_of_pos hZ _) (show Z^(θ-η) ≤ Ideal.absNorm (sourceIdeal p x.divisor) by
        apply le_trans _ hw.2
        calc
          _ = _ := by rw [←Real.rpow_add hZ]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hdlo (Real.rpow_pos_of_pos hZ _).le)
    _ = _ := by rw [←Real.rpow_sub hZ]; ring

include hp in
omit [∀ i, (Ideal.span {p i}).IsMaximal] in
theorem nonempty_radius (Z P η : ℝ)
    (hZ : 1 < Z) (hne : (quotientSet p S).Nonempty)
    (hnorm : ∀ t ∈ quotientSet p S, (Ideal.absNorm t : ℝ) ≤ Z^(P+2*η)) :
    1 ≤ Z^(P+2*η) ∧ 0 ≤ P+2*η := by
  obtain ⟨t,ht⟩ := hne
  have ht0 := quotientSet_nonzero p hp S t ht
  have hh := (show (1:ℝ) ≤ Ideal.absNorm t by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr ht0)).trans (hnorm t ht)
  refine ⟨hh,?_⟩
  exact (Real.rpow_le_rpow_left_iff hZ).mp (by simpa  using hh)

end

section
variable (J : ℕ)

def normalizedMass (T : Finset (Ideal Eis)) (H)  :=
  H⁻¹ * ∑ t ∈ T, ((idealDivisors t).card : ℝ)^J

theorem normalized_mass_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C, 0 < C ∧ ∀ T H, 0 < H →
      (∀ t ∈ T, t ≠ 0) → (∀ t ∈ T, (Ideal.absNorm t : ℝ) ≤ H) →
      normalizedMass J T H ≤ C*H^ε := by
  obtain ⟨C,hC,hb⟩ := ideal_divisor_power_small J ε hε
  refine ⟨128*C,by positivity,?_⟩
  intro T H hH hz hn
  rcases T.eq_empty_or_nonempty with he|⟨t,ht⟩
  · subst T
    simp only [normalizedMass,Finset.sum_empty,mul_zero]
    positivity
  apply (mul_le_mul_of_nonneg_left (by
      calc
        _ ≤ _ := Finset.sum_le_sum (by
            intro t ht
            exact (hb t (hz t ht)).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (hn t ht) hε.le) hC.le))
        _ = T.card*(C*H^ε) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (DescentFiberCost.finite_ideal_count_real T H (by
              have ht1 : (1:ℝ) ≤ Ideal.absNorm t := by
                exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (hz t ht))
              grind) hz hn) (by positivity)) (inv_nonneg.mpr hH.le)).trans_eq
  field_simp

end

variable {σ : Type*} (slots : Finset σ)

def assignedCenter (z : σ → ℝ)  := ∑ i ∈ slots, z i

def assignedElement (q : σ → Eis)  := ∏ i ∈ slots, q i
