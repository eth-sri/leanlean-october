module

public import OAI.NumberTheory.DirichletL.Inversion.InitialArithmetic
public import OAI.NumberTheory.DirichletL.Descent.SecondCauchy

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialQuotientGeometry
open scoped Classical
open IdealMobiusDivisorSum CompletedGauss CanonicalQuadraticSieve SevenEighths.InverseMoment
open SevenEighths.InverseInitialArithmetic
variable {ι : Type*} [DecidableEq ι] (p : ι → Eis)

def sourceWeight {J : ℕ} (A : Source (ι:=ι) J → ℂ) (ψC ψd : ℝ → ℂ)
    (Z B θ : ℝ) (x : Source (ι:=ι) J) : ℂ :=
  A x * ψC (𝒩 (sourceIdeal p x.common)/Z^B) *
    ψd (𝒩 (sourceIdeal p x.divisor)/Z^θ)

def retained {J : ℕ} (S : Finset <| Source (ι:=ι) J)
    (A : Source (ι:=ι) J → ℂ) (ψC ψd : ℝ → ℂ) (Z B θ : ℝ) : Finset <| Source (ι:=ι) J :=
  S.filter fun x => sourceWeight p A ψC ψd Z B θ x ≠ 0

def quotientSet {J : ℕ} (S : Finset <| Source (ι:=ι) J) : EisIdeals :=
  S.image fun x => sourceIdeal p (x.common\x.divisor)

variable (hp : ∀ i, p i ≠ 0) [MaximalSpans p]

section
variable {J : ℕ}
include J

include hp in
omit [MaximalSpans p] in
theorem quotientSet_nonzero (S : Finset <| Source (ι:=ι) J) :
    ∀ t ∈ quotientSet p S, t ≠ 0 := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  exact sourceIdeal_ne_zero p hp _

include hp in

theorem quotientSet_eq_initial (S : Finset <| Source (ι:=ι) J)
    (u : Eisˣ) (hdiv : ∀ x ∈ S, x.divisor ⊆ x.common) :
    initialQuotientSet (S.image fun x => toTuple p <| sectorSource u x) = quotientSet p S := by
  rw [initialQuotientSet, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  exact source_quotient p hp x.common x.divisor <| hdiv x hx

include hp in
omit [MaximalSpans p] in
theorem quotient_norm_eq (x : Source (ι:=ι) J) (hdiv : x.divisor ⊆ x.common) :
    𝒩 (sourceIdeal p (x.common\x.divisor)) =
      𝒩 (sourceIdeal p x.common)/Ideal.absNorm (sourceIdeal p x.divisor) := by
  have he : sourceIdeal p x.divisor * sourceIdeal p (x.common\x.divisor) = sourceIdeal p x.common := by
    rw [←sourceIdeal_union p x.divisor (x.common\x.divisor) Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hdiv]
  have hn := congrArg (fun I => 𝒩 I) he
  simp only [map_mul,Nat.cast_mul] at hn
  apply eq_div_iff (by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr <| sourceIdeal_ne_zero p hp _) |>.mpr
  simpa only [mul_comm] using hn

omit [DecidableEq ι] [MaximalSpans p] in

theorem retained_norm_windows (S : Finset <| Source (ι:=ι) J)
    (A : Source (ι:=ι) J → ℂ) (ψC ψd : ℝ → ℂ)
    (aC bC ad bd Z B θ : ℝ) (hZ : 0 < Z)
    (hC : Function.support ψC ⊆ Set.Icc aC bC)
    (hd : Function.support ψd ⊆ Set.Icc ad bd)
    {x : Source (ι:=ι) J} (hx : x ∈ retained p S A ψC ψd Z B θ) :
    𝒩 (sourceIdeal p x.common) ≤ bC*Z^B ∧
      ad*Z^θ ≤ 𝒩 (sourceIdeal p x.divisor) := by
  have hn := Finset.mem_filter.mp hx |>.2
  exact ⟨div_le_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp (hC (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2).2,
    le_div_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp (hd (mul_ne_zero_iff.mp hn).2).1⟩

include hp in
omit [MaximalSpans p] in
theorem retained_quotient_bound (S : Finset <| Source (ι:=ι) J)
    (A : Source (ι:=ι) J → ℂ) (ψC ψd : ℝ → ℂ)
    (aC bC ad bd Z B θ η : ℝ) (hZ : 0 < Z)
    (hC : Function.support ψC ⊆ Set.Icc aC bC)
    (hd : Function.support ψd ⊆ Set.Icc ad bd)
    (hCup : bC ≤ Z^η) (hdlo : Z^(-η) ≤ ad)
    (hdiv : ∀ x ∈ S, x.divisor ⊆ x.common) :
    ∀ t ∈ quotientSet p <| retained p S A ψC ψd Z B θ,
      𝒩 t ≤ Z^(B-θ+2*η) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  have hw := retained_norm_windows p S A ψC ψd aC bC ad bd Z B θ hZ hC hd hx
  rw [quotient_norm_eq p hp x <| hdiv x (Finset.mem_filter.mp hx).1]
  have hc : 𝒩 (sourceIdeal p x.common) ≤ Z^(B+η) := by
    apply hw.1.trans (mul_le_mul_of_nonneg_right hCup (Real.rpow_pos_of_pos hZ _).le) |>.trans_eq
    rw [←Real.rpow_add hZ]
    congr 1
    ring
  have he : Z^(θ-η) ≤ 𝒩 (sourceIdeal p x.divisor) := by
    apply le_trans _ hw.2
    exact le_of_eq_of_le (by rw [←Real.rpow_add hZ]; congr 1; ring)
      <| mul_le_mul_of_nonneg_right hdlo (Real.rpow_pos_of_pos hZ _).le
  exact le_of_le_of_eq (div_le_div₀ (by positivity) hc (Real.rpow_pos_of_pos hZ _) he) <| by rw [←Real.rpow_sub hZ]; congr 1; ring

include hp in
omit [MaximalSpans p] in
theorem nonempty_radius (S : Finset <| Source (ι:=ι) J) (Z P η : ℝ)
    (hZ : 1 < Z) (hne : quotientSet p S |>.Nonempty)
    (hnorm : ∀ t ∈ quotientSet p S, 𝒩 t ≤ Z^(P+2*η)) :
    1 ≤ Z^(P+2*η) ∧ 0 ≤ P+2*η := by
  obtain ⟨t,ht⟩ := hne
  have hn : (1:ℝ) ≤ Ideal.absNorm t := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| quotientSet_nonzero p hp S t ht
  have hh := hn.trans <| hnorm t ht
  refine ⟨hh,?_⟩
  exact Real.rpow_le_rpow_left_iff hZ |>.mp <| by simpa using hh

end

def normalizedMass (J : ℕ) (T : EisIdeals) (H : ℝ) : ℝ :=
  H⁻¹ * ∑ t ∈ T, (idealDivisors t |>.card : ℝ)^J

theorem normalized_mass_bound (J : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : EisIdeals) (H : ℝ), 0 < H →
      (∀ t ∈ T, t ≠ 0) → (∀ t ∈ T, 𝒩 t ≤ H) →
      normalizedMass J T H ≤ C*H^ε := by
  obtain ⟨C,hC,hb⟩ := ideal_divisor_power_small J ε hε
  refine ⟨128*C,by positivity,?_⟩
  intro T H hH hz hn
  rcases T.eq_empty_or_nonempty with he|⟨t,ht⟩
  · subst T
    simp only [normalizedMass,Finset.sum_empty,mul_zero]
    positivity
  have hH1 : 1 ≤ H := by
    have ht1 : (1:ℝ) ≤ Ideal.absNorm t := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr <| Ideal.absNorm_eq_zero_iff.not.mpr <| hz t ht
    exact ht1.trans <| hn t ht
  have hw : ∀ t ∈ T, (idealDivisors t |>.card : ℝ)^J ≤ C*H^ε := fun t ht => hb t (hz t ht) |>.trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (hn t ht) hε.le) hC.le
  apply mul_le_mul_of_nonneg_left (by
    calc
      _ ≤ ∑ _t ∈ T, C*H^ε := Finset.sum_le_sum hw
      _ = (T.card:ℝ)*(C*H^ε) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (DescentFiberCost.finite_ideal_count_real T H hH1 hz hn) <| by positivity) (inv_nonneg.mpr hH.le) |>.trans_eq
  field_simp

section
variable {σ : Type*}

def assignedCenter (slots : Finset σ) (z : σ → ℝ) : ℝ := ∑ i ∈ slots, z i

theorem assigned_register [DecidableEq σ]
    (all assigned : Finset σ) (ha : assigned ⊆ all) (z : σ → ℝ)
    (hz : ∀ i ∈ all, 0 ≤ z i) :
    0 ≤ assignedCenter assigned z ∧ 0 ≤ assignedCenter (all\assigned) z ∧
      assignedCenter all z - assignedCenter assigned z = assignedCenter (all\assigned) z := by
  refine ⟨Finset.sum_nonneg fun i hi => hz i <| ha hi,
    Finset.sum_nonneg fun i hi => hz i (Finset.mem_sdiff.mp hi).1,?_⟩
  unfold assignedCenter
  have h := Finset.sum_sdiff ha (f := z)
  linarith

variable (slots : Finset σ) (q : σ → Eis)

def assignedElement : Eis := ∏ i ∈ slots, q i

variable (z a b : σ → ℝ) (W : σ → ℝ → ℂ)

theorem assigned_norm_bound (Z : ℝ) (hZ : 0 < Z)
    (hW : ∀ i ∈ slots, Function.support (W i) ⊆ Set.Icc (a i) (b i))
    (hret : ∀ i ∈ slots, W i (𝒩 ⟮q i⟯/Z^z i) ≠ 0) :
    𝒩 ⟮assignedElement slots q⟯ ≤
      (∏ i ∈ slots, b i)*Z^assignedCenter slots z := by
  have hp := Finset.prod_le_prod₀ (fun i _ => (Nat.cast_nonneg <| Ideal.absNorm ⟮q i⟯)) <| by
    intro i hi
    exact div_le_iff₀ (Real.rpow_pos_of_pos hZ _) |>.mp (hW i hi <| hret i hi).2
  simpa only [assignedElement,FiniteGaussPhase.span_finset_prod,map_prod,Nat.cast_prod,
    Finset.prod_mul_distrib,←Real.rpow_sum_of_pos hZ,assignedCenter] using hp

theorem assigned_norm_power (Z η : ℝ) (hZ : 0 < Z)
    (hW : ∀ i ∈ slots, Function.support (W i) ⊆ Set.Icc (a i) (b i))
    (hret : ∀ i ∈ slots, W i (𝒩 ⟮q i⟯/Z^z i) ≠ 0)
    (hthreshold : (∏ i ∈ slots, b i) ≤ Z^η) :
    𝒩 ⟮assignedElement slots q⟯ ≤
      Z^(assignedCenter slots z+η) := by
  apply assigned_norm_bound slots q z a b W Z hZ hW hret |>.trans
  exact le_of_le_of_eq (mul_le_mul_of_nonneg_right hthreshold <| by positivity) <| by rw [←Real.rpow_add hZ]; congr 1; ring

end

include hp in
omit [MaximalSpans p] in
theorem span_source_puncture {J : ℕ} (S : Finset <| Source (ι:=ι) J)
    (hpr : ∀ i, λ₀^2 ∣ p i-1) (j : Eis)
    {t : EisIdeal} (ht : t ∈ quotientSet p S) :
    ⟮j*primaryGenerator t⟯ = t*⟮j⟯ := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  rw [sourceIdeal_gen p hp hpr]
  simp only [sourceIdeal,Ideal.span_singleton_mul_span_singleton,mul_comm]

end OAI.SevenEighths.InverseInitialQuotientGeometry
