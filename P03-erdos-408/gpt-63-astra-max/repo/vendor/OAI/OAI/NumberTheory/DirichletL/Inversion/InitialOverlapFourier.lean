module

public import OAI.NumberTheory.DirichletL.Descent.ProfileIntegral

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseInitialOverlap
open scoped Classical
open CanonicalQuadraticSieve IdealMobiusDivisorSum UniqueFactorizationMonoid

abbrev O := ActualEisensteinCubic.O
def residual (P j : Ideal O) : Ideal O := idealQuotient j P
def column (P j n : Ideal O) : Ideal O := idealQuotient j n * residual P j
def reconstruct (P j c : Ideal O) : Ideal O := j * idealQuotient (residual P j) c

section
variable (S : Finset <| Ideal O) (P j : Ideal O)

def original : Finset <| Ideal O :=
  S.filter fun n => Squarefree n ∧ gcd n P = j

def columns : Finset <| Ideal O :=
  original S P j |>.image <| column P j

end

theorem mem_original {S : Finset <| Ideal O} {P j n : Ideal O} :
    n ∈ original S P j ↔ n ∈ S ∧ Squarefree n ∧ gcd n P = j := by
  simp only [original, Finset.mem_filter]

section
variable {P j : Ideal O}

theorem residual_mul (hj : j ∣ P) : j * residual P j = P :=
  idealQuotient_mul hj

theorem residual_squarefree (hP : Squarefree P) (hj : j ∣ P) :
    Squarefree <| residual P j :=
  hP.squarefree_of_dvd <| idealQuotient_dvd hj

end

theorem quotient_mul_cancel {D H : Ideal O} (hD : D ≠ 0) :
    idealQuotient D (D * H) = H :=
  mul_left_cancel₀ hD <| idealQuotient_mul <| dvd_mul_right D H

section
variable {P j n : Ideal O} (hP : Squarefree P) (hj : j ∣ P)
include hP hj

theorem column_properties (hn : Squarefree n) (hg : gcd n P = j) :
    Squarefree (column P j n) ∧ IsCoprime (column P j n) j ∧
      residual P j ∣ column P j n := by
  have hjn := hg ▸ GCDMonoid.gcd_dvd_left n P
  have hHP : IsCoprime (idealQuotient j n) P := by
    rw [← hg]
    exact squarefree_quotient_gcd_coprime n P hn
  have hHj := hHP.mono (dvd_refl _) hj
  have hHP0 := hHP.mono (dvd_refl _) <| idealQuotient_dvd hj
  refine ⟨squarefree_mul_iff.mpr ⟨hHP0.isRelPrime,
    hn.squarefree_of_dvd <| idealQuotient_dvd hjn, residual_squarefree hP hj⟩,
    hHj.mul_left (ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp
        <| show Squarefree (j * residual P j) by rw [residual_mul hj]; exact hP).1).symm, dvd_mul_left _ _⟩

theorem reconstruct_column
    (hg : gcd n P = j) : reconstruct P j (column P j n) = n := by
  have hjn := hg ▸ GCDMonoid.gcd_dvd_left n P
  have hP0 := residual_squarefree hP hj |>.ne_zero
  unfold reconstruct column
  rw [mul_comm <| idealQuotient j n, quotient_mul_cancel hP0, idealQuotient_mul hjn]

end

section
variable {P j c : Ideal O} (hP : Squarefree P) (hj : j ∣ P)
include hP hj

theorem reconstruct_properties
    (hc : Squarefree c) (hcj : IsCoprime c j) (hPc : residual P j ∣ c) :
    Squarefree (reconstruct P j c) ∧ gcd (reconstruct P j c) P = j := by
  let H := idealQuotient (residual P j) c
  have hHc := idealQuotient_dvd hPc
  have hHj := hcj.mono hHc <| dvd_refl _
  have hHP : IsCoprime H P := by
    rw [← residual_mul hj]
    exact hHj.mul_right (ideals_coprime_of_relprime _ _ (squarefree_mul_iff.mp
        <| show Squarefree (residual P j * H) by rw [idealQuotient_mul hPc]; exact hc).1).symm
  exact ⟨squarefree_mul_iff.mpr ⟨hHj.symm.isRelPrime,
    hP.squarefree_of_dvd hj, hc.squarefree_of_dvd hHc⟩,
    gcd_mul_of_coprime_divisor j H P hj hHP⟩

theorem column_reconstruct
    (hPc : residual P j ∣ c) : column P j (reconstruct P j c) = c := by
  have hj0 := ne_zero_of_dvd_ne_zero hP.ne_zero hj
  unfold column reconstruct
  rw [quotient_mul_cancel hj0, mul_comm, idealQuotient_mul hPc]

end

theorem mem_columns {S : Finset <| Ideal O} {P j c : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) :
    c ∈ columns S P j ↔ Squarefree c ∧ IsCoprime c j ∧
      residual P j ∣ c ∧ reconstruct P j c ∈ S := by
  constructor
  · intro hc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hnS, hn, hg⟩ := mem_original.mp hn
    obtain ⟨hcs, hcj, hPc⟩ := column_properties hP hj hn hg
    exact ⟨hcs, hcj, hPc, by rwa [reconstruct_column hP hj hg]⟩
  · rintro ⟨hc, hcj, hPc, hnS⟩
    obtain ⟨hn, hg⟩ := reconstruct_properties hP hj hc hcj hPc
    exact Finset.mem_image.mpr ⟨reconstruct P j c,
      mem_original.mpr ⟨hnS, hn, hg⟩, column_reconstruct hP hj hPc⟩

theorem column_injOn (S : Finset <| Ideal O) {P j : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) :
    Set.InjOn (column P j) <| original S P j := by
  intro n hn m hm he
  have hn' := reconstruct_column hP hj (mem_original.mp hn).2.2
  rw [← hn', ← reconstruct_column hP hj (mem_original.mp hm).2.2, he]

section
variable {P j c : Ideal O}

section
variable (hPc : residual P j ∣ c)
include hPc

theorem reconstruct_mul_residual :
    reconstruct P j c * residual P j = j * c := by
  unfold reconstruct
  rw [mul_assoc, mul_comm <| idealQuotient _ _, idealQuotient_mul hPc]

theorem norm_reconstruct :
    Ideal.absNorm (reconstruct P j c) * Ideal.absNorm (residual P j) =
      Ideal.absNorm j * Ideal.absNorm c := by
  simpa using congrArg Ideal.absNorm <| reconstruct_mul_residual hPc

end

theorem cutoff_argument (hP : Squarefree P) (hj : j ∣ P)
    (hPc : residual P j ∣ c) (X : ℝ) :
    𝒩 (reconstruct P j c) / X =
      𝒩 j * Ideal.absNorm c /
        (𝒩 (residual P j) * X) := by
  have hn : 𝒩 (reconstruct P j c) =
      𝒩 j * Ideal.absNorm c / Ideal.absNorm (residual P j) := by
    apply eq_div_iff (by
      exact_mod_cast fun h => residual_squarefree hP hj |>.ne_zero
        <| Ideal.absNorm_eq_zero_iff.mp h) |>.mpr
    exact_mod_cast norm_reconstruct hPc
  rw [hn, div_div]

end

theorem sum_reconstruct (S : Finset <| Ideal O) {P j : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (F : Ideal O → ℂ) :
    (∑ n ∈ original S P j, F n) =
      ∑ c ∈ columns S P j, F (reconstruct P j c) := by
  rw [columns, Finset.sum_image <| column_injOn S hP hj]
  apply Finset.sum_congr rfl
  intro n hn
  rw [reconstruct_column hP hj (mem_original.mp hn).2.2]

theorem coefficient_identity (ψ : Ideal O →* ℂ) {P j n : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (hn : Squarefree n) (hg : gcd n P = j) :
    (moebius n : ℂ) * ψ n * ψ P =
      (moebius j : ℂ) * (moebius <| residual P j : ℂ) * ψ j ^ 2 *
        ((moebius <| column P j n : ℂ) * ψ (column P j n)) := by
  have hjn := hg ▸ GCDMonoid.gcd_dvd_left n P
  have hH : IsCoprime (idealQuotient j n) P := by
    rw [← hg]
    exact squarefree_quotient_gcd_coprime n P hn
  have h := InverseMoment.moebius_character_overlap ψ
    (hH.mono (dvd_refl _) hj).symm.isRelPrime
    (hH.mono (dvd_refl _) <| idealQuotient_dvd hj).isRelPrime
    <| residual_squarefree hP hj
  rw [idealQuotient_mul hjn, idealQuotient_mul hj] at h
  rw [h]
  unfold column residual
  ring

section
variable (S : Finset <| Ideal O)

theorem polynomial_fixed_overlap {P j : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (ψ : Ideal O →* ℂ)
    (a : Ideal O → ℂ) (W : ℝ → ℂ) (X : ℝ) :
    (∑ n ∈ original S P j,
      (moebius n : ℂ) * ψ n * ψ P * a n * W (𝒩 n / X)) =
    (moebius j : ℂ) * (moebius <| residual P j : ℂ) * ψ j ^ 2 *
      ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
        W (𝒩 j * Ideal.absNorm c /
          (𝒩 (residual P j) * X)) := by
  rw [sum_reconstruct S hP hj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  obtain ⟨hcs, hcj, hPc, _⟩ := mem_columns hP hj |>.mp hc
  obtain ⟨hn, hg⟩ := reconstruct_properties hP hj hcs hcj hPc
  rw [coefficient_identity ψ hP hj hn hg, column_reconstruct hP hj hPc,
    cutoff_argument hP hj hPc]
  ring

theorem sum_original_partition {P : Ideal O}
    (hP : Squarefree P) (F : Ideal O → ℂ) :
    (∑ n ∈ S.filter Squarefree, F n) =
      ∑ j ∈ idealDivisors P, ∑ n ∈ original S P j, F n := by
  have hmap : ∀ n ∈ S.filter Squarefree, gcd n P ∈ idealDivisors P := fun n _ => mem_idealDivisors hP.ne_zero |>.mpr <| GCDMonoid.gcd_dvd_right _ _
  simpa only [original, Finset.filter_filter] using Finset.sum_fiberwise_of_maps_to hmap F |>.symm

end

section
variable {P j c : Ideal O} (hP : Squarefree P) (hj : j ∣ P) (hPc : residual P j ∣ c) {Z : ℝ}
  (hZ : 0 < Z) (r z G : ℝ)
include hZ

include hP hj hPc in
theorem scaled_cutoff_argument :
    𝒩 (reconstruct P j c) / Z ^ r =
      𝒩 j / Z ^ G *
        (𝒩 c / Z ^ (r + z - 2 * G)) /
        (𝒩 (residual P j) / Z ^ (z - G)) := by
  have hnorm : 𝒩 (residual P j) ≠ 0 := by
    exact_mod_cast fun h => residual_squarefree hP hj |>.ne_zero
      <| Ideal.absNorm_eq_zero_iff.mp h
  have hscale : Z ^ G * Z ^ (r + z - 2 * G) = Z ^ r * Z ^ (z - G) := by
    rw [← Real.rpow_add hZ, ← Real.rpow_add hZ]
    congr 1
    ring
  rw [cutoff_argument hP hj hPc, div_mul_div_comm, div_div_eq_mul_div]
  field_simp [hnorm, Real.rpow_pos_of_pos hZ r |>.ne',
    Real.rpow_pos_of_pos hZ G |>.ne',
    Real.rpow_pos_of_pos hZ (r + z - 2 * G) |>.ne',
    Real.rpow_pos_of_pos hZ (z - G) |>.ne']
  grind

theorem normalization_split :
    Z ^ (-(r + z) / 2) = Z ^ (-G) * Z ^ (-(r + z - 2 * G) / 2) := by
  rw [← Real.rpow_add hZ]
  congr 1
  ring

end

variable (S : Finset <| Ideal O)

theorem normalized_polynomial_fixed_overlap {P j : Ideal O}
    (hP : Squarefree P) (hj : j ∣ P) (ψ : Ideal O →* ℂ)
    (a : Ideal O → ℂ) (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z G : ℝ) :
    (Z ^ (-(r + z) / 2) : ℝ) *
      (∑ n ∈ original S P j,
        (moebius n : ℂ) * ψ n * ψ P * a n * W (𝒩 n / Z ^ r)) =
    (moebius j : ℂ) * (moebius <| residual P j : ℂ) *
      (Z ^ (-G) : ℝ) * ψ j ^ 2 * (Z ^ (-(r + z - 2 * G) / 2) : ℝ) *
      ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
        W (𝒩 j / Z ^ G *
          (𝒩 c / Z ^ (r + z - 2 * G)) /
          (𝒩 (residual P j) / Z ^ (z - G))) := by
  rw [polynomial_fixed_overlap S hP hj ψ a W, normalization_split hZ r z G,
    Complex.ofReal_mul]
  have hs : (∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
        W (𝒩 j * Ideal.absNorm c /
          (𝒩 (residual P j) * Z ^ r))) =
      ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
        W (𝒩 j / Z ^ G *
          (𝒩 c / Z ^ (r + z - 2 * G)) /
          (𝒩 (residual P j) / Z ^ (z - G))) := by
    apply Finset.sum_congr rfl
    intro c hc
    have hPc := mem_columns hP hj |>.mp hc |>.2.2.1
    rw [← cutoff_argument hP hj hPc, scaled_cutoff_argument hP hj hPc hZ]
  rw [hs]
  ring

theorem normalized_polynomial_all_overlaps {P : Ideal O}
    (hP : Squarefree P) (ψ : Ideal O →* ℂ) (a : Ideal O → ℂ)
    (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z : ℝ) (G : Ideal O → ℝ) :
    (Z ^ (-(r + z) / 2) : ℝ) *
      (∑ n ∈ S.filter Squarefree,
        (moebius n : ℂ) * ψ n * ψ P * a n * W (𝒩 n / Z ^ r)) =
    ∑ j ∈ idealDivisors P,
      (moebius j : ℂ) * (moebius <| residual P j : ℂ) *
        (Z ^ (-G j) : ℝ) * ψ j ^ 2 * (Z ^ (-(r + z - 2 * G j) / 2) : ℝ) *
        ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
          W (𝒩 j / Z ^ G j *
            (𝒩 c / Z ^ (r + z - 2 * G j)) /
            (𝒩 (residual P j) / Z ^ (z - G j))) := by
  rw [sum_original_partition S hP, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact normalized_polynomial_fixed_overlap S hP
    (mem_idealDivisors hP.ne_zero |>.mp hj) ψ a W hZ r z <| G j

theorem sum_moebius_filter (F : Ideal O → ℂ) :
    (∑ n ∈ S, (moebius n : ℂ) * F n) =
      ∑ n ∈ S.filter Squarefree, (moebius n : ℂ) * F n := by
  symm
  apply Finset.sum_subset <| Finset.filter_subset _ _
  intro n hn hnf
  simp_all

theorem original_normalized_polynomial {P : Ideal O}
    (hP : Squarefree P) (ψ : Ideal O →* ℂ) (a : Ideal O → ℂ)
    (W : ℝ → ℂ) {Z : ℝ} (hZ : 0 < Z) (r z : ℝ) (G : Ideal O → ℝ) :
    (Z ^ (-(r + z) / 2) : ℝ) *
      (∑ n ∈ S,
        (moebius n : ℂ) * ψ n * ψ P * a n * W (𝒩 n / Z ^ r)) =
    ∑ j ∈ idealDivisors P,
      (moebius j : ℂ) * (moebius <| residual P j : ℂ) *
        (Z ^ (-G j) : ℝ) * ψ j ^ 2 * (Z ^ (-(r + z - 2 * G j) / 2) : ℝ) *
        ∑ c ∈ columns S P j, (moebius c : ℂ) * ψ c * a (reconstruct P j c) *
          W (𝒩 j / Z ^ G j *
            (𝒩 c / Z ^ (r + z - 2 * G j)) /
            (𝒩 (residual P j) / Z ^ (z - G j))) := by
  have hf := sum_moebius_filter S fun n =>
    ψ n * ψ P * a n * W (𝒩 n / Z ^ r)
  simp only [← mul_assoc] at hf
  rw [hf]
  apply normalized_polynomial_all_overlaps <;> assumption

end OAI.SevenEighths.InverseInitialOverlap

namespace OAI.SevenEighths.InverseInitialOverlapFourier
open scoped Classical SchwartzMap FourierTransform ContDiff
open MeasureTheory FourierBridge InverseMoment
variable {σ ι : Type*} [DecidableEq σ] [DecidableEq ι]

section
variable (g : 𝒮ℂ) (xj t : ℝ)

def density : ℂ := 𝓕 g t*logPhase t xj

theorem density_norm : ‖density g xj t‖=‖𝓕 g t‖ := by
  simp only [density,norm_mul,logPhase_norm,mul_one]

end

lemma phase_neg (t x : ℝ) : logPhase (-t) x=logPhase t (-x) := by
  unfold logPhase
  congr 1
  push_cast
  ring

lemma phase_sub (t xj xc y : ℝ) :
    logPhase t xj*logPhase t xc*logPhase (-t) y=logPhase t (xj+xc-y) := by
  rw [phase_neg,←logPhase_add,←logPhase_add]
  rfl

lemma fourier_phase_integrable (g : 𝒮ℂ) (x : ℝ) (a : ℂ) :
    Integrable fun t:ℝ=>𝓕 g t*logPhase t x*a := by
  exact 𝓕 g |>.integrable.mul_bdd (c:=1)
    (logPhase_continuous_left x).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t=>le_of_eq <| logPhase_norm t x) |>.mul_const a

theorem tuple_mark_phase (I : Finset σ) (L : σ→Finset ι) (a : σ→ι→ℂ)
    (y : σ→ι→ℝ) (A : Finset ι) (t : ℝ) :
    primeMark I L (fun i p=>a i p*logPhase (-t) (y i p)) A =
      ∑p∈I.pi L,(∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0)*
        logPhase (-t) (∑i∈I.attach,y i.val (p i.val i.property)) := by
  rw [primeMark_eq_tuple_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [logPhase_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  simp

section
variable (g : 𝒮ℂ) (I : Finset σ) (L : σ→Finset ι) (a : σ→ι→ℂ) (y : σ→ι→ℝ) (A : Finset ι)
  (xj xc : ℝ)

theorem overlap_tuple_separation :
    (∑p∈I.pi L,(∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0)*
      g (xj+xc-∑i∈I.attach,y i.val (p i.val i.property))) =
      ∫t:ℝ,density g xj t*logPhase t xc*
        primeMark I L (fun i p=>a i p*logPhase (-t) (y i p)) A := by
  simp_rw [tuple_mark_phase]
  simp only [Finset.mul_sum,density]
  have he (p : ∀i∈I,ι) (t:ℝ) :
      𝓕 g t*logPhase t xj*logPhase t xc*
        ((∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0)*
          logPhase (-t) (∑i∈I.attach,y i.val (p i.val i.property))) =
      𝓕 g t*logPhase t (xj+xc-∑i∈I.attach,y i.val (p i.val i.property))*
        (∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0) := by
    rw [←phase_sub]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ fun p hp=>fourier_phase_integrable g _ _]
  apply Finset.sum_congr rfl
  intro p hp
  rw [integral_mul_const]
  have hinv := schwartz_logPhase_inversion g
    <| xj+xc-∑i∈I.attach,y i.val (p i.val i.property)
  rw [mul_comm <| ∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0]
  congr 1
  rw [hinv]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem overlap_mode_integrable :
    Integrable fun t:ℝ=>density g xj t*logPhase t xc*
      primeMark I L (fun i p=>a i p*logPhase (-t) (y i p)) A := by
  simp_rw [tuple_mark_phase]
  simp only [Finset.mul_sum,density]
  apply integrable_finsetSum
  intro p hp
  convert fourier_phase_integrable g
    (xj+xc-∑i∈I.attach,y i.val (p i.val i.property))
    <| ∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0 using 1
  funext t
  rw [←phase_sub]
  ring

end

theorem actual_overlap_separation
    (W : ℝ→ℂ) (a₀ b₀ : ℝ) (ha₀ : 0<a₀)
    (hs : Function.support W⊆Set.Icc a₀ b₀) (hW : ContDiff ℝ ∞ W)
    (I : Finset σ) (L : σ→Finset ι) (a : σ→ι→ℂ) (y : σ→ι→ℝ)
    (hy : ∀i∈I,∀p∈L i,0<y i p) (A : Finset ι)
    (yj yc : ℝ) (hj : 0<yj) (hc : 0<yc) :
    (∑p∈I.pi L,(∏i∈I.attach,if p i.val i.property∈A then a i.val <| p i.val i.property else 0)*
      W (yj*yc/(∏i∈I.attach,y i.val (p i.val i.property)))) =
      ∫t:ℝ,density (CubicReflectionKernel.logSchwartz W a₀ b₀ ha₀ hs hW) (Real.log yj) t*
        logPhase t (Real.log yc)*
        primeMark I L (fun i p=>a i p*logPhase (-t) (Real.log <| y i p)) A := by
  rw [←overlap_tuple_separation]
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  simp only [CubicReflectionKernel.logSchwartz_apply,Real.exp_sub,Real.exp_add,
    Real.exp_log hj,Real.exp_log hc,Real.exp_sum]
  congr 2
  apply Finset.prod_congr rfl
  intro i hi
  exact Real.exp_log (hy i.val i.property (p i.val i.property)
    <| Finset.mem_pi.mp hp i.val i.property) |>.symm

end OAI.SevenEighths.InverseInitialOverlapFourier
