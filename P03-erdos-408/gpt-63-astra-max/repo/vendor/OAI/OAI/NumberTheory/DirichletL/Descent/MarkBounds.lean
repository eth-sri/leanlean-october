module

public import OAI.NumberTheory.DirichletL.Descent.IdealMasks
public import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
public import OAI.NumberTheory.DirichletL.CubicSieve.Ideal

@[expose] public noncomputable section

namespace OAI.SevenEighths.InverseMoment

section

theorem fiber_energy_bound {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (p : ι → κ) (w : ι → ℝ)
    (D E : κ → ℝ) (hp : ∀ i ∈ s, p i ∈ t)
    (hE : ∀ j ∈ t, 0 ≤ E j)
    (hD : ∀ j ∈ t, ∑ i ∈ s with p i = j, w i ≤ D j) :
    ∑ i ∈ s, w i * E (p i) ≤ ∑ j ∈ t, D j * E j := by
  calc
    _ = ∑ j ∈ t, (∑ i ∈ s with p i = j, w i) * E j :=
      Eq.trans (Finset.sum_fiberwise_of_maps_to hp _).symm <| by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_filter.mp hi |>.2]
    _ ≤ _ :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hD j hj) <| hE j hj

theorem finite_expansion_energy {κ ι : Type*} [DecidableEq ι]
    (rows : Finset κ) (terms : Finset ι) (active : κ → Finset ι)
    (w F : κ → ι → ℂ) (C : ℝ)
    (hsub : ∀ k ∈ rows, active k ⊆ terms)
    (hw : ∀ k ∈ rows, ∀ i ∈ active k, ‖w k i‖ ≤ 1)
    (hcard : ∀ k ∈ rows, (active k |>.card : ℝ) ≤ C) :
    (∑ k ∈ rows, ‖∑ i ∈ active k, w k i * F k i‖ ^ 2) ≤
      C * ∑ i ∈ terms, ∑ k ∈ rows, if i ∈ active k then ‖F k i‖ ^ 2 else 0 := by
  have hlocal (k : κ) (hk : k ∈ rows) :
      ‖∑ i ∈ active k, w k i * F k i‖ ^ 2 ≤
        C * ∑ i ∈ active k, ‖F k i‖ ^ 2 := by
    have hb : ‖∑ i ∈ active k, w k i * F k i‖ ^ 2 ≤
        (active k |>.card : ℝ) * ∑ i ∈ active k, ‖w k i * F k i‖ ^ 2 := le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) <| by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (active k) (fun _ => (1 : ℝ))
              fun i => ‖w k i * F k i‖
    exact hb.trans <| mul_le_mul (hcard k hk) (by
      apply Finset.sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ <| norm_nonneg _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) <| hw k hk i hi)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      <| le_trans (Nat.cast_nonneg _) <| hcard k hk
  calc
    _ ≤ C * ∑ k ∈ rows, ∑ i ∈ active k, ‖F k i‖ ^ 2 :=
      le_of_le_of_eq (Finset.sum_le_sum hlocal) <| by rw [Finset.mul_sum]
    _ = C * ∑ k ∈ rows, ∑ i ∈ terms, if i ∈ active k then ‖F k i‖ ^ 2 else 0 := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp_all
  rw [Finset.sum_comm]

theorem bounded_finset_coefficient_sum_sq {C : Type*} (s : Finset C)
    (b f : C → ℂ) (hb : ∀ c ∈ s, ‖b c‖ ≤ 1) :
    ‖∑ c ∈ s, b c * f c‖ ^ 2 ≤ (s.card : ℝ) * ∑ c ∈ s, ‖f c‖ ^ 2 := by
  classical
  simpa using (finite_expansion_energy ({()} : Finset Unit) s
    (fun _ => s) (fun _ => b) (fun _ => f) (s.card : ℝ)
    (by simp) (by simpa using hb) <| by simp)

theorem bounded_coefficient_sum_sq {C : Type*} [Fintype C]
    (b f : C → ℂ) (hb : ∀ c, ‖b c‖ ≤ 1) :
    ‖∑ c, b c * f c‖ ^ 2 ≤ (Fintype.card C : ℝ) * ∑ c, ‖f c‖ ^ 2 := by
  classical
  exact bounded_finset_coefficient_sum_sq Finset.univ b f <| by simpa using hb

theorem positive_triple_enlarge {M H C : Type*}
    [DecidableEq M] [DecidableEq H] [DecidableEq C]
    (pairs : Finset (M × H)) (cset : M → Finset C)
    (hs : Finset H) (mc : Finset (M × C)) (E : H → M → C → ℝ)
    (hh : ∀ p ∈ pairs, p.2 ∈ hs)
    (hm : ∀ p ∈ pairs, ∀ c ∈ cset p.1, (p.1, c) ∈ mc)
    (hE : ∀ h m c, 0 ≤ E h m c) :
    (∑ p ∈ pairs, ∑ c ∈ cset p.1, E p.2 p.1 c) ≤
      ∑ h ∈ hs, ∑ u ∈ mc, E h u.1 u.2 := by
  let f : (Σ _p : M × H, C) → H × M × C := fun p => (p.1.2, (p.1.1, p.2))
  have hf : Function.Injective f := by
    have hi : Function.LeftInverse
        (fun u : H × M × C => (⟨(u.2.1, u.1), u.2.2⟩ : Σ _p : M × H, C)) f := by
      rintro ⟨⟨m, h⟩, c⟩
      rfl
    exact hi.injective
  have hmapped : ((pairs.sigma (cset ·.1)).image f) ⊆ hs ×ˢ mc := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have hp' := Finset.mem_sigma.mp hp
    exact Finset.mem_product.mpr ⟨hh p.1 hp'.1, hm p.1 hp'.1 p.2 hp'.2⟩
  have hb := Finset.sum_le_sum_of_injOn f hf.injOn hmapped
    (f := fun p : Σ _p : M × H, C => E p.1.2 p.1.1 p.2)
    (g := fun u : H × M × C => E u.1 u.2.1 u.2.2)
    (by intros; exact le_rfl) <| by grind
  simpa only [Finset.sum_sigma, Finset.sum_product] using hb

theorem column_fiber_sieve {K X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (rows : Finset K) (source : Finset X) (target : Finset Y)
    (φ : X → Y) (q : K → Y → ℂ) (a : X → ℂ) (Q D : ℝ) (hQ : 0 ≤ Q)
    (hφ : ∀ x ∈ source, φ x ∈ target)
    (hfiber : ∀ y ∈ target, ((source.filter (φ · = y)).card : ℝ) ≤ D)
    (hsieve : ∀ f : Y → ℂ,
      (∑ k ∈ rows, ‖∑ y ∈ target, q k y * f y‖ ^ 2) ≤
        Q * ∑ y ∈ target, ‖f y‖ ^ 2) :
    (∑ k ∈ rows, ‖∑ x ∈ source, q k (φ x) * a x‖ ^ 2) ≤
      Q * D * ∑ x ∈ source, ‖a x‖ ^ 2 := by
  let f := fun y => ∑ x ∈ source with φ x = y, a x
  have he (k : K) : (∑ x ∈ source, q k (φ x) * a x) =
      ∑ y ∈ target, q k y * f y := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ]
    apply Finset.sum_congr rfl
    intro y hy
    dsimp only [f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_filter.mp hx |>.2]
  have hf := finite_expansion_energy target source
    (fun y => source.filter (φ · = y)) (fun _ _ => 1) (fun _ => a) D
    (fun _ _ => Finset.filter_subset _ _) (by simp) hfiber
  have hf' : (∑ y ∈ target, ‖f y‖ ^ 2) ≤ D * ∑ x ∈ source, ‖a x‖ ^ 2 := by
    have hrhs : (∑ x ∈ source, ∑ y ∈ target,
        if x ∈ source.filter (φ · = y) then ‖a x‖ ^ 2 else 0) =
        ∑ x ∈ source, ‖a x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx, hφ x hx]
    rw [hrhs] at hf
    simpa only [one_mul, f] using hf
  simp_rw [he]
  exact hsieve f |>.trans <| by
    nlinarith

end
open scoped Classical

structure HybridColumnData where
  common : EisIdeal
  residualN : EisIdeal
  residualB : EisIdeal
  square : EisIdeal
  n_squarefree : Squarefree <| common * residualN
  g_squarefree : Squarefree <| common * residualB
  residual_coprime : IsCoprime residualN residualB
  square_ne_zero : square ≠ 0

section
variable (d : HybridColumnData)

def HybridColumnData.reconstruct : EisIdeal × EisIdeal :=
  (d.common * d.residualN, d.common * d.residualB * d.square ^ 2)

theorem HybridColumnData.common_ne_zero : d.common ≠ 0 :=
  ne_zero_of_dvd_ne_zero d.n_squarefree.ne_zero <| dvd_mul_right _ _

theorem HybridColumnData.common_eq_gcd :
    d.common = gcd (d.common * d.residualN) (d.common * d.residualB) := by
  rw [gcd_mul_left, normalize_eq, Ideal.isCoprime_iff_gcd.mp d.residual_coprime, mul_one]

theorem HybridColumnData.residual_product_squarefree :
    Squarefree <| d.residualN * d.residualB := by
  have hm := squarefree_mul_iff.mp d.n_squarefree |>.2.2
  exact squarefree_mul_iff.mpr ⟨d.residual_coprime.isRelPrime, hm, squarefree_mul_iff.mp d.g_squarefree |>.2.2⟩

theorem HybridColumnData.primary_factors
    (hn : CompletedGauss.primaryGenerator (d.common * d.residualN) ≠ 0)
    (hb : CompletedGauss.primaryGenerator (d.common * d.residualB * d.square ^ 2) ≠ 0) :
    CompletedGauss.primaryGenerator d.common ≠ 0 ∧
    CompletedGauss.primaryGenerator d.residualN ≠ 0 ∧
    CompletedGauss.primaryGenerator d.residualB ≠ 0 ∧
    CompletedGauss.primaryGenerator d.square ≠ 0 ∧
    CompletedGauss.primaryGenerator (d.common * d.square) ≠ 0 := by
  rw [CompletedGauss.primaryGenerator_mul] at hn
  have hpow : CompletedGauss.primaryGenerator (d.square ^ 2) =
      CompletedGauss.primaryGenerator d.square ^ 2 :=
    map_pow CompletedGauss.primaryGeneratorHom d.square 2
  rw [CompletedGauss.primaryGenerator_mul, CompletedGauss.primaryGenerator_mul, hpow] at hb
  have hc := mul_ne_zero_iff.mp hn |>.1
  have hm := mul_ne_zero_iff.mp hn |>.2
  have hch := mul_ne_zero_iff.mp hb |>.1
  have hh := mul_ne_zero_iff.mp hch |>.2
  have ht : CompletedGauss.primaryGenerator d.square ≠ 0 := by
    intro hz
    apply mul_ne_zero_iff.mp hb |>.2
    simp [hz]
  refine ⟨hc, hm, hh, ht, ?_⟩
  rw [CompletedGauss.primaryGenerator_mul]
  exact mul_ne_zero hc ht

theorem HybridColumnData.residual_norm_bounds
    (N B C T : ℝ) (hN : 0 ≤ N) (_hB : 0 ≤ B) (hC : 0 < C) (hT : 0 < T)
    (hn : 𝒩 (d.common * d.residualN) ≤ N)
    (hb : 𝒩 (d.common * d.residualB * d.square ^ 2) ≤ B)
    (hc : C ≤ 𝒩 d.common)
    (ht : T ≤ 𝒩 d.square) :
    𝒩 d.residualN ≤ N / C ∧
    𝒩 d.residualB ≤ B / (C * T ^ 2) ∧
    𝒩 (d.residualN * d.residualB) ≤ N * B / (C ^ 2 * T ^ 2) := by
  have hn' := hn
  have hb' := hb
  simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow] at hn' hb'
  have hm : 𝒩 d.residualN ≤ N / C := by
    apply le_div_iff₀ hC |>.mpr
    exact le_trans (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hc
          <| Nat.cast_nonneg <| Ideal.absNorm d.residualN)
      hn'
  have hh : 𝒩 d.residualB ≤ B / (C * T ^ 2) := by
    apply le_div_iff₀ (mul_pos hC <| sq_pos_of_pos hT) |>.mpr
    calc
      _ ≤ 𝒩 d.common * 𝒩 d.residualB *
          𝒩 d.square ^ 2 := by
        calc
          _ = C * 𝒩 d.residualB * T ^ 2 := by ring
          _ ≤ _ := by gcongr
      _ ≤ B := hb'
  refine ⟨hm, hh, ?_⟩
  exact le_of_eq_of_le
    (by
      simp)
    <| le_of_le_of_eq (mul_le_mul hm hh (Nat.cast_nonneg _) <| div_nonneg hN hC.le) <| by ring

end

theorem HybridColumnData.reconstruct_injective :
    Function.Injective HybridColumnData.reconstruct := by
  intro d e he
  have hn : d.common * d.residualN = e.common * e.residualN := congrArg Prod.fst he
  have hb : d.square ^ 2 * (d.common * d.residualB) =
      e.square ^ 2 * (e.common * e.residualB) := by
    simpa only [HybridColumnData.reconstruct, mul_comm] using congrArg Prod.snd he
  obtain ⟨ht, hg⟩ := QuadraticSquarefreeKernel.squarefree_decomposition_unique
    d.square_ne_zero e.square_ne_zero d.g_squarefree e.g_squarefree hb
  have hc : d.common = e.common := by
    calc
      _ = gcd (d.common * d.residualN) (d.common * d.residualB) := d.common_eq_gcd
      _ = gcd (e.common * e.residualN) (e.common * e.residualB) := by rw [hn, hg]
      _ = e.common := e.common_eq_gcd.symm
  rw [hc] at hn hg
  have hm := mul_left_cancel₀ e.common_ne_zero hn
  have hh := mul_left_cancel₀ e.common_ne_zero hg
  cases d
  cases e
  cases hc
  cases hm
  cases hh
  cases ht
  rfl

def HybridColumnData.toOriginal (d : HybridColumnData) :
    {p : EisIdeal × EisIdeal // Squarefree p.1 ∧ p.2 ≠ 0} :=
  ⟨d.reconstruct, d.n_squarefree,
    mul_ne_zero d.g_squarefree.ne_zero <| pow_ne_zero 2 d.square_ne_zero⟩

theorem HybridColumnData.toOriginal_bijective : Function.Bijective HybridColumnData.toOriginal := by
  constructor
  · intro d e he
    exact reconstruct_injective <| congrArg Subtype.val he
  · intro p
    obtain ⟨c, m, h, t, hn, hb, hcs, hms, hhs, hcm, hch, hmh, ht⟩ :=
      hybrid_column_decomposition p.val.1 p.val.2 p.property.1 p.property.2
    refine ⟨⟨c, m, h, t, ?_, ?_, hmh, ht⟩, ?_⟩
    · exact hn ▸ p.property.1
    · exact squarefree_mul_iff.mpr ⟨hch, hcs, hhs⟩
    · apply Subtype.ext
      exact Prod.ext hn.symm hb.symm

section
variable (S : Finset (EisIdeal × EisIdeal))

def hybridColumnSupport : Finset HybridColumnData :=
  S.preimage HybridColumnData.reconstruct HybridColumnData.reconstruct_injective.injOn

@[simp] theorem mem_hybridColumnSupport (d : HybridColumnData) :
    d ∈ hybridColumnSupport S ↔ d.reconstruct ∈ S := Finset.mem_preimage

end

theorem hybrid_finite_column_reindex {A : Type*} [AddCommMonoid A]
    (S : Finset (EisIdeal × EisIdeal))
    (hS : ∀ p ∈ S, Squarefree p.1 ∧ p.2 ≠ 0)
    (f : EisIdeal × EisIdeal → A) :
    (∑ p ∈ S, f p) = ∑ d ∈ hybridColumnSupport S, f d.reconstruct := by
  symm
  apply Finset.sum_preimage
  intro p hp hn
  obtain ⟨d, hd⟩ := HybridColumnData.toOriginal_bijective.surjective ⟨p, hS p hp⟩
  exact hn ⟨d, congrArg Subtype.val hd⟩ |>.elim

section
variable (P n : EisIdeal)

def inverseCubicKernel : ℂ :=
  star <| ConcreteTraceCRT.eisEmbedding
    <| CubicJacobiGlobal.idealSymbol P <| CompletedGauss.primaryGenerator n

theorem inverseCubicKernel_eq_inverse_square :
    inverseCubicKernel P n =
      (CanonicalRowCompletion.idealRowHom (CompletedGauss.primaryGenerator n) P)⁻¹ ^ 2 := by
  rw [inv_pow, CanonicalRowCompletion.idealRowHom_square,
    inverse_eq_square_of_fourth_eq <| CubicSieve.idealSymbol_fourth P _]
  exact CubicSieve.idealKernel_square_eq_star P n |>.symm

theorem inverseCubicKernel_norm_le_one :
    ‖inverseCubicKernel P n‖ ≤ 1 := by
  simpa only [inverseCubicKernel, norm_star, CubicSieve.idealKernel] using
    CubicSieve.idealKernel_norm_le_one P n

end

def hybridCubicCoefficient (R r h t : EisIdeal) (a : EisIdeal → ℂ)
    (P : EisIdeal) : ℂ :=
  a (R * P) * inverseCubicKernel P r * (if IsCoprime P <| h * t then 1 else 0) /
    (Real.sqrt 𝒩 P : ℂ)

section
variable (R r h t : EisIdeal) (S : EisIdeals) (L : ℝ) (hL : 1 ≤ L)
  (hS : ∀ P ∈ S, L ≤ 𝒩 P ∧ 𝒩 P ≤ 2 * L) (a : EisIdeal → ℂ)
include hL hS

theorem dyadic_normalized_coefficient_energy (ha : ∀ P ∈ S, ‖a P‖ ≤ 1) :
    (∑ P ∈ S, ‖a P / (Real.sqrt 𝒩 P : ℂ)‖ ^ 2) ≤ 256 := by
  have hL0 : 0 < L := by linarith
  have hP0 (P : EisIdeal) (hP : P ∈ S) :=
    hL0.trans_le (hS P hP).1
  have hcount : (S.card : ℝ) ≤ 128 * (2 * L) := by
    apply DescentFiberCost.finite_ideal_count_real S (2 * L) <| by linarith
    · intro P hP hz
      have hn := hP0 P hP
      simp [hz] at hn
    · grind
  have hterm (P : EisIdeal) (hP : P ∈ S) :
      ‖a P / (Real.sqrt 𝒩 P : ℂ)‖ ^ 2 ≤ 1 / L := by
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg <| Real.sqrt_nonneg _, Real.sq_sqrt <| Nat.cast_nonneg _]
    exact le_trans (div_le_div_of_nonneg_right
          (by simp [*]) (hP0 P hP).le)
      <| one_div_le_one_div_of_le hL0 (hS P hP).1
  exact le_trans (le_of_le_of_eq (Finset.sum_le_sum hterm) <| by simp [div_eq_mul_inv]) <| le_of_le_of_eq (div_le_div_of_nonneg_right hcount hL0.le) <| by field_simp; ring

theorem hybridCubicCoefficient_energy (ha : ∀ P ∈ S, ‖a <| R * P‖ ≤ 1) :
    (∑ P ∈ S, ‖hybridCubicCoefficient R r h t a P‖ ^ 2) ≤ 256 := by
  apply dyadic_normalized_coefficient_energy S L hL hS
  intro P hP
  by_cases hc : IsCoprime P (h * t)
  · simp only [hc, ite_eq_left, mul_one, norm_mul]
    exact mul_le_mul (ha P hP) (inverseCubicKernel_norm_le_one P r)
      (norm_nonneg _) (by norm_num) |>.trans_eq <| by norm_num
  · simp [hc]

end

theorem inverseCubicKernel_mul_left (R P n : EisIdeal) :
    inverseCubicKernel (R * P) n = inverseCubicKernel R n * inverseCubicKernel P n := by
  simp only [inverseCubicKernel, CubicJacobiGlobal.idealSymbol_mul, map_mul, star_mul]
  ring

theorem inverseCubicKernel_mul_right (P n m : EisIdeal)
    (hP : CompletedGauss.primaryGenerator P ≠ 0) :
    inverseCubicKernel P (n * m) = inverseCubicKernel P n * inverseCubicKernel P m := by
  change star (CubicSieve.idealNumeratorHom P hP <| n * m) =
    star (CubicSieve.idealNumeratorHom P hP n) * star (CubicSieve.idealNumeratorHom P hP m)
  simp

theorem inverseCubicKernel_quotients (R P' r c' m : EisIdeal)
    (hP' : CompletedGauss.primaryGenerator P' ≠ 0) :
    inverseCubicKernel (R * P') (r * c' * m) =
      inverseCubicKernel R (r * c' * m) * inverseCubicKernel P' r *
        inverseCubicKernel P' (c' * m) := by
  rw [inverseCubicKernel_mul_left, mul_assoc r c' m,
    inverseCubicKernel_mul_right P' r (c' * m) hP']
  ring

theorem inverseCubicKernel_eq_zero_of_not_coprime (P n : EisIdeal)
    (hP : CompletedGauss.primaryGenerator P ≠ 0)
    (hn : CompletedGauss.primaryGenerator n ≠ 0) (hcop : ¬ IsCoprime P n) :
    inverseCubicKernel P n = 0 := by
  have hc := CubicSieve.idealSymbol_cube_mask P (CompletedGauss.primaryGenerator n) hP
  rw [CompletedGauss.primaryGenerator_spec n hn |>.1, ite_eq_right hcop] at hc
  simp only [inverseCubicKernel, pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0) |>.mp hc, star_zero]

theorem hybrid_cubic_column_mask
    (P n b c m h t : EisIdeal)
    (hP : CompletedGauss.primaryGenerator P ≠ 0)
    (hngen : CompletedGauss.primaryGenerator n ≠ 0)
    (hn : n = c * m) (hb : b = c * h * t ^ 2) :
    inverseCubicKernel P n * (if IsCoprime P b then 1 else 0) =
      inverseCubicKernel P n * (if IsCoprime P <| h * t then 1 else 0) := by
  by_cases hc : IsCoprime P c
  · simp only [show IsCoprime P b ↔ IsCoprime P (h * t) by
        rw [hb]
        simp only [IsCoprime.mul_right_iff, IsCoprime.pow_right_iff (by decide : 0 < 2),
          hc, true_and]]
  · have hPn : ¬ IsCoprime P n := by
      rw [hn, IsCoprime.mul_right_iff]
      exact fun hcop => hc hcop.1
    rw [inverseCubicKernel_eq_zero_of_not_coprime P n hP hngen hPn]
    simp

theorem hybrid_original_kernel_decomposition
    (k P n b c m h t : EisIdeal)
    (hk : CanonicalQuadraticSieve.Admissible k)
    (hP : CompletedGauss.primaryGenerator P ≠ 0)
    (hngen : CompletedGauss.primaryGenerator n ≠ 0)
    (hn : n = c * m) (hb : b = c * h * t ^ 2)
    (hct : CompletedGauss.primaryGenerator (c * t) ≠ 0) :
    CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator <| n * b) *
      inverseCubicKernel P n * (if IsCoprime P b then 1 else 0) *
      (if IsCoprime k P then 1 else 0) =
    (if IsCoprime k t then 1 else 0) * (if IsCoprime k <| P * c then 1 else 0) *
      CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator <| m * h) *
      inverseCubicKernel P n * (if IsCoprime P <| h * t then 1 else 0) := by
  have hm : (if IsCoprime k P then (1 : ℂ) else 0) *
      (if IsCoprime k <| c * t then 1 else 0) =
      (if IsCoprime k t then 1 else 0) * (if IsCoprime k <| P * c then 1 else 0) := by
    simp only [IsCoprime.mul_right_iff]
    by_cases hkp : IsCoprime k P <;> by_cases hkc : IsCoprime k c <;>
      by_cases hkt : IsCoprime k t <;> simp [hkp, hkc, hkt]
  calc
    _ = (if IsCoprime k P then 1 else 0) * (if IsCoprime k <| c * t then 1 else 0) *
        CanonicalQuadraticSieve.quadraticRow k (CompletedGauss.primaryGenerator <| m * h) *
        (inverseCubicKernel P n * (if IsCoprime P b then 1 else 0)) := by
      rw [hybrid_quadratic_square_mask k n b c m h t hk hn hb hct]
      ring
    _ = _ := by rw [hm, hybrid_cubic_column_mask P n b c m h t hP hngen hn hb]; ring

theorem hybrid_kernel_quotients (R r k' P' c' m h : EisIdeal)
    (hk : CanonicalQuadraticSieve.Admissible <| R * r * k')
    (hP' : CompletedGauss.primaryGenerator P' ≠ 0) :
    CanonicalQuadraticSieve.quadraticRow (R * r * k')
        (CompletedGauss.primaryGenerator <| m * h) *
      inverseCubicKernel (R * P') (r * c' * m) =
    CanonicalQuadraticSieve.quadraticRow (R * r)
        (CompletedGauss.primaryGenerator <| m * h) *
      inverseCubicKernel R (r * c' * m) *
      inverseCubicKernel P' r *
      CanonicalQuadraticSieve.quadraticRow k'
        (CompletedGauss.primaryGenerator <| m * h) *
      inverseCubicKernel P' (c' * m) := by
  rw [CanonicalQuadraticSieve.quadraticRow_mul (R * r) k' hk,
    inverseCubicKernel_quotients R P' r c' m hP']
  ring

def hybridColumnCoefficient (R r : EisIdeal)
    (beta : EisIdeal → EisIdeal → EisIdeal → ℂ) (c m h : EisIdeal) : ℂ :=
  beta (r * c) m h *
    CanonicalQuadraticSieve.quadraticRow (R * r) (CompletedGauss.primaryGenerator <| m * h) *
    inverseCubicKernel R (r * c * m)

theorem hybridColumnCoefficient_norm_le_one (R r c m h : EisIdeal)
    (beta : EisIdeal → EisIdeal → EisIdeal → ℂ) (hb : ‖beta (r * c) m h‖ ≤ 1) :
    ‖hybridColumnCoefficient R r beta c m h‖ ≤ 1 := by
  simp only [hybridColumnCoefficient, norm_mul]
  have hfirst : ‖beta (r * c) m h‖ *
      ‖CanonicalQuadraticSieve.quadraticRow (R * r)
        <| CompletedGauss.primaryGenerator <| m * h‖ ≤ 1 := mul_le_mul hb (CanonicalQuadraticSieve.quadraticRow_norm_le_one _ _)
      (norm_nonneg _) (by norm_num) |>.trans_eq <| by norm_num
  exact mul_le_mul hfirst (inverseCubicKernel_norm_le_one R <| r * c * m)
    (norm_nonneg _) (by norm_num) |>.trans_eq <| by norm_num

theorem normalized_ideal_product_weight (R P : EisIdeal) (z : ℂ) :
    z / (Real.sqrt 𝒩 (R * P) : ℂ) =
      (Real.sqrt 𝒩 R : ℂ)⁻¹ *
        (z / (Real.sqrt 𝒩 P : ℂ)) := by
  simp <;> ring

theorem hybrid_extracted_block_identity
    (R r k' P' c m h t : EisIdeal)
    (hk : CanonicalQuadraticSieve.Admissible <| R * r * k')
    (hP' : CompletedGauss.primaryGenerator P' ≠ 0)
    (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → EisIdeal → ℂ) :
    a (R * P') / (Real.sqrt 𝒩 (R * P') : ℂ) *
      beta (r * c) m h *
      (CanonicalQuadraticSieve.quadraticRow (R * r * k')
          (CompletedGauss.primaryGenerator <| m * h) *
        inverseCubicKernel (R * P') (r * c * m)) *
      (if IsCoprime P' <| h * t then 1 else 0) =
    (Real.sqrt 𝒩 R : ℂ)⁻¹ *
      hybridColumnCoefficient R r beta c m h *
      CanonicalQuadraticSieve.quadraticRow k' (CompletedGauss.primaryGenerator <| m * h) *
      hybridCubicCoefficient R r h t a P' * inverseCubicKernel P' (c * m) := by
  rw [normalized_ideal_product_weight, hybrid_kernel_quotients R r k' P' c m h hk hP']
  simp only [hybridColumnCoefficient, hybridCubicCoefficient, div_eq_mul_inv]
  ring

def hybridInner (nset bset : EisIdeals)
    (beta : EisIdeal → EisIdeal → ℂ) (k P : EisIdeal) : ℂ :=
  ∑ n ∈ nset, ∑ b ∈ bset,
    beta n b * CanonicalQuadraticSieve.quadraticRow k
      (CompletedGauss.primaryGenerator <| n * b) * inverseCubicKernel P n *
        (if IsCoprime P b then 1 else 0)

def hybridRow (Pset nset bset : EisIdeals)
    (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ) (k : EisIdeal) : ℂ :=
  ∑ P ∈ Pset, a P / (Real.sqrt 𝒩 P : ℂ) *
    (if IsCoprime k P then 1 else 0) * hybridInner nset bset beta k P

open CompletedGauss FirstPassCubeLabels

theorem finite_primeSupport_card {ι : Type*} [DecidableEq ι]
    (p : ι → Eis) [MaximalSpans p]
    (hcop : CoprimeSpans p) (U : Finset ι) :
    (IdealMobiusDivisorSum.primeSupport ⟮∏ i ∈ U, p i⟯).card = U.card := by
  have hc : Pairwise <| Function.onFun IsCoprime fun i : U => ⟮p i.val⟯ := fun i j hij => hcop fun he => hij <| Subtype.ext he
  simpa only [Finset.prod_coe_sort, PrimeIndex, Fintype.card_coe, CompletedGauss.primeSupport, IdealMobiusDivisorSum.primeSupport] using Fintype.card_congr (productPrimeIndexEquiv (fun i : U => p i.val) hc) |>.symm

section
variable (ε : ℝ) (hε : 0 < ε)
include hε

theorem finite_primeMark_small_power :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
      (p : ι → Eis) (_hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (_hcop : CoprimeSpans p)
      (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ),
      (slots : Set σ).PairwiseDisjoint lists →
      (∀ i ∈ slots, ∀ k ∈ lists i, ‖a i k‖ ≤ 1) → ∀ U : Finset ι,
      ‖primeMark slots lists a U‖ ≤ C * primeProductNorm p U^ε := by
  obtain ⟨C,hC,hb⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
  refine ⟨C,hC,?_⟩
  intro ι σ _ _ p hp _ hcop slots lists a hslots ha U
  have hh := hb ⟮∏ i ∈ U, p i⟯ <| Ideal.span_singleton_eq_bot.not.mpr <| Finset.prod_ne_zero_iff.mpr fun i hi => hp i
  rw [finite_primeSupport_card p hcop U] at hh
  have hn : 𝒩 ⟮∏ i ∈ U, p i⟯ = primeProductNorm p U :=
    ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span _ |>.symm
  rw [hn] at hh
  exact primeMark_norm_le_divisor_count slots lists a U hslots ha |>.trans hh

theorem finite_primeMark_extracted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
      (p : ι → Eis) (_hp : ∀ i, p i ≠ 0) [MaximalSpans p]
      (_hcop : CoprimeSpans p)
      (slots : Finset σ) (lists : σ → Finset ι) (a : σ → ι → ℂ),
      (slots : Set σ).PairwiseDisjoint lists →
      (∀ i ∈ slots, ∀ k ∈ lists i, ‖a i k‖ ≤ 1) → ∀ A U : Finset ι,
      ‖primeMark slots lists a <| A ∪ U‖ ≤ (2:ℝ)^A.card * C * primeProductNorm p U^ε := by
  obtain ⟨C,hC,hb⟩ := SquarefreeDivisorBound.prime_support_subsets_bound ε hε
  refine ⟨C,hC,?_⟩
  intro ι σ _ _ p hp _ hcop slots lists a hslots ha A U
  have hh := hb ⟮∏ i ∈ U, p i⟯ <| Ideal.span_singleton_eq_bot.not.mpr <| Finset.prod_ne_zero_iff.mpr fun i hi => hp i
  rw [finite_primeSupport_card p hcop U] at hh
  have hn : 𝒩 ⟮∏ i ∈ U, p i⟯ = primeProductNorm p U :=
    ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span _ |>.symm
  rw [hn] at hh
  exact le_trans
    (le_trans (primeMark_norm_le_divisor_count _ _ _ _ hslots ha) <| pow_le_pow_right₀ (by norm_num) <| Finset.card_union_le _ _)
    <| le_of_eq_of_le (pow_add _ _ _) <| le_of_le_of_eq (mul_le_mul_of_nonneg_left hh <| by positivity) <| by ring

end
open CanonicalQuadraticSieve

def supportedHybridRow (S : Finset (EisIdeal × EisIdeal)) (Pset : EisIdeals)
    (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ) (k : EisIdeal) : ℂ :=
  ∑ p ∈ S, ∑ P ∈ Pset, a P / (Real.sqrt 𝒩 P : ℂ) * beta p.1 p.2 *
    (quadraticRow k (primaryGenerator <| p.1 * p.2) * inverseCubicKernel P p.1 *
      (if IsCoprime P p.2 then 1 else 0) * (if IsCoprime k P then 1 else 0))

section
variable (nset bset Pset : EisIdeals) (a : EisIdeal → ℂ)
  (beta : EisIdeal → EisIdeal → ℂ) (k : EisIdeal)

theorem supportedHybridRow_product :
    supportedHybridRow (nset ×ˢ bset) Pset a beta k = hybridRow Pset nset bset a beta k := by
  simp only [supportedHybridRow, hybridRow, hybridInner, Finset.sum_product,
    Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro P hP
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro b hb
  ring

def reconstructedHybridTerm (P : EisIdeal)
    (d : HybridColumnData) : ℂ :=
  a P / (Real.sqrt 𝒩 P : ℂ) *
    beta (d.common * d.residualN) (d.common * d.residualB * d.square ^ 2) *
    ((if IsCoprime k d.square then 1 else 0) *
      (if IsCoprime k <| P * d.common then 1 else 0) *
      quadraticRow k (primaryGenerator <| d.residualN * d.residualB) *
      inverseCubicKernel P (d.common * d.residualN) *
      (if IsCoprime P <| d.residualB * d.square then 1 else 0))

end

section
variable (S : Finset (EisIdeal × EisIdeal))

theorem supportedHybridRow_reconstruct (Pset : EisIdeals)
    (hS : ∀ p ∈ S, Squarefree p.1 ∧ p.2 ≠ 0 ∧
      primaryGenerator p.1 ≠ 0 ∧ primaryGenerator p.2 ≠ 0)
    (hP : ∀ P ∈ Pset, primaryGenerator P ≠ 0)
    (a : EisIdeal → ℂ) (beta : EisIdeal → EisIdeal → ℂ)
    (k : EisIdeal) (hk : Admissible k) :
    supportedHybridRow S Pset a beta k =
      ∑ d ∈ hybridColumnSupport S, ∑ P ∈ Pset, reconstructedHybridTerm a beta k P d := by
  unfold supportedHybridRow
  rw [hybrid_finite_column_reindex S fun p hp => ⟨hS p hp |>.1, hS p hp |>.2.1⟩]
  apply Finset.sum_congr rfl
  intro d hd
  have hdprim := hS d.reconstruct <| mem_hybridColumnSupport S d |>.mp hd
  have hct := d.primary_factors hdprim.2.2.1 hdprim.2.2.2 |>.2.2.2.2
  apply Finset.sum_congr rfl
  intro P hPP
  unfold reconstructedHybridTerm
  exact congrArg
    (fun z => a P / (Real.sqrt 𝒩 P : ℂ) *
      beta (d.common * d.residualN) (d.common * d.residualB * d.square ^ 2) * z)
    <| hybrid_original_kernel_decomposition k P
    (d.common * d.residualN) (d.common * d.residualB * d.square ^ 2)
    d.common d.residualN d.residualB d.square hk (hP P hPP) hdprim.2.2.1 rfl rfl hct

def hybridSquarePool : EisIdeals :=
  hybridColumnSupport S |>.image HybridColumnData.square

def hybridCommonBlock (N : ℝ)
    (i : Fin <| columnDyadicLength N + 1) (t : EisIdeal) : Finset HybridColumnData :=
  hybridColumnSupport S |>.filter fun d =>
    d.square = t ∧ divisorDyadicLabel N d.common = i

end

theorem hybrid_dyadic_reindex {A : Type*} [AddCommMonoid A]
    (S : Finset (EisIdeal × EisIdeal)) (N B : ℝ) (f : HybridColumnData → A) :
    (∑ d ∈ hybridColumnSupport S, f d) =
      ∑ j : Fin (columnDyadicLength B + 1),
        ∑ i : Fin (columnDyadicLength N + 1),
          ∑ t ∈ divisorDyadicBin (hybridSquarePool S) B j,
            ∑ d ∈ hybridCommonBlock S N i t, f d := by
  have ht : (∑ d ∈ hybridColumnSupport S, f d) =
      ∑ t ∈ hybridSquarePool S, ∑ d ∈ hybridColumnSupport S with d.square = t, f d := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun d hd => Finset.mem_image.mpr ⟨d, hd, rfl⟩) f
  rw [ht, sum_divisorDyadicBins (hybridSquarePool S) B]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have hi := Finset.sum_fiberwise
    (hybridColumnSupport S |>.filter fun d => d.square = t)
    (divisorDyadicLabel N ·.common) f
  simpa only [Finset.filter_filter, hybridCommonBlock] using hi.symm

variable (S : Finset (EisIdeal × EisIdeal))

section
variable (B : ℝ) (hS : ∀ p ∈ S, 𝒩 p.2 ≤ B)
include hS

theorem hybridSquarePool_bounds (t : EisIdeal) (ht : t ∈ hybridSquarePool S) :
    1 ≤ 𝒩 t ∧ 𝒩 t ≤ B := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨QuadraticMainBoundary.norm_one_le d.square_ne_zero, ?_⟩
  apply QuadraticMainBoundary.norm_le_of_dvd (mul_ne_zero d.g_squarefree.ne_zero <| pow_ne_zero _ d.square_ne_zero) ?_ |>.trans
    <| hS d.reconstruct <| mem_hybridColumnSupport S d |>.mp hd
  exact dvd_mul_of_dvd_right (dvd_pow_self d.square (by norm_num : 2 ≠ 0)) _

theorem hybridSquarePool_bin_count (j : Fin <| columnDyadicLength B + 1) :
    (divisorDyadicBin (hybridSquarePool S) B j |>.card : ℝ) ≤
      256 * divisorDyadicScale j.val := by
  have hscale := divisorDyadicScale_ge_one j.val
  have hb := divisorDyadicBin_bounds (hybridSquarePool S) B
    (hybridSquarePool_bounds S B hS) j
  have hc := DescentFiberCost.finite_ideal_count_real
    (divisorDyadicBin (hybridSquarePool S) B j) (2 * divisorDyadicScale j.val)
    (by linarith) (fun t ht hz => by
      have hp := hb t ht |>.1
      simp [hz] at hp
      linarith) fun t ht => hb t ht |>.2
  linarith

end

theorem hybridCommonBlock_bounds (N B : ℝ) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (hS : ∀ p ∈ S, 𝒩 p.1 ≤ N ∧ 𝒩 p.2 ≤ B)
    (i : Fin <| columnDyadicLength N + 1) (j : Fin <| columnDyadicLength B + 1)
    (t : EisIdeal) (ht : t ∈ divisorDyadicBin (hybridSquarePool S) B j)
    (d : HybridColumnData) (hd : d ∈ hybridCommonBlock S N i t) :
    let C := divisorDyadicScale i.val
    let T := divisorDyadicScale j.val
    C ≤ 𝒩 d.common ∧ 𝒩 d.common ≤ 2 * C ∧
    𝒩 d.residualN ≤ N / C ∧
    𝒩 d.residualB ≤ B / (C * T ^ 2) ∧
    𝒩 (d.residualN * d.residualB) ≤ N * B / (C ^ 2 * T ^ 2) := by
  obtain ⟨hdS, hdt, hdi⟩ := Finset.mem_filter.mp hd
  have hs := hS d.reconstruct <| mem_hybridColumnSupport S d |>.mp hdS
  have hc1 := QuadraticMainBoundary.norm_one_le d.common_ne_zero
  have hcb := divisorDyadicLabel_bounds N d.common hc1 <| QuadraticMainBoundary.norm_le_of_dvd d.n_squarefree.ne_zero (dvd_mul_right _ _) |>.trans hs.1
  rw [hdi] at hcb
  have hcLow :=
    max_le hc1 hcb.1.le
  have hcHigh : 𝒩 d.common ≤ 2 * divisorDyadicScale i.val := by
    have hh : (2 : ℝ) ^ i.val / 2 ≤ divisorDyadicScale i.val := le_max_right _ _
    linarith [hcb.2]
  have htLow := divisorDyadicBin_bounds (hybridSquarePool S) B
    (hybridSquarePool_bounds S B fun p hp => hS p hp |>.2) j t ht |>.1
  rw [← hdt] at htLow
  refine ⟨hcLow, hcHigh, ?_⟩
  exact d.residual_norm_bounds N B (divisorDyadicScale i.val) (divisorDyadicScale j.val)
    hN hB (by linarith [divisorDyadicScale_ge_one i.val])
    (by linarith [divisorDyadicScale_ge_one j.val]) hs.1 hs.2 hcLow htLow

theorem hybrid_square_dyad_energy (B : ℝ)
    (hS : ∀ p ∈ S, 𝒩 p.2 ≤ B)
    (j : Fin <| columnDyadicLength B + 1) (rows : EisIdeals)
    (F : EisIdeal → EisIdeal → ℂ) (E : ℝ) (hE : 0 ≤ E)
    (hF : ∀ t ∈ divisorDyadicBin (hybridSquarePool S) B j,
      (∑ k ∈ rows, ‖F t k‖ ^ 2) ≤ E) :
    (∑ k ∈ rows, ‖∑ t ∈ divisorDyadicBin (hybridSquarePool S) B j, F t k‖ ^ 2) ≤
      (256 * divisorDyadicScale j.val) ^ 2 * E := by
  let Tset := divisorDyadicBin (hybridSquarePool S) B j
  calc
    _ ≤ (Tset.card : ℝ) * ∑ _t ∈ Tset, E :=
      le_trans (by
      calc
        _ ≤ ∑ k ∈ rows, (Tset.card : ℝ) * ∑ t ∈ Tset, ‖F t k‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          simpa using bounded_finset_coefficient_sum_sq Tset (fun _ => 1) (F · k)
            <| by simp
        _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]) <| mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF) <| Nat.cast_nonneg _
    _ ≤ _ := le_of_eq_of_le (by simp; ring) <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (hybridSquarePool_bin_count S B hS j) 2) hE

end OAI.SevenEighths.InverseMoment
