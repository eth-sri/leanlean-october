module

public import OAI.NumberTheory.DirichletL.CubicSieve.DualShell

@[expose] public noncomputable section

namespace OAI.SevenEighths.CubicSieve

section
open scoped Classical
open ActualEisensteinCubic CompletedGauss

def frequencyDyad (j : ℕ) : Finset Eis :=
  elementRange ((2 : ℝ)^j) |>.filter fun h => Nat.clog 2 (Ideal.absNorm ⟮h⟯) = j

lemma mem_frequencyDyad (h : Eis) (j : ℕ) :
    h ∈ frequencyDyad j ↔ h ≠ 0 ∧ Nat.clog 2 (Ideal.absNorm ⟮h⟯) = j := by
  simp only [frequencyDyad, Finset.mem_filter, mem_elementRange]
  constructor
  · grind
  · rintro ⟨hh, hj⟩
    refine ⟨⟨hh, ?_⟩, hj⟩
    have hu := Nat.le_pow_clog (by norm_num : 1 < 2) <| Ideal.absNorm ⟮h⟯
    rw [hj] at hu
    exact_mod_cast hu

lemma frequencyDyad_bounds (j : ℕ) (h : Eis) (hh : h ∈ frequencyDyad j) :
    h ≠ 0 ∧ (2 : ℝ)^j / 2 ≤ 𝒩 ⟮h⟯ ∧
      𝒩 ⟮h⟯ ≤ (2 : ℝ)^j := by
  obtain ⟨hn, hj⟩ := mem_frequencyDyad h j |>.mp hh
  have hnorm := Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hn
  have hu := Nat.le_pow_clog (by norm_num : 1 < 2) <| Ideal.absNorm ⟮h⟯
  have hl := two_pow_clog_le_double _ <| Nat.one_le_iff_ne_zero.mpr hnorm
  rw [hj] at hu hl
  refine ⟨hn, ?_, by exact_mod_cast hu⟩
  have hr : (2 : ℝ)^j ≤ 2 * 𝒩 ⟮h⟯ := by exact_mod_cast hl
  linarith

def frequencyDyadicEquiv : {h : Eis // h ≠ 0} ≃ Σ j : ℕ, frequencyDyad j where
  toFun h := ⟨Nat.clog 2 <| Ideal.absNorm ⟮h.val⟯,
    ⟨h.val, mem_frequencyDyad _ _ |>.mpr ⟨h.property, rfl⟩⟩⟩
  invFun h := ⟨h.2.val, mem_frequencyDyad _ _ |>.mp h.2.property |>.1⟩
  left_inv h := by cases h; rfl
  right_inv h := by
    rcases h with ⟨j, h, hh⟩
    have hj := mem_frequencyDyad h j |>.mp hh |>.2
    dsimp only
    subst j
    rfl

theorem tsum_frequencyDyads_with_zero (f : Eis → ℂ) (hf : Summable f) :
    (∑' h : Eis, f h) = f 0 + ∑' j : ℕ, ∑ h : frequencyDyad j, f h.val := by
  have he : (∑' h : Eis, f h) = f 0 + ∑' h : {h : Eis // h ≠ 0}, f h.val := by
    have hs := hf.sum_add_tsum_compl (s := {0}) |>.symm
    rw [show ((↑({0} : Finset Eis) : Set Eis)ᶜ) = {h : Eis | h ≠ 0} by
      ext h
      simp] at hs
    simpa only [Finset.sum_singleton, Set.coe_ofPred] using hs
  rw [he]
  congr 1
  let g := (fun h : {h : Eis // h ≠ 0} => f h.val) ∘ frequencyDyadicEquiv.symm
  exact Eq.trans
    (frequencyDyadicEquiv.symm.tsum_eq _).symm
    <| Eq.trans
      (Summable.tsum_sigma' (fun _ => hasSum_fintype _ |>.summable) <| frequencyDyadicEquiv.symm.summable_iff.mpr <| hf.subtype _)
      <| by
      apply tsum_congr
      intro j
      rw [tsum_fintype]
      rfl

end
open scoped Classical

variable (M N : ℝ)

def frequencyMajorant (j : ℕ) : ℝ :=
  elementSieveNorm ((2 : ℝ)^j) N / (1 + M * (2 : ℝ)^j / N^2)^3

lemma frequencyMajorant_nonneg (hM : 0 ≤ M) (j : ℕ) :
    0 ≤ frequencyMajorant M N j := by
  exact div_nonneg (elementSieveNorm_nonneg _ _) <| by positivity

variable (hM : 0 < M) (hN : 1 ≤ N)
include hM hN

lemma frequencyMajorant_geometric (j : ℕ) :
    frequencyMajorant M N j ≤
      QuadraticInitialBound.initialSieveConstant * (1 + (⌈N⌉₊ : ℝ)^2) /
        (M / N^2)^3 * (1 / 4 : ℝ)^j := by
  let K : ℝ := (2 : ℝ)^j
  let c : ℝ := M / N^2
  let Q : ℝ := (⌈N⌉₊ : ℝ)^2
  let C : ℝ := QuadraticInitialBound.initialSieveConstant
  have hK : 1 ≤ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hK0 : 0 < K := by positivity
  have hN0 : 0 < N := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  have hQ : 0 ≤ Q := sq_nonneg _
  have hC : 0 ≤ C := QuadraticInitialBound.initialSieveConstant_pos.le
  have hi : elementSieveNorm K N ≤ C * (1 + Q) * K := by
    apply elementSieveNorm_initial K N hK hN |>.trans
    dsimp only [C, Q]
    nlinarith [mul_nonneg hC (mul_nonneg hQ <| sub_nonneg.mpr hK)]
  have hden : (c*K)^3 ≤ (1+c*K)^3 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hgeom : (K^2)⁻¹ = (1/4 : ℝ)^j := by
    dsimp only [K]
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, ← inv_pow]
    norm_num
  change elementSieveNorm K N / (1 + M*K/N^2)^3 ≤ _
  rw [show M*K/N^2 = c*K by dsimp [c]; ring]
  calc
    _ ≤ C*(1+Q)*K / (1+c*K)^3 := div_le_div_of_nonneg_right hi <| by positivity
    _ ≤ C*(1+Q)*K / (c*K)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = C*(1+Q)/c^3 * (K^2)⁻¹ := by field_simp
    _ = _ := by rw [hgeom]

theorem frequencyMajorant_summable :
    Summable <| frequencyMajorant M N := by
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num) |>.mul_left _ |>.of_nonneg_of_le
    (frequencyMajorant_nonneg M N hM.le) <| frequencyMajorant_geometric M N hM hN

end OAI.SevenEighths.CubicSieve
