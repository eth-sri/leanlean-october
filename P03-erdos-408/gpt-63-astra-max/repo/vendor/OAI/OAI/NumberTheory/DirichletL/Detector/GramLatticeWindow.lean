module

public import OAI.NumberTheory.DirichletL.Detector.GramShell

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon
open scoped Classical
open ActualEisensteinCubic ConcreteTraceCRT

lemma nonzero_norm_one_le (z : Eis) (hz : z≠0) : (1:ℝ)≤‖eisEmbedding z‖^2 := by
  rw [eisEmbedding_norm_sq_eq_absNorm_span]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr
    <| Ideal.absNorm_eq_zero_iff.not.mpr <| Ideal.span_singleton_eq_bot.not.mpr hz

theorem annular_element_count (F : Finset Eis) (b N : ℝ) (hb : 0≤b) (hN : 0≤N)
    (hzero : ∀z∈F,z≠0) (hbound : ∀z∈F,‖eisEmbedding z‖^2≤b*N) :
    (F.card:ℝ)≤128*b*N := by
  by_cases hF : F.Nonempty
  · obtain ⟨z,hz⟩ := hF
    simpa only [mul_assoc] using DescentFiberCost.finite_element_count_real F (b*N) (nonzero_norm_one_le z (hzero z hz) |>.trans <| hbound z hz) hbound
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    positivity

theorem annular_pair_count (F G : Finset Eis) (b N : ℝ) (hb : 0≤b) (hN : 0≤N)
    (hFzero : ∀z∈F,z≠0) (hGzero : ∀z∈G,z≠0)
    (hFbound : ∀z∈F,‖eisEmbedding z‖^2≤b*N)
    (hGbound : ∀z∈G,‖eisEmbedding z‖^2≤b*N) :
    ((F×ˢG).card:ℝ)≤(128*b)^2*N^2 := by
  rw [Finset.card_product,Nat.cast_mul]
  have hf := annular_element_count F b N hb hN hFzero hFbound
  have hg := annular_element_count G b N hb hN hGzero hGbound
  nlinarith

open ProbePhysical

variable (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)
include hW hN

def shellLatticeColumns : Finset Eis :=
  elementWindow_finite_support W hW N hN |>.toFinset

lemma shellLatticeColumns_mem (n : Eis) :
    n∈shellLatticeColumns W hW N hN ↔ W (‖eisEmbedding n‖^2/N)≠0 := by
  simp only [shellLatticeColumns,Set.Finite.mem_toFinset,Function.mem_support]
  rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  rfl

section
variable (a b : ℝ) (ha : 0<a) (hs : Function.support W⊆Set.Icc a b) (n : Eis)
  (hn : n∈shellLatticeColumns W hW N hN)
include hs hn

include ha in
lemma shellLatticeColumns_nonzero : n≠0 := by
  intro hz
  have hh := hs (shellLatticeColumns_mem W hW N hN n |>.mp hn) |>.1
  simp only [hz,map_zero,norm_zero,zero_pow (by decide : 2≠0),zero_div] at hh
  linarith

lemma shellLatticeColumns_norm : ‖eisEmbedding n‖^2≤b*N :=
  div_le_iff₀ hN |>.mp (hs <| shellLatticeColumns_mem W hW N hN n |>.mp hn).2

end

variable (U : 𝒮ℂ) (v T : ℝ)

lemma shell_lattice_support (n m : Eis)
    (h : n∉shellLatticeColumns W hW N hN ∨ m∉shellLatticeColumns W hW N hN) :
    shellProfile W v U T (‖eisEmbedding n‖^2/N) (‖eisEmbedding m‖^2/N)=0 := by
  rcases h with h|h
  · apply shellProfile_zero_left
    simpa only [shellLatticeColumns_mem,not_not] using h
  · apply shellProfile_zero_right
    simpa only [shellLatticeColumns_mem,not_not] using h

variable (f : Eis→Eis→ℂ)

lemma shell_lattice_summable :
    Summable fun m : Eis×Eis=>f m.1 m.2*shellProfile W v U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N) := by
  apply summable_of_ne_finset_zero (s:=(shellLatticeColumns W hW N hN)×ˢ(shellLatticeColumns W hW N hN))
  intro m hm
  rw [shell_lattice_support W hW N hN U v T m.1 m.2 <| by simpa only [Finset.mem_product,not_and_or] using hm,mul_zero]

lemma shell_lattice_tsum :
    (∑'m : Eis×Eis,f m.1 m.2*shellProfile W v U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N))=
      ∑n∈shellLatticeColumns W hW N hN,∑m∈shellLatticeColumns W hW N hN,
        f n m*shellProfile W v U T (‖eisEmbedding n‖^2/N) (‖eisEmbedding m‖^2/N) := by
  rw [tsum_eq_sum (s:=(shellLatticeColumns W hW N hN)×ˢ(shellLatticeColumns W hW N hN)) <| by
    intro m hm
    rw [shell_lattice_support W hW N hN U v T m.1 m.2 <| by simpa only [Finset.mem_product,not_and_or] using hm,mul_zero]]
  exact Finset.sum_product _ _ _

end OAI.SevenEighths.ProbeGramCommon
