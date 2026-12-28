module

public import OAI.NumberTheory.DirichletL.Detector.GramShell
public import OAI.NumberTheory.DirichletL.Detector.GramAnnularCount

@[expose] public noncomputable section

namespace OAI.SevenEighths.ProbeGramCommon

open ProbePhysical ConcreteTraceCRT

local notation "O" => ActualEisensteinCubic.O

def shellLatticeColumns (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)  :=
  (elementWindow_finite_support W hW N hN).toFinset

variable (W : ℝ→ℂ) (hW : HasCompactSupport W) (N : ℝ) (hN : 0<N)
include hW hN

lemma shellLatticeColumns_mem (n) :
    n∈shellLatticeColumns W hW N hN ↔ W (‖eisEmbedding n‖^2/N)≠0 := by
  simp only [shellLatticeColumns,Set.Finite.mem_toFinset,Function.mem_support]
  rw [ActualEisensteinCubic.eisEmbedding_norm_sq_eq_absNorm_span]
  rfl

variable (U : SchwartzMap ℝ ℂ) (v T : ℝ)

lemma shell_lattice_support (n m)
    (h : n∉shellLatticeColumns W hW N hN ∨ m∉shellLatticeColumns W hW N hN) :
    shellProfile W v U T (‖eisEmbedding n‖^2/N) (‖eisEmbedding m‖^2/N)=0 := by
  rcases h with h|h
  · apply shellProfile_zero_left
    simpa only [shellLatticeColumns_mem,not_not] using h
  · apply shellProfile_zero_right
    simpa only [shellLatticeColumns_mem,not_not] using h

lemma shell_lattice_summable (f : O→O→ℂ) :
    Summable (fun m : O×O=>f m.1 m.2*shellProfile W v U T (‖eisEmbedding m.1‖^2/N) (‖eisEmbedding m.2‖^2/N)) := by
  apply summable_of_ne_finset_zero (s:= shellLatticeColumns W hW N hN ×ˢ shellLatticeColumns W hW N hN)
  grind [shell_lattice_support]
