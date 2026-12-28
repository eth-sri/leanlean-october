module

public import OAI.NumberTheory.DirichletL.Hecke.DyadicBuffered

public section

namespace OAI

open Complex

namespace SevenEighths.HeckeDyadic

theorem norm_four_sides (A B C D) :
    ‖A+I*(B-C)+D‖≤‖A‖+‖B‖+‖C‖+‖D‖ := by
  have h₂ := norm_add_le A (I*(B-C))
  simp only [norm_mul,norm_I,one_mul] at h₂
  linarith [norm_add_le (A+I*(B-C)) D, norm_sub_le B C]
