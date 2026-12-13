module

public import ThreeSumApsp.Programs.Sec4.Theorem30.Memory
public import ThreeSumApsp.Sec2.Theorem5.WordSize

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

theorem length_dsTries_roots (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    (dsTries p t hmL X Y).roots.length = p.nB * p.nB := by
  rw [dsTries, length_roots_allTries, length_tileList]

theorem length_dsTries_le (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    (dsTries p t hmL X Y).cells.length ≤ trieCap p t := by
  have := length_allTries_le p.L p.m t (tileList p.nB (encRow p hmL X) (encCol p hmL Y))
  rwa [length_tileList] at this

theorem Lim30.pow_le {lim : Limits} {p : Sec2.Par} {t b0 : ℕ} {U : ℤ} (h : Lim30 lim p t b0 U) :
    (10 : ℤ) ^ p.L ≤ lim.word :=
  le_trans (by push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)) h.pow

theorem abs_enc_le {p : Sec2.Par} (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (β β' : ℕ) :
    (∀ τ, |encRow p hmL X β τ| ≤ 7 ^ p.L * U) ∧ ∀ τ, |encCol p hmL Y β' τ| ≤ 7 ^ p.L * U :=
  ⟨abs_encodingL_le (abs_bandArrayL_le (stdLayout hmL) hU hX β),
   abs_encodingR_le (abs_bandArrayR_le (stdLayout hmL) hU hY β')⟩

end Light.Sec4
