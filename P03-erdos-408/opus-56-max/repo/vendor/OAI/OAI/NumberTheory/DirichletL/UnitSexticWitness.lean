module

public import OAI.NumberTheory.DirichletL.Foundation
public import OAI.NumberTheory.DirichletL.IdealEuler
public import Mathlib.NumberTheory.LSeries.PrimesInAP

public section

namespace OAI.SevenEighths.UnitSexticWitness

open ActualEisensteinCubic CanonicalRowCompletion CanonicalUnitEuler ConcreteTraceCRT

noncomputable section

local notation "lambda" => ConcretePrimeRowBridge.goodLambda

theorem exists_unit_witness (u : Oˣ) (hu : u ≠ 1)
    (S : Finset (Ideal O)) (B) :
    ∃ P : Ideal O, P.IsMaximal ∧ P ∉ S ∧ B < Ideal.absNorm P ∧
      lambda ∉ P ∧ ringChar (O ⧸ P) ≠ 2 ∧
      idealRowHom u.val P ≠ 0 ∧ idealRowHom u.val P ≠ 1 := by
  obtain ⟨P, hp, hs, hb, hm, hg, ho, he⟩ := show ∃ P : Ideal O, P.IsMaximal ∧ P ∉ S ∧ B < Ideal.absNorm P ∧ Ideal.absNorm P % 36 = 7 ∧ lambda ∉ P ∧ ringChar (O ⧸ P) ≠ 2 ∧ ∀ u : Oˣ, idealRowHom u.val P = eisEmbedding u.val by
      obtain ⟨p, hpB, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
        (max (max B 3) (S.sup Ideal.absNorm)) (q := 36) (a := 7) (by decide) (by decide)
      have hp36 : p % 36 = 7 := by simpa only [Nat.ModEq, Nat.reduceMod] using hmod
      obtain ⟨P, hmax, hn⟩ := show ∃ P : Ideal O, P.IsMaximal ∧ Ideal.absNorm P = p by
          have hmod : p % 3 = 1 := (by omega)
          have hc := ShortDraftHeckeBridge.split_count_of_mod_one hp hmod
          obtain ⟨P, hP⟩ := by exact Set.nonempty_of_ncard_ne_zero (by positivity)
          let : P.IsPrime := hP.1
          let : P.LiesOver (Ideal.span {(p : ℤ)}) := hP.2
          have hn := ShortDraftHeckeBridge.absNorm_split hp hmod P
          exact ⟨P, hP.1.isMaximal (show P ≠ 0 by grind), hn⟩
      let : P.IsMaximal := hmax
      have hg := show lambda ∉ P by
          intro hl
          have hd := Ideal.absNorm_dvd_absNorm_of_le
            ((Ideal.span_singleton_le_iff_mem P).mpr hl)
          rw [hn, show Ideal.absNorm (Ideal.span {lambda}) = 3 from CubicEisenstein.absNorm_span_lambda] at hd
          have := Nat.le_of_dvd (by decide) hd
          omega
      have hodd : ringChar (O ⧸ P) ≠ 2 := by
        rw [show ringChar (O ⧸ P) = p by
            let : Fintype (O ⧸ P) := Fintype.ofFinite _
            let : Fact p.Prime := ⟨hp⟩
            let : CharP (O ⧸ P) p := charP_of_card_eq_prime (by
                rwa [← Nat.card_eq_fintype_card])
            exact ringChar.eq (O ⧸ P) p]
        omega
      refine ⟨P, hmax, ?_, ?_, hn ▸ hp36, hg, hodd, by
          intro u
          rw [idealRowHom_prime _ P hg, actualSextic_unit_euler P hg hodd, show Nat.card (O ⧸ P) = Ideal.absNorm P by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]]
          have he := pow_eq_pow_of_modEq (show (Ideal.absNorm P - 1) / 6 ≡ 1 [MOD 6] by
              dsimp [Nat.ModEq]
              omega) (unit_pow_six u)
          grind⟩
      · intro hPS
        have hle := Finset.le_sup (f := Ideal.absNorm) hPS
        grind
      · omega
  refine ⟨P, hp, hs, hb, hg, ho, ?_, ?_⟩
  · rw [he u]
    intro hz
    exact Units.ne_zero u (eisEmbedding_injective (by simpa using hz))
  · rw [he u]
    intro hh
    apply hu
    apply Units.ext
    exact eisEmbedding_injective (by simpa using hh)
