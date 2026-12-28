module

public import OAI.NumberTheory.DirichletL.Moments.WholeDivisorShell
public import OAI.NumberTheory.DirichletL.Moments.DivisorBoundary

public section

namespace OAI

open Filter

namespace SevenEighths.CenteredMomentMobiusHarmonicMass

open CenteredMomentWholeDivisorShell CenteredMomentSectorLocalization CenteredMomentDivisorBoundary UniqueFactorizationMonoid

local notation "O" => ActualEisensteinCubic.O

theorem full_mass_subpower (B δ:ℝ) (hB:0≤B) (hδ:0<δ) :
    ∃C:ℝ,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Ds:Finset (Ideal O),
      (∀D∈Ds,(moebius D:ℂ)≠0 → Ideal.absNorm D ≤Z^B) →
      ∑D∈Ds,‖(moebius D:ℂ)‖/ Ideal.absNorm D ≤C*Z^δ := by
  obtain ⟨C,hC,hbound⟩:=selected_card_subpower B δ hB hδ
  refine ⟨256*C,by positivity,?_⟩
  filter_upwards [hbound] with Z hZ
  refine ⟨hZ.1,?_⟩
  intro Ds hn
  have he:=sum_norm_moebius_shells Ds (fun D=>1/ Ideal.absNorm D)
  simp only [mul_one_div] at he
  rw [he]
  calc
    _≤_:=Finset.sum_le_sum (fun n hn=>by
        have ht := (selected_scale_bounds Ds (∑D∈Ds, Ideal.absNorm D)
            (fun D hD _=>Finset.single_le_sum (fun D _=>Nat.cast_nonneg _) hD) n hn).1
        have htp := zero_lt_one.trans_le ht
        calc
          _≤_:=by
            apply Finset.sum_le_sum
            intro D hd
            exact div_le_div₀ (by norm_num) (moebius_norm_le_one D) htp ((shell_member_data Ds n D hd).2.2.2.2.1)
          _=_:=by simp [div_eq_mul_inv]
          _≤256:=(div_le_iff₀ htp).mpr (divisor_dyad_card (shell Ds n) (dyadicScale n) ht
                (fun D hd=>(shell_member_data Ds n D hd).2.2.2.1)
                (fun D hd=>(shell_member_data Ds n D hd).2.2.2.2.2)))
    _=_:=by simp
    _≤ C*Z^δ *256:=mul_le_mul_of_nonneg_right (hZ.2 Ds hn) (by norm_num)
    _=_:=by ring
