module

public import OAI.NumberTheory.DirichletL.Inversion.InitialPhysicalMeasure

public section

namespace OAI

open scoped SchwartzMap

namespace SevenEighths.InverseInitialRetainedSupport

open ConcretePrimeRowBridge InverseInitialArithmetic InverseInitialPhysicalMeasure SecondPassArithmetic

local notation "O"=>ActualEisensteinCubic.O

variable {ι:Type*}[DecidableEq ι](p:ι→O)(hp:∀i,p i≠0)
  [∀i,(Ideal.span {p i}).IsMaximal]
  (hcop:Pairwise (Function.onFun IsCoprime (fun i=>Ideal.span {p i})))
  (hg:∀i,goodLambda∉Ideal.span {p i})

variable (hpr : ∀i,goodLambda^2∣p i-1) (Ψ : O→*ℂ) (j : O) (σ : Finset ι→ℂ) (W₁ W₂ : ℝ→ℂ) (Φ : 𝓢(ℝ,ℂ)) (Z D m b : ℝ) (hZ : 0<Z) (hs₁ : Function.support W₁⊆Set.Iic b) (hs₂ : Function.support W₂⊆Set.Iic b) (x : Point ι) (hx : Valid x) (ρ : SecondRayIndex) (hne : physicalTerm p hp hcop hg Ψ j σ W₁ W₂ Φ Z D m x ρ≠0)
include hpr Ψ j σ W₁ W₂ Φ m hZ hs₁ hs₂ hx ρ hne

theorem live_whole_columns:
    coordinates p x 0*coordinates p x 2*coordinates p x 4≤b*Z^D ∧
    coordinates p x 0*coordinates p x 2*coordinates p x 5≤b*Z^D := by
  obtain ⟨h₁,h₂⟩:=show W₁ (coordinates p x 0*coordinates p x 2*coordinates p x 4/Z^D)≠0 ∧ W₂ (coordinates p x 0*coordinates p x 2*coordinates p x 5/Z^D)≠0 by
      rw [physicalTerm_extracted p hp hcop hg hpr Ψ j σ W₁ W₂ Φ Z D m x hx ρ] at hne
      have hk:= (mul_ne_zero_iff.mp hne).2
      exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1).1).2,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hk).1).2⟩
  exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hZ D)).mp (hs₁ h₁),
    (div_le_iff₀ (Real.rpow_pos_of_pos hZ D)).mp (hs₂ h₂)⟩

theorem live_ideal_caps:
    coordinates p x 0≤b*Z^D ∧ coordinates p x 1≤b*Z^D ∧
    coordinates p x 2≤b*Z^D ∧ coordinates p x 4≤b*Z^D ∧
    coordinates p x 5≤b*Z^D := by
  obtain ⟨h₁,h₂⟩:=live_whole_columns p hp hcop hg hpr Ψ j σ W₁ W₂ Φ
    Z D m b hZ hs₁ hs₂ x hx ρ hne
  obtain ⟨hC,hd,hs,hn₁,hn₂⟩:=show 1≤coordinates p x 0 ∧ 1≤coordinates p x 1 ∧ 1≤coordinates p x 2 ∧ 1≤coordinates p x 4 ∧ 1≤coordinates p x 5 by
      have hi (S:Finset ι):1≤((sourceIdeal p S).absNorm:ℝ):=by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (Ideal.absNorm_eq_zero_iff.not.mpr (sourceIdeal_ne_zero p hp S))
      exact ⟨hi _,hi _,hi _,hi _,hi _⟩
  have hpair:1≤coordinates p x 0*coordinates p x 2:=by nlinarith
  have hcp:coordinates p x 0≤coordinates p x 0*coordinates p x 2:=
    by nlinarith
  have hbig:coordinates p x 0*coordinates p x 2≤b*Z^D:=
    by nlinarith
  exact ⟨hcp.trans hbig,(show coordinates p x 1≤coordinates p x 0 by
      change ((sourceIdeal p x.divisor).absNorm:ℝ)≤(sourceIdeal p x.common).absNorm
      exact_mod_cast Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (sourceIdeal_ne_zero p hp _)))
        (map_dvd Ideal.absNorm (sourceIdeal_dvd p _ _ hx.divisor_subset))).trans (hcp.trans hbig),(show coordinates p x 2≤coordinates p x 0*coordinates p x 2 by nlinarith).trans hbig,
    (le_mul_of_one_le_left (by linarith) hpair).trans h₁,
    (le_mul_of_one_le_left (by linarith) hpair).trans h₂⟩
