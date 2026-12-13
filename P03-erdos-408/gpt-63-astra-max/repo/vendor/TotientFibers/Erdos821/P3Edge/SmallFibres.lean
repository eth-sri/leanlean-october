module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Erdos821.Leaves.Damped
public import Erdos821.S2.MemoryEdge
public import Erdos821.Leaves.Arith
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Erdos821.Leaves.OrphanExp

@[expose] public noncomputable section

namespace Erdos821.P3Edge

section
attribute [local instance] Classical.propDecidable

section
variable (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1)
include hrho0 hrho1

lemma pow_mul_rho_bound_aux (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, (z : ℝ) ^ A * rho ^ z ≤ C := by
  classical
  have hlog : Real.log rho < 0 := by
    simpa using (Real.log_lt_log hrho0 hrho1)
  let δ := -Real.log rho / 2
  have hδ : 0 < δ := by
    unfold δ
    linarith
  let e1 := Real.exp 1
  have he1 : 1 < e1 := by
    have h := Real.add_one_le_exp 1
    norm_num at h
    linarith
  have he1pos := lt_trans zero_lt_one he1
  let C0 := (A / (e1 * δ)) ^ A
  have hC0pos : 0 < C0 := by
    unfold C0
    apply pow_pos
    apply div_pos
    · positivity
    · positivity
  have key : ∀ z : ℕ, (z : ℝ) ^ A ≤ C0 * Real.exp (δ * z) := by
    intro z
    have hy : δ * z / (A : ℝ) ≤ Real.exp (δ * z / A - 1) := by
      have h := Real.add_one_le_exp <| δ * (z : ℝ) / A - 1
      rw [show δ * (z : ℝ) / (A : ℝ) - 1 + 1 = δ * z / (A : ℝ) by ring_nf] at h
      exact h
    rw [show Real.exp (δ * (z : ℝ) / (A : ℝ) - 1) = Real.exp (δ * z / (A : ℝ)) / e1 by
      rw [Real.exp_sub]] at hy
    have hApos : (0:ℝ) < (A : ℝ) := Nat.cast_pos.mpr <| Nat.lt_of_lt_of_le zero_lt_one hA
    have hz_le : (z : ℝ) ≤ A / (e1 * δ) * Real.exp (δ * z / (A : ℝ)) := by
      have h1 : (A : ℝ) / δ * (δ * (z : ℝ) / (A : ℝ)) ≤ (A : ℝ) / δ * (Real.exp (δ * z / (A : ℝ)) / e1) := by
        apply mul_le_mul_of_nonneg_left hy
        apply div_nonneg hApos.le hδ.le
      have lhs : (A : ℝ) / δ * (δ * (z : ℝ) / (A : ℝ)) = (z : ℝ) := by
        field_simp
      have rhs : (A : ℝ) / δ * (Real.exp (δ * z / (A : ℝ)) / e1) = A / (e1 * δ) * Real.exp (δ * z / (A : ℝ)) := by
        field_simp
      rw [lhs, rhs] at h1
      exact h1
    have hC_nonneg : (0:ℝ) ≤ A / (e1 * δ) * Real.exp (δ * (z : ℝ) / (A : ℝ)) := by
      apply mul_nonneg
      · apply div_nonneg hApos.le <| mul_nonneg he1pos.le hδ.le
      · positivity
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le A
    have hexpA : (A / (e1 * δ) * Real.exp (δ * (z : ℝ) / (A : ℝ))) ^ A =
        C0 * Real.exp (δ * (z : ℝ)) := by
      unfold C0
      rw [mul_pow]
      congr 1
      have h2 := Real.exp_nat_mul (δ * (z : ℝ) / (A : ℝ)) A
      rw [show (A : ℝ) * (δ * (z : ℝ) / (A : ℝ)) = δ * (z : ℝ) by
        field_simp] at h2
      exact h2.symm
    rw [hexpA] at hpow
    exact hpow
  have rho_eq : ∀ z : ℕ, rho ^ z = Real.exp (Real.log rho * (z : ℝ)) := by
    intro z
    have h1 : rho ^ (z : ℝ) = Real.exp (Real.log rho * (z : ℝ)) := Real.rpow_def_of_pos hrho0 _
    rw [Real.rpow_natCast rho z] at h1
    -- h1 : rho^z (Nat pow, via rpow_natCast? Actually h2 says rpow = Nat pow, so rw h2 at h1 replaces rpow with Nat pow? Wait h1 LHS is rpow, h2 LHS is rpow, RHS Nat pow. rw h2 at h1 replaces rpow in h1 with Nat pow, giving Nat pow = exp. Good.
    exact h1
  -- Combine: z^A * rho^z ≤ C0 * exp(δz) * exp(log rho * z) = C0 * exp((δ+log rho)z) = C0 * exp(log rho/2 * z) ≤ C0
  refine ⟨C0, hC0pos, fun z => ?_⟩
  have hz := key z
  calc _
      = (z : ℝ) ^ A * Real.exp (Real.log rho * z) := by rw [rho_eq z]
    _ ≤ C0 * Real.exp (δ * z) * Real.exp (Real.log rho * z) := by
        apply mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    _ = C0 * (Real.exp (δ * z) * Real.exp (Real.log rho * z)) := by ring_nf
    _ = C0 * Real.exp ((δ + Real.log rho) * z) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
    _ ≤ C0 * 1 := by
        apply mul_le_mul_of_nonneg_left _ hC0pos.le
        -- exp((δ+log rho)z) ≤ 1 since (δ+log rho) = log rho/2 <0 and z≥0 => exponent ≤0
        have hexp_nonpos : (δ + Real.log rho) * (z : ℝ) ≤ 0 := by
          rw [show δ + Real.log rho = Real.log rho / 2 by
            unfold δ
            ring_nf]
          apply mul_nonpos_of_nonpos_of_nonneg
          · linarith
          · exact Nat.cast_nonneg _
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr hexp_nonpos
    _ = C0 := by ring_nf

lemma pow_mul_rho_bound (Amax : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (_ : a ≤ Amax) (z : ℕ), (z : ℝ) ^ a * rho ^ z ≤ C := by
  classical
  -- Handle a=0 separately (1*rho^z ≤1), and a≥1 via aux with A=a (need uniform C over a≤Amax)
  -- Since Amax finite, take max over a≤Amax of individual bounds.
  -- For each a, get C_a; then take max +1 to ensure positivity and uniform.
  -- To avoid max over many, use bound with A=Amax: z^a ≤ max(1, z^Amax)? Since a≤Amax.
  -- Simpler: prove uniform bound via Amax directly: z^a ≤ 1 + z^Amax? Since for z≥1, z^a ≤ z^Amax; for z=0, 0^a ≤1? Need careful for a=0 (0^0=1).
  -- Use: z^a ≤ 1 + z^Amax for all z,a≤Amax? Check: If z=0, LHS is 0^a (0 if a>0, 1 if a=0) ≤1 ≤1+z^Amax. Good. If z≥1, z^a ≤ z^Amax (since a≤Amax and z≥1, monotonic). So z^a ≤ z^Amax ≤1+z^Amax. Good. Then z^a*rho^z ≤ (1+z^Amax)*rho^z = rho^z + z^Amax*rho^z ≤1 + C_Amax (since rho^z≤1 and second term bounded by aux). Good!
  -- Need aux bound for Amax (if Amax≥1; if Amax=0, then a=0 only, bound by 1).
  by_cases hMax : Amax = 0
  · subst hMax
    refine ⟨1, zero_lt_one, fun a ha z => ?_⟩
    have ha0 := Nat.le_zero.mp ha
    subst ha0
    simp
    -- 1*rho^z ≤1 since rho^z ≤1 (as 0<rho≤1? Actually rho<1, rho^z ≤1)
    simpa using (pow_le_one₀ hrho0.le hrho1.le)
  · -- Amax ≥1
    obtain ⟨Cmax, hCmax_pos, hCmax⟩ := pow_mul_rho_bound_aux rho hrho0 hrho1 Amax <| Nat.one_le_iff_ne_zero.mpr hMax
    refine ⟨1 + Cmax, by linarith, fun a ha z => ?_⟩
    have hz_a_le : (z : ℝ) ^ a ≤ 1 + (z : ℝ) ^ Amax := by
      by_cases hz0 : (z : ℝ) = 0
      · -- z=0: LHS is 0^a (0 or 1) ≤1 ≤1+...
        have h0a : (z : ℝ) ^ a ≤ (1:ℝ) := by
          rw [hz0]
          exact pow_le_one₀ le_rfl zero_le_one
        have hnonneg : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
          -- Actually z=0 here, but still nonneg; use generic nonneg with hz0? No, (z:ℝ)=0, so (z)^Amax ≥0 via pow_nonneg of 0? Still holds via Nat.cast_nonneg? Wait (z:ℝ)=0, but pow_nonneg needs 0≤base, which holds since base=0 (via hz0? Actually base is (z:ℝ)=0, 0≤0 true). Use le_of_eq hz0.symm? Simpler: exact pow_nonneg _ _ with base nonneg via le_of_eq? Let's just use positivity of 1+...: 1+... ≥1 ≥0^a? Actually h0a gives ≤1, and 1 ≤1+... since ...≥0? Need ...≥0 to get 1 ≤1+... . ... = (z)^Amax ≥0 (since base≥0? Base is (z:ℝ), which could be 0, still ≥0? Since (z:ℝ)≥0 always via Nat.cast_nonneg, even if =0, still ≥0. Good, so ...≥0 via pow_nonneg of Nat.cast_nonneg, independent of hz0. Good.
        linarith
      · -- z≠0, so z≥1 as Nat? Actually (z:ℝ)≠0 => z≠0 => z≥1 => (z:ℝ)≥1
        have hz_ge : (1:ℝ) ≤ (z : ℝ) := by
          exact Nat.one_le_cast.mpr <| Nat.one_le_iff_ne_zero.mpr fun h => hz0 <| by simp [h]
        have hpow_le := pow_le_pow_right₀ hz_ge ha
        linarith
    calc _
        ≤ (1 + (z : ℝ) ^ Amax) * rho ^ z := by
          apply mul_le_mul_of_nonneg_right hz_a_le <| pow_nonneg hrho0.le _
      _ = rho ^ z + (z : ℝ) ^ Amax * rho ^ z := by ring_nf
    apply add_le_add (pow_le_one₀ hrho0.le hrho1.le) <| hCmax z

end

lemma descFactorial_le_pow (z a : ℕ) : ((z.descFactorial a : ℕ) : ℝ) ≤ (z : ℝ) ^ a := by
  have hcast : ((z.descFactorial a : ℕ) : ℝ) ≤ ((z ^ a : ℕ) : ℝ) := Nat.cast_le.mpr <| Nat.descFactorial_le_pow z a
  rwa [Nat.cast_pow] at hcast

/-- Ordered-retrieval counts against input damping, uniformly for `a ≤ Amax`.
This is `eq:promotion-count`: `(Z')_a ρ^{Z'-a}` is majorized by all maps
`Z'^a` times the same damping, and the supremum over all `Z'` is finite
independently of `J`. -/
lemma promo_allmaps_bound (rho : ℝ) (hrho0 : 0 < rho) (hrho1 : rho < 1) (Amax : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z' a : ℕ), a ≤ Amax →
      (Z' : ℝ) ^ a * rho ^ (Z' - a) ≤ C := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound rho hrho0 hrho1 Amax
  refine ⟨max (C₀ / rho ^ Amax) <| ((Amax : ℕ) : ℝ) ^ Amax, ?_, fun Z' a ha => ?_⟩
  · positivity
  · by_cases hZa : a ≤ Z'
    · have h1 := hC₀ a ha Z'
      have h2 :=
        pow_le_pow_of_le_one hrho0.le hrho1.le ha
      have h3 : (Z' : ℝ) ^ a * rho ^ Z' / rho ^ a ≤ C₀ / rho ^ Amax := by
        exact le_trans (div_le_div_of_nonneg_right h1 <| pow_nonneg hrho0.le _) <| by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hC₀pos.le
          exact inv_le_inv₀ (pow_pos hrho0 _) (pow_pos hrho0 _) |>.mpr h2
      have hN : (Z' : ℝ) ^ a * rho ^ (Z' - a)
          = (Z' : ℝ) ^ a * rho ^ Z' / rho ^ a := by
        have hpow : rho ^ Z' = rho ^ a * rho ^ (Z' - a) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hZa]
          rw [pow_add]
        rw [eq_div_iff <| pow_ne_zero _ <| ne_of_gt hrho0, hpow]
        ring
      rw [hN]
      exact le_trans h3 <| le_max_left _ _
    · push Not at hZa
      have hle := le_trans (le_of_lt hZa) ha
      rw [Nat.sub_eq_zero_of_le <| le_of_lt hZa, pow_zero, mul_one]
      have h1 : (Z' : ℝ) ^ a ≤ ((Amax : ℕ) : ℝ) ^ a :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) _
      have h2 : ((Amax : ℕ) : ℝ) ^ a ≤ ((Amax : ℕ) : ℝ) ^ Amax := by
        by_cases hA : Amax = 0
        · linarith
        · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA) ha
      bound

/-- Small fresh-label counts against `q` damping, uniformly in the
remaining-zero count. This is the small-group analogue of
`eq:promotion-count`, with fixed `ell` in place of `a ≤ ell+m`. -/
lemma small_count_damp (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (ell : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, ell ≤ Y →
      (Y : ℝ) ^ ell * q ^ (((Y - ell : ℕ) : ℝ) / 2) ≤ C := by
  classical
  have hsq0 := Real.sqrt_pos.mpr hq0
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound (Real.sqrt q) hsq0 (by
    have h := Real.sqrt_lt_sqrt hq0.le hq1
    simpa using h) ell
  refine ⟨C₀ / Real.sqrt q ^ ell, div_pos hC₀pos <| pow_pos hsq0 _, fun Y hY => ?_⟩
  have hsq :=
    Erdos821.GraphLemmas.sqrt_pow_eq q hq0 <| Y - ell
  have hpow : Real.sqrt q ^ (Y - ell) * Real.sqrt q ^ ell
      = Real.sqrt q ^ Y := by
    trans Real.sqrt q ^ (Y - ell + ell)
    · rw [pow_add]
    · rw [Nat.sub_add_cancel hY]
  have hfin : (Y : ℝ) ^ ell * Real.sqrt q ^ (Y - ell) ≤ C₀ / Real.sqrt q ^ ell := by
    rw [le_div_iff₀ <| pow_pos hsq0 _]
    have heq : (Y : ℝ) ^ ell * Real.sqrt q ^ (Y - ell) * Real.sqrt q ^ ell
        = (Y : ℝ) ^ ell * Real.sqrt q ^ Y := by
      trans (Y : ℝ) ^ ell * (Real.sqrt q ^ (Y - ell) * Real.sqrt q ^ ell)
      · ring
      · rw [hpow]
    rw [heq]
    exact hC₀ ell (le_refl _) Y
  grind

open Erdos821.Blueprint.Graph

-- Small physical states have at least M zeros per small group.
lemma small_zeros_ge (P : PrimeGroups) {M : ℕ} (y : P.SmallResidues) (a : P.Labels M)
    (hphys : P.smallPhysical y a) (g : P.SmallGroup) :
    M ≤ ((Finset.univ.filter (y g · = 0)).card) := by
  classical
  -- a g.val : Fin M → Prime, injective with y=0
  obtain ⟨hinj, hzero⟩ := hphys g
  -- Range of a is subset of zeros, card range = M (since injective, Fintype Fin M)
  have hsub : Finset.image (a g.val) Finset.univ ⊆ Finset.univ.filter (y g · = 0) := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hzero i
  have hcard_range : (Finset.image (a g.val) Finset.univ).card = M := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  exact le_of_eq_of_le hcard_range.symm
    <| Finset.card_le_card hsub

end

section
open Erdos821.Blueprint.Graph
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {J m : ℕ}

section
variable (ν : Pattern P J F.ell m)

/-- Non-shared slots fit in `t_g = ell + changed`. -/
lemma nonshared_card_le (g : P.Group) :
    (Finset.univ.filter (¬ ν.shared g ·)).card
      ≤ ν.t g := by
  classical
  have hslot_inj : Function.Injective ν.slot := by
    intro a b h
    have hval : (ν.slot a).val = (ν.slot b).val := congrArg Fin.val h
    exact Fin.ext hval
  have himg_card : (((Finset.univ \ ν.changed g).map
      ⟨ν.slot, hslot_inj⟩)).card = J - (ν.changed g).card := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset <| Finset.subset_univ _,
      Finset.card_univ, Fintype.card_fin]
  have hsub : ((Finset.univ \ ν.changed g).map
      ⟨ν.slot, hslot_inj⟩) ⊆
      Finset.univ.filter (ν.shared g) := by
    intro i hi
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, rfl, hj⟩
  have hcard := Finset.card_le_card hsub
  rw [himg_card] at hcard
  have htot : (Finset.univ.filter (¬ ν.shared g ·)).card +
      (Finset.univ.filter <| ν.shared g).card
      = J + F.ell := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin <| J + F.ell))) <| ν.shared g
    rw [Finset.card_univ, Fintype.card_fin] at h
    linarith
  unfold Pattern.t
  omega

lemma prom_card_le (g : P.BigGroup)
    (B : Finset <| Fin <| J + F.ell) (hB : ∀ i ∈ B, ¬ ν.shared g.val i) :
    B.card ≤ F.ell + m := by
  have h1 : B.card ≤ (Finset.univ.filter
    (¬ ν.shared g.val ·)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hB i hi
  have h2 := nonshared_card_le ν g.val
  have h3 := ν.bound g.val
  unfold Pattern.t at h2
  omega

/-- Transfer subset pairs live in a `J`-independent powerset. -/
lemma transfer_pairs_card_le (g : P.BigGroup) :
    ((Finset.univ.filter (¬ ν.shared g.val ·)).powerset ×ˢ
      (Finset.univ.filter (¬ ν.shared g.val ·)).powerset).card
      ≤ 4 ^ (F.ell + m) := by
  have htg : (Finset.univ.filter
      (¬ ν.shared g.val ·)).card ≤ F.ell + m := by
    have h2 := nonshared_card_le ν g.val
    have h3 : (ν.changed g.val).card ≤ m := ν.bound g.val
    unfold Pattern.t at h2
    omega
  calc _ ≤ 2 ^ (F.ell + m) * 2 ^ (F.ell + m) :=
      le_of_eq_of_le (by
        simp) <| Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) htg)
          <| pow_le_pow_right₀ (by norm_num) htg
    _ = _ := Eq.trans (mul_pow (2:Nat) 2 <| F.ell+m).symm rfl

end

/-- Promotion coefficients are bounded via `vMin`, uniformly for `a ≤ ell+m`. -/
lemma Vinv_pow_le (hv : 0 < F.vMin) (V : ℝ) (hV : F.vMin ≤ V)
    (a : ℕ) (ha : a ≤ F.ell + m) :
    V ^ (-(a : ℤ)) ≤ max 1 (F.vMin⁻¹ ^ (F.ell + m)) :=
  Erdos821.GraphLemmas.vinv_bound F.vMin V hv hV a (F.ell + m) ha

end

section
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable

lemma smallDamping_le_one {P : PrimeGroups} {F : FixedData} {J : ℕ}
    (y : P.SmallResidues) (a : P.Labels <| J + F.ell)
    (hphys : P.smallPhysical y a) :
    smallDamping F J y ≤ 1 := by
  classical
  unfold smallDamping
  -- Exponent in definition is ((omega:ℝ) - (↑J+↑ell)*↑card)/2 (with separate casts, as elaborated for ℝ ops)
  -- Prove it nonneg.
  have hexp_nonneg : (0:ℝ) ≤ ((smallOmega y : ℝ) - ((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ)) / 2 := by
    have hge : ((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ) ≤ (smallOmega y : ℝ) := by
      have h1 : ∀ g : P.SmallGroup, ((J : ℝ) + (F.ell : ℝ)) ≤
          ((Finset.univ.filter (y g · = 0)).card : ℝ) := by
        intro g
        rw [← show ((J + F.ell : ℕ) : ℝ) = (J : ℝ) + (F.ell : ℝ) by
          push_cast
          ring_nf]
        exact Nat.cast_le.mpr <| small_zeros_ge P y a hphys g
      have hsum : ∑ _g : P.SmallGroup, ((J : ℝ) + (F.ell : ℝ)) ≤ ∑ g : P.SmallGroup,
          ((Finset.univ.filter (y g · = 0)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro g _
        exact h1 g
      have lhs_eq : ∑ _g : P.SmallGroup, ((J : ℝ) + (F.ell : ℝ))
          = ((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have rhs_eq : ∑ g : P.SmallGroup,
          ((Finset.univ.filter (y g · = 0)).card : ℝ)
          = (smallOmega y : ℝ) := by
        unfold smallOmega
        rw [Nat.cast_sum]
      rw [lhs_eq, rhs_eq] at hsum
      exact hsum
    linarith
  -- Need to match exponent form in goal (which uses separate casts as in definition, same as hexp_nonneg)
  -- smallDamping unfolds to F.q ^ (((omega:ℝ) - (↑J+↑ell)*↑card)/2) (with separate casts), same as hexp_nonneg. Good!
  exact Real.rpow_le_one F.q_pos.le F.q_lt.le hexp_nonneg

end
open Erdos821.Blueprint.Graph Erdos821.S2Core
attribute [local instance] Classical.propDecidable
variable {F : FixedData} {P : PrimeGroups} {g : P.Group}

section
variable (J ell : ℕ) (y : (p : P.Prime g) → ZMod p.val) (d : Fin J → P.Prime g)

def smallPrefixFibre : Finset (Fin (J + ell) → P.Prime g) :=
  Finset.univ.filter fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j : Fin J, a (Fin.castAdd ell j) = d j

theorem smallPrefixFibre_nonempty (h : smallPrefixFibre J ell y d |>.Nonempty) :
    Function.Injective d ∧ (∀ j, y (d j) = 0) ∧
      J + ell ≤ (Finset.univ.filter (y · = 0)).card := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨hinj, hzero, hprefix⟩ := Finset.mem_filter.mp ha |>.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    grind
  · intro j
    rw [← hprefix j]
    exact hzero _
  · rw [← show (Finset.univ.image a).card = J + ell by
        rw [Finset.card_image_of_injective _ hinj]
        simp]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩

theorem smallPrefixFibre_card (hd : Function.Injective d) (hy : ∀ j, y (d j) = 0) :
    (smallPrefixFibre J ell y d).card ≤
      ((Finset.univ.filter (y · = 0)).card - J).descFactorial ell := by
  classical
  let Z := Finset.univ.filter (y · = 0)
  let D := Finset.univ.image d
  let B := Z \ D
  have hDZ : D ⊆ Z := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩
  have hB : B.card = Z.card - J := by
    rw [Finset.card_sdiff_of_subset hDZ, show D.card = J by
      rw [Finset.card_image_of_injective _ hd]
      simp]
  let suffix : {a // a ∈ smallPrefixFibre J ell y d} → (Fin ell ↪ {p // p ∈ B}) :=
    fun a => {
      toFun := fun i => ⟨a.val <| Fin.natAdd J i, by
        obtain ⟨ha, hzero, hprefix⟩ := Finset.mem_filter.mp a.property |>.2
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
        intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        have hv := congrArg Fin.val <| ha <| hprefix j |>.trans hj
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega⟩
      inj' := by
        intro i j hij
        obtain ⟨ha, _, _⟩ := Finset.mem_filter.mp a.property |>.2
        have hh := ha <| congrArg Subtype.val hij
        apply Fin.ext
        have hv := congrArg Fin.val hh
        simp only [Fin.val_natAdd] at hv
        omega
    }
  have hinj : Function.Injective suffix := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have ha := (Finset.mem_filter.mp a.property |>.2).2.2 j
      exact ha.trans ((Finset.mem_filter.mp b.property |>.2).2.2 j).symm
    · exact congrArg Subtype.val <| congrArg (fun f : Fin ell ↪ {p // p ∈ B} => f j) hab
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hB] using (Fintype.card_le_of_injective suffix hinj)

end

/-- Per-small-group damped weight. -/
def smallGroupWeight (F : FixedData) (J : ℕ) (g : P.SmallGroup)
    (y : (p : P.Prime g.val) → ZMod p.val) : ℝ :=
  P.V g.val ^ (-(F.ell : ℤ)) *
    F.q ^ (((Finset.univ.filter (fun p : P.Prime g.val => y p = 0) |>.card : ℝ) -
      ((J : ℝ) + (F.ell : ℝ))) / 2)

lemma smallGroupWeight_nonneg (F : FixedData) (J : ℕ) (g : P.SmallGroup)
    (hV : 0 < P.V g.val) (y : (p : P.Prime g.val) → ZMod p.val) :
    0 ≤ smallGroupWeight F J g y := by
  exact mul_nonneg (zpow_nonneg hV.le _) <| Real.rpow_nonneg F.q_pos.le _

/-- The product of `smallGroupWeight` over all small groups equals
`smallTargetFactor F * smallDamping F J y`. -/
lemma prod_smallGroupWeight_eq (F : FixedData) (J : ℕ) (y : P.SmallResidues) :
    (∏ g : P.SmallGroup, smallGroupWeight F J g (y g)) =
      smallTargetFactor (P := P) F * smallDamping F J y := by
  unfold smallGroupWeight smallTargetFactor smallDamping smallOmega
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos F.q_pos]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Nat.cast_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Unconditional bound on the small-group fiber sum for one small group `g`. -/
lemma smallPrefixFibre_sum_le (F : FixedData) (J m : ℕ) (Csmall0 : ℝ)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ (((Y - F.ell : ℕ) : ℝ) / 2) ≤ Csmall0)
    (g : P.SmallGroup) (hVlo : F.vMin ≤ P.V g.val)
    (y : (p : P.Prime g.val) → ZMod p.val) (d : Fin J → P.Prime g.val) :
    (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) ≤
      max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := by
  classical
  have hsum : (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) =
      (smallPrefixFibre J F.ell y d |>.card : ℝ) * smallGroupWeight F J g y := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  rcases Finset.eq_empty_or_nonempty <| smallPrefixFibre J F.ell y d with hemp | hne
  · simp [*]
  · obtain ⟨hd, hy, hZ⟩ := smallPrefixFibre_nonempty J F.ell y d hne
    set Z := (Finset.univ.filter (y · = 0)).card
    have hcard_R :=
      le_trans (Nat.cast_le.mpr <| smallPrefixFibre_card J F.ell y d hd hy)
        <| descFactorial_le_pow (Z - J) F.ell
    have hY : F.ell ≤ Z - J := by omega
    have hexp_eq : ((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2 =
        ((Z - J - F.ell : ℕ) : ℝ) / 2 := by
      rw [Nat.sub_sub Z J F.ell, Nat.cast_sub hZ, Nat.cast_add]
    have hVpos := lt_of_lt_of_le F.vMin_pos hVlo
    have hVinv : P.V g.val ^ (-(F.ell : ℤ)) ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) :=
      Vinv_pow_le F.vMin_pos (P.V g.val) hVlo F.ell <| Nat.le_add_right _ _
    have hdamp : ((Z - J : ℕ) : ℝ) ^ F.ell *
        F.q ^ (((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2) ≤ Csmall0 := by
      rw [hexp_eq]
      exact hCsmall0 (Z - J) hY
    calc _ ≤ P.V g.val ^ (-(F.ell : ℤ)) *
          (((Z - J : ℕ) : ℝ) ^ F.ell *
            F.q ^ (((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2)) :=
        le_of_le_of_eq (mul_le_mul_of_nonneg_right hcard_R <| smallGroupWeight_nonneg F J g hVpos y) <| by
          unfold smallGroupWeight
          ring
      _ ≤ _ := by
          apply mul_le_mul hVinv hdamp
          · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) <| Real.rpow_nonneg F.q_pos.le _
          positivity
      _ ≤ _ := le_max_right _ _

end Erdos821.P3Edge
