module

public import OAI.NumberTheory.DirichletL.Moments.MobiusRegroup
public import OAI.NumberTheory.DirichletL.Moments.DyadicCount

@[expose] public noncomputable section

namespace OAI

open Filter

open scoped Classical

namespace SevenEighths.CenteredMomentWholeDivisorShell

open UniqueFactorizationMonoid CenteredMomentDyadicCount CenteredMomentSectorLocalization

local notation "O" => ActualEisensteinCubic.O

section
variable (D : Ideal O)

lemma moebius_norm_le_one : ‖(moebius D:ℂ)‖≤1 := by
  by_cases hD : Squarefree D
  · simp only [hD.moebius_eq,Int.cast_pow,Int.cast_neg,Int.cast_one,norm_pow,norm_neg,norm_one,one_pow,le_refl]
  · simp only [moebius_of_not_squarefree hD,Int.cast_zero,norm_zero,zero_le_one]

lemma squarefree_of_moebius_ne_zero (hD : (moebius D:ℂ)≠0) : Squarefree D := by
  by_contra hn
  exact hD (by rw [moebius_of_not_squarefree hn,Int.cast_zero])

end

section
variable (Ds : Finset (Ideal O))

def live  := Ds.filter (fun D=>(moebius D:ℂ)≠0)

section
variable (D : Ideal O)

lemma mem_live :
    D∈live Ds ↔ D∈Ds ∧ (moebius D:ℂ)≠0 := Finset.mem_filter

lemma live_squarefree (hD : D∈live Ds) : Squarefree D :=
  squarefree_of_moebius_ne_zero D ((mem_live Ds D).mp hD).2

end

theorem sum_norm_moebius_live (f : Ideal O→ℝ) :
    ∑D∈Ds,‖(moebius D:ℂ)‖*f D =∑D∈live Ds,‖(moebius D:ℂ)‖*f D := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro D hD hn
  rw [show (moebius D:ℂ)=0 by grind,norm_zero,zero_mul]

end

def normKey (D : Ideal O)  := ⌊Real.logb 2 D.absNorm ⌋

section
variable (Ds : Finset (Ideal O))

def shell (n)  := (live Ds).filter (fun D=>normKey D=n)

def selectedShells  := (live Ds).image normKey

end

lemma normKey_eq_iff (D) (hD : D≠0) (n) :
    normKey D=n ↔ dyadicScale n≤ D.absNorm ∧ D.absNorm <2*dyadicScale n := by
  have hn : 0<(D.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hD)
  have hl := Real.logb_le_logb (by norm_num : (1:ℝ)<2) (dyadicScale_pos n) hn
  have hu := Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) hn (dyadicScale_pos (n+1))
  simp only [logb_dyadicScale,Int.cast_add,Int.cast_one] at hl hu
  rw [normKey,Int.floor_eq_iff,←hl,←dyadicScale_add,←hu]

section
variable (Ds : Finset (Ideal O))

theorem sum_norm_moebius_shells (f : Ideal O→ℝ) :
    ∑D∈Ds,‖(moebius D:ℂ)‖*f D =
      ∑n∈selectedShells Ds,∑D∈shell Ds n,‖(moebius D:ℂ)‖*f D := by
  rw [sum_norm_moebius_live]
  exact (Finset.sum_fiberwise_of_maps_to (fun D hD=>Finset.mem_image.mpr ⟨D,hD,rfl⟩) _).symm

lemma selected_scale_bounds (Y : ℝ)
    (hY : ∀D∈Ds,(moebius D:ℂ)≠0 → D.absNorm ≤Y)
    (n) (hn : n∈selectedShells Ds) :
    1≤dyadicScale n ∧ dyadicScale n≤Y := by
  obtain ⟨D,hD,rfl⟩:=Finset.mem_image.mp hn
  have hd:=live_squarefree Ds D hD
  have hkey : 0≤normKey D := Int.floor_nonneg.mpr
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (live_squarefree Ds D hD).ne_zero)))
  exact ⟨by
      simpa only [dyadicScale,zpow_zero] using
        zpow_le_zpow_right₀ (by norm_num) hkey,((normKey_eq_iff D hd.ne_zero _).mp rfl).1.trans
    (hY D ((mem_live Ds D).mp hD).1 ((mem_live Ds D).mp hD).2)⟩

end

theorem selected_card_subpower (B δ : ℝ) (hB : 0≤B) (hδ : 0<δ) :
    ∃C,0<C ∧ ∀ᶠZ:ℝ in atTop,1<Z ∧ ∀Ds,
      (∀D∈Ds,(moebius D:ℂ)≠0 → D.absNorm ≤Z^B) →
      (selectedShells Ds).card ≤C*Z^δ := by
  let C:=2*(3+B/Real.log 2)
  have hC : 0<C := by
    positivity
  have ht:=(isLittleO_log_rpow_rpow_atTop 1 hδ).bound (by norm_num : (0:ℝ)<1)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,eventually_ge_atTop (Real.exp 1)] with Z ht hZ
  have hz : 1<Z := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hZ
  have hl : 1≤Real.log Z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hZ
  have hp : Real.log Z≤Z^δ := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤Real.log Z),
      abs_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hz).le _),one_mul] using ht
  refine ⟨hz,?_⟩
  intro Ds hb
  apply (show ((selectedShells Ds).card:ℝ)≤(3+B/Real.log 2)*(1+Real.log Z) by
      have hZ := hz.le
      have hY := Real.one_le_rpow hZ hB
      exact (show ((selectedShells Ds).card:ℝ)≤(indices 1 (Z^B)).card by exact_mod_cast Finset.card_le_card (by
          intro n hn
          have hh:=selected_scale_bounds Ds (Z^B) hb n hn
          exact (mem_indices_iff_scale 1 (Z^B) (by norm_num) (zero_lt_one.trans_le hY) n).mpr
            ⟨hh.1,hh.2.trans (by linarith)⟩)).trans (by simpa  using (indices_card_log_bound 1 B Z 1 (Z^B) le_rfl hB hZ (by norm_num) hY
            (by simp)))).trans
  nlinarith

lemma shell_member_data (Ds) (n) (D)
    (hD : D∈shell Ds n) :
    D∈Ds ∧ (moebius D:ℂ)≠0 ∧ Squarefree D ∧ D≠0 ∧
      dyadicScale n≤ D.absNorm ∧ D.absNorm <2*dyadicScale n := by
  have hh:=(show D∈shell Ds n ↔ D∈Ds ∧ (moebius D:ℂ)≠0 ∧ dyadicScale n≤(D.absNorm:ℝ) ∧ (D.absNorm:ℝ)<2*dyadicScale n by
      rw [shell,Finset.mem_filter]
      constructor
      · rintro ⟨hd,hk⟩
        exact ⟨((mem_live Ds D).mp hd).1,((mem_live Ds D).mp hd).2,
          (normKey_eq_iff D (live_squarefree Ds D hd).ne_zero n).mp hk⟩
      · rintro ⟨hd,hm,hlo,hhi⟩
        exact ⟨(mem_live Ds D).mpr ⟨hd,hm⟩,
          (normKey_eq_iff D (squarefree_of_moebius_ne_zero D hm).ne_zero n).mpr ⟨hlo,hhi⟩⟩).mp hD
  have hs:=squarefree_of_moebius_ne_zero D hh.2.1
  exact ⟨hh.1,hh.2.1,hs,hs.ne_zero,hh.2.2⟩
