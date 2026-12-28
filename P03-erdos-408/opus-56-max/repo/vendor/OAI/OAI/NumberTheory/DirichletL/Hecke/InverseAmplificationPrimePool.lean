module

public import OAI.NumberTheory.DirichletL.Hecke.InverseAmplificationAggregate
public import OAI.NumberTheory.DirichletL.Moments.PrimePool

@[expose] public noncomputable section

namespace OAI

open Set Filter

open scoped Classical ContDiff

namespace SevenEighths.HeckeInverseAmplification

open HeckeFamily HeckeDyadic

def RawScaleEnergy (data : RowData) (W) (U D V E)  :=
  ∀ R,
    (∀ v∈R, ((Ideal.span {v.val}).absNorm : ℝ)≤U*V^6) →
    ∀ l∈Icc (Real.log D-Real.log V) (Real.log D),
      ∑ v∈R, ‖polynomial (data.character v) true W (Real.exp l) 0 0‖^2≤E

variable (M : Ideal O) [NeZero M] (H : Subgroup (O ⧸ M)ˣ)

section
variable (S : Finset (Ideal O)) (a b x : ℝ)

def typedPrimePool : Finset PrimeIdeal :=
  (CenteredMomentPrimePool.primePool M H S a b x).subtype Prime

theorem typedPrimePool_card :
    (typedPrimePool M H S a b x).card=
      (CenteredMomentPrimePool.primePool M H S a b x).card := by
  rw [typedPrimePool,Finset.card_subtype]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro P hP
  exact ((PNT.AnnularPrimeMass.mem_annularPrimeIdeals _ _ _ _ _).mp
    (Finset.mem_sdiff.mp hP).1).2.1

theorem typedPrimePool_norm (ha : 0≤a) (hab : a≤b) (hx : 0<x)
    (P) (hP : P∈typedPrimePool M H S a b x) :
    P.val.absNorm ≤x*b := (PNT.AnnularPrimeMass.norm_bounds_of_mem_annularPrimeIdeals ha hab hx
    (Finset.mem_sdiff.mp (Finset.mem_subtype.mp hP)).1).2

end

theorem eventually_fixed_ray_amplification
    (hH : RayOrthogonality.globalUnits M≤H) (S : Finset (Ideal O))
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀ y, 0≤φ y) (hφne : φ≠0)
    (a b B) (ha : 0<a) (hab : a≤b) (hB : 0<B)
    (hφs : Function.support φ⊆Ioo a b) (hφB : ∀ y, φ y≤B) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (data : RowData) (rows : Finset FreeRow) (W : ℝ→ℂ)
        (wa wb D U E : ℝ),
      0<wa → 0≤wb → Function.support W⊆Icc wa wb → ContDiff ℝ ∞ W →
      0<D → (∀ u∈rows, (Ideal.span {u.val}).absNorm ≤U) →
      RawScaleEnergy data W U D (x*b) E →
      RawScaleEnergy data (scaleProfile W) U D (x*b) E →
      ∑ u∈rows, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2 ≤
        4*(1+2*Real.log (x*b))*E*Real.log x/(c*x) := by
  obtain ⟨c,hc,hcard⟩ := CenteredMomentPrimePool.eventually_primePool_card M H hH S
    φ hφ hφc hφp hφ0 hφne a b B ha hab hB hφs hφB
  refine ⟨c,hc,?_⟩
  filter_upwards [hcard,eventually_gt_atTop 1,eventually_ge_atTop (1/b)] with x hcard hx hxB
  intro data rows W wa wb D U E hwa hwb hWs hW hD hrows hraw0 hraw1
  have hx0 := zero_lt_one.trans hx
  have hxblog : 1≤x*b := (div_le_iff₀ (ha.trans_le hab)).mp hxB
  have hlog : 0<Real.log x := Real.log_pos hx
  have hsum : 0≤∑ u∈rows,
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2 :=
    by positivity
  apply (le_div_iff₀ (mul_pos hc hx0)).mpr
  calc
    _ = c*x/Real.log x*(∑ u∈rows,
      ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2) *Real.log x := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (show c*x/Real.log x≤ (typedPrimePool M H S a b x).card by rwa [typedPrimePool_card]) hsum).trans (by
        have hprimes := (fun P hP => typedPrimePool_norm M H S a b x ha.le hab hx0 P hP)
        let R := (rows×ˢ typedPrimePool M H S a b x).image primeRowMap
        have hR : ∀ v∈R, (Ideal.span {v.val}).absNorm ≤U*(x*b)^6 := by
          grind [primeRowMap_norm_bound]
        have hl : Real.log D-Real.log (x*b)≤Real.log D := by linarith [Real.log_nonneg hxblog]
        obtain ⟨B,hB,hmajor,henergy⟩ := exists_scale_majorant R data.character W wa wb hwb hWs hW
          (Real.log D-Real.log (x*b)) (Real.log D) E hl (hraw0 R hR) (hraw1 R hR)
        have hamp (u : FreeRow) (hu : u∈rows) (P : PrimeIdeal) (hP : P∈ typedPrimePool M H S a b x) :
            ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤4*B (primeRowMap (u,P)) := by
          have hN : (1 : ℝ)≤P.val.absNorm := by
            exact_mod_cast show 1≤P.val.absNorm from (SmoothMobiusCorrection.prime_norm_two_le P).trans' (by norm_num)
          have hNp : (0 : ℝ)<P.val.absNorm := by linarith
          have hlog : Real.log P.val.absNorm≤Real.log (x*b) :=
            Real.log_le_log hNp (hprimes P hP)
          have hDV : Real.log (D/P.val.absNorm)∈Icc (Real.log D-Real.log (x*b)) (Real.log D) := by
            rw [Real.log_div hD.ne' hNp.ne']
            constructor <;> linarith [Real.log_nonneg hN]
          have hbase := hmajor (primeRowMap (u,P)) (Real.log D) ⟨hl,le_refl _⟩
          have hlow := hmajor (primeRowMap (u,P)) _ hDV
          rw [Real.exp_log hD] at hbase
          rw [Real.exp_log (div_pos hD hNp)] at hlow
          have hh := data.prime_energy ⟨u.val,u.property.1⟩ P W wa wb hwa hWs hW D 0 0 hD
          change ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤
            2*(‖polynomial (data.character (primeRowMap (u,P))) true W D 0 0‖^2+
              ‖polynomial (data.character (primeRowMap (u,P))) true W (D/P.val.absNorm) 0 0‖^2) at hh
          linarith
        have hs : (typedPrimePool M H S a b x).card*∑ u∈rows,
            ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2≤4*∑ v∈R, B v := by
          calc
            _ = ∑ p∈rows×ˢ typedPrimePool M H S a b x,
                ‖polynomial (data.character ⟨p.1.val,p.1.property.1⟩) true W D 0 0‖^2 := by
              rw [Finset.sum_product, Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro u hu
              change (typedPrimePool M H S a b x).card *
                ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2 =
                ∑ _P∈ typedPrimePool M H S a b x, ‖polynomial (data.character ⟨u.val,u.property.1⟩) true W D 0 0‖^2
              simp
            _ ≤ ∑ p∈rows×ˢ typedPrimePool M H S a b x, 4*B (primeRowMap p) := by
              apply Finset.sum_le_sum
              grind
            _ = _ := by
              rw [Finset.mul_sum,Finset.sum_image]
              exact fun p hp q hq h => primeRowMap_injective h
        linarith)) hlog.le
