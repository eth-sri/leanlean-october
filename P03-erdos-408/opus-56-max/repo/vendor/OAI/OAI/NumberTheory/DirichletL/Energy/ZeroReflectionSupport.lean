module

public import OAI.NumberTheory.DirichletL.Moments.ReflectedChoiceEnergy
public import OAI.NumberTheory.DirichletL.Moments.UniformReflectionApproximation
public import OAI.NumberTheory.DirichletL.Energy.ReferenceLowWindow
public import OAI.NumberTheory.DirichletL.Energy.ReferenceDivisors

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentEnergyZeroReflectionSupport

open HeckeFamily Filter CenteredMomentNaturalPrimitive CenteredMomentReflectionDeletion CenteredMomentEnergyBands CenteredMomentEnergyReferenceLowWindow CenteredMomentEnergyReferenceLowBranchGeometry

local notation "O" => HeckeFamily.O

section
variable (χ ψ : Character) (X : ℝ)

def naturalDualScale
    (D : Finset (Ideal O)) (H : SmoothIdeal (redundantSet χ.modulus ψ.modulus))  :=
  ψ.modulus.absNorm * Ideal.absNorm (∏P∈D,P) /(X*norm H.val)

lemma naturalDualScale_pos (hX : 0<X)
    (D) (hD : D∈(redundantSet χ.modulus ψ.modulus).powerset)
    (H) :
    0<naturalDualScale χ ψ X D H := by
  have hQ : 0<ψ.modulus.absNorm := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ψ.modulus_ne_bot)
  have hN := subset_product_norm_pos D (fun P hP=>redundantSet_prime _ _ P
    (Finset.mem_powerset.mp hD hP))
  have hH := norm_pos H.val
  unfold naturalDualScale
  positivity

end

lemma deleted_short_length (Z b Xshort Xlong Nshort)
    (hZ : 1<Z)(_hb : 0<b)(hshort : 0<Xshort)(hlong : Xshort≤Xlong)
    (hN : 1≤Nshort)(hsupport : 1≤b*Xlong) :
    length Z (Xshort/Nshort)≤Real.logb Z Xlong+Real.logb Z (max 1 b) := by
  have hx : 0<Xlong := hshort.trans_le hlong
  have hn := zero_lt_one.trans_le hN
  have hzero := Real.logb_nonneg hZ (show 1≤max 1 b*Xlong from hsupport.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le))
  rw [Real.logb_mul (ne_of_gt (zero_lt_one.trans_le (le_max_left 1 b))) hx.ne'] at hzero
  rw [length_eq_max_log Z _ hZ (div_pos hshort hn)]
  apply max_le
  · linarith
  · exact (Real.logb_le_logb_of_le hZ (div_pos hshort hn) ((div_le_self hshort.le hN).trans hlong)).trans (le_add_of_nonneg_right (Real.logb_nonneg hZ (le_max_left _ _)))

theorem live_deleted_growth (Z b M xi Xshort Xlong Nshort Nlong)
    (hZ : 1<Z)(hb : 0<b)(_hM : 0≤M)(hshort : 0<Xshort)(hlong : Xshort≤Xlong)
    (hNs : 1≤Nshort)(hNl : 1≤Nlong)(hsupport : 1≤b*Xlong)
    (hlive : 0≤M-Real.logb Z (Xlong/Nlong)+xi)
    (x)(hx : x∈Set.Icc 0 (max 0 (M-Real.logb Z (Xlong/Nlong)+xi)*Real.log Z)) :
    length Z (Real.exp x)+length Z (Xshort/Nshort)≤
      M+Real.logb Z Nlong+Real.logb Z (max 1 b)+xi := by
  have hwindow := (reflection_window_length Z _ x hZ (le_max_left _ _) hx).1
  rw [max_eq_right hlive,Real.logb_div (hshort.trans_le hlong).ne' (zero_lt_one.trans_le hNl).ne'] at hwindow
  linarith [deleted_short_length Z b Xshort Xlong Nshort hZ hb hshort hlong hNs hsupport]

theorem eventually_endpoint_defect (b epsilon) (hepsilon : 0<epsilon) :
    ∀ᶠ Z : ℝ in atTop,1<Z ∧ Real.logb Z (max 1 b)≤epsilon := by
  filter_upwards [eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log (max 1 b)/epsilon))] with Z hZ hz
  refine ⟨hZ,?_⟩
  rw [Real.logb]
  apply (div_le_iff₀ (Real.log_pos hZ)).mpr
  nlinarith [(div_le_iff₀ hepsilon).mp hz]
