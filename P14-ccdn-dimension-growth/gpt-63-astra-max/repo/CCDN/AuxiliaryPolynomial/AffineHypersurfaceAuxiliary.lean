/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.FullAuxiliary
public import CCDN.Surface.TopFormBadPrimes
import CCDN.AuxiliaryPolynomial.PlaneAuxiliaryCount
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.Determinant.SmoothCongruenceDeterminant

/-!
In affine space the constant coordinate has radius one. We put the shear
in the other coordinates, choosing the large coefficient in the **top form**.
Only if the full equation is enormous and we need a uniform estimate without
any control of the bad primes do we use an unrestricted shear instead.
-/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Finset Real

private lemma hypersurfaceBadReduction_unscaledHomogenize_imp {n : ℕ}
    (f : MvPolynomial (Fin n) ℤ) (hf : f ≠ 0) (p : ℕ) :
    HypersurfaceBadReduction (scaledHomogenize f.totalDegree 1 f) p →
      HypersurfaceBadReduction f p := by
  intro hbad
  let : Fact p.Prime := ⟨hbad.1⟩
  have hnot := (homogeneous_hypersurfaceBadReduction_iff _
    (scaledHomogenize_homogeneous 1 f le_rfl)
    (scaledHomogenize_ne_zero _ one_ne_zero hf) p).mp hbad
  refine ⟨hbad.1, ?_⟩
  by_cases hd : (map (Int.castRingHom (AlgebraicClosure (ZMod p))) f).totalDegree = f.totalDegree
  · right
    intro hir
    apply hnot
    rw [scaledHomogenize_map, map_one, ← hd]
    exact scaledHomogenize_irreducible _ hir
  · exact Or.inl hd

/-- The homogeneous coordinates `(1, x)` of an integer point `x` are primitive: their gcd is `1`. -/
lemma primitive_affine_integer_coordinates {n : ℕ} (x : Fin n → ℤ) :
    Finset.univ.gcd (Fin.cons 1 x) = 1 := by
  have he : insert (0 : Fin (n + 1)) univ = univ := insert_eq_of_mem (mem_univ _)
  have hh := congrArg (fun S : Finset (Fin (n + 1)) => S.gcd (Fin.cons 1 x)) he
  simpa only [Finset.gcd_insert, Fin.cons_zero, gcd_one_left] using hh.symm

/-- The integer zeros of `f` in the box of radius `B` that are congruent to `a p` modulo `p`,
coordinatewise, for every `p ∈ P`. -/
def affineCongruencePoints {n : ℕ} (f : MvPolynomial (Fin n) ℤ)
    (B : ℝ) (P : Finset ℕ) (a : ℕ → IntPoint n) : Finset (IntPoint n) := by
  exact (integerBox n B).filter (fun x =>
    eval x f = 0 ∧ ∀ p ∈ P, ∀ j, (p : ℤ) ∣ x j - a p j)

/-- A point lies in `affineCongruencePoints f B P a` exactly when it lies in the box of radius
`B`, is a zero of `f` and is congruent to `a p` modulo every `p ∈ P`. -/
lemma mem_affineCongruencePoints {n : ℕ} {f : MvPolynomial (Fin n) ℤ}
    {B : ℝ} {P : Finset ℕ} {a : ℕ → IntPoint n} {x : IntPoint n} :
    x ∈ affineCongruencePoints f B P a ↔
      InBox x B ∧ eval x f = 0 ∧
        ∀ p ∈ P, ∀ j, (p : ℤ) ∣ x j - a p j := by
  simp [affineCongruencePoints, mem_filter, mem_integerBox]

variable {n d : ℕ}

private lemma swap_direction (v : Fin n → ℤ) :
    Fin.cons 1 (Fin.cons 0 v) ∘ Equiv.swap 0 (0 : Fin (n+1)).succ =
    Fin.cons 0 (Fin.cons 1 v) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
    simp [Equiv.swap_apply_def]
  split
  · next h => exact (k.succ_ne_zero (Fin.succ_injective _ h)).elim
  · simp

/-- One may dispense with the logarithm if either the top form is absolutely
irreducible or the original equation has good reduction at every prime. -/
def AffineCharge (f : MvPolynomial (Fin (n+2)) ℤ) (B K : ℝ) : Prop :=
  K = 1 + log B / f.totalDegree ∨
    K = 1 ∧ (HasAbsIrreducibleTopForm f ∨ ∀ p, ¬ HypersurfaceBadReduction f p)

lemma AffineCharge.one_le {f : MvPolynomial (Fin (n+2)) ℤ} {B K : ℝ}
    (h : AffineCharge f B K) (hB : 1 ≤ B) : 1 ≤ K := by
  rcases h with rfl|⟨rfl,_⟩
  · exact le_add_of_nonneg_right (div_nonneg (log_nonneg hB) (by positivity))
  exact le_rfl

/-- A sufficiently tall equation can pay for the entire archimedean box.
In that case we can take a logarithmic degree even without congruences. -/
def Tall (f : MvPolynomial (Fin (n+2)) ℤ) (B : ℝ) : Prop :=
  (n+2 : ℝ)*log B ≤ log (integerCoefficientHeight f) / (8*f.totalDegree)

private theorem affine_point_auxiliary
    (f : MvPolynomial (Fin (n+2)) ℤ) (hir : Irreducible (map (Int.castRingHom ℚ) f))
    (hd : 0 < f.totalDegree) {B K X : ℝ} (hB : 1 ≤ B) (hK : AffineCharge f B K)
    (P : Finset ℕ) (a : ℕ → IntPoint (n+2))
    {t : ℕ} (x : Fin t → IntPoint (n+2)) (hx : ∀ i, x i ∈ affineCongruencePoints f B P a)
    (hP : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, eval₂ (Int.castRingHom (ZMod p)) (fun i => (a p i : ZMod p)) f = 0)
    (hs : ∀ p ∈ P, ∃ j, eval (fun i => (a p i : ZMod p))
      (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0)
    (hX : 1 ≤ X) (hsize : log B + logMod P ≤ degreeRoot n f.totalDegree * X)
    (hmain : log B + degreeRoot n f.totalDegree *
      (log K + log (1+logMod P) - logMod P - log X) ≤ 0 ∨ Tall f B) :
    ∃ M : ℕ, (M : ℝ) ≤ degreeAllowance n f.totalDegree X ∧
      ∃ g, IsPointAuxiliary (scaledHomogenize f.totalDegree 1 f) g M (fun i => Fin.cons 1 (x i)) := by
  let d := f.totalDegree
  let F := scaledHomogenize d 1 f
  let z : Fin t → IntPoint (n+3) := fun i => Fin.cons 1 (x i)
  have hf0 := ne_zero_of_irreducible_map hir
  have hF0 : F ≠ 0 := scaledHomogenize_ne_zero _ one_ne_zero hf0
  have hF : F.IsHomogeneous d := scaledHomogenize_homogeneous 1 f le_rfl
  have hFI : Irreducible (map (Int.castRingHom ℚ) F) := by
    unfold F d
    rw [scaledHomogenize_map, map_one, ← rational_map_totalDegree f]
    exact scaledHomogenize_irreducible _ hir
  have h0 (i) : z i 0 = 1 := rfl
  have hz : IsPrimitiveBoxZeroFamily F B z := by
    refine ⟨⟨hB,fun i => ?_,fun i j => ?_⟩,fun i => primitive_affine_integer_coordinates (x i)⟩
    · rw [show z i = Fin.cons 1 (x i) from rfl, ← affineChart_eval, show affineChart _ F = f
        from affineChart_scaledHomogenize_one _ _]
      exact (mem_affineCongruencePoints.mp (hx i)).2.1
    · refine Fin.cases (by simpa [h0] using hB) (fun k => ?_) j
      simpa [z] using (mem_affineCongruencePoints.mp (hx i)).1 k
  have hres : Congruences F z P := by
    refine ⟨⟨a,?_⟩, fun _ _ => h0⟩
    simp only [z, F, affineChart_scaledHomogenize_one, Fin.cons_succ]
    exact ⟨hP,ha,hs,fun p hp i => (mem_affineCongruencePoints.mp (hx i)).2.2 p hp⟩
  rcases hmain with hmain|hbig
  case inr =>
    refine full_auxiliary F hF hd hFI hz hres hX hsize (fun _ => ?_)
    have hH : (integerCoefficientHeight f : ℝ) ≤ integerCoefficientHeight F := by
      apply integerCoefficientHeight_le _ (by positivity)
      intro m
      simpa [F, scaledHomogenize_coefficient] using
        coefficient_abs_le_integerCoefficientHeight F (homogenizedExponent d m)
    have hlog := log_le_log (by exact_mod_cast integerCoefficientHeight_pos f hf0) hH
    have hq := logMod_nonneg P
    apply le_trans _ (hbig.trans (div_le_div_of_nonneg_right hlog (by positivity)))
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
      linarith [log_le_sub_one_of_pos (show 0 < 1+logMod P by positivity), log_nonneg hX]))
  have hbase : (n+2 : ℝ)*log B - log B + degreeRoot n d*(n+1 : ℝ)*
      (log K + log (1+logMod P) - logMod P - log X) ≤ 0 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (n+1 : ℝ)) hmain]
  let G := homogeneousComponent d f
  have hG0 : G ≠ 0 := homogeneousComponent_totalDegree_ne_zero hf0
  have hG : G.IsHomogeneous d := homogeneousComponent_isHomogeneous d f
  have hlogG := height_log_nonneg hG0
  by_cases hthin : ∃ bad : Finset ℕ,
      (∀ p, stepanovThreshold d < p → HypersurfaceBadReduction F p → p ∈ bad) ∧
      degreeRoot n d * (n+1 : ℝ) * (primeCharge bad - log K) ≤
        degreeRoot n d * chargeLoss n + log (integerCoefficientHeight G)/(4*d)
  · obtain ⟨bad,hbad,hc⟩ := hthin
    obtain ⟨v,hv,hne,hgrid⟩ := choose_direction G hG hG0 hd (by omega : n+1 ≤ n+2)
    refine weighted_auxiliary F hF hd hz hres hX hsize hbase bad hbad hB le_rfl
      (by rwa [add_sub_cancel_right]) (Equiv.swap 0 (0 : Fin (n+2)).succ)
      (Fin.cons 0 v) ?_ (.inr ⟨rfl,?_⟩) ?_ hne hgrid
    · intro j; refine Fin.cases (by simp) (fun k => by simpa using hv k) j
    · simpa only [Equiv.symm_swap, Equiv.swap_apply_right] using h0
    rw [swap_direction, show F = scaledHomogenize d 1 f from rfl,
      scaledHomogenize_one_eval_at_infinity _ le_rfl]
  refine full_auxiliary F hF hd hFI hz hres hX hsize (fun hA => ?_)
  have hD := (degreeRoot_bounds n hd).1
  rcases hK with rfl|⟨rfl,hgood|hgood⟩
  · by_cases hlarge : 8*(d : ℝ)*log B ≤ log (integerCoefficientHeight F)
    · have hk := log_nonneg (show 1 ≤ 1 + log B / d from
        le_add_of_nonneg_right (div_nonneg (log_nonneg hB) (by positivity)))
      have hr := (le_div_iff₀ (by positivity : 0 < 8*(d : ℝ))).mpr
        (by rwa [mul_comm] : log B * (8*d) ≤ log (integerCoefficientHeight F))
      change 1 ≤ degreeRoot n d at hD
      have := mul_nonneg (show 0 ≤ degreeRoot n d * (n+1 : ℝ) by positivity) hk
      linarith only [this,hbase,hr]
    have hK : 1 ≤ 1 + log B / d := le_add_of_nonneg_right (div_nonneg (log_nonneg hB) (by positivity))
    obtain ⟨bad,hbad,hc⟩ := charge_at_height F hA le_rfl hd (hF.totalDegree hF0) hK
      (le_refl 0) (by rw [add_sub_cancel_left, zero_add]; unfold d; field_simp; linarith)
    rw [zero_div,add_zero] at hc
    exact (hthin ⟨bad,hbad,hc.trans (le_add_of_nonneg_right (div_nonneg hlogG (by positivity)))⟩).elim
  · obtain ⟨bad,hbad,hc⟩ := charge_at_height G hgood (by omega : n+1 ≤ n+2) hd
      (hG.totalDegree hG0) (K := 1) le_rfl hlogG (by simp)
    apply (hthin ⟨bad,fun p hp hb => hbad p hp (hypersurfaceBadReduction_imp_top_homogeneousComponent
      f p (hypersurfaceBadReduction_unscaledHomogenize_imp f hf0 p hb)),?_⟩).elim
    exact hc.trans (add_le_add_right (div_le_div_of_nonneg_left hlogG (by positivity)
      (by linarith : 4*(d : ℝ) ≤ 8*d)) _)
  · apply (hthin ⟨∅,fun p _ hb => (hgood p (hypersurfaceBadReduction_unscaledHomogenize_imp
      f hf0 p hb)).elim,?_⟩).elim
    simp only [primeCharge,sum_empty,log_one,sub_zero,mul_zero]
    have := chargeLoss_nonneg n
    positivity

/-- Dehomogenize the auxiliary for the entire family. -/
theorem affine_congruence_auxiliary
    (f : MvPolynomial (Fin (n+2)) ℤ) (hir : Irreducible (map (Int.castRingHom ℚ) f))
    (hd : 0 < f.totalDegree) {B K X : ℝ} (hB : 1 ≤ B) (hK : AffineCharge f B K)
    (P : Finset ℕ) (a : ℕ → IntPoint (n+2)) (hP : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, eval₂ (Int.castRingHom (ZMod p)) (fun i => (a p i : ZMod p)) f = 0)
    (hs : ∀ p ∈ P, ∃ j, eval (fun i => (a p i : ZMod p))
      (pderiv j (map (Int.castRingHom (ZMod p)) f)) ≠ 0)
    (hX : 1 ≤ X) (hsize : log B + logMod P ≤ degreeRoot n f.totalDegree * X)
    (hmain : log B + degreeRoot n f.totalDegree *
      (log K + log (1+logMod P) - logMod P - log X) ≤ 0 ∨ Tall f B) :
    ∃ g, ¬ f ∣ g ∧ (g.totalDegree : ℝ) ≤ degreeAllowance n f.totalDegree X ∧
      ∀ x ∈ affineCongruencePoints f B P a, eval x g = 0 := by
  let S := affineCongruencePoints f B P a
  let e := (Fintype.equivFin S).symm
  obtain ⟨M,hM,G,_,hg,hgz,hnd⟩ := affine_point_auxiliary f hir hd hB hK P a
    (fun i => (e i).val) (fun i => (e i).property) hP ha hs hX hsize hmain
  refine ⟨affineChart _ G,fun h => hnd ?_,le_trans ?_ hM,?_⟩
  · exact homogeneous_dvd_of_affineChart_dvd (scaledHomogenize_homogeneous 1 f le_rfl)
      (scaledHomogenize_ne_zero _ one_ne_zero (ne_zero_of_irreducible_map hir)) hg
      (by rw [affineChart_scaledHomogenize_one]) (by rwa [affineChart_scaledHomogenize_one])
  · exact_mod_cast (affineChart_totalDegree_le G).trans hg.totalDegree_le
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have hh := hgz i
  rw [hi] at hh
  rwa [affineChart_eval]

/-- No congruence conditions; for the plane or the global surface cut. -/
theorem affine_hypersurface_auxiliary
    (f : MvPolynomial (Fin (n+2)) ℤ) (hir : Irreducible (map (Int.castRingHom ℚ) f))
    (hd : 0 < f.totalDegree) {B K : ℝ} (hB : 1 ≤ B) (hK : AffineCharge f B K) :
    ∃ g, IsBoxAuxiliary f g B ∧ (g.totalDegree : ℝ) ≤
      degreeAllowance n f.totalDegree (K * B ^ (1 / degreeRoot n f.totalDegree)) := by
  let D := degreeRoot n f.totalDegree
  have hD : 1 ≤ D := (degreeRoot_bounds n hd).1
  have hD0 : 0 < D := by linarith
  have hk := hK.one_le hB
  have hX := one_le_mul_of_one_le_of_one_le hk (one_le_rpow hB (by positivity : 0 ≤ 1/D))
  have hsize : log B + logMod ∅ ≤ D * (K * B^(1/D)) := by
    simp only [logMod,sum_empty,add_zero]
    have h := log_le_rpow_div (by linarith : 0 ≤ B) (show 0 < 1/D by positivity)
    rw [div_div_eq_mul_div,div_one,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk) hD0.le)
  obtain ⟨g,hnd,hdeg,hgz⟩ := affine_congruence_auxiliary f hir hd hB hK ∅ 0
    (by simp) (by simp) (by simp) hX hsize (.inl (by
      simp only [logMod,sum_empty,add_zero,log_one,sub_zero]
      rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)]
      unfold D at *
      field_simp; linarith))
  refine ⟨g,⟨fun h => hnd (by simp [h]),hnd,fun x hx hz => hgz x ?_⟩,hdeg⟩
  exact mem_affineCongruencePoints.mpr ⟨hx,hz,by simp⟩

end
end CCDN
