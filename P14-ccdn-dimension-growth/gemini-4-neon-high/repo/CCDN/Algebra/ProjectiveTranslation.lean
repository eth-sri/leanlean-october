/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousTranslation
public import CCDN.Height.ProjectiveBox

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def homogeneousPointTranslation {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (x : Fin (n + 1) → R) : Fin (n + 1) → R :=
  Fin.cons (x 0) (fun j => x j.succ + a j * x 0)

lemma homogeneousPointTranslation_inverse {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) (x : Fin (n + 1) → R) :
    homogeneousPointTranslation (-a) (homogeneousPointTranslation a x) = x :=
  funext (Fin.cases rfl fun _ => by simp [homogeneousPointTranslation])

lemma homogeneousPointTranslation_ne_zero {R : Type*} [CommRing R] {n : ℕ}
    (a : Fin n → R) {x : Fin (n + 1) → R} (hx : x ≠ 0) :
    homogeneousPointTranslation a x ≠ 0 := fun h =>
  hx (Function.LeftInverse.injective (homogeneousPointTranslation_inverse a)
    (h.trans (funext (Fin.cases (by simp [homogeneousPointTranslation]) fun _ => by simp [homogeneousPointTranslation])).symm))

lemma homogeneousPointTranslation_gcd {n : ℕ} (a : Fin n → ℤ) (x : Fin (n + 1) → ℤ) :
    Finset.univ.gcd (homogeneousPointTranslation a x) = Finset.univ.gcd x := by
  have hdiv (b : Fin n → ℤ) (y : Fin (n + 1) → ℤ) :
      Finset.univ.gcd y ∣ Finset.univ.gcd (homogeneousPointTranslation b y) :=
    Finset.dvd_gcd fun i _ => Fin.cases (Finset.gcd_dvd (Finset.mem_univ 0))
      (fun j => dvd_add (Finset.gcd_dvd (Finset.mem_univ j.succ))
        (dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ 0)) (b j))) i
  exact dvd_antisymm_of_normalize_eq Finset.normalize_gcd Finset.normalize_gcd
    (by simpa only [homogeneousPointTranslation_inverse] using hdiv (-a) (homogeneousPointTranslation a x)) (hdiv a x)

lemma homogeneousPointTranslation_projective_injective {n t : ℕ}
    (a : Fin n → ℤ) (z : Fin t → IntPoint (n + 1)) (hz0 : ∀ i, z i ≠ 0)
    (hinj : Function.Injective (fun i => Projectivization.mk ℚ (rationalPoint (z i)) (rationalPoint_ne_zero (hz0 i)))) :
    Function.Injective (fun i => Projectivization.mk ℚ
      (rationalPoint (homogeneousPointTranslation a (z i)))
      (rationalPoint_ne_zero (homogeneousPointTranslation_ne_zero a (hz0 i)))) := fun i j he => hinj (by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp he
  refine (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mpr ⟨c, ?_⟩
  have hmap (x : IntPoint (n + 1)) : (Int.castRingHom ℚ) ∘ homogeneousPointTranslation a x =
      homogeneousPointTranslation ((Int.castRingHom ℚ) ∘ a) ((Int.castRingHom ℚ) ∘ x) :=
    funext (Fin.cases rfl fun _ => by simp [homogeneousPointTranslation])
  have hsmul (x : Fin (n + 1) → ℚ) :
      homogeneousPointTranslation ((Int.castRingHom ℚ) ∘ a) ((c : ℚ) • x) =
        (c : ℚ) • homogeneousPointTranslation ((Int.castRingHom ℚ) ∘ a) x :=
    funext (Fin.cases rfl fun _ => by simp only [homogeneousPointTranslation, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]; ring)
  change (c : ℚ) • ((Int.castRingHom ℚ) ∘ homogeneousPointTranslation a (z j)) =
    (Int.castRingHom ℚ) ∘ homogeneousPointTranslation a (z i) at hc
  rw [hmap, hmap, ← hsmul] at hc
  exact Function.LeftInverse.injective (homogeneousPointTranslation_inverse _) hc)

lemma homogeneousPointTranslation_box {n d : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (a : Fin n → ℤ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ d)
    (z : IntPoint (n + 1)) (hz : InBox z B) (j : Fin (n + 1)) :
    |((homogeneousPointTranslation (-a) z j : ℤ) : ℝ)| ≤ ((d : ℝ) + 1) * B := by
  have : (0 : ℝ) ≤ d := by positivity
  refine Fin.cases (by change |(z 0 : ℝ)| ≤ _; nlinarith [hz 0]) (fun k => ?_) j
  change |((z k.succ + -a k * z 0 : ℤ) : ℝ)| ≤ _
  rw [Int.cast_add, Int.cast_mul, Int.cast_neg]
  have hak : |(a k : ℝ)| ≤ d := by rw [abs_of_nonneg (by exact_mod_cast (ha k).1)]; exact_mod_cast (ha k).2
  calc _ ≤ |(z k.succ : ℝ)| + |-(a k : ℝ) * (z 0 : ℝ)| := abs_add_le _ _
    _ = |(z k.succ : ℝ)| + |(a k : ℝ)| * |(z 0 : ℝ)| := by rw [abs_mul, abs_neg]
    _ ≤ B + (d : ℝ) * B := by gcongr; exact hz _; exact hz _
    _ = _ := by ring

lemma homogeneousTranslation_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (a : Fin n → R) (f : MvPolynomial (Fin (n + 1)) R) :
    map φ (homogeneousTranslation R a f) = homogeneousTranslation S (φ ∘ a) (map φ f) := by
  change map φ (eval₂ C _ f) = eval₂ C _ (map φ f); rw [map_eval₂]; congr 1
  funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp

end
end CCDN
