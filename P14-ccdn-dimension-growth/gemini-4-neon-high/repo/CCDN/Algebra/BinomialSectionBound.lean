/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
import CCDN.ForMathlib.MvPolynomial

@[expose] public section
namespace CCDN
noncomputable section

theorem filteredCoordinateSpace_codim_two_bound {K : Type*} [Field K] {n N : ℕ}
    {f g : MvPolynomial (Fin (n + 2)) K} (hf : Prime f) (hfg : ¬ f ∣ g)
    (I : Ideal (MvPolynomial (Fin (n + 2)) K)) (hIf : f ∈ I) (hIg : g ∈ I)
    (hN : f.totalDegree + g.totalDegree ≤ N) :
    Module.finrank K (filteredCoordinateSpace I N) ≤ f.totalDegree * g.totalDegree * (n + N).choose n := by
  have hshift (m k d : ℕ) : (m + 1 + (k + d)).choose (m + 1) =
      (m + 1 + k).choose (m + 1) + ∑ i ∈ Finset.range d, (m + (k + i + 1)).choose m := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, show m + 1 + (k + (d + 1)) = (m + 1 + (k + d)) + 1 by omega,
        Nat.choose_succ_succ', ih, show m + 1 + (k + d) = m + (k + d + 1) by omega]; omega
  have h := filteredCoordinateSpace_finrank_bound hf hfg I hIf hIg hN
  simp only [MvPolynomial.finrank_restrictTotalDegree, Fintype.card_fin, ← Nat.choose_symm_add (a := n + 2)] at h
  let k := N - (f.totalDegree + g.totalDegree); let d := f.totalDegree; let e := g.totalDegree
  have h1 := hshift (n + 1) (k + e) d; have h2 := hshift (n + 1) k d
  have hsum : (∑ i ∈ Finset.range d, (n + 1 + (k + e + i + 1)).choose (n + 1)) ≤
      (∑ i ∈ Finset.range d, (n + 1 + (k + i + 1)).choose (n + 1)) + d * e * (n + (k + d + e)).choose n := by
    calc _ ≤ ∑ i ∈ Finset.range d, ((n + 1 + (k + i + 1)).choose (n + 1) + e * (n + (k + d + e)).choose n) :=
          Finset.sum_le_sum fun i hi => by
            have hs := hshift n (k + i + 1) e
            have hle : ∑ j ∈ Finset.range e, (n + (k + i + 1 + j + 1)).choose n ≤ e * (n + (k + d + e)).choose n :=
              (Finset.sum_le_sum (g := fun _ => (n + (k + d + e)).choose n) fun j hj => Nat.choose_le_choose n
                (by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega)).trans (by simp)
            rw [show k + i + 1 + e = k + e + i + 1 by omega] at hs; omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.mul_assoc]
  rw [show k + e + d = N by dsimp [k, d, e]; omega,
    show k + e = N - d by dsimp [k, d, e]; omega, show n + 1 + 1 = n + 2 by omega] at h1
  rw [show k + d = N - e by dsimp [k, d, e]; omega, show n + 1 + 1 = n + 2 by omega] at h2
  rw [show k + e = N - d by dsimp [k, d, e]; omega, show k + d + e = N by dsimp [k, d, e]; omega] at hsum
  dsimp only [k, d, e] at h1 h2 hsum; omega

end
end CCDN
