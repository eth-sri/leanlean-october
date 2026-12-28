module

public import OAI.NumberTheory.DirichletL.Moments.CommonHarmonicMass

@[expose] public noncomputable section

namespace OAI.SevenEighths.CenteredMomentCommonRadicalHarmonicMass

open UniqueFactorizationMonoid CenteredMomentRankinRadical CenteredMomentWholeDivisorShell CenteredMomentDyadicCount

open CenteredMomentCommonHarmonicMass (Label commonRadical_norm_le norm_scale_bounds)

section
variable (v : Label)

def weight  := 1/(Ideal.absNorm (commonRadical v.1.1 v.1.2):ℝ)

def key  := normKey (commonRadical v.1.1 v.1.2)

end

section
variable (S : Finset Label)

def keys  := S.image key

def shell (n)  := S.filter (fun v=>key v=n)

end

lemma radical_ne_zero (v : Label) : commonRadical v.1.1 v.1.2≠0 :=
  Squarefree.ne_zero (commonRadical_squarefree _ _)

theorem sum_shells (S) (f : Label→ℝ) :
    ∑v∈S,f v =∑n∈keys S,∑v∈shell S n,f v := (Finset.sum_fiberwise_of_maps_to (fun v hv=>Finset.mem_image.mpr ⟨v,hv,rfl⟩) _).symm

lemma keys_card_log (B Z) (hB : 0≤B) (hZ : 1≤Z) (S)
    (h0 : ∀v∈S,v.1.1≠0 ∧ v.1.2≠0)
    (hN : ∀v∈S,(v.1.1.absNorm:ℝ)≤Z^B ∧ v.1.2.absNorm ≤Z^B) :
    (keys S).card ≤(3+B/Real.log 2)*(1+Real.log Z) := by
  have hsub : keys S ⊆ indices 1 (Z^B) := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hn
    have hc := norm_scale_bounds _ (radical_ne_zero v) (Z^B) ((commonRadical_norm_le _ _ (h0 v hv).1 (h0 v hv).2).trans
          ((min_le_left _ _).trans (hN v hv).1))
    exact (mem_indices_iff_scale 1 (Z^B) (by norm_num) (by positivity) _).mpr
      ⟨hc.1,hc.2.trans (by linarith)⟩
  have hi := indices_card_log_bound 1 B Z 1 (Z^B) le_rfl hB hZ (by norm_num) (Real.one_le_rpow hZ hB) (by simp)
  simp only [Real.logb_one,add_zero] at hi
  exact (show ((keys S).card:ℝ)≤((indices 1 (Z^B)).card:ℝ) by exact_mod_cast Finset.card_le_card hsub).trans hi
