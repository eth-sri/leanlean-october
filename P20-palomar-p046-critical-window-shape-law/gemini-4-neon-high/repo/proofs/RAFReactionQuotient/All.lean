module

public import proofs.RAFEmergenceApprox.GenericHistory

@[expose] public section

namespace RAFReactionQuotient
open Classical Filter MeasureTheory ProbabilityTheory unitInterval HordijkSteelThreshold RAFEmergenceApprox.Generic
open RAF RAF.Polymer RAF.Concrete OverlapCorrectedRAF.Source
open scoped ENNReal Topology

/-! ### Challenge-exposed definitions -/

def canonicalIndex (z : List Bool × ℕ) : List Bool × ℕ :=
  if 0 < z.2 ∧ z.2 < z.1.length ∧ z.1.length - z.2 < z.2 ∧
      z.1.take z.2 ++ z.1.drop z.2 = z.1.drop z.2 ++ z.1.take z.2 then
    (z.1, z.1.length - z.2)
  else z

def quotientField (ω : SplitField) : InfiniteSplitEnvironment :=
  fun w k => ω (canonicalIndex (w, k))

noncomputable def quotientSurvival (a : I) : ENNReal :=
  infiniteSplitPi a {ω | ReversibleUnbounded 2 (quotientField ω)}

abbrev OrderedChannel (n : ℕ) :=
  {uv : Molecule n × Molecule n // molLength uv.1 + molLength uv.2 ≤ n}

theorem precedes_total {n : ℕ} (u v : Molecule n) :
    moleculePrecedes u v ∨ moleculePrecedes v u := by unfold moleculePrecedes; omega

def canonical {n : ℕ} (r : OrderedChannel n) : RepositoryChannel n :=
  if h : displayedConcat r.val.1 r.val.2 ≠ displayedConcat r.val.2 r.val.1 ∨
      moleculePrecedes r.val.1 r.val.2 then
    ⟨r.val, r.property, h⟩
  else
    ⟨(r.val.2, r.val.1), (Nat.add_comm (molLength r.val.2) (molLength r.val.1)).le.trans r.property,
      Or.inr ((precedes_total r.val.1 r.val.2).resolve_left (fun hp => h (Or.inr hp)))⟩

noncomputable def quotientClosure (n L : ℕ) (S : Finset (RepositoryChannel n)) :
    Finset (Molecule n) :=
  Finset.univ.filter (fun x => ∃ k, x ∈ revClosureAt (repositoryCRS n L) S k)

noncomputable def quotientCatalyticLaw (n : ℕ) (p : I) :=
  law (X := Molecule n) (fun _ : RepositoryChannel n => p)

def splitToOrdered {n : ℕ} (r : Reaction n) : OrderedChannel n :=
  ⟨(reactionLeft r, reactionRight r), by
    simp only [molLength_reactionLeft, molLength_reactionRight, reaction_length_add]
    exact Nat.succ_le_of_lt r.1.isLt⟩

def splitToQuotient {n : ℕ} (r : Reaction n) : RepositoryChannel n :=
  canonical (splitToOrdered r)

def quotientRAFEvent (n : ℕ) : Set (RepositoryChannel n → Molecule n → Prop) :=
  {ω | ∃ S, IsRevRAF (repositoryCRS n 2) (fun x j => ω j x) S}

noncomputable def quotientRAFProbability (n : ℕ) (p : I) : ENNReal :=
  quotientCatalyticLaw n p (quotientRAFEvent n)

noncomputable def criticalOpenness (lambda : ℝ) (hlambda : 0 < lambda) : I :=
  ⟨1 - Real.exp (-lambda), by
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-lambda)]⟩⟩

/-! ### OR-projection and quotient closure -/

def fieldOR {R J : Type*} (π : R → J) (ω : R → Prop) (j : J) : Prop := ∃ r, π r = j ∧ ω r

theorem quotientClosure_OR {n L : ℕ} (ω : Reaction n → Prop) :
    quotientClosure n L (Finset.univ.filter (fieldOR splitToQuotient ω)) =
      temporaryReactionClosure L (staticOpenReactions ω) := by
  have hext {x y : Molecule n} (hl : molLength x = molLength y) (hc : x.2.1 = y.2.1) : x = y := by
    rcases x with ⟨i, x⟩; rcases y with ⟨j, y⟩
    obtain rfl : i = j := Fin.ext (by dsimp [molLength] at hl; omega)
    exact congrArg (Sigma.mk i) (Fin.ext hc)
  have hcc (u v : Molecule n) (h : molLength u + molLength v ≤ n) : (concatMolecule u v h).2.1 = displayedConcat u v := by
    simp [concatMolecule, moleculeOfCode, concatCode, displayedConcat, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  have hsc (r : Reaction n) (h) : concatMolecule (reactionLeft r) (reactionRight r) h = reactionProduct r :=
    hext (by simp [concatMolecule, reaction_length_add, molLength_reactionProduct]) <| by
      rw [hcc, displayedConcat, molLength_reactionRight]
      change r.2.1.1 / 2 ^ reactionRightLength r * 2 ^ reactionRightLength r + r.2.1.1 % 2 ^ reactionRightLength r = r.2.1.1
      simpa only [Nat.mul_comm] using Nat.div_add_mod r.2.1.1 (2 ^ reactionRightLength r)
  have hlhs (r : Reaction n) : (repositoryCRS n L).lhs (splitToQuotient r) = (binaryPolymerCRS n L).lhs r := by
    unfold splitToQuotient canonical; split <;> [rfl; simp [repositoryCRS, binaryPolymerCRS, splitToOrdered, Finset.pair_comm]]
  have hrhs (r : Reaction n) : (repositoryCRS n L).rhs (splitToQuotient r) = (binaryPolymerCRS n L).rhs r := by
    unfold splitToQuotient canonical; split
    · simp only [repositoryCRS, binaryPolymerCRS]; congr 1; exact hsc r _
    · rename_i h
      simp only [repositoryCRS, binaryPolymerCRS, splitToOrdered]; congr 1
      refine (hext ((molLength_moleculeOfCode _ _ _).trans ((Nat.add_comm _ _).trans (molLength_moleculeOfCode _ _ _).symm)) ?_).trans (hsc r (splitToOrdered r).2)
      exact (hcc _ _ _).trans ((Classical.byContradiction fun hn => h (Or.inl hn)).symm.trans (hcc _ _ _).symm)
  have hcl k : revClosureAt (repositoryCRS n L) ((staticOpenReactions ω).image splitToQuotient) k =
      revClosureAt (binaryPolymerCRS n L) (staticOpenReactions ω) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [revClosureAt, ih, revClosureStep]; congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, exists_exists_and_eq_and, RevEnabledLhs, RevEnabledRhs, hlhs, hrhs]
  rw [show Finset.univ.filter (fieldOR splitToQuotient ω) = (staticOpenReactions ω).image splitToQuotient by
    ext j; simp [fieldOR, staticOpenReactions, and_comm]]
  ext x; simp only [quotientClosure, temporaryReactionClosure, Finset.mem_filter, Finset.mem_univ, true_and, hcl]

end RAFReactionQuotient
