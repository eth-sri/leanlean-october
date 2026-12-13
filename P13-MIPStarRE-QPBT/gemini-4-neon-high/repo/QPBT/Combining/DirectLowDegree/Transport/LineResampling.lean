module

public import QPBT.Combining.DirectLowDegree.Transport.Questions

@[expose] public section

open scoped BigOperators

namespace MIPStarRE.QPBT

open MIPStarRE.LDT

noncomputable section

private lemma avgOver_directLinePoint_resample (D : DirectLdParams)
    (dirOf : Fin D.m → (Fin D.m → DirectScalarQ D) → (Fin D.m → DirectScalarQ D))
    (lineOf : DirectLdSpace D → DirectLineDesc D)
    (hbase : ∀ s, (lineOf s).base = lineRepMap (dirOf s.index s.direction) s.point)
    (hdir : ∀ s, (lineOf s).direction = dirOf s.index s.direction)
    (hline : ∀ s (t : DirectScalarQ D), lineOf ⟨s.point + t • dirOf s.index s.direction, s.index, s.direction⟩ = lineOf s)
    (F : (DirectLineDesc D × (Fin D.m → DirectScalarQ D)) → Error) :
    avgOver (uniformDistribution (DirectLdSpace D)) (fun s =>
        avgOver (uniformDistribution (DirectScalarQ D)) fun t =>
          F (lineOf s, (lineOf s).base + t • (lineOf s).direction)) =
      avgOver (uniformDistribution (DirectLdSpace D)) fun s => F (lineOf s, s.point) := by
  have hparam : ∀ s, avgOver (uniformDistribution (DirectScalarQ D)) (fun t =>
      F (lineOf s, (lineOf s).base + t • (lineOf s).direction)) =
      avgOver (uniformDistribution (DirectScalarQ D)) (fun t =>
        F (lineOf s, s.point + t • dirOf s.index s.direction)) := fun s => by
    let r := directLineRepParameter (dirOf s.index s.direction) s.point
    refine (avgOver_uniform_equiv (Equiv.addRight (-r)) _).trans (avgOver_congr _ _ _ fun t => ?_)
    congr 2; rw [hdir, hbase]
    have ha : (Equiv.addRight (-r)).symm t = t + r := by simp
    rw [ha, add_comm t r, add_smul, ← add_assoc, ← directLineRepParameter_spec _ s.point]
  have hsamp : ∀ t : DirectScalarQ D, avgOver (uniformDistribution (DirectLdSpace D)) (fun s =>
      F (lineOf s, s.point + t • dirOf s.index s.direction)) =
      avgOver (uniformDistribution (DirectLdSpace D)) (fun s => F (lineOf s, s.point)) := fun t => by
    let e : DirectLdSpace D ≃ DirectLdSpace D :=
      { toFun := fun s => ⟨s.point + t • dirOf s.index s.direction, s.index, s.direction⟩
        invFun := fun s => ⟨s.point + (-t) • dirOf s.index s.direction, s.index, s.direction⟩
        left_inv := fun ⟨_, _, _⟩ => by simp [add_assoc]
        right_inv := fun ⟨_, _, _⟩ => by simp [add_assoc] }
    exact (avgOver_uniform_equiv e _).trans (avgOver_congr _ _ _ fun s => by
      congr 2; exact hline s (-t); dsimp [e]; simp [add_assoc])
  exact (avgOver_congr _ _ _ hparam).trans <| (avgOver_uniform_comm _).trans <|
    (avgOver_congr _ _ _ hsamp).trans (avgOver_uniform_const _)

theorem avgOver_directALinePointDist_resample (D : DirectLdParams)
    (F : (DirectLineDesc D × (Fin D.m → DirectScalarQ D)) → Error) :
    avgOver ((directALinePointDist D).map Prod.fst) (fun line =>
        avgOver (uniformDistribution (DirectScalarQ D)) fun t => F (line, line.base + t • line.direction)) =
      avgOver (directALinePointDist D) F := by
  simp only [directALinePointDist, Distribution.avgOver_map]
  exact avgOver_directLinePoint_resample D (fun i _ => coordinateDirection i) (directALineDescOf D)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp [directALineDescOf, lineRepMap_add_smul]) F

theorem avgOver_directDLinePointDist_resample (D : DirectLdParams)
    (F : (DirectLineDesc D × (Fin D.m → DirectScalarQ D)) → Error) :
    avgOver ((directDLinePointDist D).map Prod.fst) (fun line =>
        avgOver (uniformDistribution (DirectScalarQ D)) fun t => F (line, line.base + t • line.direction)) =
      avgOver (directDLinePointDist D) F := by
  simp only [directDLinePointDist, Distribution.avgOver_map]
  exact avgOver_directLinePoint_resample D (fun i d => directPrefixProjection i d) (directDLineDescOf D)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => by simp [directDLineDescOf, lineRepMap_add_smul]) F

end

end MIPStarRE.QPBT
