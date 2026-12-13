module

public import VaughtConjecture.Knight.ProvisionalLift
public import VaughtConjecture.Knight.FiniteBandReadback
public import VaughtConjecture.Knight.Directedness
public import VaughtConjecture.Knight.FiniteOffset

@[expose] public section

namespace VaughtConjecture.Knight

open TypeTower Value ExtOrd

namespace StageType

variable {α β : Ordinal.{0}} {n : ℕ}

theorem provisional_le_mapCell_of_least {m : ℕ} {p : S α m} {q : S α n}
    {f : Fin m ↪ Fin n} (hα : Order.IsSuccLimit α) (hf : typeMap f q = some p)
    (d : Cell p.scheme.scheme) :
    p.someProvisionalValue d ≤ q.someProvisionalValue (mapCell hf d) := by
  obtain ⟨hr, rfl⟩ : ∃ hr, q.restrictFace f hr = p :=
    ⟨visible_of_typeMap_eq_some hf, restrictFace_eq_of_typeMap_eq_some hf⟩
  have hred : reduceType hα (le_add_of_nonneg_right zero_le) ((q.provisionalLift hα).restrictFace f hr) =
      q.restrictFace f hr :=
    StageType.ext rfl (heq_of_eq (funext fun e => q.truncExt_someProvisionalValue _))
  have he : (reduceType hα (le_add_of_nonneg_right zero_le)
      ((q.provisionalLift hα).restrictFace f hr)).someProvisionalValue =
      (q.restrictFace f hr).someProvisionalValue :=
    eq_of_heq (congr_arg_heq (fun t : S α m => t.someProvisionalValue) hred)
  have key (r : S (α + Ordinal.omega0) m) (e : Cell r.scheme.scheme) :
      (reduceType hα (le_add_of_nonneg_right zero_le) r).someProvisionalValue e ≤ r.label e := by
    let p' := reduceType hα (le_add_of_nonneg_right zero_le) r
    by_cases htop : p'.label e = ⊤
    · by_cases hlarge : ofOrd (α + p'.topGrade) ≤ r.label e
      · exact (someProvisionalValue_le _ _).trans hlarge
      · obtain ⟨i, hi⟩ := exists_nat_of_mem_band (truncExt_eq_top_iff.mp htop)
          ((lt_of_not_ge hlarge).trans (ofOrd_lt_ofOrd.mpr ((add_lt_add_iff_left α).mpr (Ordinal.natCast_lt_omega0 _))))
        have hiK : i < p'.topGrade := by
          have h := lt_of_not_ge hlarge; rw [hi, ofOrd_lt_ofOrd, add_lt_add_iff_left] at h; exact_mod_cast h
        exact (hi.trans (isProvisionalValue_iff.mp
          (isProvisionalValue_band_of_expansion hα (le_add_of_nonneg_right zero_le) e hi hiK))).ge
    · rw [someProvisionalValue_of_ne_top htop]
      exact (truncExt_id_of_lt (lt_of_not_ge fun h => htop (truncExt_eq_top_of_ge h))).le
  change (q.restrictFace f hr).someProvisionalValue d ≤ ((q.provisionalLift hα).restrictFace f hr).label d
  simpa only [he] using key ((q.provisionalLift hα).restrictFace f hr) d

end StageType

namespace KnightRealization

open StageType

universe w
variable {α : LimitStage} {M : Type w} {R : KnightRealization α M}

theorem LabelledExt.emb_unique {x y : R.LabelledExt} {f f' : Fin x.arity ↪ Fin y.arity}
    (hf : f.trans y.tuple = x.tuple) (hf' : f'.trans y.tuple = x.tuple) : f = f' :=
  Function.Embedding.ext fun i => y.tuple.injective
    ((DFunLike.congr_fun hf i).trans (DFunLike.congr_fun hf' i).symm)

theorem StabilizesTo.provisional_le (hcons : R.IsExactParentConsistent)
    {n m : ℕ} {t : Fin n ↪ M} {p : S α.1 n} {u : Fin m ↪ M} {q : S α.1 m}
    (hu : R.eval u = some q) {f : Fin n ↪ Fin m} (hf : f.trans u = t)
    (hpq : typeMap f q = some p) {d : Cell p.scheme.scheme} {v γ : ExtOrd}
    (hv : q.IsProvisionalValue (mapCell hpq d) v) (hγ : R.StabilizesTo t p d γ) : v ≤ γ := by
  obtain ⟨k, z, g, e, r, hpr, hz, hgz, hez, hγz⟩ := hγ u
  have hqr : typeMap g r = some q := by have h := hcons z r g hz; rw [hgz, hu] at h; exact h.symm
  have hfg : (f.trans g).trans z = t := by rw [Function.Embedding.trans_assoc, hgz, hf]
  obtain rfl : e = f.trans g := Function.Embedding.ext fun i => z.injective
    ((DFunLike.congr_fun hez i).trans (DFunLike.congr_fun hfg i).symm)
  have hγz' : r.IsProvisionalValue (mapCell hqr (mapCell hpq d)) γ := by
    rw [← mapCell_trans hqr hpq hpr d]; exact hγz
  rw [isProvisionalValue_iff.mp hv, isProvisionalValue_iff.mp hγz']
  exact provisional_le_mapCell_of_least α.2 hqr (mapCell hpq d)

theorem StabilizesTo.unique_of_consistent (hcons : R.IsExactParentConsistent)
    {n : ℕ} {t : Fin n ↪ M} {p : S α.1 n} {d : Cell p.scheme.scheme} {γ γ' : ExtOrd}
    (h : R.StabilizesTo t p d γ) (h' : R.StabilizesTo t p d γ') : γ = γ' :=
  le_antisymm
    (let ⟨_, _, _, _, _, hpq, hu, _, hf, hv⟩ := h t; StabilizesTo.provisional_le hcons hu hf hpq hv h')
    (let ⟨_, _, _, _, _, hpq, hu, _, hf, hv⟩ := h' t; StabilizesTo.provisional_le hcons hu hf hpq hv h)

theorem HasStableValue.unique_of_consistent (hcons : R.IsExactParentConsistent)
    {n : ℕ} {t : Fin n ↪ M} {p : S α.1 n} {d : Cell p.scheme.scheme} {γ γ' : ExtOrd}
    (h : R.HasStableValue t p d γ) (h' : R.HasStableValue t p d γ') : γ = γ' := by
  rcases h with ⟨hlt, hs⟩ | ⟨rfl, hno⟩ <;> rcases h' with ⟨hlt', hs'⟩ | ⟨rfl, hno'⟩
  · exact StabilizesTo.unique_of_consistent hcons @hs @hs'
  · exact absurd @hs (hno' γ hlt)
  · exact absurd @hs' (hno γ' hlt')
  · rfl

set_option linter.unusedVariables false in
theorem HasStableValue.unique (hcons : R.IsExactParentConsistent)
    (hcov : R.IsInitialSegmentCovering) {n : ℕ} {t : Fin n ↪ M} {p : S α.1 n}
    (hpt : R.eval t = some p) {Xi : Cell p.scheme.scheme} {γ γ' : ExtOrd}
    (h : R.HasStableValue t p Xi γ) (h' : R.HasStableValue t p Xi γ') : γ = γ' :=
  HasStableValue.unique_of_consistent hcons h h'

end KnightRealization
end VaughtConjecture.Knight
