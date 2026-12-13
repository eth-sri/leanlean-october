module
public import Glennie.Compact.NearbyOrbitsClosed

@[expose] public section
namespace Glennie.Compact.LocalOrbitQuotientR01
noncomputable section
open Glennie Glennie.Compact.Affine20 Glennie.Compact.FlatOrbit
  Glennie.Compact.Sections Glennie.Compact.NearbyOrbits Glennie.Compact.FrameTopology
set_option autoImplicit false

abbrev ChartPoint := Fin 20 → ℝ

structure LocalData where
  V : Set ChartPoint
  openV : IsOpen V
  base : encode20 (ledger54 flatBase) ∈ V
  pos : ChartPoint → Triple
  neg : ChartPoint → Triple
  contPos : ContinuousOn pos V
  contNeg : ContinuousOn neg V
  framePos : ∀ b ∈ V, ∀ a : Fin 3, Frame (pos b a)
  frameNeg : ∀ b ∈ V, ∀ a : Fin 3, Frame (neg b a)
  chartPos : ∀ b ∈ V, encode20 (ledger54 (pos b)) = b
  chartNeg : ∀ b ∈ V, encode20 (ledger54 (neg b)) = b
  phiPos : ∀ b ∈ V, 0 < phiOf (pos b)
  phiNeg : ∀ b ∈ V, phiOf (neg b) < 0
  cover : ∀ b ∈ V, fibre54 b = autOrbit (neg b) ∪ autOrbit (pos b)

def localData : LocalData := Classical.choice <| by
  obtain ⟨V, ho, hb, p, n, hcp, hcn, hfp, hfn, hep, hen, _, _, hpp, hnn, hcov, _, _⟩ :=
    NearbyOrbitsClosed.nearby_fibres_two_orbits_unconditional
  exact ⟨⟨V, ho, hb, p, n, hcp, hcn, hfp, hfn, hep, hen, hpp, hnn, hcov⟩⟩

abbrev Admitted (d : LocalData) :=
  {T : Triple // (∀ a : Fin 3, Frame (T a)) ∧ encode20 (ledger54 T) ∈ d.V}

def orbitSetoid (d : LocalData) : Setoid (Admitted d) where
  r T S := ∃ g : CompactAutomorphism, mapAtoms g T.1 = S.1
  iseqv := ⟨fun T => ⟨.refl, mapAtoms_refl T.1⟩,
    fun ⟨g, hg⟩ => ⟨g.symm, by rw [← hg, mapAtoms_symm_mapAtoms]⟩,
    fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨h.comp g, by rw [← mapAtoms_comp, hg, hh]⟩⟩

abbrev OrbitQuotient (d : LocalData) := Quotient (orbitSetoid d)

instance (d : LocalData) : Setoid (Admitted d) := orbitSetoid d

theorem continuous_chart : Continuous (fun T : Triple => encode20 (ledger54 T)) :=
  (continuous_pi fun i : Fin 20 => by
    fin_cases i <;> dsimp [encode20, centred] <;> fun_prop : Continuous encode20).comp
    continuous_ledger54

def chart (d : LocalData) (T : Admitted d) : d.V := ⟨encode20 (ledger54 T.1), T.2.2⟩

def posSection (d : LocalData) (b : d.V) : Admitted d :=
  ⟨d.pos b.1, d.framePos b.1 b.2, by rw [d.chartPos b.1 b.2]; exact b.2⟩

def negSection (d : LocalData) (b : d.V) : Admitted d :=
  ⟨d.neg b.1, d.frameNeg b.1 b.2, by rw [d.chartNeg b.1 b.2]; exact b.2⟩

private theorem admitted_cover (d : LocalData) (T : Admitted d) :
    T.1 ∈ autOrbit (d.neg (chart d T).1) ∪ autOrbit (d.pos (chart d T).1) := by
  rw [← d.cover (chart d T).1 (chart d T).2]; exact ⟨T.2.1, ledger54_eq_decode20 T.2.1 rfl⟩

theorem mem_pos_of_phi_pos (d : LocalData) (T : Admitted d) (h : 0 < phiOf T.1) :
    T.1 ∈ autOrbit (d.pos (chart d T).1) := by
  rcases admitted_cover d T with hn | hp
  · linarith [phiOf_eq_of_mem_autOrbit hn, d.phiNeg _ (chart d T).2]
  · exact hp

theorem mem_neg_of_phi_neg (d : LocalData) (T : Admitted d) (h : phiOf T.1 < 0) :
    T.1 ∈ autOrbit (d.neg (chart d T).1) := by
  rcases admitted_cover d T with hn | hp
  · exact hn
  · linarith [phiOf_eq_of_mem_autOrbit hp, d.phiPos _ (chart d T).2]

def sheet (d : LocalData) (T : Admitted d) : Bool := decide (0 < phiOf T.1)

theorem sheet_true_iff (d : LocalData) (T : Admitted d) :
    sheet d T = true ↔ 0 < phiOf T.1 := by simp [sheet]

theorem sheet_false_iff (d : LocalData) (T : Admitted d) :
    sheet d T = false ↔ phiOf T.1 < 0 := by
  have hne : phiOf T.1 ≠ 0 := by
    rcases admitted_cover d T with hn | hp
    · rw [phiOf_eq_of_mem_autOrbit hn]; exact ne_of_lt (d.phiNeg _ (chart d T).2)
    · rw [phiOf_eq_of_mem_autOrbit hp]; exact ne_of_gt (d.phiPos _ (chart d T).2)
  simp only [sheet, decide_eq_false_iff_not]
  exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hne, fun h => not_lt.mpr h.le⟩

def invariant (d : LocalData) (T : Admitted d) : d.V × Bool := (chart d T, sheet d T)

theorem invariant_eq_of_rel (d : LocalData) {T S : Admitted d}
    (h : (orbitSetoid d).r T S) : invariant d T = invariant d S := by
  obtain ⟨g, hg⟩ := h
  exact Prod.ext (Subtype.ext (by change encode20 (ledger54 T.1) = encode20 (ledger54 S.1); rw [← hg, ledger54_map]))
    (by dsimp [invariant]; simp only [sheet, ← hg, phiOf_mapAtoms])

def forward (d : LocalData) : OrbitQuotient d → d.V × Bool :=
  Quotient.lift (invariant d) (fun _ _ h => invariant_eq_of_rel d h)

theorem continuous_forward (d : LocalData) : Continuous (forward d) := by
  refine Continuous.quotient_lift ?_ _
  refine ((continuous_chart.comp continuous_subtype_val).subtype_mk _).prodMk ?_
  rw [continuous_bool_rng true]
  have hc : Continuous (fun T : Admitted d => phiOf T.1) := continuous_phiOf.comp continuous_subtype_val
  have hpre : sheet d ⁻¹' ({true} : Set Bool) = {T : Admitted d | 0 < phiOf T.1} := by
    ext T; simp [sheet]
  rw [hpre]
  refine ⟨isOpen_compl_iff.mp ?_, isOpen_lt continuous_const hc⟩
  have hcmp : ({T : Admitted d | 0 < phiOf T.1} : Set (Admitted d))ᶜ = {T | phiOf T.1 < 0} := by
    ext T; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [← sheet_false_iff d T, ← Bool.not_eq_true, sheet_true_iff d T]
  rw [hcmp]; exact isOpen_lt hc continuous_const

def inverse (d : LocalData) (z : d.V × Bool) : OrbitQuotient d :=
  if z.2 then Quotient.mk' (posSection d z.1) else Quotient.mk' (negSection d z.1)

theorem continuous_inverse (d : LocalData) : Continuous (inverse d) :=
  continuous_prod_of_discrete_right.mpr fun s => by
    cases s
    · exact continuous_quotient_mk'.comp
        ((d.contNeg.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk fun x => (negSection d x).2)
    · exact continuous_quotient_mk'.comp
        ((d.contPos.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk fun x => (posSection d x).2)

theorem forward_inverse (d : LocalData) (z : d.V × Bool) : forward d (inverse d z) = z := by
  rcases z with ⟨b, s⟩; cases s
  · exact Prod.ext (Subtype.ext (d.chartNeg b.1 b.2)) ((sheet_false_iff d _).2 (d.phiNeg b.1 b.2))
  · exact Prod.ext (Subtype.ext (d.chartPos b.1 b.2)) ((sheet_true_iff d _).2 (d.phiPos b.1 b.2))

theorem inverse_forward (d : LocalData) (q : OrbitQuotient d) : inverse d (forward d q) = q := by
  refine Quotient.inductionOn q fun T => ?_
  by_cases hp : 0 < phiOf T.1
  · have hs : sheet d T = true := (sheet_true_iff d T).2 hp
    simp only [forward, inverse, Quotient.lift_mk, invariant, hs, ↓reduceIte]
    exact Quotient.sound (mem_pos_of_phi_pos d T hp)
  · have hs : sheet d T = false := by simp [sheet, hp]
    simp only [forward, inverse, Quotient.lift_mk, invariant, hs, Bool.false_eq_true, ↓reduceIte]
    exact Quotient.sound (mem_neg_of_phi_neg d T ((sheet_false_iff d T).1 hs))

end
end Glennie.Compact.LocalOrbitQuotientR01
