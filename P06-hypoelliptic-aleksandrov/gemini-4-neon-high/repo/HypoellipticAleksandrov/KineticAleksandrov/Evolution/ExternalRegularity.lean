module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeOperator
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.HormanderBridgeCoord
public import HypoellipticAleksandrov.KineticAleksandrov.ClassicalInputs
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BracketHormander

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Evolution
open PDE Filter
open MeasureTheory Set

section
variable {n : ℕ}

/-- `u` is a distributional solution of `L u = g` on `Ω` for the operator with formal adjoint
`Ladj`: `u` is locally integrable on `Ω` and `∫_Ω u · L^* ψ = ∫_Ω g ψ` for every smooth `ψ` with
compact support in `Ω`. -/
def IsDistributionalSolution (Ladj : (EvolutionVec n → ℝ) → EvolutionVec n → ℝ)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, u x * Ladj ψ x) = ∫ x in Ω, g x * ψ x

/-- `u` is a distributional solution of `Lop u = g` on `Ω`
(`∫_Ω u · Lop^* ψ = ∫_Ω g ψ`). -/
def IsWeakTransportedSolution (B : FullKineticCoefficient n) (b : Vec n → Vec n)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  IsDistributionalSolution (transportedAdjoint B b) Ω u g

/-- `u` is a distributional solution of `L_ε u = g` on `Ω`
(`∫_Ω u · (Lop^* ψ + ε Δ_z ψ) = ∫_Ω g ψ`). -/
def IsWeakRegularizedSolution (B : FullKineticCoefficient n) (b : Vec n → Vec n) (ε : ℝ)
    (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) : Prop :=
  IsDistributionalSolution (regularizedAdjoint B b ε) Ω u g

section Iff

variable {B : FullKineticCoefficient n} {b : Vec n → Vec n} {lam Lam : ℝ}

/-- For the fields of `Lop`, the Hörmander weak equation with `c = 0` is the distributional
equation `Lop u = g` together with smoothness of `g` on `Ω`. -/
theorem hasWeakHormanderEquation_transportedFields_iff (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) :
    HasWeakHormanderEquation Ω (transportedFields B b) (fun _ => 0) g u ↔
      IsWeakTransportedSolution B b Ω u g ∧ ContDiffOn ℝ (⊤ : ℕ∞) g Ω := by
  have key : ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      hormanderAdjointTest (transportedFields B b) (fun _ => 0) ψ = transportedAdjoint B b ψ :=
    fun ψ hψ => funext (hormanderAdjointTest_transportedFields hlam hB hell hb hψ)
  constructor
  · rintro ⟨hu, hg, h⟩
    refine ⟨⟨hu, fun ψ hψ hc hs => ?_⟩, hg⟩
    simpa only [key ψ hψ] using h ψ hψ hc hs
  · rintro ⟨⟨hu, h⟩, hg⟩
    refine ⟨hu, hg, fun ψ hψ hc hs => ?_⟩
    simpa only [key ψ hψ] using h ψ hψ hc hs

/-- **Weak-form bridge for `Lop`.**  A distributional solution of `Lop u = g` (with `g` smooth on
`Ω`) satisfies the Hörmander weak equation for `transportedFields B b`, `c = 0`. -/
theorem hasWeakHormanderEquation_transportedFields (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {Ω : Set (EvolutionVec n)} {u g : EvolutionVec n → ℝ}
    (hu : IsWeakTransportedSolution B b Ω u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) :
    HasWeakHormanderEquation Ω (transportedFields B b) (fun _ => 0) g u :=
  (hasWeakHormanderEquation_transportedFields_iff hlam hB hell hb Ω u g).2 ⟨hu, hg⟩

/-- For the fields of `L_ε` (`ε ≥ 0`), the Hörmander weak equation with `c = 0` is the
distributional equation `L_ε u = g` together with smoothness of `g` on `Ω`. -/
theorem hasWeakHormanderEquation_regularizedFields_iff {ε : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) (Ω : Set (EvolutionVec n)) (u g : EvolutionVec n → ℝ) :
    HasWeakHormanderEquation Ω (regularizedFields B b ε) (fun _ => 0) g u ↔
      IsWeakRegularizedSolution B b ε Ω u g ∧ ContDiffOn ℝ (⊤ : ℕ∞) g Ω := by
  have key : ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ →
      hormanderAdjointTest (regularizedFields B b ε) (fun _ => 0) ψ =
        regularizedAdjoint B b ε ψ :=
    fun ψ hψ => funext (hormanderAdjointTest_regularizedFields hε hlam hB hell hb hψ)
  constructor
  · rintro ⟨hu, hg, h⟩
    refine ⟨⟨hu, fun ψ hψ hc hs => ?_⟩, hg⟩
    simpa only [key ψ hψ] using h ψ hψ hc hs
  · rintro ⟨⟨hu, h⟩, hg⟩
    refine ⟨hu, hg, fun ψ hψ hc hs => ?_⟩
    simpa only [key ψ hψ] using h ψ hψ hc hs

/-- **Weak-form bridge for `L_ε`** (Proposition 2.1).  A distributional
solution of `L_ε u = g` (`∫ u (Lop^* ψ + ε Δ_z ψ) = ∫ g ψ`, `g` smooth on `Ω`) satisfies the
Hörmander weak equation for `regularizedFields B b ε`, `c = 0`. -/
theorem hasWeakHormanderEquation_regularizedFields {ε : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {Ω : Set (EvolutionVec n)} {u g : EvolutionVec n → ℝ}
    (hu : IsWeakRegularizedSolution B b ε Ω u g) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g Ω) :
    HasWeakHormanderEquation Ω (regularizedFields B b ε) (fun _ => 0) g u :=
  (hasWeakHormanderEquation_regularizedFields_iff hε hlam hB hell hb Ω u g).2 ⟨hu, hg⟩

end Iff
end

section
open HypoellipticAleksandrov
variable {n : ℕ}

/-- The measurable embedding underlying the coordinate bridge. -/
theorem measurableEmbedding_evolutionHomeomorph :
    MeasurableEmbedding (evolutionHomeomorph n) :=
  (evolutionMeasurableEquiv n).measurableEmbedding

/-- Change of variables for set integrals along the coordinate bridge. -/
theorem setIntegral_comp_evolutionHomeomorph (F : KineticPoint n → ℝ) (Ω : Set (KineticPoint n)) :
    (∫ x in evolutionHomeomorph n ⁻¹' Ω, F (evolutionHomeomorph n x)) = ∫ z in Ω, F z :=
  measurePreserving_evolutionHomeomorph.setIntegral_preimage_emb
    measurableEmbedding_evolutionHomeomorph F Ω

/-- Local integrability transfers across the coordinate bridge (in both directions). -/
theorem locallyIntegrableOn_comp_evolutionHomeomorph_iff {f : KineticPoint n → ℝ}
    {Ω : Set (KineticPoint n)} :
    LocallyIntegrableOn (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) volume ↔
      LocallyIntegrableOn f Ω volume := by
  have hmp := measurePreserving_evolutionHomeomorph (n := n)
  have hem := measurableEmbedding_evolutionHomeomorph (n := n)
  have hI : ∀ t : Set (KineticPoint n), IntegrableOn (f ∘ evolutionHomeomorph n)
      (evolutionHomeomorph n ⁻¹' t) volume ↔ IntegrableOn f t volume := fun t =>
    hmp.integrableOn_comp_preimage hem
  have hmap : ∀ x : EvolutionVec n, map (evolutionHomeomorph n)
      (nhdsWithin x (evolutionHomeomorph n ⁻¹' Ω)) =
        nhdsWithin (evolutionHomeomorph n x) Ω := fun x =>
    (evolutionHomeomorph n).isOpenEmbedding.map_nhdsWithin_preimage_eq Ω x
  constructor
  · intro h z hz
    have hz' : (evolutionHomeomorph n).symm z ∈ evolutionHomeomorph n ⁻¹' Ω := by simpa using hz
    obtain ⟨t, ht, hti⟩ := h _ hz'
    have hpre : evolutionHomeomorph n ⁻¹' ((evolutionHomeomorph n).symm ⁻¹' t) = t := by
      ext x; simp
    refine ⟨(evolutionHomeomorph n).symm ⁻¹' t, ?_, (hI _).1 (by rwa [hpre])⟩
    have := hmap ((evolutionHomeomorph n).symm z)
    rw [Homeomorph.apply_symm_apply] at this
    rw [← this, mem_map, hpre]
    exact ht
  · intro h x hx
    obtain ⟨t, ht, hti⟩ := h (evolutionHomeomorph n x) hx
    refine ⟨evolutionHomeomorph n ⁻¹' t, ?_, (hI t).2 hti⟩
    rw [← mem_map, hmap]
    exact ht

/-- Almost-everywhere equality transfers across the coordinate bridge. -/
theorem ae_eq_comp_evolutionHomeomorph_iff {f g : KineticPoint n → ℝ}
    {Ω : Set (KineticPoint n)} :
    (f ∘ evolutionHomeomorph n) =ᵐ[volume.restrict (evolutionHomeomorph n ⁻¹' Ω)]
        (g ∘ evolutionHomeomorph n) ↔ f =ᵐ[volume.restrict Ω] g := by
  have hmp := (measurePreserving_evolutionHomeomorph (n := n)).restrict_preimage_emb
    measurableEmbedding_evolutionHomeomorph Ω
  rw [← hmp.map_eq, EventuallyEq, EventuallyEq,
    measurableEmbedding_evolutionHomeomorph.ae_map_iff]
  rfl

/-- Smoothness of `f ∘ e` on `e ⁻¹' Ω` is smoothness of `f` on `Ω` read through the continuous
linear equivalence `evolutionProdCLE n : EvolutionVec n ≃L[ℝ] ℝ × (ℝ^d × ℝ^d)`, i.e. in the
convention of `IsSmoothFullKineticCoefficient`. -/
theorem contDiffOn_comp_evolutionHomeomorph_iff {f : KineticPoint n → ℝ}
    {Ω : Set (KineticPoint n)} :
    ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) ↔
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × (Vec n × Vec n) => f ⟨q.1, q.2.1, q.2.2⟩)
        (KineticPoint.equivProd n '' Ω) := by
  have h1 : (f ∘ evolutionHomeomorph n) =
      (fun q : ℝ × (Vec n × Vec n) => f ⟨q.1, q.2.1, q.2.2⟩) ∘ evolutionProdCLE n :=
    rfl
  have h2 : evolutionHomeomorph n ⁻¹' Ω =
      evolutionProdCLE n ⁻¹' (KineticPoint.equivProd n '' Ω) := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx; exact ⟨_, hx, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      have : z = evolutionHomeomorph n x := (KineticPoint.equivProd n).injective hzx
      rw [← this]; exact hz
  rw [h1, h2]
  exact (evolutionProdCLE n).contDiffOn_comp_iff

/-! ### Weak equations -/

/-- **Weak equations transfer.**  `u ∘ e` is a distributional solution of `L v = g ∘ e` on
`e ⁻¹' Ω` (packed coordinates, test functions on `ℝ^{1+2d}`) iff `u` is locally integrable on
`Ω` for the `KineticPoint` volume and the weak identity holds with the integrals over `Ω` taken
for the `KineticPoint` volume. -/
theorem isDistributionalSolution_comp_iff
    (Ladj : (EvolutionVec n → ℝ) → EvolutionVec n → ℝ) (Ω : Set (KineticPoint n))
    (u g : KineticPoint n → ℝ) :
    IsDistributionalSolution Ladj (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔
      LocallyIntegrableOn u Ω volume ∧
        ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
          (∫ z in Ω, u z * Ladj ψ ((evolutionHomeomorph n).symm z)) =
            ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z) := by
  unfold IsDistributionalSolution
  rw [locallyIntegrableOn_comp_evolutionHomeomorph_iff]
  refine and_congr_right fun _ => forall_congr' fun ψ => imp_congr_right fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have h1 := setIntegral_comp_evolutionHomeomorph
    (fun z => u z * Ladj ψ ((evolutionHomeomorph n).symm z)) Ω
  have h2 := setIntegral_comp_evolutionHomeomorph
    (fun z => g z * ψ ((evolutionHomeomorph n).symm z)) Ω
  simp only [Homeomorph.symm_apply_apply] at h1 h2
  rw [Function.comp_def, Function.comp_def, h1, h2]

/-- The kinetic-side weak equation for `Lop`: `u` is locally integrable on `Ω ⊆ KineticPoint n` and
`∫_Ω u(z) · Lop^*ψ(e⁻¹ z) dz = ∫_Ω g(z) ψ(e⁻¹ z) dz` for every smooth `ψ` on `ℝ^{1+2d}`
with compact support inside `e ⁻¹' Ω`. -/
def IsKineticWeakTransportedSolution (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) : Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
      (∫ z in Ω, u z * transportedAdjoint B b ψ ((evolutionHomeomorph n).symm z)) =
        ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z)

/-- The kinetic-side weak equation for `L_ε = Lop + ε Δ_z`. -/
def IsKineticWeakRegularizedSolution (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε : ℝ) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) :
    Prop :=
  LocallyIntegrableOn u Ω volume ∧
    ∀ ψ : EvolutionVec n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ evolutionHomeomorph n ⁻¹' Ω →
      (∫ z in Ω, u z * regularizedAdjoint B b ε ψ ((evolutionHomeomorph n).symm z)) =
        ∫ z in Ω, g z * ψ ((evolutionHomeomorph n).symm z)

theorem isWeakTransportedSolution_comp_iff (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) :
    IsWeakTransportedSolution B b (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔ IsKineticWeakTransportedSolution B b Ω u g :=
  isDistributionalSolution_comp_iff (transportedAdjoint B b) Ω u g

theorem isWeakRegularizedSolution_comp_iff (B : FullKineticCoefficient n)
    (b : Vec n → Vec n) (ε : ℝ) (Ω : Set (KineticPoint n)) (u g : KineticPoint n → ℝ) :
    IsWeakRegularizedSolution B b ε (evolutionHomeomorph n ⁻¹' Ω) (u ∘ evolutionHomeomorph n)
        (g ∘ evolutionHomeomorph n) ↔ IsKineticWeakRegularizedSolution B b ε Ω u g :=
  isDistributionalSolution_comp_iff (regularizedAdjoint B b ε) Ω u g

/-- **Kinetic weak equation ⇒ Hörmander weak equation (`ε = 0`).**  A kinetic distributional
solution of `Lop u = g` on `Ω ⊆ KineticPoint n`, with `g ∘ e` smooth on `e ⁻¹' Ω`, gives the
carrier `HasWeakHormanderEquation` for `u ∘ e` on `e ⁻¹' Ω`. -/
theorem hasWeakHormanderEquation_comp_transportedFields {lam Lam : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {Ω : Set (KineticPoint n)} {u g : KineticPoint n → ℝ}
    (hu : IsKineticWeakTransportedSolution B b Ω u g)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω)) :
    HasWeakHormanderEquation (evolutionHomeomorph n ⁻¹' Ω) (transportedFields B b)
      (fun _ => 0) (g ∘ evolutionHomeomorph n) (u ∘ evolutionHomeomorph n) :=
  hasWeakHormanderEquation_transportedFields hlam hB hell hb
    ((isWeakTransportedSolution_comp_iff B b Ω u g).2 hu) hg

/-- **Kinetic weak equation ⇒ Hörmander weak equation (`ε ≥ 0`).**  As above for
`L_ε = Lop + ε Δ_z` and `regularizedFields B b ε`. -/
theorem hasWeakHormanderEquation_comp_regularizedFields {lam Lam ε : ℝ} (hε : 0 ≤ ε)
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB : IsSmoothFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hb : IsSmoothDrift b) {Ω : Set (KineticPoint n)} {u g : KineticPoint n → ℝ}
    (hu : IsKineticWeakRegularizedSolution B b ε Ω u g)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω)) :
    HasWeakHormanderEquation (evolutionHomeomorph n ⁻¹' Ω) (regularizedFields B b ε)
      (fun _ => 0) (g ∘ evolutionHomeomorph n) (u ∘ evolutionHomeomorph n) :=
  hasWeakHormanderEquation_regularizedFields hε hlam hB hell hb
    ((isWeakRegularizedSolution_comp_iff B b ε Ω u g).2 hu) hg

/-- **Conclusion transfer.**  A smooth representative of `u ∘ e` on `e ⁻¹' Ω` (the conclusion of
the Hörmander theorem on the packed space) yields a representative `f ∘ e.symm` of `u` on `Ω`
that is smooth in packed coordinates and equals `u` almost everywhere on `Ω`. -/
theorem exists_kinetic_representative {Ω : Set (KineticPoint n)} {u : KineticPoint n → ℝ}
    (h : ∃ f : EvolutionVec n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f (evolutionHomeomorph n ⁻¹' Ω) ∧
      (u ∘ evolutionHomeomorph n) =ᵐ[volume.restrict (evolutionHomeomorph n ⁻¹' Ω)] f) :
    ∃ f : KineticPoint n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' Ω) ∧
        u =ᵐ[volume.restrict Ω] f := by
  obtain ⟨f, hf, hae⟩ := h
  refine ⟨f ∘ (evolutionHomeomorph n).symm, ?_, ?_⟩
  · simpa [Function.comp_def] using hf
  · rw [← ae_eq_comp_evolutionHomeomorph_iff]
    simpa [Function.comp_def] using hae
end

section
open HypoellipticAleksandrov
open scoped MatrixOrder
variable {n : ℕ}

/-- **Smooth representative** (Proposition 2.1).  Assuming Hörmander's theorem
`hH`, a locally integrable distributional solution `u` of `L_ε u = 0` (`ε > 0`) on an open
`U ⊆ KineticPoint n` has a representative `v`, smooth in packed coordinates on the preimage of `U`,
with `u = v` almost everywhere on `U`. -/
theorem exists_smooth_viscous_kinetic_representative
    (hH : HormanderHypoellipticityStatement) {lam Lam : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (U : Set (KineticPoint n)) (hU : IsOpen U) (ε : ℝ) (hε : 0 < ε) (u : KineticPoint n → ℝ)
    (hu : IsKineticWeakRegularizedSolution B b ε U u (fun _ => 0)) :
    ∃ v : KineticPoint n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U) ∧
        u =ᵐ[volume.restrict U] v := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_regularizedFields hlam hB_smooth hB_ell hb_smooth hε
      (evolutionHomeomorph n ⁻¹' U)
  have hEq := hasWeakHormanderEquation_comp_regularizedFields hε.le hlam hB_smooth hB_ell
    hb_smooth hu (contDiffOn_const (c := (0 : ℝ)))
  exact exists_kinetic_representative
    (hH ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) _ _ _ _ hX hspan
      contDiffOn_const hEq)

/-- **Smooth representative** (Proposition 2.1, Hörmander part).  Assuming the Hörmander
theorem `hH`, a locally integrable distributional solution `u` of `Lop u = 0` for the transported
operator on an open `U ⊆ KineticPoint n` has a representative `v`, smooth in packed coordinates
on the preimage of `U`, with `u = v` almost everywhere on `U`.  The bracket check uses `0 < m` and
unit-direction drift coercivity. -/
theorem exists_smooth_kinetic_representative
    (hH : HormanderHypoellipticityStatement) {lam Lam m : ℝ}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n} (hlam : 0 < lam)
    (hB_smooth : IsSmoothFullKineticCoefficient B)
    (hB_ell : HasEverywhereLoewnerBounds lam Lam B) (hb_smooth : IsSmoothDrift b)
    (hm : 0 < m) (hb_coercive : HasUnitDirectionDriftCoercivity m b)
    (U : Set (KineticPoint n)) (hU : IsOpen U) (u : KineticPoint n → ℝ)
    (hu : IsKineticWeakTransportedSolution B b U u (fun _ => 0)) :
    ∃ v : KineticPoint n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U) ∧
        u =ᵐ[volume.restrict U] v := by
  obtain ⟨hX, hspan⟩ :=
    hormander_hypotheses_transportedFields hlam hB_smooth hB_ell hb_smooth hm hb_coercive
      (evolutionHomeomorph n ⁻¹' U)
  have hEq := hasWeakHormanderEquation_comp_transportedFields hlam hB_smooth hB_ell
    hb_smooth hu (contDiffOn_const (c := (0 : ℝ)))
  exact exists_kinetic_representative
    (hH ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) _ _ _ _ hX hspan
      contDiffOn_const hEq)

/-- Identification of a continuous candidate with a smooth representative: two functions that
are continuous in packed coordinates on the preimage of an open `U` and agree almost everywhere
on `U` agree at every point of `U`. -/
theorem eqOn_of_ae_eq_of_continuousOn_kinetic {U : Set (KineticPoint n)} (hU : IsOpen U)
    {v w : KineticPoint n → ℝ}
    (hv : ContinuousOn (v ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U))
    (hw : ContinuousOn (w ∘ evolutionHomeomorph n) (evolutionHomeomorph n ⁻¹' U))
    (hae : v =ᵐ[volume.restrict U] w) : EqOn v w U := by
  have h := Measure.eqOn_open_of_ae_eq (ae_eq_comp_evolutionHomeomorph_iff.2 hae)
    ((evolutionHomeomorph n).continuous.isOpen_preimage U hU) hv hw
  intro x hx
  have := h (show (evolutionHomeomorph n).symm x ∈ evolutionHomeomorph n ⁻¹' U by simpa using hx)
  simpa using this
end

end HypoellipticAleksandrov.KineticAleksandrov.Evolution
