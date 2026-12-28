module

public import RequestProject.FoxRequirementMod
public import RequestProject.CombCoveringLift
public import RequestProject.NerveSupport

@[expose] public noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace FiniteChains
open MonoidAlgebra
/-!
# The Hurewicz dictionary `H₁(K_N) = N/[N, N]`, proved

For a finite presentation `⟨x_1, …, x_n | r_1, …, r_m⟩` with free group `F`, relator
subgroup `R = ⟪r_1, …, r_m⟫` and a normal subgroup `Ñ ◁ F` containing the relators, the
chain complex of the cover `K_N` was built in `RequestProject/CoverChainComplex.lean`:

* its cycles are the Fox vectors of the elements of `Ñ` (Crowell);
* its boundaries are the Fox vectors of the elements of `R`
  (`RequestProject/CoverHomologyOne.lean`).

With the Magnus/Blanchfield theorem of `RequestProject/MagnusKernel.lean` (the Fox vector
map has kernel exactly `[Ñ, Ñ]`) this identifies the first homology of the cover:

`H₁(K_N) = Ñ / (R·[Ñ, Ñ]) = N/[N, N]`,  where `N = Ñ/R`.

The two statements proved here are

* `FiniteChains.foxVec_mem_range_bdry2_iff` — for `w ∈ Ñ` the Fox vector of `w` is a
  boundary exactly when `w ∈ R·[Ñ, Ñ]`; this is the injectivity half of the dictionary, the
  surjectivity half being the Crowell sequence;
* `FiniteChains.mem_relComm_of_pow_mem` — the resulting torsion freeness of `N/[N, N]`:
  if the Fox boundary of the cover is injective modulo every prime, then `wⁿ ∈ R·[Ñ, Ñ]`
  with `n ≠ 0` forces `w ∈ R·[Ñ, Ñ]`.

Up to the passage from `Ñ ◁ F` to `N = Ñ/R ◁ G = F/R`, this is exactly the input that
Section 2 of the paper takes from the Hurewicz theorem and the universal coefficient
theorem.
-/

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal]
variable {J : Type*} [Fintype J] (ρ : J → FreeGroup α)

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# From the requirements (2.2) to an acyclic cover

Section 2 of the paper produces a perfect normal subgroup `N ≤ G = π₁(K)` satisfying all
the requirements (2.2) and concludes that the corresponding cover `K_N` is acyclic:
`H₁(K_N) = N/[N, N] = 0` and `H₂(K_N) = ker ∂_{2,N} = 0`.

This file proves that implication algebraically, for the chain complex of the cover built
in `RequestProject/CoverChainComplex.lean`.  Requirements are the ones of
`RequestProject/FoxRequirement.lean`, applied to the Fox matrix `b i j = ∂r_j/∂x_i` of a
finite presentation, and perfectness of `N = Ñ / ⟪r_1, …, r_m⟫` is expressed as
`Ñ ≤ ⟪r_1, …, r_m⟫ ⊔ [Ñ, Ñ]`.
-/

variable {α : Type*} [Fintype α] [DecidableEq α] {J : Type*} [Fintype J]
variable (Nsub : Subgroup (FreeGroup α)) [Nsub.Normal] (ρ : J → FreeGroup α)

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Formula (2.3): a chain of two-complexes produces normal subgroups of `G = π₁(K)`

Section 2 of the paper argues as follows.  Let `K = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` be a chain of
two-complexes in which every inclusion induces the zero map on `π₂`, put
`G = π₁(K)` and `M_r = ker (G → π₁(X_r))`.  Then

  `∂_{2,M_r}(v_{M_r}) = 0  ⟹  v_{M_{r+1}} = 0`   (0 ≤ r < n),

because a coefficient vector `v` whose reduced boundary vanishes at stage `r`
becomes, after extension by zero over the cells of `X_r` that do not come from
`K`, a cycle of the chain complex of the universal cover of `X_r` — that is, an
element of `π₂(X_r)` — and the inclusion `X_r ⊂ X_{r+1}` kills it.

This file proves that implication.  The topological input is packaged in the
structure `ChainInput`, which records exactly the *cell-level* data of such a
chain:

* the groups `π₁(X_r)`, the maps `G → π₁(X_r)` induced by `K ⊂ X_r` and the
  maps `π₁(X_r) → π₁(X_{r+1})` induced by `X_r ⊂ X_{r+1}`, compatibly;
* the one- and two-cells of `X_r`, with the cells of `K` among the cells of
  `X_r` and the two-cells of `X_r` among those of `X_{r+1}`;
* the Fox boundary matrix of `X_r`, which on the old cells is the matrix of `K`
  read in `ℤ[π₁(X_r)]` (`bdry_old`) and which vanishes on the pairs formed by a
  new one-cell and an old two-cell (`bdry_new`), since a relator of `K` is a
  word in the generators of `K`;
* the hypothesis that the inclusion is zero on `π₂ = ker ∂₂`, at chain level
  (`zero_pi2`).

Everything else — the passage from a vanishing reduced boundary to a genuine
cycle, and the conclusion at the next stage — is proved here.  The resulting
statement `chainInput_foxSat_of_not_foxSat` is precisely the hypothesis
`chain_subgroups` of `FiniteChains.NecessityInputs`, so for the Fox
requirements that hypothesis is now a theorem about the cell-level data of the
chain.
-/

variable {G : Type u} [Group G] {I J : Type u}

/-! ### Reduction of coefficients along a group homomorphism -/

/-- Reduction of coefficients is functorial. -/
theorem mapDomainRingHom_comp_apply {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : B →* C) (x : MonoidAlgebra ℤ A) :
    MonoidAlgebra.mapDomainRingHom ℤ g (MonoidAlgebra.mapDomainRingHom ℤ f x)
      = MonoidAlgebra.mapDomainRingHom ℤ (g.comp f) x := by
  simp

/-! ### The cell-level data of a chain of two-complexes -/

variable (b : I → J → MonoidAlgebra ℤ G)

/-- The cell-level data of a chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` of two-complexes, all of whose
inclusions induce the zero map on `π₂`.  Here `I` indexes the one-cells and `J` the
two-cells of `K`, and `b i j = ∂r_j/∂x_i` is its Fox boundary matrix over `ℤ[G]`,
`G = π₁(K)`. -/
structure ChainInput (n : ℕ) (Fund : ℕ → Type u) [∀ r, Group (Fund r)]
    (Gen Cell : ℕ → Type u) where
  /-- The map `π₁(K) → π₁(X_r)` induced by the inclusion. -/
  phi : ∀ r, G →* Fund r
  /-- The map `π₁(X_r) → π₁(X_{r+1})` induced by the inclusion. -/
  psi : ∀ r, Fund r →* Fund (r + 1)
  /-- The inclusions are compatible. -/
  phi_succ : ∀ r, (psi r).comp (phi r) = phi (r + 1)
  /-- The one-cells of `K` are one-cells of `X_r`. -/
  genIncl : ∀ r, I → Gen r
  /-- The two-cells of `K` are two-cells of `X_r`. -/
  cellIncl : ∀ r, J → Cell r
  cellIncl_injective : ∀ r, Function.Injective (cellIncl r)
  /-- The two-cells of `X_r` are two-cells of `X_{r+1}`. -/
  cellStep : ∀ r, Cell r → Cell (r + 1)
  cellStep_injective : ∀ r, Function.Injective (cellStep r)
  /-- The Fox boundary matrix of `X_r`, over `ℤ[π₁(X_r)]`. -/
  bdry : ∀ r, Gen r → Cell r → MonoidAlgebra ℤ (Fund r)
  /-- On the cells of `K` the boundary matrix of `X_r` is the one of `K`, read in
  `ℤ[π₁(X_r)]`. -/
  bdry_old : ∀ r i j, bdry r (genIncl r i) (cellIncl r j)
      = MonoidAlgebra.mapDomainRingHom ℤ (phi r) (b i j)
  /-- A two-cell of `K` is attached along a word in the one-cells of `K`, so its boundary
  has no component along a new one-cell. -/
  bdry_new : ∀ r (a : Gen r), (∀ i, a ≠ genIncl r i) → ∀ j, bdry r a (cellIncl r j) = 0
  /-- **The inclusion `X_r ⊂ X_{r+1}` is zero on `π₂`**, at the level of chains: a cycle of
  the chain complex of the universal cover of `X_r` has zero image in the chain module of
  `X_{r+1}`. -/
  zero_pi2 : ∀ r, r < n → ∀ u : Cell r →₀ MonoidAlgebra ℤ (Fund r),
      (∀ a : Gen r, ∑ c ∈ u.support, u c * bdry r a c = 0) →
      Finsupp.mapDomain (cellStep r)
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (psi r)) (map_zero _) u) = 0

variable {b} {n : ℕ} {Fund : ℕ → Type u} [∀ r, Group (Fund r)] {Gen Cell : ℕ → Type u}

namespace ChainInput

variable (h : ChainInput b n Fund Gen Cell)

/-- A coefficient vector of `K`, pushed to `ℤ[π₁(X_r)]` and extended by zero over the
two-cells of `X_r` that do not come from `K`. -/
def oldVec (r : ℕ) (v : J →₀ MonoidAlgebra ℤ G) :
    Cell r →₀ MonoidAlgebra ℤ (Fund r) :=
  Finsupp.mapDomain (h.cellIncl r)
    (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.phi r)) (map_zero _) v)

theorem oldVec_apply_cellIncl (r : ℕ) (v : J →₀ MonoidAlgebra ℤ G) (j : J) :
    h.oldVec r v (h.cellIncl r j) = MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) (v j) :=
  Finsupp.mapDomain_apply_of_injective (h.cellIncl_injective r) _ j

end ChainInput

end FiniteChains
namespace FiniteChains
open MonoidAlgebra
/-!
# Formula (2.3) modulo an integer

`RequestProject/ChainFormula.lean` proves formula (2.3) of the paper for the integral
requirements: for a chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` of two-complexes whose inclusions are zero on
`π₂`, and `M_r = ker (π₁(K) → π₁(X_r))`, a coefficient vector whose reduced Fox boundary
vanishes at stage `r` itself dies at stage `r + 1`.

Section 2 imposes the requirements (2.2) modulo every prime as well, and derives the
corresponding form of (2.3) with one extra ingredient, quoted from Hatcher: *a cycle modulo
`m` of the chain complex of the universal cover is congruent modulo `m` to an integral
cycle* (the universal cover of a two-complex has `H₁ = 0`).  That ingredient is the
hypothesis `CycleLiftsMod` below — like the other entries of `ChainInput` it is cell-level
topological data — and everything else is proved here: the analogue
`ChainInput.foxSatMod_of_not_foxSatMod` of formula (2.3) for the requirements modulo `m`.

Taking `m = 0` the statement specializes to the integral one, since `CycleLiftsMod 0` holds
trivially.
-/

variable {G : Type u} [Group G] {I J : Type u}

/-! ### Divisibility of coefficients and reduction along a homomorphism -/

theorem exists_nsmul_mapDomain_iff {A B : Type*} (psi : A → B) (hpsi : Function.Injective psi)
    (m : ℕ) (z : MonoidAlgebra ℤ A) :
    (∃ y : MonoidAlgebra ℤ B, MonoidAlgebra.mapDomain psi z = m • y) ↔
      ∃ y : MonoidAlgebra ℤ A, z = m • y := by
  classical
  constructor
  · rintro ⟨y, hy⟩
    rw [← dvd_coeff_iff_nsmul]
    intro q
    have hq : (MonoidAlgebra.mapDomain psi z).coeff _ = z.coeff q := Finsupp.mapDomain_apply_of_injective hpsi z.coeff q
    refine ⟨y.coeff (psi q), ?_⟩
    simp_all
  simp_all

/-- The reduction of `x ∈ ℤ[G]` along a homomorphism `φ` is divisible by `m` exactly when
the reduction of `x` modulo `ker φ` is: the fibres of `φ` are the cosets of `ker φ`. -/
theorem vanishesModN_ker_iff {H : Type*} [Group H] (φ : G →* H) (m : ℕ)
    (x : MonoidAlgebra ℤ G) :
    VanishesModN m φ.ker x.coeff ↔ ∃ y, MonoidAlgebra.mapDomainRingHom ℤ φ x = m • y := by
  rw [vanishesModN_iff_nsmul, (by
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain _ x.coeff = Finsupp.mapDomain _ (Finsupp.mapDomain _ x.coeff)
    rw [← Finsupp.mapDomain_comp]
    rfl : MonoidAlgebra.mapDomainRingHom ℤ φ x
      = MonoidAlgebra.mapDomain (QuotientGroup.kerLift φ) (quotRingHom ℤ φ.ker x)),
    exists_nsmul_mapDomain_iff _ (QuotientGroup.kerLift_injective φ)]

/-! ### The lifting of cycles modulo `m` -/

variable {b : I → J → MonoidAlgebra ℤ G} {n : ℕ} {Fund : ℕ → Type u} [∀ r, Group (Fund r)]
  {Gen Cell : ℕ → Type u}

/-- **The input quoted from Hatcher.**  In the chain complex of the universal cover of
`X_r`, every chain whose boundary is divisible by `m` is congruent modulo `m` to a genuine
cycle. -/
def CycleLiftsMod (h : ChainInput b n Fund Gen Cell) (m : ℕ) : Prop :=
  ∀ r : ℕ, r < n → ∀ u : Cell r →₀ MonoidAlgebra ℤ (Fund r),
    (∀ a : Gen r, ∃ w, ∑ c ∈ u.support, u c * h.bdry r a c = m • w) →
      ∃ u' : Cell r →₀ MonoidAlgebra ℤ (Fund r),
        (∀ a : Gen r, ∑ c ∈ u'.support, u' c * h.bdry r a c = 0) ∧
          ∃ z : Cell r →₀ MonoidAlgebra ℤ (Fund r), u = u' + m • z

namespace ChainInput

variable (h : ChainInput b n Fund Gen Cell)

/-- The additive map induced on chains by the inclusion `X_r ⊂ X_{r+1}`. -/
def stepHom (r : ℕ) :
    (Cell r →₀ MonoidAlgebra ℤ (Fund r)) →+ (Cell (r + 1) →₀ MonoidAlgebra ℤ (Fund (r + 1))) :=
  (Finsupp.mapDomain.addMonoidHom (h.cellStep r)).comp
    (Finsupp.mapRange.addMonoidHom (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)).toAddMonoidHom)

theorem stepHom_apply (r : ℕ) (u : Cell r →₀ MonoidAlgebra ℤ (Fund r)) :
    h.stepHom r u =
      Finsupp.mapDomain (h.cellStep r)
        (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom ℤ (h.psi r)) (map_zero _) u) := rfl

/-- **Formula (2.3) modulo `m`.**  If the reduced Fox boundary of `v` vanishes modulo `m`
at stage `r`, then `v` itself vanishes modulo `m` at stage `r + 1`. -/
theorem vanishesModN_succ {r : ℕ} (m : ℕ) (hlift : CycleLiftsMod h m) (hr : r < n)
    (v : J →₀ MonoidAlgebra ℤ G)
    (hv : ∀ i : I, VanishesModN m (h.phi r).ker (foxBoundary b v i).coeff) (j : J) :
    ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi (r + 1)) (v j) = m • y := by
  classical
  obtain ⟨u', hu'cycle, z, hz⟩ := hlift r hr _ fun a => by
    classical
    set u := h.oldVec r v with hu
    have hsub : u.support ⊆ v.support.image (h.cellIncl r) := by
      classical
      refine Finsupp.mapDomain_support.trans ?_
      exact Finset.image_subset_image (Finsupp.support_mapRange)
    have hext : ∑ c ∈ u.support, u c * h.bdry r a c
        = ∑ c ∈ v.support.image (h.cellIncl r), u c * h.bdry r a c := by
      refine Finset.sum_subset hsub fun c _ hc => ?_
      rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
    have himg : ∑ c ∈ v.support.image (h.cellIncl r), u c * h.bdry r a c
        = ∑ j ∈ v.support, u (h.cellIncl r j) * h.bdry r a (h.cellIncl r j) :=
      Finset.sum_image fun x _ y _ hxy => h.cellIncl_injective r hxy
    rw [hext, himg]
    by_cases hex : ∃ i, a = h.genIncl r i
    · obtain ⟨i, rfl⟩ := hex
      rw [Finset.sum_congr rfl (by
        intro j _
        rw [h.oldVec_apply_cellIncl, h.bdry_old, ← map_mul]), ← map_sum]
      have hfox : ∑ j ∈ v.support, _ = foxBoundary b v i := rfl
      grind [vanishesModN_ker_iff]
    · push_neg at hex
      refine ⟨0, ?_⟩
      rw [smul_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h.bdry_new r a hex j, mul_zero]
  have hzero : h.stepHom r u' = 0 := h.zero_pi2 r hr u' hu'cycle
  have hcoord := DFunLike.congr_fun (by
    grind : h.stepHom r (h.oldVec r v) = m • h.stepHom r z) (h.cellStep r (h.cellIncl r j))
  rw [stepHom_apply, Finsupp.mapDomain_apply_of_injective (h.cellStep_injective r)] at hcoord
  simp only [Finsupp.mapRange_apply] at hcoord
  rw [h.oldVec_apply_cellIncl, mapDomainRingHom_comp_apply, h.phi_succ] at hcoord
  exact ⟨(h.stepHom r z) (h.cellStep r (h.cellIncl r j)), by
    simp_all ⟩

/-- Once a vector has died modulo `m` at some stage, it stays dead at all later stages. -/
theorem vanishesModN_mono {r : ℕ} (m : ℕ) (x : MonoidAlgebra ℤ G)
    (hx : ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi r) x = m • y) :
    ∀ s, r ≤ s → ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi s) x = m • y := by
  have key : ∀ d : ℕ, ∃ y, MonoidAlgebra.mapDomainRingHom ℤ (h.phi (r + d)) x = m • y := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
        obtain ⟨y, hy⟩ := ih
        have hstep : MonoidAlgebra.mapDomainRingHom ℤ
            ((h.psi _).comp (h.phi _)) x
            = m • MonoidAlgebra.mapDomain (h.psi _) y := by
          rw [← mapDomainRingHom_comp_apply, hy]
          exact map_nsmul _ m y
        rw [h.phi_succ] at hstep
        exact ⟨_, hstep⟩
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs <;> simp_all

/-- **Formula (2.3) modulo `m`, in the shape of the hypothesis `chain_subgroups`.**  A
requirement modulo `m` violated at stage `r` holds at every later stage. -/
theorem foxSatMod_of_not_foxSatMod (m : ℕ) (hlift : CycleLiftsMod h m)
    (v : J →₀ MonoidAlgebra ℤ G) (r : ℕ) (hviol : ¬ FoxSatMod m b v (h.phi r).ker) :
    ∀ s, r < s → s ≤ n → FoxSatMod m b v (h.phi s).ker := fun s hrs hsn _ j => (vanishesModN_ker_iff _ m _).2
    (h.vanishesModN_mono m _ (h.vanishesModN_succ m hlift (lt_of_lt_of_le hrs hsn) v (by
    by_contra hcon
    exact hviol fun hb => absurd hb hcon) j) s (by omega))

end ChainInput

end FiniteChains
namespace FiniteChains
/-!
# Theorem A: the formal skeleton

Theorem A of the paper reads: for a connected two-complex `K` the following are
equivalent.

1. For every `n ≥ 1` there is a chain `K = K₀ ⊊ K₁ ⊊ ⋯ ⊊ Kₙ` of two-complexes
   in which every inclusion induces zero on `π₂`.
2. `K` has a connected acyclic regular cover.

Homotopy theory of two-complexes (`π₁`, `π₂`, Hurewicz, covering spaces, the
CAT(0) cube complexes behind the blocks `B_q`) is far outside what can be built
here, so the notions occurring in Theorem A are packaged in the interface
`TwoComplexData`, and the geometric statements proved in the paper are recorded
as explicit hypotheses:

* `RelativeInputs` records Lemma 3.1 (the initial Cockcroft pair `D ⊂ Y_D`)
  together with the properties of the replacement operation `T` and its
  terminal extension `Q` established in Lemmas 3.9 and 3.10;
* `SufficiencyInputs` adds the descent step, Proposition 3.11;
* `NecessityInputs` records the Fox-boundary input of Section 2, namely
  formula (2.3) relating a chain to normal subgroups of `G = π₁(K)`, the finite
  determinacy of the requirements, their stability under intersections of
  chains, Lemma 2.1 in the form "the commutator subgroup inherits the
  requirements", and the identification of an acyclic regular cover with a
  perfect normal subgroup satisfying them.

What *is* proved here is the entire bookkeeping of the paper's two inductions:
the construction of relative chains of arbitrary length from the operations `T`
and `Q` (Proposition 3.7), the descent to `K` (so `(2) ⇒ (1)`), and the
pigeonhole/compactness/minimality derivation of a perfect normal subgroup from
chains of every finite length (so `(1) ⇒ (2)`).
-/

/-- The notions of Theorem A, as an abstract interface. -/
structure TwoComplexData where
  /-- The two-complexes under consideration. -/
  Cx : Type u
  /-- `Sub K L` : `K` is a subcomplex of `L` (all cells of `K` are retained). -/
  Sub : Cx → Cx → Prop
  sub_refl : ∀ K, Sub K K
  sub_trans : ∀ {K L M}, Sub K L → Sub L M → Sub K M
  /-- The Hurewicz map of the complex vanishes. -/
  Cockcroft : Cx → Prop
  /-- `ZeroPi2 K L` : the inclusion `K ⊆ L` induces the zero map on `π₂`. -/
  ZeroPi2 : Cx → Cx → Prop
  /-- `Pi1Trivial K L` : the map `π₁(K) → π₁(L)` is trivial. -/
  Pi1Trivial : Cx → Cx → Prop
  /-- The complex is acyclic. -/
  Acyclic : Cx → Prop
  /-- `IsAcyclicCover D K` : `D` is a connected acyclic regular cover of `K`. -/
  IsAcyclicCover : Cx → Cx → Prop

variable (W : TwoComplexData)

/-!
## Input from Section 3: the replacement operation and its terminal extension
-/

variable {W}

variable (W)

variable {W}

/-!
## Input from Section 2: Fox boundaries and the requirements (2.2)
-/

/-!
# The hypothesis bundles are consistent

`theoremA` is proved *relative* to the hypotheses collected in
`SufficiencyInputs` and `NecessityInputs`.  A relative theorem is worthless if
its hypotheses are contradictory, since then anything at all would follow.
This file rules that out by exhibiting a model: a `TwoComplexData` for which
both bundles are inhabited.

The model is of course not the geometry of two-complexes; it only witnesses
that the axioms recorded from the paper are mutually consistent, so that
`theoremA` is a genuine implication and not a vacuous one.
-/

/-- A toy interpretation: "complexes" are natural numbers, "subcomplex" is `≤`, and every
other predicate holds.  Strict inclusions are available because `n < n + 1`. -/
@[reducible] def toyData : TwoComplexData.{0} where
  Cx := ℕ
  Sub := (· ≤ ·)
  sub_refl _ := le_rfl
  sub_trans h h' := le_trans h h'
  Cockcroft _ := True
  ZeroPi2 _ _ := True
  Pi1Trivial _ _ := True
  Acyclic _ := True
  IsAcyclicCover _ _ := True

end FiniteChains
section
end
namespace FiniteChains
open MonoidAlgebra
/-!
# Section 2 with the full family of requirements, without any topological interface

`RequestProject/NecessityAlgebraic.lean` derives, from the cell-level data of the chains,
a perfect normal subgroup of `G = π₁(K)` satisfying the *integral* requirements (2.2), and
takes the torsion freeness of `N/[N, N]` as a hypothesis for those subgroups.

Here the same derivation is carried out with the requirements (2.2) of the paper in full —
one for every coefficient vector and every modulus `m` that is `0` or a prime — so that
torsion freeness is only needed for subgroups satisfying the requirements modulo every
prime, which is what the universal coefficient theorem and the Hurewicz dictionary supply
(and what is proved for a presented complex in
`RequestProject/PresentationDictionary.lean`).

The result, `FiniteChains.exists_perfect_normal_foxSatMod`, is the whole of Section 2 with
no reference to any interface for two-complexes: from the cell data of chains of every
length (with the lifting of cycles modulo `m` of Hatcher's book) one gets a perfect normal
subgroup of `G` satisfying all the requirements (2.2).
-/

variable {G : Type u} [Group G] {I J : Type u}

/-- **Condition (1) at cell level, with the lifting of cycles modulo every `m`.**  For
every `n` the chain `K = X₀ ⊂ ⋯ ⊂ Xₙ` supplies the data of `ChainInput` together with the
property that a cycle which becomes divisible by `m` lifts to a chain divisible by `m`. -/
def HasCellChainsLift (b : I → J → MonoidAlgebra ℤ G) : Prop :=
  ∀ n : ℕ, ∃ (Fund : ℕ → Type u) (_ : ∀ r, Group (Fund r)) (Gen Cell : ℕ → Type u)
    (h : ChainInput b n Fund Gen Cell), ∀ m : ℕ, CycleLiftsMod h m

variable {b : I → J → MonoidAlgebra ℤ G}

/-- The index set of the requirements (2.2): a coefficient vector together with either `0`
(the integral requirement) or a prime `p` (the requirement modulo `p`). -/
abbrev ReqIndex (G : Type u) [Group G] (J : Type u) : Type u :=
  (J →₀ MonoidAlgebra ℤ G) × {p : ℕ // p.Prime}

/-- The requirement attached to an index. -/
def SatIndex (b : I → J → MonoidAlgebra ℤ G) (N : Subgroup G) (vm : ReqIndex G J) : Prop :=
  FoxSatMod vm.2.1 b vm.1 N

/-- **Steps 1–2 of Section 2, with the full family of requirements.**  Any finite family of
requirements is satisfied by a single normal subgroup of `G`. -/
theorem exists_normal_forall_finset_mod (hchains : HasCellChainsLift b)
    (S : Finset (ReqIndex G J)) :
    ∃ N : Subgroup G, N.Normal ∧ ∀ vm ∈ S, SatIndex b N vm := by
  classical
  obtain ⟨Fund, inst, Gen, Cell, h, hlift⟩ := hchains S.card
  letI := inst
  obtain ⟨r, -, hr⟩ :=
    exists_stage_satisfying_all S le_rfl (fun r vm => SatIndex b (h.phi r).ker vm)
      (fun r vm hv s hrs hsn =>
        h.foxSatMod_of_not_foxSatMod vm.2.1 (hlift vm.2.1) vm.1 r hv s hrs hsn)
  exact ⟨_, inferInstance, hr⟩

/-- **The conclusion of Section 2, with the full family of requirements.**  From the cell
data of chains of every length one obtains a perfect normal subgroup of `G` satisfying all
the requirements (2.2), integrally and modulo every prime.  The only hypothesis besides the
chains is the torsion freeness of `N/[N, N]` for subgroups satisfying the requirements
modulo every prime — the universal-coefficient/Hurewicz input of Section 2. -/
theorem exists_perfect_normal_foxSatMod (hchains : HasCellChainsLift b)
    (hfin : ∀ v : J →₀ MonoidAlgebra ℤ G, {i : I | foxBoundary b v i ≠ 0}.Finite)
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite)
    (htf : ∀ (N : Subgroup G) [N.Normal],
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) →
        IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))) :
    ∃ N : Subgroup G, N.Normal ∧
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) ∧ ⁅N, N⁆ = N := by
  classical
  obtain ⟨N, hNnormal, hN, hNmin⟩ := exists_minimal_normal (Sat := SatIndex b)
    (fun vm => foxSatMod_closed vm.2.1 b vm.1 (hfin vm.1)) (exists_normal_forall_finset_mod hchains)
  have hmod p hp v := hN (v, ⟨p, hp⟩)
  haveI := htf N hmod
  exact ⟨N, hNnormal, hmod, hNmin ⁅N, N⁆ (Subgroup.commutator_le_left N N) inferInstance
    fun ⟨v, m, hp⟩ => by
      haveI := Fact.mk hp
      exact foxSatMod_commutator m b hcol N (fun w => hmod m hp w) v⟩

end FiniteChains
namespace FiniteChains
/-! The compactness argument needs finite attaching words, not finite cell sets. -/

/-- A Fox derivative has finite support in the generator index even when the generator
type is infinite: a free-group element contains only finitely many letters. -/
theorem fox_generator_support_finite {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    {i : α | fox i w ≠ 0}.Finite := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of k =>
      simp_all
  | inv_of k hk =>
      apply hk.subset
      intro i hi
      by_contra hz
      simp only [Set.mem_setOf_eq, not_not] at hz
      rw [Set.mem_setOf_eq, fox_inv, hz, mul_zero, neg_zero] at hi
      trivial
  | mul a b ha hb =>
      apply (ha.union hb).subset
      intro i hi
      by_contra hz
      simp   at hz
      simp [fox_mul, hz.1, hz.2] at hi

variable {G I J : Type*} [Group G] (b : I → J → MonoidAlgebra ℤ G)

section Compactness

/-- Section 2's algebraic compactness conclusion for arbitrarily many cells. Only the
boundary of an individual cell must be finite; no finiteness assumption is imposed on
either cell-index type. -/
theorem exists_perfect_normal_foxSatMod_of_finite_columns
    {G I J : Type u} [Group G] (b : I → J → MonoidAlgebra ℤ G)
    (hchains : HasCellChainsLift b)
    (hcol : ∀ j, {i : I | b i j ≠ 0}.Finite)
    (htf : ∀ (N : Subgroup G) [N.Normal],
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) →
        IsMulTorsionFree (N.map (QuotientGroup.mk' ⁅N, N⁆))) :
    ∃ N : Subgroup G, N.Normal ∧
      (∀ p : ℕ, p.Prime → ∀ v : J →₀ MonoidAlgebra ℤ G, FoxSatMod p b v N) ∧ ⁅N, N⁆ = N :=
  exists_perfect_normal_foxSatMod hchains fun v => by
    classical
    apply (v.support.finite_toSet.biUnion (fun j _ => hcol j)).subset
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe]
    by_contra h
    apply hi
    apply Finset.sum_eq_zero
    grind hcol htf

end Compactness

end FiniteChains
namespace FiniteChains.Nerve
open FreeAbelianGroup
/-! Degree projections for the full augmented order-nerve chain complex. -/

variable {P : Type u}

/-- Retain precisely the basis lists of length `n`. The augmentation has length zero. -/
def lengthProjection (n : ℕ) : Ch P →+ Ch P := by
  classical
  exact lift (fun l => if l.length = n then of l else 0)

@[simp] theorem lengthProjection_of (n : ℕ) (l : List P) :
    lengthProjection n (of l) = if l.length = n then of l else 0 := by
  simp [lengthProjection]

theorem lengthProjection_consMap_succ (n : ℕ) (a : P) (c : Ch P) :
    lengthProjection (n + 1) (consMap a c) = consMap a (lengthProjection n c) := by
  classical
  apply ext_apply (F := (lengthProjection _).comp _)
    (G := (consMap a).comp _)
  aesop

theorem lengthProjection_consMap_zero (a : P) (c : Ch P) :
    lengthProjection 0 (consMap a c) = 0 := by
  classical
  apply ext_apply (F := (lengthProjection 0).comp _) (G := 0)
  simp

/-- Every face in the boundary of a list has length one less than that list. -/
theorem lengthProjection_bdryOn (n : ℕ) (l : List P) :
    lengthProjection n (bdryOn l) = if l.length = n + 1 then bdryOn l else 0 := by
  classical
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    cases n with
    | zero =>
      grind [lengthProjection_of, lengthProjection_consMap_zero, bdryOn]
    | succ n =>
      grind [lengthProjection_of, lengthProjection_consMap_succ, bdryOn]

/-- Degree projection commutes with boundary, with the required degree shift. -/
theorem lengthProjection_bdry (n : ℕ) (c : Ch P) :
    lengthProjection n (bdry c) = bdry (lengthProjection (n + 1) c) := by
  classical
  apply ext_apply (F := (lengthProjection n).comp bdry)
    (G := bdry.comp _)
  intro l
  simp  [lengthProjection_bdryOn]
  split_ifs <;> simp

@[simp] theorem lengthProjection_idempotent (n : ℕ) (c : Ch P) :
    lengthProjection n (lengthProjection n c) = lengthProjection n c := by
  classical
  apply ext_apply (F := (lengthProjection n).comp _)
    
  aesop

variable [Preorder P]

/-- Projecting a chain to one degree preserves its support in a subposet. -/
theorem lengthProjection_mem_incOn (n : ℕ) {A : P → Prop} {c : Ch P}
    (hc : c ∈ IncOn A) : lengthProjection n c ∈ IncOn A := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [lengthProjection_of]
    split_ifs
    · exact of_mem_incOn hl.1 hl.2
    simp
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

theorem lengthProjection_mem_inc (n : ℕ) {c : Ch P} (hc : c ∈ Inc P) :
    lengthProjection n c ∈ Inc P := by
  classical
  induction hc using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨l, hl, rfl⟩
    rw [lengthProjection_of]
    split_ifs
    · exact of_mem_inc hl
    simp
  | zero => simp
  | add x y _ _ hx hy => aesop
  | neg x _ hx => simp_all

end FiniteChains.Nerve
