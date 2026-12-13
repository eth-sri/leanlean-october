module
public import Mathlib.Analysis.Quaternion
public import Glennie.Compact.SignedSections
public import Glennie.NativeGenerationEndpointR01
public import Glennie.Compact.Rigidity
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Compact Compact.Affine20

theorem division_free (x y z : Albert) :
    4 * delta x y z (halfAmplitude x) y - delta x y z x y -
      delta x y z 1 y = 2 * phi x y z := by
  simp only [delta,contrast,phi,inner_sub_left,inner_sub_right]
  simp only [OperationalPhi.U_pairing_selfadjoint]
  norm_num only [halfAmplitude,Nat.cast_ofNat,U,jordan_smul_left,jordan_smul_right,
    jordan_add_left,jordan_add_right,jordan_unit_left,jordan_unit_right,
    inner_sub_left,inner_smul_left,inner_add_left,OperationalPhi.jordan_pairing_selfadjoint]
  ring

theorem score_eq_two_phi (T : Triple) : score T = 2 * phiOf T := division_free _ _ _

/-- Shared conclusions for exact and displaced generators. -/
scoped macro "Generates(" x:term "," y:term "," z:term ")" : term =>
    `(∀ K : Submodule ℝ Albert, (1 : Albert) ∈ K →
      (∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K) →
      $x ∈ K → $y ∈ K → $z ∈ K → K = ⊤)
scoped macro "RigidTriple(" x:term "," y:term "," z:term ")" : term =>
    `(∀ g : CompactAutomorphism,
      g.equiv $x = $x → g.equiv $y = $y → g.equiv $z = $z →
      g.equiv = LinearEquiv.refl ℝ Albert)
scoped notation "likeSigned(" a "," b ")" => ((a < 0 ∧ b < 0) ∨ (0 < a ∧ 0 < b))

theorem phi_nonzero_generation_stabilizer
    (x y z : Albert) (hphi : phi x y z ≠ 0) :
    Generates(x,y,z) ∧ RigidTriple(x,y,z) ∧
    (∀ D : Albert →ₗ[ℝ] Albert,
      (∀ p q, D (jordan p q) = jordan (D p) q + jordan p (D q)) →
      D x = 0 → D y = 0 → D z = 0 → D = 0) := by
  have gen K h₁ hj hx hy hz := NativeGenerationEndpointR01.eq_top_of_phi_ne_zero
    K h₁ hj x y z hx hy hz hphi
  refine ⟨gen, fun g hx hy hz => ?_, fun D hd hx hy hz => ?_⟩
  · apply LinearEquiv.toLinearMap_injective
    apply LinearMap.eqLocus_eq_top.mp
    refine gen _ g.map_unit ?_ hx hy hz
    intro a ha b hb
    change g.equiv a = a at ha
    change g.equiv b = b at hb
    exact (g.map_jordan _ _).trans (by rw [ha, hb]; rfl)
  · apply LinearMap.ker_eq_top.mp
    refine gen _ (by have h := hd 1 1; simp at h; exact h) ?_ hx hy hz
    intro a ha b hb
    simp only [LinearMap.mem_ker] at *
    simp [hd, ha, hb]

theorem atoms_generate_of_score
    (T : Triple) (hT : ∀ a, Frame (T a)) (hs : score T ≠ 0)
    (K : Submodule ℝ Albert)
    (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (hAtoms : ∀ a i, T a i ∈ K) : K = ⊤ := by
  rw [score_eq_two_phi] at hs
  have he (a) : encoder (T a) ∈ K := K.sub_mem (hAtoms _ _) (hAtoms _ _)
  refine (phi_nonzero_generation_stabilizer _ _ _ (right_ne_zero_of_mul hs)).1 K ?_ hJ
    (he 0) (he 1) (he 2)
  rw [← (hT 0).sum_unit]
  exact K.add_mem (K.add_mem (hAtoms _ _) (hAtoms _ _)) (hAtoms _ _)

theorem classified {T S : Triple} (ht : ∀ i, Frame (T i)) (hs : ∀ i, Frame (S i))
    (hn : phiOf S ≠ 0) : T ∈ autOrbit S ↔ fullLedger T = fullLedger S ∧
      (0 < phiOf T ↔ 0 < phiOf S) := by
  constructor
  · rintro ⟨g,rfl⟩; simp
  · rintro ⟨e,p⟩
    obtain ⟨h,l⟩ := rigid hs ht e.symm hn
    apply l
    have := abs_eq_abs.mp h
    grind

theorem encoded {T S : Triple} (ht : ∀ i, Frame (T i)) (hs : ∀ i, Frame (S i)) :
    encode20 (fullLedger T) = encode20 (fullLedger S) ↔ fullLedger T = fullLedger S := by
  refine ⟨fun e => ?_,congrArg _⟩
  rw [← decode_encode (consistent _ ht),e,decode_encode (consistent _ hs)]

theorem fibre_eq (b) : fibre20 b = fibre54 b := by
  ext T; refine ⟨?_,?_⟩
  · rintro ⟨ht,rfl⟩; exact ⟨ht,(decode_encode (consistent _ ht)).symm⟩
  · rintro ⟨ht,e⟩; exact ⟨ht,(congrArg encode20 e).trans (encode_decode _)⟩

namespace Region
variable (d : Region)

theorem pp b (h : b ∈ d.V) : 0 < phiOf (d.pos b) := lt_trans (by norm_num) (d.plus b h).2
theorem pn b (h : b ∈ d.V) : phiOf (d.neg b) < 0 := lt_trans (d.minus b h).2 (by norm_num)
theorem bound T (ht : ∀ a, Frame (T a)) (h : encode20 (fullLedger T) ∈ d.V) : 1/27 < |phiOf T| := by
  obtain ⟨⟨hp,e⟩,p⟩ := d.plus _ h
  rw [decode_encode (consistent _ ht)] at e
  rw [← (rigid hp ht e (d.pp _ h).ne').1,abs_of_pos (d.pp _ h)]; exact p

theorem cover b (h : b ∈ d.V) : fibre54 b = autOrbit (d.neg b) ∪ autOrbit (d.pos b) := by
  have mem {S} (hs : S ∈ fibre54 b) : autOrbit S ⊆ fibre54 b := by
    rintro _ ⟨k,rfl⟩
    exact ⟨fun _ => k.map_frame _ (hs.1 _),(full_map k _).trans hs.2⟩
  obtain ⟨⟨hp,e⟩,p⟩ := d.plus b h
  obtain ⟨⟨hn,f⟩,n⟩ := d.minus b h
  refine Set.Subset.antisymm ?_ (Set.union_subset (mem ⟨hn,f⟩) (mem ⟨hp,e⟩))
  rintro T ⟨ht,hb⟩
  simp only [Set.mem_union,classified ht hn (d.pn b h).ne,classified ht hp (d.pp b h).ne',e,f,hb]
  grind

theorem disj b (h : b ∈ d.V) : Disjoint (autOrbit (d.neg b)) (autOrbit (d.pos b)) :=
  Set.disjoint_left.mpr fun _ l r =>
    ((d.pn b h).trans (d.pp b h)).ne ((orbit_phi l).symm.trans (orbit_phi r))

def rep (z : d.V × Bool) : Triple := if z.2 then d.pos z.1 else d.neg z.1

theorem cont : Continuous d.rep := by
  apply continuous_prod_of_discrete_right.mpr
  intro b
  cases b
  · exact d.cn.domRestrict
  · exact d.cp.domRestrict

theorem data (b : d.V × Bool) : d.rep b ∈ fibre20 b.1 ∧ decide (0 < phiOf (d.rep b)) = b.2 := by
  rw [fibre_eq]
  rcases b with ⟨b,_|_⟩
  · exact ⟨(d.minus b b.2).1,decide_eq_false (not_lt.mpr (d.pn b b.2).le)⟩
  · exact ⟨(d.plus b b.2).1,decide_eq_true (d.pp b b.2)⟩

theorem sign {T} (ht : ∀ a, Frame (T a)) (hb : encode20 (fullLedger T) ∈ d.V) :
    phiOf T ≠ 0 ∧ T ∈ autOrbit (d.rep (⟨_,hb⟩,decide (0 < phiOf T))) := by
  obtain ⟨⟨hr,e⟩,p⟩ := d.data (⟨_,hb⟩,decide (0 < phiOf T))
  have h := d.bound _ hr (e.symm ▸ hb)
  refine ⟨abs_pos.mp ((by norm_num : (0:ℝ) < 1/27).trans (d.bound _ ht hb)),?_⟩
  simp only [decide_eq_decide] at p
  exact (classified ht hr (abs_pos.mp (lt_trans (by norm_num) h))).mpr
    ⟨(encoded ht hr).mp e.symm,p.symm⟩

theorem complete (T S : Triple) (hT : ∀ a, Frame (T a)) (hS : ∀ a, Frame (S a))
    (hb : encode20 (fullLedger T) ∈ d.V) :
    score T ≠ 0 ∧ (T ∈ autOrbit S ↔ q26 T = q26 S ∧
      likeSigned(score T,score S)) := by
  simp only [q26_eq_iff_fullLedger_eq T S hT hS,score_eq_two_phi]
  have := (d.sign hT hb).1
  refine ⟨by grind,?_,?_⟩
  · rintro ⟨g,rfl⟩
    rw [phi_map,full_map] at *
    grind
  · rintro ⟨e,h⟩
    exact (classified hT hS (by grind)).mpr ⟨e,by grind⟩
end Region

theorem nearby_sign_rigidity :
    ∃ V : Set Ledger54, IsOpen V ∧ fullLedger flatBase ∈ V ∧
      ∀ T S : Triple, (∀ a : Fin 3, Frame (T a)) →
        (∀ a : Fin 3, Frame (S a)) → fullLedger T ∈ V →
        fullLedger T = fullLedger S →
        likeSigned(phiOf T,phiOf S) →
        ∃ k : CompactAutomorphism, mapAtoms k S = T := by
  exact ⟨Set.univ,isOpen_univ,trivial,fun _ _ ht hs _ he h => (classified ht hs (by grind)).mpr ⟨he,by grind⟩⟩

theorem near_flat_scalar_margin :
    ∃ V : Set Ledger54, IsOpen V ∧ fullLedger flatBase ∈ V ∧
      ∀ T : Triple, (∀ a : Fin 3, Frame (T a)) → fullLedger T ∈ V →
        1 / 27 < |phiOf T| := by
  exact ⟨_,region.isOpen.preimage continuous_encode,region.base,region.bound⟩

def coordinateHomeomorph : Triple ≃ₜ (Fin 3 → Fin 3 → Albert.Coordinates) :=
  Homeomorph.piCongrRight (fun _ => Homeomorph.piCongrRight (fun _ =>
    Albert.coordinateLinearEquiv.toContinuousLinearEquiv.toHomeomorph))

/-- Quantify over a chart neighbourhood and two continuous sections of the
observation map, shared also by both element-recovery statements. -/
macro "∃sections " v:ident p:ident n:ident ", " claim:term : term =>
  `(∃ $v:ident : Set (Fin 20 → ℝ), IsOpen $v ∧ encode20 (fullLedger flatBase) ∈ $v ∧
      ∃ $p:ident $n:ident : (Fin 20 → ℝ) → Triple,
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv ($p b a i)) $v ∧
        ContinuousOn (fun b => fun a i => Albert.coordinateEquiv ($n b a i)) $v ∧
        (∀ b ∈ $v, ∀ a : Fin 3, Frame ($p b a)) ∧
        (∀ b ∈ $v, ∀ a : Fin 3, Frame ($n b a)) ∧
        (∀ b ∈ $v, encode20 (fullLedger ($p b)) = b) ∧
        (∀ b ∈ $v, encode20 (fullLedger ($n b)) = b) ∧
        $claim)

theorem Region.sections (d : Region) {P : Set Chart → (Chart → Triple) → (Chart → Triple) → Prop}
    (h : P d.V d.pos d.neg) : ∃sections V p n, P V p n :=
  ⟨d.V,d.isOpen,d.base,d.pos,d.neg,coordinateHomeomorph.continuous.comp_continuousOn d.cp,
    coordinateHomeomorph.continuous.comp_continuousOn d.cn,fun _ h => (d.plus _ h).1.1,fun _ h => (d.minus _ h).1.1,
    fun _ h => (d.data (⟨_,h⟩,true)).1.2,fun _ h => (d.data (⟨_,h⟩,false)).1.2,h⟩

theorem nearby_fibres_two_orbits :
    ∃sections V secPos secNeg,
        (∀ b ∈ V, fullLedger (secPos b) = decode20 b) ∧
        (∀ b ∈ V, fullLedger (secNeg b) = decode20 b) ∧
        (∀ b ∈ V, 0 < phiOf (secPos b)) ∧
        (∀ b ∈ V, phiOf (secNeg b) < 0) ∧
        (∀ b ∈ V, fibre54 b = autOrbit (secNeg b) ∪ autOrbit (secPos b)) ∧
        (∀ b ∈ V, Disjoint (autOrbit (secNeg b)) (autOrbit (secPos b))) ∧
        (∀ b ∈ V, fibre20 b = fibre54 b) := by
  let d := region
  apply d.sections
  exact ⟨fun _ h => (d.plus _ h).1.2,fun _ h => (d.minus _ h).1.2,d.pp,d.pn,
    d.cover,d.disj,fun b _ => fibre_eq b⟩

theorem local_q26_score_orbit_test :
    ∃ V : Set (Fin 20 → ℝ), IsOpen V ∧ encode20 (fullLedger flatBase) ∈ V ∧
      ∀ T S : Triple, (∀ a, Frame (T a)) → (∀ a, Frame (S a)) →
        encode20 (fullLedger T) ∈ V →
        score T ≠ 0 ∧
        ((∃ k : CompactAutomorphism, mapAtoms k S = T) ↔
          q26 T = q26 S ∧
          likeSigned(score T,score S)) := by
  exact ⟨region.V, region.isOpen, region.base, region.complete⟩

end Glennie.SubmissionR03
