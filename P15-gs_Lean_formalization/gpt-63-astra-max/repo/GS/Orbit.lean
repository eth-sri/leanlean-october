module
public import GS.Cayley

@[expose] public section

/-! # A common orbit proof, including continuous stabilizers

Split the derivative into its range and kernel. The product of the two
corresponding Cayley transforms covers a neighbourhood of the identity.
Compactness then gives a slice in the inherited topology. The minimum lift
is determined by two orthogonality conditions, hence transports along the
slice by conjugation, even when the carrier is singular. -/
noncomputable section
open Set Filter GSPalomar
open scoped ContDiff Topology
namespace GS
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

variable {G : Type} [NormedRing G] [NormedAlgebra ℝ G] [StarRing G]

structure Action (G A : Type) [NormedRing G] [NormedAlgebra ℝ G] [StarRing G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] where
  a : G → A →L[ℝ] A
  one : ∀ x, a 1 x = x
  mul : ∀ g h x, a (g*h) x = a g (a h x)
  sm : ContDiff ℝ ⊤ (fun t : G × A => a t.1 t.2)
  d : A → G →L[ℝ] A
  der : ∀ x, HasFDerivAt (fun g => a g x) (d x) 1
  fix : ∀ x u, u ∈ skewAdjoint G → d x u = 0 → a (cay u) x = x
  ad : ∀ g ∈ unitary G, ∀ x u, d (a g x) (g * u * star g) = a g (d x u)
  B : Form A
  pos : ∀ x, B x x = 0 → x = 0
  T : Form G
  defn : ∀ x, T x x = 0 → x = 0
  inv : ∀ g ∈ unitary G, ∀ x y, B (a g x) (a g y) = B x y
  conj : ∀ g ∈ unitary G, ∀ u v, T (g*u*star g) (g*v*star g) = T u v

namespace Action
variable (r : Action G A)

def orbit (p : A) := {x | ∃ g : unitary G, x = r.a g p}
def tan (x z : A) := ∃ v ∈ skewAdjoint G, z = r.d x v

def Best (x z : A) (u : G) := u ∈ skewAdjoint G ∧
  (∀ v ∈ skewAdjoint G, r.B (z - r.d x u) (r.d x v) = 0) ∧
  ∀ v ∈ skewAdjoint G, r.d x v = 0 → r.T u v = 0

/-- Least-squares lifting is a square linear system by rank-nullity:
    test the image against the range and the lift against the kernel. -/
theorem solve [FiniteDimensional ℝ A] [FiniteDimensional ℝ G] [StarModule ℝ G] (x : A) :
    ∃ L : A →L[ℝ] G, ∀ z, r.Best x z (L z) ∧ ∀ u, r.Best x z u → L z = u := by
  let i := (Sk G).subtype
  let f := (r.d x).toLinearMap.comp i
  let b := (LinearMap.range f).dualRestrict.comp r.B
  let t := (LinearMap.ker f).dualRestrict.comp (r.T.compl₁₂ i i)
  let F := (b.comp f).prod t
  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_zero _).mpr fun v h => ?_
    obtain ⟨p,q⟩ := Prod.mk.inj h
    have e : f v = 0 := r.pos _ (DFunLike.congr_fun p (f.rangeRestrict v))
    exact Subtype.ext (r.defn _ (DFunLike.congr_fun q ⟨v,e⟩))
  let j := LinearEquiv.ofInjectiveOfFinrankEq F inj (by
    simpa only [Module.finrank_prod,Subspace.dual_finrank_eq] using f.finrank_range_add_finrank_ker.symm)
  let l := j.symm.toLinearMap.comp (b.prod 0)
  refine ⟨(i.comp l).toContinuousLinearMap, fun z => ?_⟩
  have h (v : Sk G) : r.Best x z v ↔ l z = v := by
    change _ ↔ j.symm (b z, 0) = v
    rw [j.symm_apply_eq]
    change _ ↔ (b z, 0) = F v
    simp [Best,LinearMap.ext_iff,map_sub,sub_eq_zero,Subtype.forall,LinearMap.mem_range,f,b,t,i,F,Prod.ext_iff,eq_comm (a := (0 : ℝ))]
    rfl
  exact ⟨(h (l z)).mpr rfl,fun u a => congrArg Subtype.val ((h ⟨u,a.1⟩).mp a)⟩

lemma sandwich {G : Type} [Monoid G] [StarMul G] {g : G} (hg : g ∈ unitary G) (v : G) : g * (star g * v * g) * star g = v := by
  simp [mul_assoc,hg.2,← mul_assoc g (star g)]

lemma transport {g : G} (hg : g ∈ unitary G) {x z : A} {u : G} (h : r.Best x z u) :
    r.Best (r.a g x) (r.a g z) (g*u*star g) := by
  refine ⟨skewAdjoint.conjugate h.1 g, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← sandwich hg v,r.ad _ hg,r.ad _ hg,← map_sub,r.inv _ hg]
    exact h.2.1 _ (skewAdjoint.conjugate' hv g)
  · intro e
    rw [← sandwich hg v,r.conj _ hg]
    apply h.2.2 _ (skewAdjoint.conjugate' hv g)
    have h' := r.ad _ (_root_.Unitary.star_mem hg) (r.a g x) v
    rwa [star_star,← r.mul,hg.1,r.one,e,map_zero] at h'

end Action

lemma compact_descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space Y] {f : X → Y} (hf : Continuous f) {x : Y} {p : Y → Prop}
    (h : ∀ g, f g = x → ∀ᶠ u in 𝓝 g, p (f u)) :
    ∀ᶠ y in 𝓝 x, y ∈ range f → p y := by
  have t : ∀ᶠ u in 𝓝ˢ (f ⁻¹' {x}), p (f u) := eventually_nhdsSet_iff_forall.mpr h
  filter_upwards [eventually_comap.mp (t.filter_mono hf.isClosedMap.comap_nhds_le)] with y hy
  rintro ⟨u,rfl⟩; exact hy _ rfl

variable [FiniteDimensional ℝ G] [StarModule ℝ G] [CStarRing G]

namespace Action
variable (r : Action G A) [FiniteDimensional ℝ A]

/- One horizontal parametrization, translated to any point. -/
set_option maxHeartbeats 1500000 in
theorem geometry (p : A) : EmbeddedGeometry (fun x y => r.B x y) (r.orbit p) r.tan := by
  choose L sol using r.solve
  have hl (x z) := (sol x z).1
  choose g ex using fun x : r.orbit p => x.property
  let D := (r.d p).comp (Sk G).subtypeL
  let E := D.range
  let d := D.rangeRestrict
  let k := (L p).comp E.subtypeL
  have hk (v : E) : r.d p (k v) = v := by
    obtain ⟨w,e⟩ := v.property
    change r.d p w = v.val at e
    have h := (hl p v).2.1 _ ((skewAdjoint G).sub_mem w.property (hl p v).1)
    rw [map_sub (r.d p),e] at h
    exact (sub_eq_zero.mp (r.pos _ h)).symm
  have step (x : A) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : V →L[ℝ] G) :
      HasFDerivAt (fun y => r.a (cay (l y)) x) ((r.d x).comp l) 0 := by
    have e := r.der x
    rw [← cay_zero,← map_zero l] at e
    exact e.comp (0:V) (cay_comp l)
  let u (x : r.orbit p) (v : E) := (g x).val * cay (k v)
  have hu (x v) : u x v ∈ unitary G := (unitary G).mul_mem (g x).property (cay_unit (hl p _).1)
  have cu (x) : ContDiff ℝ ⊤ (u x) := contDiff_const.mul
    (cay_smooth_comp k.contDiff (fun _ => (hl p _).1))
  let f (x : r.orbit p) (v : E) : r.orbit p := ⟨r.a (u x v) p,⟨_,hu x v⟩,rfl⟩
  have cf (x) := r.sm.comp ((cu x).prodMk contDiff_const (g := fun _ => p))
  let R (y : r.orbit p × A) : r.orbit p := ⟨r.a (cay (L y.1 y.2)) y.1,⟨_,
    (unitary G).mul_mem (cay_unit (hl _ _).1) (g y.1).property⟩,by rw [r.mul,← ex]⟩
  refine realize r.B r.pos (fun x => ⟨f x,?_,cf x,?_,(r.a (g x)).comp E.subtypeL,?_,?_,?_⟩)
    R ?_ (fun x => Subtype.ext (by simp [R,r.one])) ?_
  · exact Subtype.ext (by simp [f,u,ex])
  · intro V hV
    -- The differential of this product of two Cayleys is the identity on the skew part.
    let l := k.comp d
    let m := (Sk G).subtypeL - l
    have hl' (v) : l v ∈ skewAdjoint G := (hl _ _).1
    have hm (v) : m v ∈ skewAdjoint G := (skewAdjoint G).sub_mem v.property (hl' _)
    have c := (unitary_param (Q := 1) ((cay_smooth_comp l.contDiff hl').mul (cay_smooth_comp m.contDiff hm))
      (by simp) (fun x => (unitary G).mul_mem (cay_unit (hl' x)) (cay_unit (hm x)))
      (((cay_comp l).mul' (cay_comp m)).congr_fderiv (by simp [m]))).cover _
      (d.continuous.tendsto' _ _ (map_zero d) hV)
    let a (b : unitary G) : r.orbit p := ⟨r.a b p,b,rfl⟩
    have ca : Continuous a := by unfold a; have := r.sm.continuous; fun_prop
    have := isCompact_iff_compactSpace.mp (compact_unitary (G := G))
    suffices h : ∀ᶠ y in 𝓝 x, y ∈ range a → y ∈ f x '' V from
      h.mono fun y hy => hy ⟨g y,Subtype.ext (ex y).symm⟩
    apply compact_descend ca
    intro b eb
    let t (w : unitary G) := (g x)⁻¹ * (w * b⁻¹ * g x)
    have ct := Continuous.tendsto' (f := fun w => (t w).val) (by unfold t; fun_prop) b (1:G) (by simp [t])
    filter_upwards [ct.eventually c] with w hw
    obtain ⟨v,hv,ev⟩ := hw (t w).property
    refine ⟨d v,hv,Subtype.ext ?_⟩
    have hz : r.d p (v.val - k (d v)) = 0 := by rw [map_sub,hk, sub_eq_zero]; rfl
    have eq := r.fix p _ (hm v) hz
    have mul (g h : unitary G) z : r.a (g*h : unitary G) z = r.a g (r.a h z) := r.mul ..
    have eb' : r.a b p = r.a (g x) p := (congrArg Subtype.val eb).trans (ex x)
    dsimp only [f,u,a]
    dsimp only at ev
    erw [r.mul,← congrArg (r.a (cay (l v))) eq,← r.mul _ _ p,ev,← mul]
    simp only [t,mul_inv_cancel_left,mul _ (g x),← eb',← mul,inv_mul_cancel_right]
  · simp only [f,u,r.mul]
    exact ((r.a _).hasFDerivAt.comp _ (step p k)).congr_fderiv
      (ContinuousLinearMap.ext fun v => congrArg (r.a (g x)) (hk v))
  · intro v w h
    apply Subtype.ext
    simpa [← r.mul,(g x).property.1,r.one] using congrArg (r.a (star (g x).val)) h
  · intro z
    rw [ex]
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨d ⟨_,skewAdjoint.conjugate' hv (g x).val⟩,?_⟩
      exact (r.ad _ (g x).property p _).symm.trans (congrArg _ (sandwich (g x).property v))
    · rintro ⟨v,rfl⟩
      exact ⟨_,skewAdjoint.conjugate (hl p v).1 (g x).val,by erw [r.ad _ (g x).property,hk]; rfl⟩
  · intro x
    have cv : ContDiff ℝ ⊤ (fun z : E × A => L (f x z.1) z.2) := by
      have a := (cu x).comp (contDiff_fst (F := A))
      have b := (starL' ℝ (A := G)).contDiff.comp a
      convert (a.mul ((L p).contDiff.comp (r.sm.comp (b.prodMk contDiff_snd)))).mul b using 1
      funext z
      apply (sol _ _).2
      simpa only [← r.mul,(hu _ _).2,r.one] using! r.transport (hu x z.1) (hl p (r.a (star (u x z.1)) z.2))
    exact r.sm.comp ((cay_smooth_comp cv (fun _ => (hl _ _).1)).prodMk
      ((cf x).comp contDiff_fst))
  · rintro x z _ ⟨v,hv,rfl⟩
    erw [(step x (L x)).fderiv]
    exact (hl _ _).2.1 _ hv
end Action
end GS
