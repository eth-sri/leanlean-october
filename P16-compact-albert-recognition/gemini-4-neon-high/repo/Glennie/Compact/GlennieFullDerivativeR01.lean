module
public import Glennie.Compact.OperationalPhi
public import Glennie.Compactness
public import Glennie.Covariance
public import Glennie.NativeGenerationEndpointR01
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section
namespace Glennie.Compact.GlennieScalarPotentialR01
open Glennie
noncomputable section
set_option autoImplicit false

def commU (x y z : Albert) : Albert := U x (U y z) - U y (U x z)

def doubledTriple (a z b : Albert) : Albert :=
  (2 : ℝ) • (jordan a (jordan z b) + jordan (jordan a z) b - jordan (jordan a b) z)

def glennieVector (x y z : Albert) : Albert :=
  doubledTriple (commU x y z) z (jordan x y) - commU x y (U z (jordan x y))

end
end Glennie.Compact.GlennieScalarPotentialR01

@[expose] public section
namespace Glennie.Compact.GlennieFullDerivativeR01
open Glennie Glennie.Compact.OperationalPhi Glennie.Compact.GlennieScalarPotentialR01
  Glennie.NativeGenerationEndpointR01
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev NativeTriple := Albert × (Albert × Albert)

def phiTriple (p : NativeTriple) : ℝ := phi p.1 p.2.1 p.2.2

section StableFullDerivative
set_option backward.isDefEq.respectTransparency false
attribute [local instance 20000] Glennie.nativeRealSMulComm Glennie.nativeRealContinuousAdd Glennie.nativeRealContinuousSMul
def fullDerivative (x y z : Albert) : NativeTriple →L[ℝ] ℝ :=
  (nativeInnerContinuous (glennieVector y z x)).coprod
    ((nativeInnerContinuous (glennieVector z x y)).coprod
      (nativeInnerContinuous (glennieVector x y z)))
end StableFullDerivative

private theorem hasFDerivAt_jordan {f g : Albert → Albert} {f' g' : Albert →L[ℝ] Albert} {z : Albert}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun w => jordan (f w) (g w))
      ((jordanContinuous (f z)).comp g' + (jordanContinuous (g z)).comp f') z :=
  (jordanContinuous.hasFDerivAt_of_bilinear hf hg).congr_fderiv <|
    ContinuousLinearMap.ext fun h => by
      change jordan (f z) (g' h) + jordan (f' h) (g z) = jordan (f z) (g' h) + jordan (g z) (f' h)
      rw [jordan_comm (f' h) (g z)]

private theorem hasFDerivAt_phi_third (x y z : Albert) :
    HasFDerivAt (fun w : Albert => phi x y w)
      (nativeInnerContinuous (glennieVector x y z)) z := by
  let UC (a : Albert) : Albert →L[ℝ] Albert :=
    (2 : ℝ) • (jordanContinuous a).comp (jordanContinuous a) - jordanContinuous (jordan a a)
  let cUC : Albert →L[ℝ] Albert := (UC x).comp (UC y) - (UC y).comp (UC x)
  let UBd (p : Albert) : Albert →L[ℝ] Albert :=
    (2 : ℝ) • (jordanContinuous (jordan z p) + (jordanContinuous z).comp (jordanContinuous p) -
      (jordanContinuous p).comp (jordanContinuous z))
  have hUB (p : Albert) : HasFDerivAt (fun w : Albert => U w p) (UBd p) z := by
    have hid : HasFDerivAt (fun w : Albert => w) (.id ℝ Albert) z := hasFDerivAt_id z
    have hp : HasFDerivAt (fun w => jordan w p) (jordanContinuous p) z := by
      have : (fun w => jordan w p) = (jordanContinuous p : Albert → Albert) :=
        funext fun w => by rw [jordanContinuous_apply, jordan_comm]
      rw [this]; exact (jordanContinuous p).hasFDerivAt
    have h1 := hasFDerivAt_jordan hid hp
    have h2 : HasFDerivAt (fun w => jordan (jordan w w) p)
        ((jordanContinuous p).comp ((jordanContinuous z).comp (.id ℝ Albert) +
          (jordanContinuous z).comp (.id ℝ Albert))) z := by
      simpa only [Function.comp_def, jordanContinuous_apply, jordan_comm p] using
        (jordanContinuous p).hasFDerivAt.comp z (hasFDerivAt_jordan hid hid)
    have hU := (h1.const_smul (2 : ℝ)).sub h2
    have hfun : ((2 : ℝ) • (fun w => jordan w (jordan w p)) - fun w => jordan (jordan w w) p) =
        fun w => U w p := funext fun w => by simp only [Pi.sub_apply, Pi.smul_apply, U]
    rw [hfun] at hU
    refine hU.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
    simp only [sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, jordanContinuous_apply, UBd, jordan_add_right]
    rw [smul_sub, add_comm (jordan z (jordan p h)), two_smul ℝ (jordan p (jordan z h))]
  have hp := nativeInnerContinuous.hasFDerivAt_of_bilinear (cUC.hasFDerivAt (x := z)) (hUB (jordan x y))
  have hcUC (w : Albert) : cUC w = commU x y w := by
    simp only [cUC, UC, commU, U, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      jordanContinuous_apply]
  have hni (a b : Albert) : nativeInnerContinuous a b = inner a b := rfl
  have hfun : (fun w => nativeInnerContinuous (cUC w) (U w (jordan x y))) = fun w => phi x y w :=
    funext fun w => by simp only [hni, hcUC, phi, commU]
  rw [hfun] at hp
  refine hp.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
  have hUBt (p : Albert) : UBd p h = doubledTriple h p z := by
    simp only [UBd, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      jordanContinuous_apply, doubledTriple, jordan_comm z p, jordan_comm p h,
      jordan_comm (jordan p z) h, jordan_comm z (jordan h p), jordan_comm z h,
      jordan_comm p (jordan h z)]
  have hadj (a p : Albert) : inner a (doubledTriple h p z) = inner h (doubledTriple a z p) := by
    have a1 : inner a (jordan h (jordan p z)) = inner h (jordan a (jordan z p)) := by
      rw [← inner_jordan_associative, jordan_comm a h, inner_jordan_associative, jordan_comm p z]
    have a2 : inner a (jordan (jordan h p) z) = inner h (jordan (jordan a z) p) := by
      rw [inner_comm a, inner_jordan_associative, inner_jordan_associative, jordan_comm z a,
        jordan_comm p (jordan a z)]
    have a3 : inner a (jordan (jordan h z) p) = inner h (jordan (jordan a p) z) := by
      rw [inner_comm a, inner_jordan_associative, inner_jordan_associative, jordan_comm p a,
        jordan_comm z (jordan a p)]
    simp only [doubledTriple, inner_smul_right, inner_sub_right, inner_add_right, a1, a2, a3]
  have hskew (a b : Albert) : inner (commU x y a) b = -inner a (commU x y b) := by
    simp only [commU, inner_sub_left, inner_sub_right, ← U_pairing_selfadjoint]; ring
  simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, hni, hcUC]
  rw [hUBt, hadj, hskew, inner_comm (glennieVector x y z) h, glennieVector, inner_sub_right]; ring

private theorem phi_cyclic (x y z : Albert) : phi y z x = phi x y z := by
  rw [phi_swap_first_two z y x, phi_swap_first_third x y z, neg_neg]

theorem hasFDerivAt_phiTriple (x y z : Albert) :
    HasFDerivAt phiTriple (fullDerivative x y z) (x, y, z) := by
  have dj {f g : NativeTriple → Albert} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
      Differentiable ℝ (fun p => jordan (f p) (g p)) := by
    simpa only [Function.comp_def, jordanContinuous_apply] using
      jordanContinuous.isBoundedBilinearMap.differentiable.comp (hf.prodMk hg)
  have dU {f g : NativeTriple → Albert} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
      Differentiable ℝ (fun p => U (f p) (g p)) := by
    have hd := ((dj hf (dj hf hg)).const_smul (2 : ℝ)).sub (dj (dj hf hf) hg)
    have hfun : ((2 : ℝ) • (fun p => jordan (f p) (jordan (f p) (g p))) -
        fun p => jordan (jordan (f p) (f p)) (g p)) = fun p => U (f p) (g p) :=
      funext fun p => by simp only [Pi.sub_apply, Pi.smul_apply, U]
    rwa [hfun] at hd
  have dphi : Differentiable ℝ phiTriple := by
    have hx : Differentiable ℝ (fun p : NativeTriple => p.1) := differentiable_fst
    have hy : Differentiable ℝ (fun p : NativeTriple => p.2.1) := differentiable_snd.fst
    have hz : Differentiable ℝ (fun p : NativeTriple => p.2.2) := differentiable_snd.snd
    have hd := nativeInnerContinuous.isBoundedBilinearMap.differentiable.comp
      (((dU hx (dU hy hz)).sub (dU hy (dU hx hz))).prodMk (dU hz (dj hx hy)))
    simp only [Pi.sub_apply] at hd
    have hfun : ((fun q : Albert × Albert => nativeInnerContinuous q.1 q.2) ∘
        fun p : NativeTriple => (U p.1 (U p.2.1 p.2.2) - U p.2.1 (U p.1 p.2.2),
          U p.2.2 (jordan p.1 p.2.1))) = phiTriple := funext fun p => rfl
    rwa [hfun] at hd
  let D : NativeTriple →L[ℝ] ℝ := fderiv ℝ phiTriple (x, y, z)
  have hd : HasFDerivAt phiTriple D (x, y, z) := (dphi (x, y, z)).hasFDerivAt
  have hx : HasFDerivAt (fun w => phi w y z) (D.comp (.inl ℝ Albert (Albert × Albert))) x := by
    simpa only [Function.comp_def, phiTriple] using
      hd.comp (f := fun w : Albert => (w, y, z)) x (hasFDerivAt_prodMk_left x (y, z))
  have hyz : HasFDerivAt (fun q : Albert × Albert => phi x q.1 q.2)
      (D.comp (.inr ℝ Albert (Albert × Albert))) (y, z) := by
    simpa only [Function.comp_def, phiTriple] using
      hd.comp (f := fun q : Albert × Albert => (x, q)) (y, z) (hasFDerivAt_prodMk_right x (y, z))
  have hy : HasFDerivAt (fun w => phi x w z)
      ((D.comp (.inr ℝ Albert (Albert × Albert))).comp (.inl ℝ Albert Albert)) y := by
    simpa only [Function.comp_def] using
      hyz.comp (f := fun w : Albert => (w, z)) y (hasFDerivAt_prodMk_left y z)
  have hz : HasFDerivAt (fun w => phi x y w)
      ((D.comp (.inr ℝ Albert (Albert × Albert))).comp (.inr ℝ Albert Albert)) z := by
    simpa only [Function.comp_def] using
      hyz.comp (f := fun w : Albert => (y, w)) z (hasFDerivAt_prodMk_right y z)
  have h1 : D.comp (.inl ℝ Albert (Albert × Albert)) = nativeInnerContinuous (glennieVector y z x) :=
    hx.unique (by
      have : (fun w => phi w y z) = fun w => phi y z w := funext fun w => (phi_cyclic w y z).symm
      rw [this]; exact hasFDerivAt_phi_third y z x)
  have h2 : (D.comp (.inr ℝ Albert (Albert × Albert))).comp (.inl ℝ Albert Albert) =
      nativeInnerContinuous (glennieVector z x y) :=
    hy.unique (by
      have : (fun w => phi x w z) = fun w => phi z x w := funext fun w => phi_cyclic z x w
      rw [this]; exact hasFDerivAt_phi_third z x y)
  have h3 : (D.comp (.inr ℝ Albert (Albert × Albert))).comp (.inr ℝ Albert Albert) =
      nativeInnerContinuous (glennieVector x y z) :=
    hz.unique (hasFDerivAt_phi_third x y z)
  refine hd.congr_fderiv ?_
  rw [← ContinuousLinearMap.coprod_comp_inl_inr D,
    ← ContinuousLinearMap.coprod_comp_inl_inr (D.comp (.inr ℝ Albert (Albert × Albert))),
    h1, h2, h3]; rfl

theorem eq_top_of_fderiv_phiTriple_ne_zero
    (K : Submodule ℝ Albert) (h1 : (1 : Albert) ∈ K)
    (hJ : ∀ p ∈ K, ∀ q ∈ K, jordan p q ∈ K)
    (x y z : Albert) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hd : fderiv ℝ phiTriple (x, y, z) ≠ 0) : K = ⊤ := by
  have hU {a b : Albert} (ha : a ∈ K) (hb : b ∈ K) : U a b ∈ K :=
    K.sub_mem (K.smul_mem (2 : ℝ) (hJ a ha _ (hJ a ha b hb))) (hJ _ (hJ a ha a ha) b hb)
  have hC {a b c : Albert} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : commU a b c ∈ K :=
    K.sub_mem (hU ha (hU hb hc)) (hU hb (hU ha hc))
  have hG {a b c : Albert} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : glennieVector a b c ∈ K :=
    K.sub_mem
      (K.smul_mem (2 : ℝ) (K.sub_mem
        (K.add_mem (hJ _ (hC ha hb hc) _ (hJ _ hc _ (hJ _ ha _ hb)))
          (hJ _ (hJ _ (hC ha hb hc) _ hc) _ (hJ _ ha _ hb)))
        (hJ _ (hJ _ (hC ha hb hc) _ (hJ _ ha _ hb)) _ hc)))
      (hC ha hb (hU hc (hJ _ ha _ hb)))
  by_contra hK
  have hzero {a b c : Albert} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) : glennieVector a b c = 0 := by
    have hg := hG ha hb hc
    have hcur : (fun t : ℝ => phi a b (c + t • glennieVector a b c)) = fun _ => 0 :=
      funext fun t => by_contra fun hne =>
        hK (eq_top_of_phi_ne_zero K h1 hJ a b _ ha hb (K.add_mem hc (K.smul_mem t hg)) hne)
    have hlin : HasDerivAt (fun t : ℝ => c + t • glennieVector a b c) (glennieVector a b c) (0 : ℝ) := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (glennieVector a b c)).const_add c
    have hni (u v : Albert) : nativeInnerContinuous u v = inner u v := rfl
    have hd3 : HasDerivAt (fun t : ℝ => phi a b (c + t • glennieVector a b c))
        (inner (glennieVector a b c) (glennieVector a b c)) (0 : ℝ) := by
      simpa only [Function.comp_def, zero_smul, add_zero, hni] using
        (hasFDerivAt_phi_third a b (c + (0 : ℝ) • glennieVector a b c)).comp_hasDerivAt (0 : ℝ) hlin
    rw [hcur] at hd3
    exact (inner_self_eq_zero _).mp (hd3.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  apply hd
  rw [(hasFDerivAt_phiTriple x y z).fderiv]
  refine ContinuousLinearMap.ext fun ⟨a, b, c⟩ => ?_
  change inner (glennieVector y z x) a + (inner (glennieVector z x y) b + inner (glennieVector x y z) c) = 0
  rw [hzero hy hz hx, hzero hz hx hy, hzero hx hy hz, inner_zero_left, inner_zero_left, inner_zero_left]
  ring

end
end Glennie.Compact.GlennieFullDerivativeR01
