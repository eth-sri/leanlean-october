module
public import Glennie.Compact.AffineChart
public import Glennie.Theorems.ProjectorFrame

@[expose] public section
noncomputable section
namespace Glennie.SubmissionR03
open Compact.Affine20
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem flat_response (s t : ℝ) : phi flatXN (s • flatY1) (t • witnessZ) = s ^ 3 * (t ^ 3 * (-4)) := by
  norm_num [phi,U,flatXN,inner_coordinates,flat_coord,jordan_coord,oct_coord]
  ring

@[fun_prop] theorem cont_phi : Continuous phiOf := by
  unfold phiOf encoder phi U
  simp only [← jordanContinuous_apply,← nativeInnerContinuous_apply]
  fun_prop

@[fun_prop] theorem cont_full : Continuous fullLedger := by
  unfold fullLedger
  simp only [show ledger = fun p q r i j k => inner (jordan (p i) (q j)) (r k) from rfl,
    ← nativeInnerContinuous_apply,← jordanContinuous_apply]
  fun_prop
/-- A common neighbourhood for all the local conclusions. -/
structure Region where
  V : Set Chart
  isOpen : IsOpen V
  base : encode20 (fullLedger flatBase) ∈ V
  pos : Chart → Triple
  neg : Chart → Triple
  cp : ContinuousOn pos V
  cn : ContinuousOn neg V
  plus : ∀ b ∈ V, pos b ∈ fibre54 b ∧ 1/27 < phiOf (pos b)
  minus : ∀ b ∈ V, neg b ∈ fibre54 b ∧ phiOf (neg b) < -(1/27)

namespace Slice

theorem scale_sq : flatScale ^ 2 = 1/3 := by
  unfold flatScale; rw [div_pow, Real.sq_sqrt (by norm_num),one_pow]

def triple (t : ℝ) (v : V) : Triple := ![P,Q flatScale (Y v),Q t (Z v)]

theorem at_zero {t} (ht : t^2 = 1/3) : book flatScale t 0 = decC 0 := by
  have hs := scale_sq
  have z (i) : ext3 0 0 i = 0 := by fin_cases i <;> simp [ext3]
  have e (i j k) : decC 0 i j k = 1 / 9 := by
    norm_num [decC,decP,decQ,decR,lift4,lift8,z]
  simp only [funext_iff,Fin.forall_fin_succ,book,raw,diagonal,Y,Z,map_zero,add_zero,e]
  norm_num [cube,Q,projectorFrame,inner_coordinates,flat_coord,jordan_coord,oct_coord]
  grind (ringSteps := 100000)

private theorem sum_proj (x) :
    projectorFrame x 0 + projectorFrame x 1 + projectorFrame x 2 = 1 := by
  simp [projectorFrame]; module

private theorem is_frame (r : ℝ) (x) (h : cube x = 0)
    (he : ∀ i, trace (projectorFrame (r • x) i) = 1) : Frame (projectorFrame (r • x)) := by
  have a := he 0
  have b := he 1
  norm_num [projectorFrame,trace_smul,trace_sub] at a b
  have ht : trace (r • x) = 0 := by rw [trace_smul]; linarith
  apply projectorFrame_is_frame _ ht
  · unfold inner; linarith
  · simp [jordan_smul_right,jordan_smul_left,inner_smul_right,inner_smul_left,
      show inner x (jordan x x) = 0 from h]

theorem feasible {t} (b v) (hb : book flatScale t v = decC b) : triple t v ∈ fibre54 b := by
  obtain ⟨hd,hq,hr,hc⟩ := consistent_decode b
  let q := Q flatScale (Y v)
  let r := Q t (Z v)
  let w := ![cube (Y v),cube (Z v),v 26]
  have e (i j k) : ledger P q r i j k + w i = (decode20 b).1 i j k := by
    change inner (jordan _ _) _ + _ = _
    rw [inner_jordan_associative]
    exact congrFun (congrFun (congrFun hb i) j) k
  have m (i j) : Pair P q i j + 3 * w i = (decode20 b).2.1 i j := by
    rw [← summed P q r (sum_proj _),← congrArg (fun L => L.2.1 i j) hc]
    dsimp only [withPairs]
    linarith only [e i j 0,e i j 1,e i j 2]
  have off (i) : w i = 0 := by
    have h : Pair P q i 0 + Pair P q i 1 + Pair P q i 2 = 1 :=
      (pair_sum (sum_proj _) _).trans (first_frame.trace_one i)
    linarith only [(hd i).1,h,m i 0,m i 1,m i 2]
  simp only [off,add_zero] at e
  have eq := funext fun i => funext fun j => funext (e i j)
  have H := (congrArg withPairs eq).trans hc
  rw [marginal P q r first_frame.sum_unit (sum_proj _) (sum_proj _)] at H
  refine ⟨?_,H⟩
  rw [← H] at hq hr
  intro i
  fin_cases i
  · exact first_frame
  · exact is_frame flatScale (Y v) (off 0) fun i => ((pair_sum (show r 0+r 1+r 2=1 from sum_proj _) _).symm.trans (hq i).1)
  · exact is_frame t (Z v) (off 1) fun i => ((pair_sum first_frame.sum_unit _).symm.trans (hr i).1)

theorem base_point : encode20 (fullLedger flatBase) = 0 := by
  have h := (feasible 0 0 (at_zero scale_sq)).2
  rw [show flatBase = triple flatScale 0 by simp [flatBase,triple,Q,P,Y,Z],h,encode_decode]

private theorem sign (t) : phiOf (triple t 0) = flatScale ^ 3 * (t^3 * (-4)) := by
  change phi (encoder (projectorFrame flatXN))
    (encoder (projectorFrame (flatScale • Y 0)))
    (encoder (projectorFrame (t • Z 0))) = _
  simp only [projectorFrame_encoder, Y,Z,map_zero,
      add_zero,flat_response]

private theorem branch {t : ℝ} (ht : t^2 = 1/3) {I : Set ℝ} (hI : IsOpen I)
    (h : phiOf (triple t 0) ∈ I) :
    ∃ (V : Set Chart) (s : Chart → Triple), IsOpen V ∧ 0 ∈ V ∧ ContinuousOn s V ∧
      ∀ b ∈ V, s b ∈ fibre54 b ∧ phiOf (s b) ∈ I := by
  obtain ⟨e,he,hz⟩ := local_inverse scale_sq ht
  have c : Continuous decC := continuous_decode.fst
  have h0 : decC 0 = e 0 := by rw [he,at_zero ht]
  have hm : decC 0 ∈ e.target := h0.symm ▸ e.map_source hz
  let s := triple t ∘ e.symm ∘ decC
  have hs : Continuous (triple t) := by
    unfold triple Q Y Z projectorFrame; simp only [← jordanContinuous_apply]; fun_prop
  have hc : ContinuousOn s (decC ⁻¹' e.target) := hs.comp_continuousOn
    (e.continuousOn_symm.comp c.continuousOn (fun _ h => h))
  have ho := (cont_phi.comp_continuousOn hc).isOpen_inter_preimage
    (e.open_target.preimage c) hI
  refine ⟨_,s,ho,⟨hm,?_⟩,hc.mono Set.inter_subset_left,fun b hb => ⟨?_,hb.2⟩⟩
  · simpa only [Set.mem_preimage,Function.comp_apply,s,h0,e.left_inv hz] using h
  · refine feasible b (e.symm (decC b)) ?_
    rw [← he]; exact e.right_inv hb.1

end Slice
open Slice

def region : Region := Classical.choice (show Nonempty Region from by
  have e : flatScale ^ 3 * (flatScale^3 * (-4)) = -4 / 27 := by
    have := scale_sq; grind
  obtain ⟨U,p,o,h,c,f⟩ := branch (show (-flatScale)^2 = 1/3 by rw [neg_sq,scale_sq])
    (isOpen_Ioi (a := 1/27)) (by rw [Set.mem_Ioi,sign]; linarith)
  obtain ⟨W,n,o',h',c',g⟩ := branch scale_sq (isOpen_Iio (a := -(1/27)))
    (by rw [Set.mem_Iio,sign,e]; norm_num)
  exact ⟨_,o.inter o',by rw [base_point]; exact ⟨h,h'⟩,p,n,c.mono Set.inter_subset_left,c'.mono Set.inter_subset_right,
    fun b hb => f b hb.1, fun b hb => g b hb.2⟩)
end Glennie.SubmissionR03
