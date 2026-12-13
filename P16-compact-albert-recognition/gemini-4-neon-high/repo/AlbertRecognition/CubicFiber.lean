module

public import AlbertRecognition.OctonionSpin
public import Glennie.Automorphism
public import Glennie.Native.RealConjugation
public import Glennie.Native.Triality
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section
namespace AlbertRecognition
noncomputable section

open Glennie AlbertRecognition.FixedFrame
open scoped Quaternion

@[simp] private theorem alb_neg_d0 (x : Albert) : (-x).d0 = -x.d0 := rfl
@[simp] private theorem alb_neg_d1 (x : Albert) : (-x).d1 = -x.d1 := rfl
@[simp] private theorem alb_neg_d2 (x : Albert) : (-x).d2 = -x.d2 := rfl
@[simp] private theorem alb_neg_o01 (x : Albert) : (-x).o01 = -x.o01 := rfl
@[simp] private theorem alb_neg_o02 (x : Albert) : (-x).o02 = -x.o02 := rfl
@[simp] private theorem alb_neg_o12 (x : Albert) : (-x).o12 = -x.o12 := rfl
@[simp] private theorem alb_sub_d0 (x y : Albert) : (x - y).d0 = x.d0 - y.d0 := rfl
@[simp] private theorem alb_sub_d1 (x y : Albert) : (x - y).d1 = x.d1 - y.d1 := rfl
@[simp] private theorem alb_sub_d2 (x y : Albert) : (x - y).d2 = x.d2 - y.d2 := rfl
@[simp] private theorem alb_sub_o01 (x y : Albert) : (x - y).o01 = x.o01 - y.o01 := rfl
@[simp] private theorem alb_sub_o02 (x y : Albert) : (x - y).o02 = x.o02 - y.o02 := rfl
@[simp] private theorem alb_sub_o12 (x y : Albert) : (x - y).o12 = x.o12 - y.o12 := rfl

private theorem D_apply_native (x y z : V) :
    (D x y z : Albert) =
      jordan (x : Albert) (jordan (y : Albert) z) - jordan (y : Albert) (jordan (x : Albert) z) := by
  have htr : Glennie.trace (jordan (x : Albert) (jordan (y : Albert) z) -
      jordan (y : Albert) (jordan (x : Albert) z)) = 0 := by
    rw [trace_sub]
    change Glennie.inner (x : Albert) (jordan (y : Albert) z) - Glennie.inner (y : Albert) (jordan (x : Albert) z) = 0
    rw [← inner_jordan_associative, ← inner_jordan_associative, jordan_comm (y : Albert) x, sub_self]
  have hK (a b c : V) : KA a (KA b c) = project (jordan (a : Albert) (jordan (b : Albert) c)) - gA b c • a := by
    change project (jordan (a : Albert) (traceless (jordan (b : Albert) c))) = _
    rw [traceless, jordan_sub_right, jordan_smul_right, jordan_unit_right, map_sub, map_smul, project_V]; rfl
  have hD : D x y z = project (jordan (x : Albert) (jordan (y : Albert) z) -
      jordan (y : Albert) (jordan (x : Albert) z)) := by
    unfold D q operatorComm; rw [KB_referenceCubic]
    change gA y z • x - gA x z • y + (KA x (KA y z) - KA y (KA x z)) = _
    rw [map_sub, hK, hK]; module
  rw [hD]; change traceless _ = _; rw [traceless, htr]; simp

private theorem octDot_zero_l (a : Octonion) : octDot 0 a = 0 := by simp [octDot_coordinates]
private theorem octDot_zero_r (a : Octonion) : octDot a 0 = 0 := by simp [octDot_coordinates]
private theorem octConj_zero' : octConj (0 : Octonion) = 0 := by simp [octConj]

private theorem jordan_diag (r s t : ℝ) (x : Albert) :
    jordan ⟨r, s, t, 0, 0, 0⟩ x =
      ⟨r * x.d0, s * x.d1, t * x.d2, ((r + s) / 2) • x.o01, ((r + t) / 2) • x.o02, ((s + t) / 2) • x.o12⟩ := by
  apply Albert.ext
  all_goals simp [jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
    octDot_zero_l, octMul_zero_left, octMul_zero_right, octConj_zero', smul_smul, div_eq_mul_inv]
  all_goals ring

private theorem jordan_slot12 (a : Octonion) (x : Albert) :
    jordan (X12 a : Albert) x =
      ⟨0, octDot a x.o12, octDot a x.o12, (1 / 2 : ℝ) • octMul x.o02 (octConj a),
        (1 / 2 : ℝ) • octMul x.o01 a, ((x.d1 + x.d2) / 2) • a⟩ := by
  apply Albert.ext
  all_goals simp [X12, jordan_d0, jordan_d1, jordan_d2, jordan_o01, jordan_o02, jordan_o12,
    octDot_zero_l, octMul_zero_left, octMul_zero_right, octConj_zero', smul_smul, div_eq_mul_inv]
  all_goals ring

private theorem h0_val : (h 0 : Albert) = ⟨-2, 1, 1, 0, 0, 0⟩ := by
  apply Albert.ext <;> norm_num [h, e, unit]
private theorem h1_val : (h 1 : Albert) = ⟨1, -2, 1, 0, 0, 0⟩ := by
  apply Albert.ext <;> norm_num [h, e, unit]

private def frameAction (a : Octonion) : V →ₗ[ℝ] V := D (h 1) (X12 a)

private theorem frameAction_val (a : Octonion) (x : V) :
    (frameAction a x : Albert) =
      ⟨0, -(3 / 2 : ℝ) * octDot a (x : Albert).o12, (3 / 2 : ℝ) * octDot a (x : Albert).o12,
        (-(3 / 4 : ℝ)) • octMul (x : Albert).o02 (octConj a), (3 / 4 : ℝ) • octMul (x : Albert).o01 a,
        ((3 / 4 : ℝ) * ((x : Albert).d1 - (x : Albert).d2)) • a⟩ := by
  have hds (r : ℝ) (u v : Octonion) : octDot u (r • v) = r * octDot u v := by
    rw [octDot_comm, octDot_smul_left, octDot_comm v u]
  rw [frameAction, D_apply_native, h1_val]
  apply Albert.ext
  all_goals simp [jordan_diag, jordan_slot12, hds, octMul_smul_left, smul_smul]
  all_goals try simp only [← sub_smul]
  all_goals first | (ring; done) | module

private theorem frameAction_h0 (a : Octonion) : frameAction a (h 0) = 0 := Subtype.ext (by
  rw [frameAction_val, h0_val]; apply Albert.ext <;> simp [octDot_zero_r, octMul_zero_left])

private theorem frameAction_d (a : Octonion) : frameAction a frameD = (3 / 2 : ℝ) • X12 a := Subtype.ext (by
  rw [frameAction_val]; apply Albert.ext <;> (simp [frameD, X12, octDot_zero_r, octMul_zero_left]; try module))

private theorem frameAction_X12 (a z : Octonion) : frameAction a (X12 z) = (-(3 / 2 : ℝ) * octDot a z) • frameD :=
  Subtype.ext (by rw [frameAction_val]; apply Albert.ext <;> simp [X12, frameD, octMul_zero_left])

private theorem frameAction_spin (a : Octonion) (s : Spin) :
    frameAction a (frameSpin s) = (3 / 4 : ℝ) • frameSpin (spinJ a s) := Subtype.ext (by
  rcases s with ⟨u, v⟩; rw [frameAction_val]
  apply Albert.ext <;> simp [frameSpin, X01, X02, spinJ, octDot_zero_r])

private theorem D_h0_h1_zero : D (h 0) (h 1) = 0 := LinearMap.ext fun x => Subtype.ext (by
  rw [D_apply_native, h0_val, h1_val]
  apply Albert.ext <;> (simp [jordan_diag, smul_smul]; try first | (ring; done) | module))

private theorem D_h0_X12_zero (a : Octonion) : D (h 0) (X12 a) = 0 := LinearMap.ext fun x => Subtype.ext (by
  rw [D_apply_native, h0_val]
  apply Albert.ext <;> simp [jordan_diag, jordan_slot12, octMul_smul_left, smul_smul] <;>
    first | (ring; done) | module)

private theorem h0_frame_commutes (B : SymmetricCubic) (hB : A (q referenceCubic) B = 0) (a : Octonion) :
    (KB B (h 0)).comp (frameAction a) = (frameAction a).comp (KB B (h 0)) := by
  have hAW : A wedge B = 0 := by
    funext x y z; apply LinearMap.ext; intro v
    change ((KB B x) (gA z v • y - gA y v • z) - (gA z (KB B x v) • y - gA y (KB B x v) • z)) +
      ((KB B y) (gA x v • z - gA z v • x) - (gA x (KB B y v) • z - gA z (KB B y v) • x)) +
      ((KB B z) (gA y v • x - gA x v • y) - (gA y (KB B z v) • x - gA x (KB B z v) • y)) = 0
    simp only [map_sub, map_smul]
    rw [← KB_selfadjoint B x z v, ← KB_selfadjoint B x y v, ← KB_selfadjoint B y x v,
      ← KB_selfadjoint B y z v, ← KB_selfadjoint B z y v, ← KB_selfadjoint B z x v,
      KB_comm B x y, KB_comm B x z, KB_comm B y z]; module
  have hAD : A D B = 0 := by
    have hadd : A D B = A wedge B + A (q referenceCubic) B := by
      funext x y z; apply LinearMap.ext; intro v
      simp only [A, D, operatorComm, Pi.add_apply, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, map_add]; module
    rw [hadd, hAW, hB, zero_add]
  have hDswap (x y : V) : D y x = -D x y := LinearMap.ext fun v => by
    simp only [D, wedge, q, operatorComm, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]; module
  have hzx : D (X12 a) (h 0) = 0 := by rw [hDswap, D_h0_X12_zero, neg_zero]
  have hc := congrArg (fun F => F (h 0) (h 1) (X12 a)) hAD
  have hc' : operatorComm (KB B (h 0)) (frameAction a) = 0 := by
    have hz (P : V →ₗ[ℝ] V) : operatorComm P 0 = 0 := LinearMap.ext fun v => by simp [operatorComm]
    simpa only [A, hzx, D_h0_h1_zero, hz, zero_add, add_zero, frameAction, Pi.zero_apply] using hc
  exact sub_eq_zero.mp hc'

private theorem frame_commutant_scalar_blocks (G : Module.End ℝ V)
    (hG : ∀ t : Fin 8, G.comp (frameAction (octBasis t)) = (frameAction (octBasis t)).comp G) :
    ∃ a b c : ℝ, G (h 0) = a • h 0 ∧ G frameD = b • frameD ∧
      (∀ z : Octonion, G (X12 z) = b • X12 z) ∧ (∀ s : Spin, G (frameSpin s) = c • frameSpin s) := by
  let sq (t : Fin 8) : Module.End ℝ V := (frameAction (octBasis t)).comp (frameAction (octBasis t))
  let S : Module.End ℝ V := sq 0 + sq 1 + sq 2 + sq 3 + sq 4 + sq 5 + sq 6 + sq 7
  have hdot (t : Fin 8) : octDot (octBasis t) (octBasis t) = 1 := by
    fin_cases t <;> norm_num [octBasis, octDot_coordinates, octNormSq, Quaternion.normSq_def', octScalar, qi, qj, qk]
  have hJsq (t : Fin 8) (s : Spin) : spinJ (octBasis t) (spinJ (octBasis t) s) = -s := by
    rcases s with ⟨u, v⟩
    by_cases ht : t = 0
    · subst t; simp [spinJ]
    · rw [spinJ_imag_apply _ (octBasis_conj_imag t ht), spinJ_imag_apply _ (octBasis_conj_imag t ht)]
      have hsq : octMul (octBasis t) (octBasis t) = octScalar (-1) := by
        fin_cases t <;> simp_all [octBasis] <;> apply Prod.ext <;> apply Quaternion.ext <;>
          norm_num [octMul, octScalar, qi, qj, qk, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      have hl (z : Octonion) : octMul (octMul z (octBasis t)) (octBasis t) = -z := by
        rw [octMul_right_alternative, hsq, octMul_scalar_right]; simp
      exact Prod.ext (hl u) (hl v)
  have hSh0 : S (h 0) = 0 := by simp [S, sq, frameAction_h0]
  have hSd : S frameD = (-18 : ℝ) • frameD := by
    have h1 (t : Fin 8) : sq t frameD = (-(9 / 4 : ℝ)) • frameD := by
      simp only [sq, LinearMap.comp_apply, frameAction_d, map_smul, frameAction_X12, hdot]; module
    simp only [S, LinearMap.add_apply, h1]; module
  have hS12 (z : Octonion) : S (X12 z) = (-(9 / 4 : ℝ)) • X12 z := by
    have h1 (t : Fin 8) : sq t (X12 z) = (-(9 / 4 : ℝ)) • X12 (octDot (octBasis t) z • octBasis t) := by
      simp only [sq, LinearMap.comp_apply, frameAction_X12, map_smul, frameAction_d]; module
    have hres : octDot (octBasis 0) z • octBasis 0 + octDot (octBasis 1) z • octBasis 1 +
        octDot (octBasis 2) z • octBasis 2 + octDot (octBasis 3) z • octBasis 3 +
        octDot (octBasis 4) z • octBasis 4 + octDot (octBasis 5) z • octBasis 5 +
        octDot (octBasis 6) z • octBasis 6 + octDot (octBasis 7) z • octBasis 7 = z := by
      simpa [octBasis, octDot_coordinates, octScalar, qi, qj, qk] using (oct_decompose z).symm
    simp only [S, LinearMap.add_apply, h1]
    simpa only [map_add, smul_add] using congrArg (fun v : V => (-(9 / 4 : ℝ)) • v) (congrArg X12 hres)
  have hSsp (s : Spin) : S (frameSpin s) = (-(9 / 2 : ℝ)) • frameSpin s := by
    have h1 (t : Fin 8) : sq t (frameSpin s) = (-(9 / 16 : ℝ)) • frameSpin s := by
      simp only [sq, LinearMap.comp_apply, frameAction_spin, map_smul, hJsq, map_neg]; module
    simp only [S, LinearMap.add_apply, h1]; module
  have hScoord (x : V) : frameCoordinates (S x) =
      (0, -18 * (frameCoordinates x).2.1, (-(9 / 4 : ℝ)) • (frameCoordinates x).2.2.1,
        (-(9 / 2 : ℝ)) • (frameCoordinates x).2.2.2) := by
    have hS' : S x = (frameCoordinates x).2.1 • ((-18 : ℝ) • frameD) +
        (-(9 / 4 : ℝ)) • X12 (frameCoordinates x).2.2.1 + (-(9 / 2 : ℝ)) • frameSpin (frameCoordinates x).2.2.2 := by
      conv_lhs => rw [frame_decompose x]
      simp only [map_add, map_smul, hSh0, hSd, hS12, hSsp, smul_zero, zero_add]
    have heq : S x = frameCoordinates.symm (0, -18 * (frameCoordinates x).2.1,
        (-(9 / 4 : ℝ)) • (frameCoordinates x).2.2.1, (-(9 / 2 : ℝ)) • (frameCoordinates x).2.2.2) := by
      rw [hS']
      refine Subtype.ext (by apply Albert.ext <;>
        simp [frameCoordinates, frameD, X12, frameSpin, X01, X02] <;> ring)
    rw [heq, frameCoordinates.apply_symm_apply]
  have hGS (x : V) : G (S x) = S (G x) := by
    have hs (t : Fin 8) : G (sq t x) = sq t (G x) := by
      have h (y : V) : G (frameAction (octBasis t) y) = frameAction (octBasis t) (G y) := LinearMap.congr_fun (hG t) y
      change G (frameAction (octBasis t) (frameAction (octBasis t) x)) =
        frameAction (octBasis t) (frameAction (octBasis t) (G x))
      rw [h, h]
    simp only [S, LinearMap.add_apply, map_add, hs]
  have hne {M : Type} [AddCommGroup M] [Module ℝ M] {r s : ℝ} {x : M} (hx : r • x = s • x) (hrs : r ≠ s) : x = 0 := by
    have h0 : (r - s) • x = 0 := by rw [sub_smul, hx, sub_self]
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hrs)] using congrArg ((r - s)⁻¹ • ·) h0
  have heig (μ : ℝ) (x : V) (hx : S x = μ • x) :
      0 = μ * (frameCoordinates (G x)).1 ∧ -18 * (frameCoordinates (G x)).2.1 = μ * (frameCoordinates (G x)).2.1 ∧
      (-(9 / 4 : ℝ)) • (frameCoordinates (G x)).2.2.1 = μ • (frameCoordinates (G x)).2.2.1 ∧
      (-(9 / 2 : ℝ)) • (frameCoordinates (G x)).2.2.2 = μ • (frameCoordinates (G x)).2.2.2 := by
    have h : frameCoordinates (S (G x)) = μ • frameCoordinates (G x) := by
      rw [← hGS, hx, map_smul, map_smul]
    rw [hScoord] at h
    exact ⟨congrArg (·.1) h, congrArg (·.2.1) h, congrArg (·.2.2.1) h, congrArg (·.2.2.2) h⟩
  have ha : G (h 0) = (frameCoordinates (G (h 0))).1 • h 0 := by
    obtain ⟨_, h1, h2, h3⟩ := heig 0 (h 0) (by rw [hSh0, zero_smul])
    have c1 : (frameCoordinates (G (h 0))).2.1 = 0 := by linarith
    have c2 : (frameCoordinates (G (h 0))).2.2.1 = 0 := hne h2 (by norm_num)
    have c3 : (frameCoordinates (G (h 0))).2.2.2 = 0 := hne h3 (by norm_num)
    conv_lhs => rw [frame_decompose (G (h 0))]
    rw [c1, c2, c3]; simp
  have hb : G frameD = (frameCoordinates (G frameD)).2.1 • frameD := by
    obtain ⟨h0, _, h2, h3⟩ := heig (-18) frameD hSd
    have c0 : (frameCoordinates (G frameD)).1 = 0 := by linarith
    have c2 : (frameCoordinates (G frameD)).2.2.1 = 0 := hne h2 (by norm_num)
    have c3 : (frameCoordinates (G frameD)).2.2.2 = 0 := hne h3 (by norm_num)
    conv_lhs => rw [frame_decompose (G frameD)]
    rw [c0, c2, c3]; simp
  let b := (frameCoordinates (G frameD)).2.1
  have h12 (z : Octonion) : G (X12 z) = b • X12 z :=
    LinearMap.congr_fun (oct_domain_linear_ext (G.comp X12) (b • X12) fun t => by
      have h := LinearMap.congr_fun (hG t) frameD
      change G (frameAction (octBasis t) frameD) = frameAction (octBasis t) (G frameD) at h
      rw [frameAction_d, map_smul, hb, map_smul, frameAction_d] at h
      have h' := congrArg ((2 / 3 : ℝ) • ·) h
      simp only [smul_smul] at h'
      change G (X12 (octBasis t)) = b • X12 (octBasis t)
      have hl : (2 / 3 : ℝ) * (3 / 2) = 1 := by norm_num
      have hr : (2 / 3 : ℝ) * ((frameCoordinates (G frameD)).2.1 * (3 / 2)) = b := by dsimp [b]; ring
      simpa only [hl, hr, one_smul] using h') z
  let spProj : V →ₗ[ℝ] Spin :=
    (LinearMap.snd ℝ Octonion Spin).comp ((LinearMap.snd ℝ ℝ (Octonion × Spin)).comp
      ((LinearMap.snd ℝ ℝ (ℝ × Octonion × Spin)).comp frameCoordinates.toLinearMap))
  let F : Module.End ℝ Spin := spProj.comp (G.comp frameSpin)
  have hsp_rec (s : Spin) : G (frameSpin s) = frameSpin (F s) := by
    obtain ⟨h0, h1, h2, _⟩ := heig (-(9 / 2)) (frameSpin s) (hSsp s)
    have c0 : (frameCoordinates (G (frameSpin s))).1 = 0 := by linarith
    have c1 : (frameCoordinates (G (frameSpin s))).2.1 = 0 := by linarith
    have c2 : (frameCoordinates (G (frameSpin s))).2.2.1 = 0 := hne h2 (by norm_num)
    conv_lhs => rw [frame_decompose (G (frameSpin s))]
    rw [c0, c1, c2]; simp [F, spProj]
  have hsp_inj : Function.Injective frameSpin := fun s t hst => by
    have h := congrArg spProj hst
    have hi (x : Spin) : spProj (frameSpin x) = x := by
      rcases x with ⟨u, v⟩; change ((frameSpin (u, v) : Albert).o01, (frameSpin (u, v) : Albert).o02) = _; simp [frameSpin, X01, X02]
    rwa [hi, hi] at h
  obtain ⟨c, hc⟩ := spin_commutant_scalar F fun t => LinearMap.ext fun s => hsp_inj (by
    have hsc : (3 / 4 : ℝ) • frameSpin (F (spinJ (octBasis t) s)) = (3 / 4 : ℝ) • frameSpin (spinJ (octBasis t) (F s)) := by
      calc _ = G (frameAction (octBasis t) (frameSpin s)) := by rw [frameAction_spin, map_smul, hsp_rec]
        _ = frameAction (octBasis t) (G (frameSpin s)) := LinearMap.congr_fun (hG t) (frameSpin s)
        _ = _ := by rw [hsp_rec, frameAction_spin]
    simpa [smul_smul] using congrArg ((4 / 3 : ℝ) • ·) hsc)
  exact ⟨(frameCoordinates (G (h 0))).1, b, c, ha, hb, h12, fun s => by rw [hsp_rec, hc]; exact map_smul frameSpin c s⟩

private def automorphismV (g : CompactAutomorphism) : V ≃ₗ[ℝ] V where
  toFun x := ⟨g.equiv (x : Albert), by change trace (g.equiv (x : Albert)) = 0; rw [g.map_trace]; exact trace_V x⟩
  invFun x := ⟨g.symm.equiv (x : Albert), by change trace (g.symm.equiv (x : Albert)) = 0; rw [g.symm.map_trace]; exact trace_V x⟩
  left_inv x := Subtype.ext (g.equiv.symm_apply_apply _)
  right_inv x := Subtype.ext (g.equiv.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add g.equiv _ _)
  map_smul' r x := Subtype.ext (by
    change g.equiv (r • (x : Albert)) = r • g.equiv (x : Albert)
    exact map_smul g.equiv r (x : Albert))

private theorem automorphismV_KA (g : CompactAutomorphism) (x y : V) :
    automorphismV g (KA x y) = KA (automorphismV g x) (automorphismV g y) :=
  Subtype.ext (by
    change g.equiv (traceless (jordan (x : Albert) y)) = traceless (jordan (g.equiv (x : Albert)) (g.equiv y))
    rw [g.map_traceless, g.map_jordan])

private def pullbackCubic (T : V ≃ₗ[ℝ] V) (B : SymmetricCubic) : SymmetricCubic where
  form :=
    { toFun := fun x =>
        { toFun := fun y => (B.form (T x) (T y)).comp T.toLinearMap
          map_add' := fun y z => LinearMap.ext fun v => by
            change B.form (T x) (T (y + z)) (T v) = B.form (T x) (T y) (T v) + B.form (T x) (T z) (T v)
            rw [map_add, map_add, LinearMap.add_apply]
          map_smul' := fun r y => LinearMap.ext fun v => by
            change B.form (T x) (T (r • y)) (T v) = r * B.form (T x) (T y) (T v)
            rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] }
      map_add' := fun x y => LinearMap.ext fun z => LinearMap.ext fun v => by
        change B.form (T (x + y)) (T z) (T v) = B.form (T x) (T z) (T v) + B.form (T y) (T z) (T v)
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
      map_smul' := fun r x => LinearMap.ext fun y => LinearMap.ext fun z => by
        change B.form (T (r • x)) (T y) (T z) = r * B.form (T x) (T y) (T z)
        rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] }
  swap12 x y z := B.swap12 (T x) (T y) (T z)
  swap23 x y z := B.swap23 (T x) (T y) (T z)

private theorem automorphismV_KB_pullback (g : CompactAutomorphism) (B : SymmetricCubic) (x y : V) :
    automorphismV g (KB (pullbackCubic (automorphismV g) B) x y) = KB B (automorphismV g x) (automorphismV g y) := by
  apply metricDual.injective; apply LinearMap.ext; intro z
  obtain ⟨w, rfl⟩ := (automorphismV g).surjective z
  have hg : gA (automorphismV g (KB (pullbackCubic (automorphismV g) B) x y)) (automorphismV g w) =
      gA (KB (pullbackCubic (automorphismV g) B) x y) w := congrArg (· / 3) (g.inner_map _ _)
  change gA _ _ = gA _ _; rw [hg, KB_pairing, KB_pairing]; rfl

private theorem A_q_pullback_zero (g : CompactAutomorphism) (B : SymmetricCubic) (hB : A (q referenceCubic) B = 0) :
    A (q referenceCubic) (pullbackCubic (automorphismV g) B) = 0 := by
  have hint (P Q R S : V →ₗ[ℝ] V) (hP : ∀ v, automorphismV g (P v) = R (automorphismV g v))
      (hQ : ∀ v, automorphismV g (Q v) = S (automorphismV g v)) (v : V) :
      automorphismV g (operatorComm P Q v) = operatorComm R S (automorphismV g v) := by
    change automorphismV g (P (Q v) - Q (P v)) = _; simp only [map_sub, hP, hQ]; rfl
  have hq (x y v : V) : automorphismV g (q referenceCubic x y v) =
      q referenceCubic (automorphismV g x) (automorphismV g y) (automorphismV g v) := by
    simp only [q, KB_referenceCubic]; exact hint _ _ _ _ (automorphismV_KA g x) (automorphismV_KA g y) v
  funext x y z; apply LinearMap.ext; intro v; apply (automorphismV g).injective
  have h1 := hint _ _ _ _ (automorphismV_KB_pullback g B x) (hq y z) v
  have h2 := hint _ _ _ _ (automorphismV_KB_pullback g B y) (hq z x) v
  have h3 := hint _ _ _ _ (automorphismV_KB_pullback g B z) (hq x y) v
  have h0 : A (q referenceCubic) B (automorphismV g x) (automorphismV g y) (automorphismV g z) (automorphismV g v) = 0 := by
    rw [hB]; rfl
  have hsum : automorphismV g (A (q referenceCubic) (pullbackCubic (automorphismV g) B) x y z v) =
      A (q referenceCubic) B (automorphismV g x) (automorphismV g y) (automorphismV g z) (automorphismV g v) := by
    change automorphismV g (_ + _ + _) = _ + _ + _
    rw [map_add, map_add, h1, h2, h3]
  rw [hsum, h0]; simp

private def cyclicAut : CompactAutomorphism := realSwap02Automorphism.comp realSwap01Automorphism
private def cyclicV : V ≃ₗ[ℝ] V := automorphismV cyclicAut

private theorem cyclicV_coords (x : V) :
    (cyclicV x : Albert) = ⟨(x : Albert).d2, (x : Albert).d0, (x : Albert).d1,
      octConj (x : Albert).o02, octConj (x : Albert).o12, (x : Albert).o01⟩ := by
  change realConjugateAlbert realSwap02 (realConjugateAlbert realSwap01 (x : Albert)) = _
  rw [realSwap01_coordinates, realSwap02_coordinates, octConj_conj]

private theorem cyclicV_h0 : cyclicV (h 0) = h 1 := Subtype.ext (by rw [cyclicV_coords]; apply Albert.ext <;> norm_num [h, e, unit, octConj])
private theorem cyclicV_h1 : cyclicV (h 1) = h 2 := Subtype.ext (by rw [cyclicV_coords]; apply Albert.ext <;> norm_num [h, e, unit, octConj])
private theorem cyclicV_h2 : cyclicV (h 2) = h 0 := Subtype.ext (by rw [cyclicV_coords]; apply Albert.ext <;> norm_num [h, e, unit, octConj])
private theorem cyclicV_X01 (u : Octonion) : cyclicV (X01 u) = X12 u := Subtype.ext (by rw [cyclicV_coords]; apply Albert.ext <;> simp [X01, X12, octConj])
private theorem cyclicV_X02 (u : Octonion) : cyclicV (X02 u) = X01 (octConj u) := Subtype.ext (by rw [cyclicV_coords]; apply Albert.ext <;> simp [X01, X02, octConj])
private theorem cyclicV_X12 (u : Octonion) : cyclicV (X12 u) = X02 (octConj u) := Subtype.ext (by rw [cyclicV_coords]; apply Albert.ext <;> simp [X02, X12, octConj])

private theorem KA_h0_coords (x : V) :
    KA (h 0) x = (-(frameCoordinates x).1) • h 0 + (frameCoordinates x).2.1 • frameD +
      X12 (frameCoordinates x).2.2.1 + (-(1 / 2 : ℝ)) • frameSpin (frameCoordinates x).2.2.2 := by
  have h1 : (KA (h 0) x : Albert) =
      ⟨-(x : Albert).d0, (x : Albert).d1 + (x : Albert).d0, (x : Albert).d2 + (x : Albert).d0,
        (-(1 / 2 : ℝ)) • (x : Albert).o01, (-(1 / 2 : ℝ)) • (x : Albert).o02, (x : Albert).o12⟩ := by
    change traceless (jordan (h 0 : Albert) x) = _
    rw [h0_val, jordan_diag, traceless, trace]
    have htv : (x : Albert).d0 + (x : Albert).d1 + (x : Albert).d2 = 0 := trace_V x
    apply Albert.ext <;> simp <;> first | linarith | module
  apply Subtype.ext; rw [h1]
  have htv : (x : Albert).d0 + (x : Albert).d1 + (x : Albert).d2 = 0 := trace_V x
  apply Albert.ext <;> simp [frameCoordinates, h, e, frameD, X12, frameSpin, X01, X02] <;> linarith

private theorem fixedFrame_gate_h0 (B : SymmetricCubic) (hB : A (q referenceCubic) B = 0) :
    ∃ b : ℝ, KB B (h 0) = b • KA (h 0) := by
  have hcoarse (C : SymmetricCubic) (hC : A (q referenceCubic) C = 0) :
      ∃ a b c : ℝ, KB C (h 0) (h 0) = a • h 0 ∧
        KB C (h 0) (h 1 + (1 / 2 : ℝ) • h 0) = b • (h 1 + (1 / 2 : ℝ) • h 0) ∧
        KB C (h 0) (h 2 + (1 / 2 : ℝ) • h 0) = b • (h 2 + (1 / 2 : ℝ) • h 0) ∧
        (∀ u, KB C (h 0) (X01 u) = c • X01 u) ∧ (∀ u, KB C (h 0) (X02 u) = c • X02 u) ∧
        (∀ u, KB C (h 0) (X12 u) = b • X12 u) := by
    obtain ⟨a, b, c, ha, hd, h12, hsp⟩ := frame_commutant_scalar_blocks (KB C (h 0)) fun t => h0_frame_commutes C hC _
    have h1 : h 1 + (1 / 2 : ℝ) • h 0 = (-(3 / 2 : ℝ)) • frameD :=
      Subtype.ext (by apply Albert.ext <;> norm_num [h, e, unit, frameD])
    have h2 : h 2 + (1 / 2 : ℝ) • h 0 = (3 / 2 : ℝ) • frameD :=
      Subtype.ext (by apply Albert.ext <;> norm_num [h, e, unit, frameD])
    refine ⟨a, b, c, ha, by rw [h1, map_smul, hd]; module, by rw [h2, map_smul, hd]; module,
      fun u => by simpa [frameSpin_apply] using hsp (u, 0), fun u => by simpa [frameSpin_apply] using hsp (0, u), h12⟩
  have htr {C : SymmetricCubic} {x y : V} {r : ℝ} (hxy : KB (pullbackCubic cyclicV C) x y = r • y) :
      KB C (cyclicV x) (cyclicV y) = r • cyclicV y := by
    change KB C (automorphismV cyclicAut x) (automorphismV cyclicAut y) = _
    rw [← automorphismV_KB_pullback cyclicAut C]
    change automorphismV cyclicAut (KB (pullbackCubic cyclicV C) x y) = _
    rw [hxy, map_smul]; rfl
  obtain ⟨a0, b0, c0, ha0, h01, h02, x01_0, x02_0, x12_0⟩ := hcoarse B hB
  let B1 := pullbackCubic cyclicV B
  have hB1 : A (q referenceCubic) B1 = 0 := A_q_pullback_zero cyclicAut B hB
  obtain ⟨a1, b1, c1, ha1', h12', h10', x01_1', x02_1', x12_1'⟩ := hcoarse B1 hB1
  let B2 := pullbackCubic cyclicV B1
  have hB2 : A (q referenceCubic) B2 = 0 := A_q_pullback_zero cyclicAut B1 hB1
  obtain ⟨a2, b2, c2, ha2', h20', h21', x01_2', x02_2', x12_2'⟩ := hcoarse B2 hB2
  have ha1 : KB B (h 1) (h 1) = a1 • h 1 := by simpa only [cyclicV_h0] using htr ha1'
  have h10 : KB B (h 1) (h 0 + (1 / 2 : ℝ) • h 1) = b1 • (h 0 + (1 / 2 : ℝ) • h 1) := by
    simpa only [map_add, map_smul, cyclicV_h0, cyclicV_h2] using htr h10'
  have h12 : KB B (h 1) (h 2 + (1 / 2 : ℝ) • h 1) = b1 • (h 2 + (1 / 2 : ℝ) • h 1) := by
    simpa only [map_add, map_smul, cyclicV_h0, cyclicV_h1] using htr h12'
  have ha2 : KB B (h 2) (h 2) = a2 • h 2 := by simpa only [cyclicV_h0, cyclicV_h1] using htr (htr ha2')
  have h20 : KB B (h 2) (h 0 + (1 / 2 : ℝ) • h 2) = b2 • (h 0 + (1 / 2 : ℝ) • h 2) := by
    simpa only [map_add, map_smul, cyclicV_h0, cyclicV_h1, cyclicV_h2] using htr (htr h20')
  have h21 : KB B (h 2) (h 1 + (1 / 2 : ℝ) • h 2) = b2 • (h 1 + (1 / 2 : ℝ) • h 2) := by
    simpa only [map_add, map_smul, cyclicV_h0, cyclicV_h1, cyclicV_h2] using htr (htr h21')
  have hcross {i j : Fin 3} {ai bi aj bj : ℝ} (hij : i ≠ j)
      (hii : KB B (h i) (h i) = ai • h i) (hjj : KB B (h j) (h j) = aj • h j)
      (hi : KB B (h i) (h j + (1 / 2 : ℝ) • h i) = bi • (h j + (1 / 2 : ℝ) • h i))
      (hj : KB B (h j) (h i + (1 / 2 : ℝ) • h j) = bj • (h i + (1 / 2 : ℝ) • h j)) :
      ai = bi - 2 * bj := by
    have h1 : KB B (h i) (h j) = bi • h j + ((bi - ai) / 2) • h i := by
      calc KB B (h i) (h j) = KB B (h i) (h j + (1 / 2 : ℝ) • h i) - (1 / 2 : ℝ) • KB B (h i) (h i) := by rw [map_add, map_smul]; module
        _ = _ := by rw [hi, hii]; module
    have h2 : KB B (h j) (h i) = bj • h i + ((bj - aj) / 2) • h j := by
      calc KB B (h j) (h i) = KB B (h j) (h i + (1 / 2 : ℝ) • h j) - (1 / 2 : ℝ) • KB B (h j) (h j) := by rw [map_add, map_smul]; module
        _ = _ := by rw [hj, hjj]; module
    have heq : bi • h j + ((bi - ai) / 2) • h i = bj • h i + ((bj - aj) / 2) • h j := by
      rw [← h1, ← h2, KB_comm]
    have hd0 := congrArg (fun x : V => (x : Albert).d0) heq
    have hd1 := congrArg (fun x : V => (x : Albert).d1) heq
    have hd2 := congrArg (fun x : V => (x : Albert).d2) heq
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (norm_num [h, e, unit] at hd0 hd1 hd2; linarith)
  have e01 := hcross (by decide) ha0 ha1 h01 h10
  have e02 := hcross (by decide) ha0 ha2 h02 h20
  have e10 := hcross (by decide) ha1 ha0 h10 h01
  have e12 := hcross (by decide) ha1 ha2 h12 h21
  have e20 := hcross (by decide) ha2 ha0 h20 h02
  have hb1 : b1 = b0 := by linarith
  have hb2 : b2 = b0 := by linarith
  have ha0_eq : a0 = -b0 := by linarith
  have hsum (v : V) : KB B (h 0) v + KB B (h 1) v + KB B (h 2) v = 0 := by
    simpa only [map_add, LinearMap.add_apply, map_zero, LinearMap.zero_apply] using congrArg (fun x => KB B x v) h_sum_zero
  have u1 : octConj (octScalar 1) = octScalar 1 := by simp [octConj, octScalar]
  have s01_1 : KB B (h 1) (X01 (octScalar 1)) = c1 • X01 (octScalar 1) := by
    simpa only [cyclicV_h0, cyclicV_X02, u1] using htr (x02_1' (octScalar 1))
  have s02_1 : KB B (h 1) (X02 (octScalar 1)) = b1 • X02 (octScalar 1) := by
    simpa only [cyclicV_h0, cyclicV_X12, u1] using htr (x12_1' (octScalar 1))
  have s12_1 : KB B (h 1) (X12 (octScalar 1)) = c1 • X12 (octScalar 1) := by
    simpa only [cyclicV_h0, cyclicV_X01] using htr (x01_1' (octScalar 1))
  have s01_2 : KB B (h 2) (X01 (octScalar 1)) = b2 • X01 (octScalar 1) := by
    simpa only [cyclicV_h0, cyclicV_h1, cyclicV_X12, cyclicV_X02, u1] using htr (htr (x12_2' (octScalar 1)))
  have s02_2 : KB B (h 2) (X02 (octScalar 1)) = c2 • X02 (octScalar 1) := by
    simpa only [cyclicV_h0, cyclicV_h1, cyclicV_X01, cyclicV_X12, u1] using htr (htr (x01_2' (octScalar 1)))
  have s12_2 : KB B (h 2) (X12 (octScalar 1)) = c2 • X12 (octScalar 1) := by
    simpa only [cyclicV_h0, cyclicV_h1, cyclicV_X02, cyclicV_X01, u1] using htr (htr (x02_2' (octScalar 1)))
  have r01 := congrArg (fun x : V => (x : Albert).o01.1.re)
    (show c0 • X01 (octScalar 1) + c1 • X01 (octScalar 1) + b2 • X01 (octScalar 1) = 0 by
      simpa only [x01_0, s01_1, s01_2] using hsum (X01 (octScalar 1)))
  have r02 := congrArg (fun x : V => (x : Albert).o02.1.re)
    (show c0 • X02 (octScalar 1) + b1 • X02 (octScalar 1) + c2 • X02 (octScalar 1) = 0 by
      simpa only [x02_0, s02_1, s02_2] using hsum (X02 (octScalar 1)))
  have r12 := congrArg (fun x : V => (x : Albert).o12.1.re)
    (show b0 • X12 (octScalar 1) + c1 • X12 (octScalar 1) + c2 • X12 (octScalar 1) = 0 by
      simpa only [x12_0, s12_1, s12_2] using hsum (X12 (octScalar 1)))
  norm_num [X01, X02, X12, octScalar] at r01 r02 r12
  have hc0_eq : c0 = -b0 / 2 := by linarith
  have hd0 : KB B (h 0) frameD = b0 • frameD := by
    have h2 : frameD = (2 / 3 : ℝ) • (h 2 + (1 / 2 : ℝ) • h 0) :=
      Subtype.ext (by apply Albert.ext <;> norm_num [frameD, h, e, unit])
    rw [h2, map_smul, h02]; module
  refine ⟨b0, LinearMap.ext fun x => ?_⟩
  change KB B (h 0) x = b0 • KA (h 0) x
  rw [KA_h0_coords x]
  rcases hs : (frameCoordinates x).2.2.2 with ⟨u, v⟩
  conv_lhs => rw [frame_decompose x, hs, frameSpin_apply]
  simp only [map_add, map_smul, ha0, ha0_eq, hd0, x12_0, x01_0, x02_0, hc0_eq, frameSpin_apply]
  module

private theorem KA_h0_injective : Function.Injective (KA (h 0)) := fun x y hxy => by
  have hz : KA (h 0) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [KA_h0_coords] at hz
  have hrec : (-(frameCoordinates (x - y)).1) • h 0 + (frameCoordinates (x - y)).2.1 • frameD +
      X12 (frameCoordinates (x - y)).2.2.1 + (-(1 / 2 : ℝ)) • frameSpin (frameCoordinates (x - y)).2.2.2 =
      frameCoordinates.symm (-(frameCoordinates (x - y)).1, (frameCoordinates (x - y)).2.1,
        (frameCoordinates (x - y)).2.2.1, (-(1 / 2 : ℝ)) • (frameCoordinates (x - y)).2.2.2) :=
    Subtype.ext (by apply Albert.ext <;> simp [frameCoordinates, h, e, frameD, X12, frameSpin, X01, X02] <;> ring)
  have hc := congrArg frameCoordinates (hrec.symm.trans hz)
  rw [frameCoordinates.apply_symm_apply, map_zero] at hc
  have h1 : (frameCoordinates (x - y)).1 = 0 := neg_eq_zero.mp (congrArg (·.1) hc)
  have h2 : (frameCoordinates (x - y)).2.1 = 0 := congrArg (·.2.1) hc
  have h3 : (frameCoordinates (x - y)).2.2.1 = 0 := congrArg (·.2.2.1) hc
  have h4 : (frameCoordinates (x - y)).2.2.2 = 0 := by
    have h := congrArg (·.2.2.2) hc
    simpa [smul_smul] using congrArg ((-2 : ℝ) • ·) h
  have hxy0 : x - y = 0 := by rw [frame_decompose (x - y), h1, h2, h3, h4]; simp
  exact sub_eq_zero.mp hxy0

private theorem orbit_span_top :
    Submodule.span ℝ {v : V | ∃ g : CompactAutomorphism, automorphismV g (h 0) = v} = ⊤ := by
  set S := Submodule.span ℝ {v : V | ∃ g : CompactAutomorphism, automorphismV g (h 0) = v}
  have hmem (g : CompactAutomorphism) : automorphismV g (h 0) ∈ S := Submodule.subset_span ⟨g, rfl⟩
  have hinv (g : CompactAutomorphism) {v : V} (hv : v ∈ S) : automorphismV g v ∈ S := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨f, rfl⟩
      exact Submodule.subset_span ⟨g.comp f, Subtype.ext rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul r x _ hx => rw [map_smul]; exact S.smul_mem r hx
  have hh0 : h 0 ∈ S := hmem CompactAutomorphism.refl
  have hh1 : h 1 ∈ S := by rw [← cyclicV_h0]; exact hinv cyclicAut hh0
  have hh2 : h 2 ∈ S := by rw [← cyclicV_h1]; exact hinv cyclicAut hh1
  have hD : frameD ∈ S := by
    have : frameD = (1 / 3 : ℝ) • (h 2 - h 1) := Subtype.ext (by apply Albert.ext <;> norm_num [frameD, h, e, unit])
    rw [this]; exact S.smul_mem _ (S.sub_mem hh2 hh1)
  have hX12_unit (a : Octonion) (ha : octNormSq a = 1) : X12 a ∈ S := by
    let r : ℝ := Real.sqrt (1 / 2)
    have hr2 : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    let rot : CompactAutomorphism := realRotation12Automorphism r (-r) (by nlinarith)
    let tr (u : Octonion) (hu : octNormSq u = 1) : CompactAutomorphism :=
      (octMiddleTriple u hu).compactAutomorphism.comp (rot.comp realSwap01Automorphism)
    have htr_e0 (u : Octonion) (hu : octNormSq u = 1) :
        (tr u hu).equiv (e 0) = ⟨0, 1 / 2, 1 / 2, 0, 0, (1 / 2 : ℝ) • u⟩ := by
      have hsw : realSwap01Automorphism.equiv (e 0) = e 1 := by
        change realConjugateAlbert realSwap01 (e 0) = e 1
        rw [realSwap01_coordinates]; apply Albert.ext <;> simp [e, octConj]
      have hrot : rot.equiv (e 1) = ⟨0, 1 / 2, 1 / 2, 0, 0, (1 / 2 : ℝ) • octScalar 1⟩ := by
        change realConjugateAlbert (realRotation12 r (-r)) (e 1) = _
        have hrr : r * r = 1 / 2 := by nlinarith
        have hc : realConjugateAlbert (realRotation12 r (-r)) (e 1) =
            ⟨0, r * r, (-r) * (-r), 0, 0, octScalar (-(r * (-r)))⟩ := by
          ext <;> simp [realConjugateAlbert, fromMatrix, matrixConjugateReal, matrixRowMix, matrixColMix,
            realRotation12, toMatrix, Fin.sum_univ_three, e, octRe, octScalar, octConj, smul_eq_mul]
        rw [hc]; apply Albert.ext <;> simp [hrr, octScalar_smul]
      simp only [tr, CompactAutomorphism.comp_apply, hsw, hrot]
      change (octMiddleTriple u hu).albertEquiv _ = _
      apply Albert.ext <;> simp [OctRelatedTriple.albertEquiv, OctRelatedTriple.middle_B,
        octMul_smul_left, octMul_scalar_left]
    have hna : octNormSq (-a) = 1 := by simpa [octNormSq, Quaternion.normSq_def'] using ha
    have hdiff : automorphismV (tr a ha) (h 0) - automorphismV (tr (-a) hna) (h 0) = (-3 : ℝ) • X12 a := Subtype.ext (by
      change (tr a ha).equiv (h 0 : Albert) - (tr (-a) hna).equiv (h 0 : Albert) = _
      rw [h_coe, map_sub, map_sub, map_smul, map_smul, (tr a ha).map_unit, (tr (-a) hna).map_unit,
        htr_e0 a ha, htr_e0 (-a) hna]
      apply Albert.ext <;> (simp [X12, smul_neg, smul_smul]; try first | (norm_num; done) | module))
    have hm := S.smul_mem (-1 / 3 : ℝ) (hdiff ▸ S.sub_mem (hmem (tr a ha)) (hmem (tr (-a) hna)))
    simpa [smul_smul] using hm
  have hX12 (z : Octonion) : X12 z ∈ S := by
    have hb (t : Fin 8) : octNormSq (octBasis t) = 1 := by
      fin_cases t <;> norm_num [octBasis, octNormSq, Quaternion.normSq_def', octScalar, qi, qj, qk]
    rw [oct_decompose z]; simp only [map_add, map_smul]
    repeat' apply S.add_mem
    all_goals exact S.smul_mem _ (hX12_unit _ (hb _))
  have hX02 (z : Octonion) : X02 z ∈ S := by
    have : X02 z = cyclicV (X12 (octConj z)) := by rw [cyclicV_X12, octConj_conj]
    rw [this]; exact hinv cyclicAut (hX12 _)
  have hX01 (z : Octonion) : X01 z ∈ S := by
    have : X01 z = cyclicV (X02 (octConj z)) := by rw [cyclicV_X02, octConj_conj]
    rw [this]; exact hinv cyclicAut (hX02 _)
  refine top_unique fun x _ => ?_
  rcases hs : (frameCoordinates x).2.2.2 with ⟨u, v⟩
  rw [frame_decompose x, hs, frameSpin_apply]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ hh0) (S.smul_mem _ hD)) (hX12 _)) (S.add_mem (hX01 u) (hX02 v))

theorem q_fiber_reference (B : SymmetricCubic) :
    q B = q referenceCubic ↔ B = referenceCubic ∨ B = scalarCubic (-1) referenceCubic := by
  constructor
  · intro hq
    have hB : A (q referenceCubic) B = 0 := by rw [← hq]; exact A_q_self B
    obtain ⟨b, hb⟩ := fixedFrame_gate_h0 B hB
    have h0ne : h 0 ≠ 0 := fun hz => by
      have := congrArg (fun x : V => (x : Albert).d0) hz; norm_num [h, e, unit] at this
    have hall (g : CompactAutomorphism) : KB B (automorphismV g (h 0)) = b • KA (automorphismV g (h 0)) := by
      obtain ⟨c, hc⟩ := fixedFrame_gate_h0 (pullbackCubic (automorphismV g) B) (A_q_pullback_zero g B hB)
      have hgc : KB B (automorphismV g (h 0)) = c • KA (automorphismV g (h 0)) := LinearMap.ext fun z => by
        obtain ⟨w, rfl⟩ := (automorphismV g).surjective z
        calc KB B (automorphismV g (h 0)) (automorphismV g w)
            = automorphismV g (KB (pullbackCubic (automorphismV g) B) (h 0) w) := (automorphismV_KB_pullback g B _ _).symm
          _ = automorphismV g (c • KA (h 0) w) := congrArg (automorphismV g) (LinearMap.congr_fun hc w)
          _ = c • KA (automorphismV g (h 0)) (automorphismV g w) := by rw [map_smul, automorphismV_KA]
      have hne : KA (h 0) (automorphismV g (h 0)) ≠ 0 := fun hz =>
        h0ne ((automorphismV g).injective (by simpa only [map_zero] using KA_h0_injective (by simpa only [map_zero] using hz)))
      have heq : b • KA (h 0) (automorphismV g (h 0)) = c • KA (h 0) (automorphismV g (h 0)) := by
        calc _ = KB B (h 0) (automorphismV g (h 0)) := (LinearMap.congr_fun hb _).symm
          _ = KB B (automorphismV g (h 0)) (h 0) := KB_comm B _ _
          _ = c • KA (automorphismV g (h 0)) (h 0) := LinearMap.congr_fun hgc _
          _ = _ := congrArg (c • ·) (KA_comm _ _)
      rwa [smul_left_injective ℝ hne heq]
    have hKB : KB B = b • KA := (Submodule.linearMap_eq_iff_of_span_eq_top (KB B) (b • KA) orbit_span_top).mpr
      fun ⟨_, g, hg⟩ => hg ▸ hall g
    have hBsc : B = scalarCubic b referenceCubic := KB_injective (by rw [KB_scalarCubic, KB_referenceCubic, hKB])
    have hqne : q referenceCubic ≠ 0 := fun hz => by
      have hv := congrArg (fun T : V → V → Module.End ℝ V => T (h 0) (h 1) (h 0)) hz
      have h01 : KA (h 0) (h 1) = h 0 + h 1 := Subtype.ext (by
        change traceless (jordan (h 0 : Albert) (h 1 : Albert)) = _
        rw [h0_val, h1_val, jordan_diag, traceless, trace]; apply Albert.ext <;> norm_num [h, e, unit])
      have h00 : KA (h 0) (h 0) = (-1 : ℝ) • h 0 := Subtype.ext (by
        change traceless (jordan (h 0 : Albert) (h 0 : Albert)) = _
        rw [h0_val, jordan_diag, traceless, trace]; apply Albert.ext <;> norm_num [h, e, unit])
      have h10 : KA (h 1) (h 0) = h 0 + h 1 := by rw [KA_comm, h01]
      have hval : q referenceCubic (h 0) (h 1) (h 0) = h 0 + (2 : ℝ) • h 1 := by
        simp only [q, KB_referenceCubic, operatorComm, LinearMap.sub_apply, LinearMap.comp_apply,
          h10, h00, map_add, map_smul, h01]; module
      rw [hval] at hv
      have hd := congrArg (fun x : V => (x : Albert).d1) hv
      norm_num [h, e, unit] at hd
    have hb2 : b ^ 2 = 1 := smul_left_injective ℝ hqne
      (show b ^ 2 • q referenceCubic = (1 : ℝ) • q referenceCubic by rw [one_smul, ← q_scalarCubic, ← hBsc, hq])
    rcases sq_eq_one_iff.mp hb2 with rfl | rfl
    · left; exact hBsc.trans (KB_injective (by rw [KB_scalarCubic, one_smul]))
    · right; exact hBsc
  · rintro (rfl | rfl)
    · rfl
    · rw [q_scalarCubic]; norm_num

end
end AlbertRecognition
