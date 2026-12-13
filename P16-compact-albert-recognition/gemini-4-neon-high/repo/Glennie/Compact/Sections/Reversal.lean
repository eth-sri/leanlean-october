module
public import Glennie.Compact.ChartTransfer
public import Glennie.Compactness
public import Glennie.BasicLaws
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Abel

@[expose] public section
namespace Glennie.Compact.Sections
open Glennie.Compact.Affine20 Glennie.Compact.ChartTransfer
noncomputable section
set_option autoImplicit false

def revTriple (T : Triple) : Triple :=
  ![fun i => T 0 (Equiv.swap (0 : Fin 3) 2 i), T 1, T 2]

def revLedger (L : Ledger54) : Ledger54 :=
  (fun i j k => L.1 (Equiv.swap (0 : Fin 3) 2 i) j k,
    fun i j => L.2.1 (Equiv.swap (0 : Fin 3) 2 i) j,
    L.2.2.1,
    fun k i => L.2.2.2 k (Equiv.swap (0 : Fin 3) 2 i))

theorem ledger54_revTriple (T : Triple) :
    ledger54 (revTriple T) = revLedger (ledger54 T) := rfl

theorem revLedger_revLedger (L : Ledger54) : revLedger (revLedger L) = L :=
  Prod.ext (funext fun i => funext fun j => funext fun k => by simp [revLedger])
    (Prod.ext (funext fun i => funext fun j => by simp [revLedger])
      (Prod.ext rfl (funext fun k => funext fun i => by simp [revLedger])))

theorem revLedger_inDomain {L : Ledger54} (hL : InDomain L) : InDomain (revLedger L) where
  P_row i := hL.P_row _
  P_col j := by dsimp [revLedger]; simp [Equiv.swap_apply_def]; linarith [hL.P_col j]
  Q_row j := hL.Q_row j
  Q_col k := hL.Q_col k
  R_row k := by dsimp [revLedger]; simp [Equiv.swap_apply_def]; linarith [hL.R_row k]
  R_col i := hL.R_col _
  C_k i j := hL.C_k _ j
  C_i j k := by dsimp [revLedger]; simp [Equiv.swap_apply_def]; linarith [hL.C_i j k]
  C_j k i := hL.C_j k _

def tau (b : Fin 20 → ℝ) : Fin 20 → ℝ := encode20 (revLedger (decode20 b))

theorem tau_encode20 (L : Ledger54) (hL : InDomain L) :
    tau (encode20 L) = encode20 (revLedger L) := by
  rw [tau, decode_encode L hL]

theorem tau_tau (b : Fin 20 → ℝ) : tau (tau b) = b := by
  change tau (encode20 (revLedger (decode20 b))) = b
  rw [tau_encode20 _ (revLedger_inDomain (decode20_inDomain b)),
    revLedger_revLedger, encode20_decode20]

theorem continuous_tau : Continuous tau :=
  continuous_pi fun n => by
    fin_cases n <;> dsimp [tau, encode20, centred, revLedger, decode20, decC, decP, decQ, decR,
      lift8, lift4, ext3, Equiv.swap_apply_def] <;> fun_prop

theorem frame_swap {p : Fin 3 → Albert} (hp : Frame p) :
    Frame (fun i => p (Equiv.swap (0 : Fin 3) 2 i)) where
  trace_one i := hp.trace_one _
  idempotent i := hp.idempotent _
  orthogonal i j hij := hp.orthogonal _ _ ((Equiv.swap (0 : Fin 3) 2).injective.ne hij)
  sum_unit := by
    have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have h1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    have h2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    rw [h0, h1, h2, ← hp.sum_unit]; abel

theorem frame_revTriple (T : Triple) (hT : ∀ a : Fin 3, Frame (T a)) (a : Fin 3) :
    Frame (revTriple T a) :=
  match a with | 0 => frame_swap (hT 0) | 1 => hT 1 | 2 => hT 2

def phiOf (T : Triple) : ℝ := phi (encoder (T 0)) (encoder (T 1)) (encoder (T 2))

theorem phiOf_apply (T : Triple) :
    phiOf T = phi (encoder (T 0)) (encoder (T 1)) (encoder (T 2)) := rfl

theorem phiOf_revTriple (T : Triple) : phiOf (revTriple T) = -phiOf T := by
  have h0 : encoder (revTriple T 0) = (-1 : ℝ) • encoder (T 0) := by
    change T 0 (Equiv.swap (0 : Fin 3) 2 2) - T 0 (Equiv.swap (0 : Fin 3) 2 0) = _
    have a0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
    have a2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
    rw [a0, a2, neg_one_smul]; change T 0 0 - T 0 2 = -(T 0 2 - T 0 0); abel
  change phi (encoder (revTriple T 0)) (encoder (T 1)) (encoder (T 2)) = _
  rw [h0, phi_smul_first]; change (-1 : ℝ) ^ 3 * phiOf T = _; ring

theorem continuous_U : Continuous fun p : Albert × Albert => U p.1 p.2 := by
  have h1 : Continuous fun p : Albert × Albert => jordan p.1 (jordan p.1 p.2) := by
    simpa only [Function.comp_def] using continuous_jordan.comp (continuous_fst.prodMk continuous_jordan)
  have h11 : Continuous fun p : Albert × Albert => jordan p.1 p.1 := by
    simpa only [Function.comp_def] using continuous_jordan.comp (continuous_fst.prodMk continuous_fst)
  have h2 : Continuous fun p : Albert × Albert => jordan (jordan p.1 p.1) p.2 := by
    simpa only [Function.comp_def] using continuous_jordan.comp (h11.prodMk continuous_snd)
  have : (fun p : Albert × Albert => U p.1 p.2) =
      fun p => jordan p.1 (jordan p.1 p.2) + jordan p.1 (jordan p.1 p.2) -
        jordan (jordan p.1 p.1) p.2 := funext fun p => by simp only [U, two_smul]
  rw [this]; exact (h1.add h1).sub h2

theorem continuous_phiOf : Continuous phiOf := by
  have ce (a : Fin 3) : Continuous fun T : Triple => encoder (T a) := by
    change Continuous fun T : Triple => T a 2 - T a 0
    exact (continuous_apply_apply a (2 : Fin 3)).sub (continuous_apply_apply a (0 : Fin 3))
  have cu {f g : Triple → Albert} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun T => U (f T) (g T) := by
    simpa only [Function.comp_def] using continuous_U.comp (hf.prodMk hg)
  have cj {f g : Triple → Albert} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun T => jordan (f T) (g T) := by
    simpa only [Function.comp_def] using continuous_jordan.comp (hf.prodMk hg)
  have hA := cu (ce 0) (cu (ce 1) (ce 2))
  have hB := cu (ce 1) (cu (ce 0) (ce 2))
  have hC := cu (ce 2) (cj (ce 0) (ce 1))
  change Continuous fun T : Triple =>
    inner (U (encoder (T 0)) (U (encoder (T 1)) (encoder (T 2))) -
      U (encoder (T 1)) (U (encoder (T 0)) (encoder (T 2))))
      (U (encoder (T 2)) (jordan (encoder (T 0)) (encoder (T 1))))
  simpa only [Function.comp_def, Pi.sub_apply] using continuous_native_inner.comp ((hA.sub hB).prodMk hC)

theorem continuous_revTriple : Continuous fun T : Triple => revTriple T :=
  continuous_pi fun a => continuous_pi fun i =>
    match a with
    | 0 => (continuous_apply (Equiv.swap (0 : Fin 3) 2 i)).comp (continuous_apply (0 : Fin 3))
    | 1 => (continuous_apply i).comp (continuous_apply (1 : Fin 3))
    | 2 => (continuous_apply i).comp (continuous_apply (2 : Fin 3))

end
end Glennie.Compact.Sections
