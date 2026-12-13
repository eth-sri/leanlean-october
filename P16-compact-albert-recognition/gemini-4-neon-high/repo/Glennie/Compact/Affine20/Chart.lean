module
public import Glennie.Compact.Affine20.Relabel
public import Glennie.Theorems.Frames
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Glennie.Compact.Affine20
noncomputable section
set_option autoImplicit false

structure InDomain (L : Ledger54) : Prop where
  P_row : ∀ i, L.2.1 i 0 + L.2.1 i 1 + L.2.1 i 2 = 1
  P_col : ∀ j, L.2.1 0 j + L.2.1 1 j + L.2.1 2 j = 1
  Q_row : ∀ j, L.2.2.1 j 0 + L.2.2.1 j 1 + L.2.2.1 j 2 = 1
  Q_col : ∀ k, L.2.2.1 0 k + L.2.2.1 1 k + L.2.2.1 2 k = 1
  R_row : ∀ k, L.2.2.2 k 0 + L.2.2.2 k 1 + L.2.2.2 k 2 = 1
  R_col : ∀ i, L.2.2.2 0 i + L.2.2.2 1 i + L.2.2.2 2 i = 1
  C_k : ∀ i j, L.1 i j 0 + L.1 i j 1 + L.1 i j 2 = L.2.1 i j
  C_i : ∀ j k, L.1 0 j k + L.1 1 j k + L.1 2 j k = L.2.2.1 j k
  C_j : ∀ k i, L.1 i 0 k + L.1 i 1 k + L.1 i 2 k = L.2.2.2 k i

private theorem pair_row (p q : Fin 3 → Albert) (hp : Frame p) (hq : Frame q) (i : Fin 3) :
    inner (p i) (q 0) + inner (p i) (q 1) + inner (p i) (q 2) = 1 := by
  rw [← inner_add_right, ← inner_add_right, hq.sum_unit, inner_unit_right, hp.trace_one]

private theorem pair_col (p q : Fin 3 → Albert) (hp : Frame p) (hq : Frame q) (j : Fin 3) :
    inner (p 0) (q j) + inner (p 1) (q j) + inner (p 2) (q j) = 1 := by
  rw [inner_comm (p 0), inner_comm (p 1), inner_comm (p 2)]; exact pair_row q p hq hp j

private theorem ledger_margin3 (p q r : Fin 3 → Albert) (hr : Frame r) (i j : Fin 3) :
    ledger p q r i j 0 + ledger p q r i j 1 + ledger p q r i j 2 = inner (p i) (q j) := by
  simp only [ledger]
  rw [← trace_add, ← trace_add, ← jordan_add_right, ← jordan_add_right, hr.sum_unit,
    jordan_unit_right]; rfl

theorem ledger54_inDomain (T : Triple) (hT : ∀ a, Frame (T a)) : InDomain (ledger54 T) where
  P_row i := pair_row (T 0) (T 1) (hT 0) (hT 1) i
  P_col j := pair_col (T 0) (T 1) (hT 0) (hT 1) j
  Q_row j := pair_row (T 1) (T 2) (hT 1) (hT 2) j
  Q_col k := pair_col (T 1) (T 2) (hT 1) (hT 2) k
  R_row k := pair_row (T 2) (T 0) (hT 2) (hT 0) k
  R_col i := pair_col (T 2) (T 0) (hT 2) (hT 0) i
  C_k i j := ledger_margin3 (T 0) (T 1) (T 2) (hT 2) i j
  C_i j k := by
    simp only [ledger54_C, ledger54_Q, ledger_cyclic (T 0) (T 1) (T 2)]
    exact ledger_margin3 (T 1) (T 2) (T 0) (hT 0) j k
  C_j k i := by
    simp only [ledger54_C, ledger54_R, ledger_cyclic (T 0) (T 1) (T 2),
      ledger_cyclic (T 1) (T 2) (T 0)]
    exact ledger_margin3 (T 2) (T 0) (T 1) (hT 1) k i

def ext3 (x y : ℝ) : Fin 3 → ℝ := ![x, y, -(x + y)]

def lift4 (a b c d : ℝ) (i j : Fin 3) : ℝ := ext3 (ext3 a b j) (ext3 c d j) i

def lift8 (h000 h001 h010 h011 h100 h101 h110 h111 : ℝ) (i j k : Fin 3) : ℝ :=
  ext3 (ext3 (ext3 h000 h001 k) (ext3 h010 h011 k) j)
    (ext3 (ext3 h100 h101 k) (ext3 h110 h111 k) j) i

private theorem ext3_reconstruct (v : Fin 3 → ℝ) (h : v 0 + v 1 + v 2 = 0) (i : Fin 3) :
    ext3 (v 0) (v 1) i = v i :=
  match i with | 0 => rfl | 1 => rfl | 2 => by change -(v 0 + v 1) = v 2; linarith

private theorem pair_reconstruct (M : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i, M i 0 + M i 1 + M i 2 = 1) (hc : ∀ j, M 0 j + M 1 j + M 2 j = 1) (i j : Fin 3) :
    1 / 3 + lift4 (M 0 0 - 1 / 3) (M 0 1 - 1 / 3) (M 1 0 - 1 / 3) (M 1 1 - 1 / 3) i j = M i j := by
  have h1 := ext3_reconstruct (fun k => M 0 k - 1 / 3) (by linarith [hr 0]) j
  have h2 := ext3_reconstruct (fun k => M 1 k - 1 / 3) (by linarith [hr 1]) j
  have h3 := ext3_reconstruct (fun k => M k j - 1 / 3) (by linarith [hc j]) i
  unfold lift4; rw [h1, h2, h3]; ring

def centred (L : Ledger54) (i j k : Fin 3) : ℝ :=
  L.1 i j k - (L.2.1 i j + L.2.2.1 j k + L.2.2.2 k i) / 3 + 2 / 9

def encode20 (L : Ledger54) : Fin 20 → ℝ :=
  ![L.2.1 0 0 - 1 / 3, L.2.1 0 1 - 1 / 3, L.2.1 1 0 - 1 / 3, L.2.1 1 1 - 1 / 3,
    L.2.2.1 0 0 - 1 / 3, L.2.2.1 0 1 - 1 / 3, L.2.2.1 1 0 - 1 / 3, L.2.2.1 1 1 - 1 / 3,
    L.2.2.2 0 0 - 1 / 3, L.2.2.2 0 1 - 1 / 3, L.2.2.2 1 0 - 1 / 3, L.2.2.2 1 1 - 1 / 3,
    centred L 0 0 0, centred L 0 0 1, centred L 0 1 0, centred L 0 1 1,
    centred L 1 0 0, centred L 1 0 1, centred L 1 1 0, centred L 1 1 1]

def decP (v : Fin 20 → ℝ) (i j : Fin 3) : ℝ := 1 / 3 + lift4 (v 0) (v 1) (v 2) (v 3) i j
def decQ (v : Fin 20 → ℝ) (j k : Fin 3) : ℝ := 1 / 3 + lift4 (v 4) (v 5) (v 6) (v 7) j k
def decR (v : Fin 20 → ℝ) (k i : Fin 3) : ℝ := 1 / 3 + lift4 (v 8) (v 9) (v 10) (v 11) k i

def decC (v : Fin 20 → ℝ) (i j k : Fin 3) : ℝ :=
  lift8 (v 12) (v 13) (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) i j k +
    (decP v i j + decQ v j k + decR v k i) / 3 - 2 / 9

def decode20 (v : Fin 20 → ℝ) : Ledger54 := (decC v, decP v, decQ v, decR v)

theorem decP_encode (L : Ledger54) (h : InDomain L) (i j : Fin 3) :
    decP (encode20 L) i j = L.2.1 i j :=
  pair_reconstruct L.2.1 h.P_row h.P_col i j

theorem decQ_encode (L : Ledger54) (h : InDomain L) (j k : Fin 3) :
    decQ (encode20 L) j k = L.2.2.1 j k :=
  pair_reconstruct L.2.2.1 h.Q_row h.Q_col j k

theorem decR_encode (L : Ledger54) (h : InDomain L) (k i : Fin 3) :
    decR (encode20 L) k i = L.2.2.2 k i :=
  pair_reconstruct L.2.2.2 h.R_row h.R_col k i

theorem decC_encode (L : Ledger54) (h : InDomain L) (i j k : Fin 3) :
    decC (encode20 L) i j k = L.1 i j k := by
  have hx (j k : Fin 3) : centred L 0 j k + centred L 1 j k + centred L 2 j k = 0 := by
    simp only [centred]; linarith [h.C_i j k, h.P_col j, h.R_row k]
  have hy (i k : Fin 3) : centred L i 0 k + centred L i 1 k + centred L i 2 k = 0 := by
    simp only [centred]; linarith [h.C_j k i, h.P_row i, h.Q_col k]
  have hz (i j : Fin 3) : centred L i j 0 + centred L i j 1 + centred L i j 2 = 0 := by
    simp only [centred]; linarith [h.C_k i j, h.Q_row j, h.R_col i]
  have key : lift8 (centred L 0 0 0) (centred L 0 0 1) (centred L 0 1 0) (centred L 0 1 1)
      (centred L 1 0 0) (centred L 1 0 1) (centred L 1 1 0) (centred L 1 1 1) i j k =
      centred L i j k := by
    unfold lift8
    rw [ext3_reconstruct (centred L 0 0) (hz 0 0) k, ext3_reconstruct (centred L 0 1) (hz 0 1) k,
      ext3_reconstruct (centred L 1 0) (hz 1 0) k, ext3_reconstruct (centred L 1 1) (hz 1 1) k,
      ext3_reconstruct (fun l => centred L 0 l k) (hy 0 k) j,
      ext3_reconstruct (fun l => centred L 1 l k) (hy 1 k) j]
    exact ext3_reconstruct (fun l => centred L l j k) (hx j k) i
  unfold decC
  change lift8 (centred L 0 0 0) (centred L 0 0 1) (centred L 0 1 0) (centred L 0 1 1)
      (centred L 1 0 0) (centred L 1 0 1) (centred L 1 1 0) (centred L 1 1 1) i j k +
      (decP (encode20 L) i j + decQ (encode20 L) j k + decR (encode20 L) k i) / 3 - 2 / 9 = _
  rw [key, decP_encode L h, decQ_encode L h, decR_encode L h]; simp only [centred]; ring

theorem decode_encode (L : Ledger54) (h : InDomain L) : decode20 (encode20 L) = L :=
  Prod.ext (funext fun i => funext fun j => funext fun k => decC_encode L h i j k)
    (Prod.ext (funext fun i => funext fun j => decP_encode L h i j)
      (Prod.ext (funext fun j => funext fun k => decQ_encode L h j k)
        (funext fun k => funext fun i => decR_encode L h k i)))

theorem decode_encode_frames (T : Triple) (hT : ∀ a, Frame (T a)) :
    decode20 (encode20 (ledger54 T)) = ledger54 T :=
  decode_encode _ (ledger54_inDomain T hT)

end
end Glennie.Compact.Affine20
