module

public import ThreeSumApsp.Programs.Sec4.ChoosingParameters.Program
public import ThreeSumApsp.Programs.Sec4.Corollary26.Regime

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

def thinMX (x : ThinInst) : Matrix (Fin x.N) (Fin x.D) ℤ := fun i j => x.X.getD (i * x.D + j) 0
def thinMY (x : ThinInst) : Matrix (Fin x.D) (Fin x.N) ℤ := fun i j => x.Y.getD (i * x.N + j) 0

theorem matAt_thinMX {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) : MatAt μ x.x (thinMX x) := fun i j => by
  rw [Nat.add_assoc, h.segX.getD (by rw [h.lenX]; exact Nat.mul_add_lt_mul i.isLt j.isLt) 0]; rfl

theorem matAt_thinMY {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) : MatAt μ x.y (thinMY x) := fun i j => by
  rw [Nat.add_assoc, h.segY.getD (by rw [h.lenY]; exact Nat.mul_add_lt_mul i.isLt j.isLt) 0]; rfl

theorem entryN_thin (x : ThinInst) {I J : ℕ} (hI : I < x.N) (hJ : J < x.N) :
    entryN (thinMX x) (thinMY x) I J = thinEntry x.N x.D x.X x.Y I J := by
  rw [entryN, dif_pos ⟨hI, hJ⟩, Matrix.mul_apply, thinEntry, List.sum_map_range, Finset.sum_range]; rfl

theorem map_entryN_thin {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) :
    (x.WI.zip x.WJ).map (fun q => entryN (thinMX x) (thinMY x) q.1 q.2) = thinOut x.N x.D x.X x.Y x.WI x.WJ :=
  List.map_congr_left fun _ hq => entryN_thin x (h.ltWI _ (List.of_mem_zip hq).1) (h.ltWJ _ (List.of_mem_zip hq).2)

end Light.Sec4
