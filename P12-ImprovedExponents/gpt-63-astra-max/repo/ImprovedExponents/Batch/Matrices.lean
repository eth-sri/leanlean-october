module
public import ImprovedExponents.Batch.Marks

@[expose] public section
noncomputable section
namespace ImprovedExponents.Batch.Grid
open ThreeSumApsp Light

-- During the generation of X and Y, only their two buffers and the scratch
-- space for emod change. Y is written transposed, at the same time as X.
structure Made (a : Grid) (fr j r : ℕ) (μ : Memory) (i k : ℕ) (ν : Memory) : Prop where
  keep : ∀ u, u < a.work fr → (u < a.x0 fr ∨ a.base fr ≤ u) → ν u = μ u
  done : ∀ v t, v < a.x.n → t < a.z.dim → (v < i ∨ v = i ∧ t < k) →
    ν (a.dx fr v t) = a.left j r v t ∧ ν (a.dy fr v t) = a.right j v t

variable {a : Grid} {μ ν : Memory} {lim : Limits} {d fr j r i k : ℕ} {P : Program}

theorem Made.step (C : a.Safe fr lim) (hi : i < a.x.n) (hk : k < a.z.dim)
    (h : Made a fr j r μ i k ν) {ν' : Memory} (hs : Kept ν ν' (a.work fr)) :
    Made a fr j r μ i (k+1) (Function.update (Function.update ν' (a.dx fr i k)
      (a.left j r i k)) (a.dy fr i k) (a.right j i k)) := by
  obtain ⟨a₁,a₂,b₁,b₂⟩ := C.order hi hk
  have : a.base fr ≤ a.work fr := Nat.le_add_right ..
  constructor
  · intro u hu hv
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hs _ hu, h.keep u hu hv]
  · intro v t hv ht he
    by_cases same : v = i ∧ t = k
    · obtain ⟨rfl, rfl⟩ := same
      simp [show a.dx fr v t ≠ a.dy fr v t by omega]
    obtain ⟨a₃,a₄,b₃,b₄⟩ := C.order hv ht
    have hx : a.dx fr v t ≠ a.dx fr i k := by
      intro hu
      apply same
      apply Nat.mul_add_inj_of_lt ht hk
      unfold dx at hu
      omega
    have hy : a.dy fr v t ≠ a.dy fr i k := by
      unfold dy;unfold dx at hx;omega
    simp [Function.update_of_ne hx, Function.update_of_ne hy,
      Function.update_of_ne (show a.dx fr v t ≠ a.dy fr i k by omega),
      Function.update_of_ne (show a.dy fr v t ≠ a.dx fr i k by omega),
      hs (a.dx fr v t) (by omega), hs (a.dy fr v t) (by omega)]
    exact h.done _ _ hv ht (by omega)

theorem Made.keepPre (h : Made a fr j r μ i k ν) (hp : a.x.Pre μ fr) : a.x.Pre ν fr :=
  hp.keep fun _ hu => h.keep _ (by unfold work slot base y0 x0; omega) (.inl (by unfold x0; omega))

namespace Row
numbered_from 0 N Dim S Ac Bc C0 R Pm Free X0 Y0 I K Q Resid Temp
end Row
open Row

def rowBody := Stmt.for K Dim (
  .call Sub.cell [N, Ac, Bc, I, C0 +' Q, R, Resid, Pm, Free, X0 +' I *' Dim +' K,
    Y0 +' I *' Dim +' K] Temp ;;
  nextPair Q Resid S)

def matsBody := Stmt.for I N (.call Sub.row
  [N, Dim, S, Ac, Bc, C0, R, Pm, Free, X0, Y0, I] K)

def addresses (a : Grid) (fr j r : ℕ) : List ℤ :=
  [a.x.n, a.z.dim, a.z.S, a.x.ac, a.x.bc, a.start j, r, a.p, a.work fr, a.x0 fr, a.y0 fr]

def rowTime (a : Grid) := a.z.dim * (2*duration a.x+200) + 10
def matsTime (a : Grid) := a.x.n * (a.rowTime+30) + 10

variable (w : Writers P) (C : a.Safe fr lim) (hp : a.x.Pre μ fr) (hr : r < a.z.S)
  (hj : j < a.z.H a.x.n)
include w C hp hr hj

theorem row_meets (hR : P[Sub.row]? = some rowBody) (hd : d+3 ≤ lim.depth) (hi : i < a.x.n)
    (h : Made a fr j r μ i 0 ν) :
    Meets lim P Sub.row d (a.addresses fr j r ++ [(i:ℤ)]) ν a.rowTime fun _ ν' =>
      Made a fr j r μ (i+1) 0 ν' := by
  have hs : a.start j ≤ a.x.n := (Nat.le_div_iff_mul_le a.z.w_pos).mp (Nat.le_of_lt_succ hj)
  have hw := C.space_le
  have hfull := C.full
  light_facts C
  refine .of_body hR ?_
  refine Ends.for (fun t σ => ∃ v ν', σ = ⟨frame (a.addresses fr j r ++
      [(i:ℤ),t,(t/a.z.S:ℕ),(t%a.z.S:ℕ),v]),ν'⟩ ∧ Made a fr j r μ i t ν')
    (a.z.dim) (2*duration a.x+180) ?init ?round ?done ?bound (hT := by simp [rowTime]; ring_nf; omega)
  case init =>
    refine ⟨0,ν,?_,h⟩
    simp only [update_frame_setLocal, Nat.zero_div]
    congr 1
    exact (frame_append_zeros (a.addresses fr j r ++ [(i:ℤ),0]) 3).symm
  case bound => rintro _ _ _ _ ⟨_,_,rfl,_⟩; simp [addresses]
  case round =>
    rintro k _ hk - ⟨v,ν',rfl,hk'⟩
    have hq := Nat.div_le_self k a.z.S
    have hpos : (a.start j:ℤ) + ↑(k/a.z.S) ≤ lim.word := by omega
    have h0 : (0:ℤ) ≤ k / a.z.S := Int.ediv_nonneg (by omega) (by omega)
    obtain ⟨_,hx,_,hy⟩ := C.order hi hk
    have hb : a.base fr ≤ a.work fr := Nat.le_add_right ..
    unfold dx at hx
    unfold dy at hy
    unfold addresses
    light_call (cell_spec w C (by omega) (hk'.keepPre hp) j hi hk hr) using pos, dx, dy
      with val ν₂ ⟨ν₁,hsame,rfl⟩
    refine Ends.nextPair (t := k) (n := a.z.S) ?_ a.z.s_pos (by omega) (by omega)
      (by simp) (by simp) (by simp)
    exact ⟨by simp, val, _, by simp [update_frame_setLocal], hk'.step C hi hk hsame⟩
  case done =>
    rintro _ _ ⟨_,_,rfl,h'⟩
    exact ⟨h'.keep, fun u v hu hv _ => h'.done u v hu hv (by omega)⟩

theorem mats_meets (hR : P[Sub.row]? = some rowBody) (hM : P[Sub.mats]? = some matsBody)
    (hd : d+4 ≤ lim.depth) :
    Meets lim P Sub.mats d (a.addresses fr j r) μ a.matsTime fun _ ν' =>
      Made a fr j r μ a.x.n 0 ν' := by
  have hw := C.space_le
  have hfull := C.full
  unfold budget at hfull
  refine .of_body hM ?_
  refine Ends.forShape (fun i (v:ℤ) ν => ⟨frame (a.addresses fr j r ++ [(i:ℤ),v]),ν⟩)
    (fun i ν => Made a fr j r μ i 0 ν) a.x.n (a.rowTime+20) 0
    ⟨fun _ _ _ => rfl, by intros; omega⟩ ?round (fun _ _ h => h)
    (first := by
      rw [update_frame_setLocal]; congr 1
      exact (frame_append_zeros (a.addresses fr j r ++ [(0:ℤ)]) 1).symm) (bound := by intros; simp [addresses])
    (counter := by intros; simp [addresses])
    (next := by intros; simp [addresses,update_frame_setLocal])
    (hT := by simp [matsTime]; ring_nf; omega)
  case round =>
    intro i s ν hi h
    light_call (row_meets w C hp hr hj hR (by omega) hi h) using addresses with r' μ' hr'
    exact ⟨r', μ', rfl, hr'⟩
end ImprovedExponents.Batch.Grid
