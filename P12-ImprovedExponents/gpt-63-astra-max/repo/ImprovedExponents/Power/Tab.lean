module
public import ImprovedExponents.Power.Fixed
public import ThreeSumApsp.Lang.Regions

@[expose] public section
namespace ImprovedExponents.Power
open ThreeSumApsp Light

def ArrayAt (X : Data) (μ : Memory) (u n m : ℕ) :=
  ∀ i < n, ∀ j < m, μ (u+(i*m+j)) = X i j

theorem ArrayAt.keep {X μ u n m ν} (h : ArrayAt X μ u n m)
    (e : ∀ i, u ≤ i → i < u+n*m → ν i = μ i) : ArrayAt X ν u n m := fun i hi j hj => by
  rw [e _ (by omega) (by have := Nat.mul_add_lt_mul hi hj;omega),h _ hi _ hj]

namespace Tab
numbered_from 0 U N M A B C D E F K I J V

def body (p : ℕ) := Stmt.for K (N *' M) (
  .call p [A,B,C,D,E,F,I,J] V ;;
  .store (U +' K) V ;;
  nextPair I J M)
end Tab

structure Args where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

def Args.tab (r : Args) (u n m : ℕ) : List ℤ := [u,n,m,r.a,r.b,r.c,r.d,r.e,r.f]
def Args.cell (r : Args) (i j : ℕ) : List ℤ := [r.a,r.b,r.c,r.d,r.e,r.f,i,j]

def Reads (z : ℤ) (μ : Memory) (v : ℤ) (ν : Memory) := v = z ∧ ν = μ

def tabTime (n m t : ℕ) := n*m*(t+50)+10

theorem tab_meets {P : Program} {lim : Limits} {p q u n m t d : ℕ} {μ : Memory}
    {r : Args} {X : Data} (h : P[p]? = some (Tab.body q)) (hd : d < lim.depth)
    (hw : lim.space ≤ lim.word) (hu : u + n*m ≤ lim.space) (hn : 0 < n) (hm : 0 < m)
    (cell : ∀ ν, SameOutside μ ν u (n*m) → ∀ i < n, ∀ j < m,
       Meets lim P q (d+1) (r.cell i j) ν t (Reads (X i j) ν)) :
    Meets lim P p d (r.tab u n m) μ (tabTime n m t)
      fun _ ν => ArrayAt X ν u n m ∧ SameOutside μ ν u (n*m) := by
  let f := fun i => X (i/m) (i%m)
  have hs := Nat.le_mul_of_pos_left m hn
  refine .of_body h ?_
  refine Ends.for (fun i σ => ∃ v, σ = ⟨frame (r.tab u n m ++
    [(i:ℤ),(i/m : ℕ),(i%m : ℕ),v]),wrote μ u f i⟩) (n*m) (t+40) ?_ ?_ ?_ ?_
    (hT := by simp [tabTime]; ring_nf;omega)
  · refine ⟨0,?_⟩
    simp only [wrote_zero,Nat.zero_div,Nat.zero_mod,Nat.cast_zero,update_frame_setLocal]
    congr 1
    exact (frame_append_zeros (r.tab u n m ++ [(0:ℤ)]) 3).symm
  · rintro i _ hi - ⟨v,rfl⟩
    unfold Args.tab
    have hc := cell _ (sameOutside_wrote (f := f) hi.le) _ (Nat.div_lt_of_lt_mul' hi) _ (Nat.mod_lt i hm)
    light_call hc using Args.cell with _ _ ⟨rfl,rfl⟩
    light_store (u+i) (f i) using f
    refine Ends.nextPair (t := i) (n := m) ?_ hm (by omega) (by omega)
      (by simp) (by simp) (by simp)
    exact ⟨by simp,f i,by simp [update_frame_setLocal,wrote_succ,Args.tab,f]⟩
  · rintro _ - ⟨v,rfl⟩
    refine ⟨fun i hi j hj => ?_,sameOutside_wrote le_rfl⟩
    refine (wrote_done (Nat.mul_add_lt_mul hi hj)).trans ?_
    simp [f,Nat.mul_add_div_of_lt hj,Nat.mod_eq_of_lt hj]
  · rintro _ _ _ _ ⟨_,rfl⟩;light_side [Args.tab]
end ImprovedExponents.Power
