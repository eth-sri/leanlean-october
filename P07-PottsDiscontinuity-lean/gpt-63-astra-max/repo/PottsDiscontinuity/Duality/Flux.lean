module

public import PottsDiscontinuity.Duality.FiniteClusterBoundary

@[expose] public section
noncomputable section
namespace PottsDiscontinuity.FK.Medial
open Set Finset
open scoped Classical

/-- Outflow of a field on oriented unit bonds. -/
def outflow (d : LatticeBond → ℤ) (x : LatticeVertex) : ℤ :=
  d ⟨x,.horizontal⟩ - d ⟨(x.1-1,x.2),.horizontal⟩ +
  (d ⟨x,.vertical⟩ - d ⟨(x.1,x.2-1),.vertical⟩)

/-- Rotate the dual gradient by a quarter turn. -/
def rotatedGrad (f : LatticeVertex → ℤ) (b : LatticeBond) : ℤ :=
  if b.axis = .horizontal then f (b.faceBase true) - f (b.faceBase false)
  else f (b.faceBase false) - f (b.faceBase true)

lemma rotatedGrad_zero {f : LatticeVertex → ℤ} {b : LatticeBond} :
    rotatedGrad f b = 0 ↔ f (b.faceBase false) = f (b.faceBase true) := by
  unfold rotatedGrad;split <;> omega

private lemma sum_shift (s : Finset LatticeVertex) (v : LatticeVertex) (f : LatticeVertex → ℤ)
    (h : ∀ a, f a ≠ 0 → (a ∈ s ↔ a + v ∈ s)) :
    ∑ a ∈ s, f a = ∑ a ∈ s, f (a-v) := by
  refine Finset.sum_bij_ne_zero (fun a _ _ => a + v) (fun a ha hn => (h a hn).mp ha)
    (by simp) ?_ (by simp)
  intro a ha hn
  exact ⟨a-v,(h (a-v) hn).mpr (by simp [ha]),hn,sub_add_cancel _ _⟩

/-- A rotated gradient has zero total flux through any finite cut. -/
theorem flux (s : Finset LatticeVertex) (f : LatticeVertex → ℤ) (d : LatticeBond → ℤ)
    (h : ∀ b : LatticeBond, ¬ (b.source ∈ s ↔ b.target ∈ s) → rotatedGrad f b = d b) :
    ∑ x ∈ s, outflow d x = 0 := by
  let g b := d b - rotatedGrad f b
  have he (x) : outflow d x = outflow g x := by
    simp [outflow,g,rotatedGrad,LatticeBond.faceBase];ring
  have hs (b) (hn : g b ≠ 0) : b.source ∈ s ↔ b.target ∈ s :=
    by_contra fun h' => hn (sub_eq_zero.mpr (h b h').symm)
  simp_rw [he,outflow,sum_add_distrib,sum_sub_distrib]
  have h1 := sum_shift s (1,0) (fun a => g ⟨a,.horizontal⟩) fun a ha => by
    rcases a with ⟨a,b⟩;simpa [LatticeBond.source,LatticeBond.target,Prod.mk_add_mk] using hs ⟨(a,b),.horizontal⟩ ha
  have h2 := sum_shift s (0,1) (fun a => g ⟨a,.vertical⟩) fun a ha => by
    rcases a with ⟨a,b⟩;simpa [LatticeBond.source,LatticeBond.target,Prod.mk_add_mk] using hs ⟨(a,b),.vertical⟩ ha
  have a1 (x : LatticeVertex) : x-(1,0) = (x.1-1,x.2) := by ext <;> simp
  have a2 (x : LatticeVertex) : x-(0,1) = (x.1,x.2-1) := by ext <;> simp
  simp [a1,a2] at h1 h2
  rw [h1,h2,sub_self,sub_self,add_zero]

lemma cut_avoids_one (s : Finset LatticeVertex) (f : LatticeVertex → ℤ) {e : LatticeBond}
    (he : ¬ (e.source ∈ s ↔ e.target ∈ s))
    (h : ∀ b : LatticeBond, ¬ (b.source ∈ s ↔ b.target ∈ s) → b ≠ e → f (b.faceBase false) = f (b.faceBase true)) :
    f (e.faceBase false) = f (e.faceBase true) := by
  let d b := if b = e then rotatedGrad f e else 0
  have h0 := flux s f d (fun b hb => by
    by_cases h' : b = e
    · simp [d,h']
    rw [rotatedGrad_zero.mpr (h _ hb h')];simp [d,h'])
  have hd (x) : outflow d x = (if x = e.source then rotatedGrad f e else 0) -
      (if x = e.target then rotatedGrad f e else 0) := by
    obtain ⟨x,y⟩ := x
    obtain ⟨⟨a,b⟩,u⟩ := e
    cases u <;> simp [outflow,d,LatticeBond.source,LatticeBond.target] <;> split_ifs <;> omega
  simp_rw [hd] at h0
  rw [sum_sub_distrib,sum_ite_eq',sum_ite_eq'] at h0
  exact rotatedGrad_zero.mp (by split_ifs at h0 <;> grind)

/-- A horizontal ray with a unit source at the origin. -/
def ray (b : LatticeBond) : ℤ := if b.axis = .horizontal ∧ 0 ≤ b.base.1 ∧ b.base.2 = 0 then 1 else 0

lemma outflow_ray (x) : outflow ray x = if x = (0,0) then 1 else 0 := by
  obtain ⟨x,y⟩ := x
  simp [outflow,ray];split_ifs <;> omega

/-- Some component of every dual boundary separating a horizontal segment
from infinity touches the line on both sides. No circuit extraction is needed. -/
theorem opposite (s : Finset LatticeVertex) {G : SimpleGraph LatticeVertex}
    (h : ∀ b : LatticeBond, ¬ (b.source ∈ s ↔ b.target ∈ s) → G.Reachable (b.faceBase false) (b.faceBase true))
    (n : ℕ) (hn : ∀ a : ℤ, -n ≤ a → a ≤ n → (a,0) ∈ s) :
    ∃ a b : ℤ, n ≤ a ∧ b ≤ -n ∧ G.Reachable (a,0) (b,0) := by
  by_contra! hf
  let p (x : LatticeVertex) := ∃ a : ℤ, n ≤ a ∧ G.Reachable (a,0) x
  let f (x : LatticeVertex) : ℤ := if 0 ≤ x.2 ∧ p x then 1 else 0
  suffices ∑ x ∈ s, outflow ray x = 0 by
    simp [outflow_ray,hn 0 (by simp) (by simp)] at this
  apply flux s f
  intro b hb
  have he : p (b.faceBase false) ↔ p (b.faceBase true) := by
    exact ⟨fun ⟨a,ha,e⟩ => ⟨a,ha,e.trans (h _ hb)⟩,fun ⟨a,ha,e⟩ => ⟨a,ha,e.trans (h _ hb).symm⟩⟩
  simp only [rotatedGrad,ray,f,he]
  obtain ⟨⟨x,y⟩,a⟩ := b
  cases a
  · simp only [LatticeBond.faceBase,ite_true,true_and]
    by_cases hy : y = 0
    · subst y
      have hi : x < -n ∨ (n:ℤ) ≤ x := by
        by_contra! he; exact hb (iff_of_true (hn x he.1 (by omega)) (hn (x+1) (by omega) (by omega)))
      have hp : p (x,0) ↔ 0 ≤ x := by
        constructor
        · rintro ⟨a,ha,e⟩;by_contra! hx;exact hf a x ha (by omega) e
        exact fun hx => ⟨x,by omega,SimpleGraph.Reachable.refl _⟩
      simp [hp]
    split_ifs <;> grind
  · simp [LatticeBond.faceBase];grind

end PottsDiscontinuity.FK.Medial
