module
public import ImprovedExponents.Batch.Estimate

@[expose] public section
noncomputable section
set_option exponentiation.threshold 5000
namespace ImprovedExponents.Batch
open ThreeSumApsp Light Design

theorem time_bound : ∃ C : ℕ, ∀ n U, 0 < n →
    time n U * saving^stage n ≤ C*logs n U*n^3 := by
  refine ⟨5*((dense 0).coeff+(sparse 0).coeff)+5000,fun n U hn => ?_⟩
  let d := dense (stage n)
  let s := sparse (stage n)
  have hd : d.Fits n := ⟨rfl,hn⟩
  have hs : s.Fits n := ⟨rfl,hn⟩
  have ⟨hbits,hlogs⟩ := logs_le n U
  have de : d.R = d.S := rfl
  have se : s.R = 1 := rfl
  have sw : s.W*s.G = s.S := sparse_size _
  have ge : s.G = saving^stage n := rfl
  have ge' : d.G = s.G := rfl
  have he : s.W * s.extra n U false * (s.G*s.R) ≤ 3*logs n U*n^3 := by
    simp [extra,se]
    rw [mul_right_comm, sw]
    linarith only [Nat.div_mul_le_self (2*n^3*bits n U) s.S,
      Nat.mul_le_mul_right (n*n) hs.dims.2.1, Nat.mul_le_mul_right (n^3) hlogs,
      Nat.mul_le_mul_right (n^3) hbits]
  have dd := phase_le (U := U) hd true (by simp [extra])
  have ss := phase_le hs false he
  rw [de,ge'] at dd
  rw [se,mul_one] at ss
  have rest : (d.S*64+30+2100*(n+1)+100*(n*n+1))*s.G ≤ 5000*logs n U*n^3 := by
    have hg := hs.dims.2.2.2
    rw [se,mul_one] at hg
    refine le_trans (Nat.mul_le_mul_left _ hg) ?_
    linarith only [Nat.mul_le_mul_right n hd.dims.2.1,
      Nat.mul_le_mul_right n (Nat.le_self_pow (by decide : 2 ≠ 0) n),
      Nat.le_self_pow (by decide : 3 ≠ 0) n,Nat.mul_le_mul_right (n^3) (hbits.trans hlogs),
      Nat.zero_le (n^3)]
  rw [← ge]
  unfold time pairTime selectTime
  change _ ≤ (5*(d.coeff+s.coeff)+5000)*logs n U*n^3
  linarith only [dd,ss,rest]
end ImprovedExponents.Batch
