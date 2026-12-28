import GS.Fin
import GS.Pt
open Matrix
namespace GS
section
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) 𝕜
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem shared_geom {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n) (τ₁ τ₂ : ℕ → ℕ) (P : M) {ip : M → M → ℝ} (h : ∀ A B, ip A B = frob A B) :
    let S b (A : M) := ∀ i j : Fin n, i.1 / b ≠ j.1 / b → A i j = 0
    let T b τ (A : M) := ∀ i j i' j' : Fin n, i.1 / b = j.1 / b → i'.1 / b = j'.1 / b → τ (i.1 / b) = τ (i'.1 / b) → i.1 % b = i'.1 % b → j.1 % b = j'.1 % b → A i j = A i' j'
    GSPalomar.EmbeddedGeometry ip {X | ∃ L R, (S b₂ L ∧ (star L * L = 1 ∧ L * star L = 1) ∧ T b₂ τ₂ L) ∧ (S b₁ R ∧ (star R * R = 1 ∧ R * star R = 1) ∧ T b₁ τ₁ R) ∧ X = L * P * R}
      fun X Z => ∃ C Ω, (S b₂ C ∧ star C = -C ∧ T b₂ τ₂ C) ∧ (S b₁ Ω ∧ star Ω = -Ω ∧ T b₁ τ₁ Ω) ∧ Z = C * X + X * Ω := by
  intro S T
  convert orbit_geom ((Pat 𝕜 n b₂ τ₂).comap (StarAlgHom.fst ℝ M M) ⊓ (Pat 𝕜 n b₁ τ₁).comap (StarAlgHom.snd ℝ M M)) P using 1
  · ext; exact h ..
  · ext X
    constructor
    · rintro ⟨L, R, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, rfl⟩
      exact ⟨(L, star R), ⟨(mem_Pat hb₂ hd₂).2 ⟨a1, a3⟩, star_mem ((mem_Pat hb₁ hd₁).2 ⟨b1, b3⟩)⟩, Unitary.mem_iff.2 ⟨Prod.ext a2.1 (by simpa using b2.2), Prod.ext a2.2 (by simpa using b2.1)⟩, by simp⟩
    · rintro ⟨u, ⟨h1, h2⟩, h3, rfl⟩
      have a := (mem_Pat hb₂ hd₂).1 h1
      have b := (mem_Pat hb₁ hd₁).1 (star_mem h2)
      have ⟨h4, h5⟩ := Unitary.mem_iff.1 h3
      exact ⟨u.1, star u.2, ⟨a.1, ⟨congrArg Prod.fst h4, congrArg Prod.fst h5⟩, a.2⟩, ⟨b.1, ⟨by simpa using congrArg Prod.snd h5, by simpa using congrArg Prod.snd h4⟩, b.2⟩, rfl⟩
  · ext X Z
    constructor
    · rintro ⟨C, Ω, ⟨c1, c2, c3⟩, ⟨o1, o2, o3⟩, rfl⟩
      exact ⟨(C, -Ω), ⟨(mem_Pat hb₂ hd₂).2 ⟨c1, c3⟩, neg_mem ((mem_Pat hb₁ hd₁).2 ⟨o1, o3⟩)⟩, Prod.ext c2 (by simp [o2]), by change C * X + -(X * -Ω) = _; simp⟩
    · rintro ⟨x, ⟨h1, h2⟩, h3, rfl⟩
      have a := (mem_Pat hb₂ hd₂).1 h1
      have b := (mem_Pat hb₁ hd₁).1 (neg_mem h2)
      exact ⟨x.1, -x.2, ⟨a.1, congrArg Prod.fst h3, a.2⟩, ⟨b.1, by simpa using congrArg (fun y => -y.2) h3, b.2⟩, by change x.1 * X + -(X * x.2) = _; simp⟩
end

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem gr {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (P : Mat n) :
    GSPalomar.EmbeddedGeometry (fun A B : Mat n => ∑ i, ∑ j, A i j * B i j)
      {X | GS.GlobalGeometry.InSharedA2Orth b₁ b₂ τ₁ τ₂ P X}
      (GSPalomar.RealDirections b₁ b₂ τ₁ τ₂) :=
  shared_geom hb₁ hb₂ hd₁ hd₂ τ₁ τ₂ P fun A B => by
    change _ = RCLike.re (Aᴴ * B).trace
    rw [Finset.sum_comm]
    simp [trace, mul_apply]

theorem gc {n : ℕ} (b₁ b₂ : ℕ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : b₁ ∣ n) (hd₂ : b₂ ∣ n)
    (τ₁ τ₂ : ℕ → ℕ) (P : CMat n) :
    GSPalomar.EmbeddedGeometry (fun A B : CMat n =>
      ∑ i, ∑ j, ((A i j).re * (B i j).re + (A i j).im * (B i j).im))
      {X | GS.UnitarySharing.InSharedA2Unitary b₁ b₂ τ₁ τ₂ P X}
      (GSPalomar.ComplexDirections b₁ b₂ τ₁ τ₂) :=
  shared_geom hb₁ hb₂ hd₁ hd₂ τ₁ τ₂ P fun A B => by
    change _ = RCLike.re (Aᴴ * B).trace
    rw [Finset.sum_comm]
    simp [trace, mul_apply]
end GS
