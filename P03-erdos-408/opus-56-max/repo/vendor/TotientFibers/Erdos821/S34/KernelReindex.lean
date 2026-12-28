module

public import Erdos821.S34.KernelTransport

public section

namespace Erdos821.S34Core

theorem sum_quad_reorder {α β γ δ M } [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc
    _ = _ :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm
    _ = _ :=
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm
