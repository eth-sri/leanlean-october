module

public import Erdos821.Blueprint.Memory

@[expose] public noncomputable section

attribute [local instance] Classical.propDecidable

namespace Erdos821.Blueprint.Graph

variable {P : PrimeGroups}

def permuteActive {M } (π : P.Permutations M) (s : P.MemoryState M) : P.MemoryState M :=
  (s.1, P.act π s.2.1, s.2.2)
