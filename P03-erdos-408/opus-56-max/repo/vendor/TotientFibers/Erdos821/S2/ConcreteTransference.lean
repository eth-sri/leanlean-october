module

public import Erdos821.S2.ConcreteMemory
public import Erdos821.S2.ConcreteNorms
public import Erdos821.S2.PacketAdapters
public import Erdos821.S2Nondiv.BigPrimeNondiv

/-! Assemble completed task proofs into the exact final transference proof packet. -/

@[expose] public noncomputable section

namespace Erdos821.S2Core

open Erdos821.Blueprint.Graph

/-- Each field is a still-needed proof, never an owned blueprint placeholder. -/
structure RemainingP3Proofs : Prop where
  boundary : EmptyBoundaryMassTask
  rare : ∀ (F : FixedData) (r : MemoryParameters F), MemoryRareTask F r
  high : ∀ (F : FixedData) (r : MemoryParameters F), HighRankMemoryTask F r
  fullNorm : ∀ (F : FixedData) (r : MemoryParameters F), FullMemoryNormTask F r
  reconstruction : HistoryReconstructionTask
  residues : ResidueFactorizationTask
  physicalPaths : PhysicalPathExpansionTask
  absoluteRoot : AbsoluteClosedRootTask
  crt : Erdos821.Blueprint.Graph.uniform_residue_replacement_statement
