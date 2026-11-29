import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70928

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 27]⟩], 32⟩

end PEqualNP.Outside.L_meta_70928

theorem PEqualNP.Outside.L_meta_70928 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46118562673 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70928.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_70928.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
