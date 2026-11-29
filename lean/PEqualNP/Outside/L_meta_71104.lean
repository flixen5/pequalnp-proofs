import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71104

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [18, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [25, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [27, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [32, 28]⟩], 33⟩

end PEqualNP.Outside.L_meta_71104

theorem PEqualNP.Outside.L_meta_71104 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24957837226 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71104.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_71104.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
