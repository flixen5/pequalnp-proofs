import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71134

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 19]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 22]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [27, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 25]⟩], 30⟩

end PEqualNP.Outside.L_meta_71134

theorem PEqualNP.Outside.L_meta_71134 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58082627998 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71134.C, by simp [PEqualNP.MetaComplexity.Monotone2, PEqualNP.Outside.L_meta_71134.C],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide, by decide, by decide +kernel⟩
