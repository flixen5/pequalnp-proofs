import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169405 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069499453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 5] }], output := 13 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
