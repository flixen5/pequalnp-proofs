import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146129 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18413248040254634120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 7] }], output := 13 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
