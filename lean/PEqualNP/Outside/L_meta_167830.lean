import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167830 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073691384832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 10] }], output := 13 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
