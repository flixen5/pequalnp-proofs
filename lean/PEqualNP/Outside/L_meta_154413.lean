import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154413 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5860679917038294357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [12] }], output := 13 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
