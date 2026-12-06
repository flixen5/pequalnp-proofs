import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160454 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502463420104703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [12] }], output := 13 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
