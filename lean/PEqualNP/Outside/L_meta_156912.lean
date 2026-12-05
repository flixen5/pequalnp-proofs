import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156912 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293595036912713727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [11] }], output := 12 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
