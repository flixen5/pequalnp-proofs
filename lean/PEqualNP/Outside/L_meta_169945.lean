import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_169945 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221764974206910463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 9] }], output := 11 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
