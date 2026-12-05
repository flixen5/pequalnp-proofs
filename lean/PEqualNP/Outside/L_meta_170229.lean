import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170229 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743526109642880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 8] }], output := 10 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
