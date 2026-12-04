import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146140 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297818387356754090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 0] }], output := 9 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
