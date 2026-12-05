import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151688 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16140901067180212224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 3] }], output := 10 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
