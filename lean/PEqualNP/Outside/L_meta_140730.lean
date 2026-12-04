import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140730 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524867779689130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 7] }], output := 9 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
