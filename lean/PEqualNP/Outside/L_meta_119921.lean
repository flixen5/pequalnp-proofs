import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_119921 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (1048575 : ℕ).testBit (5 * u.val + v.val)) 0) := by
  rintro ⟨C, _, hsize, hrep⟩
  have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hsize)
  have h1 := hrep ⟨0, by decide⟩ ⟨0, by decide⟩
  have h2 := hrep ⟨1, by decide⟩ ⟨1, by decide⟩
  simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires,
    hnil, List.foldl_nil] at h1 h2
  rcases h : C.output with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1 h2; first | (exfalso; revert h1; decide) | (exfalso; revert h2; decide)
  · rw [h] at h1
    have hge : (PEqualNP.Represents.oneEach (⟨0, by decide⟩ : Fin 4) (⟨0, by decide⟩ : Fin 5)).length ≤ k + 9 := by
      simp [PEqualNP.Represents.oneEach]
    rw [List.getD_eq_default _ _ hge] at h1
    exact Bool.false_ne_true h1
