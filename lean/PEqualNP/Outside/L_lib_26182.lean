import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26182

def E0 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 4), (3, 9), (4, 10), (4, 11), (5, 6), (5, 7), (6, 12), (6, 13), (7, 8), (7, 14), (8, 9), (9, 15), (10, 11), (10, 15), (11, 15), (12, 14), (12, 16), (13, 17), (13, 18), (14, 16), (16, 17), (16, 18), (17, 18)]

def colArr : List ℕ := [1, 1, 0, 2, 0, 0, 2, 1, 2, 1, 1, 2, 0, 1, 2, 0, 1, 0, 2]

def colFn (v : ℕ) : Fin 3 :=
  ⟨colArr.getD v 0 % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_ok : E0.all (fun e => colFn e.1 != colFn e.2) = true := by
  decide +kernel

theorem main_aux :
    ∀ (E : List (ℕ × ℕ)),
      E = E0 →
      ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst hE
  refine ⟨colFn, fun e he => bne_iff_ne.mp (List.all_eq_true.mp h_ok e he)⟩

end PEqualNP.Outside.L_lib_26182

theorem PEqualNP.Outside.L_lib_26182 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (3, 4), (3, 9), (4, 10), (4, 11), (5, 6), (5, 7), (6, 12), (6, 13), (7, 8), (7, 14), (8, 9), (9, 15), (10, 11), (10, 15), (11, 15), (12, 14), (12, 16), (13, 17), (13, 18), (14, 16), (16, 17), (16, 18), (17, 18)] →
      ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  PEqualNP.Outside.L_lib_26182.main_aux
