import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26175

def E0 : List (ℕ × ℕ) := [(0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

def colArr : List ℕ := [2, 2, 0, 2, 0, 1, 1, 1, 1, 1, 0]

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

end PEqualNP.Outside.L_lib_26175

theorem PEqualNP.Outside.L_lib_26175 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)] →
      ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  PEqualNP.Outside.L_lib_26175.main_aux
