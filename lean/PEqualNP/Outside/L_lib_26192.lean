import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26192

def E0 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (2, 6), (2, 8), (3, 4), (3, 8), (3, 9), (3, 10), (4, 11), (5, 11), (5, 12), (6, 10), (6, 11), (7, 9), (7, 13), (8, 11), (8, 12), (9, 13), (10, 12), (12, 13)]

def colArr : List ℕ := [0, 0, 1, 1, 2, 2, 2, 1, 0, 0, 0, 1, 1, 2]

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

end PEqualNP.Outside.L_lib_26192

theorem PEqualNP.Outside.L_lib_26192 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 6), (1, 7), (2, 6), (2, 8), (3, 4), (3, 8), (3, 9), (3, 10), (4, 11), (5, 11), (5, 12), (6, 10), (6, 11), (7, 9), (7, 13), (8, 11), (8, 12), (9, 13), (10, 12), (12, 13)] →
      ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  PEqualNP.Outside.L_lib_26192.main_aux
