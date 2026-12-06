import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26194

def E0 : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (1, 8), (2, 8), (2, 9), (2, 10), (3, 10), (3, 11), (3, 12), (4, 12), (4, 13), (4, 14), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 17), (7, 18), (8, 17), (9, 17), (9, 19), (9, 20), (10, 20), (11, 16), (11, 20), (11, 21), (12, 21), (13, 21), (13, 22), (13, 23), (14, 23), (15, 23), (15, 24), (16, 18), (16, 24), (17, 22), (18, 21), (18, 22), (19, 22), (19, 23), (19, 24), (20, 24)]

def colArr : List ℕ := [0, 0, 1, 1, 1, 1, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 2]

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

end PEqualNP.Outside.L_lib_26194

theorem PEqualNP.Outside.L_lib_26194 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 7), (1, 8), (2, 8), (2, 9), (2, 10), (3, 10), (3, 11), (3, 12), (4, 12), (4, 13), (4, 14), (5, 14), (5, 15), (6, 7), (6, 15), (6, 16), (7, 17), (7, 18), (8, 17), (9, 17), (9, 19), (9, 20), (10, 20), (11, 16), (11, 20), (11, 21), (12, 21), (13, 21), (13, 22), (13, 23), (14, 23), (15, 23), (15, 24), (16, 18), (16, 24), (17, 22), (18, 21), (18, 22), (19, 22), (19, 23), (19, 24), (20, 24)] →
      ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  PEqualNP.Outside.L_lib_26194.main_aux
