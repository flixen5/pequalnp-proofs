import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_74207_aux

def circ : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 17]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 20]⟩, ⟨.and, [2, 21]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [23, 16]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 22]⟩], 26⟩

end PEqualNP.Outside.L_meta_74207_aux

theorem PEqualNP.Outside.L_meta_74207 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 28106211 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74207_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_74207_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
