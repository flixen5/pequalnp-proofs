import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_72495_aux

def circ : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 17]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [21, 16]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 20]⟩], 24⟩

end PEqualNP.Outside.L_meta_72495_aux

theorem PEqualNP.Outside.L_meta_72495 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493703 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_72495_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_72495_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
