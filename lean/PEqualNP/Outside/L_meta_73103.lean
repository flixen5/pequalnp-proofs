import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_73103_aux

def circ : Circuit :=
  ⟨[⟨.or, [6, 7]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [0, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [5, 16]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 21]⟩], 24⟩

end PEqualNP.Outside.L_meta_73103_aux

theorem PEqualNP.Outside.L_meta_73103 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 22658535 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_73103_aux.circ, ?_, ?_, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_73103_aux.circ, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide
