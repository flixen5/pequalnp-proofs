import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25944

def Cl0 : List (List ℕ) := [[7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]]

def witArr : List Bool := [true, true, true, true, false, true, true, false, true, false, true, true, false, false, false, true, true, true, true, true, false, false, false, false, false, true, true, true, true, true, false, false, false, false, true, false, true, true, true, true, false, false, true, true, true, false]

def witA (v : ℕ) : Bool := witArr.getD v false

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def naeB (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Bool :=
  let cl := F.getD c []
  (List.range cl.length).any (fun p =>
    (List.range cl.length).any (fun q =>
      litVal A (cl.getD p 0) != litVal A (cl.getD q 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_sat :
    (List.range Cl0.length).all (fun c => naeB Cl0 witA c) = true := by
  decide +kernel

theorem naeB_sound {F : List (List ℕ)} {A : ℕ → Bool} {c : ℕ} (h : naeB F A c = true) :
    ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1)) := by
  unfold naeB at h
  rw [List.any_eq_true] at h
  let ⟨p, hp, hq_any⟩ := h
  rw [List.mem_range] at hp
  rw [List.any_eq_true] at hq_any
  let ⟨q, hq, hne⟩ := hq_any
  rw [List.mem_range] at hq
  refine ⟨p, hp, q, hq, ?_⟩
  exact bne_iff_ne.mp hne

theorem main_aux :
    ∀ (Cl : List (List ℕ)),
      Cl = Cl0 →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c := by
  intro Cl hCl
  subst hCl
  refine ⟨witA, fun c hc => ?_⟩
  exact naeB_sound (List.all_eq_true.mp h_sat c (List.mem_range.mpr hc))

end PEqualNP.Outside.L_lib_25944

theorem PEqualNP.Outside.L_lib_25944 :
    ∀ (Cl : List (List ℕ)),
      Cl = [[7, 9, 10], [12, 14, 3], [16, 18, 21], [19, 23, 6], [24, 1, 27], [21, 15, 29], [12, 24, 30], [33, 35, 25], [4, 36, 39], [41, 4, 42], [24, 26, 45], [9, 6, 46], [4, 48, 3], [47, 51, 32], [53, 54, 56], [7, 15, 35], [3, 0, 40], [24, 17, 58], [60, 40, 9], [44, 62, 65], [57, 67, 35], [69, 13, 15], [70, 57, 63], [21, 32, 57], [72, 46, 67], [10, 56, 73], [75, 27, 68], [50, 29, 77], [42, 78, 23], [81, 44, 37], [82, 47, 84], [60, 43, 31], [2, 31, 79], [81, 87, 34], [56, 59, 87], [63, 44, 75], [13, 23, 19], [72, 41, 28], [89, 11, 91], [85, 36, 53], [25, 46, 61], [41, 8, 74], [62, 22, 46], [25, 90, 34], [7, 22, 8], [24, 19, 9], [11, 88, 3], [0, 13, 46], [8, 59, 84], [37, 71, 10], [25, 77, 15], [39, 10, 23], [79, 68, 24], [77, 72, 64], [87, 41, 79], [51, 34, 44], [43, 40, 66], [49, 9, 89], [55, 58, 2], [87, 6, 44], [0, 61, 11], [37, 64, 22], [64, 50, 88], [83, 61, 31], [66, 76, 81], [20, 48, 81]] →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c :=
  PEqualNP.Outside.L_lib_25944.main_aux
