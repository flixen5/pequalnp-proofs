import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25945

def Cl0 : List (List ℕ) := [[7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27], [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12], [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31], [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67], [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23], [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30], [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21], [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47], [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82], [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]]

def witArr : List Bool := [true, true, true, true, true, false, true, false, false, false, true, false, true, true, true, false, true, false, false, true, true, true, false, true, true, false, true, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false]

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

end PEqualNP.Outside.L_lib_25945

theorem PEqualNP.Outside.L_lib_25945 :
    ∀ (Cl : List (List ℕ)),
      Cl = [[7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27], [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12], [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31], [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67], [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23], [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30], [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21], [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47], [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82], [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]] →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c :=
  PEqualNP.Outside.L_lib_25945.main_aux
