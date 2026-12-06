import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25953

def Cl0 : List (List ℕ) := [[6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]]

def witArr : List Bool := [false, false, false, false, true, false, true, true, false, false, true, true, true, false, false, true, false, true, false, true, true, false, true, true, true, true, false]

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

end PEqualNP.Outside.L_lib_25953

theorem PEqualNP.Outside.L_lib_25953 :
    ∀ (Cl : List (List ℕ)),
      Cl = [[6, 8, 10], [12, 14, 16], [18, 20, 22], [24, 26, 28], [30, 32, 34], [36, 38, 40], [2, 42, 22], [4, 44, 18], [2, 14, 28], [0, 46, 8], [2, 48, 10], [4, 50, 6], [2, 20, 34], [4, 22, 30], [4, 28, 12], [2, 32, 40], [4, 34, 36], [42, 14, 10], [42, 20, 16], [44, 28, 36], [52, 30, 48], [6, 12, 32], [10, 50, 12], [6, 24, 48], [8, 26, 50], [6, 30, 2], [16, 34, 18], [46, 30, 42], [46, 36, 26], [48, 38, 28], [22, 28, 52], [18, 36, 8], [20, 38, 10], [24, 36, 32], [30, 36, 14], [32, 38, 16]] →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c :=
  PEqualNP.Outside.L_lib_25953.main_aux
