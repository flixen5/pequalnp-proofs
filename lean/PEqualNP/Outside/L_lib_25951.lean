import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25951

def Cl0 : List (List ℕ) := [[6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]]

def witArr : List Bool := [true, true, true, false, false, true, true, false, false, false, false, true, true, false, false, true, false]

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

end PEqualNP.Outside.L_lib_25951

theorem PEqualNP.Outside.L_lib_25951 :
    ∀ (Cl : List (List ℕ)),
      Cl = [[6, 8, 10], [2, 12, 14], [4, 16, 18], [0, 20, 22], [4, 24, 26], [0, 18, 8], [4, 14, 6], [16, 10, 26], [12, 28, 10], [16, 24, 6], [8, 28, 30], [6, 26, 2], [8, 22, 4], [10, 30, 18], [20, 18, 2], [20, 32, 12], [18, 26, 12], [18, 32, 22]] →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      ∃ A : ℕ → Bool, ∀ c : ℕ, c < Cl.length → naeL Cl A c :=
  PEqualNP.Outside.L_lib_25951.main_aux
