import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25963

def Cl0 : List (List ℕ) := [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 38]]

def wits : List (List Bool) := [[true, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, true, true, false, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, true, true, false, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, true, false, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false], [false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true]]

def witA (c v : ℕ) : Bool := (wits.getD c []).getD v false

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def naeB (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Bool :=
  let cl := F.getD c []
  (List.range cl.length).any (fun p =>
    (List.range cl.length).any (fun q =>
      litVal A (cl.getD p 0) != litVal A (cl.getD q 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_minl :
    (List.range Cl0.length).all (fun c =>
      (List.range Cl0.length).all (fun d => (d == c) || naeB Cl0 (witA c) d)) = true := by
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
      let minl : List (List ℕ) → Prop := fun F =>
        ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
      minl Cl := by
  intro Cl hCl
  subst hCl
  dsimp only
  intro c hc
  refine ⟨witA c, fun d hd hdc => ?_⟩
  have h1 := List.all_eq_true.mp h_minl c (List.mem_range.mpr hc)
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
  rw [Bool.or_eq_true] at h2
  cases h2 with
  | inl heq => exact absurd (of_decide_eq_true heq) hdc
  | inr hnae => exact naeB_sound hnae

end PEqualNP.Outside.L_lib_25963

theorem PEqualNP.Outside.L_lib_25963 :
    ∀ (Cl : List (List ℕ)),
      Cl = [[3, 4, 0], [2, 5, 0], [2, 4, 6], [3, 5, 8], [11, 12, 6], [10, 13, 9], [10, 12, 14], [11, 13, 16], [19, 20, 14], [18, 21, 17], [18, 20, 22], [19, 21, 24], [27, 28, 22], [26, 29, 25], [26, 28, 30], [27, 29, 32], [35, 36, 30], [34, 37, 33], [34, 36, 38], [35, 37, 38]] →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      let minl : List (List ℕ) → Prop := fun F =>
        ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
      minl Cl :=
  PEqualNP.Outside.L_lib_25963.main_aux
