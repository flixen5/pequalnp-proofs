import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26489

def N0 : List (List ℕ) := [[2, 7], [2, 3, 4, 5], [3, 7], [1, 4], [0, 1, 5, 7], [0, 3, 4, 6], [2, 3, 4, 7], [1, 3]]

def stemP : List ℕ := []
def cycP : List ℕ := [0, 2, 3, 4]
def stemQ : List ℕ := []
def cycQ : List ℕ := [1, 5, 6, 7]

def walk (stem cyc : List ℕ) (i : ℕ) : ℕ :=
  if i < stem.length then stem.getD i 0
  else cyc.getD ((i - stem.length) % cyc.length) 0

def pFn (i : ℕ) : ℕ := walk stemP cycP i
def qFn (i : ℕ) : ℕ := walk stemQ cycQ i

theorem h_p0 : pFn 0 = 0 := by decide
theorem h_q0 : qFn 0 = 1 := by decide

theorem h_cp_pos : 0 < cycP.length := by decide
theorem h_cq_pos : 0 < cycQ.length := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_stepP :
    (List.range (stemP.length + cycP.length)).all (fun i =>
      (N0.getD (pFn i) []).any (fun y => y == pFn (i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_stepQ :
    (List.range (stemQ.length + cycQ.length)).all (fun i =>
      (N0.getD (qFn i) []).any (fun y => y == qFn (i + 1))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_disj :
    (List.range (stemP.length + cycP.length)).all (fun i =>
      (List.range (stemQ.length + cycQ.length)).all (fun j =>
        pFn i != qFn j)) = true := by
  decide +kernel

theorem walk_reduce (stem cyc : List ℕ) (hpos : 0 < cyc.length) (i : ℕ) :
    ∃ r, r < stem.length + cyc.length ∧
      walk stem cyc i = walk stem cyc r ∧
      walk stem cyc (i + 1) = walk stem cyc (r + 1) := by
  by_cases hi : i < stem.length
  · refine ⟨i, by omega, rfl, rfl⟩
  · let r := stem.length + (i - stem.length) % cyc.length
    have hlt : (i - stem.length) % cyc.length < cyc.length := Nat.mod_lt _ hpos
    refine ⟨r, by omega, ?_, ?_⟩
    · unfold walk
      have h1 : ¬ (i < stem.length) := hi
      have h2 : ¬ (r < stem.length) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub : r - stem.length = (i - stem.length) % cyc.length := by omega
      rw [hsub, Nat.mod_mod]
    · unfold walk
      have h1 : ¬ (i + 1 < stem.length) := by omega
      have h2 : ¬ (r + 1 < stem.length) := by omega
      simp only [h1, h2, ↓reduceIte]
      have hsub1 : i + 1 - stem.length = (i - stem.length) + 1 := by omega
      have hsub2 : r + 1 - stem.length = (i - stem.length) % cyc.length + 1 := by omega
      rw [hsub1, hsub2, Nat.mod_add_mod]

theorem mem_of_any_beq {xs : List ℕ} {y : ℕ} (h : xs.any (fun z => z == y) = true) : y ∈ xs := by
  rw [List.any_eq_true] at h
  let ⟨z, hz, heq⟩ := h
  have hze : z = y := beq_iff_eq.mp heq
  subst hze
  exact hz

theorem main_aux :
    let N : List (List ℕ) := N0
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  refine ⟨pFn, qFn, h_p0, h_q0, ?_, ?_⟩
  · intro i
    constructor
    · let ⟨r, hr, h1, h2⟩ := walk_reduce stemP cycP h_cp_pos i
      change pFn (i + 1) ∈ N0.getD (pFn i) []
      unfold pFn
      rw [h1, h2]
      exact mem_of_any_beq (List.all_eq_true.mp h_stepP r (List.mem_range.mpr hr))
    · let ⟨r, hr, h1, h2⟩ := walk_reduce stemQ cycQ h_cq_pos i
      change qFn (i + 1) ∈ N0.getD (qFn i) []
      unfold qFn
      rw [h1, h2]
      exact mem_of_any_beq (List.all_eq_true.mp h_stepQ r (List.mem_range.mpr hr))
  · intro i j
    let ⟨ri, hri, hi1, _⟩ := walk_reduce stemP cycP h_cp_pos i
    let ⟨rj, hrj, hj1, _⟩ := walk_reduce stemQ cycQ h_cq_pos j
    unfold pFn qFn
    rw [hi1, hj1]
    have h1 := List.all_eq_true.mp h_disj ri (List.mem_range.mpr hri)
    have h2 := List.all_eq_true.mp h1 rj (List.mem_range.mpr hrj)
    exact bne_iff_ne.mp h2

end PEqualNP.Outside.L_lib_26489

theorem PEqualNP.Outside.L_lib_26489 :
    let N : List (List ℕ) := [[2, 7], [2, 3, 4, 5], [3, 7], [1, 4], [0, 1, 5, 7], [0, 3, 4, 6], [2, 3, 4, 7], [1, 3]]
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) :=
  PEqualNP.Outside.L_lib_26489.main_aux
