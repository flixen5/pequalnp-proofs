import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27082

def N0 : List (List ℕ) := [[1, 5], [3, 5, 6], [1, 3, 4], [4, 6, 7], [0, 7], [2, 6], [2, 7], [8, 9], [2, 6, 7], [4, 11], [0, 4, 8], [0, 4, 10]]

def memB (xs : List ℕ) (v : ℕ) : Bool :=
  xs.any (fun x => x == v)

inductive WTree where
  | conflict (x : ℕ) : WTree
  | stepP (x : ℕ) (kids : List WTree) : WTree
  | stepQ (y : ℕ) (kids : List WTree) : WTree

mutual
def chkTree : WTree → List ℕ → List ℕ → Bool
  | .conflict x, P, Q => memB P x && memB Q x
  | .stepP x kids, P, Q => memB P x && chkKidsP (N0.getD x []) P Q kids
  | .stepQ y kids, P, Q => memB Q y && chkKidsQ (N0.getD y []) P Q kids

def chkKidsP : List ℕ → List ℕ → List ℕ → List WTree → Bool
  | [], _, _, [] => true
  | z :: zs, P, Q, k :: ks => chkTree k (z :: P) Q && chkKidsP zs P Q ks
  | _, _, _, _ => false

def chkKidsQ : List ℕ → List ℕ → List ℕ → List WTree → Bool
  | [], _, _, [] => true
  | z :: zs, P, Q, k :: ks => chkTree k P (z :: Q) && chkKidsQ zs P Q ks
  | _, _, _, _ => false
end

def refTree : WTree := (.stepP 0 [(.stepQ 2 [(.conflict 1), (.stepP 1 [(.conflict 3), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)])])]), (.stepP 6 [(.conflict 2), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)])])]), (.stepQ 4 [(.conflict 0), (.stepQ 7 [(.stepP 1 [(.stepP 3 [(.conflict 4), (.stepP 6 [(.conflict 2), (.conflict 7)]), (.conflict 7)]), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepQ 9 [(.stepP 1 [(.stepP 3 [(.conflict 4), (.stepP 6 [(.conflict 2), (.conflict 7)]), (.conflict 7)]), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepQ 11 [(.conflict 0), (.stepP 1 [(.stepP 3 [(.conflict 4), (.stepP 6 [(.conflict 2), (.conflict 7)]), (.conflict 7)]), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepQ 10 [(.conflict 0), (.stepP 1 [(.stepP 3 [(.conflict 4), (.stepP 6 [(.conflict 2), (.conflict 7)]), (.conflict 7)]), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepP 1 [(.stepP 3 [(.conflict 4), (.stepP 6 [(.conflict 2), (.conflict 7)]), (.conflict 7)]), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.conflict 7)])]), (.stepP 6 [(.conflict 2), (.conflict 7)])])])])])])])]), (.stepP 5 [(.conflict 2), (.stepP 6 [(.conflict 2), (.stepP 7 [(.stepP 8 [(.conflict 2), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.stepQ 4 [(.conflict 0), (.conflict 7)])]), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.stepQ 4 [(.conflict 0), (.conflict 7)])])]), (.stepP 9 [(.stepP 4 [(.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 4)]), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 4)])]), (.stepP 11 [(.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.stepQ 4 [(.conflict 0), (.conflict 7)])]), (.stepP 4 [(.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 4)]), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 4)])]), (.stepP 10 [(.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.stepQ 4 [(.conflict 0), (.conflict 7)])]), (.stepP 4 [(.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 4)]), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.conflict 4), (.conflict 6), (.conflict 7)]), (.conflict 4)])]), (.stepP 8 [(.conflict 2), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.stepQ 4 [(.conflict 0), (.conflict 7)])]), (.stepQ 2 [(.stepQ 1 [(.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.conflict 5), (.conflict 6)]), (.stepQ 3 [(.stepQ 4 [(.conflict 0), (.conflict 7)]), (.conflict 6), (.conflict 7)]), (.stepQ 4 [(.conflict 0), (.conflict 7)])])])])])])])])])])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_tree : chkTree refTree [0] [2] = true := by decide +kernel

def InWalk (w : ℕ → ℕ) (xs : List ℕ) : Prop :=
  ∀ x, memB xs x = true → ∃ i, w i = x

theorem inWalk_cons {w : ℕ → ℕ} {xs : List ℕ} {z : ℕ}
    (hw : InWalk w xs) (hz : ∃ i, w i = z) : InWalk w (z :: xs) := by
  intro x hx
  simp only [memB, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hx
  cases hx with
  | inl heq => subst heq; exact hz
  | inr htail => exact hw x htail

mutual
theorem chkTree_sound (p q : ℕ → ℕ)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) :
    ∀ (t : WTree) (P Q : List ℕ),
      InWalk p P → InWalk q Q → chkTree t P Q = true → False
  | .conflict x, P, Q, hP, hQ, hchk => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      let ⟨i, hi⟩ := hP x hchk.1
      let ⟨j, hj⟩ := hQ x hchk.2
      exact hdisj i j (hi.trans hj.symm)
  | .stepP x kids, P, Q, hP, hQ, hchk => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      let ⟨i, hi⟩ := hP x hchk.1
      have hmem : p (i + 1) ∈ N0.getD x [] := by rw [← hi]; exact (hstep i).1
      exact chkKidsP_sound p q hstep hdisj (N0.getD x []) P Q kids hP hQ hchk.2 (p (i + 1)) hmem ⟨i + 1, rfl⟩
  | .stepQ y kids, P, Q, hP, hQ, hchk => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      let ⟨j, hj⟩ := hQ y hchk.1
      have hmem : q (j + 1) ∈ N0.getD y [] := by rw [← hj]; exact (hstep j).2
      exact chkKidsQ_sound p q hstep hdisj (N0.getD y []) P Q kids hP hQ hchk.2 (q (j + 1)) hmem ⟨j + 1, rfl⟩

theorem chkKidsP_sound (p q : ℕ → ℕ)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) :
    ∀ (nbrs P Q : List ℕ) (kids : List WTree),
      InWalk p P → InWalk q Q → chkKidsP nbrs P Q kids = true →
      ∀ z, z ∈ nbrs → (∃ i, p i = z) → False
  | [], _, _, [], _, _, _, _, hz, _ => by cases hz
  | [], _, _, _ :: _, _, _, hchk, _, _, _ => by simp [chkKidsP] at hchk
  | _ :: _, _, _, [], _, _, hchk, _, _, _ => by simp [chkKidsP] at hchk
  | z0 :: zs, P, Q, k :: ks, hP, hQ, hchk, z, hz, hex => by
      simp only [chkKidsP, Bool.and_eq_true] at hchk
      cases hz with
      | head => exact chkTree_sound p q hstep hdisj k (z0 :: P) Q (inWalk_cons hP hex) hQ hchk.1
      | tail _ htl => exact chkKidsP_sound p q hstep hdisj zs P Q ks hP hQ hchk.2 z htl hex

theorem chkKidsQ_sound (p q : ℕ → ℕ)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ N0.getD (p i) [] ∧ q (i + 1) ∈ N0.getD (q i) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) :
    ∀ (nbrs P Q : List ℕ) (kids : List WTree),
      InWalk p P → InWalk q Q → chkKidsQ nbrs P Q kids = true →
      ∀ z, z ∈ nbrs → (∃ j, q j = z) → False
  | [], _, _, [], _, _, _, _, hz, _ => by cases hz
  | [], _, _, _ :: _, _, _, hchk, _, _, _ => by simp [chkKidsQ] at hchk
  | _ :: _, _, _, [], _, _, hchk, _, _, _ => by simp [chkKidsQ] at hchk
  | z0 :: zs, P, Q, k :: ks, hP, hQ, hchk, z, hz, hex => by
      simp only [chkKidsQ, Bool.and_eq_true] at hchk
      cases hz with
      | head => exact chkTree_sound p q hstep hdisj k P (z0 :: Q) hP (inWalk_cons hQ hex) hchk.1
      | tail _ htl => exact chkKidsQ_sound p q hstep hdisj zs P Q ks hP hQ hchk.2 z htl hex
end

theorem main_aux :
    let N : List (List ℕ) := N0
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp only
  intro hEx
  let ⟨p, q, hp0, hq0, hstep, hdisj⟩ := hEx
  have hP0 : InWalk p [0] := by
    intro x hx
    simp only [memB, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hx
    subst hx
    exact ⟨0, hp0⟩
  have hQ0 : InWalk q [2] := by
    intro x hx
    simp only [memB, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at hx
    subst hx
    exact ⟨0, hq0⟩
  exact chkTree_sound p q hstep hdisj refTree [0] [2] hP0 hQ0 h_tree

end PEqualNP.Outside.L_lib_27082

theorem PEqualNP.Outside.L_lib_27082 :
    let N : List (List ℕ) := [[1, 5], [3, 5, 6], [1, 3, 4], [4, 6, 7], [0, 7], [2, 6], [2, 7], [8, 9], [2, 6, 7], [4, 11], [0, 4, 8], [0, 4, 10]]
    ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) :=
  PEqualNP.Outside.L_lib_27082.main_aux
