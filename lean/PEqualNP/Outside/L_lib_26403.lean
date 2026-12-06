import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26403

def E0 : List (ℕ × ℕ) := [(9, 18), (5, 17), (2, 10), (13, 20), (1, 17), (11, 14), (12, 13), (3, 6), (1, 14), (14, 21), (6, 10), (2, 3), (3, 16), (0, 3), (0, 5), (7, 17), (3, 9), (8, 10), (3, 8), (7, 14), (14, 16), (11, 17), (14, 20), (10, 19), (7, 12), (3, 17), (7, 8), (2, 5), (18, 21), (10, 15), (12, 15), (4, 10), (1, 13), (11, 13), (16, 19), (3, 12), (4, 14), (10, 18), (0, 18), (7, 9), (13, 18), (5, 22), (18, 22), (3, 20), (1, 10), (5, 13), (12, 19), (0, 14), (3, 4), (5, 6), (11, 19), (9, 15), (5, 19), (19, 21), (19, 20), (16, 18), (5, 15), (14, 15), (8, 22), (1, 9), (6, 21), (2, 14), (12, 22), (9, 19), (8, 13), (4, 13), (6, 11), (17, 18), (8, 21), (14, 22), (6, 7)]

def hasEdge (u v : ℕ) : Bool :=
  E0.any (fun e => e.1 == u && e.2 == v)

def lookupC : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], _ => none
  | (x, c) :: xs, v => if x == v then some c else lookupC xs v

inductive CTree where
  | conflict (u v : ℕ) : CTree
  | branch (v : ℕ) (kids : List CTree) : CTree

mutual
def chkTree : CTree → List (ℕ × ℕ) → Bool
  | .conflict u v, asg =>
      hasEdge u v &&
      match lookupC asg u, lookupC asg v with
      | some c1, some c2 => c1 == c2
      | _, _ => false
  | .branch v kids, asg =>
      (kids.length == 3) && chkKids v asg 0 kids

def chkKids (v : ℕ) (asg : List (ℕ × ℕ)) : ℕ → List CTree → Bool
  | _, [] => true
  | c, k :: ks => chkTree k ((v, c) :: asg) && chkKids v asg (c + 1) ks
end

def refTree : CTree := (.branch 14 [(.branch 7 [(.conflict 7 14), (.branch 6 [(.branch 3 [(.conflict 3 6), (.branch 0 [(.conflict 0 14), (.conflict 0 3), (.branch 5 [(.conflict 5 6), (.branch 15 [(.conflict 14 15), (.conflict 5 15), (.branch 10 [(.conflict 6 10), (.branch 18 [(.branch 9 [(.conflict 9 18), (.conflict 3 9), (.conflict 9 15)]), (.conflict 10 18), (.conflict 0 18)]), (.conflict 10 15)])]), (.conflict 0 5)])]), (.branch 8 [(.branch 9 [(.branch 12 [(.branch 17 [(.branch 0 [(.conflict 0 14), (.branch 5 [(.conflict 5 6), (.conflict 0 5), (.branch 13 [(.conflict 8 13), (.branch 4 [(.conflict 4 14), (.conflict 4 13), (.conflict 3 4)]), (.conflict 5 13)])]), (.conflict 0 3)]), (.conflict 7 17), (.conflict 3 17)]), (.conflict 7 12), (.conflict 3 12)]), (.conflict 7 9), (.conflict 3 9)]), (.conflict 7 8), (.conflict 3 8)])]), (.conflict 6 7), (.branch 11 [(.conflict 11 14), (.branch 21 [(.conflict 14 21), (.branch 3 [(.branch 8 [(.conflict 3 8), (.conflict 7 8), (.branch 13 [(.branch 5 [(.conflict 5 13), (.branch 22 [(.conflict 14 22), (.conflict 5 22), (.conflict 8 22)]), (.conflict 5 6)]), (.conflict 11 13), (.conflict 8 13)])]), (.branch 0 [(.conflict 0 14), (.conflict 0 3), (.branch 18 [(.branch 10 [(.conflict 10 18), (.branch 13 [(.conflict 13 18), (.conflict 11 13), (.branch 1 [(.conflict 1 14), (.conflict 1 10), (.conflict 1 13)])]), (.conflict 6 10)]), (.conflict 18 21), (.conflict 0 18)])]), (.conflict 3 6)]), (.conflict 6 21)]), (.conflict 6 11)])]), (.branch 6 [(.branch 3 [(.conflict 3 6), (.branch 8 [(.branch 9 [(.branch 12 [(.branch 17 [(.branch 0 [(.conflict 0 14), (.conflict 0 3), (.branch 5 [(.conflict 5 6), (.branch 13 [(.conflict 8 13), (.conflict 5 13), (.branch 4 [(.conflict 4 14), (.conflict 3 4), (.conflict 4 13)])]), (.conflict 0 5)])]), (.conflict 3 17), (.conflict 7 17)]), (.conflict 3 12), (.conflict 7 12)]), (.conflict 3 9), (.conflict 7 9)]), (.conflict 3 8), (.conflict 7 8)]), (.branch 0 [(.conflict 0 14), (.branch 5 [(.conflict 5 6), (.conflict 0 5), (.branch 15 [(.conflict 14 15), (.branch 10 [(.conflict 6 10), (.conflict 10 15), (.branch 18 [(.branch 9 [(.conflict 9 18), (.conflict 9 15), (.conflict 3 9)]), (.conflict 0 18), (.conflict 10 18)])]), (.conflict 5 15)])]), (.conflict 0 3)])]), (.branch 11 [(.conflict 11 14), (.conflict 6 11), (.branch 21 [(.conflict 14 21), (.conflict 6 21), (.branch 3 [(.branch 8 [(.conflict 3 8), (.branch 13 [(.branch 5 [(.conflict 5 13), (.conflict 5 6), (.branch 22 [(.conflict 14 22), (.conflict 8 22), (.conflict 5 22)])]), (.conflict 8 13), (.conflict 11 13)]), (.conflict 7 8)]), (.conflict 3 6), (.branch 0 [(.conflict 0 14), (.branch 18 [(.branch 10 [(.conflict 10 18), (.conflict 6 10), (.branch 13 [(.conflict 13 18), (.branch 1 [(.conflict 1 14), (.conflict 1 13), (.conflict 1 10)]), (.conflict 11 13)])]), (.conflict 0 18), (.conflict 18 21)]), (.conflict 0 3)])])])]), (.conflict 6 7)])]), (.branch 7 [(.branch 6 [(.conflict 6 7), (.branch 3 [(.branch 0 [(.conflict 0 3), (.conflict 0 14), (.branch 5 [(.branch 15 [(.conflict 5 15), (.conflict 14 15), (.branch 10 [(.branch 18 [(.conflict 10 18), (.branch 9 [(.conflict 3 9), (.conflict 9 18), (.conflict 9 15)]), (.conflict 0 18)]), (.conflict 6 10), (.conflict 10 15)])]), (.conflict 5 6), (.conflict 0 5)])]), (.conflict 3 6), (.branch 8 [(.conflict 7 8), (.branch 9 [(.conflict 7 9), (.branch 12 [(.conflict 7 12), (.branch 17 [(.conflict 7 17), (.branch 0 [(.branch 5 [(.conflict 0 5), (.conflict 5 6), (.branch 13 [(.branch 4 [(.conflict 4 13), (.conflict 4 14), (.conflict 3 4)]), (.conflict 8 13), (.conflict 5 13)])]), (.conflict 0 14), (.conflict 0 3)]), (.conflict 3 17)]), (.conflict 3 12)]), (.conflict 3 9)]), (.conflict 3 8)])]), (.branch 11 [(.branch 21 [(.branch 3 [(.branch 0 [(.conflict 0 3), (.conflict 0 14), (.branch 18 [(.conflict 18 21), (.branch 10 [(.branch 13 [(.conflict 11 13), (.conflict 13 18), (.branch 1 [(.conflict 1 10), (.conflict 1 14), (.conflict 1 13)])]), (.conflict 10 18), (.conflict 6 10)]), (.conflict 0 18)])]), (.branch 8 [(.conflict 7 8), (.conflict 3 8), (.branch 13 [(.conflict 11 13), (.branch 5 [(.branch 22 [(.conflict 5 22), (.conflict 14 22), (.conflict 8 22)]), (.conflict 5 13), (.conflict 5 6)]), (.conflict 8 13)])]), (.conflict 3 6)]), (.conflict 14 21), (.conflict 6 21)]), (.conflict 11 14), (.conflict 6 11)])]), (.conflict 7 14), (.branch 6 [(.branch 11 [(.conflict 6 11), (.conflict 11 14), (.branch 21 [(.conflict 6 21), (.conflict 14 21), (.branch 3 [(.conflict 3 6), (.branch 8 [(.branch 13 [(.conflict 8 13), (.branch 5 [(.conflict 5 6), (.conflict 5 13), (.branch 22 [(.conflict 8 22), (.conflict 14 22), (.conflict 5 22)])]), (.conflict 11 13)]), (.conflict 3 8), (.conflict 7 8)]), (.branch 0 [(.branch 18 [(.conflict 0 18), (.branch 10 [(.conflict 6 10), (.conflict 10 18), (.branch 13 [(.branch 1 [(.conflict 1 13), (.conflict 1 14), (.conflict 1 10)]), (.conflict 13 18), (.conflict 11 13)])]), (.conflict 18 21)]), (.conflict 0 14), (.conflict 0 3)])])])]), (.branch 3 [(.branch 8 [(.conflict 3 8), (.branch 9 [(.conflict 3 9), (.branch 12 [(.conflict 3 12), (.branch 17 [(.conflict 3 17), (.branch 0 [(.conflict 0 3), (.conflict 0 14), (.branch 5 [(.branch 13 [(.conflict 5 13), (.conflict 8 13), (.branch 4 [(.conflict 3 4), (.conflict 4 14), (.conflict 4 13)])]), (.conflict 5 6), (.conflict 0 5)])]), (.conflict 7 17)]), (.conflict 7 12)]), (.conflict 7 9)]), (.conflict 7 8)]), (.conflict 3 6), (.branch 0 [(.branch 5 [(.conflict 0 5), (.conflict 5 6), (.branch 15 [(.branch 10 [(.conflict 10 15), (.conflict 6 10), (.branch 18 [(.conflict 0 18), (.branch 9 [(.conflict 9 15), (.conflict 9 18), (.conflict 3 9)]), (.conflict 10 18)])]), (.conflict 14 15), (.conflict 5 15)])]), (.conflict 0 14), (.conflict 0 3)])]), (.conflict 6 7)])]), (.branch 7 [(.branch 6 [(.conflict 6 7), (.branch 11 [(.branch 21 [(.branch 3 [(.branch 0 [(.conflict 0 3), (.branch 18 [(.conflict 18 21), (.conflict 0 18), (.branch 10 [(.branch 13 [(.conflict 11 13), (.branch 1 [(.conflict 1 10), (.conflict 1 13), (.conflict 1 14)]), (.conflict 13 18)]), (.conflict 6 10), (.conflict 10 18)])]), (.conflict 0 14)]), (.conflict 3 6), (.branch 8 [(.conflict 7 8), (.branch 13 [(.conflict 11 13), (.conflict 8 13), (.branch 5 [(.branch 22 [(.conflict 5 22), (.conflict 8 22), (.conflict 14 22)]), (.conflict 5 6), (.conflict 5 13)])]), (.conflict 3 8)])]), (.conflict 6 21), (.conflict 14 21)]), (.conflict 6 11), (.conflict 11 14)]), (.branch 3 [(.branch 0 [(.conflict 0 3), (.branch 5 [(.branch 15 [(.conflict 5 15), (.branch 10 [(.branch 18 [(.conflict 10 18), (.conflict 0 18), (.branch 9 [(.conflict 3 9), (.conflict 9 15), (.conflict 9 18)])]), (.conflict 10 15), (.conflict 6 10)]), (.conflict 14 15)]), (.conflict 0 5), (.conflict 5 6)]), (.conflict 0 14)]), (.branch 8 [(.conflict 7 8), (.conflict 3 8), (.branch 9 [(.conflict 7 9), (.conflict 3 9), (.branch 12 [(.conflict 7 12), (.conflict 3 12), (.branch 17 [(.conflict 7 17), (.conflict 3 17), (.branch 0 [(.branch 5 [(.conflict 0 5), (.branch 13 [(.branch 4 [(.conflict 4 13), (.conflict 3 4), (.conflict 4 14)]), (.conflict 5 13), (.conflict 8 13)]), (.conflict 5 6)]), (.conflict 0 3), (.conflict 0 14)])])])])]), (.conflict 3 6)])]), (.branch 6 [(.branch 11 [(.conflict 6 11), (.branch 21 [(.conflict 6 21), (.branch 3 [(.conflict 3 6), (.branch 0 [(.branch 18 [(.conflict 0 18), (.conflict 18 21), (.branch 10 [(.conflict 6 10), (.branch 13 [(.branch 1 [(.conflict 1 13), (.conflict 1 10), (.conflict 1 14)]), (.conflict 11 13), (.conflict 13 18)]), (.conflict 10 18)])]), (.conflict 0 3), (.conflict 0 14)]), (.branch 8 [(.branch 13 [(.conflict 8 13), (.conflict 11 13), (.branch 5 [(.conflict 5 6), (.branch 22 [(.conflict 8 22), (.conflict 5 22), (.conflict 14 22)]), (.conflict 5 13)])]), (.conflict 7 8), (.conflict 3 8)])]), (.conflict 14 21)]), (.conflict 11 14)]), (.conflict 6 7), (.branch 3 [(.branch 8 [(.conflict 3 8), (.conflict 7 8), (.branch 9 [(.conflict 3 9), (.conflict 7 9), (.branch 12 [(.conflict 3 12), (.conflict 7 12), (.branch 17 [(.conflict 3 17), (.conflict 7 17), (.branch 0 [(.conflict 0 3), (.branch 5 [(.branch 13 [(.conflict 5 13), (.branch 4 [(.conflict 3 4), (.conflict 4 13), (.conflict 4 14)]), (.conflict 8 13)]), (.conflict 0 5), (.conflict 5 6)]), (.conflict 0 14)])])])])]), (.branch 0 [(.branch 5 [(.conflict 0 5), (.branch 15 [(.branch 10 [(.conflict 10 15), (.branch 18 [(.conflict 0 18), (.conflict 10 18), (.branch 9 [(.conflict 9 15), (.conflict 3 9), (.conflict 9 18)])]), (.conflict 6 10)]), (.conflict 5 15), (.conflict 14 15)]), (.conflict 5 6)]), (.conflict 0 3), (.conflict 0 14)]), (.conflict 3 6)])]), (.conflict 7 14)])])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_tree : chkTree refTree [] = true := by decide +kernel

def Agrees (col : ℕ → Fin 3) (asg : List (ℕ × ℕ)) : Prop :=
  ∀ u c, lookupC asg u = some c → (col u).val = c

theorem agrees_cons {col : ℕ → Fin 3} {asg : List (ℕ × ℕ)} {v c : ℕ}
    (hA : Agrees col asg) (hv : (col v).val = c) :
    Agrees col ((v, c) :: asg) := by
  intro u cu hu
  unfold lookupC at hu
  cases h : (v == u)
  · simp [h] at hu
    exact hA u cu hu
  · simp [h] at hu
    have heq : v = u := beq_iff_eq.mp h
    subst heq
    subst hu
    exact hv

theorem hasEdge_sound {u v : ℕ} (h : hasEdge u v = true) : (u, v) ∈ E0 := by
  unfold hasEdge at h
  rw [List.any_eq_true] at h
  let ⟨e, he, hcond⟩ := h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcond
  cases e with
  | mk a b =>
    dsimp only at hcond
    cases hcond with
    | intro h1 h2 =>
      subst h1
      subst h2
      exact he

mutual
theorem chkTree_sound : ∀ (t : CTree) (asg : List (ℕ × ℕ)) (col : ℕ → Fin 3),
    Agrees col asg → chkTree t asg = true →
    (∀ e ∈ E0, col e.1 ≠ col e.2) → False
  | .conflict u v, asg, col, hA, hchk, hproper => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      have hedge : (u, v) ∈ E0 := hasEdge_sound hchk.1
      have hne : col u ≠ col v := hproper (u, v) hedge
      have hm := hchk.2
      cases hu : lookupC asg u with
      | none => simp [hu] at hm
      | some c1 =>
        cases hv : lookupC asg v with
        | none => simp [hu, hv] at hm
        | some c2 =>
          simp [hu, hv] at hm
          have h1 : (col u).val = c1 := hA u c1 hu
          have h2 : (col v).val = c2 := hA v c2 hv
          exact hne (Fin.ext (by rw [h1, h2, hm]))
  | .branch v kids, asg, col, hA, hchk, hproper => by
      simp only [chkTree, Bool.and_eq_true, beq_iff_eq] at hchk
      have hi : (col v).val < kids.length := by rw [hchk.1]; exact (col v).isLt
      exact chkKids_sound v asg 0 kids col hA (col v).val (by simp) hi hchk.2 hproper

theorem chkKids_sound (v : ℕ) (asg : List (ℕ × ℕ)) :
    ∀ (c0 : ℕ) (kids : List CTree) (col : ℕ → Fin 3),
      Agrees col asg → ∀ (i : ℕ), (col v).val = c0 + i → i < kids.length →
      chkKids v asg c0 kids = true →
      (∀ e ∈ E0, col e.1 ≠ col e.2) → False
  | _, [], _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | c0, k :: ks, col, hA, 0, hv, _, hchk, hproper => by
      simp only [chkKids, Bool.and_eq_true] at hchk
      exact chkTree_sound k ((v, c0) :: asg) col (agrees_cons hA (by simpa using hv)) hchk.1 hproper
  | c0, k :: ks, col, hA, i + 1, hv, hi, hchk, hproper => by
      simp only [chkKids, Bool.and_eq_true] at hchk
      exact chkKids_sound v asg (c0 + 1) ks col hA i (by omega) (Nat.lt_of_succ_lt_succ hi) hchk.2 hproper
end

theorem main_aux :
    ∀ (E : List (ℕ × ℕ)),
      E = E0 →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE hEx
  subst hE
  let ⟨col, hcol⟩ := hEx
  exact chkTree_sound refTree [] col (fun _ _ h => by cases h) h_tree hcol

end PEqualNP.Outside.L_lib_26403

theorem PEqualNP.Outside.L_lib_26403 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(9, 18), (5, 17), (2, 10), (13, 20), (1, 17), (11, 14), (12, 13), (3, 6), (1, 14), (14, 21), (6, 10), (2, 3), (3, 16), (0, 3), (0, 5), (7, 17), (3, 9), (8, 10), (3, 8), (7, 14), (14, 16), (11, 17), (14, 20), (10, 19), (7, 12), (3, 17), (7, 8), (2, 5), (18, 21), (10, 15), (12, 15), (4, 10), (1, 13), (11, 13), (16, 19), (3, 12), (4, 14), (10, 18), (0, 18), (7, 9), (13, 18), (5, 22), (18, 22), (3, 20), (1, 10), (5, 13), (12, 19), (0, 14), (3, 4), (5, 6), (11, 19), (9, 15), (5, 19), (19, 21), (19, 20), (16, 18), (5, 15), (14, 15), (8, 22), (1, 9), (6, 21), (2, 14), (12, 22), (9, 19), (8, 13), (4, 13), (6, 11), (17, 18), (8, 21), (14, 22), (6, 7)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  PEqualNP.Outside.L_lib_26403.main_aux
