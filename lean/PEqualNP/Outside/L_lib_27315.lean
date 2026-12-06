import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27315

def E0 : List (ℕ × ℕ) := [(0, 5), (0, 22), (0, 25), (1, 5), (1, 14), (1, 16), (1, 20), (2, 15), (2, 24), (3, 8), (3, 10), (3, 15), (3, 24), (3, 26), (4, 10), (4, 13), (4, 14), (4, 21), (5, 12), (5, 17), (5, 19), (6, 13), (6, 17), (6, 22), (7, 10), (7, 13), (7, 22), (8, 9), (8, 16), (8, 18), (8, 25), (9, 20), (9, 24), (10, 11), (10, 21), (11, 17), (11, 22), (12, 20), (12, 24), (13, 14), (14, 21), (14, 23), (15, 16), (15, 17), (15, 20), (16, 17), (17, 21), (17, 25), (18, 21), (18, 25), (18, 26), (19, 23), (19, 24), (19, 26), (20, 23), (20, 25), (20, 26)]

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

def refTree : CTree := (.branch 17 [(.branch 5 [(.conflict 5 17), (.branch 15 [(.conflict 15 17), (.branch 16 [(.conflict 16 17), (.conflict 15 16), (.branch 1 [(.branch 20 [(.conflict 1 20), (.conflict 15 20), (.branch 25 [(.conflict 17 25), (.branch 8 [(.branch 3 [(.conflict 3 8), (.conflict 3 15), (.branch 18 [(.conflict 8 18), (.conflict 18 25), (.branch 21 [(.conflict 17 21), (.branch 10 [(.branch 14 [(.conflict 1 14), (.conflict 14 21), (.branch 4 [(.conflict 4 10), (.conflict 4 21), (.conflict 4 14)])]), (.conflict 10 21), (.conflict 3 10)]), (.conflict 18 21)])])]), (.conflict 8 25), (.conflict 8 16)]), (.conflict 20 25)])]), (.conflict 1 5), (.conflict 1 16)])]), (.branch 16 [(.conflict 16 17), (.branch 20 [(.branch 1 [(.conflict 1 20), (.conflict 1 16), (.branch 12 [(.conflict 12 20), (.conflict 5 12), (.branch 3 [(.branch 8 [(.conflict 3 8), (.conflict 8 16), (.branch 24 [(.conflict 3 24), (.branch 9 [(.conflict 9 20), (.conflict 9 24), (.conflict 8 9)]), (.conflict 12 24)])]), (.branch 24 [(.branch 19 [(.conflict 19 24), (.conflict 5 19), (.branch 26 [(.conflict 20 26), (.conflict 3 26), (.conflict 19 26)])]), (.conflict 3 24), (.conflict 12 24)]), (.conflict 3 15)])])]), (.branch 25 [(.conflict 17 25), (.conflict 20 25), (.branch 8 [(.branch 3 [(.conflict 3 8), (.branch 18 [(.conflict 8 18), (.branch 21 [(.conflict 17 21), (.conflict 18 21), (.branch 10 [(.branch 4 [(.conflict 4 10), (.branch 14 [(.branch 1 [(.conflict 1 14), (.conflict 1 16), (.branch 13 [(.conflict 13 14), (.conflict 4 13), (.branch 0 [(.branch 6 [(.conflict 6 17), (.branch 22 [(.conflict 0 22), (.conflict 6 22), (.branch 7 [(.conflict 7 10), (.branch 9 [(.conflict 8 9), (.conflict 9 20), (.branch 24 [(.branch 19 [(.conflict 19 24), (.conflict 5 19), (.branch 23 [(.conflict 14 23), (.conflict 20 23), (.conflict 19 23)])]), (.conflict 3 24), (.conflict 9 24)])]), (.conflict 7 13)])]), (.conflict 6 13)]), (.conflict 0 5), (.conflict 0 25)])])]), (.conflict 4 14), (.conflict 14 21)]), (.conflict 4 21)]), (.conflict 3 10), (.conflict 10 21)])]), (.conflict 18 25)]), (.conflict 3 15)]), (.conflict 8 16), (.conflict 8 25)])]), (.conflict 15 20)]), (.conflict 15 16)])]), (.branch 15 [(.conflict 15 17), (.branch 16 [(.conflict 16 17), (.conflict 15 16), (.branch 20 [(.branch 1 [(.conflict 1 20), (.branch 12 [(.conflict 12 20), (.branch 3 [(.branch 8 [(.conflict 3 8), (.branch 24 [(.conflict 3 24), (.conflict 12 24), (.branch 9 [(.conflict 9 20), (.conflict 8 9), (.conflict 9 24)])]), (.conflict 8 16)]), (.conflict 3 15), (.branch 24 [(.branch 19 [(.conflict 19 24), (.branch 26 [(.conflict 20 26), (.conflict 19 26), (.conflict 3 26)]), (.conflict 5 19)]), (.conflict 12 24), (.conflict 3 24)])]), (.conflict 5 12)]), (.conflict 1 16)]), (.conflict 15 20), (.branch 25 [(.conflict 17 25), (.branch 8 [(.branch 3 [(.conflict 3 8), (.conflict 3 15), (.branch 18 [(.conflict 8 18), (.conflict 18 25), (.branch 21 [(.conflict 17 21), (.branch 10 [(.branch 4 [(.conflict 4 10), (.conflict 4 21), (.branch 14 [(.branch 1 [(.conflict 1 14), (.branch 13 [(.conflict 13 14), (.branch 0 [(.branch 6 [(.conflict 6 17), (.conflict 6 13), (.branch 22 [(.conflict 0 22), (.branch 7 [(.conflict 7 10), (.conflict 7 13), (.branch 9 [(.conflict 8 9), (.branch 24 [(.branch 19 [(.conflict 19 24), (.branch 23 [(.conflict 14 23), (.conflict 19 23), (.conflict 20 23)]), (.conflict 5 19)]), (.conflict 9 24), (.conflict 3 24)]), (.conflict 9 20)])]), (.conflict 6 22)])]), (.conflict 0 25), (.conflict 0 5)]), (.conflict 4 13)]), (.conflict 1 16)]), (.conflict 14 21), (.conflict 4 14)])]), (.conflict 10 21), (.conflict 3 10)]), (.conflict 18 21)])])]), (.conflict 8 25), (.conflict 8 16)]), (.conflict 20 25)])])]), (.branch 16 [(.conflict 16 17), (.branch 1 [(.branch 20 [(.conflict 1 20), (.branch 25 [(.conflict 17 25), (.conflict 20 25), (.branch 8 [(.branch 3 [(.conflict 3 8), (.branch 18 [(.conflict 8 18), (.branch 21 [(.conflict 17 21), (.conflict 18 21), (.branch 10 [(.branch 14 [(.conflict 1 14), (.branch 4 [(.conflict 4 10), (.conflict 4 14), (.conflict 4 21)]), (.conflict 14 21)]), (.conflict 3 10), (.conflict 10 21)])]), (.conflict 18 25)]), (.conflict 3 15)]), (.conflict 8 16), (.conflict 8 25)])]), (.conflict 15 20)]), (.conflict 1 16), (.conflict 1 5)]), (.conflict 15 16)])])]), (.branch 5 [(.branch 15 [(.branch 16 [(.conflict 15 16), (.conflict 16 17), (.branch 1 [(.conflict 1 5), (.branch 20 [(.conflict 15 20), (.conflict 1 20), (.branch 25 [(.branch 8 [(.conflict 8 25), (.branch 3 [(.conflict 3 15), (.conflict 3 8), (.branch 18 [(.conflict 18 25), (.conflict 8 18), (.branch 21 [(.branch 10 [(.conflict 10 21), (.branch 14 [(.conflict 14 21), (.conflict 1 14), (.branch 4 [(.conflict 4 21), (.conflict 4 10), (.conflict 4 14)])]), (.conflict 3 10)]), (.conflict 17 21), (.conflict 18 21)])])]), (.conflict 8 16)]), (.conflict 17 25), (.conflict 20 25)])]), (.conflict 1 16)])]), (.conflict 15 17), (.branch 16 [(.branch 20 [(.branch 25 [(.conflict 20 25), (.conflict 17 25), (.branch 8 [(.conflict 8 16), (.branch 3 [(.branch 18 [(.branch 21 [(.conflict 18 21), (.conflict 17 21), (.branch 10 [(.conflict 3 10), (.branch 4 [(.branch 14 [(.conflict 4 14), (.branch 1 [(.conflict 1 16), (.conflict 1 14), (.branch 13 [(.conflict 4 13), (.conflict 13 14), (.branch 0 [(.conflict 0 5), (.branch 6 [(.branch 22 [(.conflict 6 22), (.conflict 0 22), (.branch 7 [(.branch 9 [(.conflict 9 20), (.conflict 8 9), (.branch 24 [(.conflict 3 24), (.branch 19 [(.conflict 5 19), (.conflict 19 24), (.branch 23 [(.conflict 20 23), (.conflict 14 23), (.conflict 19 23)])]), (.conflict 9 24)])]), (.conflict 7 10), (.conflict 7 13)])]), (.conflict 6 17), (.conflict 6 13)]), (.conflict 0 25)])])]), (.conflict 14 21)]), (.conflict 4 10), (.conflict 4 21)]), (.conflict 10 21)])]), (.conflict 8 18), (.conflict 18 25)]), (.conflict 3 8), (.conflict 3 15)]), (.conflict 8 25)])]), (.branch 1 [(.conflict 1 16), (.conflict 1 20), (.branch 12 [(.conflict 5 12), (.conflict 12 20), (.branch 3 [(.branch 24 [(.conflict 3 24), (.branch 19 [(.conflict 5 19), (.conflict 19 24), (.branch 26 [(.conflict 3 26), (.conflict 20 26), (.conflict 19 26)])]), (.conflict 12 24)]), (.branch 8 [(.conflict 8 16), (.conflict 3 8), (.branch 24 [(.branch 9 [(.conflict 9 24), (.conflict 9 20), (.conflict 8 9)]), (.conflict 3 24), (.conflict 12 24)])]), (.conflict 3 15)])])]), (.conflict 15 20)]), (.conflict 16 17), (.conflict 15 16)])]), (.conflict 5 17), (.branch 15 [(.branch 16 [(.conflict 15 16), (.conflict 16 17), (.branch 20 [(.conflict 15 20), (.branch 1 [(.branch 12 [(.branch 3 [(.conflict 3 15), (.branch 8 [(.branch 24 [(.conflict 12 24), (.conflict 3 24), (.branch 9 [(.conflict 8 9), (.conflict 9 20), (.conflict 9 24)])]), (.conflict 3 8), (.conflict 8 16)]), (.branch 24 [(.conflict 12 24), (.branch 19 [(.branch 26 [(.conflict 19 26), (.conflict 20 26), (.conflict 3 26)]), (.conflict 19 24), (.conflict 5 19)]), (.conflict 3 24)])]), (.conflict 12 20), (.conflict 5 12)]), (.conflict 1 20), (.conflict 1 16)]), (.branch 25 [(.branch 8 [(.conflict 8 25), (.branch 3 [(.conflict 3 15), (.conflict 3 8), (.branch 18 [(.conflict 18 25), (.conflict 8 18), (.branch 21 [(.branch 10 [(.conflict 10 21), (.branch 4 [(.conflict 4 21), (.conflict 4 10), (.branch 14 [(.conflict 14 21), (.branch 1 [(.branch 13 [(.branch 0 [(.conflict 0 25), (.branch 6 [(.conflict 6 13), (.conflict 6 17), (.branch 22 [(.branch 7 [(.conflict 7 13), (.conflict 7 10), (.branch 9 [(.branch 24 [(.conflict 9 24), (.branch 19 [(.branch 23 [(.conflict 19 23), (.conflict 14 23), (.conflict 20 23)]), (.conflict 19 24), (.conflict 5 19)]), (.conflict 3 24)]), (.conflict 8 9), (.conflict 9 20)])]), (.conflict 0 22), (.conflict 6 22)])]), (.conflict 0 5)]), (.conflict 13 14), (.conflict 4 13)]), (.conflict 1 14), (.conflict 1 16)]), (.conflict 4 14)])]), (.conflict 3 10)]), (.conflict 17 21), (.conflict 18 21)])])]), (.conflict 8 16)]), (.conflict 17 25), (.conflict 20 25)])])]), (.conflict 15 17), (.branch 16 [(.branch 1 [(.conflict 1 16), (.branch 20 [(.branch 25 [(.conflict 20 25), (.conflict 17 25), (.branch 8 [(.conflict 8 16), (.branch 3 [(.branch 18 [(.branch 21 [(.conflict 18 21), (.conflict 17 21), (.branch 10 [(.conflict 3 10), (.branch 14 [(.branch 4 [(.conflict 4 14), (.conflict 4 10), (.conflict 4 21)]), (.conflict 1 14), (.conflict 14 21)]), (.conflict 10 21)])]), (.conflict 8 18), (.conflict 18 25)]), (.conflict 3 8), (.conflict 3 15)]), (.conflict 8 25)])]), (.conflict 1 20), (.conflict 15 20)]), (.conflict 1 5)]), (.conflict 16 17), (.conflict 15 16)])])]), (.branch 5 [(.branch 15 [(.branch 16 [(.conflict 15 16), (.branch 1 [(.conflict 1 5), (.conflict 1 16), (.branch 20 [(.conflict 15 20), (.branch 25 [(.branch 8 [(.conflict 8 25), (.conflict 8 16), (.branch 3 [(.conflict 3 15), (.branch 18 [(.conflict 18 25), (.branch 21 [(.branch 10 [(.conflict 10 21), (.conflict 3 10), (.branch 14 [(.conflict 14 21), (.branch 4 [(.conflict 4 21), (.conflict 4 14), (.conflict 4 10)]), (.conflict 1 14)])]), (.conflict 18 21), (.conflict 17 21)]), (.conflict 8 18)]), (.conflict 3 8)])]), (.conflict 20 25), (.conflict 17 25)]), (.conflict 1 20)])]), (.conflict 16 17)]), (.branch 16 [(.branch 20 [(.branch 25 [(.conflict 20 25), (.branch 8 [(.conflict 8 16), (.conflict 8 25), (.branch 3 [(.branch 18 [(.branch 21 [(.conflict 18 21), (.branch 10 [(.conflict 3 10), (.conflict 10 21), (.branch 4 [(.branch 14 [(.conflict 4 14), (.conflict 14 21), (.branch 1 [(.conflict 1 16), (.branch 13 [(.conflict 4 13), (.branch 0 [(.conflict 0 5), (.conflict 0 25), (.branch 6 [(.branch 22 [(.conflict 6 22), (.branch 7 [(.branch 9 [(.conflict 9 20), (.branch 24 [(.conflict 3 24), (.conflict 9 24), (.branch 19 [(.conflict 5 19), (.branch 23 [(.conflict 20 23), (.conflict 19 23), (.conflict 14 23)]), (.conflict 19 24)])]), (.conflict 8 9)]), (.conflict 7 13), (.conflict 7 10)]), (.conflict 0 22)]), (.conflict 6 13), (.conflict 6 17)])]), (.conflict 13 14)]), (.conflict 1 14)])]), (.conflict 4 21), (.conflict 4 10)])]), (.conflict 17 21)]), (.conflict 18 25), (.conflict 8 18)]), (.conflict 3 15), (.conflict 3 8)])]), (.conflict 17 25)]), (.conflict 15 20), (.branch 1 [(.conflict 1 16), (.branch 12 [(.conflict 5 12), (.branch 3 [(.branch 24 [(.conflict 3 24), (.conflict 12 24), (.branch 19 [(.conflict 5 19), (.branch 26 [(.conflict 3 26), (.conflict 19 26), (.conflict 20 26)]), (.conflict 19 24)])]), (.conflict 3 15), (.branch 8 [(.conflict 8 16), (.branch 24 [(.branch 9 [(.conflict 9 24), (.conflict 8 9), (.conflict 9 20)]), (.conflict 12 24), (.conflict 3 24)]), (.conflict 3 8)])]), (.conflict 12 20)]), (.conflict 1 20)])]), (.conflict 15 16), (.conflict 16 17)]), (.conflict 15 17)]), (.branch 15 [(.branch 16 [(.conflict 15 16), (.branch 20 [(.conflict 15 20), (.branch 25 [(.branch 8 [(.conflict 8 25), (.conflict 8 16), (.branch 3 [(.conflict 3 15), (.branch 18 [(.conflict 18 25), (.branch 21 [(.branch 10 [(.conflict 10 21), (.conflict 3 10), (.branch 4 [(.conflict 4 21), (.branch 14 [(.conflict 14 21), (.conflict 4 14), (.branch 1 [(.branch 13 [(.branch 0 [(.conflict 0 25), (.conflict 0 5), (.branch 6 [(.conflict 6 13), (.branch 22 [(.branch 7 [(.conflict 7 13), (.branch 9 [(.branch 24 [(.conflict 9 24), (.conflict 3 24), (.branch 19 [(.branch 23 [(.conflict 19 23), (.conflict 20 23), (.conflict 14 23)]), (.conflict 5 19), (.conflict 19 24)])]), (.conflict 9 20), (.conflict 8 9)]), (.conflict 7 10)]), (.conflict 6 22), (.conflict 0 22)]), (.conflict 6 17)])]), (.conflict 4 13), (.conflict 13 14)]), (.conflict 1 16), (.conflict 1 14)])]), (.conflict 4 10)])]), (.conflict 18 21), (.conflict 17 21)]), (.conflict 8 18)]), (.conflict 3 8)])]), (.conflict 20 25), (.conflict 17 25)]), (.branch 1 [(.branch 12 [(.branch 3 [(.conflict 3 15), (.branch 24 [(.conflict 12 24), (.conflict 3 24), (.branch 19 [(.branch 26 [(.conflict 19 26), (.conflict 3 26), (.conflict 20 26)]), (.conflict 5 19), (.conflict 19 24)])]), (.branch 8 [(.branch 24 [(.conflict 12 24), (.branch 9 [(.conflict 8 9), (.conflict 9 24), (.conflict 9 20)]), (.conflict 3 24)]), (.conflict 8 16), (.conflict 3 8)])]), (.conflict 5 12), (.conflict 12 20)]), (.conflict 1 16), (.conflict 1 20)])]), (.conflict 16 17)]), (.branch 16 [(.branch 1 [(.conflict 1 16), (.conflict 1 5), (.branch 20 [(.branch 25 [(.conflict 20 25), (.branch 8 [(.conflict 8 16), (.conflict 8 25), (.branch 3 [(.branch 18 [(.branch 21 [(.conflict 18 21), (.branch 10 [(.conflict 3 10), (.conflict 10 21), (.branch 14 [(.branch 4 [(.conflict 4 14), (.conflict 4 21), (.conflict 4 10)]), (.conflict 14 21), (.conflict 1 14)])]), (.conflict 17 21)]), (.conflict 18 25), (.conflict 8 18)]), (.conflict 3 15), (.conflict 3 8)])]), (.conflict 17 25)]), (.conflict 15 20), (.conflict 1 20)])]), (.conflict 15 16), (.conflict 16 17)]), (.conflict 15 17)]), (.conflict 5 17)])])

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

end PEqualNP.Outside.L_lib_27315

theorem PEqualNP.Outside.L_lib_27315 :
    ∀ (E : List (ℕ × ℕ)),
      E = [(0, 5), (0, 22), (0, 25), (1, 5), (1, 14), (1, 16), (1, 20), (2, 15), (2, 24), (3, 8), (3, 10), (3, 15), (3, 24), (3, 26), (4, 10), (4, 13), (4, 14), (4, 21), (5, 12), (5, 17), (5, 19), (6, 13), (6, 17), (6, 22), (7, 10), (7, 13), (7, 22), (8, 9), (8, 16), (8, 18), (8, 25), (9, 20), (9, 24), (10, 11), (10, 21), (11, 17), (11, 22), (12, 20), (12, 24), (13, 14), (14, 21), (14, 23), (15, 16), (15, 17), (15, 20), (16, 17), (17, 21), (17, 25), (18, 21), (18, 25), (18, 26), (19, 23), (19, 24), (19, 26), (20, 23), (20, 25), (20, 26)] →
      ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 :=
  PEqualNP.Outside.L_lib_27315.main_aux
