import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25860

def Cl0 : List (List ℕ) := [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]]

def Cp : List (List ℕ) := [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [13, 14, 16], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 28, 16], [20, 23, 12], [18, 28, 17], [30, 32, 35], [31, 32, 34], [31, 36, 35], [39, 36, 34], [1, 2, 38], [0, 3, 30]]

def fArr : List ℕ := [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 14, 18, 14, 16, 14, 12]

def fMap (v : ℕ) : ℕ := fArr.getD v 0

def wits : List (List Bool) := [[false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false], [false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false], [false, false, true, true, true, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false], [false, false, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false], [false, false, true, false, true, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, true, true, true, false, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false], [false, false, true, false, true, false, false, false, false, true, true, false, true, false, true, false, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false], [false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, false], [false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, true, true], [false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false]]

def witA (c v : ℕ) : Bool := (wits.getD c []).getD v false

def litVal (A : ℕ → Bool) (l : ℕ) : Bool :=
  A (l / 2) != (l % 2 == 1)

def naeB (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Bool :=
  let cl := F.getD c []
  (List.range cl.length).any (fun p =>
    (List.range cl.length).any (fun q =>
      litVal A (cl.getD p 0) != litVal A (cl.getD q 0)))

def imgF (l : ℕ) : ℕ :=
  2 * (fMap (l / 2) / 2) + (fMap (l / 2) % 2 + l % 2) % 2

def memB (xs : List ℕ) (v : ℕ) : Bool :=
  xs.any (fun x => x == v)

def allLitEq (cl : List ℕ) (vt vf : List ℕ) (target : Bool) : Bool :=
  cl.all (fun l =>
    let v := l / 2
    let neg := (l % 2 == 1)
    let need := (target != neg)
    if need then memB vt v else memB vf v)

def clauseDead (c : ℕ) (vt vf : List ℕ) : Bool :=
  (c < Cp.length) && (allLitEq (Cp.getD c []) vt vf false || allLitEq (Cp.getD c []) vt vf true)

inductive RTree where
  | conflict (c : ℕ) : RTree
  | unit (c v : ℕ) (b : Bool) (next : RTree) : RTree
  | branch (v : ℕ) (t0 t1 : RTree) : RTree

def chkTree : RTree → List ℕ → List ℕ → Bool
  | .conflict c, vt, vf => clauseDead c vt vf
  | .unit c v b next, vt, vf =>
      let vt' := if b then vt else v :: vt
      let vf' := if b then v :: vf else vf
      let vt2 := if b then v :: vt else vt
      let vf2 := if b then vf else v :: vf
      clauseDead c vt' vf' && chkTree next vt2 vf2
  | .branch v t0 t1, vt, vf =>
      chkTree t0 vt (v :: vf) && chkTree t1 (v :: vt) vf

def refTree : RTree := (.branch 0 (.branch 1 (.unit 0 2 true (.unit 2 5 false (.branch 3 (.unit 1 4 true (.unit 7 12 true (.unit 9 13 false (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 8 11 true (.conflict 12)) (.unit 6 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 8 11 true (.conflict 10)) (.unit 6 11 false (.conflict 12)))))))))) (.unit 3 4 false (.unit 7 12 false (.unit 9 13 true (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 6 11 true (.conflict 12)) (.unit 8 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 6 11 true (.conflict 10)) (.unit 8 11 false (.conflict 12))))))))))))) (.unit 18 19 false (.unit 19 15 true (.branch 3 (.branch 4 (.unit 1 2 false (.unit 3 5 false (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 12 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17)))))) (.unit 10 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17))))))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 10 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17)))))) (.unit 12 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17))))))))))))) (.unit 7 12 true (.unit 9 13 false (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 8 11 true (.conflict 12)) (.unit 6 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 8 11 true (.conflict 10)) (.unit 6 11 false (.conflict 12)))))))))) (.branch 4 (.unit 7 12 false (.unit 9 13 true (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 6 11 true (.conflict 12)) (.unit 8 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 6 11 true (.conflict 10)) (.unit 8 11 false (.conflict 12))))))))) (.unit 1 2 true (.unit 3 5 true (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 12 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17)))))) (.unit 10 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17))))))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 10 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17)))))) (.unit 12 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 14 16 false (.conflict 15)) (.unit 16 18 true (.conflict 17)))))))))))))))))) (.branch 1 (.unit 18 19 true (.unit 19 15 false (.branch 3 (.branch 4 (.unit 1 2 false (.unit 3 5 false (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 12 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15)))))) (.unit 10 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15))))))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 10 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15)))))) (.unit 12 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15))))))))))))) (.unit 7 12 true (.unit 9 13 false (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 8 11 true (.conflict 12)) (.unit 6 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 8 11 true (.conflict 10)) (.unit 6 11 false (.conflict 12)))))))))) (.branch 4 (.unit 7 12 false (.unit 9 13 true (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 6 11 true (.conflict 12)) (.unit 8 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 6 11 true (.conflict 10)) (.unit 8 11 false (.conflict 12))))))))) (.unit 1 2 true (.unit 3 5 true (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 12 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15)))))) (.unit 10 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15))))))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 10 11 false (.unit 6 12 true (.unit 8 13 true (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15)))))) (.unit 12 11 true (.unit 6 12 false (.unit 8 13 false (.branch 17 (.unit 16 18 false (.conflict 17)) (.unit 14 16 true (.conflict 15))))))))))))))))) (.unit 0 2 false (.unit 2 5 true (.branch 3 (.unit 3 4 true (.unit 7 12 true (.unit 9 13 false (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 8 11 true (.conflict 12)) (.unit 6 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 8 11 true (.conflict 10)) (.unit 6 11 false (.conflict 12)))))))))) (.unit 1 4 false (.unit 7 12 false (.unit 9 13 true (.branch 8 (.branch 9 (.unit 5 7 false (.unit 4 6 false (.branch 10 (.unit 6 11 true (.conflict 12)) (.unit 8 11 false (.conflict 10))))) (.unit 11 14 true (.conflict 13))) (.branch 9 (.unit 11 14 false (.conflict 13)) (.unit 5 7 true (.unit 4 6 true (.branch 10 (.unit 6 11 true (.conflict 10)) (.unit 8 11 false (.conflict 12)))))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_tree : chkTree refTree [] [] = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_sq1 :
    (List.range Cp.length).all (fun c =>
      let cl := Cp.getD c []
      (List.range cl.length).all (fun p => cl.getD p 0 / 2 < Cp.length)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_sq2 :
    (List.range Cp.length).all (fun v =>
      (List.range Cp.length).any (fun c =>
        let cl := Cp.getD c []
        (List.range cl.length).any (fun p => cl.getD p 0 / 2 == v))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_onto :
    (List.range Cp.length).all (fun c =>
      (List.range Cl0.length).any (fun d => (Cp.getD c []).map imgF == Cl0.getD d [])) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h_minl :
    (List.range Cp.length).all (fun c =>
      (List.range Cp.length).all (fun d => (d == c) || naeB Cp (witA c) d)) = true := by
  decide +kernel

theorem h_len : Cp.length ≤ 32 := by decide

def Agrees (A : ℕ → Bool) (vt vf : List ℕ) : Prop :=
  (∀ v, memB vt v = true → A v = true) ∧ (∀ v, memB vf v = true → A v = false)

theorem agrees_cons_t {A : ℕ → Bool} {vt vf : List ℕ} {v : ℕ} (hA : Agrees A vt vf) (hv : A v = true) :
    Agrees A (v :: vt) vf := by
  refine ⟨fun u hu => ?_, hA.2⟩
  simp only [memB, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hu
  cases hu with
  | inl heq => subst heq; exact hv
  | inr htail => exact hA.1 u htail

theorem agrees_cons_f {A : ℕ → Bool} {vt vf : List ℕ} {v : ℕ} (hA : Agrees A vt vf) (hv : A v = false) :
    Agrees A vt (v :: vf) := by
  refine ⟨hA.1, fun u hu => ?_⟩
  simp only [memB, List.any_cons, Bool.or_eq_true, beq_iff_eq] at hu
  cases hu with
  | inl heq => subst heq; exact hv
  | inr htail => exact hA.2 u htail

theorem allLitEq_sound {cl : List ℕ} {vt vf : List ℕ} {target : Bool} {A : ℕ → Bool}
    (hA : Agrees A vt vf) (h : allLitEq cl vt vf target = true) :
    ∀ p, p < cl.length → litVal A (cl.getD p 0) = target := by
  intro p hp
  unfold allLitEq at h
  rw [List.all_eq_true] at h
  have hmem : cl.getD p 0 ∈ cl := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
    exact List.getElem_mem hp
  have h1 := h (cl.getD p 0) hmem
  dsimp only at h1
  unfold litVal
  generalize cl.getD p 0 = l at h1 ⊢
  cases hneg : (l % 2 == 1) <;> cases target
  · simp [hneg] at h1 ⊢; exact hA.2 _ h1
  · simp [hneg] at h1 ⊢; exact hA.1 _ h1
  · simp [hneg] at h1 ⊢; exact hA.1 _ h1
  · simp [hneg] at h1 ⊢; exact hA.2 _ h1

theorem clauseDead_sound {c : ℕ} {vt vf : List ℕ} {A : ℕ → Bool}
    (hA : Agrees A vt vf) (hd : clauseDead c vt vf = true)
    (hsat : ∀ c', c' < Cp.length → ∃ p, p < (Cp.getD c' []).length ∧ ∃ q, q < (Cp.getD c' []).length ∧
      litVal A ((Cp.getD c' []).getD p 0) ≠ litVal A ((Cp.getD c' []).getD q 0)) : False := by
  unfold clauseDead at hd
  rw [Bool.and_eq_true, Bool.or_eq_true] at hd
  have hc : c < Cp.length := of_decide_eq_true hd.1
  let ⟨p, hp, q, hq, hne⟩ := hsat c hc
  cases hd.2 with
  | inl h0 =>
    have ep := allLitEq_sound hA h0 p hp
    have eq_ := allLitEq_sound hA h0 q hq
    exact hne (ep.trans eq_.symm)
  | inr h1 =>
    have ep := allLitEq_sound hA h1 p hp
    have eq_ := allLitEq_sound hA h1 q hq
    exact hne (ep.trans eq_.symm)

theorem chkTree_sound : ∀ (t : RTree) (vt vf : List ℕ) (A : ℕ → Bool),
    Agrees A vt vf → chkTree t vt vf = true →
    (∀ c', c' < Cp.length → ∃ p, p < (Cp.getD c' []).length ∧ ∃ q, q < (Cp.getD c' []).length ∧
      litVal A ((Cp.getD c' []).getD p 0) ≠ litVal A ((Cp.getD c' []).getD q 0)) → False
  | .conflict c, vt, vf, A, hA, hchk, hsat => clauseDead_sound hA hchk hsat
  | .unit c v b next, vt, vf, A, hA, hchk, hsat => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      cases hb : b <;> cases hv : A v
      · exact chkTree_sound next vt (v :: vf) A (agrees_cons_f hA hv) (by simpa [hb] using hchk.2) hsat
      · exact clauseDead_sound (agrees_cons_t hA hv) (by simpa [hb] using hchk.1) hsat
      · exact clauseDead_sound (agrees_cons_f hA hv) (by simpa [hb] using hchk.1) hsat
      · exact chkTree_sound next (v :: vt) vf A (agrees_cons_t hA hv) (by simpa [hb] using hchk.2) hsat
  | .branch v t0 t1, vt, vf, A, hA, hchk, hsat => by
      simp only [chkTree, Bool.and_eq_true] at hchk
      cases hv : A v
      · exact chkTree_sound t0 vt (v :: vf) A (agrees_cons_f hA hv) hchk.1 hsat
      · exact chkTree_sound t1 (v :: vt) vf A (agrees_cons_t hA hv) hchk.2 hsat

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
      let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
      let minl : List (List ℕ) → Prop := fun F =>
        ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
      let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
      let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
        ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
      let sq : List (List ℕ) → Prop := fun F =>
        (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
        (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
      let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
      ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 32 := by
  intro Cl hCl
  subst hCl
  refine ⟨Cp, fMap, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, h_len⟩
  · intro c hc p hp
    have h1 := List.all_eq_true.mp h_sq1 c (List.mem_range.mpr hc)
    have h2 := List.all_eq_true.mp h1 p (List.mem_range.mpr hp)
    exact of_decide_eq_true h2
  · intro v hv
    have h1 := List.all_eq_true.mp h_sq2 v (List.mem_range.mpr hv)
    let ⟨c, hc, h2⟩ := List.any_eq_true.mp h1
    let ⟨p, hp, h3⟩ := List.any_eq_true.mp h2
    exact ⟨c, List.mem_range.mp hc, p, List.mem_range.mp hp, of_decide_eq_true h3⟩
  · intro hEx
    let ⟨A, hA⟩ := hEx
    exact chkTree_sound refTree [] [] A ⟨fun _ h => by simp [memB] at h, fun _ h => by simp [memB] at h⟩ h_tree hA
  · intro c hc
    refine ⟨witA c, fun d hd hdc => ?_⟩
    have h1 := List.all_eq_true.mp h_minl c (List.mem_range.mpr hc)
    have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr hd)
    rw [Bool.or_eq_true] at h2
    cases h2 with
    | inl heq => exact absurd (of_decide_eq_true heq) hdc
    | inr hnae => exact naeB_sound hnae
  · intro c hc
    have h1 := List.all_eq_true.mp h_onto c (List.mem_range.mpr hc)
    let ⟨d, hd, h2⟩ := List.any_eq_true.mp h1
    exact ⟨d, List.mem_range.mp hd, beq_iff_eq.mp h2⟩

end PEqualNP.Outside.L_lib_25860

theorem PEqualNP.Outside.L_lib_25860 :
    ∀ (Cl : List (List ℕ)),
      Cl = [[0, 2, 4], [5, 6, 8], [1, 3, 10], [11, 6, 8], [1, 2, 12], [13, 14, 16], [0, 3, 18], [19, 14, 17], [20, 22, 24], [25, 7, 8], [20, 22, 26], [27, 6, 9], [21, 22, 18], [19, 14, 16], [20, 23, 12], [18, 14, 17]] →
      let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
        ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
          (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
          (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
      let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
      let minl : List (List ℕ) → Prop := fun F =>
        ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
      let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
      let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
        ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
      let sq : List (List ℕ) → Prop := fun F =>
        (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
        (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
      let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
      ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 32 :=
  PEqualNP.Outside.L_lib_25860.main_aux
