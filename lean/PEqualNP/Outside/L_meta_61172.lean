import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_meta_61172_aux

def fwStep {P : Type*} (D : P → P → Nat) (k : P) : P → P → Nat :=
  fun i j => min (D i j) (D i k + D k j)

def fw {P : Type*} (l : List P) (D0 : P → P → Nat) : P → P → Nat :=
  l.foldl fwStep D0

lemma fw_le_init {P : Type*} (l : List P) (D0 : P → P → Nat) (i j : P) :
    fw l D0 i j ≤ D0 i j := by
  induction l generalizing D0 with
  | nil => exact Nat.le_refl _
  | cons k t ih =>
    exact Nat.le_trans (ih (fwStep D0 k)) (Nat.min_le_left _ _)

lemma fw_mono {P : Type*} (l : List P) {D0 D1 : P → P → Nat}
    (h : ∀ i j, D0 i j ≤ D1 i j) (i j : P) :
    fw l D0 i j ≤ fw l D1 i j := by
  induction l generalizing D0 D1 with
  | nil => exact h i j
  | cons k t ih =>
    apply ih
    intro a b
    dsimp [fwStep]
    have h1 := h a b
    have h2 := h a k
    have h3 := h k b
    omega

lemma fw_diag_zero {P : Type*} (l : List P) (D0 : P → P → Nat)
    (h0 : ∀ i, D0 i i = 0) (i : P) : fw l D0 i i = 0 := by
  have hle := fw_le_init l D0 i i
  rw [h0 i] at hle
  omega

lemma fw_symm {P : Type*} (l : List P) (D0 : P → P → Nat)
    (hs : ∀ i j, D0 i j = D0 j i) (i j : P) :
    fw l D0 i j = fw l D0 j i := by
  induction l generalizing D0 with
  | nil => exact hs i j
  | cons k t ih =>
    apply ih
    intro a b
    dsimp [fwStep]
    rw [hs a b, hs a k, hs k b, Nat.add_comm]

lemma fw_tri_aux {P : Type*} (l : List P) (D0 : P → P → Nat)
    (h0 : ∀ i, D0 i i = 0) (S : P → Prop)
    (hS : ∀ m, S m → ∀ a b, D0 a b ≤ D0 a m + D0 m b) :
    ∀ m, (S m ∨ m ∈ l) → ∀ a b, fw l D0 a b ≤ fw l D0 a m + fw l D0 m b := by
  induction l generalizing D0 S with
  | nil =>
    intro m hm a b
    rcases hm with hSm | hmem
    · exact hS m hSm a b
    · cases hmem
  | cons k t ih =>
    have h0' : ∀ i, fwStep D0 k i i = 0 := by
      intro i
      dsimp [fwStep]
      have := h0 i
      omega
    have hS' : ∀ m, (S m ∨ m = k) → ∀ a b,
        fwStep D0 k a b ≤ fwStep D0 k a m + fwStep D0 k m b := by
      intro m hm a b
      dsimp [fwStep]
      rcases hm with hSm | rfl
      · have h1 := hS m hSm a b
        have h2 := hS m hSm a k
        have h3 := hS m hSm k b
        omega
      · have hk := h0 m
        omega
    intro m hm a b
    apply ih (fwStep D0 k) h0' (fun x => S x ∨ x = k) hS' m
    rcases hm with hSm | hmem
    · exact Or.inl (Or.inl hSm)
    · rcases List.mem_cons.mp hmem with rfl | ht
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ht

lemma fw_tri_finRange {p : Nat} (D0 : Fin (p + 1) → Fin (p + 1) → Nat)
    (h0 : ∀ i, D0 i i = 0) (a b c : Fin (p + 1)) :
    fw (List.finRange (p + 1)) D0 a c ≤
      fw (List.finRange (p + 1)) D0 a b + fw (List.finRange (p + 1)) D0 b c :=
  fw_tri_aux (List.finRange (p + 1)) D0 h0 (fun _ => False) (fun _ h => False.elim h)
    b (Or.inr (List.mem_finRange b)) a c

lemma fw_ge_of_tri {P : Type*} (l : List P) (D0 f : P → P → Nat)
    (hle : ∀ i j, f i j ≤ D0 i j)
    (htri : ∀ i j k, f i j ≤ f i k + f k j) (i j : P) :
    f i j ≤ fw l D0 i j := by
  induction l generalizing D0 with
  | nil => exact hle i j
  | cons k t ih =>
    apply ih
    intro a b
    dsimp [fwStep]
    have h1 := hle a b
    have h2 := hle a k
    have h3 := hle k b
    have h4 := htri a b k
    omega

def wCost {P : Type*} {E : SimpleGraph P} (cost : P → P → Nat) :
    ∀ {a b : P}, E.Walk a b → Nat
  | _, _, .nil => 0
  | a, _, .cons (v := c) _ w => cost a c + wCost cost w

lemma wCost_append {P : Type*} {E : SimpleGraph P} (cost : P → P → Nat)
    {a b c : P} (w1 : E.Walk a b) (w2 : E.Walk b c) :
    wCost cost (w1.append w2) = wCost cost w1 + wCost cost w2 := by
  induction w1 with
  | nil => simp [wCost]
  | cons h w ih => simp [wCost, ih, Nat.add_assoc]

lemma fw_exists_walk {P : Type*} {E : SimpleGraph P} (cost : P → P → Nat)
    (cap : Nat) (l : List P) (D0 : P → P → Nat)
    (h0 : ∀ i j, D0 i j < cap → ∃ w : E.Walk i j, wCost cost w = D0 i j) :
    ∀ i j, fw l D0 i j < cap → ∃ w : E.Walk i j, wCost cost w = fw l D0 i j := by
  induction l generalizing D0 with
  | nil => exact h0
  | cons k t ih =>
    apply ih
    intro a b hlt
    dsimp [fwStep] at hlt ⊢
    by_cases hle : D0 a b ≤ D0 a k + D0 k b
    · rw [Nat.min_eq_left hle] at hlt ⊢
      exact h0 a b hlt
    · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at hlt ⊢
      obtain ⟨w1, hw1⟩ := h0 a k (by omega)
      obtain ⟨w2, hw2⟩ := h0 k b (by omega)
      exact ⟨w1.append w2, by rw [wCost_append, hw1, hw2]⟩

lemma lip_walk {P : Type*} {E : SimpleGraph P} (cost : P → P → Nat)
    (h : P → Int) (hLip : ∀ a b, E.Adj a b → |h a - h b| ≤ (cost a b : Int))
    {a b : P} (w : E.Walk a b) :
    |h a - h b| ≤ (wCost cost w : Int) := by
  induction w with
  | nil => simp [wCost]
  | cons hAdj w ih =>
    rename_i u v z
    have h1 := hLip u v hAdj
    dsimp [wCost]
    have htri : |h u - h z| ≤ |h u - h v| + |h v - h z| := by
      have := abs_add_le (h u - h v) (h v - h z)
      simpa [sub_add_sub_cancel] using this
    linarith

lemma tri_le_wCost {P : Type*} {E : SimpleGraph P} (cost : P → P → Nat)
    (D : P → P → Nat)
    (h0 : ∀ a, D a a = 0)
    (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hadj : ∀ a b, E.Adj a b → D a b ≤ cost a b)
    {a b : P} (w : E.Walk a b) :
    D a b ≤ wCost cost w := by
  induction w with
  | nil => simp [wCost, h0]
  | cons hAdj w ih =>
    rename_i u v z
    have h1 := hadj u v hAdj
    have h2 := htri u v z
    dsimp [wCost]
    omega

lemma walk_exists_crossing {P : Type*} {E : SimpleGraph P} (cost : P → P → Nat)
    (D : P → P → Nat)
    (h0 : ∀ a, D a a = 0)
    (hsymm : ∀ a b, D a b = D b a)
    (htri : ∀ a b c, D a c ≤ D a b + D b c)
    (hadj : ∀ a b, E.Adj a b → D a b ≤ cost a b)
    (i : P)
    {u j : P} (w : E.Walk u j)
    (hpos : 0 < D i j)
    (hprim : ∀ k : P, 0 < D i k → 0 < D k j → D i j < D i k + D k j)
    (hiu : D i u = 0) (hw : wCost cost w ≤ D i j) :
    ∃ a b : P, D i a = 0 ∧ D j b = 0 ∧ E.Adj a b ∧ cost a b = D i j := by
  induction w with
  | nil =>
    omega
  | cons hAdj w' ih =>
    rename_i a b j'
    dsimp [wCost] at hw
    by_cases hib : D i b = 0
    · exact ih hpos hprim hib (by omega)
    · have hib_pos : 0 < D i b := Nat.pos_of_ne_zero hib
      have h1 : D i b ≤ cost a b := by
        have ht := htri i a b
        have he := hadj a b hAdj
        omega
      have h2 : D b j' ≤ wCost cost w' := tri_le_wCost cost D h0 htri hadj w'
      have hbj : D b j' = 0 := by
        by_contra hne
        have hbj_pos : 0 < D b j' := Nat.pos_of_ne_zero hne
        have hlt := hprim b hib_pos hbj_pos
        omega
      have hjb : D j' b = 0 := by rw [hsymm]; exact hbj
      have hcost_ge : D i j' ≤ cost a b := by
        have t1 := htri i a j'
        have t2 := htri a b j'
        have he := hadj a b hAdj
        omega
      exact ⟨a, b, hiu, hjb, hAdj, by omega⟩

lemma walk_side_parity {V : Type*} {G : SimpleGraph V} (side : V → Bool)
    (hBip : ∀ x y, G.Adj x y → side x ≠ side y)
    {x y : V} (w : G.Walk x y) :
    w.length % 2 = 0 ↔ side x = side y := by
  induction w with
  | nil => simp
  | cons hAdj w' ih =>
    rename_i a b c
    have hab := hBip a b hAdj
    cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> simp_all <;> omega

lemma walk_abs_sub_le {V : Type*} {G : SimpleGraph V} (H : V → Int)
    (hH : ∀ x y, G.Adj x y → |H x - H y| = 1)
    {x y : V} (w : G.Walk x y) :
    |H x - H y| ≤ (w.length : Int) := by
  induction w with
  | nil => simp
  | cons hAdj w' ih =>
    rename_i a b c
    have h1 := hH a b hAdj
    have htri : |H a - H c| ≤ |H a - H b| + |H b - H c| := by
      have := abs_add_le (H a - H b) (H b - H c)
      simpa [sub_add_sub_cancel] using this
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

lemma dist_lt_n {n : Nat} {G : SimpleGraph (Fin n)} (hConn : G.Connected)
    (x y : Fin n) : G.dist x y < n := by
  obtain ⟨w⟩ := hConn x y
  let p := w.toPath
  have hle : G.dist x y ≤ p.1.length := SimpleGraph.dist_le p.1
  have hnodup : p.1.support.Nodup := p.2.support_nodup
  have hcard : p.1.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
  omega

lemma dist_parity {V : Type*} {G : SimpleGraph V} (hConn : G.Connected)
    (side : V → Bool) (hBip : ∀ x y, G.Adj x y → side x ≠ side y)
    {u x : V} (hu : side u = false) :
    (G.dist u x : Int) % 2 = if side x then 1 else 0 := by
  obtain ⟨w, hw⟩ := (hConn u x).exists_walk_length_eq_dist
  have hp := walk_side_parity side hBip w
  rw [hw, hu] at hp
  cases hx : side x <;> simp_all <;> omega

lemma dist_adj_le {V : Type*} {G : SimpleGraph V} (hConn : G.Connected)
    {u x y : V} (hAdj : G.Adj x y) :
    G.dist u y ≤ G.dist u x + 1 := by
  obtain ⟨w, hw⟩ := (hConn u x).exists_walk_length_eq_dist
  have hle : G.dist u y ≤ (w.append (.cons hAdj .nil)).length := SimpleGraph.dist_le _
  simp [SimpleGraph.Walk.length_append, hw] at hle
  exact hle

lemma height_extension_iff {n p : Nat} (G : SimpleGraph (Fin n))
    (side : Fin n → Bool) (tip : Fin (p + 1) → Fin n)
    (hConn : G.Connected)
    (hBip : ∀ x y, G.Adj x y → side x ≠ side y)
    (hTip : ∀ i, side (tip i) = false)
    (h : Fin (p + 1) → Int) :
    (∃ H : Fin n → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
      (∀ i, H (tip i) = 6 * h i)) ↔
      ∀ i j : Fin (p + 1), |h i - h j| ≤ ((G.dist (tip i) (tip j) / 6 : Nat) : Int) := by
  constructor
  · rintro ⟨H, hH, hHtip⟩ i j
    obtain ⟨w, hw⟩ := (hConn (tip i) (tip j)).exists_walk_length_eq_dist
    have hle := walk_abs_sub_le H hH w
    rw [hHtip i, hHtip j, hw] at hle
    rw [abs_le] at hle ⊢
    omega
  · intro hLip
    have hne : (Finset.univ : Finset (Fin (p + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let H : Fin n → Int := fun x =>
      Finset.univ.inf' hne (fun i => 6 * h i + (G.dist (tip i) x : Int))
    refine ⟨H, ?_, ?_⟩
    · intro x y hAdj
      have hyx : H y - 1 ≤ H x := by
        apply Finset.le_inf'
        intro i _
        have h1 : H y ≤ 6 * h i + (G.dist (tip i) y : Int) :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have h2 : G.dist (tip i) y ≤ G.dist (tip i) x + 1 := dist_adj_le hConn hAdj
        omega
      have hxy : H x - 1 ≤ H y := by
        apply Finset.le_inf'
        intro i _
        have h1 : H x ≤ 6 * h i + (G.dist (tip i) x : Int) :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have h2 : G.dist (tip i) x ≤ G.dist (tip i) y + 1 := dist_adj_le hConn hAdj.symm
        omega
      obtain ⟨ix, _, hix⟩ := Finset.exists_mem_eq_inf' hne (fun i => 6 * h i + (G.dist (tip i) x : Int))
      obtain ⟨iy, _, hiy⟩ := Finset.exists_mem_eq_inf' hne (fun i => 6 * h i + (G.dist (tip i) y : Int))
      have hpx : H x % 2 = if side x then 1 else 0 := by
        have hp := dist_parity hConn side hBip (hTip ix) (x := x)
        have : H x = 6 * h ix + (G.dist (tip ix) x : Int) := hix
        omega
      have hpy : H y % 2 = if side y then 1 else 0 := by
        have hp := dist_parity hConn side hBip (hTip iy) (x := y)
        have : H y = 6 * h iy + (G.dist (tip iy) y : Int) := hiy
        omega
      have hne_side := hBip x y hAdj
      cases hsx : side x <;> cases hsy : side y <;> simp_all
      · have hdiff : H x ≠ H y := by omega
        rw [abs_eq (by norm_num : (0 : Int) ≤ 1)]
        omega
      · have hdiff : H x ≠ H y := by omega
        rw [abs_eq (by norm_num : (0 : Int) ≤ 1)]
        omega
    · intro j
      apply le_antisymm
      · have hle : H (tip j) ≤ 6 * h j + (G.dist (tip j) (tip j) : Int) :=
          Finset.inf'_le _ (Finset.mem_univ j)
        simp only [SimpleGraph.dist_self, Nat.cast_zero, add_zero] at hle
        exact hle
      · apply Finset.le_inf'
        intro i _
        have hl := hLip i j
        have h1 : h j - h i ≤ ((G.dist (tip i) (tip j) / 6 : Nat) : Int) := by
          have := le_abs_self (h j - h i)
          rw [abs_sub_comm] at this
          linarith
        omega

end PEqualNP.Outside.L_meta_61172_aux

theorem PEqualNP.Outside.L_meta_61172 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n p : Nat,
  let V := Fin n
  let P := Fin (p+1)
  ∀ (G : SimpleGraph V) (side : V → Bool) (tip : P → V),
    G.Connected → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let cost := fun i j : P => G.dist (tip i) (tip j) / 6
    let close := fun (E : SimpleGraph P) =>
      (List.finRange (p+1)).foldl
        (fun (D : P → P → Nat) k => fun i j => min (D i j) (D i k + D k j))
        (fun i j => if i = j then 0 else if E.Adj i j then cost i j else n+1)
    let D := close ⊤
    let primitive := fun i j : P => 0 < D i j ∧ ∀ k : P,
      0 < D i k → 0 < D k j → D i j < D i k + D k j
    ∀ E : SimpleGraph P,
      ((∀ h : P → Int,
        (∃ H : V → Int, (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
          (∀ i, H (tip i) = 6*h i)) ↔
          ∀ i j, E.Adj i j → |h i-h j| ≤ (cost i j : Int)) ↔
       ((∀ i j, D i j = 0 → close E i j = 0) ∧
        (∀ i j, primitive i j → ∃ a b : P,
          D i a = 0 ∧ D j b = 0 ∧ E.Adj a b ∧ cost a b = D i j)))) := by
  classical
  intro n p V P G side tip hConn hBip hTip cost close D primitive E
  have hcost_symm : ∀ i j : P, cost i j = cost j i := by
    intro i j
    dsimp [cost]
    rw [SimpleGraph.dist_comm]
  have hcost_lt : ∀ i j : P, cost i j < n + 1 := by
    intro i j
    dsimp [cost]
    have hlt := PEqualNP.Outside.L_meta_61172_aux.dist_lt_n hConn (tip i) (tip j)
    omega
  let init : SimpleGraph P → P → P → Nat := fun E' i j =>
    if i = j then 0 else if E'.Adj i j then cost i j else n + 1
  have hclose_eq : ∀ E' : SimpleGraph P, close E' =
      PEqualNP.Outside.L_meta_61172_aux.fw (List.finRange (p + 1)) (init E') := by
    intro E'
    dsimp [close, PEqualNP.Outside.L_meta_61172_aux.fw, PEqualNP.Outside.L_meta_61172_aux.fwStep]
    congr 1
    funext i j
    dsimp [init]
    by_cases h1 : i = j
    · simp [h1]
    · by_cases h2 : E'.Adj i j <;> simp [h1, h2]
  have hinit_zero : ∀ E' i, init E' i i = 0 := by
    intro E' i; simp [init]
  have hinit_symm : ∀ E' i j, init E' i j = init E' j i := by
    intro E' i j
    dsimp [init]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      by_cases hadj : E'.Adj i j
      · have hadj' : E'.Adj j i := hadj.symm
        simp only [hadj, hadj', ↓reduceIte, hcost_symm i j]
      · have hadj' : ¬ E'.Adj j i := fun h => hadj h.symm
        simp only [hadj, hadj', ↓reduceIte]
  have hclose_zero : ∀ E' i, close E' i i = 0 := fun E' i => by
    rw [hclose_eq E']
    exact PEqualNP.Outside.L_meta_61172_aux.fw_diag_zero _ _ (hinit_zero E') i
  have hclose_symm : ∀ E' i j, close E' i j = close E' j i := fun E' i j => by
    rw [hclose_eq E']
    exact PEqualNP.Outside.L_meta_61172_aux.fw_symm _ _ (hinit_symm E') i j
  have hclose_tri : ∀ E' a b c, close E' a c ≤ close E' a b + close E' b c := fun E' a b c => by
    rw [hclose_eq E']
    exact PEqualNP.Outside.L_meta_61172_aux.fw_tri_finRange _ (hinit_zero E') a b c
  have hclose_le_init : ∀ E' i j, close E' i j ≤ init E' i j := fun E' i j => by
    rw [hclose_eq E']
    exact PEqualNP.Outside.L_meta_61172_aux.fw_le_init _ _ i j
  have hD_le_close : ∀ i j, D i j ≤ close E i j := by
    intro i j
    dsimp [D]
    rw [hclose_eq ⊤, hclose_eq E]
    apply PEqualNP.Outside.L_meta_61172_aux.fw_mono
    intro a b
    dsimp [init]
    split_ifs with h1 h2 h3
    · exact Nat.le_refl 0
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hcost_lt a b)
    · exfalso; exact h2 h1
    · exact Nat.le_refl _
  have hD_lt : ∀ i j, D i j < n + 1 := by
    intro i j
    dsimp [D]
    have h1 := hclose_le_init ⊤ i j
    dsimp [init] at h1
    by_cases hij : i = j
    · subst hij; simp at h1; omega
    · simp only [hij, ↓reduceIte, SimpleGraph.top_adj, ne_eq, not_false_eq_true] at h1
      have h2 := hcost_lt i j
      omega
  have hD_le_cost : ∀ i j, E.Adj i j → D i j ≤ cost i j := by
    intro i j hAdj
    dsimp [D]
    have h1 := hclose_le_init ⊤ i j
    dsimp [init] at h1
    have hne : i ≠ j := hAdj.ne
    simp only [hne, ↓reduceIte, SimpleGraph.top_adj, ne_eq, not_false_eq_true] at h1
    exact h1
  have hwalk : ∀ i j, close E i j < n + 1 →
      ∃ w : E.Walk i j, PEqualNP.Outside.L_meta_61172_aux.wCost cost w = close E i j := by
    intro i j
    rw [hclose_eq E]
    apply PEqualNP.Outside.L_meta_61172_aux.fw_exists_walk cost (n + 1) (List.finRange (p + 1)) (init E)
    intro a b hlt
    dsimp [init] at hlt ⊢
    by_cases hab : a = b
    · subst hab
      exact ⟨.nil, by simp [PEqualNP.Outside.L_meta_61172_aux.wCost]⟩
    · simp only [hab, ↓reduceIte] at hlt ⊢
      by_cases hAdj : E.Adj a b
      · simp only [hAdj, ↓reduceIte]
        exact ⟨.cons hAdj .nil, by simp [PEqualNP.Outside.L_meta_61172_aux.wCost]⟩
      · simp only [hAdj, ↓reduceIte] at hlt
        omega
  constructor
  · intro hLHS
    have hclose_eq_D : ∀ i j, close E i j = D i j := by
      intro i j
      let hi : P → Int := fun x => (close E i x : Int)
      have hi_lipE : ∀ a b, E.Adj a b → |hi a - hi b| ≤ (cost a b : Int) := by
        intro a b hAdj
        have hab : close E a b ≤ cost a b := by
          have h1 := hclose_le_init E a b
          dsimp [init] at h1
          simp only [hAdj.ne, hAdj, ↓reduceIte] at h1
          exact h1
        have t1 := hclose_tri E i b a
        have t2 := hclose_tri E i a b
        have hs := hclose_symm E a b
        dsimp [hi]
        rw [abs_le]
        omega
      have hi_ext := (hLHS hi).mpr hi_lipE
      have hi_all := (PEqualNP.Outside.L_meta_61172_aux.height_extension_iff G side tip hConn hBip hTip hi).mp hi_ext
      have hnat : ∀ a b, (hi a - hi b).natAbs ≤ D a b := by
        intro a b
        dsimp [D]
        rw [hclose_eq ⊤]
        apply PEqualNP.Outside.L_meta_61172_aux.fw_ge_of_tri (List.finRange (p + 1)) (init ⊤) (fun x y => (hi x - hi y).natAbs)
        · intro x y
          dsimp [init]
          by_cases hxy : x = y
          · subst hxy; simp
          · simp only [hxy, ↓reduceIte, SimpleGraph.top_adj, ne_eq, not_false_eq_true]
            have h1 := hi_all x y
            rw [abs_le] at h1
            dsimp [cost]
            omega
        · intro x y z
          omega
      have hle := hnat i j
      have hii : close E i i = 0 := hclose_zero E i
      dsimp [hi] at hle
      rw [hii] at hle
      have hge := hD_le_close i j
      omega
    constructor
    · intro i j hDij
      rw [hclose_eq_D i j, hDij]
    · intro i j hprim
      have hlt : close E i j < n + 1 := by
        rw [hclose_eq_D i j]
        exact hD_lt i j
      obtain ⟨w, hw⟩ := hwalk i j hlt
      rw [hclose_eq_D i j] at hw
      exact PEqualNP.Outside.L_meta_61172_aux.walk_exists_crossing cost D
        (hclose_zero ⊤) (hclose_symm ⊤) (hclose_tri ⊤) hD_le_cost
        i w hprim.1 hprim.2 (hclose_zero ⊤ i) (le_of_eq hw)
  · rintro ⟨hZero, hPrim⟩
    have hclose_le_D : ∀ d : Nat, ∀ i j : P, D i j = d → close E i j ≤ D i j := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i j hDij
        by_cases hd0 : d = 0
        · subst hd0
          rw [hZero i j hDij, hDij]
        · by_cases hp : primitive i j
          · obtain ⟨a, b, hia, hjb, hAdj, hcab⟩ := hPrim i j hp
            have h1 : close E i a = 0 := hZero i a hia
            have h2 : close E b j = 0 := by
              rw [hclose_symm E b j]
              exact hZero j b hjb
            have h3 : close E a b ≤ cost a b := by
              have hl := hclose_le_init E a b
              dsimp [init] at hl
              simp only [hAdj.ne, hAdj, ↓reduceIte] at hl
              exact hl
            have t1 := hclose_tri E i a j
            have t2 := hclose_tri E a b j
            omega
          · have hpos : 0 < D i j := by omega
            dsimp [primitive] at hp
            push_neg at hp
            obtain ⟨k, hik, hkj, hle⟩ := hp hpos
            have htriD : D i j ≤ D i k + D k j := hclose_tri ⊤ i k j
            have heq : D i k + D k j = D i j := by omega
            have h1 := ih (D i k) (by omega) i k rfl
            have h2 := ih (D k j) (by omega) k j rfl
            have t := hclose_tri E i k j
            omega
    intro h
    rw [PEqualNP.Outside.L_meta_61172_aux.height_extension_iff G side tip hConn hBip hTip h]
    constructor
    · intro hAll i j _
      exact hAll i j
    · intro hLipE i j
      have hleD : close E i j ≤ D i j := hclose_le_D (D i j) i j rfl
      have hlt : close E i j < n + 1 := Nat.lt_of_le_of_lt hleD (hD_lt i j)
      obtain ⟨w, hw⟩ := hwalk i j hlt
      have hlipW := PEqualNP.Outside.L_meta_61172_aux.lip_walk cost h hLipE w
      rw [hw] at hlipW
      have hDle : D i j ≤ cost i j := by
        dsimp [D]
        by_cases hij : i = j
        · subst hij; rw [hclose_zero ⊤ i]; exact Nat.zero_le _
        · have hl := hclose_le_init ⊤ i j
          dsimp [init] at hl
          simp only [hij, ↓reduceIte, SimpleGraph.top_adj, ne_eq, not_false_eq_true] at hl
          exact hl
      have : close E i j ≤ cost i j := Nat.le_trans hleD hDle
      dsimp [cost] at this
      omega
