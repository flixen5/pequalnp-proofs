import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2142_proof

open Classical

noncomputable section

private abbrev edges {n : Nat} (G : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)

private abbrev degree {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) : Nat :=
  (Finset.univ.filter (fun v => G.Adj u v)).card

private abbrev valid {k n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) : Prop :=
  3 ≤ n ∧ G.Connected ∧ Function.Injective a ∧ ∀ u, degree G u = 1 ↔ ∃ i, a i = u

private abbrev ok {k size : Nat} (host : SimpleGraph (Fin size)) (portAt : Fin k → Fin size)
    (limit : Fin size × Fin size → Nat) (demand : Nat) (pin : Fin k → Nat) : Prop :=
  ∃ x : Fin size → Fin size → Nat,
    (∀ u v, host.Adj u v → x u v ≤ demand ∧ demand ≤ x u v + x v u ∧
      x u v + x v u ≤ demand + limit (min u v, max u v)) ∧
    (∀ u v z, host.Adj u v → host.Adj u z → v ≠ z → demand ≤ x u v + x u z) ∧
    ∀ i j, host.Adj (portAt i) j → x (portAt i) j = pin i

private abbrev independent {k : Nat} (H : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j

private abbrev accepts {k n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
    (b : Fin n × Fin n → Nat) (q : Nat) (S : Finset (Fin k)) : Prop :=
  ok G a b q (fun i => if i ∈ S then q else 0)

/-! ### Part 0: Handshaking & Subcubic Degree-3 Formula -/

private lemma handshaking {n : Nat} (G : SimpleGraph (Fin n)) :
    ∑ u : Fin n, degree G u = 2 * (edges G).card := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => G.Adj e.1 e.2)
  have hsum : ∑ u : Fin n, degree G u = S.card := by
    have h1 : S = Finset.univ.biUnion (fun u : Fin n =>
        (Finset.univ.filter (fun v => G.Adj u v)).image (fun v => (u, v))) := by
      ext ⟨u, v⟩
      simp [S]
    rw [h1, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_image_of_injective]
      intro a b hab
      exact (Prod.mk.inj hab).2
    · intro u _ v _ huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨a, _, rfl⟩
      rcases hx2 with ⟨b, _, hab⟩
      exact huv (Prod.mk.inj hab).1.symm
  rw [hsum]
  let S1 : Finset (Fin n × Fin n) := edges G
  let S2 : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => e.2 < e.1 ∧ G.Adj e.1 e.2)
  have hunion : S = S1 ∪ S2 := by
    ext ⟨u, v⟩
    simp only [S, S1, S2, edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hadj
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · exact (G.loopless.irrefl u (heq ▸ hadj)).elim
      · exact Or.inr ⟨hgt, hadj⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [S1, S2, edges, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2.1 h2.2.1
  have hcard : S2.card = S1.card := by
    apply Finset.card_bij (fun e _ => (e.2, e.1))
    · intro ⟨u, v⟩ h
      simp only [S1, S2, edges, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨h.1, SimpleGraph.Adj.symm h.2⟩
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      have h1 := Prod.mk.inj h
      exact Prod.ext h1.2 h1.1
    · intro ⟨u, v⟩ h
      refine ⟨(v, u), ?_, rfl⟩
      simp only [S1, S2, edges, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨h.1, SimpleGraph.Adj.symm h.2⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard, two_mul]

private lemma degree_pos_of_connected {n : Nat} {G : SimpleGraph (Fin n)}
    (hn : 2 ≤ n) (hconn : G.Connected) (u : Fin n) : 1 ≤ degree G u := by
  have ⟨v, huv⟩ : ∃ v : Fin n, v ≠ u := by
    by_cases hu : u.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ z _ hadj _ =>
    exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩

private lemma connected_edges_ge {n : Nat} {G : SimpleGraph (Fin n)}
    (hn : 1 ≤ n) (hconn : G.Connected) : n ≤ (edges G).card + 1 := by
  let r : Fin n := ⟨0, by omega⟩
  have hreach : ∀ u : Fin n, ∃ p : G.Walk r u, True := fun u =>
    let ⟨p⟩ := hconn r u; ⟨p, trivial⟩
  let dist : Fin n → Nat := fun u => sInf { d | ∃ p : G.Walk r u, p.length = d }
  have hdist_mem : ∀ u, ∃ p : G.Walk r u, p.length = dist u := by
    intro u
    obtain ⟨p⟩ := hconn r u
    exact Nat.sInf_mem (s := { d | ∃ p : G.Walk r u, p.length = d }) ⟨p.length, p, rfl⟩
  have hdist_le : ∀ {u} (p : G.Walk r u), dist u ≤ p.length := fun p =>
    Nat.sInf_le ⟨p, rfl⟩
  have hdist_r : dist r = 0 := Nat.eq_zero_of_le_zero (hdist_le SimpleGraph.Walk.nil)
  have hpar : ∀ u : Fin n, u ≠ r → ∃ v : Fin n, G.Adj u v ∧ dist v < dist u := by
    intro u hur
    obtain ⟨p, hp⟩ := hdist_mem u
    generalize hrp_eq : p.reverse = pr
    cases pr with
    | nil => exact (hur rfl).elim
    | @cons _ v _ hadj rest =>
      refine ⟨v, hadj, ?_⟩
      have hlen : rest.reverse.length + 1 = p.length := by
        have h := congrArg SimpleGraph.Walk.length hrp_eq
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h
        rw [SimpleGraph.Walk.length_reverse]
        omega
      have hle : dist v ≤ rest.reverse.length := hdist_le rest.reverse
      omega
  let nonr : Finset (Fin n) := Finset.univ.erase r
  have hcard_nonr : nonr.card = n - 1 := by simp [nonr]
  let f : Fin n → Fin n × Fin n := fun u =>
    if h : u ≠ r then
      let v := Classical.choose (hpar u h)
      (min u v, max u v)
    else (r, r)
  have hmap : nonr.image f ⊆ edges G := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    have hur : u ≠ r := (Finset.mem_erase.mp hu).1
    simp only [f, dite_eq_left hur]
    have hv := Classical.choose_spec (hpar u hur)
    set v := Classical.choose (hpar u hur)
    have huv : u ≠ v := G.ne_of_adj hv.1
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨hlt, hv.1⟩
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      exact ⟨hgt, SimpleGraph.Adj.symm hv.1⟩
  have hinj : Set.InjOn f nonr := by
    intro u1 hu1 u2 hu2 heq
    have h1 : u1 ≠ r := (Finset.mem_erase.mp hu1).1
    have h2 : u2 ≠ r := (Finset.mem_erase.mp hu2).1
    simp only [f, dite_eq_left h1, dite_eq_left h2] at heq
    set v1 := Classical.choose (hpar u1 h1)
    set v2 := Classical.choose (hpar u2 h2)
    have hv1 := Classical.choose_spec (hpar u1 h1)
    have hv2 := Classical.choose_spec (hpar u2 h2)
    have hpair : ({u1, v1} : Finset (Fin n)) = {u2, v2} := by
      have hm := Prod.mk.inj heq
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_total u1 v1 with hle1 | hle1 <;> rcases le_total u2 v2 with hle2 | hle2
      · rw [min_eq_left hle1, min_eq_left hle2] at hm
        rw [max_eq_right hle1, max_eq_right hle2] at hm
        rw [hm.1, hm.2]
      · rw [min_eq_left hle1, min_eq_right hle2] at hm
        rw [max_eq_right hle1, max_eq_left hle2] at hm
        rw [hm.1, hm.2]; tauto
      · rw [min_eq_right hle1, min_eq_left hle2] at hm
        rw [max_eq_left hle1, max_eq_right hle2] at hm
        rw [hm.1, hm.2]; tauto
      · rw [min_eq_right hle1, min_eq_right hle2] at hm
        rw [max_eq_left hle1, max_eq_left hle2] at hm
        rw [hm.1, hm.2]
    have hmem : u1 ∈ ({u2, v2} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self u1 {v1}
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · rfl
    · have hu1v2 : u1 = v2 := Finset.mem_singleton.mp hmem'
      have hmem2 : u2 ∈ ({u1, v1} : Finset (Fin n)) := hpair.symm ▸ Finset.mem_insert_self u2 {v2}
      rcases Finset.mem_insert.mp hmem2 with h21 | h21'
      · exact h21.symm
      · have hu2v1 : u2 = v1 := Finset.mem_singleton.mp h21'
        have hd1 : dist v1 < dist u1 := hv1.2
        have hd2 : dist v2 < dist u2 := hv2.2
        rw [← hu1v2] at hd2; rw [← hu2v1] at hd1; omega
  have hle : nonr.card ≤ (edges G).card := by
    calc nonr.card = (nonr.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (edges G).card := Finset.card_le_card hmap
  omega

private lemma subcubic_deg3_eq {k n : Nat} {G : SimpleGraph (Fin n)} {a : Fin k → Fin n}
    (hval : valid G a) (hsub : ∀ v, degree G v ≤ 3) :
    (Finset.univ.filter (fun v => degree G v = 3)).card + 2 =
      k + 2 * ((edges G).card + 1 - n) := by
  rcases hval with ⟨hn, hconn, hinj, hdeg1⟩
  let S1 := Finset.univ.filter (fun v : Fin n => degree G v = 1)
  let S2 := Finset.univ.filter (fun v : Fin n => degree G v = 2)
  let S3 := Finset.univ.filter (fun v : Fin n => degree G v = 3)
  have hS1_eq : S1 = Finset.univ.image a := by
    ext u
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact hdeg1 u
  have hS1_card : S1.card = k := by
    rw [hS1_eq, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hpart : ∀ v : Fin n, degree G v = 1 ∨ degree G v = 2 ∨ degree G v = 3 := by
    intro v
    have hpos := degree_pos_of_connected (by omega) hconn v
    have hle := hsub v
    omega
  have hcard_sum : S1.card + S2.card + S3.card = n := by
    have hu : (Finset.univ : Finset (Fin n)) = S1 ∪ (S2 ∪ S3) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, S1, S2, S3, Finset.mem_filter, true_and,
        true_iff]
      exact hpart v
    have hd1 : Disjoint S1 (S2 ∪ S3) := by
      rw [Finset.disjoint_left]
      intro v h1 h23
      simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h23
      omega
    have hd2 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro v h2 h3
      simp only [S2, S3, Finset.mem_filter] at h2 h3
      omega
    have hc : (Finset.univ : Finset (Fin n)).card = S1.card + S2.card + S3.card := by
      rw [hu, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
    simp only [Finset.card_fin] at hc
    omega
  have hdeg_sum : ∑ v : Fin n, degree G v = S1.card + 2 * S2.card + 3 * S3.card := by
    have h1 : ∀ v : Fin n, degree G v =
        (if degree G v = 1 then 1 else 0) +
        (if degree G v = 2 then 2 else 0) +
        (if degree G v = 3 then 3 else 0) := by
      intro v
      rcases hpart v with h | h | h <;> simp [h]
    calc ∑ v : Fin n, degree G v
        = ∑ v : Fin n, ((if degree G v = 1 then 1 else 0) +
            (if degree G v = 2 then 2 else 0) + (if degree G v = 3 then 3 else 0)) :=
          Finset.sum_congr rfl (fun v _ => h1 v)
      _ = (∑ v : Fin n, if degree G v = 1 then 1 else 0) +
          (∑ v : Fin n, if degree G v = 2 then 2 else 0) +
          (∑ v : Fin n, if degree G v = 3 then 3 else 0) := by
          simp only [Finset.sum_add_distrib]
      _ = S1.card + 2 * S2.card + 3 * S3.card := by
          simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_zero,
            add_zero, mul_one, mul_comm _ 2, mul_comm _ 3, S1, S2, S3]
  have hhs := handshaking G
  have hed := connected_edges_ge (by omega) hconn
  change S3.card + 2 = k + 2 * ((edges G).card + 1 - n)
  omega

/-! ### Part 1: Non-backtracking Walks & Exact `ok` Characterization -/

private def NoBacktrack {α : Type*} : List α → Prop
  | a :: b :: c :: rest => a ≠ c ∧ NoBacktrack (b :: c :: rest)
  | _ => True

private def IsAdjChain {n : Nat} (G : SimpleGraph (Fin n)) : List (Fin n) → Prop
  | u :: v :: rest => G.Adj u v ∧ IsAdjChain G (v :: rest)
  | _ => True

private def wWeight {n : Nat} (b : Fin n × Fin n → Nat) : List (Fin n) → Nat
  | u :: v :: rest => b (min u v, max u v) + wWeight b (v :: rest)
  | _ => 0

private lemma isAdjChain_reverse {n : Nat} {G : SimpleGraph (Fin n)} :
    ∀ {p : List (Fin n)}, IsAdjChain G p → IsAdjChain G p.reverse := by
  intro p
  induction p with
  | nil => intro _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _; trivial
    | cons b tail =>
      rintro ⟨hab, hrest⟩
      have hrev := ih hrest
      have happend : ∀ {l : List (Fin n)} {x y : Fin n},
          IsAdjChain G (l ++ [x]) → G.Adj x y → IsAdjChain G (l ++ [x, y]) := by
        intro l x y
        induction l with
        | nil => intro _ hxy; exact ⟨hxy, trivial⟩
        | cons h t iht =>
          cases t with
          | nil => rintro ⟨hhx, _⟩ hxy; exact ⟨hhx, hxy, trivial⟩
          | cons h2 t2 => rintro ⟨hh2, hrest'⟩ hxy; exact ⟨hh2, iht hrest' hxy⟩
      have hbr : (b :: tail).reverse = tail.reverse ++ [b] := List.reverse_cons
      rw [List.reverse_cons, hbr, List.append_assoc]
      exact happend (hbr ▸ hrev) (SimpleGraph.Adj.symm hab)

private lemma noBacktrack_reverse {α : Type*} :
    ∀ {p : List α}, NoBacktrack p → NoBacktrack p.reverse := by
  intro p
  induction p with
  | nil => intro _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _; trivial
    | cons b tail =>
      cases tail with
      | nil => intro _; simp [NoBacktrack]
      | cons c tail2 =>
        rintro ⟨hac, hrest⟩
        have hrev := ih hrest
        have happend : ∀ {l : List α} {x y z : α},
            NoBacktrack (l ++ [x, y]) → x ≠ z → NoBacktrack (l ++ [x, y, z]) := by
          intro l x y z
          induction l with
          | nil => intro _ hxz; exact ⟨hxz, trivial⟩
          | cons h t iht =>
            cases t with
            | nil => rintro ⟨hhy, _⟩ hxz; exact ⟨hhy, hxz, trivial⟩
            | cons h2 t2 =>
              intro hnb hxz
              simp only [List.cons_append] at hnb ⊢
              cases t2 with
              | nil =>
                rcases hnb with ⟨h1, h2, _⟩
                exact ⟨h1, h2, hxz, trivial⟩
              | cons h3 t3 =>
                rcases hnb with ⟨h1, h2⟩
                exact ⟨h1, iht h2 hxz⟩
        have hcr : (b :: c :: tail2).reverse = tail2.reverse ++ [c, b] := by
          simp [List.reverse_cons, List.append_assoc]
        rw [List.reverse_cons, hcr, List.append_assoc]
        exact happend (hcr ▸ hrev) (Ne.symm hac)

private lemma wWeight_reverse {n : Nat} (b : Fin n × Fin n → Nat) :
    ∀ p : List (Fin n), wWeight b p.reverse = wWeight b p := by
  intro p
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons c tail =>
      have happend : ∀ (l : List (Fin n)) (x y : Fin n),
          wWeight b (l ++ [x, y]) = wWeight b (l ++ [x]) + b (min x y, max x y) := by
        intro l x y
        induction l with
        | nil => simp [wWeight]
        | cons h t iht =>
          cases t with
          | nil => simp [wWeight]
          | cons h2 t2 =>
            simp only [List.cons_append, wWeight] at iht ⊢
            rw [iht, add_assoc]
      have hcr : (c :: tail).reverse = tail.reverse ++ [c] := List.reverse_cons
      rw [List.reverse_cons, hcr, List.append_assoc]
      change wWeight b (tail.reverse ++ [c, a]) = wWeight b (a :: c :: tail)
      rw [happend, ← hcr, ih, wWeight, min_comm c a, max_comm c a, add_comm]

private lemma wWeight_append {n : Nat} (b : Fin n × Fin n → Nat) :
    ∀ (p q : List (Fin n)) (u : Fin n),
      wWeight b (p ++ u :: q) = wWeight b (p ++ [u]) + wWeight b (u :: q) := by
  intro p q u
  induction p with
  | nil => simp [wWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [wWeight]
    | cons c tail =>
      simp only [List.cons_append, wWeight] at ih ⊢
      rw [ih, add_assoc]

private lemma isAdjChain_append {n : Nat} {G : SimpleGraph (Fin n)} :
    ∀ {p q : List (Fin n)} {u : Fin n},
      IsAdjChain G (p ++ [u]) → IsAdjChain G (u :: q) → IsAdjChain G (p ++ u :: q) := by
  intro p q u
  induction p with
  | nil => intro _ hq; exact hq
  | cons a rest ih =>
    cases rest with
    | nil => rintro ⟨hau, _⟩ hq; exact ⟨hau, hq⟩
    | cons c tail => rintro ⟨hac, hrest⟩ hq; exact ⟨hac, ih hrest hq⟩

private lemma noBacktrack_append {α : Type*} :
    ∀ {p q : List α} {u v w : α},
      NoBacktrack (p ++ [w, u]) → NoBacktrack (u :: v :: q) → w ≠ v →
      NoBacktrack (p ++ [w, u] ++ v :: q) := by
  intro p q u v w
  induction p with
  | nil =>
    intro _ hq hwv
    exact ⟨hwv, hq⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      rintro ⟨hau, _⟩ hq hwv
      exact ⟨hau, hwv, hq⟩
    | cons c tail =>
      intro hnb hq hwv
      simp only [List.cons_append] at hnb ⊢
      cases tail with
      | nil =>
        rcases hnb with ⟨h1, h2, _⟩
        exact ⟨h1, h2, hwv, hq⟩
      | cons d tail2 =>
        rcases hnb with ⟨h1, h2⟩
        exact ⟨h1, ih h2 hq hwv⟩

/-- 5-line path induction: along any non-backtracking walk starting with `x u₀ u₁ = q`,
    the final backward value is bounded by the walk's `b`-weight. -/
private lemma ok_nbwalk_bound {n : Nat} {G : SimpleGraph (Fin n)}
    {b : Fin n × Fin n → Nat} {q : Nat} {x : Fin n → Fin n → Nat}
    (hEdge : ∀ u v, G.Adj u v → x u v ≤ q ∧ q ≤ x u v + x v u ∧
      x u v + x v u ≤ q + b (min u v, max u v))
    (hVert : ∀ u v z, G.Adj u v → G.Adj u z → v ≠ z → q ≤ x u v + x u z) :
    ∀ (rest : List (Fin n)) (u v : Fin n),
      IsAdjChain G (u :: v :: rest) → NoBacktrack (u :: v :: rest) →
      x u v = q →
      ∀ (prev last : Fin n) (t : List (Fin n)), (u :: v :: rest).reverse = last :: prev :: t →
      x last prev ≤ wWeight b (u :: v :: rest) := by
  -- Prove stronger inductive invariant on any prefix: if x v u ≤ acc, then x last prev ≤ acc + wWeight b (v :: rest)
  have aux : ∀ (rest : List (Fin n)) (u v : Fin n) (acc : Nat),
      IsAdjChain G (u :: v :: rest) → NoBacktrack (u :: v :: rest) →
      x v u ≤ acc →
      ∀ (prev last : Fin n) (t : List (Fin n)), (u :: v :: rest).reverse = last :: prev :: t →
      x last prev ≤ acc + wWeight b (v :: rest) := by
    intro rest
    induction rest with
    | nil =>
      intro u v acc _ _ hle prev last t hrev
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at hrev
      injection hrev with h1 h2
      injection h2 with h3 _
      subst h1; subst h3
      simpa [wWeight] using hle
    | cons w tail ih =>
      intro u v acc hch hnb hle prev last t hrev
      rcases hch with ⟨huv, hvw, htail⟩
      rcases hnb with ⟨huw, hnb'⟩
      have hv_ge : q ≤ x v u + x v w := hVert v u w (SimpleGraph.Adj.symm huv) hvw huw
      have hvw_le : x v w + x w v ≤ q + b (min v w, max v w) := (hEdge v w hvw).2.2
      have hxw : x w v ≤ acc + b (min v w, max v w) := by omega
      have hrev' : ∃ t', (v :: w :: tail).reverse = last :: prev :: t' := by
        have hcons : (u :: v :: w :: tail).reverse = (v :: w :: tail).reverse ++ [u] :=
          List.reverse_cons
        rw [hcons] at hrev
        cases hrv : (v :: w :: tail).reverse with
        | nil => simp [hrv] at hrev
        | cons a l1 =>
          cases l1 with
          | nil =>
            have hlen := congrArg List.length hrv
            simp at hlen
          | cons b l2 =>
            rw [hrv] at hrev
            simp only [List.cons_append] at hrev
            injection hrev with ha hb
            injection hb with hb' _
            subst ha; subst hb'
            exact ⟨l2, rfl⟩
      rcases hrev' with ⟨t', ht'⟩
      have ih_res := ih v w (acc + b (min v w, max v w)) ⟨hvw, htail⟩ hnb' hxw prev last t' ht'
      simp only [wWeight] at ih_res ⊢
      omega
  intro rest u v hch hnb hq prev last t hrev
  rcases hch with ⟨huv, hrest⟩
  have h1 : x u v + x v u ≤ q + b (min u v, max u v) := (hEdge u v huv).2.2
  have hle : x v u ≤ b (min u v, max u v) := by omega
  have hres := aux rest u v (b (min u v, max u v)) ⟨huv, hrest⟩ hnb hle prev last t hrev
  simpa [wWeight] using hres

private lemma accepts_nbwalk_ge {k n : Nat} {G : SimpleGraph (Fin n)} {ports : Fin k → Fin n}
    {b : Fin n × Fin n → Nat} {q : Nat} {S : Finset (Fin k)}
    (hacc : accepts G ports b q S) {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S)
    {u v : Fin n} {rest : List (Fin n)}
    (hch : IsAdjChain G (u :: v :: rest)) (hnb : NoBacktrack (u :: v :: rest))
    (hstart : u = ports i) (hend : (u :: v :: rest).getLast (by simp) = ports j) :
    q ≤ wWeight b (u :: v :: rest) := by
  rcases hacc with ⟨x, hEdge, hVert, hPort⟩
  subst hstart
  have h1 : x (ports i) v = q := by
    rw [hPort i v hch.1]
    simp [hi]
  cases hrev : (ports i :: v :: rest).reverse with
  | nil => simp at hrev
  | cons last l =>
    cases l with
    | nil =>
      have := congrArg List.length hrev
      simp at this
    | cons prev t =>
      have hlast : last = ports j := by
        have hgl := List.getLast_eq_head_reverse (l := ports i :: v :: rest) (by simp)
        simp only [hrev, List.head_cons] at hgl
        exact hgl.symm.trans hend
      subst hlast
      have hadj : G.Adj (ports j) prev := by
        have hcr := isAdjChain_reverse hch
        rw [hrev] at hcr
        exact hcr.1
      have h2 : x (ports j) prev = q := by
        rw [hPort j prev hadj]
        simp [hj]
      have hbnd := ok_nbwalk_bound hEdge hVert rest (ports i) v hch hnb h1 prev (ports j) t hrev
      omega

private def walkList {n : Nat} {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n}, G.Walk u v → List (Fin n)
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: walkList p

private lemma walkList_head {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) : (walkList p).head? = some u := by
  cases p <;> rfl

private lemma walkList_getLast {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) : (walkList p).getLast? = some v := by
  induction p with
  | nil => rfl
  | @cons a b c h q ih =>
    simp only [walkList]
    cases q with
    | nil => rfl
    | cons _ _ =>
      simp only [walkList, List.getLast?_cons_cons] at ih ⊢
      exact ih

private lemma walkList_isAdjChain {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (p : G.Walk u v) : IsAdjChain G (walkList p) := by
  induction p with
  | nil => trivial
  | @cons a b c h q ih =>
    cases q with
    | nil => exact ⟨h, trivial⟩
    | cons _ _ => exact ⟨h, ih⟩

private lemma nodup_noBacktrack {α : Type*} : ∀ {l : List α}, l.Nodup → NoBacktrack l := by
  intro l
  induction l with
  | nil => intro _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _; trivial
    | cons b tail =>
      cases tail with
      | nil => intro _; trivial
      | cons c tail2 =>
        intro hnd
        rw [List.nodup_cons] at hnd
        refine ⟨?_, ih hnd.2⟩
        intro hac
        subst hac
        exact hnd.1 (by simp)

/-- Loop erasure on any adjacent chain preserves endpoints, adjacency, `Nodup`, and does not increase weight. -/
private lemma loop_erase {n : Nat} {G : SimpleGraph (Fin n)} (b : Fin n × Fin n → Nat) :
    ∀ (p : List (Fin n)), p ≠ [] → IsAdjChain G p →
      ∃ q : List (Fin n), q ≠ [] ∧ q.Nodup ∧ IsAdjChain G q ∧
        q.head? = p.head? ∧ q.getLast? = p.getLast? ∧ wWeight b q ≤ wWeight b p := by
  intro p
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    intro hne hch
    by_cases hnd : p.Nodup
    · exact ⟨p, hne, hnd, hch, rfl, rfl, le_refl _⟩
    · -- Find a duplicate element and shortcut
      have hdup : ∃ p1 p2 p3 : List (Fin n), ∃ x : Fin n,
          p = p1 ++ x :: p2 ++ x :: p3 := by
        clear ih hlen hne hch
        induction p with
        | nil => exact (hnd List.nodup_nil).elim
        | cons a rest ihp =>
          rw [List.nodup_cons] at hnd
          push Not at hnd
          by_cases ha : a ∈ rest
          · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
            exact ⟨[], l1, l2, a, by simp⟩
          · obtain ⟨p1, p2, p3, x, hx⟩ := ihp (hnd ha)
            exact ⟨a :: p1, p2, p3, x, by simp [hx]⟩
      rcases hdup with ⟨p1, p2, p3, x, rfl⟩
      let q0 := p1 ++ x :: p3
      have hq0_ne : q0 ≠ [] := by simp [q0]
      have hq0_len : q0.length < m := by
        subst hlen
        simp only [q0, List.length_append, List.length_cons]
        omega
      have hch_split : ∀ {l1 l2 : List (Fin n)} {y : Fin n},
          IsAdjChain G (l1 ++ y :: l2) → IsAdjChain G (l1 ++ [y]) ∧ IsAdjChain G (y :: l2) := by
        intro l1 l2 y
        induction l1 with
        | nil => intro h; exact ⟨trivial, h⟩
        | cons a rest ihr =>
          cases rest with
          | nil => rintro ⟨hay, hrest⟩; exact ⟨⟨hay, trivial⟩, hrest⟩
          | cons c tail =>
            rintro ⟨hac, hrest⟩
            have ⟨h1, h2⟩ := ihr hrest
            exact ⟨⟨hac, h1⟩, h2⟩
      have hch_s1 := hch_split (l1 := p1) (l2 := p2 ++ x :: p3) (y := x)
        (by simpa [List.append_assoc] using hch)
      have hch1 := hch_s1.1
      have hch23 := hch_s1.2
      have hch_s2 := hch_split (l1 := x :: p2) (l2 := p3) (y := x) hch23
      have hch3 := hch_s2.2
      have hch_q0 : IsAdjChain G q0 := isAdjChain_append hch1 hch3
      have hw_q0 : wWeight b q0 ≤ wWeight b (p1 ++ x :: p2 ++ x :: p3) := by
        have h1 : wWeight b (p1 ++ x :: (p2 ++ x :: p3)) =
            wWeight b (p1 ++ [x]) + wWeight b (x :: (p2 ++ x :: p3)) :=
          wWeight_append b p1 (p2 ++ x :: p3) x
        have h2 : wWeight b ((x :: p2) ++ x :: p3) =
            wWeight b ((x :: p2) ++ [x]) + wWeight b (x :: p3) :=
          wWeight_append b (x :: p2) p3 x
        have h3 : wWeight b (p1 ++ x :: p3) = wWeight b (p1 ++ [x]) + wWeight b (x :: p3) :=
          wWeight_append b p1 p3 x
        simp only [q0, List.append_assoc, List.cons_append] at h1 h2 h3 ⊢
        omega
      have hhead : q0.head? = (p1 ++ x :: p2 ++ x :: p3).head? := by
        cases p1 <;> simp [q0]
      have hlast : q0.getLast? = (p1 ++ x :: p2 ++ x :: p3).getLast? := by
        have h1 : q0.getLast? = (x :: p3).getLast? := by
          dsimp only [q0]
          exact List.getLast?_append_of_ne_nil p1 (List.cons_ne_nil x p3)
        have h2 : (p1 ++ x :: p2 ++ x :: p3) = (p1 ++ x :: p2) ++ (x :: p3) := by
          simp [List.append_assoc]
        rw [h1, h2, List.getLast?_append_of_ne_nil (p1 ++ x :: p2) (List.cons_ne_nil x p3)]
      obtain ⟨q, hqne, hqnd, hqch, hqh, hql, hqw⟩ := ih q0.length hq0_len q0 rfl hq0_ne hch_q0
      exact ⟨q, hqne, hqnd, hqch, hqh.trans hhead, hql.trans hlast, hqw.trans hw_q0⟩

private def distW {n : Nat} (G : SimpleGraph (Fin n)) (w : Fin n × Fin n → Nat)
    (u v : Fin n) : Nat :=
  sInf { d | ∃ p : List (Fin n), p.head? = some u ∧ p.getLast? = some v ∧
    IsAdjChain G p ∧ wWeight w p = d }

private lemma distW_mem {n : Nat} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (w : Fin n × Fin n → Nat) (u v : Fin n) :
    ∃ p : List (Fin n), p.head? = some u ∧ p.getLast? = some v ∧
      IsAdjChain G p ∧ wWeight w p = distW G w u v := by
  obtain ⟨wk⟩ := hconn u v
  exact Nat.sInf_mem (s := { d | ∃ p : List (Fin n), p.head? = some u ∧ p.getLast? = some v ∧
    IsAdjChain G p ∧ wWeight w p = d }) ⟨wWeight w (walkList wk), walkList wk,
    walkList_head wk, walkList_getLast wk, walkList_isAdjChain wk, rfl⟩

private lemma distW_le {n : Nat} {G : SimpleGraph (Fin n)} (w : Fin n × Fin n → Nat)
    {u v : Fin n} {p : List (Fin n)}
    (hh : p.head? = some u) (hl : p.getLast? = some v) (hch : IsAdjChain G p) :
    distW G w u v ≤ wWeight w p :=
  Nat.sInf_le ⟨p, hh, hl, hch, rfl⟩

private lemma distW_self {n : Nat} (G : SimpleGraph (Fin n)) (w : Fin n × Fin n → Nat)
    (u : Fin n) : distW G w u u = 0 :=
  Nat.eq_zero_of_le_zero (distW_le w (p := [u]) rfl rfl trivial)

private lemma distW_symm {n : Nat} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (w : Fin n × Fin n → Nat) (u v : Fin n) : distW G w u v = distW G w v u := by
  apply le_antisymm
  · obtain ⟨p, hh, hl, hch, hw⟩ := distW_mem hconn w v u
    have h1 := distW_le w (p := p.reverse)
      (by rw [List.head?_reverse]; exact hl)
      (by rw [List.getLast?_reverse]; exact hh)
      (isAdjChain_reverse hch)
    rw [wWeight_reverse, hw] at h1
    exact h1
  · obtain ⟨p, hh, hl, hch, hw⟩ := distW_mem hconn w u v
    have h1 := distW_le w (p := p.reverse)
      (by rw [List.head?_reverse]; exact hl)
      (by rw [List.getLast?_reverse]; exact hh)
      (isAdjChain_reverse hch)
    rw [wWeight_reverse, hw] at h1
    exact h1

private lemma distW_triangle {n : Nat} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (w : Fin n × Fin n → Nat) (u v z : Fin n) :
    distW G w u z ≤ distW G w u v + distW G w v z := by
  obtain ⟨p1, h1h, h1l, h1ch, h1w⟩ := distW_mem hconn w u v
  obtain ⟨p2, h2h, h2l, h2ch, h2w⟩ := distW_mem hconn w v z
  cases p2 with
  | nil => simp at h2h
  | cons a t2 =>
    simp only [List.head?_cons, Option.some.injEq] at h2h
    subst a
    have hp1_ne : p1 ≠ [] := by intro h; simp [h] at h1h
    have hp1_eq : p1 = p1.dropLast ++ [v] := by
      have hlast : p1.getLast hp1_ne = v := by
        rw [List.getLast?_eq_some_getLast hp1_ne] at h1l
        exact Option.some.inj h1l
      rw [← hlast, List.dropLast_append_getLast hp1_ne]
    let q := p1.dropLast ++ v :: t2
    have hqh : q.head? = some u := by
      cases hd : p1.dropLast with
      | nil =>
        have hp1s : p1 = [v] := by rw [hp1_eq, hd]; rfl
        rw [hp1s] at h1h
        simpa [q, hd] using h1h
      | cons x xs =>
        have hp1s : p1 = x :: (xs ++ [v]) := by rw [hp1_eq, hd]; rfl
        rw [hp1s] at h1h
        simpa [q, hd] using h1h
    have hql : q.getLast? = some z := by
      simp only [q, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact h2l
    have hqch : IsAdjChain G q := isAdjChain_append (hp1_eq ▸ h1ch) h2ch
    have hqw : wWeight w q = wWeight w p1 + wWeight w (v :: t2) := by
      dsimp only [q]
      rw [wWeight_append, ← hp1_eq]
    have hle := distW_le w hqh hql hqch
    omega

/-- Converse of `accepts_nbwalk_ge` for a pair `{i, j}` via clamping `x₀` into `[L, U]`. -/
private lemma distB_ge_imp_accepts_pair {k n : Nat} {G : SimpleGraph (Fin n)}
    {ports : Fin k → Fin n} {b : Fin n × Fin n → Nat} {q : Nat}
    (hval : valid G ports)
    (hacc0 : accepts G ports b q ∅)
    {i j : Fin k} (hij : i ≠ j)
    (hacci : accepts G ports b q {i})
    (haccj : accepts G ports b q {j})
    (hdist : q ≤ distW G b (ports i) (ports j)) :
    accepts G ports b q {i, j} := by
  rcases hacc0 with ⟨x0, h0Edge, h0Vert, h0Port⟩
  -- Non-backtracking walk predicates starting at {ports i, ports j}
  let isRoot : Fin n → Prop := fun r => r = ports i ∨ r = ports j
  -- USet u v: weights of NB walks from {ports i, ports j} ending with edge v -> u, plus q
  let USet : Fin n → Fin n → Set Nat := fun u v =>
    { w | w = q ∨ ∃ p : List (Fin n), ∃ r : Fin n, isRoot r ∧
      p.head? = some r ∧ IsAdjChain G p ∧ NoBacktrack p ∧
      (∃ pref, p = pref ++ [v, u]) ∧ wWeight b p = w }
  -- tSet u v: weights of NB walks from {ports i, ports j} ending at u whose last edge ≠ (v, u), plus q
  let tSet : Fin n → Fin n → Set Nat := fun u v =>
    { w | w = q ∨ (isRoot u ∧ w = 0) ∨
      ∃ p : List (Fin n), ∃ r z : Fin n, isRoot r ∧ z ≠ v ∧
        p.head? = some r ∧ IsAdjChain G p ∧ NoBacktrack p ∧
        (∃ pref, p = pref ++ [z, u]) ∧ wWeight b p = w }
  let U : Fin n → Fin n → Nat := fun u v => sInf (USet u v)
  let t : Fin n → Fin n → Nat := fun u v => sInf (tSet u v)
  let L : Fin n → Fin n → Nat := fun u v => q - t u v
  have hU_mem : ∀ u v, U u v ∈ USet u v := fun u v => Nat.sInf_mem ⟨q, Or.inl rfl⟩
  have ht_mem : ∀ u v, t u v ∈ tSet u v := fun u v => Nat.sInf_mem ⟨q, Or.inl rfl⟩
  have hU_le_q : ∀ u v, U u v ≤ q := fun u v => Nat.sInf_le (Or.inl rfl)
  have ht_le_q : ∀ u v, t u v ≤ q := fun u v => Nat.sInf_le (Or.inl rfl)
  -- Helper: any NB walk of length >= 2 between {ports i, ports j} has weight >= q
  have hroot_walk_ge : ∀ (p : List (Fin n)) (r1 r2 : Fin n),
      isRoot r1 → isRoot r2 → p.length ≥ 2 →
      p.head? = some r1 → p.getLast? = some r2 →
      IsAdjChain G p → NoBacktrack p → q ≤ wWeight b p := by
    intro p r1 r2 hr1 hr2 hlen hh hl hch hnb
    cases p with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons c tail =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst a
        have hgl : (r1 :: c :: tail).getLast (by simp) = r2 := by
          rw [List.getLast?_eq_some_getLast (by simp)] at hl
          exact Option.some.inj hl
        rcases hr1 with rfl | rfl <;> rcases hr2 with rfl | rfl
        · exact accepts_nbwalk_ge hacci (by simp) (by simp) hch hnb rfl hgl
        · exact hdist.trans (distW_le b rfl hl hch)
        · have hsym := distW_symm hval.2.1 b (ports i) (ports j)
          rw [hsym] at hdist
          exact hdist.trans (distW_le b rfl hl hch)
        · exact accepts_nbwalk_ge haccj (by simp) (by simp) hch hnb rfl hgl
  -- Key 1: L u v ≤ U u v (i.e. q ≤ t u v + U u v)
  have hL_le_U : ∀ u v, L u v ≤ U u v := by
    intro u v
    dsimp only [L]
    suffices h : q ≤ t u v + U u v by omega
    rcases hU_mem u v with hUq | ⟨p2, r2, hr2, hp2h, hp2ch, hp2nb, ⟨pref2, hp2eq⟩, hp2w⟩
    · omega
    rcases ht_mem u v with htq | ⟨hru, ht0⟩ | ⟨p1, r1, z, hr1, hzv, hp1h, hp1ch, hp1nb, ⟨pref1, hp1eq⟩, hp1w⟩
    · omega
    · -- p2 starts at r2 ∈ {i, j} and ends at u ∈ {i, j}, length >= 2
      have hlen2 : p2.length ≥ 2 := by rw [hp2eq]; simp
      have hl2 : p2.getLast? = some u := by rw [hp2eq]; simp
      have := hroot_walk_ge p2 r2 u hr2 hru hlen2 hp2h hl2 hp2ch hp2nb
      omega
    · -- Glue p1 and p2.reverse at u!
      have hp2r_ch : IsAdjChain G p2.reverse := isAdjChain_reverse hp2ch
      have hp2r_nb : NoBacktrack p2.reverse := noBacktrack_reverse hp2nb
      have hp2r_eq : p2.reverse = u :: v :: pref2.reverse := by
        rw [hp2eq]
        simp [List.reverse_append, List.reverse_cons]
      have hp2r_l : p2.reverse.getLast? = some r2 := by
        rw [List.getLast?_reverse]; exact hp2h
      let Q := pref1 ++ [z, u] ++ v :: pref2.reverse
      have hQ_len : Q.length ≥ 2 := by simp [Q]; omega
      have hQ_h : Q.head? = some r1 := by
        rw [← hp1h, hp1eq]
        cases pref1 <;> simp [Q]
      have hQ_l : Q.getLast? = some r2 := by
        rw [← hp2r_l, hp2r_eq]
        have h1 : Q = (pref1 ++ [z, u]) ++ (v :: pref2.reverse) := rfl
        rw [h1, List.getLast?_append_of_ne_nil (pref1 ++ [z, u]) (List.cons_ne_nil v pref2.reverse)]
        simp [List.getLast?_cons_cons]
      have hQ_ch : IsAdjChain G Q := by
        have h1 : IsAdjChain G ((pref1 ++ [z]) ++ [u]) := by
          simpa [List.append_assoc, hp1eq] using hp1ch
        have h2 : IsAdjChain G (u :: v :: pref2.reverse) := hp2r_eq ▸ hp2r_ch
        simpa [Q, List.append_assoc] using isAdjChain_append h1 h2
      have hQ_nb : NoBacktrack Q := by
        exact noBacktrack_append (hp1eq ▸ hp1nb) (hp2r_eq ▸ hp2r_nb) hzv
      have hQ_w : wWeight b Q = wWeight b p1 + wWeight b p2 := by
        have hwa := wWeight_append b (pref1 ++ [z]) (v :: pref2.reverse) u
        have hrevw := wWeight_reverse b p2
        rw [hp2r_eq] at hrevw
        simpa [Q, List.append_assoc, hp1eq, ← hrevw] using hwa
      have hge := hroot_walk_ge Q r1 r2 hr1 hr2 hQ_len hQ_h hQ_l hQ_ch hQ_nb
      omega
  -- Walk-Step-1 (vertex): v ≠ z → q ≤ U u v + L u z
  have hStep1 : ∀ u v z, v ≠ z → q ≤ U u v + L u z := by
    intro u v z hvz
    dsimp only [L]
    suffices h : t u z ≤ U u v by omega
    rcases hU_mem u v with hUq | ⟨p, r, hr, hph, hpch, hpnb, ⟨pref, hpeq⟩, hpw⟩
    · rw [hUq]; exact ht_le_q u z
    · rw [← hpw]
      exact Nat.sInf_le (Or.inr (Or.inr ⟨p, r, v, hr, hvz, hph, hpch, hpnb, ⟨pref, hpeq⟩, rfl⟩))
  -- Walk-Step-2 (edge upper): G.Adj u v → L u v + U v u ≤ q + b (min u v, max u v)
  have hStep2 : ∀ u v, G.Adj u v → L u v + U v u ≤ q + b (min u v, max u v) := by
    intro u v huv
    dsimp only [L]
    suffices h : U v u ≤ t u v + b (min u v, max u v) by
      have := ht_le_q u v; omega
    rcases ht_mem u v with htq | ⟨hru, ht0⟩ | ⟨p, r, z, hr, hzv, hph, hpch, hpnb, ⟨pref, hpeq⟩, hpw⟩
    · have := hU_le_q v u; omega
    · -- Extend length-0 walk [u] to [u, v]
      have hmem : b (min u v, max u v) ∈ USet v u := by
        refine Or.inr ⟨[u, v], u, hru, rfl, ⟨huv, trivial⟩, trivial, ⟨[], rfl⟩, ?_⟩
        simp [wWeight]
      have hle : U v u ≤ b (min u v, max u v) := Nat.sInf_le hmem
      omega
    · -- Extend p = pref ++ [z, u] to pref ++ [z, u, v]
      let p' := pref ++ [z, u] ++ [v]
      have hp'h : p'.head? = some r := by
        rw [← hph, hpeq]
        cases pref <;> simp [p']
      have hp'ch : IsAdjChain G p' := by
        have h1 : IsAdjChain G ((pref ++ [z]) ++ [u]) := by
          simpa [List.append_assoc, hpeq] using hpch
        have h2 : IsAdjChain G [u, v] := ⟨huv, trivial⟩
        simpa [p', List.append_assoc] using isAdjChain_append h1 h2
      have hp'nb : NoBacktrack p' :=
        noBacktrack_append (hpeq ▸ hpnb) trivial hzv
      have hp'w : wWeight b p' = wWeight b p + b (min u v, max u v) := by
        have hwa := wWeight_append b (pref ++ [z]) [v] u
        simpa [p', List.append_assoc, hpeq, wWeight] using hwa
      have hmem : wWeight b p' ∈ USet v u :=
        Or.inr ⟨p', r, hr, hp'h, hp'ch, hp'nb, ⟨pref ++ [z], by simp [p', List.append_assoc]⟩, rfl⟩
      have hle : U v u ≤ wWeight b p' := Nat.sInf_le hmem
      omega
  -- Walk-Step-3 (edge lower): q ≤ U u v + L v u
  have hStep3 : ∀ u v, q ≤ U u v + L v u := by
    intro u v
    dsimp only [L]
    suffices h : t v u ≤ U u v by omega
    rcases hU_mem u v with hUq | ⟨p, r, hr, hph, hpch, hpnb, ⟨pref, hpeq⟩, hpw⟩
    · rw [hUq]; exact ht_le_q v u
    · cases hpr : pref.reverse with
      | nil =>
        have hpref : pref = [] := List.reverse_eq_nil_iff.mp hpr
        subst hpref
        simp only [List.nil_append] at hpeq
        subst hpeq
        simp only [List.head?_cons, Option.some.injEq] at hph
        subst hph
        have hmem : 0 ∈ tSet v u := Or.inr (Or.inl ⟨hr, rfl⟩)
        have hle : t v u ≤ 0 := Nat.sInf_le hmem
        omega
      | cons z pref_r =>
        have hpref : pref = pref_r.reverse ++ [z] := by
          have := congrArg List.reverse hpr
          simpa [List.reverse_cons] using this
        subst hpref
        let p' := pref_r.reverse ++ [z, v]
        have hp_eq' : p = p' ++ [u] := by simp [hpeq, p', List.append_assoc]
        have hp'h : p'.head? = some r := by
          rw [← hph, hp_eq']
          cases pref_r.reverse <;> simp [p']
        have hp'ch : IsAdjChain G p' := by
          have hsub : ∀ {l : List (Fin n)} {a : Fin n},
              IsAdjChain G (l ++ [a]) → IsAdjChain G l := by
            intro l a
            induction l with
            | nil => intro _; trivial
            | cons x t iht =>
              cases t with
              | nil => intro _; trivial
              | cons y t2 => rintro ⟨hxy, hr'⟩; exact ⟨hxy, iht hr'⟩
          exact hsub (hp_eq' ▸ hpch)
        have hp'nb_and_ne : NoBacktrack p' ∧ z ≠ u := by
          have hsub : ∀ {l : List (Fin n)} {a b c : Fin n},
              NoBacktrack (l ++ [a, b, c]) → NoBacktrack (l ++ [a, b]) ∧ a ≠ c := by
            intro l a b c
            induction l with
            | nil => rintro ⟨hac, _⟩; exact ⟨trivial, hac⟩
            | cons x t iht =>
              cases t with
              | nil =>
                rintro ⟨hxb, hac, _⟩
                exact ⟨⟨hxb, trivial⟩, hac⟩
              | cons y t2 =>
                intro hnb'
                simp only [List.cons_append] at hnb' ⊢
                cases t2 with
                | nil =>
                  rcases hnb' with ⟨h1, h2, h3, _⟩
                  exact ⟨⟨h1, h2, trivial⟩, h3⟩
                | cons w t3 =>
                  rcases hnb' with ⟨h1, h2⟩
                  have ⟨hn, hne⟩ := iht h2
                  exact ⟨⟨h1, hn⟩, hne⟩
          have hnb' : NoBacktrack (pref_r.reverse ++ [z, v, u]) := by
            have heq_l : p = pref_r.reverse ++ [z, v, u] := by simp [hp_eq', p', List.append_assoc]
            rw [← heq_l]; exact hpnb
          exact hsub hnb'
        have hp'w : wWeight b p' ≤ wWeight b p := by
          have hwa := wWeight_append b (pref_r.reverse ++ [z]) [u] v
          have h1 : wWeight b p = wWeight b p' + b (min v u, max v u) := by
            simpa [hp_eq', p', List.append_assoc, wWeight] using hwa
          omega
        have hmem : wWeight b p' ∈ tSet v u :=
          Or.inr (Or.inr ⟨p', r, z, hr, hp'nb_and_ne.2, hp'h, hp'ch, hp'nb_and_ne.1,
            ⟨pref_r.reverse, rfl⟩, rfl⟩)
        have hle : t v u ≤ wWeight b p' := Nat.sInf_le hmem
        omega
  -- Now define x u v := max (L u v) (min (U u v) (x0 u v))
  refine ⟨fun u v => max (L u v) (min (U u v) (x0 u v)), ?_, ?_, ?_⟩
  · -- Edge bounds
    intro u v huv
    have h0 := h0Edge u v huv
    have hLU1 := hL_le_U u v
    have hLU2 := hL_le_U v u
    have hU1 := hU_le_q u v
    have hU2 := hU_le_q v u
    have hs2a := hStep2 u v huv
    have hs2b := hStep2 v u (SimpleGraph.Adj.symm huv)
    rw [min_comm v u, max_comm v u] at hs2b
    have hs3a := hStep3 u v
    have hs3b := hStep3 v u
    simp only [Nat.max_def, Nat.min_def]
    refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩
  · -- Vertex bounds
    intro u v z huv huz hvz
    have h0 := h0Vert u v z huv huz hvz
    have hLU1 := hL_le_U u v
    have hLU2 := hL_le_U u z
    have hs1a := hStep1 u v z hvz
    have hs1b := hStep1 u z v hvz.symm
    simp only [Nat.max_def, Nat.min_def]
    split_ifs <;> omega
  · -- Port values
    intro l v hlv
    by_cases hl : l ∈ ({i, j} : Finset (Fin k))
    · simp only [hl, ↓reduceIte]
      have hrl : isRoot (ports l) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have ht0 : t (ports l) v = 0 :=
        Nat.eq_zero_of_le_zero (Nat.sInf_le (Or.inr (Or.inl ⟨hrl, rfl⟩)))
      have hLq : L (ports l) v = q := by dsimp only [L]; omega
      have hUq := hU_le_q (ports l) v
      have h0q := (h0Edge (ports l) v hlv).1
      omega
    · simp only [hl, ↓reduceIte]
      have h0v : x0 (ports l) v = 0 := by
        rw [h0Port l v hlv]; simp
      have hnotr : ¬ isRoot (ports l) := by
        intro hr
        rcases hr with heq | heq
        · exact hl (by rw [hval.2.2.1 heq]; simp)
        · exact hl (by rw [hval.2.2.1 heq]; simp)
      -- Since degree G (ports l) = 1 and G.Adj (ports l) v, v is the UNIQUE neighbor of ports l!
      have huniq : ∀ z, G.Adj (ports l) z → z = v := by
        intro z hz
        have hdeg1 : (Finset.univ.filter (fun w => G.Adj (ports l) w)).card = 1 :=
          (hval.2.2.2 (ports l)).mpr ⟨l, rfl⟩
        have hmem1 : v ∈ Finset.univ.filter (fun w => G.Adj (ports l) w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlv⟩
        have hmem2 : z ∈ Finset.univ.filter (fun w => G.Adj (ports l) w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rcases Finset.card_eq_one.mp hdeg1 with ⟨w0, hw0⟩
        rw [hw0, Finset.mem_singleton] at hmem1 hmem2
        exact hmem2.trans hmem1.symm
      have htq : t (ports l) v = q := by
        rcases ht_mem (ports l) v with h | ⟨hr, _⟩ | ⟨p, r, z, hr, hzv, hph, hpch, hpnb, ⟨pref, hpeq⟩, _⟩
        · exact h
        · exact (hnotr hr).elim
        · have hadj : G.Adj z (ports l) := by
            have hcr := isAdjChain_reverse hpch
            rw [hpeq] at hcr
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append] at hcr
            exact SimpleGraph.Adj.symm hcr.1
          exact (hzv (huniq z (SimpleGraph.Adj.symm hadj))).elim
      have hL0 : L (ports l) v = 0 := by dsimp only [L]; omega
      omega

/-! ### Part 2: Voronoi Minor & Cycle-Rank Lower Bound -/

private lemma lower_bound_cycle_rank {k n : Nat} {H : SimpleGraph (Fin k)}
    {G : SimpleGraph (Fin n)} {ports : Fin k → Fin n} {b : Fin n × Fin n → Nat} {q : Nat}
    (hk : 2 ≤ k) (hq : 2 ≤ q)
    (htri : ∀ i j z, H.Adj i j → H.Adj j z → ¬ H.Adj z i)
    (hval : valid G ports)
    (hequiv : ∀ S : Finset (Fin k), S.card ≤ 2 → (accepts G ports b q S ↔ independent H S)) :
    (edges H).card + (Finset.univ.image (fun i : Fin k => Finset.univ.filter (fun t => H.Reachable i t))).card - k ≤
      (edges G).card + 1 - n := by
  rcases hval with ⟨hn, hconn, hinj, hdeg1⟩
  have hval' : valid G ports := ⟨hn, hconn, hinj, hdeg1⟩
  have hacc0 : accepts G ports b q ∅ :=
    (hequiv ∅ (by simp)).mpr (fun i hi => by simp at hi)
  have hacci : ∀ i : Fin k, accepts G ports b q {i} := fun i =>
    (hequiv {i} (by simp)).mpr (fun a ha b' hb => by
      simp only [Finset.mem_singleton] at ha hb; subst a; subst b'; exact H.loopless.irrefl i)
  -- Exact pair distance equivalence: H.Adj i j ↔ distW G b (ports i) (ports j) < q
  have hadj_iff_distB : ∀ i j : Fin k, i ≠ j →
      (H.Adj i j ↔ distW G b (ports i) (ports j) < q) := by
    intro i j hij
    have hcard2 : ({i, j} : Finset (Fin k)).card ≤ 2 := by
      exact (Finset.card_insert_le i {j}).trans (by simp)
    have hind_iff : independent H {i, j} ↔ ¬ H.Adj i j := by
      constructor
      · intro hind; exact hind i (by simp) j (by simp)
      · intro hna a ha c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
        · exact H.loopless.irrefl _
        · exact hna
        · exact fun h => hna (SimpleGraph.Adj.symm h)
        · exact H.loopless.irrefl _
    have hacc_iff : accepts G ports b q {i, j} ↔ ¬ H.Adj i j :=
      (hequiv {i, j} hcard2).trans hind_iff
    constructor
    · intro hadj
      by_contra hge
      push Not at hge
      exact hacc_iff.mp (distB_ge_imp_accepts_pair hval' hacc0 hij (hacci i) (hacci j) hge) hadj
    · intro hlt
      by_contra hna
      have hacc : accepts G ports b q {i, j} := hacc_iff.mpr hna
      obtain ⟨p, hph, hpl, hpch, hpw⟩ := distW_mem hconn b (ports i) (ports j)
      have hpne : p ≠ [] := by intro h; simp [h] at hph
      obtain ⟨p', hp'ne, hp'nd, hp'ch, hp'h, hp'l, hp'w⟩ := loop_erase b p hpne hpch
      cases p' with
      | nil => exact (hp'ne rfl).elim
      | cons u rest =>
        cases rest with
        | nil =>
          have h1 : u = ports i := Option.some.inj (hp'h.trans hph)
          have h2 : u = ports j := Option.some.inj (hp'l.trans hpl)
          exact hij (hinj (h1.symm.trans h2))
        | cons v tail =>
          have hu : u = ports i := Option.some.inj (hp'h.trans hph)
          have hlast : (u :: v :: tail).getLast (by simp) = ports j := by
            have hgl := hp'l.trans hpl
            rw [List.getLast?_eq_some_getLast (by simp)] at hgl
            exact Option.some.inj hgl
          have hge := accepts_nbwalk_ge hacc (by simp) (by simp) hp'ch
            (nodup_noBacktrack hp'nd) hu hlast
          omega
  -- Scaled strictly positive edge weights w(e) = (n+1) * b(e) + 1, threshold Q = (n+1) * q
  let w : Fin n × Fin n → Nat := fun e => (n + 1) * b e + 1
  let Q : Nat := (n + 1) * q
  have hw_weight_eq : ∀ p : List (Fin n),
      wWeight w p = (n + 1) * wWeight b p + (p.length - 1) := by
    intro p
    induction p with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons c tail =>
        simp only [wWeight, w, List.length_cons, ih]
        cases tail <;> simp <;> ring
  have hadj_iff_distW : ∀ i j : Fin k, i ≠ j →
      (H.Adj i j ↔ distW G w (ports i) (ports j) < Q) := by
    intro i j hij
    rw [hadj_iff_distB i j hij]
    constructor
    · intro hlt
      obtain ⟨p, hph, hpl, hpch, hpw⟩ := distW_mem hconn b (ports i) (ports j)
      have hpne : p ≠ [] := by intro h; simp [h] at hph
      obtain ⟨p', hp'ne, hp'nd, hp'ch, hp'h, hp'l, hp'w⟩ := loop_erase b p hpne hpch
      have hplen : p'.length ≤ n := by
        calc p'.length = p'.toFinset.card := (List.toFinset_card_of_nodup hp'nd).symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = n := Finset.card_fin n
      have hle := distW_le w (hp'h.trans hph) (hp'l.trans hpl) hp'ch
      rw [hw_weight_eq] at hle
      dsimp only [Q]
      have : wWeight b p' ≤ q - 1 := by omega
      have hmul : (n + 1) * wWeight b p' ≤ (n + 1) * (q - 1) := Nat.mul_le_mul_left _ this
      have hq1 : (n + 1) * (q - 1) + (n + 1) = (n + 1) * q := by
        rw [← Nat.mul_add_one]; congr 1; omega
      omega
    · intro hlt
      obtain ⟨p, hph, hpl, hpch, hpw⟩ := distW_mem hconn w (ports i) (ports j)
      have hle := distW_le b hph hpl hpch
      rw [hw_weight_eq] at hpw
      dsimp only [Q] at hlt
      have h1 : (n + 1) * wWeight b p < (n + 1) * q := by omega
      have h2 : wWeight b p < q := (Nat.mul_lt_mul_left (by omega : 0 < n + 1)).mp h1
      omega
  -- Voronoi cells: owner u minimizes key(i, u) = (distW G w (ports i) u) * k + i.val
  let key : Fin n → Fin k → Nat := fun u i => distW G w (ports i) u * k + i.val
  have hk_pos : 0 < k := by omega
  have hkey_lt : ∀ u i j, key u i < key u j ↔
      distW G w (ports i) u < distW G w (ports j) u ∨
        (distW G w (ports i) u = distW G w (ports j) u ∧ i.val < j.val) := by
    intro u i j
    dsimp only [key]
    have hi := i.isLt; have hj := j.isLt
    constructor
    · intro h
      by_cases hd : distW G w (ports i) u < distW G w (ports j) u
      · exact Or.inl hd
      · right
        have hge : distW G w (ports j) u ≤ distW G w (ports i) u := Nat.le_of_not_lt hd
        by_cases heq : distW G w (ports i) u = distW G w (ports j) u
        · rw [heq] at h; exact ⟨heq, by omega⟩
        · exfalso
          have hgt : distW G w (ports j) u + 1 ≤ distW G w (ports i) u := by omega
          have hm := Nat.mul_le_mul_right k hgt
          rw [Nat.add_mul, one_mul] at hm
          omega
    · rintro (hlt | ⟨heq, hlt⟩)
      · have h1 : distW G w (ports i) u + 1 ≤ distW G w (ports j) u := hlt
        have hm := Nat.mul_le_mul_right k h1
        rw [Nat.add_mul, one_mul] at hm
        omega
      · rw [heq]; omega
  have hnonempty_k : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let owner : Fin n → Fin k := fun u =>
    Classical.choose (Finset.exists_min_image Finset.univ (key u) hnonempty_k)
  have howner_min : ∀ u j, key u (owner u) ≤ key u j := fun u j =>
    (Classical.choose_spec (Finset.exists_min_image Finset.univ (key u) hnonempty_k)).2 j
      (Finset.mem_univ j)
  have howner_dist_le : ∀ u j, distW G w (ports (owner u)) u ≤ distW G w (ports j) u := by
    intro u j
    have h := howner_min u j
    dsimp only [key] at h
    have hi := (owner u).isLt; have hj := j.isLt
    by_contra hlt; push Not at hlt
    have h1 : distW G w (ports j) u + 1 ≤ distW G w (ports (owner u)) u := hlt
    have hm := Nat.mul_le_mul_right k h1
    rw [Nat.add_mul, one_mul] at hm
    omega
  have hdistW_pos_of_ne : ∀ u v : Fin n, u ≠ v → 1 ≤ distW G w u v := by
    intro u v huv
    obtain ⟨p, hph, hpl, hpch, hpw⟩ := distW_mem hconn w u v
    cases p with
    | nil => simp at hph
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hph
        simp only [List.getLast?_singleton, Option.some.injEq] at hpl
        exact (huv (hph.symm.trans hpl)).elim
      | cons c tail =>
        rw [hw_weight_eq] at hpw
        simp only [List.length_cons] at hpw
        omega
  have howner_port : ∀ i : Fin k, owner (ports i) = i := by
    intro i
    have hle := howner_dist_le (ports i) i
    rw [distW_self] at hle
    by_contra hne
    have hpos := hdistW_pos_of_ne (ports (owner (ports i))) (ports i) (fun h => hne (hinj h))
    omega
  -- 1. Set E_int: internal edges of Voronoi cells (card = n - k)
  have hpar_cell : ∀ u : Fin n, u ≠ ports (owner u) →
      ∃ v : Fin n, G.Adj u v ∧ owner v = owner u ∧
        distW G w (ports (owner u)) v < distW G w (ports (owner u)) u := by
    intro u hne
    set i := owner u
    obtain ⟨p, hph, hpl, hpch, hpw⟩ := distW_mem hconn w (ports i) u
    cases hr : p.reverse with
    | nil =>
      have : p = [] := List.reverse_eq_nil_iff.mp hr
      simp [this] at hph
    | cons a tail =>
      cases tail with
      | nil =>
        have hp1 : p = [a] := by
          have := congrArg List.reverse hr; simpa using this
        subst hp1
        have h1 : a = ports i := Option.some.inj hph
        have h2 : a = u := Option.some.inj hpl
        exact (hne (h2.symm.trans h1)).elim
      | cons v rest =>
        have ha : a = u := by
          have h1 : p.reverse.head? = p.getLast? := List.head?_reverse
          rw [hr] at h1
          exact Option.some.inj (h1.trans hpl)
        subst a
        have hcr := isAdjChain_reverse hpch
        rw [hr] at hcr
        have huv : G.Adj u v := hcr.1
        let pref := (v :: rest).reverse
        have hp_eq : p = pref ++ [u] := by
          have := congrArg List.reverse hr
          simpa [pref, List.reverse_cons] using this
        have hpref_ne : pref ≠ [] := by simp [pref]
        have hpref_h : pref.head? = some (ports i) := by
          cases hpf : pref with
          | nil => exact (hpref_ne hpf).elim
          | cons x xs => rw [← hph, hp_eq, hpf]; rfl
        have hpref_l : pref.getLast? = some v := by simp [pref]
        have hpref_ch : IsAdjChain G pref := isAdjChain_reverse hcr.2
        have hpw_split : wWeight w p = wWeight w pref + w (min v u, max v u) := by
          have hwr := congrArg (wWeight w) hr
          rw [wWeight_reverse] at hwr
          rw [hwr, wWeight, wWeight_reverse, min_comm u v, max_comm u v, add_comm]
        have hdv_le : distW G w (ports i) v ≤ wWeight w pref :=
          distW_le w hpref_h hpref_l hpref_ch
        have hdu_le : distW G w (ports i) u ≤ distW G w (ports i) v + w (min v u, max v u) := by
          have htri' := distW_triangle hconn w (ports i) v u
          have hedge : distW G w v u ≤ w (min v u, max v u) := by
            have := distW_le w (p := [v, u]) rfl rfl ⟨SimpleGraph.Adj.symm huv, trivial⟩
            simpa [wWeight] using this
          omega
        have hdv_eq : distW G w (ports i) v + w (min v u, max v u) = distW G w (ports i) u := by
          omega
        have hlt : distW G w (ports i) v < distW G w (ports i) u := by
          have hw_pos : 1 ≤ w (min v u, max v u) := by dsimp only [w]; omega
          omega
        have hov : owner v = i := by
          by_contra hne'
          set j := owner v
          have hkj : key v j < key v i := by
            have hle : key v j ≤ key v i := howner_min v i
            have hne_key : key v j ≠ key v i := by
              intro heq
              dsimp only [key] at heq
              have hj := j.isLt; have hi' := i.isLt
              have hval_eq : j.val = i.val := by
                have hmod := congrArg (· % k) heq
                rw [Nat.mul_comm _ k, Nat.mul_comm _ k] at hmod
                simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj,
                  Nat.mod_eq_of_lt hi'] at hmod
                exact hmod
              exact hne' (Fin.ext hval_eq)
            omega
          have htri_j : distW G w (ports j) u ≤ distW G w (ports j) v + w (min v u, max v u) := by
            have h1 := distW_triangle hconn w (ports j) v u
            have h2 : distW G w v u ≤ w (min v u, max v u) := by
              have := distW_le w (p := [v, u]) rfl rfl ⟨SimpleGraph.Adj.symm huv, trivial⟩
              simpa [wWeight] using this
            omega
          rw [hkey_lt] at hkj
          have hku : key u j < key u i := by
            rw [hkey_lt]
            rcases hkj with h1 | ⟨h1, h2⟩
            · exact Or.inl (by omega)
            · by_cases hlt' : distW G w (ports j) u < distW G w (ports i) u
              · exact Or.inl hlt'
              · exact Or.inr ⟨by omega, h2⟩
          have hmin_u : key u i ≤ key u j := howner_min u j
          omega
        exact ⟨v, huv, hov, hlt⟩
  let nonPorts : Finset (Fin n) := Finset.univ.filter (fun u => u ≠ ports (owner u))
  have hnonPorts_eq : nonPorts = Finset.univ \ Finset.univ.image ports := by
    ext u
    simp only [nonPorts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_image]
    constructor
    · rintro hne ⟨i, rfl⟩
      exact hne (by rw [howner_port i])
    · intro hno heq
      exact hno ⟨owner u, heq.symm⟩
  have hnonPorts_card : nonPorts.card = n - k := by
    rw [hnonPorts_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
      Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let fInt : Fin n → Fin n × Fin n := fun u =>
    if h : u ≠ ports (owner u) then
      let v := Classical.choose (hpar_cell u h)
      (min u v, max u v)
    else (u, u)
  let E_int : Finset (Fin n × Fin n) := nonPorts.image fInt
  have hE_int_sub : E_int ⊆ edges G := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    have hne : u ≠ ports (owner u) := (Finset.mem_filter.mp hu).2
    simp only [fInt, dite_eq_left hne]
    set v := Classical.choose (hpar_cell u hne)
    have hv := Classical.choose_spec (hpar_cell u hne)
    have huv : u ≠ v := G.ne_of_adj hv.1
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact ⟨hlt, hv.1⟩
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact ⟨hgt, SimpleGraph.Adj.symm hv.1⟩
  have hE_int_same : ∀ e ∈ E_int, owner e.1 = owner e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    have hne : u ≠ ports (owner u) := (Finset.mem_filter.mp hu).2
    simp only [fInt, dite_eq_left hne]
    set v := Classical.choose (hpar_cell u hne)
    have hv := Classical.choose_spec (hpar_cell u hne)
    rcases le_total u v with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]; exact hv.2.1.symm
    · rw [min_eq_right hle, max_eq_left hle]; exact hv.2.1
  have hE_int_card : E_int.card = n - k := by
    rw [← hnonPorts_card]
    apply Finset.card_image_of_injOn
    intro u1 hu1 u2 hu2 heq
    have h1 : u1 ≠ ports (owner u1) := (Finset.mem_filter.mp hu1).2
    have h2 : u2 ≠ ports (owner u2) := (Finset.mem_filter.mp hu2).2
    simp only [fInt, dite_eq_left h1, dite_eq_left h2] at heq
    set v1 := Classical.choose (hpar_cell u1 h1)
    set v2 := Classical.choose (hpar_cell u2 h2)
    have hv1 := Classical.choose_spec (hpar_cell u1 h1)
    have hv2 := Classical.choose_spec (hpar_cell u2 h2)
    have hpair : ({u1, v1} : Finset (Fin n)) = {u2, v2} := by
      have hm := Prod.mk.inj heq
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases le_total u1 v1 with hle1 | hle1 <;> rcases le_total u2 v2 with hle2 | hle2
      · rw [min_eq_left hle1, min_eq_left hle2] at hm
        rw [max_eq_right hle1, max_eq_right hle2] at hm
        rw [hm.1, hm.2]
      · rw [min_eq_left hle1, min_eq_right hle2] at hm
        rw [max_eq_right hle1, max_eq_left hle2] at hm
        rw [hm.1, hm.2]; tauto
      · rw [min_eq_right hle1, min_eq_left hle2] at hm
        rw [max_eq_left hle1, max_eq_right hle2] at hm
        rw [hm.1, hm.2]; tauto
      · rw [min_eq_right hle1, min_eq_right hle2] at hm
        rw [max_eq_left hle1, max_eq_left hle2] at hm
        rw [hm.1, hm.2]
    have hmem : u1 ∈ ({u2, v2} : Finset (Fin n)) := hpair ▸ Finset.mem_insert_self u1 {v1}
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · rfl
    · have hu1v2 : u1 = v2 := Finset.mem_singleton.mp hmem'
      have hmem2 : u2 ∈ ({u1, v1} : Finset (Fin n)) := hpair.symm ▸ Finset.mem_insert_self u2 {v2}
      rcases Finset.mem_insert.mp hmem2 with h21 | h21'
      · exact h21.symm
      · have hu2v1 : u2 = v1 := Finset.mem_singleton.mp h21'
        have ho_eq : owner u1 = owner u2 := by rw [hu1v2, hv2.2.1]
        have hd1 : distW G w (ports (owner u1)) v1 < distW G w (ports (owner u1)) u1 := hv1.2.2
        have hd2 : distW G w (ports (owner u2)) v2 < distW G w (ports (owner u2)) u2 := hv2.2.2
        rw [← hu1v2, ← ho_eq] at hd2
        rw [← hu2v1] at hd1
        omega
  -- 2. Set E_H: one crossing edge per edge of H (triangle-free Voronoi argument!)
  have hH_cross : ∀ e ∈ edges H, ∃ ge ∈ edges G,
      (owner ge.1 = e.1 ∧ owner ge.2 = e.2) ∨ (owner ge.1 = e.2 ∧ owner ge.2 = e.1) := by
    intro ⟨i, j⟩ he
    simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hij_lt, hadj⟩
    have hij_ne : i ≠ j := ne_of_lt hij_lt
    have hltQ : distW G w (ports i) (ports j) < Q := (hadj_iff_distW i j hij_ne).mp hadj
    obtain ⟨p, hph, hpl, hpch, hpw⟩ := distW_mem hconn w (ports i) (ports j)
    -- Every vertex u ∈ p has owner u = i or owner u = j (otherwise triangle (i, j, owner u)!)
    have hp_owners : ∀ u ∈ p, owner u = i ∨ owner u = j := by
      intro u hu
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hu
      have hsplit : ∀ {a b' : List (Fin n)} {x : Fin n},
          IsAdjChain G (a ++ x :: b') → IsAdjChain G (a ++ [x]) ∧ IsAdjChain G (x :: b') := by
        intro a b' x
        induction a with
        | nil => intro h; exact ⟨trivial, h⟩
        | cons h1 t ihr =>
          cases t with
          | nil => rintro ⟨ha, hb⟩; exact ⟨⟨ha, trivial⟩, hb⟩
          | cons h2 t2 =>
            rintro ⟨ha, hb⟩; have ⟨c1, c2⟩ := ihr hb; exact ⟨⟨ha, c1⟩, c2⟩
      have ⟨hch1, hch2⟩ := hsplit hpch
      have h1h : (l1 ++ [u]).head? = some (ports i) := by
        rw [← hph]; cases l1 <;> simp
      have h1l : (l1 ++ [u]).getLast? = some u := by simp
      have h2h : (u :: l2).head? = some u := rfl
      have h2l : (u :: l2).getLast? = some (ports j) := by
        rw [← hpl, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      have hd1 : distW G w (ports i) u ≤ wWeight w (l1 ++ [u]) := distW_le w h1h h1l hch1
      have hd2 : distW G w u (ports j) ≤ wWeight w (u :: l2) := distW_le w h2h h2l hch2
      have hws : wWeight w (l1 ++ u :: l2) = wWeight w (l1 ++ [u]) + wWeight w (u :: l2) :=
        wWeight_append w l1 l2 u
      set z := owner u
      by_contra hnot
      push Not at hnot
      have hzi : distW G w (ports z) (ports i) < Q := by
        calc distW G w (ports z) (ports i)
            ≤ distW G w (ports z) u + distW G w u (ports i) := distW_triangle hconn w _ _ _
          _ ≤ distW G w (ports j) u + distW G w u (ports i) :=
              Nat.add_le_add_right (howner_dist_le u j) _
          _ = distW G w u (ports j) + distW G w (ports i) u := by
              rw [distW_symm hconn w (ports j) u, distW_symm hconn w u (ports i)]
          _ ≤ wWeight w (u :: l2) + wWeight w (l1 ++ [u]) := Nat.add_le_add hd2 hd1
          _ < Q := by omega
      have hzj : distW G w (ports z) (ports j) < Q := by
        calc distW G w (ports z) (ports j)
            ≤ distW G w (ports z) u + distW G w u (ports j) := distW_triangle hconn w _ _ _
          _ ≤ distW G w (ports i) u + distW G w u (ports j) :=
              Nat.add_le_add_right (howner_dist_le u i) _
          _ ≤ wWeight w (l1 ++ [u]) + wWeight w (u :: l2) := Nat.add_le_add hd1 hd2
          _ < Q := by omega
      have hadj_zi : H.Adj z i := (hadj_iff_distW z i hnot.1).mpr hzi
      have hadj_jz : H.Adj j z := (hadj_iff_distW j z (Ne.symm hnot.2)).mpr
        (by rw [distW_symm hconn w (ports j) (ports z)]; exact hzj)
      exact htri i j z hadj hadj_jz hadj_zi
    -- Walk p starts with owner = i and ends with owner = j, so some step crosses between i and j!
    have hstep : ∀ (l : List (Fin n)),
        IsAdjChain G l → (∀ u ∈ l, owner u = i ∨ owner u = j) →
        (∃ a, l.head? = some a ∧ owner a = i) →
        (∃ b', l.getLast? = some b' ∧ owner b' = j) →
        ∃ u v, G.Adj u v ∧ owner u = i ∧ owner v = j := by
      intro l
      induction l with
      | nil => rintro _ _ ⟨_, h, _⟩ _; simp at h
      | cons a rest ih =>
        intro hch hall ⟨a0, hha, hoa⟩ ⟨b0, hlb, hob⟩
        simp only [List.head?_cons, Option.some.injEq] at hha
        subst hha
        cases rest with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hlb
          subst hlb
          exact (hij_ne (hoa.symm.trans hob)).elim
        | cons c tail =>
          rcases hall c (by simp) with hoc | hoc
          · exact ih hch.2 (fun u hu => hall u (by simp [hu])) ⟨c, rfl, hoc⟩
              ⟨b0, by simpa [List.getLast?_cons_cons] using hlb, hob⟩
          · exact ⟨a, c, hch.1, hoa, hoc⟩
    obtain ⟨u, v, huv, hou, hov⟩ := hstep p hpch hp_owners
      ⟨ports i, hph, howner_port i⟩ ⟨ports j, hpl, howner_port j⟩
    have huv_ne : u ≠ v := G.ne_of_adj huv
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩, Or.inl ⟨hou, hov⟩⟩
    · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, SimpleGraph.Adj.symm huv⟩, Or.inr ⟨hov, hou⟩⟩
  let fH : Fin k × Fin k → Fin n × Fin n := fun e =>
    if h : e ∈ edges H then Classical.choose (hH_cross e h) else (⟨0, by omega⟩, ⟨0, by omega⟩)
  let E_H : Finset (Fin n × Fin n) := (edges H).image fH
  have hE_H_sub : E_H ⊆ edges G := by
    intro ge hge
    rcases Finset.mem_image.mp hge with ⟨e, he, rfl⟩
    simp only [fH, dite_eq_left he]
    exact (Classical.choose_spec (hH_cross e he)).1
  have hE_H_props : ∀ ge ∈ E_H, owner ge.1 ≠ owner ge.2 ∧ H.Reachable (owner ge.1) (owner ge.2) := by
    intro ge hge
    rcases Finset.mem_image.mp hge with ⟨⟨i, j⟩, he, rfl⟩
    simp only [fH, dite_eq_left he]
    have hspec := (Classical.choose_spec (hH_cross (i, j) he)).2
    have he' := (Finset.mem_filter.mp he).2
    rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨ne_of_lt he'.1, he'.2.reachable⟩
    · rw [h1, h2]; exact ⟨(ne_of_lt he'.1).symm, (SimpleGraph.Adj.symm he'.2).reachable⟩
  have hE_H_card : E_H.card = (edges H).card := by
    apply Finset.card_image_of_injOn
    intro e1 he1 e2 he2 heq
    have he1' : e1 ∈ edges H := he1
    have he2' : e2 ∈ edges H := he2
    simp only [fH, he1', he2', ↓reduceDIte] at heq
    have hs1 := (Classical.choose_spec (hH_cross e1 he1')).2
    have hs2 := (Classical.choose_spec (hH_cross e2 he2')).2
    rw [← heq] at hs2
    have hlt1 := (Finset.mem_filter.mp he1).2.1
    have hlt2 := (Finset.mem_filter.mp he2).2.1
    rcases hs1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hs2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
    · exfalso; have h1 := a1.symm.trans a2; have h2 := b1.symm.trans b2; rw [← h1, ← h2] at hlt2; exact lt_asymm hlt1 hlt2
    · exfalso; have h1 := a1.symm.trans a2; have h2 := b1.symm.trans b2; rw [← h1, ← h2] at hlt2; exact lt_asymm hlt1 hlt2
    · exact Prod.ext (b1.symm.trans b2) (a1.symm.trans a2)
  -- 3. Set E_bridge: c_H - 1 edges connecting distinct H-components inside connected G!
  let comp : Fin k → Finset (Fin k) := fun i => Finset.univ.filter (fun t => H.Reachable i t)
  let comps : Finset (Finset (Fin k)) := Finset.univ.image comp
  have hcomp_eq_iff : ∀ i j : Fin k, comp i = comp j ↔ H.Reachable i j := by
    intro i j
    constructor
    · intro h
      have hj : j ∈ comp j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl j⟩
      rw [← h] at hj
      exact (Finset.mem_filter.mp hj).2
    · intro hr
      ext t
      simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
  let rootC : Finset (Fin k) := comp ⟨0, hk_pos⟩
  -- For each A ∈ comps \ {rootC}, define cDist A = min length of walk in G from ports 0 to any u with comp (owner u) = A
  let cDist : Finset (Fin k) → Nat := fun A =>
    sInf { d | ∃ u : Fin n, comp (owner u) = A ∧ ∃ p : G.Walk (ports ⟨0, hk_pos⟩) u, p.length = d }
  have hcDist_mem : ∀ A ∈ comps,
      ∃ u : Fin n, comp (owner u) = A ∧ ∃ p : G.Walk (ports ⟨0, hk_pos⟩) u, p.length = cDist A := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    obtain ⟨p⟩ := hconn (ports ⟨0, hk_pos⟩) (ports i)
    exact Nat.sInf_mem (s := { d | ∃ u : Fin n, comp (owner u) = comp i ∧
      ∃ p : G.Walk (ports ⟨0, hk_pos⟩) u, p.length = d })
      ⟨p.length, ports i, by rw [howner_port i], p, rfl⟩
  have hcDist_le : ∀ {A : Finset (Fin k)} {u : Fin n} (hu : comp (owner u) = A)
      (p : G.Walk (ports ⟨0, hk_pos⟩) u), cDist A ≤ p.length := fun hu p =>
    Nat.sInf_le ⟨_, hu, p, rfl⟩
  have hbridge_edge : ∀ A ∈ comps.erase rootC,
      ∃ ge ∈ edges G,
        (comp (owner ge.1) = A ∧ cDist (comp (owner ge.2)) < cDist A) ∨
        (comp (owner ge.2) = A ∧ cDist (comp (owner ge.1)) < cDist A) := by
    intro A hA
    have hA_mem : A ∈ comps := (Finset.mem_erase.mp hA).2
    have hA_ne : A ≠ rootC := (Finset.mem_erase.mp hA).1
    obtain ⟨u, huA, p, hp⟩ := hcDist_mem A hA_mem
    generalize hr_eq : p.reverse = pr
    cases pr with
    | nil =>
      rw [howner_port] at huA
      exact (hA_ne huA.symm).elim
    | @cons _ v _ huv rest =>
      have hlen : rest.reverse.length + 1 = p.length := by
        have h := congrArg SimpleGraph.Walk.length hr_eq
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h
        rw [SimpleGraph.Walk.length_reverse]
        omega
      have hdv : cDist (comp (owner v)) < cDist A := by
        have hle := hcDist_le rfl rest.reverse
        omega
      have huv_ne : u ≠ v := G.ne_of_adj huv
      rcases lt_or_gt_of_ne huv_ne with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv⟩, Or.inl ⟨huA, hdv⟩⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, SimpleGraph.Adj.symm huv⟩, Or.inr ⟨huA, hdv⟩⟩
  let fB : Finset (Fin k) → Fin n × Fin n := fun A =>
    if h : A ∈ comps.erase rootC then Classical.choose (hbridge_edge A h)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  let E_bridge : Finset (Fin n × Fin n) := (comps.erase rootC).image fB
  have hE_bridge_sub : E_bridge ⊆ edges G := by
    intro ge hge
    rcases Finset.mem_image.mp hge with ⟨A, hA, rfl⟩
    simp only [fB, hA, ↓reduceDIte]
    exact (Classical.choose_spec (hbridge_edge A hA)).1
  have hE_bridge_diff : ∀ ge ∈ E_bridge, ¬ H.Reachable (owner ge.1) (owner ge.2) := by
    intro ge hge
    rcases Finset.mem_image.mp hge with ⟨A, hA, rfl⟩
    simp only [fB, hA, ↓reduceDIte]
    have hs := (Classical.choose_spec (hbridge_edge A hA)).2
    rw [← hcomp_eq_iff]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro heq
    · rw [← heq, h1] at h2; omega
    · rw [heq, h1] at h2; omega
  have hE_bridge_card : E_bridge.card = comps.card - 1 := by
    have hroot_mem : rootC ∈ comps := Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩
    have hc : (comps.erase rootC).card = comps.card - 1 := Finset.card_erase_of_mem hroot_mem
    rw [← hc]
    apply Finset.card_image_of_injOn
    intro A1 hA1 A2 hA2 heq
    have hA1' : A1 ∈ comps.erase rootC := hA1
    have hA2' : A2 ∈ comps.erase rootC := hA2
    simp only [fB, hA1', hA2', ↓reduceDIte] at heq
    have hs1 := (Classical.choose_spec (hbridge_edge A1 hA1')).2
    have hs2 := (Classical.choose_spec (hbridge_edge A2 hA2')).2
    rw [← heq] at hs2
    rcases hs1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hs2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact a1.symm.trans a2
    · rw [a2] at b1; rw [a1] at b2; omega
    · rw [a2] at b1; rw [a1] at b2; omega
    · exact a1.symm.trans a2
  -- Pairwise disjointness of E_int, E_H, E_bridge!
  have hd12 : Disjoint E_int E_H := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (hE_H_props e h2).1 (hE_int_same e h1)
  have hd13 : Disjoint E_int E_bridge := by
    rw [Finset.disjoint_left]
    intro e h1 h3
    exact hE_bridge_diff e h3 (by rw [hE_int_same e h1])
  have hd23 : Disjoint E_H E_bridge := by
    rw [Finset.disjoint_left]
    intro e h2 h3
    exact hE_bridge_diff e h3 (hE_H_props e h2).2
  have hunion_sub : E_int ∪ (E_H ∪ E_bridge) ⊆ edges G :=
    Finset.union_subset hE_int_sub (Finset.union_subset hE_H_sub hE_bridge_sub)
  have hcard_tot : E_int.card + E_H.card + E_bridge.card ≤ (edges G).card := by
    have hc1 := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
      Finset.card_union_of_disjoint hd23, ← add_assoc] at hc1
    exact hc1
  have hcomps_pos : 1 ≤ comps.card :=
    Finset.card_pos.mpr ⟨rootC, Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩⟩
  have hkn : k ≤ n := by
    calc k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
      _ = (Finset.univ.image ports).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  rw [hE_int_card, hE_H_card, hE_bridge_card] at hcard_tot
  change (edges H).card + comps.card - k ≤ (edges G).card + 1 - n
  omega

/-! ### Part 3: Explicit Subcubic Caterpillar Construction `J` -/

private def mkSpineAux {k m : Nat} {D : Fin k → Nat}
    (eV : Sigma (fun i : Fin k => Fin (D i + 1)) ≃ Fin m)
    (a : Fin k) : (s : Nat) → s ≤ D a → List (Fin m)
  | 0, _ => [eV ⟨a, ⟨0, by omega⟩⟩]
  | s + 1, hs => mkSpineAux eV a s (by omega) ++ [eV ⟨a, ⟨s + 1, by omega⟩⟩]

private lemma upper_bound_construction {k : Nat} (H : SimpleGraph (Fin k)) (q : Nat)
    (hk : 2 ≤ k) (hq : 2 ≤ q) :
    let comp := fun i : Fin k => Finset.univ.filter (fun t => H.Reachable i t)
    let r := (edges H).card + (Finset.univ.image comp).card - k
    let t := k + 2 * r - 2
    ∃ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
      valid J d ∧ (∀ v, degree J v ≤ 3) ∧ (∀ e ∈ edges J, c e = 0 ∨ c e = q - 1 ∨ c e = q) ∧
      (edges J).card + 1 - m = r ∧ (Finset.univ.filter (fun v => degree J v = 3)).card = t ∧
      ∀ S, accepts J d c q S ↔ independent H S := by
  intro comp r t
  have hk_pos : 0 < k := by omega
  let i0 : Fin k := ⟨0, hk_pos⟩
  let comps : Finset (Finset (Fin k)) := Finset.univ.image comp
  -- Representative of each component: minimum element
  have hcomp_ne : ∀ A ∈ comps, A.Nonempty := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl i⟩⟩
  let rep : Finset (Fin k) → Fin k := fun A =>
    if h : A.Nonempty then A.min' h else i0
  have hrep_mem : ∀ A ∈ comps, rep A ∈ A := fun A hA => by
    simp only [rep, dite_eq_left (hcomp_ne A hA)]
    exact Finset.min'_mem A (hcomp_ne A hA)
  -- Star of bridge edges from i0 to rep A for A ∈ comps.erase (comp i0)
  let B_set : Finset (Fin k) := (comps.erase (comp i0)).image rep
  have hB_not_reach : ∀ v ∈ B_set, ¬ H.Reachable i0 v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨A, hA, rfl⟩
    have hA_mem : A ∈ comps := (Finset.mem_erase.mp hA).2
    have hA_ne : A ≠ comp i0 := (Finset.mem_erase.mp hA).1
    have hrm := hrep_mem A hA_mem
    rcases Finset.mem_image.mp hA_mem with ⟨a, _, rfl⟩
    have hra : H.Reachable a (rep (comp a)) := (Finset.mem_filter.mp hrm).2
    intro h0r
    apply hA_ne
    ext x
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (h0r.trans hra.symm).trans h, fun h => (hra.trans h0r.symm).trans h⟩
  have hB_card : B_set.card = comps.card - 1 := by
    have h0mem : comp i0 ∈ comps := Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩
    rw [← Finset.card_erase_of_mem h0mem]
    apply Finset.card_image_of_injOn
    intro A1 hA1 A2 hA2 heq
    have h1m := hrep_mem A1 (Finset.mem_erase.mp hA1).2
    have h2m := hrep_mem A2 (Finset.mem_erase.mp hA2).2
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hA1).2 with ⟨a1, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hA2).2 with ⟨a2, _, rfl⟩
    have hr1 : H.Reachable a1 (rep (comp a1)) := (Finset.mem_filter.mp h1m).2
    have hr2 : H.Reachable a2 (rep (comp a2)) := (Finset.mem_filter.mp h2m).2
    rw [heq] at hr1
    ext x
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (hr2.trans hr1.symm).trans h, fun h => (hr1.trans hr2.symm).trans h⟩
  -- Supergraph Hplus = H ∪ star bridges from i0 to B_set
  let isBridge : Fin k → Fin k → Prop := fun a b =>
    (a = i0 ∧ b ∈ B_set) ∨ (b = i0 ∧ a ∈ B_set)
  let Hplus : SimpleGraph (Fin k) :=
    { Adj := fun a b => H.Adj a b ∨ isBridge a b
      symm := ⟨by
        intro a b h
        rcases h with h | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
        · exact Or.inl (SimpleGraph.Adj.symm h)
        · exact Or.inr (Or.inr ⟨rfl, hb⟩)
        · exact Or.inr (Or.inl ⟨rfl, ha⟩)⟩
      loopless := ⟨by
        intro a h
        rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
        · exact H.loopless.irrefl a h
        · exact hB_not_reach i0 ha (SimpleGraph.Reachable.refl i0)
        · exact hB_not_reach i0 ha (SimpleGraph.Reachable.refl i0)⟩ }
  have hH_disj_B : ∀ a b, H.Adj a b → ¬ isBridge a b := by
    intro a b hab hbr
    rcases hbr with ⟨rfl, hb⟩ | ⟨rfl, ha⟩
    · exact hB_not_reach b hb hab.reachable
    · exact hB_not_reach a ha (SimpleGraph.Adj.symm hab).reachable
  have hHplus_edges_card : (edges Hplus).card = (edges H).card + (comps.card - 1) := by
    let EB : Finset (Fin k × Fin k) := B_set.image (fun v => (i0, v))
    have hEB_sub : edges Hplus = edges H ∪ EB := by
      ext ⟨a, b⟩
      simp only [edges, Hplus, EB, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hab_lt, hadj | ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
        · exact Or.inl ⟨hab_lt, hadj⟩
        · exact Or.inr ⟨b, hb, rfl⟩
        · exfalso
          have : a.val < 0 := hab_lt
          omega
      · rintro (⟨hlt, hadj⟩ | ⟨v, hv, heq⟩)
        · exact ⟨hlt, Or.inl hadj⟩
        · injection heq with h1 h2; subst h1; subst h2
          have hv0 : v ≠ i0 := fun h => hB_not_reach v hv (by rw [h])
          have hlt : i0 < v := by
            change (0 : Nat) < v.val
            have : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
            omega
          exact ⟨hlt, Or.inr (Or.inl ⟨rfl, hv⟩)⟩
    have hdisj : Disjoint (edges H) EB := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h2 with ⟨v, hv, heq⟩
      injection heq with h1' h2'; subst h1'; subst h2'
      exact hH_disj_B i0 v (Finset.mem_filter.mp h1).2.2 (Or.inl ⟨rfl, hv⟩)
    have hEB_card : EB.card = B_set.card := by
      apply Finset.card_image_of_injective
      intro x y h; exact (Prod.mk.inj h).2
    rw [hEB_sub, Finset.card_union_of_disjoint hdisj, hEB_card, hB_card]
  have hHplus_conn : Hplus.Connected := by
    have hreach_sub : ∀ {a b : Fin k}, H.Reachable a b → Hplus.Reachable a b := by
      intro a b hr
      obtain ⟨w⟩ := hr
      exact ⟨w.mapLe (fun _ _ h => Or.inl h)⟩
    have hreach0 : ∀ a : Fin k, Hplus.Reachable i0 a := by
      intro a
      by_cases ha : comp a = comp i0
      · have h0a : H.Reachable i0 a := by
          have ha_mem : a ∈ comp a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl a⟩
          rw [ha] at ha_mem
          exact (Finset.mem_filter.mp ha_mem).2
        exact hreach_sub h0a
      · have hA : comp a ∈ comps.erase (comp i0) :=
          Finset.mem_erase.mpr ⟨ha, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
        have hrm : rep (comp a) ∈ comp a := hrep_mem (comp a) (Finset.mem_erase.mp hA).2
        have hra : H.Reachable a (rep (comp a)) := (Finset.mem_filter.mp hrm).2
        have h0r : Hplus.Adj i0 (rep (comp a)) :=
          Or.inr (Or.inl ⟨rfl, Finset.mem_image.mpr ⟨comp a, hA, rfl⟩⟩)
        exact h0r.reachable.trans (hreach_sub hra.symm)
    exact { preconnected := fun a b => (hreach0 a).symm.trans (hreach0 b), nonempty := ⟨i0⟩ }
  -- For each i : Fin k, D i = degree Hplus i ≥ 1, and index its Hplus-neighbors by Fin (D i)
  let Nbr : Fin k → Finset (Fin k) := fun i => Finset.univ.filter (fun j => Hplus.Adj i j)
  let D : Fin k → Nat := fun i => (Nbr i).card
  have hD_pos : ∀ i : Fin k, 1 ≤ D i := fun i => by
    have heq : D i = degree Hplus i := by
      dsimp only [D, Nbr, degree]
      congr 1
      ext j
      simp
    rw [heq]
    exact degree_pos_of_connected hk hHplus_conn i
  let nbrEquiv : ∀ i : Fin k, { j : Fin k // j ∈ Nbr i } ≃ Fin (D i) :=
    fun i => Fintype.equivFinOfCardEq (by simp [D])
  -- Slot index of neighbor j at vertex i (when Hplus.Adj i j)
  let slot : ∀ (i j : Fin k), Hplus.Adj i j → Fin (D i) := fun i j hij =>
    nbrEquiv i ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  have hslot_inj : ∀ i j1 j2 (h1 : Hplus.Adj i j1) (h2 : Hplus.Adj i j2),
      slot i j1 h1 = slot i j2 h2 → j1 = j2 := by
    intro i j1 j2 h1 h2 heq
    have := (nbrEquiv i).injective heq
    exact congrArg Subtype.val this
  -- Vertex type V = Sigma (fun i : Fin k => Fin (D i + 1))
  let V := Sigma (fun i : Fin k => Fin (D i + 1))
  let isSpineAdj : V → V → Prop := fun u v =>
    u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)
  let isExtAdj : V → V → Prop := fun u v =>
    ∃ h : Hplus.Adj u.1 v.1,
      u.2.val = (slot u.1 v.1 h).val + 1 ∧ v.2.val = (slot v.1 u.1 (SimpleGraph.Adj.symm h)).val + 1
  let JV : SimpleGraph V :=
    { Adj := fun u v => isSpineAdj u v ∨ isExtAdj u v
      symm := ⟨by
        intro u v h
        rcases h with ⟨h1, h2 | h2⟩ | ⟨hadj, h1, h2⟩
        · exact Or.inl ⟨h1.symm, Or.inr h2⟩
        · exact Or.inl ⟨h1.symm, Or.inl h2⟩
        · exact Or.inr ⟨SimpleGraph.Adj.symm hadj, h2, h1⟩⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨_, h1 | h1⟩ | ⟨hadj, _, _⟩
        · omega
        · omega
        · exact Hplus.loopless.irrefl u.1 hadj⟩ }
  -- Exact neighbor sets in JV for every vertex u = ⟨i, s⟩!
  have hJV_deg_port : ∀ i : Fin k,
      (Finset.univ.filter (fun v : V => JV.Adj ⟨i, ⟨0, by omega⟩⟩ v)).card = 1 := by
    intro i
    have hD1 := hD_pos i
    let u1 : V := ⟨i, ⟨1, by omega⟩⟩
    have hset : Finset.univ.filter (fun v : V => JV.Adj ⟨i, ⟨0, by omega⟩⟩ v) = {u1} := by
      ext ⟨j, s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, JV,
        isSpineAdj, isExtAdj, u1]
      constructor
      · rintro (⟨rfl, h | h⟩ | ⟨_, h, _⟩)
        · have hs : s = ⟨1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [hs]
        · omega
        · omega
      · intro heq
        injection heq with h1 h2
        subst h1
        have h2' := eq_of_heq h2
        rw [h2']
        exact Or.inl ⟨rfl, Or.inl rfl⟩
    rw [hset, Finset.card_singleton]
  have hJV_deg_last : ∀ i : Fin k,
      (Finset.univ.filter (fun v : V => JV.Adj ⟨i, ⟨D i, by omega⟩⟩ v)).card = 2 := by
    intro i
    have hD1 := hD_pos i
    let u_prev : V := ⟨i, ⟨D i - 1, by omega⟩⟩
    let j_ext := ((nbrEquiv i).symm ⟨D i - 1, by omega⟩).1
    have hj_adj : Hplus.Adj i j_ext :=
      (Finset.mem_filter.mp ((nbrEquiv i).symm ⟨D i - 1, by omega⟩).2).2
    let u_ext : V := ⟨j_ext, ⟨(slot j_ext i (SimpleGraph.Adj.symm hj_adj)).val + 1, by
      have := (slot j_ext i (SimpleGraph.Adj.symm hj_adj)).isLt; omega⟩⟩
    have hne : u_prev ≠ u_ext := by
      intro h
      have h1 : i = j_ext := congrArg Sigma.fst h
      rw [← h1] at hj_adj
      exact Hplus.loopless.irrefl i hj_adj
    have hset : Finset.univ.filter (fun v : V => JV.Adj ⟨i, ⟨D i, by omega⟩⟩ v) =
        {u_prev, u_ext} := by
      ext ⟨j, s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, JV, isSpineAdj, isExtAdj]
      constructor
      · rintro (⟨rfl, h | h⟩ | ⟨hadj, h1, h2⟩)
        · have := s.isLt; omega
        · left
          have hs : s = ⟨D i - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [hs]
        · right
          have hslot_eq : slot i j hadj = ⟨D i - 1, by omega⟩ := Fin.ext (by simp only; omega)
          have hj_eq : j = j_ext := by
            have := congrArg (fun x => ((nbrEquiv i).symm x).1) hslot_eq
            simpa [slot, j_ext] using this
          rcases hj_eq with rfl
          have hs : s = ⟨(slot j_ext i (SimpleGraph.Adj.symm hj_adj)).val + 1, by
              have := (slot j_ext i (SimpleGraph.Adj.symm hj_adj)).isLt; omega⟩ := Fin.ext h2
          rw [hs]
      · rintro (heq | heq)
        · injection heq with h1 h2; subst h1; have h2' := eq_of_heq h2; rw [h2']
          exact Or.inl ⟨rfl, Or.inr (by simp only; omega)⟩
        · injection heq with h1 h2; subst h1; have h2' := eq_of_heq h2; rw [h2']
          refine Or.inr ⟨hj_adj, ?_, rfl⟩
          have hslot_val : (slot i j_ext hj_adj).val = D i - 1 := by
            have : slot i j_ext hj_adj = ⟨D i - 1, by omega⟩ := by
              dsimp only [slot, j_ext]
              exact (nbrEquiv i).apply_symm_apply _
            rw [this]
          omega
    rw [hset, Finset.card_pair hne]
  have hJV_deg_mid : ∀ (i : Fin k) (s : Fin (D i + 1)), 1 ≤ s.val → s.val < D i →
      (Finset.univ.filter (fun v : V => JV.Adj ⟨i, s⟩ v)).card = 3 := by
    intro i s hs1 hs2
    let u_prev : V := ⟨i, ⟨s.val - 1, by omega⟩⟩
    let u_next : V := ⟨i, ⟨s.val + 1, by omega⟩⟩
    let j_ext := ((nbrEquiv i).symm ⟨s.val - 1, by omega⟩).1
    have hj_adj : Hplus.Adj i j_ext :=
      (Finset.mem_filter.mp ((nbrEquiv i).symm ⟨s.val - 1, by omega⟩).2).2
    let u_ext : V := ⟨j_ext, ⟨(slot j_ext i (SimpleGraph.Adj.symm hj_adj)).val + 1, by
      have := (slot j_ext i (SimpleGraph.Adj.symm hj_adj)).isLt; omega⟩⟩
    have hne1 : u_prev ≠ u_next := by
      intro h; have h2 := eq_of_heq (Sigma.mk.inj h).2
      have hv := congrArg Fin.val h2; simp only at hv; omega
    have hne2 : u_prev ≠ u_ext := by
      intro h; have h1 : i = j_ext := congrArg Sigma.fst h; rw [← h1] at hj_adj
      exact Hplus.loopless.irrefl i hj_adj
    have hne3 : u_next ≠ u_ext := by
      intro h; have h1 : i = j_ext := congrArg Sigma.fst h; rw [← h1] at hj_adj
      exact Hplus.loopless.irrefl i hj_adj
    have hset : Finset.univ.filter (fun v : V => JV.Adj ⟨i, s⟩ v) =
        {u_prev, u_next, u_ext} := by
      ext ⟨j, t'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, JV, isSpineAdj, isExtAdj]
      constructor
      · rintro (⟨rfl, h | h⟩ | ⟨hadj, h1, h2⟩)
        · right; left
          have ht : t' = ⟨s.val + 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [ht]
        · left
          have ht : t' = ⟨s.val - 1, by omega⟩ := Fin.ext (by simp only; omega)
          rw [ht]
        · right; right
          have hslot_eq : slot i j hadj = ⟨s.val - 1, by omega⟩ := Fin.ext (by simp only; omega)
          have hj_eq : j = j_ext := by
            have := congrArg (fun x => ((nbrEquiv i).symm x).1) hslot_eq
            simpa [slot, j_ext] using this
          rcases hj_eq with rfl
          have ht : t' = ⟨(slot j_ext i (SimpleGraph.Adj.symm hj_adj)).val + 1, by
              have := (slot j_ext i (SimpleGraph.Adj.symm hj_adj)).isLt; omega⟩ := Fin.ext h2
          rw [ht]
      · rintro (heq | heq | heq)
        · injection heq with h1 h2; subst h1; have h2' := eq_of_heq h2; rw [h2']
          exact Or.inl ⟨rfl, Or.inr (by simp only; omega)⟩
        · injection heq with h1 h2; subst h1; have h2' := eq_of_heq h2; rw [h2']
          exact Or.inl ⟨rfl, Or.inl rfl⟩
        · injection heq with h1 h2; subst h1; have h2' := eq_of_heq h2; rw [h2']
          refine Or.inr ⟨hj_adj, ?_, rfl⟩
          have hslot_val : (slot i j_ext hj_adj).val = s.val - 1 := by
            have : slot i j_ext hj_adj = ⟨s.val - 1, by omega⟩ := by
              dsimp only [slot, j_ext]
              exact (nbrEquiv i).apply_symm_apply _
            rw [this]
          omega
    rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
  -- Connectedness of JV
  have hJV_conn : JV.Connected := by
    have hspine_reach : ∀ (i : Fin k) (s : Fin (D i + 1)),
        JV.Reachable ⟨i, ⟨0, by omega⟩⟩ ⟨i, s⟩ := by
      intro i ⟨sv, hsv⟩
      induction sv with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ sv' ih =>
        have hstep : JV.Adj ⟨i, ⟨sv', by omega⟩⟩ ⟨i, ⟨sv' + 1, hsv⟩⟩ :=
          Or.inl ⟨rfl, Or.inl rfl⟩
        exact (ih (by omega)).trans hstep.reachable
    have hport_reach : ∀ a b : Fin k, Hplus.Adj a b →
        JV.Reachable ⟨a, ⟨0, by omega⟩⟩ ⟨b, ⟨0, by omega⟩⟩ := by
      intro a b hab
      let sa : Fin (D a + 1) := ⟨(slot a b hab).val + 1, by have := (slot a b hab).isLt; omega⟩
      let sb : Fin (D b + 1) := ⟨(slot b a (SimpleGraph.Adj.symm hab)).val + 1, by
        have := (slot b a (SimpleGraph.Adj.symm hab)).isLt; omega⟩
      have hext : JV.Adj ⟨a, sa⟩ ⟨b, sb⟩ := Or.inr ⟨hab, rfl, rfl⟩
      exact (hspine_reach a sa).trans (hext.reachable.trans (hspine_reach b sb).symm)
    have hport_all : ∀ a b : Fin k,
        JV.Reachable ⟨a, ⟨0, by omega⟩⟩ ⟨b, ⟨0, by omega⟩⟩ := by
      intro a b
      obtain ⟨w⟩ := hHplus_conn a b
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy _ ih => exact (hport_reach x y hxy).trans ih
    haveI : Nonempty V := ⟨⟨i0, ⟨0, by omega⟩⟩⟩
    exact { preconnected := fun ⟨a, sa⟩ ⟨b, sb⟩ =>
      (hspine_reach a sa).symm.trans ((hport_all a b).trans (hspine_reach b sb)) }
  -- Transport JV along eV : V ≃ Fin m
  let m : Nat := Fintype.card V
  let eV : V ≃ Fin m := Fintype.equivFin V
  let J : SimpleGraph (Fin m) :=
    { Adj := fun a b => JV.Adj (eV.symm a) (eV.symm b)
      symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
      loopless := ⟨fun _ h => JV.loopless.irrefl _ h⟩ }
  let d : Fin k → Fin m := fun i => eV ⟨i, ⟨0, by omega⟩⟩
  let cV : V → V → Nat := fun u v =>
    if u.1 = v.1 then 0 else if H.Adj u.1 v.1 then q - 1 else q
  let c : Fin m × Fin m → Nat := fun e => cV (eV.symm e.1) (eV.symm e.2)
  have hm_eq : m = k + 2 * (edges Hplus).card := by
    have h1 : m = ∑ i : Fin k, (D i + 1) := by
      dsimp only [m, V]; rw [Fintype.card_sigma]; simp
    have h2 : ∑ i : Fin k, D i = 2 * (edges Hplus).card := by
      have hcongr : ∑ i : Fin k, D i = ∑ i : Fin k, degree Hplus i := by
        apply Finset.sum_congr rfl; intro i _
        dsimp only [D, Nbr, degree]; congr 1; ext j; simp
      rw [hcongr]
      exact handshaking Hplus
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, h2,
      add_comm]
  have hdeg_J : ∀ u : V, degree J (eV u) = (Finset.univ.filter (fun v : V => JV.Adj u v)).card := by
    intro u
    apply Finset.card_bij (fun w _ => eV.symm w)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, eV.symm_apply_apply] at hw ⊢
      exact hw
    · intro w1 _ w2 _ h; exact eV.symm.injective h
    · intro v hv
      refine ⟨eV v, ?_, eV.symm_apply_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, J, eV.symm_apply_apply] at hv ⊢
      exact hv
  have hJ_deg_cases : ∀ u : V,
      (u.2.val = 0 ∧ degree J (eV u) = 1) ∨
      (u.2.val = D u.1 ∧ degree J (eV u) = 2) ∨
      (1 ≤ u.2.val ∧ u.2.val < D u.1 ∧ degree J (eV u) = 3) := by
    intro ⟨i, s⟩
    rw [hdeg_J]
    by_cases h0 : s.val = 0
    · left
      have hs : s = ⟨0, by omega⟩ := Fin.ext h0
      rw [hs]; exact ⟨rfl, hJV_deg_port i⟩
    · by_cases hlast : s.val = D i
      · right; left
        have hs : s = ⟨D i, by omega⟩ := Fin.ext hlast
        rw [hs]; exact ⟨rfl, hJV_deg_last i⟩
      · right; right
        have hlt : s.val < D i + 1 := s.isLt
        have hs1 : 1 ≤ s.val := by omega
        have hs2 : s.val < D i := by omega
        exact ⟨hs1, hs2, hJV_deg_mid i s hs1 hs2⟩
  have hvalid_J : valid J d := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hhe : 1 ≤ (edges Hplus).card := by
        have := connected_edges_ge (by omega : 1 ≤ k) hHplus_conn; omega
      omega
    · have : Nonempty (Fin m) := ⟨d i0⟩
      refine { preconnected := fun a b => ?_ }
      obtain ⟨w⟩ := hJV_conn (eV.symm a) (eV.symm b)
      let f_hom : JV →g J := ⟨eV, fun {x y} h => by simpa [J] using h⟩
      have hw' : J.Walk (eV (eV.symm a)) (eV (eV.symm b)) := w.map f_hom
      exact ⟨hw'.copy (eV.apply_symm_apply a) (eV.apply_symm_apply b)⟩
    · intro i1 i2 heq
      have h := eV.injective heq
      exact congrArg Sigma.fst h
    · intro u
      obtain ⟨v, rfl⟩ := eV.surjective u
      constructor
      · intro hd1
        rcases hJ_deg_cases v with ⟨hv0, _⟩ | ⟨_, h2⟩ | ⟨_, _, h3⟩
        · refine ⟨v.1, ?_⟩
          dsimp only [d]
          congr 1
          cases v with
          | mk i s =>
            simp only at hv0
            congr 1; exact Fin.ext hv0.symm
        · omega
        · omega
      · rintro ⟨i, hi⟩
        rw [← hi]
        rw [hdeg_J]
        exact hJV_deg_port i
  have hsub_J : ∀ v, degree J v ≤ 3 := by
    intro v
    obtain ⟨u, rfl⟩ := eV.surjective v
    rcases hJ_deg_cases u with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have hcost_J : ∀ e ∈ edges J, c e = 0 ∨ c e = q - 1 ∨ c e = q := by
    intro e _
    dsimp only [c, cV]
    split_ifs <;> simp
  have hJ_edges_card : (edges J).card = 3 * (edges Hplus).card := by
    have hsum_J : ∑ v : Fin m, degree J v = ∑ u : V, (Finset.univ.filter (fun w : V => JV.Adj u w)).card := by
      rw [← eV.sum_comp (fun v => degree J v)]
      exact Finset.sum_congr rfl (fun u _ => hdeg_J u)
    have hsum_V : ∑ u : V, (Finset.univ.filter (fun w : V => JV.Adj u w)).card =
        ∑ i : Fin k, 3 * D i := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      have hD1 := hD_pos i
      have hterm : ∀ s : Fin (D i + 1),
          (Finset.univ.filter (fun w : V => JV.Adj ⟨i, s⟩ w)).card =
          if s.val = 0 then 1 else if s.val = D i then 2 else 3 := by
        intro s
        rw [← hdeg_J ⟨i, s⟩]
        rcases hJ_deg_cases ⟨i, s⟩ with ⟨h0, hd⟩ | ⟨hl, hd⟩ | ⟨h1, h2, hd⟩
        · dsimp only at h0; simp only [h0, ↓reduceIte]; exact hd
        · dsimp only at hl; have hne0 : D i ≠ 0 := by omega
          simp only [hl, hne0, ↓reduceIte]; exact hd
        · dsimp only at h1 h2
          have hne0 : s.val ≠ 0 := by omega
          have hnel : s.val ≠ D i := by omega
          simp only [hne0, hnel, ↓reduceIte]; exact hd
      rw [Finset.sum_congr rfl (fun s _ => hterm s)]
      let s0 : Fin (D i + 1) := ⟨0, by omega⟩
      let sL : Fin (D i + 1) := ⟨D i, by omega⟩
      have h0 : s0 ∈ Finset.univ := Finset.mem_univ _
      have hL : sL ∈ Finset.univ.erase s0 := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, s0, sL]
        omega
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hL]
      have hne0 : D i ≠ 0 := by omega
      simp only [s0, sL, hne0, ↓reduceIte]
      have hrest : ∑ x ∈ (Finset.univ.erase s0).erase sL,
          (if x.val = 0 then 1 else if x.val = D i then 2 else 3) =
          ∑ _x ∈ (Finset.univ.erase s0).erase sL, 3 := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx1 : x ≠ sL := (Finset.mem_erase.mp hx).1
        have hx2 : x ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have h1 : x.val ≠ 0 := fun h => hx2 (Fin.ext h)
        have h2 : x.val ≠ D i := fun h => hx1 (Fin.ext h)
        simp only [h1, h2, ↓reduceIte]
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hL,
        Finset.card_erase_of_mem h0, Finset.card_fin]
      omega
    have hhs_J := handshaking J
    have hhs_H : ∑ i : Fin k, D i = 2 * (edges Hplus).card := by
      have hcongr : ∑ i : Fin k, D i = ∑ i : Fin k, degree Hplus i := by
        apply Finset.sum_congr rfl; intro i _
        dsimp only [D, Nbr, degree]; congr 1; ext j; simp
      rw [hcongr]
      exact handshaking Hplus
    have hmul3 : ∑ i : Fin k, 3 * D i = 3 * ∑ i : Fin k, D i := (Finset.mul_sum _ _ _).symm
    omega
  have hrank_J : (edges J).card + 1 - m = r := by
    have hcomps_pos : 1 ≤ comps.card :=
      Finset.card_pos.mpr ⟨comp i0, Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩⟩
    have hH_edges_ge : k ≤ (edges Hplus).card + 1 := connected_edges_ge (by omega : 1 ≤ k) hHplus_conn
    dsimp only [r]
    rw [hJ_edges_card, hm_eq, hHplus_edges_card]
    rw [hHplus_edges_card] at hH_edges_ge
    change 3 * ((edges H).card + (comps.card - 1)) + 1 - (k + 2 * ((edges H).card + (comps.card - 1))) =
      (edges H).card + comps.card - k
    omega
  have hdeg3_J : (Finset.univ.filter (fun v => degree J v = 3)).card = t := by
    have hsub3 := subcubic_deg3_eq hvalid_J hsub_J
    rw [hrank_J] at hsub3
    dsimp only [t]
    omega
  -- Finally: accepts J d c q S ↔ independent H S!
  have hacc_J : ∀ S : Finset (Fin k), accepts J d c q S ↔ independent H S := by
    intro S
    constructor
    · -- Forward: if i, j ∈ S and H.Adj i j, construct explicit 0 + (q-1) + 0 path of weight q-1 < q!
      intro hacc i hi j hj hij
      have hij_plus : Hplus.Adj i j := Or.inl hij
      let si : Nat := (slot i j hij_plus).val + 1
      let sj : Nat := (slot j i (SimpleGraph.Adj.symm hij_plus)).val + 1
      have hsi_le : si ≤ D i := by have := (slot i j hij_plus).isLt; omega
      have hsj_le : sj ≤ D j := by have := (slot j i (SimpleGraph.Adj.symm hij_plus)).isLt; omega
      -- Build spine path from 0 to s on caterpillar a using mkSpineAux
      let mkSpine := mkSpineAux eV
      have hmk_head : ∀ (a : Fin k) (s : Nat) (hs : s ≤ D a),
          (mkSpine a s hs).head? = some (d a) := by
        intro a s
        induction s with
        | zero => intro _; rfl
        | succ s' ih =>
          intro hs
          change (mkSpine a s' (by omega) ++ [eV ⟨a, ⟨s' + 1, by omega⟩⟩]).head? = some (d a)
          have hne : mkSpine a s' (by omega) ≠ [] := by
            intro h; have := ih (by omega); simp [h] at this
          cases hsp : mkSpine a s' (by omega) with
          | nil => exact (hne hsp).elim
          | cons x xs =>
            have hih := ih (by omega)
            rw [hsp] at hih
            exact hih
      have hmk_last : ∀ (a : Fin k) (s : Nat) (hs : s ≤ D a),
          (mkSpine a s hs).getLast? = some (eV ⟨a, ⟨s, by omega⟩⟩) := by
        intro a s hs
        cases s with
        | zero => rfl
        | succ s' =>
          change (mkSpine a s' (by omega) ++ [eV ⟨a, ⟨s' + 1, by omega⟩⟩]).getLast? = _
          simp
      have hmk_ch : ∀ (a : Fin k) (s : Nat) (hs : s ≤ D a),
          IsAdjChain J (mkSpine a s hs) := by
        intro a s
        induction s with
        | zero => intro _; trivial
        | succ s' ih =>
          intro hs
          change IsAdjChain J (mkSpine a s' (by omega) ++ [eV ⟨a, ⟨s' + 1, by omega⟩⟩])
          have hprev := ih (by omega)
          have hne : mkSpine a s' (by omega) ≠ [] := by
            intro h; have := hmk_head a s' (by omega); simp [h] at this
          have hlast : (mkSpine a s' (by omega)).getLast hne = eV ⟨a, ⟨s', by omega⟩⟩ := by
            have := hmk_last a s' (by omega)
            rw [List.getLast?_eq_some_getLast hne] at this
            exact Option.some.inj this
          have hsplit : mkSpine a s' (by omega) =
              (mkSpine a s' (by omega)).dropLast ++ [eV ⟨a, ⟨s', by omega⟩⟩] := by
            rw [← hlast, List.dropLast_append_getLast hne]
          have hadj : J.Adj (eV ⟨a, ⟨s', by omega⟩⟩) (eV ⟨a, ⟨s' + 1, by omega⟩⟩) := by
            simp only [J, eV.symm_apply_apply]
            exact Or.inl ⟨rfl, Or.inl rfl⟩
          rw [hsplit, List.append_assoc]
          have h2 : IsAdjChain J [eV ⟨a, ⟨s', by omega⟩⟩, eV ⟨a, ⟨s' + 1, by omega⟩⟩] := ⟨hadj, trivial⟩
          exact isAdjChain_append (hsplit ▸ hprev) h2
      have hmk_w : ∀ (a : Fin k) (s : Nat) (hs : s ≤ D a),
          wWeight c (mkSpine a s hs) = 0 := by
        intro a s
        induction s with
        | zero => intro _; rfl
        | succ s' ih =>
          intro hs
          change wWeight c (mkSpine a s' (by omega) ++ [eV ⟨a, ⟨s' + 1, by omega⟩⟩]) = 0
          have hne : mkSpine a s' (by omega) ≠ [] := by
            intro h; have := hmk_head a s' (by omega); simp [h] at this
          have hlast : (mkSpine a s' (by omega)).getLast hne = eV ⟨a, ⟨s', by omega⟩⟩ := by
            have := hmk_last a s' (by omega)
            rw [List.getLast?_eq_some_getLast hne] at this
            exact Option.some.inj this
          have hsplit : mkSpine a s' (by omega) =
              (mkSpine a s' (by omega)).dropLast ++ [eV ⟨a, ⟨s', by omega⟩⟩] := by
            rw [← hlast, List.dropLast_append_getLast hne]
          rw [hsplit, List.append_assoc]
          have hwa := wWeight_append c (mkSpine a s' (by omega)).dropLast
            [eV ⟨a, ⟨s' + 1, by omega⟩⟩] (eV ⟨a, ⟨s', by omega⟩⟩)
          have hcat : (mkSpine a s' (by omega)).dropLast ++ ([eV ⟨a, ⟨s', by omega⟩⟩] ++ [eV ⟨a, ⟨s' + 1, by omega⟩⟩]) =
              (mkSpine a s' (by omega)).dropLast ++ eV ⟨a, ⟨s', by omega⟩⟩ :: [eV ⟨a, ⟨s' + 1, by omega⟩⟩] := rfl
          rw [hcat, hwa, ← hsplit, ih (by omega)]
          simp only [wWeight, add_zero, zero_add]
          dsimp only [c, cV]
          set u1 := eV ⟨a, ⟨s', by omega⟩⟩
          set u2 := eV ⟨a, ⟨s' + 1, by omega⟩⟩
          rcases le_total u1 u2 with hle | hle
          · rw [min_eq_left hle, max_eq_right hle, eV.symm_apply_apply, eV.symm_apply_apply]
            simp
          · rw [min_eq_right hle, max_eq_left hle, eV.symm_apply_apply, eV.symm_apply_apply]
            simp
      -- Combine mkSpine i si ++ (mkSpine j sj).reverse!
      let pi := mkSpine i si hsi_le
      let pj := (mkSpine j sj hsj_le).reverse
      have hpi_ne : pi ≠ [] := by intro h; have := hmk_head i si hsi_le; simp [pi, h] at this
      have hpj_ne : pj ≠ [] := by
        intro h
        have h1 : mkSpine j sj hsj_le = [] := List.reverse_eq_nil_iff.mp h
        have := hmk_head j sj hsj_le; simp [h1] at this
      let P := pi ++ pj
      have hP_ne : P ≠ [] := List.append_ne_nil_of_left_ne_nil hpi_ne pj
      have hP_head : P.head? = some (d i) := by
        cases hpi : pi with
        | nil => exact (hpi_ne hpi).elim
        | cons x xs =>
          have h1 := hmk_head i si hsi_le
          change pi.head? = some (d i) at h1
          rw [hpi] at h1
          simpa [P, hpi] using h1
      have hP_last : P.getLast? = some (d j) := by
        rw [List.getLast?_append_of_ne_nil pi hpj_ne, List.getLast?_reverse]
        exact hmk_head j sj hsj_le
      have hpi_split : pi = pi.dropLast ++ [eV ⟨i, ⟨si, by omega⟩⟩] := by
        have hl : pi.getLast hpi_ne = eV ⟨i, ⟨si, by omega⟩⟩ := by
          have := hmk_last i si hsi_le
          rw [List.getLast?_eq_some_getLast hpi_ne] at this
          exact Option.some.inj this
        rw [← hl, List.dropLast_append_getLast hpi_ne]
      have hpj_cons : ∃ pj_t, pj = eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t := by
        cases h : pj with
        | nil => exact (hpj_ne h).elim
        | cons x t' =>
          have hx : x = eV ⟨j, ⟨sj, by omega⟩⟩ := by
            have h1 : pj.head? = (mkSpine j sj hsj_le).getLast? := List.head?_reverse
            rw [h, hmk_last j sj hsj_le] at h1
            exact Option.some.inj h1
          exact ⟨t', by rw [hx]⟩
      rcases hpj_cons with ⟨pj_t, hpj_eq⟩
      have hext_adj : J.Adj (eV ⟨i, ⟨si, by omega⟩⟩) (eV ⟨j, ⟨sj, by omega⟩⟩) := by
        simp only [J, eV.symm_apply_apply]
        exact Or.inr ⟨hij_plus, rfl, rfl⟩
      have hP_ch : IsAdjChain J P := by
        have h1 : IsAdjChain J (pi.dropLast ++ [eV ⟨i, ⟨si, by omega⟩⟩]) := hpi_split ▸ hmk_ch i si hsi_le
        have h2 : IsAdjChain J (eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t) := hpj_eq ▸ isAdjChain_reverse (hmk_ch j sj hsj_le)
        have h2' : IsAdjChain J (eV ⟨i, ⟨si, by omega⟩⟩ :: eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t) := ⟨hext_adj, h2⟩
        have h12 := isAdjChain_append h1 h2'
        have hP_eq : P = pi.dropLast ++ eV ⟨i, ⟨si, by omega⟩⟩ :: eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t := by
          dsimp only [P]
          conv_lhs => rw [hpi_split, hpj_eq]
          simp [List.append_assoc]
        rw [hP_eq]; exact h12
      have hP_w : wWeight c P = q - 1 := by
        have hwa1 := wWeight_append c pi.dropLast (eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t) (eV ⟨i, ⟨si, by omega⟩⟩)
        have h1 : P = pi.dropLast ++ eV ⟨i, ⟨si, by omega⟩⟩ :: eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t := by
          dsimp only [P]
          conv_lhs => rw [hpi_split, hpj_eq]
          simp [List.append_assoc]
        rw [h1, hwa1, ← hpi_split, hmk_w i si hsi_le, zero_add]
        simp only [wWeight]
        have h2 : wWeight c (eV ⟨j, ⟨sj, by omega⟩⟩ :: pj_t) = 0 := by
          rw [← hpj_eq, wWeight_reverse, hmk_w j sj hsj_le]
        rw [h2, add_zero]
        dsimp only [c, cV]
        set u1 := eV ⟨i, ⟨si, by omega⟩⟩
        set u2 := eV ⟨j, ⟨sj, by omega⟩⟩
        have hij_ne : i ≠ j := H.ne_of_adj hij
        rcases le_total u1 u2 with hle | hle
        · rw [min_eq_left hle, max_eq_right hle, eV.symm_apply_apply, eV.symm_apply_apply]
          simp [hij_ne, hij]
        · rw [min_eq_right hle, max_eq_left hle, eV.symm_apply_apply, eV.symm_apply_apply]
          simp [hij_ne.symm, SimpleGraph.Adj.symm hij]
      -- Loop-erase P to get a Nodup (hence NoBacktrack) path of weight ≤ q - 1!
      obtain ⟨Q, hQne, hQnd, hQch, hQh, hQl, hQw⟩ := loop_erase c P hP_ne hP_ch
      cases Q with
      | nil => exact (hQne rfl).elim
      | cons u rest =>
        cases rest with
        | nil =>
          have hdi : u = d i := Option.some.inj (hQh.trans hP_head)
          have hdj : u = d j := Option.some.inj (hQl.trans hP_last)
          exact H.ne_of_adj hij (hvalid_J.2.2.1 (hdi.symm.trans hdj))
        | cons v tail =>
          have hu : u = d i := Option.some.inj (hQh.trans hP_head)
          have hgl : (u :: v :: tail).getLast (by simp) = d j := by
            have hgl' := hQl.trans hP_last
            rw [List.getLast?_eq_some_getLast (by simp)] at hgl'
            exact Option.some.inj hgl'
          have hge := accepts_nbwalk_ge hacc hi hj hQch (nodup_noBacktrack hQnd) hu hgl
          omega
    · -- Backward: explicit witness x on J for any independent set S!
      intro hind
      let xV : V → V → Nat := fun u v =>
        if u.1 = v.1 then
          if u.2.val < v.2.val then
            if u.1 ∈ S then q else if u.2.val = 0 then 0 else q - 1
          else
            if u.1 ∈ S then 0 else if v.2.val = 0 then q else 1
        else
          if u.1 ∈ S then q else q - 1
      refine ⟨fun a b => xV (eV.symm a) (eV.symm b), ?_, ?_, ?_⟩
      · -- Edge bounds
        intro a b hab
        set u := eV.symm a
        set v := eV.symm b
        change JV.Adj u v at hab
        have hc_eq : c (min a b, max a b) = cV u v := by
          dsimp only [c]
          rcases le_total a b with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
          · rw [min_eq_right hle, max_eq_left hle]
            change cV v u = cV u v
            dsimp only [cV]
            by_cases h1 : u.1 = v.1
            · simp [h1]
            · have h2 : v.1 ≠ u.1 := Ne.symm h1
              simp only [h1, h2, ↓reduceIte]
              by_cases hadj : H.Adj u.1 v.1
              · simp [hadj, SimpleGraph.Adj.symm hadj]
              · have hna : ¬ H.Adj v.1 u.1 := fun h => hadj (SimpleGraph.Adj.symm h)
                simp [hadj, hna]
        rw [hc_eq]
        rcases hab with ⟨h1, h2 | h2⟩ | ⟨hadj_plus, _, _⟩
        · -- Spine edge u.2 + 1 = v.2
          have hlt : u.2.val < v.2.val := by omega
          have hnlt : ¬ v.2.val < u.2.val := by omega
          have h1' : v.1 = u.1 := h1.symm
          change xV u v ≤ q ∧ q ≤ xV u v + xV v u ∧ xV u v + xV v u ≤ q + cV u v
          dsimp only [xV, cV]
          rw [if_pos h1, if_pos h1', if_pos hlt, if_neg hnlt]
          by_cases huS : u.1 ∈ S
          · have hvS : v.1 ∈ S := h1 ▸ huS
            rw [if_pos huS, if_pos hvS]; omega
          · have hvS : v.1 ∉ S := fun h => huS (h1.symm ▸ h)
            rw [if_neg huS, if_neg hvS]
            split_ifs <;> omega
        · -- Spine edge v.2 + 1 = u.2
          have hlt : v.2.val < u.2.val := by omega
          have hnlt : ¬ u.2.val < v.2.val := by omega
          have h1' : v.1 = u.1 := h1.symm
          change xV u v ≤ q ∧ q ≤ xV u v + xV v u ∧ xV u v + xV v u ≤ q + cV u v
          dsimp only [xV, cV]
          rw [if_pos h1, if_pos h1', if_neg hnlt, if_pos hlt]
          by_cases huS : u.1 ∈ S
          · have hvS : v.1 ∈ S := h1 ▸ huS
            rw [if_pos huS, if_pos hvS]; omega
          · have hvS : v.1 ∉ S := fun h => huS (h1.symm ▸ h)
            rw [if_neg huS, if_neg hvS]
            split_ifs <;> omega
        · -- External edge Hplus.Adj u.1 v.1
          have hne : u.1 ≠ v.1 := Hplus.ne_of_adj hadj_plus
          have hne' : v.1 ≠ u.1 := Ne.symm hne
          change xV u v ≤ q ∧ q ≤ xV u v + xV v u ∧ xV u v + xV v u ≤ q + cV u v
          dsimp only [xV, cV]
          simp only [hne, hne', ↓reduceIte]
          by_cases hH : H.Adj u.1 v.1
          · simp only [hH, ↓reduceIte]
            by_cases huS : u.1 ∈ S <;> by_cases hvS : v.1 ∈ S
            · exact (hind u.1 huS v.1 hvS hH).elim
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
          · simp only [hH, ↓reduceIte]
            by_cases huS : u.1 ∈ S <;> by_cases hvS : v.1 ∈ S
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
            · simp only [huS, hvS, ↓reduceIte]; omega
      · -- Vertex bounds: u has at most ONE neighbor v with v.1 = u.1 ∧ v.2 < u.2 (namely v.2 + 1 = u.2)!
        intro a b c' hab hac hbc
        set u := eV.symm a
        set v := eV.symm b
        set z := eV.symm c'
        change JV.Adj u v at hab
        change JV.Adj u z at hac
        change q ≤ xV u v + xV u z
        have hvz : v ≠ z := fun h => hbc (eV.symm.injective h)
        -- Helper: characterize when xV u w < q - 1 (only possible when w.1 = u.1 ∧ w.2.val + 1 = u.2.val!)
        have hsmall : ∀ w : V, JV.Adj u w →
            (w.1 = u.1 ∧ w.2.val + 1 = u.2.val) ∨
            (u.1 ∈ S ∧ xV u w = q) ∨
            (u.1 ∉ S ∧ q - 1 ≤ xV u w) := by
          intro w huw
          rcases huw with ⟨h1, h2 | h2⟩ | ⟨hadj_plus, _, _⟩
          · -- u.2 + 1 = w.2 -> u.2 < w.2! Note u.2 cannot be 0 if u has 2 neighbors!
            by_cases hu0 : u.2.val = 0
            · exfalso
              have hd1 : (Finset.univ.filter (fun t' : V => JV.Adj u t')).card = 1 := by
                rcases hu_eq : u with ⟨i, s⟩
                rw [hu_eq] at hu0
                have hs : s = ⟨0, by omega⟩ := Fin.ext hu0
                rw [hs]; exact hJV_deg_port i
              have hv_mem : v ∈ Finset.univ.filter (fun t' : V => JV.Adj u t') :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              have hz_mem : z ∈ Finset.univ.filter (fun t' : V => JV.Adj u t') :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩
              rcases Finset.card_eq_one.mp hd1 with ⟨w0, hw0⟩
              rw [hw0, Finset.mem_singleton] at hv_mem hz_mem
              exact hvz (hv_mem.trans hz_mem.symm)
            · right
              dsimp only [xV]
              have hlt : u.2.val < w.2.val := by omega
              rw [if_pos h1, if_pos hlt]
              by_cases huS : u.1 ∈ S
              · left; rw [if_pos huS]; exact ⟨huS, rfl⟩
              · right; rw [if_neg huS, if_neg hu0]; exact ⟨huS, le_refl _⟩
          · left; exact ⟨h1.symm, h2⟩
          · right
            have hne : u.1 ≠ w.1 := Hplus.ne_of_adj hadj_plus
            dsimp only [xV]
            rw [if_neg hne]
            by_cases huS : u.1 ∈ S
            · left; rw [if_pos huS]; exact ⟨huS, rfl⟩
            · right; rw [if_neg huS]; exact ⟨huS, le_refl _⟩
        -- At most one of v, z can satisfy w.1 = u.1 ∧ w.2.val + 1 = u.2.val!
        have hnot_both : ¬ ((v.1 = u.1 ∧ v.2.val + 1 = u.2.val) ∧ (z.1 = u.1 ∧ z.2.val + 1 = u.2.val)) := by
          rintro ⟨⟨hv1, hv2⟩, ⟨hz1, hz2⟩⟩
          apply hvz
          rcases hv_eq : v with ⟨iv, sv⟩
          rcases hz_eq : z with ⟨iz, sz⟩
          rw [hv_eq] at hv1 hv2
          rw [hz_eq] at hz1 hz2
          dsimp only at hv1 hv2 hz1 hz2
          subst iv; subst iz
          congr 1; exact Fin.ext (by omega)
        -- If w.1 = u.1 ∧ w.2.val + 1 = u.2.val, compute xV u w!
        have hback : ∀ w : V, w.1 = u.1 → w.2.val + 1 = u.2.val →
            (u.1 ∈ S ∧ xV u w = 0) ∨ (u.1 ∉ S ∧ 1 ≤ xV u w) := by
          intro w hw1 hw2
          have hnlt : ¬ u.2.val < w.2.val := by omega
          dsimp only [xV]
          rw [if_pos hw1.symm, if_neg hnlt]
          by_cases huS : u.1 ∈ S
          · left; rw [if_pos huS]; exact ⟨huS, rfl⟩
          · right; rw [if_neg huS]; refine ⟨huS, ?_⟩; split_ifs <;> omega
        rcases hsmall v hab with hv_b | ⟨huS, hvq⟩ | ⟨huS, hvq⟩
        · rcases hsmall z hac with hz_b | ⟨huS, hzq⟩ | ⟨huS, hzq⟩
          · exact (hnot_both ⟨hv_b, hz_b⟩).elim
          · omega
          · rcases hback v hv_b.1 hv_b.2 with ⟨hS, _⟩ | ⟨_, hv1⟩
            · exact (huS hS).elim
            · omega
        · omega
        · rcases hsmall z hac with hz_b | ⟨hS, _⟩ | ⟨_, hzq⟩
          · rcases hback z hz_b.1 hz_b.2 with ⟨hS, _⟩ | ⟨_, hz1⟩
            · exact (huS hS).elim
            · omega
          · exact (huS hS).elim
          · omega
      · -- Port values
        intro i b hib
        have hu : eV.symm (d i) = ⟨i, ⟨0, by omega⟩⟩ := eV.symm_apply_apply _
        change xV (eV.symm (d i)) (eV.symm b) = if i ∈ S then q else 0
        rw [hu]
        set v := eV.symm b
        have hadj : JV.Adj ⟨i, ⟨0, by omega⟩⟩ v := by simpa [J, hu] using hib
        rcases hadj with ⟨h1, h2 | h2⟩ | ⟨_, h1, _⟩
        · dsimp only at h1 h2
          have hlt : (0 : Nat) < v.2.val := by omega
          dsimp only [xV]
          simp only [h1, hlt, ↓reduceIte]
        · dsimp only at h2; omega
        · dsimp only at h1; omega
  exact ⟨m, J, d, c, hvalid_J, hsub_J, hcost_J, hrank_J, hdeg3_J, hacc_J⟩

private abbrev compSet {k : Nat} (H : SimpleGraph (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (fun i : Fin k => Finset.univ.filter (fun t => H.Reachable i t))

end

end PEqualNP.Outside.L_lib_2142_proof

theorem PEqualNP.Outside.L_lib_2142 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : Nat),
  let edges := fun {n : Nat} (G : SimpleGraph (Fin n)) =>
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)
  let degree := fun {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n) =>
    (Finset.univ.filter (fun v => G.Adj u v)).card
  let valid := fun {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n) =>
    3 ≤ n ∧ G.Connected ∧ Function.Injective a ∧ ∀ u, degree G u = 1 ↔ ∃ i, a i = u
  let ok := fun {size : Nat} (host : SimpleGraph (Fin size)) (portAt : Fin k → Fin size)
      (limit : Fin size × Fin size → Nat) (demand : Nat) (pin : Fin k → Nat) =>
    ∃ x : Fin size → Fin size → Nat,
      (∀ u v, host.Adj u v → x u v ≤ demand ∧ demand ≤ x u v + x v u ∧
        x u v + x v u ≤ demand + limit (min u v, max u v)) ∧
      (∀ u v z, host.Adj u v → host.Adj u z → v ≠ z → demand ≤ x u v + x u z) ∧
      ∀ i j, host.Adj (portAt i) j → x (portAt i) j = pin i
  let independent := fun (H : SimpleGraph (Fin k)) (S : Finset (Fin k)) =>
    ∀ i ∈ S, ∀ j ∈ S, ¬ H.Adj i j
  let accepts := fun {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
      (b : Fin n × Fin n → Nat) (q : Nat) (S : Finset (Fin k)) =>
    ok G a b q (fun i => if i ∈ S then q else 0)
  ∀ (H : SimpleGraph (Fin k)) (q : Nat), 2 ≤ k → 2 ≤ q →
    (∀ i j z, H.Adj i j → H.Adj j z → ¬ H.Adj z i) →
    let comp := fun i : Fin k => Finset.univ.filter (fun t => H.Reachable i t)
    let r := (edges H).card + (Finset.univ.image comp).card - k
    let t := k + 2*r - 2
    (∀ (n : Nat) (G : SimpleGraph (Fin n)) (ports : Fin k → Fin n) (b : Fin n × Fin n → Nat),
      valid G ports → (∀ S : Finset (Fin k), S.card ≤ 2 → (accepts G ports b q S ↔ independent H S)) →
      r ≤ (edges G).card + 1 - n ∧
        ((∀ v, degree G v ≤ 3) → t ≤ (Finset.univ.filter (fun v => degree G v = 3)).card)) ∧
    ∃ (m : Nat) (J : SimpleGraph (Fin m)) (d : Fin k → Fin m) (c : Fin m × Fin m → Nat),
      valid J d ∧ (∀ v, degree J v ≤ 3) ∧ (∀ e ∈ edges J, c e = 0 ∨ c e = q-1 ∨ c e = q) ∧
      (edges J).card + 1 - m = r ∧ (Finset.univ.filter (fun v => degree J v = 3)).card = t ∧
      ∀ S, accepts J d c q S ↔ independent H S) := by
  intro k edges degree valid ok independent accepts H q hk hq htri comp r t
  have hedges_eq : ∀ {n : Nat} (G : SimpleGraph (Fin n)),
      edges G = PEqualNP.Outside.L_lib_2142_proof.edges G := fun G => by
    ext e; simp [edges, PEqualNP.Outside.L_lib_2142_proof.edges]
  have hdeg_eq : ∀ {n : Nat} (G : SimpleGraph (Fin n)) (u : Fin n),
      degree G u = PEqualNP.Outside.L_lib_2142_proof.degree G u := fun G u => rfl
  have hvalid_iff : ∀ {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n),
      valid G a ↔ PEqualNP.Outside.L_lib_2142_proof.valid G a := fun G a => by
    dsimp only [valid, PEqualNP.Outside.L_lib_2142_proof.valid]
    simp only [hdeg_eq]
  have hacc_iff : ∀ {n : Nat} (G : SimpleGraph (Fin n)) (a : Fin k → Fin n)
      (b : Fin n × Fin n → Nat) (q' : Nat) (S : Finset (Fin k)),
      accepts G a b q' S ↔ PEqualNP.Outside.L_lib_2142_proof.accepts G a b q' S := fun G a b q' S => by
    dsimp only [accepts, ok, PEqualNP.Outside.L_lib_2142_proof.accepts, PEqualNP.Outside.L_lib_2142_proof.ok]
    constructor <;> rintro ⟨x, h1, h2, h3⟩ <;> exact ⟨x, h1, h2, fun i j hij => by
      have hi := h3 i j hij; by_cases hS : i ∈ S <;> simp [hS] at hi ⊢ <;> exact hi⟩
  have hr_eq : r = (PEqualNP.Outside.L_lib_2142_proof.edges H).card +
      (PEqualNP.Outside.L_lib_2142_proof.compSet H).card - k := by
    dsimp only [r]
    rw [hedges_eq H]
    congr 1; congr 1
    apply Finset.card_bij (fun A _ => A)
    · intro A hA
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hA
      rcases hA with ⟨i, rfl⟩
      simp only [PEqualNP.Outside.L_lib_2142_proof.compSet, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, by ext x; simp [comp]⟩
    · intro _ _ _ _ h; exact h
    · intro B hB
      simp only [PEqualNP.Outside.L_lib_2142_proof.compSet, Finset.mem_image, Finset.mem_univ, true_and] at hB
      rcases hB with ⟨i, rfl⟩
      refine ⟨comp i, ?_, by ext x; simp [comp]⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, rfl⟩
  refine ⟨?_, ?_⟩
  · intro n G ports b hval hequiv
    have hval' := (hvalid_iff G ports).mp hval
    have hequiv' : ∀ S : Finset (Fin k), S.card ≤ 2 →
        (PEqualNP.Outside.L_lib_2142_proof.accepts G ports b q S ↔
          PEqualNP.Outside.L_lib_2142_proof.independent H S) := fun S hS =>
      (hacc_iff G ports b q S).symm.trans (hequiv S hS)
    have hr := PEqualNP.Outside.L_lib_2142_proof.lower_bound_cycle_rank hk hq htri hval' hequiv'
    have hr' : r ≤ (edges G).card + 1 - n := by
      rw [hr_eq, hedges_eq G]; exact hr
    refine ⟨hr', ?_⟩
    intro hsub
    have hsub' : ∀ v, PEqualNP.Outside.L_lib_2142_proof.degree G v ≤ 3 := fun v => by
      rw [← hdeg_eq]; exact hsub v
    have hdeg3 := PEqualNP.Outside.L_lib_2142_proof.subcubic_deg3_eq hval' hsub'
    rw [← hedges_eq G] at hdeg3
    calc t = k + 2 * r - 2 := rfl
      _ ≤ k + 2 * ((edges G).card + 1 - n) - 2 := by omega
      _ = (Finset.univ.filter (fun v => PEqualNP.Outside.L_lib_2142_proof.degree G v = 3)).card := by omega
      _ = _ := by congr 1; ext v; simp [hdeg_eq]
  · obtain ⟨m, J, d, c, h1, h2, h3, h4, h5, h6⟩ :=
      PEqualNP.Outside.L_lib_2142_proof.upper_bound_construction H q hk hq
    refine ⟨m, J, d, c, (hvalid_iff J d).mpr h1, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; rw [hdeg_eq]; exact h2 v
    · intro e he; rw [hedges_eq] at he; exact h3 e he
    · rw [hedges_eq J, hr_eq]; exact h4
    · calc _ = (Finset.univ.filter (fun v => PEqualNP.Outside.L_lib_2142_proof.degree J v = 3)).card := by
              congr 1; ext v; simp [hdeg_eq]
        _ = t := by dsimp only [t]; rw [hr_eq]; exact h5
    · intro S; exact (hacc_iff J d c q S).trans (h6 S)
