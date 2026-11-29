import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2974

def bit3 (x t : Nat) : Fin 3 :=
  if x.testBit t then 1 else 0

lemma bit3_eq_zero_or_one (x t : Nat) : bit3 x t = 0 ∨ bit3 x t = 1 := by
  unfold bit3
  split_ifs <;> simp

lemma fin3_sum_zero_of_01 {x y z : Fin 3}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (h : x + y + z = 0) : x = y ∧ y = z := by
  revert x y z hx hy hz h
  decide

lemma fin3_sum_zero_neg_01 {x y z : Fin 3}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1)
    (h : (-x) + (-y) + (-z) = 0) : x = y ∧ y = z := by
  revert x y z hx hy hz h
  decide

lemma fin3_three_eq_or_dist (x y z : Fin 3) (h : x + y + z = 0) :
    (x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ x ≠ z) := by
  revert x y z h
  decide

lemma fin3_add_zero_neg (x : Fin 3) : x + 0 + -x = 0 := by
  revert x; decide

lemma fin3_zero_add_neg (x : Fin 3) : 0 + x + -x = 0 := by
  revert x; decide

lemma fin3_neg_neg_add (x y : Fin 3) : -x + -y + (x + y) = 0 := by
  revert x y; decide

lemma fin3_triple_add (x : Fin 3) : x + x + x = 0 := by
  revert x; decide

lemma fin3_triple_neg (x : Fin 3) : -x + -x + -x = 0 := by
  revert x; decide

lemma fin3_eq_of_add_zero_neg {x y : Fin 3} (h : x + 0 + -y = 0) : x = y := by
  revert x y h; decide

lemma fin3_eq_of_zero_add_neg {x y : Fin 3} (h : 0 + x + -y = 0) : x = y := by
  revert x y h; decide

lemma fin4_ne2 (z : Fin 4) (hz : z.val ≠ 2) : z = 0 ∨ z = 1 ∨ z = 3 := by
  revert z hz; decide

lemma fin4_has3 (z1 z2 z3 : Fin 4) (h1 : z1.val ≠ 2) (h2 : z2.val ≠ 2) (h3 : z3.val ≠ 2)
    (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h13 : z1 ≠ z3) : z1 = 3 ∨ z2 = 3 ∨ z3 = 3 := by
  revert z1 z2 z3 h1 h2 h3 h12 h23 h13; decide

lemma triple_swap23 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {x, z, y} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma triple_swap12 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, x, z} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma triple_rot1 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {y, z, x} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma triple_rot2 {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, x, y} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma triple_rev {α : Type*} [DecidableEq α] (x y z : α) :
    ({x, y, z} : Finset α) = {z, y, x} := by
  ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

lemma fin3_set_eq {α : Type*} [DecidableEq α] (f : Fin 3 → α) (c1 c2 c3 : Fin 3)
    (h12 : c1 ≠ c2) (h23 : c2 ≠ c3) (h13 : c1 ≠ c3) :
    ({f c1, f c2, f c3} : Finset α) = {f 0, f 1, f 2} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hall : ∀ c : Fin 3, c = c1 ∨ c = c2 ∨ c = c3 := by
    revert c1 c2 c3 h12 h23 h13; decide
  constructor
  · rintro (rfl | rfl | rfl)
    · fin_cases c1 <;> simp
    · fin_cases c2 <;> simp
    · fin_cases c3 <;> simp
  · rintro (rfl | rfl | rfl)
    · rcases hall 0 with h | h | h <;> simp [h]
    · rcases hall 1 with h | h | h <;> simp [h]
    · rcases hall 2 with h | h | h <;> simp [h]

lemma fin4_set013_eq {α : Type*} [DecidableEq α] (f : Fin 4 → α) (z1 z2 z3 : Fin 4)
    (h1 : z1.val ≠ 2) (h2 : z2.val ≠ 2) (h3 : z3.val ≠ 2)
    (h12 : z1 ≠ z2) (h23 : z2 ≠ z3) (h13 : z1 ≠ z3) :
    ({f z1, f z2, f z3} : Finset α) = {f 0, f 1, f 3} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hall : ∀ z : Fin 4, z.val ≠ 2 → z = z1 ∨ z = z2 ∨ z = z3 := by
    revert z1 z2 z3 h1 h2 h3 h12 h23 h13; decide
  constructor
  · rintro (rfl | rfl | rfl)
    · fin_cases z1 <;> simp_all
    · fin_cases z2 <;> simp_all
    · fin_cases z3 <;> simp_all
  · rintro (rfl | rfl | rfl)
    · rcases hall 0 (by decide) with h | h | h <;> simp [h]
    · rcases hall 1 (by decide) with h | h | h <;> simp [h]
    · rcases hall 3 (by decide) with h | h | h <;> simp [h]

lemma bit3_eq_iff {x y t : Nat} : bit3 x t = bit3 y t ↔ x.testBit t = y.testBit t := by
  unfold bit3
  cases hx : x.testBit t <;> cases hy : y.testBit t <;> simp

lemma nat_eq_of_bit3_eq {x y k : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : ∀ t < k, bit3 x t = bit3 y t) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < k
  · exact bit3_eq_iff.mp (h t ht)
  · have h1 : x < 2 ^ t := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : y < 2 ^ t := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma neg_bit3_ne_sum_of_ne {x y t : Nat} (hne : x.testBit t ≠ y.testBit t) (z : Nat) :
    bit3 x t + bit3 y t ≠ -(bit3 z t) := by
  unfold bit3
  cases hx : x.testBit t <;> cases hy : y.testBit t <;> cases hz : z.testBit t <;>
    simp_all [Fin.ext_iff]

lemma finset_card3_exists {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 3) :
    ∃ x y z : α, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ s = {x, y, z} := by
  rw [Finset.card_eq_three] at hs
  rcases hs with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  exact ⟨x, y, z, hxy, hyz, hxz, rfl⟩

lemma bank_prop_card_le_three {D : Nat} {B : Finset (Fin D → Fin 3)}
    (hB : ∀ i, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨ (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v)) :
    B.card ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 < B.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hne : ∃ i : Fin D, u i ≠ v i := by
    by_contra hall
    push Not at hall
    exact huv (funext hall)
  obtain ⟨i, hi⟩ := hne
  rcases hB i with hconst | hinj
  · exact hi (hconst u hu v hv)
  · have hle : B.card ≤ (Finset.univ : Finset (Fin 3)).card := by
      apply Finset.card_le_card_of_injOn (fun w => w i)
      · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro x hx y hy hxy
        exact hinj x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy
    simp at hle
    omega

lemma bank_prop_card3_sum_zero {D : Nat} {B : Finset (Fin D → Fin 3)}
    (hB : ∀ i, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨ (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v))
    (hc : B.card = 3) : B.sum (fun w => w) = 0 := by
  obtain ⟨x, y, z, hxy, hyz, hxz, rfl⟩ := finset_card3_exists hc
  ext i
  have hsum : (({x, y, z} : Finset (Fin D → Fin 3)).sum (fun w => w)) i = x i + y i + z i := by
    rw [Finset.sum_apply, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ac_rfl
  rw [Pi.zero_apply]
  change (({x, y, z} : Finset (Fin D → Fin 3)).sum (fun w => w) i).val = (0 : Fin 3).val
  rw [hsum]
  have h0 : x i + y i + z i = 0 := by
    rcases hB i with hconst | hinj
    · have h1 : x i = y i := hconst x (by simp) y (by simp)
      have h2 : y i = z i := hconst y (by simp) z (by simp)
      rw [h1, h2]
      exact fin3_triple_add (z i)
    · have h1 : x i ≠ y i := fun h => hxy (hinj x (by simp) y (by simp) h)
      have h2 : y i ≠ z i := fun h => hyz (hinj y (by simp) z (by simp) h)
      have h3 : x i ≠ z i := fun h => hxz (hinj x (by simp) z (by simp) h)
      generalize x i = a at h1 h3 ⊢
      generalize y i = b at h1 h2 ⊢
      generalize z i = c at h2 h3 ⊢
      revert a b c h1 h2 h3; decide
  rw [h0]

lemma bank_prop_of_card_le_two {D : Nat} {B : Finset (Fin D → Fin 3)} (hc : B.card ≤ 2) :
    ∀ i, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨ (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v) := by
  intro i
  by_cases hconst : ∀ u ∈ B, ∀ v ∈ B, u i = v i
  · exact Or.inl hconst
  · right
    push Not at hconst
    obtain ⟨u0, hu0, v0, hv0, hne0⟩ := hconst
    have hBsub : B ⊆ {u0, v0} := by
      have hneuv : u0 ≠ v0 := fun h => hne0 (by rw [h])
      have h2 : ({u0, v0} : Finset (Fin D → Fin 3)).card = 2 := by
        rw [Finset.card_pair hneuv]
      have hsub : {u0, v0} ⊆ B := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [heq]
    intro u hu v hv huv
    have hu' := hBsub hu
    have hv' := hBsub hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · rfl
    · exact absurd huv hne0
    · exact absurd huv.symm hne0
    · rfl

lemma bank_prop_of_card3_sum_zero {D : Nat} {B : Finset (Fin D → Fin 3)}
    (hc : B.card = 3) (hs : B.sum (fun w => w) = 0) :
    ∀ i, (∀ u ∈ B, ∀ v ∈ B, u i = v i) ∨ (∀ u ∈ B, ∀ v ∈ B, u i = v i → u = v) := by
  obtain ⟨x, y, z, hxy, hyz, hxz, rfl⟩ := finset_card3_exists hc
  intro i
  have hi : x i + y i + z i = 0 := by
    have h := congrFun hs i
    rw [Finset.sum_apply, Pi.zero_apply] at h
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]), Finset.sum_singleton] at h
    calc x i + y i + z i = x i + (y i + z i) := by ac_rfl
      _ = 0 := h
  rcases fin3_three_eq_or_dist (x i) (y i) (z i) hi with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
  · right
    intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all

def mkCode (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) :
    ((Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin (2 ^ (r + 1)))) →
    (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3)
  | Sum.inl (u, c) => fun idx =>
      if idx.val = 0 then 0
      else if idx.val ≤ k then bit3 u.val (idx.val - 1)
      else if idx.val ≤ k + h then 0
      else if idx.val = k + h + 1 then 0
      else if idx.val = k + h + 2 then c
      else 0
  | Sum.inr (Sum.inl (e, z)) => fun idx =>
      let p0 := a (e, false)
      let p1 := a (e, true)
      if z.val = 2 then
        if idx.val = 0 then 0
        else if idx.val ≤ k then 0
        else if idx.val ≤ k + h then bit3 e.val (idx.val - 1 - k)
        else if idx.val = k + h + 1 then 1
        else 0
      else if z.val = 0 then
        if idx.val = 0 then 0
        else if idx.val ≤ k then -(bit3 p0.1.val (idx.val - 1))
        else if idx.val ≤ k + h then -(bit3 e.val (idx.val - 1 - k))
        else if idx.val = k + h + 1 then 2
        else if idx.val = k + h + 2 then -p0.2
        else 0
      else if z.val = 1 then
        if idx.val = 0 then 0
        else if idx.val ≤ k then -(bit3 p1.1.val (idx.val - 1))
        else if idx.val ≤ k + h then -(bit3 e.val (idx.val - 1 - k))
        else if idx.val = k + h + 1 then 2
        else if idx.val = k + h + 2 then -p1.2
        else 0
      else
        if idx.val = 0 then 0
        else if idx.val ≤ k then bit3 p0.1.val (idx.val - 1) + bit3 p1.1.val (idx.val - 1)
        else if idx.val ≤ k + h then -(bit3 e.val (idx.val - 1 - k))
        else if idx.val = k + h + 1 then 2
        else if idx.val = k + h + 2 then p0.2 + p1.2
        else 0
  | Sum.inr (Sum.inr j) => fun idx =>
      if idx.val = 0 then 1
      else if idx.val ≤ r + 1 then bit3 j.val (idx.val - 1)
      else 0

def idx0 (k h r : Nat) : Fin (1 + max (k + h + 2) (r + 1)) := ⟨0, by omega⟩
def idxU (k h r t : Nat) (ht : t < k) : Fin (1 + max (k + h + 2) (r + 1)) := ⟨t + 1, by omega⟩
def idxE (k h r t : Nat) (ht : t < h) : Fin (1 + max (k + h + 2) (r + 1)) := ⟨k + t + 1, by omega⟩
def idxT1 (k h r : Nat) : Fin (1 + max (k + h + 2) (r + 1)) := ⟨k + h + 1, by omega⟩
def idxT2 (k h r : Nat) : Fin (1 + max (k + h + 2) (r + 1)) := ⟨k + h + 2, by omega⟩
def idxP (k h r t : Nat) (ht : t < r + 1) : Fin (1 + max (k + h + 2) (r + 1)) := ⟨t + 1, by omega⟩

lemma mkCode_idx0_V (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) (c : Fin 3) :
    mkCode n m k h r a (Sum.inl (u, c)) (idx0 k h r) = 0 := by
  simp [mkCode, idx0]

lemma mkCode_idx0_E (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) (z : Fin 4) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, z))) (idx0 k h r) = 0 := by
  fin_cases z <;> simp [mkCode, idx0]

lemma mkCode_idx0_P (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (j : Fin (2 ^ (r + 1))) :
    mkCode n m k h r a (Sum.inr (Sum.inr j)) (idx0 k h r) = 1 := by
  simp [mkCode, idx0]

lemma mkCode_idxT1_V (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) (c : Fin 3) :
    mkCode n m k h r a (Sum.inl (u, c)) (idxT1 k h r) = 0 := by
  have h2 : ¬ k + h + 1 ≤ k := by omega
  have h3 : ¬ k + h + 1 ≤ k + h := by omega
  simp [mkCode, idxT1, h2, h3]

lemma mkCode_idxT1_E2 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))) (idxT1 k h r) = 1 := by
  have h2 : ¬ k + h + 1 ≤ k := by omega
  have h3 : ¬ k + h + 1 ≤ k + h := by omega
  simp [mkCode, idxT1, h2, h3]

lemma mkCode_idxT1_E013 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (z : Fin 4) (hz : z.val ≠ 2) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, z))) (idxT1 k h r) = 2 := by
  have h2 : ¬ k + h + 1 ≤ k := by omega
  have h3 : ¬ k + h + 1 ≤ k + h := by omega
  fin_cases z
  · simp [mkCode, idxT1, h2, h3]
  · simp [mkCode, idxT1, h2, h3]
  · exact absurd rfl hz
  · simp [mkCode, idxT1, h2, h3]

lemma mkCode_idxT2_V (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) (c : Fin 3) :
    mkCode n m k h r a (Sum.inl (u, c)) (idxT2 k h r) = c := by
  have h2 : ¬ k + h + 2 ≤ k := by omega
  have h3 : ¬ k + h + 2 ≤ k + h := by omega
  simp [mkCode, idxT2, h2, h3]

lemma mkCode_idxT2_E2 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))) (idxT2 k h r) = 0 := by
  have h2 : ¬ k + h + 2 ≤ k := by omega
  have h3 : ¬ k + h + 2 ≤ k + h := by omega
  simp [mkCode, idxT2, h2, h3]

lemma mkCode_idxT2_E0 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 0))) (idxT2 k h r) = -(a (e, false)).2 := by
  have h2 : ¬ k + h + 2 ≤ k := by omega
  have h3 : ¬ k + h + 2 ≤ k + h := by omega
  simp [mkCode, idxT2, h2, h3]

lemma mkCode_idxT2_E1 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 1))) (idxT2 k h r) = -(a (e, true)).2 := by
  have h2 : ¬ k + h + 2 ≤ k := by omega
  have h3 : ¬ k + h + 2 ≤ k + h := by omega
  simp [mkCode, idxT2, h2, h3]

lemma mkCode_idxT2_E3 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 3))) (idxT2 k h r) = (a (e, false)).2 + (a (e, true)).2 := by
  have h2 : ¬ k + h + 2 ≤ k := by omega
  have h3 : ¬ k + h + 2 ≤ k + h := by omega
  simp [mkCode, idxT2, h2, h3]

lemma mkCode_idxU_V (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) (c : Fin 3)
    (t : Nat) (ht : t < k) :
    mkCode n m k h r a (Sum.inl (u, c)) (idxU k h r t ht) = bit3 u.val t := by
  have h2 : t + 1 ≤ k := by omega
  simp [mkCode, idxU, h2]

lemma mkCode_idxU_E2 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (t : Nat) (ht : t < k) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))) (idxU k h r t ht) = 0 := by
  have h2 : t + 1 ≤ k := by omega
  simp [mkCode, idxU, h2]

lemma mkCode_idxU_E0 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (t : Nat) (ht : t < k) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 0))) (idxU k h r t ht) = -(bit3 (a (e, false)).1.val t) := by
  have h2 : t + 1 ≤ k := by omega
  simp [mkCode, idxU, h2]

lemma mkCode_idxU_E1 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (t : Nat) (ht : t < k) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 1))) (idxU k h r t ht) = -(bit3 (a (e, true)).1.val t) := by
  have h2 : t + 1 ≤ k := by omega
  simp [mkCode, idxU, h2]

lemma mkCode_idxU_E3 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (t : Nat) (ht : t < k) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 3))) (idxU k h r t ht) =
      bit3 (a (e, false)).1.val t + bit3 (a (e, true)).1.val t := by
  have h2 : t + 1 ≤ k := by omega
  simp [mkCode, idxU, h2]

lemma mkCode_idxE_V (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) (c : Fin 3)
    (t : Nat) (ht : t < h) :
    mkCode n m k h r a (Sum.inl (u, c)) (idxE k h r t ht) = 0 := by
  have h2 : ¬ k + t + 1 ≤ k := by omega
  have h3 : k + t + 1 ≤ k + h := by omega
  simp [mkCode, idxE, h2, h3]

lemma mkCode_idxE_E2 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (t : Nat) (ht : t < h) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))) (idxE k h r t ht) = bit3 e.val t := by
  have h2 : ¬ k + t + 1 ≤ k := by omega
  have h3 : k + t + 1 ≤ k + h := by omega
  simp [mkCode, idxE, h2, h3]

lemma mkCode_idxE_E013 (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m)
    (z : Fin 4) (hz : z.val ≠ 2) (t : Nat) (ht : t < h) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, z))) (idxE k h r t ht) = -(bit3 e.val t) := by
  have h2 : ¬ k + t + 1 ≤ k := by omega
  have h3 : k + t + 1 ≤ k + h := by omega
  fin_cases z
  · simp [mkCode, idxE, h2, h3]
  · simp [mkCode, idxE, h2, h3]
  · exact absurd rfl hz
  · simp [mkCode, idxE, h2, h3]

lemma mkCode_idxP_P (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (j : Fin (2 ^ (r + 1)))
    (t : Nat) (ht : t < r + 1) :
    mkCode n m k h r a (Sum.inr (Sum.inr j)) (idxP k h r t ht) = bit3 j.val t := by
  have h2 : t + 1 ≤ r + 1 := by omega
  simp [mkCode, idxP, h2]

lemma mkCode_injective (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3)
    (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1) :
    Function.Injective (mkCode n m k h r a) := by
  intro x y hxy
  rcases x with ⟨u1, c1⟩ | (⟨e1, z1⟩ | j1) <;> rcases y with ⟨u2, c2⟩ | (⟨e2, z2⟩ | j2)
  · have hu : u1 = u2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le u1.isLt hn) (lt_of_lt_of_le u2.isLt hn) (fun t ht => by
      have := congrFun hxy (idxU k h r t ht)
      rwa [mkCode_idxU_V, mkCode_idxU_V] at this))
    have hc : c1 = c2 := by
      have := congrFun hxy (idxT2 k h r)
      rwa [mkCode_idxT2_V, mkCode_idxT2_V] at this
    subst hu; subst hc; rfl
  · exfalso
    have ht1 := congrFun hxy (idxT1 k h r)
    rw [mkCode_idxT1_V] at ht1
    by_cases hz2 : z2.val = 2
    · have hz2' : z2 = 2 := Fin.ext hz2
      subst hz2'
      rw [mkCode_idxT1_E2] at ht1
      exact absurd ht1 (by decide)
    · rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2] at ht1
      exact absurd ht1 (by decide)
  · exfalso
    have h0 := congrFun hxy (idx0 k h r)
    rw [mkCode_idx0_V, mkCode_idx0_P] at h0
    exact absurd h0 (by decide)
  · exfalso
    have ht1 := congrFun hxy (idxT1 k h r)
    rw [mkCode_idxT1_V] at ht1
    by_cases hz1 : z1.val = 2
    · have hz1' : z1 = 2 := Fin.ext hz1
      subst hz1'
      rw [mkCode_idxT1_E2] at ht1
      exact absurd ht1 (by decide)
    · rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1] at ht1
      exact absurd ht1 (by decide)
  · have ht1 := congrFun hxy (idxT1 k h r)
    by_cases hz1 : z1.val = 2 <;> by_cases hz2 : z2.val = 2
    · have hz1' : z1 = 2 := Fin.ext hz1
      have hz2' : z2 = 2 := Fin.ext hz2
      subst hz1'; subst hz2'
      have he : e1 = e2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm) (fun t ht => by
        have := congrFun hxy (idxE k h r t ht)
        rwa [mkCode_idxE_E2, mkCode_idxE_E2] at this))
      subst he; rfl
    · exfalso
      have hz1' : z1 = 2 := Fin.ext hz1
      subst hz1'
      rw [mkCode_idxT1_E2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2] at ht1
      exact absurd ht1 (by decide)
    · exfalso
      have hz2' : z2 = 2 := Fin.ext hz2
      subst hz2'
      rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxT1_E2] at ht1
      exact absurd ht1 (by decide)
    · have he : e1 = e2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm) (fun t ht => by
        have := congrFun hxy (idxE k h r t ht)
        rw [mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz2] at this
        exact neg_inj.mp this))
      subst he
      have hne_u : (a (e1, false)).1 ≠ (a (e1, true)).1 := ha_ne e1
      have hex_t : ∃ t < k, (a (e1, false)).1.val.testBit t ≠ (a (e1, true)).1.val.testBit t := by
        by_contra hall
        push Not at hall
        apply hne_u
        apply Fin.ext
        exact nat_eq_of_bit3_eq (lt_of_lt_of_le (a (e1, false)).1.isLt hn)
          (lt_of_lt_of_le (a (e1, true)).1.isLt hn) (fun t ht => bit3_eq_iff.mpr (hall t ht))
      obtain ⟨t0, ht0, hbit_ne⟩ := hex_t
      have hu0 := congrFun hxy (idxU k h r t0 ht0)
      have hz1_c := fin4_ne2 z1 hz1
      have hz2_c := fin4_ne2 z2 hz2
      rcases hz1_c with rfl | rfl | rfl <;> rcases hz2_c with rfl | rfl | rfl
      · rfl
      · exfalso
        rw [mkCode_idxU_E0, mkCode_idxU_E1] at hu0
        exact hbit_ne (bit3_eq_iff.mp (neg_inj.mp hu0))
      · exfalso
        rw [mkCode_idxU_E0, mkCode_idxU_E3] at hu0
        exact neg_bit3_ne_sum_of_ne hbit_ne (a (e1, false)).1.val hu0.symm
      · exfalso
        rw [mkCode_idxU_E1, mkCode_idxU_E0] at hu0
        exact hbit_ne (bit3_eq_iff.mp (neg_inj.mp hu0)).symm
      · rfl
      · exfalso
        rw [mkCode_idxU_E1, mkCode_idxU_E3] at hu0
        exact neg_bit3_ne_sum_of_ne hbit_ne (a (e1, true)).1.val hu0.symm
      · exfalso
        rw [mkCode_idxU_E3, mkCode_idxU_E0] at hu0
        exact neg_bit3_ne_sum_of_ne hbit_ne (a (e1, false)).1.val hu0
      · exfalso
        rw [mkCode_idxU_E3, mkCode_idxU_E1] at hu0
        exact neg_bit3_ne_sum_of_ne hbit_ne (a (e1, true)).1.val hu0
      · rfl
  · exfalso
    have h0 := congrFun hxy (idx0 k h r)
    rw [mkCode_idx0_E, mkCode_idx0_P] at h0
    exact absurd h0 (by decide)
  · exfalso
    have h0 := congrFun hxy (idx0 k h r)
    rw [mkCode_idx0_P, mkCode_idx0_V] at h0
    exact absurd h0 (by decide)
  · exfalso
    have h0 := congrFun hxy (idx0 k h r)
    rw [mkCode_idx0_P, mkCode_idx0_E] at h0
    exact absurd h0 (by decide)
  · have hj : j1 = j2 := Fin.ext (nat_eq_of_bit3_eq j1.isLt j2.isLt (fun t ht => by
      have := congrFun hxy (idxP k h r t ht)
      rwa [mkCode_idxP_P, mkCode_idxP_P] at this))
    subst hj; rfl

lemma sum_TV_zero (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) :
    mkCode n m k h r a (Sum.inl (u, 0)) +
    mkCode n m k h r a (Sum.inl (u, 1)) +
    mkCode n m k h r a (Sum.inl (u, 2)) = 0 := by
  funext idx
  simp only [Pi.add_apply, Pi.zero_apply, mkCode]
  split_ifs
  · decide
  · exact fin3_triple_add _
  · decide
  · decide
  · decide
  · decide

lemma sum_Toff_zero (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 0))) +
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 1))) +
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 3))) = 0 := by
  funext idx
  simp only [Pi.add_apply, Pi.zero_apply, mkCode]
  have h02 : ((0 : Fin 4).val = 2) = False := by decide
  have h00 : ((0 : Fin 4).val = 0) = True := by decide
  have h12 : ((1 : Fin 4).val = 2) = False := by decide
  have h10 : ((1 : Fin 4).val = 0) = False := by decide
  have h11 : ((1 : Fin 4).val = 1) = True := by decide
  have h32 : ((3 : Fin 4).val = 2) = False := by decide
  have h30 : ((3 : Fin 4).val = 0) = False := by decide
  have h31 : ((3 : Fin 4).val = 1) = False := by decide
  simp only [h02, h00, h12, h10, h11, h32, h30, h31, ite_false, ite_true]
  split_ifs
  · decide
  · exact fin3_neg_neg_add _ _
  · exact fin3_triple_neg _
  · decide
  · exact fin3_neg_neg_add _ _
  · decide

lemma sum_Ton_false_zero (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inl (a (e, false))) +
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))) +
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 0))) = 0 := by
  funext idx
  simp only [Pi.add_apply, Pi.zero_apply, mkCode]
  have h22 : ((2 : Fin 4).val = 2) = True := by decide
  have h02 : ((0 : Fin 4).val = 2) = False := by decide
  have h00 : ((0 : Fin 4).val = 0) = True := by decide
  simp only [h22, h02, h00, ite_false, ite_true]
  split_ifs
  · decide
  · exact fin3_add_zero_neg _
  · exact fin3_zero_add_neg _
  · decide
  · exact fin3_add_zero_neg _
  · decide

lemma sum_Ton_true_zero (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    mkCode n m k h r a (Sum.inl (a (e, true))) +
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))) +
    mkCode n m k h r a (Sum.inr (Sum.inl (e, 1))) = 0 := by
  funext idx
  simp only [Pi.add_apply, Pi.zero_apply, mkCode]
  have h22 : ((2 : Fin 4).val = 2) = True := by decide
  have h12 : ((1 : Fin 4).val = 2) = False := by decide
  have h10 : ((1 : Fin 4).val = 0) = False := by decide
  have h11 : ((1 : Fin 4).val = 1) = True := by decide
  simp only [h22, h12, h10, h11, ite_false, ite_true]
  split_ifs
  · decide
  · exact fin3_add_zero_neg _
  · exact fin3_zero_add_neg _
  · decide
  · exact fin3_add_zero_neg _
  · decide

def activePred (n m r : Nat) (on : Fin m → Bool) (d : Nat) :
    ((Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin (2 ^ (r + 1)))) → Bool :=
  fun i => Sum.elim (fun _ => true)
    (Sum.elim (fun z : Fin m × Fin 4 =>
      decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3)))
      (fun j : Fin (2 ^ (r + 1)) => decide (j.val < d))) i

def TV (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (u : Fin n) :
    Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3) :=
  {mkCode n m k h r a (Sum.inl (u, 0)),
   mkCode n m k h r a (Sum.inl (u, 1)),
   mkCode n m k h r a (Sum.inl (u, 2))}

def Toff (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) :
    Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3) :=
  {mkCode n m k h r a (Sum.inr (Sum.inl (e, 0))),
   mkCode n m k h r a (Sum.inr (Sum.inl (e, 1))),
   mkCode n m k h r a (Sum.inr (Sum.inl (e, 3)))}

def Ton (n m k h r : Nat) (a : Fin m × Bool → Fin n × Fin 3) (e : Fin m) (b : Bool) :
    Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3) :=
  {mkCode n m k h r a (Sum.inl (a (e, b))),
   mkCode n m k h r a (Sum.inr (Sum.inl (e, 2))),
   mkCode n m k h r a (Sum.inr (Sum.inl (e, if b then 1 else 0)))}

lemma classify_triple_aux (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3)
    (on : Fin m → Bool) (d : Nat)
    (x1 x2 x3 : (Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin (2 ^ (r + 1))))
    (h12 : x1 ≠ x2) (h23 : x2 ≠ x3) (h13 : x1 ≠ x3)
    (ha1 : activePred n m r on d x1 = true)
    (ha2 : activePred n m r on d x2 = true)
    (ha3 : activePred n m r on d x3 = true)
    (hsum : mkCode n m k h r a x1 + mkCode n m k h r a x2 + mkCode n m k h r a x3 = 0) :
    (∃ u : Fin n, ({mkCode n m k h r a x1, mkCode n m k h r a x2, mkCode n m k h r a x3} : Finset _) = TV n m k h r a u) ∨
    (∃ e : Fin m, on e = false ∧ ({mkCode n m k h r a x1, mkCode n m k h r a x2, mkCode n m k h r a x3} : Finset _) = Toff n m k h r a e) ∨
    (∃ e : Fin m, ∃ b : Bool, on e = true ∧ ({mkCode n m k h r a x1, mkCode n m k h r a x2, mkCode n m k h r a x3} : Finset _) = Ton n m k h r a e b) := by
  have hsum_at : ∀ idx, mkCode n m k h r a x1 idx + mkCode n m k h r a x2 idx + mkCode n m k h r a x3 idx = 0 := by
    intro idx
    simpa [Pi.add_apply, Pi.zero_apply] using congrFun hsum idx
  have h0 := hsum_at (idx0 k h r)
  have h0_01 : ∀ x, mkCode n m k h r a x (idx0 k h r) = 0 ∨ mkCode n m k h r a x (idx0 k h r) = 1 := by
    intro x
    rcases x with ⟨u, c⟩ | (⟨e, z⟩ | j)
    · left; exact mkCode_idx0_V n m k h r a u c
    · left; exact mkCode_idx0_E n m k h r a e z
    · right; exact mkCode_idx0_P n m k h r a j
  have ⟨h0_12, h0_23⟩ := fin3_sum_zero_of_01 (h0_01 x1) (h0_01 x2) (h0_01 x3) h0
  have hno_pad : ∀ y1 y2 y3 : (Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin (2 ^ (r + 1))),
      y1 ≠ y2 →
      mkCode n m k h r a y1 (idx0 k h r) = 1 →
      mkCode n m k h r a y2 (idx0 k h r) = 1 →
      mkCode n m k h r a y3 (idx0 k h r) = 1 →
      (∀ idx, mkCode n m k h r a y1 idx + mkCode n m k h r a y2 idx + mkCode n m k h r a y3 idx = 0) → False := by
    intro y1 y2 y3 hy12 hp1 hp2 hp3 hys
    rcases y1 with ⟨u, c⟩ | (⟨e, z⟩ | j1)
    · rw [mkCode_idx0_V] at hp1; exact absurd hp1 (by decide)
    · rw [mkCode_idx0_E] at hp1; exact absurd hp1 (by decide)
    · rcases y2 with ⟨u, c⟩ | (⟨e, z⟩ | j2)
      · rw [mkCode_idx0_V] at hp2; exact absurd hp2 (by decide)
      · rw [mkCode_idx0_E] at hp2; exact absurd hp2 (by decide)
      · rcases y3 with ⟨u, c⟩ | (⟨e, z⟩ | j3)
        · rw [mkCode_idx0_V] at hp3; exact absurd hp3 (by decide)
        · rw [mkCode_idx0_E] at hp3; exact absurd hp3 (by decide)
        · apply hy12
          congr 2
          apply Fin.ext
          apply nat_eq_of_bit3_eq j1.isLt j2.isLt
          intro t ht
          have hst := hys (idxP k h r t ht)
          rw [mkCode_idxP_P, mkCode_idxP_P, mkCode_idxP_P] at hst
          exact (fin3_sum_zero_of_01 (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) hst).1
  have hnot_pad1 : mkCode n m k h r a x1 (idx0 k h r) = 0 := by
    rcases h0_01 x1 with h | h
    · exact h
    · exfalso
      exact hno_pad x1 x2 x3 h12 h (h0_12.symm.trans h) (h0_23.symm.trans (h0_12.symm.trans h)) hsum_at
  have hnot_pad2 : mkCode n m k h r a x2 (idx0 k h r) = 0 := h0_12.symm.trans hnot_pad1
  have hnot_pad3 : mkCode n m k h r a x3 (idx0 k h r) = 0 := h0_23.symm.trans hnot_pad2
  have h012 : ∀ (u : Fin n) (c : Fin 3) (e1 : Fin m) (e2 : Fin m) (z2 : Fin 4),
      activePred n m r on d (Sum.inr (Sum.inl (e1, 2))) = true →
      activePred n m r on d (Sum.inr (Sum.inl (e2, z2))) = true →
      z2.val ≠ 2 →
      (∀ idx, mkCode n m k h r a (Sum.inl (u, c)) idx +
              mkCode n m k h r a (Sum.inr (Sum.inl (e1, 2))) idx +
              mkCode n m k h r a (Sum.inr (Sum.inl (e2, z2))) idx = 0) →
      ∃ b : Bool, on e1 = true ∧
        ({mkCode n m k h r a (Sum.inl (u, c)),
          mkCode n m k h r a (Sum.inr (Sum.inl (e1, 2))),
          mkCode n m k h r a (Sum.inr (Sum.inl (e2, z2)))} : Finset _) = Ton n m k h r a e1 b := by
    intro u c e1 e2 z2 hae1 hae2 hz2 hs
    have hon1 : on e1 = true := by
      simp only [activePred, Sum.elim_inr, Sum.elim_inl] at hae1
      cases h : on e1
      · rw [h] at hae1; simp at hae1
      · rfl
    have he12 : e1 = e2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm) (fun t ht => by
      have hst := hs (idxE k h r t ht)
      rw [mkCode_idxE_V, mkCode_idxE_E2, mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz2] at hst
      exact fin3_eq_of_zero_add_neg hst))
    subst he12
    have hz2_lt2 : z2 = 0 ∨ z2 = 1 := by
      simp only [activePred, Sum.elim_inr, Sum.elim_inl, hon1, ite_true] at hae2
      rcases fin4_ne2 z2 hz2 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp at hae2
    rcases hz2_lt2 with rfl | rfl
    · have hu : u = (a (e1, false)).1 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le u.isLt hn)
        (lt_of_lt_of_le (a (e1, false)).1.isLt hn) (fun t ht => by
        have hst := hs (idxU k h r t ht)
        rw [mkCode_idxU_V, mkCode_idxU_E2, mkCode_idxU_E0] at hst
        exact fin3_eq_of_add_zero_neg hst))
      have hc : c = (a (e1, false)).2 := by
        have hst := hs (idxT2 k h r)
        rw [mkCode_idxT2_V, mkCode_idxT2_E2, mkCode_idxT2_E0] at hst
        exact fin3_eq_of_add_zero_neg hst
      refine ⟨false, hon1, ?_⟩
      have huc : (u, c) = a (e1, false) := Prod.ext hu hc
      unfold Ton
      rw [huc]
      simp only [Bool.false_eq_true, ite_false]
    · have hu : u = (a (e1, true)).1 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le u.isLt hn)
        (lt_of_lt_of_le (a (e1, true)).1.isLt hn) (fun t ht => by
        have hst := hs (idxU k h r t ht)
        rw [mkCode_idxU_V, mkCode_idxU_E2, mkCode_idxU_E1] at hst
        exact fin3_eq_of_add_zero_neg hst))
      have hc : c = (a (e1, true)).2 := by
        have hst := hs (idxT2 k h r)
        rw [mkCode_idxT2_V, mkCode_idxT2_E2, mkCode_idxT2_E1] at hst
        exact fin3_eq_of_add_zero_neg hst
      refine ⟨true, hon1, ?_⟩
      have huc : (u, c) = a (e1, true) := Prod.ext hu hc
      unfold Ton
      rw [huc]
      simp only [ite_true]
  rcases x1 with ⟨u1, c1⟩ | (⟨e1, z1⟩ | j1)
  · rcases x2 with ⟨u2, c2⟩ | (⟨e2, z2⟩ | j2)
    · rcases x3 with ⟨u3, c3⟩ | (⟨e3, z3⟩ | j3)
      · left
        have hu12 : u1 = u2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le u1.isLt hn) (lt_of_lt_of_le u2.isLt hn) (fun t ht => by
          have hst := hsum_at (idxU k h r t ht)
          rw [mkCode_idxU_V, mkCode_idxU_V, mkCode_idxU_V] at hst
          exact (fin3_sum_zero_of_01 (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) hst).1))
        have hu23 : u2 = u3 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le u2.isLt hn) (lt_of_lt_of_le u3.isLt hn) (fun t ht => by
          have hst := hsum_at (idxU k h r t ht)
          rw [mkCode_idxU_V, mkCode_idxU_V, mkCode_idxU_V] at hst
          exact (fin3_sum_zero_of_01 (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) hst).2))
        subst hu12; subst hu23
        have hc12 : c1 ≠ c2 := fun h => h12 (by subst h; rfl)
        have hc23 : c2 ≠ c3 := fun h => h23 (by subst h; rfl)
        have hc13 : c1 ≠ c3 := fun h => h13 (by subst h; rfl)
        exact ⟨u1, fin3_set_eq (fun c => mkCode n m k h r a (Sum.inl (u1, c))) c1 c2 c3 hc12 hc23 hc13⟩
      · exfalso
        have ht1 := hsum_at (idxT1 k h r)
        rw [mkCode_idxT1_V, mkCode_idxT1_V] at ht1
        by_cases hz3 : z3.val = 2
        · have hz3' : z3 = 2 := Fin.ext hz3; subst hz3'
          rw [mkCode_idxT1_E2] at ht1; exact absurd ht1 (by decide)
        · rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz3] at ht1; exact absurd ht1 (by decide)
      · rw [mkCode_idx0_P] at hnot_pad3; exact absurd hnot_pad3 (by decide)
    · rcases x3 with ⟨u3, c3⟩ | (⟨e3, z3⟩ | j3)
      · exfalso
        have ht1 := hsum_at (idxT1 k h r)
        rw [mkCode_idxT1_V, mkCode_idxT1_V] at ht1
        by_cases hz2 : z2.val = 2
        · have hz2' : z2 = 2 := Fin.ext hz2; subst hz2'
          rw [mkCode_idxT1_E2] at ht1; exact absurd ht1 (by decide)
        · rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2] at ht1; exact absurd ht1 (by decide)
      · right; right
        have ht1 := hsum_at (idxT1 k h r)
        rw [mkCode_idxT1_V] at ht1
        by_cases hz2 : z2.val = 2 <;> by_cases hz3 : z3.val = 2
        · exfalso
          have hz2' : z2 = 2 := Fin.ext hz2; have hz3' : z3 = 2 := Fin.ext hz3
          subst hz2'; subst hz3'
          rw [mkCode_idxT1_E2, mkCode_idxT1_E2] at ht1; exact absurd ht1 (by decide)
        · have hz2' : z2 = 2 := Fin.ext hz2; subst hz2'
          obtain ⟨b, hon, heq⟩ := h012 u1 c1 e2 e3 z3 ha2 ha3 hz3 hsum_at
          exact ⟨e2, b, hon, heq⟩
        · have hz3' : z3 = 2 := Fin.ext hz3; subst hz3'
          obtain ⟨b, hon, heq⟩ := h012 u1 c1 e3 e2 z2 ha3 ha2 hz2 (fun idx => by
            have := hsum_at idx; rw [← this]; ac_rfl)
          refine ⟨e3, b, hon, ?_⟩
          rw [← heq]; exact triple_swap23 _ _ _
        · exfalso
          rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz3] at ht1
          exact absurd ht1 (by decide)
      · rw [mkCode_idx0_P] at hnot_pad3; exact absurd hnot_pad3 (by decide)
    · rw [mkCode_idx0_P] at hnot_pad2; exact absurd hnot_pad2 (by decide)
  · rcases x2 with ⟨u2, c2⟩ | (⟨e2, z2⟩ | j2)
    · rcases x3 with ⟨u3, c3⟩ | (⟨e3, z3⟩ | j3)
      · exfalso
        have ht1 := hsum_at (idxT1 k h r)
        rw [mkCode_idxT1_V, mkCode_idxT1_V] at ht1
        by_cases hz1 : z1.val = 2
        · have hz1' : z1 = 2 := Fin.ext hz1; subst hz1'
          rw [mkCode_idxT1_E2] at ht1; exact absurd ht1 (by decide)
        · rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1] at ht1; exact absurd ht1 (by decide)
      · right; right
        have ht1 := hsum_at (idxT1 k h r)
        rw [mkCode_idxT1_V] at ht1
        by_cases hz1 : z1.val = 2 <;> by_cases hz3 : z3.val = 2
        · exfalso
          have hz1' : z1 = 2 := Fin.ext hz1; have hz3' : z3 = 2 := Fin.ext hz3
          subst hz1'; subst hz3'
          rw [mkCode_idxT1_E2, mkCode_idxT1_E2] at ht1; exact absurd ht1 (by decide)
        · have hz1' : z1 = 2 := Fin.ext hz1; subst hz1'
          obtain ⟨b, hon, heq⟩ := h012 u2 c2 e1 e3 z3 ha1 ha3 hz3 (fun idx => by
            have := hsum_at idx; rw [← this]; ac_rfl)
          refine ⟨e1, b, hon, ?_⟩
          rw [← heq]; exact triple_swap12 _ _ _
        · have hz3' : z3 = 2 := Fin.ext hz3; subst hz3'
          obtain ⟨b, hon, heq⟩ := h012 u2 c2 e3 e1 z1 ha3 ha1 hz1 (fun idx => by
            have := hsum_at idx; rw [← this]; ac_rfl)
          refine ⟨e3, b, hon, ?_⟩
          rw [← heq]; exact triple_rot1 _ _ _
        · exfalso
          rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz3] at ht1
          exact absurd ht1 (by decide)
      · rw [mkCode_idx0_P] at hnot_pad3; exact absurd hnot_pad3 (by decide)
    · rcases x3 with ⟨u3, c3⟩ | (⟨e3, z3⟩ | j3)
      · right; right
        have ht1 := hsum_at (idxT1 k h r)
        rw [mkCode_idxT1_V] at ht1
        by_cases hz1 : z1.val = 2 <;> by_cases hz2 : z2.val = 2
        · exfalso
          have hz1' : z1 = 2 := Fin.ext hz1; have hz2' : z2 = 2 := Fin.ext hz2
          subst hz1'; subst hz2'
          rw [mkCode_idxT1_E2, mkCode_idxT1_E2] at ht1; exact absurd ht1 (by decide)
        · have hz1' : z1 = 2 := Fin.ext hz1; subst hz1'
          obtain ⟨b, hon, heq⟩ := h012 u3 c3 e1 e2 z2 ha1 ha2 hz2 (fun idx => by
            have := hsum_at idx; rw [← this]; ac_rfl)
          refine ⟨e1, b, hon, ?_⟩
          rw [← heq]; exact triple_rot2 _ _ _
        · have hz2' : z2 = 2 := Fin.ext hz2; subst hz2'
          obtain ⟨b, hon, heq⟩ := h012 u3 c3 e2 e1 z1 ha2 ha1 hz1 (fun idx => by
            have := hsum_at idx; rw [← this]; ac_rfl)
          refine ⟨e2, b, hon, ?_⟩
          rw [← heq]; exact triple_rev _ _ _
        · exfalso
          rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2] at ht1
          exact absurd ht1 (by decide)
      · have ht1 := hsum_at (idxT1 k h r)
        by_cases hz1 : z1.val = 2 <;> by_cases hz2 : z2.val = 2 <;> by_cases hz3 : z3.val = 2
        · exfalso
          have hz1' : z1 = 2 := Fin.ext hz1; have hz2' : z2 = 2 := Fin.ext hz2; have hz3' : z3 = 2 := Fin.ext hz3
          subst hz1'; subst hz2'; subst hz3'
          have he12 : e1 = e2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm) (fun t ht => by
            have hst := hsum_at (idxE k h r t ht)
            rw [mkCode_idxE_E2, mkCode_idxE_E2, mkCode_idxE_E2] at hst
            exact (fin3_sum_zero_of_01 (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) hst).1))
          subst he12; exact h12 rfl
        · exfalso
          have hz1' : z1 = 2 := Fin.ext hz1; have hz2' : z2 = 2 := Fin.ext hz2
          subst hz1'; subst hz2'
          rw [mkCode_idxT1_E2, mkCode_idxT1_E2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz3] at ht1
          exact absurd ht1 (by decide)
        · exfalso
          have hz1' : z1 = 2 := Fin.ext hz1; have hz3' : z3 = 2 := Fin.ext hz3
          subst hz1'; subst hz3'
          rw [mkCode_idxT1_E2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2, mkCode_idxT1_E2] at ht1
          exact absurd ht1 (by decide)
        · exfalso
          have hz1' : z1 = 2 := Fin.ext hz1; subst hz1'
          rw [mkCode_idxT1_E2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz3] at ht1
          exact absurd ht1 (by decide)
        · exfalso
          have hz2' : z2 = 2 := Fin.ext hz2; have hz3' : z3 = 2 := Fin.ext hz3
          subst hz2'; subst hz3'
          rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxT1_E2, mkCode_idxT1_E2] at ht1
          exact absurd ht1 (by decide)
        · exfalso
          have hz2' : z2 = 2 := Fin.ext hz2; subst hz2'
          rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxT1_E2, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz3] at ht1
          exact absurd ht1 (by decide)
        · exfalso
          have hz3' : z3 = 2 := Fin.ext hz3; subst hz3'
          rw [mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxT1_E013 _ _ _ _ _ _ _ _ hz2, mkCode_idxT1_E2] at ht1
          exact absurd ht1 (by decide)
        · right; left
          have he12 : e1 = e2 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le e1.isLt hm) (lt_of_lt_of_le e2.isLt hm) (fun t ht => by
            have hst := hsum_at (idxE k h r t ht)
            rw [mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz2, mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz3] at hst
            exact (fin3_sum_zero_neg_01 (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) hst).1))
          have he23 : e2 = e3 := Fin.ext (nat_eq_of_bit3_eq (lt_of_lt_of_le e2.isLt hm) (lt_of_lt_of_le e3.isLt hm) (fun t ht => by
            have hst := hsum_at (idxE k h r t ht)
            rw [mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz1, mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz2, mkCode_idxE_E013 _ _ _ _ _ _ _ _ hz3] at hst
            exact (fin3_sum_zero_neg_01 (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) (bit3_eq_zero_or_one _ _) hst).2))
          subst he12; subst he23
          have hz12 : z1 ≠ z2 := fun h => h12 (by subst h; rfl)
          have hz23 : z2 ≠ z3 := fun h => h23 (by subst h; rfl)
          have hz13 : z1 ≠ z3 := fun h => h13 (by subst h; rfl)
          have h3in : z1 = 3 ∨ z2 = 3 ∨ z3 = 3 := fin4_has3 z1 z2 z3 hz1 hz2 hz3 hz12 hz23 hz13
          have hoff : on e1 = false := by
            rcases h3in with rfl | rfl | rfl
            · simp only [activePred, Sum.elim_inr, Sum.elim_inl] at ha1
              cases h : on e1
              · rfl
              · rw [h] at ha1; simp at ha1
            · simp only [activePred, Sum.elim_inr, Sum.elim_inl] at ha2
              cases h : on e1
              · rfl
              · rw [h] at ha2; simp at ha2
            · simp only [activePred, Sum.elim_inr, Sum.elim_inl] at ha3
              cases h : on e1
              · rfl
              · rw [h] at ha3; simp at ha3
          exact ⟨e1, hoff, fin4_set013_eq (fun z => mkCode n m k h r a (Sum.inr (Sum.inl (e1, z)))) z1 z2 z3 hz1 hz2 hz3 hz12 hz23 hz13⟩
      · rw [mkCode_idx0_P] at hnot_pad3; exact absurd hnot_pad3 (by decide)
    · rw [mkCode_idx0_P] at hnot_pad2; exact absurd hnot_pad2 (by decide)
  · rw [mkCode_idx0_P] at hnot_pad1; exact absurd hnot_pad1 (by decide)

lemma classify_line (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3)
    (on : Fin m → Bool) (d : Nat)
    (s : Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3))
    (hsub : s ⊆ (Finset.univ.filter (fun i => activePred n m r on d i = true)).image (mkCode n m k h r a))
    (hc : s.card = 3) (hs : s.sum (fun w => w) = 0) :
    (∃ u : Fin n, s = TV n m k h r a u) ∨
    (∃ e : Fin m, on e = false ∧ s = Toff n m k h r a e) ∨
    (∃ e : Fin m, ∃ b : Bool, on e = true ∧ s = Ton n m k h r a e b) := by
  obtain ⟨w1, w2, w3, hw12, hw23, hw13, rfl⟩ := finset_card3_exists hc
  have hm1 : w1 ∈ (Finset.univ.filter (fun i => activePred n m r on d i = true)).image (mkCode n m k h r a) := hsub (by simp)
  have hm2 : w2 ∈ (Finset.univ.filter (fun i => activePred n m r on d i = true)).image (mkCode n m k h r a) := hsub (by simp)
  have hm3 : w3 ∈ (Finset.univ.filter (fun i => activePred n m r on d i = true)).image (mkCode n m k h r a) := hsub (by simp)
  rw [Finset.mem_image] at hm1 hm2 hm3
  obtain ⟨x1, hx1, rfl⟩ := hm1
  obtain ⟨x2, hx2, rfl⟩ := hm2
  obtain ⟨x3, hx3, rfl⟩ := hm3
  have ha1 : activePred n m r on d x1 = true := (Finset.mem_filter.mp hx1).2
  have ha2 : activePred n m r on d x2 = true := (Finset.mem_filter.mp hx2).2
  have ha3 : activePred n m r on d x3 = true := (Finset.mem_filter.mp hx3).2
  have h12 : x1 ≠ x2 := fun h => hw12 (by rw [h])
  have h23 : x2 ≠ x3 := fun h => hw23 (by rw [h])
  have h13 : x1 ≠ x3 := fun h => hw13 (by rw [h])
  have hsum : mkCode n m k h r a x1 + mkCode n m k h r a x2 + mkCode n m k h r a x3 = 0 := by
    rw [Finset.sum_insert (by simp [hw12, hw13]), Finset.sum_insert (by simp [hw23]), Finset.sum_singleton] at hs
    calc mkCode n m k h r a x1 + mkCode n m k h r a x2 + mkCode n m k h r a x3
        = mkCode n m k h r a x1 + (mkCode n m k h r a x2 + mkCode n m k h r a x3) := by ac_rfl
      _ = 0 := hs
  exact classify_triple_aux n m k h r hn hm a on d x1 x2 x3 h12 h23 h13 ha1 ha2 ha3 hsum

lemma active_card (n m r : Nat) (on : Fin m → Bool) (d : Nat) (hd : d ≤ 2 ^ (r + 1)) :
    (Finset.univ.filter (fun i => activePred n m r on d i = true)).card = 3 * n + 3 * m + d := by
  let I1 := Fin n × Fin 3
  let I2 := Fin m × Fin 4
  let I3 := Fin (2 ^ (r + 1))
  let S := Finset.univ.filter (fun i : I1 ⊕ (I2 ⊕ I3) => activePred n m r on d i = true)
  let emb1 : I1 ↪ I1 ⊕ (I2 ⊕ I3) := ⟨Sum.inl, Sum.inl_injective⟩
  let emb2 : I2 ↪ I1 ⊕ (I2 ⊕ I3) := ⟨fun z => Sum.inr (Sum.inl z), fun _ _ h => by injection h with h'; injection h'⟩
  let emb3 : I3 ↪ I1 ⊕ (I2 ⊕ I3) := ⟨fun j => Sum.inr (Sum.inr j), fun _ _ h => by injection h with h'; injection h'⟩
  have hdisj : S =
      (Finset.univ : Finset I1).map emb1 ∪
      ((Finset.univ.filter (fun z : I2 =>
        (decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3))) = true)).map emb2 ∪
       (Finset.univ.filter (fun j : I3 => j.val < d)).map emb3) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_map, Finset.mem_map, Finset.mem_map]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, emb1, emb2, emb3, Function.Embedding.coeFn_mk]
    rcases x with ⟨u, c⟩ | (⟨e, z⟩ | j)
    · simp [activePred]
    · simp only [activePred, Sum.elim_inr, Sum.elim_inl]
      constructor
      · intro h; right; left; exact ⟨(e, z), h, rfl⟩
      · rintro (⟨_, h⟩ | (⟨p, hp, h⟩ | ⟨_, _, h⟩))
        · exact absurd h Sum.inl_ne_inr
        · injection h with h'; injection h' with h''; subst h''; exact hp
        · injection h with h'; exact absurd h' Sum.inr_ne_inl
    · simp only [activePred, Sum.elim_inr, decide_eq_true_eq]
      constructor
      · intro h; right; right; exact ⟨j, h, rfl⟩
      · rintro (⟨_, h⟩ | (⟨_, _, h⟩ | ⟨j', hj', h⟩))
        · exact absurd h Sum.inl_ne_inr
        · injection h with h'; exact absurd h' Sum.inl_ne_inr
        · injection h with h'; injection h' with h''; subst h''; exact hj'
  change S.card = 3 * n + 3 * m + d
  rw [hdisj]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, Finset.card_map]
    have hc1 : (Finset.univ : Finset I1).card = 3 * n := by
      simp [I1, Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hc2 : (Finset.univ.filter (fun z : I2 =>
        (decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3))) = true)).card = 3 * m := by
      have hbi : (Finset.univ.filter (fun z : I2 =>
          (decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3))) = true)) =
          Finset.univ.biUnion (fun e : Fin m =>
            (Finset.univ.filter (fun z : Fin 4 =>
              (decide (z < 2) || (if on e then decide (z = 2) else decide (z = 3))) = true)).map
              ⟨fun z => (e, z), fun _ _ h => by injection h⟩) := by
        ext ⟨e, z⟩
        rw [Finset.mem_filter, Finset.mem_biUnion]
        simp only [Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        constructor
        · intro h; exact ⟨e, z, h, rfl⟩
        · rintro ⟨e', z', hz', hpair⟩
          injection hpair with he hz
          subst he; subst hz; exact hz'
      rw [hbi, Finset.card_biUnion]
      · have h3 : ∀ e : Fin m, ((Finset.univ.filter (fun z : Fin 4 =>
            (decide (z < 2) || (if on e then decide (z = 2) else decide (z = 3))) = true)).map
              ⟨fun z => (e, z), fun _ _ h => by injection h⟩).card = 3 := by
          intro e
          rw [Finset.card_map]
          cases on e <;> decide
        rw [Finset.sum_congr rfl (fun e _ => h3 e)]
        simp [mul_comm]
      · intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨e, z⟩ h1 h2
        rcases Finset.mem_map.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_map.mp h2 with ⟨_, _, h2'⟩
        exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
    have hc3 : (Finset.univ.filter (fun j : I3 => j.val < d)).card = d := by
      have hbij : (Finset.univ.filter (fun j : I3 => j.val < d)).card = (Finset.univ : Finset (Fin d)).card := by
        apply Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro j1 _ j2 _ heq; exact Fin.ext (congrArg (fun x : Fin d => x.val) heq)
        · intro k _
          exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
      simpa [Fintype.card_fin] using hbij
    rw [hc1, hc2, hc3]; omega
  · rw [Finset.disjoint_left]; intro x h1 h2; simp [emb2, emb3] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩; exact Sum.inl_ne_inr (Sum.inr.inj h).symm
  · rw [Finset.disjoint_left]; intro x h1 h2; simp [emb1, emb2, emb3] at h1 h2
    rcases h1 with ⟨_, rfl⟩; rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact Sum.inl_ne_inr h.symm

lemma TV_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1) (u : Fin n) :
    (TV n m k h r a u).card = 3 := by
  have hinj := mkCode_injective n m k h r hn hm a ha_ne
  unfold TV
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hinj.eq_iff]
  · simp [hinj.eq_iff]

lemma Toff_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1) (e : Fin m) :
    (Toff n m k h r a e).card = 3 := by
  have hinj := mkCode_injective n m k h r hn hm a ha_ne
  unfold Toff
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hinj.eq_iff]
  · simp [hinj.eq_iff]

lemma Ton_card (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) (b : Bool) :
    (Ton n m k h r a e b).card = 3 := by
  have hinj := mkCode_injective n m k h r hn hm a ha_ne
  unfold Ton
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · cases b <;> simp [hinj.eq_iff]
  · cases b <;> simp [hinj.eq_iff]

lemma TV_sum (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1) (u : Fin n) :
    (TV n m k h r a u).sum (fun w => w) = 0 := by
  have hinj := mkCode_injective n m k h r hn hm a ha_ne
  unfold TV
  rw [Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_singleton]
  have := sum_TV_zero n m k h r a u
  rw [← this]; ac_rfl

lemma Toff_sum (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1) (e : Fin m) :
    (Toff n m k h r a e).sum (fun w => w) = 0 := by
  have hinj := mkCode_injective n m k h r hn hm a ha_ne
  unfold Toff
  rw [Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_singleton]
  have := sum_Toff_zero n m k h r a e
  rw [← this]; ac_rfl

lemma Ton_sum (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (e : Fin m) (b : Bool) :
    (Ton n m k h r a e b).sum (fun w => w) = 0 := by
  have hinj := mkCode_injective n m k h r hn hm a ha_ne
  unfold Ton
  cases b
  · rw [Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_singleton]
    simp only [Bool.false_eq_true, ite_false]
    have := sum_Ton_false_zero n m k h r a e
    rw [← this]; ac_rfl
  · rw [Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_insert (by simp [hinj.eq_iff]), Finset.sum_singleton]
    simp only [ite_true]
    have := sum_Ton_true_zero n m k h r a e
    rw [← this]; ac_rfl

lemma chunk_pairs {α : Type*} [DecidableEq α] (R : Finset α) (b' : Nat) (hR : R.card ≤ 2 * b') :
    ∃ g : Fin b' → Finset α,
      (∀ w, w ∈ R ↔ ∃ j, w ∈ g j) ∧ ∀ j, (g j).card ≤ 2 := by
  let L := R.toList
  have hLlen : L.length = R.card := Finset.length_toList R
  let g : Fin b' → Finset α := fun j =>
    let s1 : Finset α := if h1 : 2 * j.val < L.length then {L[2 * j.val]'h1} else ∅
    let s2 : Finset α := if h2 : 2 * j.val + 1 < L.length then {L[2 * j.val + 1]'h2} else ∅
    s1 ∪ s2
  refine ⟨g, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      have hwL : w ∈ L := Finset.mem_toList.mpr hw
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hwL
      have hjlt : idx / 2 < b' := by omega
      refine ⟨⟨idx / 2, hjlt⟩, ?_⟩
      dsimp [g]
      by_cases hev : idx % 2 = 0
      · have h1 : 2 * (idx / 2) = idx := by omega
        apply Finset.mem_union_left
        rw [dite_eq_left (by omega)]
        simp [h1]
      · have h2 : 2 * (idx / 2) + 1 = idx := by omega
        apply Finset.mem_union_right
        rw [dite_eq_left (by omega)]
        simp [h2]
    · rintro ⟨j, hw⟩
      dsimp [g] at hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · split_ifs at h1 with hc1
        · rw [Finset.mem_singleton] at h1; subst h1
          exact Finset.mem_toList.mp (List.getElem_mem hc1)
        · exact absurd h1 (Finset.notMem_empty _)
      · split_ifs at h2 with hc2
        · rw [Finset.mem_singleton] at h2; subst h2
          exact Finset.mem_toList.mp (List.getElem_mem hc2)
        · exact absurd h2 (Finset.notMem_empty _)
  · intro j
    dsimp [g]
    have h1 : (if h1 : 2 * j.val < L.length then ({L[2 * j.val]'h1} : Finset α) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if h2 : 2 * j.val + 1 < L.length then ({L[2 * j.val + 1]'h2} : Finset α) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    exact le_trans (Finset.card_union_le _ _) (by omega)

lemma build_banks (n m k h r : Nat) (hn : n ≤ 2 ^ k) (hm : m ≤ 2 ^ h)
    (a : Fin m × Bool → Fin n × Fin 3) (ha_inj : Function.Injective a)
    (ha_ne : ∀ e, (a (e, false)).1 ≠ (a (e, true)).1)
    (on : Fin m → Bool) (d : Nat) (hd : d ≤ 2 ^ (r + 1)) (b : Nat)
    (S : Finset (Fin n)) (hbudg : 3 * n + 2 * m + d ≤ 2 * b + S.card)
    (hind : ∀ e, on e = true → ¬ ((a (e, false)).1 ∈ S ∧ (a (e, true)).1 ∈ S)) :
    let A := (Finset.univ.filter (fun i => activePred n m r on d i = true)).image (mkCode n m k h r a)
    ∃ bank : Fin b → Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3),
      (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
      ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
        (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v) := by
  intro A
  have hcode_inj := mkCode_injective n m k h r hn hm a ha_ne
  have hA_card : A.card = 3 * n + 3 * m + d := by
    rw [Finset.card_image_of_injective _ hcode_inj]
    exact active_card n m r on d hd
  have hSle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have htle : S.card + m ≤ b := by omega
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let edgeTriple : Fin m → Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3) := fun e =>
    if on e = false then Toff n m k h r a e
    else if (a (e, false)).1 ∉ S then Ton n m k h r a e false
    else Ton n m k h r a e true
  let T_all : Fin (S.card + m) → Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3) := fun idx =>
    if hlt : idx.val < S.card then TV n m k h r a (eS ⟨idx.val, hlt⟩).1
    else edgeTriple ⟨idx.val - S.card, by omega⟩
  have hTV_sub : ∀ u : Fin n, TV n m k h r a u ⊆ A := by
    intro u w hw
    simp only [TV, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;>
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  have hedge_sub : ∀ e : Fin m, edgeTriple e ⊆ A := by
    intro e w hw
    dsimp [edgeTriple] at hw
    split_ifs at hw with hoff hnf
    · simp only [Toff, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activePred, hoff]⟩, rfl⟩
    · have hon : on e = true := by cases h : on e <;> simp_all
      simp only [Ton, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activePred, hon]⟩, rfl⟩
    · have hon : on e = true := by cases h : on e <;> simp_all
      simp only [Ton, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activePred, hon]⟩, rfl⟩
  have hT_sub_A : ∀ idx, T_all idx ⊆ A := by
    intro idx
    dsimp only [T_all]
    by_cases hlt : idx.val < S.card
    · rw [dite_eq_left hlt]; exact hTV_sub _
    · rw [dite_eq_right hlt]; exact hedge_sub _
  have hT_card : ∀ idx, (T_all idx).card = 3 := by
    intro idx
    dsimp only [T_all]
    by_cases hlt : idx.val < S.card
    · rw [dite_eq_left hlt]; exact TV_card n m k h r hn hm a ha_ne _
    · rw [dite_eq_right hlt]
      dsimp only [edgeTriple]
      by_cases hoff : on ⟨idx.val - S.card, by omega⟩ = false
      · rw [ite_eq_left hoff]; exact Toff_card n m k h r hn hm a ha_ne _
      · rw [ite_eq_right hoff]
        by_cases hnf : (a (⟨idx.val - S.card, by omega⟩, false)).1 ∉ S
        · rw [ite_eq_left hnf]; exact Ton_card n m k h r hn hm a ha_ne _ false
        · rw [ite_eq_right hnf]; exact Ton_card n m k h r hn hm a ha_ne _ true
  have hT_sum : ∀ idx, (T_all idx).sum (fun w => w) = 0 := by
    intro idx
    dsimp only [T_all]
    by_cases hlt : idx.val < S.card
    · rw [dite_eq_left hlt]; exact TV_sum n m k h r hn hm a ha_ne _
    · rw [dite_eq_right hlt]
      dsimp only [edgeTriple]
      by_cases hoff : on ⟨idx.val - S.card, by omega⟩ = false
      · rw [ite_eq_left hoff]; exact Toff_sum n m k h r hn hm a ha_ne _
      · rw [ite_eq_right hoff]
        by_cases hnf : (a (⟨idx.val - S.card, by omega⟩, false)).1 ∉ S
        · rw [ite_eq_left hnf]; exact Ton_sum n m k h r hn hm a ha_ne _ false
        · rw [ite_eq_right hnf]; exact Ton_sum n m k h r hn hm a ha_ne _ true
  have hdisj_VE : ∀ (u : Fin n) (huS : u ∈ S) (e : Fin m) w,
      w ∈ TV n m k h r a u → w ∈ edgeTriple e → False := by
    intro u huS e w h1 h2
    simp only [TV, Finset.mem_insert, Finset.mem_singleton] at h1
    dsimp only [edgeTriple] at h2
    by_cases hoff : on e = false
    · rw [ite_eq_left hoff] at h2
      simp only [Toff, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> exact Sum.inl_ne_inr (hcode_inj h)
    · rw [ite_eq_right hoff] at h2
      by_cases hnf : (a (e, false)).1 ∉ S
      · rw [ite_eq_left hnf] at h2
        simp only [Ton, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
        all_goals (try exact Sum.inl_ne_inr (hcode_inj h))
        all_goals (have h' := hcode_inj h; injection h' with h''; have hu : u = (a (e, false)).1 := congrArg Prod.fst h''; exact hnf (hu ▸ huS))
      · rw [ite_eq_right hnf] at h2
        have hon : on e = true := by cases h : on e <;> simp_all
        have hnt : (a (e, true)).1 ∉ S := fun ht => hind e hon ⟨by push Not at hnf; exact hnf, ht⟩
        simp only [Ton, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
        all_goals (try exact Sum.inl_ne_inr (hcode_inj h))
        all_goals (have h' := hcode_inj h; injection h' with h''; have hu : u = (a (e, true)).1 := congrArg Prod.fst h''; exact hnt (hu ▸ huS))
  have hmemE : ∀ (e : Fin m) w, w ∈ edgeTriple e →
      (∃ b0 : Bool, w = mkCode n m k h r a (Sum.inl (a (e, b0)))) ∨
      (∃ z : Fin 4, w = mkCode n m k h r a (Sum.inr (Sum.inl (e, z)))) := by
    intro e w hm
    dsimp only [edgeTriple] at hm
    by_cases hoff : on e = false
    · rw [ite_eq_left hoff] at hm
      simp only [Toff, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> exact Or.inr ⟨_, rfl⟩
    · rw [ite_eq_right hoff] at hm
      by_cases hnf : (a (e, false)).1 ∉ S
      · rw [ite_eq_left hnf] at hm
        simp only [Ton, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inl ⟨false, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
      · rw [ite_eq_right hnf] at hm
        simp only [Ton, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inl ⟨true, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
  have hT_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (S.card + m))) T_all := by
    intro i1 _ i2 _ hne
    change Disjoint (T_all i1) (T_all i2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    dsimp [T_all] at hw1 hw2
    by_cases h1 : i1.val < S.card <;> by_cases h2 : i2.val < S.card
    · rw [dite_eq_left h1] at hw1; rw [dite_eq_left h2] at hw2
      simp only [TV, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      have hu_ne : (eS ⟨i1.val, h1⟩).1 ≠ (eS ⟨i2.val, h2⟩).1 := by
        intro h
        have heq : (⟨i1.val, h1⟩ : Fin S.card) = ⟨i2.val, h2⟩ := eS.injective (Subtype.ext h)
        have hval : i1.val = i2.val := congrArg (fun x : Fin S.card => x.val) heq
        exact hne (Fin.ext hval)
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h <;>
        (have h' := hcode_inj h; injection h' with h''; exact hu_ne (congrArg Prod.fst h''))
    · rw [dite_eq_left h1] at hw1; rw [dite_eq_right h2] at hw2
      exact hdisj_VE _ (eS ⟨i1.val, h1⟩).2 _ w hw1 hw2
    · rw [dite_eq_right h1] at hw1; rw [dite_eq_left h2] at hw2
      exact hdisj_VE _ (eS ⟨i2.val, h2⟩).2 _ w hw2 hw1
    · rw [dite_eq_right h1] at hw1; rw [dite_eq_right h2] at hw2
      set e1 : Fin m := ⟨i1.val - S.card, by omega⟩
      set e2 : Fin m := ⟨i2.val - S.card, by omega⟩
      have hene : e1 ≠ e2 := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [e1, e2] at this; omega))
      rcases hmemE e1 w hw1 with ⟨b1, rfl⟩ | ⟨z1, rfl⟩ <;> rcases hmemE e2 _ hw2 with ⟨b2, h⟩ | ⟨z2, h⟩
      · have h' := hcode_inj h; injection h' with h''
        have := ha_inj h''; injection this with he; exact hene he
      · exact Sum.inl_ne_inr (hcode_inj h)
      · exact Sum.inr_ne_inl (hcode_inj h)
      · have h' := hcode_inj h; injection h' with h''; injection h'' with h'''
        exact hene (congrArg Prod.fst h''')
  let U := (Finset.univ : Finset (Fin (S.card + m))).biUnion T_all
  have hU_sub : U ⊆ A := by
    intro w hw; rw [Finset.mem_biUnion] at hw; obtain ⟨idx, _, hidx⟩ := hw; exact hT_sub_A idx hidx
  have hU_card : U.card = 3 * (S.card + m) := by
    rw [Finset.card_biUnion hT_disj]
    simp [hT_card, mul_comm]
  let R := A \ U
  have hR_card : R.card = 3 * n + 3 * m + d - 3 * (S.card + m) := by
    have h1 := Finset.card_sdiff_add_card_eq_card hU_sub
    change R.card + U.card = A.card at h1
    omega
  have hR_le : R.card ≤ 2 * (b - (S.card + m)) := by omega
  obtain ⟨g, hg_cov, hg_card⟩ := chunk_pairs R (b - (S.card + m)) hR_le
  let bank : Fin b → Finset (Fin (1 + max (k + h + 2) (r + 1)) → Fin 3) := fun j =>
    if hj : j.val < S.card + m then T_all ⟨j.val, hj⟩
    else g ⟨j.val - (S.card + m), by omega⟩
  refine ⟨bank, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      by_cases hwU : w ∈ U
      · rw [Finset.mem_biUnion] at hwU
        obtain ⟨idx, _, hidx⟩ := hwU
        refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt htle⟩, ?_⟩
        dsimp [bank]; rw [dite_eq_left idx.isLt]; exact hidx
      · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hw, hwU⟩
        obtain ⟨k0, hk0⟩ := (hg_cov w).mp hwR
        refine ⟨⟨S.card + m + k0.val, by omega⟩, ?_⟩
        dsimp [bank]; rw [dite_eq_right (by omega)]
        have heq : (⟨S.card + m + k0.val - (S.card + m), by omega⟩ : Fin (b - (S.card + m))) = k0 :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact hk0
    · rintro ⟨j, hw⟩
      dsimp [bank] at hw
      split_ifs at hw with hj
      · exact hT_sub_A ⟨j.val, hj⟩ hw
      · exact (Finset.mem_sdiff.mp ((hg_cov w).mpr ⟨_, hw⟩)).1
  · intro j
    dsimp [bank]
    split_ifs with hj
    · exact bank_prop_of_card3_sum_zero (hT_card ⟨j.val, hj⟩) (hT_sum ⟨j.val, hj⟩)
    · exact bank_prop_of_card_le_two (hg_card _)

end PEqualNP.Outside.L_lib_2974

theorem PEqualNP.Outside.L_lib_2974 : (∀ n m k h r : Nat, n ≤ 2^k → m ≤ 2^h →
  ∀ a : Fin m × Bool → Fin n × Fin 3, Function.Injective a →
  (∀ e, (a (e,false)).1 ≠ (a (e,true)).1) →
  let C := 2^(r+1)
  let W := Fin (1 + max (k+h+2) (r+1)) → Fin 3
  let I := (Fin n × Fin 3) ⊕ ((Fin m × Fin 4) ⊕ Fin C)
  ∃ code : I → W, Function.Injective code ∧
    ∀ (on : Fin m → Bool) (d : Nat), d ≤ C →
    let A := (Finset.univ.filter (fun i : I => Sum.elim (fun _ => true)
      (Sum.elim (fun z : Fin m × Fin 4 =>
        decide (z.2 < 2) || (if on z.1 then decide (z.2 = 2) else decide (z.2 = 3)))
        (fun j : Fin C => decide (j.val < d))) i)).image code
    let lines := A.powerset.filter (fun s => s.card = 3 ∧ s.sum (fun w => w) = 0)
    A.card = 3*n + 3*m + d ∧
    (∀ w ∈ A, (lines.filter (fun s => w ∈ s)).card ≤ 2) ∧
    ∀ b : Nat,
      (∃ bank : Fin b → Finset W, (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
        ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
          (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)) ↔
      ∃ S : Finset (Fin n), 3*n + 2*m + d ≤ 2*b + S.card ∧
        ∀ e, on e = true → ¬ ((a (e,false)).1 ∈ S ∧ (a (e,true)).1 ∈ S)) := by
  intro n m k h r hn hm a ha_inj ha_ne C W I
  let code : I → W := PEqualNP.Outside.L_lib_2974.mkCode n m k h r a
  have hcode_inj : Function.Injective code :=
    PEqualNP.Outside.L_lib_2974.mkCode_injective n m k h r hn hm a ha_ne
  refine ⟨code, hcode_inj, ?_⟩
  intro on d hd A lines
  have hA_eq : A = (Finset.univ.filter (fun i : I => PEqualNP.Outside.L_lib_2974.activePred n m r on d i = true)).image code := rfl
  have hA_card : A.card = 3 * n + 3 * m + d := by
    rw [hA_eq, Finset.card_image_of_injective _ hcode_inj]
    exact PEqualNP.Outside.L_lib_2974.active_card n m r on d hd
  have hclassify : ∀ s ∈ lines,
      (∃ u : Fin n, s = PEqualNP.Outside.L_lib_2974.TV n m k h r a u) ∨
      (∃ e : Fin m, on e = false ∧ s = PEqualNP.Outside.L_lib_2974.Toff n m k h r a e) ∨
      (∃ e : Fin m, ∃ b : Bool, on e = true ∧ s = PEqualNP.Outside.L_lib_2974.Ton n m k h r a e b) := by
    intro s hs
    simp only [lines, Finset.mem_filter, Finset.mem_powerset] at hs
    exact PEqualNP.Outside.L_lib_2974.classify_line n m k h r hn hm a on d s hs.1 hs.2.1 hs.2.2
  refine ⟨hA_card, ?_, ?_⟩
  · intro w hw
    rw [hA_eq, Finset.mem_image] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rcases x with ⟨u, c⟩ | (⟨e, z⟩ | j)
    · by_cases hex : ∃ p : Fin m × Bool, a p = (u, c)
      · obtain ⟨⟨e0, b0⟩, hp0⟩ := hex
        have hsub : lines.filter (fun s => code (Sum.inl (u, c)) ∈ s) ⊆
            {PEqualNP.Outside.L_lib_2974.TV n m k h r a u,
             PEqualNP.Outside.L_lib_2974.Ton n m k h r a e0 b0} := by
          intro s hs
          rw [Finset.mem_filter] at hs
          rcases hclassify s hs.1 with ⟨u', rfl⟩ | ⟨e', _, rfl⟩ | ⟨e', b', _, rfl⟩
          · have hmem := hs.2
            simp only [PEqualNP.Outside.L_lib_2974.TV, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1 | h1
            all_goals (have h2 := hcode_inj h1; injection h2 with h3; have hu : u = u' := congrArg Prod.fst h3; subst hu; simp)
          · exfalso
            have hmem := hs.2
            simp only [PEqualNP.Outside.L_lib_2974.Toff, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1 | h1 <;> exact Sum.inl_ne_inr (hcode_inj h1)
          · have hmem := hs.2
            simp only [PEqualNP.Outside.L_lib_2974.Ton, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1 | h1
            · have h2 := hcode_inj h1
              injection h2 with h3
              have hpeq : (e', b') = (e0, b0) := ha_inj (h3.symm.trans hp0.symm)
              injection hpeq with he hb
              subst he; subst hb; simp
            · exact absurd (hcode_inj h1) Sum.inl_ne_inr
            · exact absurd (hcode_inj h1) Sum.inl_ne_inr
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      · push Not at hex
        have hsub : lines.filter (fun s => code (Sum.inl (u, c)) ∈ s) ⊆
            {PEqualNP.Outside.L_lib_2974.TV n m k h r a u} := by
          intro s hs
          rw [Finset.mem_filter] at hs
          rcases hclassify s hs.1 with ⟨u', rfl⟩ | ⟨e', _, rfl⟩ | ⟨e', b', _, rfl⟩
          · have hmem := hs.2
            simp only [PEqualNP.Outside.L_lib_2974.TV, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1 | h1
            all_goals (have h2 := hcode_inj h1; injection h2 with h3; have hu : u = u' := congrArg Prod.fst h3; subst hu; simp)
          · exfalso
            have hmem := hs.2
            simp only [PEqualNP.Outside.L_lib_2974.Toff, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1 | h1 <;> exact Sum.inl_ne_inr (hcode_inj h1)
          · exfalso
            have hmem := hs.2
            simp only [PEqualNP.Outside.L_lib_2974.Ton, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h1 | h1 | h1
            · have h2 := hcode_inj h1; injection h2 with h3; exact hex (e', b') h3.symm
            · exact Sum.inl_ne_inr (hcode_inj h1)
            · exact Sum.inl_ne_inr (hcode_inj h1)
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · have hsub : lines.filter (fun s => code (Sum.inr (Sum.inl (e, z))) ∈ s) ⊆
          if on e = true then
            {PEqualNP.Outside.L_lib_2974.Ton n m k h r a e false,
             PEqualNP.Outside.L_lib_2974.Ton n m k h r a e true}
          else
            {PEqualNP.Outside.L_lib_2974.Toff n m k h r a e} := by
        intro s hs
        rw [Finset.mem_filter] at hs
        rcases hclassify s hs.1 with ⟨u', rfl⟩ | ⟨e', hoff', rfl⟩ | ⟨e', b', hon', rfl⟩
        · exfalso
          have hmem := hs.2
          simp only [PEqualNP.Outside.L_lib_2974.TV, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1 | h1 <;> exact Sum.inr_ne_inl (hcode_inj h1)
        · have hmem := hs.2
          simp only [PEqualNP.Outside.L_lib_2974.Toff, Finset.mem_insert, Finset.mem_singleton] at hmem
          have he : e = e' := by
            rcases hmem with h1 | h1 | h1
            all_goals (have h2 := hcode_inj h1; injection h2 with h3; injection h3 with h4; exact congrArg Prod.fst h4)
          subst he
          simp [hoff']
        · have hmem := hs.2
          simp only [PEqualNP.Outside.L_lib_2974.Ton, Finset.mem_insert, Finset.mem_singleton] at hmem
          have he : e = e' := by
            rcases hmem with h1 | h1 | h1
            · exact absurd (hcode_inj h1) Sum.inr_ne_inl
            · have h2 := hcode_inj h1; injection h2 with h3; injection h3 with h4; exact congrArg Prod.fst h4
            · have h2 := hcode_inj h1; injection h2 with h3; injection h3 with h4; exact congrArg Prod.fst h4
          subst he
          cases b' <;> simp [hon']
      have hcard_rhs : (if on e = true then
          ({PEqualNP.Outside.L_lib_2974.Ton n m k h r a e false,
            PEqualNP.Outside.L_lib_2974.Ton n m k h r a e true} : Finset _)
        else {PEqualNP.Outside.L_lib_2974.Toff n m k h r a e}).card ≤ 2 := by
        split_ifs
        · exact Finset.card_le_two
        · simp
      exact le_trans (Finset.card_le_card hsub) hcard_rhs
    · have hemp : lines.filter (fun s => code (Sum.inr (Sum.inr j)) ∈ s) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        rw [Finset.mem_filter] at hs
        rcases hclassify s hs.1 with ⟨u', rfl⟩ | ⟨e', _, rfl⟩ | ⟨e', b', _, rfl⟩
        · have hmem := hs.2
          simp only [PEqualNP.Outside.L_lib_2974.TV, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1 | h1 <;> exact Sum.inr_ne_inl (hcode_inj h1)
        · have hmem := hs.2
          simp only [PEqualNP.Outside.L_lib_2974.Toff, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1 | h1 <;> (have h2 := hcode_inj h1; injection h2 with h3; exact Sum.inr_ne_inl h3)
        · have hmem := hs.2
          simp only [PEqualNP.Outside.L_lib_2974.Ton, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h1 | h1 | h1
          · exact Sum.inr_ne_inl (hcode_inj h1)
          · have h2 := hcode_inj h1; injection h2 with h3; exact Sum.inr_ne_inl h3
          · have h2 := hcode_inj h1; injection h2 with h3; exact Sum.inr_ne_inl h3
      rw [hemp]; simp
  · intro b
    constructor
    · rintro ⟨bank, hcov, hprop⟩
      let P : Fin b → Finset W := fun j =>
        (bank j) \ ((Finset.univ.filter (fun j' : Fin b => j' < j)).biUnion bank)
      have hP_sub_bank : ∀ j, P j ⊆ bank j := fun j => Finset.sdiff_subset
      have hbank_sub_A : ∀ j, bank j ⊆ A := fun j w hw => (hcov w).mpr ⟨j, hw⟩
      have hP_sub_A : ∀ j, P j ⊆ A := fun j => Finset.Subset.trans (hP_sub_bank j) (hbank_sub_A j)
      have hP_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin b)) P := by
        intro j1 _ j2 _ hne
        change Disjoint (P j1) (P j2)
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Finset.mem_sdiff] at hw2
          apply hw2.2
          rw [Finset.mem_biUnion]
          exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hP_sub_bank j1 hw1⟩
        · rw [Finset.mem_sdiff] at hw1
          apply hw1.2
          rw [Finset.mem_biUnion]
          exact ⟨j2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hP_sub_bank j2 hw2⟩
      have hP_union : (Finset.univ : Finset (Fin b)).biUnion P = A := by
        ext w
        constructor
        · intro hw
          rw [Finset.mem_biUnion] at hw
          obtain ⟨j, _, hj⟩ := hw
          exact hP_sub_A j hj
        · intro hw
          have hex : (Finset.univ.filter (fun j : Fin b => w ∈ bank j)).Nonempty := by
            obtain ⟨j, hj⟩ := (hcov w).mp hw
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          let j0 := (Finset.univ.filter (fun j : Fin b => w ∈ bank j)).min' hex
          have hj0_mem : j0 ∈ Finset.univ.filter (fun j : Fin b => w ∈ bank j) := Finset.min'_mem _ hex
          rw [Finset.mem_biUnion]
          refine ⟨j0, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hj0_mem).2, ?_⟩⟩
          rw [Finset.mem_biUnion]
          rintro ⟨j', hj', hw'⟩
          have hlt : j' < j0 := (Finset.mem_filter.mp hj').2
          have hle : j0 ≤ j' := Finset.min'_le _ j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩)
          exact not_lt_of_ge hle hlt
      have hsum_P : (Finset.univ : Finset (Fin b)).sum (fun j => (P j).card) = 3 * n + 3 * m + d := by
        rw [← Finset.card_biUnion hP_disj, hP_union, hA_card]
      let J3 := Finset.univ.filter (fun j : Fin b => (P j).card = 3)
      have hJ3_line : ∀ j ∈ J3, P j ∈ lines := by
        intro j hj
        have hc3 : (P j).card = 3 := (Finset.mem_filter.mp hj).2
        have hle3 : (bank j).card ≤ 3 := PEqualNP.Outside.L_lib_2974.bank_prop_card_le_three (hprop j)
        have heq : P j = bank j := Finset.eq_of_subset_of_card_le (hP_sub_bank j) (by omega)
        have hsum0 : (P j).sum (fun w => w) = 0 := by
          rw [heq]
          exact PEqualNP.Outside.L_lib_2974.bank_prop_card3_sum_zero (hprop j) (by rw [← heq]; exact hc3)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hP_sub_A j), hc3, hsum0⟩
      have hbudget : 3 * n + 3 * m + d ≤ 2 * b + J3.card := by
        have hle : ∀ j : Fin b, (P j).card ≤ 2 + if j ∈ J3 then 1 else 0 := by
          intro j
          have hle3 : (P j).card ≤ 3 := le_trans (Finset.card_le_card (hP_sub_bank j))
            (PEqualNP.Outside.L_lib_2974.bank_prop_card_le_three (hprop j))
          by_cases hj : j ∈ J3
          · rw [ite_eq_left hj]; omega
          · rw [ite_eq_right hj]
            have hne3 : (P j).card ≠ 3 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            omega
        have hsum_le := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hle j)
        rw [hsum_P, Finset.sum_add_distrib] at hsum_le
        have hs1 : (Finset.univ : Finset (Fin b)).sum (fun _ => (2 : Nat)) = 2 * b := by
          simp [mul_comm]
        have hs2 : (Finset.univ : Finset (Fin b)).sum (fun j => if j ∈ J3 then 1 else 0) = J3.card := by
          simp
        omega
      let S0 : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => ∃ j ∈ J3, P j = PEqualNP.Outside.L_lib_2974.TV n m k h r a u)
      let E_int : Finset (Fin m) := Finset.univ.filter (fun e : Fin m =>
        on e = true ∧ (a (e, false)).1 ∈ S0 ∧ (a (e, true)).1 ∈ S0)
      let JV := J3.filter (fun j => ∃ u : Fin n, P j = PEqualNP.Outside.L_lib_2974.TV n m k h r a u)
      let JE := J3.filter (fun j => ¬ ∃ u : Fin n, P j = PEqualNP.Outside.L_lib_2974.TV n m k h r a u)
      have hJ3_split : J3.card = JV.card + JE.card :=
        (Finset.card_filter_add_card_filter_not (s := J3)
          (p := fun j => ∃ u : Fin n, P j = PEqualNP.Outside.L_lib_2974.TV n m k h r a u)).symm
      have hJV_le : JV.card ≤ S0.card := by
        by_cases hn0 : 0 < n
        · have hTV_inj : ∀ j1 ∈ JV, ∀ j2 ∈ JV, ∀ u1 u2,
              P j1 = PEqualNP.Outside.L_lib_2974.TV n m k h r a u1 →
              P j2 = PEqualNP.Outside.L_lib_2974.TV n m k h r a u2 →
              u1 = u2 → j1 = j2 := by
            intro j1 hj1 j2 hj2 u1 u2 h1 h2 hu
            subst hu
            by_contra hne
            have hdj := hP_disj (Finset.mem_univ j1) (Finset.mem_univ j2) hne
            have hmem : code (Sum.inl (u1, 0)) ∈ P j1 := by rw [h1]; simp [PEqualNP.Outside.L_lib_2974.TV, code]
            have hmem2 : code (Sum.inl (u1, 0)) ∈ P j2 := by rw [h2]; simp [PEqualNP.Outside.L_lib_2974.TV, code]
            exact Finset.disjoint_left.mp hdj hmem hmem2
          classical
          have hf_ex : ∀ j ∈ JV, ∃ u ∈ S0, P j = PEqualNP.Outside.L_lib_2974.TV n m k h r a u := by
            intro j hj
            obtain ⟨hj3, u, hu⟩ := Finset.mem_filter.mp hj
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj3, hu⟩, hu⟩
          let f : Fin b → Fin n := fun j => if h : j ∈ JV then (hf_ex j h).choose else ⟨0, hn0⟩
          apply Finset.card_le_card_of_injOn f
          · intro j hj
            have hj' : j ∈ JV := Finset.mem_coe.mp hj
            dsimp [f]; rw [dite_eq_left hj']
            exact Finset.mem_coe.mpr (hf_ex j hj').choose_spec.1
          · intro j1 hj1 j2 hj2 heq
            have hj1' : j1 ∈ JV := Finset.mem_coe.mp hj1
            have hj2' : j2 ∈ JV := Finset.mem_coe.mp hj2
            dsimp [f] at heq; rw [dite_eq_left hj1', dite_eq_left hj2'] at heq
            exact hTV_inj j1 hj1' j2 hj2' _ _ (hf_ex j1 hj1').choose_spec.2 (hf_ex j2 hj2').choose_spec.2 heq
        · have hJV_emp : JV = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j' hj'
            obtain ⟨_, u', _⟩ := Finset.mem_filter.mp hj'
            exact absurd u'.isLt (by omega)
          rw [hJV_emp]; simp
      have hJE_le : JE.card ≤ (Finset.univ \ E_int).card := by
        have hf_ex : ∀ j ∈ JE, ∃ e ∈ Finset.univ \ E_int,
            (on e = false ∧ P j = PEqualNP.Outside.L_lib_2974.Toff n m k h r a e) ∨
            (∃ b0 : Bool, on e = true ∧ P j = PEqualNP.Outside.L_lib_2974.Ton n m k h r a e b0) := by
          intro j hj
          obtain ⟨hj3, hnotV⟩ := Finset.mem_filter.mp hj
          rcases hclassify (P j) (hJ3_line j hj3) with ⟨u, hu⟩ | ⟨e, hoff, heq⟩ | ⟨e, b0, hon, heq⟩
          · exact absurd ⟨u, hu⟩ hnotV
          · refine ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inl ⟨hoff, heq⟩⟩
            simp [E_int, hoff]
          · refine ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, Or.inr ⟨b0, hon, heq⟩⟩
            intro he_int
            have ⟨_, hS0_f, hS0_t⟩ := (Finset.mem_filter.mp he_int).2
            have hS0_b : (a (e, b0)).1 ∈ S0 := by cases b0 <;> assumption
            obtain ⟨j', hj'3, hj'eq⟩ := (Finset.mem_filter.mp hS0_b).2
            have hne : j ≠ j' := by
              intro h; subst h; exact hnotV ⟨(a (e, b0)).1, hj'eq⟩
            have hdj := hP_disj (Finset.mem_univ j) (Finset.mem_univ j') hne
            have hm1 : code (Sum.inl (a (e, b0))) ∈ P j := by
              rw [heq]; simp [PEqualNP.Outside.L_lib_2974.Ton, code]
            have hm2 : code (Sum.inl (a (e, b0))) ∈ P j' := by
              rw [hj'eq]
              rcases hpair : a (e, b0) with ⟨u0, c0⟩
              fin_cases c0 <;> simp [PEqualNP.Outside.L_lib_2974.TV, code]
            exact Finset.disjoint_left.mp hdj hm1 hm2
        by_cases hm0 : 0 < m
        · classical
          let g : Fin b → Fin m := fun j => if h : j ∈ JE then (hf_ex j h).choose else ⟨0, hm0⟩
          apply Finset.card_le_card_of_injOn g
          · intro j hj
            have hj' : j ∈ JE := Finset.mem_coe.mp hj
            dsimp [g]; rw [dite_eq_left hj']
            exact Finset.mem_coe.mpr (hf_ex j hj').choose_spec.1
          · intro j1 hj1 j2 hj2 heq
            have hj1' : j1 ∈ JE := Finset.mem_coe.mp hj1
            have hj2' : j2 ∈ JE := Finset.mem_coe.mp hj2
            dsimp [g] at heq; rw [dite_eq_left hj1', dite_eq_left hj2'] at heq
            have hs1 := (hf_ex j1 hj1').choose_spec.2
            have hs2 := (hf_ex j2 hj2').choose_spec.2
            rw [← heq] at hs2
            set e1 := (hf_ex j1 hj1').choose
            by_contra hne
            have hdj := hP_disj (Finset.mem_univ j1) (Finset.mem_univ j2) hne
            rcases hs1 with ⟨hoff1, hp1⟩ | ⟨b1, hon1, hp1⟩ <;> rcases hs2 with ⟨hoff2, hp2⟩ | ⟨b2, hon2, hp2⟩
            · have hm1 : code (Sum.inr (Sum.inl (e1, 0))) ∈ P j1 := by rw [hp1]; simp [PEqualNP.Outside.L_lib_2974.Toff, code]
              have hm2 : code (Sum.inr (Sum.inl (e1, 0))) ∈ P j2 := by rw [hp2]; simp [PEqualNP.Outside.L_lib_2974.Toff, code]
              exact Finset.disjoint_left.mp hdj hm1 hm2
            · rw [hoff1] at hon2; exact absurd hon2 (by decide)
            · rw [hoff2] at hon1; exact absurd hon1 (by decide)
            · have hm1 : code (Sum.inr (Sum.inl (e1, 2))) ∈ P j1 := by rw [hp1]; simp [PEqualNP.Outside.L_lib_2974.Ton, code]
              have hm2 : code (Sum.inr (Sum.inl (e1, 2))) ∈ P j2 := by rw [hp2]; simp [PEqualNP.Outside.L_lib_2974.Ton, code]
              exact Finset.disjoint_left.mp hdj hm1 hm2
        · have hJE_emp : JE = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j' hj'
            obtain ⟨e', _, _⟩ := hf_ex j' hj'
            exact absurd e'.isLt (by omega)
          rw [hJE_emp]; simp
      have hcompl_card : (Finset.univ \ E_int).card + E_int.card = m := by
        have hsub : E_int ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.card_sdiff_add_card_eq_card hsub
        simpa [Fintype.card_fin] using this
      let S : Finset (Fin n) := S0 \ E_int.image (fun e => (a (e, false)).1)
      have hS0_le : S0.card ≤ S.card + E_int.card := by
        have hsub : S0 ⊆ S ∪ E_int.image (fun e => (a (e, false)).1) := by
          intro u hu
          by_cases hmem : u ∈ E_int.image (fun e => (a (e, false)).1)
          · exact Finset.mem_union_right _ hmem
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hmem⟩)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le S (E_int.image (fun e => (a (e, false)).1))
        have h3 := Finset.card_image_le (s := E_int) (f := fun e => (a (e, false)).1)
        omega
      refine ⟨S, by omega, ?_⟩
      intro e hon ⟨h1, h2⟩
      have h1' : (a (e, false)).1 ∈ S0 := (Finset.mem_sdiff.mp h1).1
      have h2' : (a (e, true)).1 ∈ S0 := (Finset.mem_sdiff.mp h2).1
      have he_int : e ∈ E_int := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon, h1', h2'⟩
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_image.mpr ⟨e, he_int, rfl⟩)
    · rintro ⟨S, hbudg, hind⟩
      exact PEqualNP.Outside.L_lib_2974.build_banks n m k h r hn hm a ha_inj ha_ne on d hd b S hbudg hind
