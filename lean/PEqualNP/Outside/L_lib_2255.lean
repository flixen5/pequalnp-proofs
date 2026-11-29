import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2255_proof

/-! ### Step 1: `Fin 3` Coloring Steps, `ink`, and 1×1 Square Zero Circulation -/

private def ink (t : Int) : Fin 3 := Fin.ofNat 3 (t % 3).toNat

private lemma ink_val (t : Int) : ((ink t).val : Int) = t % 3 := by
  dsimp only [ink, Fin.ofNat]
  have h1 := Int.emod_nonneg t (by omega : (3 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos t (by omega : (0 : Int) < 3)
  have h3 : (t % 3).toNat < 3 := by omega
  simp only [Nat.mod_eq_of_lt h3]
  omega

private lemma ink_ne_of_emod_ne {t1 t2 : Int} (h : t1 % 3 ≠ t2 % 3) : ink t1 ≠ ink t2 := by
  intro heq
  apply h
  have := congrArg (fun c : Fin 3 => (c.val : Int)) heq
  rwa [ink_val, ink_val] at this

private def cstep (u v : Fin 3) : Int :=
  if (u.val + 1) % 3 = v.val then 1 else -1

private lemma cstep_spec {u v : Fin 3} (h : u ≠ v) :
    (cstep u v = 1 ∨ cstep u v = -1) ∧
    ((u.val : Int) + cstep u v) % 3 = (v.val : Int) ∧
    cstep v u = -cstep u v := by
  have hu := u.isLt
  have hv := v.isLt
  have hne : u.val ≠ v.val := fun heq => h (Fin.ext heq)
  dsimp only [cstep]
  split_ifs <;> omega

private lemma cstep_square {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    cstep a b + cstep b c + cstep c d + cstep d a = 0 := by
  have h1 := cstep_spec hab
  have h2 := cstep_spec hbc
  have h3 := cstep_spec hcd
  have h4 := cstep_spec hda
  omega

private lemma cstep_of_ink_step {t1 t2 : Int} (h : t2 - t1 = 1 ∨ t2 - t1 = -1) :
    cstep (ink t1) (ink t2) = t2 - t1 := by
  have hne : ink t1 ≠ ink t2 := ink_ne_of_emod_ne (by omega)
  have hcs := cstep_spec hne
  have hv1 := ink_val t1
  have hv2 := ink_val t2
  omega

/-! ### Step 2: Rectangle Height Lift Identity (Works for Both Solid and Left Half!) -/

private def mkJ (D x : Nat) : Fin (D + 1) := ⟨min x D, by omega⟩

private lemma mkJ_val {D x : Nat} (hx : x ≤ D) : (mkJ D x).val = x :=
  Nat.min_eq_left hx

private def colH {D : Nat} (f : Fin (D + 1) × Fin (D + 1) → Fin 3) (x : Nat) : Nat → Int
  | 0 => 0
  | y + 1 => colH f x y + cstep (f (mkJ D x, mkJ D y)) (f (mkJ D x, mkJ D (y + 1)))

private def rowH {D : Nat} (f : Fin (D + 1) × Fin (D + 1) → Fin 3) (y : Nat) : Nat → Int
  | 0 => 0
  | x + 1 => rowH f y x + cstep (f (mkJ D x, mkJ D y)) (f (mkJ D (x + 1), mkJ D y))

private lemma rect_circ {D X : Nat} (f : Fin (D + 1) × Fin (D + 1) → Fin 3)
    (hhor : ∀ x < X, ∀ y ≤ D, f (mkJ D x, mkJ D y) ≠ f (mkJ D (x + 1), mkJ D y))
    (hver : ∀ x ≤ X, ∀ y < D, f (mkJ D x, mkJ D y) ≠ f (mkJ D x, mkJ D (y + 1))) :
    ∀ x ≤ X, ∀ y ≤ D, colH f 0 y + rowH f y x = rowH f 0 x + colH f x y := by
  intro x
  induction x with
  | zero =>
    intro _ y _
    simp only [rowH]; omega
  | succ x ihx =>
    intro hx y
    induction y with
    | zero =>
      intro _
      simp only [colH]; omega
    | succ y ihy =>
      intro hy
      have h1 := ihx (by omega) y (by omega)
      have h2 := ihx (by omega) (y + 1) hy
      have h3 := ihy (by omega)
      have hab := hhor x (by omega) y (by omega)
      have hbc := hver (x + 1) hx y (by omega)
      have hcd := (hhor x (by omega) (y + 1) hy).symm
      have hda := (hver x (by omega) y (by omega)).symm
      have hsq := cstep_square hab hbc hcd hda
      have hcs_cd := (cstep_spec hcd).2.2
      have hcs_da := (cstep_spec hda).2.2
      simp only [colH, rowH] at h1 h2 h3 ⊢
      omega

private lemma colH_le {D : Nat} (f : Fin (D + 1) × Fin (D + 1) → Fin 3) (x : Nat) :
    ∀ y : Nat, colH f x y ≤ (y : Int) := by
  intro y
  induction y with
  | zero => simp [colH]
  | succ y ih =>
    simp only [colH, cstep]
    split_ifs <;> omega

private lemma colH_left_pin {D : Nat} (f : Fin (D + 1) × Fin (D + 1) → Fin 3)
    (hver : ∀ y < D, f (mkJ D 0, mkJ D y) ≠ f (mkJ D 0, mkJ D (y + 1)))
    (hpin : ∀ y ≤ D, y % 2 = 0 → f (mkJ D 0, mkJ D y) = ink (y : Int)) :
    ∀ m : Nat, 2 * m ≤ D → colH f 0 (2 * m) = (2 * m : Int) := by
  intro m
  induction m with
  | zero => intro _; simp [colH]
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1]
    simp only [colH]
    have hne1 := hver (2 * m) (by omega)
    have hne2 := hver (2 * m + 1) (by omega)
    have hs1 := cstep_spec hne1
    have hs2 := cstep_spec hne2
    have hp0 := hpin (2 * m) (by omega) (by omega)
    have hp2 := hpin (2 * m + 2) (by omega) (by omega)
    have hmod0 : ((f (mkJ D 0, mkJ D (2 * m))).val : Int) = (2 * m : Int) % 3 := by
      rw [hp0, ink_val]; omega
    have hmod2 : ((f (mkJ D 0, mkJ D (2 * m + 1 + 1))).val : Int) = ((2 * m + 2 : Nat) : Int) % 3 := by
      have heq : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [heq, hp2, ink_val]
    omega

private lemma rowH_eq_diff {D X : Nat} (f : Fin (D + 1) × Fin (D + 1) → Fin 3) (y : Nat)
    (hval : Nat → Int)
    (hstep : ∀ x < X, hval (x + 1) - hval x = 1 ∨ hval (x + 1) - hval x = -1)
    (hcol : ∀ x ≤ X, f (mkJ D x, mkJ D y) = ink (hval x)) :
    ∀ x ≤ X, rowH f y x = hval x - hval 0 := by
  intro x
  induction x with
  | zero => intro _; simp [rowH]
  | succ x ih =>
    intro hx
    have hprev := ih (by omega)
    simp only [rowH]
    rw [hcol x (by omega), hcol (x + 1) hx, cstep_of_ink_step (hstep x (by omega))]
    omega

private lemma rect_height_bound {D X : Nat} (hDeven : D % 2 = 0)
    (f : Fin (D + 1) × Fin (D + 1) → Fin 3)
    (hhor : ∀ x < X, ∀ y ≤ D, f (mkJ D x, mkJ D y) ≠ f (mkJ D (x + 1), mkJ D y))
    (hver : ∀ x ≤ X, ∀ y < D, f (mkJ D x, mkJ D y) ≠ f (mkJ D x, mkJ D (y + 1)))
    (hpin : ∀ y ≤ D, y % 2 = 0 → f (mkJ D 0, mkJ D y) = ink (y : Int))
    (hbot htop : Nat → Int)
    (hb0 : hbot 0 = 0) (ht0 : htop 0 = (D : Int))
    (hbstep : ∀ x < X, hbot (x + 1) - hbot x = 1 ∨ hbot (x + 1) - hbot x = -1)
    (htstep : ∀ x < X, htop (x + 1) - htop x = 1 ∨ htop (x + 1) - htop x = -1)
    (hbcol : ∀ x ≤ X, f (mkJ D x, mkJ D 0) = ink (hbot x))
    (htcol : ∀ x ≤ X, f (mkJ D x, mkJ D D) = ink (htop x)) :
    htop X - hbot X ≤ (D : Int) := by
  have hcirc := rect_circ f hhor hver X (le_refl X) D (le_refl D)
  have hcol0 : colH f 0 D = (D : Int) := by
    have hD2 : D = 2 * (D / 2) := by omega
    have h1 := colH_left_pin f (hver 0 (Nat.zero_le X)) hpin (D / 2) (by omega)
    rw [← hD2] at h1
    omega
  have hrow0 := rowH_eq_diff f 0 hbot hbstep hbcol X (le_refl X)
  have hrowD := rowH_eq_diff f D htop htstep htcol X (le_refl X)
  have hcolX := colH_le f X D
  omega

/-! ### Step 3: Bump Encoding of Subsets `A, B : Fin k → Bool` and Explicit Punctured Coloring -/

private def botOff (k : Nat) (A : Fin k → Bool) (x : Nat) : Int :=
  if x ≤ 2 * k then
    if x % 2 = 0 then 0
    else if h : x / 2 < k then if A ⟨x / 2, h⟩ then 1 else -1 else -1
  else if x = 2 * k + 1 then -1
  else if x % 2 = 0 then -2 else -3

private def topOff (k : Nat) (B : Fin k → Bool) (x : Nat) : Int :=
  if x ≤ 2 * k then
    if x % 2 = 0 then 0
    else if h : x / 2 < k then if B ⟨x / 2, h⟩ then 1 else -1 else -1
  else if x = 2 * k + 1 then 1
  else if x % 2 = 0 then 2 else 3

private def botH (k : Nat) (A : Fin k → Bool) (x : Nat) : Int := botOff k A x

private def topH (k : Nat) (B : Fin k → Bool) (x : Nat) : Int := (4 * k + 2 : Int) + topOff k B x

private lemma botH_step (k : Nat) (A : Fin k → Bool) (x : Nat) :
    botH k A (x + 1) - botH k A x = 1 ∨ botH k A (x + 1) - botH k A x = -1 := by
  dsimp only [botH, botOff]
  split_ifs <;> omega

private lemma topH_step (k : Nat) (B : Fin k → Bool) (x : Nat) :
    topH k B (x + 1) - topH k B x = 1 ∨ topH k B (x + 1) - topH k B x = -1 := by
  dsimp only [topH, topOff]
  split_ifs <;> omega

private def gOff (k : Nat) (A B : Fin k → Bool) (x y : Nat) : Int :=
  if x ≤ 2 * k then
    if x % 2 = 0 then 0
    else if h : x / 2 < k then
      if B ⟨x / 2, h⟩ then 1
      else if A ⟨x / 2, h⟩ then if y = 4 * k + 2 then -1 else 1
      else -1
    else -1
  else if x = 2 * k + 1 then
    if y < 2 * k + 1 then -1 else 1
  else
    if y ≤ 2 * k + 1 then (if x % 2 = 0 then -2 else -3)
    else (if x % 2 = 0 then 2 else 3)

private lemma gOff_y0 {k : Nat} (hk : 1 ≤ k) {A B : Fin k → Bool}
    (hBA : ∀ j : Fin k, B j = true → A j = true) (x : Nat) :
    gOff k A B x 0 = botOff k A x := by
  dsimp only [gOff, botOff]
  by_cases h1 : x ≤ 2 * k
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : x % 2 = 0
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : x / 2 < k
      · rw [dif_pos h3, dif_pos h3]
        cases hB : B ⟨x / 2, h3⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hA : A ⟨x / 2, h3⟩
          · simp
          · simp only [↓reduceIte, if_neg (by omega : ¬ (0 : Nat) = 4 * k + 2)]
        · have hA : A ⟨x / 2, h3⟩ = true := hBA _ hB
          simp [hA]
      · rw [dif_neg h3, dif_neg h3]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x = 2 * k + 1
    · rw [if_pos h2, if_pos h2, if_pos (by omega : 0 < 2 * k + 1)]
    · rw [if_neg h2, if_neg h2, if_pos (by omega : 0 ≤ 2 * k + 1)]

private lemma gOff_yD {k : Nat} (hk : 1 ≤ k) (A B : Fin k → Bool) (x : Nat) :
    gOff k A B x (4 * k + 2) = topOff k B x := by
  dsimp only [gOff, topOff]
  split_ifs <;> first | rfl | omega

private lemma gOff_x0 (k : Nat) (A B : Fin k → Bool) (y : Nat) :
    gOff k A B 0 y = 0 := by
  simp [gOff]

private lemma gOff_hor_ne {k : Nat} (A B : Fin k → Bool) (x y : Nat)
    (hn1 : ¬ (x = 2 * k + 1 ∧ y = 2 * k + 1))
    (hn2 : ¬ (x + 1 = 2 * k + 1 ∧ y = 2 * k + 1)) :
    ((y : Int) + gOff k A B x y) % 3 ≠ ((y : Int) + gOff k A B (x + 1) y) % 3 := by
  dsimp only [gOff]
  split_ifs <;> omega

private lemma gOff_ver_ne {k : Nat} (A B : Fin k → Bool) (x y : Nat) (hy : y < 4 * k + 2)
    (hn1 : ¬ (x = 2 * k + 1 ∧ y = 2 * k + 1))
    (hn2 : ¬ (x = 2 * k + 1 ∧ y + 1 = 2 * k + 1)) :
    ((y : Int) + gOff k A B x y) % 3 ≠ (((y + 1 : Nat) : Int) + gOff k A B x (y + 1)) % 3 := by
  dsimp only [gOff]
  split_ifs <;> omega

/-! ### Step 4: Elementary Field Rank Bound (No Heavy `LinearAlgebra` Imports!) -/

private lemma exists_nonzero_kernel {F : Type} [Field F] {α : Type*} [DecidableEq α] :
    ∀ (t : Nat) (U : Finset α), t < U.card →
    ∀ (v : Fin t → α → F),
      ∃ c : α → F, (∃ x ∈ U, c x ≠ 0) ∧ ∀ j : Fin t, ∑ x ∈ U, c x * v j x = 0 := by
  intro t
  induction t with
  | zero =>
    intro U hU _
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hU
    refine ⟨fun x => if x = x0 then 1 else 0, ⟨x0, hx0, by simp⟩, fun j => Fin.elim0 j⟩
  | succ t ih =>
    intro U hU v
    by_cases hall : ∀ x ∈ U, v (Fin.last t) x = 0
    · obtain ⟨c, hcne, hcz⟩ := ih U (by omega) (fun j => v j.castSucc)
      refine ⟨c, hcne, fun j => ?_⟩
      refine Fin.lastCases ?_ (fun j' => hcz j') j
      apply Finset.sum_eq_zero
      intro x hx
      rw [hall x hx, mul_zero]
    · push Not at hall
      obtain ⟨x0, hx0, hv0⟩ := hall
      let U' := U.erase x0
      have hU'_card : t < U'.card := by
        have h1 : U'.card = U.card - 1 := Finset.card_erase_of_mem hx0
        omega
      let v' : Fin t → α → F := fun j x =>
        v j.castSucc x - (v (Fin.last t) x * (v (Fin.last t) x0)⁻¹) * v j.castSucc x0
      obtain ⟨c', ⟨x1, hx1, hc1⟩, hcz'⟩ := ih U' hU'_card v'
      have hx1_ne : x1 ≠ x0 := (Finset.mem_erase.mp hx1).1
      have hx1_mem : x1 ∈ U := (Finset.mem_erase.mp hx1).2
      let s0 : F := -(∑ x ∈ U', c' x * v (Fin.last t) x) * (v (Fin.last t) x0)⁻¹
      let c : α → F := fun x => if x = x0 then s0 else c' x
      refine ⟨c, ⟨x1, hx1_mem, by dsimp only [c]; rw [if_neg hx1_ne]; exact hc1⟩, fun j => ?_⟩
      have hsplit : ∀ f : α → F, ∑ x ∈ U, c x * f x = s0 * f x0 + ∑ x ∈ U', c' x * f x := by
        intro f
        rw [← Finset.add_sum_erase U (fun x => c x * f x) hx0]
        have hhead : c x0 * f x0 = s0 * f x0 := by simp [c]
        have htail : ∑ x ∈ U', c x * f x = ∑ x ∈ U', c' x * f x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ x0 := (Finset.mem_erase.mp hx).1
          simp [c, hne]
        rw [hhead, htail]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [hsplit]
        dsimp only [s0]
        rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, neg_add_cancel]
      · rw [hsplit]
        have h0 := hcz' j'
        dsimp only [v'] at h0
        have hexp : ∑ x ∈ U', c' x * (v j'.castSucc x - (v (Fin.last t) x * (v (Fin.last t) x0)⁻¹) * v j'.castSucc x0) =
            (∑ x ∈ U', c' x * v j'.castSucc x) -
            (∑ x ∈ U', c' x * v (Fin.last t) x) * (v (Fin.last t) x0)⁻¹ * v j'.castSucc x0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
        rw [hexp] at h0
        dsimp only [s0]
        rw [neg_mul, neg_mul]
        have h1 : (∑ x ∈ U', c' x * v j'.castSucc x) =
            (∑ x ∈ U', c' x * v (Fin.last t) x) * (v (Fin.last t) x0)⁻¹ * v j'.castSucc x0 :=
          sub_eq_zero.mp h0
        rw [h1, neg_add_cancel]

private lemma subset_matrix_indep {F : Type} [Field F] (k : Nat) (c : (Fin k → Bool) → F)
    (hzero : ∀ B : Fin k → Bool,
      ∑ A : Fin k → Bool, c A * (if (∀ j : Fin k, B j = true → A j = true) then (1 : F) else 0) = 0) :
    ∀ A : Fin k → Bool, c A = 0 := by
  classical
  let wt : (Fin k → Bool) → Nat := fun A => (Finset.univ.filter (fun j : Fin k => A j = true)).card
  by_contra hne
  push Not at hne
  let supp := Finset.univ.filter (fun A : Fin k → Bool => c A ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨A, hA⟩ := hne
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image supp wt hsupp_ne
  have hcB_ne : c B ≠ 0 := (Finset.mem_filter.mp hB_mem).2
  have hsum := hzero B
  have hsingle : ∑ A : Fin k → Bool,
      c A * (if (∀ j : Fin k, B j = true → A j = true) then (1 : F) else 0) = c B := by
    rw [Finset.sum_eq_single B]
    · simp
    · intro A _ hAB
      by_cases hBA : ∀ j : Fin k, B j = true → A j = true
      · have hsub : Finset.univ.filter (fun j : Fin k => B j = true) ⊂
            Finset.univ.filter (fun j : Fin k => A j = true) := by
          rw [Finset.ssubset_iff_of_subset]
          · by_contra hall
            push Not at hall
            apply hAB
            funext j
            cases hBj : B j <;> cases hAj : A j
            · rfl
            · exfalso
              have hmemA : j ∈ Finset.univ.filter (fun i : Fin k => A i = true) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAj⟩
              have hmemB := hall j hmemA
              simp [hBj] at hmemB
            · have := hBA j hBj; simp [hAj] at this
            · rfl
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA j (Finset.mem_filter.mp hj).2⟩
        have hlt : wt B < wt A := Finset.card_lt_card hsub
        have hcA : c A = 0 := by
          by_contra hcAne
          have := hB_max A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcAne⟩)
          omega
        rw [hcA, zero_mul]
      · rw [if_neg hBA, mul_zero]
    · intro hBabs; exact (hBabs (Finset.mem_univ B)).elim
  rw [hsingle] at hsum
  exact hcB_ne hsum

/-! ### Step 5: Main Theorem Body -/

private lemma main_proof (k : Nat) (hk : 1 ≤ k)
    (S : Finset (Fin (4 * k + 2 + 1))) (hS : ∀ y : Fin (4 * k + 2 + 1), y ∈ S ↔ y.val % 2 = 0) :
    let D := 4*k+2
    let c := 2*k+1
    let J := Fin (D+1)
    let W := J → Fin 3
    let V := J × J
    let ink' := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
    let adj := fun (p q : V) =>
      (p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
      (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))
    let keep := fun (hole : Bool) (p : V) => hole = false ∨ p.1.val ≠ c ∨ p.2.val ≠ c
    let edges := fun (hole : Bool) (p q : V) => keep hole p ∧ keep hole q ∧ adj p q
    let pins := fun (S : Finset J) (a b : W) (f : V → Fin 3) =>
      (∀ x : J, f (x,0) = a x ∧ f (x,Fin.last D) = b x) ∧
      ∀ y ∈ S, f (0,y) = ink' (y.val : Int)
    let fits := fun (hole : Bool) (S : Finset J) (a b : W) =>
      ∃ f : V → Fin 3, pins S a b f ∧ ∀ p q : V, edges hole p q → f p ≠ f q
    let gain := fun (a b : W) => fits true S a b ∧ ¬ fits false S a b
    (∀ (t : Nat) (L R : Fin t → W → Prop),
      (∀ a b : W, fits true S a b ↔ fits false S a b ∨ ∃ j, L j a ∧ R j b) → 2^k ≤ t) ∧
    (∀ (F : Type) [Field F] (t : Nat) (L R : Fin t → W → F) (hdec : ∀ a b, Decidable (gain a b)),
      (∀ a b : W, (@ite F (gain a b) (hdec a b) (1 : F) 0) =
        ∑ j : Fin t, L j a * R j b) → 2^k ≤ t) := by
  let D := 4*k+2
  let c := 2*k+1
  let J := Fin (D+1)
  let W := J → Fin 3
  let V := J × J
  let ink' := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  let adj := fun (p q : V) =>
    (p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))
  let keep := fun (hole : Bool) (p : V) => hole = false ∨ p.1.val ≠ c ∨ p.2.val ≠ c
  let edges := fun (hole : Bool) (p q : V) => keep hole p ∧ keep hole q ∧ adj p q
  let pins := fun (S : Finset J) (a b : W) (f : V → Fin 3) =>
    (∀ x : J, f (x,0) = a x ∧ f (x,Fin.last D) = b x) ∧
    ∀ y ∈ S, f (0,y) = ink' (y.val : Int)
  let fits := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ f : V → Fin 3, pins S a b f ∧ ∀ p q : V, edges hole p q → f p ≠ f q
  let gain := fun (a b : W) => fits true S a b ∧ ¬ fits false S a b
  -- Bump words aW A, bW B : W for A, B : Fin k → Bool
  let aW : (Fin k → Bool) → W := fun A x => ink (botH k A x.val)
  let bW : (Fin k → Bool) → W := fun B x => ink (topH k B x.val)
  -- Property 1: Solid rejects EVERY (aW A, bW B)!
  have hsolid_no : ∀ A B : Fin k → Bool, ¬ fits false S (aW A) (bW B) := by
    intro A B ⟨f, ⟨hbt, hleft⟩, hprop⟩
    have hXle : 2 * k + 2 ≤ D := by omega
    have hhor : ∀ x < 2 * k + 2, ∀ y ≤ D, f (mkJ D x, mkJ D y) ≠ f (mkJ D (x + 1), mkJ D y) := by
      intro x hx y hy
      apply hprop
      refine ⟨Or.inl rfl, Or.inl rfl, Or.inr ⟨rfl, Or.inl ?_⟩⟩
      rw [mkJ_val (by omega), mkJ_val (by omega)]
    have hver : ∀ x ≤ 2 * k + 2, ∀ y < D, f (mkJ D x, mkJ D y) ≠ f (mkJ D x, mkJ D (y + 1)) := by
      intro x hx y hy
      apply hprop
      refine ⟨Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, Or.inl ?_⟩⟩
      rw [mkJ_val (by omega), mkJ_val (by omega)]
    have hpin : ∀ y ≤ D, y % 2 = 0 → f (mkJ D 0, mkJ D y) = ink (y : Int) := by
      intro y hy hev
      have h0eq : mkJ D 0 = (0 : J) := Fin.ext (mkJ_val (Nat.zero_le D))
      have hymem : mkJ D y ∈ S := (hS (mkJ D y)).mpr (by rw [mkJ_val hy]; exact hev)
      have h1 := hleft (mkJ D y) hymem
      rw [h0eq]
      rwa [mkJ_val hy] at h1
    have hbcol : ∀ x ≤ 2 * k + 2, f (mkJ D x, mkJ D 0) = ink (botH k A x) := by
      intro x hx
      have h0eq : mkJ D 0 = (0 : J) := Fin.ext (mkJ_val (Nat.zero_le D))
      rw [h0eq, (hbt (mkJ D x)).1]
      dsimp only [aW]
      rw [mkJ_val (by omega)]
    have htcol : ∀ x ≤ 2 * k + 2, f (mkJ D x, mkJ D D) = ink (topH k B x) := by
      intro x hx
      have hDeq : mkJ D D = Fin.last D := Fin.ext (mkJ_val (le_refl D))
      rw [hDeq, (hbt (mkJ D x)).2]
      dsimp only [bW]
      rw [mkJ_val (by omega)]
    have hbd := rect_height_bound (D := D) (X := 2 * k + 2) (by omega) f hhor hver hpin
      (botH k A) (topH k B) (by simp [botH, botOff]) (by simp [topH, topOff, D])
      (fun x _ => botH_step k A x) (fun x _ => topH_step k B x) hbcol htcol
    have h1 : botH k A (2 * k + 2) = -2 := by
      dsimp only [botH, botOff]
      split_ifs <;> omega
    have h2 : topH k B (2 * k + 2) = (4 * k + 2 : Int) + 2 := by
      dsimp only [topH, topOff]
      split_ifs <;> omega
    omega
  -- Property 2: Punctured accepts (aW A, bW B) ↔ B ⊆ A!
  have hpunc_iff : ∀ A B : Fin k → Bool,
      fits true S (aW A) (bW B) ↔ ∀ j : Fin k, B j = true → A j = true := by
    intro A B
    constructor
    · intro ⟨f, ⟨hbt, hleft⟩, hprop⟩ j hBj
      by_contra hAj_ne
      have hAj : A j = false := by cases h : A j <;> simp_all
      have hXle : 2 * j.val + 1 ≤ 2 * k := by omega
      have hhor : ∀ x < 2 * j.val + 1, ∀ y ≤ D, f (mkJ D x, mkJ D y) ≠ f (mkJ D (x + 1), mkJ D y) := by
        intro x hx y hy
        apply hprop
        refine ⟨Or.inr (Or.inl (by rw [mkJ_val (by omega)]; omega)),
                Or.inr (Or.inl (by rw [mkJ_val (by omega)]; omega)),
                Or.inr ⟨rfl, Or.inl ?_⟩⟩
        rw [mkJ_val (by omega), mkJ_val (by omega)]
      have hver : ∀ x ≤ 2 * j.val + 1, ∀ y < D, f (mkJ D x, mkJ D y) ≠ f (mkJ D x, mkJ D (y + 1)) := by
        intro x hx y hy
        apply hprop
        refine ⟨Or.inr (Or.inl (by rw [mkJ_val (by omega)]; omega)),
                Or.inr (Or.inl (by rw [mkJ_val (by omega)]; omega)),
                Or.inl ⟨rfl, Or.inl ?_⟩⟩
        rw [mkJ_val (by omega), mkJ_val (by omega)]
      have hpin : ∀ y ≤ D, y % 2 = 0 → f (mkJ D 0, mkJ D y) = ink (y : Int) := by
        intro y hy hev
        have h0eq : mkJ D 0 = (0 : J) := Fin.ext (mkJ_val (Nat.zero_le D))
        have hymem : mkJ D y ∈ S := (hS (mkJ D y)).mpr (by rw [mkJ_val hy]; exact hev)
        have h1 := hleft (mkJ D y) hymem
        rw [h0eq]
        rwa [mkJ_val hy] at h1
      have hbcol : ∀ x ≤ 2 * j.val + 1, f (mkJ D x, mkJ D 0) = ink (botH k A x) := by
        intro x hx
        have h0eq : mkJ D 0 = (0 : J) := Fin.ext (mkJ_val (Nat.zero_le D))
        rw [h0eq, (hbt (mkJ D x)).1]
        dsimp only [aW]
        rw [mkJ_val (by omega)]
      have htcol : ∀ x ≤ 2 * j.val + 1, f (mkJ D x, mkJ D D) = ink (topH k B x) := by
        intro x hx
        have hDeq : mkJ D D = Fin.last D := Fin.ext (mkJ_val (le_refl D))
        rw [hDeq, (hbt (mkJ D x)).2]
        dsimp only [bW]
        rw [mkJ_val (by omega)]
      have hbd := rect_height_bound (D := D) (X := 2 * j.val + 1) (by omega) f hhor hver hpin
        (botH k A) (topH k B) (by simp [botH, botOff]) (by simp [topH, topOff, D])
        (fun x _ => botH_step k A x) (fun x _ => topH_step k B x) hbcol htcol
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      have h1 : botH k A (2 * j.val + 1) = -1 := by
        dsimp only [botH, botOff]
        have hle : 2 * j.val + 1 ≤ 2 * k := by omega
        have hodd : ¬ (2 * j.val + 1) % 2 = 0 := by omega
        have hlt : (2 * j.val + 1) / 2 < k := by omega
        rw [if_pos hle, if_neg hodd, dif_pos hlt]
        have hfin : (⟨(2 * j.val + 1) / 2, hlt⟩ : Fin k) = j := Fin.ext hdiv
        rw [hfin, hAj]; rfl
      have h2 : topH k B (2 * j.val + 1) = (4 * k + 2 : Int) + 1 := by
        dsimp only [topH, topOff]
        have hle : 2 * j.val + 1 ≤ 2 * k := by omega
        have hodd : ¬ (2 * j.val + 1) % 2 = 0 := by omega
        have hlt : (2 * j.val + 1) / 2 < k := by omega
        rw [if_pos hle, if_neg hodd, dif_pos hlt]
        have hfin : (⟨(2 * j.val + 1) / 2, hlt⟩ : Fin k) = j := Fin.ext hdiv
        rw [hfin, hBj]; rfl
      omega
    · intro hBA
      refine ⟨fun p => ink ((p.2.val : Int) + gOff k A B p.1.val p.2.val), ?_, ?_⟩
      · refine ⟨fun x => ⟨?_, ?_⟩, fun y _ => ?_⟩
        · dsimp only [aW, botH]
          have h0 : (0 : J).val = 0 := rfl
          rw [h0, gOff_y0 hk hBA x.val]; simp
        · dsimp only [bW, topH]
          have hD : (Fin.last D).val = 4 * k + 2 := rfl
          rw [hD, gOff_yD hk A B x.val]; simp
        · dsimp only
          have h0 : (0 : J).val = 0 := rfl
          rw [h0, gOff_x0]; simp [ink, ink']
      · intro p q ⟨hp, hq, hadj⟩
        have hnp : ¬ (p.1.val = 2 * k + 1 ∧ p.2.val = 2 * k + 1) := by
          rcases hp with h | h | h
          · cases h
          · exact fun ⟨h1, _⟩ => h h1
          · exact fun ⟨_, h2⟩ => h h2
        have hnq : ¬ (q.1.val = 2 * k + 1 ∧ q.2.val = 2 * k + 1) := by
          rcases hq with h | h | h
          · cases h
          · exact fun ⟨h1, _⟩ => h h1
          · exact fun ⟨_, h2⟩ => h h2
        dsimp only
        rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
        · have hx' := congrArg Fin.val hx
          have hpy : p.2.val < 4 * k + 2 := by have := q.2.isLt; omega
          rw [← hx', ← hy] at hnq ⊢
          exact ink_ne_of_emod_ne (gOff_ver_ne A B p.1.val p.2.val hpy hnp hnq)
        · have hx' := congrArg Fin.val hx
          have hqy : q.2.val < 4 * k + 2 := by have := p.2.isLt; omega
          rw [hx', ← hy] at hnp ⊢
          exact (ink_ne_of_emod_ne (gOff_ver_ne A B q.1.val q.2.val hqy hnq hnp)).symm
        · have hy' := congrArg Fin.val hy
          rw [← hy', ← hx] at hnq ⊢
          exact ink_ne_of_emod_ne (gOff_hor_ne A B p.1.val p.2.val hnp hnq)
        · have hy' := congrArg Fin.val hy
          rw [hy', ← hx] at hnp ⊢
          exact (ink_ne_of_emod_ne (gOff_hor_ne A B q.1.val q.2.val hnq hnp)).symm
  -- Property 3: gain (aW A) (bW B) ↔ B ⊆ A!
  have hgain_iff : ∀ A B : Fin k → Bool,
      gain (aW A) (bW B) ↔ ∀ j : Fin k, B j = true → A j = true := by
    intro A B
    exact ⟨fun h => (hpunc_iff A B).mp h.1, fun h => ⟨(hpunc_iff A B).mpr h, hsolid_no A B⟩⟩
  have hcard_bool : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  constructor
  · -- Part 1: Rectangle bound 2^k ≤ t
    intro t L R hcov
    have hex : ∀ A : Fin k → Bool, ∃ j : Fin t, L j (aW A) ∧ R j (bW A) := by
      intro A
      have hfit : fits true S (aW A) (bW A) := (hpunc_iff A A).mpr (fun _ h => h)
      rcases (hcov (aW A) (bW A)).mp hfit with hsol | hex'
      · exact (hsolid_no A A hsol).elim
      · exact hex'
    choose phi hphi using hex
    have hinj : Function.Injective phi := by
      intro A1 A2 heq
      have h12 : fits true S (aW A1) (bW A2) :=
        (hcov (aW A1) (bW A2)).mpr (Or.inr ⟨phi A1, (hphi A1).1, heq ▸ (hphi A2).2⟩)
      have h21 : fits true S (aW A2) (bW A1) :=
        (hcov (aW A2) (bW A1)).mpr (Or.inr ⟨phi A2, (hphi A2).1, heq.symm ▸ (hphi A1).2⟩)
      have hsub1 := (hpunc_iff A1 A2).mp h12
      have hsub2 := (hpunc_iff A2 A1).mp h21
      funext j
      cases h1 : A1 j <;> cases h2 : A2 j
      · rfl
      · have := hsub1 j h2; simp [h1] at this
      · have := hsub2 j h1; simp [h2] at this
      · rfl
    have hle := Fintype.card_le_of_injective phi hinj
    simpa [hcard_bool] using hle
  · -- Part 2: Field-rank bound 2^k ≤ t
    intro F _ t L R hdec hfac
    by_contra hlt
    push Not at hlt
    have hU : t < (Finset.univ : Finset (Fin k → Bool)).card := by
      rw [Finset.card_univ, hcard_bool]; exact hlt
    obtain ⟨c0, ⟨A0, _, hc0_ne⟩, hker⟩ :=
      exists_nonzero_kernel (F := F) t (Finset.univ : Finset (Fin k → Bool)) hU
        (fun j A => L j (aW A))
    have hzero : ∀ B : Fin k → Bool,
        ∑ A : Fin k → Bool,
          c0 A * (if (∀ j : Fin k, B j = true → A j = true) then (1 : F) else 0) = 0 := by
      intro B
      have hrew : ∀ A : Fin k → Bool,
          (if (∀ j : Fin k, B j = true → A j = true) then (1 : F) else 0) =
            ∑ j : Fin t, L j (aW A) * R j (bW B) := by
        intro A
        rw [← hfac (aW A) (bW B)]
        by_cases h : ∀ j : Fin k, B j = true → A j = true
        · rw [if_pos h, if_pos ((hgain_iff A B).mpr h)]
        · rw [if_neg h, if_neg (fun hg => h ((hgain_iff A B).mp hg))]
      calc
        ∑ A : Fin k → Bool,
            c0 A * (if (∀ j : Fin k, B j = true → A j = true) then (1 : F) else 0)
            = ∑ A : Fin k → Bool, c0 A * (∑ j : Fin t, L j (aW A) * R j (bW B)) := by
              apply Finset.sum_congr rfl; intro A _; rw [hrew A]
        _ = ∑ A : Fin k → Bool, ∑ j : Fin t, (c0 A * L j (aW A)) * R j (bW B) := by
              apply Finset.sum_congr rfl; intro A _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro j _; exact (mul_assoc _ _ _).symm
        _ = ∑ j : Fin t, ∑ A : Fin k → Bool, (c0 A * L j (aW A)) * R j (bW B) :=
              Finset.sum_comm
        _ = ∑ j : Fin t, (∑ A : Fin k → Bool, c0 A * L j (aW A)) * R j (bW B) := by
              apply Finset.sum_congr rfl; intro j _; rw [← Finset.sum_mul]
        _ = 0 := by
              apply Finset.sum_eq_zero; intro j _; rw [hker j, zero_mul]
    exact hc0_ne (subset_matrix_indep k c0 hzero A0)

end PEqualNP.Outside.L_lib_2255_proof

theorem PEqualNP.Outside.L_lib_2255 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat, 1 ≤ k →
  let D := 4*k+2
  let c := 2*k+1
  let J := Fin (D+1)
  let W := J → Fin 3
  let V := J × J
  let ink := fun (t : Int) => Fin.ofNat 3 (t % 3).toNat
  let adj := fun (p q : V) =>
    (p.1 = q.1 ∧ (p.2.val+1 = q.2.val ∨ q.2.val+1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val+1 = q.1.val ∨ q.1.val+1 = p.1.val))
  let keep := fun (hole : Bool) (p : V) => hole = false ∨ p.1.val ≠ c ∨ p.2.val ≠ c
  let edges := fun (hole : Bool) (p q : V) => keep hole p ∧ keep hole q ∧ adj p q
  let pins := fun (S : Finset J) (a b : W) (f : V → Fin 3) =>
    (∀ x : J, f (x,0) = a x ∧ f (x,Fin.last D) = b x) ∧
    ∀ y ∈ S, f (0,y) = ink (y.val : Int)
  let fits := fun (hole : Bool) (S : Finset J) (a b : W) =>
    ∃ f : V → Fin 3, pins S a b f ∧ ∀ p q : V, edges hole p q → f p ≠ f q
  let S := (Finset.univ : Finset J).filter (fun y => y.val % 2 = 0)
  let gain := fun (a b : W) => fits true S a b ∧ ¬ fits false S a b
  (∀ (t : Nat) (L R : Fin t → W → Prop),
    (∀ a b : W, fits true S a b ↔ fits false S a b ∨ ∃ j, L j a ∧ R j b) → 2^k ≤ t) ∧
  (∀ (F : Type) [Field F] (t : Nat) (L R : Fin t → W → F),
    (∀ a b : W, (if gain a b then (1 : F) else 0) =
      ∑ j : Fin t, L j a * R j b) → 2^k ≤ t)) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro k hk
  have hS : ∀ y : Fin (4 * k + 2 + 1),
      y ∈ (Finset.univ : Finset (Fin (4 * k + 2 + 1))).filter (fun y => y.val % 2 = 0) ↔ y.val % 2 = 0 :=
    fun y => by simp
  have hmain := PEqualNP.Outside.L_lib_2255_proof.main_proof k hk _ hS
  exact ⟨hmain.1, fun F _ t L R hfac => hmain.2 F t L R (fun _ _ => Classical.propDecidable _) hfac⟩
