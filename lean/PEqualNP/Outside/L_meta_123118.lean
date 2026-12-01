import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_123118_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ 128 - 1

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 128 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 128) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 128) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [(List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00, 0xff00ff00, 0xff00ff00]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000, 0xffff0000, 0xffff0000]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff, 0x0, 0xffffffff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff, 0xffffffff])]

def rootStock : List Nat :=
  [(List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff]), (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff]), 0xffffffffffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 128) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin 7 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_7 (n : Nat) (hn : n < 128) :
    (∑ i : Fin 7, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  revert n
  decide +kernel

abbrev BoolImp (a b : Bool) : Prop := a = true → b = true

theorem related_get {a b : List Bool} (h : List.Forall₂ BoolImp a b) (i : Nat) :
    BoolImp (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

theorem related_reads {a b : List Bool} (h : List.Forall₂ BoolImp a b) (is : List Nat) :
    List.Forall₂ BoolImp (is.map fun i => a.getD i false) (is.map fun i => b.getD i false) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (related_get h i) ih

theorem related_all {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.all id) (b.all id) := by
  induction h with
  | nil => intro h; rfl
  | cons hab h ih =>
    intro hz
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hz ⊢
    exact ⟨hab hz.1, ih hz.2⟩

theorem related_any {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.any id) (b.any id) := by
  induction h with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    intro hz
    simp only [List.any_cons, id_eq, Bool.or_eq_true] at hz ⊢
    exact hz.elim (fun hx => Or.inl (hab hx)) (fun hx => Or.inr (ih hx))

theorem related_append {a b c d : List Bool}
    (h : List.Forall₂ BoolImp a b) (k : List.Forall₂ BoolImp c d) :
    List.Forall₂ BoolImp (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons hab h ih => exact .cons hab ih

def monoStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem related_step {a b : List Bool} {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (monoStep a g) (monoStep b g) := by
  have hr := related_reads h g.inputs
  apply related_append h
  apply List.Forall₂.cons _ List.Forall₂.nil
  rcases hg with hg | hg
  · simpa [hg, GateOp.eval] using related_all hr
  · simpa [hg, GateOp.eval] using related_any hr

theorem related_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (gs.foldl monoStep a) (gs.foldl monoStep b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun g hmem => hg g (List.mem_cons_of_mem _ hmem))
      (related_step (hg g List.mem_cons_self) h)

theorem necessary_not (C : Circuit) (hfan : FanInTwo C)
    (hzero : C.eval (List.ofFn (fun _ : Fin 7 => false)) = true)
    (hone : C.eval (List.ofFn (fun _ : Fin 7 => true)) = false) :
    ∃ g ∈ C.gates, g.op = GateOp.not := by
  classical
  by_contra hn
  have hm : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hn ⟨g, hg, hnot⟩).elim
  have hi : List.Forall₂ BoolImp (List.ofFn (fun _ : Fin 7 => false))
      (List.ofFn (fun _ : Fin 7 => true)) := by decide +kernel
  have hr := related_get (related_fold C.gates hm hi) C.output
  change BoolImp (C.eval (List.ofFn (fun _ : Fin 7 => false)))
    (C.eval (List.ofFn (fun _ : Fin 7 => true))) at hr
  have ht := hr hzero
  rw [hone] at ht
  cases ht

theorem size_from_lowerBin_not (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (hz : target.testBit 0 = true) (ho : target.testBit 127 = false) :
    ∀ s : Nat, HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      Nat.testBit target (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) s → k + 1 ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hzero : C.eval (List.ofFn (fun _ : Fin 7 => false)) = target.testBit 0 := hC _
  have hone : C.eval (List.ofFn (fun _ : Fin 7 => true)) = target.testBit 127 := hC _
  obtain ⟨g, hgm, hgop⟩ := necessary_not C hfan (hzero.trans hz) (hone.trans ho)
  have hshort : binaryCost C.gates < C.gates.length :=
    (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 7 → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_7 k hk
      have h1 := hC x
      dsimp only at h1
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h



def targetTable : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeac0aa80, 0xeae8ea88, 0xeac0aa80, 0xeae8ea88])
def rawVars6 : List Nat := rawVars.take 6
theorem rawVars6_avail : ∀ u ∈ rawVars6, Avail rootStock (canon fullMask u) := fun u hu => rawVars_avail u (List.mem_of_mem_take hu)
set_option maxHeartbeats 0 in
theorem rawVars6_ofFn (k : Nat) (hk : k < 128) : List.ofFn (fun i : Fin 6 => k.testBit i.val) = rawVars6.map (evalBit k) := by revert k; decide +kernel
set_option maxHeartbeats 0 in
theorem sum_bits_6 (k : Nat) (hk : k < 128) : (∑ i : Fin 6, if k.testBit i.val then 2 ^ (i : Nat) else 0) = k % 64 := by revert k; decide +kernel
set_option maxHeartbeats 0 in
theorem target_bit_eq (k : Nat) (hk : k < 128) : Nat.testBit (3941132936 * 2 ^ 32 + 3938495104) (k % 64) = targetTable.testBit k := by revert k; decide +kernel
def m_314 : Nat := 0xf0f000000000
def s_314 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_314 : Nat := 0x107000000000
def bds_314 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_314 : KnownBin bds_314 := by intro b hb; simp [bds_314] at hb
theorem sub_314 : ∀ b ∈ bds_314, m_314 &&& b.1 = b.1 := by intro b hb; simp [bds_314] at hb
theorem gl_314 : ∀ b ∈ bds_314, canon b.1 g_314 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_314] at hb
def f_314 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_314 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_314 : dagCheckRootsF m_314 g_314 bds_314 (dagRefF 1 (dagTraceF m_314 s_314 3 f_314) l_314 0) s_314 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_0 : treeBlockF 0 1 (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) = true := by decide +kernel
theorem nj_314_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) k = true := fun _ h1 h2 => treeBlockF_at nb_314_0 h1 h2
theorem nc_314 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) k = true := nj_314_0
theorem lb_314 : LowerBin m_314 s_314 g_314 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_314 sub_314 gl_314 rc_314 nc_314
def m_350 : Nat := 0xff000000000000
def s_350 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_350 : Nat := 0x17000000000000
def bds_350 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_350 : KnownBin bds_350 := by intro b hb; simp [bds_350] at hb
theorem sub_350 : ∀ b ∈ bds_350, m_350 &&& b.1 = b.1 := by intro b hb; simp [bds_350] at hb
theorem gl_350 : ∀ b ∈ bds_350, canon b.1 g_350 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_350] at hb
def f_350 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_350 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_350 : dagCheckRootsF m_350 g_350 bds_350 (dagRefF 1 (dagTraceF m_350 s_350 3 f_350) l_350 0) s_350 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_350_0 : treeBlockF 0 1 (dagCheckNodeF m_350 g_350 bds_350 1 (dagTraceF m_350 s_350 3 f_350) l_350) = true := by decide +kernel
theorem nj_350_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_350 g_350 bds_350 1 (dagTraceF m_350 s_350 3 f_350) l_350) k = true := fun _ h1 h2 => treeBlockF_at nb_350_0 h1 h2
theorem nc_350 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_350 g_350 bds_350 1 (dagTraceF m_350 s_350 3 f_350) l_350) k = true := nj_350_0
theorem lb_350 : LowerBin m_350 s_350 g_350 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_350 sub_350 gl_350 rc_350 nc_350
def m_422 : Nat := 0xf000f000000000
def s_422 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_422 : Nat := 0x10007000000000
def bds_422 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_422 : KnownBin bds_422 := by intro b hb; simp [bds_422] at hb
theorem sub_422 : ∀ b ∈ bds_422, m_422 &&& b.1 = b.1 := by intro b hb; simp [bds_422] at hb
theorem gl_422 : ∀ b ∈ bds_422, canon b.1 g_422 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_422] at hb
def f_422 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_422 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_422 : dagCheckRootsF m_422 g_422 bds_422 (dagRefF 1 (dagTraceF m_422 s_422 3 f_422) l_422 0) s_422 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_422_0 : treeBlockF 0 1 (dagCheckNodeF m_422 g_422 bds_422 1 (dagTraceF m_422 s_422 3 f_422) l_422) = true := by decide +kernel
theorem nj_422_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_422 g_422 bds_422 1 (dagTraceF m_422 s_422 3 f_422) l_422) k = true := fun _ h1 h2 => treeBlockF_at nb_422_0 h1 h2
theorem nc_422 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_422 g_422 bds_422 1 (dagTraceF m_422 s_422 3 f_422) l_422) k = true := nj_422_0
theorem lb_422 : LowerBin m_422 s_422 g_422 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_422 sub_422 gl_422 rc_422 nc_422
def m_592 : Nat := 0xaa000000aa0000
def s_592 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_592 : Nat := 0x20000002a0000
def bds_592 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_592 : KnownBin bds_592 := by intro b hb; simp [bds_592] at hb
theorem sub_592 : ∀ b ∈ bds_592, m_592 &&& b.1 = b.1 := by intro b hb; simp [bds_592] at hb
theorem gl_592 : ∀ b ∈ bds_592, canon b.1 g_592 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_592] at hb
def f_592 : Nat → Nat × Nat := unpackForestF 0x7 1 3
def l_592 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_592 : dagCheckRootsF m_592 g_592 bds_592 (dagRefF 1 (dagTraceF m_592 s_592 3 f_592) l_592 0) s_592 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_592_0 : treeBlockF 0 1 (dagCheckNodeF m_592 g_592 bds_592 1 (dagTraceF m_592 s_592 3 f_592) l_592) = true := by decide +kernel
theorem nj_592_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_592 g_592 bds_592 1 (dagTraceF m_592 s_592 3 f_592) l_592) k = true := fun _ h1 h2 => treeBlockF_at nb_592_0 h1 h2
theorem nc_592 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_592 g_592 bds_592 1 (dagTraceF m_592 s_592 3 f_592) l_592) k = true := nj_592_0
theorem lb_592 : LowerBin m_592 s_592 g_592 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_592 sub_592 gl_592 rc_592 nc_592
def m_233 : Nat := 0xf0f0f0f0
def s_233 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_233 : Nat := 0x10305070
def bds_233 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_233 : KnownBin bds_233 := by intro b hb; simp [bds_233] at hb
theorem sub_233 : ∀ b ∈ bds_233, m_233 &&& b.1 = b.1 := by intro b hb; simp [bds_233] at hb
theorem gl_233 : ∀ b ∈ bds_233, canon b.1 g_233 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_233] at hb
def f_233 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def l_233 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_233 : dagCheckRootsF m_233 g_233 bds_233 (dagRefF 1 (dagTraceF m_233 s_233 3 f_233) l_233 0) s_233 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_233_0 : treeBlockF 0 1 (dagCheckNodeF m_233 g_233 bds_233 1 (dagTraceF m_233 s_233 3 f_233) l_233) = true := by decide +kernel
theorem nj_233_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_233 g_233 bds_233 1 (dagTraceF m_233 s_233 3 f_233) l_233) k = true := fun _ h1 h2 => treeBlockF_at nb_233_0 h1 h2
theorem nc_233 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_233 g_233 bds_233 1 (dagTraceF m_233 s_233 3 f_233) l_233) k = true := nj_233_0
theorem lb_233 : LowerBin m_233 s_233 g_233 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_233 sub_233 gl_233 rc_233 nc_233
def m_239 : Nat := 0xcccccccc
def s_239 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_239 : Nat := 0x40c444c
def bds_239 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_239 : KnownBin bds_239 := by intro b hb; simp [bds_239] at hb
theorem sub_239 : ∀ b ∈ bds_239, m_239 &&& b.1 = b.1 := by intro b hb; simp [bds_239] at hb
theorem gl_239 : ∀ b ∈ bds_239, canon b.1 g_239 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_239] at hb
def f_239 : Nat → Nat × Nat := unpackForestF 0xf 1 4
def l_239 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_239 : dagCheckRootsF m_239 g_239 bds_239 (dagRefF 1 (dagTraceF m_239 s_239 3 f_239) l_239 0) s_239 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_239_0 : treeBlockF 0 1 (dagCheckNodeF m_239 g_239 bds_239 1 (dagTraceF m_239 s_239 3 f_239) l_239) = true := by decide +kernel
theorem nj_239_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_239 g_239 bds_239 1 (dagTraceF m_239 s_239 3 f_239) l_239) k = true := fun _ h1 h2 => treeBlockF_at nb_239_0 h1 h2
theorem nc_239 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_239 g_239 bds_239 1 (dagTraceF m_239 s_239 3 f_239) l_239) k = true := nj_239_0
theorem lb_239 : LowerBin m_239 s_239 g_239 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_239 sub_239 gl_239 rc_239 nc_239
def m_323 : Nat := 0xffff00000000
def s_323 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_323 : Nat := 0x157700000000
def bds_323 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_323 : KnownBin bds_323 := by
  intro b hb; simp only [bds_323, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314
theorem sub_323 : ∀ b ∈ bds_323, m_323 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_323, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_323 : ∀ b ∈ bds_323, canon b.1 g_323 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_323, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_323 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_323 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_323 : dagCheckRootsF m_323 g_323 bds_323 (dagRefF 0 (dagTraceF m_323 s_323 4 f_323) l_323 0) s_323 4 = true := by decide +kernel
theorem nc_323 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_323 g_323 bds_323 0 (dagTraceF m_323 s_323 4 f_323) l_323) k = true := by omega
theorem lb_323 : LowerBin m_323 s_323 g_323 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_323 sub_323 gl_323 rc_323 nc_323
def m_404 : Nat := 0xffff000000000000
def s_404 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_404 : Nat := 0x1517000000000000
def bds_404 : List (Nat × List Nat × Nat × Nat) := [(m_350, s_350, 4, g_350)]
theorem kn_404 : KnownBin bds_404 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_350
theorem sub_404 : ∀ b ∈ bds_404, m_404 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_404 : ∀ b ∈ bds_404, canon b.1 g_404 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_404 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_404 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_404 : dagCheckRootsF m_404 g_404 bds_404 (dagRefF 0 (dagTraceF m_404 s_404 4 f_404) l_404 0) s_404 4 = true := by decide +kernel
theorem nc_404 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_404 g_404 bds_404 0 (dagTraceF m_404 s_404 4 f_404) l_404) k = true := by omega
theorem lb_404 : LowerBin m_404 s_404 g_404 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_404 sub_404 gl_404 rc_404 nc_404
def m_431 : Nat := 0xff00ff00000000
def s_431 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_431 : Nat := 0x17007700000000
def bds_431 : List (Nat × List Nat × Nat × Nat) := [(m_422, s_422, 4, g_422)]
theorem kn_431 : KnownBin bds_431 := by
  intro b hb; simp only [bds_431, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_422
theorem sub_431 : ∀ b ∈ bds_431, m_431 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_431, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_431 : ∀ b ∈ bds_431, canon b.1 g_431 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_431, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_431 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_431 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_431 : dagCheckRootsF m_431 g_431 bds_431 (dagRefF 0 (dagTraceF m_431 s_431 4 f_431) l_431 0) s_431 4 = true := by decide +kernel
theorem nc_431 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_431 g_431 bds_431 0 (dagTraceF m_431 s_431 4 f_431) l_431) k = true := by omega
theorem lb_431 : LowerBin m_431 s_431 g_431 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_431 sub_431 gl_431 rc_431 nc_431
def m_476 : Nat := 0xf0f0f0f000000000
def s_476 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_476 : Nat := 0x1010107000000000
def bds_476 : List (Nat × List Nat × Nat × Nat) := [(m_422, s_422, 4, g_422)]
theorem kn_476 : KnownBin bds_476 := by
  intro b hb; simp only [bds_476, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_422
theorem sub_476 : ∀ b ∈ bds_476, m_476 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_476, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_476 : ∀ b ∈ bds_476, canon b.1 g_476 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_476, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_476 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_476 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_476 : dagCheckRootsF m_476 g_476 bds_476 (dagRefF 0 (dagTraceF m_476 s_476 4 f_476) l_476 0) s_476 4 = true := by decide +kernel
theorem nc_476 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_476 g_476 bds_476 0 (dagTraceF m_476 s_476 4 f_476) l_476) k = true := by omega
theorem lb_476 : LowerBin m_476 s_476 g_476 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_476 sub_476 gl_476 rc_476 nc_476
def m_557 : Nat := 0xf0f00000f0f0
def s_557 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_557 : Nat := 0x107000005070
def bds_557 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_557 : KnownBin bds_557 := by
  intro b hb; simp only [bds_557, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314
theorem sub_557 : ∀ b ∈ bds_557, m_557 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_557, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_557 : ∀ b ∈ bds_557, canon b.1 g_557 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_557, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_557 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_557 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_557 : dagCheckRootsF m_557 g_557 bds_557 (dagRefF 0 (dagTraceF m_557 s_557 4 f_557) l_557 0) s_557 4 = true := by decide +kernel
theorem nc_557 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_557 g_557 bds_557 0 (dagTraceF m_557 s_557 4 f_557) l_557) k = true := by omega
theorem lb_557 : LowerBin m_557 s_557 g_557 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_557 sub_557 gl_557 rc_557 nc_557
def m_563 : Nat := 0xcccc0000cccc
def s_563 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_563 : Nat := 0x4440000444c
def bds_563 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_563 : KnownBin bds_563 := by intro b hb; simp [bds_563] at hb
theorem sub_563 : ∀ b ∈ bds_563, m_563 &&& b.1 = b.1 := by intro b hb; simp [bds_563] at hb
theorem gl_563 : ∀ b ∈ bds_563, canon b.1 g_563 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_563] at hb
set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
def f_563 : Nat → Nat × Nat := unpackForestF packedNum_0 5 10
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
def l_563 : Nat → Nat → Option Nat := unpackLinksF packedNum_1 packedNum_2 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_563 : dagCheckRootsF m_563 g_563 bds_563 (dagRefF 64 (dagTraceF m_563 s_563 5 f_563) l_563 0) s_563 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_563_0 : treeBlockF 0 16 (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) = true := by decide +kernel
theorem nj_563_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) k = true := fun _ h1 h2 => treeBlockF_at nb_563_0 h1 h2
set_option maxHeartbeats 0 in
theorem nb_563_1 : treeBlockF 16 32 (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) = true := by decide +kernel
theorem nj_563_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) k = true := block_join nj_563_0 (fun _ h1 h2 => treeBlockF_at nb_563_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_563_2 : treeBlockF 32 48 (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) = true := by decide +kernel
theorem nj_563_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) k = true := block_join nj_563_1 (fun _ h1 h2 => treeBlockF_at nb_563_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_563_3 : treeBlockF 48 64 (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) = true := by decide +kernel
theorem nj_563_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) k = true := block_join nj_563_2 (fun _ h1 h2 => treeBlockF_at nb_563_3 h1 h2)
theorem nc_563 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_563 g_563 bds_563 64 (dagTraceF m_563 s_563 5 f_563) l_563) k = true := nj_563_3
theorem lb_563 : LowerBin m_563 s_563 g_563 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_563 sub_563 gl_563 rc_563 nc_563
def m_593 : Nat := 0xff000000ff0000
def s_593 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_593 : Nat := 0x170000003f0000
def bds_593 : List (Nat × List Nat × Nat × Nat) := [(m_592, s_592, 4, g_592)]
theorem kn_593 : KnownBin bds_593 := by
  intro b hb; simp only [bds_593, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_592
theorem sub_593 : ∀ b ∈ bds_593, m_593 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_593, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_593 : ∀ b ∈ bds_593, canon b.1 g_593 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_593, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_593 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_593 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_593 : dagCheckRootsF m_593 g_593 bds_593 (dagRefF 0 (dagTraceF m_593 s_593 4 f_593) l_593 0) s_593 4 = true := by decide +kernel
theorem nc_593 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_593 g_593 bds_593 0 (dagTraceF m_593 s_593 4 f_593) l_593) k = true := by omega
theorem lb_593 : LowerBin m_593 s_593 g_593 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_593 sub_593 gl_593 rc_593 nc_593
def m_646 : Nat := 0xaaaa0000aaaa0000
def s_646 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_646 : Nat := 0x20000002a0000
def bds_646 : List (Nat × List Nat × Nat × Nat) := [(m_592, s_592, 4, g_592)]
theorem kn_646 : KnownBin bds_646 := by
  intro b hb; simp only [bds_646, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_592
theorem sub_646 : ∀ b ∈ bds_646, m_646 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_646, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_646 : ∀ b ∈ bds_646, canon b.1 g_646 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_646, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_646 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_646 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_646 : dagCheckRootsF m_646 g_646 bds_646 (dagRefF 0 (dagTraceF m_646 s_646 4 f_646) l_646 0) s_646 4 = true := by decide +kernel
theorem nc_646 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_646 g_646 bds_646 0 (dagTraceF m_646 s_646 4 f_646) l_646) k = true := by omega
theorem lb_646 : LowerBin m_646 s_646 g_646 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_646 sub_646 gl_646 rc_646 nc_646
def m_665 : Nat := 0xf000f000f000f0
def s_665 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_665 : Nat := 0x10007000300070
def bds_665 : List (Nat × List Nat × Nat × Nat) := [(m_422, s_422, 4, g_422)]
theorem kn_665 : KnownBin bds_665 := by
  intro b hb; simp only [bds_665, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_422
theorem sub_665 : ∀ b ∈ bds_665, m_665 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_665, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_665 : ∀ b ∈ bds_665, canon b.1 g_665 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_665, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_665 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_665 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_665 : dagCheckRootsF m_665 g_665 bds_665 (dagRefF 0 (dagTraceF m_665 s_665 4 f_665) l_665 0) s_665 4 = true := by decide +kernel
theorem nc_665 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_665 g_665 bds_665 0 (dagTraceF m_665 s_665 4 f_665) l_665) k = true := by omega
theorem lb_665 : LowerBin m_665 s_665 g_665 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_665 sub_665 gl_665 rc_665 nc_665
def m_673 : Nat := 0xaa00aa00aa00aa
def s_673 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_673 : Nat := 0x20022002a002a
def bds_673 : List (Nat × List Nat × Nat × Nat) := [(m_592, s_592, 4, g_592)]
theorem kn_673 : KnownBin bds_673 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_592
theorem sub_673 : ∀ b ∈ bds_673, m_673 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_673 : ∀ b ∈ bds_673, canon b.1 g_673 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_673, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_673 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_673 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_673 : dagCheckRootsF m_673 g_673 bds_673 (dagRefF 0 (dagTraceF m_673 s_673 4 f_673) l_673 0) s_673 4 = true := by decide +kernel
theorem nc_673 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_673 g_673 bds_673 0 (dagTraceF m_673 s_673 4 f_673) l_673) k = true := by omega
theorem lb_673 : LowerBin m_673 s_673 g_673 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_673 sub_673 gl_673 rc_673 nc_673
def m_242 : Nat := 0xffffffff
def s_242 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_242 : Nat := 0x153f557f
def bds_242 : List (Nat × List Nat × Nat × Nat) := [(m_239, s_239, 4, g_239)]
theorem kn_242 : KnownBin bds_242 := by
  intro b hb; simp only [bds_242, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_239
theorem sub_242 : ∀ b ∈ bds_242, m_242 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_242, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_242 : ∀ b ∈ bds_242, canon b.1 g_242 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_242, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_242 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_242 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_242 : dagCheckRootsF m_242 g_242 bds_242 (dagRefF 0 (dagTraceF m_242 s_242 4 f_242) l_242 0) s_242 4 = true := by decide +kernel
theorem nc_242 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_242 g_242 bds_242 0 (dagTraceF m_242 s_242 4 f_242) l_242) k = true := by omega
theorem lb_242 : LowerBin m_242 s_242 g_242 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_242 sub_242 gl_242 rc_242 nc_242
def m_485 : Nat := 0xffffffff00000000
def s_485 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_485 : Nat := 0x1517157700000000
def bds_485 : List (Nat × List Nat × Nat × Nat) := [(m_476, s_476, 5, g_476), (m_431, s_431, 5, g_431), (m_323, s_323, 5, g_323), (m_404, s_404, 5, g_404)]
theorem kn_485 : KnownBin bds_485 := by
  intro b hb; simp only [bds_485, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_476
  · exact lb_431
  · exact lb_323
  · exact lb_404
theorem sub_485 : ∀ b ∈ bds_485, m_485 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_485, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_485 : ∀ b ∈ bds_485, canon b.1 g_485 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_485, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4774301f, 0x874f74b7, 0xd50a3493, 0xe5c])
def f_485 : Nat → Nat × Nat := unpackForestF packedNum_3 2 10
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874a8601, 0x48912244, 0x24])
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71d0c01f, 0x4f3d2cb4, 0xa3454e13, 0x225c7541])
def l_485 : Nat → Nat → Option Nat := unpackLinksF packedNum_4 packedNum_5 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_485 : dagCheckRootsF m_485 g_485 bds_485 (dagRefF 9 (dagTraceF m_485 s_485 6 f_485) l_485 0) s_485 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_485_0 : treeBlockF 0 9 (dagCheckNodeF m_485 g_485 bds_485 9 (dagTraceF m_485 s_485 6 f_485) l_485) = true := by decide +kernel
theorem nj_485_0 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_485 g_485 bds_485 9 (dagTraceF m_485 s_485 6 f_485) l_485) k = true := fun _ h1 h2 => treeBlockF_at nb_485_0 h1 h2
theorem nc_485 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_485 g_485 bds_485 9 (dagTraceF m_485 s_485 6 f_485) l_485) k = true := nj_485_0
theorem lb_485 : LowerBin m_485 s_485 g_485 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_485 sub_485 gl_485 rc_485 nc_485
def m_566 : Nat := 0xffff0000ffff
def s_566 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_566 : Nat := 0x15770000557f
def bds_566 : List (Nat × List Nat × Nat × Nat) := [(m_563, s_563, 6, g_563), (m_557, s_557, 5, g_557), (m_323, s_323, 5, g_323)]
theorem kn_566 : KnownBin bds_566 := by
  intro b hb; simp only [bds_566, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_563
  · exact lb_557
  · exact lb_323
theorem sub_566 : ∀ b ∈ bds_566, m_566 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_566, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_566 : ∀ b ∈ bds_566, canon b.1 g_566 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_566, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105c001f, 0x9c041f0, 0x3c044701, 0xc0527011, 0x543014a, 0x54b0151c, 0x470153c0, 0xe0193c06, 0x2158081, 0x25680956, 0x8e80a360, 0x580a5202, 0x80a5a029, 0xc360297, 0xd3403178, 0x36034d40, 0xd034e80d, 0x35480d3, 0x35680d56, 0x9580d5e0, 0x580e5a03, 0x41129041, 0x113d044c, 0x35204958, 0x5a04d581, 0xe04d7813, 0x5544144, 0x5948155d, 0x974165c0, 0x14165e05, 0x41949065, 0x1c3d0691, 0xd56074a4, 0x56075681, 0x607d481e, 0x7d681f5, 0x80501f5e, 0x5820150, 0x48201a08, 0x82156085, 0x215e0856, 0x25a08958, 0x1408d782, 0x60905424, 0x9068241, 0x94b8252d, 0x4d425340, 0xf4253609, 0x42544094, 0x255d0951, 0x65509578, 0x52099582, 0xd0a17028, 0xa178285, 0xa5382949, 0x9702a520, 0x782a5d0a, 0x82b5c0a9, 0x2c150ad7, 0xd360b4b8, 0x5d0b5582, 0x50b9782e, 0xc914304, 0xd1703452, 0x178345d0, 0x7435510d, 0x4364e0d5, 0x39450e11, 0x1500e524, 0x44154d04, 0xc1617055, 0x16d705a5, 0xb5286d46, 0x4d078141, 0x107c141e, 0x81341fd, 0x89342051, 0xd2429910, 0x442b4a0a, 0xc2c170ae, 0x32170b25, 0x6970ca34, 0x940db5c3, 0x10f8243d, 0xfc5c3e9, 0xff5c3f97, 0x94a42518, 0x34451110, 0x44605115, 0x48051194, 0xd5293546, 0xf13c344, 0xd13c444f, 0x1413c504, 0x45345051, 0xd4651511, 0x44545114, 0xa570d959, 0x575155c3, 0x75355d46, 0x8e95e365, 0x716d5c57, 0x176505c5, 0x775c5d97, 0x15c60541, 0x5c609718, 0x2669718f, 0x670f99c3, 0x78f99e32, 0xd71a9446, 0x71be4c6c, 0x1c434701, 0xe44c7197, 0x63479d31, 0x24904921, 0xcae49270, 0xc7533013])
def f_566 : Nat → Nat × Nat := unpackForestF packedNum_6 8 10
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb00b4001, 0xc0cbc1c, 0x8291a345, 0xaaf252c, 0x40f18325, 0x63540c48, 0x61017295, 0x6181841, 0x60618186, 0x8c3618d8, 0x19206481, 0x9921648, 0x60198065, 0x670d9826, 0x16a05a23, 0xc16b01aa, 0xb006b85a, 0x5b006c01, 0x8db206c0, 0xf01b826c, 0x6f01bc06, 0x36f81bc1, 0x407101be, 0xc437101c, 0x1ca07281, 0x81ca0728, 0x285ca072, 0x748dcc37, 0x27601d80, 0xc07701d8, 0xe23770dd, 0x1ea17a05, 0x85ec17b0, 0xc89f017b, 0x7d91f607, 0x818dfe4, 0x4830a0c, 0x18486021, 0x63068822, 0x8a3e08f0, 0x2924248f, 0x94825209, 0x9602523, 0x961258, 0x60398026, 0x26e49992, 0x27639d8, 0x867c39f, 0xa186841a, 0xa28e881, 0xa40290, 0x920a4069, 0xe920a482, 0x2980a48, 0x602980a6, 0xa602980a, 0xa602980, 0x80a60298, 0x9a1a6069, 0x29c0a702, 0x29c0a70, 0x7029c0a7, 0xa7029c0a, 0xa7869c1, 0xa802a0, 0xa00a802a, 0x2a00a802, 0x2a00a80, 0x886a01a8, 0xa902a40a, 0xa902a40, 0x40a902a4, 0xa40a902a, 0x2a40a902, 0x2a40a90, 0x902a40a9, 0xa982a41a, 0xa982a60, 0x80a986a6, 0xa80aa02a, 0x2a80aa02, 0x2a80aa0, 0xa02a80aa, 0xaa02a80a, 0x1aa82a81, 0xc0ab02aa, 0xac0ab02a, 0x2ae1ab06, 0x2b00ac0, 0xc02b00ac, 0xac02b00a, 0x2b00])
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40b8001f, 0x4e0407c0, 0x82047030, 0xc49c1427, 0x43072560, 0xc24a3841, 0xb29e1452, 0x27862470, 0xc1c07835, 0x78560e05, 0x56840ab0, 0xa1246c22, 0x512909a3, 0x4b42a958, 0xb0ba5e16, 0x1c098380, 0x85e1806c, 0xd4689a0c, 0x1c26c364, 0x89e8e93a, 0xac3e5487, 0x1095a202, 0x695888af, 0x1e244b44, 0x4942b0c0, 0x72624c4a, 0x9c891352, 0xc504f474, 0x5352294a, 0xd68adab1, 0x62d6bc58, 0x94130781, 0xbc5c138, 0xa979512e, 0x4256454a, 0xa52302ba, 0x70ad2a98, 0x334ba649, 0x40f1a25e, 0xac5c1186, 0x8f9412e0, 0xc524d4a2, 0x451729a6, 0x4b5269ba, 0x807a240d, 0xab1c9293, 0xc76568e8, 0xe2563947, 0xd58f5a91, 0xe3f6b47c, 0x40a2035, 0x2c84055, 0xea201a43, 0x4c0d4740, 0x9523926a, 0x6918ab22, 0x482bc8e5, 0x52b1ca35, 0xbc949692, 0xa60144b6, 0xc059340a, 0x1d4f0349, 0x940968f8, 0x2268a24b, 0x9b299355, 0xa8a4e950, 0xb1445527, 0x5755ca2a, 0x5592bcb0, 0x6d2b2d25, 0x4baa0969, 0xe8801558, 0xb81488c0, 0x85c150aa, 0x79782eae, 0x3a24cbe1, 0x8a0a492a, 0x92b65096, 0xb094e602, 0x257964ae, 0x55624a4c, 0x58d2e1f2, 0x54bcc897, 0xaf3335c6, 0xca31759d, 0x4015608b, 0x94840eb, 0xd2405a22, 0xa4972812, 0x274d44d9, 0xb3015547, 0x768d9aca, 0x2524a474, 0x75812aa8, 0x6d4bcd89, 0xc26b7045, 0x8cd65145, 0x2c151612, 0x856584ab, 0x456d2b4d, 0x50126b7a, 0x98bcb117, 0x29148256, 0x856155c0, 0x905d710b, 0x495cc2f3, 0x5742a278, 0x1cac9f15, 0x49cea575, 0x2bb25e76, 0x5a135dc2, 0x9414b252, 0x25e0a2a2, 0x4029af25, 0x92b3b246, 0x28f4541d, 0x3d9347a0, 0xa171f0a2, 0x5c7e4b8f, 0x9f4223fb, 0x12950051, 0x9a410148, 0x9080520c, 0x2b448326, 0x4d1e80a4, 0xc872890c, 0x209a3e85, 0x46900492, 0x244a4481, 0x164a2289, 0x85c8c489, 0x52392e46, 0x8f0b8f40, 0x92e48234, 0xb8fa1723, 0x4935c914, 0x80924d28, 0x44934692, 0x2582e4aa, 0x86b92e97, 0xa54c9469, 0x90405268, 0xe1349b08, 0x4d2740a4, 0xc9e28926, 0x7c0a4ba5, 0x4932052, 0x34b9449a, 0x4252a80a, 0x34a1059, 0x128c1e51, 0x7a029481, 0x89e52934, 0x294e5129, 0x54134a10, 0x451aa4a2, 0x14a82955, 0x2940c510, 0xb289504b, 0xc51814a, 0x9264d298, 0x6836ac28, 0x516b81d5, 0xab028d5e, 0xc4a6d494, 0x475648da, 0xc52014b3, 0x524b29c0, 0x13cab269, 0x12c4ae56, 0xaf289625, 0xa5a15c, 0x69544928, 0x5a95cb02, 0xc941f42e, 0x5cb74b96, 0x2e4a85c3, 0xb4b97457, 0x2e5b050b, 0x92e972e4, 0xb850bc6b, 0x972e82e5, 0xebe0657a, 0x1195f83, 0xa1828fb, 0x85d85cb8, 0x7a972f12, 0x9347a029, 0x7308a249, 0x974b8fa1, 0xaa61b5c, 0x996a512d, 0x6285cc44, 0xa173181a, 0x34c74b91, 0x32026499, 0x96992e93, 0xa65234c, 0x99649328, 0x6024cb09, 0x493301a6, 0xccd0499a, 0x381e6713, 0x499e533, 0xcf])
def l_566 : Nat → Nat → Option Nat := unpackLinksF packedNum_7 packedNum_8 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_566 : dagCheckRootsF m_566 g_566 bds_566 (dagRefF 208 (dagTraceF m_566 s_566 7 f_566) l_566 0) s_566 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_566_0 : treeBlockF 0 16 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := fun _ h1 h2 => treeBlockF_at nb_566_0 h1 h2
set_option maxHeartbeats 0 in
theorem nb_566_1 : treeBlockF 16 32 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_0 (fun _ h1 h2 => treeBlockF_at nb_566_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_2 : treeBlockF 32 48 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_1 (fun _ h1 h2 => treeBlockF_at nb_566_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_3 : treeBlockF 48 64 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_2 (fun _ h1 h2 => treeBlockF_at nb_566_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_4 : treeBlockF 64 80 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_3 (fun _ h1 h2 => treeBlockF_at nb_566_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_5 : treeBlockF 80 96 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_4 (fun _ h1 h2 => treeBlockF_at nb_566_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_6 : treeBlockF 96 112 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_5 (fun _ h1 h2 => treeBlockF_at nb_566_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_7 : treeBlockF 112 128 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_6 (fun _ h1 h2 => treeBlockF_at nb_566_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_8 : treeBlockF 128 144 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_7 (fun _ h1 h2 => treeBlockF_at nb_566_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_9 : treeBlockF 144 160 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_8 (fun _ h1 h2 => treeBlockF_at nb_566_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_10 : treeBlockF 160 176 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_9 (fun _ h1 h2 => treeBlockF_at nb_566_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_11 : treeBlockF 176 192 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_10 (fun _ h1 h2 => treeBlockF_at nb_566_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_566_12 : treeBlockF 192 208 (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) = true := by decide +kernel
theorem nj_566_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := block_join nj_566_11 (fun _ h1 h2 => treeBlockF_at nb_566_12 h1 h2)
theorem nc_566 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_566 g_566 bds_566 208 (dagTraceF m_566 s_566 7 f_566) l_566) k = true := nj_566_12
theorem lb_566 : LowerBin m_566 s_566 g_566 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_566 sub_566 gl_566 rc_566 nc_566
def m_647 : Nat := 0xffff0000ffff0000
def s_647 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_647 : Nat := 0x15170000153f0000
def bds_647 : List (Nat × List Nat × Nat × Nat) := [(m_646, s_646, 5, g_646)]
theorem kn_647 : KnownBin bds_647 := by
  intro b hb; simp only [bds_647, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_646
theorem sub_647 : ∀ b ∈ bds_647, m_647 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_647, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_647 : ∀ b ∈ bds_647, canon b.1 g_647 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_647, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_647 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_647 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_647 : dagCheckRootsF m_647 g_647 bds_647 (dagRefF 0 (dagTraceF m_647 s_647 5 f_647) l_647 0) s_647 5 = true := by decide +kernel
theorem nc_647 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_647 g_647 bds_647 0 (dagTraceF m_647 s_647 5 f_647) l_647) k = true := by omega
theorem lb_647 : LowerBin m_647 s_647 g_647 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_647 sub_647 gl_647 rc_647 nc_647
def m_674 : Nat := 0xff00ff00ff00ff
def s_674 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_674 : Nat := 0x170077003f007f
def bds_674 : List (Nat × List Nat × Nat × Nat) := [(m_673, s_673, 5, g_673), (m_665, s_665, 5, g_665), (m_593, s_593, 5, g_593), (m_431, s_431, 5, g_431)]
theorem kn_674 : KnownBin bds_674 := by
  intro b hb; simp only [bds_674, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_673
  · exact lb_665
  · exact lb_593
  · exact lb_431
theorem sub_674 : ∀ b ∈ bds_674, m_674 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_674, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_674 : ∀ b ∈ bds_674, canon b.1 g_674 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_674, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def f_674 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
def l_674 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_674 : dagCheckRootsF m_674 g_674 bds_674 (dagRefF 1 (dagTraceF m_674 s_674 6 f_674) l_674 0) s_674 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_674_0 : treeBlockF 0 1 (dagCheckNodeF m_674 g_674 bds_674 1 (dagTraceF m_674 s_674 6 f_674) l_674) = true := by decide +kernel
theorem nj_674_0 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_674 g_674 bds_674 1 (dagTraceF m_674 s_674 6 f_674) l_674) k = true := fun _ h1 h2 => treeBlockF_at nb_674_0 h1 h2
theorem nc_674 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_674 g_674 bds_674 1 (dagTraceF m_674 s_674 6 f_674) l_674) k = true := nj_674_0
theorem lb_674 : LowerBin m_674 s_674 g_674 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_674 sub_674 gl_674 rc_674 nc_674
def m_719 : Nat := 0xf0f0f0f0f0f0f0f0
def s_719 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_719 : Nat := 0x1010107010305070
def bds_719 : List (Nat × List Nat × Nat × Nat) := [(m_665, s_665, 5, g_665), (m_557, s_557, 5, g_557), (m_476, s_476, 5, g_476), (m_233, s_233, 4, g_233)]
theorem kn_719 : KnownBin bds_719 := by
  intro b hb; simp only [bds_719, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_665
  · exact lb_557
  · exact lb_476
  · exact lb_233
theorem sub_719 : ∀ b ∈ bds_719, m_719 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_719, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_719 : ∀ b ∈ bds_719, canon b.1 g_719 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_719, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40f8001f, 0x6e020bc0, 0x8083f010, 0x213c0423, 0x33012460, 0xc049d809, 0x12960250, 0x1d80a330, 0x60290c05, 0xb430149, 0xd2c05a38, 0xe0169e02, 0x8a30113, 0x2ac04538, 0x50115e02, 0x4948092, 0xa4603252, 0x580d2701, 0x34bc069, 0xdad01b42, 0x82085040, 0x2452044, 0xa4e4122d, 0x56054720, 0x415af02b, 0x64a20c54, 0xae833510, 0x20e52419, 0x3b450749, 0x501da48, 0xa0802c10, 0x20a10401, 0x29410518, 0x90414e08, 0x1055820a, 0x15e082b4, 0x48212504, 0x8684109, 0x40a0435a, 0x34120582, 0x492d090, 0x2548249f, 0x5a092ac1, 0x824af049, 0xa27c1294, 0xab051520, 0xc1456828, 0x525a0a2b, 0x4f82c968, 0xe0b28c16, 0x2e288594, 0x2817164, 0xd060160c, 0x184f8300, 0x14e0c28c, 0x64322886, 0xd252191, 0x52906a3d, 0xb41a9583, 0x6a5e0d4, 0xb14835a9, 0x240d8bc1, 0x83813070, 0xe2521c0a, 0x2b072520, 0xc1c96839, 0x735a0e4b, 0x1783a290, 0x60f0481d, 0x3c150782, 0x47a1e4a4, 0x707a460f, 0x204a43d2, 0x24e1048c, 0xd8441a08, 0x11074220, 0x49c08936, 0x74224e44, 0x8a36112, 0x28e4451c, 0x4d114742, 0x445a708b, 0x16bc22d7, 0x2b08c551, 0x82414846, 0x905e120b, 0x54448a80, 0xe122a424, 0x49280915, 0x4a424944, 0x48925e12, 0x24d3849a, 0xa3913272, 0x584da709, 0x138ba26d, 0xa489c5e, 0x80289245, 0xca48164, 0xe540789c, 0x50254703, 0xb49c149, 0x32746294, 0x19199423, 0x866928cd, 0xb15c362a, 0x510dd181, 0x3a29874, 0x89d1d94, 0x25884509, 0x82393c47, 0x9e4f120a, 0x81450490, 0x1481228, 0x61068a89, 0x91e31128, 0xa0c65418, 0x33034634, 0xe4a1a525, 0x3874494d, 0x1fc123e9, 0xf248fe0a, 0x9a3f9287, 0x9004e200, 0x2388046, 0x4a204924, 0x88446902, 0x34a84223, 0x4a11ad72, 0x84735c8e, 0x1e5723ca, 0xa5c8f4a1, 0x72442847, 0x912a1221, 0x9a4c895c, 0xb9289424, 0x4a950944, 0xcd3a54ae, 0x12])
def f_719 : Nat → Nat × Nat := unpackForestF packedNum_9 8 11
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x700cc001, 0x440d9c28, 0x54413104, 0x64f1710, 0x349ab20b, 0x9b4cae2c, 0x473100e3, 0x552e534b, 0x2e69b97d, 0xde17781c, 0x5e007801, 0x81e20780, 0x881e2078, 0x7905e217, 0x7981e60, 0x607981e6, 0xe807985e, 0x5e807a01, 0x81ea07a0, 0xa85ea07a, 0x7b01ec07, 0x7b05ec0, 0x607b91ee, 0xf627d81f, 0x1fc07e85, 0x5fc27f0, 0x8202080, 0x810a0218, 0x28306082, 0x4084860e, 0x16085061, 0x21a1858a, 0xa1c0870, 0x80220087, 0x880a2008, 0x18a0a242, 0xe28b822c, 0x3208c822, 0x63228c82, 0x23808d8, 0xe063808e, 0x8e823a08, 0x28e863a0, 0x40900a3c, 0x44291024, 0xa4809202, 0x824c1920, 0x3824e093, 0x938a4e09, 0x950a521, 0x82960258, 0x5e097065, 0x65e19782, 0x82620980, 0x88a62098, 0x99926609, 0x9d966e4, 0x4a00280, 0x920a2168, 0x2924a482, 0x829a0a68, 0x68a9a0a6, 0xa8929e2a, 0x2aa92aa0, 0x65ad82b2, 0xca2b016b, 0x6ce5b382, 0x6e21b61, 0x982e60b9, 0xba8ae62b, 0xbc06ee1, 0x20bc82f2, 0xf20bc82f, 0x2f20bc82, 0x82f20bc8, 0xc82f20bc, 0xbc82f20b, 0xbc82f20, 0x20bc82f2, 0xf20bc82f, 0x2f20bc82, 0x82f20bc8, 0xc82f20bc, 0xbc82f20b, 0xbc82f20, 0x20bc82f2, 0xf20bc82f, 0x2f20bc82, 0x82f20bc8, 0xc82f20bc, 0xbc82f20b, 0xbc82f20, 0x20bc82f2, 0xf20bc82f, 0x2f20bc82, 0x82f20bc8, 0xc82f20bc, 0xbc82f20b, 0xbc82f20, 0x20bc82f2, 0xf20bc82f, 0xbc82])
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40f8001f, 0x6e040bc0, 0x8203f030, 0xc13c1423, 0x33072460, 0xc249d841, 0xb2961450, 0x1d862330, 0x61c90c35, 0x83430f49, 0xd2c45a38, 0xe1369e24, 0x54a30a13, 0x2ac2c538, 0x50c15e17, 0x34948652, 0x2461b252, 0x5875270e, 0x1f4bc3c9, 0x5ad10342, 0x82445048, 0x12452234, 0xc4e4962d, 0x56274724, 0x4a5af143, 0xb4a25454, 0xae963512, 0x25c524b5, 0x83452f49, 0x50c5a49, 0xa3302c64, 0xd4a11a01, 0x2946c518, 0x91c14e37, 0x74558e4a, 0x15e3b2b4, 0x48f5251e, 0x3f6847c9, 0x40a2035a, 0x34840590, 0x2212d430, 0xa4f8d499, 0x56462a48, 0x920ad239, 0x44949257, 0x16a52524, 0x4884b464, 0x593e3726, 0x55930a92, 0xe4e2b49a, 0xf5192795, 0x4b488908, 0x68d02d50, 0x724c9449, 0x1425227c, 0x294ca323, 0x5429c985, 0x9211f232, 0xa2a29692, 0x2b459558, 0x595c0a, 0x2d59034b, 0x8ec99289, 0x8284b44f, 0xa52d9464, 0x4b853938, 0x8a525049, 0x1657628a, 0x12007abd, 0x7c949a92, 0x47a7e4c5, 0xb30a5260, 0xc6969892, 0x34a644bc, 0x4995a930, 0x678bccd1, 0x41334024, 0x42d40a9a, 0xb5929372, 0x8949811e, 0x5a6d4acd, 0x9bd2f372, 0x6b4c0d0, 0x2f38c527, 0xce6091ca, 0xa82a7404, 0x4a4e490b, 0x27747aec, 0xe12330a4, 0x49cd8929, 0xd32b4279, 0x420f5dda, 0x1293b242, 0xf50098bd, 0x63484ee8, 0x9253da46, 0x94f8939b, 0x3bb52706, 0xc0d9f41a, 0x317f074f, 0x2009b231, 0x2273024e, 0xa8c193a8, 0x2ba56554, 0x22366146, 0x8e6151c4, 0x1874750c, 0xc524b324, 0x69d10d35, 0xf4535d89, 0x191562da, 0x45a8d8ad, 0x4a2a2ec4, 0x8f0b91c1, 0x4a84805e, 0xa5245464, 0x27159932, 0xa94250af, 0x52964a32, 0x9b92ccba, 0xc6833097, 0xa4c6b428, 0xb34d3a65, 0xd35e8b6b, 0x17a262ec, 0x94826333, 0x58a8cd93, 0x462bc565, 0x6ce23963, 0x3ad3a21a, 0x356996ab, 0x5622294f, 0x9f8bb331, 0xa0d045e, 0x63425253, 0xb9239674, 0x4925b120, 0x469e68b4, 0xa29a8cd3, 0xf6b334d5, 0x2ed035a9, 0x13b17a2a, 0x2248a348, 0x542949c5, 0xa74714c, 0xa49c5415, 0x27554942, 0x956142ab, 0x5c92ab51, 0x15caf2a9, 0x12c51858, 0xb3299645, 0xc0a5a140, 0xa958052a, 0x56814b42, 0xc052c4a2, 0x42b52755, 0x2d4165b1, 0x72596a05, 0xa85c13cb, 0x96c052e4, 0xc92cb924, 0x522e89e5, 0x4bb4916e, 0xdc925e01, 0x2817a092, 0xd5f240b9, 0x7a50af09, 0x938bd059, 0xa2fc1a5b, 0xc1479804, 0xd2861150, 0x69880d30, 0x5fa32c34, 0xe4f31525, 0x3cc62517, 0x3052461a, 0x14698a0d, 0x2562232c, 0x98e4f31d, 0x1a40c704, 0x8e3209c6, 0x8c904982, 0x2c926502, 0x269984a3, 0xa67138cd, 0xa08e33d1, 0x828c9049, 0xa3449266, 0xb7479a44, 0x81c65034, 0x71a68d33, 0x65824d44, 0x24933c14, 0x3cd3251a, 0x3301a60a, 0x2269a00e, 0xa86a138d, 0x1acd7354, 0xc35cd74a, 0x57364a86, 0xcdb4a1b4, 0x74286e25, 0x2a1bc173, 0xf015cdf, 0xc2d2755a, 0x85cd90a1, 0x7389286e, 0xe18b9c69, 0x82e6d050, 0xb9c85437, 0x5cc5ce52, 0xcd3b5da1, 0x5cdb0a1c, 0x388a86f8, 0x66b9c857, 0x2e6e050e, 0x9c654380, 0x1c5ce52b, 0x94384a86, 0x8b7271cc, 0xe4a860a3, 0x6a986942, 0x6c344d6])
def l_719 : Nat → Nat → Option Nat := unpackLinksF packedNum_10 packedNum_11 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_719 : dagCheckRootsF m_719 g_719 bds_719 (dagRefF 231 (dagTraceF m_719 s_719 7 f_719) l_719 0) s_719 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_719_0 : treeBlockF 0 16 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := fun _ h1 h2 => treeBlockF_at nb_719_0 h1 h2
set_option maxHeartbeats 0 in
theorem nb_719_1 : treeBlockF 16 32 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_0 (fun _ h1 h2 => treeBlockF_at nb_719_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_2 : treeBlockF 32 48 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_1 (fun _ h1 h2 => treeBlockF_at nb_719_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_3 : treeBlockF 48 64 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_2 (fun _ h1 h2 => treeBlockF_at nb_719_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_4 : treeBlockF 64 80 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_3 (fun _ h1 h2 => treeBlockF_at nb_719_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_5 : treeBlockF 80 96 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_4 (fun _ h1 h2 => treeBlockF_at nb_719_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_6 : treeBlockF 96 112 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_5 (fun _ h1 h2 => treeBlockF_at nb_719_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_7 : treeBlockF 112 128 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_6 (fun _ h1 h2 => treeBlockF_at nb_719_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_8 : treeBlockF 128 144 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_7 (fun _ h1 h2 => treeBlockF_at nb_719_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_9 : treeBlockF 144 160 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_8 (fun _ h1 h2 => treeBlockF_at nb_719_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_10 : treeBlockF 160 176 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_9 (fun _ h1 h2 => treeBlockF_at nb_719_10 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_11 : treeBlockF 176 192 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_10 (fun _ h1 h2 => treeBlockF_at nb_719_11 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_12 : treeBlockF 192 208 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_11 (fun _ h1 h2 => treeBlockF_at nb_719_12 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_13 : treeBlockF 208 224 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_12 (fun _ h1 h2 => treeBlockF_at nb_719_13 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_719_14 : treeBlockF 224 231 (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) = true := by decide +kernel
theorem nj_719_14 : ∀ k, 0 ≤ k → k < 231 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := block_join nj_719_13 (fun _ h1 h2 => treeBlockF_at nb_719_14 h1 h2)
theorem nc_719 : ∀ k, 0 ≤ k → k < 231 → (dagCheckNodeF m_719 g_719 bds_719 231 (dagTraceF m_719 s_719 7 f_719) l_719) k = true := nj_719_14
theorem lb_719 : LowerBin m_719 s_719 g_719 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_719 sub_719 gl_719 rc_719 nc_719
def m_725 : Nat := 0xcccccccccccccccc
def s_725 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_725 : Nat := 0x4040444040c444c
def bds_725 : List (Nat × List Nat × Nat × Nat) := [(m_563, s_563, 6, g_563)]
theorem kn_725 : KnownBin bds_725 := by
  intro b hb; simp only [bds_725, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_563
theorem sub_725 : ∀ b ∈ bds_725, m_725 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_725, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_725 : ∀ b ∈ bds_725, canon b.1 g_725 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_725, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_725 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_725 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_725 : dagCheckRootsF m_725 g_725 bds_725 (dagRefF 0 (dagTraceF m_725 s_725 6 f_725) l_725 0) s_725 6 = true := by decide +kernel
theorem nc_725 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_725 g_725 bds_725 0 (dagTraceF m_725 s_725 6 f_725) l_725) k = true := by omega
theorem lb_725 : LowerBin m_725 s_725 g_725 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_725 sub_725 gl_725 rc_725 nc_725
def m_727 : Nat := 0xaaaaaaaaaaaaaaaa
def s_727 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_727 : Nat := 0x20022002a002a
def bds_727 : List (Nat × List Nat × Nat × Nat) := [(m_673, s_673, 5, g_673)]
theorem kn_727 : KnownBin bds_727 := by
  intro b hb; simp only [bds_727, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_673
theorem sub_727 : ∀ b ∈ bds_727, m_727 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_727, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_727 : ∀ b ∈ bds_727, canon b.1 g_727 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_727, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_727 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_727 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_727 : dagCheckRootsF m_727 g_727 bds_727 (dagRefF 0 (dagTraceF m_727 s_727 5 f_727) l_727 0) s_727 5 = true := by decide +kernel
theorem nc_727 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_727 g_727 bds_727 0 (dagTraceF m_727 s_727 5 f_727) l_727) k = true := by omega
theorem lb_727 : LowerBin m_727 s_727 g_727 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_727 sub_727 gl_727 rc_727 nc_727
def m_728 : Nat := 0xffffffffffffffff
def s_728 : List Nat := [0x5555555555555555, 0x3333333333333333, 0xf0f0f0f0f0f0f0f, 0xff00ff00ff00ff, 0xffff0000ffff, 0xffffffff]
def g_728 : Nat := 0x15171577153f557f
def bds_728 : List (Nat × List Nat × Nat × Nat) := [(m_719, s_719, 8, g_719), (m_566, s_566, 8, g_566), (m_674, s_674, 7, g_674), (m_725, s_725, 7, g_725), (m_485, s_485, 7, g_485), (m_647, s_647, 6, g_647), (m_727, s_727, 6, g_727), (m_242, s_242, 5, g_242)]
theorem kn_728 : KnownBin bds_728 := by
  intro b hb; simp only [bds_728, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_719
  · exact lb_566
  · exact lb_674
  · exact lb_725
  · exact lb_485
  · exact lb_647
  · exact lb_727
  · exact lb_242
theorem sub_728 : ∀ b ∈ bds_728, m_728 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_728, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_728 : ∀ b ∈ bds_728, canon b.1 g_728 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_728, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4178003f, 0xae0211c0, 0x8085f010, 0x294c0525, 0x57014b60, 0x8062f80c, 0x20dc0415, 0x2b812560, 0xc0496809, 0x1267024c, 0x9bc09350, 0x7026d404, 0xab78156, 0x4a206198, 0x181a5303, 0x69ac0d3, 0xd6603ac6, 0xac0eb501, 0x4496075, 0x1308225b, 0xae0898c1, 0x8246d048, 0xa92c1237, 0x55054b20, 0xc181282c, 0x605e0c09, 0x33032630, 0x40c99c19, 0x326b064d, 0xda819378, 0x406adc0c, 0x1c128382, 0x4a0e958, 0x78402708, 0x10958201, 0x25b084ae, 0x9c22b384, 0x90da121, 0x4b00486f, 0xc2125882, 0x84a63094, 0x41542535, 0x660a4b21, 0x42d35059, 0xd4d41915, 0xb506d660, 0x41e99836, 0x81620f6d, 0x5c042368, 0x6116d022, 0x49330925, 0x4c26de0, 0xe0a97014, 0x2c990553, 0x961166d0, 0xa861330b, 0x186c4309, 0xd360d26c, 0xd8389206, 0x8ea601c8, 0xadb07530, 0x701e4923, 0x813e102, 0x16e0415f, 0xb8112562, 0x2491b090, 0x3a64254b, 0xda09d341, 0x1284ac4e, 0xa93514a6, 0x49854da8, 0x2162642c, 0x5a8f0b41, 0xa642d498, 0xb8b5ba16, 0x2f6d05d5, 0x9517d6c, 0xaa608f4c, 0x18266304, 0x2930c494, 0x7c314c86, 0x4c9bc18b, 0x52966695, 0x2d1b25a3, 0xc749d0e1, 0xe9283b8c, 0x9d0f5261, 0x3e2e07a, 0xfcb81f96, 0x6f87e9c0, 0x49fd7c3f, 0x825c1013, 0xa69434c2, 0x91189421, 0x474a28c9, 0xca92f36c, 0xd8fc9b19, 0x4aa60952, 0xa49255b6, 0x13])
def f_728 : Nat → Nat × Nat := unpackForestF packedNum_12 8 11
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xac019001, 0x421a16b0, 0x3d42fe2b, 0xb44ed41d, 0x36115f25, 0x65265062, 0xd26b2674, 0x37166f26, 0x7c17a277, 0x28007d3, 0x48628248, 0x8e08c288, 0x249118e3, 0x49629609, 0x9c39c098, 0x52a239f3, 0x5a72a70a, 0xb04ae2a9, 0xe3b95b45, 0x1c61c15b, 0xc90c81c7, 0xb2ca1c91, 0x4cf2cd2c, 0xd86d53d1, 0x3df1de1, 0x2e72e34e, 0xf01eb5e9, 0x20f20f11, 0xf20f20f, 0xf20f20f2, 0x20f20f20, 0xf20f20f, 0xf20f20f2, 0x20f20f20, 0xf20f20f, 0xf30f21f2, 0x30f30f30, 0xf30f30f, 0xf31f30f3, 0x40f40f40, 0xf40f40f, 0xf40f40f4, 0x40f40f40, 0xf40f40f, 0xf40f40f4, 0x40f40f40, 0xf40f40f, 0xf50f41f4, 0x50f50f50, 0xf50f50f, 0xf50f50f5, 0x60f51f50, 0xf60f60f, 0xf60f60f6, 0x60f60f60, 0x3f60f60f, 0xf91f90f6, 0xb0fb0fa1, 0x1fb0fb0f, 0xfc0fc0fb, 0xc0fc0fc0, 0xfc0fc0f, 0xfc0fc0fc])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4178003f, 0xae0411c0, 0x8205f030, 0xc94c1525, 0x57074b60, 0x8262f844, 0xb0dc1415, 0x2b862560, 0xc1c96835, 0x82670f4c, 0x9bc45350, 0x7136d424, 0x56b78a56, 0xcc140b8, 0x98ba5116, 0x1c964612, 0x26b194c6, 0x986eb18d, 0x1dad4395, 0x8230f56b, 0xb63e92c5, 0x90a61204, 0x29a48931, 0x65238ae2, 0xc92368e4, 0xb05c4b1b, 0x2c9324b0, 0xa511549d, 0x50272904, 0xbc38169, 0xf1f0ce56, 0xb1319306, 0x4ce5a998, 0x597a6a2e, 0x629bcc13, 0xd6e326d4, 0x94d01219, 0x190ae6a0, 0xc129b256, 0x5a7009cd, 0x9c82f110, 0x415c4c1e, 0x56200ce3, 0x8ed2b9d2, 0xc4b65e96, 0xb39935a3, 0xe280bcf6, 0xe065230a, 0x1b4f8338, 0x400de7e, 0x8b12096, 0x4c27a96d, 0x4a226343, 0x8a9acbd3, 0x551505e, 0x64cd24a3, 0x482cc8e9, 0xa2aa4a6a, 0xcc969a92, 0x26d6a4ca, 0xeda93933, 0x624808c9, 0x53232a81, 0x22e0a31b, 0x2b29b685, 0x8aa99951, 0xb378554c, 0x1595c132, 0xa4b6ac92, 0x4db2a7b5, 0x2e0acdb5, 0xe2627458, 0xb4991653, 0x1615b6d0, 0xa975332e, 0x5f6c4bc9, 0xdb03026c, 0xc0920f17, 0x30a6c5e4, 0x49213db4, 0x60638d8c, 0x19530b22, 0x3adaccdb, 0x24af2416, 0x8d09c19d, 0x557c694f, 0x159adb83, 0xa6c4acb8, 0xadb53425, 0x8d8da5c1, 0x8b52496e, 0xde965a12, 0x2646e8cc, 0xa1c53438, 0x734ace4d, 0x9ad38a5a, 0xc2940b9c, 0x38a69744, 0xcda9d535, 0x6477498e, 0x1e4123c2, 0xb498f48f, 0xba3e2647, 0xcf55b5f5, 0xea607ead, 0xda1f9343, 0xa80ad8fe, 0x91ec092, 0x4cb06956, 0x4422667e, 0xc932149, 0x374874c9, 0x9221be3f, 0x884f1089, 0x81ac4b78, 0xaa9e0f5d, 0xbfb658a4, 0x99625b6, 0x5a8b2970, 0x2352d462, 0xb498ae13, 0x2f472746, 0x11f19a0e, 0x5358834b, 0x93240944, 0x4924e922, 0x4cb841b6, 0x6e11e952, 0x84a16091, 0x2c9c254b, 0x47c976f9, 0xa662be37, 0x9a2e1329, 0x42bac02f, 0xcb2696db, 0xcd06d940, 0x89a66d30, 0x6a8247b3, 0x26cb848b, 0xd25104de, 0x2a4e1709, 0x13c9923d, 0xfa51826e, 0xdb16c1ec, 0xca12a540, 0x89325126, 0x4c1465b2, 0x52b6ca4, 0x4a58290b, 0xa6249])
def l_728 : Nat → Nat → Option Nat := unpackLinksF packedNum_13 packedNum_14 12 4 11 8 5
set_option maxHeartbeats 0 in
theorem rc_728 : dagCheckRootsF m_728 g_728 bds_728 (dagRefF 167 (dagTraceF m_728 s_728 9 f_728) l_728 0) s_728 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_728_0 : treeBlockF 0 16 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_0 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := fun _ h1 h2 => treeBlockF_at nb_728_0 h1 h2
set_option maxHeartbeats 0 in
theorem nb_728_1 : treeBlockF 16 32 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_0 (fun _ h1 h2 => treeBlockF_at nb_728_1 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_2 : treeBlockF 32 48 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_1 (fun _ h1 h2 => treeBlockF_at nb_728_2 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_3 : treeBlockF 48 64 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_2 (fun _ h1 h2 => treeBlockF_at nb_728_3 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_4 : treeBlockF 64 80 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_3 (fun _ h1 h2 => treeBlockF_at nb_728_4 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_5 : treeBlockF 80 96 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_4 (fun _ h1 h2 => treeBlockF_at nb_728_5 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_6 : treeBlockF 96 112 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_5 (fun _ h1 h2 => treeBlockF_at nb_728_6 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_7 : treeBlockF 112 128 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_6 (fun _ h1 h2 => treeBlockF_at nb_728_7 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_8 : treeBlockF 128 144 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_7 (fun _ h1 h2 => treeBlockF_at nb_728_8 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_9 : treeBlockF 144 160 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_8 (fun _ h1 h2 => treeBlockF_at nb_728_9 h1 h2)
set_option maxHeartbeats 0 in
theorem nb_728_10 : treeBlockF 160 167 (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) = true := by decide +kernel
theorem nj_728_10 : ∀ k, 0 ≤ k → k < 167 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := block_join nj_728_9 (fun _ h1 h2 => treeBlockF_at nb_728_10 h1 h2)
theorem nc_728 : ∀ k, 0 ≤ k → k < 167 → (dagCheckNodeF m_728 g_728 bds_728 167 (dagTraceF m_728 s_728 9 f_728) l_728) k = true := nj_728_10
theorem lb_728 : LowerBin m_728 s_728 g_728 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_728 sub_728 gl_728 rc_728 nc_728
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
def m_2186 : Nat := packedNum_15
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff])
def s_2186 : List Nat := [packedNum_16, packedNum_17, packedNum_18, packedNum_19, packedNum_20, packedNum_21, 0xffffffffffffffff]
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x153f557f, 0x15171577, 0x153f557f, 0x15171577])
def g_2186 : Nat := packedNum_22
def bds_2186 : List (Nat × List Nat × Nat × Nat) := [(m_728, s_728, 10, g_728)]
theorem kn_2186 : KnownBin bds_2186 := by
  intro b hb; simp only [bds_2186, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_728
theorem sub_2186 : ∀ b ∈ bds_2186, m_2186 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_2186, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2186 : ∀ b ∈ bds_2186, canon b.1 g_2186 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_2186, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def f_2186 : Nat → Nat × Nat := unpackForestF 0x0 1 1
def l_2186 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_2186 : dagCheckRootsF m_2186 g_2186 bds_2186 (dagRefF 0 (dagTraceF m_2186 s_2186 9 f_2186) l_2186 0) s_2186 9 = true := by decide +kernel
theorem nc_2186 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_2186 g_2186 bds_2186 0 (dagTraceF m_2186 s_2186 9 f_2186) l_2186) k = true := by omega
theorem lb_2186 : LowerBin m_2186 s_2186 g_2186 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_2186 sub_2186 gl_2186 rc_2186 nc_2186
theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 10 := by
  exact lb_2186
def wg : List Gate := [⟨.and, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [12, 15]⟩]
def witness : Circuit := ⟨wg, 16⟩
theorem witness_mono : PEqualNP.MetaComplexity.Monotone2 witness := by simp [PEqualNP.MetaComplexity.Monotone2, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by decide +kernel
theorem checked : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg; obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop; exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars6 rootStock rawVars6_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars6
    have hout_eq : finalW.getD C.output 0 &&& fullMask = targetTable &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 128
      · have hfm := fullMask_bit hk; simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have h1 := hC x; dsimp only at h1
        rw [sum_bits_6 k hk, rawVars6_ofFn k hk, target_bit_eq k hk] at h1
        change (C.gates.foldl stepBool (rawVars6.map (evalBit k))).getD C.output false = targetTable.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars6 hk, readBit] at h1; exact h1
      · have hfm0 : fullMask.testBit k = false := by rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask targetTable) := by
      rw [← canon_land fullMask targetTable, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := root_lb vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : witness.size = 11 := rfl
    exact ⟨witness, witness_mono, by omega, witness_eval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg; obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim
end PEqualNP.Outside.L_meta_123118_aux
theorem PEqualNP.Outside.L_meta_123118 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := PEqualNP.Outside.L_meta_123118_aux.checked
