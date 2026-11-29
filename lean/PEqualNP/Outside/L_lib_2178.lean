import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2178_proof

open Classical

noncomputable section

private abbrev V (s b l : Nat) := Fin (s * (b + l) + b + 1) × Fin (s * (b + l) + b + 1)

private abbrev site {s b l : Nat} (u : V s b l) : Prop :=
  u.1.val % (b + l) ≤ b ∨ u.2.val % (b + l) ≤ b

private abbrev adj {s b l : Nat} (u v : V s b l) : Prop :=
  site u ∧ site v ∧ Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

private abbrev legal {s b l : Nat} (f : V s b l → Fin 3) : Prop :=
  ∀ u v, adj u v → f u ≠ f v

private abbrev lift {s b l : Nat} (h : V s b l → Int) : Prop :=
  ∀ u v, adj u v → |h u - h v| = 1

private abbrev rim {s b l : Nat} (u : V s b l) : Prop :=
  let D := s * (b + l) + b
  u.1.val = 0 ∨ u.1.val = D ∨ u.2.val = 0 ∨ u.2.val = D

/-! ### Step 1: Elementary `Fin 3` Step Function & `1×1` Square Zero-Circulation -/

/-- Directed height step `±1` between two distinct colors in `Fin 3`. -/
private def cstep (a b : Fin 3) : Int :=
  if (a.val + 1) % 3 = b.val then 1 else -1

private lemma cstep_spec {a b : Fin 3} (hab : a ≠ b) :
    (cstep a b = 1 ∨ cstep a b = -1) ∧
    ((a.val : Int) + cstep a b) % 3 = (b.val : Int) ∧
    cstep b a = -cstep a b := by
  fin_cases a <;> fin_cases b <;> simp_all [cstep]

/-- Any legal 3-coloring of a `1×1` square has zero net circulation. -/
private lemma cstep_square {a b c d : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) :
    cstep a b + cstep b c + cstep c d + cstep d a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [cstep]

private lemma rim_is_site {s b l : Nat} (hl : 2 ≤ l) {u : V s b l} (hr : rim u) : site u := by
  have hp : b < b + l := by omega
  have hDmod : (s * (b + l) + b) % (b + l) = b := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
  rcases hr with h | h | h | h
  · left; rw [h, Nat.zero_mod]; exact Nat.zero_le b
  · left; rw [h, hDmod]
  · right; rw [h, Nat.zero_mod]; exact Nat.zero_le b
  · right; rw [h, hDmod]

/-! ### Step 2: Mesh Walks, Distance, Parity, and `L1` Lower Bound -/

private def IsMeshWalk {s b l : Nat} : List (V s b l) → Prop
  | u :: v :: rest => adj u v ∧ IsMeshWalk (v :: rest)
  | _ => True

private def walkDelta {s b l : Nat} (f : V s b l → Fin 3) : List (V s b l) → Int
  | u :: v :: rest => cstep (f u) (f v) + walkDelta f (v :: rest)
  | _ => 0

private lemma isMeshWalk_reverse {s b l : Nat} :
    ∀ {p : List (V s b l)}, IsMeshWalk p → IsMeshWalk p.reverse := by
  intro p
  induction p with
  | nil => intro _; trivial
  | cons a rest ih =>
    cases rest with
    | nil => intro _; trivial
    | cons c tail =>
      rintro ⟨hac, hrest⟩
      have hrev := ih hrest
      have happ : ∀ {L : List (V s b l)} {x y : V s b l},
          IsMeshWalk (L ++ [x]) → adj x y → IsMeshWalk (L ++ [x, y]) := by
        intro L x y
        induction L with
        | nil => intro _ hxy; exact ⟨hxy, trivial⟩
        | cons h t iht =>
          cases t with
          | nil => rintro ⟨hhx, _⟩ hxy; exact ⟨hhx, hxy, trivial⟩
          | cons h2 t2 => rintro ⟨hh2, hrest'⟩ hxy; exact ⟨hh2, iht hrest' hxy⟩
      have hcr : (c :: tail).reverse = tail.reverse ++ [c] := List.reverse_cons
      rw [List.reverse_cons, hcr, List.append_assoc]
      have hca : adj c a := ⟨hac.2.1, hac.1, by rw [Nat.dist_comm, Nat.dist_comm c.2.val]; exact hac.2.2⟩
      exact happ (hcr ▸ hrev) hca

private lemma isMeshWalk_append {s b l : Nat} :
    ∀ {p q : List (V s b l)} {u : V s b l},
      IsMeshWalk (p ++ [u]) → IsMeshWalk (u :: q) → IsMeshWalk (p ++ u :: q) := by
  intro p q u
  induction p with
  | nil => intro _ hq; exact hq
  | cons a rest ih =>
    cases rest with
    | nil => rintro ⟨hau, _⟩ hq; exact ⟨hau, hq⟩
    | cons c tail => rintro ⟨hac, hrest⟩ hq; exact ⟨hac, ih hrest hq⟩

private lemma walkDelta_append {s b l : Nat} (f : V s b l → Fin 3) :
    ∀ (p q : List (V s b l)) (u : V s b l),
      walkDelta f (p ++ u :: q) = walkDelta f (p ++ [u]) + walkDelta f (u :: q) := by
  intro p q u
  induction p with
  | nil => simp [walkDelta]
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkDelta]
    | cons c tail =>
      simp only [List.cons_append, walkDelta] at ih ⊢
      rw [ih, add_assoc]

private lemma mesh_connected_to_origin {s b l : Nat} {u : V s b l} (hu : site u) :
    ∃ p : List (V s b l), p.head? = some u ∧ p.getLast? = some (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
      IsMeshWalk p := by
  let D := s * (b + l) + b
  -- Walk along y = 0 from (x, 0) to (0, 0)
  have hhor : ∀ (x : Nat) (hx : x ≤ D),
      ∃ p : List (V s b l), p.head? = some (⟨x, by omega⟩, ⟨0, by omega⟩) ∧
        p.getLast? = some (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ IsMeshWalk p := by
    intro x
    induction x with
    | zero => intro _; exact ⟨[(⟨0, by omega⟩, ⟨0, by omega⟩)], rfl, rfl, trivial⟩
    | succ x' ih =>
      intro hx
      obtain ⟨p, hph, hpl, hpch⟩ := ih (by omega)
      cases p with
      | nil => simp at hph
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hph
        subst a
        have hadj : adj (⟨x' + 1, by omega⟩, (⟨0, by omega⟩ : Fin (D + 1)))
            (⟨x', by omega⟩, (⟨0, by omega⟩ : Fin (D + 1))) := by
          refine ⟨Or.inr (by simp), Or.inr (by simp), ?_⟩
          simp [Nat.dist]
        refine ⟨(⟨x' + 1, by omega⟩, ⟨0, by omega⟩) :: (⟨x', by omega⟩, ⟨0, by omega⟩) :: rest,
          rfl, ?_, ⟨hadj, hpch⟩⟩
        simpa [List.getLast?_cons_cons] using hpl
  -- Walk along x = 0 from (0, y) to (0, 0)
  have hver : ∀ (y : Nat) (hy : y ≤ D),
      ∃ p : List (V s b l), p.head? = some (⟨0, by omega⟩, ⟨y, by omega⟩) ∧
        p.getLast? = some (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ IsMeshWalk p := by
    intro y
    induction y with
    | zero => intro _; exact ⟨[(⟨0, by omega⟩, ⟨0, by omega⟩)], rfl, rfl, trivial⟩
    | succ y' ih =>
      intro hy
      obtain ⟨p, hph, hpl, hpch⟩ := ih (by omega)
      cases p with
      | nil => simp at hph
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hph
        subst a
        have hadj : adj ((⟨0, by omega⟩ : Fin (D + 1)), ⟨y' + 1, by omega⟩)
            ((⟨0, by omega⟩ : Fin (D + 1)), ⟨y', by omega⟩) := by
          refine ⟨Or.inl (by simp), Or.inl (by simp), ?_⟩
          simp [Nat.dist]
        refine ⟨(⟨0, by omega⟩, ⟨y' + 1, by omega⟩) :: (⟨0, by omega⟩, ⟨y', by omega⟩) :: rest,
          rfl, ?_, ⟨hadj, hpch⟩⟩
        simpa [List.getLast?_cons_cons] using hpl
  rcases u with ⟨⟨ux, hux⟩, ⟨uy, huy⟩⟩
  rcases hu with hxm | hym
  · -- ux % (b+l) ≤ b: walk straight down from (ux, uy) to (ux, 0), then to (0, 0)
    have hdown : ∀ (y : Nat) (hy : y ≤ D),
        ∃ p : List (V s b l), p.head? = some (⟨ux, hux⟩, ⟨y, by omega⟩) ∧
          p.getLast? = some (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ IsMeshWalk p := by
      intro y
      induction y with
      | zero => intro _; exact hhor ux (by omega)
      | succ y' ih =>
        intro hy
        obtain ⟨p, hph, hpl, hpch⟩ := ih (by omega)
        cases p with
        | nil => simp at hph
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hph
          subst a
          have hadj : adj (⟨ux, hux⟩, (⟨y' + 1, by omega⟩ : Fin (D + 1)))
              (⟨ux, hux⟩, (⟨y', by omega⟩ : Fin (D + 1))) := by
            refine ⟨Or.inl hxm, Or.inl hxm, ?_⟩
            simp [Nat.dist]
          refine ⟨(⟨ux, hux⟩, ⟨y' + 1, by omega⟩) :: (⟨ux, hux⟩, ⟨y', by omega⟩) :: rest,
            rfl, ?_, ⟨hadj, hpch⟩⟩
          simpa [List.getLast?_cons_cons] using hpl
    exact hdown uy (by omega)
  · -- uy % (b+l) ≤ b: walk straight left from (ux, uy) to (0, uy), then to (0, 0)
    have hleft : ∀ (x : Nat) (hx : x ≤ D),
        ∃ p : List (V s b l), p.head? = some (⟨x, by omega⟩, ⟨uy, huy⟩) ∧
          p.getLast? = some (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ IsMeshWalk p := by
      intro x
      induction x with
      | zero => intro _; exact hver uy (by omega)
      | succ x' ih =>
        intro hx
        obtain ⟨p, hph, hpl, hpch⟩ := ih (by omega)
        cases p with
        | nil => simp at hph
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hph
          subst a
          have hadj : adj ((⟨x' + 1, by omega⟩ : Fin (D + 1)), ⟨uy, huy⟩)
              ((⟨x', by omega⟩ : Fin (D + 1)), ⟨uy, huy⟩) := by
            refine ⟨Or.inr hym, Or.inr hym, ?_⟩
            simp [Nat.dist]
          refine ⟨(⟨x' + 1, by omega⟩, ⟨uy, huy⟩) :: (⟨x', by omega⟩, ⟨uy, huy⟩) :: rest,
            rfl, ?_, ⟨hadj, hpch⟩⟩
          simpa [List.getLast?_cons_cons] using hpl
    exact hleft ux (by omega)

private lemma mesh_connected {s b l : Nat} {u v : V s b l} (hu : site u) (hv : site v) :
    ∃ p : List (V s b l), p.head? = some u ∧ p.getLast? = some v ∧ IsMeshWalk p := by
  obtain ⟨p1, h1h, h1l, h1ch⟩ := mesh_connected_to_origin hu
  obtain ⟨p2, h2h, h2l, h2ch⟩ := mesh_connected_to_origin hv
  have hp2r_ch := isMeshWalk_reverse h2ch
  have hp2r_h : p2.reverse.head? = some (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    rw [List.head?_reverse]; exact h2l
  have hp2r_l : p2.reverse.getLast? = some v := by
    rw [List.getLast?_reverse]; exact h2h
  cases hpr : p2.reverse with
  | nil => rw [hpr] at hp2r_h; simp at hp2r_h
  | cons o t2 =>
    rw [hpr] at hp2r_h hp2r_l hp2r_ch
    simp only [List.head?_cons, Option.some.injEq] at hp2r_h
    subst o
    have hp1_ne : p1 ≠ [] := by intro h; simp [h] at h1h
    have hp1_eq : p1 = p1.dropLast ++ [(⟨0, by omega⟩, ⟨0, by omega⟩)] := by
      have hlast : p1.getLast hp1_ne = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        rw [List.getLast?_eq_some_getLast hp1_ne] at h1l
        exact Option.some.inj h1l
      rw [← hlast, List.dropLast_append_getLast hp1_ne]
    refine ⟨p1.dropLast ++ (⟨0, by omega⟩, ⟨0, by omega⟩) :: t2, ?_, ?_,
      isMeshWalk_append (hp1_eq ▸ h1ch) hp2r_ch⟩
    · cases hd : p1.dropLast with
      | nil =>
        have hp1s : p1 = [(⟨0, by omega⟩, ⟨0, by omega⟩)] := by rw [hp1_eq, hd]; rfl
        rw [hp1s] at h1h; simpa [hd] using h1h
      | cons x xs =>
        have hp1s : p1 = x :: (xs ++ [(⟨0, by omega⟩, ⟨0, by omega⟩)]) := by rw [hp1_eq, hd]; rfl
        rw [hp1s] at h1h; simpa [hd] using h1h
    · rw [List.getLast?_append_of_ne_nil p1.dropLast (List.cons_ne_nil _ _)]
      exact hp2r_l

private def mdist {s b l : Nat} (u v : V s b l) : Nat :=
  sInf { d | ∃ p : List (V s b l), p.head? = some u ∧ p.getLast? = some v ∧
    IsMeshWalk p ∧ p.length - 1 = d }

private lemma mdist_mem {s b l : Nat} {u v : V s b l} (hu : site u) (hv : site v) :
    ∃ p : List (V s b l), p.head? = some u ∧ p.getLast? = some v ∧
      IsMeshWalk p ∧ p.length - 1 = mdist u v := by
  obtain ⟨p, hh, hl, hch⟩ := mesh_connected hu hv
  exact Nat.sInf_mem (s := { d | ∃ p : List (V s b l), p.head? = some u ∧ p.getLast? = some v ∧
    IsMeshWalk p ∧ p.length - 1 = d }) ⟨p.length - 1, p, hh, hl, hch, rfl⟩

private lemma mdist_le {s b l : Nat} {u v : V s b l} {p : List (V s b l)}
    (hh : p.head? = some u) (hl : p.getLast? = some v) (hch : IsMeshWalk p) :
    mdist u v ≤ p.length - 1 :=
  Nat.sInf_le ⟨p, hh, hl, hch, rfl⟩

private lemma mdist_self {s b l : Nat} (u : V s b l) : mdist u u = 0 :=
  Nat.eq_zero_of_le_zero (mdist_le (p := [u]) rfl rfl trivial)

private lemma mdist_symm {s b l : Nat} {u v : V s b l} (hu : site u) (hv : site v) :
    mdist u v = mdist v u := by
  apply le_antisymm
  · obtain ⟨p, hh, hl, hch, hlen⟩ := mdist_mem hv hu
    have h1 := mdist_le (p := p.reverse)
      (by rw [List.head?_reverse]; exact hl)
      (by rw [List.getLast?_reverse]; exact hh)
      (isMeshWalk_reverse hch)
    rw [List.length_reverse] at h1; omega
  · obtain ⟨p, hh, hl, hch, hlen⟩ := mdist_mem hu hv
    have h1 := mdist_le (p := p.reverse)
      (by rw [List.head?_reverse]; exact hl)
      (by rw [List.getLast?_reverse]; exact hh)
      (isMeshWalk_reverse hch)
    rw [List.length_reverse] at h1; omega

private lemma mdist_adj_diff {s b l : Nat} {u w1 w2 : V s b l}
    (hu : site u) (hadj : adj w1 w2) :
    mdist u w2 ≤ mdist u w1 + 1 := by
  obtain ⟨p, hh, hl, hch, hlen⟩ := mdist_mem hu hadj.1
  have hp_ne : p ≠ [] := by intro h; simp [h] at hh
  have hp_eq : p = p.dropLast ++ [w1] := by
    have hlast : p.getLast hp_ne = w1 := by
      rw [List.getLast?_eq_some_getLast hp_ne] at hl; exact Option.some.inj hl
    rw [← hlast, List.dropLast_append_getLast hp_ne]
  let q := p.dropLast ++ [w1, w2]
  have hqh : q.head? = some u := by
    cases hd : p.dropLast with
    | nil =>
      have hps : p = [w1] := by rw [hp_eq, hd]; rfl
      rw [hps] at hh; simpa [q, hd] using hh
    | cons x xs =>
      have hps : p = x :: (xs ++ [w1]) := by rw [hp_eq, hd]; rfl
      rw [hps] at hh; simpa [q, hd] using hh
  have hql : q.getLast? = some w2 := by
    dsimp only [q]
    rw [List.getLast?_append_of_ne_nil p.dropLast (List.cons_ne_nil _ _)]
    rfl
  have hqch : IsMeshWalk q := isMeshWalk_append (hp_eq ▸ hch) ⟨hadj, trivial⟩
  have hqlen : q.length - 1 = (p.length - 1) + 1 := by
    have hplen : p.length = p.dropLast.length + 1 := by
      have := congrArg List.length hp_eq; simpa using this
    have hqlen' : q.length = p.dropLast.length + 2 := by simp [q]
    omega
  have hle := mdist_le hqh hql hqch
  omega

/-- Along any mesh walk from `u` to `v`: `L1(u, v) ≤ len`, parity matches, and `walkDelta` bounds. -/
private lemma meshWalk_props {s b l : Nat} {f : V s b l → Fin 3} (hf : legal f) :
    ∀ (p : List (V s b l)) (u v : V s b l),
      p.head? = some u → p.getLast? = some v → IsMeshWalk p →
      Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val ≤ p.length - 1 ∧
      ((p.length - 1 : Nat) : Int) % 2 = (((v.1.val + v.2.val : Nat) : Int) - (u.1.val + u.2.val : Nat)) % 2 ∧
      |walkDelta f p| ≤ (p.length - 1 : Nat) ∧
      ((f u).val + walkDelta f p) % 3 = (f v).val ∧
      walkDelta f p % 2 = ((p.length - 1 : Nat) : Int) % 2 := by
  intro p
  induction p with
  | nil => intro _ _ hh; simp at hh
  | cons a rest ih =>
    intro u v hh hl hch
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst u
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst v
      have hfu := (f a).isLt
      refine ⟨by simp, by simp, by simp [walkDelta], by simp [walkDelta]; omega, by simp [walkDelta]⟩
    | cons c tail =>
      rcases hch with ⟨hac, htail⟩
      have hl' : (c :: tail).getLast? = some v := by simpa [List.getLast?_cons_cons] using hl
      obtain ⟨hl1, hpar, hdb, hmod3, hmod2⟩ := ih c v rfl hl' htail
      have hcs := cstep_spec (hf a c hac)
      have hd_ac : Nat.dist a.1.val c.1.val + Nat.dist a.2.val c.2.val = 1 := hac.2.2
      have hlen_eq : (a :: c :: tail).length - 1 = ((c :: tail).length - 1) + 1 := by simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have ht1 : Nat.dist a.1.val v.1.val ≤ Nat.dist a.1.val c.1.val + Nat.dist c.1.val v.1.val := by
          simp only [Nat.dist]; omega
        have ht2 : Nat.dist a.2.val v.2.val ≤ Nat.dist a.2.val c.2.val + Nat.dist c.2.val v.2.val := by
          simp only [Nat.dist]; omega
        omega
      · rw [hlen_eq]
        have hstep_par : ((c.1.val + c.2.val : Nat) : Int) - (a.1.val + a.2.val : Nat) = 1 ∨
            ((c.1.val + c.2.val : Nat) : Int) - (a.1.val + a.2.val : Nat) = -1 := by
          simp only [Nat.dist] at hd_ac
          omega
        rcases hstep_par with hs1 | hs1 <;> omega
      · simp only [walkDelta]
        rw [hlen_eq]
        rcases hcs.1 with hs1 | hs1 <;> rw [hs1]
        · have h1 := abs_add_le (1 : Int) (walkDelta f (c :: tail))
          have h2 : |(1 : Int)| = 1 := by decide
          omega
        · have h1 := abs_add_le (-1 : Int) (walkDelta f (c :: tail))
          have h2 : |(-1 : Int)| = 1 := by decide
          omega
      · simp only [walkDelta]
        have hcs2 := hcs.2.1
        omega
      · simp only [walkDelta]
        rw [hlen_eq]
        rcases hcs.1 with hs1 | hs1 <;> rw [hs1] <;> omega

/-- Min-cone extension: any 1-Lipschitz parity/mod-3 boundary height on `T` extends to a full `lift`. -/
private lemma min_cone_extend {s b l : Nat} (hl : 2 ≤ l) {f : V s b l → Fin 3}
    {T : Finset (V s b l)} (hTne : T.Nonempty) (hTrim : ∀ u ∈ T, rim u)
    {h0 : V s b l → Int}
    (hmod3 : ∀ u ∈ T, h0 u % 3 = (f u).val)
    (hpar : ∀ u ∈ T, h0 u % 2 = ((u.1.val + u.2.val : Nat) : Int) % 2)
    (hlip : ∀ u ∈ T, ∀ v ∈ T, h0 v - h0 u ≤ (mdist u v : Int))
    (hf : legal f) :
    ∃ h : V s b l → Int, lift h ∧ ∀ u ∈ T, h u % 3 = (f u).val := by
  let h : V s b l → Int := fun w => T.inf' hTne (fun u => h0 u + (mdist u w : Int))
  have hh_le : ∀ u ∈ T, ∀ w, h w ≤ h0 u + (mdist u w : Int) := fun u hu w =>
    Finset.inf'_le _ hu
  have hh_ex : ∀ w, ∃ u ∈ T, h w = h0 u + (mdist u w : Int) := by
    intro w
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image T (fun u => h0 u + (mdist u w : Int)) hTne
    refine ⟨u, hu, le_antisymm (hh_le u hu w) ?_⟩
    exact Finset.le_inf' hTne _ (fun v hv => hmin v hv)
  refine ⟨h, ?_, ?_⟩
  · intro w1 w2 hadj
    -- Show |h w1 - h w2| ≤ 1
    have hle1 : h w2 ≤ h w1 + 1 := by
      obtain ⟨u, hu, hu_eq⟩ := hh_ex w1
      have h1 := hh_le u hu w2
      have hd := mdist_adj_diff (rim_is_site hl (hTrim u hu)) hadj
      omega
    have hle2 : h w1 ≤ h w2 + 1 := by
      obtain ⟨u, hu, hu_eq⟩ := hh_ex w2
      have h1 := hh_le u hu w1
      have hadj' : adj w2 w1 := ⟨hadj.2.1, hadj.1, by rw [Nat.dist_comm, Nat.dist_comm w2.2.val]; exact hadj.2.2⟩
      have hd := mdist_adj_diff (rim_is_site hl (hTrim u hu)) hadj'
      omega
    -- Show h w1 and h w2 have opposite parity!
    have hpar_w : ∀ w, site w → h w % 2 = ((w.1.val + w.2.val : Nat) : Int) % 2 := by
      intro w hw
      obtain ⟨u, hu, hu_eq⟩ := hh_ex w
      obtain ⟨p, hph, hpl, hpch, hplen⟩ := mdist_mem (rim_is_site hl (hTrim u hu)) hw
      have hp_par := (meshWalk_props hf p u w hph hpl hpch).2.1
      have hpu := hpar u hu
      rw [hu_eq, ← hplen]
      omega
    have hp1 := hpar_w w1 hadj.1
    have hp2 := hpar_w w2 hadj.2.1
    have hdiff_par : ((w1.1.val + w1.2.val : Nat) : Int) % 2 ≠ ((w2.1.val + w2.2.val : Nat) : Int) % 2 := by
      have hd := hadj.2.2
      simp only [Nat.dist] at hd
      omega
    have hne : h w1 ≠ h w2 := by omega
    rw [abs_eq (by omega : (0 : Int) ≤ 1)]
    omega
  · intro u hu
    have heq : h u = h0 u := by
      apply le_antisymm
      · have := hh_le u hu u; rw [mdist_self] at this; omega
      · obtain ⟨v, hv, hv_eq⟩ := hh_ex u
        have h1 := hlip v hv u hu
        omega
    rw [heq]
    exact hmod3 u hu

/-! ### Step 3: Two Adjacent Sides Lift Directly Along the Corner Path -/

private def r0Val (c : Fin 3) (par : Nat) : Int :=
  if c.val % 2 = par % 2 then (c.val : Int) else (c.val : Int) + 3

private lemma r0Val_props (c : Fin 3) (par : Nat) :
    r0Val c par % 3 = (c.val : Int) ∧
    r0Val c par % 2 = (par : Int) % 2 := by
  have hc := c.isLt
  dsimp only [r0Val]
  split_ifs <;> omega

private def mkV (s b l x y : Nat) : V s b l :=
  (⟨min x (s * (b + l) + b), by omega⟩, ⟨min y (s * (b + l) + b), by omega⟩)

private lemma mkV_val {s b l x y : Nat} (hx : x ≤ s * (b + l) + b) (hy : y ≤ s * (b + l) + b) :
    (mkV s b l x y).1.val = x ∧ (mkV s b l x y).2.val = y := by
  simp only [mkV]
  exact ⟨Nat.min_eq_left hx, Nat.min_eq_left hy⟩

private lemma mkV_eq {s b l : Nat} (u : V s b l) : mkV s b l u.1.val u.2.val = u := by
  have hx : u.1.val ≤ s * (b + l) + b := by omega
  have hy : u.2.val ≤ s * (b + l) + b := by omega
  exact Prod.ext (Fin.ext (Nat.min_eq_left hx)) (Fin.ext (Nat.min_eq_left hy))

private def liftPtAux {s b l : Nat} (f : V s b l → Fin 3) (pt : Nat → V s b l) : Nat → Int
  | 0 => r0Val (f (pt 0)) ((pt 0).1.val + (pt 0).2.val)
  | t + 1 => liftPtAux f pt t + cstep (f (pt t)) (f (pt (t + 1)))

private lemma adj_sides_height {s b l : Nat} (hl : 2 ≤ l)
    {f : V s b l → Fin 3} (hf : legal f)
    (a c : Nat) (ha : a = 0 ∨ a = s * (b + l) + b) (hc : c = 0 ∨ c = s * (b + l) + b) :
    ∃ h0 : V s b l → Int,
      (∀ u, (u.1.val = a ∨ u.2.val = c) → h0 u % 3 = (f u).val) ∧
      (∀ u, (u.1.val = a ∨ u.2.val = c) → h0 u % 2 = ((u.1.val + u.2.val : Nat) : Int) % 2) ∧
      ∀ u v, (u.1.val = a ∨ u.2.val = c) → (v.1.val = a ∨ v.2.val = c) →
        h0 v - h0 u ≤ (mdist u v : Int) := by
  set D := s * (b + l) + b
  let pt : Nat → V s b l := fun t =>
    if t ≤ D then
      mkV s b l a (if c = 0 then D - t else t)
    else
      mkV s b l (if a = 0 then t - D else 2 * D - t) c
  have hpt_coords : ∀ t ≤ 2 * D,
      (t ≤ D → (pt t).1.val = a ∧ (pt t).2.val = if c = 0 then D - t else t) ∧
      (D < t → (pt t).1.val = (if a = 0 then t - D else 2 * D - t) ∧ (pt t).2.val = c) := by
    intro t ht
    constructor
    · intro hle
      dsimp only [pt]
      rw [if_pos hle]
      exact mkV_val (by omega) (by split_ifs <;> omega)
    · intro hgt
      dsimp only [pt]
      rw [if_neg (by omega)]
      exact mkV_val (by split_ifs <;> omega) (by omega)
  have hpt_site : ∀ t ≤ 2 * D, site (pt t) := by
    intro t ht
    apply rim_is_site hl
    by_cases hle : t ≤ D
    · have ⟨h1, _⟩ := (hpt_coords t ht).1 hle
      dsimp only [rim]; omega
    · have ⟨_, h2⟩ := (hpt_coords t ht).2 (by omega)
      dsimp only [rim]; omega
  have hpt_adj : ∀ t < 2 * D, adj (pt t) (pt (t + 1)) := by
    intro t ht
    refine ⟨hpt_site t (by omega), hpt_site (t + 1) (by omega), ?_⟩
    by_cases h1 : t < D
    · have ⟨hx1, hy1⟩ := (hpt_coords t (by omega)).1 (by omega)
      have ⟨hx2, hy2⟩ := (hpt_coords (t + 1) (by omega)).1 (by omega)
      rw [hx1, hy1, hx2, hy2]
      rcases hc with rfl | rfl <;> simp only [Nat.dist] <;> split_ifs <;> omega
    · by_cases h2 : t = D
      · have ⟨hx1, hy1⟩ := (hpt_coords t (by omega)).1 (by omega)
        have ⟨hx2, hy2⟩ := (hpt_coords (t + 1) (by omega)).2 (by omega)
        rw [hx1, hy1, hx2, hy2]
        rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
          simp only [Nat.dist] <;> split_ifs <;> omega
      · have ⟨hx1, hy1⟩ := (hpt_coords t (by omega)).2 (by omega)
        have ⟨hx2, hy2⟩ := (hpt_coords (t + 1) (by omega)).2 (by omega)
        rw [hx1, hy1, hx2, hy2]
        rcases ha with rfl | rfl <;> simp only [Nat.dist] <;> split_ifs <;> omega
  have hlift_props : ∀ t ≤ 2 * D,
      liftPtAux f pt t % 3 = (f (pt t)).val ∧
      liftPtAux f pt t % 2 = (((pt t).1.val + (pt t).2.val : Nat) : Int) % 2 := by
    intro t
    induction t with
    | zero => intro _; exact r0Val_props _ _
    | succ t' ih =>
      intro ht
      have ⟨hm3, hm2⟩ := ih (by omega)
      have hadj := hpt_adj t' (by omega)
      have hcs := cstep_spec (hf _ _ hadj)
      simp only [liftPtAux]
      refine ⟨?_, ?_⟩
      · have hcs2 := hcs.2.1; omega
      · have hd := hadj.2.2; simp only [Nat.dist] at hd
        rcases hcs.1 with hs1 | hs1 <;> rw [hs1] <;> omega
  have hlift_lip : ∀ t1 t2, t1 ≤ 2 * D → t2 ≤ 2 * D →
      liftPtAux f pt t2 - liftPtAux f pt t1 ≤ (Nat.dist t1 t2 : Int) := by
    have hstep : ∀ t1 t2, t1 ≤ t2 → t2 ≤ 2 * D →
        |liftPtAux f pt t2 - liftPtAux f pt t1| ≤ ((t2 - t1 : Nat) : Int) := by
      intro t1 t2 h12 h2D
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (by omega)
        have hadj := hpt_adj (t1 + d) (by omega)
        have hcs := cstep_spec (hf _ _ hadj)
        have heq : liftPtAux f pt (t1 + (d + 1)) =
            liftPtAux f pt (t1 + d) + cstep (f (pt (t1 + d))) (f (pt (t1 + d + 1))) := rfl
        rw [heq]
        rcases hcs.1 with hs1 | hs1 <;> rw [hs1]
        · have h1 := abs_add_le (liftPtAux f pt (t1 + d) - liftPtAux f pt t1) 1
          have h2 : |(1 : Int)| = 1 := by decide
          have h3 : liftPtAux f pt (t1 + d) + 1 - liftPtAux f pt t1 =
              (liftPtAux f pt (t1 + d) - liftPtAux f pt t1) + 1 := by omega
          rw [h3]; omega
        · have h1 := abs_add_le (liftPtAux f pt (t1 + d) - liftPtAux f pt t1) (-1)
          have h2 : |(-1 : Int)| = 1 := by decide
          have h3 : liftPtAux f pt (t1 + d) + (-1) - liftPtAux f pt t1 =
              (liftPtAux f pt (t1 + d) - liftPtAux f pt t1) + (-1) := by omega
          rw [h3]; omega
    intro t1 t2 h1 h2
    rcases le_total t1 t2 with hle | hle
    · have := hstep t1 t2 hle h2
      have hd : Nat.dist t1 t2 = t2 - t1 := by simp [Nat.dist]; omega
      rw [hd]; have := le_abs_self (liftPtAux f pt t2 - liftPtAux f pt t1); omega
    · have := hstep t2 t1 hle h1
      have hd : Nat.dist t1 t2 = t1 - t2 := by simp [Nat.dist]; omega
      rw [hd]; have := neg_le_abs (liftPtAux f pt t1 - liftPtAux f pt t2); omega
  let pos : V s b l → Nat := fun u =>
    if u.1.val = a then (if c = 0 then D - u.2.val else u.2.val)
    else D + (if a = 0 then u.1.val else D - u.1.val)
  have hpos_spec : ∀ u : V s b l, (u.1.val = a ∨ u.2.val = c) →
      pos u ≤ 2 * D ∧ pt (pos u) = u := by
    intro u hu
    have hux : u.1.val ≤ D := by omega
    have huy : u.2.val ≤ D := by omega
    by_cases h1 : u.1.val = a
    · have hp : pos u = if c = 0 then D - u.2.val else u.2.val := if_pos h1
      have hle : pos u ≤ D := by rw [hp]; split_ifs <;> omega
      refine ⟨by omega, ?_⟩
      have ⟨hc1, hc2⟩ := (hpt_coords (pos u) (by omega)).1 hle
      apply Prod.ext (Fin.ext (by rw [hc1, h1])) (Fin.ext _)
      rw [hc2, hp]
      rcases hc with rfl | rfl <;> split_ifs <;> omega
    · have h2 : u.2.val = c := hu.resolve_left h1
      have hp : pos u = D + (if a = 0 then u.1.val else D - u.1.val) := if_neg h1
      have hgt : D < pos u := by
        rw [hp]; rcases ha with rfl | rfl <;> split_ifs <;> omega
      have hle2 : pos u ≤ 2 * D := by
        rw [hp]; rcases ha with rfl | rfl <;> split_ifs <;> omega
      refine ⟨hle2, ?_⟩
      have ⟨hc1, hc2⟩ := (hpt_coords (pos u) hle2).2 hgt
      apply Prod.ext (Fin.ext _) (Fin.ext (by rw [hc2, h2]))
      rw [hc1, hp]
      rcases ha with rfl | rfl <;> split_ifs <;> omega
  have hpos_dist : ∀ u v : V s b l, (u.1.val = a ∨ u.2.val = c) → (v.1.val = a ∨ v.2.val = c) →
      Nat.dist (pos u) (pos v) = Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val := by
    intro u v hu hv
    have hux : u.1.val ≤ D := by omega
    have huy : u.2.val ≤ D := by omega
    have hvx : v.1.val ≤ D := by omega
    have hvy : v.2.val ≤ D := by omega
    dsimp only [pos]
    by_cases hu1 : u.1.val = a <;> by_cases hv1 : v.1.val = a
    · rw [if_pos hu1, if_pos hv1]
      rcases hc with rfl | rfl <;> simp only [Nat.dist] <;> split_ifs <;> omega
    · have hv2 : v.2.val = c := hv.resolve_left hv1
      rw [if_pos hu1, if_neg hv1]
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp only [Nat.dist] <;> split_ifs <;> omega
    · have hu2 : u.2.val = c := hu.resolve_left hu1
      rw [if_neg hu1, if_pos hv1]
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;>
        simp only [Nat.dist] <;> split_ifs <;> omega
    · have hu2 : u.2.val = c := hu.resolve_left hu1
      have hv2 : v.2.val = c := hv.resolve_left hv1
      rw [if_neg hu1, if_neg hv1]
      rcases ha with rfl | rfl <;> simp only [Nat.dist] <;> split_ifs <;> omega
  refine ⟨fun u => liftPtAux f pt (pos u), ?_, ?_, ?_⟩
  · intro u hu
    have ⟨hp1, hp2⟩ := hpos_spec u hu
    have := (hlift_props (pos u) hp1).1
    rwa [hp2] at this
  · intro u hu
    have ⟨hp1, hp2⟩ := hpos_spec u hu
    have := (hlift_props (pos u) hp1).2
    rwa [hp2] at this
  · intro u v hu hv
    have ⟨hpu, _⟩ := hpos_spec u hu
    have ⟨hpv, _⟩ := hpos_spec v hv
    have h1 := hlift_lip (pos u) (pos v) hpu hpv
    rw [hpos_dist u v hu hv] at h1
    have hsu : site u := rim_is_site hl (by dsimp only [rim]; omega)
    have hsv : site v := rim_is_site hl (by dsimp only [rim]; omega)
    obtain ⟨p, hph, hpl, hpch, hplen⟩ := mdist_mem hsu hsv
    have hl1 := (meshWalk_props hf p u v hph hpl hpch).1
    have hdist_le : Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val ≤ mdist u v := by omega
    exact h1.trans (Int.ofNat_le.mpr hdist_le)

/-! ### Step 4: Strip-Lift Lemma (`span < l` Forces Zero Net `walkDelta` on Any Closed Walk!) -/

private def hrowAux {s b l : Nat} (f : V s b l → Fin 3) (y0 : Nat) : Nat → Int
  | 0 => 0
  | x + 1 =>
    let u := mkV s b l x y0
    let v := mkV s b l (x + 1) y0
    if adj u v then hrowAux f y0 x + cstep (f u) (f v) else 0

private def hupAux {s b l : Nat} (f : V s b l → Fin 3) (y0 x : Nat) : Nat → Int
  | 0 => hrowAux f y0 x
  | d + 1 => hupAux f y0 x d + cstep (f (mkV s b l x (y0 + d))) (f (mkV s b l x (y0 + d + 1)))

private def hdownAux {s b l : Nat} (f : V s b l → Fin 3) (y0 x : Nat) : Nat → Int
  | 0 => hrowAux f y0 x
  | d + 1 => hdownAux f y0 x d + cstep (f (mkV s b l x (y0 - d))) (f (mkV s b l x (y0 - (d + 1))))

private def stripH {s b l : Nat} (f : V s b l → Fin 3) (y0 : Nat) (u : V s b l) : Int :=
  if y0 ≤ u.2.val then hupAux f y0 u.1.val (u.2.val - y0)
  else hdownAux f y0 u.1.val (y0 - u.2.val)

private lemma stripH_mkV {s b l : Nat} (f : V s b l → Fin 3) (y0 x y : Nat)
    (hx : x ≤ s * (b + l) + b) (hy : y ≤ s * (b + l) + b) :
    stripH f y0 (mkV s b l x y) =
      if y0 ≤ y then hupAux f y0 x (y - y0) else hdownAux f y0 x (y0 - y) := by
  have ⟨hvx, hvy⟩ := mkV_val hx hy
  dsimp only [stripH]
  rw [hvx, hvy]

private lemma stripH_ver {s b l : Nat} {f : V s b l → Fin 3} (hf : legal f) (y0 x y : Nat)
    (hx : x ≤ s * (b + l) + b) (hy : y + 1 ≤ s * (b + l) + b)
    (hadj : adj (mkV s b l x y) (mkV s b l x (y + 1))) :
    stripH f y0 (mkV s b l x (y + 1)) - stripH f y0 (mkV s b l x y) =
      cstep (f (mkV s b l x y)) (f (mkV s b l x (y + 1))) := by
  rw [stripH_mkV f y0 x (y + 1) hx hy, stripH_mkV f y0 x y hx (by omega)]
  by_cases hge : y0 ≤ y
  · rw [if_pos (by omega : y0 ≤ y + 1), if_pos hge]
    have hd : y + 1 - y0 = (y - y0) + 1 := by omega
    rw [hd, hupAux]
    have hy1 : y0 + (y - y0) = y := by omega
    rw [hy1]; omega
  · by_cases hge1 : y0 ≤ y + 1
    · rw [if_pos hge1, if_neg hge]
      have hz : y + 1 - y0 = 0 := by omega
      have ho : y0 - y = 1 := by omega
      rw [hz, ho, hupAux, hdownAux, hdownAux]
      have hsub0 : y0 - 0 = y + 1 := by omega
      have hsub1 : y0 - 1 = y := by omega
      rw [hsub0, hsub1]
      have hcs := cstep_spec (hf _ _ hadj)
      omega
    · rw [if_neg hge1, if_neg hge]
      have hd : y0 - y = (y0 - (y + 1)) + 1 := by omega
      rw [hd, hdownAux]
      have hsub1 : y0 - (y0 - (y + 1)) = y + 1 := by omega
      have hsub2 : y0 - ((y0 - (y + 1)) + 1) = y := by omega
      rw [hsub1, hsub2]
      have hcs := cstep_spec (hf _ _ hadj)
      omega

private lemma mkV_adj_h {s b l a c : Nat} (ha : a + 1 ≤ s * (b + l) + b) (hc : c ≤ s * (b + l) + b)
    (hs1 : site (mkV s b l a c)) (hs2 : site (mkV s b l (a + 1) c)) :
    adj (mkV s b l a c) (mkV s b l (a + 1) c) := by
  have ⟨h1, h2⟩ := mkV_val (by omega : a ≤ s * (b + l) + b) hc
  have ⟨h3, h4⟩ := mkV_val ha hc
  exact ⟨hs1, hs2, by rw [h1, h2, h3, h4]; simp [Nat.dist]⟩

private lemma mkV_adj_v {s b l a c : Nat} (ha : a ≤ s * (b + l) + b) (hc : c + 1 ≤ s * (b + l) + b)
    (hs1 : site (mkV s b l a c)) (hs2 : site (mkV s b l a (c + 1))) :
    adj (mkV s b l a c) (mkV s b l a (c + 1)) := by
  have ⟨h1, h2⟩ := mkV_val ha (by omega : c ≤ s * (b + l) + b)
  have ⟨h3, h4⟩ := mkV_val ha hc
  exact ⟨hs1, hs2, by rw [h1, h2, h3, h4]; simp [Nat.dist]⟩

private lemma adj_symm {s b l : Nat} {u v : V s b l} (h : adj u v) : adj v u :=
  ⟨h.2.1, h.1, by rw [Nat.dist_comm, Nat.dist_comm v.2.val]; exact h.2.2⟩

private lemma stripH_hor_base {s b l : Nat} (f : V s b l → Fin 3) (y0 x : Nat)
    (hx : x + 1 ≤ s * (b + l) + b) (hy0 : y0 ≤ s * (b + l) + b)
    (hs1 : site (mkV s b l x y0)) (hs2 : site (mkV s b l (x + 1) y0)) :
    stripH f y0 (mkV s b l (x + 1) y0) - stripH f y0 (mkV s b l x y0) =
      cstep (f (mkV s b l x y0)) (f (mkV s b l (x + 1) y0)) := by
  rw [stripH_mkV f y0 (x + 1) y0 hx hy0, stripH_mkV f y0 x y0 (by omega) hy0]
  rw [if_pos (le_refl y0), if_pos (le_refl y0), Nat.sub_self, hupAux, hupAux, hrowAux]
  rw [if_pos (mkV_adj_h hx hy0 hs1 hs2)]; omega

private lemma stripH_hor_up {s b l : Nat} {f : V s b l → Fin 3} (hf : legal f) (y0 x d : Nat)
    (hx : x + 1 ≤ s * (b + l) + b) (hd : y0 + d ≤ s * (b + l) + b)
    (hsite : ∀ k ≤ d, site (mkV s b l x (y0 + k)) ∧ site (mkV s b l (x + 1) (y0 + k))) :
    stripH f y0 (mkV s b l (x + 1) (y0 + d)) - stripH f y0 (mkV s b l x (y0 + d)) =
      cstep (f (mkV s b l x (y0 + d))) (f (mkV s b l (x + 1) (y0 + d))) := by
  induction d with
  | zero =>
    have ⟨hs1, hs2⟩ := hsite 0 (le_refl 0)
    simpa using stripH_hor_base f y0 x hx (by omega) hs1 hs2
  | succ k ih =>
    have hprev := ih (by omega) (fun j hj => hsite j (by omega))
    have ⟨hs_bl, hs_br⟩ := hsite k (by omega)
    have ⟨hs_tl, hs_tr⟩ := hsite (k + 1) (le_refl _)
    have hsum : y0 + (k + 1) = y0 + k + 1 := by omega
    rw [hsum] at hs_tl hs_tr ⊢
    have ha_b := mkV_adj_h hx (by omega) hs_bl hs_br
    have ha_r := mkV_adj_v hx (by omega) hs_br hs_tr
    have ha_t_fwd := mkV_adj_h hx (by omega) hs_tl hs_tr
    have ha_l_fwd := mkV_adj_v (by omega) (by omega) hs_bl hs_tl
    have ha_t := adj_symm ha_t_fwd
    have ha_l := adj_symm ha_l_fwd
    have hv_l := stripH_ver hf y0 x (y0 + k) (by omega) (by omega) ha_l_fwd
    have hv_r := stripH_ver hf y0 (x + 1) (y0 + k) hx (by omega) ha_r
    have hsq := cstep_square (hf _ _ ha_b) (hf _ _ ha_r) (hf _ _ ha_t) (hf _ _ ha_l)
    have hcs_t := cstep_spec (hf _ _ ha_t)
    have hcs_l := cstep_spec (hf _ _ ha_l)
    omega

private lemma stripH_hor_down {s b l : Nat} {f : V s b l → Fin 3} (hf : legal f) (y0 x d : Nat)
    (hx : x + 1 ≤ s * (b + l) + b) (hy0 : y0 ≤ s * (b + l) + b) (hd : d ≤ y0)
    (hsite : ∀ k ≤ d, site (mkV s b l x (y0 - k)) ∧ site (mkV s b l (x + 1) (y0 - k))) :
    stripH f y0 (mkV s b l (x + 1) (y0 - d)) - stripH f y0 (mkV s b l x (y0 - d)) =
      cstep (f (mkV s b l x (y0 - d))) (f (mkV s b l (x + 1) (y0 - d))) := by
  induction d with
  | zero =>
    have ⟨hs1, hs2⟩ := hsite 0 (le_refl 0)
    simpa using stripH_hor_base f y0 x hx hy0 hs1 hs2
  | succ k ih =>
    have hprev := ih (by omega) (fun j hj => hsite j (by omega))
    have ⟨hs_bl, hs_br⟩ := hsite (k + 1) (le_refl _)
    have ⟨hs_tl, hs_tr⟩ := hsite k (by omega)
    set y1 := y0 - (k + 1)
    have hy1_le : y1 + 1 ≤ s * (b + l) + b := by omega
    have hsub : y1 + 1 = y0 - k := by omega
    have hs_tl' : site (mkV s b l x (y1 + 1)) := by rw [hsub]; exact hs_tl
    have hs_tr' : site (mkV s b l (x + 1) (y1 + 1)) := by rw [hsub]; exact hs_tr
    have ha_b := mkV_adj_h hx (by omega : y1 ≤ s * (b + l) + b) hs_bl hs_br
    have ha_r := mkV_adj_v hx hy1_le hs_br hs_tr'
    have ha_l_fwd := mkV_adj_v (by omega : x ≤ s * (b + l) + b) hy1_le hs_bl hs_tl'
    have ha_t_fwd := mkV_adj_h hx (by omega : y0 - k ≤ s * (b + l) + b) hs_tl hs_tr
    have ha_t := adj_symm ha_t_fwd
    have hv_l := stripH_ver hf y0 x y1 (by omega : x ≤ s * (b + l) + b) hy1_le ha_l_fwd
    have hv_r := stripH_ver hf y0 (x + 1) y1 hx hy1_le ha_r
    rw [hsub] at ha_r ha_l_fwd hv_l hv_r
    have ha_l := adj_symm ha_l_fwd
    have hsq := cstep_square (hf _ _ ha_b) (hf _ _ ha_r) (hf _ _ ha_t) (hf _ _ ha_l)
    have hcs_t := cstep_spec (hf _ _ ha_t)
    have hcs_l := cstep_spec (hf _ _ ha_l)
    omega

/-- If a closed mesh walk has `y`-span `< l`, its net height change `walkDelta f W = 0`. -/
private lemma closed_walk_y_span_lt_l_zero {s b l : Nat} (hl : 2 ≤ l)
    {f : V s b l → Fin 3} (hf : legal f)
    {W : List (V s b l)} {u0 : V s b l}
    (hhead : W.head? = some u0) (hlast : W.getLast? = some u0) (hch : IsMeshWalk W)
    (ymin ymax : Nat) (hspan : ymax - ymin < l) (hymax_le : ymax ≤ s * (b + l) + b)
    (hW_y : ∀ u ∈ W, ymin ≤ u.2.val ∧ u.2.val ≤ ymax) :
    walkDelta f W = 0 := by
  set D := s * (b + l) + b
  have hymin_le : ymin ≤ ymax := by
    cases W with
    | nil => simp at hhead
    | cons a _ =>
      have := hW_y a (by simp)
      omega
  let hasSolid : Prop := ∃ y : Nat, ymin ≤ y ∧ y ≤ ymax ∧ y % (b + l) ≤ b
  let y0 : Nat := if h : hasSolid then Classical.choose h else ymin
  have hy0_range : ymin ≤ y0 ∧ y0 ≤ ymax := by
    dsimp only [y0]
    split_ifs with h
    · have hs := Classical.choose_spec h; exact ⟨hs.1, hs.2.1⟩
    · exact ⟨le_refl _, hymin_le⟩
  have hstrip_site : ∀ (x y y' : Nat), x ≤ D → y ≤ D → y' ≤ D →
      ymin ≤ y → y ≤ ymax →
      site (mkV s b l x y) →
      ((y0 ≤ y' ∧ y' ≤ y) ∨ (y ≤ y' ∧ y' ≤ y0)) →
      site (mkV s b l x y') := by
    intro x y y' hx hy hy' hy1 hy2 hsite hbet
    have ⟨hvx, hvy⟩ := mkV_val hx hy
    have ⟨hvx', hvy'⟩ := mkV_val hx hy'
    rcases hsite with hxm | hym
    · left; rw [hvx', ← hvx]; exact hxm
    · right
      rw [hvy] at hym
      rw [hvy']
      have hsol : hasSolid := ⟨y, hy1, hy2, hym⟩
      have hy0m : y0 % (b + l) ≤ b := by
        dsimp only [y0]
        rw [dif_pos hsol]
        exact (Classical.choose_spec hsol).2.2
      by_contra hgt
      push Not at hgt
      have hdiv_eq : y' / (b + l) * (b + l) + y' % (b + l) = y' := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod y' (b + l)
      have hmod_lt : y' % (b + l) < b + l := Nat.mod_lt y' (by omega)
      have hle_left : ∀ z, z % (b + l) ≤ b → z ≤ y' → z ≤ y' / (b + l) * (b + l) + b := by
        intro z hzm hzy
        have hdiv : z / (b + l) ≤ y' / (b + l) := Nat.div_le_div_right hzy
        have hz_eq : z / (b + l) * (b + l) + z % (b + l) = z := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod z (b + l)
        have hmul : z / (b + l) * (b + l) ≤ y' / (b + l) * (b + l) := Nat.mul_le_mul_right (b + l) hdiv
        omega
      have hge_right : ∀ z, z % (b + l) ≤ b → y' ≤ z → (y' / (b + l) + 1) * (b + l) ≤ z := by
        intro z hzm hyz
        have hdiv_ge : y' / (b + l) ≤ z / (b + l) := Nat.div_le_div_right hyz
        have hz_eq : z / (b + l) * (b + l) + z % (b + l) = z := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod z (b + l)
        by_cases heq : z / (b + l) = y' / (b + l)
        · rw [heq] at hz_eq; omega
        · have hge1 : y' / (b + l) + 1 ≤ z / (b + l) := by omega
          have hmul : (y' / (b + l) + 1) * (b + l) ≤ z / (b + l) * (b + l) :=
            Nat.mul_le_mul_right (b + l) hge1
          omega
      rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hl1 := hle_left y0 hy0m h1
        have hr1 := hge_right y hym h2
        rw [Nat.add_mul, one_mul] at hr1
        omega
      · have hl1 := hle_left y hym h1
        have hr1 := hge_right y0 hy0m h2
        rw [Nat.add_mul, one_mul] at hr1
        omega
  let hS := stripH f y0
  have hS_hor : ∀ (x y : Nat), x + 1 ≤ D → ymin ≤ y → y ≤ ymax →
      adj (mkV s b l x y) (mkV s b l (x + 1) y) →
      hS (mkV s b l (x + 1) y) - hS (mkV s b l x y) =
        cstep (f (mkV s b l x y)) (f (mkV s b l (x + 1) y)) := by
    intro x y hx hy1 hy2 hadj
    rcases le_total y0 y with hge | hle
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      exact stripH_hor_up hf y0 x d hx (by omega) (fun k hk =>
        ⟨hstrip_site x (y0 + d) (y0 + k) (by omega) (by omega) (by omega) hy1 hy2 hadj.1 (Or.inl ⟨by omega, by omega⟩),
         hstrip_site (x + 1) (y0 + d) (y0 + k) hx (by omega) (by omega) hy1 hy2 hadj.2.1 (Or.inl ⟨by omega, by omega⟩)⟩)
    · obtain ⟨d, hy0_eq⟩ := Nat.exists_eq_add_of_le hle
      have hres := stripH_hor_down hf y0 x d hx (by omega) (by omega) (fun k hk =>
        ⟨hstrip_site x y (y0 - k) (by omega) (by omega) (by omega) hy1 hy2 hadj.1 (Or.inr ⟨by omega, by omega⟩),
         hstrip_site (x + 1) y (y0 - k) hx (by omega) (by omega) hy1 hy2 hadj.2.1 (Or.inr ⟨by omega, by omega⟩)⟩)
      have hy_eq : y0 - d = y := by omega
      rwa [hy_eq] at hres
  have hS_step : ∀ u v : V s b l, adj u v →
      ymin ≤ u.2.val → u.2.val ≤ ymax → ymin ≤ v.2.val → v.2.val ≤ ymax →
      hS v - hS u = cstep (f u) (f v) := by
    intro u v hadj hu1 hu2 hv1 hv2
    have hux : u.1.val ≤ D := by omega
    have huy : u.2.val ≤ D := by omega
    have hvx : v.1.val ≤ D := by omega
    have hvy : v.2.val ≤ D := by omega
    have hd := hadj.2.2
    have hcases : (v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val) ∨
        (u.1.val = v.1.val + 1 ∧ v.2.val = u.2.val) ∨
        (v.1.val = u.1.val ∧ v.2.val = u.2.val + 1) ∨
        (v.1.val = u.1.val ∧ u.2.val = v.2.val + 1) := by
      simp only [Nat.dist] at hd; omega
    have hu_mk := mkV_eq u
    have hv_mk := mkV_eq v
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [← hu_mk, ← hv_mk, hx, hy] at hadj ⊢
      exact hS_hor u.1.val u.2.val (by omega) hu1 hu2 hadj
    · rw [← hu_mk, ← hv_mk, hx, hy] at hadj ⊢
      have h1 := hS_hor v.1.val u.2.val (by omega) hu1 hu2 (adj_symm hadj)
      have hcs := cstep_spec (hf _ _ hadj)
      omega
    · rw [← hu_mk, ← hv_mk, hx, hy] at hadj ⊢
      exact stripH_ver hf y0 u.1.val u.2.val hux (by omega) hadj
    · rw [← hu_mk, ← hv_mk, hx, hy] at hadj ⊢
      dsimp only [hS]
      have h1 := stripH_ver hf y0 u.1.val v.2.val hux (by omega) (adj_symm hadj)
      have hcs := cstep_spec (hf _ _ hadj)
      omega
  -- Telescope walkDelta f W = hS (last) - hS (head) = hS u0 - hS u0 = 0!
  have htel : ∀ (L : List (V s b l)) (a z : V s b l),
      L.head? = some a → L.getLast? = some z → IsMeshWalk L →
      (∀ w ∈ L, ymin ≤ w.2.val ∧ w.2.val ≤ ymax) →
      walkDelta f L = hS z - hS a := by
    intro L
    induction L with
    | nil => intro _ _ hh; simp at hh
    | cons x rest ih =>
      intro a z hh hl hch hL
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst z
        simp [walkDelta]
      | cons y tail =>
        have hl' : (y :: tail).getLast? = some z := by simpa [List.getLast?_cons_cons] using hl
        have hrest := ih y z rfl hl' hch.2 (fun w hw => hL w (by simp [hw]))
        have hx := hL x (by simp)
        have hy := hL y (by simp)
        have hs := hS_step x y hch.1 hx.1 hx.2 hy.1 hy.2
        simp only [walkDelta]
        omega
  have := htel W u0 u0 hhead hlast hch hW_y
  omega

/-- By coordinate swap symmetry, `x`-span `< l` also forces `walkDelta f W = 0`. -/
private lemma closed_walk_x_span_lt_l_zero {s b l : Nat} (hl : 2 ≤ l)
    {f : V s b l → Fin 3} (hf : legal f)
    {W : List (V s b l)} {u0 : V s b l}
    (hhead : W.head? = some u0) (hlast : W.getLast? = some u0) (hch : IsMeshWalk W)
    (xmin xmax : Nat) (hspan : xmax - xmin < l) (hxmax_le : xmax ≤ s * (b + l) + b)
    (hW_x : ∀ u ∈ W, xmin ≤ u.1.val ∧ u.1.val ≤ xmax) :
    walkDelta f W = 0 := by
  let sw : V s b l → V s b l := fun u => (u.2, u.1)
  let f' : V s b l → Fin 3 := fun u => f (sw u)
  have hf' : legal f' := by
    intro u v hadj
    apply hf (sw u) (sw v)
    refine ⟨hadj.1.symm, hadj.2.1.symm, by rw [add_comm]; exact hadj.2.2⟩
  let W' : List (V s b l) := W.map sw
  have hhead' : W'.head? = some (sw u0) := by
    simp only [W', List.head?_map, hhead, Option.map_some]
  have hlast' : W'.getLast? = some (sw u0) := by
    simp only [W', List.getLast?_map, hlast, Option.map_some]
  have hch' : IsMeshWalk W' := by
    clear hhead hlast hhead' hlast' hW_x
    induction W with
    | nil => trivial
    | cons a rest ih =>
      cases rest with
      | nil => trivial
      | cons c tail =>
        refine ⟨⟨hch.1.1.symm, hch.1.2.1.symm, by rw [add_comm]; exact hch.1.2.2⟩, ih hch.2⟩
  have hW'_y : ∀ u ∈ W', xmin ≤ u.2.val ∧ u.2.val ≤ xmax := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    exact hW_x v hv
  have hdelta : walkDelta f' W' = walkDelta f W := by
    clear hhead hlast hch hW_x hhead' hlast' hch' hW'_y
    induction W with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons c tail =>
        simp only [W', List.map_cons, walkDelta, f', sw] at ih ⊢
        rw [ih]
  rw [← hdelta]
  exact closed_walk_y_span_lt_l_zero hl hf' hhead' hlast' hch' xmin xmax hspan hxmax_le hW'_y

/-! ### Step 5: Closed Grid Walk Length Lower Bound `2 * Δx + 2 * Δy ≤ length` -/

private def hSteps {s b l : Nat} : List (V s b l) → Nat
  | u :: v :: rest => Nat.dist u.1.val v.1.val + hSteps (v :: rest)
  | _ => 0

private def vSteps {s b l : Nat} : List (V s b l) → Nat
  | u :: v :: rest => Nat.dist u.2.val v.2.val + vSteps (v :: rest)
  | _ => 0

private lemma closed_walk_length_ge_spans {s b l : Nat}
    {W : List (V s b l)} {u0 : V s b l}
    (hhead : W.head? = some u0) (hlast : W.getLast? = some u0) (hch : IsMeshWalk W)
    {ux1 ux2 uy1 uy2 : V s b l}
    (hx1 : ux1 ∈ W) (hx2 : ux2 ∈ W) (hy1 : uy1 ∈ W) (hy2 : uy2 ∈ W) :
    2 * Nat.dist ux1.1.val ux2.1.val + 2 * Nat.dist uy1.2.val uy2.2.val ≤ W.length - 1 := by
  have hsum_len : ∀ L : List (V s b l), IsMeshWalk L → hSteps L + vSteps L = L.length - 1 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a rest ih =>
      cases rest with
      | nil => intro _; rfl
      | cons c tail =>
        rintro ⟨hac, htail⟩
        have ih' := ih htail
        have hd := hac.2.2
        simp only [hSteps, vSteps]
        have hlen : (a :: c :: tail).length - 1 = ((c :: tail).length - 1) + 1 := by simp
        omega
  have hsteps_append : ∀ (p q : List (V s b l)) (u : V s b l),
      hSteps (p ++ u :: q) = hSteps (p ++ [u]) + hSteps (u :: q) ∧
      vSteps (p ++ u :: q) = vSteps (p ++ [u]) + vSteps (u :: q) := by
    intro p q u
    induction p with
    | nil => simp [hSteps, vSteps]
    | cons a rest ih =>
      cases rest with
      | nil => simp [hSteps, vSteps]
      | cons c tail =>
        have ⟨ih1, ih2⟩ := ih
        simp only [List.cons_append, hSteps, vSteps] at ih1 ih2 ⊢
        omega
  have hdist_le : ∀ (L : List (V s b l)) (a z : V s b l),
      L.head? = some a → L.getLast? = some z →
      Nat.dist a.1.val z.1.val ≤ hSteps L ∧ Nat.dist a.2.val z.2.val ≤ vSteps L := by
    intro L
    induction L with
    | nil => intro _ _ hh; simp at hh
    | cons x rest ih =>
      intro a z hh hl
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        subst z; simp [hSteps, vSteps]
      | cons y tail =>
        have hl' : (y :: tail).getLast? = some z := by simpa [List.getLast?_cons_cons] using hl
        have ⟨h1, h2⟩ := ih y z rfl hl'
        have ht1 : Nat.dist x.1.val z.1.val ≤ Nat.dist x.1.val y.1.val + Nat.dist y.1.val z.1.val := by
          simp only [Nat.dist]; omega
        have ht2 : Nat.dist x.2.val z.2.val ≤ Nat.dist x.2.val y.2.val + Nat.dist y.2.val z.2.val := by
          simp only [Nat.dist]; omega
        simp only [hSteps, vSteps]
        omega
  have hpair_x : ∀ a b : V s b l, a ∈ W → b ∈ W → 2 * Nat.dist a.1.val b.1.val ≤ hSteps W := by
    intro a b ha hb
    obtain ⟨l1, l2, hW1⟩ := List.append_of_mem ha
    have hsplit_a : hSteps W = hSteps (l1 ++ [a]) + hSteps (a :: l2) := by
      rw [hW1]; exact (hsteps_append l1 l2 a).1
    have h1h : (l1 ++ [a]).head? = some u0 := by
      rw [← hhead, hW1]; cases l1 <;> simp
    have h2l : (a :: l2).getLast? = some u0 := by
      rw [← hlast, hW1, List.getLast?_append_of_ne_nil l1 (List.cons_ne_nil _ _)]
    have hb' : b ∈ l1 ∨ b ∈ a :: l2 := by
      rw [hW1, List.mem_append] at hb; exact hb
    rcases hb' with hbl1 | hbl2
    · obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hbl1
      have hsp1 : hSteps ((m1 ++ b :: m2) ++ [a]) =
          hSteps (m1 ++ [b]) + hSteps (b :: (m2 ++ [a])) := by
        have hcat : (m1 ++ b :: m2) ++ [a] = m1 ++ b :: (m2 ++ [a]) := by simp [List.append_assoc]
        rw [hcat]; exact (hsteps_append m1 (m2 ++ [a]) b).1
      have hd1 := (hdist_le (m1 ++ [b]) u0 b (by rw [← h1h]; cases m1 <;> simp) (by simp)).1
      have hd2 := (hdist_le (b :: (m2 ++ [a])) b a rfl (by
        rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil m2 (by simp)]; rfl)).1
      have hd3 := (hdist_le (a :: l2) a u0 rfl h2l).1
      have htri : Nat.dist a.1.val b.1.val ≤ Nat.dist a.1.val u0.1.val + Nat.dist u0.1.val b.1.val := by
        simp only [Nat.dist]; omega
      rw [Nat.dist_comm b.1.val a.1.val] at hd2
      omega
    · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hbl2
      have hsp2 : hSteps (a :: l2) = hSteps (m1 ++ [b]) + hSteps (b :: m2) := by
        rw [hm]; exact (hsteps_append m1 m2 b).1
      have hd1 := (hdist_le (l1 ++ [a]) u0 a h1h (by simp)).1
      have hd2 := (hdist_le (m1 ++ [b]) a b (by
        cases m1 with
        | nil => simp at hm; simp [hm.1]
        | cons z zs => simp at hm; simp [hm.1]) (by simp)).1
      have hd3 := (hdist_le (b :: m2) b u0 rfl (by rw [← h2l, hm, List.getLast?_append_of_ne_nil m1 (List.cons_ne_nil _ _)])).1
      have htri : Nat.dist a.1.val b.1.val ≤ Nat.dist u0.1.val a.1.val + Nat.dist b.1.val u0.1.val := by
        simp only [Nat.dist]; omega
      omega
  have hpair_y : ∀ a b : V s b l, a ∈ W → b ∈ W → 2 * Nat.dist a.2.val b.2.val ≤ vSteps W := by
    intro a b ha hb
    obtain ⟨l1, l2, hW1⟩ := List.append_of_mem ha
    have hsplit_a : vSteps W = vSteps (l1 ++ [a]) + vSteps (a :: l2) := by
      rw [hW1]; exact (hsteps_append l1 l2 a).2
    have h1h : (l1 ++ [a]).head? = some u0 := by
      rw [← hhead, hW1]; cases l1 <;> simp
    have h2l : (a :: l2).getLast? = some u0 := by
      rw [← hlast, hW1, List.getLast?_append_of_ne_nil l1 (List.cons_ne_nil _ _)]
    have hb' : b ∈ l1 ∨ b ∈ a :: l2 := by
      rw [hW1, List.mem_append] at hb; exact hb
    rcases hb' with hbl1 | hbl2
    · obtain ⟨m1, m2, rfl⟩ := List.append_of_mem hbl1
      have hsp1 : vSteps ((m1 ++ b :: m2) ++ [a]) =
          vSteps (m1 ++ [b]) + vSteps (b :: (m2 ++ [a])) := by
        have hcat : (m1 ++ b :: m2) ++ [a] = m1 ++ b :: (m2 ++ [a]) := by simp [List.append_assoc]
        rw [hcat]; exact (hsteps_append m1 (m2 ++ [a]) b).2
      have hd1 := (hdist_le (m1 ++ [b]) u0 b (by rw [← h1h]; cases m1 <;> simp) (by simp)).2
      have hd2 := (hdist_le (b :: (m2 ++ [a])) b a rfl (by
        rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil m2 (by simp)]; rfl)).2
      have hd3 := (hdist_le (a :: l2) a u0 rfl h2l).2
      have htri : Nat.dist a.2.val b.2.val ≤ Nat.dist a.2.val u0.2.val + Nat.dist u0.2.val b.2.val := by
        simp only [Nat.dist]; omega
      rw [Nat.dist_comm b.2.val a.2.val] at hd2
      omega
    · obtain ⟨m1, m2, hm⟩ := List.append_of_mem hbl2
      have hsp2 : vSteps (a :: l2) = vSteps (m1 ++ [b]) + vSteps (b :: m2) := by
        rw [hm]; exact (hsteps_append m1 m2 b).2
      have hd1 := (hdist_le (l1 ++ [a]) u0 a h1h (by simp)).2
      have hd2 := (hdist_le (m1 ++ [b]) a b (by
        cases m1 with
        | nil => simp at hm; simp [hm.1]
        | cons z zs => simp at hm; simp [hm.1]) (by simp)).2
      have hd3 := (hdist_le (b :: m2) b u0 rfl (by rw [← h2l, hm, List.getLast?_append_of_ne_nil m1 (List.cons_ne_nil _ _)])).2
      have htri : Nat.dist a.2.val b.2.val ≤ Nat.dist u0.2.val a.2.val + Nat.dist b.2.val u0.2.val := by
        simp only [Nat.dist]; omega
      omega
  have h1 := hpair_x ux1 ux2 hx1 hx2
  have h2 := hpair_y uy1 uy2 hy1 hy2
  have h3 := hsum_len W hch
  omega

/-! ### Step 6: Complete-Graph Bellman-Ford on `T` -/

private def cycWeight {α : Type*} (wt : α → α → Int) : List α → Int
  | u :: v :: rest => wt u v + cycWeight wt (v :: rest)
  | _ => 0

private lemma cycWeight_append {α : Type*} (wt : α → α → Int) :
    ∀ (p q : List α) (u : α),
      cycWeight wt (p ++ u :: q) = cycWeight wt (p ++ [u]) + cycWeight wt (u :: q) := by
  intro p q u
  induction p with
  | nil => simp [cycWeight]
  | cons a rest ih =>
    cases rest with
    | nil => simp [cycWeight]
    | cons c tail =>
      simp only [List.cons_append, cycWeight] at ih ⊢
      rw [ih, add_assoc]

private def bfDP {α : Type*} (T : Finset α) (hTne : T.Nonempty) (wt : α → α → Int) (s0 : α) : Nat → α → Int
  | 0, v => wt s0 v
  | m + 1, v => min (bfDP T hTne wt s0 m v) (T.inf' hTne (fun u => bfDP T hTne wt s0 m u + wt u v))

/-- Either `∃ q : α → Int` with `q v - q u ≤ wt u v` on `T`, or there is a simple negative cycle in `T`. -/
private lemma bellman_ford_complete {α : Type*} (T : Finset α) (hTne : T.Nonempty)
    (wt : α → α → Int) (hzero : ∀ u ∈ T, wt u u = 0) :
    (∃ q : α → Int, ∀ u ∈ T, ∀ v ∈ T, q v - q u ≤ wt u v) ∨
    ∃ C : List α, ∃ u0 ∈ T, C.head? = some u0 ∧ C.getLast? = some u0 ∧
      C.length ≥ 2 ∧ C.tail.Nodup ∧ (∀ v ∈ C, v ∈ T) ∧ cycWeight wt C < 0 := by
  have ⟨s0, hs0⟩ := hTne
  let dp := bfDP T hTne wt s0
  have hdp_step : ∀ m, ∀ u ∈ T, ∀ v, dp (m + 1) v ≤ dp m u + wt u v := by
    intro m u hu v
    exact (min_le_right _ _).trans (Finset.inf'_le _ hu)
  have hdp_mono : ∀ m v, dp (m + 1) v ≤ dp m v := fun m v => min_le_left _ _
  have hdp_walk_le : ∀ m (P : List α) (v : α),
      P.head? = some s0 → P.getLast? = some v → (∀ x ∈ P, x ∈ T) →
      2 ≤ P.length → P.length ≤ m + 2 → dp m v ≤ cycWeight wt P := by
    intro m
    induction m with
    | zero =>
      intro P v hh hl _ hlen1 hlen2
      cases P with
      | nil => simp at hlen1
      | cons a rest =>
        cases rest with
        | nil => simp at hlen1
        | cons b tail =>
          cases tail with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
            subst a; subst b
            simp [dp, bfDP, cycWeight]
          | cons _ _ => simp at hlen2
    | succ m' ih =>
      intro P v hh hl hmem hlen1 hlen2
      by_cases hshort : P.length ≤ m' + 2
      · exact (hdp_mono m' v).trans (ih P v hh hl hmem hlen1 hshort)
      · -- P has length m' + 3 ≥ 3; peel off last edge u → v
        have hP_ne : P ≠ [] := by intro h; simp [h] at hlen1
        cases hr : P.reverse with
        | nil => have := List.reverse_eq_nil_iff.mp hr; exact (hP_ne this).elim
        | cons v' rest =>
          cases rest with
          | nil =>
            have := congrArg List.length hr; simp at this; omega
          | cons u tail =>
            have hv' : v' = v := by
              have h1 : P.reverse.head? = P.getLast? := List.head?_reverse
              rw [hr] at h1; exact Option.some.inj (h1.trans hl)
            subst v'
            let pref := (u :: tail).reverse
            have hP_eq : P = pref ++ [v] := by
              have := congrArg List.reverse hr; simpa [pref, List.reverse_cons] using this
            have hpref_ne : pref ≠ [] := by simp [pref]
            have hpref_h : pref.head? = some s0 := by
              cases hpf : pref with
              | nil => exact (hpref_ne hpf).elim
              | cons x xs => rw [← hh, hP_eq, hpf]; rfl
            have hpref_l : pref.getLast? = some u := by simp [pref]
            have hpref_mem : ∀ x ∈ pref, x ∈ T := fun x hx =>
              hmem x (by rw [hP_eq]; exact List.mem_append_left _ hx)
            have huT : u ∈ T := hpref_mem u (by simp [pref])
            have hpref_len1 : 2 ≤ pref.length := by
              have := congrArg List.length hP_eq; simp at this; omega
            have hpref_len2 : pref.length ≤ m' + 2 := by
              have := congrArg List.length hP_eq; simp at this; omega
            have hih := ih pref u hpref_h hpref_l hpref_mem hpref_len1 hpref_len2
            have hw_split : cycWeight wt P = cycWeight wt pref + wt u v := by
              have hpref_split : pref = pref.dropLast ++ [u] := by
                have hgl : pref.getLast hpref_ne = u := by
                  rw [List.getLast?_eq_some_getLast hpref_ne] at hpref_l; exact Option.some.inj hpref_l
                rw [← hgl, List.dropLast_append_getLast hpref_ne]
              have hP2 : P = pref.dropLast ++ u :: [v] := by
                calc P = pref ++ [v] := hP_eq
                  _ = (pref.dropLast ++ [u]) ++ [v] := congrArg (· ++ [v]) hpref_split
                  _ = pref.dropLast ++ u :: [v] := by simp [List.append_assoc]
              rw [hP2, cycWeight_append, ← hpref_split]; simp [cycWeight]
            have hst := hdp_step m' u huT v
            omega
  have hdp_realize : ∀ m v, v ∈ T → ∃ P : List α,
      P.head? = some s0 ∧ P.getLast? = some v ∧ (∀ x ∈ P, x ∈ T) ∧
      2 ≤ P.length ∧ P.length ≤ m + 2 ∧ cycWeight wt P = dp m v := by
    intro m
    induction m with
    | zero =>
      intro v hv
      refine ⟨[s0, v], rfl, rfl, fun x hx => ?_, by simp, by simp, by simp [dp, bfDP, cycWeight]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    | succ m' ih =>
      intro v hv
      by_cases hle : dp m' v ≤ T.inf' hTne (fun u => dp m' u + wt u v)
      · obtain ⟨P, hh, hl, hmem, h1, h2, hw⟩ := ih v hv
        refine ⟨P, hh, hl, hmem, h1, by omega, ?_⟩
        change cycWeight wt P = min (dp m' v) _
        rw [min_eq_left hle, hw]
      · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image T (fun u => dp m' u + wt u v) hTne
        have hinf_eq : T.inf' hTne (fun u => dp m' u + wt u v) = dp m' u + wt u v :=
          le_antisymm (Finset.inf'_le _ hu) (Finset.le_inf' hTne _ (fun w hw => hmin w hw))
        obtain ⟨P, hh, hl, hmem, h1, h2, hw⟩ := ih u hu
        have hP_ne : P ≠ [] := by intro h; simp [h] at h1
        have hP_split : P = P.dropLast ++ [u] := by
          have hgl : P.getLast hP_ne = u := by
            rw [List.getLast?_eq_some_getLast hP_ne] at hl; exact Option.some.inj hl
          rw [← hgl, List.dropLast_append_getLast hP_ne]
        let P' := P ++ [v]
        refine ⟨P', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases hP : P with
          | nil => exact (hP_ne hP).elim
          | cons x xs => dsimp only [P']; rw [← hh, hP]; rfl
        · simp [P']
        · intro x hx
          simp only [P', List.mem_append, List.mem_singleton] at hx
          rcases hx with h | rfl
          · exact hmem x h
          · exact hv
        · simp [P']; omega
        · simp [P']; omega
        · have hP2 : P' = P.dropLast ++ u :: [v] := by
            calc P' = P ++ [v] := rfl
              _ = (P.dropLast ++ [u]) ++ [v] := congrArg (· ++ [v]) hP_split
              _ = P.dropLast ++ u :: [v] := by simp [List.append_assoc]
          rw [hP2, cycWeight_append, ← hP_split, hw]
          simp only [cycWeight, add_zero]
          change dp m' u + wt u v = min (dp m' v) _
          rw [min_eq_right (le_of_not_ge hle), hinf_eq]
  -- Check if dp stabilizes at m = T.card!
  by_cases hstab : ∀ v ∈ T, dp T.card v = dp (T.card - 1) v
  · left
    refine ⟨dp (T.card - 1), fun u hu v hv => ?_⟩
    have h1 := hdp_step (T.card - 1) u hu v
    have h2 : T.card - 1 + 1 = T.card := by have := hTne.card_pos; omega
    rw [h2, hstab v hv] at h1
    omega
  · right
    push Not at hstab
    obtain ⟨v, hv, hne⟩ := hstab
    have hlt : dp T.card v < dp (T.card - 1) v := by
      have := hdp_mono (T.card - 1) v
      have h2 : T.card - 1 + 1 = T.card := by have := hTne.card_pos; omega
      rw [h2] at this; omega
    -- First find SOME nonempty negative cycle in T
    have hex_neg : ∃ C : List α, ∃ u0 ∈ T, C.head? = some u0 ∧ C.getLast? = some u0 ∧
        C.length ≥ 2 ∧ (∀ x ∈ C, x ∈ T) ∧ cycWeight wt C < 0 := by
      obtain ⟨P, hh, hl, hmem, h1, h2, hw⟩ := hdp_realize T.card v hv
      have hlen_exact : P.length = T.card + 2 := by
        by_contra hne_len
        have hle_prev : P.length ≤ (T.card - 1) + 2 := by have := hTne.card_pos; omega
        have := hdp_walk_le (T.card - 1) P v hh hl hmem h1 hle_prev
        omega
      -- Since P.length = T.card + 2 > T.card, P is NOT Nodup!
      have hnot_nd : ¬ P.Nodup := by
        intro hnd
        have hsub : P.toFinset ⊆ T := fun x hx => hmem x (List.mem_toFinset.mp hx)
        have hc := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnd] at hc
        omega
      -- Extract a duplicate: P = p1 ++ x :: p2 ++ x :: p3
      have hdup : ∃ p1 p2 p3 : List α, ∃ x : α, P = p1 ++ x :: p2 ++ x :: p3 := by
        clear hh hl hmem h1 h2 hw hlen_exact
        induction P with
        | nil => exact (hnot_nd List.nodup_nil).elim
        | cons a rest ihr =>
          rw [List.nodup_cons] at hnot_nd
          push Not at hnot_nd
          by_cases ha : a ∈ rest
          · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
            exact ⟨[], l1, l2, a, by simp⟩
          · obtain ⟨p1, p2, p3, x, hx⟩ := ihr (hnot_nd ha)
            exact ⟨a :: p1, p2, p3, x, by simp [hx]⟩
      rcases hdup with ⟨p1, p2, p3, x, hP_eq⟩
      let C := x :: p2 ++ [x]
      let Q := p1 ++ x :: p3
      have hsplit_w : cycWeight wt P = cycWeight wt Q + cycWeight wt C := by
        have hP1 : P = p1 ++ x :: (p2 ++ x :: p3) := by simp [hP_eq, List.append_assoc]
        have hP2 : x :: (p2 ++ x :: p3) = (x :: p2) ++ x :: p3 := rfl
        have hw1 := cycWeight_append wt p1 (p2 ++ x :: p3) x
        have hw2 := cycWeight_append wt (x :: p2) p3 x
        have hw3 := cycWeight_append wt p1 p3 x
        rw [hP1, hw1, hP2, hw2]
        dsimp only [Q, C]; rw [hw3]; omega
      have hxT : x ∈ T := hmem x (by rw [hP_eq]; simp)
      have hC_mem : ∀ y ∈ C, y ∈ T := fun y hy => by
        apply hmem y
        rw [hP_eq]
        simp only [C, List.mem_cons, List.mem_append] at hy ⊢
        tauto
      have hC_last : C.getLast? = some x := by
        dsimp only [C]
        rw [List.getLast?_append_of_ne_nil (x :: p2) (by simp)]
        rfl
      have hC_neg : cycWeight wt C < 0 := by
        by_cases hQ_short : Q.length = 1
        · have hp1 : p1 = [] := List.eq_nil_of_length_eq_zero (by simp [Q] at hQ_short; omega)
          have hp3 : p3 = [] := List.eq_nil_of_length_eq_zero (by simp [Q] at hQ_short; omega)
          subst hp1; subst hp3
          have hs0x : s0 = x := by rw [hP_eq] at hh; exact (Option.some.inj hh).symm
          have hvx : v = x := by
            have hPC : P = C := by simpa [C] using hP_eq
            rw [hPC, hC_last] at hl
            exact (Option.some.inj hl).symm
          have hdp0 : dp (T.card - 1) v ≤ dp 0 v := by
            have hmono_all : ∀ k, dp k v ≤ dp 0 v := by
              intro k; induction k with
              | zero => exact le_refl _
              | succ k' ihk => exact (hdp_mono k' v).trans ihk
            exact hmono_all (T.card - 1)
          have hwt0 : dp 0 v = 0 := by
            change wt s0 v = 0; rw [hs0x, hvx]; exact hzero x hxT
          have hQ0 : cycWeight wt Q = 0 := by simp [Q, cycWeight]
          omega
        · have hQ_len1 : 2 ≤ Q.length := by simp [Q] at hQ_short ⊢; omega
          have hQ_len2 : Q.length ≤ (T.card - 1) + 2 := by
            have := congrArg List.length hP_eq
            simp only [Q, List.length_append, List.length_cons] at this ⊢
            omega
          have hQ_h : Q.head? = some s0 := by
            rw [← hh, hP_eq]; cases p1 <;> simp [Q]
          have hQ_l : Q.getLast? = some v := by
            rw [← hl, hP_eq]
            dsimp only [Q]
            rw [List.getLast?_append_of_ne_nil p1 (List.cons_ne_nil x p3)]
            have hcat : p1 ++ x :: p2 ++ x :: p3 = (p1 ++ x :: p2) ++ (x :: p3) := by simp [List.append_assoc]
            rw [hcat, List.getLast?_append_of_ne_nil (p1 ++ x :: p2) (List.cons_ne_nil x p3)]
          have hQ_mem : ∀ y ∈ Q, y ∈ T := fun y hy => by
            apply hmem y; rw [hP_eq]
            simp only [Q, List.mem_append, List.mem_cons] at hy ⊢; tauto
          have hQ_ge := hdp_walk_le (T.card - 1) Q v hQ_h hQ_l hQ_mem hQ_len1 hQ_len2
          omega
      exact ⟨C, x, hxT, rfl, hC_last, by simp [C], hC_mem, hC_neg⟩
    -- Take shortest negative cycle C so C.tail.Nodup!
    let negLen : Set Nat := { L | ∃ C : List α, ∃ u0 ∈ T, C.head? = some u0 ∧ C.getLast? = some u0 ∧
      C.length ≥ 2 ∧ (∀ x ∈ C, x ∈ T) ∧ cycWeight wt C < 0 ∧ C.length = L }
    have hne_neg : negLen.Nonempty := by
      obtain ⟨C, u0, hu0, hh, hl, hlen, hmem, hneg⟩ := hex_neg
      exact ⟨C.length, C, u0, hu0, hh, hl, hlen, hmem, hneg, rfl⟩
    obtain ⟨C, u0, hu0, hh, hl, hlen, hmem, hneg, hmin_len⟩ := Nat.sInf_mem hne_neg
    have hmin_le : ∀ C' : List α, ∀ u0' ∈ T, C'.head? = some u0' → C'.getLast? = some u0' →
        C'.length ≥ 2 → (∀ x ∈ C', x ∈ T) → cycWeight wt C' < 0 → C.length ≤ C'.length := by
      intro C' u0' hu0' hh' hl' hlen' hmem' hneg'
      rw [hmin_len]
      exact Nat.sInf_le ⟨C', u0', hu0', hh', hl', hlen', hmem', hneg', rfl⟩
    refine ⟨C, u0, hu0, hh, hl, hlen, ?_, hmem, hneg⟩
    -- Prove C.tail.Nodup by minimality of C.length!
    by_contra hnot_nd
    cases C with
    | nil => simp at hlen
    | cons a tail =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst a
      simp only [List.tail_cons] at hnot_nd
      have hdup : ∃ p1 p2 p3 : List α, ∃ x : α, tail = p1 ++ x :: p2 ++ x :: p3 := by
        clear hmin_le hmin_len hl hlen hmem hneg
        induction tail with
        | nil => exact (hnot_nd List.nodup_nil).elim
        | cons b rest ihr =>
          rw [List.nodup_cons] at hnot_nd
          push Not at hnot_nd
          by_cases hb : b ∈ rest
          · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hb
            exact ⟨[], l1, l2, b, by simp⟩
          · obtain ⟨p1, p2, p3, x, hx⟩ := ihr (hnot_nd hb)
            exact ⟨b :: p1, p2, p3, x, by simp [hx]⟩
      rcases hdup with ⟨p1, p2, p3, x, htail_eq⟩
      let C1 := x :: p2 ++ [x]
      let C2 := u0 :: (p1 ++ x :: p3)
      have hw_split : cycWeight wt (u0 :: tail) = cycWeight wt C2 + cycWeight wt C1 := by
        have h1 : u0 :: tail = (u0 :: p1) ++ x :: (p2 ++ x :: p3) := by simp [htail_eq, List.append_assoc]
        have h2 : x :: (p2 ++ x :: p3) = (x :: p2) ++ x :: p3 := rfl
        have hw1 := cycWeight_append wt (u0 :: p1) (p2 ++ x :: p3) x
        have hw2 := cycWeight_append wt (x :: p2) p3 x
        have hw3 := cycWeight_append wt (u0 :: p1) p3 x
        rw [h1, hw1, h2, hw2]
        dsimp only [C2, C1]
        have hC2eq : u0 :: (p1 ++ x :: p3) = (u0 :: p1) ++ x :: p3 := rfl
        rw [hC2eq, hw3]; omega
      have hC1_len : C1.length < (u0 :: tail).length := by
        simp [C1, htail_eq]; omega
      have hC2_len : C2.length < (u0 :: tail).length := by
        simp [C2, htail_eq]
      have hxT : x ∈ T := hmem x (by rw [htail_eq]; simp)
      have hC1_mem : ∀ y ∈ C1, y ∈ T := fun y hy => by
        apply hmem y; rw [htail_eq]
        simp only [C1, List.mem_cons, List.mem_append] at hy ⊢; tauto
      have hC2_mem : ∀ y ∈ C2, y ∈ T := fun y hy => by
        apply hmem y; rw [htail_eq]
        simp only [C2, List.mem_cons, List.mem_append] at hy ⊢; tauto
      have hC1_l : C1.getLast? = some x := by
        dsimp only [C1]
        rw [List.getLast?_append_of_ne_nil (x :: p2) (by simp)]
        rfl
      have hC2_l : C2.getLast? = some u0 := by
        have hlast_tail : tail.getLast? = some u0 := by
          cases ht : tail with
          | nil => rw [ht] at hlen; simp at hlen
          | cons _ _ => rw [ht] at hl; simpa [List.getLast?_cons_cons] using hl
        rw [htail_eq] at hlast_tail
        have hcat : p1 ++ x :: p2 ++ x :: p3 = (p1 ++ x :: p2) ++ (x :: p3) := by simp [List.append_assoc]
        rw [hcat, List.getLast?_append_of_ne_nil (p1 ++ x :: p2) (List.cons_ne_nil x p3)] at hlast_tail
        have hne : p1 ++ x :: p3 ≠ [] := by simp
        have : C2.getLast? = (p1 ++ x :: p3).getLast? := by
          dsimp only [C2]
          cases hq : p1 ++ x :: p3 with
          | nil => exact (hne hq).elim
          | cons _ _ => simp [List.getLast?_cons_cons]
        rw [this, List.getLast?_append_of_ne_nil p1 (List.cons_ne_nil x p3), hlast_tail]
      by_cases hc1 : cycWeight wt C1 < 0
      · have := hmin_le C1 x hxT rfl hC1_l (by simp [C1]) hC1_mem hc1; omega
      · have hc2 : cycWeight wt C2 < 0 := by omega
        have := hmin_le C2 u0 hu0 rfl hC2_l (by simp [C2]; omega) hC2_mem hc2; omega

/-! ### Step 7: Main Theorem -/

private lemma main_iff (s b l : Nat) (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l)
    (T : Finset (V s b l)) (hTrim : ∀ u ∈ T, rim u)
    (hsparse : 2 * T.card ≤ (s * (b + l) + b) + l + 2 ∨
      ∃ a c : Nat, (a = 0 ∨ a = s * (b + l) + b) ∧ (c = 0 ∨ c = s * (b + l) + b) ∧
        ∀ u ∈ T, u.1.val = a ∨ u.2.val = c)
    (P : V s b l → Fin 3 → Prop) :
    (∃ f : V s b l → Fin 3, legal f ∧ ∀ u ∈ T, P u (f u)) ↔
    ∃ h : V s b l → Int, lift h ∧ ∀ u ∈ T, ∃ c : Fin 3, P u c ∧ h u % 3 = (c.val : Int) := by
  let D := s * (b + l) + b
  constructor
  · -- Forward: legal f → lift h
    rintro ⟨f, hf, hP⟩
    by_cases hT : T.Nonempty
    · suffices hlift : ∃ h : V s b l → Int, lift h ∧ ∀ u ∈ T, h u % 3 = (f u).val by
        obtain ⟨h, hlh, hm3⟩ := hlift
        exact ⟨h, hlh, fun u hu => ⟨f u, hP u hu, hm3 u hu⟩⟩
      rcases hsparse with hcard | ⟨a, c, ha, hc, hT_ac⟩
      · -- Sparse case: 2 * T.card ≤ D + l + 2; run Bellman-Ford!
        let r0 : V s b l → Int := fun u => r0Val (f u) (u.1.val + u.2.val)
        let wt : V s b l → V s b l → Int := fun u v =>
          ((mdist u v : Int) - (r0 v - r0 u)) / 6
        have hzero : ∀ u ∈ T, wt u u = 0 := by
          intro u _
          dsimp only [wt]; rw [mdist_self]; simp
        rcases bellman_ford_complete T hT wt hzero with ⟨q, hq⟩ | ⟨C, u0, hu0, hCh, hCl, hClen, hCnd, hCmem, hCneg⟩
        · -- No negative cycle -> h0 u = 6 * q u + r0 u -> Min-cone!
          refine min_cone_extend hl hT hTrim (h0 := fun u => 6 * q u + r0 u) ?_ ?_ ?_ hf
          · intro u _; dsimp only [r0]; have := (r0Val_props (f u) (u.1.val + u.2.val)).1; omega
          · intro u _; dsimp only [r0]; have := (r0Val_props (f u) (u.1.val + u.2.val)).2; omega
          · intro u hu v hv
            have h1 := hq u hu v hv
            have hdiv : 6 * wt u v ≤ (mdist u v : Int) - (r0 v - r0 u) := by
              dsimp only [wt]; omega
            omega
        · -- Simple negative cycle C -> impossible!
          exfalso
          -- Step A: Show C cannot lie on any two adjacent sides (otherwise adj_sides_height gives 0 ≤ cycWeight wt C!)
          have hnot_adj_sides : ∀ a c : Nat, (a = 0 ∨ a = D) → (c = 0 ∨ c = D) →
              ¬ ∀ u ∈ C, u.1.val = a ∨ u.2.val = c := by
            intro a c ha hc hall
            obtain ⟨h0, hm3, hm2, hlip⟩ := adj_sides_height hl hf a c ha hc
            have hq_step : ∀ u v : V s b l, (u.1.val = a ∨ u.2.val = c) → (v.1.val = a ∨ v.2.val = c) →
                (h0 v - r0 v) / 6 - (h0 u - r0 u) / 6 ≤ wt u v := by
              intro u v hu hv
              have h1 := hm3 u hu; have h2 := hm2 u hu
              have h3 := hm3 v hv; have h4 := hm2 v hv
              have hr1 := r0Val_props (f u) (u.1.val + u.2.val)
              have hr2 := r0Val_props (f v) (v.1.val + v.2.val)
              have hl' := hlip u v hu hv
              have hdiv_u : 6 * ((h0 u - r0 u) / 6) = h0 u - r0 u := by dsimp only [r0]; omega
              have hdiv_v : 6 * ((h0 v - r0 v) / 6) = h0 v - r0 v := by dsimp only [r0]; omega
              dsimp only [wt]; omega
            have htel_q : ∀ (L : List (V s b l)) (x y : V s b l),
                L.head? = some x → L.getLast? = some y → (∀ w ∈ L, w.1.val = a ∨ w.2.val = c) →
                (h0 y - r0 y) / 6 - (h0 x - r0 x) / 6 ≤ cycWeight wt L := by
              intro L
              induction L with
              | nil => intro _ _ hh; simp at hh
              | cons u rest ih =>
                intro x y hh hl' hL
                simp only [List.head?_cons, Option.some.injEq] at hh; subst x
                cases rest with
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hl'; subst y
                  simp [cycWeight]
                | cons v tail =>
                  have hl'' : (v :: tail).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl'
                  have h1 := ih v y rfl hl'' (fun w hw => hL w (by simp [hw]))
                  have h2 := hq_step u v (hL u (by simp)) (hL v (by simp))
                  simp only [cycWeight]; omega
            have h0le := htel_q C u0 u0 hCh hCl hall
            omega
          -- Step B: Expand C into a closed mesh walk W by concatenating shortest mesh paths!
          have hwt_bounds : ∀ u ∈ T, ∀ v ∈ T,
              ∃ p : List (V s b l), p.head? = some u ∧ p.getLast? = some v ∧ IsMeshWalk p ∧
                p.length - 1 = mdist u v ∧
                (mdist u v : Int) - (r0 v - r0 u) - 4 ≤ 6 * wt u v ∧
                walkDelta f p - (r0 v - r0 u) ≤ 6 * wt u v := by
            intro u hu v hv
            obtain ⟨p, hh, hl', hch, hplen⟩ := mdist_mem (rim_is_site hl (hTrim u hu)) (rim_is_site hl (hTrim v hv))
            obtain ⟨_, hpar, hdb, hm3, hm2⟩ := meshWalk_props hf p u v hh hl' hch
            have hru := r0Val_props (f u) (u.1.val + u.2.val)
            have hrv := r0Val_props (f v) (v.1.val + v.2.val)
            refine ⟨p, hh, hl', hch, hplen, ?_, ?_⟩
            · dsimp only [wt, r0]
              have heven : ((mdist u v : Int) - (r0Val (f v) (v.1.val + v.2.val) - r0Val (f u) (u.1.val + u.2.val))) % 2 = 0 := by omega
              omega
            · dsimp only [wt, r0]
              have hmod6 : (walkDelta f p - (r0Val (f v) (v.1.val + v.2.val) - r0Val (f u) (u.1.val + u.2.val))) % 6 = 0 := by omega
              have hle : walkDelta f p ≤ (mdist u v : Int) := by
                have := le_abs_self (walkDelta f p); omega
              omega
          -- Build concatenated mesh walk W along C with:
          -- (1) W.head? = some u0, W.getLast? = some u0, IsMeshWalk W
          -- (2) ∀ u ∈ C, u ∈ W
          -- (3) W.length - 1 ≤ 4 * (C.length - 1) + 6 * cycWeight wt C
          -- (4) walkDelta f W ≤ 6 * cycWeight wt C
          have hexpand : ∀ (L : List (V s b l)) (x y : V s b l),
              L.head? = some x → L.getLast? = some y → (∀ w ∈ L, w ∈ T) →
              ∃ W : List (V s b l), W.head? = some x ∧ W.getLast? = some y ∧ IsMeshWalk W ∧
                (∀ w ∈ L, w ∈ W) ∧
                ((W.length - 1 : Nat) : Int) - (r0 y - r0 x) ≤
                  4 * ((L.length - 1 : Nat) : Int) + 6 * cycWeight wt L ∧
                walkDelta f W - (r0 y - r0 x) ≤ 6 * cycWeight wt L := by
            intro L
            induction L with
            | nil => intro _ _ hh; simp at hh
            | cons a rest ih =>
              intro x y hh hl' hL
              simp only [List.head?_cons, Option.some.injEq] at hh; subst x
              cases rest with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hl'; subst y
                exact ⟨[a], rfl, rfl, trivial, fun w hw => by simpa using hw,
                  by simp [cycWeight], by simp [walkDelta, cycWeight]⟩
              | cons c tail =>
                have hl'' : (c :: tail).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl'
                obtain ⟨W2, h2h, h2l, h2ch, h2mem, h2len, h2del⟩ := ih c y rfl hl'' (fun w hw => hL w (by simp [hw]))
                obtain ⟨p1, h1h, h1l, h1ch, h1len, h1wt, h1del⟩ := hwt_bounds a (hL a (by simp)) c (hL c (by simp))
                cases W2 with
                | nil => simp at h2h
                | cons c' W2t =>
                  simp only [List.head?_cons, Option.some.injEq] at h2h; subst c'
                  have hp1_ne : p1 ≠ [] := by intro h; simp [h] at h1h
                  have hp1_eq : p1 = p1.dropLast ++ [c] := by
                    have hgl : p1.getLast hp1_ne = c := by
                      rw [List.getLast?_eq_some_getLast hp1_ne] at h1l; exact Option.some.inj h1l
                    rw [← hgl, List.dropLast_append_getLast hp1_ne]
                  let W := p1.dropLast ++ c :: W2t
                  have hWh : W.head? = some a := by
                    cases hd : p1.dropLast with
                    | nil =>
                      have hps : p1 = [c] := by rw [hp1_eq, hd]; rfl
                      rw [hps] at h1h; simpa [W, hd] using h1h
                    | cons z zs =>
                      have hps : p1 = z :: (zs ++ [c]) := by rw [hp1_eq, hd]; rfl
                      rw [hps] at h1h; simpa [W, hd] using h1h
                  have hWl : W.getLast? = some y := by
                    dsimp only [W]
                    rw [List.getLast?_append_of_ne_nil p1.dropLast (List.cons_ne_nil _ _)]
                    exact h2l
                  have hWch : IsMeshWalk W := isMeshWalk_append (hp1_eq ▸ h1ch) h2ch
                  have hWmem : ∀ w ∈ a :: c :: tail, w ∈ W := by
                    intro w hw
                    rcases List.mem_cons.mp hw with rfl | hw2
                    · cases hW : W with
                      | nil => rw [hW] at hWh; simp at hWh
                      | cons z zs =>
                        rw [hW] at hWh
                        simp only [List.head?_cons, Option.some.injEq] at hWh
                        simp [hWh]
                    · exact List.mem_append_right _ (h2mem w hw2)
                  have hWlen : W.length - 1 = (p1.length - 1) + ((c :: W2t).length - 1) := by
                    have h1 : p1.length = p1.dropLast.length + 1 := by
                      have := congrArg List.length hp1_eq; simpa using this
                    simp only [W, List.length_append, List.length_cons]; omega
                  have hWdel : walkDelta f W = walkDelta f p1 + walkDelta f (c :: W2t) := by
                    dsimp only [W]; rw [walkDelta_append, ← hp1_eq]
                  have hLlen : (a :: c :: tail).length - 1 = ((c :: tail).length - 1) + 1 := by simp
                  refine ⟨W, hWh, hWl, hWch, hWmem, ?_, ?_⟩
                  · simp only [cycWeight]; omega
                  · simp only [cycWeight]; omega
          obtain ⟨W, hWh, hWl, hWch, hWmem, hWlen, hWdel⟩ := hexpand C u0 u0 hCh hCl hCmem
          -- Bound C.length - 1 ≤ T.card (since C.tail.Nodup and all elements ∈ T!)
          have hClen_le : C.length - 1 ≤ T.card := by
            have hsub : C.tail.toFinset ⊆ T := fun x hx =>
              hCmem x (List.mem_of_mem_tail (List.mem_toFinset.mp hx))
            have hc := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hCnd, List.length_tail] at hc
            exact hc
          have hW_len_ub : W.length - 1 ≤ 4 * T.card - 6 := by omega
          have hW_del_ne : walkDelta f W ≠ 0 := by omega
          -- Step C: Extract opposite-side endpoints in C (since C cannot lie on two adjacent sides!)
          have hopp : (∃ u ∈ C, u.1.val = 0) ∧ (∃ u ∈ C, u.1.val = D) ∨
                      (∃ u ∈ C, u.2.val = 0) ∧ (∃ u ∈ C, u.2.val = D) := by
            by_contra hno
            push Not at hno
            by_cases hx0 : ∃ u ∈ C, u.1.val = 0
            · have hno_xD : ∀ u ∈ C, u.1.val ≠ D := hno.1 hx0
              by_cases hy0 : ∃ u ∈ C, u.2.val = 0
              · have hno_yD : ∀ u ∈ C, u.2.val ≠ D := hno.2 hy0
                apply hnot_adj_sides 0 0 (Or.inl rfl) (Or.inl rfl)
                intro u hu
                rcases hTrim u (hCmem u hu) with h | h | h | h
                · exact Or.inl h
                · exact (hno_xD u hu h).elim
                · exact Or.inr h
                · exact (hno_yD u hu h).elim
              · push Not at hy0
                apply hnot_adj_sides 0 D (Or.inl rfl) (Or.inr rfl)
                intro u hu
                rcases hTrim u (hCmem u hu) with h | h | h | h
                · exact Or.inl h
                · exact (hno_xD u hu h).elim
                · exact (hy0 u hu h).elim
                · exact Or.inr h
            · push Not at hx0
              by_cases hy0 : ∃ u ∈ C, u.2.val = 0
              · have hno_yD : ∀ u ∈ C, u.2.val ≠ D := hno.2 hy0
                apply hnot_adj_sides D 0 (Or.inr rfl) (Or.inl rfl)
                intro u hu
                rcases hTrim u (hCmem u hu) with h | h | h | h
                · exact (hx0 u hu h).elim
                · exact Or.inl h
                · exact Or.inr h
                · exact (hno_yD u hu h).elim
              · push Not at hy0
                apply hnot_adj_sides D D (Or.inr rfl) (Or.inr rfl)
                intro u hu
                rcases hTrim u (hCmem u hu) with h | h | h | h
                · exact (hx0 u hu h).elim
                · exact Or.inl h
                · exact (hy0 u hu h).elim
                · exact Or.inr h
          -- Step D: Both x-span and y-span of W are ≥ l (since walkDelta f W ≠ 0!)
          have hW_ne : W.toFinset.Nonempty := by
            cases hW : W with
            | nil => rw [hW] at hWh; simp at hWh
            | cons z _ => exact ⟨z, by simp⟩
          obtain ⟨uxmin, huxmin_m, huxmin_le⟩ := Finset.exists_min_image W.toFinset (fun u => u.1.val) hW_ne
          obtain ⟨uxmax, huxmax_m, huxmax_ge⟩ := Finset.exists_max_image W.toFinset (fun u => u.1.val) hW_ne
          obtain ⟨uymin, huymin_m, huymin_le⟩ := Finset.exists_min_image W.toFinset (fun u => u.2.val) hW_ne
          obtain ⟨uymax, huymax_m, huymax_ge⟩ := Finset.exists_max_image W.toFinset (fun u => u.2.val) hW_ne
          have hspan_x : l ≤ uxmax.1.val - uxmin.1.val := by
            by_contra hlt; push Not at hlt
            exact hW_del_ne (closed_walk_x_span_lt_l_zero hl hf hWh hWl hWch
              uxmin.1.val uxmax.1.val hlt (by omega)
              (fun u hu => ⟨huxmin_le u (List.mem_toFinset.mpr hu), huxmax_ge u (List.mem_toFinset.mpr hu)⟩))
          have hspan_y : l ≤ uymax.2.val - uymin.2.val := by
            by_contra hlt; push Not at hlt
            exact hW_del_ne (closed_walk_y_span_lt_l_zero hl hf hWh hWl hWch
              uymin.2.val uymax.2.val hlt (by omega)
              (fun u hu => ⟨huymin_le u (List.mem_toFinset.mpr hu), huymax_ge u (List.mem_toFinset.mpr hu)⟩))
          -- Step E: Combine opposite-side span D + orthogonal span ≥ l -> 2D + 2l ≤ W.length - 1 ≤ 4*T.card - 6!
          have hlen_lb : 2 * D + 2 * l ≤ W.length - 1 := by
            rcases hopp with ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ | ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩
            · have hlb := closed_walk_length_ge_spans hWh hWl hWch
                (hWmem u1 hu1) (hWmem u2 hu2)
                (List.mem_toFinset.mp huymin_m) (List.mem_toFinset.mp huymax_m)
              have hd1 : Nat.dist u1.1.val u2.1.val = D := by rw [h1, h2]; simp [Nat.dist]
              have hd2 : uymax.2.val - uymin.2.val ≤ Nat.dist uymin.2.val uymax.2.val := by
                simp only [Nat.dist]; omega
              omega
            · have hlb := closed_walk_length_ge_spans hWh hWl hWch
                (List.mem_toFinset.mp huxmin_m) (List.mem_toFinset.mp huxmax_m)
                (hWmem u1 hu1) (hWmem u2 hu2)
              have hd1 : uxmax.1.val - uxmin.1.val ≤ Nat.dist uxmin.1.val uxmax.1.val := by
                simp only [Nat.dist]; omega
              have hd2 : Nat.dist u1.2.val u2.2.val = D := by rw [h1, h2]; simp [Nat.dist]
              omega
          omega
      · -- Adjacent sides case: lift along corner path -> Min-cone!
        obtain ⟨h0, hm3, hm2, hlip⟩ := adj_sides_height hl hf a c ha hc
        exact min_cone_extend hl hT hTrim
          (fun u hu => hm3 u (hT_ac u hu))
          (fun u hu => hm2 u (hT_ac u hu))
          (fun u hu v hv => hlip u v (hT_ac u hu) (hT_ac v hv)) hf
    · -- T = ∅: trivial height h(x, y) = x + y!
      refine ⟨fun u => (u.1.val + u.2.val : Int), ?_, fun u hu => (hT ⟨u, hu⟩).elim⟩
      intro u v hadj
      dsimp only
      have hd := hadj.2.2
      simp only [Nat.dist] at hd
      rw [abs_eq (by omega : (0 : Int) ≤ 1)]
      omega
  · -- Backward: lift h → legal f (reduce mod 3!)
    rintro ⟨h, hlh, hP⟩
    let f : V s b l → Fin 3 := fun u => ⟨(h u % 3).toNat, by
      have h1 := Int.emod_nonneg (h u) (by omega : (3 : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (h u) (by omega : (0 : Int) < 3)
      omega⟩
    refine ⟨f, ?_, ?_⟩
    · intro u v hadj heq
      have hval := congrArg Fin.val heq
      have hdiff := hlh u v hadj
      rw [abs_eq (by omega : (0 : Int) ≤ 1)] at hdiff
      dsimp only [f] at hval
      have h1 := Int.emod_nonneg (h u) (by omega : (3 : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (h u) (by omega : (0 : Int) < 3)
      have h3 := Int.emod_nonneg (h v) (by omega : (3 : Int) ≠ 0)
      have h4 := Int.emod_lt_of_pos (h v) (by omega : (0 : Int) < 3)
      omega
    · intro u hu
      obtain ⟨c, hPc, hmod⟩ := hP u hu
      have hfc : f u = c := by
        apply Fin.ext
        dsimp only [f]
        have hc := c.isLt
        omega
      rwa [hfc]

end

end PEqualNP.Outside.L_lib_2178_proof

theorem PEqualNP.Outside.L_lib_2178 : (∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let D := s*(b+l)+b
  let V := Fin (D+1) × Fin (D+1)
  let site := fun (u : V) => u.1.val % (b+l) ≤ b ∨ u.2.val % (b+l) ≤ b
  let adj := fun (u v : V) => site u ∧ site v ∧
    Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  let legal := fun (f : V → Fin 3) => ∀ u v, adj u v → f u ≠ f v
  let lift := fun (h : V → Int) => ∀ u v, adj u v → |h u - h v| = 1
  let rim := fun (u : V) => u.1.val = 0 ∨ u.1.val = D ∨ u.2.val = 0 ∨ u.2.val = D
  ∀ (T : Finset V), (∀ u ∈ T, rim u) →
    (2*T.card ≤ D+l+2 ∨ ∃ a c : Nat, (a = 0 ∨ a = D) ∧ (c = 0 ∨ c = D) ∧
       ∀ u ∈ T, u.1.val = a ∨ u.2.val = c) →
    ∀ P : V → Fin 3 → Prop,
      (∃ f : V → Fin 3, legal f ∧ ∀ u ∈ T, P u (f u)) ↔
      ∃ h : V → Int, lift h ∧ ∀ u ∈ T, ∃ c : Fin 3, P u c ∧ h u % 3 = (c.val : Int)) := by
  intro s b l hs hb hl D V site adj legal lift rim T hTrim hsparse P
  exact PEqualNP.Outside.L_lib_2178_proof.main_iff s b l hs hb hl T hTrim hsparse P
