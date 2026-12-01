import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115671_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def f4 (k : ℕ) (h : k < 4 := by decide) : Fin 4 := ⟨k, h⟩
def f5 (k : ℕ) (h : k < 5 := by decide) : Fin 5 := ⟨k, h⟩
def f6 (k : ℕ) (h : k < 6 := by decide) : Fin 6 := ⟨k, h⟩

inductive WVal where
  | cf : WVal
  | ct : WVal
  | wire (w : ℕ) : WVal
deriving DecidableEq

def wvalEval (xs : List Bool) : WVal → Bool
  | WVal.cf => false
  | WVal.ct => true
  | WVal.wire w => xs.getD w false

def rowMap (u : Fin 4) : Fin 6 :=
  match u.val with
  | 0 => f6 0
  | 1 => f6 2
  | 2 => f6 3
  | _ => f6 4

def colMap (v : Fin 5) : Fin 6 :=
  match v.val with
  | 0 => f6 0
  | 1 => f6 2
  | 2 => f6 3
  | 3 => f6 4
  | _ => f6 5

def initEnv : List WVal :=
  [WVal.wire 0, WVal.cf, WVal.wire 1, WVal.wire 2, WVal.wire 3, WVal.cf,
   WVal.wire 4, WVal.cf, WVal.wire 5, WVal.wire 6, WVal.wire 7, WVal.wire 8]

def simpAnd (args : List WVal) (nextW : ℕ) : Option Gate × WVal :=
  if args.any (fun v => decide (v = WVal.cf)) then
    (none, WVal.cf)
  else
    let rem := args.filter (fun v => decide (v ≠ WVal.ct))
    match rem with
    | [] => (none, WVal.ct)
    | [v] => (none, v)
    | [WVal.wire a, WVal.wire b] => (some ⟨GateOp.and, [a, b]⟩, WVal.wire nextW)
    | _ => (none, WVal.cf)

def simpOr (args : List WVal) (nextW : ℕ) : Option Gate × WVal :=
  if args.any (fun v => decide (v = WVal.ct)) then
    (none, WVal.ct)
  else
    let rem := args.filter (fun v => decide (v ≠ WVal.cf))
    match rem with
    | [] => (none, WVal.cf)
    | [v] => (none, v)
    | [WVal.wire a, WVal.wire b] => (some ⟨GateOp.or, [a, b]⟩, WVal.wire nextW)
    | _ => (none, WVal.cf)

def simpGate (env : List WVal) (g : Gate) (nextW : ℕ) : Option Gate × WVal :=
  let args := g.inputs.map (fun i => env.getD i WVal.cf)
  match g.op with
  | GateOp.and => simpAnd args nextW
  | GateOp.or => simpOr args nextW
  | _ => (none, WVal.cf)

structure RState where
  env : List WVal
  gates : List Gate
  elims : ℕ

def stepR (st : RState) (g : Gate) : RState :=
  let (og, wv) := simpGate st.env g (9 + st.gates.length)
  match og with
  | none => ⟨st.env ++ [wv], st.gates, st.elims + 1⟩
  | some g' => ⟨st.env ++ [wv], st.gates ++ [g'], st.elims⟩

def runR (gs : List Gate) : RState :=
  gs.foldl stepR ⟨initEnv, [], 0⟩

lemma stepR_env_len (st : RState) (g : Gate) :
    (stepR st g).env.length = st.env.length + 1 := by
  unfold stepR
  rcases h : simpGate st.env g (9 + st.gates.length) with ⟨og, wv⟩
  cases og <;> simp

lemma stepR_count (st : RState) (g : Gate) :
    (stepR st g).gates.length + (stepR st g).elims = st.gates.length + st.elims + 1 := by
  unfold stepR
  rcases h : simpGate st.env g (9 + st.gates.length) with ⟨og, wv⟩
  cases og <;> simp <;> omega

lemma runR_env_len (gs : List Gate) :
    (runR gs).env.length = 12 + gs.length := by
  unfold runR
  suffices h : ∀ (l : List Gate) (st : RState),
      (l.foldl stepR st).env.length = st.env.length + l.length by
    simpa [initEnv] using h gs ⟨initEnv, [], 0⟩
  intro l
  induction l with
  | nil => intro st; simp
  | cons g tl ih =>
    intro st
    simp only [List.foldl_cons, ih, stepR_env_len, List.length_cons]
    omega

lemma runR_count (gs : List Gate) :
    (runR gs).gates.length + (runR gs).elims = gs.length := by
  unfold runR
  suffices h : ∀ (l : List Gate) (st : RState),
      (l.foldl stepR st).gates.length + (l.foldl stepR st).elims =
        st.gates.length + st.elims + l.length by
    simpa using h gs ⟨initEnv, [], 0⟩
  intro l
  induction l with
  | nil => intro st; simp
  | cons g tl ih =>
    intro st
    simp only [List.foldl_cons, ih, stepR_count, List.length_cons]
    omega

lemma wvalEval_getD_append {xs : List Bool} {b : Bool} {wv : WVal}
    (hb : ∀ w, wv = WVal.wire w → w < xs.length) :
    wvalEval (xs ++ [b]) wv = wvalEval xs wv := by
  cases wv with
  | cf => rfl
  | ct => rfl
  | wire w =>
    simp only [wvalEval]
    have hw : w < xs.length := hb w rfl
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hw]
    exact List.getElem_append_left hw

lemma simpAnd_correct (xs : List Bool) (args : List WVal)
    (hlen : args.length ≤ 2)
    (hb : ∀ v ∈ args, ∀ w, v = WVal.wire w → w < xs.length) :
    let (og, wv) := simpAnd args xs.length
    match og with
    | none =>
        (∀ w, wv = WVal.wire w → w < xs.length) ∧
        wvalEval xs wv = (args.map (wvalEval xs)).all id
    | some g' =>
        g'.op = GateOp.and ∧ g'.inputs.length ≤ 2 ∧ (∀ a ∈ g'.inputs, a < xs.length) ∧
        wv = WVal.wire xs.length ∧
        g'.op.eval (g'.inputs.map fun i => xs.getD i false) = (args.map (wvalEval xs)).all id := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, tl⟩⟩⟩
  · simp [simpAnd, wvalEval]
  · cases v1 with
    | cf => simp [simpAnd, wvalEval]
    | ct => simp [simpAnd, wvalEval]
    | wire a =>
      simp only [simpAnd, wvalEval, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
        List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      refine ⟨?_, rfl⟩
      intro w hw; cases hw; exact hb (WVal.wire a) (by simp) a rfl
  · cases v1 <;> cases v2 <;> simp [simpAnd, wvalEval, GateOp.eval]
    · rename_i a; exact hb (WVal.wire a) (by simp) a rfl
    · rename_i b; exact hb (WVal.wire b) (by simp) b rfl
    · rename_i a b
      exact ⟨hb (WVal.wire a) (by simp) a rfl, hb (WVal.wire b) (by simp) b rfl⟩
  · simp at hlen

lemma simpOr_correct (xs : List Bool) (args : List WVal)
    (hlen : args.length ≤ 2)
    (hb : ∀ v ∈ args, ∀ w, v = WVal.wire w → w < xs.length) :
    let (og, wv) := simpOr args xs.length
    match og with
    | none =>
        (∀ w, wv = WVal.wire w → w < xs.length) ∧
        wvalEval xs wv = (args.map (wvalEval xs)).any id
    | some g' =>
        g'.op = GateOp.or ∧ g'.inputs.length ≤ 2 ∧ (∀ a ∈ g'.inputs, a < xs.length) ∧
        wv = WVal.wire xs.length ∧
        g'.op.eval (g'.inputs.map fun i => xs.getD i false) = (args.map (wvalEval xs)).any id := by
  rcases args with _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, tl⟩⟩⟩
  · simp [simpOr, wvalEval]
  · cases v1 with
    | cf => simp [simpOr, wvalEval]
    | ct => simp [simpOr, wvalEval]
    | wire a =>
      simp only [simpOr, wvalEval, List.any_cons, List.any_nil, List.filter_cons, List.filter_nil,
        List.map_cons, List.map_nil, Bool.or_false, id_eq]
      refine ⟨?_, rfl⟩
      intro w hw; cases hw; exact hb (WVal.wire a) (by simp) a rfl
  · cases v1 <;> cases v2 <;> simp [simpOr, wvalEval, GateOp.eval]
    · rename_i a; exact hb (WVal.wire a) (by simp) a rfl
    · rename_i b; exact hb (WVal.wire b) (by simp) b rfl
    · rename_i a b
      exact ⟨hb (WVal.wire a) (by simp) a rfl, hb (WVal.wire b) (by simp) b rfl⟩
  · simp at hlen

lemma simpGate_elim_of_const (env : List WVal) (g : Gate) (nextW : ℕ)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    (hlen : g.inputs.length ≤ 2)
    (hconst : ∃ a ∈ g.inputs, env.getD a WVal.cf = WVal.cf ∨ env.getD a WVal.cf = WVal.ct) :
    (simpGate env g nextW).1 = none := by
  rcases g with ⟨op, ins⟩
  simp only at hop hlen hconst
  rcases ins with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl⟩⟩⟩
  · simp at hconst
  · rcases hop with rfl | rfl <;>
    · simp only [simpGate, List.map_cons, List.map_nil]
      cases h1 : env.getD a1 WVal.cf <;> simp [simpAnd, simpOr]
  · rcases hconst with ⟨a, ha, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases hop with rfl | rfl
    · simp only [simpGate, List.map_cons, List.map_nil]
      rcases ha with rfl | rfl
      · rcases hc with h1 | h1 <;> rw [h1] <;> cases env.getD a2 WVal.cf <;> simp [simpAnd]
      · rcases hc with h2 | h2 <;> rw [h2] <;> cases env.getD a1 WVal.cf <;> simp [simpAnd]
    · simp only [simpGate, List.map_cons, List.map_nil]
      rcases ha with rfl | rfl
      · rcases hc with h1 | h1 <;> rw [h1] <;> cases env.getD a2 WVal.cf <;> simp [simpOr]
      · rcases hc with h2 | h2 <;> rw [h2] <;> cases env.getD a1 WVal.cf <;> simp [simpOr]
  · simp at hlen

def wiresOf (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresOf_length (gs : List Gate) (x : List Bool) :
    (wiresOf gs x).length = x.length + gs.length := by
  unfold wiresOf
  induction gs generalizing x with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

lemma wiresOf_append_one (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresOf (gs ++ [g]) x =
      wiresOf gs x ++ [g.op.eval (g.inputs.map fun i => (wiresOf gs x).getD i false)] := by
  simp [wiresOf, List.foldl_append]

lemma initEnv_correct (u : Fin 4) (v : Fin 5) :
    ∀ i < 12,
      wvalEval (oneEach u v) (initEnv.getD i WVal.cf) =
        (oneEach (rowMap u) (colMap v)).getD i false := by
  revert u v
  decide

lemma runR_inv (gs : List Gate)
    (hmono : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) :
    let st := runR gs
    (∀ g' ∈ st.gates, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2) ∧
    (∀ j (hj : j < st.gates.length), ∀ a ∈ (st.gates[j]'hj).inputs, a < 9 + j) ∧
    (∀ v ∈ st.env, ∀ w, v = WVal.wire w → w < 9 + st.gates.length) ∧
    (∀ (u : Fin 4) (v : Fin 5) (i : ℕ), i < 12 + gs.length →
      wvalEval (wiresOf st.gates (oneEach u v)) (st.env.getD i WVal.cf) =
        (wiresOf gs (oneEach (rowMap u) (colMap v))).getD i false) := by
  suffices h : ∀ (l : List Gate) (st0 : RState) (gs0 : List Gate),
      (st0.env.length = 12 + gs0.length) →
      (∀ g ∈ l, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) →
      (∀ g' ∈ st0.gates, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2) →
      (∀ j (hj : j < st0.gates.length), ∀ a ∈ (st0.gates[j]'hj).inputs, a < 9 + j) →
      (∀ v ∈ st0.env, ∀ w, v = WVal.wire w → w < 9 + st0.gates.length) →
      (∀ (u : Fin 4) (v : Fin 5) (i : ℕ), i < st0.env.length →
        wvalEval (wiresOf st0.gates (oneEach u v)) (st0.env.getD i WVal.cf) =
          (wiresOf gs0 (oneEach (rowMap u) (colMap v))).getD i false) →
      let st := l.foldl stepR st0
      (∀ g' ∈ st.gates, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2) ∧
      (∀ j (hj : j < st.gates.length), ∀ a ∈ (st.gates[j]'hj).inputs, a < 9 + j) ∧
      (∀ v ∈ st.env, ∀ w, v = WVal.wire w → w < 9 + st.gates.length) ∧
      (∀ (u : Fin 4) (v : Fin 5) (i : ℕ), i < st.env.length →
        wvalEval (wiresOf st.gates (oneEach u v)) (st.env.getD i WVal.cf) =
          (wiresOf (gs0 ++ l) (oneEach (rowMap u) (colMap v))).getD i false) by
    have h0 := h gs ⟨initEnv, [], 0⟩ [] (by simp [initEnv]) hmono
      (by intro g' hg'; simp at hg')
      (by intro j hj; simp at hj)
      (by
        intro v hv w hw
        simp only [initEnv, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          cases hw <;> omega)
      (by
        intro u v i hi
        simp only [initEnv, List.length_cons, List.length_nil] at hi
        simpa [wiresOf] using initEnv_correct u v i hi)
    exact ⟨h0.1, h0.2.1, h0.2.2.1, fun u v i hi => by
      have hlen : (gs.foldl stepR ⟨initEnv, [], 0⟩).env.length = 12 + gs.length := runR_env_len gs
      simpa [runR] using h0.2.2.2 u v i (by omega)⟩
  intro l
  induction l with
  | nil =>
    intro st0 gs0 _ _ h1 h2 h3 h4
    simpa using ⟨h1, h2, h3, h4⟩
  | cons g tl ih =>
    intro st0 gs0 hlen hl h1 h2 h3 h4
    have hg := hl g (by simp)
    have htl : ∀ g' ∈ tl, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hl g' (by simp [hg'])
    have hstep_len : (stepR st0 g).env.length = 12 + (gs0 ++ [g]).length := by
      rw [stepR_env_len, hlen]; simp; omega
    have hargs_b : ∀ v ∈ g.inputs.map (fun i => st0.env.getD i WVal.cf),
        ∀ w, v = WVal.wire w → w < 9 + st0.gates.length := by
      intro v hv w hw
      rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
      by_cases hi : i < st0.env.length
      · rw [List.getD_eq_getElem _ _ hi] at hw
        exact h3 _ (List.getElem_mem hi) w hw
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)] at hw
        cases hw
    have hargs_len : (g.inputs.map (fun i => st0.env.getD i WVal.cf)).length ≤ 2 := by
      simpa using hg.2
    have hargs_eval : ∀ (u : Fin 4) (v : Fin 5),
        (g.inputs.map (fun i => st0.env.getD i WVal.cf)).map
          (wvalEval (wiresOf st0.gates (oneEach u v))) =
        g.inputs.map (fun i => (wiresOf gs0 (oneEach (rowMap u) (colMap v))).getD i false) := by
      intro u v
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      by_cases hi : i < st0.env.length
      · exact h4 u v i hi
      · have hi' : (wiresOf gs0 (oneEach (rowMap u) (colMap v))).length ≤ i := by
          rw [wiresOf_length]; simp [oneEach]; omega
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), List.getD_eq_default _ _ hi']
        rfl
    have hxs_len : ∀ (u : Fin 4) (v : Fin 5),
        (wiresOf st0.gates (oneEach u v)).length = 9 + st0.gates.length := by
      intro u v; rw [wiresOf_length]; simp [oneEach]
    have hstep :
        (∀ g' ∈ (stepR st0 g).gates, (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2) ∧
        (∀ j (hj : j < (stepR st0 g).gates.length), ∀ a ∈ ((stepR st0 g).gates[j]'hj).inputs, a < 9 + j) ∧
        (∀ v ∈ (stepR st0 g).env, ∀ w, v = WVal.wire w → w < 9 + (stepR st0 g).gates.length) ∧
        (∀ (u : Fin 4) (v : Fin 5) (i : ℕ), i < (stepR st0 g).env.length →
          wvalEval (wiresOf (stepR st0 g).gates (oneEach u v)) ((stepR st0 g).env.getD i WVal.cf) =
            (wiresOf (gs0 ++ [g]) (oneEach (rowMap u) (colMap v))).getD i false) := by
      have hcore :
          let (og, wv) := simpGate st0.env g (9 + st0.gates.length)
          match og with
          | none =>
              (∀ w, wv = WVal.wire w → w < 9 + st0.gates.length) ∧
              (∀ (u : Fin 4) (v : Fin 5),
                wvalEval (wiresOf st0.gates (oneEach u v)) wv =
                  g.op.eval (g.inputs.map fun i => (wiresOf gs0 (oneEach (rowMap u) (colMap v))).getD i false))
          | some g' =>
              (g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length ≤ 2 ∧
              (∀ a ∈ g'.inputs, a < 9 + st0.gates.length) ∧
              wv = WVal.wire (9 + st0.gates.length) ∧
              (∀ (u : Fin 4) (v : Fin 5),
                g'.op.eval (g'.inputs.map fun i => (wiresOf st0.gates (oneEach u v)).getD i false) =
                  g.op.eval (g.inputs.map fun i => (wiresOf gs0 (oneEach (rowMap u) (colMap v))).getD i false)) := by
        rcases hg.1 with hop | hop
        · simp only [simpGate, hop]
          have hc := simpAnd_correct (wiresOf st0.gates (oneEach (f4 0) (f5 0)))
            (g.inputs.map (fun i => st0.env.getD i WVal.cf)) hargs_len
            (by simpa [hxs_len] using hargs_b)
          rw [hxs_len] at hc
          rcases hsg : simpAnd (g.inputs.map (fun i => st0.env.getD i WVal.cf)) (9 + st0.gates.length) with ⟨og, wv⟩
          rw [hsg] at hc
          cases og with
          | none =>
            refine ⟨hc.1, fun u v => ?_⟩
            have hcu := simpAnd_correct (wiresOf st0.gates (oneEach u v))
              (g.inputs.map (fun i => st0.env.getD i WVal.cf)) hargs_len
              (by simpa [hxs_len] using hargs_b)
            rw [hxs_len, hsg] at hcu
            rw [hcu.2, hargs_eval u v]
            rfl
          | some g' =>
            refine ⟨Or.inl hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun u v => ?_⟩
            have hcu := simpAnd_correct (wiresOf st0.gates (oneEach u v))
              (g.inputs.map (fun i => st0.env.getD i WVal.cf)) hargs_len
              (by simpa [hxs_len] using hargs_b)
            rw [hxs_len, hsg] at hcu
            rw [hcu.2.2.2.2, hargs_eval u v]
            rfl
        · simp only [simpGate, hop]
          have hc := simpOr_correct (wiresOf st0.gates (oneEach (f4 0) (f5 0)))
            (g.inputs.map (fun i => st0.env.getD i WVal.cf)) hargs_len
            (by simpa [hxs_len] using hargs_b)
          rw [hxs_len] at hc
          rcases hsg : simpOr (g.inputs.map (fun i => st0.env.getD i WVal.cf)) (9 + st0.gates.length) with ⟨og, wv⟩
          rw [hsg] at hc
          cases og with
          | none =>
            refine ⟨hc.1, fun u v => ?_⟩
            have hcu := simpOr_correct (wiresOf st0.gates (oneEach u v))
              (g.inputs.map (fun i => st0.env.getD i WVal.cf)) hargs_len
              (by simpa [hxs_len] using hargs_b)
            rw [hxs_len, hsg] at hcu
            rw [hcu.2, hargs_eval u v]
            rfl
          | some g' =>
            refine ⟨Or.inr hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun u v => ?_⟩
            have hcu := simpOr_correct (wiresOf st0.gates (oneEach u v))
              (g.inputs.map (fun i => st0.env.getD i WVal.cf)) hargs_len
              (by simpa [hxs_len] using hargs_b)
            rw [hxs_len, hsg] at hcu
            rw [hcu.2.2.2.2, hargs_eval u v]
            rfl
      unfold stepR
      rcases hsg : simpGate st0.env g (9 + st0.gates.length) with ⟨og, wv⟩
      rw [hsg] at hcore
      cases og with
      | none =>
        simp only
        refine ⟨h1, h2, ?_, ?_⟩
        · intro v hv w hw
          simp only [List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | rfl
          · exact h3 v hv w hw
          · exact hcore.1 w hw
        · intro u v i hi
          rw [wiresOf_append_one]
          simp only [List.length_append, List.length_singleton] at hi
          have hwlen : (wiresOf gs0 (oneEach (rowMap u) (colMap v))).length = st0.env.length := by
            rw [wiresOf_length]; simp [oneEach]; omega
          by_cases hlt : i < st0.env.length
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
            have h4' := h4 u v i hlt
            rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by omega)] at h4'
            exact h4'
          · have heq : i = st0.env.length := by omega
            subst heq
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp only [Nat.sub_self, List.getElem_singleton, hwlen]
            exact hcore.2 u v
      | some g' =>
        simp only
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro g'' hg''
          simp only [List.mem_append, List.mem_singleton] at hg''
          rcases hg'' with hg'' | rfl
          · exact h1 g'' hg''
          · exact ⟨hcore.1, hcore.2.1⟩
        · intro j hj a ha
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hlt : j < st0.gates.length
          · rw [List.getElem_append_left hlt] at ha
            exact h2 j hlt a ha
          · have heq : j = st0.gates.length := by omega
            subst heq
            rw [List.getElem_append_right (by omega)] at ha
            simp only [Nat.sub_self, List.getElem_singleton] at ha
            exact hcore.2.2.1 a ha
        · intro v hv w hw
          simp only [List.mem_append, List.mem_singleton] at hv
          simp only [List.length_append, List.length_singleton]
          rcases hv with hv | rfl
          · have := h3 v hv w hw; omega
          · rw [hcore.2.2.2.1] at hw; cases hw; omega
        · intro u v i hi
          rw [wiresOf_append_one, wiresOf_append_one]
          simp only [List.length_append, List.length_singleton] at hi
          have hwlen : (wiresOf gs0 (oneEach (rowMap u) (colMap v))).length = st0.env.length := by
            rw [wiresOf_length]; simp [oneEach]; omega
          by_cases hlt : i < st0.env.length
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
            rw [wvalEval_getD_append]
            · have h4' := h4 u v i hlt
              rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ (by omega)] at h4'
              exact h4'
            · intro w hw
              rw [hxs_len]
              exact h3 _ (List.getElem_mem hlt) w hw
          · have heq : i = st0.env.length := by omega
            subst heq
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
            simp only [Nat.sub_self, List.getElem_singleton, hwlen, hcore.2.2.2.1, wvalEval]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hxs_len]; simp)]
            rw [List.getElem_append_right (by rw [hxs_len])]
            simp only [hxs_len, Nat.sub_self, List.getElem_singleton]
            exact hcore.2.2.2.2 u v
    have hrec := ih (stepR st0 g) (gs0 ++ [g]) hstep_len htl hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2
    simpa [List.foldl_cons, List.append_assoc] using hrec

def runR_prefix (gs : List Gate) (k : ℕ) : RState :=
  (gs.take k).foldl stepR ⟨initEnv, [], 0⟩

lemma runR_prefix_env_len (gs : List Gate) (k : ℕ) (hk : k ≤ gs.length) :
    (runR_prefix gs k).env.length = 12 + k := by
  have h := runR_env_len (gs.take k)
  rw [List.length_take, Nat.min_eq_left hk] at h
  exact h

lemma take_split_at {α : Type} (l : List α) (j1 j2 : ℕ) (h1 : j1 < j2) (h2 : j2 ≤ l.length) :
    l.take j2 = l.take j1 ++ [l[j1]'(by omega)] ++ (l.drop (j1 + 1)).take (j2 - (j1 + 1)) := by
  have hs : l = l.take (j1 + 1) ++ l.drop (j1 + 1) := (List.take_append_drop (j1 + 1) l).symm
  have ht := congrArg (List.take j2) hs
  rw [List.take_append] at ht
  have hlen : (l.take (j1 + 1)).length = j1 + 1 := by simp; omega
  rw [List.take_of_length_le (by omega : (l.take (j1 + 1)).length ≤ j2), hlen] at ht
  rw [List.take_succ_eq_append_getElem (by omega)] at ht
  exact ht

lemma stepR_env_prefix (st : RState) (g : Gate) (i : ℕ) (hi : i < st.env.length) :
    (stepR st g).env.getD i WVal.cf = st.env.getD i WVal.cf := by
  unfold stepR
  rcases simpGate st.env g (9 + st.gates.length) with ⟨og, wv⟩
  cases og <;>
  · simp only
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
        List.getD_eq_getElem _ _ hi]

lemma foldl_stepR_env_prefix (l : List Gate) (st : RState) (i : ℕ) (hi : i < st.env.length) :
    (l.foldl stepR st).env.getD i WVal.cf = st.env.getD i WVal.cf := by
  induction l generalizing st with
  | nil => rfl
  | cons g tl ih =>
    simp only [List.foldl_cons]
    rw [ih (stepR st g) (by rw [stepR_env_len]; omega), stepR_env_prefix st g i hi]

lemma stepR_elims_le (st : RState) (g : Gate) : st.elims ≤ (stepR st g).elims := by
  unfold stepR
  rcases simpGate st.env g (9 + st.gates.length) with ⟨og, wv⟩
  cases og <;> simp

lemma foldl_stepR_elims_le (l : List Gate) (st : RState) : st.elims ≤ (l.foldl stepR st).elims := by
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons g tl ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (stepR_elims_le st g) (ih (stepR st g))

lemma foldl_stepR_elims_at_two (gs : List Gate) (j1 j2 : ℕ)
    (hj1 : j1 < j2) (hj2 : j2 < gs.length)
    (he1 : (simpGate (runR_prefix gs j1).env (gs[j1]'(by omega)) (9 + (runR_prefix gs j1).gates.length)).1 = none)
    (he2 : (simpGate (runR_prefix gs j2).env (gs[j2]'hj2) (9 + (runR_prefix gs j2).gates.length)).1 = none) :
    2 ≤ (runR gs).elims := by
  have htake2 := take_split_at gs j1 j2 hj1 (Nat.le_of_lt hj2)
  have hst1 : (stepR (runR_prefix gs j1) (gs[j1]'(by omega))).elims = (runR_prefix gs j1).elims + 1 := by
    unfold stepR
    rcases h : simpGate (runR_prefix gs j1).env (gs[j1]'(by omega)) (9 + (runR_prefix gs j1).gates.length) with ⟨og, wv⟩
    rw [h] at he1; cases he1; rfl
  have hle1 : 1 ≤ (runR_prefix gs j2).elims := by
    unfold runR_prefix
    rw [htake2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : 1 ≤ (stepR (runR_prefix gs j1) (gs[j1]'(by omega))).elims := by
      rw [hst1]; omega
    exact Nat.le_trans h1 (foldl_stepR_elims_le _ _)
  have hsplit2 : gs = gs.take j2 ++ [gs[j2]'hj2] ++ gs.drop (j2 + 1) := by
    have := List.take_append_drop (j2 + 1) gs
    rw [List.take_succ_eq_append_getElem hj2] at this
    simpa [List.append_assoc] using this.symm
  have hst2 : (stepR (runR_prefix gs j2) (gs[j2]'hj2)).elims = (runR_prefix gs j2).elims + 1 := by
    unfold stepR
    rcases h : simpGate (runR_prefix gs j2).env (gs[j2]'hj2) (9 + (runR_prefix gs j2).gates.length) with ⟨og, wv⟩
    rw [h] at he2; cases he2; rfl
  unfold runR
  rw [hsplit2, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have h2 : 2 ≤ (stepR (runR_prefix gs j2) (gs[j2]'hj2)).elims := by
    rw [hst2]; omega
  exact Nat.le_trans h2 (foldl_stepR_elims_le _ _)

lemma wiresOf_mono_except (gs : List Gate) (x y : List Bool) (bad : ℕ → Prop)
    (hlen : x.length = y.length)
    (hmono : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hxy : ∀ w, ¬ bad w → (x.getD w false = true → y.getD w false = true))
    (hstep : ∀ j (hj : j < gs.length), ¬ bad (x.length + j) →
      ∀ a ∈ (gs[j]'hj).inputs, ¬ bad a) :
    ∀ w, ¬ bad w → ((wiresOf gs x).getD w false = true → (wiresOf gs y).getD w false = true) := by
  induction gs using List.reverseRecOn with
  | nil => simpa [wiresOf] using hxy
  | append_singleton l g ih =>
    have hmono_l : ∀ g' ∈ l, g'.op = GateOp.and ∨ g'.op = GateOp.or :=
      fun g' hg' => hmono g' (by simp [hg'])
    have hstep_l : ∀ j (hj : j < l.length), ¬ bad (x.length + j) →
        ∀ a ∈ (l[j]'hj).inputs, ¬ bad a := by
      intro j hj hnb a ha
      have h' := hstep j (by simp; omega) hnb
      rw [List.getElem_append_left hj] at h'
      exact h' a ha
    have ih' := ih hmono_l hstep_l
    intro w hnb hwx
    rw [wiresOf_append_one] at hwx
    rw [wiresOf_append_one]
    have hlx : (wiresOf l x).length = x.length + l.length := wiresOf_length l x
    have hly : (wiresOf l y).length = y.length + l.length := wiresOf_length l y
    by_cases hlt : w < x.length + l.length
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)] at hwx
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
      have h1 := ih' w hnb (by rwa [List.getD_eq_getElem _ _ (by omega)])
      rwa [List.getD_eq_getElem _ _ (by omega)] at h1
    · by_cases heq : w = x.length + l.length
      · subst heq
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)] at hwx
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simp only [hlx, hly, hlen, Nat.sub_self, List.getElem_singleton] at hwx ⊢
        have hg_nb : ∀ a ∈ g.inputs, ¬ bad a := by
          have h' := hstep l.length (by simp) hnb
          rw [List.getElem_append_right (by omega)] at h'
          simpa using h'
        rcases hmono g (by simp) with hop | hop
        · rw [hop] at hwx ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
            and_imp, forall_apply_eq_imp_iff₂] at hwx ⊢
          intro a ha
          exact ih' a (hg_nb a ha) (hwx a ha)
        · rw [hop] at hwx ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hwx ⊢
          rcases hwx with ⟨b, ⟨a, ha, rfl⟩, hb⟩
          exact ⟨(wiresOf l y).getD a false, ⟨a, ha, rfl⟩, ih' a (hg_nb a ha) hb⟩
      · rw [List.getD_eq_default _ _ (by simp; omega)] at hwx
        cases hwx

lemma two_elims_of_rep (C : Circuit)
    (hmono : Monotone2 C)
    (hrb : ReadsBack 12 C)
    (hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) C) :
    2 ≤ (runR C.gates).elims := by
  have hmono' : ∀ g ∈ C.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hmono g hg
    exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩
  have hmono_op : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or :=
    fun g hg => (hmono' g hg).1
  have h11 : C.eval (oneEach (f6 1) (f6 1)) = true := (hrep (f6 1) (f6 1)).trans (by decide)
  have h51 : C.eval (oneEach (f6 5) (f6 1)) = false := (hrep (f6 5) (f6 1)).trans (by decide)
  have h10 : C.eval (oneEach (f6 1) (f6 0)) = false := (hrep (f6 1) (f6 0)).trans (by decide)
  have h01 : C.eval (oneEach (f6 0) (f6 1)) = false := (hrep (f6 0) (f6 1)).trans (by decide)
  have h00 : C.eval (oneEach (f6 0) (f6 0)) = true := (hrep (f6 0) (f6 0)).trans (by decide)
  have hbase1 : ∀ i : Fin 12, i.val ≠ 1 →
      (oneEach (f6 1) (f6 1)).getD i.val false = true →
      (oneEach (f6 5) (f6 1)).getD i.val false = true := by decide
  have hbase7 : ∀ i : Fin 12, i.val ≠ 7 →
      (oneEach (f6 1) (f6 1)).getD i.val false = true →
      (oneEach (f6 1) (f6 0)).getD i.val false = true := by decide
  have hout_ne1 : C.output ≠ 1 := by
    intro h
    have : (wiresOf C.gates (oneEach (f6 1) (f6 0))).getD 1 false = true := by
      have hlen : 1 < (oneEach (f6 1) (f6 0)).length := by decide
      have : ∀ l : List Gate, (wiresOf l (oneEach (f6 1) (f6 0))).getD 1 false =
          (oneEach (f6 1) (f6 0)).getD 1 false := by
        intro l
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l g ih =>
          rw [wiresOf_append_one]
          have hlt : 1 < (wiresOf l (oneEach (f6 1) (f6 0))).length := by
            rw [wiresOf_length]; omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
              ← List.getD_eq_getElem _ _ hlt]
          exact ih
      rw [this C.gates]; decide
    simp only [Circuit.eval, Circuit.wires, h] at h10
    exact Bool.false_ne_true (h10.symm.trans this)
  have hout_ne7 : C.output ≠ 7 := by
    intro h
    have : (wiresOf C.gates (oneEach (f6 0) (f6 1))).getD 7 false = true := by
      have hlen : 7 < (oneEach (f6 0) (f6 1)).length := by decide
      have : ∀ l : List Gate, (wiresOf l (oneEach (f6 0) (f6 1))).getD 7 false =
          (oneEach (f6 0) (f6 1)).getD 7 false := by
        intro l
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l g ih =>
          rw [wiresOf_append_one]
          have hlt : 7 < (wiresOf l (oneEach (f6 0) (f6 1))).length := by
            rw [wiresOf_length]; omega
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
              ← List.getD_eq_getElem _ _ hlt]
          exact ih
      rw [this C.gates]; decide
    simp only [Circuit.eval, Circuit.wires, h] at h01
    exact Bool.false_ne_true (h01.symm.trans this)
  have hex1 : ∃ j, ∃ hj : j < C.gates.length, 1 ∈ (C.gates[j]'hj).inputs := by
    by_contra hno
    push_neg at hno
    have hm := wiresOf_mono_except C.gates
      (oneEach (f6 1) (f6 1)) (oneEach (f6 5) (f6 1))
      (fun w => w = 1) (by decide) hmono_op
      (by
        intro w hw
        by_cases hlt : w < 12
        · exact hbase1 ⟨w, hlt⟩ hw
        · intro h
          rw [List.getD_eq_default _ _ (by simp [oneEach]; omega)] at h
          cases h)
      (by
        intro j hj _ a ha h1
        subst h1
        exact hno j hj ha)
      C.output hout_ne1
    simp only [Circuit.eval, Circuit.wires] at h11 h51
    have := hm h11
    exact Bool.false_ne_true (h51.symm.trans this)
  have hex7 : ∃ j, ∃ hj : j < C.gates.length, 7 ∈ (C.gates[j]'hj).inputs := by
    by_contra hno
    push_neg at hno
    have hm := wiresOf_mono_except C.gates
      (oneEach (f6 1) (f6 1)) (oneEach (f6 1) (f6 0))
      (fun w => w = 7) (by decide) hmono_op
      (by
        intro w hw
        by_cases hlt : w < 12
        · exact hbase7 ⟨w, hlt⟩ hw
        · intro h
          rw [List.getD_eq_default _ _ (by simp [oneEach]; omega)] at h
          cases h)
      (by
        intro j hj _ a ha h7
        subst h7
        exact hno j hj ha)
      C.output hout_ne7
    simp only [Circuit.eval, Circuit.wires] at h11 h10
    have := hm h11
    exact Bool.false_ne_true (h10.symm.trans this)
  have henv1 : ∀ k, (runR_prefix C.gates k).env.getD 1 WVal.cf = WVal.cf := by
    intro k
    exact foldl_stepR_env_prefix _ ⟨initEnv, [], 0⟩ 1 (by simp [initEnv])
  have henv7 : ∀ k, (runR_prefix C.gates k).env.getD 7 WVal.cf = WVal.cf := by
    intro k
    exact foldl_stepR_env_prefix _ ⟨initEnv, [], 0⟩ 7 (by simp [initEnv])
  rcases hex1 with ⟨j1, hj1, hmem1⟩
  rcases hex7 with ⟨j2, hj2, hmem7⟩
  by_cases hne : j1 ≠ j2
  · have hpair : ∃ (a b : ℕ) (ha : a < C.gates.length) (hb : b < C.gates.length), a < b ∧
        (1 ∈ (C.gates[a]'ha).inputs ∨ 7 ∈ (C.gates[a]'ha).inputs) ∧
        (1 ∈ (C.gates[b]'hb).inputs ∨ 7 ∈ (C.gates[b]'hb).inputs) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨j1, j2, hj1, hj2, hlt, Or.inl hmem1, Or.inr hmem7⟩
      · exact ⟨j2, j1, hj2, hj1, hgt, Or.inr hmem7, Or.inl hmem1⟩
    rcases hpair with ⟨a, b, ha, hb, hab, ha_m, hb_m⟩
    apply foldl_stepR_elims_at_two C.gates a b hab hb
    · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem ha)) (hmono' _ (List.getElem_mem ha)).2
      rcases ha_m with h | h
      · exact ⟨1, h, Or.inl (henv1 a)⟩
      · exact ⟨7, h, Or.inl (henv7 a)⟩
    · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem hb)) (hmono' _ (List.getElem_mem hb)).2
      rcases hb_m with h | h
      · exact ⟨1, h, Or.inl (henv1 b)⟩
      · exact ⟨7, h, Or.inl (henv7 b)⟩
  · push_neg at hne
    subst hne
    by_cases hex_other : ∃ j', ∃ hj' : j' < C.gates.length, j' ≠ j1 ∧
        (1 ∈ (C.gates[j']'hj').inputs ∨ 7 ∈ (C.gates[j']'hj').inputs)
    · rcases hex_other with ⟨j', hj', hne', hm'⟩
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
      · apply foldl_stepR_elims_at_two C.gates j' j1 hlt hj1
        · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem _)) (hmono' _ (List.getElem_mem _)).2
          rcases hm' with h | h
          · exact ⟨1, h, Or.inl (henv1 j')⟩
          · exact ⟨7, h, Or.inl (henv7 j')⟩
        · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem _)) (hmono' _ (List.getElem_mem _)).2
          exact ⟨1, hmem1, Or.inl (henv1 j1)⟩
      · apply foldl_stepR_elims_at_two C.gates j1 j' hgt hj'
        · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem _)) (hmono' _ (List.getElem_mem _)).2
          exact ⟨1, hmem1, Or.inl (henv1 j1)⟩
        · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem _)) (hmono' _ (List.getElem_mem _)).2
          rcases hm' with h | h
          · exact ⟨1, h, Or.inl (henv1 j')⟩
          · exact ⟨7, h, Or.inl (henv7 j')⟩
    · push_neg at hex_other
      have hno1_other : ∀ j (hj : j < C.gates.length), j ≠ j1 → 1 ∉ (C.gates[j]'hj).inputs :=
        fun j hj hne => (hex_other j hj hne).1
      have hg_ins : (C.gates[j1]'hj1).inputs = [1, 7] ∨ (C.gates[j1]'hj1).inputs = [7, 1] := by
        have hlen := (hmono' _ (List.getElem_mem hj1)).2
        rcases h : (C.gates[j1]'hj1).inputs with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, tl⟩⟩⟩
        · rw [h] at hmem1; simp at hmem1
        · rw [h] at hmem1 hmem7; simp at hmem1 hmem7; omega
        · rw [h] at hmem1 hmem7; simp at hmem1 hmem7
          rcases hmem1 with rfl | rfl <;> rcases hmem7 with h7 | h7
          · omega
          · subst h7; exact Or.inl rfl
          · subst h7; exact Or.inr rfl
          · omega
        · rw [h] at hlen; simp at hlen
      have hg_and : (C.gates[j1]'hj1).op = GateOp.and := by
        rcases hmono_op _ (List.getElem_mem hj1) with hop | hop
        · exact hop
        · exfalso
          have hm : ∀ w, w ≠ 1 →
              (wiresOf C.gates (oneEach (f6 1) (f6 1))).getD w false = true →
              (wiresOf C.gates (oneEach (f6 5) (f6 1))).getD w false = true := by
            have hprefix : ∀ k ≤ C.gates.length, ∀ w, w ≠ 1 →
                (wiresOf (C.gates.take k) (oneEach (f6 1) (f6 1))).getD w false = true →
                (wiresOf (C.gates.take k) (oneEach (f6 5) (f6 1))).getD w false = true := by
              intro k
              induction k with
              | zero =>
                intro _ w hw
                simp only [List.take_zero, wiresOf, List.foldl_nil]
                by_cases hlt : w < 12
                · exact hbase1 ⟨w, hlt⟩ hw
                · intro h; rw [List.getD_eq_default _ _ (by simp [oneEach]; omega)] at h; cases h
              | succ k ih =>
                intro hk w hw hwx
                have hk' : k < C.gates.length := by omega
                rw [List.take_succ_eq_append_getElem hk', wiresOf_append_one] at hwx
                rw [List.take_succ_eq_append_getElem hk', wiresOf_append_one]
                have hlx : (wiresOf (C.gates.take k) (oneEach (f6 1) (f6 1))).length = 12 + k := by
                  rw [wiresOf_length]; simp [oneEach]; omega
                have hly : (wiresOf (C.gates.take k) (oneEach (f6 5) (f6 1))).length = 12 + k := by
                  rw [wiresOf_length]; simp [oneEach]; omega
                by_cases hlt : w < 12 + k
                · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)] at hwx
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega)]
                  have h1 := ih (by omega) w hw (by rwa [List.getD_eq_getElem _ _ (by omega)])
                  rwa [List.getD_eq_getElem _ _ (by omega)] at h1
                · by_cases heq : w = 12 + k
                  · subst heq
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)] at hwx
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
                    simp only [hlx, hly, Nat.sub_self, List.getElem_singleton] at hwx ⊢
                    by_cases hkj : k = j1
                    · subst hkj
                      have h7y : (wiresOf (C.gates.take k) (oneEach (f6 5) (f6 1))).getD 7 false = true := by
                        have : ∀ l : List Gate, (wiresOf l (oneEach (f6 5) (f6 1))).getD 7 false =
                            (oneEach (f6 5) (f6 1)).getD 7 false := by
                          intro l
                          induction l using List.reverseRecOn with
                          | nil => rfl
                          | append_singleton l g ih2 =>
                            rw [wiresOf_append_one]
                            have hlt7 : 7 < (wiresOf l (oneEach (f6 5) (f6 1))).length := by
                              rw [wiresOf_length]; simp [oneEach]; omega
                            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt7,
                                ← List.getD_eq_getElem _ _ hlt7]
                            exact ih2
                        rw [this]; decide
                      rw [hop]
                      rcases hg_ins with hi | hi <;> simp only [hi, List.map_cons, List.map_nil, GateOp.eval,
                        List.any_cons, List.any_nil, id_eq, h7y, Bool.true_or, Bool.or_true]
                    · rcases hmono_op _ (List.getElem_mem hk') with hopk | hopk
                      · rw [hopk] at hwx ⊢
                        simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
                          and_imp, forall_apply_eq_imp_iff₂] at hwx ⊢
                        intro a ha
                        have ha_ne1 : a ≠ 1 := fun h1 => hno1_other k hk' hkj (h1 ▸ ha)
                        exact ih (by omega) a ha_ne1 (hwx a ha)
                      · rw [hopk] at hwx ⊢
                        simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hwx ⊢
                        rcases hwx with ⟨b, ⟨a, ha, rfl⟩, hb⟩
                        have ha_ne1 : a ≠ 1 := fun h1 => hno1_other k hk' hkj (h1 ▸ ha)
                        exact ⟨_, ⟨a, ha, rfl⟩, ih (by omega) a ha_ne1 hb⟩
                  · rw [List.getD_eq_default _ _ (by simp; omega)] at hwx; cases hwx
            simpa [List.take_length] using hprefix C.gates.length (Nat.le_refl _)
          simp only [Circuit.eval, Circuit.wires] at h11 h51
          exact Bool.false_ne_true (h51.symm.trans (hm C.output hout_ne1 h11))
      have hout_nej : C.output ≠ 12 + j1 := by
        intro h
        have hv00 : (wiresOf C.gates (oneEach (f6 0) (f6 0))).getD (12 + j1) false = false := by
          have hsp : C.gates = C.gates.take j1 ++ [C.gates[j1]'hj1] ++ C.gates.drop (j1 + 1) := by
            have := List.take_append_drop (j1 + 1) C.gates
            rw [List.take_succ_eq_append_getElem hj1] at this
            simpa [List.append_assoc] using this.symm
          have hpref_len : (wiresOf (C.gates.take j1) (oneEach (f6 0) (f6 0))).length = 12 + j1 := by
            rw [wiresOf_length]; simp [oneEach]; omega
          have hkeep : ∀ l : List Gate, ∀ xs : List Bool, 12 + j1 < xs.length →
              (wiresOf l xs).getD (12 + j1) false = xs.getD (12 + j1) false := by
            intro l
            induction l using List.reverseRecOn with
            | nil => intro xs _; rfl
            | append_singleton l g ih2 =>
              intro xs hlt
              rw [wiresOf_append_one]
              have hlt' : 12 + j1 < (wiresOf l xs).length := by rw [wiresOf_length]; omega
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt',
                  ← List.getD_eq_getElem _ _ hlt']
              exact ih2 xs hlt
          rw [hsp]
          have hfold : wiresOf ((C.gates.take j1 ++ [C.gates[j1]'hj1]) ++ C.gates.drop (j1 + 1))
              (oneEach (f6 0) (f6 0)) =
              wiresOf (C.gates.drop (j1 + 1))
                (wiresOf (C.gates.take j1 ++ [C.gates[j1]'hj1]) (oneEach (f6 0) (f6 0))) := by
            unfold wiresOf; rw [List.foldl_append]
          rw [hfold, hkeep]
          · rw [wiresOf_append_one, List.getD_eq_getElem _ _ (by rw [List.length_append, hpref_len]; simp),
                List.getElem_append_right (by omega)]
            simp only [hpref_len, Nat.sub_self, List.getElem_singleton]
            have h1_00 : (wiresOf (C.gates.take j1) (oneEach (f6 0) (f6 0))).getD 1 false = false := by
              have : ∀ l : List Gate, (wiresOf l (oneEach (f6 0) (f6 0))).getD 1 false =
                  (oneEach (f6 0) (f6 0)).getD 1 false := by
                intro l
                induction l using List.reverseRecOn with
                | nil => rfl
                | append_singleton l g ih2 =>
                  rw [wiresOf_append_one]
                  have hlt1 : 1 < (wiresOf l (oneEach (f6 0) (f6 0))).length := by
                    rw [wiresOf_length]; simp [oneEach]; omega
                  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt1,
                      ← List.getD_eq_getElem _ _ hlt1]
                  exact ih2
              rw [this]; decide
            rw [hg_and]
            rcases hg_ins with hi | hi <;> simp only [hi, List.map_cons, List.map_nil, GateOp.eval,
              List.all_cons, List.all_nil, id_eq, h1_00, Bool.false_and, Bool.and_false]
          · rw [wiresOf_length]; simp [oneEach]; omega
        simp only [Circuit.eval, Circuit.wires, h] at h00
        exact Bool.false_ne_true (hv00.symm.trans h00)
      have hex_cons : ∃ j2, ∃ hj2 : j2 < C.gates.length, j1 < j2 ∧ (12 + j1) ∈ (C.gates[j2]'hj2).inputs := by
        by_contra hno
        push_neg at hno
        have hm := wiresOf_mono_except C.gates
          (oneEach (f6 1) (f6 1)) (oneEach (f6 5) (f6 1))
          (fun w => w = 1 ∨ w = 12 + j1) (by decide) hmono_op
          (by
            intro w hw
            by_cases hlt : w < 12
            · exact hbase1 ⟨w, hlt⟩ (fun h => hw (Or.inl h))
            · intro h; rw [List.getD_eq_default _ _ (by simp [oneEach]; omega)] at h; cases h)
          (by
            intro j hj hnb a ha
            have hne : j ≠ j1 := by
              intro h; subst h; exact hnb (Or.inr (by simp [oneEach]))
            intro hbad
            rcases hbad with rfl | rfl
            · exact hno1_other j hj hne ha
            · have hrb_j := hrb j hj (12 + j1)
              have hgt : j1 < j := by
                have hga : (gateAt C j).inputs = (C.gates[j]'hj).inputs := by
                  simp [gateAt, List.getElem?_eq_getElem hj]
                rw [hga] at hrb_j
                have := hrb_j ha
                omega
              exact hno j hj hgt ha)
          C.output (by intro h; rcases h with h | h; exact hout_ne1 h; exact hout_nej h)
        simp only [Circuit.eval, Circuit.wires] at h11 h51
        exact Bool.false_ne_true (h51.symm.trans (hm h11))
      rcases hex_cons with ⟨j2, hj2, hlt, hmem_j1⟩
      have hj1_cf : (runR_prefix C.gates j2).env.getD (12 + j1) WVal.cf = WVal.cf := by
        have htake := take_split_at C.gates j1 j2 hlt (Nat.le_of_lt hj2)
        have hlen1 : (runR_prefix C.gates j1).env.length = 12 + j1 :=
          runR_prefix_env_len C.gates j1 (Nat.le_of_lt hj1)
        have hsg : simpGate (runR_prefix C.gates j1).env (C.gates[j1]'hj1) (9 + (runR_prefix C.gates j1).gates.length) =
            (none, WVal.cf) := by
          simp only [simpGate, hg_and]
          rcases hg_ins with hi | hi
          · rw [hi]; simp only [List.map_cons, List.map_nil, henv1, henv7]; rfl
          · rw [hi]; simp only [List.map_cons, List.map_nil, henv1, henv7]; rfl
        have hstep1 : (stepR (runR_prefix C.gates j1) (C.gates[j1]'hj1)).env.getD (12 + j1) WVal.cf = WVal.cf := by
          unfold stepR
          rw [hsg]
          simp only
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
          simp [hlen1]
        have hstep1_len : 12 + j1 < (stepR (runR_prefix C.gates j1) (C.gates[j1]'hj1)).env.length := by
          rw [stepR_env_len, hlen1]; omega
        change (List.foldl stepR ⟨initEnv, [], 0⟩ (C.gates.take j2)).env.getD (12 + j1) WVal.cf = WVal.cf
        rw [htake, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
        change (List.foldl stepR (stepR (runR_prefix C.gates j1) (C.gates[j1]'hj1))
            ((C.gates.drop (j1 + 1)).take (j2 - (j1 + 1)))).env.getD (12 + j1) WVal.cf = WVal.cf
        rw [foldl_stepR_env_prefix _ _ _ hstep1_len, hstep1]
      apply foldl_stepR_elims_at_two C.gates j1 j2 hlt hj2
      · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem _)) (hmono' _ (List.getElem_mem _)).2
        exact ⟨1, hmem1, Or.inl (henv1 j1)⟩
      · apply simpGate_elim_of_const _ _ _ (hmono_op _ (List.getElem_mem _)) (hmono' _ (List.getElem_mem _)).2
        exact ⟨12 + j1, hmem_j1, Or.inl hj1_cf⟩

end PEqualNP.Outside.L_meta_115671_aux

theorem PEqualNP.Outside.L_meta_115671 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 9 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 4) (j : Fin 5) => Nat.testBit 834645 (5 * i.val + j.val)) C)) →
  ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 829702313 (6 * i.val + j.val)) C) := by
  intro hno4 h6
  rcases h6 with ⟨C, hmono, hrb, hsize, hrep⟩
  have hmono' : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have h := hmono g hg
    exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩
  have hinv := PEqualNP.Outside.L_meta_115671_aux.runR_inv C.gates hmono'
  have helim := PEqualNP.Outside.L_meta_115671_aux.two_elims_of_rep C hmono hrb hrep
  have hcnt := PEqualNP.Outside.L_meta_115671_aux.runR_count C.gates
  set st := PEqualNP.Outside.L_meta_115671_aux.runR C.gates
  have hsub_match : ∀ (u : Fin 4) (v : Fin 5),
      Nat.testBit 829702313 (6 * (PEqualNP.Outside.L_meta_115671_aux.rowMap u).val +
        (PEqualNP.Outside.L_meta_115671_aux.colMap v).val) =
      Nat.testBit 834645 (5 * u.val + v.val) := by
    decide
  have hout_lt : C.output < 12 + C.gates.length := by
    by_contra hge
    have h00 := hrep (PEqualNP.Outside.L_meta_115671_aux.f6 0) (PEqualNP.Outside.L_meta_115671_aux.f6 0)
    simp only [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires] at h00
    have hlen : (PEqualNP.Outside.L_meta_115671_aux.wiresOf C.gates
        (PEqualNP.Represents.oneEach (PEqualNP.Outside.L_meta_115671_aux.f6 0)
          (PEqualNP.Outside.L_meta_115671_aux.f6 0))).length = 12 + C.gates.length := by
      rw [PEqualNP.Outside.L_meta_115671_aux.wiresOf_length]; simp [PEqualNP.Represents.oneEach]
    have hdef : (PEqualNP.Outside.L_meta_115671_aux.wiresOf C.gates
        (PEqualNP.Represents.oneEach (PEqualNP.Outside.L_meta_115671_aux.f6 0)
          (PEqualNP.Outside.L_meta_115671_aux.f6 0))).getD C.output false = false :=
      List.getD_eq_default _ _ (by rw [hlen]; omega)
    exact Bool.false_ne_true (hdef.symm.trans h00)
  have hout_eval : ∀ (u : Fin 4) (v : Fin 5),
      PEqualNP.Outside.L_meta_115671_aux.wvalEval
        (PEqualNP.Outside.L_meta_115671_aux.wiresOf st.gates (PEqualNP.Represents.oneEach u v))
        (st.env.getD C.output PEqualNP.Outside.L_meta_115671_aux.WVal.cf) =
      Nat.testBit 834645 (5 * u.val + v.val) := by
    intro u v
    rw [hinv.2.2.2 u v C.output hout_lt, ← hsub_match u v]
    exact hrep (PEqualNP.Outside.L_meta_115671_aux.rowMap u) (PEqualNP.Outside.L_meta_115671_aux.colMap v)
  rcases hwo : st.env.getD C.output PEqualNP.Outside.L_meta_115671_aux.WVal.cf with _ | _ | w
  · have h0 := hout_eval (PEqualNP.Outside.L_meta_115671_aux.f4 0) (PEqualNP.Outside.L_meta_115671_aux.f5 0)
    rw [hwo] at h0
    exact Bool.false_ne_true h0
  · have h0 := hout_eval (PEqualNP.Outside.L_meta_115671_aux.f4 0) (PEqualNP.Outside.L_meta_115671_aux.f5 1)
    rw [hwo] at h0
    exact Bool.false_ne_true h0.symm
  · apply hno4
    refine ⟨⟨st.gates, w⟩, ?_, ?_, ?_, ?_⟩
    · intro g' hg'
      have h := hinv.1 g' hg'
      exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1, h.2⟩
    · intro j hj a ha
      have hga : (PEqualNP.MetaComplexity.NestedCover.gateAt ⟨st.gates, w⟩ j).inputs =
          (st.gates[j]'hj).inputs := by
        simp [PEqualNP.MetaComplexity.NestedCover.gateAt, List.getElem?_eq_getElem hj]
      rw [hga] at ha
      exact hinv.2.1 j hj a ha
    · change st.gates.length ≤ 12
      change C.gates.length ≤ 14 at hsize
      omega
    · intro u v
      have h := hout_eval u v
      rw [hwo] at h
      exact h
