import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60778

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

theorem twolitLower {n rows budget : Nat} (pair : Fin rows → Fin n × Fin n)
    (raw : List (BitVec rows)) (goal : BitVec rows) (mask : Nat)
    (hraw : ∀ r, raw.map (fun w => w.getLsbD r.val) =
      List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))
    (hgoal : ∀ r, goal.getLsbD r.val =
      mask.testBit (n * min (pair r).1.val (pair r).2.val + max (pair r).1.val (pair r).2.val))
    (claim : Lower (fullMask rows) (raw.map BitVec.toNat) goal.toNat (budget + 1))
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (fan : PEqualNP.MetaComplexity.FanInTwo C) (size : C.size ≤ budget)
    (eval : ∀ i j : Fin n, C.eval (List.ofFn (fun k : Fin n => decide (k = i ∨ k = j))) =
      mask.testBit (n * min i.val j.val + max i.val j.val)) : False := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates fan
  let bank := C.gates.foldl hcsStep raw
  have same : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin rows := ⟨i, hi⟩
    have he := eval (pair r).1 (pair r).2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))).getD C.output false =
      _ at he
    rw [← hraw r, ← hcsFoldBits raw r C.gates fan] at he
    rw [hgoal r, ← he, ← hcsGetDBit]
  have hit : AvailableWord (fullMask rows) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : bank[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have h := claim vs built hit
  have hs : C.gates.length ≤ budget := size
  omega

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
def sGoal : Nat := 0x5def9
def s0Mask : Nat := 0x100463
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0x82828060081428000a02802060a0140200, 8)
def s0Witnesses := unpackWitnesses s0StockWords [2580, 262145]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x84142 0xd8a202080e003 5 2 10 2 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x45c6 i
def s0Tags := dagTraceTags s0Mask 8 (dagTagBases s0StockWords 0xaacc33 0x5aa5a5 8) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s0Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x100002, 0), (0x1, 6), (0x20, 5)], [(0x40, 6), (0x400, 5)])], s0Move0Map, s0Move0Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 3 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 3 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 3 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 3 s0States s0Moves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 3 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 3 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0x104825
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x128540
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 3, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 17, 20, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s2Sample : (Nat × Nat) := (0x220f0402828060403c280a08818280f088281006, 9)
def s2Witnesses := unpackWitnesses s2StockWords [5140, 265224, 531985]
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x60c183059a3260c08100781 0x5b1850184810431c3e20331e2b192314181d100d08080007 7 3 11 4 1 5
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x6310061c08331c5c402c7858c8b14103a203440408070 i
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2StockWords 0x24a48db 0x57b56a1 9) 4 s2Data
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 21 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 12 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 4 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 12 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 8 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 12 s2States s2Moves s2Links 0) s2StockWords 4 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 12 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 12 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp [s2Cuts]
def s3Mask : Nat := 0x1c6800
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerRelabelMasked s3Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x99cf
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 7, 11, 12, 15, 0, 0, 0, 0, 0, 1, 2, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s4Sample : (Nat × Nat) := (0x100f01030020b0401c04060080c10000103c020c0402c040700818100301000020f04030040b0081c10060100c0200, 21)
def s4Witnesses := unpackWitnesses s4StockWords [3073, 262145, 524290, 789512]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s4Tags := dagTraceTags s4Mask 21 (dagTagBases s4StockWords 0xc58b13870e060c180c183 0x9249224924adb6dadb6db 21) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 21 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 1 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 4 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 1 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States s4Moves s4Links 0) s4StockWords 4 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp [s4Cuts]
def s5Mask : Nat := 0x42ad7
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerRelabelMasked s5Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s6Mask : Nat := 0x12856b
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 7, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s0Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 10, 15, 0, 0, 0, 0, 0, 0, 1, 8, 17, 20, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s6Sample : (Nat × Nat) := (0x83c280a0881810050080c28000a03c220a0401802050a00c22000883c100a0081828050880c10000403c020a0a01822050400c0200, 24)
def s6Witnesses := unpackWitnesses s6StockWords [2580, 262145, 527368, 794129]
def s6Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa4148290520a4148290520a4148290520a2344288510a03402714e09c1346684d09832c650c9192111620431843046084108210420841082104200be27c0f45bb370668bd1782874c48ccf29a428c3980e801 0x1d00e390106ec50e0ca1b98c300285e020d8041a808366206a63ac4c51a00eb300864638c8ca188082f01060c48bc0a15c9a2992c5cc4a80c95698e9731426054b24b15b102a3252a628a64b12994a8319286289e4b13313256204263c7cc64d18a1001e486508c0411498213341e038824b0fb14996203c65474040e4981b6343465064c60c313176202c65454c78a18a0e01227258498948b10100291e022380206c968c92c16c56298a84b100832b0e65218c9c298f843190662a08c50080f0000f 11 4 12 6 1 5
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x72f010acca2931899881e31d78075e00878ca1b01069891002841894d31d364b0b6202cc94b92c28c64a92c21898862020ca070101e4c063341a4b0562914ca85010164c0463410ca043181189836200cca8331e0cc50392c098942620080a4201108020292d064b0162b058a8162004cac132904c9c131f04c64131504c50101e0403c0 i
def s6Tags := dagTraceTags s6Mask 24 (dagTagBases s6StockWords 0x5145148a28a26186181c71c7 0x67398c319ce698c673884211 24) 6 s6Data
def s6States := dagTrace s6Mask s6StockWords 6 s6Data
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s6Moves := dagMoves s6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Autos : DagMovesOK s6Mask s6Goal 21 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 59 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 6 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 59 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 16 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 59 s6States s6Moves s6Links 0) s6StockWords 6 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block16 : treeBlock 16 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block32 : treeBlock 32 16 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block48 : treeBlock 48 11 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 59 s6Check = true := (@treeBlock_merge 0 32 27 s6Check (@treeBlock_merge 0 16 16 s6Check s6Block0 s6Block16) (@treeBlock_merge 32 16 11 s6Check s6Block32 s6Block48))
theorem s6Known : Known s6Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 7 := by
  apply lowerDag _ _ _ _ s6Autos _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s7Mask : Nat := 0x1c0673
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 4, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 6, 9, 10, 18, 0, 0, 0, 0, 0, 1, 19, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : (Nat × Nat) := (0x28120982802090a018260500810280009848020a0a02426060081428040980002120a0282609008182805098100200, 21)
def s7Witnesses := unpackWitnesses s7StockWords [2580, 262145, 795667]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb42d0b42d0b42d0b42d0b42d0b42d0b42c1b02c0b02c0b02b1ac2749862484601789c2611080b802 0x1e31874ca3c31dc8c51c01d48021b32469881931ac4c51400860071700c5cc71602855891401c4cc6923144404500083e4b0e62ab4ca6c31dacc50d02930074b008298849620a0c7e731d98c6e331588c50801f1c074601b1404c400f0c02420080403c000b 10 4 12 5 1 5
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x18c48ca1803aa3244b1020c690038731c2814158908038431a198a0c0446010392c1315080a4403a2008131085880203e101d080d8404c201e100908040403c00160 i
def s7Tags := dagTraceTags s7Mask 21 (dagTagBases s7StockWords 0x4891252a549c38701c387 0xdb6db2492489249249249 21) 5 s7Data
def s7States := dagTrace s7Mask s7StockWords 5 s7Data
def s7Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s7Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1c0002, 0), (0x1, 6), (0x30, 5)], [(0x40, 6), (0x600, 5)])], s7Move0Map, s7Move0Inverse)]
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 21 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 31 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 5 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 31 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 16 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 31 s7States s7Moves s7Links 0) s7StockWords 5 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block16 : treeBlock 16 15 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 31 s7Check = true := (@treeBlock_merge 0 16 15 s7Check s7Block0 s7Block16)
theorem s7Known : Known s7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply lowerDag _ _ _ _ s7Autos _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s8Mask : Nat := 0x12d82d
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 3, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 6, s8Goal)
def s8Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply lowerRelabelMasked s8Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x1c6835
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply lowerRelabelMasked s9Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x12ddef
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 2, 3, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 9, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s8Fact, s2Fact, s4Fact, s0Fact, s1Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 7, 10, 11, 12, 14, 15, 0, 0, 1, 2, 8, 17, 20, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s10Sample : (Nat × Nat) := (0x403c040e00830280b0882810070101802050a00c22000103c020e0a030220b0402804070081828050880c10000083c280e08830100b0102802070a01822050400c04000a03c220e04030040b0082828070881810050100c0200, 40)
def s10Witnesses := unpackWitnesses s10StockWords [2580, 262145, 524290, 789512, 1056273]
def s10Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x91809180918091809180918091809180918091809180918091809180918091619160916091419121910191009100910091009100910091009100910090e190e090e0908390809061906090609041902190018fe18fe08f838f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f808f618f418f408f218f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f208f018ee18ec18ea18ea08e818e808e808e808e808e808e618e608e418e408e408e408e218e208e208e018de18de08de08de08de08de08dc18dc08da18da08da08da08da08da08da08da08da08da08da08da08da08da08da08da08d818d618d608d418d408d218d018ce18cc18ca18ca08ca08c628c608c608c608c608c608c608c418c028b088ae18ae08ae08ae08ae08ae08ae08ae08ae08aa28aa08aa08aa08a438a218a018a0089c28982896189228901882788208801880087e187e0874587408740872187208720872086e286c185c8854484868480842383a48362824982408240824082408240824082408240824082218201820081e181c181c081a181818180816181608141812181018100810080e180c180c080c080c080c080c080c080a180a080a080818080806180418040804080217fe27fc17fc07fc07fc07fc07fc07fc07fa17fa07f817f617f227f017f007f007ec27ea17e817e617e607e227e207e207e207e207e207e017de17da27da07da07da07da07da07da07da07da07da07da07d627d227ce27ce07ce07cc17ca17ca07c437c407c217c017c007be17be07b647b607b607b607b607b607b607ae47ac17aa17a817a807a807a807a617a417a217a017a0079e179e079e079e07964796079417921790178e178c178c078827842780277a377817742770276e1762676017600760075e175c175c075a175817580754274e374c1748274807461740373e173e073647341732172e272e072a2728172617222720171e171e070c970c070c070c070c070c070c070c070c070c070c070c070c070c070c070c070c070c070a170817061704170217001700070006fc26fa16f816f616f226f016e466e406e406e406e406de36da26cc76c826be56b456b406b406b406a6769c569c069636903690068e168a26881684268406802670866a3668166806661664166406548654064a56481642363e263c163a16362634162a5628162616222620161c260a960245fa45f055ee15ea25ea05e625dc55d825c2b5c015ae959aa59a0586a580357c256c8558a54e5532e514f4f6f4f414f214e474e404da54d434cc44ca14c624c604c604c604bc54b634b414b404b024a654a2249c348e748e04845480247e1476446a646624641454844c444824480448043e543a243a04343430242e142c14263424141e341c141a141a040a840a040623f2a3ee23de83dc13d633ce43ca23c053be13b453a673a0339c238c838c0380637c236c836823569350334653441330a3284322331a4316231413102310030e13083302330012fe12e2e2dc32da12ca82c622b872b802b042ac22aa12a62298728c6288227c62782266925e4246c227020cd1f4c1e671de41d071b2f18f2170f158c142b11570fcc0dd00c4c0a310830066e048f02ce00350001 0x4c4650978c713099426131c4c06489818812f18a2570084bc63897d8912f19425b6284ba648970c692d98a2560084b40209640412c00825a01c4b00389698912c9922586284ae0389580412b80625601c4660688a24b11881a24c31c49663891cc712318e24531c48863890cc712019a24033443e0509518c12ab1a2423344a925894d8a52831024a32a4826508b40a5030089f30084a46509418a11f99a23d3344580688140412899a23c3284a0c688ecca12731a24f32849b2689398911c98e23832849cc4c9358812498f23731c45403a810044f88042353284992609324b12418a23402949603a7c00212518c24933449064891a4c1224962476294806548f8c951d18a21b02a41e0527bc0212349623631448a03a7b802122496243626484632904c611a98a1ed0084812588fd880f600423e92c476c408f4044f580423c6344766308e98811c99523832946e6508d8c691a98a2180124140227a80211981423101c4460508880a11a18e1ff010468c608cc0a11849a2320284620388c18a11798e22931c45cc608b58911600e22b930454c688a58c11298e2230344440688a24d11399422792c44c668890c711331822532844926088cc711100e2210104420208800a10e00821f0284360208780a10d00821d01c4320208800710e81a21f92c43c64a874c510e00e21903443005086e4b10d312a1962043001085a4b10a18ea093143fc0248564c10b31a21593042b26085cc710b98e21231c42d2688564b10898ea083143fa024840c710798e20e31c41a638830c710a4981fc010426c607ec041091941fa010423268830cd0fc8081f80104166687dc041051941f6010420c6083e4b10731320d625418c4082cc650518a209624410c5081d8a101b1420031c4066607f00d1039981fb0343fe050819891011921f802840a0388118d10098c1f601c3ea05080e4b101314a016204006547d0070ff80e1fb6343fec507fa4c0fe00e1fb01c3f40387f64d0fc80e1f501c3e80207f24b0fdb151fa6253f2c407e0ca4fb98c9f63143ea0527d0020f80081ef0103dc0207b4040f600e1ec01c3e66307b40a0f94981ec0283d60507c4ca0f500e1f03243dec407b8c68f698a1ec0123d601a7a8020c281a9e90291ca0107a18a0f38141da92c3ccc54710c74c618a1e502a3c8052390020f18148e30083b987075d8d8a601b1240351c401076f0e0eb31b1c231d3166285700d8eee1c1e2635382652628c50c201a9e101d1c20107770e0e018e98931424406a380020c101a9590291be0106040d4ac0148de0083c0c405580a46e8041df92c3a8c685040d0ed6201de9303bb262770ca4df18e9883143b206a7600c8ed8148db0083b52586000a46c8040d80083b38707630e0eae1c1d492c36866a75cc74c398a13f02a3ac03a35c020eae1c1c733530c6285b00d46b00413c01c3a98705ac0d46a8041d3c3c38c68074b0f0d118e1d1c3c342638680c70e8e1c19f31c2fe06a7400a46a00419e31c33a63873e4f0ce18e19a32839987865cc70e561c1ce935390c6c714cd8e699519631c27606c4480d4698041ccc3832a63872c0a4690041cac38393264650c70688041c8c3838f258718ca8c91940d000831c6386d19009b81a19a3282680387170e0c919415201d26603833c020e06201a134037d8707124c4da31b1b1631386c526a18809901b10d0353840523ec0446700419d3343838707024b0dfb189a462033c6544300d4bf0148fa01119a0106fb0e0dcb1a9bd625378c4868d880ce19b1943342ce06a3e4044660041bbc383752646e64b0d83129ab6203700644bc0a8848148f80111960106dd8d0cd9a01b601c36b87864cd00da61c1b3931365258668cd8c919a1650351ee022328020d8e1c1b09353552586bd8d8cc99b1913342c806a6b80747b0088c900835b8786b2500d5b1a1aa6243206686a64c8d44961a763634cc6a6958d0d23151a362033065463cca0b181492e01e20e03a3d4044640041a2c383432586818c8cfb1819e62a33ac52671880cd99299a31e332632660c50be01492d01e20c03a31c020cbc9699692c32ac4c651880c998f99231e322632640c54c798a18e02b2a003e4b00788280e98d01318c010634d00c4c9a18892c318c4a61cca89581510402931603a314020c54961896202060525ec0746200418892c2be05230c020c3c961866202bc052308020c1e20122c4030b2606130e0c1c9617e31d2f66283c0048c131418132829c0686024d0bfc9e17c31c2192805fa4d0beb1e17c3341de02040d8d0bdb14174c402f52605e58a0b861c1789312dcc6c5dd8a8b498e9613142ec0545d70e0ba4961733322d063a580c50b93141713282d6c505c30e0b7c9b16731d2be6285bb0e0b6c9916c92c2d6c40594ca4af18a16a93c2c46385958d0b4e1c1689362cf2585998c8b2b151646252c6c40588cd8b0c9616062a2bec40578c78aec9e15c0282ab8705518d8ad99495131d29e62856b100abc9e1596282b0650538100abe1c1563282ab2785524f0a9e1e1523282a0638548d00a8e1e1503401dc02053e4c0a7318143c382832585358c89f99513702929803a4c80449580414b31c2940385130e0a049614962027c654520c789b01494701e28c03a4c404495004145c4028927850f0e0a149a8da62027a63c4e40d49a80e9300112520104f0c70a0e1c1406311b4c404ff0e09f31893d62027866c4d00709680813bc382752624e64b09980e12c0102718784df0e09b31893562026806c4cc0d09961c1319312612584bccd49718a12d0362580684ae4b0953129296202458804a24c08c61c12793224d2624964c09219490d31d2086283b404891e1c12292c242664430c748198a0ec012240c5047cca08ce1c11e92c23ac54470ca88d99490b31d2046283ac0488d62011993c23187045e4d88b49a91593421e66a428c748098a11402a1d402444e4f08318e0e70102258704464c88849890f92c20a63843b0f086e1c10c93621726242a4b084b1a90862520ec40418cd88299a0e601020925840d8a8813129016201fcc783ecca07682010063c1f46503b01007801a0ff6301f26503dccd07a1940e90341e6c683fb0e0793140fd3361f92803c4c70740140e70281eec683ef0e07d49b0f992c1f0c6a3dd8a87b3128f56201e866a3ccc94791920f13141de06c3b80a8730140ec9401e12683bc0707700e0edc381d926c3ae4c4754960e93351d062839c0d87300e0e09341cac4836e4b0723128e36241ae654388074670088c50081c3258381880668088c40081be6383780706e80e0dc93c1aa63836e4b06d3188d962a1b0c503440a4660088c30081af2583598806a98a0d002919403a3080206a3180c70101a725834989868b100d031e19e03c318040651940cf03419d2583358a8663100cb32919463c324c646418a0c702a18c0503158806218f0c33141840242eb1045be200adc381832602998d84e9a088c31d0f86281d41042781b03f0350460102bf0e45661c0c093317f2622fa4c052b1b09033717a65222cc743d98a05e03709c06c0f80d45e0148320130440102efd105d61c0ae92c144c54264cd44799488a31d0f46281741043901a84802a0b20520840205ce1c8b8c3816f258268cac4498e87931416c06e0f00d4398158710290620260800205ab140b43280e00821600d4598148b202803e0102c4ca02b81a8b002903c0102bfd10574a10a16280ca0821580a42381401d00815b8722b30e055c9b0aa934153266260cdc4999a88831d0f06281bc0dc3201a8a802914e04c0c004c0e0040a6c3914b8702924dc51c960a2637142c4025ccdc4919a8a032b1066521dcc503701b86303513e05615407c2300f02f01303601027bd104ee1c09c93e13727826a4d84cc9a89892c12ec54238ca83f98e06d03508a0540dc0a41480881a00812d8722570e04a49909392c124c54234ca83f18e0910370a80561100a81b014819008121e8823e50841b1a08e34211a6801841041681a8530290840500a00440c00408cc3911787022a4dc44c9b08892c10ec6e2198d442b1988462b106c5420989440b108806200fe66c1f8cd03601b8600350a40561040a81a01487d01f04e02205c0203e49687b92c0f4c561e58a83c31007731e0d605617c0a42880f84001e06603a0580203b7a2075c380e92841765041e4a00739360e526a1c64d03849886f92c0dcc541b4cd43618e86b3140a00540980483561c869c380d126e19e4d83349986592d0c925818d8a83119b86132b0c063a17cc502f7a205dc420b987a16f0f02d61c0599420b127c15e4f02b49605562a0a86820b4cd42999485231d0a26281401081280904fc3909d8701364dc2649984b93109525a1264b02431b84762008c63c1140dc2201a84302b08403a1040442000403fc3907d8700f64dc1e49b03b9330752620e64b41c49603733706c66a0d4cac1a18e8333140480240cbd1018e21030c3805f26c0b990416b1b02c631056c600a9880149a102833604e6500981081281b02403404725a08a4b010b1582062a03ec4e0798940eb1081c62003663c0680ac0c81481801f02e0220580200ae1c814c3802726e04a4d808c9981093101f25a03a4b006b1500c33701666a028cac0498e80831400e06e0180d40281580402a00605200804c0080400001f 16 5 12 10 1 6
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 10 22 0xca25431c93d882426248f4ca23c3248e8c6a383148e1891fd3247f18a1fa00c7b8071eb6346fa4b1bd6296f4ca1bc3346b98d1ab3286a9899a662069a4b1a001d680c619d334664c919962965e4b19601d65a4b195626654c65953186564b19362064e4b1920116498d1913186458819032a640ca590328640c69903146418c17d0285ec0a17901c5d98a17531c5b98c1696245a0071659305918d16463058e4d15892c55d8c15332854a4c15131c53c0714f0105200713792c4d0c95343144d00713292c4b58952d6204b40212d31c4764d11a92c45a4c10e630434ca10c93442d8c10792c4198990662541988106319418c51066244158a1023303ed890fa01c3dd8d0f692c3cd8a4f36203ccca8f36283c24c0ee9343ae4b0e762a39d894e762039cca4e731939cc50e702939c020e73183364c0cc328324c90c862031cc68c731431c048c700d31c020c70293098a0c10283058a8c002a3000a4c00292fd8d4b901d2e5880b392c2c64c0ae9312b4ca4ad0292b64b0acc382a70e0a831d298074a6c382930e0a2c3c2870f0a0c382700a49c93c2664d49632a25b0e0950292570e0949322530e09392c24cca893c3823a4c48c6292300a48cc3822a4b08a63122b0e08962522589089c3821e4c88792c21c0c88763421807086c3c2170e0849312124b084c3820e4d48363620c07483c3c20a50082634209890829322064b0816362058d4816342058a8816202070e08092c2018c8806302018a88062920188080325200c7880319200c508092d1fe4b07f6261fd8807f31f1fcc787f3191fcc547f3141fc0ac7f3401f98947c01d1f24b07a6201ea4b07992c1e1880789301db0e07292c1c98a0713281c64d07093c1ba4d06d63c1b4cd06d6281b24c06b6281ae4c46a62a1a80a86ac381a24b0683321a18a06732819f0e0659361970e0649321924b0646201924f063c381864d86192c1858c86162a18589461620184cd86192c1818a860620180c786093c17c0a05f3291731005b628164ca059c38160ca05893c15e4f056c3c154d0054c3c14cd00539301498c05163213c0744f31c1340704d620130c784c01e1300744cc4012e4f04bc3812a4d44ac381218c448c3811d8c44762011ccd847c381164c44592c1170f044c3810d8c44362010c0d84303410f0e04293110a4b042335108c50420361080d04292c105894416201064c0409320fe4c43f9300fcca43fc380f64b03d3320f58a03c3280f24b03b62a0ecca83b3290ef1003a93c0eb0e0399360e64d4399340e40a83993c0e30e0379320de4c43792c0df0f036c380d64d8359310d64b0356350d5894356200d4cd8353340d64b03462a0d1894346200d18f0326300c70e02c3360b25002bc380a24d82892c0a18d42862a0a1894286200a0cd4283250a0c90283140a24d02701c09c07026c380964d8259310964b025335094c5025036094070256240918942362408c0742392c0858802131c0800702001c07e4f01e92c0758c41d62a0758a01d92c0718801c3140718c01b92c0698981a620068c781a0340664b01862a06188018329060c7818319060c501802a0600a01862005cc781731405c0481793005a4cc159310564c0153290540a415f440530e014c3904f0e01392c04c0dc13628048ca0120290480a0123280440a411f4404250810c3903f0e00f93603e4d00f93303c0a40f02603f0e40ec3803a4dc0e92c0398dc0e620038cac0e02b03bd100dc380364f80d93c0364d80d9350364b00d62a0370e40cc380324c80c92c0318a80c037033d100b94202cd080b34002f0e40ac3802a4dc0a93602a4b00a6370298d40a6330298ac0a62a0298940a6210298800a336028cd00a01f02a4b40992c0258ac0962a0258800931e027d1008c38022508089360224d4089340224c40892c0218a808335020c74083140230e407c3801e4dc0793601e4cc0792d01e4b00762a01ccdc0732b01cc740731401fd1006c4201b0f406c3c01b0e00694201a4f80693c01a4b00662a018d0406329018c740631401810806c390170e0059370164cc059310164b40592c0158dc05620014c78050370140d40502b0140740501101402005c390130e0049370124d8049330124c40492d0124b004337010cd40432b010c7404314013d1003c4200f0e00393600d9040363600d8c40363000d8800334200ccd80332800c1080303600c0d00392d00a4b00262b0098a802627009894026210098800231e0080ac0202900807c0201100802002c390070e0019370064d8019330064c40192d0064b00162a004cdc01335004cac0131d004c50010370040d40102b0040a80102900404c0100800407c00 i
def s10Tags := dagTraceTags s10Mask 40 (dagTagBases s10StockWords 0x4912449124a0a82a0a82741d0741d00e0380e03801c0701c07 0x18cc6633188c4633198c4221008442a5129948a5633188c463 40) 8 s10Data
def s10States := dagTrace s10Mask s10StockWords 8 s10Data
def s10MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s10Moves := dagMoves s10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Autos : DagMovesOK s10Mask s10Goal 21 s10Moves := dagMovesOfCheck (by decide +kernel)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 611 s10States s10Moves s10Links s10Sample s10Tags
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10StockWords 8 token
  !dagAllowedRoot s10Witnesses s.2.1 || dagLocal s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 611 s10States s10Moves s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock16 : treeBlock 16 16 s10RootAt = true := by decide +kernel
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 611 s10States s10Moves s10Links 0) s10StockWords 8 = true := (@treeBlock_merge 0 16 16 s10RootAt s10RootBlock0 s10RootBlock16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block16 : treeBlock 16 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block32 : treeBlock 32 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block48 : treeBlock 48 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block64 : treeBlock 64 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block80 : treeBlock 80 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block96 : treeBlock 96 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block112 : treeBlock 112 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block128 : treeBlock 128 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block144 : treeBlock 144 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block160 : treeBlock 160 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block176 : treeBlock 176 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block192 : treeBlock 192 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block208 : treeBlock 208 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block224 : treeBlock 224 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block240 : treeBlock 240 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block256 : treeBlock 256 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block272 : treeBlock 272 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block288 : treeBlock 288 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block304 : treeBlock 304 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block320 : treeBlock 320 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block336 : treeBlock 336 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block352 : treeBlock 352 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block368 : treeBlock 368 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block384 : treeBlock 384 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block400 : treeBlock 400 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block416 : treeBlock 416 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block432 : treeBlock 432 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block448 : treeBlock 448 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block464 : treeBlock 464 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block480 : treeBlock 480 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block496 : treeBlock 496 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block512 : treeBlock 512 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block528 : treeBlock 528 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block544 : treeBlock 544 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block560 : treeBlock 560 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block576 : treeBlock 576 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block592 : treeBlock 592 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block608 : treeBlock 608 3 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 611 s10Check = true := (@treeBlock_merge 0 304 307 s10Check (@treeBlock_merge 0 144 160 s10Check (@treeBlock_merge 0 64 80 s10Check (@treeBlock_merge 0 32 32 s10Check (@treeBlock_merge 0 16 16 s10Check s10Block0 s10Block16) (@treeBlock_merge 32 16 16 s10Check s10Block32 s10Block48)) (@treeBlock_merge 64 32 48 s10Check (@treeBlock_merge 64 16 16 s10Check s10Block64 s10Block80) (@treeBlock_merge 96 16 32 s10Check s10Block96 (@treeBlock_merge 112 16 16 s10Check s10Block112 s10Block128)))) (@treeBlock_merge 144 80 80 s10Check (@treeBlock_merge 144 32 48 s10Check (@treeBlock_merge 144 16 16 s10Check s10Block144 s10Block160) (@treeBlock_merge 176 16 32 s10Check s10Block176 (@treeBlock_merge 192 16 16 s10Check s10Block192 s10Block208))) (@treeBlock_merge 224 32 48 s10Check (@treeBlock_merge 224 16 16 s10Check s10Block224 s10Block240) (@treeBlock_merge 256 16 32 s10Check s10Block256 (@treeBlock_merge 272 16 16 s10Check s10Block272 s10Block288))))) (@treeBlock_merge 304 160 147 s10Check (@treeBlock_merge 304 80 80 s10Check (@treeBlock_merge 304 32 48 s10Check (@treeBlock_merge 304 16 16 s10Check s10Block304 s10Block320) (@treeBlock_merge 336 16 32 s10Check s10Block336 (@treeBlock_merge 352 16 16 s10Check s10Block352 s10Block368))) (@treeBlock_merge 384 32 48 s10Check (@treeBlock_merge 384 16 16 s10Check s10Block384 s10Block400) (@treeBlock_merge 416 16 32 s10Check s10Block416 (@treeBlock_merge 432 16 16 s10Check s10Block432 s10Block448)))) (@treeBlock_merge 464 80 67 s10Check (@treeBlock_merge 464 32 48 s10Check (@treeBlock_merge 464 16 16 s10Check s10Block464 s10Block480) (@treeBlock_merge 496 16 32 s10Check s10Block496 (@treeBlock_merge 512 16 16 s10Check s10Block512 s10Block528))) (@treeBlock_merge 544 32 35 s10Check (@treeBlock_merge 544 16 16 s10Check s10Block544 s10Block560) (@treeBlock_merge 576 16 19 s10Check s10Block576 (@treeBlock_merge 592 16 3 s10Check s10Block592 s10Block608))))))
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) s4Stock) s2Stock) s8Stock) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 9 := by
  apply lowerDag _ _ _ _ s10Autos _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s11Mask : Nat := 0x1c6ef7
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 9, s11Goal)
def s11Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 9 := by
  apply lowerRelabelMasked s11Rows s10Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x1fffc0
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 3, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 8, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s3Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 6, 6, 8, 13, 17, 19, 20, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s12Sample : (Nat × Nat) := (0x88481a100403c280e09830220b0682810090a01c26060684810100a03c260e088301a0b0402828090981c22060404828100983c220e06830100b0a02826090881c1a060a04826100883c1a0e04030280b0982822090681c1006, 40)
def s12Witnesses := unpackWitnesses s12StockWords [5140, 269332, 527368, 792077, 1056273]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x58b162c4a90b0601 0xec4066407c38692c5636462a3c392c3899361636001f 7 3 12 3 1 4
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 0xc38a4b263698aac3970e1636407c i
def s12Tags := dagTraceTags s12Mask 40 (dagTagBases s12StockWords 0x1204812048c1304c1304681a0681a01c8721c87203c0f03c0f 0x9cce773b9c4a6522954aa5129948a542210084422110884021 40) 7 s12Data
def s12States := dagTrace s12Mask s12StockWords 7 s12Data
def s12Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
def s12Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x110080, 0), (0x140, 5), (0x8200, 3), (0x400, 4), (0x20000, 2)], [(0x2800, 5), (0x41000, 3), (0x4000, 4), (0x80000, 2)])], s12Move0Map, s12Move0Inverse)]
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 8 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 7 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 8 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 16 s12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock16 : treeBlock 16 16 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 8 s12States s12Moves s12Links 0) s12StockWords 7 = true := (@treeBlock_merge 0 16 16 s12RootAt s12RootBlock0 s12RootBlock16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 8 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 8 s12Check = true := s12Block0
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 8 := by
  apply lowerDag _ _ _ _ s12Autos _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x1fffff
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 11, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s11Fact, s12Fact, s6Fact, s9Fact, s7Fact, s8Fact, s2Fact, s3Fact, s5Fact, s0Fact, s1Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 1, 2, 8, 13, 17, 19, 20, 1, 1, 1, 1, 1], rfl⟩
def s13Sample : (Nat × Nat) := (0xa03c260e088301a0b0402804090081c28060981422040680c10000084828100983c220e06830100b0102802090a01c2606088141a040400c04000a04826100883c1a0e04030040b0082828090981c22060681410040100c0200, 40)
def s13Witnesses := unpackWitnesses s13StockWords [2580, 262145, 524290, 789512, 1054221, 1318417]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xf2003c800f2003c7e1f1f83c7e0f1f07c7a1f1e83c7a0f1e83c7a0f1e83c7a0f1e83c7a0f1e83c7a0f1e83c7a0f1e83c7a0f1e07c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c780f1e03c761f1d07c740f1c87c720f1c83c720f1c83c720f1c83c6e2f1a0fc680f1a03c680f1a03c661f1983c622f178bc5e0f1783c5e0f1783c5e0f1783c5e0f1783c5e0f1783c5e0f1783c5e0f1783c5e0f1783c5e0f1783c5e0f1707c5a1f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c5a0f1683c581f1603c580f1603c580f1603c580f1603c580f1603c580f1603c580f1603c580f1603c561f1507c540f1503c540f1503c540f1487c501f1403c4e1f1383c4e0f1383c4c1f1287c481f1203c480f1203c480f1203c480f1203c480f1203c480f1203c480f1203c480f1187c460f1183c460f1183c460f1183c460f1183c460f1183c460f1183c460f1107c440f1103c421f1007c400f1003c400f0f87c3c1f0e87c362f0d83c341f0c87c301f0c03c300f0b87c2e0f0b07c2a1f0a07c261f0983c241f0887c201f0787c1c1f0687c181f0603c180f0587c141f0297c081f0187c060f008bc001eff87bfa2efe07bf61efd83bf41efd03bf21efc07bf00efc03bf00efc03bf00efc03bf00efb87bee0efb83bee0efb83bec1efb03bea1efa83be81efa03be61ef907be21ef807be00ef803be00ef803be00ef803be00ef803be00ef803be00ef803bde1ef707bdc0ef703bdc0ef703bdc0ef687bd81ef587bd41ef503bd21ef407bce1ef383bcc1ef287bc81ef187bc22ef083bbe2eef83bbe0eec9bbb20eec83bb01eeb87bae0eeb83bac1eeb03baa1eea83baa0eea07ba61ee983ba41ee903ba40ee903ba40ee80bb9e1ee783b9e0ee783b9c1ee687b9a0ee607b961ee507b940ee503b940ee40bb8e1ee307b882ee187b860ee107b821ee083b820ede17b780edd87b741edb13b5e7ed593b522ed407b4e1ed383b4e0ed383b4c1ed287b4a0ed283b4a0ed283b4a0ed283b4a0ed283b4a0ed283b4a0ed207b480ed10bb421ecf8bb3c1ecf03b3c0ecf03b3a1ece83b381ece03b361ecc8bb2e2ecb07b2c0eca87b281ec987b260ec907b240ec903b240ec903b240ec887b220ec807b200ec803b200ec787b1a2ec683b1a0ec607b180ec587b122ec407b0c2ec303b0c0ec287b0a0ec283b0a0ec283b081ec187b060ec183b060ec183b060ec107b021ec007afe1ebf83afc1ebe87af81ebe03af61ebd83af41ebc0baee1ebb83aec1ebb03aea1eba07ae80eba03ae80eba03ae80eba03ae80eba03ae80eba03ae80eba03ae80eba03ae61eb983ae60eb983ae60eb983ae60eb983ae60eb983ae60eb983ae41eb903ae40eb887ae20eb807ade1eb707adc0eb703adc0eb703adc0eb703adc0eb703ada1eb683ad81eb587ad41eb503ad21eb483ad20eb483ad20eb483ad20eb483ad20eb407ad00eb387ace0eb383ace0eb307acc0eb287ac62eb107ac40eb087ac01eaf87abc1eae87ab81ead87ab60ead07ab02eab87aae0eab83aae0eab07aac0eab03aaa1eaa07aa80ea90baa40ea80ba965ea507a940ea503a940ea503a902ea403a8e1ea307a8c0ea287a8a0ea207a823ea007a7a3e9e07a780e9d0ba702e9b87a6c1e9a87a681e9987a641e980ba600e9803a5e1e9707a5c0e9687a581e9603a561e9583a560e9507a521e9407a500e9403a4e1e9307a4c0e9287a4a0e9283a4a0e9283a4a0e9283a481e9187a460e9107a440e9103a440e9103a440e9103a440e9087a420e9083a420e9083a401e9003a400e8f87a3e0e8f07a3c0e8e87a3a0e8e07a380e8e03a380e8e03a361e8d83a360e8c0fa300e8b0ba2c0e8a87a2a0e8a83a262e8983a260e8983a260e8983a260e8983a260e8983a260e8983a241e8903a240e8903a240e8887a201e870ba1a1e8683a181e850ba121e8483a120e8483a120e8483a120e8407a0e1e8383a0e0e8307a0a1e8207a042e8087a001e7f879fe0e7f839fe0e7f839fe0e7f839fe0e7f839fe0e7f839fc1e7f039fc0e7f039fc0e7e879f81e7e039f61e7d839f60e7d839f60e7d839f60e7d839f60e7d839f60e7d839f60e7d839f60e7d839f60e7d079f40e7c879f20e7c839f20e7c079f00e7c039f00e7b879ee0e7b839ee0e7b839ee0e7b839ec1e7b039ea1e7a839ea0e7a079e80e79879e60e79839e60e79839e60e79839e60e79839e60e79839e60e79839e41e78879e01e77879dc1e77039da1e76079d80e76039d80e76039d80e76039d61e75079d40e75039d40e75039d40e75039d40e75039d21e74079ce1e73079c63e71839c60e71839c22e70079bc2e6f039ba1e6d0f9b40e6c879ae2e6b839ac1e6a879aa0e6a079a61e69839a60e69839a41e688799e2e670799c0e660b9961e65079921e638b98c1e62879881e62039880e62039861e61079840e61039840e600b97c2e5e8797a0e5d8b9722e5c079684e59879660e588b9620e58079600e578795c1e568795a0e56079580e56039580e56039580e56039580e56039580e56039580e56039561e55079521e54839520e54839520e54839520e54839520e54839520e54079500e540394e1e538394e0e538394e0e538394e0e538394c1e530394a1e52079480e52039480e52039480e52039480e52039480e52039480e52039480e51879460e51839460e51839460e51839460e51839460e51839460e51839460e51079440e50879420e50839401e4f8793c1e4f0393c0e4f0393c0e4f039363e4c8b92e2e4b8392c1e4b0392c0e4b0392c0e4a8792a0e4a839281e490b9221e478b91c1e470391a1e46839181e46039180e450b9102e440390e1e438390c1e42879062e41839060e41839022e40839001e40038fe1e3f838fe0e3f838fc1e3e0b8f42e3c878ee2e37a38de0e37838da2e358b8d60e35078d21e34838d01e330b8ca1e318b8c60e308b8c01e2f0b8b82e2c8f8ae2e2b078aa1e2a838a81e2a038a80e2a038a61e29078a40e28878a01e280389e1e278389a2e26078980e25878922e24078900e240388e1e230788c0e230388a1e22838843e1f1387a1e1d0f86a5e190f8621e18078600e178785c1e160b8542e14878520e140784e1e138384c1e130384c0e12878481e12038480e110b8421e100783c2e0e0b8380e0d878341e0c0b82c2e0a8782a0e0a838262e09078240e080b8165e05078121e038b80c1e018f8041e000b7fc2dfe877f62dfc8b7ee2dfb837ee0dfb837ee0dfb077ea1dfa077e61df88b7d28df30f7ca1df10f7c02df0037be1def077bc0dee0b7b61ded077b21deb8b7ac1de98f7968de48b78e2de3077882de10b77e3ddf077782ddd0b7721ddc0776c2dda0b7642dd80b75c2dd1337402dce8f7343dc8a771e2dc49b6f8ddb9a76de4db7076dc0db7036da1db6836d81db50b6ce3db1936c22db0076ba3dae836ba0dae076b61dad836b60dad076b21dac836b20dac076ae1da81f69e1da327678ad9c8f6609d968f6581d95876560d95836560d9583642ad90076400d90036400d900363c2d8e0b6361d8d076302d8b0b62c0d8a0b6169d848b6101d830b6063d81076021d7f0f5f63d7c8b5ee2d7a0f5e61d780f5de1d768b5c6ad6f935a6cd69075a40d69035a21d678b59e0d668b58e6d63835883d608f5801d5d1b5721d599b5660d569b55a0d568355a0d568355a0d56075580d560354c6d52875462d508b53e2d4f0752e7d4a8b5281d44af5101d430b5082d408f4fc3d3b234da9d331f4b4cd282b4984d25874960d25074940d238f48a2d22834881d22034861d21834841d20874801d1f8747c1d1e874781d1e034761d1d074702d1b0b46a1d1a8346a0d1a8346a0d1a834681d19874660d19834660d19834660d19834660d19834641d19034640d18874620d18834620d18834620d18074600d18034600d18034600d18034600d18034600d18034600d18034600d18034600d18034600d17874583d15874541d140b44e1d101f4384d0e034380d0e034380d0d874360d0d834341d0d034340d0c8742e2d0b0742c0d08974201d078741e0d070741a1d068341a0d068341a0d06074180d06034180d06034180d06034180d03974083d01874022cff8b3f83cfd0b3f02cfb0b3ea1cfa073e23cf8073de1cf7073d82cf5873d03cf1973c41cf00b3be1cef073ba1cee073b61cec8b3b20cec833ae2ceb073aa1ce98b3a60ce9833a60ce88b3a01ce8033a00ce78739e0ce78339c1ce70339c0ce68739a0ce68339a0ce58b3941ce4873866ce08b3820ce00737c2cde0b3742cdc873685cd9873622cd70f35a1cd6833581cd5873541cd40b34a3ccf9b3364ccc8b3301ccb8732c1cca0b3261cc9073221cc8833201cc8033200cc78731e0cc78331e0cc78331e0cc78331e0cc78331e0cc78331e0cc78331e0cc68b3181cc48f30e2cc3073025cc0073000cbf872fa2cbe832f81cbe032f80cbd872f41cbc0b2ee1cba8b2e62cb80f2d46cb5032d02cb4032ce1cb28b2be6caf072ba1cad8b2b60cad832b41cac872b20cac832ae2cab072aa1caa832a62ca9072a40ca9032a40ca9032a40ca9032a40ca9032a40ca9032a21ca8072a00ca80329e1ca78329c1ca6872981ca6032980ca6032980ca50b2921ca38b28c1ca01b27e1c9f8327e0c9f8327e0c9f8327c1c9f0327a1c9e072780c9e032723c9c0726c2c9a8726a0c9a8326a0c9a072661c99072621c988325e2c970725a1c96072561c940f24e1c930724c0c928724a0c92072480c92032480c91872460c91832422c900723e1c8e8b2381c8d872341c8c872301c8b872283c888f2201c870b2144c83132082c81872041c80871fc3c7f031fc0c7e871fa0c7e831f81c7e031f80c7d871f60c7d831f60c7d831f60c7d071f40c7d031f21c7c831f01c7c031ea3c798b1e22c778b1dc1c76871d62c748b1d01c730b1ca1c72071c80c71871c41c71031c40c71031c40c71031c40c71031c40c70871c01c70031be1c6f071bc0c6f031bc0c6f031bc0c6f031bc0c6e871b81c6e031b61c6c8b1b01c6b871ac1c6a871a81c69871a41c688719e2c678319e0c660f1923c64831901c630b18c0c628718a0c618b1860c61831841c600b17c2c5e871781c5c8f16e2c5a8b1681c579715c1c56871581c550b1502c538714c1c53031482c510b1421c50831401c4f871383c4c8f1301c4b0b12c0c4a0b1223c470f1182c45871141c438f1083c410b0fe3c3c1f0f00c3b0b0e82c39870e03c368f0d81c35870d22c338b0c26c2f8b0bc1c2d8f0b41c2b8f0aa2c26270961c229b0824c200707c2c1e870743c1b1305e7c168b0562c150704e3c120f0461c11070402c0f0b03a1c0d0f02e3c0a8b0262c080f01a3c058b0103c028f0062c000effc2bfd8eff41bfc0afee1bfb82fec1bf896fe01bf68efd62bf48afcc3bf112fc21bef0efb63beb16faa1bea82faa0bea82fa81bea02fa80be90afa40be902fa21be806fa00be802fa00be786f9e0be782f945be502f940be502f940be312f8c0be286f881be10af821be006f7e1bde8af6a8bda06f642bd886f620bd806f600bd802f600bd68ef5a0bd682f581bd50af4e3bd306f463bd106f3e3bce8af305bcb86f264bc80ef1e1bc60ef0e5bc01eeee9bbb82ee64bb982ee41bb902ee21bb806ee00bb70aeda1bb682eda0bb682ed81bb586ed41bb502ed40bb486ed20bb406ed00bb30aecc0bb112ec21bb082ec20bb082ebe2baf06eba1bae06eb42bac86eb01bab86eac1bab02eac0bab02eaa1ba98aea60ba982ea41ba886e9e2ba68ae981ba586e941ba502e940ba486e920ba38ae8e0ba382e8c1ba302e882ba186e803b9f86e764b9c0ee6c2b9a86e681b990ae5e3b968ae581b9586e503b930ae4a1b918ae403b8f0ae382b8d86e303b8b0ae244b8712e125b811ee002b7e8edfa0b7e06df04b7b86dee0b7b06de82b790adde3b760edd61b7506dd21b7482dce2b7306dca1b7206dc61b7106dc02b7002dc00b7002dc00b7002dbe1b6f82dbe0b6f82dba2b6e06db23b6b8ada26b678ad9c1b641ad8e1b628ad824b5f8ad7a2b5e06d742b5d02d721b5c06d6c2b5a0ad680b590ad640b5886d601b5802d600b5612d580b5586d560b5392d4c1b518ed460b508ad401b5002d400b4f86d345b4c86d320b4c06d2e1b4b82d2c1b4b02d2c0b4a0ad280b490ad202b470ad106b411ad040b400acfc2b3d12ce86b3986ce22b3806cda3b3606cd42b3502cd21b3482cd01b3402cce1b3382cce0b328acc81b3186cc41b3102cc21b3006cc00b2f0acba1b2e06cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb80b2e02cb61b2d82cb60b2d06cb40b2c86cb20b2c06cb00b2b86cac1b2b02cac0b2b02caa1b2a82ca81b2a02ca61b2906ca21b2882ca01b270ac9a1b258ac922b2406c8c2b220ac823b1d9ac760b1d06c740b1d02c721b1a16c661b1906c602b1786c5a2b1492c501b1386c4a2b1016c400b1002c400b1002c400b1002c400b1002c400b1002c400b1002c400b1002c400b1002c400b0c9ec247b061ac0c6b0286beeeaf726bc6baf182bc60af182bc60aec2eb9e9ae782b9e0ae782b9e0ae782b9c1ae686b9a0ae682b981ae586b922ae38ab8e0ade2eb780ade02b742adb8eb6a2ad98ab641ad712b582ad50ab4e3ad28ab462ad00eb3c2ace86b381acc8eb1acac58aafcdab9aeade4ab60ead42ab40aace1ab306aca1aac36ab00aab86aaa2aa98aaa41aa886aa01aa68ea943aa40aa8c2a9f9ea783a98aea585a931aa3c8a8d12a2e3a8a0ea12ba830e9fa9a7e069f42a7b8e9ec1a7a869e43a78869de2a77069ce7a73069cc0a720a9c42a6f8e9be0a6c1e9ae1a689a9a01a65969941a65029902a5fa697c1a5c1a9700a5b0a95e7a5706948aa5186932aa4c8292e2a4b8291c9a432290c0a430290a1a418a9022a3f8a8fe0a3e0e8f61a3d068e29a370e8ce7a31168ba5a2a268a61a29828a22a278a89e0a268a8981a231a8882a1e228780a1a228661a169a8581a150a8502a13868483a110a8402a0f8683c1a0d8e8360a0c0e82c2a0a8681e6a068a8143a048680e2a019280419ff127fc09ff027f829fd867f609fc8a7f209fa927da89f6827d819f6027d619f5827ce49f1927c039ee8e7b439ec0a7ac29e91279c49e49678a49dbba76839d90a75e39d70675a19d50e73cc9ce0a73619cb9272a29c62671239bfaa6ee89ba0e6d2b9b38a6ce09b3826ca29b18a6be49af066ae79ab066ac09aa0a6a429a42a68c299f22662d9969263ee98d1663219882661c2983225f4c9763a5d809748e5b8d96c8e5ae296b065a449680a59e19651657cc95f02578295c1256849588e55e295782556494f3653449473251829448e50a493f9a4eaa9390e4dc4934964bac92c924aa4922c2482491e9245b09150e44c49118e430b9099641c59041a40468fab63e248f4263af18e4ba36d38d3be336c8ca1e32238c2b230628bd262dad8af3e299289ebe274389c862685893b624078884221c2880b61eea873c21bc986a2a18af85c3616278580615a38558a15608539214648518214608500e13c284c9612e284a0e12808481212008468e11818429e108183e9e0ea88398a0e41835220d21830a20b098272a09c08258e09418240a08c28230208a181f1e078281b9606458188605e28149a042881082036680b1602a18098a01e4803a200a28018a004180009ffc27fd8dff417fc09fd2f7f389fbaa7ed89fb417ec85fb207ec05fb007e5b5f9417df31f7a17d8b1f4ea7ccb9f3017cb09f2827c909f2027c68df1247c30df0637c105efe37be0def427bc09eec27bb01ee067b709eda17b605eca77b189ec227af89eb647ac89eb207ab89eac17a911e9a57a399e84579c29e66579715e4a979015e3e178d91e26878791e164781a1e00377f09df6377c0ddec27779ddda277589dc8777109dbe376d91db4176c09da0876801da0076519d8e375ea9d74375829d48c74bb5d2e07481dd1467438dd0c174209d02373ca1cee273b05ce8273795cde073591ccc573285cca07310dcc4073009cc0072f09cb6372c89caa472989c92a7211dc84071f8dc76471925c5487138dc48370e21c2a770a05c2237070dc1a170589c1037028dc08170011bfc26faa5be816f795bdc16f131bc216eab1baa06e52db9216e389b8836e185b8606e089b6cb6da85b56a6cf35b24c6c901b1676c40db0276c081af856bc8dae476b78dacaa6af1daba16ad0daaa56a891a9a46a50da9026a309a86369d25a6e369a89a624691b9a42268e15a32368b0da2a168a05a22368789a1c168685a143681219f0a67a8d9da8674159ca3670919b8566d099ae3667a199646640d98846601197086591996026568d95436519d944164e9593056489d91e26449990e2640998f2863a158e236370d8d82635098d02632118ba762c918a856288d898562411882761ba986456142983ca60b2182826069d80e6602897fa85fb1d7d4c5eeb57a2c5e61579045dfa576e85da0d76045d51974675cca971ea5c3a170835c0116f465b99d6e225b7896d645adc169515a1216748597ad64aa5901562ca58531604857f8d5f8357b195e82577195d82574115ca35710d5be356d155b02569955a035668d59815658559035628d586256105584056101582155f0d576355c0d56e155a8956435580955a35531d54a15510d540254ba551e85451550a5542054fa753c914f2053b894ee053b054e82539854e415378d4cc95318d4c0352f094b8252d094ae352a894a43528854a0152611494252311482551f0d464c513ad44a25110d438650a9d412c5011d40024fe8d3f624fb913e644f4a93cc34f18d3b494ec093ac24e98d3a224e70d39634dfb137454da19352b4d02533654cb9132454c3ad2faa4baa12d894b5092d024b1952c034af092bc04ad112b214a8a12a014a421280849aad26a04998926034978525a24931d24634910523e348c1d22464880921c2484952120482151fe547c1d1ec2478951e01475951d03473091ca1472051c2346f891b4546c091a844688d19e2463a1180745f09174445b8d1645454a5140944c9d12e244a0d11c64439d10a2441890fe443e0d0e4a433ad0c2642c250a46424a5078d4154903ad405c8fe3a3eaf0f90d3e194f6323d690f3913cc10f12f3bd3ced123ab48e85439f8ce74539828e5a338e44e1ce37fbcdeaa3752cdb313653cd7eb358b8d4ac3475ccfd0339accccd32b40c92d320a0c64f30fccc3c1309acc1493019cbfa62faa0bde62ed54b9312deb0b7432d4c4b3ac2c3d8ae362b0c0aacb2a058a51828acc9fb8278349c8c26bb499aa25ec0957224fb0930724630906923f908dd1235108b3122254861420ecc83052089c808d1fabc7d2c1ead078ee1dbc0756c1ccc871ac1c2246f881b9286d671ab546892196dc644b18848604e17d205d3116e345aa716434572f157a8544d14a38507113b344da912d4c4a481242846b3111c8432a1091c40eb1001c3f650fd043d8e0f2203ace0e62837ed0d7c0346c0ce1c31ce0c1ac2e510b2b42b890a8ac28ac09d2c264808ce420f2076e81a7a0623c165204ce410f203cb80b9d026bc07150134802ef000d80001 0x6120071848010612007184631ce0d807184631c6110c9184231c60f00a18426206100c5183e01260f0c9183a31c60f00a183a62060e0c5183662860d80717fc31c60d004183463460c98d1832624e0a0c7181202860400d180e32860300d17f43285fc8ca180a32860b18d182e63460a80c183063060b989182c63060aa4c18083286088cd18203346078cd18289346098ca18283286098ca18249346098c718246246018c717e831c6088c7182231c608188181a32a6078c7b7ac0115d48021770010605a4d181c6285f80ca180431c6068c71818630605989180231c6000ca17d631c6050cd1814328dea00d181201060498d181001060400a17880286038c9180e634603007180c31c60298d180a3246020c718083346018ca18006345ff8cd18063346018cd18066285ff98a18023346010ca18023346010ca180262a60018817fe314de8807576e0115d400237a0034de780d17ea3145ff24c17fa6345e180a17f86285fd98c17f43305fc18d17f23305fc0c917ee31c5fb8cd17e83345f88cd37940285f98ca17ec3305f698d17ea31c5f60cd17e831c5f998a17e6314de380a578401d5db004574e0085f90c717d86285f718ab79201d5f8804574c0085f824b17de3265f70c537900295f5807576a0115d280217da6205f60c517d40115d200237903345f58ca1784328de38ca17d43345f50c717d231c5f398c17c20285f40c717ce92c5f30c73768010df100a17660105f20ca17ca3285d9004176e31c5d880417ca6285f28cc17c86285f20cc37a231c5f18cc17c6028df10cc37c23305f080917c29345f100a17be6305f080a17c031c5efa4b17bc31c5ee98d17b63285ed0ca17b23285ee0cd176c31c5ee0ca176a31c5ec0c737a89345ec98a37a80285ed8cc17b43245ed18d17b23305ec0cd17b031c5d800417a80105e8004179e0105e7004179a0105d780417ae6245e998a17a46285ea98a37820345eb80737800285e598a17ac634ddf80717ac3285e40c7178e31c5e88c7178c31c5ea0cd17aa3245ea98a17a801c5e98cc17a43245e918d377c0285e88c717a2334dde80d17a0028ddea4d17a06345e798a579c3295e68c5179800d5e5002179c028dde00a179a01cddd80a17980285e58c617966345e4a4d37740285e5007178e3285e4988179032a5e30c5178e3285e30cd37720105e28ca175c0105e200d175a0105e080d17800285d6004177e01c5e10c717560105e28cc17880105df00a177c0285de80d17860105dd80a17760285dd00a17843285e10ca177a010de08041778010de080a17820285df00d17800345df80a17720285df00a177892c5de8c797740085de24b17720085dd80a17746205dc8c5175e01c5d600717703345db0c717560285dc00a176a31c5db8c7176201c5d58ca176e3345db8c7176c3285db0ca176a32a5da18d17666285da007176601c5d918a17643305d88cd176231c5d8007175e3285d798d175c3305d68cc17583285d618d17563285d58ca17546345d518c17520285d3804175201c5d280417500105d400a17500105d300a174e01c5d200a174e01c5d30c5174a01e5d2004974203549b80216f232852901015460345d180a17400355d100a526c0085cf8cf1742634529007174093c5cf98f165631c5950c7165031c5938c7173c3285930c7164a31c5920c734860405918ca164431c5908c7162e31c4cc004162a31c58a0c7162631c5c30c736e231c5768c734800405760c7347c0405758c717383285750c7173a32a5748c71738634dcb8ca755631451c00a526a0085740c71736c3c5738c715cc31c55d0c7157231c55c0c7146e0285cd250172e64053c81017329345cb98a146c0285cc24d172e6285cb30f146a01c5ca99037189345c48cd34680345ca25037266285c880a17269405c90ca37229405c898a17203345c7990371ac40dc198a17063285c78cd171c93c5c698a1700328dc418a17129345c618f17166305c5a5017140105c498f370e3285c419017106285c38ca370e6405c38d0170c3285c318a170ac3c5c09903690328d9624c17066345bf990170893c5c198d17049325c0a4b17006365bf98a95aa32ad19807732e01149a00216fc6405948d0165034053c01016463345910cd164033458f8cd16fa01c58f0cd16fa94058e80d16363405be00716343345be0cd163204058c0d013d80345bd98c162e3284cb00416f694058b0cd16f464053901016f231c58a8cd16283345890cd16f001c5bc25016ec9345888cd16ee01c5bb8cd34620344ca80413280105bb18c16ec9345b680f16ea9345b98cd16e00345baa5016e86285b90ca16de0285ba18a16e69405b918a16dc0285b8a4d5690314d1200d53d401d49980216e09405b798a16dc0285b68cd16d401c5850d016203345848d016d80285b618a16100405838d0161e3345b580a16d663458281016080405b518d161c03458680d16d49345b498c16d03285b40cd16ce0105b380a16c29405b025016ba6405ab98d15be33456f0cd16ae6345b30cd16ca3345b324d16ca6345b230e16c6936d0f00a53d201d49900213260105b10cd16c26345b00cd16bec3c5af18f16a662856e0ca16063345ad25016043345a898a15b43285ae8cd16b893c59e98a16b663c56b8ca16b46305808ca15aa3285acb0f16b0c3c5aba4d16ac93c5a898d16aa9325aa24c568a92c5a998d96a00264f4007532401149800216a493c59624c16a26345a8250169e6285800cd169c01c5a799015fe3345a7190169a34059f99015a43285688ca167c34059e99016786405a60ca16963285a618a16763405a58ca169492c5a398d969262a5a20cd9674334d0d80753ce01149780216726404c8804168ac405a40ca166e64059719015fc3285a118d168e3285a324f168a9305a098d159831c5a018d15fa328598a5015f833459819015f431c5a019015f23285a118d16883285a0a4d168663c59a189158c31c5a1189158a31c5a018d568463259718a56846265a098815f031e5620c7342e0354f300a54dc01d4c8004525c0085a024d15ee31c599190166a63457a8ca167e6285640cd167c32859ea4b166863659e18a967632a59d0ca1672029d0d007531e011496802166093457a0cd166693659c18cb43202959b807531c011496002166cc3859918d566863259a98a566862659998815e631e55f8c7343003559780a54d601d4c6804525600859924d966292c59818815e231e5780c7342c02954d8075318011495002165893cd0c190165e63455e8ca165c63459724d15de31c596190165a3344f318d15783284c58041658930d0b98d15763284c50041654940593a4d164ac4059231014d2040d0a00d165662859518a162a93458998d1624934591250164cc385948c655f83144c480d53ca029594007525200859398a164cc3859098d964a62a58e0cc55f6314d0800d56480294f20075250008591b0e164492c590988164033158f8c955f43144f180d562e0294c4007524e00858fa50163c32858e8041638c38581188163632958d0c5130e0354f100a563201258c004524c0084f1990162e63458b0cf1628934589a4d162ac3858a24b16266205890cc56223255778c534260354f080a530c01d49280216229345878ca161c0105880ca161a01058818d161e93458724d161a6345858d016183345838ca160a010585b0e161492c58498a95fe3144c280d561002ad0500a53c001d492002160e334582004160cc3c58280d1608028d050cd34120344ef80a1606940581a501606c40580990160433058098a15aa3285800c9160064057f8ca15f693457b0d015fa64057f18d15f233457a0d015fa64057f18d15f03345790d015e23405778c715fa93657e24b15f662057b8cd95e033457d0cab40c0294c200753bc01149180215f263456418c15f033457b8c715ec92c57a98d959063257a18815e63365790ca95e231e5780c7130602954a007740e01149100215de31c573b1015d09365680c515ccc40d0280d15dc3255678c534080354ee80a55da01d49080213ba63457698a340404057618a959c314d0080d15d662857518a55d26285658c515720354ee00a524000857418a15ce62a5728cc559431457300a53b601d48f80215cac3856d98815c83144ed00a55c601148f00215c434057130e15c292c5698c533f20294ec807523800857019033f23344ec00a15be93456f18d15bac4056c19015b463456ea4b15b8636cfa80d53040294eb807555c01148d80215ac64056d8cc15b463456ca4c55b092c56b98d95ac62a56a8ca95a83264eb00d5302029cfb007555a01148d00215aa34056a19015a6328cfaa5013ac64056918a15903405688ca15949345608d015a031c566a4d958e3365600cd159e31ecf980a559c01d4ea804523200856698815983365628ca9588328cf800d55780294c000753a801148c002159692c565188158633655f0cd156e01d4e9804522e00856498c5590625563988158c3365628ca95883285618c793a403555d80a52fe01dcf9004522c008561189d582621560188157e32a55f0c7957a02b55b007d2fc01dcf8804522a008cf819015786344e90d0157633455c310157433c55cb0e157092c55b8c5156e62855b0d015683405598d0156a3405580cd155e3345570cd155a33455a18f156633455918f1562334558250155e640557250155a64052e80d155633452d00d15586345558c7155631cd5498f355063c5540cc150e028d5398f3540c40554310150802855518f1552c3855424b154e63255318c35266205528c7b2f801e552a50353e934d4f0cd32fa01055200a154601c55100a154263c54400a154063c550b0e154092c54f8c755243144bd804953231c54c0c7153c31c54b0c714f202854ea50153893454d0d0152e3344bd004131234053c00a12f20104bc00413103284bb804130e3404bb004153a63c54b0ca12ea01054c8ca12e80104c30ca12e601053900a12e40104b880412e001054e18f15303284b780412dc01054a8d012da0104c28d012d80104b580415366404c20ca12d4010d0b18d15366284c18cd15283284b480412d001054c18a153433c54c98a153262854c18a13c2628d0998a3420c4053480a152c62854b8cf152c62854a8cd340c62854a0d0152663454918a14ba01c5498cc14b401c5490cc151c94054300f152201c5488071510936d2e8c514f2029d3c00494e401152d002150e93454200f150603c54818d151e01c54618f151c028546a4f151663c5448cf1518c38545a4b150a3325450c754b031454498f350463c54400a350263c5408cc150e02854300a150a63cd4018f34f6334540b101508028d2e18814fc31e54180a9504c38540a4b150063253f98c34ae62053e8c794fcc3853ea4d94f8620d340cdb486c4053480414d031c5340c714cc31c5328c734860345320c714f631c5308c714f403453c80a14cc34053c00a14ea63c53b98f14ec6305320ca14ec9405318cd14c434053ab0e14e093653a18a54e66205338cd94e402853898f14e063c5308ca14c03404c10cd130233453699014de33453619014dc6344c00ca14d464052f8ca14da93053718d12fe328536a4c94d892c53598d94d462a52f0ca92fc328532b1014d20285340cf14c26285338cf14ccc38532a4b14c86365318cc94c433152f8c514c26285300cd14be62852f0d014ba01c52e0cc14b892c52b98a94b663452d00714b2c3c52c0cc14ae33052b250147034052a98d14a893c5298cf14a663c52218d14a401c52898f148a93c52818f149c33c528b0e14a092c5268cc949e31d4e78c512ce01252718f149a63c5210cd148a94052530e14746205150c79490c3c525190149801c52430f1490c3c5258ca145031c5258ca1494c40524810149293c523010148893452380d1490c3851c988144e31e523a50148cc38522a4c14889344e700d148664050a004142631c5088c7142031c52180a141e31c5210c7141831c5058c73398034502804140831cce5810148003452098a140631c51f80d33920404f50c73394040ce5b10148094051f989140401051f24d547a63551e18814020105000c7147a0344ff8c713fc31c4fe8c713f631cce400d1478028ce380d334403451db0f147493051ca4d334202851c0ca13ca31c4ae80413c831c4ae00413c631c4ad80413c231c4ad00412b20104e600d13ba31c4e5810144831c4e5010139204051c0ca13b831c4ed8c7334003451b80d12cc0404b1010146c03451a80a12be03451a8ca146a3404e3010338a0404ac004138a04051a00712ae0104e201033860344e180d33863344e100d14666344ab00413d4334ce001012aa010519a50337e0284aa00413820285120cd13800404df80a1446624cdf010146463c51124c146201051324d337a0345088d0145c63c51818f145e6305078ca145a6305098ca145e94050718d141a64051730e145a93650918d94583295158c51454c3c51498f1450334513b1013fa34051318f14163344fe19033780344fd190144a3405120cd3376040cdd00d3372028cdb80d143e6245050d033700345109891412340cdb80d144693451124f144033450f8c7144201c51024d143e63c5040cd143a62450f0d0336c03450e18913ec3344fa8cd336a02850eb0f14389404fa18d143494050d8cd336802850cb10336603450d24c142e6344f90ca143493250ca4b143063650b18a942a6205038ca93e232850b98d13e032850b190140c3284f78cd142a6404f70ca336401c508190336203450a00a336003450998a14266285090cf1416628cd780a1422c3850824b141e6365070cc941a3315030c5141893c50598d335c01c5050ca335a0345048041410334503990140c328cd6007335603450280a140893550018d54066264fd98813f03194f98c5335403450100a9402028cd480a1400c384ffa4c93fc9314fea4b13f83254f78c513f692c4fd0cc53dc314cd4007334e0284fc8ca334c034cd280d13f0c384fa18813ee3364fb25013ea6404fa0c633480284f9a4b13e46364f898d13e03364f78c753dc314cd1807137c0404a980413ca3404a900412a20104f698f13c63284a800413c43404f6007129e0104a7004129a0104f598f12980104f08ca12960104a500413d43344dd81012920104f00d013700344a4004136e0344a380413703344ef81013d23404db00d128c0104f418d13ae3344a280413ac3344a200413d09404da80a12860104f38cd13680284a100413660344a080413cc6344ea0ca12800104ef0ca127e0104f318d13a432849f004127a0104f231013620344d800d13c26284f2b0e13c892c4f198d93c43314ef0c513c26284f00cd135a0344ef80413bc6284d600713b6c404d580d13ba62a4ea8c513540344ee30e13b692c4ed0cc53a63144d380a13b23344d300d13b00104eba5013ac6404d200a13aa92c4ea18d93a662a4e90cd934601c4d100d13a26344e830f139e3304d000d133e0284e6010339cc384e30ca72cc31dcd10c5138a0124e6a4b139c31dcd08c533780124e6a4b13620104e600a13600104d7804135c0104e080413980284d58041390c384e598a9394329cb10c773403144e480a93800124d500413520104e430e13500104d3804138e3284e318d338a3344e280d1388c38ce18cd13863284e130f337e3344df80d13820344e030e137e3144d380d93600404de30e137c3294d98c5137a33c4d780d1378c384dc8cd53643144d700d93500344d380d1376c384dd24c937292c4da8c513703344db8ca135a0404d2810136cc3c4da8cd13480344da24c936692c4d9188135802a4d180a1362c384d824b135e6294d7188134e0294d680953580084d5a4b535492c4d498ad3506204d380ad34c0274d2807d3480094d1802134292c4d100772be0114cf802134292c4d024b133e6204cc00a132c01c4ca007131231c4c40c7130c31c4b300a12ca01c4cf25012c80284cf30e13386354cc988127801e4cea4c12c6028c9c007327201c4b100a12c20284ce24d12c00284cda4f1276028c9d00a133493c4af80713326284af00712ba0344ae00a12b60404cc00d12b66404cc18d12b403449c80a12b201c4ac00a132e6344ab00a12aa0284cba5012a801c4a980a13123404bc81012a40344a880a13103284a8010132c0344bb80a130e3404bb010129e0344a8190132c6344b9010129a0404ca00d12e00284c30ca12960344b980a12dc0404ca80713286344a480a130a3404b601012900284b5810128e0284a38ca13260404a300a13246344c10cd128a0284c08cd12880404c9250128601c4a2190131e6404c880d128401c4c7190128201c4c818d13003284c580d128001c4c619013083284b500a127e01c4c7a4c13206344bf8ca127c0404c500d131e9324c724b131a6364c618a930632a4bf0ca12d202a49e80d12d00284c598d127c3404c50cd130c6284c4b0e13106364c38cc53083144c318a130a3344c218a13063404c125013026404c018d92fe3364bf0cd12f89404bda4d12fa01c4bc80712f001c4bb80712f863c4ba80712e801c4b980712e401c4b880712e001c4bd98f12de01c4ad18a12f0c404b8990129a6404ba98d12de6284bd0cf12966344b998a12f2c384bc24b12ee6364ba18a92ec3314b50c512ea6344ba18a12e66284b930e12e292c4b818d92de62a4b70cc52d03144b68ca12d83344b58ca12d46284b48d0127a3344b40ca12cc3404ac00712ba0404a900712a201c4ad80a12a001c4a7007129a01c4b398f129801c4ad00a129601c4b10d012aa01c4af8cd12b20284b230e12cc32949d8c752be3144b28ca12c8c384b00cd727431d4af0c512c693c4b130e12c29324b024b12be92c4af18812b8c404ad18a12bac384ae24b12b663649c8c752b23144ad18a12b26284ac0cd12ae63c4ab25012a83344aab0e12a83144a8b10129a6404a98ca52823144a930e12a292c4a818d929662a4a78cc527e3144a730e129a92c4a618d929662a4a50cc527a3144a4b0e12863144a40cd128e3284a330f128a9404a219012863344a124c928292c4a018d927e62a49f0cd927a32a49d98a1278934c9d18a327233449db0e327492c49d188127262849ca4d127063cc9a8cd126e32849b18c126a01c4948041250010493804124a010490804326601049a807124001048f804123a01049a00a326602849a0cd1252034493807124c034492807123a0344988c5126602849200d12640344980ca123602848d00a126293c49818d125a33449780a12583344970ca123001c4950cd124601c496989125c32848b007125a626496188125632a4950c7924401e48a80712509344928c7125292c494188124e32a49300952460084928c712480284918c7124403448fa4d124231e48c802124092c48f988123c02548b802123ac3c48e00a123663448d0cd123262048c0ca922e31e48b00a922a028c7199011943354488c74e5631437d8106c8803521e80231fe641b989881192335c2a0c7908631d3950c50d520404638cd512031d3948c50c72041b2100d4878008c681906e606204630cd70a631e4210c74e5031448a18d121cc38c7ca4d6e5e92c48998d922463548898d30a432a4208ca522031d3938c5121204137b80d521e01d21d80231f0635b97188118a341c288c7908031d3930c52c8004137b00d48740084873d1121a93e48624f2e5a6204620d070a031e41f8c74e4a314b1f810520e03521c8021216f44c7a98d6e486204610d051e8335c1e8c7907831d3918c52c6404137e80d4870008c6098d6e446204608d0707631e41d8c74e44314b180104c6003521b802118ac4c4623131210c4cb203132c7ec4c483b1012146484830cf1212f4448430e120e92cc7b18a6e586204828ccb08c31e4180c74e40314a7900789e2012483253120a940481b1311fcc403d98c711f8f4c3d90c731ba64cc178c711f6f4c47d3d30f6231c34a0132c12040c4619310e831c4683d30f5e31c48224d12043283d70c712069343d68c711c23343d60c711eac404810ca0f5431c479a500f5231c3d40c70f4e31c47c31312023283d28c711faf44c5d98d6e3c6204800ca91c63284390c78f4831c2768104bbe03547f80a499a01121b00211fc9343d18c711faf4447ba5091f8936c5d18a6e3a62047d8cd90e231e3d10c72c0c04147d00d4bbc029266004486a00847cbd111f0c3847ba4b2e386204380c78f4231c2ee81051ec03527600a499601121a0020bba94c47b2500f3c31c2650041184c4c47a3100f3a31c479b100f3831c460b100f3631c3cd0c70f3231c3cc0c711eaf4447a30e11e692cc5e18d5116629b8f98810da31e3cb8c72c100412ee00d49d602926480448660083c90c711789344340c731ba6344338c710cc31c3ba8c70ee831c4703d311e23283b98c711c4c424790ca8ee431cc4499310c831c46fbd311e2628470b109118341c5b8c76e36314b0080d4bb401d21900211bcf4c3b80c72c00040c5b18d51de629b8d18811e03364760ca90c631e3b78c72bfe0412ec80d51d4029218802316c940477a4d10c43404758cd10c231c47724d91da336c118c72bf80412ec00a486000847618a90c43354758ca716a31db8c8c52bfa0412eb807485e0082eca5011d49343b68c72bf604c474a4d8ed831cafd01011d09344738ca0ed631c47324d51ca934c5818d6e306204720ca91c63284300c78ed431c46d8104bac03521700211c49344708cd0ed231c47024db15e629b8b98811be33642f8c78ed031c46f00d4baa0292168020eca31c46e8cd0ec831cc4498d11183343b18c70ec431c3b08c711b4f4c3768cd0e9031c3a38c711b86483a30c70e8a31c46dbd111b4c38c5598a6e2c62042b8c78e8831ca78007893631c46cb13119094c463a53116e64c4683d3118c94c34601311ae641c5118a6e2a62046b01051b00352e900a485600846bb12119af4446bb0f49d0041a7780d4ba202921500211acc484663d111acc3da7798d5142629b8a18811aa32846a24d11a63284673d11186c4246924d7140635b8898811a232a3750104ba003521480211829404673d1313e629b8818811a00352e780a4850008467b0f117e94c46730f519a635c4d98a6e1c62046600d4b9c029213802118ac4c4613109180c38465a4c517664146518a6e2662037301049c203546480a484c008460b101188c4245fb0e119093144f990518e629b891880b9804127000d518c029212802118ac3846224b1186f4446130e118292c44e98d5178629b879880b9603537380a48480084603d1117ec38c4d1905170635b869880b9404137200d484600845d253113e94c45b98d117a94c45ca50113a94045e24d117cc48c4d253117094045ea4f117893445dbd11174c3845ca4c917092c45318a8b9204126e00a699001d2110021168f48457a53116e6344593d1116cc41452990916a63626d8104b900292108021168f44456a5091660352e380a48400084593d11162c3e4562508b8c02920f8021160f44457b0e115c93e456a4c915892c45198a915603526c00a483c008455a50115493445480d1150940452193114ec48453190114c640452bd11148c3845199091280292e2807483a008c4fbd3113e94cc4dbd13144c3d45124c913692c26b8105142035a6b80a48380084503d1113ec3844f24f913a936c4d24b0dc603526a80a483600844e3d21136c3844d24d913292c34180d49a602920d0020b8002844c24d112e63444b2500b7e0282df00a112ac482de8130dc404044a18d0b7802844a1930b76028a6900a110264cc483d3111864cc3a0d32b720412dc80a4832008c49a50112634044998c10f6620adc01049860352db80a698801120c00229866402618d01124930c39193112263444818d111e948c3818d111c948445a4d30da6344368cd30dc94c3708106b6c035446807482e008c4618d1118334445a4d31146404450d031126344448cd110804844400d310ec41443a4db10c6364430cdab6804144280d8b680292090021108f44c361930dbe041ad980d4b640292088022b646402d918d2b620402d880d31063354418ca5104314440a53310064c4400d310fe940c2f19010ba340c3fb1310fe94cc3b31310ec94cc3cb1310f294cc3f19010fc34043e8106b600352d800a4820008c3c3d310f8c4843c25330f663443d8cd10f2c3c43d25030b663442c8cd10ecc4143cb0f90f0c3843ba50b0ea936c3598d90d233642c0cd0b5c04133f80d6b5e029a61007498201120780210ecf4c43aa5330d4634ad73130b5c94c438bd310ce34cc178cd10e8334c330cd10da93443999230d03344393d110e2c3843825090de63e43718f50d46203c90cdab5a0412d500a498c01da60004481c008436a4d10d03344360d010d694c43524d10d264c4328cd30d093443418d30cef44433b0e30cc93643319090ca314ad480a4b5201d262804481a00842fbd30ec634c4320cd10c693643118db00463542e18810c2336c118cd2b580412d400a697e01120600210c0f4442fb0e10b46203b10cd90ae0352d380a697c0112058022fc0f4842f31310ba94cbdb30f90b8c3842da5090b493642c99090b06403a98cdab560292d3007697a01120500210aec4024d8d0105464c3b88d30ffe64c3d80d310a6f4c4212530f5e34c33e01310ac6303f030e0fb6620ad20104e840352af00a497801120480210ac9403a118d4fa8620428b130f4a34041eb1090aa6253e71880f543423d20d00dba0412ae80d50a802925d804481000841da500f50340428250909663d3e69882b3a04142980d4ab802925d004480e0084293d110a2c3842824b109e63d42718c4f986203d38ca8f423282ad810508c03536d80a4972011203002109cc4c42698d0f403404260071096f4441d310905c9423fb24b10946354249880f4c3423cf8d00db40412ad00d509001e42380749700112028020ab694c423250108a6483cf0cd096e0104203131078c424221894f766203ce8d08dac041ad180d508602925b004480800841db100f3634041fb10906c63d3dd1880ab0041ad100d508402925a8044806008420bd11080c3841fa4b107c63d41c98c4f706203cd0caab4204141800d4da802925a004480400841ebd11078c3841da4b107463d41a98c505a6293db9880f3032a3cb8ca2b360412ab00d4dae029259804480200841cb13107063441b807106cf4441ab1090589423f724b10686354199880f2c3423690106b40035419007906201d2590044800008ad0a5310609402588040ec834c4178cd1054634416a4d105c64841018c0f24334416a4d10586483b08d0105693441518d10523344108121050034413b10504c93641298d90046353ea98810483364118cd2b1c04141100d8aa802925800447f8008410bd10fca62040f993100464040c98d101e01c41025010306343c88d0101c01c40e98d0f203404068071040c4040600710346343c50d3102831c409007103ef4440f30e103a94240e24d8fc66203c78d08f123403678105036036ac480d4aa602925780447f600840d1900f1034c4098c7102201c40cbd11030c4240ba4d502c92c3f11880f1c3423670106b1403540a80a8aa402925700447f40083f03d20f0e34040a0d0102633440800410243404088cd0f0c04c4080042b126402a918d0f0a34cac40100aa2034256804101ef44407310901a9424061908fc26204058cd50143294048c50f1a0424040048feec4c3f82530f083403fd3130fe894c403990100c340402b1010089403f49930eb434c4018d01004f44400b1090009423f49908ffe6413ff0d08ffa3403fe0106b040352a800a49580111fc8020ff2f4c3fdb120fe694c3ed98d0ff4c3c3faa500fd06343ac0cd0feec413fd30f8ff2c383fc2508fde9363f698d8fd66353f398d0f063363ab8cd2b0004133600d4a9e02939d00749560111fc0020feef4c3f8a530fec63c3c10cd0fe8c3c3faa500fcc6343aa8cd0fe0c413fa30f8fe6c383f92508fe29363f618d8fd46353f218c8f023363aa0cd0a9c04133580d6b0202939c80749540111fb8020fe0f4c3f7a530fdc63c3f4b120fda94c3f61930ea63343f03d20fd6c4c3f52530f6cc3e3f4b0f4faac383f42508fce9403f31908fca032abf80a4a9a01d25480447ec0083f22530fc66343f118a0f003403f08070fc0f48ac03130a9c94c3a88d009500103efb0f0f9e94c3e9a500f7864c3e59900efc3343efbd30fbc9343e19930fba6343a80d00fb83343edb0e0fa49423ed24d8f946423e11900fb26363ec0cd8fae3343eb00d6afa0292a6007494e0111fa8020f9ac403e09930f746403be8d00fa2c423eaa4f8f926423e01902af80353ea00a4a9601d25300447e80083e7a504fa493e3e9a4d4fa49323e8a4b0fa06423e398d8f8c6343dc98a8ef832a3a68ca2af00413da80d4cd00292a5007494a0111f98020f9ec423e730e0f9a92c3e29908f7c6403e618d8f6e62a3bd0ca8ef2328abb80d4d9a0292a480749480111f90020f789413e524f8f969353e524c8f869313e124c0f9292c3e41908f8e6363e318d0f8a62a3bc0ca8e963282a40104f6803533300a6af601d25180447e20083e224dcf869333e124c8f8292d3e024b0f7e6363df18a8eee32a3a50ca0f7a03736600accca029abd00749440111f80020f78c423ddb0e0f7492c3dc9908f706363db98a8eec32a2a380d4d96029abc80749420111f78020f6cc48abc2530f6a9402a41930f686403a48cd09400103d6b130f46c403d998a0f52c423d13100f386423d918a8ec63413c60cf4efe3143620106ae80353d880a4a8c01d1f70020f50c403cd9900f58c423b88ca4f603253be8c5093e041ab980d4f5e0292a280747da0083d73d10f5ac383d624b0f3262a3d58cf4f2a3313b10ca4f163253bd8c50eea03536100a4a8801d1f60020f54f443d4b0e0f5092c3d39908f3062a3cb98a0f4c33d3c90ca4f223253bd0c52ae204124f00d4d8c0292a180747d60083d2b0e4f48c383d1a4b4f4492c3d098d8f403333cf8cc4f2432b3ca0c9cf043153bc8c50f3c037ab780d4ee802b24e80a4a8401d39c004c7d40083cebd10f38c383cda4b0f346423cc98d8f3062a3cb98a0f2c33d3c80c94eec3142a0810493803536280a6ae401d1f48020f2ac4c3ca3100f263343c924d0f22c403c82500f1e3343c70ca0f1a0103c63d10f16c423c01880f143353c48cd0f103293c38c50934041ab600d4a800293c30048f0a0111f40020f08c4c3ad3120f0694c3c124d0f0264c3a98cd0f003303bfb0e0efc9423a824f8efa92c3be1908ef66363bd18a8ef26283bc0d08eee3403bb0ca893203535f00a6ad401d29f80447ce0083baa500ee89343b4b108ed0c403b998a8ee46283b18d04ec033d3b88ca4e9e3143a38106ad20353b800a4a7c01d1f30020ede62a3b70caceb23153a70c52ad00353b680aced802929e8074e6c0131f28020ed6c393b530e0ed292d3b424b0ece3333b30cc4ec432b3af8c9ceac3153a60c50eca0373a280ace8802929e0074e6a0131f20020ec8f443b1b0e0ec49363a98c50ec203e24d80d6ac802929d80747c60083b03d10ebec423a91880ebc3353ae8cd0eb8314ab180d4a740293ad80447c40083ad30f4eb2c383ac2508eae9403ab24d8eaa6423aa1900ea63363a90cc8ea204124c00d6ac002929c8074e640111f08020ea09333a7a4b4e9c92c3a698d8e9862a3a58cd8e943343a480dce8602b24b80a6abe01d29c00447c00083a43d10e8ec383a32508e8a9363a224d09363353a18c50e849403a0a520e7034035e8100e8094835e0100e7e64039f18d0e6e34c35d8070e7af4839e3130e7694c3998d00e74c4c39ca530e6434039c3100e6e63c39b3d10e6ac4239a18f8e666203990c50e5264038d8d00e60c403941900cb6040af780d69dc02929b80747be008a770ca4e2831d3860c50e5c94039224d8e26329b858c50d7203529b00a4e6201d1ef0020e4463439698d8e2431db850c52bd403539800a4a6a01d1ee8020e5ec3839724b0e5a620b848c50a6803539600a4d6e01d1ee0020a6864039618d0e4c940391a4d8e3c3353958c74e1631435980d6bdc02939500747b600839124d0e4a9363880cd4e5231d3850c50a62035af680a4e5001d1ed0020e4ec3839324b0e4a62038e0c74e12314af600d4e4002935880747b200839230e0e4692c3911880e1e32938f8c74e10314af400d4a5e02935a00747b0008390bd22bd864039018d0e3a6403881900e3632838798d0e3e62838f98a0e3cc3838ea4b0e3863629700d6bb601da6380447ae00838b9900e3632838d24d4e3232aaea00d4a5a01d1eb0020e30c3838ba4b0e2c029ae980747aa00838b18d0e24c403881900e2a6263871882b8803538a00a69a201d1ea0020e26c3838924b0e1e62a3869882b8203535780a699e01d1e98020e22c3838824b0e1e62a35700a6b8601d1e90020e1c92c38698a8c98029ae100747a2008add00d2e149343850cd2a580293860074a580111e80020e1692c3851880e1232a3840c78a540293568076a560111e78022df2f4c3768d32df0f4c37c1932c72f4c3833132de8c40b793100e06348382b100e0434835400a0e0e648b809920e0233cb833d10e0cc38382a4b2e0863eb8018f2dd6629b5b1880e083323800cc0dd6329b6c8c78db231d35b0c5292201e2488048e08940b78a4d0e06f4438130e0e029423802502dfc936b7824d2dd8635b5d1880dfe31ea4b007ac64c4c37eb100df8c40b183100dfc648b7ebd10dfac3837e24b2dce635a7598a6d686203738d049d6329b6b8c78dae31d35a0c5291e01e2478048decc4c37d3d10de6c42a769904df6629b5c9880dcc335b6e8c78dac31d3598c50d52028a4a807891c0123793100df4f4437ab10add264137c98a6d706203728cd6db831e36a8c74d6431437c00aa92801e2468048deef4437b30e0dea92ca7618a6d6e620b6d8c78da831d3588c5292601e2460048de8f44379b0e0de492c37898f8de063cb7418d6dde629b5a9880ddc329b6c0c78da631d3580c5292001e245804a92401c37724d0d9431c377a4d0d9231c377a4d0d9031c37724d0d8e31c2ee24d0d8c31c2428040dce940b0424d0d8a31c2420042c0cf4c3620c70d28034374bd30dda3343618c70d8431c375a4d0dd86483608c70dd0940375a4d0d8031c374bd30dca94c2e62530d180342e5a500dce9343753d10dd2c3837424dadc6629b57188291201e2e52530dc894037424d0dce9343733d10dcac3837224b0dc6641b579880dc402aa450078dc694c2e4a502dc6c40371a500b7a64c3711900dc294824300a290601c2410042dc064037018d2dbe64036f98d2b5ac4036e3d30daa94c3618d30902010acebd30ab094c24f8d30cf80342400040db2940369a4d0dbc6483650d00d8233423f8040aac94036ba4d093c3403630cd08fc01036ebd10db8c3836da508db093636d18f4d9a6203648cd893a33435e80788fa01036ca500db09343640d00d8033423e0042b3694036ba4d09383403628cd08f601036b3d10daac3836a2508da693636918f4d966203638cd8d7801e23d0040da264036818d0d7e34c35d80708f201024d8d00d9e64036718d093434c23c0042aee940366a4d0d9864c2a39900d9663424c8d00d7c33423b8040d94940364a4d0d9064036398d2ae294036324d0a8264036298d0d88f44361b0e0d84942360a4daade93436018d8d7e33135f0c50d7ac4035e2500d7664835c3100d64640af53100a6264032d80a0d6c63435818a0d7433c29798d0d6862835cb0e0d7092c35b98d8d6a62a3578c76d5a314a438048d6c63435a98a2bd063435a18a0d66c3835924b0d6263635818a8d5c3353568c529100123571900a5c634ae0a500d5e93435718d2a54634b5698a0a543343568ca2d4ef4cb533d30d4c64cb543108d50642b460c76cb631434600d6cf801233e0044cb6008b450c76cb43143450106cf601233d8044cb40083523130d3a34835600a0d3ec42b489906cb26203440cd4d5632ab3d0c78ce831d3298c50d5402a35480a0d3cc4034c0d20d50028351b108d4e629b2c1880d3833e34b8cf0d0e335b3c8c78ce631d3290c50d4c02a352bd10d48c38351a4b0d4463e35098f2d1e629b2b9880d4033e34d8ccacf031e3390c74ca2314b4fbd10d3ec3834f24b2d3463eb4b18f2d1a629b281880d3433234b0cc0d1a329b388c78ce231d3280c50d3af4434e30e0d3694234d24dad1c635b2b1880d3231e34c30e4d2ec3834b24dad24637b2a9880d2a31e3483d30cc631c34a00d0cc431c3499920cc231c346a4d0d246483300c70d22f4434830e0d1e94234718fad0a629b279880cfc31e32f8c70d1a93432f0c70cfa31c343a530d18034344bd10d16c3d34218a6c9c62034500d8d12f44343250ad06629b261880d10f44343b0e0d0c92c34298d6c9a620342a500d08f44b41b0e0d0692c3412522cfc640b409900d026343403d22cfec4c33fa530cfcc4033e8d00cf2f4c339a530cc434c33e00d0cd262033d80d8cf4f4433cb0e0cf0942338a4d8cee63e33b18f4cea63c3339880cc033632f8cd0ce8f44339b0e0ce4942338a4d8ce063d3321880cbc3363379900cdc63432e8d30cdaf483363130cd694c24c0d00cd4c3e334b0e0cd0942333a4d8ccc6423329900cc863632e0cd892e334331bd10cc4c38330a508cc093632fa4d0cbc63632e8cc4cb831432c3100ca464032d80a0c9c31d3258c50cb402a32cb0e0cb092c32b98d8ca062a32b0cc8caa3303268c76c9431432a30f4ca6c3832924b0ca263632818a8c9e3293250c50c9e63432730e0c9a9363261880c9692cb2518a8c9432a2948100c86f4c324a530c7294c3009932a500403213d30bb434c2940100a4e04c32398d4c906292f81880b4a31e323a4c2a4c04c3132504c8e93230624b0ba23412dc8cd4b7031d29b8c52a4a04023b0048a4c04c2dc98d69d06292f79880b6e31e2928100c80c4c3193108c16c3832324d8c8a931a7098d4bdc6202ef8d04c883292d18c78aba31d29b0c508ea0123182500c7e9423122504c8693230524b29c06292f69880b9e3413210cd4b4431e2ae0c74a6a31423a0048c82f4432030e0c7e92c31f18f8bd862031e8cf8bba3292d08c78ab631d29a0c508e60122390040c269402920100c48f4c3092500a4604031e1920c6ec4c3178d20c1af44318b108c0e6412f59880b9a33531d8ca8b3c31e2ac8c74a6431431d00a88e20123183100c1af4431b3108c726292f51880c5c33e2e60cd4b3a31e2ac0c74a623142380048c70f4431bb0e0c6c92c31a98f8c6863c30298a4bd26203198cf8c5a3322ce0c78aae31d2980c508de0123193d10c62c3831824b0c106292f41880b963413160cc8bb83292cd8c78aac31d2978c508dc012317bd10c5cc38316a508c5893630218d4bce6203158c78c48f4c31530f0c2494c30cbd10c52c3e31430f4c4ec3c31318d4bcc6202cb8c78c4af4431230e0c4663e2f29880b2c31e308a530c446343108cd0c36f4431030e0c3e63630f18d4bc862030e8cd8b2a31e30e3d30c36c4830d0100c32f4430c3108c2ec4130b3100c209422fb1904bc66202ca0c78c2a03630a00d0c26f4430930e0c2293130824b0c046352f11880b2631e307bd20c14c403072520a42034306a4f4c186292f09880b2231e29000d0c16f4430524b0bc06202c80c78c0c94c2ba0c72a3a04030480d0c026342b98c72a3804030424d0ae431c30424d0ae231c30124d0ae031ca8d80d0c0ef4430330e0c0a9423020cf8b923292d68c74ade31c2970c508da012301b120c049402b70c70ada31ca8d00a0c026342b48c72a3004030000d0bfec412fca504bfc9322faa4b0bfa6362e40d04bf83352d60c74ad031c2968c52a2e0402fd80d8bf40342360048ace31ca8b00d0bf2f442fc30f8beec3d2fb30e0acc31c2fab0e0aca31ca8a80a0ac831ca8a00d08d6010a898130be8c482f9a500be4328a890100be2c4ca8880d2a20034a8780d0bdac402f519029f40342f318d4be06262f09880b883352f78ca4a58314a7c80d08d40122f730e0bda92c2f618d8bca6352f418a8bc06202e18cd4bb63292958c508d20122f2a500bc4628a7c00a0bd6c382f524b0bd26362f418a8bce3322e08c74a543142340048bccc382f2a4d8bc89312f1a4b0bc46362f0a4b0bc062aa7b8070bbcf4c2a30c70a3a04022e8040b9ef4c2ed0cd0a8a31c28e01008b80102a20c708b60102ee24d0a8631c22d0040bbef442ef30e0bba942a6e18a4bb66202d50c78a8431c22c8040b969402ee24d0a8231c22c0040b5231c28c80d08ae0102e1a500bb6934a7b00a08ac0102eabd30bb433429f0c70a300402eca4d8bb0635a6d98a4ba86202eb8cd8b5031e29e8c70a2e0402eb3d10baac38a6c18a4ba66202d38c78a7831c29d8c70a280342ea30e0ba6936a7a80a0b9ef4c2e625308ce0402e73d10ba4c3d2e898d69ae6292e21880b800422330100b7c0342e83d10b9ec382e5a4da9aa6292e19880b9cf442e52508b8c641a6998a4b846202e6bd10b98c382e5a4d8b9492c2e498d4b826202de80a8b9294023080d0b90f442e3b0f8b8cc382e298d8b7803623000d0b8a64c2dd80d0b88c382e1a4d8b8492c2e098d8b7402a22f00a0b80f442dfb0e0b7c9422de9908b783412dd8ca69a431d2dd0c50b729402dc1900b6e34028701308aa0102db2520b5434022a0040b6a9482d699008a601028680d08a401028601008a20102da3d10a160342d99900b646342850100b6201c2d83d20b5ec4c2d72530b566402d30d00a120342280040b5a9402d48d02a100342278040b58f442d59880ac8342a8380d089c0102d53100b5234028400d0b50f442d3b108b4c62029d8d08a0e0342d13d30b3a94c2b98d32a0c0402cba504b4a9322c8a4b0b486352c39894af8620a828100b46f442d130e0b429422cb2504b369362c824b0b4063d2c31894af26202b90cd8b2cc4c2c9a4d0b3e6482b80d02a080342cf3d10b3ac382ce2508b369362cd18f8b3263d2cc18f0aee6202b88cd8ade3342cbbd10b2cc422cab0f4b28c382c9a508b186412c918c4aec6202b70d08acc3402c8b0e0b209362c798f4b166352ba9880ada3362b28cd2a060282b20d02a040342c73d10b1a93e2c624d4b1692c2c29894afe620a8080d0b089302b61930b143402c48cd2a000402c40040ac434ca7f8100b0ef442c33108b0a9412c224f8afc92c2b59908ac26402c18d08b04f482c0b130b0094c2bf9900afc6242b00d029fc0342beb0f8af8c382bda508af49402bca4d8af06422bb98d8aec6292ba9880ad43362af8cd29fa0282ba3d10ae6c382b924d8ae26362b818d4ade6342b718a4ada6202b20cd4ad83312b58c64ad4314a7e00a0ad2c392b430e0ace6372b318a4aca6202b20cdcac63332b10c7cac23192b00c54abe314a7d80a0ab8f4c2ac2530a8a34c283010089a0102af18d4a9662028281008980102aebd10ab8c382ada508aac9362ad18f4a926202a18cd8a843342258040ab2f442ac30e0aae9422ab24d8aaa63d2a39880a823362250040a7634028100d08920102aa3d10a9a62028080d08900102a99900aa46342a00d30a000402a8807088e0102a83d20a9ec4c2a72530a9a64029c8d009fc0342230040a98c3e2a5b0e0a949422a4a4d8a906422a398d8a7e33629c0cd09fa0282228040a8cf442a2b0e0a889422a1a4d8a849342a098d8a763352a00cc4a7e31427e00a0a7cc3929eb0e0a7893629d8cdca7433329c8c54a7031427d80a0a6ac4029899009f403429b8ca69a231d2960c509f203429b30e0a6a92c29a18d8a5e62aa678c74a56314299b0f4a64c38298a4b0a6063629798a8a5c3292950c50a5c63427b00a0a5ac3827a80a0a5892c29598a8a5432a27a0072a46c41a90b0e2a529362919904a526292909882a38341a940ca68ce31da7d0c50a3804123380d4a50029a830048a0c01127d0022a40c38a93a4dca4e62b2901882a4c32ba928ca6a2631fa330c769f231428980dc8cc03529300aca4a029287004ea0a01228280449f20082923d10a46c3829124d6a3e92ca8d8cd6a2031da7c0c52a08012290a4b4a4092c28f98aca3c620a8d0caea2a329a7b8c52a0601228ebd10a38c3828da4d4a3492c2868d04a32335a308c769ec31428780a8a1001227e0040a30c3928bb0e0a2c93728aa4b0a283372858cd68c031da7a8c50a0e01227d8040a26f4428930f8a22c382882508a1e0422873d10a1a6422861904a1664028518f8a12620a840d0aa0e3402840108a0e04028330e4a0ac3828224dca0692c2810cdca023352800ccc9fe32b27f0c549fa31427e00d89f603427d24b49f292c27c18ac9ee62027b00ac9ea029a2f00449e8008274193098832823b00d09de629277188098631e27699309e66342668d3097632824a81308ea04025d0ca08e803427618d099633425c8ca08e604c279010092603424900d08e4028239a5309e494026500d096e01c270990096c32824701309c064025a8ca08e004c25a0ca09e204024600d09d66342648cd0966328237010091e034278a50096201c26e18d298c6282600ca08da04ca2000a09b664c25f8ca08d803426c18d097c32827801008d602827825009ae64c27799028880342640d00914040a2100d09aa63424481009a66342690d009a264027718d08d40282638cd091003423480a099e628234010090e03424f8c709d693424f0c709daf44276250893a31c275a4d093831c27530f09c094c23380a09c8f44274b0f49d063526b98a49a262023300a088801e23280a09ce93427318d08c8028272a5008c60282723d109bc942271a4d89c493426c99049ac62926818808c402822180789c2f4427030e09be93d26f24b09aa64126e18d499e62022100789bac4826aa5309b894023080a287e01c26dbd109b4c3e26cb0e09b094223000a08be02826bbd109acc3826aa5089a8932269a4b09a402a22080a09a2c3826824b099e63622f007298c640243010099c94c2663d308ba02822e00a08b6028264a4d090a03422d00a099af4426630e099694226418a498e6202630c7899404222c80a088001e264a4d08b004c24200d098a31c22b80a087c01c264310087e028263a4d08ac01c263310098a340262190098634022a80d090604022a00d0980640229813090404022900a08a2034261313098294c25e99008a0028260250089e02825fbd1097c94225e988089c02825d3d3096a94c24f8d3090004c22680a0978635253188089802825dbd10974c3825ca50896693625c18f494862024f0cd893a33425b81088fc03623e80d089602825b3d1096ac3825a250896693625918f494262024e0cd896204222501008f603623d00d093634022480a0960f442549880890028257990095c63424d0d308f004c22380d095a01c2563d20956c4c255253095264024c0d0095004c22300a094ec3e25330e094a94225224d8946642251190094263624c8cd892e33425001088ee036222807093ec3824f24d893a93424e18d893633524d0cc493231424c0c5492e31424a3d3091a94c24080708e094c2400070922940245a4d092c64823f80708dc940247a4d090a03423f007092af4424a30e092694224824d8914629244188290c31e249010890601e23e807092294024824d08f801c247a4d090803423d807091cf44246b0e0918942245a4d8912641243988090c31e24100788f401c244a5308da940245310091294024424d08d064024398d290cc40243250090a93422c1900908634241b1008a694c2412500902f4424030e08fe94223f24d88fa93423e190889464023d98d88f463423c8cf48f033123b8c508e8f4c23825308ce34022e013089a01c23b18d688862923518808cc34022a807889801c23abd108e8c38239a5088dc936a2118a48d262023901088b403622c80d08a801e22580708e2f4423830e08de94223724d88da63523418808b0036229807889401c236a5008c233422901308ae04022780708d8f442300cd08d604222700708d4c38234a4d88d063622f0ca08ac036233b0e48ccc38232a4dc8c8933231a4b48c492c2308cdc8c033522f8cac88231d22f0c508baf4422e30e08b694222d24d88b293422c18d88a434122b8cd487e31d22b0c508aaf4422a31088a694222919088a2641228188089e3422270d0089ac3922630e089693622518d88923372240cd488e3332230c5488a314a2224d088834ca2019008843342223d10886c382212508882628a1f8d08880c4021f98a087c340a1e310086404020c8ca685431d9ef8c5083001221d2500870936a1b0cd487a31d9ef0c5084c029a0400488080111ed802086e93421ca4da85033521e0c767ba31421280a680e01220180447b400821db0e087492c21c988286831d9ee0c5280c01220100447b2008a1c30e087092c21b9882848329a198c767b031421200d486601da0080488020111ec002086ac401f70040850c4021900a07da0101f600408666281f5804086cc3821aa4b0868636a110c767ae31420700487d401021218d08666281f4804081a010216b1008640281f3004086262a2180ca684231d9eb0c5085e02a20600487ca01021730e085a92ca0f0c767aa31420580487c80102163d207c6010214310084a640213b0e08569312150ca483831d9ea0c50852c3821424b084862aa0d8c767a4314213b0e084663620f8cd683431d9e88c5084cc38212a4b084862a21198808363352110ca67a631420d9900844634210b0e084093220fa4b083c63620e8ca883a34020e30e2836936a0d24b083663620d1880832634a0c0cd083003420b98f281c33420b3d2082af4820a30f4826c3c20930e28223342088ca0820c3ca07a50081e640a050cd081403420724d081a03420630e08169362050c507c6036203b1008066401f681008123291fa0c50810c38203a4b080c63620098a880a3311f90c507d602a1f500a0808c38201a4b080463620098a88003311f78c507d202a1ffbd207c60341ff30f47fac3c1fe30e07ec3141fd8cd07f43281f401007f2c3c1fc25007ee6401fb0cd07c20341faa4c87e892c1f998d87e462a1f88cd87e03341f78ca87ce02a1f000a07dcc381f6a4b07d86361f598a87d46281f48ca87c60291f400947ce0081f324b47ca92c1f218a87c602b1f1009c7c20091f000207ba9341ed0cd07be01d1ea00447a00081ef24b07ba6201ee0ca87b031e1e9804679e0081eda4b07b46201ec8ca87b031e1e900a47ae01d1e780207a43341eb8ca07ac92c1ea8ca87a892c1e998a87a432a1e88c507a06209e78c7879e01e9e63d3275264d9b798a650a6201c40d3065c31e12d81363ae0410eb00a41b40089e5bd3079694c9d419366dc629942188075034d1b70d065e231e1788c7450831410581326d6629941988065431e8e981343a202906c80206586359b518a65046201948c7a3a40410a180d43a00298a2007c1b00089b498a65026201b48d365da31e1768c745023148a198d66d062994018806d03410a18cd465031f9760c785d831d1400c50790c4c1df993674064193f988077634d1af0cd65d631e1718c744f23141db01344960418e780d41ae0081e1310a7486439cf990479c62993f18807343431ae8cd464e31f9750c785c431d13c0c504a4043125010639c0351e680a628401f09e804c1ac0081e0b1026c664d9d119064fa6201cc0d046b83359748c785c231d13b8c5038404d128010639a03506a802078ec421df190e6c46411e618a64f86201dd0d0c6b63351930c7e5d031e1700c744ec3141da810c3820418e600d47960298a0807c27801306a0020794f451e4bd10790c381e3a4b078c6431de98de74262b9ce18a64f66201e28d0c6b23411dc8cdc72e32b1928c7e5ce31e16f8c744ea3141e2010e3940411d980dc76403512780ac48e0298a0007c2760130698020786f459e13d10784c381e0a4b27706431de18de6ae6359ca98ae72862993a18827783431ab8d047703371ca8cac7283291920c7e5bc31e16f0c744e83149d8810e37e0411d880dc37e03512680ac49802989d007c27401306900207812501dfbd1077cc381dea5087789361aa8ca464231d1398c5076004112280d639202989f80741a20081ddbd10774c381aca5307729421dc24d876f2501db3d1076ac381da253a39494c1d9a5087649401d8a4d87606419cd98d64f46201d78d286a83299720c785b431d1390c5227c01e09c804874cf581cf3d3075c9341538c70746f4e1cebd3073294e1d6a4d872064d1d618d66a662993898807563361828c7854c31c11f013635e0411d500d432802908a80441a00081b1bd60744f4c1cc253054a31c1d2bd386c4f4c18f99347526359a918a64e06201c40cd060831e1520c7025204d8d701047500350c980a4228011067802074f2501d33d1074ac381cb24d87266419c798d669a629937188060631e1518c7071c04111e00d4324029089804419c0081d24940746f441d130e074294e1caa4d872893498f19067226359a618a64da6201810c7854431c8d6013425004112000d4322029089004419a0081d03d1473ef441cf30e473ac381ce25087246379a598a64d86201808c7854231c1cd810e3540411c680dc24e0350c800a627001f08880441980081cd4940732f441cc30e072e94e1cb25086ae9401caa4d87289349a8193463c6411c898d64de6201800c7854031c0c7813424c04111f80d635a02908800441960081c9b130724c4014f0c706a0c4c9c8b1026a09581c8a5005fa31c9c84940720f449c7b10871e94e17e0c7231c0350c700a621e01d08780441940081c7313071ac4014c8c706fcf4e1bebd307189361c5a4d06f464d1c518d669462993598807123361c40cd05f631e14c0c706ec04d8d3810470e0350c600a41920081c324d870a6371c218d6692629935188070633617d0c7852e31c8d301047040371c080d431602989b807c1900081c03d146fef441bf30e46fac381bc98de68c62993498805f231e14b0c706f80431ba00dc6e60350c500a626c01f06380206f72501bd3d106f2c4214a8c706f004a1b901063440350c480a626a01d06300206ef2501bb3d106eac4e1ba31086e6c401b9190668a62993418805ec31e1488c7226801e1b1bd386ccf4d1b13d306c0f441b8b1086e0c3d1ae25386b694c1a919346de63519e98a64ce62011c013424a0411b700d430e02906280206bef441b6b10c6d8c3d1a2190c6d66371b518d4678629933188066e04309201046d20371b400d430c029899807c1880081b3c9406ccf441ac250869e6411a098d6676629932188046c04119a00d430a02906180206caf451b23d106c6c391b130e06ae9361a818de67462993198806c204311b80dc46a0350c200a626201f06100206c0f451afbd106ac9421a7190c68e64199c18a64c462011a010c3e80410c180a626001f06080206bcf451aebd106b8c391adb0e06b49431aca5086b09371aba4d86ac92c1aa990c6746411a618dc6966351a018ae4ca6201aa010c30404111900dc46203519980ac23e029899007c1800081a9c9406a4f441a8b1286a0c421a7b10469cc381a6a53867494c1a6250869694019f98d846004108f00d4302029887007417e0081a53d14692f441a430f868ec381a3250867c6361a2810c66403708e80d430002905f00206892501a1bd28684f441a0b13868094e19f993867c64c0f8813625e04119880d42fe029897007417a00819ebd14678f4499db10e674c4299c30e067694319d250867293719c24b045e0430f8010466003708d80d666002b88d80a417800819bc94066cf4a19abd10668c4e199a53866464d897990466263519818a64c262011701382fa028896807a64d258193316063e958197a4f260865899719006083581970d0065a941196250065693e18524b265464299499006543421948d022f804d19401042f803508c80a621601d0858044176008193c94064cf44192b138648c42191a52464494818f250860e92c190993a60464298099006003420bd013445a0418bd80d4230029885007421201105d002062c948190494063ef4498f310863c94218e81284560418bc80d42f2029884007421001105c802063925018724b063604a8bc01042f003517a80a620e01d083804417000818d3d14632f4418c010c62e03e8bb80d42ee02905b802062cc5897fa56262a64c18a99005fe35818a007262664018998d045404d8bb01042ec035189007462201c05b0020621254987bd6061ec5818725325f064c17c0d3061af4d1863d28616f481853d12612c4e984313260ec42184a53861094c183a50a5fc64297b99005fc34217b8d0060c04d0f581062ea0350ba80a620c01d083004416a008182c940608f44181b138604c42180b10060094217f98f45fc62014f0d385fa34217e0d004520418ba00d42e4029086007620a01105a00205f6f4517d3d105f2c4217c18845ee62014a8d085ec0438b980d42e202917a007e20801105980205ea95897a19605e8358174bd385d0f4c170a5385c094c16c19345a064917998d45e4631157988054a34e1520d3044e04d8b801045e20350b000a420601105900205e063717798d45dc63315f188455c6208b781045da03717600d42be029148007c20401105880205d6f451753d105d2c3917430e05ce94216f24d85cc63f17298f45ae63716798cc57662115618805443361508cd05c80438b6010444a03711200d42bc029147807c20201105800205c6f451713d105c2c3917030e05be94216f24d85ba64316e18fc5b663d16b18dc59c63315c18845526201500cd85b40430ae810444403711080d62dc029147007c20001105780205b325016c3d105aec4216b250859a63e16618f456e62014f0d0852a34016a812843e0418b480d42b802914500741fe01105700205a8f45169bd1056c62115a98805a404316880fa2d00350ad80a451201f07f004415a008168494059ef4e167313859a94e166253456892c165990459464016498d4590634163988053a34e14e0d3058c31e10f01362ce0410ad00d458a01e162007458601c07e80441580081613d34582f4a1603d2457ef4815f3d1057ac4e15e3130576c4215d253857294c15c250856e64215b190456a64015a18f85363421498d0056604d0f181062c80350ac80a451001d07e0044156008159310c562c3f15830f855ec3915730e055a94215624d8556642155190055263614d0cd8524334154010c43a0370f100d62c60290ac00741f6011055002054ef451533d1054ac3915230e054694215124d854293415018d853c34314f8cfc53c33714a8cd453a33314e0cc453631514d0c5053204307d010443603710d00d62c40290ab807450e0130548020530c3914bb0e052c93614a8cdc5283331498c5452431414880dc1f20358b080a42ac01d143004c150008148494051ef4e147313851a94d146252851692c145193851264d144188050e34e1430d3043204e13eb1084f8c4013b99084ec6401380d0450a3291338c744c031410b810633603514200a42aa01d053802050632b1410ca44cc31d12f8c5233403514080ac5000290aa007625801305300204fec3913f30e04fa92d13e24b04f663613a18a84de32b1328c764bc31413d00de32e03510a80ac4280290a9807625401305280204f2c3913c30e04ee92d13b24b04ea63613a18a84e63371318cd44da32b1360ca44bc31413900dc2a403510900ac4220298cc807625601305200204e2f4413830e04de93613719084c664013698d84d863410800d631a0290a8807621a01105180204d6c3913530e04d263613400de3100290a80074144008133b0e44ccc38132a4d84c863713198d84c462010780dc3b60358bf00a44c201f88d007414200813024b44be92c92f18a84bc32a10700ac3b40298a7807429e01105000224b2f58924bd304b2958124a5324a2f4e9243d304a294e124253247a64d92e98d647262990c188047a34d11c8d044ba3359140c7845031d10c0c504b803687c00781f00128e13d624a0f4c0e125604a094c92c3d3a382f4c12c253838294c89499364b663591c18a642e6200948d3447034112d8cd644e31e1138c7442e31410580d21ee01e07b80484b525012cbd104b0c3812ba5384ac94212aa50249c93692324d248864191d98d642c62012a0d284a63481210d044743351198ca644c31e1118c7442631487b00781e601212949404a2f4412830e049e94e127250a37e940126a4d849893491b993625064192018d642a6200930d0447e3351190ca644a31e1110c7442431487a80781e4012125bd14494f44124b0e4490c38123a50848c936122990e46a64192198de24e63590a18804823371188ca445a31f9120c7844231d1088c521e801e0788048488c4c121b10048494c120a50043831c11bb162358c4c120310031e94c11fa50043631c076004047d25011ebd10478c4e11ab130476c428d531004749421159936460629908188045231e10d0c721e001e11cc940470f4411bb10846cc4111ab100468c38119a53830494c1192508462940118190445e629907988045c036877807a2f4f58916bd302f4c58116b130458954115a530454948914993045234c07680a21d601c0758040451250113bd1044cc4e8b6313044ac42112310044694e0aea530444942110a50044064910f990443c63d10e988043834e07d0d3043634210d0d0043201e0750040430f4410bb0e042c9428cba50042a93610a24d04266420a9190042463610898d04203351078c7441c314877004a40af4e9023d3040a94e10225323fa64d90698d63ee6298f018803fa34d0fb8d0441a3358f48c783d231d0f00c5041803610580d241463790498d63ec6298ef98803ec3411050cdc4123350f78c7e3d031e0f40c743be31410400d840ef451033d1040ac3910230e040694210124d84026438fd98de3f46358ef188040033e0ff8cf03f23370f98ca43dc31f8f38c783cc31d0ee8c503fd2500febd103f8c4e0fdb1083f4c400fca5083da64d0fc19063e46298ee18803d431e0f08c703eef450fb3d103eac430fa30e03e69420f9190c3e26370f818a63b66200f7c9423dcf4e0f731383da94e0f625283d692c8f519383d434e0f4bd143d0f440f3b1083cc9420f2990c3c863f0f198843c46200f08d081f23400f030e43bec380ef24d83ba6360ee0cdc3b631d0ed0c5039af4e0e63d3038494e0e3a53438294c0de25043b29350ec24c836492c0d719343ae63589298a43366200c98d3430e3410eb0cd42e031e0b00c742aa3140a701001d20120dda5043aa9370ea24c836292c0e998dc3a46350d098ae2486290cd188030c3410e88cdc3a03350be0c7c2de31e0af8c742a83140a681001d00120e7bd1439cf440e6b0e4398c380e5a50c3949420dca50438a9370dfa4d836092c0d698dc34062b88f98a43326200e48d0c3083410c88cdc3203350bd8c7c2dc31e0af0c742a631407380483912500e3bd1038cc4e0dcb13038ac420da24d03566410ce98a43306200b68c782980340e23d14386f440e130e4382c380e0250837e9360df190c3586370d518d432e6200de8cf831e3370c10ca42f431f0b60c782ba31d0a90c501cc0120de3d14376f440dd310c372c420dc30fc36ec3d0db30e436ac380da25083526430d219043666370cb18802d631e0d930e4362c380d824d83506370d198d432a6200b50c782960280d7c94035cf440d6b1083589420d5a5043549400d4a4d435092c0ce18a82f234d0c70d043023350ba0c742c431c0a88c52294034072804834ef450d33d1034a9430d224d434692c0d10d0c2ee3410c00cd42e631d0b08c702a03148a480d01c80120d0c940340f4e0cfb12833cc380cea53833864e8a40100336c390cd30e03329360cc18dc32e6360cb18a432a6200c68cdc3103350bf0ca429e3148a280a01c60120ca4940326f440c93138308c4c0c8b108320c400c7a5082f264d0c7190623c6290c698802e431e0ab8c702940340708040318f450c5bd10314c420c4990c2ee64188e98a43106200b88c782ac31c0a480d030ef450c33d1030ac430c23108306c380c125083026430c019042fe63788d98a42fc6200be80d81c40340be49402f6f4e0bd31382f294e0bc25342ee94c0bb25282ea92c0ba19382e664c0b90d382e234c0a381001c00100b83d142def440b731082da9430b625082d69350b524b02d26430b419042ce63f0b318ac2ca6250b218842c66200b10d082c23408a300d02c0f450afbd102bcc420aea5082b86430ad99042b463f0ac98842b06200ab8d082ac3400a300d01be0100aab0e42a8c380a9a4d82a46360a88cdc2a033588d0c7429e3140a280a029cc390a6b0e22989378a5a4b02986370a598822943378a48cd629031f8710c7628a3140a500dc2920350a400ac1c40290a3804e28c0120a3004428a0080a0c960278c58094996024a64c08a0d6020632807b81601d20340a2250426693509624b024864c0a1990023262a0858ca820432807400d01bc02a0a14940282f440a03138274c4209924d425692c094190824e64088c18a827e34e0890d082223400850ca820232809f01381ea04207a01001ce03486e80a827b25009e3d10276c4e09d310826294d09c250425492c093190823e63408c18a82203420848ca820032809c81381cc04c07901081e204006e80a8262c5809c313023c64088618a02103580878d3020a32807801301ca03486d80a026f25009b313823a64009a8d3820832809a01381c8034099c940264f4e098b138260c3808d990025e6360870d3825c336077813825a03686e00d0258f44095b10825494208d18d021a34207701081c6028094bd10250c42093b10024c94207d0c701f231c092bd14248f44091b10c244c3f090b0e4240c3808fa50823c64308e990423863708d98a423462007100a01b801e08cc942230f4e08c313822e94d08b24b221864e0860d381da04e08ac940228f44089b138224c42088b100220942084193421e64108718a421a6200860c781d804207080a01b601e085c940214f4e084b13821094e083a53420c92c082993820864c07581381c0034081bd14204f44080b10820094207f990c1fc64107e98fc1f862107d98801f434207c8d001d404206f80a01f125007bbd101ecc4e07ab1081e8c40079a5381cc94c07925081e294007819041de62907718801da31e07601081d601e07500701d2f450743d101cec4207325081ca64307219061b862907198801c433407081081c001e06f80701bd25086ebd381bac4e86e24d21b664e06e0d001b604e86ab10a1a8c4006a99081a86408678d061b43298628c7614e314067810418a03506d00a6164012059004414e00886c8cae1b03298620c7614c31406200d41b202b06c00a4176013858804816201105300201aec3906b30e01aa92d06a24b01a663606918a81a23378610cd619a32b8660ca614a31406580ac18001d05d004e16001205780441480080683d1019ec380672508184940066a4d819893406598d81723410650cd617e31d8518c501680120548040192c3906430e018e9360630cdc16e33585f0c761443140598048150010062b0e4188c38061a4dc184936060a4b018063605f8cdc17c33505e8cac17831d8508c50176f4485d310817494205c990817064105b990016c63e05a98821683428598d001680420598100164c39058b0e016093605798d815c3370568cd41583330558c5415431405480d8150034053a4b414c92c05298a814832a05180ac144029050804414000884bbd3a12cf4c04ba53812c94c847193e11a64d84f98d60fe62982d188011c34f0468d340fe34104f8cd40e831f8330c780cc31d02d0c500a004f027813607804104f00d4078029814807c05201300b802213a63784e18d60fc62982c98800fc34104e8cdc1383350398c7e0ca31e0328c740b231481d810413603704d00d4076029814007c05001300b0020132f4504c3d1012ec3904b30e012a94204a24d812664383e190611663784518d60b06200490d0c11233703d0ca40e431f8320c780c631d02b8c5012204301c010409a03702600d6074029813807c04c01300a8020121251047c94011cf45046bd10118c4e03e3130116c420453100112942044193c0e064d043990c10c64183c98a60ac6200348c780ba31c042813c04204d025010c09204181a80d4062029812807c03a01100a0020108f45041bd10104c42040990c0dc64183c18a60aa6200340c780b831c040010c04004181a00d4060029812007c02600803fbd140fcf4403eb10c0f8c4203db0e00f494203c990c0f064103b98dc0ec62982a188009004302001040ea03700f80d405e029811807c02400803a49440e72508393d380e4c4e038a53c0e094e037a5340dc94c036a52c0d894a035a4b40d492c834993a0d064c0348d380d034c023813c07e04d817010405c03503380ac03c02980e007403801100880200ccf45032bd100c8c42031a5080c464303099040c063f02f98840bc62002e8d080b8340023010c07c04181680d405802902d807c03601100800200b4c3902cb0e00b093602b98d80ac33702a8cd40a831d0298c5008a03701e80d6064029015807604401300780200a5251028c9400a0f45027bd1209cc4e81c313209ac42826310009c94e01c253009a942026250209664f81099360946438249906090629822988009634f0108d340943430248d040903350238c7e08c31e0230c7408a31480d00780340120223d14086f448213108084942820990e04064182018a607a6200208d0c0403410200cd407e31f81f0c7807c31d01e8c50078f4501dbd10074c4201ca50c07094201ba4d406c92c01a990c06864101998ae03e62901918800623430180d0405e3350170c7c05a31e0160c7405631401500d0032012014c944051250013bd3804cc4e012a53c04894d011a4d404492c010993804064c00f990003c62a00e8d3803832a00d8ca003404e00c80d003002a00bb0e402cc3880aa4d802a63680a0cde0263358090c7601e31400a00dc02603500900a40220138080048020011007802001cf45006bd12018c42006250a016643805190601262980318800163430050d040123350040c7e00e31e0038c7400c314002810c00804180180d4006029801007c004013000802000003f 18 5 13 12 1 6
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x1cc1e18e5f88c92fbcc417ce314be70095f380a2f80c417be314bdf00e5e518d2e2cc49708630b543125aa18c2d492616a2328b4618e5a19892d08639678620b3b18f59d98a2cdc63966a630b3431259a0ca2cb4c6963c028b1a31a58b8c72c24649604334b0031457c0ca2bd0c555e2620af118a578a4c2ba0c695ca628ae231856e8cc2b746615b0324ad719a56a0cc2b3463959831cac918a5628c72b0c02358292cac01935600c52b00c4157e314abf19455f0c72adc63955631caa84965538c72a9c661532330a9701454680a2a0c05150431ca814965400c72a00c694fa328a6e19853298d29906614c431ca5f00e5118ca286cc5142601ca1119850818d283c66940e634a03314d0100a28040393f80289f931a4fa80727d0c413e432a9f21944f88cd27bc6613c80109e30084ed8ca274c0513780349b70144da80a26b863d35692c9a90144d3988269062934802899018e4c20ca26006552fe01c97d00e4be0cc25c06392d401c96831a4aa8cc254466129a63494419449f98c24c403925c01092300e48b8c5245803d22c01291601448700a6434c6921493c90831e4838ca23f86551cc6348e561e470a50233126917e9348b2314458b0f228cc811269408884a04438ca221cc5110c33488419a43d24f21e4c510f263c8714a043800421c0c790dc62886a1a043318a21898790bc93c85a31a42d24ca1652590b263685931542c990215928109a3348494a0423190211463908494083819a419a4d20b528104e6288264a041298a209526b04894082331441180a208c66904462881c31a40b24d2034c6101833480b014404a4d1ffcc68ffec387fe49b3ff0cd1ff0c68ff63347fb61e3fd18f1fe4668fea93c7f431e3f998c1fc9878fd8c3c7eb49a3f524f1fa5264fd09317e831b3f424f1f9cc68fce9407e63203f21901f88680fc26287d91943eca4b1f60c54fb03287d61943e9a4f1f49260fa43287cb31e3e51899f1cc40f8e9347c63143e20ca1f11258f8662a7c31953e18ca1f0c052f866327c100ebe0b0e1f00c52f806267c03103e024d9efd258f7e6207bf31a3df24d1ee8668f6e9307b53143d798a1eb8632f4a01d7a53143d230e1e8cc54f460297a361c3d124b1e88c40f443317a24a03d08ca1e84020f42c387a0194bd00c51e80024f400117a031a3cf8cf1e7d870f3092c7983103cc0cc5e61268f2e63479049a3c7a4d1e38c68f1c33478d61c3c524b1e28c54f1402a78a19a3c4b0f1e20068f0e0287876203c18cc1e0cc50f046407811943c098d1df526cef492c77a3103bd0ca9de8c68ef233477918e3bca4b1de0c6cef062077819b3bc0ca9de063cef031c77818e3bb8c95dc0c50edc62a76d3143b618a5dacc50ed662876a3153b480a5da5870ece314767008bb3b0e1d79258ebc64075d49a3ad98d1d6d258eb06367581983ab98d1d59262eaa92c75531b3aa98a9d54680ea86407531943a998a1d44650ea231c75018f3a78075d3cc40e9c33674e4963a69881d34c62e9862574c3103a60cd9d30654e9832874c18f3a6189dd2cc42e9662074b1953a58c79d2c056e9663474a19a3a50cf1d1d870e8a92c7453143a20d01d10680e7c63c73919a39c18f1cd8668e6a94073432039a2501cccc80e6663472218e38c98f1c09870e0292c70131938098c1c05280e000286fb00e37c00a1bd5870de292c6f118eb788c71bb4c78db463c6d43143668cf1b2cc50d926286c819e36118a1b04668d803406bf19835b8cc1ac4038d566346a600e35300a1a95278d48c386a24963510c75a88c78d420286a001434f80a1a78c78d3802869901534c30e1a5d258d2e63269731834bb0e1a5926cd2c62069618e34780d1a30050d1202867b31e33ca5019e1870cec62967631033b00a19d4c78ce663c67219a33598d199d264ccc92c66631b33318a9998050cc833c66219e330b0e1981258cc06366601993300cc5980c50cbe33465e31432e8d01974038cb492c65631a32a8071951878ca4330652198328a501918c68c8493c64031e31f00718e5870c6a92c63518eb1a98f18d0c78c5c01c62619430f3101871278c36c386174a030b30e1855260c269346110143038c71814c50bfe9405fc3122fe24d57ec068bf40285f661e2f6a4c179d268bc83285d701a2e980d1720680b7801c5b74a02d618f1688020b4263c59d4a02cdb0e166526cb3232959918a2ccb0f1660c78b2e3345966202ca98f1650680b2033458f49a2c424f161c038b0a93458431e2c20d0160d878afe94057f19a2bf24c95ed258af663657b31a2bc99015e0c80aec0285753142b90cf15c9870ae092c57031b2b80cc95c0662ae093c56f31a2b78ca15b4020ada33456c3202b58ca15ac050ad49355693132b480a95a4050ad2c385674992b3a4c559d258ace3255674962b30cc5598650ac8c3856219b2b12501584c80ac23185614962b018d9580c68ac033656018eab00c51580c78ab801c55b31e2ac0cd1554680aa294054e19a2a698d1525870a8692c54331b2a18cc550cc50a843345410082a098a1500c54a7cc3853d49629e8cc54f4668a7601053b4a029d19014e9258a7263653931529c8cd94e4c68a68c3c5311982988c75485258a3e02851931528c0ca5460054a30c3851619428998d143c068a1ec3850c194285b0f1428068a12c3850818a2840ca5418678a0ac3850461c28124c9409258a04334501194280b0f13fc6689fe9324fe49627f18813f98709fa92c4fd314a7e98813f404a9fa0084fd496a7e24b13f0c569f86204fc015a7e009d3f003e9f80094fc00427e00753e92589f092c4f631027ab0e138d2609c49344da49e26ca4f1358c509a26344cb4a025f18d12e00389666344b2020256a5012a80689506344a4499251a4b128cc6c94662a4a331a2508cd128587093c63649e198a4f18a127466893662849a1a024d2501264c8093263649819b24c0cd126003892e63c49231e2460cf12018708fc92c47e31b23f0cc51f8c688fa62847d31423e30e11ed2588f663647b31523d8cc51ec6508f433447919423c98a11e06808f032847831e2380ca519c6508cac3846349e23130e11852648c292c46149622f988117d8708b492c45a31b22d18a1164c508ae33445631e22a250114587089e31444f194a26b0e113125889863644c198a2630e112d25889663644b3152258cc512d87089233444819422430f111d28088e64044719a223a4c911925888c6364463152230cd911865488c93444461c221188110926888063c44019421e18c10e803885e33440b0141fe80d0fe92787ee6343f70141fb0ca0fc8c4c7e26203f11951f88c78fc52587d66203eb1951f58094fac6387d40283e918e1f400d0fa063c7cc92c3e53101f28094f958787c80283e331a1f10cd0f88c407c232a3e118f1f080a8f840507c26343cb31b1e518d4f28c6879431d3ca00e9e53d10f2127c79093c3c87a21e19920ed5e88766c383b34961d9a530ec12807609343a849a1d38ca0e9465074232a3a00149d024d0e7de8873c93639e19b1cf00d4e79e8873ac3839d4961cea500e71e8872ac383954961ca8ca8e30c5071433638749a1c324d8e1466c70a62a3841949c224d0e0d26c7049343811941c0a4d4e0126870032a3801941c024d0dfc6686fe93637e19b1bf00d4df86686f86483767a21ba30e0dd18986e203536d61e9b5b0f4da46506d09343661941b324d4d946546ca03536361e1b0b0f4d80c6a6c00353604989af18a4d780526bc93135c3149ae00a4d718706b492c35a7a21ac30e0d612586b0f4435761c1abb120d3d27869c93434d7a21a630e0d3126469892c34c31a1a5b104d28c6c694f4434901a9a4bd10d2187c690f4434761c1a3a4f8d1d26468e92c3474a01a324d0d100686889403436241a09900d01e8867ec3833f32119fa4c8cf406a67af4433b61c19da4f8ced26c676f4833a61c19ca4d8ce525867293433731a19ba500cd989066864c332318195a4c0ca0c686506343274a41932520c9403a64633432049a18f8d00c7466863603431b49b18d0cd8c6806c634f443181949890c50c4929862234c3114a61878d00c34082618c4830b19a185a500c2987c612c383094a1184bd30c21298610334305324181bd10c0987060494230231f18118f4c092686023403004a617fa4d0bfcc985fe6342fe61c17e9908bf46285fa3342fc49b17d98d8bec66c5f6f442fa61c17d3130be52985f2c382f84a117c24d8be0c845f06402f862017ba500bbcc4a5d60292eb01a974bd10ba18705d092c2e831e9743130b9cc685ce01c2e77a217318d4b98c405cc01e2e600e9732500b94c905ca6252e301497180a4b85e885c0c382e049617018f4b81e885bec382df49616f98f4b7d8985ba6342dd00e16ebd10b718845b86352dc31016e0078b7003a5b89402db19a16d1920b612685ae6482d749a16a98d0b546685aa0342d562096a24d8b50c6c5a83362d419a16a00d8b51e885a4c402ce7a2165b0e0b2d2845969362cb01b1659900b29e88592c422c949a964a4b0b240545923402c719a1638d00b1866858c0102c67a21623108b112845886422c419a9620ca4b106285880122c43201610d00b098805829402c11a0160bd10b018845809422c03209600d08b006805800412c062415fb0f8af587057a9422bd7a615e18f0af1280576c3e2ba61c15d2508ae926c574f4c2b94a615c98f0ae529857064c2b862615ba530add87a56c9422b64a015b1908ad806456c94c2b531a15a98a0ad403856af482b47a615924d0ac8c685643342b261c158a4d8ac4c6c5623362b119a15880d4ac527c55e0292af49a95724c8ab925855c6422ae621156b0e0ab525855a6362ad49a95624c8ab12585586422ac31b15618d0ab0c545589372ab499955a4c8aad25a55692c2ab31b15598a8aac06e556c422aa61c15524b0aa8c845546362aa3151553120aa52805526402a931415418a8a9c05254e3252a5014952bd10a9187054892c2a419e9523d10a8d87054692c2a33211518cf4a8d872544c382a249695124b0a88c6c5443332a219895100dca89e88542c382a14961509908a84c6c54262a2a13141508cf4a85898540c402a019a15024d0a7d88053c94029e19a14f0ca0a7802053cf4429d62114e8cd4a7466853a32929d18a14e8048a7402253ac4c29c4a614e24d0a70c9853833029c61c14da508a6d25853664229b31b14d98a8a6cc5053634229b1a014d8ca8a6d28053493429a31514c98a0a6465253202929931514c0caca6005653002929861c94bb0e0a5d25a52e92c29719994b8cc4a5c06e52ef4429661c14b24d8a5807c52cf4429562114a8cd4a5466852a31429500894ab0f4a518705289422944a014a24d8a50c8452864029419b14a0cc8a50082528933293496949a4b0a4cc6c52662a29319b1498cd0a4c06e526f4429261c1492508a4926c52493429218a1492500a4529052094828f32014698d0a35e90518c4c28c4a61463130a25298512c4028831e1443d10a1d88450e63e2873101438c50a1c03a4fe02927d61c13e24b09f0c404f863427b18e93c80749e463a4ee01d27761c13b24b09d8c404ecc3827549613a98809d5e904e663427331413730e09b52584da63626d19413624d49ac6544d6c3826a49613518d09a4c4c4ce02926761c13324b09998704c892c26431513224b098cc544c601d26049612f988097c6544be31e25f32412c30e09592584ac9402557a212a30e09512844a894025418f12a192093d87049a92c24d314925bd10924c5249202a2497a212430e0921258490f4424761c123a4b091cc7c48e63c24749a121a4d090866847c64823c49a11dbd108d987046c93423449a119bd108c987046492c2324a011819008bd29045c63422d31a115992089de8844ac382254a111298f489528044893422449a111bd1088987044494222249b11118f4888c8044263422132010f98d087d26843c64c21e31a10f250087526843a64021d31a10ea4d0870c68438f4421b61c10da50886d26c43663621b19890d8c5086d88043494021a32410d0cf085d87042a92c21531b10a98d0850c5042862821361c10924b0848c6c42462a21249a10818d084065041e02820819510380a881c05040e02820631490280a8815e88408c3820449610218f8810c7840833e20461c101a4b080de88402c382014a1100a4d880463c402c3920061c10024d880063c4000341ff3240fe99207f1e883f6c381fb4a10fd98f87ed2683f40341f861e8fb80d87dde883eaf441f461c0fa24b07d12803e6f441f14960f8a5207bcc683daf481ec4a60f631007ac6803d60341ea01b0f4bd107a18703d09421e831f0f418f47a0c783d0f441e761c0f3a50879d26c3ce63d1e73200f298d0795e903c8c4c1e44a60f230f878d8703c69421e349b0f1990878cc803c66361e37a20f130e07892843c49361e249a0f118d87886623c43141e20140f080a87818703be92c1df31b0ef8cc877c6603bec3d1de61c0ef24b0778c6c3bc62a1de31a0eeb0e077126c3b86201dc4960ed8ca876d2983b26291d54990e9a4d873d26239e3291cf4990e68cd4735e88396c381cb4960e598f872c67c3966481c71950e200a8710c52384f441c161c0e0a4b0704c7c38263c1c119f0e0bd1070187038092c1c07a20df30e06f928437c9361be18f0df30f06f587c378c3d1bc61e0de18d46f1e88374c381ba31f0dd18d06e4668372c381b831b0dc18d46e066c370f4c1b76240db81006dde8836cc421b66208db31006d806c36c0341b67a20dab0e06d526236a92c1b57a40da25206cd27a3646291b27a20d8a4b06c40683609341ad7a20d5b0e06ad28435633e1ab6240d525006a8c683500341a86208d3a4c869cc6c34e3351a701b0d380d069de8834ac3e1a561e8d2b0e0695870348c481a14a00d00ca068189833e62619b1948cdb0e066925833463619a61c0cc24b0660c6c33062a1981990cc30e065d26c32e9311974960cb98d865d25832c62a1967a20c8b0e064528432293419049a0c70cd063526c31863518c19b0c63d1062d870316c3818949b0c4b0f461cc6a30ef4418561c0c2bd10611e88306c3818349b0c1a4b060d280304f4418161f0c0b0e0604c98300c3817f49b0bfa4b05fcc6c2fef4417e61c0bf25085f8c842fc34117e1948bf0c505f92802fa64017d1a00bea5205f12902f6f441783200bb98d05dc0382eef481766260bb25305d92802eaf441743100ba31005cc6802e6f441726210b918805c92642e06351707a20b7b0e05bd2842de63d16f3240b73d105b58702da94216d49b0b698f85b4c7a2da63c16d7a20b631085b187a2d8c3816c4a10b618c45b18702d693616b31e8b5bd105a527c2d29351694960b48d005a06682d00101687a20b331085992822cc93e1661a10b33d205958982ca94c1653200b2989059587c2c8c381644a10b2250059126c2c864216431b0b218a4590c402c8f4416361c0b1a4d858cc6c2c663516331a0b198a458cc402c633116318c8b18c5058d8722c4c3816231b8b118a4588c402c43371621998b10c7c5886322c431516218a0b118d4581e882bec3815f4a10af98f457de882bcc3815e4a10af24d8578c7a2bcf4415c3200ad98d056c0382b6f4815a6260ad2530568c802b4c3e15961c0aca50856526c2b264215931b0acbd105618702b094215849b0ac24d0560c6c2b033115818a0ac30e455d8702ae93615719b8ab8ccc55c62a2ae3141571948aab0e05512582a863615461e8a9b0e054d2582a66361533150a998d05498702a292c1503150a80ca8540c5229e02914f3158a700ac53805229cf4414d61c0a6a4d453525a29892c14c3158a61880531e88296c3814b49a8a5a4b052c66a296c3914a61c0a524dc52925829433714a7a20a4b0f85258702929421490210a4bd10520c842906411483200a418f8520c402900421480200a430e451d87028e9371474960a38cdc51c66a28e3331471958a38c5451c62828e03614701a0a3a4b451925828c62b1463100a300ac51805228c00814631a0a1a5004fd28027494013532009a18d04b5e8825094212849a093b0f049987a24a63512549a09198d048d280244f4412149b090a4d0485e88240c3812049e89024b048189023e94011f7a208f30f847987023c94211e7a208e30e047128423893211c49608e00a847187023692c11b31b08da53045de88224c381124a10890108449268222c4010f49a087310043468021a64010c1a0086313041d29820e9401067a2082a508414c4020a6351037a208130e040928420463d1020210813d1040587020294210149b08098f4404084202f440ff32007f18d03f80381fcf480fd62607ea5303f4c801fa04c0fd61f07e30e03f12841f89360fc32107e19003f0c6c1f80420fc61c07da4d83ed2681f66360fb19a87d8cc43ec6281f63150fa18a07d19203dde881eac380f54a107a81083d52801e89340f449a079bd103c98701e49420f249b07931003c12801e09340ef31a077a5003b92681da6340ed62007625003b1e881d6c380eb4a1075a4d83ad2681d66420eb31b07598d03ac67a1d63310eb18a07598d43a5e881d0c380e84a107401083a1e881cec380e74a1073a4d839d2801ccf440e5021072b0e039126c1c86360e461c871b0e038d26e1c69330e3496871a4b038c66e1c63350e31958718c5038de881c4c380e24a107124d83892681c46360e219a8710c50389e881c2c420e14a10709908384c821c26200e11a10708d003858721c0c380e049b07018d838066e1c03350e01998700c543806281c0f440dd61c06ea508374c501bac400dc31406e0d0037063a1ae31d0d561c06a24b0350c401a892c0d3310069b0e033525819a6360cd31406600a0328c541923290c9015064b0e0321258190f480c74988628ca431587018692c0c361c06130e030525818262a0c131006098d030187017e9320bf49605f98d82fc68017cc380bd31b05e98802f4c681780340bc31e05dbd202e9e90172c3d0b861e05c30e02e065016ec3c0b632005b24d02d406816ac380b449b05a0c502d0652164c380b149605898d82c4662162c380b049605818d82c0c541603310b07a4057b0f42b987815cc380ae19a0568ca02b58781589400ac3200560cd02b126415692c0ab31b05598a82ac66c1563340ab195055b0e02a92581546360aa31505518a02a86541540250aa00405524b42a525815262a0a9015854809c2a40121520080a900e853a4b0298c4014c32a0a6496052988029465414a31e0a519405224b028c65414692c0a23150510ca82886281446200a100f05098a426405213262909701484bbd14259e8812cc3809649604b190c25868612c0430967a284ab0e025525812b2500947a204a30e02512841289360947a2049b0e024d2841269360939280493d1024987012494e0924a1049250024926c1246410921a504924d024526c12063509019b04800d4240c6a11c03508e928046bd1023587011b25008c7a204630e023129c118f4508b7a2045b0e422d87011694208b021845c940229e88114c3808a4a7045250822926c11493408a626044b100225280110f440874a7043b13021988010c93608549a04298d421466c10a33408501a842a4d8210c6e10863508419b04200dc21006a108f450837a2041b0e420d8701060430839280413d1020988410404a082928040bd1020589c102c420816200409904205884100c3d08031a84000d42018860fec3d07f31b83f98d41fc06e0fe03507f92803f3d101f9e8a0faf4407d61c83eb0e01f40860faf4507c7a203e3d141ede880f6c3907b61c03da50c1ed2840f693707b49b03da4b01ecc860f604307b92803d3d101e98940f4c4207a62083d30e01e929c0f494207a4a003d3d141e5e880f2c3e07961c03ca5081e40860f32500787a503c3d101e189c0f094e07832703c19301e1e8a0eef440774a183ba5081dd26e0ee92c07792803b3d281d9e880ecc4e0764a703b19341d8c6a0ec62907649e03a8d001d52820e894007449f03a0d081d06800e8041074928039bd101cd89c0e6c420734a4839a5201ccc9c0e72500717a2038a5081c40940e32500700250383d141bde880de04306f01f037b1601b8c800dc01c06e31a03680741b40380db25406c62c03625301b1e9a0d6f4a06b7a4035bd101ad29c0d694c06b4a103581341ae4a00d4f4406a62703531081a98800d494206a31e83518801a86840d434006a7a2834bd101a58840d2621069310034810c1a52b00d035806831a83398c419c06a0ce63706631a83318cc19806e0cc0350667a2832bd101958720cac380654a103298fc194c7a0ca0430657a28323d101918720c8c380644a103224d8190c860c863f06431e832010c1924a00c6f44063621031a50818c0940c6f450627a2031010c18807c0c52500617a7030b13818529c0c294d0613208309900184c6a0c26340613100308c7818403c0c201d06100e030bd34181e940c0f490607a40303d1018189c0c0c4c06062103025381812980c09420603210301904180c800c063e060026830310c17d87e0bec3e05f61c82fb0e017d2840be93605f32102f990017cc6c0be04305f7a282f3d101798720bcc3805e4a102f24d81792680bc63605e19f82f0cdc1786660bc33105e18a82f0c501780860bcc3905d61c02ea4d817466e0ba33305d18a82e8c5017406e0bb25005c7a702e313817129a0b894a05c49602e1938170c9a0b862005c1a702e0d301706520b602905b19582d0ca41680560b402905a61c82cb0e016525a0b292c05931b02c80dc1658720b0c3805849682c24b0160c6c0b062a05819b82c00dc161e880aec3805749b02b990815cc6c0ae63405761c82b30e0158c6c0ac03705661c82ab0e015526c0aa63705531b02a988015403e0aa92d05449602a0ca815066a0a403605219a828494013de8809ec3804f4a7027a50813d28009e34a04f1a4027c940139e8809cc3804e4a7027250813926c09c93404e7a2826bd1013587209ac3804d4a1026a4d8134c8609ac4c04c6200262530131280098c4004b4a0025c940129e88094c4e04a621025250812a4a0092f44049621024b104125880092c380494a7024a50812528009264104931482480d81258980909540484a602425201206980912500477a2023b13811d88408ec400474a7023a50811d28008e64904732082398f411cc4008e34e0471a10238d0011c03c08ef4404661c023250811926c08c93404632102318d8118c6808c33504618e8230c5011866a08a03604501a0228cdc11066a0880360447a2821bd1010d872086c380434a1021a4d810cc8608633e04319e021c940109e88084c4e04262102131001092840846410427a2820bd10105886082c380414a1020990c104c6e082629041928020313810129c08094a0404960200d38101e8a07ef4403f62101fa5080fcc8607e63f03f31081f98800fc68407ec3903e61c01f24d80f8c6c07c33703e18e81f0c500f926a07a93203d31a81e8cd40f526e07893203c31b81e18d40f066e07833503c7a281dbd100ed872076c3803b4a181da5080ec68607725003a7a201d31380e9884074f450397a201cb0e40e587007294203949b01c990c0e467c072f450387a201c310c0e1884070c3f03861e81c30e40e187007094203831b81c30e40dd87006e93603792801b3d100d988406c9420364a081b25000d926a06c92c0367a281abd100d528606a93503549601a8d0c0d64a0068f4e03462501a30e00d129c06864e03461c819b0e00cd26c06663703331b01998a40ccc400672500327a201931380c9884064c400324a101919040c8c40064f450317a2018b1080c4c860626200317a28183d100c1886060c4203061c01825080c0c8606064103031b81818800c006c06125002f7a7017b1380bd29c05e94d02f4a6017a5280bd25805e64e02f3260178d380bc69805ef4502e7a201731080b928605c94202e49a81724b00b8c8605c64102e31f81718ac0b8c4a05c62102e3100170d080b868005cf4502d7a2016b1080b528405a64302d32081698fc0b4c4205a62002d1a10168d000b5872058c3802c49b01618d80b066e05833502c18a01630e40ad87005663702b31001580dc0ac06a05602b02b00981580440ac010056941029320014c9400a1e88050c4e0281a701401380a24a004ef44027627013b10809c09c04ec4c026928012b13809469c04a04e0259280123d3809189c048c3802431b0120cd809006c048f44023621011a50808de88044c420226200112508089e8a040f4402062181030fc081872040c380204a1010190c080c8204063702031481018800824a003ec4e01f4a680fa4b007e4a003cf4401e62700f310807988003c94201e32080f18a4078c4003c31e01e92800ebd3807589c03a94e01d4a680ea4b0074c9c03a64c01d7a280e3d1007188403894201c32180e1904070c7e03862101c31000e0d0807068003925001b7a200db13806d884036c4001b4a700da50806d28003664101b31480d988006c63c03604201b00f00d807006de8a034f4401a62100d2508068c8603464101a31000d0cd006808403401e01a00e00d494006589c03234001902700c80a406005602e02901761c80b30e005925a02c92c01631b00b18a805866e02cf4401561c00aa50805526c02a93401531b00a8cd4055872028c3801449b00a0cdc051872026c3801349b809a4d804d25802663601319b8098cd404c65602631d0137a20092508048c8402464101232000918f8048c4002404201202000930e404587002293601131b0088cdc04466a02233301118a8088c5004406c02203401149680824b0040c5402032a01001580800a404002202000801019a80780d403c66e01c33500e01b80700d4039e8a01af4400d61c806b0e003528401a93600d3218068d0c03408601b25100c9280063d14031e88018c4e00c621006310003128401864f00c321806190403009e018f4500b7a2005b10802cc8601604300b7a28053d10029886014c4200a61c0052508028c8601464100a31b80518a402806e015251009928004b13802529e01294e0094a6804a53002529601294a009496804a4b002469c01234c009015804bd14021e88010c420084a1004190c020c8201063f008310804188002068401034000800f80430e401d87000e93600731b0038cdc01c66a00e31d00718a003c94401a4a000cf450067a2003253801928400c9400061a78030d0c01868200c33500618f8030c7401862800cf450057a2002a50801468600a33500518f8028c7401462800af450047a2002310801128600894200449a80224b0010c86008641004315802188001068600834100419a8020c7c01063c00831d00418a00200d00124a20072500037a7001b13800d29e00694d00349a801a4b000cc9c00664c00332000198a800c69c00632a003194001813800c06800602a00361c80130e0008c6c00403700201a80100a40080260040110020040013d14005e880029420011a18008d0400466a00231f00118e8008c50004086002041001014800804c00401000203f000 i
def s13Tags := dagTraceTags s13Mask 40 (dagTagBases s13StockWords 0x4881220488044c113044a026809a027201c807200f003c00f000f003c00f 0xe1c70e387050a28514282851428a141420a1450a0a185082850608304183 40) 10 s13Data
def s13States := dagTrace s13Mask s13StockWords 10 s13Data
def s13Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
def s13Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70929093398d3aca320440 5 i.val)
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1100a1, 0), (0xa, 1), (0x140, 5), (0x8200, 3), (0x400, 4), (0x20000, 2)], [(0x14, 1), (0x2800, 5), (0x41000, 3), (0x4000, 4), (0x80000, 2)])], s13Move0Map, s13Move0Inverse)]
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 21 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 3109 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 10 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 3109 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 16 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock16 : treeBlock 16 16 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock32 : treeBlock 32 16 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock48 : treeBlock 48 16 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 3109 s13States s13Moves s13Links 0) s13StockWords 10 = true := (@treeBlock_merge 0 32 32 s13RootAt (@treeBlock_merge 0 16 16 s13RootAt s13RootBlock0 s13RootBlock16) (@treeBlock_merge 32 16 16 s13RootAt s13RootBlock32 s13RootBlock48))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block16 : treeBlock 16 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block32 : treeBlock 32 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block48 : treeBlock 48 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block64 : treeBlock 64 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block80 : treeBlock 80 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block96 : treeBlock 96 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block112 : treeBlock 112 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block128 : treeBlock 128 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block144 : treeBlock 144 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block160 : treeBlock 160 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block176 : treeBlock 176 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block192 : treeBlock 192 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block208 : treeBlock 208 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block224 : treeBlock 224 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block240 : treeBlock 240 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block256 : treeBlock 256 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block272 : treeBlock 272 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block288 : treeBlock 288 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block304 : treeBlock 304 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block320 : treeBlock 320 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block336 : treeBlock 336 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block352 : treeBlock 352 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block368 : treeBlock 368 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block384 : treeBlock 384 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block400 : treeBlock 400 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block416 : treeBlock 416 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block432 : treeBlock 432 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block448 : treeBlock 448 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block464 : treeBlock 464 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block480 : treeBlock 480 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block496 : treeBlock 496 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block512 : treeBlock 512 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block528 : treeBlock 528 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block544 : treeBlock 544 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block560 : treeBlock 560 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block576 : treeBlock 576 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block592 : treeBlock 592 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block608 : treeBlock 608 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block624 : treeBlock 624 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block640 : treeBlock 640 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block656 : treeBlock 656 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block672 : treeBlock 672 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block688 : treeBlock 688 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block704 : treeBlock 704 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block720 : treeBlock 720 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block736 : treeBlock 736 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block752 : treeBlock 752 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block768 : treeBlock 768 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block784 : treeBlock 784 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block800 : treeBlock 800 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block816 : treeBlock 816 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block832 : treeBlock 832 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block848 : treeBlock 848 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block864 : treeBlock 864 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block880 : treeBlock 880 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block896 : treeBlock 896 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block912 : treeBlock 912 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block928 : treeBlock 928 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block944 : treeBlock 944 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block960 : treeBlock 960 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block976 : treeBlock 976 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block992 : treeBlock 992 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1008 : treeBlock 1008 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1024 : treeBlock 1024 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1040 : treeBlock 1040 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1056 : treeBlock 1056 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1072 : treeBlock 1072 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1088 : treeBlock 1088 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1104 : treeBlock 1104 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1120 : treeBlock 1120 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1136 : treeBlock 1136 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1152 : treeBlock 1152 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1168 : treeBlock 1168 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1184 : treeBlock 1184 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1200 : treeBlock 1200 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1216 : treeBlock 1216 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1232 : treeBlock 1232 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1248 : treeBlock 1248 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1264 : treeBlock 1264 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1280 : treeBlock 1280 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1296 : treeBlock 1296 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1312 : treeBlock 1312 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1328 : treeBlock 1328 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1344 : treeBlock 1344 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1360 : treeBlock 1360 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1376 : treeBlock 1376 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1392 : treeBlock 1392 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1408 : treeBlock 1408 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1424 : treeBlock 1424 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1440 : treeBlock 1440 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1456 : treeBlock 1456 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1472 : treeBlock 1472 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1488 : treeBlock 1488 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1504 : treeBlock 1504 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1520 : treeBlock 1520 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1536 : treeBlock 1536 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1552 : treeBlock 1552 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1568 : treeBlock 1568 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1584 : treeBlock 1584 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1600 : treeBlock 1600 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1616 : treeBlock 1616 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1632 : treeBlock 1632 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1648 : treeBlock 1648 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1664 : treeBlock 1664 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1680 : treeBlock 1680 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1696 : treeBlock 1696 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1712 : treeBlock 1712 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1728 : treeBlock 1728 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1744 : treeBlock 1744 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1760 : treeBlock 1760 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1776 : treeBlock 1776 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1792 : treeBlock 1792 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1808 : treeBlock 1808 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1824 : treeBlock 1824 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1840 : treeBlock 1840 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1856 : treeBlock 1856 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1872 : treeBlock 1872 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1888 : treeBlock 1888 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1904 : treeBlock 1904 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1920 : treeBlock 1920 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1936 : treeBlock 1936 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1952 : treeBlock 1952 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1968 : treeBlock 1968 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block1984 : treeBlock 1984 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2000 : treeBlock 2000 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2016 : treeBlock 2016 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2032 : treeBlock 2032 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2048 : treeBlock 2048 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2064 : treeBlock 2064 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2080 : treeBlock 2080 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2096 : treeBlock 2096 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2112 : treeBlock 2112 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2128 : treeBlock 2128 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2144 : treeBlock 2144 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2160 : treeBlock 2160 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2176 : treeBlock 2176 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2192 : treeBlock 2192 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2208 : treeBlock 2208 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2224 : treeBlock 2224 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2240 : treeBlock 2240 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2256 : treeBlock 2256 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2272 : treeBlock 2272 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2288 : treeBlock 2288 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2304 : treeBlock 2304 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2320 : treeBlock 2320 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2336 : treeBlock 2336 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2352 : treeBlock 2352 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2368 : treeBlock 2368 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2384 : treeBlock 2384 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2400 : treeBlock 2400 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2416 : treeBlock 2416 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2432 : treeBlock 2432 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2448 : treeBlock 2448 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2464 : treeBlock 2464 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2480 : treeBlock 2480 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2496 : treeBlock 2496 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2512 : treeBlock 2512 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2528 : treeBlock 2528 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2544 : treeBlock 2544 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2560 : treeBlock 2560 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2576 : treeBlock 2576 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2592 : treeBlock 2592 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2608 : treeBlock 2608 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2624 : treeBlock 2624 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2640 : treeBlock 2640 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2656 : treeBlock 2656 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2672 : treeBlock 2672 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2688 : treeBlock 2688 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2704 : treeBlock 2704 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2720 : treeBlock 2720 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2736 : treeBlock 2736 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2752 : treeBlock 2752 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2768 : treeBlock 2768 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2784 : treeBlock 2784 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2800 : treeBlock 2800 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2816 : treeBlock 2816 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2832 : treeBlock 2832 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2848 : treeBlock 2848 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2864 : treeBlock 2864 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2880 : treeBlock 2880 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2896 : treeBlock 2896 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2912 : treeBlock 2912 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2928 : treeBlock 2928 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2944 : treeBlock 2944 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2960 : treeBlock 2960 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2976 : treeBlock 2976 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block2992 : treeBlock 2992 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3008 : treeBlock 3008 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3024 : treeBlock 3024 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3040 : treeBlock 3040 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3056 : treeBlock 3056 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3072 : treeBlock 3072 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3088 : treeBlock 3088 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block3104 : treeBlock 3104 5 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 3109 s13Check = true := (@treeBlock_merge 0 1552 1557 s13Check (@treeBlock_merge 0 768 784 s13Check (@treeBlock_merge 0 384 384 s13Check (@treeBlock_merge 0 192 192 s13Check (@treeBlock_merge 0 96 96 s13Check (@treeBlock_merge 0 48 48 s13Check (@treeBlock_merge 0 16 32 s13Check s13Block0 (@treeBlock_merge 16 16 16 s13Check s13Block16 s13Block32)) (@treeBlock_merge 48 16 32 s13Check s13Block48 (@treeBlock_merge 64 16 16 s13Check s13Block64 s13Block80))) (@treeBlock_merge 96 48 48 s13Check (@treeBlock_merge 96 16 32 s13Check s13Block96 (@treeBlock_merge 112 16 16 s13Check s13Block112 s13Block128)) (@treeBlock_merge 144 16 32 s13Check s13Block144 (@treeBlock_merge 160 16 16 s13Check s13Block160 s13Block176)))) (@treeBlock_merge 192 96 96 s13Check (@treeBlock_merge 192 48 48 s13Check (@treeBlock_merge 192 16 32 s13Check s13Block192 (@treeBlock_merge 208 16 16 s13Check s13Block208 s13Block224)) (@treeBlock_merge 240 16 32 s13Check s13Block240 (@treeBlock_merge 256 16 16 s13Check s13Block256 s13Block272))) (@treeBlock_merge 288 48 48 s13Check (@treeBlock_merge 288 16 32 s13Check s13Block288 (@treeBlock_merge 304 16 16 s13Check s13Block304 s13Block320)) (@treeBlock_merge 336 16 32 s13Check s13Block336 (@treeBlock_merge 352 16 16 s13Check s13Block352 s13Block368))))) (@treeBlock_merge 384 192 192 s13Check (@treeBlock_merge 384 96 96 s13Check (@treeBlock_merge 384 48 48 s13Check (@treeBlock_merge 384 16 32 s13Check s13Block384 (@treeBlock_merge 400 16 16 s13Check s13Block400 s13Block416)) (@treeBlock_merge 432 16 32 s13Check s13Block432 (@treeBlock_merge 448 16 16 s13Check s13Block448 s13Block464))) (@treeBlock_merge 480 48 48 s13Check (@treeBlock_merge 480 16 32 s13Check s13Block480 (@treeBlock_merge 496 16 16 s13Check s13Block496 s13Block512)) (@treeBlock_merge 528 16 32 s13Check s13Block528 (@treeBlock_merge 544 16 16 s13Check s13Block544 s13Block560)))) (@treeBlock_merge 576 96 96 s13Check (@treeBlock_merge 576 48 48 s13Check (@treeBlock_merge 576 16 32 s13Check s13Block576 (@treeBlock_merge 592 16 16 s13Check s13Block592 s13Block608)) (@treeBlock_merge 624 16 32 s13Check s13Block624 (@treeBlock_merge 640 16 16 s13Check s13Block640 s13Block656))) (@treeBlock_merge 672 48 48 s13Check (@treeBlock_merge 672 16 32 s13Check s13Block672 (@treeBlock_merge 688 16 16 s13Check s13Block688 s13Block704)) (@treeBlock_merge 720 16 32 s13Check s13Block720 (@treeBlock_merge 736 16 16 s13Check s13Block736 s13Block752)))))) (@treeBlock_merge 768 384 400 s13Check (@treeBlock_merge 768 192 192 s13Check (@treeBlock_merge 768 96 96 s13Check (@treeBlock_merge 768 48 48 s13Check (@treeBlock_merge 768 16 32 s13Check s13Block768 (@treeBlock_merge 784 16 16 s13Check s13Block784 s13Block800)) (@treeBlock_merge 816 16 32 s13Check s13Block816 (@treeBlock_merge 832 16 16 s13Check s13Block832 s13Block848))) (@treeBlock_merge 864 48 48 s13Check (@treeBlock_merge 864 16 32 s13Check s13Block864 (@treeBlock_merge 880 16 16 s13Check s13Block880 s13Block896)) (@treeBlock_merge 912 16 32 s13Check s13Block912 (@treeBlock_merge 928 16 16 s13Check s13Block928 s13Block944)))) (@treeBlock_merge 960 96 96 s13Check (@treeBlock_merge 960 48 48 s13Check (@treeBlock_merge 960 16 32 s13Check s13Block960 (@treeBlock_merge 976 16 16 s13Check s13Block976 s13Block992)) (@treeBlock_merge 1008 16 32 s13Check s13Block1008 (@treeBlock_merge 1024 16 16 s13Check s13Block1024 s13Block1040))) (@treeBlock_merge 1056 48 48 s13Check (@treeBlock_merge 1056 16 32 s13Check s13Block1056 (@treeBlock_merge 1072 16 16 s13Check s13Block1072 s13Block1088)) (@treeBlock_merge 1104 16 32 s13Check s13Block1104 (@treeBlock_merge 1120 16 16 s13Check s13Block1120 s13Block1136))))) (@treeBlock_merge 1152 192 208 s13Check (@treeBlock_merge 1152 96 96 s13Check (@treeBlock_merge 1152 48 48 s13Check (@treeBlock_merge 1152 16 32 s13Check s13Block1152 (@treeBlock_merge 1168 16 16 s13Check s13Block1168 s13Block1184)) (@treeBlock_merge 1200 16 32 s13Check s13Block1200 (@treeBlock_merge 1216 16 16 s13Check s13Block1216 s13Block1232))) (@treeBlock_merge 1248 48 48 s13Check (@treeBlock_merge 1248 16 32 s13Check s13Block1248 (@treeBlock_merge 1264 16 16 s13Check s13Block1264 s13Block1280)) (@treeBlock_merge 1296 16 32 s13Check s13Block1296 (@treeBlock_merge 1312 16 16 s13Check s13Block1312 s13Block1328)))) (@treeBlock_merge 1344 96 112 s13Check (@treeBlock_merge 1344 48 48 s13Check (@treeBlock_merge 1344 16 32 s13Check s13Block1344 (@treeBlock_merge 1360 16 16 s13Check s13Block1360 s13Block1376)) (@treeBlock_merge 1392 16 32 s13Check s13Block1392 (@treeBlock_merge 1408 16 16 s13Check s13Block1408 s13Block1424))) (@treeBlock_merge 1440 48 64 s13Check (@treeBlock_merge 1440 16 32 s13Check s13Block1440 (@treeBlock_merge 1456 16 16 s13Check s13Block1456 s13Block1472)) (@treeBlock_merge 1488 32 32 s13Check (@treeBlock_merge 1488 16 16 s13Check s13Block1488 s13Block1504) (@treeBlock_merge 1520 16 16 s13Check s13Block1520 s13Block1536))))))) (@treeBlock_merge 1552 784 773 s13Check (@treeBlock_merge 1552 384 400 s13Check (@treeBlock_merge 1552 192 192 s13Check (@treeBlock_merge 1552 96 96 s13Check (@treeBlock_merge 1552 48 48 s13Check (@treeBlock_merge 1552 16 32 s13Check s13Block1552 (@treeBlock_merge 1568 16 16 s13Check s13Block1568 s13Block1584)) (@treeBlock_merge 1600 16 32 s13Check s13Block1600 (@treeBlock_merge 1616 16 16 s13Check s13Block1616 s13Block1632))) (@treeBlock_merge 1648 48 48 s13Check (@treeBlock_merge 1648 16 32 s13Check s13Block1648 (@treeBlock_merge 1664 16 16 s13Check s13Block1664 s13Block1680)) (@treeBlock_merge 1696 16 32 s13Check s13Block1696 (@treeBlock_merge 1712 16 16 s13Check s13Block1712 s13Block1728)))) (@treeBlock_merge 1744 96 96 s13Check (@treeBlock_merge 1744 48 48 s13Check (@treeBlock_merge 1744 16 32 s13Check s13Block1744 (@treeBlock_merge 1760 16 16 s13Check s13Block1760 s13Block1776)) (@treeBlock_merge 1792 16 32 s13Check s13Block1792 (@treeBlock_merge 1808 16 16 s13Check s13Block1808 s13Block1824))) (@treeBlock_merge 1840 48 48 s13Check (@treeBlock_merge 1840 16 32 s13Check s13Block1840 (@treeBlock_merge 1856 16 16 s13Check s13Block1856 s13Block1872)) (@treeBlock_merge 1888 16 32 s13Check s13Block1888 (@treeBlock_merge 1904 16 16 s13Check s13Block1904 s13Block1920))))) (@treeBlock_merge 1936 192 208 s13Check (@treeBlock_merge 1936 96 96 s13Check (@treeBlock_merge 1936 48 48 s13Check (@treeBlock_merge 1936 16 32 s13Check s13Block1936 (@treeBlock_merge 1952 16 16 s13Check s13Block1952 s13Block1968)) (@treeBlock_merge 1984 16 32 s13Check s13Block1984 (@treeBlock_merge 2000 16 16 s13Check s13Block2000 s13Block2016))) (@treeBlock_merge 2032 48 48 s13Check (@treeBlock_merge 2032 16 32 s13Check s13Block2032 (@treeBlock_merge 2048 16 16 s13Check s13Block2048 s13Block2064)) (@treeBlock_merge 2080 16 32 s13Check s13Block2080 (@treeBlock_merge 2096 16 16 s13Check s13Block2096 s13Block2112)))) (@treeBlock_merge 2128 96 112 s13Check (@treeBlock_merge 2128 48 48 s13Check (@treeBlock_merge 2128 16 32 s13Check s13Block2128 (@treeBlock_merge 2144 16 16 s13Check s13Block2144 s13Block2160)) (@treeBlock_merge 2176 16 32 s13Check s13Block2176 (@treeBlock_merge 2192 16 16 s13Check s13Block2192 s13Block2208))) (@treeBlock_merge 2224 48 64 s13Check (@treeBlock_merge 2224 16 32 s13Check s13Block2224 (@treeBlock_merge 2240 16 16 s13Check s13Block2240 s13Block2256)) (@treeBlock_merge 2272 32 32 s13Check (@treeBlock_merge 2272 16 16 s13Check s13Block2272 s13Block2288) (@treeBlock_merge 2304 16 16 s13Check s13Block2304 s13Block2320)))))) (@treeBlock_merge 2336 384 389 s13Check (@treeBlock_merge 2336 192 192 s13Check (@treeBlock_merge 2336 96 96 s13Check (@treeBlock_merge 2336 48 48 s13Check (@treeBlock_merge 2336 16 32 s13Check s13Block2336 (@treeBlock_merge 2352 16 16 s13Check s13Block2352 s13Block2368)) (@treeBlock_merge 2384 16 32 s13Check s13Block2384 (@treeBlock_merge 2400 16 16 s13Check s13Block2400 s13Block2416))) (@treeBlock_merge 2432 48 48 s13Check (@treeBlock_merge 2432 16 32 s13Check s13Block2432 (@treeBlock_merge 2448 16 16 s13Check s13Block2448 s13Block2464)) (@treeBlock_merge 2480 16 32 s13Check s13Block2480 (@treeBlock_merge 2496 16 16 s13Check s13Block2496 s13Block2512)))) (@treeBlock_merge 2528 96 96 s13Check (@treeBlock_merge 2528 48 48 s13Check (@treeBlock_merge 2528 16 32 s13Check s13Block2528 (@treeBlock_merge 2544 16 16 s13Check s13Block2544 s13Block2560)) (@treeBlock_merge 2576 16 32 s13Check s13Block2576 (@treeBlock_merge 2592 16 16 s13Check s13Block2592 s13Block2608))) (@treeBlock_merge 2624 48 48 s13Check (@treeBlock_merge 2624 16 32 s13Check s13Block2624 (@treeBlock_merge 2640 16 16 s13Check s13Block2640 s13Block2656)) (@treeBlock_merge 2672 16 32 s13Check s13Block2672 (@treeBlock_merge 2688 16 16 s13Check s13Block2688 s13Block2704))))) (@treeBlock_merge 2720 192 197 s13Check (@treeBlock_merge 2720 96 96 s13Check (@treeBlock_merge 2720 48 48 s13Check (@treeBlock_merge 2720 16 32 s13Check s13Block2720 (@treeBlock_merge 2736 16 16 s13Check s13Block2736 s13Block2752)) (@treeBlock_merge 2768 16 32 s13Check s13Block2768 (@treeBlock_merge 2784 16 16 s13Check s13Block2784 s13Block2800))) (@treeBlock_merge 2816 48 48 s13Check (@treeBlock_merge 2816 16 32 s13Check s13Block2816 (@treeBlock_merge 2832 16 16 s13Check s13Block2832 s13Block2848)) (@treeBlock_merge 2864 16 32 s13Check s13Block2864 (@treeBlock_merge 2880 16 16 s13Check s13Block2880 s13Block2896)))) (@treeBlock_merge 2912 96 101 s13Check (@treeBlock_merge 2912 48 48 s13Check (@treeBlock_merge 2912 16 32 s13Check s13Block2912 (@treeBlock_merge 2928 16 16 s13Check s13Block2928 s13Block2944)) (@treeBlock_merge 2960 16 32 s13Check s13Block2960 (@treeBlock_merge 2976 16 16 s13Check s13Block2976 s13Block2992))) (@treeBlock_merge 3008 48 53 s13Check (@treeBlock_merge 3008 16 32 s13Check s13Block3008 (@treeBlock_merge 3024 16 16 s13Check s13Block3024 s13Block3040)) (@treeBlock_merge 3056 32 21 s13Check (@treeBlock_merge 3056 16 16 s13Check s13Block3056 s13Block3072) (@treeBlock_merge 3088 16 5 s13Check s13Block3088 s13Block3104))))))))
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) s5Stock) s3Stock) s2Stock) s8Stock) s7Stock) s9Stock) s6Stock) s12Stock) s11Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 11 := by
  apply lowerDag _ _ _ _ s13Autos _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_60778

open PEqualNP.Outside.L_meta_60778 in
theorem PEqualNP.Outside.L_meta_60778 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910649 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x5def9
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s13Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 274910649 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel
