import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60773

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
def sGoal : Nat := 0x5cf79
def s0Mask : Nat := 0x8c7
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 2]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0x40b008180e000082c0e06010000e0b010180200, 9)
def s0Witnesses := unpackWitnesses s0StockWords [3073, 262145, 524290]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 4
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x4912449 0x579ebab 9) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s0Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s0Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a92831483081cd61c4b 5 i.val)
def s0Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca3079483039ac12d49404e6 5 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x802, 0), (0x1, 6), (0x4, 5)], [(0x40, 6), (0x80, 5)])], s0Move0Map, s0Move0Inverse), ([([(0x3, 6), (0x40, 5)], [(0x800, 11), (0x4, 1), (0x80, 5)])], s0Move1Map, s0Move1Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 2 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 4 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 2 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 2 s0States s0Moves s0Links 0) s0StockWords 4 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 2 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 2 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 5 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0x100463
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s1Sample : (Nat × Nat) := (0x82828060081428000a02802060a0140200, 8)
def s1Witnesses := unpackWitnesses s1StockWords [2580, 262145]
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x84142 0xd8a202080e003 5 2 10 2 1 3
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x45c6 i
def s1Tags := dagTraceTags s1Mask 8 (dagTagBases s1StockWords 0xaacc33 0x5aa5a5 8) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s1Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x100002, 0), (0x1, 6), (0x20, 5)], [(0x40, 6), (0x400, 5)])], s1Move0Map, s1Move0Inverse)]
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 21 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 3 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 3 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 3 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 3 s1States s1Moves s1Links 0) s1StockWords 3 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 3 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 3 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp [s1Cuts]
def s2Mask : Nat := 0x104825
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 2, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerRelabelMasked s2Rows s1Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x104cc0
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca3079483039ac12d49404e6 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerRelabelMasked s3Rows s1Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x12d800
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 3, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 14, 15, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 17, 20, 12, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s4Sample : (Nat × Nat) := (0x220f06038280b0603c280e0882c280f08838180b, 9)
def s4Witnesses := unpackWitnesses s4StockWords [7188, 267788, 531985]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x60c183059a3260c08100781 0x5b1850184810431c3e20331e2b192314181d100d08080007 7 3 11 4 1 5
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x6310061c08331c5c402c7858c8b14103a203440408070 i
def s4Tags := dagTraceTags s4Mask 9 (dagTagBases s4StockWords 0x24a48db 0x57b56a1 9) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 21 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 12 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 4 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 12 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 8 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 12 s4States s4Moves s4Links 0) s4StockWords 4 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 12 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 12 s4Check = true := s4Block0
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
def s5Mask : Nat := 0x1c6800
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [2, 4, 5]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerRelabelMasked s5Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s6Mask : Nat := 0x104ce7
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 7, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact, s3Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 10, 11, 14, 0, 0, 0, 0, 0, 0, 1, 2, 7, 20, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s6Sample : (Nat × Nat) := (0x838280b0382804060081428000a0380e0b0102802060a0140e0003838040b00828280603814040001038020b0a0280e06010140200, 24)
def s6Witnesses := unpackWitnesses s6StockWords [2580, 262145, 524290]
def s6Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x210842108421084201801f170dc06114444c8909802 0xf01c1c010364b263102c3143863a6cc50600e8b008912582988149950902a2e6282004c38044662988c4098ca5a98fa43140c0525407c28098400884c40ccc7d118a1301f0602608020080780007 10 4 12 4 3 5
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x1ca008892c701d50085620402a4013300830292013200820131008100f00070 i
def s6Tags := dagTraceTags s6Mask 24 (dagTagBases s6StockWords 0xaaaaaac30c3030c30c0c30c3 0x462108319ce6a95a9598c673 24) 6 s6Data
def s6States := dagTrace s6Mask s6StockWords 6 s6Data
def s6Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s6Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s6Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s6Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s6Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca3079483039ac12d49404e6 5 i.val)
def s6Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a92831483081cd61c4b 5 i.val)
def s6Move3Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a92831483081cd61c4b 5 i.val)
def s6Move3Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca3079483039ac12d49404e6 5 i.val)
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1000a1, 0), (0x2, 1), (0x40, 5), (0x400, 4)], [(0x4, 1), (0x800, 5), (0x4000, 4)])], s6Move0Map, s6Move0Inverse), ([([(0x104802, 0), (0x1, 6), (0x24, 5)], [(0x40, 6), (0x480, 5)])], s6Move1Map, s6Move1Inverse), ([([(0x2, 1), (0x4, 5), (0x1, 11), (0x20, 9), (0x100000, 0)], [(0xc0, 6), (0xc00, 5), (0x4000, 4)])], s6Move2Map, s6Move2Inverse), ([([(0x3, 6), (0x60, 5), (0x400, 4), (0x100000, 0)], [(0x800, 11), (0x4, 1), (0x80, 5), (0x4000, 9)])], s6Move3Map, s6Move3Inverse)]
def s6Moves := dagMoves s6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Autos : DagMovesOK s6Mask s6Goal 21 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 16 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 6 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 16 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 16 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 16 s6States s6Moves s6Links 0) s6StockWords 6 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 16 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 16 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s1Stock) s0Stock)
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s7Mask : Nat := 0x12856b
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 3, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 8, 10, 15, 0, 0, 0, 0, 0, 1, 17, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : (Nat × Nat) := (0x280f0882802080a01822050080c28000883c020a0a020220600814280308800020f0a02822080081828050880c0200, 21)
def s7Witnesses := unpackWitnesses s7StockWords [2580, 262145, 794129]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb42d0b42d0b42d0b42d0b42d0b42d0b42c1b02c0b02c0b02b1ac2749862484601789c2611080b802 0x1e31874ca3c31dc8c51c01d48021b32469881931ac4c51400860071700c5cc71602855891401c4cc6923144404500083e4b0e62ab4ca6c31dacc50d02930074b008298849620a0c7e731d98c6e331588c50801f1c074601b1404c400f0c02420080403c000b 10 4 12 5 1 5
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x18c48ca1803aa3244b1020c690038731c2814158908038431a198a0c0446010392c1315080a4403a2008131085880203e101d080d8404c201e100908040403c00160 i
def s7Tags := dagTraceTags s7Mask 21 (dagTagBases s7StockWords 0x4891252a549c38701c387 0xdb6db2492489249249249 21) 5 s7Data
def s7States := dagTrace s7Mask s7StockWords 5 s7Data
def s7Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s7Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x128002, 0), (0x1, 6), (0x28, 5)], [(0x40, 6), (0x500, 5)])], s7Move0Map, s7Move0Inverse)]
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
theorem s7Known : Known s7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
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
def s8Mask : Nat := 0x1c0673
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 4, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 6, s8Goal)
def s8Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply lowerRelabelMasked s8Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x12d82d
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 3, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s2Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 11, 14, 15, 0, 0, 0, 0, 0, 0, 2, 12, 17, 20, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s9Sample : (Nat × Nat) := (0x103c280e0882c18050100c28000a03c220e0602c04050a00c22000883c180e0102c28050880c18000603c040e0a02c22050600c0400, 24)
def s9Witnesses := unpackWitnesses s9StockWords [2580, 262146, 529932, 794129]
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa4148290520a4148290520a4148290520a2344288510a03402714e09c1346684d09832c650c9192111620431843046084108210420841082104200be27c0f45bb370668bd1782874c48ccf29a428c3980e801 0x1d00e390106ec50e0ca1b98c300285e020d8041a808366206a63ac4c51a00eb300864638c8ca188082f01060c48bc0a15c9a2992c5cc4a80c95698e9731426054b24b15b102a3252a628a64b12994a8319286289e4b13313256204263c7cc64d18a1001e486508c0411498213341e038824b0fb14996203c65474040e4981b6343465064c60c313176202c65454c78a18a0e01227258498948b10100291e022380206c968c92c16c56298a84b100832b0e65218c9c298f843190662a08c50080f0000f 11 4 12 6 1 5
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x72f010acca2931899881e31d78075e00878ca1b01069891002841894d31d364b0b6202cc94b92c28c64a92c21898862020ca070101e4c063341a4b0562914ca85010164c0463410ca043181189836200cca8331e0cc50392c098942620080a4201108020292d064b0162b058a8162004cac132904c9c131f04c64131504c50101e0403c0 i
def s9Tags := dagTraceTags s9Mask 24 (dagTagBases s9StockWords 0x5145148a28a26186181c71c7 0x67398c319ce698c673884211 24) 6 s9Data
def s9States := dagTrace s9Mask s9StockWords 6 s9Data
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 21 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 59 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 6 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 59 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 59 s9States s9Moves s9Links 0) s9StockWords 6 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block16 : treeBlock 16 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block32 : treeBlock 32 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block48 : treeBlock 48 11 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 59 s9Check = true := (@treeBlock_merge 0 32 27 s9Check (@treeBlock_merge 0 16 16 s9Check s9Block0 s9Block16) (@treeBlock_merge 32 16 11 s9Check s9Block32 s9Block48))
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply lowerDag _ _ _ _ s9Autos _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s10Mask : Nat := 0x12ddc0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 3, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 7, s10Goal)
def s10Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 7 := by
  apply lowerRelabelMasked s10Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x1c6ec0
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 7, s11Goal)
def s11Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  apply lowerRelabelMasked s11Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x12ddef
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 3, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 9, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s9Fact, s10Fact, s7Fact, s0Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 8, 10, 11, 14, 15, 0, 0, 0, 1, 2, 7, 12, 17, 20, 1, 1, 1, 1, 1, 1], rfl⟩
def s12Sample : (Nat × Nat) := (0x101802050a00c22000a03c220e0602c0e0a0102002060a014220306000220f060380e0b0102802080a01822050600c0e000603c0e0e0102c020a0a0202206060140e03010000e0f01038020b0a0282208060180e050100c0200, 40)
def s12Witnesses := unpackWitnesses s12StockWords [2580, 262145, 524290, 792076, 1056273]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x808080797169686861595142320d01 0x6c9a324d1726a762033102bd1138728c383c96198a8b87049361b1b898d42c40001f 8 3 12 4 1 4
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x934b934a9359f444c393c38392c262a2c381936163716351620101f0 i
def s12Tags := dagTraceTags s12Mask 40 (dagTagBases s12StockWords 0x45229148a428944a251206030180c081c0e0703870381c0e07 0x3c34303030161e1a1818838b8f8f8e4141454545c0c0c0c2c3 40) 8 s12Data
def s12States := dagTrace s12Mask s12StockWords 8 s12Data
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 14 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 8 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 14 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 16 s12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock16 : treeBlock 16 16 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 14 s12States s12Moves s12Links 0) s12StockWords 8 = true := (@treeBlock_merge 0 16 16 s12RootAt s12RootBlock0 s12RootBlock16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 14 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 14 s12Check = true := s12Block0
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s7Stock) s10Stock) s9Stock) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x1c6ef7
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 9, s13Goal)
def s13Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 9 := by
  apply lowerRelabelMasked s13Rows s12Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x1ff83d
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 2, 3, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 8, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [2580, 262146, 529932, 792077, 1056273]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 8 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s15Mask : Nat := 0x1fffff
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 11, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s13Fact, s14Fact, s6Fact, s10Fact, s11Fact, s7Fact, s8Fact, s0Fact, s4Fact, s5Fact, s1Fact, s2Fact, s3Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 1, 2, 7, 12, 13, 17, 19, 20, 1, 1, 1, 1], rfl⟩
def s15Sample : (Nat × Nat) := (0x60002612088401a0f060380e0b0102802090a0202606088141a040600c0e00088481a100603c0e0e0102c020a0a0242608088181a05060100e03010001a12060400e0f01038020b0a0282609088201a06060140e040100c0200, 40)
def s15Witnesses := unpackWitnesses s15StockWords [2580, 262145, 524290, 792076, 1054221, 1318417]
def s15Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x8bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bbc08bb818bb808bb808bb418bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb408bb018bb008bb008bb008bb008bb008bb008bb008bb008bb008bb008bb008bb008bac18bac08bac08bac08bac08bac08ba818ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba808ba028ba008b9c18b9c08b9428b8c28b8428b8408b8408b8408b8408b8408b8408b8408b8408b8408b8408b8018b8008b7c18b7c08b7c08b7c08b7c08b7c08b7c08b7428b7408b7018b6c18b6c08b6c08b6c08b6c08b6818b6808b5848b5028b5008b4c18b4c08b4c08b4038b3828b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3808b3028b2c18b2c08b2c08b2818b2808b2418b2018b2008b2008b2008b1438b0838b0418b0408b0408af838af808af418af018af008af008aec18ae818ae808ae808ae418ae408ae408ae408ae408ae408ae408ae408ae408adc28adc08ad818ad808ad418ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad408ad018ad008ad008ad008ad008ad008ad008ad008ad008ad008ad008acc18acc08ac818ac028abc18ab818ab808ab808ab808ab808ab418ab018aac18aac08aac08aac08aac08aac08aac08aac08aa818aa418aa018aa008aa008aa008aa008aa008aa008aa008aa008aa008aa008aa008aa008a9828a8c38a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8c08a8818a8808a8808a8028a8008a7828a7028a7008a7008a7008a7008a7008a7008a7008a7008a6c18a6818a6028a6008a6008a6008a6008a5828a5808a5808a5808a5418a5018a5008a5008a4c18a4c08a4c08a4c08a4c08a4c08a4818a4808a4808a4418a4018a4008a4008a4008a3c18a3818a3808a3808a3808a3418a3018a3008a3008a3008a2828a2808a2808a2808a2808a2808a2808a2808a2808a2418a2408a2408a2018a2008a2008a2008a2008a2008a2008a1c18a1c08a0c48a0428a0018a00089fc189fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089fc089f8189f4189f0189ec189ec089ec089e8189e4189e0189e0089e0089e0089dc189d8189d4189d0189d0089cc189cc089cc089cc089cc089cc089cc089cc089cc089cc089cc089cc089cc089cc089c8189c8089c8089c8089c8089c4189c4089c4089c4089c0189c0089c0089bc189bc089bc089bc089bc089bc089bc089bc089bc089bc089bc089bc089b4289b4089b4089b4089b4089b4089b4089b4089b4089b0189b0089b0089b0089ac189a8189a4189a0189a00899c18998189980899418990189900899008990089900898c1898c0898428984089801897c1897c0897c0897818978089780897808974189701897008970089700897008970089700897008970089700897008970089700897008970089700897008970089700897008970089700896c18968189680896808968089680896808968089641896408960189600895c1895c0895c0895428954089501894c1894c0894c08948189480894808948089402893828938089380893418934089340893408934089340893408934089340893408934089340893408934089340893408930189300893008930089300893008930089300892c1892c0892c0892c0892428920189200891c189181891418914089101890c189042890018900088fc188f8188f8088f4188f4088f4088f4088f4088f4088f4088f4088f4088f4088f4088f4088f4088f4088f0188ec188e8188e8088e8088e8088e8088e8088e4188e0188cc588cc088cc088c8188c8088c8088c8088c4188c4088c0188c0088c0088bc188bc088b8188a8488a8088a8088a8088a4188a0188a0088982887c7887c0887818874188701886c1886c0886c0886818868088680886808864188601886008858288541885408854088501884c1884c0884c08848188441884408844088440883c2883c0882858828088241882018820088200881c1881c0881c0881c0881c0881c08818188180881808814188101880c1880c0880c0880c088081880808808088080880418804088040880018800087fc187f8187f8087f8087f8087f4187ec287e8187dc387d8187d0287cc187cc087bc487b8187b4187b0187ac187a4287a01879828798087980879418794087901878c1878c0878c0878c0878c0878c0878c0878c0878c0878c0878c0878c0878c0878c0878818784187840878408784087840878408778387741877408774087701877008770087700877008770087700876c1876c0876c0876428764087640876408764087640876408764087640876408760187600876008760087600876008760087600876008760087600876008760087600875c18758187541874c2874818744187401873c1873818734187301872c1872818728087280872808724187201871c187181871808710287100870c1870c0870818700286f8286f4186f4086d0986cc186c4286c4086c4086c4086c4086c0186bc186bc086b4286b0186a8286a8086a8086a4186a4086a4086a0186a00869c1869818694186901869008690086900869008690086900869008690086900868c18688186880868418680186800867438674086740867408674086740867408674086740867408674086740867408674086740867408674086740867408674086740867408674086740867408674086740867408674086740867408674086740867408670186700867008670086700866c1866c086642866408664086640866408664086640866408664086640865c2865c0865c0865c0865c0865c0865c0865c0865428654086540865018650086500865008650086500865008650086500864c1864c0864c0864818648086480864808648086480864808648086480864418644086440864018640086400863c1863c0863818634186340863408630186300863008630086300863008630086300863008630086300863008630086300863008630086300863008630086300863008630086300861c58618186180861808600685f8285f8085e8485e8085d8485c0685b8285a8485945857c6856468550585347851c6850c4850c0850c0850c084fc484f8184f0284f0084e0484dc184d8184bc784a8584a8084a80849c384942848c284881848028480084800847438458784502844048430484243840c6840c083ec883e8183cc783c8183a4983a018388683841838018380083800838008380083800837c1837c0837c0837c0837c083781837808374183740837408374083740835878350283482834808344183401833c18338183380833808320683200831c1831818314183101830c182e8982e0282dc182d4282cc282c4282c0182bc182b0382ac182ac082a81827cb8278182645825c282503825008250082386821c782181820c381ec881e4281d8381b88819c78194281901818828184181801815c9815c08158181445813c2813818124581201810c580e0b80d8280d4180d4080d0180d0080c8280c0280b8280b4180b0180b0080b0080b0080ac180ac08098580941809408084480801807c180703806c18068180602805c1805c0804c4804c0804818024980201801c1801c0801c0801c080181800c3800c08008180080800027ff827ff027ff007fdc57fdc07fdc07fdc07fdc07fdc07fd817fd807fd417fcc27fcc07fb857fa847fa807f9c37f9817f9417f9017f8c17f8817f8027f7c17f7817f7807f6067f5c17f4c47f3467f2c27f1467f1407f0c27ee4a7ed057ec437eb447ea447ea407e9447e8837e8807e8807e8807e7c37e7c07e7c07e7427e6837e5c37e5c07e5c07e5427e5407e4447e4407e4407e4407e4407e3837e3807e3807e3807e3807e3417e2c27e2037e1c17e1037e1007e1007e1007e1007e1007e1007df867df807ddc77dd817dd417dd407dd017dc437dc407db447da447d9447d8447d7057d7007d6c17d6817d6807d6807d6027d6007d5c17d5c07d5817d5417d5407d5407d5017d4827d3c37d3427d2c27d2c07d2c07d2817d2027d1437d0057cf437cf017cec17cec07ce817ce417ce407ce017ce007cdc17cd427cd017ccc17cc427cbc27cb037cac17ca037c9c17c9817c9807c8847c8027c7c17c7817c6847c6027c5c17c5427c4c27c4817c3c37c3817c3417c3017c3007c3007c3007c2c17c2c07c2c07c2817c2417c2017c1c17c1c07c1c07c1c07c1c07c0857c0807c0807c0807c0807c0807c0807c0417c0407bfc27bfc07bfc07bfc07bec47be817be027bdc17bd817bd417bd407bcc27bc817bc807bc807bc807bc807bc807bc417bc407bc017bc007bbc17bb037bb007ba827ba417ba017b8c57b8817b8027b7827b7417b7017b6437b6407b6407b6407b5057b5007b3c57b3817b3417b3017b2437b2017b1827b1417b1407b0837af847ae457ad447ac057aa867aa807aa417aa407aa407aa407aa017a9047a8c17a8817a8807a7c37a7427a6447a4877a4417a4407a4017a4007a3c17a3427a3407a3017a2c17a2427a2017a1827a1027a0c17a04279fc279f4279ec279e8179e8079d0679c8279c4179bc279a0779943798c27988179802797827970279586795417954079501794c179442793837934179301792c1792817924179240792017920079200791c1790467900178e8678e8078d8478cc378cc078c0378b4378b4078b4078b4078ac278ac078ac078a4278a4078a0178a0078a007890478900788047880078800787c178781787417874078740787407874078740787407870178700786827868078506785007838678206780c57800377f4377f4077f4077f4077dc677cc477c4277c0177bc177ac477ac0779c477807776c5776c0776c07764277487772c77718577141770c276fc476f8176f8076e0676e0076e0076dc176d4276cc276c8176b8476a8476906768c1768c0767c4767817678076702765c5765817654176483764417640176343763017614776101761007608275fc375fc075f4275ec275e4275e0175c4775c0175a4775a40758c6758c075881758417578375780757807568475641755c275503754c17548175402752c5752c07528175202751827508474f8474f4174ec274dc474d8174d4174c0574bc174b8174b0274ac174a8174a02749827490274900748c1748c0748c074881748807488074841746c67464274487744807448074384743417428374280740c77404273f8373f8073f0273f0073f0073f0073e8273e8073e8073e0273dc173dc073dc073c8573c0273bc173b8173b0273a8273a027398273902738c17388173841737c27374273701736c1736c073681736027344773401733c1733c0732c473281731c373142730c27304272fc272f4272ec272e4272dc272d4272d4072c8372c4172c4072c4072c4072c0172bc172b8172b4172b0172ac172a8172a8072a0272a00729c1729c0729c0729c072903729007284372840728017278272702727007268272680725c3725c07250372500725007250072482724807248072402724007238272341722c2722c072281722807228072202721c1721817214172101720c1720427200171fc171fc071f8171f0271c4b71c0171bc171bc071b8171b8071b8071b0271a4371a01719c17198171884718807188071841717447170171700716c17150771500715007150071500714c17144271440714407144071383712c37128171241712407124071201711c1711c0711817118071102710c17100370fc170f0370ec170e8170e4170dc270c8570c4170c4070b8370b0270ac170a81709c3709817088470802707c170781704cb7040370400703c17038170341702c270281702417020170182701807010270100701007010070100700c1700426ffc26ff816ff026fec16fe816fe806fe806fe026fdc16fd816fd026fc826fc416fbc26fb816fb806fb806fb806fb806fb806fac36fa426fa406f9836f8c36f8426f8016f7826f7416f6c26f6816f6416f6016f6006f6006f5826f5026f4436f3c26f3036f2c16f2816f2416f2016f1826f0846efc36ee856edc36ed816ec066ec006eb826eb026ea826ea026e9c16e9036e8826e8806e8806e8806e8806e8806e8806e8416e7836e6c36e5856e4c36e4816e4026e3826e2c36e1c46e0c46e0c06e0c06e0c06e0816e0806e0806e0416e0016dfc16dfc06dfc06df816df416dd096dcc16dcc06dc426dbc26db816db416db016da436d9c26d9036d8826d8026d7436d6c26d6426d6016d5826d5026d4826d4416d3c26d3c06d3426d2836d2416d2016d1c16d1816d1806d1416d1406d1406d1406d1016d1006d0c16d0816cfc36cc8d6cc416ca096c9436c7486c7406c44c6c4016c3c16c14a6c0446c0406bfc26bd0b6bcc16bc036bbc16bb816bb026bb006ba826ba416b9836b9026b8c16b6896b6416b5c26b2cc6b2816b2416b2016b1826b1026ae0c6adc16ad426ad016ab476aac26aa816aa416aa016a8086a7826a7026a6c16a5c46a5426a5016a4c16a4816a2c76a2426a1836a1416a1016a0826a00269fc169f4269ec269e8169e0269dc169d8169d4169c8369bc369b4269a836998469902695cd695036940469343692446918368f8868f4168f0168ec168e0368e0068dc168dc068cc468c0368b04689c56888568841688406884068840687c2687c0687c068781687416870168643686406858368502684c1684c0684816844168401683c168381683416830168282682806828068280682806828068280682806828068241682016820068200681c167fc867f8167f4167d8767d0267b0867ac167985678c367881676c767603675c167581675416750167404673c16738167341673406724467240672406724067201671c1671c0671816714167140671406714067101670c166f8566f8066e8466e8066e4166e4066e0166dc166d8166d4166cc266c4266bc266b8166b0266ac166a8166a41669c26690366843668016678266741666c2666816638c663026624366201661826614166101660826604165fc265f0365e8265dc365d4265a0d6594365805656476564065583654c3654c065481653c3653036530065282652416518365102651006504364f8364e0664cc564cc064c4264c4064c4064bc264b0364b0064a4364a4064944649016484364609646006460064600646006460064600645c16458164541644c264481644416424864144640446400163ec563e8163d4563d0163cc163c0363b8263b0263a8263a4163a01639c16390363882638806384163801637826378063606635c1635816354163501634c16348163480634416344063440634016324763201630476304062f0562e0462dc162cc462cc062cc062cc062c8162c8062c8062c4162c0162c0062c0062c0062c0062b0462b0062a4362a4062a4062a01629c16298162902628c1628c062881628806288062841627056270062643625c2625c062503624c1624816244162401623c1623816234162301622c1621c46214262140621016210062100620c1620c0620c06204261ec661ec061dc461d8161cc361cc061b4661b0161a8261a026198261845617c261742616c261642615c2615036148261402613826134161301611c5611c06114261140610c26104260fc260f4260f0160e8260e4160e4060e4060e4060e4060d8360d0260c8260c0260bc160b8160b4160b0160a8260a4160a01609c16074a606c26064260601605c1605816054160540605016050060500604c16038560380602c360203601826010260100600c15ff855ff415ff015fec15fe425fe015fdc15fd815fd415fc445fb835fb415fb015fb005f9475f8c25f6895f4885f2885f1455ef095ecc95ec815eac75e9075e60c5e5825e3c75e04e5dd4c5dc835dac75d9075d5cd5d3895d1495d1405cf875cccb5ca4a5ca405c5d25c5c05c20f5bf8a5bd495bb875b9495b68b5b30e5b0c95ab565a88b5a8415a7c25a7425a6c25a3cc5a34259e9359c0a59c005998a5968c5940a5918a5910258e0c58c8658a0a58a005894358844587835874158350582835804957f0557dc5578d4573175728256f8c56ccb56a0b5668e5634d5600d55f8255f4155bce55b8155b41559875574955683555c3554075518a550c354f8554ec354d0754cc154c8154a49549c2549c0549815494154901548c1547075464354250541c253ecc53c895398c53845535ca5358153502531105304352bd252b42529095284352687524495230552147521015204351d8b51c4551ac6519075170851508514825124950e5050c485088f506885034d501094fdcd4fb0b4fa824f9064f8824f8024f7824f7804f7804f5494f4c24f4c04f2894f0c74f0424ee094ec084e98a4e8c34e8424e3934e1494e1404de0d4dbc94d94a4d7484d38f4d1c74d0074cd8a4cbc74c9c84c74a4c6c24c6034c5434c4444c3054c1474c0444bf834bd884bcc34bc034bb824bb024ba434b68f4b5844b4454b3834b1c74b0464af054ad474ac444abc24aa464a9c24a9034a8434a7834a6c34a6034a5434a30949ed149e4249dc249d4249c4449b4449a4449983495cf49485494414930549243491c2491034904348f8348ec348d8548d4148bc648b424898748788485c748503484c14809147c1247a084768e474494718b46f8846d4946a0d469824694146883464cf46481463844628445fcb45ec445d4645c0545a084590445747456c2456814538c45302452434508744fc344e8544c884498c44884448414478344702445474424c442014414343f8743e8443d8443c4543ac64394643901438c143746435c643389431c7430c44308142e0a429d14270b423cd4214a41f4841d09418d14154e412ca40f0f40e4340d8340cc340c0340810407824050a4018e401023fec93fd463fb483f9c63f8853f6883f5063f3c53f3423f2c23ef8d3ef023ed863ec843ea493e9443e7873e5493e3483df503de053dd433dd013dc823dac73da033d8083d4cd3d4033d2c53d1853d0843cec73cdc43ca8d3c9c33c8853c7843c6453c5833c4453c2c63c2033c0c53bf853be453bd053bc043ba473b8c63b7463b5c63b4073b2473b0c63af463af013ae433ae013ad433ac833abc33ab033aa433a9833a8453a7833a7023a5863a0d339f4639b503980d397433940d390cd3900338d0c38b08387cd383d0383423830138282381c33808537c5137b8337b41379c637981378c337803376c537603374c537385372c33710736fc536ec436b0f36986364943644136383362c33618535d1235c4335b0535a043568e35545354833538434f9034f4134e4434e0134cc534ac83494634883347c3346c43438d34245340c63400333f4333e8333d4533c0533ac53369133545333c6332c4331853308432ec732e4232d8332c8432b063298632788323123218631f8831ec331e0331d4331c443190d31396312c3311073100430ec530d8530c4530ac630907308043054b301ce2fe8d2f75d2f7012f48a2f3842f2842ef0e2eec12ec0b2ea472e8092e6472e4872e1cb2e1422e0442dd8b2dcc32dbc42db422da052d9432d8c22d7852d4cb2d3072cfcd2ce072cbc92ca072c74b2c4ca2c3852c2c32bf8d2bf412be052bd432bc832bbc32bb032b9c52b9032b8432b7832b6842b40a2b3c12b3422b2832b1c32b1c02b1422b0052aec52aad02aa032a8c52a7852a6452a5442a4832a4412a3832a2c32a0c829d0f29cc129c0329b4329a4429944295112940429286291c3290c42900328d8a28c8428b842890a287c5287812870228604284c52838528206281822800627c8e27ac72780b275c92724e2708726dcb26acc26a8126a41269c22668d26641264482610d2608225f0625dc525c8525b8425a4525983259412564c25601254c525403252082514324fc624d8924a4d24983248c3248032474324587241cf24181240c323f8523ec323e0323c86239cb239422388323802236c5235c423485232c72310722d1022c4322b05229c522885227062254722483223842200e21f0421dc521d0321c4321b8321a45218092174321683215062120c211c1211032104320f8320e4520b8b208cb207072044b2014c1fdce1fa4e1f9c21f70b1f3cd1ee951eacf1e6131e28e1db5d1d80d1d2571ce111cd431c8931c54d1c1501b9601b9011b4d11b0131aa571a7ca1a4cc1a24a19ece19c4a199ca198851950e190d118ad81870f1838e1804d17c8f1798c1768c1721216d1416bc5167d01648d15f9415bcf1571314ee114d4614a8b149061460c1434b1410913c9213b4513948135ce1320f12ecd12a52125931224d11f4c11c4c1198b1168c113cb110cc10cd010891103160ff8e0fccb0fa0b0f68e0f34d0ef8f0ed0a0ea0c0e74b0e5090e14f0dc150d3a20d2840d1450ce0d0cd820cb490c9870c4550c3830bfcf0bd4a0b98f0b68c0b3cb0b00f0af040ad470a98f0a45509ed609cc809b07096d10915608f8708d4908b480898708749085c608581082cb07f8d07c0e079c90774a0738f06ed306c0b069c9067890648c0618c05dcf05b890588c0558c0530a04ed104ad0044d803e1b0379a0335102f5002a150259201e1e01a100159200e9c00a12006100005700001 0x16318040c6300818c602831880206311890c5f18a57f0008318526062f9882bf700418c001dafd801062f989abf5004586831c316c63862f18a0c5d19418b4328b12406862e0c70c5c49618b6314b0d80235fa0022c3618e586a010315466862d24b2c48014d7e6008b12066962380d2c5819418b0028316465062c8c70c5700e18ac328316125862b1882bf200418b092c31546295f88020c5700818ac92c31546295f80020c5419418a8630314c6506298cc0c3f49a58a432831480506290ca0c52198587a334314463862818a0c51314186001c3144c6862898a0c5018e18a06343140c5062798a0c4f31a189e6283138c406218c50c4d3101884314afbc0106258c50c4c313189662031286295f70020c4a31057da00831240206240c70c49194188e31c31206686238040c46194188c330311463862298a0c4531a188a6283110c5062218a0c4431a1888628310c6386210070c3d49a187a02830ec66862024b0c3e310586431e30bc03c61700a0c4100e188293030b40386160070c2b00e185401c30a402061e0cd0c4049a586231c308003860f8070c1e00e183a010307003861f8070c3f49a183401c306403861f0c76bec18a57d631430f4c6861ea4d0c3d49a187632830f405061e0ca0c3c18e182e01c30ec65061d0ca0c3901a187263030e125861c00a0c1600e182801c30dcc6061b80d0c3401a186c32830d405061b0c70c3500e186832830a006861300a0c3331a384a01c30ccc686120070c33314183002830540516090c70c3201a582232830c40696080042c0f18e581c328b0346386188ca2c0c008582632830080206008040c00008186001030c0c6861818a0c2019a185c330308cc4060d0c50c2f0149824011afa801061724c0c2d008183a034304002060e0ca0c223101832314303c0235f48020c2c008185601030580695fe00a0c2c496185662a309c6526108c50c2a014d7f801d30a40106060042bfc008185063430a06506138040c26314184c3343094c686120c70c251941848328308cc4861118a0c21008183e9303080c4860fa4b0c1b18a182e029307803b5f38020c1d00e1838628306c64860d1890c193141830628306126060b98c0c16008182a628305526060a18c0c1331a1826624300c05060198a0c12498181c6302ffc06860898c0c0c01a1820028303d26860724b0c0b3149814620303465460618c2bfb01457f401cafe40386059890bfb01417f401c30286305fc8070bff31a17f66282fe463860498d0c09318180c620b01463c6028078c084981810930301c0396020c70c0400e180c62430080506008070c0000e180a9302ffc0205ff0040bfd00817f801caff00205fd8040bfa00817f20103010c606018040c030141806034300cc505ff80d2c02312180432430040205fd80a0c0031a37f401c3000c685fc8070bff31a17fe92c2ff8c4a5fe9882bfb194d7f831aafe46285fd80a4bfc00d17f20082fecc505fd18d0bf918e17da01c2fd40105fc1880bf700417ee01c2fd86345fa8c50bf400e17e60102fc40505fa0040bf001417e60282fc80385f88040bf200e17e00102fc8c405f88c50bf000417de01c2fb80205f71880bed00417d83142fa80245f58c50be900917ce0102fb06305f58c70be801417d46242fa4c505f418a0be849817ce3242f992585b1188096e194d22631428f003c5630100be549a97c892caf3c66a4b68ca691218a12d8012aef46685de80d0be231012d631da4446284b40048be361c17c231da4406284b38048be2496562a329a43c6285a580a8b0d01412cc0122f84c805860100bdc18a97b03142f5c0274870020be061c17b6314ad3c0525ea004690d00417be92d2f792585ed0c50bdd01597a6013a4300105ee24b0bdb19517b4328ac440525e9004690b00417b26262f60c415a7007eb1000ed2140082f5d8705eb18d4bd531017a83362f4c66a5e90c52b4d01b17a292c2dd8c405e68cd6a35194d46831da4246285e824b2a3531496bc620a8cc63c5e730e096419a979e329a4206285cb9900bce49e172a640af318705e698a4b5d310545631e2f312785a48ca0bcb31017763292ee86505ba0c52a3200ed462011a41c0105e51880bb9194d46431d2d686295180048bb819496b0314a4180105e48d00bc8194178e63c2f186605e28cc0a1b31a17883242f18c805db18d0bc0008178cc382f152625e224b0bc319b56080352f040234828020bc3194176a31c2f098705da0c72b0301ad2080082f04c685d998a2b031a056040402f018705df80d4bbe004177ac382ee12585db0c98b7318a545e011a40c0105deb0e0bbc318976e6202ec066c5c70cd2aff01ad45c011a4080105d78cd0bbc61c177631d2ee86385b90c50bb900ed45a011a4040105c58d00bb861c176e6202eb866c5c88cd4b8a19a16e2314abf806b516004690000417183402ed98705da8cd8bb419a55fa0352ecc02347f8020b891a0176463c2e1c68057e0100a1a00e16e0620ad0466b50c8c768fe18a1682035286403a47f0022bb11941762028aec06385d80070b3f01a17623282ebc6385d70c70bb161c17606202ebc6525d70c52b40014d1fa0082eb4c505d698d0ba649a17586342ea8c50dd598d8bab31516d4620ea7c66b54f8ca68fc18a353e0352a7c05247e0020bac4a017566402e918805d1b100baa3201744c406a7d2805d0b100ba94a017386282e98c505d424b0ba731516de6202e98c685cd98d0b9e61c174a6362e8cc545d218a4b65310553c335ae8865347d8c50a9e01a974402923ec0105d22500ba331ad53a335a3e862854e80d48fa004153cc402e892805d0a4d4b64310142c01e2ded26a5b71882ba019ad1f23142e8006a47c8020ba061c173e92c2db4c404b18ca68f818a142a01e25880245cf30f0b5f31051ee31423dc0105cf30e0b6c310570a335ae7465347b0c50b8501a973a02923d80115c90cd0b9201a1738628ae406505c800a0b9a61c1736629ae606535c78ca28f518a17300292e3c05047a8020b9a61c572e31dae3863947a0c50b9700e971c01c23d00115c48c70b8c00e17306342e58c685cc8ca0b95314142401c2e618705cba4b0b96319172a620258063b4798c50b8201b171802a257c0245c80ca0b9361c17243292e3c6505ad8c528f2004171a3282e500385c58c70b9361c172231d2e286385b58c528f1004171831c2e498705c89880b8c18f5426011a3c00105c824b4b8f496171c6202e3464e5c60c7cb8b18a9714314ae0c0565c4807cb87009d1de0082e218785c38c70b42314170233c2e192785c2a4c0b8318e170401c2e112785c18c70b8218e170293c2a300505c024b0b7e18a566e035aa3c0534768020b7f19436fe92c2dfcc4159b00d68ec00416fc3282df8c5159a80a6a8e00ed1d6008aa3cc685be2500b7b62016fa9402de528059db0e0b7c49b5516329a3a86285bd30f0b7861c16f69352ddcc6d5ba8cdaa8a19ad1d23142dd406c54500d48e900416f4c3c2de52785bc24f0b7731e56e63282dcc0505bb18a0b7531e16e63282dc86505ba0c70b6b19a16e231c2dcd2585b90c94b7118a55c6029a3a00105b818c0b6f31416dc9302dbcc505b724b2b6d18ed1ce3142db403a4738020b5f49616d8626a3986284730020b5b49616d6620a39401059930f0b6931a16d06342d9cc685b324d0b6549a16d46342d90c685b098d2a8119ad66031da39062854080d4b3000e91c80082a04c515400ca68e318a1500029238c01153f8cd6b6918ed1c431429fc06a5b480748e200414fe6342da4c505b424b0b6731516c0620ad7063d53f0c768e118a16c69302d98c685afa4b0b65314d6b632aa9f06535b20c768e018a16b602a29f00525b200748e000416c6932ad8863b46f8c50b6200e91be0082d84c6553c8ca68de18a565e329a37462859780a48dd00454ee335a37062853b80d48dc00456c0329a36c6285b000a48db00416be632a36862846d0020b5d19496bc31da3646295aea4c0b5d31816b26202d7005346c0020b5849616b6332a35c0105ad00468d600416b29322d6125956a80a68d500416a6c40a9b0681d368cd093f00816943282d240505aba500b5619416aa0282d08c805a9b102ad41a054d63342d51870597a4b095e19ad1a831427c805449f0048b5461c165c620a9a066a5a98ca68d318a13e201e24f402449e0040abe49813d801c2d44c805a80c70b4c00e16a4c382cb46534690c5093b00916a292cacb466b4688c5093a009565a634acb066849c807093800816a0c382d3c6525a70c50b4d0091698c382d2c62859600a4939008d1a000824dc0205a518a0b4019a13d60102d24c5059f8cd0b2b01a16906242cf92685a30c70b4849a168a31c27980505a42500b4418e16909342d0c6385a3a4d0b464a0167a6342d152805a218d09e500e168c9402d152685a19900b3c31a13c801c6d112685a218d0b4331413c601c2d08c6857e00a0b42314167c6242d052785a00c70b3f00e168031c2cfc63859f2500b3d18e167c9342cf0638d9ea4d0b3d31a16786282ced28059d1900b3b31a167231c2ce063859d2500b3a61c15e6936a98c6534678c52a6331a54c43342ce528059c2500b3961c16709362cdc65259a8c50b3749a166c3342cd4c5059a2500b3331a16689342cc8c804f10071b3349a16666342cc8c5059924f0b3131a16606342cb926859898a0b2e49a166062829dd268597b0e0b2e31054c2335a33862849b004893500854d0c40ab506515969900b2d31a565831c2cb00385958072a6131a14c26282c8d2685912500b214a0163ec40e98066858f3100b2a18e16549402c28650594a500b28194164e0282c7d88152f0cd0b1e62016123342b74c405930ca4b25194519a3142c900505911890b2349615be6202c892685908072a5b1a054b43342b7062952e00d68cc0041634c382b6d2585690cd68cb18a164001e2c6987056d1880b1f194d1943142c7805458e8c70b1c31e16369302c6926256c18828c918a16023342c0066858c8ca0aff194162e6402c506385878070b1618e962631ca3206285870070b1861c162e92c2b4066a5678ca68c718a162cc382b40c6c58a9880ace19b162892d2c4d2585890cacb1118a96203142c3d25a58724b0b0d18a159a02b2c300274630020b0b31416146282c1987058498a4b0119495ac3142c206785838c70b0661c15fc31d2b54628582b0f0b0419216086342bf4c505818d00b020081602c382c0126457fa4b0afe31015f03362bf46345718c50afc31a15f80282bdc67857db0f0af531215f493c2be063857ca4f0af818e15ee93c2bd0c805780c70af549a15de31c2bb86385768cd0af619415da3342bd865057aa500aec18e15ea9342bac63857a2500af461c15e69362bc92585788caaa51194d188314a944c695280cd0af04a015de9402bb0c6857830e0aef49b15dc92c2bacc6c5768ca8aea19495d03146bb126857618d0aeb31415d49342ba466857418a0ae74a015c46342b9928057118d0ae749a15c26402b9926c572a4b0ae131b15c832aa93c6534618c50adf31415cac3c2b8c63857230f0ae318e35c49342b88c6857098a0ae149e15c06342b7cc6856f18d0adc19a15b49342b80c5056fa4b0ade31515b26202b5c63d5270c768c218a15b49342b6125856e9894ad6195549a329a30462856e0078adb61c15b46202b3063b4600c50ad949915b092ca2fc62856ba4c8ad649615aa62069b18805361900ad431a15a2c4029b0050568b100ad401415a663c2b49870568a4b0acc310540a31e2b40c8056798d0ace18e159a01c2b30c6856618a0ac64a0159631c2b2d2804ef8070aa531a94fa62029a866a5650ca68be18a13bc01e2ae925856398c4a7b3101592329a2f46284ee8078a8931094f46202b206535018c7e8bc18a13b801e2af1870540188095919ad176314276803c563b0f09d9014158c01c2aed87053c98809d800f157ac3829e125856298d4a6919ad174314275c05455eb0e0a773105172314275803c5620c709d5014158663c27500385611880a6719a9556329a2e06285609880aa219a94ec314274c02456024b0a883101552335a8046535000c768b718a13a201e2afd25950098a4a7531053fe31e274003c55d3100abe498157a9312af0c525399880ab619a9576329a2d86284e78078aba49615406292a48c4a5391880a66194d16a314273803c5431884a7131053fc31fa2d06284e68078ab901415706402adc03855b30e0a9531a94e0620273003c55aa4f0ab361c150a6202a9c66a55a0ca68b318a139401e2acd2785588c709c9014156031c27200504e38070ab261c14a83352a986534590c50a5432014a6340a4b86684e300a0ab161c15609362abc66b4970ca4aae18a138a01c2ab527855430e0aac31494de620271003c55524f0aab31414ca3402aa987055498a4a6e31053f431e270c03c55424f0aa761e154c640a4b86384e100a09ab00e135401c2a91878552a4c09a900e135001c2a918705421880a6419a9546329a2c46284d600789a700e134c01c2a886504d28070aa149e1540934269003854f2500a9f49a153cc402a7d28054e9900a4b0201536c3c2a5d87054f24d4a9d31514f8620252c66b4580c509a000f15383282a6d87054d24b0a83310153232a2a606534578c5099f00f152ec382a592645411880a95194d15c314267803c54a30f0a9349e1524c402a406385468070a9149614c6335251c6534568c50a4a014128e634a51866854824b0a8f194951c3142a3d268547a4d0a8e31414920282a352585460c50a6201a928c029a2b001054618a0a8b49a14900342a292805238100a87496151633525146534558c50a8a49e15129302a00c504cd807099a00e15106282664038543b0f0a8649a15046342660038542a4c0a8431814f892c2a0cc4c541188094418ed1543142a04c6854098d0a8031a148c03429fcc6853f98d0a7e314148a02829f0c6852200d0a7931a148603429dcc6853ba4d0a81314150092c29fcc5453a1880a7e194928631da2a462853ba4d0a7d31214e692c29f0c6453d9894a7a312128432929e463b4540c50a7861c14ee620298463b4538c50a7618e14dc32929d463b4530c50a7449914e692c29c8c5453898a0a4c19494e031da294628537a4c0a6e31814dac4029b0c8053598d0a684a014da03429a188053600a0a6862014d602829a9260534b0e0a6849614c2620a78463c4ca8078a6731414ca334299926853298c0a6449e132401c298cc685310070a6349a3484034298d26852100d0a6249a34843342984c6853098d0a6131414c0c402978c6852e1900a4102014b66402968c6853000d0a5f49814bc028295d87052ea4c4a4d31014b832a296c05452d00a099000f14b263c2960c5052bb0e0a5649b1498620263c03c52ab0f0a5432014a631c263805052924f098800e14a26342940038528a4d1a4001a14a2934290006852824d1a4019a149e93428fc068527b0f098700e149c62828f805052698d0a3d01a149c932293525852618809594a01296940251d2684a324d094549a1288628250cc504a118d0a4618a5148008290c6285258ca8a4418a51460082928c4052100d68a20041492008292006b4508020a4749e148c32829112594500020a46496148a029a27c01052218c8a4300ed13c00869086685210ca0a3d18a148202a69006685200ca0a3f61e147c93228f52584f98100a3b49e1478034276c08051db0f09da02013b2040276008051d18c09f202013ac04027c008051c24f0a29620147264028e187050c24d8a1449a942092c28dcc6a5129880a0b19a93ee329a2746284f780d8934009139404028d9278512a4d09ee02013da03428246804fb0ca093300e145e33428b86504f600d0a3549a146863428ac08051980d0a2f19a146462828b46685188ca0a300141458328284c680517b0e0a2e496145a63128b0c405140cd4a1c18a13d60362848680515b0f09f5008145494067040804e080a0a2a31a138004028580684df80d0a29498145032828a06504de00d09ea020137603426e8068513a4d19b901a137202828992685139900a26020137003428912685129900a244a0144894026dc050d11a500a23320144462866d80504db0070a21314143e940288cc68cda80a0a1e6203368034287d26050ea500a1d620136603427a405050ea500a1f4a0144463428840684d900a0a1e6201362034287d26050d80a0a2061c143a935287d26450f24b0a17315142262928186524fa0c7689b18a13d002a24c802450eb1009b002013ce028287063850e0c70a1b320335604026ac0684d500d09a901a143402826980804f180a0a1949e1430624268c06850b99019a200e142e640268403850b25009a0020142c034285406850a24c0a131941424028284c6505090ca0a114a0333a02828452804ce00a099b01a133404027880505081890a0f49a332e034265c050507b0f099601453c031c26540804930040a0e31a1328034249402050724d199301a13240282834c68cc880d0990020141893c2814068505a4c0a0a61e141231c2820c684c680d0a0849a3318034281d268cc580d098b014140c9406628050503b0f0a064a0131202826200504c380a0a054a0140a9342810c68cc300d0a0361e13f893ca6046384988100a0249e530031c2784068500a4d0a0031a52fe31c27e80804ff80d09fe62013fa930a5f86394be8ca09fc61c13f293527e12584fd98da98419552f832827e92794bd804297a18e1258034a5e463849580a297818e125402824a40504fca4c298318e125003427e0c4849380a098501a5306334260c06849200429811a0130204024840214c00d029e019a1300040278006849000429f749813ee630247c02048f00409f618e123a01024700684fa80a297a19a12ee034246c0204fa250397919432ec02824680204fa250297819412ea02824640204f8b1009f319a13e2c4027598804f18ca09ec19413e4c3827c52584f818c49e731013cc32627886284f080d49e0008d13400827bcc484f70d009ed19a13d863427ac0384f580709ea19a13d493427a0c80cd998d19e931413d2640279cc684f419009b031a13ce62827992804f280409e649a13c801067952684f298d09e431413c664066acc504d318d09e331413c46342668c684f118a09e14a0132a93427852814ba00409e14a013c2934a5cc0204f02503974014130094027812694b980a09db4a013b494027652804ec25009d64a013acc4026ac6504ef80409d662013bc93026a46804e7b0e09dd49893b8930276cc524d898809c919913b4329276464c4cd8c5093101a93b0029260402344c80209c819213aec3827592584d818809d5199134c32a26686284ca80a4980008d13000826946804ea0ca09d301413a462926bcc404e88ca499918a138603527400524bf8046897004139ec38273926c4e6a4d09be31a935c620269066c4cf0cd499818a131e03527300524bf0046896004139634027298784e4b0e09c849b137a63526b4c404e38cd898e01a938402927180224e280428950041388c3c270d2784e10c9097b008138094027046684e030e09bf499137c92c26dcc404de8c9899618a137803224b00524c28074977008d12600826f12684d199009bb19a137401026ed2684dd24d09b849a137234026e18784db98d09b7314136a94026c8c504db0cd09b4620136263426d52604daa4c89b4496136662a26886544ce8ca498a014925601d25d802344900209b031a136664026c0c684d924c89b1496136062a26bcc4a4d718809a1195133832926b46344c480a492a00e92ea011a2440104d624f09aa31a13526342698c804d598a09a6320135662826a98704d4a4b09a8319134e6302698c544d298949a4310134632526846284c900a492900ed120008268d2684d119009a118e134094026818704cfa4c899e496133862024a00524c1804688f004133a9402670c504cd98d099a31a1334634266d2584cd18a8999312933062026586524c380a492700ed11c008265d8784cb18a09954a012e801026552804caa4d099431e132433425cc0204ca24d099319a132462826412804c898f099061c131e92c2634c644c4988098819b131c326261c6284c6a4d098c19a1316c3c26292804c498a0988314130e62824c52804b9004098631e72e201025c402049624d0970008125462825bc02049498a092849a1304010249cc504c2990098549a1308930260c68049180d098349a13040342488050491a4d0982020130294025c808048c00a09804a072e204025d006848b80a09804a012e202826058704c024d897f49892fc92c25e8c6a4be989497c31212f062025dc66a4ba8c5097301b12f602a24580504bd24d397001a522a02825e52804bc18a396f014522801c25dd2684b800d091501412ec94025d4c504b780a091400e72e294025d12684b998a097261c72e293625c4c6c48b18a397019af2de31425c006a4b7802293f01412dc6342564c804af190293e1a0127c040a4f00504b2190096d31a52d833425b00684b598a296819412d0028a4ec68149d0cd093b020127403425ad8704b518d4969310527233624e406c4b430e093b31b12ce6352598c4149c00d896549e12c8c3c2580c8149b80d095f3201296640258cc694b10cd096201a12c0628a57c6504af80a096161e12c0628257cc504a398d094731a128c3342514c684a218a09433141284634a4d865049b00a095e61c12b294025752604a8b0e095c49912b693125692604ac98a4942310526231e24c403c4ac18f095731412a4c3825592584aa98a89543149282620a4c063c498007895362012a493c25458704a824d494831a9280620a53c6554978c7894f015125e01e25398784a6990292d194525c31c24b4050497007094c49e525231c24a40384a5a50094b61c129493225252624a424b0944310525031e24a003c4a398d294618e128c01c251d2684a3a4d094649a128a93425158784a218d292718e124e01c2510c504a198a094231a128693225092584a09894940310127ac4024fc06849f98d093d620126a02824dc05049f30e093d496126c62024f006d493007893b320127463424e463849c007093731a126c63424d8c5049a99009353141262340248403849300d092000e1268930247c03848f007093318e123a028a47806848e004291e19a1258334246c038499250192b194123401c24c92804950ca091900e125232824a066849200709271941262940246002048b804093161c126093124bd25849618d492e313125462024a466c4940cd492d193124e314248c02448b004092c49a122a01024ad28049518a0914008125262824a12684910040927314124c940249926849298f092549a1248340248c06849224d192201a1244028248d26849101009214a03230040246005049025019170141242c38248126c48fa4b291b31ad23c62aa474c4b48c988091b19a923c32a247464a48c8c5091c015122c028246d268c8a80d091501432349402468c8048c98a1914014122801c246187048ba4d8916314522a335a45062848a80d491400411be314244c03a44680208e318a1176029223001046f0c508dd31011a8029222c01046e0c508b90149114008236862844480209030141210029244803a44400208f419a120401c2444022487004088700411a4029234403a443002091149611a432a24406524878c508d0015118c0282438c40486807c90c00e921600924280104848c748d918a121093023cc66848324b090300e91ae008240403a48380448d6004120c92c23c405248000448d5004120a018241465047f8c7090401a120692c2408c404808c9490018a11fa02a23c005247780a08ff00711d000823f8c6047e80408fd00811f693423f0c6847d0cd08f949811ee92c23ecc5247a8ca88fa18f11c031423c805445800a488500411f292c239c62847c007488400411ee92c23d8c4c4730c5088300411e001c23d525847a18808f300891de01022080104798c708f249611e262023c002247780408e500411dc62823b987846780a48ad00e910200822b465045600a08ed00e91d600823b4c5047600a08eb18e11d462823a4c6847500a48ab00e910000823a4c604718c708e619411d0010239405047400408e031011ce31a239862847280488aa00890fe00823906504718ca08e219411c231c238065046f0ca08dc31411c831c238cc404710c788db18a11c201d2360024454804487e00411b86282368c404700c988df18c91ae01e22a003a46f004487d00411ba92c237062845380a48ce00890f8008236cc4c46d18808bf00e90f60082364c4846c18988d731011ac3192354628469a4d08d349a1172934235125846998808ce18a113401223486684688ca08d0008119e328233cc504670ca08a7194119c31c233066846524d08ca49a119292c2334c4a4640c948c118a119801e232d25846518808c018a119292c22fc62846424b08c7195118c0102314c50462b0f08c41941188628230cc50461a4c08c218e1182328230065046118988c1310118031e22fc62845d98d08a401a117263422e526845ca4d08be312116c92c22f4c4a45e18908bb18e9150314226402445d24b08b9310114e314226002445c0c708b718e914c314225c02445b24b08b5315116862822b86524528c50896009116693022c866844a80708b1318112001022c0c6845180d08b0496115e62622b8c404550c5088f009115a32822b002045698a18a2014115a628228805045618a18a201411566282284050455a4c08aa194111c01022a863845000708a918e113e01c22a065044f00a08a7194114e32822a4c4c45418808a718f114c3192294628452007489e004114692c2280010c5100a08a200e1142930228005044f989889e3101132034226006844d00a089d3121138934625006844a00a089c61e1126028226cc68c49007089b31a112201c224003844780a088e00e11346342260c6844d18a089931a11306342260c6844ca4b0898315112e6252258c404498ca489118a112002a223c05244a806888e0041128c3c224cc5044918d089118e112031c223cc504470c7088c19411146282228c50444988088d18c910e019223002243e802088b310111431421f0010444988088300e90f60082220c4844100a0887310110c01e2214650442988088418d1106314220802443f802088100e110231c2200638440189087f00e10fe01021f802043e807087c00e10fc31a21f462843e004887b00410f0c4c5a2c09834580d07d831010f4c4c21e98703d718836891a0cf0c3298fdc6282d380784770096d1294c5a252803e998847a431050f2329969463f1fb0c508790148b4a01f11d80261fb00207ab3104cf8335968863f1fa8c5067c01a8b4401f11d40261fa802267b1a0cb42329a1e063b1fa0c5067b0208b4202921e003a1fa00207d23108f4662099e866b2d00c7e3f318a0fa292d1e892593bd8cd659f195c7e43141dec06a2cf80ac47400987e40081f40c423d0988267519acb3c31f8fc462833a80d459e00f88e60130fc40103e798808777a20f4062021d866b3bc0ca63f018a0b3801e11c80243e7188479e3104b3631f8fbc6282cd807c47100987de00821d1e883e698825971a0d0c6335a1286692c80c763ee18a0b2e041218c06a42500d059000e87dc008a12465042480a286219ad0ea3298fb462843100d487501488e00130fb401043a3d108734a110586422008c813760d06861194d090328963c63b1f60c506ec02090c202921200502c780743ec00410e692c1f30c413bb0d0677519acb28329963863b1f58c507760208eea03516500522c700743eb004100264ca10465042180a287218ed0da31c8fa8628439007486d00e08de0130fa80113b90cd6771194c7d23141dc806a3b880a446e00987d200821c987043898dc77231b10e063521bcc413b80cde6e719a90dc31f11b463b1f40c5076e01b0dca03411b0024436a4b086c19590d632921a862a4348c5276f015cdcc02921a00271f380208657a20b2e641218cc6a3ce188046b1a090be3358f986282c1807846600910ce6291f2cc423cd188085e19a90cc329963463f1f28c508657a210c89421ff8c8243018a47993104dc434121746531f20c507650210b0401e119402443224b082b31a8b286291e60c413b68d0676c19a88d03298f8c6282c0807846400910c6f442189878430b0e07764a110c092c20a8c843fe99047fc3200f946209b806832c60cd4467194cb1631d8f886283b2010884301b0b0001e118c02442fbd1276d62150bcc3ca1758703b6a50885e49e10ba92c1fecc832c618d458c3148f2e6209d8c6852bf8c787630210afe01e216587242bb0e085519b90a033321286523e48c5479518a108003796280271f0802085c7a210b092c20a066a4290ca484718e8f263149da806a41e80a63e0004108c329216c63a3e40c5479218a10b401d96240271ef80208597a210b09421fdc6824288ca484518e8f223149b6c08241e00a63de00410aec38209c66e3fb0cd4856193908831d1f1c62a3c80c5276901bcdb403596200271ee80208557a210a8c3d214d8704292508851496104c3421fd46824278c9084318e8f8c3149b6408241d80a6587008c7b80082141e8842798d0842314109c342213468136c010484c00890960108f6c01042530e084949b909092c211cc6e42318c4843315908a6212110c404128cdc82419b0fe83351fcc6684218c7c84218d0f8a3149da006f36b80d4841015907401f96180272c280463da0041080f4420fd87a41f30e083d4a1107892c1fc868241d8ca483a18e8f1e3149d9c0852c2004883749a106cc4020e528041aa5006d60261064c4c20e188041c24b07c43106c9a341993466b2bf0ca655418ec7b2314593408232680d457e0148aa801d0f6401041a312083749a0faaf4420c9884418b10483061c106c93520b4c6c3d398827511a0d052336993066b41a8ca655318ec7b03141d4408241480d864c01a906a029154c03a1ec00207d57a20f8662095f46833258cd655218ec7ae31415f408232580d455200e87ae00820d1e883e1188274f19ad066329954463b1eb0c5074f01a9066029154403a1eb002083261c0f8262099206832be0cd6754194caa031d8f54628324010457c01a8ea8029154003a1ea802083161c0f806209d346834158ca654f18ec7a83141d3408241580a454f00e87a800820c1e88417a4f882e49e0f7e6209d3066b2a70c763d318a0e98035153803a1e98022825194104a02820b5e8841624b274b19aca9a329a0a863b4120c723d218a0e960351534052415007482400e07a40081d35880415a50054d31a10546281d240802a500708297a21050935209d2584130ca882518e904831c1ef86293a500d654b008c7a20082059880411a5008203141044935205526841098a87bd31030409402050c8041018a08134a0103ec41204588040f250481d4a010386362068c5440d98a47b13106c86341990866b40c8ca63d018a2c86041190806a40c80a43d00043036c4c204129840da4d181a4a0901e6402068c55b208d0664118ec79e314590408232080743cf0042c84f4c606589840725306424a010329346061882406a50081849b0f60620151803c406310480b61f1014c3c202187040ba4d881649a902a9342010c6c40a18a87bc3104fe03419fe866d3200cd6813194c79c3141fc00823fd00d864001a90260290f38010403b0e081249b90229352014c6e40198d8810315901e62a1e94c414000cde7f919b4c7e335a0386574068ca654518fc79a314200006e3fc80d863f01a901c02b20340522a2807c462009879a00820318703dd988080b61c9014c381ee8c413f70cde809194ca8831f8f306283f700dc8090148a8801f11840261e6002080861c900ec3820192643dc98827ed19bca8631f8f2c6283f680dc54300f88c00130f2c010402bd1254219acffa3299fd06512a00c763ca18a0a840351ff40523fa00a054000e87940082011872401b0e08024964fd8337a0046573fe0c767f318e47923141fb006e40080ac7fc00e8fe601c117c0261e480208007a20ffec3e1ff98702a118d47fd3148ff86281ee0c4022f0cd47fb194c7903141fa808429f007845d0090ff4c391fe58703fc24cc7f74968fec92c1fd46563fa0c747f318e0f6e3149fac06e3f900ae53f009c78e0081fc52803a998d07f04a00fe2f441fc18703f7a4f87ee4990fda92c1fb0c543db18807e919f0fd03351fac65531c0ca63c518a0fd402a11700243f4a4d07e849a4e8033598d06531e20c5074001a8c68029116c0261e200207e731a8c686341f94c4139f8d0663219a88b431d8f0c62831680d04590090fcec401f98c80b1601007e549a2c5603418ac0503f18ca47df18a8fba3149cf006b31880a47dc009c7840081f9126a3f1a4d07e24960fc23351f806683ef0c5273b020ec6003598bc0531e080207df49a2fbc3341f786503ee98a273a01aec5c02998b803b1e000207dc6206c5e64098bcc683a2bd117db6210fb69421f5d269b150cd662a194c77e3141f592803eaa5317da6208fa89401f6926db148d06629194c77c31458a408231480a43be0040fb2c481f492803e831007d831a0f886281f60c693eb8cd6628194c77a3141f5c06a31400a4458009877a0081f418803eb25207c33200f9cc381f5527a3ea24f07d34988f9a6361eacc513e48cda62719acfa432994ec63b1de0c507c901b0c4e0351f4805229d80743bc0040f806341f30c503e8bd107d04960f9e6421f04c553130d06737194ca7431d8eec62831301047370148a7401d0eec0103e730e07bf31b0f726349ad066b29c8c763ba18a0d6803514e403a1dd00207cd61c0f986369acc66b29c0ca67ca18ecf8a31c8ee462835980d45380148f9401d1f140381dc80207cb61e0f7064014e0c683e518a053500e0f92c381f212623e3a4b07be19b0f6e3341f186543e28c726b201aca6c0118ee00103e198d07c13200f886281e9d8703e1a4b07c23190f8262a1f00c523df988253419ace6a3299ef863d3110c763b718a0a680351cd40523df007862200e876e0085ef52683de18d07bd3140f7892d1e952583dd98ac7ba3130f726209ed86572988ca67b818fcf6e31e988463b1db0c507b60158a620291ee003e3db807862100e88ae0130ed801039b3d207b63140f5a634987c66b3998ca762018ec76a314187c06a39980a562000e876a008587d26830f98d07ac3140f56634d87866b30f0c763b418a2c3c035187803a1da00207aa31a4c383359ed4653b0e8c763b318a0c380351ed4052b0e80743b30042c389405ed526830e19007b531a0f526281ed1870bd9a4d87b331b0f50628d86c65330d8c763b218a0f4e6345ec92803d319007b23142f629351e94c683d898ab61a19acf60329986863b1d88c5161a01a8f60029186803a1d880207af49f0f46634d86466b30c8c763b018a4e60335d8606531d78c5073001aac300290ebc0103d0a4d261419aec2e3298eb862830a00d5617014875c008d8586833d70ca672e18ec75a31458580823d700a472e00e875a008d84866b3090ca673118ec758314584806a30900a473100e87580085858c803d718d07ad3144e543359eb06533088c763ab18a0e540351eb005230880743ab0040f5692c1ea8c543cf98827a9195cf503299e7463f3cb0c7a61018ec7543141ea40563d400a479d00f8f2c01e184003a22b004c3aa0040f429341e9cc7d3948cd660f194c7523141ca406a30780a43a90040f3c92c1e98c663d298c87a4312cf3832b9e546553070ca67a318ec7503141e700563ca80a860e0148f4601d11540261d400227271a0ce4a3299e6063b1d38c507270208e4a0291e6003a1d380207a261c0f426209e8066f3058cd672618fce4831d8e986283d000dc60b01a8e4c01f1c9003a22a004c3a60040f3e9321e792593918cae6a1194c74a3141c8c05635080a4453009874a0081e7587c3ce30e079b49f0e4e9361e692603cca4b079831b4d4033511486523cb8c763a418a0e4203611440243cb24c87954960f286331e4cc563c918947913108f206209c8805734f80a478f00fc7460081e0d2803a9993178b7a60f1694c1e0928134f0d336051a04c0a3281e39898bc4b1007806262f0ec401dfd8983c6b10178e7a20f1cc381e352583a918a47323100e383298e8862827d80784300090efac4c1e318803c624b057e3148e62620d8046833008cd4450194c74231413e803c21780487886210e60620113c683b020cd63a018a09f201e10b80243bd31307876200f14c421de588039798825ff1a0ec063351e2c6531cf8c504f800f085a0121e2925839718836021a08f0c33511386531cf0c504f700f08580121e25e883c430e07874960ec46291cb4c412fe8cd4720194c73a31413d803c215804b6024a60f0c94010a80203c0313077a6200efac421df18823bcb10077761c0f0a9361e112623a8190474431e8ee86311e0cc52395988071b1a08ed633697f066a3c10ca639c18a0ecc03613d003c214804877f6210ceac4015f4c82394988044d1a0cbf63358e6c62827980784280090f02f441e018703bfa4b076131a8ebe6311d38c523a198947283100e3e3351c686531cd0c504f200f084e0121df9e883a698d47763148e4e6201c6466a3b68ca639918a09e201e10980243beb0e057c31a8ea86291c98c412fd0d0444c19a8e3a3298e6062827800784250090ef8c381dd4c5239298827191a08ed83298e5c62827780784240090ef6c381de925a3bca4b07603158ebc6271cdcc42392188077819bcbf03351c786562258ca653018fc72c31413b803c21180487777a20e986351c8cc4038c0cd639518a09da01e10880243bb25307754a00e966401da065027600d076401409d401c1dd1e883b999087723200ee26341c5c66a3b80c7476f18e47283141db8038210804a7196200eda94c1db128138b0d0042001a0ec6028107c0203b5bd1076a49a8ed292c1d2866a3b40c7472218a0ece02a13a40243b33d107654960e9233513b06523b20c7472118a0e2c03510800523b180763930040ec294c5d892683b0253076249a0eba6301d852803b024d075c31e0ebec4c1d21280bad98d075818e0ebcc4c1d75280bad18d075718e09c60281d7d8983af310075c4a60e8e9401d64c683ab0c704e20142ebac401d752803ae24d075518e0eb6c4c1d698803aca4d17586262eaec401d612983aba50075649a0eaa64c1d18c8027080707544a62c9a9341380038324250075449a09be01c1d4528036b00d07504a00ea66341d392983a924d07483180ea2f441d418703a7a4f874e49b0e9a9351d312583a398c874b3150e6a6201d286552fa0ca652d18ec7243141d2405420f00497486200e909401d1d2683a30c707446262e8464c1d14c803a118d073e18e0e86c4c5d04c6839e8c707447a20e86c421d00c692f98cd473f18e8e7831c8e446283a13d107416210e80934d7c866b2f88ca639018a0e7ec40d7c4c812f898d35f01a04be03341cf9e88b9eb10873d4a10e789345cec66a39d8ca473a18a2e72c401ce528039c24d07363260e6e940137803839c3d206264a00e6e93414d0c8039a98d04dd00e0e6cc481cd4c50b9a24d073431a0e586285cbd880397990072b31a2e669341cccc6839518a16146200c286401ca4c68394190073231a2e5a6281c98c80b0918d07313140e60c381cbd25839718d872431a0e5a62a97b866baf78c7638f18a083a0121cb187c395b0e072a49f0e5292c1ca0c6c39398d460b31a0e4c62a1c94c5239218a07233100e2a3291c8863d2f68c7638e18a0e4201e107002438fa53172049a0e3c94c1c8126838fa50071e49a0e3a94cd805280b00a4d041b0084bf494c17e928038ea4d041a0086bfef4c97fd29838da50269e19a0e3494cd7f528038e24d271b7a20e36c389c6928538ca5065f84a00e349361c6526a2fc24d07184960e2e6251c54c4138b0caa4dc18f0e2c02a137003daf725015ee49a4bdc64017b8c6838a98a07034a02e20f4c1c4129838125035ec1a04bd83285c3de9838799307013200dfc94c1c4cc6038a30e06fd4a00d5c6201bf1898389a50071200e0df694cd7a86992f50ca06fa4a06bd234097a465037c99006ac18a6bd604197ac03b1c6802070d6260e16c421aacc4034d8d075e819ac7183141c4405437a313070a6200e18c421bcd88035518835e719a8e203298e2c62838780a870e7a20e1ac381c3125838498c46a93100e0c3351a646531c50c5170b7a20e16c381c2925836a98a46a83100d383298e24628384b13070831a0e0e31c1c1928037a31086f76208de6c401bc1870382a4d87044988da66411b2cc7a37518c47033148d4a6201a5868236f8cda5e619a8e043298e2062838080a86ef61c0e009371bfd26237718dc6e93188dfc62b1bf4c5237e189c6b63108d486201b9066e36f0cda5e519a8df632b1be86532958c7e38718a0df202a1be1e8837bb0e06d031a8dd66291a8cc403498cd46e1194c70c3141bd987237ab0e06f44968de692c1bc8c6636898ac6ca3138d6a6211a88c403788cdc6941958d2432994a863f1c28c506f061c8ddec381b3cc6e36498cc6b43108d426201a4466f2948c7e38418a0ddcf441bb587c37630e06eb4a10d9c6421accc412940cd46e01948dae328949863b1c18c506ea61c8dd2c381ba0c6c3480cdc6e718e8dcc31c8e0862837280706e47a20dc6c3e1b89870370a50a52831a8dc06291a80c403478d0a52518f0dbec391b7987036ea4dc6dc4998db692d1b692583668cdc6c71998db232b1b6064e36b8c746b218a8d3e3141b5128036b00d06d34a00da294c1b5526836318c06d47a20da6c381b4927c368a4d86d049a8d9e92c1b14c6436718a86b03100d9833e1a3866a3668caa5de194ca3e31d8e0062836624d06cb6262d8864c1b10c683600c706ca6260d8c9405b0cc6835f8c706cb7a20d94c421b25870362a5086c831b0d846341b1c66d2ee8cd46c118e8d7c31c8dfc628b6331006c64a00d8a9341af46383623d106c36210d84934d77066b2ed8ca637e18a0d82c40d76cc812ed98d35da1a04bb43341b01e88b5fb1086bf4a10d7c9341af4c84b5e0cd46bc1948d763145ae988035d25006b849a0d6264c5ae588435ca5086b749a0d62642d76466b2ec8ca637d18a0d6c9401ab8c6835aa5006b861e8d6ec3c1ad987035aa4d86b44960d6063614c4c6835998a86b21954bb0329947863b1be0c506b16240d606285abd26835798d06a73140d5cc385ab526c35698d86a63146bae329975c63b1bd8c516aa6200d546401a94c6835218d35d619acbac31d8de862835600a86ab61c0d5492c1aa4c6c35118d06a83150d1a329d75463b1bc8c506a74998d4c9321a9525a35224b06a33158d4462a1a84c403460cac6a018f8d3e31e975063b1bc0c5169a7a60d3494c1a5d28034f00d06964a00d2a94c1a75280b4c24d06944a60d389341a6de8834d30e06994a10d249401a6126c346988251d18f0d2ef441a5987034aa50869449b0d269351a49268348a4b068e31a8d206251a30c403478caa51c18f0d1c9345a3526834698d068c3140cf89401878c402e98d0444a194c6ee314171c08026a007867b6260b8c04c134c050345807067a4a00c32620171408026900786183100c08341112466b1bb0c504d100f0cea940185cc41ae88d04448194c6ea314134003c3453d106163100d1233518086531ba0c504cf00f0d129401a1d898342b1086153100c00341174866b1b98c504cd00f0d0cc4219d588030a18805d119ac6e4314133003c3443d1068761c0d0c92c1a10c62309988068119a8bfc3298dc4628265807868561c0c9a6291848c402e80d04601194c6e0314132803c342313068331a0d0431c1324050340a5006786208ceac4019a987034024c064b3208c1e62017ec6822238cd636f18a099001e19b1872334b0e067f4998cfc93119f526033198dc65d3198cf862919ecc4e313988460e3100cae337111866a33d0ca651a18fc6dc314131c03c33cbd1067861c0cd692c191cc6a32f98a465c3128c1862017e466a3298ca636d18a098c01e19dd87233b30e06754960ce86331920c56313188460b3100ce633717e86562fc0ca651918fc6d8314131403c32319046723148ce26281828c402fb8d0465219a8ce032919bc6511b58c504c400f0cdc6291894c42304988065119a8cda329946063f1b50c504c300f0cd8f4419ad28431e190465e3148c1062017886823280ca636918a098401e19a9872334b0e066849b0cce934199926632298dc63b31a8c6e6331994c4e31218846073100bec337178466a3320ca651718fc6d0314130403c331bd1066261e8cc2c3c198187032fa50865e4960c8864218e8c8231198805e01a08c9e329945063b1b38c504bf00f0cbaf44197188432d990865a3200bbe341193866a32c8c7465818e46cc31412f805032bbd1065661e8caac3c1951870329a50865249f0ca293c194125831c990464f3148c9c6251818c402fa8d0a51318f097a01e19312802e201004a900e0c96940170c08025400706484a60c9a934129c038324253064d49a094c01c1931e88325b0e064a49f0c9293c192126c323a4d46464988c8a92c1910c5431118805f419a887c329943c63b1b28c504aa00f094a01c19012802e101006436208c7e940190926c32098d861a3100b9e34110f46531b20c505c1020094401e190187231fb0e063e4998c7a93218f125a31da4b063a3158c4262018e066e31c8cac43c194ca1c31f8d8c628250807863849a0b8003418dd87031b18d863431a0be634110ec66a3190c7463118e46c431418b403831a24d05f21a0eb9c33510e86531b08c515bf01a0c6a93518d1268319a4b05f11a08b9c33510e46531b00c505bf01a0c64c40d738c8021c98d35cd1a0487033416f8080318a4d063019a8c5e32918b86282de80d062d49a0c5833556fc6683158c505f00208b9a03510e00531af802062849a0c54341173066a21b8ca635e18a0b7803418a5890313a50061e31a0b76040127c038313250049e00e0c4c940127403831430f062761c0c4c936189526231224b062231b0c42634188cc542ec0cd4436194ca1a31d8d7462824e00706223140b74028186987031098a05cb194886a31d8d706282dc80a062049a0c3e6341844c502dc00a061e61c0c3a9361870c6c30818a061b19a8b9432910d063b1ad8c505b70140c2ec401850c8030798d05b601a0c3493e1838c682e48cd4619194886631d8d686282da80d061861c0c2e92c1858c6c30598d06123156b9033517bc6522190c7635918a0c2ac38185125830998d860b31a0c2462a17b86522e40c7635818a0c229331841264307a4b460e4960c1a6331830c5630598a860a3138c126251820c4230398805ed1958ba8329181863e2188c7635718a0c06f4c17fd2982fe25005b40200c0a034d745e982fda5005b30200bfa93417e9298300a4d06047a20c06c3818092842fc25005ef31049b631e126803c2fd25305d04a00c029341801e882ffb0e05fe4a10bf094017f526c2f718824da18f093201e17f1e882fdb0e05fa49b0bf293517e12682fba4c45f64960be863517ccc622f698805f519549b231e126003c2fa24d05b201a092c01c17cd8802f919005f131a0b6204017c0039ae425005ef49a0bdc63417b4c502d800a05e77a60bcc94016bc0802f600d05e54a00bac62017ac66c2d701005ea01b0bd2034125403c2f43d105e761c0baa620125003c2f330e45e561c0bc8937178d2662f124b45e14960bbc6371774c662f018ac5df3138bb06211750c4024980785de49a0b5a03412400382eeb1005dc3200bb663416b00802ed00705d97a40bb093416ac06824780705d761f0bacc38175526c2ea18a05aa0146ba2f4c1745298223a5004464a00ba66351724c41a470c7848e00f0ba4f4417458702e824d85c8310691a31e123003c21f24d348918e091201c173de8821e24d05cb310691031e122003c21db1035ce3200b9c634d7346382e680705cc7a4086c934172cc81a438c7048700e0b94c3e1725871ae424d85c831b0862628170c6822db0c505b3020c6ac008171c6522e30c9c5bb18a8b6a3141714053286004e3550040b88f44170d8702dd0c505b201aca120118d500102e130e45c161c0b72314170006f284004e3530042b7e33416fc6502d881045be0088b7a0108d480102de30f05bb61c0b7433616e46682d580d6507008c6a200816e12662dba4c85b64968b6a92c16c00562d500a63500040b68f4416cd8702d90cd45b11988b6031493600242d7b0e45ae61c0b5a33716b06662d58c545aa18a0b4cc401691898a6a81304d501a0b46c4c1689898a6a01304d401a0b42c4c534c09826980d05a062629a404c13480682d4a4c04f902629a20401679e9826601314d0020299e04c169c08027b80d057e49a0aa8634532809826501004fa01a0b5064013d4098a6701014cf4a60b4e9401679e982bea5305a64980aa464c13cc098264010059b7a20b4ac3d165d2842c9a4f45a449a8b4693215752582c819085a231a8b4263214ecc402c50d0851a1a08b40335141063b1a78c50583021098e04010640242ca24d054f3200b1c63413c4098277810058101a0b3ef4416798702cea4f457c49b0ab292c1540c6c29d18805191a08a60335140c63b1a70c5059c021098a04013c006c27700d04180090b36f4415e12822cd24c45994980ab092c1538c842a199045393100a52341140863b1a68c504ed021082e0121661e902bba5304bf01a0b2ef44165987a2cab0e05944a10a9a6421508c8229c18805281a08b18329140463b1a60c504ec021082c012164de882bb310456a61c0a98942150528229ba4b05923210a4e34114006522c88c7634b18a09d604210540242a0193058619a0b000341641e882c7b0e058e4a10aea641155cc402930d0650119a8b1632916146511a50c504ea02108280121635e902c624d25013200b1663493fc638209810057f01a08240101629e882c4b0f458861c0ae86411558c402a58d0853f1a08b0e33616186522c28ca053618a09d2042161006c2c1bd104f16210b04c3816052842b999044bf3148aaa620152868429f0d045801948a6a314149408220980d457f01489fe0118d240102b8a4f04bc01a0afa94015f12982bf24d057d61c0af893614d0c402bd313057b320297604c151808025d80d057a7a20af2c3e15e18702bba4d85764988ad092c15d4c6c299188057219f0ae8336144866a2830ca44fe18ec68e31415cc06c25d00d04110090ae4c4052e408025c80d05313100ae2c4c15252982b8190056f18e09d004c12e00802b8b10057062009ce04c52dc0802b7b1014b6020096c03415b18802b7193056d026296a04012d40682b5b1305694a0296803415b1e902b5b1305684a00ad493012cc068ab4b1305694a60ad093452c806825900a15616260ac294c157d268ab231305644a60abc934159cc802b301014b101a0962028558de982b1a53055d4a0296004012c00502b230f055c4a60aca94052bc0502b0b10456461f0ac6c3815892842ad250156049b0a9063614f4c6a2908cd551119489fa31d8d1862827300d94ae01408200121585e982b025305594a009580401394068a5680a055f6208abcc3e15758702ae250855b4a08ab4940156526c2ac24b054731b0a78635155cc542900cd45561950a2032913f063b1a28c504e401b0aaa02a12ac05020780484aa01a0aa694052a408025480a05524a0295004012a00502a8253055449a094c04c1380068a5380a05537a20aa4c38154527c2a824d854f49a8a9c92c1524c622a698a854c3128a8e62014b466a2a58ca850f194c688314137c06c2a500a84a5014081c0121525880a5201004a401a2a9094c1520c982a398a14a3014094601c1515898a51013054602009440341515e882a230f854361c0a84936150526229e24b054031b0a7e336143866a2828c7634318a0a7c0361284068206804953d6260a7a94c14f1268a5000d04a00140a76940527c08024f80a053a4a0093a0401378068a4f00a053b61c0a7493614e525829a18d853231a8a6263414e0c5429b989451e19a8a6c32a14346531a10c504dd01b0a6a02a127005020600485343140a66f4814c9268a4d80d049b0140a6262814c189926b8c704990262934034100c02028cb1305306200a5e94814b4c8126b0c704dc02009300341008020297b10152e3200a5c634525c08024b80d04010080a5a934525806824b00a052b626292a04c1254068295313052c4a40a3a0405250068295bd1052a6210a52c38149127c29424d85274988a4092c147cc8429318d851e3100a38042149406c24980d05246202a46640148cc68a49010049201a0a44f485485898290a53052049a2922034124405028fa4d149001a09200281479268a4780d048f0142a3ac40147528028e24d051a6260a1834c9204638a47013040b01a0a32c4c9200638a4601304db0200814034146589828da52247f18e09b4040523406828d3d105196210a30c3d145d87028925045164988a2a9301441258287990850e3208a286361434c412420c7a47e18e09b2042144c06c20480d05126200a1634091f4638a45810040801a0a22c4c14412682850cd247c18e2914034101c050287a4d050919a2912034101805028731005081a0490631c522008020280d050d49a0a0e334521c06820200a050c7a20a166411428c402848d085081a08a0e314136008428325304860200a0cc40521408024280d05053264908340121008020000405056206906340920c668a41810048301a07fe0101411899a408d3248119a290204c12040681fe804050362648fe34c935c681a400cd047f02609ae04052000681fe00405047a20a06c42140987127f250650149b4a0093193f125827f190450131b0a0063113f0c4126b0d0a4ff19b48fc334135808427f80d847e01a07f601013f9881a3e8d0247d19a28f604011ec0681fd00414fd62609fa94c13f1269a3e0cd247c19428f403411e80501fc80414f87a609f094c13d1280a663d304cc4a609e694013c929827da5014f649a09e094c532928027d24d04e019a09f2f4413e187027ba5084ee4a009ec93613d4c7a27298804e319909bc3141368082a6d80a44d7008c68200813d1e88279b0e04f24a109e2941131528027824d84ef49a89dc93413b525827418c44ec31509d66251390c402710cf84df19b09d432a137462826e00d44e901509b202913580231a000204e862029ce340139c668a7325314ac4a029ca9341398c9825619004e531a09c8628538d880271a5004e249a09c20105299280a7024d04a632009c0634137cc50a4ea5014de49a093a6401378c6826e98a14da6262932c40136929824ca5004dc49a2918c4c136d88026d25004d949a09b003491e4020a3fb1314d762008fe94c135d28026b24d347901a48f20281341e9826625304c84a0095034c131d28026a98d44b031009a8335134c66424f8c5048e02089a4035102c052240804633f00409a2f441341870267a5084c54a009949361338c7a25698804a719b093c314123408224d00d440a01489000118cf8010266bd104cc61c0996942131528026524d84ac310099233e129866c24e8c5049901a891802911fc02319e80204c861c898ec38131926e262a4d84c44998986931130925a260a4b04bc31b897463512e0c6625f98ac4c0313896662112acc402550cdc4a519b094233512fc65625f0c9849c18a0930037124c06a25e80ac409014890c01f121002623f004633c004097893412ede8825d24d04b2310093631412e407c24580d4408014890a01d11ec02319d80204b8620094864c12dc68025b00404b57a40968c4c12cd26825919004b161f0960c3812bd28425725004ad49b095863612acc502518cd84a019a89220351228052203807447a008c67400812a9268254bd104a861c094e9361298c6c25298a04a41988946314125806a24480a440600ec6720081289e88250a4d04a0310091003510140522418046338004093ec38127926c24e98d849c3140936335123c06a24380a440400ec66e008123589824d31004994a00930934125cc9024b0d00479008092af441251884249a4d049231f092262012406842478c5048e7a2091ac421231284204a4d048b320891462012246842440d0448718a090401211e002024331004853260908c40120c69824101003fe01a0902f44120188423fa50847e49a08fa64111f0c4023d8d0447a18a08f204211e00681fc00a0475626289464c1128c682279931449320485c34c10b8098239bd31448320089c63491dc6812160cd047702008580341140c692178cd042f01a08ee94090a8068239bd3044d326088e64090a069821401304717a208ecc3d11bd27a23aa4d445549608d66421118c812330d0a41919508cc042106405423418d24261a648483409190668213013042402008c803411d1e88239b0e04544960898636112cc692390d0a42519b48463349060654239010842501b08460341060054238bd104604a088a692c908868520b8ca8422021082e02a11c1e9022fa53046731a482c340918c66920a0ca041602008c60341050050237bd1046e4a108da62890846852360ca042102108d802811ade8823530f446961c08d09421178c8223398a44523104840342904c63c210010841300f08ccf441099884232b0e04644a108ba6411058c6a23198a4451310483e042904803c21f18d241e1a0481c328107808020700a0462626287a64c10f4c682313d1046161f08c0c38117d26c22ba4b045e31b0878634917068522e8cda40d19508b8042117406c20680a845c49a08b694010ecc8022d18a245919408b2028116d880a1d190043931a08b4c4050e4c8021c98d0459620287034010e066822c3101437320086e6341161e9022ba50043631a4818328103005022ba4d143531a086a6281159268a1a18d043431408aa94050ccc8021998a04544a02864628907466820e80d045661f08aac38115126c229a4b04523150862628907066d2288ca841c01b08a202a1135280226253045049a089ef441139284225a50044d61c0898936112d2682243d304474a0088c9401128c6a219988240b18f081601e1125e8822430e0432310481431e102803c223b0e444661c088a9371111266221a4c4442496888292c10f8c6e21e18d443b319888062b10fcc4e21b1884431310481231e102403c21f24d240618e080c01c10f5e8821e24d0435310480a31e101403c21db10043a320087263490e063821c00704377a4086c93410d4c812020c7040400e0868c3e10cd87021924d8431314285af4c10b5298214a5004284a0084e94c10c1280a15a4d04254a6085e934106c0682173d1042d61c0858942108d280215a4d841d3100854042900c03c214bd1042861c084e9421099282212a4d842449a8846934108925820f18d44213128838620108065420d00d841f015480401e1079268a0ea4d041d31a0838628506d26820d98d041a3140832c4c502c6982058cd03fd00e0830c4c502866820181003fc00e0832f44106188420bb0e04114a0882c9361055262207a4b040e321081a6411050c6c206188041319b0812334100808420900d840000f07f601c1045880a040d0040819a07f401c5041898208253040f49a280e334101c6501fc807040e49a280c3341018650206b1014051a0080a3340ffc03820624d140419a0808328102de88205310840949a0810641101cc402030d084051a088083140ff80241fc004140362008069401009268200992040062007fe34c4ff80801ff00d03fd7a227f8c420ff12841fda4d23fa320c7f26200fe86821fc8c513f801a07f00280fd4c681da0c5137701a86ee01d0cd80101fa25003f331a07603140ebc6281d000d5376014866a0080fc52681d70c5037201aa6ea0290cd00101d68c5137401a87ee0290e7803a19980203d918e87583144dc006a1b800a43a100e86640084dd0c801fb98d03f149a07ae3350ea46281cd80d436f01486620080fbd2581fb18943ee19587d43250fd463a1fa0c6c3bc18a87503140f980561f080a836e01487e601d0d3c02619800203d419487d631d0e9c6281cc80d439701487c601d0cbc0101f924b03f131007aa31f0eec62a1d30c503f001586d80290e6003e1cb007434e009865c0080fbd2581e98cac3cb19487743150e946281ca80ac384014869a0130cb40101f730e03ed49807d892c0facc6c1e90cd83ca19a87923340ee46281c180d434c01487c401d0f680381a5004432c00407d492c0fa46541ca00ac38201487d00110f9c02019580203e661c07329360f952601f224b03e331b07903350d306521f10c743a418a07260360d240241f0a4b03e031587be6250f78c421ee98803d1015878e0290f7003e1ed806c3da00887700090e8c0101ec18d03d731a07aa6400f64c501ec30e03d749607ac6320f54c541ea18a43d331007a431e0edc6281c900a43d100f06ca01d0d1002219500203ce31a27a09350f34c681e818a83cf19507623144d9006a1b20074329004079c92d0f352581e618983cb310079431f0f2463c1db0c503c5015879001f0f1c03c1b1807434300986500080f19e901e298a03c419407220350d880521e180443c2008064e0080f10c501c800d536101486c001d0c980101e1a4d136019a06c03284d7c0681af80a03c231427820290f0403a1e000203bd314077e0354d780521af0074325004077c93c0ef0c681da0ca03bb31a077a9300ef12581dd98a83ba310076e32a0ed86501dc8c7837c014877001e0d7403a1a10044324004076e31c0ec52581db0c7135c00e86b80110c8c0109da98a03b5194075631c0ed12589d998a83b3195075431c0ec80529ad807435b00886440084eb92681d70cd03a919407626320ea06509ad00a43b000e86b40110c840101d7a4b03ae310075a32a0e986501d60c78358014871e01d4d6402219000203ab31387546260ea4c421d418803a718f874c31e0e946281c7007c37800e87480130e8c0241ab804431f004273ec400e7cc801ce18d137262006e46400e6cc681cd19003a231a273a6280e60c809b818d03a13140740c380e7d2581cf18d839631a073a62a0e3c6281a0804839c61c073692c0e68c6c1cc98d436c31a073062a0e5cc521cb18a039531007243290e4464a1ca0c6438e18a072601e0d000241c918a039149a27203340e406509ac18d138f31406b03340e3c6501c70c7138b62007166400e20c681c398d037a18a071a02a0e318701c5a4b038a31b070a6340e24c541bc8c50388496870e92c0e18c561c298a8384310070032b0dfc64e1c18c7c38218c86f83150de06281c0bd2038031406fe9344df86681bf0ca037d61e06f86280ded2641bd24b137931506f232a0de06381bab10037232006de6340d580681b718d037719486b43140d5406819f804837661c06ea92c0dd0c6c1b618d037031506b23140cf80241b9b0e037249606e26360db0c681b818a835818a067a0120dbd25a1b724b036d31586d862a0dacc4e1b5189436931086d06200d946561b18ca436219386ce31f0d986361ae8c5435718a06780120d94c501aa00a033900806c8c380d8cc501ae0c5035301406700120d892681b08cd036019406a40340d7c0201af30f035d31406b83340d4405019b804035b49906b492c0d64c541ac0ca835718e06a001c0d5925a1aaa4b035401586a60290d4804e1a88024350004069e9404cfc08019f80a034e4a0067a0400d0406899f00a034f61c069c9360d352581a398d434c31506966250d14c401a20cd834319a869432a0d086281a000d834901506780280d21e901a3a4d133b01a06760284d192801a3190034531426740280ce80381a218a1339014067201c0d0d26899c00d033801406846284cdc05019b807133d4a026829340cf4c801a098d0340314067ec380cf926c19e98d833c31406763350ce862819c80d833801a866e0084cd126819a0cd033119406603280cd803a190802033549606686200ccc6541970ca033218f06400080cc4c42198188032f18f865c31e0cb4628195007c32800e864e01b0cb00261958034324004863e0080ca8638194a4b032818e06460080c9cc5099300a032600e064a9300c9063819180a032231306426204c8063c190007831f008062e9400a98c419058d0620b194c35c31f83bc628905810420b014835c01f04c00260778020316626641434d882866b0d68ca631e18ec1dc314482809a10500d41ad014863c01d03b801018aa5002bd310853e620c8246831048ca61ac18fc1da3140af0c4214f18822851a0e41033586ac63f0760c50285020a41003506ac03e097804c0ec0040626c400aecc4214e98822021a0e40e33586a863f0758c50202020a40e03506a803e097004c0eb004063a6350ae8c4214e18832061a0c6343358a086530d48c7e0ea18a240c0410c6806a14100a41a900f825a01303a801017798a42b93108536620c8006831000cd6286194c35031f83a4628900010420001a850c02906a003e096004c0e9004063a9400ae0c4018e494031b4a7240c94c0c6928014d18803191a0c500335c8146530740c501a600f02560120c4d88017619042b6310852e62089f46830fe8cd61a518fc1ce31409f40820fe80d41a500f8254013039c01018830e0318498861e6370c24c6218b98a4316313856a6210a58c411828cde2fc19b43f83358c546530d20c7e0e618a060a0370bf006c0fe00d4315014834801f04a402607300202e831a86166290ad0c4214a988227a1a0c4f03358c046530d18c7e0e518a04f404109e006a18080a41a300f8250013039401018a30e031349606246370ba4c561599884294310462233787e866b13c8cae277194c34431f839062818880dc1fa01a84f202b09dc0520d1007c12700981c80080c4187017398dc2d431a85646210a4cc4113b0cde23019ac34231f838c62813b00dc23001a834201f0498026071802030f7a2061cc430c3587818630e030b4a105cc6430b94c8416999042d2320056262089d46871178d0630a19bc33e3358bfc65317a8ca219d18fc33831d838862813a810c22f0208614037067c06a17f80a42f5014033a01f067003a092804c0e20040612c380c20c6d13a0cde22e19ac60e31d8c186390708c5027401b845c0350c1c03a183007012400981c20080c15e88182310c27a6210606c3c0c09870180a5082e432185a26410c00c6e0cf98d42ff31485606210a48c411398d0e22d1a085fc337048c66a17e8ca619b18fc1c031409c40840cc807812200905f8c380bed26e17d24c42f949685f092c0b8c66e1680cd42f719585ec3270bd463a1578c5429118a44e403788b006a17a00ae19a009c1be0084bcd88017725002f349a057f2504bc1e9c97931042f04a705da9400bc926c15118822651a6e3e43418bc466b0f90ca618018ec1bc314099409a8f901042f101a83e4029060003a06f00202bf92805d89400ab8c410cb8d371f11a0c3e232985fc63b06e8c50197026a3e204107c40520bf80740dd00405e0f440ba5298177a4d02ad31043de34d86586831338cd71f0194c2fc31d83706280f7813419602084ce03547c00520bf00740dc00405dcf450bb5e8817630e02eb4a185d493e0ba526c17424d42e749605cc62b0b94c5415618822e21a1c32a341899866f1310cd62e4195c5c632a87b86530c08c7e17d18ec1b63140b880860ca810426601b84c40350b9005617180a81ee014830201f05f403a090804c0db00405c49344b8588297031002d84a005c29360b8126816f98d82ab310459c34dc7b468316f0cd61ed194c1b43140b3809a8f681042de01a83da029036801096eb1042d74a005ba9360b70c6e16d98d82a031063d83418b6866f16c8cd61ec194c2f431f83646288f601042da01b85b203507b00520bd007c12000981b20080b6187216bb0e02d649b85aa9320b5125816998ac2d231505546208b3466f0c88cd62d1195c5a032a87ac6530bc8c7e0d818a059a037064406a16880ac2d001503d602905e403e08f804c0d8004059f2500b39e88166a4d02a9310059834a0b2c6838f50cd61ea194c1ae314047802416518d225e1a0c3d23358b2463b1630c720d618a04bc04107a406a16480742c600e023a013035801016524d225d1a0e3d0335879c65306a8c5025d020a3d0035079c05208e004c0d50040592c404b20c828f399002c831a83ce6340b1cc4112e0d371e61a0c3cc335046c63b06a0c511e402003c8034046802416324d12c519a858a3290b1062a1618c5225b020e3ca0358794052161004e0d3004056e9348b046838f18cd61e3194c1a43140b040828f180d41e30148232013034801095dbd302c062a057694c0ad928015719302bf624857cc480ad528015318d31e21a0c57a33587886530bb8c760d118a23c40410af406a0f100a417700e81a20080af1e8815db0e02ba4a105669400ae526c15c19082ad31b43c0341896466b8f08ca617618ec1a0314078008212c80d51e101482ec01d034001015bb0f02b661c856ac380ad126e159a4d82b249605586360aa8c6815898aa25819bc4363358ac06571578caa1df194c2ea31d833c62812c00dc21b01a856002b0abc0540ef80a417500e8230013033c0101513d102ae61c255a9360ab4c6c15618a21741a0c4ae335c7786530ef0c760ce18a02e8041095c06a8ef00a41de00e819c0080aad87215030e02aa314455233785c866b8ee8ca61dd18ec19a3140aa406e0b900d51dd01483ba01d045c02606680212a849a05506340a64c5112a0d062a719ae3b8329877063b0660c50254020854e03547700520ee00740cc004054cc384a9526c15298d829831445483378a8c66b8ed8ca61db18ec1963140a9006e15180d51db01483b601d0458026065802129d620054494a0a74c8014b98d22531a0e3b4335876863b0650c50253020a3b4035076803a06500202a149f854093e0a58c698ec8cd629f194c3b231d83246288ec80d429f01483b201d0454026064802029e61c053a92c0a70c6c14a18d029b3154534337875c66b1288cae250194e3b031d832062814d00dc1d701a84a202b09400528ec007411400981900080a6526614c24c8297496852c92c0a54c5614a18a8293310449e32b88506531490c7e29118f43ac31d831c62812780ac214014852401f0a4403c0eb0074113009818e0084a35eb09423d3028d4ac050894c09fd2809443d392837a6051094e0a0d29813f250026432684c06490a40c6a12a98802491a6e3aa3410a3c66b0ea8ca60c618a02a401e04100249463d392027a6051894e080929813ea50019732684a6620044869b8ea0d061d4194c18a314054403c081804828e928051af440a31870145a53827b4a605149420a25280943a4d928149a04e064109b4c7a13198d425f31884a462009386821240cd71d3194c188314054003c08100482887a204f294c0a1d284900250028649a032c641099cc6a12898821d01a68222341092c66b8e90ca60c318a029e01e0404024142bd1028461c8506c380a0928413ba50028149b04de63709b0c6612c98842503100500343873c6821268cdc11019ae3a232985c463f0610c5014e00f020001209fde8a13f3d1027d61c04f894309ed28413d25041fa4a004f293609e126a13ba4d027649604dc6430654c8213598fc26631b84c46350978c6213a98ac27431284b0621093cc401260d0c10f1a08494337091c66a1398cac272195439c32985c063f0608c50271015029a01e03fc024938313126f62004e094c09bd28013724d026a32424daf5849b1e98136b16026c62604d6c4009a92b0130a53126932004d263409a06380a500a11ef62624cec4007bd298133a50026649a029201c09964a01323d1126362104c6942098926813098f8257310639a33587346530b70c760c018a01fc01209824a092fbd3825f62704bcc404974c8012e98d31cc1a0c398335097063a12d8c720bf18a04b5254478189892cb1001e04a604b294009612680ba1930257320029001c0959e9412abd1025462504a6c3849492848eba50125149b24a09340948c840eb990025131b04a0634093cc501230cd71cb194c39631d82f862807e804924e626249ac400939298126a50024c49a63a0c584741898925b1021d04ac03a094c092d28012524d00fc00844932500925e89924313b1cf6262490c42473d881124253a1cf4a60490942073d280123a4d0246310428e31e051c03c91d3d392397a6047494e08e529811a250022a326844c6490914c6a10b98802121a6e394341091066b0e50ca60bd18a048603608cd28012118dc24131a84806330874c4210b18831c91a0847e33708f866b0e48ca616d18fc17831408f406c11e3d1423b7a20474c3908e587011c25082314a0046e93608d8c7e11498dc22531984386210854c4011a8d0c21019b841e335c7206530b60c7e0bb18a0468c3908cd87011924dc23149b046092c08a0c6e0c898d4224319845e62b08b8c4a10d9884214310041c337043866a1168cac22c195438e32985ac63f05d0c5022b9280454f4448a5884114a50822849a044663e0868c401138d2820d1a0e38c33587186530b40c760b918a044d2504895e9c112b138224620044694e4888c8011118d31c51a0c38a335088463a1100c720b818a043ef490879e9010ebd1121c6210438942086d26810d1908172320638833587106530b38c760b718a0432c3f086187c10bb0e421661c242a9360854c6c10a18a020c19be386329870c63b05b0c502139280424f44484589c908310920f620042294e0841284107a50020e49a041a6410830c410b30c782077a6040494c07f52800f899341da31003a834d07086820868ca60b518a0374040051003c0fe250020b31a84146330788c420ec98801c11a0841233504306530b28c7e0b418a0372040050c03c1043d1020761c040c94207e928010024d81f031b83c26210760c401028d0f1c01a083a4337074466a0858ca616418fc166314050803c1023d142037a20404c3808052840fd250020049b03fe63f07bcc6e0f018841d731003fc343074066e0e78cd41c0194c2c631f82c86280a080781fd61c83f8c3807ed26e0fd24d81f949983f093107dd25a0fb24b01ee31b83d663507a4c660fa98ac1f431383be6210758c400e70cdc1c719a83e632b04286530b10c7e0b118a028001e07ca4a00f8bd101f062103de94207b92680ef18801cd1a0837e33504246530af8c760b018a037003404e803c09c80701ed7a283d8f4407ad2680ee98801ea1a1837c33504206530af0c7e0af18a036e03404e003c0f4b1001e832003ce634073069a0de8d0410719a83cc31d07946390570c501b602003c801c078de900f13d101e162103c0942077d2680ef19081dd320038834106f066a0830ca615d18ec15a31406d406809b80701dc61f83b6c3e07698720ecb0e01d849b03ae6360758c500e58cdc1c319a8376329041463b0560c501b401403ab2500751e880e9b13b1c062603a4c4207458800e825081cf4a0039c9340734c820e618f41cb310428c31e06cc06809b00781ca7a28392f4407218840e3a4d01c6321838a63f0710c420e198801b201a026a01e0709e8a0e0bd131c0621038094204292680df990c1be320837a63f06f0c420dd988313418f026801e06e98720dcb0e01b819b836e33506d86660da8c541b418a036603706c806b0ae004e0ab004235525806a98b00d2b1301974ac036293c05fccb00a88161144026028803406918980d825041af49f030c92c06b8c820d698f817731022ca34d06b06820b28cd415718ec154314450c0980a180d00fb009035725006a9e880d4b1381a26260350c42069d2920cb250818349602fc64205d8c400b18d341711a0a2c8335055863b0548c501a6027028204c053c0840a7010114201a01f40120695e8a0d23d101a36218344c4206858700cc250c1954a1032694106452800c824fc1a049b833e93606792620c524b4182496030264305f4c840bc990419d31b833863605d4c400b80d0c16b1a08336337066866c0b10cd415b19582b231f055463b0540c5014d0210332036050006807c8048198620031e94844fc08009f80d01977a2232cc4206592840caa4d01743100329250064d8800c4a4b0173310032434a45846820b08cd415a19482a831d829c62889f010013e01a01f001206452680b918801907a6031ec5805f12b08c7193018e320031a31c05300b089e813013d0200319254462deb00c5b16018a620031294c44f008009e00d01887a6830ef4a0619e888c2b1391846262306c42061529c0c225301834a1030493405ecc840bc19041691a0a2c033505806520a98c760a618a029604244ec06809d80a00f70090302c4044e808009d00d018092802fef4445f98840bf250817d49a02f863d05ecc400b70d0515f19a82be32982946280a4810913901a027202803d80240bd494017962002f092c45786820af0cd415818ec14831444e008009c00d00f500902eef4445d98840bb250817549a02e864205ccc820b919001671a0a2ba33505746530518c50148021226e03404dc05007a00491637ac22e2f4c058d8b00b8b13017062002de95405b8c990a28c70147026226c04004d8068079004016d92822d8f4e05b189c0b5b10016a4a502d292c05a0c9c0b39880166027226a04004d40680b2c9401647a702c6c4e05898800b0a53416049602be64e0578c9a0ae988015c1a0426431e84c46380a3013913402001e6034056de980ad256113302602660400565e980ac19631321a6426434044c809809901000f100802af2504559e9c0ab313815562042a894d854d2580aa1934153310428a34ec4c46810988cd0145027226204004c4068078004015292802a2f44454189c8a0b13114f621229cc40054129c0a0a53014f4a1029c94005352680a618f414b310029434a05246840a40c50147020a28c03505180520a280460a20040288f45050de880a131081414a1028093404fcc8609f190413d31f827862104ecc4009d0d0c1391a1027034104dc62809b010c135020826803503cc052099807c13200982620118284010897496012e62c0254c4c0448cb0886993010d31a4206358040c0b0094b1301304a0822a92c4430c9808618d20fb19501f602a04be4a00973d1012d627024ec4c04b188408a24b01113210220640442cc690958d3a1011a1420034083e86540958138101021020004003e80540953d141297a20250c43049d88409330e01214a1823e941047527e092a4dc124498823092d044d258087990810e32002466360428c6907f8d0a12219b41f232a03fc08409100d80f90150242c404424c8008498d20fe1a641ec32803f809807b00a0120928023ec40045d258884190010831a423c34e83d465408f01380f5015023af4c447129808e2501107326020e640046cc5108d0ca011a0140233254046188008ba531106320020c63483d065007a00a01167a5022af44445188408a250811349a220a6340414c5107e8d080fd0210224f44444588488831001114a10220940043d26808724d010d7a28218f44042d88408524d01093218210641041cc7e083188410531041e631e03cc03c08249401037a22204c4e440588488031001024a70202942040128007fa4d00fe32081fa62003f008507900780fb92821f4f4e03e989c07cb1000f84a681ee92c03d8c9c07a99340f431021e634003cc66807901380f100f01e001c43ad88007599000e731a01ba341032862806281050b501a816a01d028001007318d00ef19481dc327034462a0648c510b401a81da02902d003a055004c09f00401d8c3803ad25807518d80e431a01d262a03706560680c540c818a01d003702c806a06180ac0c2014a16601d02a402604f00200e749681cc92c0394c5607218a80e331001b632b036065206b0c9c0e218f81c2319033c62a0638c500c10158174029038003e06f80780b100e8150013027401006f3d100dd61c21b89360370c6c06d98a00ce18a018003542c005205800740a50088138008036987206cb0e00d8314019a314035c06e85780a40af00e8148013026c01006b24d10d519a01aa32802fc08285700d40ae01481a8011034c02004d00200d261e01a2c38434126c06818d80cf314019c336033466805b80d50ad014815a01d028c02204c80200cc4998196932032925a064a4b10c8315019032a031c63805f00ac0b6014a15801d02b002204c00200c67a2018ac38431128485925010c349b21849340310c8405919000c331b01846340304c500600cd40bf198817c314028802405eb0e40bc61c217693602ecc6c05d18a00b919b817033302dc62a05b0c500b561c8168c3802cd26c05918d80b1314016033702bc66a0570ccc0ad18a815831402ac05005080480aa7a22152c4202a528405424d00a7320814c62002946840520d040a318a0144042428406805080a00a0496813e92c4278c5404f0ca809d18e013802b026c05204d009c0990048130008424de98049a53008e4a0010664d01d8c4203718820681a6e0a034181406530210c7e01d18a00d004d414008202800a404200f80560130074010046a50009731a812c63301d4c42036988304f1a0c12a335813c6530208c7e01c18a209e041025406a02780a404100f8054013007001004a3d1009361c0124942022d280048a4d8090321810463701d0c42036188208f1a1c09a341819866f0328cd704e194c08031f806c628047810c04d02080cc037019406a82700a404000f8052013006c01004730e408d61c0118937022d26c04524b008131b80fa63501ecc6604498ac08831280e662101acc410320cde05619ac10e32b82186550260ca603f18fc034314019006e02b00d4087015810c02a013005201f807c028009803400802164a204249400837a22104c420209284040a4d0072310410034f80f469b0308d0e0601a0e096335812c65301b8c7e03618ec032314020009e01e813406102180c0041412c06a02580a403700f806c01d009c02600c802007f7a280fcf4401f5268038988207c1a1c076341c12866b0250ca603518fc03031401f008601d810504a01a809402900d403e013004c01800400f6c4041e8c8003d18d205f1a6e092341812466b03c8c7607818e402e314017c09a824810404901a80f201d01e0038012804c01700400eef4801d9e8a03abd1107462100e894201cd268039190807132040bc343814c6838240cd6048194c06831d805862802f010c053020a090035012005201a0074024009802c00801c187e037b0f806e61c80dac3841b126c03618d806b31440ba337814866b8238ca604718ec02a314017406e02900d5047014808e01d008c02600a802006a92880d325001a1e88833b13904d62620ccc424195880033a53804d4a600cc942019528003224d0063327807a64d0188c96030990c06032080be63d0178c4202e988005c1a7804434d016c68602d0d0704619ac08c32980cc63f00a0c5002d00f003e0120165e8a02c3d1105762100ae942015926802a990c03b32080a863f014cc4202918800511a18042341c11466b0228ca603218fc0263140141e8a027bd1004e621009a9420131268025990c04a320809263f0120c4202398800461a1808a341011066a0100ca603118fc024314010c068016007804292880832504101e9c020313803f620007c94f00f529c01e253403b4a6007494b00e525a01c24b0037327806c64e00d4c9a01a18800331a7806434d40c46820188cd4030195805e31f00b863b0088c5002d027205804000b006800f004802b928805525040a5e9c014b138028620004e94f009929a012a52c024496804692c0088c9c01099310203200040634807c69d00f0ca801f027003c02a007587200e30e101b49b00366360068c5000c8cdc01819a802e333005862a00a8c5001401b8026035404805200900740110098020008003de8a0073d1100d621001a9420031268005990c00a320801263f0020c4200398820061a1c00a341c01066b0020ca600318fc0023140018086002810500401a8008029000c03e001004c001004000003f 20 6 13 12 2 7
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x1460998930012617ba01dbda3135ec98a2f1465178a92cbbb18a5dda4b2ed463972e92cb8f0085c724b2e2c629716630b881985c20cc2dd0c51688628b3d3145999882c98c4164a626b113105889882c38651606334afe00857f0cc2be4c515d8628ae218e56f0072b7926158e934aab49a5470c769ec0514d231ca661945300ca2978c614b8028a5801a51e0c728b803945c328a2c31451000d28106513f66289e5014ceea4c27680213ac92c9c63154e300a671801138c3289c10084df0cd26e465136c3289b33124d918a26bc02135c6249aa4964d400766a003934c6289a51924d11892670c513329309973184c9804263d2613146309893124c224c2608c6130202898049a4bfa4b25f46552fa63097c3124bc0c625d8c612c293095700e4a8189250d26126463092a3144918c9248002123c63491a49648b989645cc4122e01a91731448b18d245463922a62090d00e4860c6a42c62921601090201448018823c06291e00088f000e467188231c01118e3188a918e4531892268c5112e930894192448a4b21e926b0ec92c87661c438a4b21c0c810dec3886d496c3624b21b00570d892c86b1954358ca21acc4d0d462086a61c43498d61a4c410d233686919ac348c521a52590d092c867194c31a4f2184c530be93c85e31042e188216c6810ae32885731e42b30e21412630a092c850194427b0e2138c6909ac3884c01ac260022131871092c3884718ec238c7211c03b08ec38845310422b0e210c66d086334843008c2198f210587104a620825194c128c52094c6904494081d32040e990206d28103292c81631540b18d2054c6d02494081131ac08250203d26b01cc3880a49640530e201c05300e628805314c0230e200c651000c387fd4963fe98c9ff4c40ffa01c7f961c3fbb0e1fd4c40fea92d7f44963fa1881fd064efe831f7f418abfa0c51fd003efe8c3c7f318e3f9a4f1fb9260fdc93c7ec18e3f60c71fad278fd492c7e43103f098a1f7d280fb69367d849abeab0f1f51278fa693c7cf31e3e718a1f30c78f9431c7c94963e30c95f18628f8c6307c03143dea4b1eec03af766267ba3103dc18d1ec8c50f5492c7a93153d498d1e9cc52f4c01d7a64993d28075e94c64f480297a03193cf8c75e6cc60f300297971993cb0045e4d264f2292c7914a03c28ca1e14050f0ac3877a194bbd30e1dcd258ee4c38770194bb80c51dc0024ee0c3876f18a3b798a1db0c50ece93475d49a3ad2501d5d268eae6347563143ab18a1d45278e9a31c74b18e3a524d1d20c68e8e62874731a3a2b0e1d05870e7a93673d49a39e0cd1cf0c50e7693473931a39ba4f1cd8c50e5a62872b61c3929881c94c68e3001c71800e38ba501c21280e0a3287050143828ca5c00650e0002870049637f24d1bf4038dfa01e6f6194b7a00a9bd0638de663c6f2498378a4c5bc0650ddcc386e9496374b0e1ba0c40dd092d6e74963738cadb9c62adce3146e7496b7324b1b98628dcc0136e631437218a1b80c52dbe33c6de18e36eb0e1b6d878db46346d91a036c8041b65870db09326d849636c1881b60634db00286d561e36924f1b41278d9c31c6ce49e3668ca1b21268d8cc386c349b361a4b1b0c654d86c386bf49b35fa4b1afc654d7e6346be31435f24d1af4668d7a6286bc49a35ca4d9ae1878d6ac3c6b318e35998d1ac9278d626286a849635398a9a9cc4ad4a01e6a561c3519881a8d264d4492c6a249935024b1a80c40d4002869831e34b30e1a4d258d2664069131a3488c71a44038d2262868d4a03418ca5a04652cfe32967e61e33e00719f0c6acee31c67531e33a18819c8c40ce092c66f49633724c19ad262cd462966a194b3524b19a4050cce64066600e33330e1995278cc832966249e32fb0e196d870cb293665919ab2c8c51965278cb0629656314329b0e1948c52ca493c65161e328190193d260c98c3864a194b250ca191d278c8c9346464a0321a4d5900c54c8032863f61c31f24b18f8654c7c32963e61c31e24c98f0652c78c3c63a49e31cb1018e1258c6a92c63249a31818a18bd258c5c62862c19ab14a4f18a1260c5062862661e312a4d1895260c486306233133111881888c50c2492c6113153088ca5844c48c2063260f312b07989183c63ac1ec3860c3103060c7182c63ac1493260849630418a9820c50c1031d60849830398c181c068c080286000142fea4c17f1870bf292c5f93142fc24d17dcc60bec93c5f549a2f924d17c4c50bdc0345e84982f380a179d262bcc32a5e60152f300a1798c78bca6285e461c2f124d9789878bc26405e018e2f024f177d268bb89345db61e2eca4c9755258baa6205d51952e11881700010b7c0355bd49e2de24b16e0052b706325b600eadb0ca16c8054b5e3285ad61e2d624c96ad258b560345a661e2d218c1680c80b36c3859a31aacd24f1661268b1c63458e01a2c718a1628650b1402858a61c2c324b1618c62b0c62058661e2c018d15ed260af23285753202b681015b4c80ad694056931a2b298d157c068abec3855b4992ada4b156d880ab431c5573202ab00a1549278a9e62454f3202a400d1518068a8a9305441942a00ca14fd280a7a62453a61e299a4d14bcc68a5a93c52b49829530f14a4638a5093452461e290a501485268a3a63451c61e28da4f1469268a3263451901a28cb101461260a30c3851631b28b24f1451260a1e62450e3182818c71404050a009404fd19a27b30e13bd2589de6314ef3122770d013b06689d86344eb00e27524d13a0c809cc6404e5314272a4d138cc689c46284e231427018a13792689b49344d700826524c13252629909304c8314a640ca532064c9900294c861c26324b131866498c3284c501426298a53106529880294c461c26124d93092689840294c21a0260b0f130187097e9364bf19b25f80452fc02097ec3c4be49e25f0c912f8668978c384bb49925da4b12ec64c9769344ba49a25c24d12dc68096cc3c4b43142598cd12c926495e92c4af320256a4c92b125895862a4ac312a5618812b063495893c4ab314253b0e129925894c6324a631825318a9298c4a94c6204a649a2529901290638948c384a249925124b12892809426284a149624e98a9274c4a93a62049d61e24e18a127126893293449819a24c18a125cc7892ac3849449624a0c9925126892633449361e2492501248c5092462849131424818f123926890c93048549a242010120d8708fe93647f498a3fa4b11fcc4a8fe62447f01523fa4d11f92808fa62847d49a23e25011ecc508f693447a31423d30e11e4c6c8f203547900423c98d11dcc688e203447161c23718d51b8c408dcc3846d31aa3698811b52788d8c3c46831a23100d11898788be62845f31422f30e1131260890932447498a23a4c111cc5288e63c446314222a4b1110c54888629444620221a4f110d87088493544201522130f1104c8088093c43f61c21ea4c90f526287a92c43d49a21d24d10e587886e62843649921924b10c8c4a86462043231a215b0e109125884803642432021118d108863884401c42231a21018a1074c5083693041818e20b250104187081493140a496205189902864c8149344094a020418a1020c5080e934406314202a4d100d26880493440049a1ff8100ffd8707f89363fc4961fe0ca8ff064a7f802a3fc49a1fd9900fe8c507f4c383f949b1fc98a0fe406a7f20083f900e9fb8074fb92587d23293e918a1f49880fa003e7d001d3e80049f40020fa063a7cc9303e30089f024b0f786507b80343dc4961ed9880f6c64a7b63143db0071ed98c0f500207a46343d13149e70c78f3925879a01d3cd4961e61898f312587946203ca18e1e4a4b0f20c407900113c80081e430f0f18c507840283c218e1e080a4ef8c6077a0103b918d1db8c50edc02476e31c3ac3101d58c78eac03a7563263a918c9d48044ea525874e3143a73131d31880e98c4874a6263a43101d20c64e9062874892c3973101cb8cd0e5465072a0103953141c88c70e3cc4a71001e3884961c31880e1925870a92c3831951c18040e0d87870262837f4981be9898de4c406f231e37918a1bc9890dc0c4a6de62436f18e9b7a4b0db4c406da31c36c18e9b5a4b0da4c546d26283694981b40cd0d9cc606cc92c3643131b21880d90c506c26283604981af0c70d74c4c6b062035818f1ac0c64d606286b001d3564961aa0070d4d2606a40283523131a89880d44c4869cc3c34831a1a318a0d0525867a62a33d31299e9880cf403467ac3c33c31419e18d0cec63867631c33a31419c8c70ce06326620113313101978c50cbcc4065c62432d3101960078cb0c4065231a32918a1948048ca463864e6243250081920c68c8062864001232000419030e0c6c05263201d3177a21890cd4c4805261cf4430d49618630e0c20c6e6106353083101840c7cc2125860e32b3071949838c54c1c62860e0133073149820ca4c11e8860692c3027a218030f0c0187060092c3007a217f24f0bf92585fcf442fc18e97d8074bede885f49422fa61c17c8c9cbe5e885f0c3d2f861c17c2508be12585f0f442f731a17b8d08bdc6805ee0112f700817bb0e0bd926e5ec92c2f631b97b18c4bd8c425ec6202f618f97b0c68bd80565ecf442f561e97ab0e0bd52845ea92c2f519497a8c74bd52805e692c2f049a177a4d4bb80525dcf442eb014975b0e0ba98705d2f442e849f17424f0ba1e885cc92c2e64a017298a0b95e885c89352e44961720ca8b9063a5c831c2e44a017124d4b84c545c26282e062096f2504b792805bc6362de49a16e98a8b712685b69362da49b16ca4d4b652685b262a2d901496ca4dcb6126a5b062b2d831516c00acb600525b0c382d761c96b30e0b580525acc392d561c16aa4c8b55e885a8c392d361c169a4b0b4c0565a6f442d261f16930e0b48c525a46282d219496930e4b458705a29332d1496968a4b0b446565a231d2d118e16880acb45e8859cc382ce49f16724c8b3925859c62a2ce19516700a8b3926859a9342cc6201649900b252685909352c649a16324b0b1866a58c3342c649a1628ca0b14c50588c402c34a116124d8afd89057c6342b901a95c2520add27a56c93c2b649895b00a4ad9e8856892c2b432115a30e0acd8705646362b261e15898a0ac58705609312b04961580ca8ac06385606282ae49615698c8ab4c5455a6292ad3101568078ab4c5055892d2ab3159559898aacc4055601f2ab00f15598a0aa8c6854ac382a431b15218a0a88c545420292a149f15018d0a6cc5053402929a49614c98a8a6405653202929931f14c18cca5cc6452e62529700e94bb0e0a54c4052a03729549914a24b0a5187c526c3829349f149a4c0a4d25852663629318e949a4c8a492585246332923159491894a48c4252462029200f94930e0a2925851492c28719494224b0a0de88504c382824961412500a0526c4fe93127f31493f8ca49fde884f8c3827c49613e3d109ed8704f4c3827961c13c24b49e12584f03372787a213ba5309d92804ecf4427532113a99009d4c684ea31d27518e13a80709d52984e89402747a2139a4d49cd2584e631d273015139bd109c92584e431d27200e93924d09c12804de93426f62613631009b12804d693426b62613531009a92684d494c2694a0134a4d09a4c984d293426731a132a4d0991e884c6c3826349f131a4d898d26a4c692c2633151318ca898c0544c694026249a1310c70988c804c2f4425f62112fbd109798844bc93425e62012ebd109712844b893425c19492e0c509712804b6f4825949a12cb120960c504b063425731a12a98d094cc504a4c3825149612898d8944c544a2c3e25061c12824f89412584a063625031a92818a8940c524a06282503101280c7894003c4a093424e4a0126a4d093526849693424961c12424d892126a49092c24831292400a8920c5048ec382424a0120807090405447832923a01511d3d108e587047292c23961c11c24b08e189846e63423718e11ba5008d926c46a93123531491a8ca48d405446a93723449891a18ac8d0c5246862723419591a0ca48d0054468f4423361c119b0e48c987046492d23249611918cc8c866e464c3923161c118bd108c187c460c382304a111830e48bd87045e63622f18e9178c708bc03845ef4422e61f11730e08b928445c62922e61c916b0e08b526e45a93322d496916a4b08b465645a32722d18e91680d08b1268454f4422961c114a4f88a526c45293522949611498a88a46544529342287a2112b10889587044a63622519b112a500891268448f44223621111a4d088d880444f442214a1110a4d0884c8444232922118a110a50088128443ec3d21c61e10e30e087126c43892c21c31510e0ca887189043662821b31a10d30e0864c6c43202a21761c10b24b0858c6c42c62a21649990aa4c885525a42a92c21531590a98a8854c4042a31f21518f10a80d08512804249342117a210830e08412844209362107a2107b0e083d28441e93620f49a907a4d083d25841e62520f195107a4d0838c6841a62820d00e105bd1081d28040cf4420261c10124b0809870402c4c20031a1000c708012803fe9301fe4998fea4c47f52603fa6291fd3138fe8ca47f5e883f8c381fc61c8fdb0e07ed2583f66331fb19b8fd98a47e8c503f43291fa1940fd18a47e46523f2f441f84a10fc30e47dd8703ee9361f749a0fba4cc7dcc4e3ee3291f77a20fb30f47d98783ecc381f64a10fb24b07d9e883eac421f53210fa99007d463a3ea31c1f57a20fa30f47d18783e8c381f44a10fa24f87d12783e892c1f43148fa18947d12683e0f441ef61c0f7a4f87bd2783de9361ef49a8f7a4c47bd2583de62a1ef6208f6a4d87b4c6c3dac391ec61c0f624cc7b12643d892d1ec4960f618ac7b06563d89341eb61c0f518d87a926a3d09341e84960f4310079d2683cc3351e61948f30c507992683ca3351e518a0f28d047918903c6c3c1e061c0f024d87812623c092c1e03150f018a077cc503bc9341dd31a0eeb0e077126c3b86361dc19a8ee24f87686523b4c381d94960ec98d87658703b092c1d831b0ec18a87612663ae9321d74968eba4b075cc663ae62b1d73150eb989c75cc4a3ae6211d73100eb8c7c75c0683acf441d261c0e925087492683a2f441d061c0e8250874126c3a0f441cf61c0e7a4d873d26a39e9341cf4988e7a4b073c65439e9341ce6200e69900734c6839a01c1cd49a0e618d0730c503980341cb19b0e500d8728068394f441c961c0e4b0e47218703909371c84998e424b472125839062b1c83138e424d071d88038c6401c631a0e30070719e9038a9341c561f0e230e071126c3886281c431a8e13d107058703829361c17a20df98d06f803837cf481bd3200deb0f86f18703786361bc1948dd0c9c6e8052374f441b961c0dcb0e46e18703700371b81940db80446dc02036ec3c1b661c0db0cd86d866836c9331b54990daa4b46d525836af441b461c0da0cd46d06623683141b461c8d9b0e06cc66e3663331b318a8d98c506cd2603586401a84a00d3a4c069987a34a9351a54990d298d4694c6434a3351a57a20d1b0e068d27a3460421a37a20d124c4689260344f481a17a20d030f46818703409421a07a20cf990867c63a33ef4419d61c0cea508675e9033893419c31a0ce3d1066d87a336c3819b19b0cd8ca466c65033603619b7a20cd30e066928433432919a0148cd24d065d87032c9361963200cabd1065187c328c3819449b0ca24c4650c6c32833619401b0ca310064d880320c4018f6200c7193063409831af4818b6260c5a4c062d29831493418a3200c4010062128030cc3e18561c0c2a508615e9830894c1846208c1b0f860d8703069421834a08c1a50060d26c30692c1833150c18ca860c05430693417f7a20bf30e05f927c2fc93617e49a8bf24b05f8c542fc62517e1950bf00a85f98802fa64c17c3140be01005ede882f4c3e17a61c0bd24d85e92622f463617a19b0bd00d85e92982f293417961c0bb24d85d92582ec62a1763128bb0ca85d80542ec6281757a40ba24d05d0c502e6c401716200b818d05c12682de94816d7a20b631085b18702d893616c4988b618d85b006c2d8c4016b31a0b5bd205a92982d493416a49a0b4a4d05a12802ce9341674a40b23d1058d8842c6c3d16361c0b1a4c458d2602c663616301b0b1b1005898982c293416149a0b0310057d2682bcf4415d3208ae98805746842ba34115d18a0aeb10056d8802b2f441566210ab30e0558c6c2ac63115601b0ab31005552982a89341544a00a8a4d0541e8829ec3814f4a10a7a4d853cc7a29ef4414e61c0a7250853928229c93614e49a8a724d053925829c62a14e3128a70ca853805429cc4014d19a0a69930530c6829862814c4a00a5a4d052c02029663414a3140a518d0524c502929341486200a3a50051d26828e0341474a00a324d0518c6a2883351441990a200d4511e88286c381434a10a198f450de88284c381424a10a124d850867c284c3914161c0a0a4dc50526c2829331414988a0a4b45052582826271411958a08c985040562829341407a209fa4d04fc07c27ec4013e1a009f00404f9e9027ac4c13d49a09e99004f587c278c3813c4a109e25004f126c27863613c31409e24d04ede88274c3813a49b09d18d84e8c5027433113a18a09d3d104e526827262013961c09c24d84e0c6c27062813819a89c31004dd28026e93413732409b8d004dde8826cc4213649a09b18f84d8c4026c34213618a09b3d104d588426a94213532089a98804d468426a34113518a09ab1004d0c98268c401331a609981004cde88264c421324a109924d04c8c822646201321a08990c504c80842640341324a009630f44a926a254f4412861c09401084a1e8824ef481267a2092a508494c5024a0281257a209230f44918702489421243148923d1048d870246942123314891bd1048187c240c3812049b09018d848006c24093411f62008eb100471880236f4811949a08c30f845187022893611449608a18a84500542289341127a2088a50844587022093611049a08818d4435e88218c3810c61c885b0e042d26e21693310b498885a4b442d25821662b10b313885a4d0429e882129341096200841900420c6821001c1087a4083a4d041cc8020ec3e10661c08324d8418c5020c94010349a0813d1040587020294210149b0808108405e88200c381004a1080250440126c20093510049a08024b0400c4a20032a10001508024d03fcc681fc6280fe31a07e98a03f5e881f4c420fa61c07d24d83e92621f46360fa19b07d00d83e98801f294c0f849a07c24d03dd8801ec9340f57a207a31083d12681e86410f431007a0d083d06821e83140f44a0079a4d03ccc901e6c400f21a607900d03c9e881e29420f149a0788d043c46281e20280f131a074989439c63a1ce31b0e700e873a4b0394c401ca02b0e549607230e038d2601c692c0e331b071a4b03886541c40110e200807130e03852601c292c0e131b0708c743852581c062b0e03128701884380c401c001f0e000d8700044380c501bac380dc49606e18c8370c541b86290dc31006e0c7837003c1b862a0da19506d24b43652581b26260d931006c8c7c36463c1b201f0d900f06cbd20360c501b06280d649a06a98a035003a1a80080d401a869a4f03492601a092c0d0315068188034063c1a001e0d018e0678c7033865019a92c0cc19506600a4330c6419401d0ca496064988032465419231e0c93138641898320c421906200c818f8640c783206281900130c800906418d0314c50188c380c349606198d830cc54186c380c249606118d8308c6a18462a0c231486118a0308c401843190c200f06118a03052681803280c019405f8c702fc05417ac380bc49605e18d82f0c5417892d0bb49605d98ac2ecc541766200bb18f85d8c642ede901746280ba49a05c8ca02e58781706280b849905ba4b02dc65416e31c0b719485ab0e02d12581686360b461c059a4b02ccc6c16662a0b349685924b02c8c5616462a0b231385918942c8c421646200b218f8590c6c2c8c50162c380b031405824d02bc66815e3280af008057b0f02b8c5015c3340ae499056a4b02b4c5415a32a0ad18e056a4b42b125815802b0ac014856009c2b00121580080ac61c054a4d82a525815262a0a93128548ca82a4054152f480a849a054190029cc5014e6280a649a05298a0290c681466280a361c05124d8288c6c1446280a219a8510c5028806c1440350a2004051007428125813e62009f19504f8c7827cc4213c62009e18f84f0c7827862813c01309e00684f0c7027525813831c09c31404d807026d26013431c09a01404d1898264c4013201e09900804c807425d2801232500904a7048250024068212093108e314847189c23805211cc3808c49604618dc23006e118c3808b7a2045310c229878114c3808a4a104500dc22987011263608900e8448070225e88110c4308861e04430e02212841106370883148440cdc220652110c3808749b843a4c421d25a10e92c0871958438c9c21c63a10e02b08749a04324d821406a10af4408349a041bd14209e88104c380824a184124f820926c10493508249604118ac208c5410402b08201504124d020526c10093408031b04000d420126c0fe63707f31b03f80dc1fc06a0fec3907e61c03f24dc1f92640fc92c07e31583f18a81f80560fc02a07e92803ebd101f52680fa34a07d1a083ea4d01ed8800f463507a31003d24d01e46520f231507918a03c804c1e40820f0c5407762483b31201d806a0ecf4407561c03aa5081d526c0ea64207561e03a30e41d18700e893707449b03a24b01d0c540e802b07401503a30e01ccc6c0e662807361c83918a01c806e0e463407101a838b0e01c0c6c0e003707001a83825281bd27e0dc93e06e01483730e01b52580da63606d31503680dc1b52660d893206c49683624b01b0c560d862a06c310036007c1b003c0d863506a19a83549401a1e880d0c380684a703425081a12800d0f440674a1033a4d019de880ccc3906661c033250819926c0cc3430667a2832bd101958700ca9430654a1032a50419526c0ca93506549a032a4b0194c560ca6250651958328ca81940540ca94c0644a003224d01918b00c6c4c063620031a56018cc680c631c0634a003124d018a4a00c2f440614a1030a4d0184c7c0c32500606270303100180c680c031d06018e030495017d2800be93405f32002fbd28179e880bcc4a05e61c02f1908178c6c0bc63405e31402f25301752800ba93405d4a002e24d0171e880b694205b49a02d988016cc6a0b433505a01b02d18dc164c6a0b263305919b82c8cd416406c0b2f450587a202c30e41618700b094205849b02c18fc1606860b0c3905761c02ba4dc15d26c0ae92c05731582b989415c6560ae32a05792802b3d101592840ac9340561a502b494015589c0aac400554a702a98d015463a0aa31c0557a482a3d20151e880a894205449a02a190815187e0a6c3e05361c829b0e014cc6c0a66280539280293d1014929c0a49420524a002924d0148c820a462005231a82818cc14066a0a0f4404f61c027a50813c68609ef4504e7a202730e013928409c93604e31f8270d0c13987209ac3804d49b826a4d813526609a93104d496826a4b0134c5609a62704d195826c940131e88098c4204c4a102624d0131e8a096f4404b49a0258d0c12d88009464004a31a0250c7412863809401c04a7a4024bd1012588409294204949a0249908124c80092c3f04861f02430e412187009093604831b02418a01224a008ef44047627023b10811d88008e9420474a0023a4d011cc8208e63d047310023bd14119e8808cc4204649a023190c118c7e08c6210463100233d14115e8808a9420453218229904114c7e08a621045310022b0e411187008833704419a8220ccc11062a08831404401b82200d411127808694104249f0211904108c7c084341042928020bd1010589c082c420414a48208138105e8a080f44040621820310810187008093704049b02024c4100c6e08063604019b8200cd810006c080c4003f7a201f25080f926807d25003d62001e8d280f5268078f4c03b62c01d99000ec63807725403a62c01d31000e9298074f4d0397a501cbd100e529c07294c0394a101ca4d00e58800712500377a201ba5080dd26806e63d03731001bc9400d988006c92c0367a201aa5080d526806a64203532081a99000d5898068c400344aa01a19300d24a0066c4e033620019a5280cd25806664e03331001981380ce4a0064f4e03262701931000c929a06492c03232701919340c8c400643400327a6018a5600c5e98060658030928017b1380bd88005e64d02f310017c9400b9e8805c94e02e4a101725000b926805c63d02e3100170d280b868405c31402e02081700a40b802205cf4502d7a2016b1080b528405a93402d32181699040b4c7e05a62102d3100168d0c0b468405a34102d18a016810c0b408205a03502d00f816804c0b402205a94102b9280153d100a989c054c4202a0270153d140a5e88052c43029621014b0e00a526e05293102931b01480d80a5880051250027620013813809de9804c94002631401300a009a4a804ac400254a6012bd28091e8804894202449a0123d1008d28404694002349a011a4d0089e8a042f44021621010a4d0084c8604264102131f8109884084c400432500207a2010253808128404094002049a0101904080c4004004202092800fb13807d88003e94d01f49600f993807cc9a03e62001f19a00f813807c03c03e01c01f19480e8c9c07405203ac3801c49600e18d8070c5403803701c49680da4b006cc5603662a01b31000d8c7c06c63203601f01b00f00dbd1006987003463601a31400d30e406587003262801901b80ca4d006065003001101800800c30f005d87002e63601731400b8cd805c66802e93301649900b24b405925802c32a01618e00b3d1005587002a64201531b00a98d0054c5002a33501519880a8c50055872028c3801431b00a18a005066e02833301418a80a0c50051872026c3801349b00998d804cc5002633701319a8098ccc04c62a026314013014009bd10049284024934012320809188004868402434101218a009010804805002492d0114960088ca804463802202b011014808809c04401202200801131a80798cc03c06a01ef4400e61c007250803926c01c64300e02180730e403587001a93700d49b006a4b0034c5601a62500d01580680a80364a201925000c7a2006250803126801804f00c7a2805bd1002d26801604300b62000518d002803a01401c00a7a4004bd14025e8801294200949a0049908024c80012c3f00861f00430e4021870010636008314004494401e4a000ef440074a7003a50801d28000e934007327803992c01cc8600e64100731e803988401cc4000e34f0071a18038d0401de8a00cf440064a100324d0018c8600c63f006310803188001868600cf450057a2002b10801528400a9340053218029904014c7e00a6210053100028d0c01468200a33500501a002c9440124a0008c4e004620002253c01129c00894d0044a6002252c01125a00892c0043278021938010c9a0086200041a78020d3401066a00832b00418f8020c7401009c008034004928801c94000d89c006c400034a7801a53400d29600692d003496001993800cc9800663400302700180a800d872004c3800231b00118a000866e0043350021998010c5400862800403700201a80100740080260040080027a2800bd100052840029340013218009904004c7e002621001310000810c00408200202900100f800804c00401000203f000 i
def s15Tags := dagTraceTags s15Mask 40 (dagTagBases s15StockWords 0xa2051028861130898443089844c220c0060030003c01e00f0803c01e00f 0x60e20e00e05051051050a82a8288289e1de1fe1e05045045050300302303 40) 10 s15Data
def s15States := dagTrace s15Mask s15StockWords 10 s15Data
def s15Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s15Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s15Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s15Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s15Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def s15Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def s15MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114ce7, 0), (0x1108, 1), (0x8000, 3), (0x20000, 2)], [(0x2210, 1), (0x40000, 3), (0x80000, 2)])], s15Move0Map, s15Move0Inverse), ([([(0x1ff802, 0), (0x1, 6), (0x3c, 5)], [(0x40, 6), (0x780, 5)])], s15Move1Map, s15Move1Inverse), ([([(0x114802, 0), (0x9, 6), (0x24, 5), (0x10, 4), (0x1000, 1), (0x8000, 3), (0x20000, 2)], [(0x240, 6), (0x480, 5), (0x100, 4), (0x2000, 1), (0x40000, 3), (0x80000, 2)])], s15Move2Map, s15Move2Inverse)]
def s15Moves := dagMoves s15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Autos : DagMovesOK s15Mask s15Goal 21 s15Moves := dagMovesOfCheck (by decide +kernel)
def s15Check := dagCheckNode s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) 3172 s15States s15Moves s15Links s15Sample s15Tags
def s15RootAt (token : Nat) : Bool :=
  let s := rootState s15StockWords 10 token
  !dagAllowedRoot s15Witnesses s.2.1 || dagLocal s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s ||
  dagRef 3172 s15States s15Moves s15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootBlock0 : treeBlock 0 16 s15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootBlock16 : treeBlock 16 16 s15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootBlock32 : treeBlock 32 16 s15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootBlock48 : treeBlock 48 16 s15RootAt = true := by decide +kernel
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 3172 s15States s15Moves s15Links 0) s15StockWords 10 = true := (@treeBlock_merge 0 32 32 s15RootAt (@treeBlock_merge 0 16 16 s15RootAt s15RootBlock0 s15RootBlock16) (@treeBlock_merge 32 16 16 s15RootAt s15RootBlock32 s15RootBlock48))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block16 : treeBlock 16 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block32 : treeBlock 32 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block48 : treeBlock 48 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block64 : treeBlock 64 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block80 : treeBlock 80 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block96 : treeBlock 96 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block112 : treeBlock 112 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block128 : treeBlock 128 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block144 : treeBlock 144 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block160 : treeBlock 160 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block176 : treeBlock 176 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block192 : treeBlock 192 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block208 : treeBlock 208 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block224 : treeBlock 224 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block240 : treeBlock 240 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block256 : treeBlock 256 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block272 : treeBlock 272 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block288 : treeBlock 288 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block304 : treeBlock 304 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block320 : treeBlock 320 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block336 : treeBlock 336 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block352 : treeBlock 352 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block368 : treeBlock 368 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block384 : treeBlock 384 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block400 : treeBlock 400 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block416 : treeBlock 416 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block432 : treeBlock 432 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block448 : treeBlock 448 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block464 : treeBlock 464 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block480 : treeBlock 480 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block496 : treeBlock 496 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block512 : treeBlock 512 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block528 : treeBlock 528 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block544 : treeBlock 544 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block560 : treeBlock 560 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block576 : treeBlock 576 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block592 : treeBlock 592 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block608 : treeBlock 608 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block624 : treeBlock 624 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block640 : treeBlock 640 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block656 : treeBlock 656 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block672 : treeBlock 672 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block688 : treeBlock 688 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block704 : treeBlock 704 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block720 : treeBlock 720 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block736 : treeBlock 736 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block752 : treeBlock 752 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block768 : treeBlock 768 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block784 : treeBlock 784 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block800 : treeBlock 800 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block816 : treeBlock 816 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block832 : treeBlock 832 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block848 : treeBlock 848 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block864 : treeBlock 864 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block880 : treeBlock 880 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block896 : treeBlock 896 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block912 : treeBlock 912 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block928 : treeBlock 928 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block944 : treeBlock 944 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block960 : treeBlock 960 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block976 : treeBlock 976 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block992 : treeBlock 992 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1008 : treeBlock 1008 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1024 : treeBlock 1024 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1040 : treeBlock 1040 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1056 : treeBlock 1056 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1072 : treeBlock 1072 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1088 : treeBlock 1088 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1104 : treeBlock 1104 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1120 : treeBlock 1120 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1136 : treeBlock 1136 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1152 : treeBlock 1152 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1168 : treeBlock 1168 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1184 : treeBlock 1184 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1200 : treeBlock 1200 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1216 : treeBlock 1216 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1232 : treeBlock 1232 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1248 : treeBlock 1248 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1264 : treeBlock 1264 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1280 : treeBlock 1280 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1296 : treeBlock 1296 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1312 : treeBlock 1312 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1328 : treeBlock 1328 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1344 : treeBlock 1344 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1360 : treeBlock 1360 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1376 : treeBlock 1376 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1392 : treeBlock 1392 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1408 : treeBlock 1408 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1424 : treeBlock 1424 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1440 : treeBlock 1440 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1456 : treeBlock 1456 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1472 : treeBlock 1472 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1488 : treeBlock 1488 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1504 : treeBlock 1504 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1520 : treeBlock 1520 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1536 : treeBlock 1536 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1552 : treeBlock 1552 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1568 : treeBlock 1568 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1584 : treeBlock 1584 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1600 : treeBlock 1600 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1616 : treeBlock 1616 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1632 : treeBlock 1632 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1648 : treeBlock 1648 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1664 : treeBlock 1664 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1680 : treeBlock 1680 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1696 : treeBlock 1696 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1712 : treeBlock 1712 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1728 : treeBlock 1728 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1744 : treeBlock 1744 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1760 : treeBlock 1760 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1776 : treeBlock 1776 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1792 : treeBlock 1792 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1808 : treeBlock 1808 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1824 : treeBlock 1824 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1840 : treeBlock 1840 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1856 : treeBlock 1856 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1872 : treeBlock 1872 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1888 : treeBlock 1888 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1904 : treeBlock 1904 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1920 : treeBlock 1920 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1936 : treeBlock 1936 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1952 : treeBlock 1952 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1968 : treeBlock 1968 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1984 : treeBlock 1984 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2000 : treeBlock 2000 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2016 : treeBlock 2016 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2032 : treeBlock 2032 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2048 : treeBlock 2048 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2064 : treeBlock 2064 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2080 : treeBlock 2080 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2096 : treeBlock 2096 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2112 : treeBlock 2112 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2128 : treeBlock 2128 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2144 : treeBlock 2144 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2160 : treeBlock 2160 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2176 : treeBlock 2176 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2192 : treeBlock 2192 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2208 : treeBlock 2208 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2224 : treeBlock 2224 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2240 : treeBlock 2240 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2256 : treeBlock 2256 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2272 : treeBlock 2272 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2288 : treeBlock 2288 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2304 : treeBlock 2304 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2320 : treeBlock 2320 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2336 : treeBlock 2336 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2352 : treeBlock 2352 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2368 : treeBlock 2368 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2384 : treeBlock 2384 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2400 : treeBlock 2400 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2416 : treeBlock 2416 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2432 : treeBlock 2432 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2448 : treeBlock 2448 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2464 : treeBlock 2464 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2480 : treeBlock 2480 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2496 : treeBlock 2496 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2512 : treeBlock 2512 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2528 : treeBlock 2528 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2544 : treeBlock 2544 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2560 : treeBlock 2560 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2576 : treeBlock 2576 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2592 : treeBlock 2592 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2608 : treeBlock 2608 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2624 : treeBlock 2624 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2640 : treeBlock 2640 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2656 : treeBlock 2656 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2672 : treeBlock 2672 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2688 : treeBlock 2688 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2704 : treeBlock 2704 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2720 : treeBlock 2720 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2736 : treeBlock 2736 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2752 : treeBlock 2752 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2768 : treeBlock 2768 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2784 : treeBlock 2784 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2800 : treeBlock 2800 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2816 : treeBlock 2816 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2832 : treeBlock 2832 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2848 : treeBlock 2848 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2864 : treeBlock 2864 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2880 : treeBlock 2880 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2896 : treeBlock 2896 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2912 : treeBlock 2912 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2928 : treeBlock 2928 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2944 : treeBlock 2944 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2960 : treeBlock 2960 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2976 : treeBlock 2976 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2992 : treeBlock 2992 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3008 : treeBlock 3008 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3024 : treeBlock 3024 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3040 : treeBlock 3040 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3056 : treeBlock 3056 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3072 : treeBlock 3072 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3088 : treeBlock 3088 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3104 : treeBlock 3104 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3120 : treeBlock 3120 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3136 : treeBlock 3136 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3152 : treeBlock 3152 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3168 : treeBlock 3168 4 s15Check = true := by decide +kernel
theorem s15Blocks : treeBlock 0 3172 s15Check = true := (@treeBlock_merge 0 1584 1588 s15Check (@treeBlock_merge 0 784 800 s15Check (@treeBlock_merge 0 384 400 s15Check (@treeBlock_merge 0 192 192 s15Check (@treeBlock_merge 0 96 96 s15Check (@treeBlock_merge 0 48 48 s15Check (@treeBlock_merge 0 16 32 s15Check s15Block0 (@treeBlock_merge 16 16 16 s15Check s15Block16 s15Block32)) (@treeBlock_merge 48 16 32 s15Check s15Block48 (@treeBlock_merge 64 16 16 s15Check s15Block64 s15Block80))) (@treeBlock_merge 96 48 48 s15Check (@treeBlock_merge 96 16 32 s15Check s15Block96 (@treeBlock_merge 112 16 16 s15Check s15Block112 s15Block128)) (@treeBlock_merge 144 16 32 s15Check s15Block144 (@treeBlock_merge 160 16 16 s15Check s15Block160 s15Block176)))) (@treeBlock_merge 192 96 96 s15Check (@treeBlock_merge 192 48 48 s15Check (@treeBlock_merge 192 16 32 s15Check s15Block192 (@treeBlock_merge 208 16 16 s15Check s15Block208 s15Block224)) (@treeBlock_merge 240 16 32 s15Check s15Block240 (@treeBlock_merge 256 16 16 s15Check s15Block256 s15Block272))) (@treeBlock_merge 288 48 48 s15Check (@treeBlock_merge 288 16 32 s15Check s15Block288 (@treeBlock_merge 304 16 16 s15Check s15Block304 s15Block320)) (@treeBlock_merge 336 16 32 s15Check s15Block336 (@treeBlock_merge 352 16 16 s15Check s15Block352 s15Block368))))) (@treeBlock_merge 384 192 208 s15Check (@treeBlock_merge 384 96 96 s15Check (@treeBlock_merge 384 48 48 s15Check (@treeBlock_merge 384 16 32 s15Check s15Block384 (@treeBlock_merge 400 16 16 s15Check s15Block400 s15Block416)) (@treeBlock_merge 432 16 32 s15Check s15Block432 (@treeBlock_merge 448 16 16 s15Check s15Block448 s15Block464))) (@treeBlock_merge 480 48 48 s15Check (@treeBlock_merge 480 16 32 s15Check s15Block480 (@treeBlock_merge 496 16 16 s15Check s15Block496 s15Block512)) (@treeBlock_merge 528 16 32 s15Check s15Block528 (@treeBlock_merge 544 16 16 s15Check s15Block544 s15Block560)))) (@treeBlock_merge 576 96 112 s15Check (@treeBlock_merge 576 48 48 s15Check (@treeBlock_merge 576 16 32 s15Check s15Block576 (@treeBlock_merge 592 16 16 s15Check s15Block592 s15Block608)) (@treeBlock_merge 624 16 32 s15Check s15Block624 (@treeBlock_merge 640 16 16 s15Check s15Block640 s15Block656))) (@treeBlock_merge 672 48 64 s15Check (@treeBlock_merge 672 16 32 s15Check s15Block672 (@treeBlock_merge 688 16 16 s15Check s15Block688 s15Block704)) (@treeBlock_merge 720 32 32 s15Check (@treeBlock_merge 720 16 16 s15Check s15Block720 s15Block736) (@treeBlock_merge 752 16 16 s15Check s15Block752 s15Block768)))))) (@treeBlock_merge 784 400 400 s15Check (@treeBlock_merge 784 192 208 s15Check (@treeBlock_merge 784 96 96 s15Check (@treeBlock_merge 784 48 48 s15Check (@treeBlock_merge 784 16 32 s15Check s15Block784 (@treeBlock_merge 800 16 16 s15Check s15Block800 s15Block816)) (@treeBlock_merge 832 16 32 s15Check s15Block832 (@treeBlock_merge 848 16 16 s15Check s15Block848 s15Block864))) (@treeBlock_merge 880 48 48 s15Check (@treeBlock_merge 880 16 32 s15Check s15Block880 (@treeBlock_merge 896 16 16 s15Check s15Block896 s15Block912)) (@treeBlock_merge 928 16 32 s15Check s15Block928 (@treeBlock_merge 944 16 16 s15Check s15Block944 s15Block960)))) (@treeBlock_merge 976 96 112 s15Check (@treeBlock_merge 976 48 48 s15Check (@treeBlock_merge 976 16 32 s15Check s15Block976 (@treeBlock_merge 992 16 16 s15Check s15Block992 s15Block1008)) (@treeBlock_merge 1024 16 32 s15Check s15Block1024 (@treeBlock_merge 1040 16 16 s15Check s15Block1040 s15Block1056))) (@treeBlock_merge 1072 48 64 s15Check (@treeBlock_merge 1072 16 32 s15Check s15Block1072 (@treeBlock_merge 1088 16 16 s15Check s15Block1088 s15Block1104)) (@treeBlock_merge 1120 32 32 s15Check (@treeBlock_merge 1120 16 16 s15Check s15Block1120 s15Block1136) (@treeBlock_merge 1152 16 16 s15Check s15Block1152 s15Block1168))))) (@treeBlock_merge 1184 192 208 s15Check (@treeBlock_merge 1184 96 96 s15Check (@treeBlock_merge 1184 48 48 s15Check (@treeBlock_merge 1184 16 32 s15Check s15Block1184 (@treeBlock_merge 1200 16 16 s15Check s15Block1200 s15Block1216)) (@treeBlock_merge 1232 16 32 s15Check s15Block1232 (@treeBlock_merge 1248 16 16 s15Check s15Block1248 s15Block1264))) (@treeBlock_merge 1280 48 48 s15Check (@treeBlock_merge 1280 16 32 s15Check s15Block1280 (@treeBlock_merge 1296 16 16 s15Check s15Block1296 s15Block1312)) (@treeBlock_merge 1328 16 32 s15Check s15Block1328 (@treeBlock_merge 1344 16 16 s15Check s15Block1344 s15Block1360)))) (@treeBlock_merge 1376 96 112 s15Check (@treeBlock_merge 1376 48 48 s15Check (@treeBlock_merge 1376 16 32 s15Check s15Block1376 (@treeBlock_merge 1392 16 16 s15Check s15Block1392 s15Block1408)) (@treeBlock_merge 1424 16 32 s15Check s15Block1424 (@treeBlock_merge 1440 16 16 s15Check s15Block1440 s15Block1456))) (@treeBlock_merge 1472 48 64 s15Check (@treeBlock_merge 1472 16 32 s15Check s15Block1472 (@treeBlock_merge 1488 16 16 s15Check s15Block1488 s15Block1504)) (@treeBlock_merge 1520 32 32 s15Check (@treeBlock_merge 1520 16 16 s15Check s15Block1520 s15Block1536) (@treeBlock_merge 1552 16 16 s15Check s15Block1552 s15Block1568))))))) (@treeBlock_merge 1584 800 788 s15Check (@treeBlock_merge 1584 400 400 s15Check (@treeBlock_merge 1584 192 208 s15Check (@treeBlock_merge 1584 96 96 s15Check (@treeBlock_merge 1584 48 48 s15Check (@treeBlock_merge 1584 16 32 s15Check s15Block1584 (@treeBlock_merge 1600 16 16 s15Check s15Block1600 s15Block1616)) (@treeBlock_merge 1632 16 32 s15Check s15Block1632 (@treeBlock_merge 1648 16 16 s15Check s15Block1648 s15Block1664))) (@treeBlock_merge 1680 48 48 s15Check (@treeBlock_merge 1680 16 32 s15Check s15Block1680 (@treeBlock_merge 1696 16 16 s15Check s15Block1696 s15Block1712)) (@treeBlock_merge 1728 16 32 s15Check s15Block1728 (@treeBlock_merge 1744 16 16 s15Check s15Block1744 s15Block1760)))) (@treeBlock_merge 1776 96 112 s15Check (@treeBlock_merge 1776 48 48 s15Check (@treeBlock_merge 1776 16 32 s15Check s15Block1776 (@treeBlock_merge 1792 16 16 s15Check s15Block1792 s15Block1808)) (@treeBlock_merge 1824 16 32 s15Check s15Block1824 (@treeBlock_merge 1840 16 16 s15Check s15Block1840 s15Block1856))) (@treeBlock_merge 1872 48 64 s15Check (@treeBlock_merge 1872 16 32 s15Check s15Block1872 (@treeBlock_merge 1888 16 16 s15Check s15Block1888 s15Block1904)) (@treeBlock_merge 1920 32 32 s15Check (@treeBlock_merge 1920 16 16 s15Check s15Block1920 s15Block1936) (@treeBlock_merge 1952 16 16 s15Check s15Block1952 s15Block1968))))) (@treeBlock_merge 1984 192 208 s15Check (@treeBlock_merge 1984 96 96 s15Check (@treeBlock_merge 1984 48 48 s15Check (@treeBlock_merge 1984 16 32 s15Check s15Block1984 (@treeBlock_merge 2000 16 16 s15Check s15Block2000 s15Block2016)) (@treeBlock_merge 2032 16 32 s15Check s15Block2032 (@treeBlock_merge 2048 16 16 s15Check s15Block2048 s15Block2064))) (@treeBlock_merge 2080 48 48 s15Check (@treeBlock_merge 2080 16 32 s15Check s15Block2080 (@treeBlock_merge 2096 16 16 s15Check s15Block2096 s15Block2112)) (@treeBlock_merge 2128 16 32 s15Check s15Block2128 (@treeBlock_merge 2144 16 16 s15Check s15Block2144 s15Block2160)))) (@treeBlock_merge 2176 96 112 s15Check (@treeBlock_merge 2176 48 48 s15Check (@treeBlock_merge 2176 16 32 s15Check s15Block2176 (@treeBlock_merge 2192 16 16 s15Check s15Block2192 s15Block2208)) (@treeBlock_merge 2224 16 32 s15Check s15Block2224 (@treeBlock_merge 2240 16 16 s15Check s15Block2240 s15Block2256))) (@treeBlock_merge 2272 48 64 s15Check (@treeBlock_merge 2272 16 32 s15Check s15Block2272 (@treeBlock_merge 2288 16 16 s15Check s15Block2288 s15Block2304)) (@treeBlock_merge 2320 32 32 s15Check (@treeBlock_merge 2320 16 16 s15Check s15Block2320 s15Block2336) (@treeBlock_merge 2352 16 16 s15Check s15Block2352 s15Block2368)))))) (@treeBlock_merge 2384 400 388 s15Check (@treeBlock_merge 2384 192 208 s15Check (@treeBlock_merge 2384 96 96 s15Check (@treeBlock_merge 2384 48 48 s15Check (@treeBlock_merge 2384 16 32 s15Check s15Block2384 (@treeBlock_merge 2400 16 16 s15Check s15Block2400 s15Block2416)) (@treeBlock_merge 2432 16 32 s15Check s15Block2432 (@treeBlock_merge 2448 16 16 s15Check s15Block2448 s15Block2464))) (@treeBlock_merge 2480 48 48 s15Check (@treeBlock_merge 2480 16 32 s15Check s15Block2480 (@treeBlock_merge 2496 16 16 s15Check s15Block2496 s15Block2512)) (@treeBlock_merge 2528 16 32 s15Check s15Block2528 (@treeBlock_merge 2544 16 16 s15Check s15Block2544 s15Block2560)))) (@treeBlock_merge 2576 96 112 s15Check (@treeBlock_merge 2576 48 48 s15Check (@treeBlock_merge 2576 16 32 s15Check s15Block2576 (@treeBlock_merge 2592 16 16 s15Check s15Block2592 s15Block2608)) (@treeBlock_merge 2624 16 32 s15Check s15Block2624 (@treeBlock_merge 2640 16 16 s15Check s15Block2640 s15Block2656))) (@treeBlock_merge 2672 48 64 s15Check (@treeBlock_merge 2672 16 32 s15Check s15Block2672 (@treeBlock_merge 2688 16 16 s15Check s15Block2688 s15Block2704)) (@treeBlock_merge 2720 32 32 s15Check (@treeBlock_merge 2720 16 16 s15Check s15Block2720 s15Block2736) (@treeBlock_merge 2752 16 16 s15Check s15Block2752 s15Block2768))))) (@treeBlock_merge 2784 192 196 s15Check (@treeBlock_merge 2784 96 96 s15Check (@treeBlock_merge 2784 48 48 s15Check (@treeBlock_merge 2784 16 32 s15Check s15Block2784 (@treeBlock_merge 2800 16 16 s15Check s15Block2800 s15Block2816)) (@treeBlock_merge 2832 16 32 s15Check s15Block2832 (@treeBlock_merge 2848 16 16 s15Check s15Block2848 s15Block2864))) (@treeBlock_merge 2880 48 48 s15Check (@treeBlock_merge 2880 16 32 s15Check s15Block2880 (@treeBlock_merge 2896 16 16 s15Check s15Block2896 s15Block2912)) (@treeBlock_merge 2928 16 32 s15Check s15Block2928 (@treeBlock_merge 2944 16 16 s15Check s15Block2944 s15Block2960)))) (@treeBlock_merge 2976 96 100 s15Check (@treeBlock_merge 2976 48 48 s15Check (@treeBlock_merge 2976 16 32 s15Check s15Block2976 (@treeBlock_merge 2992 16 16 s15Check s15Block2992 s15Block3008)) (@treeBlock_merge 3024 16 32 s15Check s15Block3024 (@treeBlock_merge 3040 16 16 s15Check s15Block3040 s15Block3056))) (@treeBlock_merge 3072 48 52 s15Check (@treeBlock_merge 3072 16 32 s15Check s15Block3072 (@treeBlock_merge 3088 16 16 s15Check s15Block3088 s15Block3104)) (@treeBlock_merge 3120 32 20 s15Check (@treeBlock_merge 3120 16 16 s15Check s15Block3120 s15Block3136) (@treeBlock_merge 3152 16 4 s15Check s15Block3152 s15Block3168))))))))
theorem s15Known : Known s15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s1Stock) s5Stock) s4Stock) s0Stock) s8Stock) s7Stock) s11Stock) s10Stock) s6Stock) s14Stock) s13Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 11 := by
  apply lowerDag _ _ _ _ s15Autos _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_60773

open PEqualNP.Outside.L_meta_60773 in
theorem PEqualNP.Outside.L_meta_60773 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274878137 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x5cf79
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s15Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 274878137 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel
