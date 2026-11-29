import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60706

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
def sGoal : Nat := 0x14fbd
def s0Mask : Nat := 0x814b
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 3]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0xc080080c1e00008201e03030001e080300c0200, 9)
def s0Witnesses := unpackWitnesses s0StockWords [1551, 262145, 528390]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x6da48db 0x15356a1 9) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 1 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 3 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 1 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States s0Moves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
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
def s1Mask : Nat := 0x40253
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x100463
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1283e71a358e5a50a3988328820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x99c0
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 3]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c94931481046081bdcd3898b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x42ac0
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 2, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
def s4Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148bd483146104e09249cc389ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerRelabelMasked s4Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x58340
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[8, 9, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 6, 15, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def s5Sample : (Nat × Nat) := (0x1e10030242408030402409078202410078240c08, 9)
def s5Witnesses := unpackWitnesses s5StockWords [4111, 266246, 528902]
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s5Tags := dagTraceTags s5Mask 9 (dagTagBases s5StockWords 0x6dadadb 0x15214a1 9) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 21 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 1 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 3 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 1 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 8 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 1 s5States s5Moves s5Links 0) s5StockWords 3 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
  apply lowerDag _ _ _ _ s5Autos _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · simp [s5Cuts]
def s6Mask : Nat := 0x5b800
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [2, 3, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 13, 15, 18, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s6Sample : (Nat × Nat) := (0x6040240b090401e0b078401a0b06840180b, 8)
def s6Witnesses := unpackWitnesses s6StockWords [267788, 529933]
def s6Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x84142 0xd8a202080e006 5 2 10 2 1 3
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x45cc i
def s6Tags := dagTraceTags s6Mask 8 (dagTagBases s6StockWords 0xaaaa55 0x669987 8) 3 s6Data
def s6States := dagTrace s6Mask s6StockWords 3 s6Data
def s6Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s6Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s6MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x10800, 0), (0x1000, 1), (0x8000, 3)], [(0x2000, 1), (0x40000, 3)])], s6Move0Map, s6Move0Inverse)]
def s6Moves := dagMoves s6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Autos : DagMovesOK s6Mask s6Goal 21 s6Moves := dagMovesOfCheck (by decide +kernel)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 3 s6States s6Moves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool :=
  let s := rootState s6StockWords 3 token
  !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s ||
  dagRef 3 s6States s6Moves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 8 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 3 s6States s6Moves s6Links 0) s6StockWords 3 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 3 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 3 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerDag _ _ _ _ s6Autos _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp [s6Cuts]
def s7Mask : Nat := 0x99cf
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 3]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 7, 8, 11, 0, 0, 0, 0, 0, 0, 1, 6, 12, 15, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : (Nat × Nat) := (0x82c1e080601c0c03008081e000782c18080301c02030780818000602c0c080081c1e03060080c000302c02080781c1803030080200, 24)
def s7Witnesses := unpackWitnesses s7StockWords [1551, 262145, 527878, 790534]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x402010078bc1c2e0703443801 0x499420040ec49692c931545882a63d4319318a140a4804d301e180e880482010000f 9 4 12 4 1 5
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x651c085c4898a1052413103a40910104078 i
def s7Tags := dagTraceTags s7Mask 24 (dagTagBases s7StockWords 0x514514aaaaaa6186181c71c7 0x67398c21188498c673884211 24) 5 s7Data
def s7States := dagTrace s7Mask s7StockWords 5 s7Data
def s7Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c94931481046081bdcd3898b 5 i.val)
def s7Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c94931481046081bdcd3898b 5 i.val)
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x104, 0), (0x8, 4), (0x3, 11), (0x40, 9)], [(0x1800, 11), (0x80, 4), (0x8000, 9)])], s7Move0Map, s7Move0Inverse)]
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 21 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 10 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 5 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 10 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 16 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 10 s7States s7Moves s7Links 0) s7StockWords 5 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 10 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 10 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
  · simp [s7Cuts]
def s8Mask : Nat := 0x42ad7
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2, 4]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 6, s8Goal)
def s8Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply lowerRelabelMasked s8Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x5835b
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 3, 4]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s5Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 8, 9, 16, 0, 0, 0, 0, 0, 0, 1, 6, 15, 18, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s9Sample : (Nat × Nat) := (0x8402409078200c040080c2400090401e090302002040900c1e00078400c090082024040780c0c00030400209090201e040300c0200, 24)
def s9Witnesses := unpackWitnesses s9StockWords [1551, 262145, 528390, 791046]
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x6a0d41a83506a0d41a83506a0d0398730603c0180300600c0180300600a8d486714c180cf85a2b4050c88c18001 0x1f02878073f6207cc51e008764b19314dc0a5c01d48048e00840041b33468040f010e588193146009b501d54044d008d00d1792c598815314500a93028ca4b1262044c53002a40078f008b9880e31434022a92c318acb62129882932b24c7c831b1cc546314940ae40291407c401d0c04c201204020000f 11 5 12 5 1 6
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x314a004524b1603ab334480824c50e04c792c2b1014c50a05450282b100cc50603c3008198a080204c5616210b1004c7c26361315098a0407c203a1013080904020201e0 i
def s9Tags := dagTraceTags s9Mask 24 (dagTagBases s9StockWords 0xd34d34aaaaaa6186181c71c7 0x46210821188498c673884211 24) 6 s9Data
def s9States := dagTrace s9Mask s9StockWords 6 s9Data
def s9Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s9Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x10043, 0), (0x108, 1), (0x8000, 3)], [(0x210, 1), (0x40000, 3)])], s9Move0Map, s9Move0Inverse)]
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 21 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 32 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 6 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 32 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 32 s9States s9Moves s9Links 0) s9StockWords 6 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block16 : treeBlock 16 16 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 32 s9Check = true := (@treeBlock_merge 0 16 16 s9Check s9Block0 s9Block16)
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s0Stock)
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
def s10Mask : Nat := 0x5bbc0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 3, 4]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 7, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s4Fact, s6Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 8, 9, 11, 16, 7, 7, 7, 7, 7, 7, 7, 6, 12, 13, 15, 18, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def s10Sample : (Nat × Nat) := (0x1e100682c180903020240706840180b0302424080781c18100302c2409078201a0703040240b078241a080601c24100782c1a09060200c07, 25)
def s10Witnesses := unpackWitnesses s10StockWords [4111, 265734, 528390, 791046]
def s10Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa82a0a82a0a82a0a82a0a82a0a82a0a82a0a825594214805a660980510f507801 0x624b3732a50c51001234021792c59881101130020e010d58a7462054ca543144c098b00848c91131cc24b106203cc50e008b5880d314b0078c0122c022992c298ac9620a0cae732a20c7c731e18c545314900ac401f0c04c201204020000f 10 4 12 5 1 5
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x92ca92c86208329631460266324531c562033143008331420122008262b1620131f131e13151314101f101310121008100f0 i
def s10Tags := dagTraceTags s10Mask 25 (dagTagBases s10StockWords 0xa5294a4a52949294a52739ce7 0x4c8aaa51322a99888cc222201 25) 6 s10Data
def s10States := dagTrace s10Mask s10StockWords 6 s10Data
def s10Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s10Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s10MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x108c0, 0), (0x1100, 1), (0x8000, 3)], [(0x2200, 1), (0x40000, 3)])], s10Move0Map, s10Move0Inverse)]
def s10Moves := dagMoves s10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Autos : DagMovesOK s10Mask s10Goal 21 s10Moves := dagMovesOfCheck (by decide +kernel)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 25 s10States s10Moves s10Links s10Sample s10Tags
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10StockWords 6 token
  !dagAllowedRoot s10Witnesses s.2.1 || dagLocal s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 25 s10States s10Moves s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 25 s10States s10Moves s10Links 0) s10StockWords 6 = true := s10RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block16 : treeBlock 16 9 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 25 s10Check = true := (@treeBlock_merge 0 16 9 s10Check s10Block0 s10Block16)
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s4Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 7 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s11Mask : Nat := 0x1ff800
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := []
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 14, 16, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 13, 15, 17, 18, 19, 20, 12, 12, 12, 12, 12], rfl⟩
def s11Sample : (Nat × Nat) := (0x1a1006038280b06040280e0982c281009838240b09840240e0882c2410088381e0b088401e0e0682c1e1006838180b, 21)
def s11Witnesses := unpackWitnesses s11StockWords [7188, 267788, 529933]
def s11Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe38e38542 0x1988118a581e302440204078007 6 3 11 3 1 4
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0x62904a0440f00e i
def s11Tags := dagTraceTags s11Mask 21 (dagTagBases s11StockWords 0x4924949249249248db6db 0x2f55042f429405eba000b 21) 4 s11Data
def s11States := dagTrace s11Mask s11StockWords 4 s11Data
def s11Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s11Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s11MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114800, 0), (0x1000, 1), (0x8000, 3), (0x20000, 2)], [(0x2000, 1), (0x40000, 3), (0x80000, 2)])], s11Move0Map, s11Move0Inverse)]
def s11Moves := dagMoves s11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Autos : DagMovesOK s11Mask s11Goal 21 s11Moves := dagMovesOfCheck (by decide +kernel)
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 5 s11States s11Moves s11Links s11Sample s11Tags
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11StockWords 4 token
  !dagAllowedRoot s11Witnesses s.2.1 || dagLocal s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 5 s11States s11Moves s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootBlock0 : treeBlock 0 16 s11RootAt = true := by decide +kernel
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 5 s11States s11Moves s11Links 0) s11StockWords 4 = true := s11RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 5 s11Check = true := by decide +kernel
theorem s11Blocks : treeBlock 0 5 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := by
  apply lowerDag _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp [s11Cuts]
def s12Mask : Nat := 0x5bbdf
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 3, 4]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 9, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s10Fact, s7Fact, s8Fact, s1Fact, s6Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 4, 7, 8, 9, 11, 16, 0, 0, 0, 1, 6, 12, 13, 15, 18, 1, 1, 1, 1, 1, 1], rfl⟩
def s12Sample : (Nat × Nat) := (0x30100203090081e00090401e0b0682418080301c02040900c1e02068001e100682c1809030200207090101e0306808180006840180b0302402080901c1e040680c18020300018100302c0209090201e07068101803030080200, 40)
def s12Witnesses := unpackWitnesses s12StockWords [1551, 262145, 527878, 790534, 1053190]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa80a80a80a80a80a80a80a80a71a70a61a51a41a40a40a40a31a30a21a20a20a20a11a01a00a00a009f19f09e19e09c29c09c09849719709709619609429049008c48b18928818538328037977637517327217116e36b36926636155895715165014974543e73862f925a1e71860bd01a001 0x490104801047010460104a3344a620480284701c4501048328493284631c4892c476204631445008450104401c3a3143501243c3840329373143401243c383f31d363143301232010406342d0102c010426343e6282b0103d3342a0104193cbc3342901040c383f92c3e6203c3363b3142e012280103d634bc3343c31c260103b31c250103b31c393403a92c38334b732ab86203931f383143792c366202c040aa0342a02835c38b463630314ad0362600834c383392c3131d2f314a90363202a2e01d2801c2500831628b092c30620af32a2f31ea702a2701e2e6282dc382c9362b92c2a636293362831c27008a692c26620a532a2531e24f44236421c3419a3351a329133140f01222c38a16369d33716315123140e01221c38209371f92c993371e32b1831d15315103140d0121df441cc421bc381a942196421862817342143140a0120901096c381692c956361562a943361432a080109292c1362b12620113349032a1031e8ec380f9370e92c8d6360d62a8c3370c32b0b3148a037890360a02b0902a0800886c38079370692c856360562a843370432b0331502314010120001f 12 4 12 7 1 5
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x18839328b24b29620a4c529010a00725c38818d1c93c6b0e1992c65881963460c71831c564b1331f48c51292c458811c383f0e0e92c380a8e62835880c31e318a0bc382a4d8a92c298d8a33628c70a00829880931e27d108642230e07c381a4dc692c18cac6f44171085c38165085642158a05342164b0462a10ca8462b0d88033340cc7839370a4b0262a08cac2314080ac202a080202937064b0162a04cac131504c5010120407c0 i
def s12Tags := dagTraceTags s12Mask 40 (dagTagBases s12StockWords 0x8a45229148492492492424924924920381c0e070f0783c1e0f 0x2a2a2a28281515151514030b0f0d0cc0c0c0c2c34040404041 40) 8 s12Data
def s12States := dagTrace s12Mask s12StockWords 8 s12Data
def s12Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s12Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x108c7, 0), (0x1108, 1), (0x8000, 3)], [(0x2210, 1), (0x40000, 3)])], s12Move0Map, s12Move0Inverse)]
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 75 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 8 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 75 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 16 s12RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock16 : treeBlock 16 16 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 75 s12States s12Moves s12Links 0) s12StockWords 8 = true := (@treeBlock_merge 0 16 16 s12RootAt s12RootBlock0 s12RootBlock16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block16 : treeBlock 16 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block32 : treeBlock 32 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block48 : treeBlock 48 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block64 : treeBlock 64 11 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 75 s12Check = true := (@treeBlock_merge 0 32 43 s12Check (@treeBlock_merge 0 16 16 s12Check s12Block0 s12Block16) (@treeBlock_merge 32 16 27 s12Check s12Block32 (@treeBlock_merge 48 16 11 s12Check s12Block48 s12Block64)))
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s1Stock) s8Stock) s7Stock) s10Stock) s9Stock)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x12ddef
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 8, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s2Fact, s3Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 5, 7, 8, 10, 11, 14, 0, 0, 0, 1, 6, 12, 15, 17, 20, 1, 1, 1, 1, 1, 1], rfl⟩
def s13Sample : (Nat × Nat) := (0x301402030a00822000a038220b0782818080301c02050a00c220207800220e0782c180a0302002070a014220307808180007838180b0302802080a01c22050780c180203000180e0302c020a0a0202207078141803030080200, 40)
def s13Witnesses := unpackWitnesses s13StockWords [1551, 262145, 527878, 790534, 1053702]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2e81740ba05d02e81740ba05d02e81740ba05d02e81740ba05d02e81740ba05d02e81740ba05c86e036e1b515a06cc3641b015786a8b521a80d402a01500a8053869c14e0a7053069814c0a605286903480a4051868c1441a205102843420a105082841420a00ce126c33609a0cd02681321980ca8e5032809214886441201900470a3431818b0c5822831408a04486240fea7a2b7ada0ec65601ae8d5ccaa24869fa4ec8687311961494e4a01b50a1c066001 0x6c01c6b3286a0106831c6201c693345b0105a0105c01c59010673286892c673146301d66012560086603458010600105f01c5d01065330643306331c63334613286292c613145c01160008600285f0345e0285d0285f6205e3145d0085b0285c31c5901c5a01c5c3345b6345a31c593345893457930560105602855c385433150329483143c035530323b0292b01d240121a00847314410352a01d230121900852c38513314e31d4c31c4531432035370293101d2d01c22012180084f31d4431440035280293a01d2101217008433143f0293501d2001216008509404f6281d0104e6401f0281c0104d6204c3343e035340294b01e150084ac401b01049936486294762046335453294431e43314420323d0293301d2c01226011140083c9354192c326354062a3f6203e31e3d3143001e2501c3cc403b940286343a628399353892c376353662a356203431e333143294031640300402f6352e6202d3341f01d2c0082b9352a92c296352862a276202631425034249352392c226352162a206201f31e1e3141d02a1c01e1b0081a62919620183291731e163141501214008139351292c116351062a0f6200e32b0d31f0c31e0b3150a314090350802b070290601f0501e0401d0301302012010080001f 13 5 12 7 1 6
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0xe56328aa02150cd294964d3149a06930cc1e9983a3346b258b8c5170142d6204c62898021319a206343c63878cd0ec9a1c930360505b0e0a198940322987048cc494a00f6281ec8039880699a0d01e1b880324d85b148b6201666a2cca4598f0b314160642e4b053150a6201463c28c5056200994012c50264d444960863510c5421880418f08314112801d9003820076350cc4018cd03004069350b258158d42b15056200a628140d02c9a8392c06c6a0d8a81b100331e066280c0a8180f0300806c520988011948231e046280804810040293503258058d40b15016200265604c7c098f0131502628040d40815810290203e04078080e810130202404020080f80 i
def s13Tags := dagTraceTags s13Mask 40 (dagTagBases s13StockWords 0x8a4522914841209048242c964b25920381c0e070f0783c1e0f 0x3c34303030171f1f1d1c0101050504c0c0c0c2c34040404041 40) 7 s13Data
def s13States := dagTrace s13Mask s13StockWords 7 s13Data
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 21 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 109 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 7 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 109 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 16 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock16 : treeBlock 16 16 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 109 s13States s13Moves s13Links 0) s13StockWords 7 = true := (@treeBlock_merge 0 16 16 s13RootAt s13RootBlock0 s13RootBlock16)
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
theorem s13Block96 : treeBlock 96 13 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 109 s13Check = true := (@treeBlock_merge 0 48 61 s13Check (@treeBlock_merge 0 16 32 s13Check s13Block0 (@treeBlock_merge 16 16 16 s13Check s13Block16 s13Block32)) (@treeBlock_merge 48 32 29 s13Check (@treeBlock_merge 48 16 16 s13Check s13Block48 s13Block64) (@treeBlock_merge 80 16 13 s13Check s13Block80 s13Block96)))
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 8 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := 0x1c6ef7
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 8, s14Goal)
def s14Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 8 := by
  apply lowerRelabelMasked s14Rows s13Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x1fffff
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 11, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s13Fact, s14Fact, s9Fact, s10Fact, s7Fact, s8Fact, s11Fact, s0Fact, s1Fact, s2Fact, s3Fact, s4Fact, s5Fact, s6Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14, 16, 1, 6, 12, 13, 15, 17, 18, 19, 20, 1, 1, 1], rfl⟩
def s15Sample : (Nat × Nat) := (0x90102203078081a00078401a0e0602c0c0a0082428080981c2405088101e0306808180006840180e0302c020a0a02426080901c2205078101a03060080c00060400c0e0082c280a0982424080881c1e05068101803030080200, 40)
def s15Witnesses := unpackWitnesses s15StockWords [1551, 262145, 527878, 790534, 1053190, 1315846]
def s15Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xc06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c06c0c0681c0680c0680c0680c0680c0680c0680c0680c0641c0640c0640c0601c0600c0600c0600c0600c0600c05c1c05c0c05c0c0542c0540c0540c04c2c0481c0480c0480c0480c0480c0480c0480c0480c0441c0401c0400c0400c0400c0400c0400c0400c0400c0400c03c1c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c03c0c0381c0380c0341c0340c0340c0340c0340c0340c0340c0340c0340c0340c0340c0340c0301c0300c0300c0300c0300c02c1c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c02c0c0281c0280c0241c0201c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c0200c01c1c01c0c01c0c01c0c01c0c01c0c01c0c01c0c01c0c0181c0141c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0140c0101c0100c0100c0100c00c1c00c0c00c0c00c0c00c0c0081c0080c0080c0080c0080c0002c0000c0000c0000bff82bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff80bff41bff40bff40bff01bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bff00bfec1bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfec0bfe81bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe80bfe41bfe40bfe01bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfe00bfdc1bfdc0bfd81bfd41bfd40bfd01bfc04bfc00bfb82bfb80bfb41bfac2bfa81bfa80bfa41bfa40bfa40bf9c2bf846bf840bf7c2bf7c0bf742bf6c2bf642bf4c6bf481bf441bf440bf401bf382bf380bf380bf380bf380bf380bf380bf341bf2c2bf2c0bf281bf241bf1c2bf1c0bf181bf180bf141bf101bf0c1bf081bf080bf002befc1bef81bef02beec1bee81bee80bee80bee41bedc2bed81bed41bed40bed40bed40bed40bed01bed00bed00becc1becc0bec81bec41bec01bec00bec00bebc1beb03beac1bea81bea41bea01be9c1be981be941be901be900be900be843be801be782be702be682be602be582be541be4c2be442be3c2be342be2c2be2c0be2c0be281be241be201be1c1be181be141be101be082be002bdf82bdec3bdec0bde81bde02bddc1bdcc4bdc42bdc01bdb82bdb41bdb01bdac1bda81bda41bd9c2bd981bd902bd8c1bd8c0bd881bd841bd801bd800bd743bd644bd583bd484bd441bd401bd3c1bd381bd341bd301bd282bd241bd201bd182bd141bd0c2bd042bd040bcfc2bcf81bcd49bcd40bccc2bcc81bcc41bcc01bcbc1bcb81bcb02bca82bc888bc841bc801bc7c1bc781bc741bc701bc682bc680bc5c3bc5c0bc5c0bc581bc541bc501bc482bc441bc3c2bc342bc301bc2c1bc2c0bc281bc241bc201bc1c1bc181bc141bc101bc082bc041bc001bbfc1bbfc0bbf81bbf80bbf80bbf41bbec2bbe81bbe80bbe80bbe80bbe80bbe41bbe40bbe40bbe40bbe40bbe40bbe40bbe40bbe40bbdc2bbdc0bbd81bbd41bbd40bbcc2bbcc0bbcc0bbc42bbbc2bbb81bbb41bbb01bbac1bbac0bba81bba80bba41bb9c2bb942bb901bb900bb8c1bb8c0bb8c0bb8c0bb881bb880bb841bb840bb801bb800bb7c1bb7c0bb7c0bb7c0bb781bb741bb6c2bb6c0bb507bb443bb3c2bb381bb302bb282bb241bb201bb1c1bb181bb180bb180bb141bb044bb001bb000baec5baec0bae42bae40bae40bae40bae40bae40bae01bae00bae00bae00bae00bae00badc1badc0badc0bad42bad01bac82bac02bac00bab82bab41baac2baa81baa02baa00ba982ba806ba782ba741ba6c2ba642ba5c2ba4c4ba4c0ba4c0ba346ba340ba205ba200ba086ba041b9fc2b9f42b9f40b9f40b9f40b9f40b9f40b9f01b9ec1b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9ec0b9e42b9e40b9e40b9e01b9e00b9dc1b9dc0b9dc0b9d81b9d80b9d80b9d80b9d80b9d41b9d01b9d00b9d00b9d00b9d00b9d00b9d00b9d00b9d00b9d00b9d00b9d00b9cc1b9c81b9c80b9c80b9c80b9c41b9c40b9c40b9c40b9c01b9c00b9c00b9c00b9c00b9c00b9c00b9c00b9c00b9bc1b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9bc0b9b81b9b80b9b80b9b80b9b80b9b80b9b80b9b80b9b80b9b80b9b80b9b80b9b80b9b41b9b40b9b40b9b40b9b40b9b40b9b40b9b40b9b40b9b40b9b40b9b01b9b00b9ac1b9a03b9a00b9a00b9a00b9a00b9a00b9a00b9a00b9a00b9a00b99c1b9981b9980b9980b9980b9980b9980b9980b9902b9882b9841b9801b9800b9800b9800b9800b9800b9800b97c1b9781b9780b9780b9780b9780b9780b9780b9780b9780b9780b9741b9740b9740b9740b9740b96c2b9681b9641b9601b9600b9600b9600b95c1b9581b9541b9501b9500b9500b9500b94c1b94c0b94c0b9481b9480b9441b9401b93c1b93c0b9381b9380b9341b9340b9301b92c1b9281b9241b9240b9201b9200b91c1b9181b9141b9140b9140b90c2b90c0b90c0b9081b9080b9041b8fc2b8f42b8f01b8ec1b8e81b8e41b8e40b8e40b8e40b8e40b8e01b8e00b8dc1b8d81b8d41b8d01b8cc1b8c81b8c41b8c01b8c00b8c00b8c00b8c00b8c00b8c00b8c00b8c00b8b82b8b80b8b80b8b80b8b80b8b80b8b80b8b80b8b80b8b80b8b41b8b40b8b40b8b40b8b01b8ac1b8a81b8a80b8a02b8982b8941b8901b8882b8841b8840b87c2b8781b8741b8740b8740b8740b8701b86c1b86c0b8681b8641b8601b8600b85c1b85c0b8581b8580b8580b8541b8501b84c1b8481b8441b8440b8440b8440b8440b8440b8440b8440b8440b8401b8400b8400b83c1b8381b8380b8341b8340b8301b82c1b8281b8241b8201b81c1b8181b8180b8141b80c2b80c0b8081b8041b8040b8001b7fc1b7f42b7f40b7ec2b7e81b7c88b7c80b7c41b7c01b7bc1b7b03b7ac1b7a81b7a41b79c2b7981b7941b7901b7882b7880b7841b76c6b7681b7641b7601b75c1b7581b7541b7501b7500b7500b74c1b7442b7401b7382b7341b7301b72c1b7281b7280b7241b71c2b7181b7141b7140b7101b70c1b7042b6fc2b6f81b6f02b6d86b6d80b6d41b6d01b6cc1b6c81b6c80b6c41b6c01b6bc1b6b81b6b41b6b01b6a82b6a41b69c2b6903b6882b6802b67c1b6781b6741b6701b66c1b6642b65c2b6581b6580b6541b6540b6501b6500b64c1b6481b6441b6401b6382b6380b6341b62c2b6281b6241b6240b6240b6144b6140b60c2b6081b6041b6001b6000b5fc1b5f81b5f41b5f40b5f01b5ec1b5ec0b5e81b5e41b5e01b5d82b5d41b5d40b5d01b5d00b5d00b5d00b5d00b5d00b5d00b5d00b5d00b5d00b5cc1b5cc0b5c42b5c01b5c00b5bc1b5bc0b5b81b5b80b5b41b5b40b5ac2b5a81b5a41b5a01b5982b5980b5941b58c2b5881b5841b5801b57c1b5781b5741b5701b56c1b56c0b5681b5641b5601b5600b5600b5600b5600b55c1b55c0b55c0b5581b5541b5501b5500b54c1b5481b5441b5401b5400b53c1b5381b5341b5301b5300b52c1b5281b5241b51c2b5181b5141b5101b5082b5041b5040b5001b4f82b4f41b4f01b4ec1b4e81b4e41b4e01b4dc1b4d81b4d41b4d01b4cc1b4c42b4c01b4b82b4b41b4b01b4a04b4982b4941b48c2b4881b4784b4780b4780b4741b4701b46c1b4681b4641b4601b45c1b45c0b4581b4541b4501b44c1b44c0b4442b4401b4400b43c1b4381b4380b4341b4301b42c1b4281b4241b4201b41c1b4181b4141b4101b40c1b4081b4080b4041b3fc2b3f81b3f41b3f01b3ec1b3ec0b3e81b3e41b3e01b3cc5b3b07b3ac1b3ac0b3ac0b3a81b3a02b3982b3902b3882b3802b35c9b3503b3443b3383b3380b3380b3380b3380b3380b3302b31c5b3085b3041b2fc2b2fc0b2e46b2e01b2e00b2d82b2d41b2cc2b2b85b29c7b2981b2845b2705b25c5b2407b23c1b2303b2282b2106b2082b1fc3b1f81b1f41b1f01b1e82b1e80b1e41b1c87b1c41b1c01b1b82b1b41b1b40b1b01b19c5b1981b1941b1901b18c1b1881b1841b1801b17c1b17c0b17c0b17c0b1781b1741b1740b1740b1701b16c1b1681b1641b15c2b1542b14c2b1442b13c2b1381b1302b12c1b1281b1280b1202b1086b1041b0fc2b0f81b0f02b0dc5b0dc0b0dc0b0dc0b0d42b0cc2b0a89b0a02b0982b0902b0882b0802b0743b05c6b0581b0541b03c6b0381b0380b0380b0302b00c9b00c0b0081b0041aff44afec2afe03afe00afd82afbc7afb81af90aaf882af706af604af600af5c1af503af443af2c6af281af202af200af047af001af000aef82aee06aed82aeb49aeac2ae907ae708ae6c1ae642ae601ae486ae306ae282ae145ae101ae043adec6ade81ade41addc2adcc4adc81adc02adb43adb01ad908ad900ad843ad801ad7c1ad742ad548ad501ad443ad3c2ad303ad243ad201ad086acf84acf02acdc5acd42acd01acc82aca0aac9c1ac942ac8c2ac746ac6c2ac642ac5c2ac4c4ac481ac402ac382ac1c7abeccabe81abe80abe41abe01abe00abd82abd41abc44ab9caab981ab902ab882ab6c7ab546ab3c6ab303ab147ab044ab040ab040ab040ab040ab040ab040ab040ab001ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000ab000aafc1aafc0aafc0aafc0aafc0aafc0aafc0aafc0aafc0aafc0aafc0aafc0aafc0aaf81aaf80aaf80aaf80aaf80aaf41aaf40aaf40aaf40aaf40aaf40aaf40aaf40aaf40aaf01aaf00aaf00aaec1aaec0aae81aae80aae80aae80aae80aae41aae01aae00aae00aae00aae00aae00aae00aae00aae00aadc1aadc0aad81aad80aad41aad01aac43aac40aac40aac40aac40aac40aac40aac40aac40aac40aac01aac00aac00aac00aac00aac00aabc1aab81aab80aab80aab80aab80aab41aab40aaac2aaa81aaa80aaa41aaa40aaa01aa9c1aa9c0aa9c0aa9c0aa981aa980aa902aa900aa882aa880aa841aa840aa801aa800aa800aa7c1aa7c0aa742aa740aa740aa701aa700aa6c1aa6c0aa6c0aa6c0aa681aa680aa602aa5c1aa5c0aa581aa580aa541aa540aa483aa480aa480aa480aa441aa401aa3c1aa3c0aa3c0aa381aa380aa2c3aa203aa200aa1c1aa181aa141aa101aa082aa080aa080aa041aa001a9f82a9f80a9f80a9f41a9ec2a9e81a9e80a9e80a9e80a9e80a9e80a9e80a9e41a9e40a9e40a9e40a9e40a9e40a9e40a9e01a9e00a9dc1a9d03a9cc1a9c81a9c80a9c41a9c01a9bc1a9b81a9b02a9b00a9ac1a9a03a9982a9980a9980a9980a9980a9980a9902a9900a98c1a98c0a98c0a98c0a98c0a9881a9880a9880a9880a9841a9840a9801a9800a9800a9800a9800a9782a9780a9741a9701a9700a9643a9640a9640a9583a9580a9580a94c3a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a94c0a9481a9441a9440a9440a9401a9400a9400a93c1a93c0a93c0a93c0a93c0a93c0a9381a9380a9380a9380a9380a9380a9341a9301a9300a9300a92c1a92c0a92c0a92c0a92c0a9281a9280a9202a9182a9141a9101a90c1a90c0a90c0a90c0a90c0a90c0a90c0a90c0a90c0a90c0a90c0a90c0a9081a9080a9041a9040a9040a9040a9040a9040a9040a9040a9040a9001a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a9000a8fc1a8fc0a8f42a8f40a8f40a8f40a8f40a8f40a8f40a8f40a8ec2a8ec0a8ec0a8ec0a8e81a8e80a8e80a8e41a8e40a8e01a8e00a8e00a8e00a8dc1a8dc0a8d42a8d40a8d40a8d40a8d40a8d40a8cc2a8cc0a8cc0a8cc0a8c42a8c01a8bc1a8b81a8b80a8b80a8b41a8b40a8b40a8b40a8b40a8b40a8b40a8b40a8b40a8b01a8ac1a8a81a8a80a8a41a8a40a8a01a8a00a8a00a89c1a89c0a89c0a89c0a89c0a89c0a89c0a89c0a89c0a8981a8980a8980a8980a8980a8980a8980a8980a8980a8941a8901a8900a8900a88c1a88c0a8881a8880a8841a8840a8840a8840a8801a8800a8800a8800a8800a8800a8782a8702a86c1a8681a8641a8601a85c1a8581a8580a8580a8580a8580a8580a8541a8540a8501a84c1a8481a8480a8402a83c1a8381a8380a8380a8302a8243a8201a8182a8180a8180a8141a8140a80c2a8042a7fc2a7fc0a7f81a7f41a7f01a7e82a7e80a7e80a7e02a7e00a7d82a7d02a7d00a7c82a7c41a7c01a7b82a7b41a7b01a7ac1a7a42a7983a7941a7940a78c2a7881a77c3a77c0a7646a7640a7640a75c2a7581a7541a7501a74c1a7442a7401a7400a7400a7400a7400a7400a7400a7382a7302a72c1a72c0a7242a7240a7201a7200a7200a71c1a7142a7140a70c2a7081a7041a7040a7040a7040a7001a7000a7000a6fc1a6f81a6f80a6f02a6ec1a6e81a6e80a6e80a6e41a6e01a6dc1a6d42a6cc2a6bc4a6bc0a6bc0a6a46a6a40a6a40a6a40a6a01a6a00a6982a6941a6940a68c2a6881a6841a67c2a6781a6702a6682a6641a65c2a6581a6541a6501a6500a6500a6500a6500a6500a64c1a6481a6441a6440a6401a6400a63c1a63c0a63c0a6342a6340a6340a6340a6340a6340a62c2a6281a6241a61c2a61c0a6142a6140a6101a6082a5e0aa5dc1a5d03a5c43a5c01a5bc1a5a46a5a01a5886a5880a5880a5688a5680a5680a5641a5487a5480a5402a53c1a5303a5204a5182a5141a5101a50c1a5042a5001a4fc1a4f42a4e05a4dc1a4d81a4d41a4d01a4c82a4c80a4ac7a4a81a49c3a4885a4802a4686a4584a4349a4301a42c1a41c4a41c0a4181a4141a4101a3f86a3f41a3e83a3e41a3e01a3d82a3c45a3c01a3b82a3b02a3ac1a3a81a3a41a3a01a39c1a3981a3941a38c2a3803a3686a3602a3582a3484a3480a3480a3402a3382a3380a32c3a30c8a3081a3002a2f43a2f01a2e82a2d45a2d01a2d00a2d00a2d00a2d00a2cc1a2cc0a2c81a2c41a2c01a2bc1a2bc0a2bc0a2bc0a2bc0a2b81a2b41a2b40a2b40a2987a28c3a2842a27c2a27c0a27c0a26c4a26c0a2681a2680a24c7a24c0a2481a2480a2345a2340a2340a2283a2241a2201a21c1a21c0a2142a20c2a2042a1f83a1dc7a1c07a1bc1a1bc0a1bc0a1bc0a1bc0a1bc0a1bc0a1bc0a1bc0a1bc0a1ac4a1ac0a1ac0a1a81a1a80a1a80a1a41a1a01a1a00a1a00a1a00a1a00a1982a1980a1980a1941a1940a1940a1901a1882a1880a1880a1841a1840a1840a1840a1783a1741a1740a16c2a1681a1602a1486a1480a1441a1440a12c6a12c0a1281a1280a1241a1240a1240a1240a1240a1240a1240a1240a1240a1240a1240a1240a1240a1240a1240a1240a1201a1200a11c1a11c0a11c0a11c0a11c0a11c0a11c0a1142a1101a1100a1100a10c1a10c0a10c0a10c0a10c0a1081a1080a1002a0fc1a0f81a0f41a0f01a0f00a0ec1a0ec0a0ec0a0ec0a0ec0a0ec0a0e81a0e80a0e41a0e01a0dc1a0d03a0c82a0c80a0c41a0c40a0c40a0bc2a0bc0a0b81a0ac3a0a81a0a80a0a41a0a01a0a00a0982a0941a0901a08c1a0881a0880a0880a0841a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0840a0801a0743a0701a0700a0682a0641a0601a05c1a0389a01c7a00c49ff859ff809ff809ff809ff029fe049fd829fd029f98e9f9809f9419f8449f8019f5c99f30b9f2829f2419f2409f2409f2409f2019f1c19ef899ef809ef419ee059ee009ec089ec009ec009ec009ec009eb439e8ca9e8c09e6899e6419e6409e4879e4809e2c79e0c89de4a9de019ddc19ddc09ddc09ddc09ddc09ddc09db899db809db029da049d9c19d74a9d7409d4ca9d4819d3849d3809d3809d10a9cf479ce839ce419cb8b9ca069c9439c8449c7c29c7039c6829c5849c5419c1ce9c1819c1419c0c29be899bc0a9ba479b8879b8419b7c29b7c09b7819b7809b5889b5419b5019b4049b3c19b3429b1879b1809b1029b0439b0409adca9abc89aac49a9c49a9819a8849a8029a7c19a7429a6839a1d39a1429a00599f0499e8299dc399cc49990f998439950d994c199481990519900198fc198ec498a9198a0298904988439870598586984459834498244981c2980c497fc497f0397e0497a8e979c397942978c29784297783976c397681972cf972429714496e0d96d049694f966ca9621396143960c295d8d95d4195cc295c429588f9580295704955479540595343952c29520394f0c94e4394d8394d0294c8294b069474f9440d942869418493f0a93e4393e4093e4093d4493d0193c4393c0193bc193a85939459380593743936c293642932119310492fc592f0392ec192e0392d0492c049288e9280292743926c29229192202921829214191d8f91d4191d0191c0491b4391a8391a02919439188391745913ce913039124390f4c90ec290ec090dc490d8190d4190d0190c82909cb90981909029074790740907019050890500902c9901078ffc58ff818fec38fe428fd448fc838fc028fb048f74f8f6838f5848f4848f3c38f3038f2828f1848ed908ec848ea0a8e9828e7498e38f8e2848e0888de888dc498d94c8d58f8d24d8d2018d1c18d1818d1418d0c28cec88cc898cb848ca068c9c18c9038c64b8c6018c4478c3838c0cb8bd8d8bd418bcc28bc428bc408bb448ba838b8c78b8818b8028b7828b6c38b6428b5838b4c38b3c48b3038b2828b1c38b0468afc28af038ae438ae018ad438ac838ac028ab438aa058a9c18a9428a8c28a8818a8418a6098a5828a5028a4438a4018a01089f8289f0289e0489d8289cc38998d89902898828968889602895438944489383891c788d9188d0288c4388c0188c0088b8288b4188b4088ac288a8188a02889c1889038888288841887c2887038864388409884008818a8818088180881808818088180881418810187e4b87e4087e0187d0487d0087a8a8784987801877c18754a8750187308872c18720386fc986fc086f4286e8386dc386d8186b4986ac286a8186a028678a864cb86442863c2863c0861c885fc885f8185ec385c0b85bc185b8185949858c28584285840856488560185447854408544085401854008540085208851c18500784e8684cc784c0384b0484a0484847847c28478184741845c6845038450084482844028438284284840c7840818404183f4483f0183e0483dc183d0383c4383b4483a8383a028394383748837018358683502834438340183343833018324383240832018308683041830018300082f4382ec282e4282c4882a87829848288482784826c382681826418260182582823c782381821c7821c0821c082142821018208281e8881e8081e4181d8381d0281a8a81a4181809817c18150b814c181442813c28114a81101810828100280f8280e0680d0480bc580a858098480902808048078280606805048044380401802c58028180202800087ff827ff027fec17fe817fe417fe017fd437fcc27fc817fbc37f9897f9027f6c97f6037f5827f5027f4c17f2897f2027f1c17f1817f0c37ee897edc37eb897ea067e74b7e6c27e6427e3ca7e1897e1027df087de437dd057dc437dbc27db817da457da017d9437d7487d6c27d5467d4837d3847d3027d2047d1437d0c27d0427cfc27cf427ce837ce027ccc57cc037cb827c9c77c8c47c7077c6827c5457c4447c3c27c2857c2027bf4b7bec27be817bd457bc837bc027bb827ba457b9837b8457b6877b5c37b4c47b3c47b3037b2437b2017b0c57b0427af837ad497ac837abc37ab427aa447a7ca7a7427a7017a6437a5837a4c37a3857a2847a1847a0c379ec879e8179dc379a8d79a02798c57974679683795c3794c479289791c37908578f4578b5078750785487844478344780ca7800377f8277e8477d4577b8777b0277ac177a81778887780277608775c177581774c37724a7720177182771027704376fc276d8976d0276ac976985767c776742765c6764c4763c4761c87618175fc775f4275ec275e8175dc375c0775a08759827584575648755c2754c47540375286751c3750857500274f8274f4174d0974c8274c4174c0174b43749097484374648744c67424a741c27410373e8a73c8873bc373a077398273845736c6736037340873382732c3731467304472dca72cc472c8172bc372ac472a42728487278372702726047258272445723c2720cc720817204171f4471e8371e0271d4371a8b71a02719047180471782716457154471483712887114570fc670f0370d4770c8370c4170b8370b0270a437078b7070270682705c3705037040470286701846ff886fec36fe036fc866fbc36fb426fa446f9836f7496f48b6f4026f4006f3826f3416f2c26f2426f1c26f1816f0c36f0036ef826ed886ec066eac56e7cc6e7426e6836e4496e2486e0486df446de056dd046dac96d9466d5ce6d2cc6cd956c9906c8456c54c6c20d6c1046be8a6bbcb6b7916b6846b38c6b1886b0846adcb6acc46ab856aa846a8496a7836a44d69e9769b0e699086960c6924f68dd268acc686136828e67f0e67c8a6794d6758f672cb66e9166e4166e4066e4066e4066d8366c8466bc366bc066a4666a40669c266846668406684066840667c26674266740665c6665816650266443663c266285660886608065e8865c8865bc365b0365b00658c965842657c2657c065607655826550265386652c3652426510565004650006500064f4364ec264e0364c8664bc364a4664944648c2647c4647c064589645416450164404643c1643036428264241641056400463f4363f0163d4763c8363bc363989636cb6360363582634c363346633406314862f8762ec362ec062c8962c4162a4862983628c3628c0626c862642625c26234a6228362280621c36210361e4b61d8361c8461bc361ac461a03618c5618816188061841616c661507613476120561143611406114060fc660fc060e4660e4060dc260dc060c8560c4160c0160b8260b8060b0260a4360a016098260845607c260703605086048260345601c6601425ff485fcca5fa4a5f8875f6495f5835f4c35f3c45f10b5f0045efc15ef425eec25ec4a5eb445eb015eac15ea815ea805ea415ea015e78a5e7025e6435e5835e3885e3415e2055e1435dfc65de075dd825dcc35dbc45db815db025d9865d9805d8845d50e5d4435d3c25d2c45d2035d1825d0065cf825cdc75cd425cc835cac75c9465c8c25c8425c6875c38c5c2455c2405c2405c2015c1c15c0855c0415c0015bec55bdc45bc465bc405bbc25ba075ba005b9c15b9035b9005b7475b6c25b6425b6405b4875b3c35b2855b1845afc75af815af415adc65ad815ac845ac415abc25aa855aa025a9435a7875a7025a5c55a5425a4835a3c35a2c45a04a59f8359ec359e4259d8359b4959ac259946598c259842597445974059509594825944159383592c3592035914358fc658ec458d0758cc158c8158c4158c0158bc158b0358a8258906588825870658643584095834358244581c25800757e4757c0957a0857886576885748857249570c656f4656d4856c8356c4156c0156b0456a8256a80569c356885567c3566c456642565055640456382563025628256280562805628056202561435614056083560415600155d8a55d4155cc255cc055c4255bc255bc055bc055bc055b0355a82559c3556cc5564255544554c25540355208551c155142550c2550c0550425500154f8254d8854d0254cc154c4254c4054bc254b4254b4054ac254a81549c354942548c2548c054842544ce544425430554282542025414353eca53e8153e0253d8253c4553b8353b0253a8253a4153a4053a01539c15370b536825364153583535415328b5314553044530015300052d0c52c045288e528025270452682523cb52246520c651e4a51d4451c4451b835184d51783516c35138d512845120250f0c50d085094f5084450744505095048250345502c25000b4ff434fcca4fc034fac54f9c44f9424f8834f50e4f4434f3444f2834f1c34ef0b4eec14ed854ecc34ec814ec024e94b4e8c24e8424e5ca4e4c44e3464e3014e2824dfcb4dc8d4dc024dc004db824db024db004da824da414d70d4d6044d3c94d1894cecb4cd464cb094c9474c8834c8024c8004c7434c44c4c3c24c2854c2024c1434beca4be814be024bd824bc454b90d4b7084b6824b6414b5834b1904acd34aa0b4a70c4a5c54a4074a3434a08b49c9049b06499c54990349747496c24938d49302492c1492814920248f4b48ec248e8148dc348b0b48a044888648841487c2487424840d4804f47e0947d4347d0147a4b47a0147a0047982479414794047901478824784147609474864718c4710246e8a46d0646a4b4694446709465084648246441461ca4604646001460004600045f8245d8845d8045d4145bc645ac445a034588645841457c2457c04564645601455c145446453c2452854518444fc744f8144f4144e4444e0144d4344c0544bc144b0344a43449c2449034468a4460244543444c2444424424844201440c5440424400143f4343d4843d0143c8243b4543ac2439c443981438c3436c8435074324b431c24318143102430824304142f8342f0242d0842b0842ac14290742786425c742503423c54228541dd3418954149040f5540cca4094e4058f3ffd73fd893fa8c3f9c33f9033f8043f3143efcd3ebd03e7d03e3913e0cb3de0b3d9533d9013d68a3d3cb3ced43cbcc3cb033ca433c9833c4943c14d3bb583b80d3b8003b54b3b1503ac543a8ce3a4913a01239d8a39acb394d8390d03900338f4338e44387da37fa137a55374d6372c836e9136d84368943611e35d8e35c06357d135742350da34ec834a91349c3348c4347c4341d833a1f33514333c532fd032f8132c0e327d13250b3220c31e4f318d631452310ce30e0b30a10306cd304892fe592fcc62f7d42f54a2ef972ed882e8162e3922e2c32dd172dc432d6972d38c2d04d2ce092cc862c6982c1d32bd132bb472b78f2b2d32ae132a9532a5502a30929fcd29c4e2990d2960c2930c290c928d0f28a0c287c92848d2810e27b57277112725326e1126cc52694e2655025f1925ad125595252cb24f0f24dc524a4e2468f241d323e4e23b8b23a452374c2329322fcb22c0f22a08224d521f9521ad32178d211d720dd020a4e2068f202511ff4c1fb501f78f1f3121efcd1ec4e1e7d21e48d1e10e1dd8e1da4d1d6501d0971cb161c5d51c30b1bf4f1bbce1b7d01b6c41b38d1b04d1ab931a7511a4ca1a4031a14b19d5019b87197121931018e9218a121874b1840d17f9217bcf1790b1760c1728e16f0e16b8e1688c163d315f9115b511584c1550d1501414c4f1494c146ca1438d1400e13c8e1398c1368c1330e12fcd12ad4129461264c122111200811c4f119ca1194211883118411150d1118e1110210d8e10d4110a8b1070e102530fe8f0f81a0f2d50ee910e9550e4540df150db4f0d7500d3ce0cfd00cc4e0c7930c3510be150ba8e0b6120b30c0ae140aa100a70c0a44b0a10d09e4b09b4c09909095cd0930b0908a08d8c08a4d0835c07bde076d40711706a5b064d606091057a404ee304a52041a303adb0361302e20028d50221b01d92018d3011dc00b99007510005c00001 0x86900a10d118e2190010433c0688670cd10c700821a292c43406288680ca30ce314219e010433865086680730cc0142196034432402086680410cd19a6198630432802086618910cc49a2196330432805086480710ca18a2192008c32462886480210c849a2190624431c6388638ca10c6014218c93042bc65078900430b831a21866344314c64859188108f18f1e8201e4311870861a4b30bb4966174c384308c4085e99010bc19a608e040411c06885898810c118a615c03542b80528440079061004615a33442b465074080710c0008210e01c421802185600d10ac0142180c3842c062985f80a50bf00ea10e01242f801085e80710bc0081e7e01c42ecc4085d00790b9496216a92c42e0c4085518a10a918e216ec3842a063878780410b6620216cc3842d465078700410b46201e1a0103c3002078580410b44981e140103c2402078400410a318e214431c42cc03885980d10a1008214031c3c1402085924b10b100e21600103bdc02085598a309f1a01dec0103bd402077a0040ef30081de401042bc0207780040eef0081ddc01042786808570070eed008215a0104274668856004109c1941dd6010426c650775004109a1941dd201041f46387740040ee700861303283b9802184b8cd0ee500861263283b9002184b0c70ee300861283283b880207708040ee00081dbe0103b7802076e8040edc0081db6010c26466876d00410991941db2010425c68076c00410ab31a212a3403b5c02076b00410aa19e1daa0103b5002085530e10a7310215233642a066884a0ca0ed30081da4010424c6507688040ed00081e3401c3b380207668040ecc00821243283b2c02076500410a71981d920103b200207678040efb0081df401042986808528ca10a4008214a314417806b81c80a4e7d0046072334417408181c00d10a418a214603542880528508020f1900821403343b0c0207610040ec10081d80010424465075f8040ef90081df00104270c5184c0ca309719a612a334427c65184da5030921942136634c25863884d0cd109e61c613692c426cc408488c5105c01aa13a0323cd00247918044e7c0042138c40426d26884d2500f330086132340426465184ca5030996202132640426188084b250109761c212c92c424cc4084a8cc509218a60b60353c8803a73d80210943142128640424cc6884918d109131a2122934424003874f804108f61c211c620422803c74f004108e19a1d3a0104234038846004108d6202118c40422c66877f8070e9c0081d360103a680208458040e990081d300103a5c02074b0040e950081d4001041f468075d0070eb900e1d7001c3adc03875a8070eb300820fac403ac8020758804108a02020ec028422402181a0101088008210e01c421802083f0d0107400e20fa34041cc03883eb10107c1a020e401041c4038838007106f008210a01c4210020842b10107b01a2108c4041e868083c8d0107819420f494041e4c80841804108200820ee3284204020841a4db082314e10262042086528408c51080014a0fe00841e06288370048e7300420fc93041ac020835004107d62020d201041f0650834004107c19420cc0104194020832004107b00860f4629c1e4c4083d0ca507918a20f493441e4c6c83c0c51077019605e01139c001183b988107718a20ec33041b8068836810107501a1d240403a4408083600a106d4a020ea93441d1260835810106a02020e6c4041a40688340100e9002020ce034419808083780d307149ae0e092c41c4c6a8381880e7418a20e403641c588083280d107162020e09404190050833250106f49a60d002841a0038837188106c18a60d601e4190010836a4db06c31020d8314c19c03c8338048e7100420d692c41a8c4a834988106819520ce008419926d83298d706431020ca33541906287388020e8b00820c631c3a280208310c70e890081d10010418c638831a4b106231020c6c4041892807438070e850081d080103cbc0207978040f2f00820c20103ca8020816004106000820c0028417c051830188106018a20be008417863882e8c7105e19a20ba0104171880790004305b4a01e3e01c3c700207a40040e8100e20ae040411c03882b00a10550141e8c028c14406982700a305000e609e028c09405181200a105401a20a6028c08408181000a301e014603a028c14806882900a10510206036040413c05180d00a104e0142076040c06405082680a30170142074034c05803980480d0f18008600e034c01406980300d300501a5ffc034bff403882600a0f1700820b631c3c5802078a8042ffb01a5ff403441686387a28072ff901a20b8334416c6517fc00d105c3201e4431c417128082d8ca105c62020b6340bfc406878a004105a19a20b43403d100207a18042ff001a20b263cbfbc0817f700a2fed020209603441606817f580a2fea014209402841606697f400d2fe70145fcc034bf9403882480a2fe3014609001cbf880517f080a2fe00145fbe028bf7805082400a2fdd0142058034bf700397ed80a2fda00e5fac01cc14466982b250304d19420ac634c14063882a8cd105761c60ac92c4158c4182a0ca905418f2098314412c024824802105318e20ac93441552807a30ca2f4618e209401041506808298ca10544a020a8c40414c6818290d0105219460a4940c14988082919010504a020a2c384141258827188301819aa09a314412001082798a104f320209c634c06128082698d104c31a2098934412d280825b10104a02020943284124c69824007104949a209063440ac0687ea80d0fd401a1fa6040411c0387e900d0fd10141f9c02840a806882300d0fcc014205002841140388220071027014204c01c4114c528221881043194a04e31e4108628816802103218e2042040407c05080f00a101c00e2036034406805080a80d10140142024028410463880880a10100142082640403c05081f9902fbb01a208002840fd2788070072fba014207c01c403403880600710090142010028401c05081c8ca1005014207032840180507e20100fc20141f800283efc05080200d100301420040403ee408081e80d0fb701420780403ed005081e18d1000014207632940e862878d004502c00420760403ec00507d780d0fae0141ffe0283eac0507d500d0fa901a1ffc0343ea00687d380a0fa50141f4801c40e80687d18070ffc00e1ff203440dc63881c8c71038008206c31c3e800687cf8100f9d014206e3283fdc0507cd80d0f9a01a1f3203440d86687fb00d0f9601a1e340403e540507ca00d0f930141f240343e4405081b0c71037194206e34040d92807fa80a0f8e0141fe803440d46387c500d0f8901a1fe60343e180687f900a0f840141f060343e080507c080a0ff101a1f000343fc00507bf80d0f7e01a206a3343df40687be00d10351a01fde0403fb408081a0040f7b0201ef404040ccc787bc80d0f770141fd802840c86688188d00f7401a20603403dcc0687b900a0feb014205e3343dc40508170ca0f7000e1ede01c40c8c408178c50f6e0141ed802840c8c408170c50fe900f1ed601c40c4c607f400a0f6a01a20603343da40687b400a102f310205c3143f9c03c7b38070f660141eca0283d900507f300d0f630141ec40283d840687b000a0f5f0141eb801c3f900387ac807102d0081fc60283d600507ab8070f5600e1fc00283f7c0387ef0070fdd00e1fb801c3f640387ec0040f550141ea80283d4c0507eb80a0f5001420580343d3c0387a700a0f4d0141e9801c3f580387a58070f4a008203032840a92588010ca8ffe18a1fde0123f980117e718d50293102040335400463c7fe8c50fee0091fca00840ac07880a8cd2fce4a020263283f38c807ff8c70fce31a201c31c408c6508058c7102931a201431c40a98707e624c5029310203e33540a064c8110c78ffc18a1fd80123f9001081418d1027194204c31c408128080e8ca0fea008203e63440706387f480410254a0204864040952597d70c7502318a1ff001d3f8801081224b2faf19aa0443143fec03a7f08022faf32020466344088668810b0e1020496203e620401063c7f88044fe0004203c340408128080e8d010031a0203e934407066880f24b101d310200633540706287ef002101b61c203492c405cc408090ca500d18a20120293f7401080d250101931aa02c620405066a8060c50fdc004203292c406066a8058c50ffa00e9fb6008405cc6a80b188101319aa0143143f6801080ab0e10144962026620404464c8070c50ff70089fb2008404928080899010101a0201e010beed2788070cd2fba319201a6294030c408058ca500a18a1fb000840252808040cc1007020200c02840140388020d010031942008940401188080199010014a02004c3840052588001880faf19a9ffe3143fd80227eb8020fb731420006343ebd2807d70ca0fff31a1ffa6343ff92587fe9880fa71949ff83143f580107d398d0ffc1941ff43283fec6507fd9900ffa3201ff2c403fe06507f80040ff83201fec31c3fdc6507fb8d00ff64a01fe80403fcc0387fa8100ff201a1fe89403fd46507fa3100ff219a1fe69403fc86507f88d00ff14a01fe00283fc58807f80100fee4a01fd40403fbd8707f724b0f7931a9fd86203fb46627f58c50f794a01fd86343fa40687f40100feb31a1fce0343fa92587b70c74fe918a1fd001d3f9c0107f100a0fdb00e1fca6343f680387f324b0fe53101ebe3293f906287f180d4fe00149fc201e3f5c0247eb0020f5f31a1fb201c3f906507ec0040fe331a1fbe01c3f80c687ef0070fe231a1fc23343f812687ef8100fde01a1fba6293f70c407ed8ca4fda18a1fb20293f600107eb98d0fd61945f9ac38bef466c7d40c50f9f00e9ef60123d840107ea80f0fd119a1fa803c3f4d8717e724b0fce3105f5e32a3ebc63c7d38c50fd20191ef20123d7c0107d70c70fd14a01f8e3353e986287bc0048f5e0041f8e6403f186807e80cd4fcf18a1eba0083f38c807d68c70fce314df966203f086537de0c78fa418a1eee0123d700107e724d0fcd61c1f989313f2cc417e18cd4fca1935f6231e3e886297cf0074f760091eb60083f2cc697d60c70fc91991f8a329bf246347d08c50f750091eb40083f28c527e49880fc818f1eb20083db80207e39900fc618e1eda0103f08c687df8c70f6c0085f866293f14c417e08c78f820089ed60103d580117df0d00fc34a01f823403f118707e1a4b0fc23101f7c32a3e6803a7c00044f550041f803343f08c687df8cd2fbe49a9f8292c3f00c407df8c50f990089ea6008bef98807df1900fbd61c1f7892c3ed8c4a7d99880faf19a9f5a314be700527cc0044f520041f789403eecc607dc18d4fba3131f646203ec466a7d60c50f970089ea20083ee58707dc24b0fb73151f686203eac6287d50074f960089ea00083edcc807db3100fb51a01f686343eccc527d91880fb01949f463143e540227a78020faf49a9f6292c3ec0c407d70ca8f9b0089e9a0083ebd8807d70d00fad3149f586203eac6527d18c50f4c0041f546403e486387d48100f9400e1f5092c3e9cc537d11880fa418a1f220113d2c0107d3a4d0fa619a1f4ac3c3e906507d1a4c4fa218e9f423143d280107cc0c70f9e3201f2e31c3e818807ce98d0f9318e1f3631c3e7d8707cf24b0f9d3101f343353e706547c88c50f7f0091ecc0083e68c807cc8c70f7e0081f383403e6c6807cd2500f991a01f309353e5d2587cb18d4f953101f2831a3e4c6287c90068f650041f223343e340807c600d0f8800e1f200403e1c0387be8c70f8a0201f1201c3e3c0807c280d0f8b0141f1c0343e3526a7c824b0f8a19a9f1e32a3e386287be0048f8d6201f189403e146687c58ca0f8a3201f123403e2126a7c3a4b0f8619a9f0a32a3e106287c00d00f7f0141f043343e0d8807c08cd2f8049adf0492c3e00c6a7c11880f8118a5efc02abdf404c7bf0078f7d00d1ec80083e012807bf9900f7e0201efa3403df00807bdb0e0f7949adeec92c3ddcc407bd0cc4f7118a1ef2c403db80807bc1900f6d0201eee6343db00687bb18a4f753101ee03143dac0507b50100f691a01ee80403dcd8807b400d0f7249b5ee2629bdc0c407b88ca4f7018a1ede0363d9c0517b61886f6b3101edc31f3db46367b60c54f6b18a5ed401fbda40367b5004cf690079ed00093d9c0107b30070f640081eca0103d986687b28040f6401a1ec06343d8c6687a70070f620081ec292c3d7cc537ad9880f601991eb83143d6006a7aa80a6f5200f1e9a0123d2c0107afa4d0f5e19a1eba0103d706507a60040f5b18e9eb43143d5c06a7ac8098f5600edea20123d280117ac18a6f573101eb03293d5c6297aa0078f540095eaa629bd58c407aa8ca4f5618a5ea601e3d4c0247aa98d0f540201ea60343d48c527a89880f501949e9e3143d380647a680a4f4c0045e9631dbd286287a58074f4a0045e8c0283c4c02078f8100f430201e900283d1c0507a48100f4919a1e920303c7d8807a19900f480201e8e040bd20c407a40c50f470041e8c3403d186507a30ca0f4501a1e8a3403d100207a18040f430141e880343d0cc807a10040f4161c1e76620bcfd87079d0c50f400081e7e01cbcf806879f30e0f3d4961e703403cdc68079e0cd0f3b01a1e7401c3ce587879b0ca0f351941e6c3143bfc0227950020f381941e703283cdc0687968070f3618a1e6a0353c9c01179a9880f3518a1e500083ae803875c8070eb800e1d6e01c3cd006875a8070eb30081d640103ccc0507588040f344a01e68c403ccc0807998ca2f320141e643403cc466879924b0f313101e580083a1c03879780d0f2e31a1e5a3403cc18787428040f2e19e1d080103cbc02179724b0f2e3101e5a01139e587879400d2f2c0141e5801c3cb006879500a0f291941e500283cad27874324c0f2700e1d0603c3ca862879480c8f270045e526203ca46287940020e824995e4e3143c9c01079300d0f2619a1e4831c3c9406879080a0f2319a5e443283c886687920cd0f234a05e443283c8d8807900100f224a01e3e0403c7d88078f0100f1d01a1e380283c6c0387908c50f1c0041e423143c6c01079000a0f201941e3ec40bc7805078f24b0f1d3101e383143c6c01178d8c50f1b0041e3431c3c6003878c8070f1a0205e2e034bc540507898072f1601a1e320283c64c8078a00a0f1701a1e2c0283c5003878a80d0f180141e306403c5cc8078a8c70f174a01e2c3283c5d88078b0d00f154a01e283403c50c8078a2500f130141e263403c4cc80789a500f111a01de23283c4865078880f2eed0201dda0343c406817760cd0eec1941e20030bba40507748072ef001a1dfe31c3a7003877080a0e9900e1dc00283a6003876e8070edc00e5dce028bb6805076c8072ee50201db00283c2c05076b0070f0a0141daa01cbb880507698070ed200e1e1e01cbb900507688070ed000e1e1c01c3b1c03878380a0ec600e1e0831c3c180507628070ecf00e1e1a9303c28c80784a500f0c6201e106343a54680785b0e0f0a4961e126253c20c407818044efc0041e0e0403c1806877d8070efa00e1d8401c3c1587975f80a0ebf00e5d8201c3c0866975f00d2f011945d780283a500387808cd2ebd01a1e060283c100687819900ec41921e04940bc046507813100f014a01d760283ae405075b00d2eb501a1d6a028bae005077f8cd0eb400e1dfc3283c0006878000d0efd0145d620283ac403877f9880efe18a5d6601e3a1001177f1880efe18a1dfa036bac003c7580048e820041d5c01cbaac0507558072ead00e1d5401c3a480207488040e8f0081d5001c3a300207480070e8e00e1d4e010baa40507530040ea50081df801c3a900207518040efc19a1d420103be406977c00a0ea000e1df00343b3c05077d8100efa01a1df2940bbe065077cb100ef84a01dee6303b6065076b8ca0ef618e1d9a31c3bc8c687660c70ef449a9de692c3bd4c6c77598a8ee819a9dcc32a3b7c63a7618c50eba0091d5e0083bd188077a3100eea3201d9631c3bcd88077718d0eca18e1de49343ba188077830e0eef3101dca3363b0862875c8048eae0041de203c3bc18707771880ee019a9d823143ae00247568020eef4961dd46293bb8c4076f0ca4ee318f1d803143adc0247560020ee919a1ddac383ba8c4075f8c50eec0191d7c0293ad40247558020eeb6201dd49343ba52807701900edd18e1d660103ba188076f18d0edb18e1d640103b9c6507588040eda18e1db23403b9c68076c8d00ee71941dc43343b906807733100ee319a1dcac383b912587718c50ebd00e9d520083b892807678d00ecf1a01db43403b8128076e8d00ee161c1dc092c3b78c4076c8ca8ecf18f1d760113aa001076e0cd0edf6201dbc6343b6c66876d24d4edd4961db86203b6c6287538020eda6201db26403b618707689880ed71989d963143af00527530020ed531a9da06203b286287528020ed661c1daa92c3b4cc547691880ed41989d9e31d3b246287638074ea40041da66403b48c6876898a4ed03101d903143a8c0107679900ece1a01d9ac403b3126c76598a4eca3101d923293b206287510020ec73201d8c0403b140687620070ebf19a1d823343b0d2687600ca0ec24961d7e6293b04c407600c50ea10041d7e9343af8c8075e0c70ebe4a01d7a3283af988075e8d00ebc4a01d763403aecc8075da500eb53201d706403acc08075d3100eb731a1d640343ae587075aa4d4eb84961d6e6203ad866275a0c50eb56201d620403ad066875800d0eb34961d646203ac46547580020eab19a1d4c0103ab46687528040eaf49a1d583283a8802075724b0eab3149d5a6203ab062875500d4ea80149d5201e3a84010755a4d0eaa19a1d2001c3aa06687470070ea70081d520343aa0c6875380d0ea63149d4a6203a906527518c50ea20041d420283a800507500d00ea03201d409403a7cc6174c0d00e9c19a5d3c935ba7525874f18d4e9d3105d2e32a3a5c63c7498020e9e6201d363343a5463874f3100e9619a1d3a9403a6865174c18a4e9c3101d343143a3c0107470022e9b31add2c629ba68c4074d8cd4e961949d343143a3401074c2500e9961c1d3092c3a5862874a0074e8c0041d2ec403a58c6874a8d00e941a01d286403a512807490100e8c01a1d220403a3c0507480100e8e01a1d2693439d808074680a2e92314dd226203a486527488c52e9000f1d2001239d801174618a6e8f3101d183293a3c6297470078e8e0091d1a0083a30c687459882e8a18f1d103143a1c024745a500e850081d080103a292587449880e8a6201d12940ba20c407440c50e883205d0e92c3a1cc407430c50e8501a1d0e9403a100507418cd0e864a01d04028ba14c6b7421880e8519a9d083143a0c0647410020e8019a1d02c3839fc62973f00a4e7e00e9cf001239b001074030f0e730081cfa01039fd87873f30f0e7c0145cf601c39ec05073e80a0e7c31a5cf601c39f126873d98d0e7919a1cf4c3c39e587873c30f0e730141ce403439dd87873a2500e7601a1ce202839d587873a24f0e7000e1ce631439c001073930f0e71498dce031439c00107378070e6d0081cdc01039bc6687370040e6f61e1cdcc3c39b4068736b0f0e6c49e1cd601c3858c687350ca0e690081cd0010399cc68430804086000810be01021780207333d10e653215c94641b910c8172498d6e4331a1c4462036e863c4d50078e6461c9cc6c383988c6e73098d8e213101b7231e26a403d7263d12e4a4a15c90642269c039725b0e0e6031bdc88636397cc4072f0078e4f4a61cba01c3934c997089900e1131a1cb83283938c8072d8040e530241cb401c38812597080d04e1019a9b1432a33c46296438104c8701a934c02a24b805272c8078e5800e9cae01c217402438d802085b0085c1e640383cc6872b0ca0e550081ca8348394de8870f9882e0e19a9c1c329362063c6780c50e5200f1ca20123940020727bd12e0b1949c1631d33bc6286588104e4e01f125a035b214052642807485a0090e34008393469042c8040858008125a64032c589870f1882e1519a9b0e31e33b862964480d49a400f125801d215c02438c80208560081c3a92c36dcc547260ca8e4b194134602a36c063a6b20c70ce818a142a035284803a4c600708550090e3000839286807248cd0e481941c8ef443918c847008ca4dab18e99cc314aee408263900a4a0d00e90a80121c5c010723bd10e001949b5431d33946285098104c71014941801d214c02438b00208520081bfa31d337c6285050104a1101498de01d214402438a8020dfc18e99ba314282406b5db80a4c6e00e90a00121c500117048ca4cdc18a141004131b406b64200a4a0f00e909e0121c4c0107233d12dfa1949bf231d336c6295038104a0601ad8d602931a803a4270048712004109a010213002071db0e2e071a09bf03293368629640010492201a98d2029212c0243888020df618e109401038e58707228cd8e4419a1c8632831a00387213d10e3e4a11c6832937d463a66b0c52bb40209c54029319c03a42480487100041c84f44390467a7198ca4df418e99aa31432bc08271480a4c6600e90900121c3c0104238040e417a21be4628390068471f8d00e3e7a25c0832937c463a6698c50cae020d902035b1f405263280748460090e1c00837c063a6690c50cad01ad766029319003a422804870d0041c7a328211003871e0040e3a49a1c76f4438e926871c8cf6e061949bde31d33406296410106c7f01498c601d210c0243860020dee18e999e31432b006a63100748420090e1600838e06504208070e370081bda31d33386285c800708b00095c0434020f002071b30f0e334a6107601038c989841d0040e357a61c62940369cc9841c80408380081c68f4438cd87071924c4e314965c06336379063a6930c50cab020d74e035316403a41e80488af008906e0101c2801041b00408350081c6034c38bc6807180ca4de318e9a4a31432a80835d280d4e2501498b001d20cc0243848020e2f1949bc431d377c6386920c50ca9020d748035389005262b80748320090e100083778c506550d32ba41a018ac32832a00995d18100c550141bc231d37746386918c50e2e0209c5a03538b003a7158022c7b020195ec4c38a52987142500e2a7a21c52c38b20526c71424b0ddc18e999a314b1f006c4570048cae4a6195a940376cc507138d30e261a013f832832ad2987128d30e241a05c3cc38376463a6660c52b8501a98a001d20c40243838020e237a41060010b8758707110cd8e2119a1c40f44b7586526eb0c74ccb18a18a4041387c07d62680a4c4d00e905e0121c1801070f30e0e1d198dbb031d332462962980d6c4f00e905c0121c140106640c50ca7014905a0121c1001070e24f0df831a5ba434c1f580203ea8040df731a1c36628b7446983ea0042dcf19a0fa601037d86386f598a07d20081c2e94037a8c503e88040e196209c30c383869284706a4d8e0a3209c1063637fcc526ed1880dd319b1b4a31e32980835be00d4c3401492fc01e243003a3f600488a70088fa00101c0c01070cbd307cf0081c32f4c38312986f498a2dd019a0f9c0103861e98709a500de83140f9a010385d8803e60040e0a7a61b0631c1f2c0206533d30e124a01bca6282db005070abd10e144961c0e6423764c406e90d08da418f1a3e314adec08245680a497d00f121601d1fac02445300447ca0080e0400838586906e78cd07c90081c2af44384d2587001904dd83101b4631e3474628619010497c00f121401d1fa802445280447c80080e020081f1c0203e30040e1461c1c18935384d2586ff18d4e053151bae62037386546d10c78e120209862035ade80524bd807890900e8fd201222900223e280407000040f88010228c0207059900e111a41b9a3341f080207083d10e0c4961bac620383c67c6ea8cd4dcc19a1b4031e346c6286180104e0e01f589803525e803c48400747e800911440111f0402037f8020dcb19a0f800103835e987063100dca1940f7e010382d8986e48ca07be0081c0094c37f4c506ce8c7097700e0f7a0103829e986ff2500dfb3141b3831c25d80383de0040e0931a1b90334366c6384ba80707bb0081bf4628b7186806cc8c707ba0081bf264cb71c6686cc0c707b90081c1264c1ee00206fc9930e0931a5b8a3341edc0207021900e031a05b823341ed80207031932dbf19a0f6a0103821e987029902dc31940f68010381de8870330e0e053101c04336b7506536e10ca0d1818a185e041241c06b62480a47e700911420111ecc02037f0020e046265b803281ec8020701b130e021a61bc864c1ec40206f219307b00081bf464c371c6803d78040e006261bfa64c1eb80203d68040e017a21c00c3837f92586fc98d8de43151b8c336369863a68b0c50a04020d6ee035280803a3f300488a00088f580101bf40106fe19007ab0081bfef4c37f92806fd99007aa0081bf4c4137f58706fe24b0dfb3101b8a33634546285008106b7601a94060291f9402444f80447a90080df800837e9e986fca530dc419a0f5001037e1e886f7a4b0df731e9bd262037d86846ea0cd4dc219a1a24314b12c08362500d49040148fc801222780223d380406fb0041be894137b92586f41880d1118a194a041240c0523f1804889d0088f4c0101be80106fabd10df461c1be293637c12586f998f4de43149bce62037c86786e08cd8de41949a2031432900835ba80d4ddc014915801d1f8802444e00447a50080df200837c52986e00cd07a40081be09401e8c0206f7a4d4dee4961bcc62036fc6546878c50ded0209946035add005245580747e100911360111e8802037c00207a10081bd864c1e7c0206f5bd3079e0081bd4c4237a526a6f424b0de731a9bcc62036f86546f00c68de50209944035adcc05248000747e000911340111e7402037b8020de44a60f40010378c6986f10d007df00e1bc20103780c406ef8cd0ca1020d6e003537780226ee80406f60041948c4c37712984fe18c0ddb19811320103758c816de8cd079a0081bb06401e640206ed3100dd731a0f3001037658706eb24d4dd84961bae62036f46546868c50c2d01ad6dc0291f7802444c00447970080dea00837598806de0ca07960081baac4cb750c683ec8040dd57a60fb001037518983eb8040dd37a65ba09403738c806e518a2dc31941b7c31c3749e886e8b0f4dd061c1b9e94237312806e71880dc61a0db8e329b7086506de8c50c2b020d85802925c802447e80446f40041b9ac4137318806e5b0e2dca4961b9462037206826e48cd8dbc18a194004130a806a4b880488fc0088de6008b7198986e31930dc831a5b8a33437146384b80040dc76261b8c94c37146986e20cd0dc361c1b849403704c826e018a4dbf3101b7c314327c08361480a48fb00e8de4008b6f52806de8d00dbc1941b7693c369066840900a076f0080edc01036846806cb80d076d0080ed801020400396dbbd10db54961b7434236e46806cb00a8db84a45b40340368066840780a076b0085b5464c36dc6916d18cd080e0140ed401036c0c8040680a07690081b2a0281da00206d980f07670085b6cc41b6d18706db2504db44965b5263636a4c556cf8cd8d9f195193c04136cc07d5a280d4b4501493ea01d1de002444980447660080de000836d9e986d79900da73140eca01036d9e986d41900db519e1b3c3281d900206da3130dae31a0ec60101d8802064f3d30dad32011f201c36cde986d61900db200e1b62010b66c6686cd8ca080600e0ec2010b6a926a6d824b0dae3105b3a32a34186284f980d6b440149b2801e22a803a402807077700911240111d800203778020d9200e0ebe01034146283bb004875e0081b2201c1d740216d7a506da849adb5c92c36bcc826d418d4dae3105b3432a366863c6d68104dac01f13e4035ad080525a1007477500911220111d700203770022d981a00eb601036a98983ad00407590081b56f4436a98706d41882d9919b1b4c329340c6284f88106b4101a9850029364003c454007477400911200111d6002037680207570080eac01036a5e986d42500da73260eaa0103698c983ee80a07720081b4c94c1f700383b88040da66260ee001036812986cc8d3078d00e1b4694c36746983c60070da57a61b44940360c6986ce0d0078b00e1b48f4436818826d1b0e0da24961b4263d3678c406cc0cd8c24020d67e035363c03c44b807478a00e13e00111bb00106d03d30d9b1a60f1201c367de986cf1900d9a1a01b32c4136758706ce24b0d9b31b1b3431427bc08359f00d4c2300e9b1c01222580223c380406eb0041b32f4c3660c986cb9920d901a61b2c048363c0686ca0d00d931a01b2434c3655e986c88d02d90620db28c3836412826ca24b0d933105b2433636486546c88c52d8e01b1b1c02a34000106c83130d8f4a61b1c04cb61de886c698c4d75310567004130780526a680786ea0041a9601cb619e886bfa4b0d8c1a1566e041306c06a6a500a8d8b0088dd20083629e886c498f4d74310183e041362007d60d00d4c1a0149a9201e1ba00106c3bd10d8631e9ae4620b08408360e80a4d4800f0dce00835c4c406b20cd0c9d01a9a8e01e1b980106a00070d8561e1ac634c34fc0386b10d30d3e00e1b08f4c360c6986b08d00d3d00e1b04634358069869e0070d8231a1abe34c35786986be0d00d7b01e1a7201cb6018836bf30e0d804a09afc92cb5f4c6c6be98a8d811a1193804135ec07d59600d4b2c0149a7401e354803a69c00706e40041b00f4c357468069b8070d807a61afe63c342869869b0070d7e6261a1234c357066869a8070d7d7a61a1034c356c6806af3130d7c6201a680103271e986ad0d00d7b7a61ab234035e80386bc8042d764a0daee935b5cd2586bb1904d7731a9ae662035e06846ac0d00d7019b193604135a407c6b580d4d6901956560292cac03a3710020d766261aeec4035bc6806ab8cd0d766211aeac3835d126b6b924b0d6e1a11ad003e305c06b59500a4c1600e8dc200835d18806ab0d00d734a11ae462935c4c406b68d08d551941ace03e326805359480746e00041ab094035c126d6b798d6d6e314dada62035bc66a6b70ca4d6d18a1ad803e35a806a6b300c8c99014d64c01d2c9802236f8020c9b6261ad6c4035a86806aa0cd0d696215ad0935b59d2586b418d4d673101acc342354c6686b28042d601949ac031d355862860a00d6c12014982401d34cc02436f0020d643105ac631f357062a6aa8c52c1500fd64a01d354402669900486dd0041ac6c3835892626b0a4b0d6031b1abe336356c62959080d4c1000e9a5c012353c02269680406dc0041abcc42b5752836ae24b0d5d3209ab8620b56c6546ad8c78d5a0209ab203eac7805258f0074d2c0091a9c01134ac02036d8020d5849b5aae637b554c406ab8cdcd5618f9aaa314355006e6a980cac0f00fd63a01d303c02658e80446da004181c03435446806a80d00d4f1a61aa4f4c35386816a8b0e0d514961aa0620b53c66c6a78ca8d4e18a581a03630340546a6bd10d49620da90c383530c7a6a19880d4b1a11a9433db50066c69b0c50d497a65a7833434f06506998130d4849a9a8e92c3508c4169f8ca8d3518a1a6403434c40986a33d30d450261a6004035118856a1a4d6d424961a866353508c4169d8ca8d3b18f0dc631435040843a60100d2f01a1a5c04c350188269fb0e0d3e4989a7a92c34f0c6c69d8c50d2d0201a74f4c34040986960100d396211a70c40b4dd28369b24d6d354961a6e64134d8c6a69a98806e318a1a6804234ac06969924b0d333159a64620b4c46566988c7cd3018a9a5e314b4b805769680a8d2e00f9a5a01e34b001269580207450081a3e3281d1002068f0ca07430081a40340b47066868e0ca07420085a36334346c6503a08040d2a4965a5262a3488c416908ca8d0c18f12bc01e1d0002039f8042d1d1940e7c01034a989839e8040d1a1941a1431c1cf00206848c7073b0081a0e31c256003839d0040d0618e12ae01c1ce40206858cd0d171941a0831c1ce002068b0ca0d0318e0e6e010342065039b0040d051941a2a31c1cd4020694b0e0d284965a32336349c65468a0c707340081a2631c1ccc02168c0cd0d1218e0e6401034a5e986888c707310080e6001034986506880c7072f0081a50c4c343c6383970040d277a61a4c64034946806920cd0d230085a4492c3488c416870ca8d0e18f0e5a0101cb00206868c7072b0081a4494c1ca80203a400407470081a42c38348126c68e18d8d1919b1a16329345c63a68a0c70d0e18a12a40123478c806898c70d1b3201a2431c3485e9868e9900d1118e1a40f4c347d87068f2504d1b49a9a3a92c346868268b0cd4d181951a1a31433fc08267e00f8c0c01ad638029223803a4a880488e80088da60083471e9868db100d1a3201a103283458c806828ca0d1518e12a00103465e9868c0d00d177a61a2c940345468068a3100d134a09a24935344525868818d4d0f31019fc04133ec07c64c00d6b1b01491ce01d22340223690020d0e6261a1a3341d240383a30042d0c61c1a1892cb42cc6c68598aad0419b1a0832a340803c3930070d071a00e4a01c34286986818d0072400e1a18c4c34246986830cd072300e1a16f4c34206986828d02d0a49ada1292c3428c6a6849882d081951a1031e3404025683a506d0349ada0c92c341cc8268198d4d063105a0a32a341463c67e8104cfa01f13dc035ac6005258c0074d0000911180111c800203680020d047a61a069403409e986808130d0002019fe32833f46384f68070cfe18e19fe64033f863867e8d00cfc19419ee01033d802067d0c70cf900e19ea01033ec63867a0040cf300819f864033ec63867d0d0095d00e19f001033e46804ae8070cf800859ee935b3d925867b98d4cf631019ea335b3d065467a0c78cf318a12ba012b3b98706760d06cda19b1998314331c07d58b80d4c0600e929401223940223670020cf262019de33433c58706758d04ccb18a198c03e301c06a67800cac02014980401d252402447200446cd00419de94033b4c4166c8c78cca18a129001233b98706750d06ce519a9992314331407d60400d6c0500e928e012238c0223658020ced4a119d234133a06526640c50cc401f192e029251802447100446ca004198603c330807867630e0ceb49ad9d492cb38c65466180f8c0101ad618029300003a4f400446c900419d6c4033a8c526749882ce218f198403e325805358580749e70088d9000824e002166e0ca0cdc18e126e010b394c526741882cdf18f198203e27a805358400749e3008926c0101b180106718d32cdb1a019ca940338869866f8d00ce74a019c834c33786806708d30ce661c19ca92c336c65466000f89e901ad60c0292fec03a4ef80446c500419c034c337466866e0d00ce431e197e03c338d26a67124b0ce131a99c062032fc07c64a80d6b0501493ca01d2fe80223620022cdb49a99be92c3378c7c66e9880cdc195197c03e277806b58200a49e100e97f20111b0c01166db100cdb32019b292c3344c4066d30e0cd0310197a03eaffc06b5ff00a48db00e97f00111b0401066cb108cd531a999e62032f007c64a00d48da00e97ee0111b0001066c18f0cd84a619a8940335cc8066b30e0cd549619a863e334cc546691880cbb01f1926035ac0c0526668074bf60088d7e008334cc8066918d0cd14a119a0629333cc4065d00f8cce01a9924029ac0803a5fa80446be00419269403334c816651880cca18a199892c332cc536649880cb901f17e2029abd403a5f800446bc00419969343328c846648c74cc818a197003e324403b57a00446bb00413b8010331d87066324d6cc54961986341330066b65e8ca8cb918a196e012331988066298a4cc43101984341330465365e0c78cb818a196c012b30d26b66124b0cc331a9984620b2fc65465f8c7acc049ad98292c3300c6a6609882cbe195197c31e32cc0206602500cbf1a6197c34032f526a65e24b0cbb31a9974620b2e4c5365c1880cb91949970314b2dd26b65b24b0cb731a996c62032d466a65a0c50cb301a196264032c86904698070cb1626142a635329cc4064e8c78c9718a13b601e2348038509b130a0a32613b201c2824c804ec0070a0832613ae01c281de99503a530caf4a0995892c329463a64a0c50cb07a2195ec3832b926c656a4b0cab194994831d324c6286572530cad4a0590493532b12586518c74c9218a195694c3284c506550d30ca91a01950010314988162998a4ca7310192231430c929865298a08c800e194cf4c30c528065118a08c700e1860f4c32806684630070c2f326593e334281189850099309d500e5896c4132958706522504ca34961944620327c66c6508c98c9818a185a640b0ad8986159930ca031a593e334327c63846180409f332013a801c3279e984f919009d300e13e2c4c30912984f78d309d1008183ef4cb08526a64ea4b0c9a3101938f4c326d88560ba4d6c9a496182e6353268c4064c8d088ba00e193031c3030c8064c0c708b800813dc3402740020603b1008b60085810629325cc4064b0d049ea194d92831e32446284e780488b50085802935b25925860098d4c96310592a32a325463c4e680409e94a0192a34c27786804e60042bff49a992892c324cc6a6491882bf1314d9226202fc46526488c5092232018d2634afbc0986480d22bed01a18d031c31e8c6863098a0c8e7a219066423150c406198ca4c2218f1812314272c03c6478d20c8e7a21426641314cc406190ca4c2118f1810314272803c63c18d0c5f31418bc6283228c806468d20c8c7a218a4620322c67d6180cd4c30194983e31e301c6284e48078c8a626190c94c3174c515f700d0c884a018b86283225e886401908c50310115a329307863c6030c50bef02155e0040272003c4458048bed01a1912f4432212586389904c77315189e620307463c6028c509c700f111401231d4c5064324d4c8849618e063531f8c546271880c1c18f18063142fb005557780a09c600f1112012abb406957600d0888008190a6402fac068643bd10c8649618e862a3134c406260cd4c1a18f18043142fa80684e2807888700917d203431ccc505f400d0c8662017ce02832158985f300a0a1362618e294c2844c6863798a0c1518e138001cb1b4c6863698a0c1418e137e01c31c128063618a0c1318e55c603426f803864218d0a0f314182431c2f940684de8072a0631a18d6628af7c0804dd0072a07326137201c31a8c984e20102be001a137001c3210c984e180d2a074a658da93431a8c9864218d09bc02057bc034320528063e9900c7c02057b2034320929863f9932bd701a57b8034320de8864130e0c4b194985e31d2ffc628640b130c7e32057b60283201e8863fb0e0c7e31018943292ff862863d80dabda014110c01231f58995ec00a0c7c62618f634cab840815700102adf02055bc04031e129863a1930be402018f494c31dcc9956e8100c794a018ec640ab7006863c3104c7a61c18f292c31ccc6c6170c74bfd18a17c6036ab6c0684428048c787a618ea64c31d188263bb0e0c7649618ea636312063a5fe0c50be201b55b4034221002463a3d30c7332617c203431acc985f00100c7162618de64cab5c0806393d10c7161c18e092c31a8c6c6140c74bfb18a17be036ab580684418048c6e32055aa034ab500806369930c704a018d8640ab4c068635b104c6f61c18dc92c31b4c6c6361880bf918a17bc036ab400684410048c6b7a618d494c2f74068634bd10c6349618be6413174c406248cd4bf818a18d00422f680684408048c664a098c492c3184c8262e1880bf718a1100012319de8863330e0c6549b18c892c316cc4062c8ca48ac18e97ec3142f6406d56780d087f00918ca94c2f600686322502ace01a18c6935318925863018d4c5a310115631d2fd46285c80100bd7015559a02821f802462fb104c6161c18c092c3178c6c6238c74bf318a17ac036ab3006843e8048c5f7a618bc64c317526a62e24b0c5b31a98b46202fc86285ea80aaacb01410f80123165299562810087b00818b034c315c68062b0ca2ac402018aa01031492806269902bd401a18a6940313cc8155c00d0c5461c18a4935314d2586168c74bf118a18a4c403145e9062718d2ab701418a0c38313526a627a4b0c4e31017e03142f5005555b00a087a009189ac402f4c0516183130c4c4a6520e6343124c506160ca08750085860c4c312cc686158ca0c4c6261894634af4806843a0040c4c7a610e6010312d2986251930c2918e10e401031258995e880d0871008188e628aacc08062418a2ab2020189064caac40806239932ab0020188634c310868061c8ca0c461a61870328309cc5061d8d30c3e1a0187432826dc0506228d30c361a01882334311068061e0cd0c43620988cc3830ecc8262298d8c44310184c31e26d803c621bd30c42626186c6403104c686203104c3f61c187c64130f4c6c61e1880c2518f136a01e30ed29861d1930c396209870c3830dcc8261b18d8c35310186094c2410c506160d00bd2020186494c240cc5061a3d30c314a012006282db009955780d0c2e314555c04030cde886183104c3261c186292c2810c8261798d8c2d3101856336309063c6060c509b400f1860f4c30a866955680d0a044a61406628308c63955501009b300e185e64c30a46685e880d0c2e326555204030b4c8155380d0c2c626185664c30a8c686148cd08fb18e13e264c30906684d90070c28326553a04021e40504d8807087000813e2c4c30a12986138cc0c23194553804021e00384378040c28626553604021b80206139930c261a6184a34026c00386122530c231a6553404026bc02060fb130c1a4a657a0040308589860ea530c151a655320403089e8860fb104c2161c184063d305cc4060fbd30c141a61838940304c68154c00d0c1e7a21834c41307587060e24b0c1b31e982c6202f4006d54b80d0c0e00f1834f4c30486985e780d0c11326183234c30606806080d32a94020182e9403058c806078d02a9301a182ac38305126c609a4b0c1231b1822325304063a6078c50bce01b552403430340246072530c0d0261818328223865154880d086d008111a31caa400684360040c0c32011ce31caa3c068603a500c0232011b63282fe06395e680d0c084a0180a64023686505fb8c70c044a018166402fd06506050c70bfd19417e631caa38068604b0e0c0749a981092c30046824f48cd4bff19517e231426b8024603b100c0331a17e431caa3405060330e0c0249a980a92c3010c7c6019880c001a097f63352ff86545fe0c78bf018a179a02aaa300504d68048c026201798028300528060019009e519417f431caa240684f4a500bfb32013c23282fe463954400d09ac00817fe6402ff86815e580a0bfd32017f8340aa1c0685fda500bfa1a617f2340aa180685fc24d4bf749617ec6352fd4c405fa0cf8bf319a97e43142f2c05554280a0bf131a17e0334aa0c051578b130be831a57b83342f8c6505eb0c72bee4a017d86402f9cc515ed8ca0bd518e17def442bc58825f730e0bed4a117d49402fb0c405ef8d06be419b1388335af806535ed0ca0be218f17a8314af480525e80048bcd00417d6c412fa98805f4b0e2be84a0d7ce92c2fa0c825f39880be51a097cc336af846544e18ca4be118f538631d2f4c6285e78048bcc00457bec4c2f7cc985f298d09bc1a057bc334a6f06505ef0c70bce00817c8c4c2f8cc985f10d30be119a17c0c4c2f7d2985ef0d30bdd19a17b8c412f6d8705ed2500bd932097b06292f5cc405eb0d04bd518a57a20292f2c0115ea2500bd41a017a63282f498985e88cd2bd062617a064c2f3cc685e70132bcd4a0179a3402f306515e580a0bcb0081782c382e64c6c5c29880b7b1a0967031e2c5c6285780100bca1a415dc0342bb406857600d0bc87a217646422e10c405b58ca4b3618f16283142bac0845410100bc91a415020342f21e885e1a4b0ba1320971e62a2e0cc405b50ca4b3518f16263142a0006853f80d0bc4320178e34829f80685e33d10bc2496171a62a2e08c405e28cf8b7919a96d03292ccc63c5888c50a7d01a14f80342e30c5053d80d0bc462614f40282f092985c598a0ae901a17869402e28c505e124d4bc349617406352eacc545c01880b3218f16203142ba005453a00a0bc262014e60282f05e885e030f4bb8320977e6322df8c405bc0ca4b3118f161e3142b940505df18f8bba31a96fa6202cc063c5870c50bbf49a977c92c2ef4c545868c50ae401514de0282ef003853700d0bbb00817429412ee92585cf98a8b4418e964a31c2c206285db18d0b9d314164831c29b40685d02500b9c314164631c29ac0685dc24d4bba496176a62a2d0c63a5910c70b0718a15c402a29a805056b80d0bb97a2177092c2e6cc545bb8cd4b4118e960c3142b580685db9930ad501a173464c2b480685db1930bb8620176a6402b440505dbb0e0b9a320976c6292ed4c405bb0ca4b0418a15a00282ed1e885d9b0e0bb031a97526202e9c66a5ba8ca4b0318a159e0282ecd89856700a0bb132097506202dd06525810c50acd0141764f442ec58705d798c8bab31016e43292d9c63a5808c50aca0141760c4c2b240505d7a530bae326175a31c2b200685d63120bab320158e0282ea927c5d4a4d4ba849616e231d2c006285630070ba7626174c63c2b140505b818d0ba51a617483282b100685d18040b9b32615860402e858985cf9930a670201744f442e858705d024b0b9a31b16ca3292d0063a57f8c50ac201b14cc0342e78c8053280d0a64020173a64c2e812805ce1900a6301a1736c412e7d8705cf24b0b9d31b17386202d9063a57e8c50ac101b14c40342e6de985cd2530ac001a1732f442e4d2585c69904b8b31016de3352d8c63a57e0c50abd01a172e9412e492585c79904b8a31016c431d2bec6285cc3d10b9761c172c9362e552585c49880b8819496c231d2be862855e00d8a5d01a172c94c29700685caa500b9402614b40342e4d26a5c924b0b8e31a96fe6202d8063a57c8c50b9102117200402aec05452c80a0b8d620971ec382e392585c618d8b6618e95ee3142ae806c52c00d0b8d7a6171864c295c0685c5a4d4b8a49617126352dfcc4057b0c50ab901514ac0282e2129852a8100b5d314170e34c2e186805af8ca0a54020170ac382e08c6a5bf1880b6e19495ea3142ad80505c198d4b7d31015e83142e118705c124d4b8349617006202d7063a5798c50ab501514a60282e0988052900a0b817a4170063429400505bfb0f4b7e31496fa6202bc862855a0078a4f00e16f8f4c2de98985b998d0aaf01a16f6f442de98705bca504b7849616ee6412dbcc545b71880b5b195167e31e2c706285bcb130b7231a16b43282ab00685bcbd30b784a016e26282aac0505bbb130b7631a167c31c2aa80685bbbd30b7632616eac412dd18705b9a4b0b7232096e26202dc06645ac8c78b1b18a16dec4c2d6063855400d0b6e4a0154e0282da12985b198a0b5b1a0154c0402da92985b118a0b6d7a616d29402d78c505b60130a4c01a16cc628292c0805b5bd10b6862096d4c382da52585b29904b6731b16b86202d6866c59e8c78b1a18a154a03629280685b43d30a4901a16ca94c2d90c5059e0c70a4802016ce64c2d6466855200d0b66326148c0402d958985b21930a4502016c6c412d898705b0a504b6049616be6262d78c405ac0cd8b5d19316323142a8c06c52200d0b5c32014860342d6d8985ad1930b5919a16b031c2d506985a98d00b4a19415440402d5c6985a48ca0b3b314169834c2d3c6805a58ca0a4002016ac34c2d1c6805a90cd0aa101a16aa3402d3466851f00d0b5462096aec382d30c825ab18d8b55310167431e2a8006c51e80d0b547a616a6c4c2d1cc805a918d0a9f01a16a2c412d418705a79904b4e31b169a6202ce463c5a62530b4b32614760402d298825a4b0e0b48320968e6362d18c4054f00d8a3a01a168264c2cfc68054e8100b44326168064c2cf466851c8100b4332014700342d15e985a11900a3701a1682c412d118705a02504b4349616846202cf866c59e0ca8b3b19316303142a7006c51b00d0b417a615360342d0189851a8100b3f626167c34c2a6806859ea530b3c1a614680402cecc9859d0d30b391a014660402ce1e88599a504b31496166e63d2ca8c4054b80d0b354a0966092c2ca4c405928d00b367a21666c412cd587059924b0b3431e96506202a5806c51900d0b337a6164834c28c40685992500b231a0145e0342cc526a59824b0b2731016443342a5405451700a0b2f49e164234c2a500685900d30a2d020163e64c2cb86985968d00a2c0201658f4c2c7868051580d0b2b62116549352ca525859418d4b27310164c3422c7466854980a8a2a014164a92c2c90c565919884b22310164232b2c8063e58f8c6cb1e18a963a3142a4805451480a0b1c19a15220342c6865051400d0a27014163031c289806858d8ca0a90014163231c289406851200a0b1c4a016363282a3c05058d1900b1918e14460342c6068051100d0b1761c16226352c3cc405860d04b0619a95f831e2bd462854600a0b1331a961c6202c2c6825840cd4afb18f15e83142c4928058b1900af8194162a31c288406858a30e0b1149a962692c2c48c7c5881880b0a1a095fe3352c0465457b8c78af318a151602a2880050588b100a1f01416206342bd863850e80a0b0f314961c6202c246825868cc8b07194960031e2bc86285450078a1c00e16189352c2d25858518d4b09310160a32a2bf863c54480a8a1b014160c9352c2125857f98d4b07310160832a2bf463c54400a8a1a014160cc402c146985820d00a8601416069352c092585808cd4b0018a150a01c2bfd28057f0d30afd1a014320342bf126a57da4b0afa31a95f26202be067c57b8cd4af618a150802a286005057a98a4af431015e63292bc86285418078a1700e15e2641a9ecc525739880ae11a095c03352b6c66856a0ca4acc194157e31e2ae062855980d4aae01495320122a38010577a500aea320d4e66292b98c405718d04ad319495963282af863c55b8c50aad01495300122a3401057830e0aef49615dc63729f4c6a5749884ae531015da3372b5866a56f8cacada195158631f2af463c55b0c50aec01b956402b2a9803e551006ca9d009952e0122a440125460020aeb7a215d4c382a0528453ea500a7b31495d06202b0868256c8cd8ad219495943282ae863c55a8c50aac014954a01d2a580245458020ae94a015d064029ccc505638ca0ab918e15ce9352b9925857298d0ae419f15c43352b606545688c74ac618e15683142aac03a54a8048a8a00415c2c412b8d87056b2500ac232094da6292b88c4056f0cd8ad0194158231e2aa805254e0044a9200815100082b85e985703130adf4a615bc34c2b7588256e30e0adb4a015b46402b6468352b8c74ad818a15620292aa403a5438020ad762095acc402b5587056a2504ad349615a46412b44c405680d00ac018f15360112a18010567a4d4ace496959a92c2b30c6a5659880aca19a959232b2b2064e5638c54ac618a158a02b2b1004e558007caa4009954200f2a400125428020ac3626158494c2b046985600cd0abf620957cc382af528055e1904a5c31495766202ae868252b8ca4ab918a15500292a8c0225420020ab849a956e92c2ad8c6855a8cd4a5218e95683142a9c03a5418020ab3626156494c2ac46685580ca0aaf61c155c9412ab52585561904aab31015543412aa46545540c78aa718a15340122a3c0105533130aa532615483342a8c6385513130aa131a154004c2a7c06854f0070a9d626153834c2a6c66854d00d0a996209530c382a5d28054b1904a31314952a6202a506525498c50a9202015229402a4065054780a0a8e49a951a92c2a30c685458cd4a1f18e95143142a2408254400d4a87015150c01d2a140385420048a830041504c382a0526e53ea4d6a75496d4e492c29ecc5653a1880a8019b94cc335a9a46575300ca8a6418f94b031e294c62853f80dea4e015d484027292c03e5250074a39009946401228a00125100020a7e62094fac4029f187153da506a7349614f664129ccc405368d04a7a19b54ae32a295c63c5290c50a31009143e00829e4c805360d04a7818e94ee31c294462853b0074a30009143c00829d526b538a4b0a7431a14e662a29ac66b52f8ca8a6318e94ac31c29406285248074a2f009143a00829c8c525389884a7031014de33229a86535340c7ea5e18f149e31429b8067526807ea4100d947001328b80245138024a1c00454cc935a9ad25b53524b0a6631a94da62b29b0c4e5359884a6a31054c432a298863d52400aea40013949001f290003651b0044a29008144c0092868010534b104a6861c14ce9412999280532a4b0a6432094c662029886805308cd8a4500e946a011286401053024d4a5f49694bc92c2974c6a52e18aca5b31394b46212964c4052c0cd4a5719594ac314a91c05751f809ca5500f94a801b29180265220044a250049430008a94cc535281886a4f31014a6329294863e5288c6ca5018a949e314a90c03f51f006ca43009947c00f289001250b8020a4e620949ac3829312585259904a4a320149262029206825238cd8a4618f148a31d29106385218c50a3400914460082909882520b0e0a40320947e63628f8c405198c78a3d020147803628ec03c51d0072a39620d470c3828e528251c24b0a37310146c340a8d466c51a8caaa3401b546603228d00545198098a220045464935a8bd25b51724b0a3231a946262b28c0c4e5179884a2e310545a32ba8b064e5168c7ca2c18d945631528a862851480d2a2849ad44e92c28a0c6a5139880a2619ad44a32a289463c5120c52a23015144601e288802551098cea20314d43a621a870c405108ccca20194943e31f287863650e8c54a1c18a1436035286805350c807ea1800f1432013286002450b80209c801a139204ca7140804e280d2a134a6541864ca7280994e380d0a154a01424640276c08150b3d10a164965416642282cc544fa0c749eb18a54106342820c5050b30e2a1349a942a92ca828c544f98c749ea18a540c64ca710080509b130a113261428f44284d87150398d8a0419493e231d27a46285081900a0f32653860342814c804e101009c1014141c634276806950798d0a0f314137e040a6f40684de80a2a0c49a942492ca844c5450718808aa18e93c6314a700054435804aa066209422c38284125850798d8a0318e93c2314a6f006c435004aa0549ad41c92c2814c6a50718809e018a537602a26ec03c4348048a07326537204ca6e00805063130a0a32613b204c2835e8850630e0a0631b140a62028086524540c749df18a537403621a002450499009d8020141064c275c098505bd10a076209414c38282525850418d8a0118e93bc314281de985032530a054a013ac0402811298501193089719413e031c26d00984330040a044a6140262827bc6385023130a03326140494c280cc5044b0c709b301410ca010280989850099309d502610c801027f86994fd8d009fd19a1400340a7e86684ff8d329f71a013f8328a7f988350030e09fe4a0940092ca7fcc6c4ff98a89fe62613fa94c27f0c504fdb1049fa61c13f294127e12584fb98d89f631513e264c27c06684d901309b101a13e664027500804fabd309f232011f204c274c0804fa3d129f1620d3e6c3827c52824f9a4b09f231053de33627bc6544f70c509f162613a404027c12984f78d309d1026135e02827b86384460c709ed02610c601027b86804e801009ed1a013d264027a06984ef8d009ae020135a02827a8c684f38d309e319a139e0342788c804f60d009dd02613cc34c27ad8714f4a4d69ea49613d263527a8c414ef0ca89de18f13d294027946984f08d009e41a613c033427380694f424d69e749613d0635279cc404f30cd69e519513ca31e27906284e680d29df49ad3c692c277cc6a4f198809e219f53c232a278463c4f00c509dc021535802a26b003c4efa5009de1a0139804027746784ee00d09c97a653ae334275c6514e524d49db49613b4620a7646544ea00449cf0045384935a7692584e118d49da31053ac32a275863c4e900449ce0045372c4127658704ec24b09d731b13ac314275403a4e600209b44a613aa32827440214d931069d461c136494127512584e998809d218a53a203627440544e800209d0008535c935a73d2584d718d49cf310139c31427340814e600a89cc00f1392c4c27152984dd0d309ca626138e94c27006984e5bd109c96209394c382708c404dc8cd89b4014936401126b80104e4bd309bf1a6138c94026f86804e43d109c5620938ec3827192584e218d89c1310137033621e403a4d880449ad004138af4c270cc684de8d309c4326138663426f06984e125009c1320137634026e98824e030e09bf49b137c92c26f4c6c4de0cd89bb18a136e02526cc03a43c00449ac0041374f4c26e52984dc19309b7326136031c26d80984da81009b44a6136634c26bc0204d931309b14a6136003026bc0504d725009ad3201358040a691e884ca188097d014902401d25280104d5992081000e5346f44264d2584d501089a9020135002a269c0384d33d109a531f1324620a5e806a4bd00a480f00e92920082691e894ce1904991310134603da5f0052407007494700413426352640c404c60cd080d00e928c008a689e884d124b093f0041344c38a67126a4d0a4b0998310134003124f80114d03d109a061c533e042a6780804cf80d899e01a1338c4c262c6984cebd1099c61c132e62025e405249e802098a1a61312340266cc684c40d3099b31a130e34c2618c984cd0130999020132e6402660c684c28cd299749ad33092c265cc6a4cc188093c004132e94026106804c1993095a014132c01c265587c4ca30e099249ad32292c263c0824c980c497800e927400826498804c10d00991314932062026046504c70104939004531e935a6392584c798d498e310130033425000104bf990098d00e1314335a6206524c40c7498218a52ea02925d403a40300449370041318620a62c63e4c28c5498118a52ee01f25bc026402804496900792ae00924d80104c5b0e098a49b131292c2620c6c4c38cd898418a130c02525d003a4b68044932004530a92c2614c414c20ca898418f130603d25b00224988022981310130431f26046284c000d497f019d2e601f25cc0264a9802493000412f494ca5c80803c6807097c4a612ee34c1e300384bf3d3097b4a012ec3401e2c0384bebd1097a62092f8c3825ed2584bc990497831012e403625ac03c3ee807478a00e12a200825e9e984ba8d3097101a0f1201c25e52984bcb1309741a612f064025cc6804bbb0e097649612ea63625d063a4b98c5097001b12d40121f700223c3804095000452e4c4c25c8c984b898d097002612d603425bc6804b70d0096d1a612d8340a5bd8704b7a4b096e31052da33625b46544b60c5296a01b12d402a25a001a4a7002096b4a612d404c25980994b1810096501a12d2640259c0814b100d296961c12d292c25a063a4a68c5296401b52be03425900544af80a096832652ccc41a59d8704b32504967496129800825998984b2a5309641a612c6c4125898704b0a50496049612be340252c0114af30e095e49612b2620a54806c4a900a894f00f0e4c01c2560680392807095c32412a20281c900384af313095b32412ae3341c8c0384ab0d0095532012ba010a5718834adb0e095c4a092b692c2550c804ad00446f17a412b2c4c254c6684a001029584a0d2ae92c2560c824ab98809561a092aa33e25506784a98c5295001512a001e25380243a48044720008129a00e2549e984a89900950020129ef4c25380804a68d0094c0205296034252c0514a424b094831012763141c8869049c00d094a61c1292935a51d2584a18cf893d19a9274314252588049b81009484a1128e6292518c404a10cf893e194927231424d80504a28cf093501a128a64c24d06804a2010294349ad28492c250cc6a4a1188093319a1282035250001049fb0e293d49ad27c92c24f4c6a49f188093c18a127a94024c808049e0cd093101a0e42c3e24ed28549d18a6939310127432924e462849800a293831bd26c62024e066e49b8c7c93618a126a03724d006649980ca93200f926401324c4012498002292c7a25244642244cc404858ca48e518a125e64824b4c804973d10911310521033524206524720c508d3026125ac4c24b1e89494190490f3105214329238c62849518d490e31011c43142348069495bd1092b496524e642249cc5447c0c748e018a52486342490c50495b0e292849a925492ca498c5448b18808f718e91be314a48cc98494313092632611a204c24a5e8849430e092331b122a620241865247a8c748dd18a124a640234008049219308cf026124ef44a48d88249330e09254961248636241463a46e0c529237a6124694c23380984913d1091d496520e335241063a46d8c509204a0923892c240c63a46d0c509217a21240c38247d26c48f24b0919194920431d236462848fa53091e4a0123a935247125848d990890118e91b0314246808448ca5308ff314123034c245c6804748ca0915320122c634233406948aa4d6916496122a6352458c4046b8c509154a01198040a44926b48824b08d618a1228c3e244d870489250491149ad21e92c23f863a46a8c5091162011960402440c8248798a490e31011a83142328050464810090d008121094c2410c5147e8d0090a4a6120662823200984863d309094a01200628231c080485bd109086209214c382425258483190490731b11fc62023f466c47a0c788e818a1210f4c23f066846301309064a6120a62823cc63848399328fb19a120cc4c2414c9846281309046209206c382409282480a4b08e9313120062023ec66c47f8c988e718a11fc640231008147eb1308fd32611f8634a3ec66847d8c708c302611ea64c23d066847b99008c202011f4f4c23d8c8047c81308c102011f0f44a3d588347bb0e08f54a091ee92c23d8c414798cd88f319511cc31423d589846001308bf02011e894c23cc69845f01308f01a651dc34023bc6684790d028ed19a117a04023c46994750d008e919451e0c41a3c987047825048f249651e263623c4c5447831308ef4a611d262822f009847731048ed61c11d894123ad25847518d88e9315117604023a065045d00d08e618e11ce31c22e406847419008e718e1170040239868045b81008e561c11c8935a38d25846e8cd68db19511aa314239188045b01008e331491c4620237c65346d0c788d418a116a0282378c804708d008b402011c0c38a37526b46fa4b08dd31a91be620237867d46e0ca88dc18f11ae314237528046e0d008b302011b6935236925846c98d48d831011ae33422c806946b18d68d5314d1a8620235866a46a8ca48d418a1162028234d8714678ca48cf18e9196314a31805246300748b600411a4620a34463e4668c548ca18a519001f230802645e803c8ba004916a008234587046824b08cf31b119c336233062846280748c00089166008a33525846698828cc195119831e22fc02245900228ca310119631f232862846480ce8c400f918801322e401245880208c861c118e92c2318c6c4628c748c418a118603622f802445c00228c261c118492c2304c414600cd88c0195117e314a2f806c45f00a88b7004517ac3822f525945e00da8bb01a117802a22ec05145d24b08ba3101172314a2e005445c00788b7009516a62022d863e45a8c508b4019d16601f22cc02645900248b1004115a634229866844580d08880141146028a2886804510cd2887020110e034a29466944500d08aa314112432821ac05045418a08a019a1120328220c06843400a089f19410d403422080514508d0089e194510c040220405044e8ca0880014115862822bc66844e0ca08ae01a10fe02822acc5044d8ca08b002610fc02822bd29843d80708ae4a6113201c226065043d00a08ad7a2111c31422b1282455a4b088d18a115064c225c66843c80d08aa3201152640a2a188345530e08a84a0915492c22a4c4144b0cd88961951118314a1e006c43c00a88a8626112a32821dc0504478c7086700e112831c21d8038451253089e31450e8040229529844e98a08a77a611489402268c504533d108a2620914ac38229125845019048a131b1130620225c63c44a8c508a302150ea036219803c4513d3287301a114094c227cc5044b0c7086500e114264ca1c4068450313089f32610c801c227988244eb0e089c4a0913692c2268c4044a0c5287201b113202a2260c8044ba5308961a6112a6402250638448193087001a1124640224de984489902890620d124c38224128244924b0891310111e314a1bc06c43780a889062610dc028223c6804470ca086d014111831c218c0384468c7086c00e111c64022346384460d008874a6110262821d40804452530880314110a63421f4c50444a50087c3141116f44221d88244530e088949611066412218c6c44218a887a31010f231e21dc628444010887401b10e001e21b4010443bd3087301a110694c21a8c6844118a087818e10de01c2218c9843900d08854a6110864c220d898441193086e00e1102c41220187043fa50487e49610fa64121f0c4043b0c5087101b10f602a21b001043d19008794a610f034c21dcc8043b0c7087562610e864c21ccc684390cd087118e10e094c21bc6984370ca086d32010d831c21a0c9843300d086b32010d464c21a4c81434310686b61c10d094121ad25943518d886a31510d2620219c62943280d886501510c600821a189843200a08671a010cc94c21946984320ca08631a050aef44a12cc84418988082b194902431e1ff86293eb01087eb0148f940281dbc03c3a200208621a44faa04c21800813e980d07c90140edc04c21780803e200a076c00e0f860282185e893eaa50486049ad0ac92c1db868242f8cf885e19ad09432a20c062841400748100090ffa0082168c8042c81027c201a0f840282175e88417988085c19f504e335209c6524078c787fc18a10b60429fa006b3e080d07e80148f820281dac03c3a080227c001a0f80028216989842c00d27be0140f7c01c216589842c0cd08577a250a664120b8c414150ca480e18f0ff631421580853f500a67c80140ed401e1cf801042a98d482d310101a31e1fe86283b4807873d004509e634213cc504030c727bb01a0f760281d84039429a4d485549650a262a205c63a4028c707f718a4f7a02a1ddc03a3b00070739004509c64c9ee40803d780a075b00e10a6c4c2144c983d700a075a00e109a0341eb40503ac80708547a210a6c382138c6c4128ca481518e8fec31421480853dd00d87e60148f580281dd003a3ac007073700410a06401eac0503ab807084f3264f700341d58039427310485161c10a092c213cc6c4120c747f418a4f6e03621300543bb00a475e0140fca01d1ea403839a802284e7a6109c94c9ea00683d4007084d4a6109834c212de88421a4b282619a904631d1fcc628425010a7e701acf6603420f00543f200747a700e0e64008212128242124b082218e8fe431420ec0543f180747a600e0e620082125e8842430e084649b108a92c21006524108c747f118a108e0429ed806c41c00a883d014906e0281f8803a3d2807072f004108c94c9ec806841b00a07a400e108a940211009041a80a07a300e108693521092584100c747f018a108203e9ed40543f080747a200e0e5c00821012983ce007081e31410683341e6c65041f813083e020107a94c1e8003841e310483b61c107493120e525841c1904837320106c63620d4c4041a006481d0088fde0081f7c65041981308320201062c3820bd26b41724b081c18e8fdc31420c006d3cd00a87de00e8f2e01c1cac010417b1027960140f2c01c20b8c5241698807ed18a4f3201e1ca8010413a53082331450363409e5008041525308223141058f4c20a528040f98a082b7a2104ec4120a9870414a4b0825320904c6362070c4040d8cd881418f100231420a00853ca80d875400f0e52008209de9840d0cd279301a104a94c2090c504098c7075300e104c64ca0646693c880d0825626104864c1d48038411b10482261c1042941208125840f988081919b103c32620006293c900d881d0150e500082070c8140db13081b3261034634a06466840c8c7081532610283341e4006840b99008187a6102c640a05588340bb0e08154a0902e92c2058c414098cd88131950ffe3149e3c06c3c780a8727004102ac4c1e3805040a25308131a61024f44203d88340730e081131e901462020400853c680d87dd0148f140281c90010407bd308061a64f120341e2405040724d480d496101262020146693c600a8723004100834c2031e984018d0080b6215014935a02525840518d480931010103422008668403810a7880150f1001e1c84011402a4b0806315900a620a0106564020c7c80318a90043149f700573c380a87dc00f8f0e01e1d2401239000208011940f0c0281ffc6383a8807080018e0f0a01c2004c804000c707ff1a00ffcc381ff126b3fda4b07f91a08fec3359fcc6543f70c507fd01b4f0802a1f6c03a3c000707500090d9e0081ff18803c100d277f0140efe01c1fecc523fd18807f81a08fee3299fc863c3f68c5278300f0e9e0121b300113fca4d67f84960ff26351fe0c413fa8ca87f518f4efc02a1df803c3a600427f649acfee92c1fd8c6a3fb98827f41950fe831e9df40543be80787730088e960101b1c0103fb25007f51a60fe83401d380503bd807074a0080fe69351fc92583f898d47f03104ef802a1fbc03c3ed004477a0080d840089fb8c533f698807ee1948fda3149de403c3bc80486bd0040fd094c1f90c513ec81007ea4a60fc66281fb1e983f4a5007e03140fd6f441fa18823f530e07e94960fcc6411f9cc6c3ef18807dd18f0fb63141f6406c3b900787480040fd0f4c1f600683f3253077631a0fca6281f706383b880707e73264fae0341f998983f2993077000e0fc8c411f8d8703f125047e14960fc06201f686283eb80d87a00150fbe0261d1c0103ef19007dd4a60fb834c1f6cc803ed0c727d96260fb264c1f60c693eb8cd07d718e0facf441f552843ea24f47ce4960fa66421f04c803dd0d047af18e8f4e31c1e686283ca80d478d0090f080081f352583e419007bd1a08f5c31d1e986383cc8c5078c0090f060081f1cc983d08c707820040fa4f4c1f18c803cf0c707d16210fa0c401f3d2823e724d47cd4960f986421f14c683df98a87cb1a08f783351ed06543d50c7479d18e0f303141e2c0243c080207ca61c0f929371f0526a3e424b07c73158f8c6211f14c403e20cdc7ac19a8f7232b1ecc6543d88c7c79718a0f860371e500563c8004c78a0090f0c0091e000103e131047c16200f80c381efcc403dd8d047be19b0f703291e586283c980a47890090efe0081ee98823deb0e07bc4960f586401eecc6c3db8cd87b01950ebc3281ea46383c780447870080efa0081ee9e983dc99307b831a0f6e34c1ea06383db31047b561c0f686201ecc6803d90cd87920148ef80081ec4c983d80d307a018e0f5ec411eb98703d6a5047ac4a00f5692c1ea8c403d48d007a819b0f4031e1e380223bd80207a749a8f4c92c1e94c6a3d218ac7a33108f446201e846563d00c7c79f18d8f3c3151e746283c880ac79c00f8f3601b1e140123bd002079a49a8f3292c1e60c403cb8cd07961950ef20081e558983ca193079331a0f243341e446383c8253078f1a60f1c3281e358823c630e078b4960f146401e24c6c3c40c507870200f0c6401e146383c224d47834960f0462a1e04c403c00cd077f1950efc0411df406a3be00a874e00e8ef60111de80203bc80207743260ee40341ddcc803bb19307787a60eea6409dd18833bbb0e07744a08eee92c9dd8c6c3bb18a87753100ee63149dc406c3b880a87460040ee8c4c1dc00503b98d007724a60ee234c1dc06503b7bd1076b620ced4c381db8c843b698f47643100ed83421d606813ad8cd87540148ea00081dade983b08d3275619a0eac3281da926a3b4a4b07633100ec03349d686543a7802075f1a60ebc3401d380103b43d3075d1a00ecec421d998813b2a50676449acec692c1d94c823b218d47633100ec43421d706693aa8ca875518f0e9a0089d6126b3b024b075831a8ec262b1d80c413af8cae75e1950ebe31f1d7863c3ae8c5475c18a4ea602b1d4c03e3a8802474b0040eb6c411d698703aca5047584a00eae92c1d58c6c3aa8c5075200e8e940081d512983a98d307521940ea23409d4126b3a7a4b075031a8e9e6209d386543a70c7874d18a0e980401d2c0693a500a874a00f0e900281d246383a3007074700e0e923401d20c803a38c707461a04e8092c1d08c563a01882738195ce6832a1ce063e39a0c7872d18a0e4c0129d0d26b39fa4b073a19ace6632a1cb062839280487456208e88c381d0d2823a0a4d673e4960e783411cdc66b3990ca872b18a0e5201d1c9002436780207427a60e82c401d0128039f990473e3148e7a6201cec68239c8ca673118f0e543141c8c024366002273c49ace7692c1cf0c6a39d98827361950e6c31e9ce928339ba4d67394960e746411cdcc6a39c98827351950e6a31e1c9c02239000406c70040e70f4c1cdd28039b0d307351a00e68c401ccd28239924d47314960e606411cbcc6a39718807280088d840081cb5281396190672b314ce546201cb06823958ca472a18a0d7a0081ca4c803940c707271a00e4cc409c9528339224d67234960e4a6411c90c6a391988072219f0e423141c8006938cb0e271119b0e0e3141c0803a37500486ce0040e3ef481c79e9038d0cd071d61e8e38c3c1c6d8703830c526ff0148dfe01d1ba0024366802071a4a00e32c389c5866a3828c5270100e8dce0121b2c01038c0ca470418a0dcc0121b280113898ca071318e0dbc0109c58c5238c188271518f0dde0111b7402036300227121a00e2c9401c5468038bb0e07164960e2432a1bf403a37680446c50040e283341c4c68138924d47154960e286201c4c65437e00446c30044e24c401c48c80388b0e070c3104dfc0291bec022360802070f31a8e166201be8022360002071061c0e1e92c1c38c54386988070a00e8df20111afc010387190070d31a0e186291c2cc4037c00446be0040e146401bd8638384810070801a0e0e92c1c18c5338298806f50088d780081c192683828c7470418a0d760081bfcc8037d8c726f401a0e026401be8638381b10070031a0dee31c1c0987037fa4d47014960e006201bf466a37f0ca86f518a0de802a1bb002436980206ff6200de60281bf4c8037e0c706eb0080dfc3409bc805037ea5006fc1a00df69351be925837c98d46f83100dee3141bc805437b00686d20040dea3349bd128037a0d006f31944de40281bc80203768d006ec0140dde3341bc5e9037831006ee19a4dda9359bbd25837698d46ef3100ddc3149bac05437580786d00040dda9401bb0c8037581006ea61c0dd09359b9d2583748cc46e118a0dd0c401b7808037398a46e63100dc03141b7405036e01006e57a40dc8c401b6c068371b0f46e249b4dc26299b80c403708ca46e018a0dbe0361b6805136e98806de18f8dba3149b7003e36e004c6db0048db40089b6526b36c24b06d931a8db06201b5c66b36b0ca86d618f0daa3149b5005436a00786d10090db2f481b4c03836c3d206d77a40da00101b59e9036900406d57a40da8f481b4c66836900406d17a40da00349b3cc5336618806cf1948d983141b1c05336100786c20090d7a0081b3d87a36724b06cd314cd966201b2406a36280a66c100f0d780081b3526836630f46cb18e8d943141b2006a36300766c00090d760089b24c5336418806c91948d903149b1003c36200486c761ecd8a6299b18c403628ca46c618a4d8601e1b0c02436298d06c40200d860341b0987a36098a46c03100d7e3291af862835eb0f66bc18ecd763141af003a35d80226997a24d2664399f4c8432898826491a18c7632917e063e2e28c7858f18a8a8e314936008721581044c601486dc01f0c2403c157807425300983f6012058c01035d49426923268d6e6419a44c6a32818826481a68d723491ad46833230cd463a1948b8831e151462926b81346b80250d5c041935806a26280a430800f055c01d07e80240b100226926268d6ec419a6187134818d85f71a68d6634118d46522fa8c7454418a06da04d1ab408321480d44c101486d801d07e40240b080206b69284c90c4d1ad588334bb0e05f73268d6864a1accc8333d98d864f3104c8a33617d063c2c68c506ac020c850035130005218300782ac00e83ee01209480220fb00401600044d2cf449a3d28733d250864e4960be662a1ac86843588d006b01950d5e3280c1405526bb1346ae620cd2ac380db4c9a356990667931b0c9a6201ab068231a0ca45c118f0a86314935406c1b580782510090d572501a84c803550d246a01a0cc6633518cc6522a00c505060268d5204a1a6c08325f80d44bf014855601d07d40240af80206a87a28d4ef441a98c8632618806a51a18d4833f98c866a3190ca45f218f8b8031e162c62a29f8c506a302189960411a8807d25f00d44be01486d401f0c1003c155007425000983e801205780113188cd46311948a7c314141409b25e80d44bd014855201d07cc0240ae80206a16260d3e33598bc6523178c7453d18a0a0804d0aa008234d00d64ba014897401d07c80240ae00206a07ac0d3e64007c402034f0d3069d1940d38010141a4b034dbd602a83260d346401a65e8834c190e68c3208c966201a5c68634b0cf66391948be231f16fc63c2c40c5453a18a0d2a043934408326200a436900f860601e0a9c03a127804c1f000902b60081a50c6a32518805f018f8b7c31e161c62a29c8c5050301a86d001f0c0803c153007424e00983de0120568010344190268631a0d0c62898b066a3160ca45e618e8b4c31c14c86281b201344b8020c96c03512d80521ab80742e700e03dc012056401134624d46944964d1262a98b86562f28c745a518e0b0631514c46281b180d64b9015c82a0290d5803a173007024d00983da0120560010349c9406926270d2294e1a40c9d342993068f1a4cc54341187c6522f00c7452f18a496804d92cc0821af80d449b01486a401d07b00240ab802068c6260d1264c18786522ef8c7452e18a0a0404d0d7806a24d00a435100e83d601205580103420cd461d1948bbc31d14b062828081364110208cfe03512640521a800741ea00902aa0081a39e88346b10c68c61c0d0a6361a2c6873158cdc61c1948bba31d160462a2958c5068a02186b804192d406f20800d4498014869e01d09300260f480481540040d1064c1a1cc8030d8ca45dc18e8a54314140008320780d4497014869c01d07a00240a980206863264c52335176c63a2948c504ff026892a04192c806a1ad00a434d00e83ce0120548011342b10468961c0d109361a1d25834318da62819b8d0632b178c65230c8c7457f18a8a4c3140d2c08325880de40b01a8cfc02b0d50052249807424b00983cc0120544011342bd306854a64c30335186063a2928c504fe0268694041924806b1a500a449200e83ca0120540010342316068332c03c80101a086983408d006800080a02f5819fd8b033f196067d7a20cf894319c9282336a4b067b1a18cf433d989066a3348cac61718e8af8315148862833c810e4ad020c954035197005614b80a449100e8494013078c0240a780206764a08cd892c19a065630b0c7457b18a8a4231413f408232d80ac296014892001d09240260f1004814e0040cf0f4419dd886339310467661c0ce293619c125833a8d0c67419ecc4e33719946563320ca461518e8af23151478628339810c4fc020c960037902806a32c00ac657014891e01d09200260f0804814d0040ce4f4c19c52993118cd46631948c2831d147462827d81364ac020c952035195805224700741e0009029800819c12803378d246621948c2631d147062827d010640901a8caa029123403a0ef804814b0040cdc94119b526a33624b066b19fcc4c32b184863a2bc0c5451b18a0cd404113e406b25780ae408014891801d091c0260ef004814a0040cd2f4d19a1e88333b0f466661c0cca94d1991298331a5086624964c44342198464a3068c7457718a09f004d900808232980a448800e83b601209180220ed00401490040cc26351830c5230598a05763100cc034c197c68027b81364010208ca4035121c0520ec807865e0088cba010052001032e3d3465b7a20cb4c4d13f1899256310865961c0cb094d195d29832b25086554960ca8331194c6523290c9460a18e8a3431492a0084122804865161c0ca0937193126b325a4b064f19b8c9c33198246563030c7457318a8a2e314193406e24180d6486015c7d6029120003a122004c1d8009028e00819318813028ca460518e8a2c31413d808224100d647f01488fe01d075c0240a3002064b3148c94620982063e2b90c5451518a09ea029921403f1f5007424300983ac0120514010324c9406486270c8ec49190187032325386324a60c5664d187cc5230b98a06093100c8a34e98106833000d005d618f0ada31491f409b23e010446a01485c401e0a1803a0d700482310088340010051001031fb0e06394a60c5c64d1878c5230b18a06083100baa31e15b062827a013446901485c201e0a1403a0d68048230008833e010050c01031c2560611314033c01015ac6280d6004819d0080c8925818dd29830798a019c0080c86f4e1909e98320b1346406208c7ec3818f929c31b250063049b0c7a64d18b4c8231298d861a3148c1c628181cc403008cd85d418f0c7804d13cc0831f280d446801485c001e0a1003a0d5804822f0088336010050801031dbd1063a6218c64c4118e587031c24dc6374968c6c92c18d4c8630e190462a31b8c486361884c56303188060419b8c00336176463e2e98c7857118a8ad431418d0086233010647e01bc7c803517e805612000a434800f85be01e0a0c03a119804c1aa009045c01106680200a080206337a68c64f4c18c5e8831824b062c3268c5e64218a4c6a302988060319a8bfe334174863c2b48c504f202688ca04191ec06a16f007828200e835201208b40220cc80401400040c56f4d18b9e88316b0e061c4a60c5894218a0c8431018d85e331a0c3262817f86842ec0c745d018e0ace3140d1c09b1f00104463014868a01d0b680380d4004822c008833001004fc010315c96062a4ac0c5294018a0cb030c18a25fd1a00b9e31c065c020313bd346267a20c4a92c1890c9831199086221a14c0433597f06682b30c504f1026850004191e406a23100741a70090456011065802009f00206214ac0c406581834c500ca804061f7a68c3cf44187589a30e313061b61c0c3492c1864c9830c190860d3150bfa342175c63a2b28c504f0026c7be0410d1806a1a200741a60090454011065002009e80206176208c2cc38185528230a24dc6134968c2492c1844c6e30698ac6103138c1e6211838c403010cdc5fc19b0c1a32b183064e3058c9857018a8ac831413bc08323d00de3de01a8c1402b09f80522fc807c23f00e8464013069402411480441930080278008182588230430e06074960c0c6401814c6c2fd8cd856318a09dc0418f7006a23000741a40090450011064802009d80226047ac0c08958180d281301190060231403420109805e8930031306014960c0064c17fcc682ff0d365fd19acbf833417f463a2fe0c705fb18a09da04d917c06a22f80742d900904f801104e80102fd25605f93140bf125017c9e9b2f8bd105f74a70bec94917ad2582fa99385dd3264bc064217d069c2f98d225d61a10bb2335174c6682af8c5045e026c786041117406a2e680a823d01483880280cec03a0c60048224008830801004e40102f949605e632c4bb6640176cc692e90d005d219a0386028060c0202f8b1045f061c0bd492c1794c812ef98da5d519b0abc31413b00831e100d45cc0150478029070805019d007418b0090446011060802009c00205e432c0b9402806040202f1993055d18a031401206000202f7c9605e23260b9202805fc0202f73d385ed7a64bd8c4d97ad8832f530e05ec4a68bd694117a92582f499385e13204bb46361768c552e88cd85d11950bd004d179c09427581063bf01a877e0290ce403a0c4804822200882fc01004dc0112eeb1065e561c0bba941179926e2f2a4b25e431bcbc66361790c562f198a85e23108bc2620976066f2e80cd85d81958ba032a158862a2ad8c50337020c8b80378ef806a22e00ac3be0148b9c01f172003c11d00741be00e044a0130620024110804417d008026c0081781e9a2efbd105de6268bbac4c17718702eda5085da3104b9e342175c6522ad0c504ea026c77a0410cd806a22d80a45c700f047201d061c024110004417c008026a00817658b02ec19605d731a034602806140202eb3d345d57a20ba8c38174d2982e925085d13100ba034c173c68427481363bb02088b2029171803c113807418f00e066801104d00102e719625cd7a6cb98f44173589a2e630e05cb4964b946421728c6c2e498805c81a64b8e342171c66d2e301085c601b0ab20081715e882e2310c5c0620cb7ec38170cc862e118f65bd31b8b6862116b0c402e0810c455020c8b00378ee006a22900a45a100f8b3601e04cc0102e03d325b931a8b7262916acc402d30d304e802688a8041914406a22880a459a00f026400816fd26a2df24b25bc3158b6662116a8c402d28cd04e701ac8ae02b8edc0522d0007c59900f026200816f5e9a2de3d105bb61e8b74c3816e52842dc19085b23100b4834c139809b1d9010444f0148b2a01e167803a2ca00701300040b6ef4e16d9e992dab1365b4620cb66c3816d529a2da25045b34964b6463616c8c542d88d3855c1a60b4634016c009a2d781284e5020c75e0350ebc0522c9807859d00e8b2401c04bc0102d7310a5ad4a1cb5893596a92582d6990c5ac31a8b5662b16a8c402d48d085a219a0b50043169c07c27200d644e015c75c029113803e1d7007412e0044b4a92c1698c562d298825a41958b4831f168c62a2d10c5244d015c75a029113403e1d6807459c0098b2201204b40112d0bd365a07a20b42c4d16818702cfa4b259e3210b3c6361674c402ce0d3244c0210898036966d8832ccb0e059b4a08b3493716652592cc18dc5983158b2e6211658c412ca8cde59419b0b2a32b16506542c98c5459218a0b2204096298702c624dc58a4964b0463795f8c6c2c118ac57e3150aea62095bc66c2b78ca856118f059201e05c00212c7310658961c0b0864195f4c6c2ba188256e19b0ac031e0b2003c0b780405907a68b1ef44163989a2c5b10658861c0b0c64d1604c832be18d85733100b1a34295b466c2b88ca456a1940abe31e156009a2a8812844b020c7580351128052163807826d00e82f001208780220b7004012b0040b19258162de982b58d0256919a0ad232805b40202c531305894a68b10935161d2582c2993458331acaf662a15c8c412b60ca855e18f0aae04d154009427180d63ab014858c01e09b003a0bb804821d00882d801004a80112c3310658561c0b0c94116152592c018d85803154ad033615a06542ae0c7016b0084b08c4d96058832c1b0e05844a68b02941160d2592bf98d857f3154ace336159c6542b10c7455b18e0aac04d153c09419981063a801a87500290cc803a1600070176009043801105a8020094802058292c0b02c4c1600cb02bf993055d19a0aca32815686380b4804057e7a60afac4d15f18822bdb0e057a4a68af294115e12592b30cd85771950aec32615c063a2b20c705550268a9c04a13880831d380d426a014889201d05d402410d8044168008025000815d58992ba253657349acae492c15d0c9a2b998d45723104ac632a158c63c2aa013454d02509c20358e940521d280741740090434011059c02009380205714a60ae062805c80202b7bd3056e6268adac4115b18702b5a4d856a3200ad263615a069a2b38d0456619b0aba329159463a2b20c7056318a0aa604d153009427001063a401a8432029112003a15f8048268008824c0081588c980b980a01710080ac2f4c958189b2afb10655e61c0ac094d157d2822af24b255d31b0aba62a15706982ad8d0255a19b0ab432a154809a2a581284df020c7440350e880522ac807821800e82c801c0cc40220928022558620caaec3815612822aba4b0556320caaa6361554c542aa188255319b0aa632a154863c198007a551620caa0c3815452822a824b054f320ca9c6361538c542a6988254c19b0a9832a152c63c2a500785490084a7892c1508c5629e1882530195ca4832a14c063e2920c7851918a0578012951926b29da4b053319aca4632a146062815d80485486218a8ec3815192862a2a4dc53f49aca7492c14e068629b0d0454419b8a5633594bc6572910ca851718a0a28043143c07c2a180dc44301ac88e02b8e84052220007432f0098574012099802209180205427a70a82c4a150188229fb10053e61c0a6a34d14c868229e8cda5291948a5231d145862828701284de020888403590fc05221f80742b900904ca011048801029e250853b3218a7462914e4c4029b8d0c5341a08a6232994b863f2908c7851518a0a26043143407c26e80a644600fc74001d0cb802615c0048264008824200894e126b29ba4b053831a8a6e62094a06542940c7850c01e4a6c93594d125829b18d45353158a68620949c6542938c7850c01f09b803590f80571cd00a443e00f873401d0ca002209000225334a1ca5693594c5258299990c52b31a8a6462b14c4c412930ca852618f0a24043142c07c19580d643d015c73202910f403e1cc80743270088560010047c0102983d3852f6208a5cc3814b5294296250452b4a00a5492c14a4c6c2940d385271a60a4c340149466c28501284db020c7300350ca805221d0074326008823c0081491884291a50c52249a8a4292c1480c8628f98fc51e31a8a3a62b1470c4228d98805110218a1203e136806b21e00ae3970148a3401f098003a21c804411d0040a329429460c8728b98a65153100a30343145c65228b0c7c51518a0a20043142007c26c80a643800fc72801d10e00261ca004411c0044a28935944d25828a18d45133100a2433594446542888c7851018a064a012943d26b286a4b050f31a8a1c62b1434c402860d0450b19aca1432b94246542850c7c50918f0a10314141c0242833d344cb7a60a0af440d90c9a282190a4ff31a89fe62913d8c412790cd44f219489d031e1378628192007825d00e49a2935140d2581b198d6502315c9fa62a13d4c4127a0cac4ec18f89ce31e138c62a26e8c5032300f04b801c92d1e9a2813d1050162686b8c4c140187027fa50834b32609fc64213c06522750c744db18a064001c92b588227eb0e04fc4a089f693713e925a27ca4b24f119b89f032b13dc64e2778c744e218a89b4314920d26b27aa4b048331a89ec62b13d4c412770cac4ee18f89c2315136462923ebd344f47a209e6c381199298279250834732689e264213c0c5227798a04ee31009da34213a463c2700c5031f00f04b001c9179e9b2763d1045e62689d8c3813ad25819b99324ea32109d463693a46842748cd84df18a063a01c9155883273b0e04554a089d0937139d25927318dc4e631589ca6211390c41225b1064e361c0896941138d25819999064e231b09c462a1384c412700cd84e019509be31e0c7003c12a807244349ac9ba92c110cc6a26f18ac4dd31009b83410cac66b26d8cae4da19509b631f136863c26c8c5031b00904a801013624a026bb1384ce6268996c4c132187026b25384be4a6096a64d128cc6c1af98d429731a09366291244c50243188047e1a088e833111a865222c0c7844718a09aa04e90d408018d007821700909a8c4d1345898263b0e04c44a6097264d1288c6c1af18d429631a09346291240c50242988047319888d2329115c63c2230c5031900f042c0121339e9a26a3d104cd6210978942129cc9a25719084a631a893e6341258c5224598a048431008f0335119c65222b0c7844418a086e0428e4c08018c007821500909a6f441349886265b1044d161c09a06430d70c8225a18dc4ad31b0906620133c68623e8cdc46619488bc31f115463c2258c5444318a062e01e133a4b0266b1604c34ac093c6341228c502663d344cb7a60994f4412e0c9a264990a49531a892a6291208c412328cd446519488a831e110862818b00782140090990c41131d87026125004bb49b096e64112acc6c24a18a4489314090262011906522298c7844118a086c0368e4806818a8078213009098cf44131588625f31044c461c09869371309258260990c498320896663712a8c6c25298ac49d3150900620130068623e0cdc4771958480329117463e2290c7844a18a888031410d406d1c880d031400f042401212fde9a25f3d304bd7a2097894d12ed25825b19344ba32109646351270c541ad18a447f31008f6335114463c21f8c5043401a062601e084402425abd344b97a2094ec4d0d7189825c31084b761c093094c12d928425899084a431b06a8634124cc502390cc446319488b831d113463821e8c50433021471a0400c3c03810800484b592c0968c589255880259a5604b24a009626588d28c6824918a031102648620400c380382583d344af7a2095c94d12b529825625084ab496095464c12a4c8423d0cd447119288c431d10f0628254010a43001a041e012129deb025331604a54ac09486588e30098251bd344a27a20942c4d128187024fa53049e4a1093a64c1270c8423b0ca446118e887631410c80851c5810020e0090936f4d1269e8824cb134498626092ec38125929a24aa508494496092664c1248c8422d8c7443a18a08620428e2808010680484916208920c38123d28224724dc48d496891892c122cc8224518dc48931008f233712206562438c9c47518f847e31d112462a21c8c5043001b47120340830024243310448561c0908941120d28024124d8481496090064011fcc6c2380c9446018e887031410bc06d1c300d020b00908fcf5811f58b1232b10047c4ac08f694011e8c8114018d047931408be32890b8080104004047862c08ee95811d8c6823a98a238502608e8f4d11cde8823925344714a108e092c1168c542378d3046e1a108da34011b06542358ca030d01508d4f4d11a5e8823430e04674a688cc94c119528423224b046332688c46421184c541a318a427e31408c0620117c68422c8c7844818a085c0428e10080186007845e7ac08bac581170cb019b190045b31a08b433c11646691c0813020a014061601c081c02022c3d344577a208acc4d115589822a310845361c08a494c114528422818c444f314889c6201134698216810a380020089801e112d898225253026a31a089262808646682240ca237f020040c010111d88222330e04454a50888941110d28022124d8441496088064010fcc6c21f0d3443d1a0887833610ec6541950ca4260194087431d10e463821c0c5042c01b46fc0340c2802521bbd364367a2486ac4c10dd29a21b24b0435326086863410cc69b2190d083111a0c86233590c06682190caa311194886231d10c06382178c5242e01a885c01d10b4024216002042b7a20854943108528220ea4b441949608526431040c8220018ac3f631507d662010a06861f20cd43db195879a3270f0c63e1dc0c783ac18a87423140e44068212a50441c496883092c1054c821ff98ac3f531507d46200f686561e60c9c3c218f876e31e0eac62a1d00c504277a2084cc431085882212b0e041f49b883692c1090c861fe990440e31b880e6360fecc561f818a83e931008463430f8c66e1ec0cac3d7194878231f0ed863c1d50c5439e18a07200360df40682113d344217a60840f44107d29a20d24b0414326883c6421034c6a1f798a83fa31487d06200f8866a1eb0ca43b518f073a3140df006820eb10441c61c0836940106926c209990440431b07f26290fb8c501f398803d5194876831e0e706281c780d837a01a0832935106125820b98f841231a881862b100cc541f3188041619f87c232b0f0063e1d98c783a918a87363140e380541bc80a0410620882ac380ff528220a24dc413496882492c102cc6c1fc18a83e019b87a832b0f2c64e1df0c743ad18e07503150e646281c680d837801a0822f4d1041e98207bd1040e4a6881a935103125820599303f731507be3350ef463a1cc0c5038a01a0814c41102587220430e0407320880c6371014c662021884403310080433710046661ef0ca43d318f879431b0e9c62a1cb8c503890140800f4d0ffde881ff31343fd62607f8c380fed29a1fd25083f949607f064c0fdcc841e88ca43bc18e872c3140e200841bb81003f662087eac380fd12821f9a4dc3f249687e292c0fc0c821f798dc3ee31007ba3370fb46561f60c9c3d218f87a031d0e9862a1ca8c5038701b06ec0340fad26a1f524b03e931a87d062b0f9cc421f318803dc195879e31f0f246361d28c5439418a070c02a0dd40501f2bd103e462607c694d0f8926a1f0a4b03e032687be6350f78c681ee98a83dc310079c32a0eec63c1d20c5038401a07b6f4d0f69e881ecb0e03d84a687ae94c0f592841eaa4b03d432687a66420f48c541e898a43d0314079e6200f386841dd0c783a318a07060420dd00801e6bd343cc7a2079694d0f292841e4a4b03b9315079034c0f1c6841e30d003c519507883280e080841b981003c37a68784f440f0589a1e030e03bf496077c64c0ef4c841de18d83bb1a107743360ee46641d10c5038102106e40400ee18821dbb0e03b64a0876a9370ed125a1d9a4b03b231b876262b0ec0c4e1d798843ae310075a3400e0006c1b880d03ac6208756c380ea92821d4a4b03a8320874e6360e98c541d298803a419b074632a0e8863c1bf80d837001a07429350e812581cf98fc39e31a873a62b0e70c421cd988039a1a087323350e606561cb8ca839618f872a31e0e506281bf00a836f0140726c410e498701c8a50039032086f86290e3cc421c7188038d1a087183370e2c66c1c50ca4389194071031f0e1c63c1c30c5038501b87080290e0c03e1c1006c38100987000120dfc0121bf002237d49ac6f492d8de52581be98d437c31586f66270de8c421bc988037819ac6ee32b8dd86541bb8c7c37618f06ea3148dd00571b9809c37400f86e601b0dc80261b8804837000486de0080dba4a01b53d363697a206da94e0d8529a1ae253235f4a106b292c0db0c9c1a79932352321069033508f46521a08c9433b18e865e3140dac09c18b813231a021062803408140241b549603644ac46b49400d692681ab996234d320069a6340c900b018b013231302006260340da58821b430e03674a086c69408d7926c1ac24b035632046a263608f06521a00c9433a18e865c3140c8c08118c80d820400946c2f4d8d9de881b0b13436761c46c09420d8126d1a6190834c31b06863290ce063a1960c523120210624036080c0241b33d12365621c6b8c418d8d8701b2a50c35c4a086c89370d8d2591a598d834b31506c43438d1c66e1a38cac33718e86663150cac6281b0bd603604ac06aa6580c880b01afbd3435e7a206bac4d0d718981adb0e035a4a106a864c8d28c841a30ca433618e86543148c44084101004a359620c6b0c380d652821ac24b035332046926360d24c5419a8c7432918a06420408c4006c18800a8201009469ec418d598701a7a50435749b86ac92c8d54c6f1aa18d835531586a862a0d4cc411a28cdc345195868431f08e863a1990c5432718a461e0360c3c05410000483527a686a2f440d4189a1a7b13034e61c069a9420d30c9a1a5993034a32106926200d1065211c8c7433f18c864c3140c8009918701081ff0090690c580d1d2b01a324d034532c0688634089c65019a0c7031f02c061803407f40201a1a56034232c063c0588d05e9b1a03d103416268680c388cfd28419fa4d833e1a6467a3428cf068019e8cd833c19a4676f4d8ce9e8819db13433a61c067292c0ce0c9a19b9932336321066c6360cd4c4119a0d0833419b06623140c74099185810830b01b066694c0cc8c9810c0ca033118e06600580c700980fe004232f620c65cc380cbd28219724b032d32506586410cacc8119518d832a31506526200ca06981938d0232619b064c32a0c9409c18d810230a01b061402a8c5d883191b0e03174a086489370c8d25919118dc32231586426208c8066c1900caa31f01b863e02b0c7803e18e804431c00486360080c69e9a18cbd10318626862ec4c0c5988418ab0e03144a606269420c48c9a1889908310310061e34c0c3868418680c430c014841401d0c2c02218500203097a20610c430c11883181b0e030732185f06418becc6e17898842ec310060c0430c1407b17100dc2df01485b001f071003a168006c2c700485740080c11e9817f99342f7320c5ea6350bd4c5217598802e71a645bc0350b780520e180742b900406069350c0925817f18d62fa31585e06210ba8c401730cd22e101585ae01f070803a167806c2c600485700080c05e89180310e2f8620c5fcc380c0128617c25042ff49b85fc92c8bd0c6e17a18ac2ef31005fa0430bf007b16e80dc2dd01585aa01f0b0801215a00202fb7a685f4f440be589a17c31302f762105ecc380bd528417a19342f332105dc6200b9469817900c42dc01485a801d0acc011178b1062f061c05e29410bc125817799022ee31b05dc62a0b9068017681242d300e85640088bb126b17524b02ec31a85d662b0ba8c401718cd02e902085d003f8b6c05616d807c2c100485620088b9925817398ac2e631045ca32b0b9463e1720c542e318a45b402b0b6803e169004c1be008859c00f0b0001215800202e27a685c2f440b8187016fa5302de4a105ba64d0b70c5216d98802da1a605b20420b4403c0d1807418f00e057e0088b61e9b16bbd102d862685aec380b5925816a99362d432105a86360b4cc401690d322d102105a20360b3403215f00222d07a6c59ef440b4189a167b0e02ce326059a3290af462816601322cb02145940400b2c06c16500d02c97a64590c4d8b1d88316330e02c84a6858e9410b1925816299342c432505866480b08c8216098802c01a0457e0360afc05415f007817300e82c801c0af403415e310a2bb4a1c5749358ae125815d990c2ba31a857262b0ae0c4015b8d0c2b619f856a33e0ad066b1598cac2b318f85643150ac462815800d02af7a2055cc430aa9883153b0e02ad321853a6418a80c6f14b98d828f31085146200ab06871430cdc28319484f631f09cc6361368c5426618a0556f4d0aa9e98154bd102a332685506428a6cc6a14d98a428931045043350a086521328c5025d026054e9350a9925815118d629f315c52c62a0a38c42144188228519584f431f09c86361360c5426418a04b80340a95e89152310e29d620c544c380a9128614ea5042a349b854492c8a68c6f14c98d829a315853262a0a34c401508d0e28119b850232b09e063e13b8c7426b18a84c43140a81e9a14fbd1029e626853ac4c0a7187014da50829a326853264c0a60c84146188027f19484ec31d09c46321308c5025b026052ec410a5987014aa50429449b852692d0a492591400cdc291195852032709f863a1350c5426018a451ec418a39870147a50428e496051a6408a30c6c14618a827518e84be3140968081145a50628a49ac51092c0a2cc8214518d428931585106200a1c67f13e8cac27d18f84d2315097862812c80d02867a6850af440a11870141a5302824a1050264d0a00c8413f98a427e31404fa62009f068413a0c7826818a04b004c89ede9b13d3d1027b62684f4c3809e525813c193427732644ec64209d8c6c13a98822741a104e8336099c62812b81322737a6c4e4f4409cd89a13930e22714a104e293609c06991378d0a26e1a004de33609b866812b013226d620c4d8c3809b528213624b026b320c4d463609a8c54134988226819b04d032a099c63c12a810226649ac4c892c0998c6a13298ac26431004c633f098866b1308cae26019504c231f098063c12f8c5425e18a04a8034897125812e98ac25c31044b632b096c63e12d0c5425918a44b002b096003e12b804c25600784aa0090950010129c9402507a6c49ef44093129b125250824449604846350900c6811e98a823831004a434e88c46841198cd422e19a044832a0878628128813a21702104240340814054128496222d1a0045a3340850099108810021101a049ec410939870126a50624949b048692c08f0c5411b988223019b044632a087462910b00d82040154498f4d8935e88126313424d61c4496942092d26c11f18a423a314046c62088b06841160cd822519484423280870629108010821001b04000280931eb0125a56023931404543340880650101010020d01a03fe0280929e9a124bd10248626848ec380904c5211f98a02353104456342091866c1190ca42291940436314883c08412280d820c0144488c41890d8701222504243496046862088a066c1140ca821a18a4416036082c054121316024149a048094c08fcc5010c8c5023e4ac447af4d88f1e8811eb13423c61c047692c08e8c9911c990823931b444e342089c66c10c0c5220a021041403688e188311bb0e02384a0846e92c08d8c8311a98d82353150468620889866c1130ca821f18f441203608240540ff007823362c046493408c5e9a1183d1022f61c045c94c08b5284116193422b321045462908a4c50114188022718f044c31488200840fe80782254ac4448f4d888de88112313422361c044492c0884c99110190822031b043e314881c08410380da21e620c43ac38087928210ea4b021c320c436636086cc5410d188221919b043232a086063d10300d820601503f801e085de9a10b3d102156268428c42084d87010925302114a1042064d083cc8410718d820231a841a6290830c50105988020a18f041231408200841038078206004440af4d8811e88102b13420461c040694d880928410124d8201496040064c87fcc840ff98d81fe18a43fa04207f406c0fe00201fb7a203f4c4307d18830f830e01f932183d264187b0c6f0f198d81d831003f0343875466e0e90ca41ca18f838831e06f462a0db0c501f702183ec04286b806f0d000d81aa0148334028063003e0c2007817800482dc00807d5e9a0fa3d301f37a203dc64d07c8c850f398d41e731483ae620874466a0e88ca41c318f036a31407c40840d6010419d020435203586640680d480a4199014030601e05b40100f824d41ef49603da63587acc570f118a81d631043a832b072463e0e10c781bc18a836831486b40570cf80a818b00f830401e05dc0120b600221e9620c3dac3807a52820f724dc1ed49643cc6360798c550e80cdc1d0195838e31d06f86380dd8c541b218a4350037866006c0d400ac198015031001d05f40380bb002416a00403d8f4d07ade880f531341e962603d0c38079d2840f319301e5321039c329071863a0d88c5219702103c8036062806a0c000d01a60148328028061c03a0be007016900403c6c4107898700f0a5041e049b83be92d07792590e78cdc1dd19583b8327073463a0dd0c541b018a434e037865806c0ed80ac1da01503b2027069403a0c9807017500482d0008876126b0eb24b01d831a83ae62b0758c410e60cac1cc18f837231506bc6290d200ae192015034801f064803c0ba002416700403aaf4d0751e880e9b0e01d24a603a29420740c9a0e799081ce314839a6280730c400e58d081c518f037031486440840bd80781660044394f4d8725e880e531341c961c039092c071cc990e319081c631b438a342071466c0db8c52190021032003605940110e231061c261c0388941070d26e0e124b21c131b838262b0700c420df98801be1a04346037863c06c0d180ac18f01502e600905900110deb1061bc61c037a94106f12580dd99061ba31b037462a06e4c410dc0cd81b8195036e31e863806c0c700a817a00f436c93586d12580db18d41b5315836862006cc6820d90cd61b1195c36032a06c463e0d80c781af18a434402b86340540d1007c18d00f030c01305e402409200201ae7a6835af4406b18840d5b0e01aa4a6035294206a0c9a0d3990818a31a834c6290694c500d218801a318f034431406840840c280781720040340c41067d8700cf24dc19d49b033892d066d2580cd190019931b0330341065c66e0cb0cd81951958300329065063a0c98c7019218a032203706400260c7804818e004831a0088631e9b0c5bd1018c6268316c3886292840c524d8189496031064c861cc840c398d818618a430a042061406c0b88022184620c304c3806112820c1a4dc18249643026378600c6c0c098ac18031502fe62105f8c400be8d0217c19b02f832a85ec06e0bd80ac17a00482f200885e18830bbb0e01784a082ee92c05d8c830ba98d817531502e862005cc63d0b900d817201502e201e05c18810b7a50616e49ac2d892c05bcc820b718d416d31582d862005ac6820b50cd6169195c2d032a05a463e0b40c7816718a42cc02b059803e0b2804c1640090248008058d8700b124dc15e49ac2b692c058466e0aa0cd6157195c29e32a051c6280b000de144015828201d04e4026099804812b0048246008057d8820af310015d61c02b2341057066d0a90ca415218e828c31485000520a000741320090244008056cc520ad1880158194c2ac31f853863c0a28c5214300f827001304c4024095002412100442a893585612580aa18d415931582b062085446540a88c7a13f015827e01f04d80220968040129004823e008055d8820ab30e01554a082a8940054d2580a918d81511a002a033604f403a09a804411e004029e93505392580a698d414c31582966210528c4109f00ac14900f829001b04f0022094002411d004428e6298514c400a38ca414618f828a31484ec03e09d804c127004823800805118820a1b0e014249602826400500c6c09f8d0413e19b027a31d04f063809d8c5013a01b0268012049801109cb10613861c027294104e125809b98801361a0426a33604d465509a00d8134015024a00884cd26b098a4b013331a826462b04c4c410980cac13018f825e31504b862809680d012c7a4425693584a925809598d412a310025233584a06540940c7812718a424c02a049803c092804812461ec2466298484c400918ca412218f8242314048006a08f80a611e00fc23a01e047802608e804811c0040236f44046988608a310610e61c0232643041cc8308518de0fe31b01e8620046068608b8cf60f119b81d6329037c63e0690c780c718a816e314045808604f81060a201bc110035026c052039807c06100f00a801d01180260198048021004022af4d0451e98089bd1010c32682246420418c8207d190210431a820862903ccc400888d0c0ee1a0822033d83a866a0750ca40de18f81a231e031862a05b0c500ac026821e043027408304d00d409a01480e401f018003c02980740450098064012008001008724d410d49602166358424c5707e98a80f231041e032b037463e0680c780c518a816a31402ac06b05080ae08701480e201f017c03c02900740440098062012007c011083b10610b61c020e941043126e085a4b210331b020662a83a466e0748cac0d818e819831c030c62a0590c5006f020c132037820806a04c80ac08201480d601d0168038021804c030009003c0080429e9a084bd10108626820ec4c0419884082b0e01044a1020664c0408c850740d0c10119b81b633504006620728ca40d718e818431502c46280550136098021c10204103fc06e03680d409401480d401d0108026017804801d00401fcc4103f587007e25040fb49b81f493603e525a07c24b20e719b81ee32b03d864e0720c740c118a816031402a408304b80de08001a81ea02b013c0520498074041009805c012007001107a24d60f249601e863503ccc5607918820e319581c631f030062a0578c500a801ac12402b81f4052049007c07d00e808001300b402400d80200f17a681e0f4403bd88607731080ed61c81d8c3803ad29807525080e932681d0643039cc8407318dc0db31a81ca6290390c5007198800e21a181c2342035863e06a8c780bf18a817c314029c09b048810e07c02081c003700f806a04700a406900f80b201e013003a01d004c0270090072011009802000d00220df7a6c1baf44037d89a06f310c0dd61c41b8943836d28406e24dc0db49b01b492d036525806c19320d732101ae636835868706a8d080d619b81aa33602f462a05e0c500a6026c11a04381e408204680dc07901a81a802b034c05401e00a402a01400cc01d00e002601280480370088048010006401106931060d061c01a4941034526e06824b20cf31b819e62b0338c4206698800cc1a0014a041823006f03c00d408c01580f0029032c03e06500780180040192f4c832189b063b1060c561c019094d031d28206324dc0c5496018864d030cc8306118de0c131b018462b0304c5406018820bf19bc17c33602fc65605f0ca80bd18f817831e02ec09a05d01280a4020c11603781dc06a04580ac07701480ca01f015803c0248074023009006c011008802000b80200b9621417094382dd26b05aa4b00b8321816e63502d8c5605a98800b41a1816634102c866b0588cae0b0195016231f02c063c0578c500ae021815a03e028c06b04500ae076014811401f01d803a032004c0550090090011005801104fb1060ab61c013e94102b126e055a4b006f320c15463782a4c6c05518ac0a93150150620829c66e0538cac0a618f814a31e029062a0518c5006300f008e01c0289e9a050bd100a0626813ec4c027988604eb10809c61c013694c026928404c9934098321812e6420258c6e04a98d806d31a809e6340250c5204998a00923100122343024066e01f0cd408f198811c329023463e0460c7808b18a8114314022408503a810006200f006a0120221882043b0e00864a0810a937021125a041a4b008232081026370200c6c03f98ac07e31500fa62001f066e03d8cac07a19380f231f01e063c03b8c5407618a00ea03601d0069039bd360717a200e6c4d01c9886038b0e00704a680de94c81b9287036a50806e49b80da93601b1258035993206a32100d463681a46860348cdc0681958078329019c64a0330c7406518a80c8314018c099031010806201b0068012818588302fb0e00614a080c0937017d25802f190605d31b80ba62b0170c4202d988005a1a040b2037016405602c007c02a00e80ae01b015801202a8022054620c0a4c380151282029a4dc05249600a26418140c6f02798d8050315809e62a0138c42026988204c19b809832b012c63e0250c6c04918a8090314011c0810233d360447a2008cc4d011588602230e00434a6c084943810528402124dc04149b008092c80fcc8701f190803f31b807c63600f4c5601e18a803b310407434380e468401d0cdc03919b007032b00dc65401b0c52035021006a03600d0055019b10603161c006694100c926e018a4b0030320c05e63780b8c6c01798ac02e315005a62080b066e0160cac02b18f805431e00a462a0140c5202701bc04c036009c05601300a802500f804801e008c012011002202149ac03e92c0084c6a01018ac01f310003c335807465700e0ca801d18f803831e006c62900d00ac01a00f8032013006002400b8024016004402ac41804d87000aa50401449b802692c0048c8300898de01031b002262b0040c54007988200e19b801c32b003463e0060c7800b18a8014314002408300400de00701a801002b001c052003007c00500f000801d000c0260010048001004000003f 20 6 13 13 1 7
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 13 26 0x510c049642a46510a8008427c65109619a4041268fbc1983de8628f6c0043da0c48f0b1943b61260e7d3193991870e624963988c40e5f18a3961870e5100eb944010e5100e3940020e4f310393003ce4c4963914c40e4461c3901870e3b19438e9260e3401a38b5258e2200e3884020e20008385c038e110083840020e0f31a37e1870df319b37cc668df319837a0680de118a3780628dde01ab778052dde0043778668ddc1943749870dcd0193735880dcb49a372d280dca3203715880dc461c370d258dc3198b70cc80dc131a3700c68dbf49a36f4038dbc61c36e8668db662036cd880db200836b4080d970083638020d8b00e3624020d8962035ed880d7a49b3598652d6618a3598052d660043599260d646203588650d600083569268d5831b3558628d5618a3550660d4e49a3509260d4062034f806cd3962034dd280d3649a34d4c40d3349b34c0628d3049634b8c4ad2e31034b8654d2e00434b926cd2c19ab4b0628d2c6203449280d1000833c8628cb400432d0668ca20083289880c2b1a030a8680c2631e3080668c1261c2fad268be84a02f9d880be21a02f88c80bde61c2f6d258bdb3202f64c68bd831a2f59268bd46202f40650bcf49a2f34c68bcc00e2f1c068bc1314aef4c40bbd194aef4628bbd3202eb8050bad49e2eb0038bab01a2e64c68b950202e3c068b8018e2dc4020b711a02d69280b591a02ce8020b3831e2cd0c40b233182c88668b203102c78628b1e0082c38068afa01e2bbd870ae63102b98c68ae51942b94638ae54962b71258adb31a2b64668ad961c2b5d280ad449a2b49258ad13102b44628ad161c2b41280acf4962b3466aacd31aab30c40acc61c2b2d258acb3102b2d280aca3202b24680ac90082b24668ac8314ab1cc40ac7194ab1c628ac74a02b18660ac60202b14050ac500e2b15880ac13202b05870abe4962af8c68abc31a2ae9258ab73102adc650ab53202ac8c80ab16202ac0c80aaa1a02a95280aa41942a85880aa04a02a7c650a9f6202a70080a9b61c2a61258a98198aa60c68a9631a2a51258a9318a2a4c03aa930042a4d258a8d3102a34650a8b31a2a28c68a8819a2a21268a870202a1c068a87314aa18c40a86194aa18628a86014aa18010a8631a2a14650a8401e2a08078a7f61c29f8064a7e4a029ec66aa7818a29e1268a7461c29cd262a7331a29c8c52a7031029c063ca7032029b4638a6d31029ad870a67496299cc68a64496298cc40a6318a298cc80a6261c2985280a603182980c4ca5f61c2979258a5e3202975880a5c1a02970c68a5b314a968c40a5a4962964c40a596202960680a58314a95cc40a57194a95cc80a560202955258a5449a294c668a5261e2944650a51498a94063aa5018a2941880a4d61c292d258a4b310292c680a481a0291d280a461a0291926aa454962914c6aa453102914634a4518a2914034a4519a2911258a3e19528f8628a3e62028f5280a3d19428f4c80a3c1a028f126aa3b49628ec66aa3b19528ec628a3b62028e0c40a3718a28dd280a3632028d4080a351a028d0080a3461c28cc662a3362028c8c80a3131a28c0c52a2f31028bc080a2d62028b126ca2b194a8ac628a2b01b28ac63ea2a18da8a862aa2a18a28a8026a2a007a8a8012a2a00428a8668a240082890068a2319a2888020a224962884664a2149a2880668a1f008287c650a1e18ea874628a1d0132874652a1c18a2870628a1b31a2868080a1a01a2868c52a193102864652a1918a2864064a19014a864010a1900ea860010a1801827746289ce00427386509bd1a026d80689b132026c00209ac61c26a80209a600e269187099f496267c66899601a265003899461e264c65098801a261c62898218a260588097219425c5258960310258187895a0082558c40955008a55406894c49e24f062893718a24d001093400424c466891b01a245466890062023f52808fc18a232c6508c462023092588bc31022f06288b600422c80808ac3202268c8087c62021d06808734a021c928086f4a0219465086201e218406085c00e211403884249820f188083a61c20e1258838312a0e0c4083802020d406883561e20c406881f320207988081b4a02068068808310201862880301b200c6687f00201f800687e06201f652807d83181f5c6387d531b1f458807cf6201f392687cd01e1f298707c94961f18c407c661c1f080647c26201f012687c04a01efd8807bd1941ee18807b561c1ed12587b418a1ed12807b361c1eb52587ad6201eacc687ab4961ea8c407aa18a1ea98807a93201ea58707a81989ea18707a64961e986627a63201e94c687a43149e8cc407a33201e846807a06201e7d26c79e3149e78c4079e1949e7862879e3201e7408079c01a1e7003879c49a1e652587983101e6062879849a1e5d8807941a01e4d2807924a01e3d88078c61c1e2d25878b3101e2c66278b6201e286687894961e20c407881951e2001078849a1e092587813101e0462878149a1e0066877f01a1df4c6877c01a1df0c5277b3101dec65277b18a1dec01077b0141de92807713181dc18807654a01d90c4076119a9d7462875d61c1d652587596201d58c687561a01d5928075349a1d3865274d18a1d3402474d18a1d3002474c0041d30c6874b4a01cf98807324a01cbcc8072b4a01c9128072219a9c846287210191c8401072161c1c7587871b61e1c1d8787000141bdd2686f431a1bcd8786f161e1bbd8786e961e1b940686e461e1b8d2786e318a1b798786dc4989b6c0106db61e1b518786d361e1b452786ce00e1aec6506ba0081ae80206b931a1adde886b33211acd8726b261c1ac8c6e6b231b1ac8c6e6b03101ac003c6b000e1ab06506ab0081aa80386a900f1aa003a6a800e1aa06506a50081a946906a47a21a8c03c6a30091a8c0206a37a21a8807c6a21a41a846546971941a5c68069019a1a406506907a21a35e8868619b19ec66867b19419ede886777a219d46846751a019d5e8867219419c00206707a219b926866e19e99b865066c00819b18786697a6199de8866561c19952626654961994652661194998008265e01a997803a65e0041979e8865861c19612586581a619546806551a6194c6806537a4194066c64f19a193de8864d01f193587064c198993127864a31419212846437a61905e9864062018fc69063b7a218e987063749618dc0826371a418d1e8863319f18cc07c6337a618c588063162618c1e9862e31a18a5e986267a218958706253101895898624626188c6986237a2187587061d7a6186d28061b61c186925861a3101869e986194a61865e8861831e98606846187a2185987061631e98586786164a6185528061449a984d258613020984cc986117a6184188460f49a983d25860f31a983cc4060f020983d29860e1a6183468060d0081834c4060c19a183002260c008183129860b198182d88060861c181d258607310181d8806067a618118986037a61809e8860161e98058706014a11804c40601620980188060061c1800c4060019b1800c685ff62617f92985fe1a617f86685fe61c17f52805fd32097f4c525fd31017f46285fd1a017f06505fc49e17e46845f41a017d12905f31a417c9e985ec19e17b18985eb7a617a00385e800817a12585e63209788c405e2020978807c5e27a217798705de7a6176d2805db326176d8985d87a61755e885d461c17512585d431e9751e985d37a61748c805d261c17452585d131b17446285d17a61740c985d032417380905ce7a617292585c931017246545c918a17258985c84a6171c0985c731897186845c3008970de885c131e970407c5c17a21700c7a5c061e16f5e985bb1a616ecc685b91a116dde985b531e16d58985b47a616cd8805b27a616c00385b000816c06845af62016b98845ad61c16b58805ac4a116acc525ab31016ad26c5aa19a96a86525aa18a16a807c5aa62016a46805a962116a0c6a5a831016a06845a800816a0c405a661c16952625a54961694c6c5a519b16958845a43209690c405a418f16900825a401f169126c5a319b968c63e5a318a168c06e5a3019168de9859e4961674c4059d195167462859d7a21670c7a59c1a1167067a59c7a6166d26a59a4961669e98598026166188459731a965cc40597021165d88259561c16552625954961654c6c59518a1655e98594621164d880593320964cc6a593310164c0845933159648c4059218f964862a59218a164803e59200f164801259200416498985887a615f18985797a615e0c805781a015dc66857700815dd2985737a615b5e9856c61c15ad28256b49615ade9856a62015a8c805697a6159c6805677a615992805661a015998805654a0959526a5654961594c6a565310159589856419a159189855f7a61578c6a55d310157463c55d3209570c4055c18f1571e9855b4a0156de9855a026156808055a32015506385541a0154cc8054d18e153468054c1a0152c02054b31a9528c4054a19a952863c54a18a152988054261c15000645404a014f987053b4a114e987053762014d8c5253531014d4c405324a014b987052c49614b0c7852949a94a125852831a94a0c40528496149cc7c527310149c65452732014998705236211489298520320148187051f496147cc7c51f3201478c6851d4a11470c5251c310147006a51c320146d25851849a145cc8451618e945862851661c144188050f3149438c4050e31a9434c4050d310143128050b1a6142c68050b49a942925850a31a9428c4050a194942462850931a9420c4050819a942062850801a14206905076261415e884fd61c13f52984fc4a013ed2584fa4a613e46984f81a013e00204f831013d9e984f461c13c12824f049613c0c404f019313c0c684ee18e13b9e984ec49613a1e984e66211394c404e51a113946384e13101378c404dd1a613712584db31a936cc404db18a13686904d81a4134de884d21a41335e884cc19f13318984ca7a213152584c37a212fd8804bc62612ecc684b27a212b98704ae62612b5e884ab61c12acc404ab62612a98984a91a612a58704a04961281e9849f61c127925849e31b1279e9849d3261275e8849961c126528049561c125125849431b1250c404947a6124d2984937a212480844927a212418704904a6123d28048e49a923525848d61c123125848c7a6122cc9848b49a922925848a31a9228c4048a4a612246984881a01220650488008122187048449612118804837a412098704814961204c404816201201e9847c4a611ecc9847b62611e8c9847732611d987047031b11c0c404707a611bd89846f31a11bd88246e61c11b8c8246e31b11b8c4046e4a611b4c9846d62091b187046c32091b0c6c46c31011b1e984697a2119d870467496119de98466326118cc9846232011858984603261180c6846019a118189845c326116c69845b1a0116d29845a1a61169e8845661c1158c7a4567a61155e8845361c114d25845331e914de984521a611446804514a0113cc8044f61c113926c44e4961138c6c44e192913863a44e18a113929844d0261134c80449320111863844661c1111258444620110d8704414961104c7c44131011058804404a010fcc8043f32010f468043d32010f068043c4a010ec69843b1a010ed26a43a49610e8c6a43a31010e867c43a19a90e862843a31a10e46684397a210d98704364a110d8c4043662090d588043561c10d4c8243531010d466c43531a10d189843332610cc69843319a10cd8984324a610c869843219a10c988243161c10c528043132090c4c5243131010c468243118a10c468043019410c189842f19a10bcc9842e31a10b809842e1a010b465042d00810b469042b1a4109de884261a4108de8842219f108989841f496107188041b7a2106987a41a49a90612584183151060038418008105d2584137a2104588040d61c1030c5240c3101031e8840b6261029e8840861c10218984074a61018c9840618e1019890405320101527c40449a9011258404626100cc784031a610086504020081009e883fe61c0ff92803fa61c0fe52583f931b0fe4c403f97a60fe12983f87a20fdde883f561c0fd52983f44a00fcc0983f349a8fc92583f20210fc80803f261c0fc52583f17a60fc0c983f049a8fbd2583ef31a8fbd2983ee1a60fb46803ed61c0fb18703ea4960fa98803e97a40fa0c683e861e8f9cc523e73100f9de983e67a20f958703e57a60f8d2803e27a60f80c983e06208f7d8703df4960f7cc823df3100f7c6643df6260f792803dd7a60f680983da7a20f618703d84960f61e983d73260f50c983d36260f48c983d26208f458703d14a08f452583d13130f44c403d11930f44c803d06260f3cc983cf19a0f3c6383cf61c0f24c6c3c93100f25e983c86260f20c683c86208f1d8703c73208f1cc6c3c73100f1d2983c63260f198823c561c0f14c823c531b0f14c403c57a60f018703bf4960efcc403bf7a60ef98983bd6260ef06983bc4a60eec6983bb3260ee86983ba1a00ee9e883b931e8ee5e883b761c0edcc7a3b77a60ed92803b549a8ed12583b449e0ecc6983b11a00ec5e983b06210ebd26a3af4960ebcc6a3af3100ebc6843af4960eb8c563ae3108eb8c403ae1958eb863e3ae18d8eb862a3ae18a0eb92803a51940e94c803a418e0e906803a361c0e88c803a018e0e8187039f4960e7cc7c39f6200e78c6839d3148e70c4039c1990e7126a39b4960e6cc6a39b3100e6d25839a3100e698803991a60e6468039949a8e6125839819a8e606283984a00e5c6983971a00e5d26a3964960e58c6a3963100e5867c39619a8e586283963148e54c403951948e546283953208e518703924960e48c6e39219b8e4806e3927a20e458703914a00e40c8039049a8e3d25838f31a0e3c67c38f61c0e38c4038e7a60e3589838d4a60e3469838d6208e3187038c4a00e30c8038c1a08e3062838c6208e2d88038b61c0e2d28238b4960e2cc8238b3100e2c68038b49a8e2925a38a4960e28c6a38a3100e2866a38a1958e2864e38a18a8e2862838a0158e2804e38a6260e252983891a60e246683896208e218703884a00e20c823883100e2068238818a0e2126a3874960e1cc6838719a8e1c6283876260e1929838619a0e1865038661c0e152823854960e14c823853100e146823851950e1463c38518a0e158983843260e1066838418e0e1189838331a0e0c09838301a0e0c0383836260e0869838219a0e080683826208e058703814a00e04c823813100e0465238118a0e040803814a00e006503800140e0126a37f4960dfcc6837f19a8dfc62837f0208dfc06a37f0150dfc03a37f00e0dfc02437f0040dfd87037e49b8df866e37e01b8df988237d6200df587037d3208df466c37d3200df063a37c18e0df003a37c49a8decc6837b3150decc5237a3108de8c4037a1990de806637a3158de4c4e3793108de4c403796208de18703784a08de12803784960de0c823783100de068037819b0de126a3774968ddd25837731a8ddcc563773138ddcc423773100ddc66a3771958ddc62837700f8ddc0363771948dd863e37618d8dd862a37618a0dd988237561c0dd52583753208dd4c803753100dd468237519b0dd463c37518e8dd463837518a0dd588237461c0dd0c8237431b0dd0c403740200dd006c37400f0dd00383744a08dcd2583733100dcc6803731950dcc0543730130dccc6a3723158dc8c4e3723108dc8c4037218f8dc863637218a8dc862837201a0dc8c6a3713100dc466a37118f0dc462837100f0dc40243711998dc065237018f8dc063637018a8dc062837001a8dc00523700098dc00243700040dc18703644960d91e8835d61c0d7525835761c0d5525835531b0d54c403547a20d418703507a20d3187034c4960d30c6c34c7a60d2d29834b4a00d298983473140d198983453260d1525833f3150cfd89833e4a60cf8c5033e6208cf587033d4a08cf525833d31b0cf4c5433d7a60ce9e883384960ce0c403386260cdd2983351a60cd46803321a00cc468032e61c0cb0c4032c4a00cacc6a3293100ca466a32918f0ca46283293100ca067c32818f0ca06283284a00c9c68032719e0c980683264960c90c4032261c0c8525832131b0c846283211940c8125831e3100c7862831e0150c7802031d3100c7062831c0200c7003c31c7a20c618703187a60c5de8831561c0c552583157a60c50c9831231a0c492803113200c4587031049b0c4125831031b0c4066c31018a0c41e9830f4a60c3cc9830f3260c3809830e0200c3929830d1a60c3589830c4a60c3006030c0140c3128030b3200c2c08030b3240c240843060200c1805430600e0c19e8830531f0c15e8830401e8c118702ff4960bfd8702fd01b0bf40682fd7a20be58702f931a0bd00982f30200bccc402f04a00bbc0382ee61f0bb58702ed0188bb58802ec3148bacc402eb31a8ba8c402ea00e0ba4c402e761c0b9926c2e64960b98c6c2e619b0b9804a2e63100b9463c2e501e8b9463e2e418a0b9006a2e40198b91e982e17a20b818702e04960b81e982df6260b74c802dc61c0b6d2582db31b0b6c63a2db18a0b6cc982da31a0b680982da4960b4cc402d31950b4c6282d34a60b480982d24960b3cc982ce4960b358982cc4a60b306982cc6208b2d8702cb4a08b2d2582cb1a00b2d8982c70080b152822c44960b100222c46260b08c822c13100b046822c119f0b046782c118a0b05e982c03200b000802c07a60afc0802bf1a00af80802be0140af98702bb6200ae92842b93148ae4c402b93260adc0802b731a8ad8c402b601a8ad80102b661c0ad4c402b54a00ad06682b34a10ac86522b218a0ac866e2b118f8ac46282b101b8ac40662b10190ac40262b10048ac40102b13240ab5e882ab6260aa5e882a861c0a8d2582a37a20a7987029e7a20a6987029a4960a68c6c29a4a60a65e882987a20a598702964a60a5528029449a8a4d2582933210a4c0842934a60a486982911a00a44c4028e4a00a3587c28b61c0a2d28228b6200a28c822893148a24c402890080a21e982857a20a118702844960a11e982833260a058982803260a0188227f61c09fd28227f49609fcc4027f19309fcc8027e32609f4c6827d18e09f5e9827a02609e9e8827849609e0c4027862609dd2982751a609d525827131509c58982704a609c188226f61c09bd28226f49609bcc6c26f31509bcc8026918e09a468026861c099d8802663148994c402651a00991870263310098c67c2634a0098868026249a898525826131a8984c4026119a098066a25f194897c62825f61c0978c4025d61c097125825c31b097066c25c310096c63c25b18f896862825a01989698702594960964c6c25918e896462825901b0965258258310096065425818a0960054258496095c054257014095cc4025618a095803c256009095863e25518a0954066255009895401225500409540982484a6091d2982467a20905282240496090125823b31008ed89823a7a608c1e8822f61c08bd25822f02108bde9822e32608b189822b32608ad88222a61c08a928222a49608a8c4022a01508a8c802294a608a0698228320089c6382277a6088d25822231008898982211a00880c8021a18e08686802197a2084d870213496084c0842137a60848c982104a6083cc9820f6260838c9820e620883587020d4a0883525820d3208834c4020d0150834c8020c4a6082c69820b320082863820a6260824c9820931a082466820918e08252982081a60820650208320081c6382074960804c5420131008058982001a007fd2981fe1a607f86501fe1a007f46901fb7a207dd26a1f719f07dc66a1f77a207d467c1f502107d58981f362607c86681f27a207c40841f149607b9e881ea61c07a80841ea61c079d2581e731b079d2981e64a607946981e57a207900841e47a207898701e202107892981e14a007800901e049a877d2581df01f077d2981de02607740801dd4a607718821db61c076d2621db496076cc821db320076cc6c1db310076c0321db02607680801da61c076406c1d96200760c521d7310075de981d47a2074d8701d3496074c0841d37a60748c981d0626073cc981cf62087398701ce4a087392581ce310073864c1ce0150738c801cd3260730c681cc18e0731e981c94960720c401c8626071d2981c61a60719e881c531e87140841c57a6071126a1c3496070de981c16210700c6a1c031007006841c00210700c561bf31006fc63e1bf18a86fc6281bf32006e46381b91a006e18701b701b06dd8801b631486d4c401b531a86d0c401b431006cd2801b21a606c86801b249a86c52581b131a86c4c401b100f06c46521b018a06c1e981ac7a206ad8701ab49606ade981aa32606a18981a7326069d8821a661c06992821a64960698c401a60130698c801a54a606906981a4320068c6381a33260688c681a218e0689e881a14a1068527a1a13210685e9819d621067188019c4a0867126a19c4960670c8419c1a0867187019b49b866d25819b315866cc4219b310066c66e19b01b866d88219a620066987019a310066866c19a61c066525819931b0665e981983260660c681981a6066188219761c065cc401971a0065c66c197326065869819662086558701954a086552801954960654c401951a0065466c19549a865125819431a8650c561943108650c40194195865063e19418d865062a19418a065003e19400d865126a193496064cc4019319a064c6541936260648c9819231a064866819218e06492981911a6064465019162086418701904960640c8019031b06406281900200640c8018f18e063d26a18e4960638c5418e310063866818e195063808218e01a863805418e008863802018e0040639e9818a4960624c5418931006258981881a0061d2981861a606186501867a20614c8418531e86146841857a6061126a183496060de9818062105fd88017f32085fcc6a17f31005fc68417f31585f8c4017e18f85f863c17e18a85f862817e62085f587017d4a085f528017d49605f4c6c17d18a05f529817c1a605f065017c1a005ecc6a17a31005e863c17a18a05e808017a01a05e803c17a1a005d0c8017318e05cc68017262085bd87016f4a085bde9816e62005b928016d32085b4c5216d31005b4c6a16c31005b0c8216b31005ade9816a4a005a869816a1a005a98801694a085a526a16949605a4c8216931a85a4c401694a005a068216819485a0628168320059c6381671a005998801653208594c6a165310059467c16518a05940681657a4058de9016061e857d87815f61c057d28015d61c0570c4015961c05552581554960548c401521950548c8015161c054187014e4960538c8014d31a0530c5214b310052cc8014a0200524068149496052126814718e8518628146620050d8701424960508c40142620050468013f4a004f868013e49a84f525813d31a84f4c4013d18a04f403413d19a04f068013b19404ec02013b7a404e188013831004dc6281374a004d8c8013502004d587013419884d188013331484c8c401327a404c188013061e84bd26c12f19484bc62812f01b04bc63e12e18a04b802612e00484b801012e7a404b1e9012b7a404a9e901297a404a1e9012719a049c0201277a4049806812661e849125812449a048d87a12218e8488628122194848462812161e848062812031a047c08011f01a047d87a11e3148478c4011e194847862811e61e847403a11d00404764a011b1a4846c09411b620846a4a01196208464c9411932084646841181a004606541181940461882117320845c68211792804586921160250459e8a1157a20454c861151a1845467e115021845407c115626044deb0112320044869811119404440201117ac0440c801107a2043cc8610f1a1843c67a10f021843d25810c928042d89c10b4a7042cc9c10b1a4842de8810862184218701081a1842008610861c041126c1044960410c6c1044a6040d8b010232c04086981011a0040402010162c0400cb01007a203fd2860ff1a183fc67a0ff02183fde880fd62183f58700fd1a183f467a0fd02183f5e980fc4a603f12800fa1a483e92820f949a83e52580f919f83e40820f97a683e1e880f861e83e18700f84a683e12980f84a103e12580f831a83dc6980f71a003dc0220f700803dde9a0f67a203d989a0f661c03d929a0f64a603d92840f649603d86620f619483d864a0f661c03d526e0f519b83d46620f501b83d58800f431483ccc400f392803c989c0f262483c929c0f21a703ca4b00ee7a703b5e980ed62683b58820ed61c03b529c0ed32683b409a0ed7a203b18860ec61c03b126e0ec49683b12580ec32183b00860ec7a683ade980eb7a203ad2580eb32103ade880ea61c03a92840ea92c03a52b00e94a003a4cb00e97a683a1e880e849603a0c980e832103a06840e84ac039ccb00e77a68399e880e662683998980e661c03992580e63260398c840e662083958700e54a0839526e0e549683952580e531b8394c4e0e53108394c400e5195839464e0e519303940560e562083918700e44960390c800e431b03912b00e34a0038cc500e34960388c980e231a038869a0e218e83886380e218a03892b00e131403864a00e04a703812920e0327038069c0e01a403824b00df62083798700de92c036de9c0da7a6036929a0da4a083692580da327036809a0da025036926e0d94960364c560d93150364c420d93100365e9a0d87a2036189a0d862603618700d84a10360c400d862c035ccb00d731a035de9a0d67a203598700d64a603592840d631003586980d61a10358cb00d562683518700d44960350c6c0d431003506980d419b035006c0d47a2034d8860d3321834cc7a0d3021834de980d249a83452580d17a68341e880d061e83418700d04a10340c840d07a7033de980cf4a6833d2820cf496033cc540cf1a7033c09a0cf025033d8840ce3218338c6a0ce3158338c400ce1a103380860ce01f0338c560cd310033463e0cd18a83346280cd62683318700cc4960330c6c0cc31003306980cc4a0832d26e0cb496032cc560cb310832cc400cb195832c6540cb18a832c6280cb020032de9a0c87a2032189a0c81a103224b00c77a6031d8980c64a6831926a0c649603192820c5496031529a0c449603124b00c3626030ccb00c3326030de980c262683098820c261c030929a0c24a083092580c2195030864c0c26260304c9a0c131a8304c400c14a60300c500c07a602fd89a0bf62082fd8700bf49b02fcc800bf31b02fc69a0bf1a082fc66c0bf18e82fc6380bf18a02fcc980be7a602f529a0bd4a082f52580bd31502f46980bd1a002f46540bd00f02f52820bc49602f0c820bc31502f0c400bc19502f063c0bc4a082ed2580bb32082ecc540bb31002ec6540bb18f02ec03c0bb00802ed8860b861c02e12860b849b82e066e0b801b82e1e9c0b762502dd8820b762002dd8700b719b02dd2840b632182d8c520b631002d8c6a0b531002d4c6a0b431582d0c400b432182ccc560b331002cde9c0b262082c98700b24a502c92820b24a002c92580b231b02c869c0b21a602c86800b219b02c98840b14a182c526a0b149602c4c860b131f82c4c6a0b131582c4c420b131002c403e0b14a102c06860b019482c063e0b018a02c0c6a0af31002bc66a0af18f02bc6280af31a82b8c560ae31002b86820ae19a82b863e0ae18f02b86280ae00902b9e9a0ad7a202b4c840ad49602b1e880ab62682ad8700ab4a102acc840ab61c02a92820aa49b82a925a0aa49602a86560aa19382a8c560a931002a5e880a861c02a12840a832102a0c520a831402a0c400a81a102a18700a7496029cc6c0a719b029d26e0a64960298c560a63108298c400a64960294c540a531002946540a518f0294c560a431002906820a418f829063c0a418a02924a00a3627028d29c0a3027028de880a17a202818860a061c0280c860a01a182824b009f62c027de9a09e7a60279e8809e321027988209d61c0275e8809c621827187009c49b827125809c321827068609c7a6826de9809b7a2026d29a09b496026cc8409b7a2026988409a61c026928409a92c02658b00994ac026528009932c0265e9a0987a2026129a0984a602612840984960260c9809832102600840987ac025d8b00974ac025ccb00977a68259e8809662682598700964a602592840963260258c840967a68255e88095626825589809561c025529a0954a102552580953260254c8409562082518700944a0825126e09449682512580943208250c6e0943100250656094193825188209361c024d2820934a0024d26c093496024cc8009331b024deb009262c02492b00924a00248c8009231402498b00914ac0244c680913140245e9a0907a2024129a0904a102412580901a602406840901a002406540901940241e9a08f7a2023d87008f4a6823d29808f4a1023d25808f326823cc8408f315023cc4008f1a1023deb008e62c0238cb008e31a023867808e19a0239e9a08d7a2023589a08d626023588408d61c023529808d4a10234c6208d3148234c4008d1a6023403c08d626023129808c314023065008c620822d87008b4a5022d28208b4a0022d26c08b496022cc8008b31b022c69a08b1a0822c66c08b195022c63a08b18e022c62808b4a6822925808a3260228c6808a1a6822865408a18e822863808a18a022803a08a009022801008a7a2022528608932182246860897a2021d88608761c021cc860871a1821de9a0867a60219e880864a68218c8408662082158700854a0021526c08549a821125808431f021067e08461c020d26e083496820d2580837a68209e980827a2020929a08249a8209258082326020988208161c82058700813208204c6e0813198204c42081310020466e0811998205e9a0807a2020189a08062602018700804a682012840804960200c98080321020188207f61c01fd28207f49b81fd25a07f49601fcc8207f31b81fcc4007f19581fc64e07f49a81f925807e31a81f8c5607e31081f8c4007e7a201f589807d4a681f526a07d49601f4c9a07d31a81f4c6807d31501f4c4007d7a681f1e8807c61c01f129a07c4a601f128407c49601f0c9a07c32101f0c5407c31481f0c5007c31001f068407c7a681ede8807b4a681ed28407b49601ec69807b1a101ec68007b19501ec65007b7a681e9e8807a62681e987007a49601e8c9807a32101e8c6c07a1a101e866c07a19901e988207961c01e528207949b81e525a07949601e4c6e07931581e4c4e07931081e4c400791a001e588207861c01e128207849601e0c8207831b01e0c5407831001e066c07819501e063c07849a81dd25807731f81dcc6a07731581dcc4207731001dc68207719a81dc65607719501dc63e07718f01dc62807762081d98700764a001d8c8207631081d8c400761a081d866e07619b01d865207619401d863e07618f01d862807601b81d805207600f81d803607600981d802407600481d801007631a81d4c5607531381d4c4207531001d466a07518f81d463c07518a01d403e07500d81d402607500901d401207500401d64a00744a701d0c9c07402701d24b007362081c987007261c01c5e880704a181c126e07049601c06860707ac01bd2b006f7a681b9e8806e62681b989806e61c01b928406e4a081b525806d49b81b125806c31581b0c5406c31001b1e9a06b7a201ad89a06b62601ad87006b4a101acc9a06b32601acc8406b31001ad8b006a4ac01a926806a32c01a8c6806a4ac01a4cb006962681a187006849b01a069806819b01a0668068626819d870067496019cc9a067326019cc6c067310019c66c0674a60198c9806618e01980b00664a081952580653250194c820653200194c5406531001946980651a00194654065027019526e0644960190c560643100190654064015819003e06400881900120640040191e9a0637a2018d89a063626018d88406361c018d2980634a1018cc9a063321018cc400631a6018c684063018818c052063008818c0100637a20189886062321818808606201e8189e9806149a81812580607a2017d28605f49b817d25805f021817c07a05f7a68179e8805e626817989805e621017987005e4a10178c9a05e321017806205e4a0817525805d3200174c5405d0248174c6a05c3158170c4005c020817007e05c315816cc4005b18f816c62a05b18a016de9a05a7a2016987005a4a6016928405a3268168c5205a310016869805a021016989a05961c01652580593268164c6c059310016469805901b016589a05861c0160c98058194816009805801b01600680587a6015d29a0574a0815d258057326815cc94057324015cc82057310015c680057015015c03c05700d015d8840563218158c6a0563158158c400561a1815867e05619f015866a05618f815862a05618a01580680567a2015588605532181546860557a68151e980547a20150c8405449a814d2580537a2014928605249b81492580521a18149e9a0517a2014589a05162601458700514a10144c9a0513260144c8405162081418700504a0814126e0504968141258050195814064e0504a0813d25804f320013cc5404f3208138c6a04e3158138c4004e19f8139e9a04d7a2013587004d4a6013528404d3268134c8404d3148134c5004d310013468404d626813187004c4960130c9a04c3260130c6c04c310013066c04c626812d87004b49b012c69804b19b012c66804b4a0812925804a3208128c5404a310012865404a18f0128c6a0493158124c4004919f812466a04918f812463c04918a81246280493158120c4004818f812062a04818a012003e048009812001e0480048120010048928011c69c047027011e4b0046620811587004561c0111eb00434ac010de9a0427a2010989a04261c010866c04201b010928204149601058b004049a010129803f31400fd2b003e62680f587003d49600f4c9803d31b00f528203c49600f0c8203c31500f0c4003c62c00ed26803b7a680e9e8803a61c00e929803a4a100e8c9a03a32100e8c5203a31400e8c4003a18f00e862803a4ac00e589a03861c00e125803832600e0c6c03818a00e128203749600dcc8203731500dcc4003719500dc63c0377a680d9e8803662680d988403661c00d92980364a100d8c9a03632100d8c6c03631480d8c5003631000d863c03618a00d808403600f00d801003662680d58700354a680d526c03549600d4c9803531b00d462803501b00d40100357a200d188603432180d068603402180d00840347a680cde980337a200ccc8403302100cd26a03249600c926e03149600c5e9a0307a200c189a03062600c18700304a100c0c9803032100c006c03062080bd87002f4a080bd26e02f49680bd25802f19580bc64e02f01580bc05402f01380bcc6a02e31580b8c4002e7a680b5e8802d61c00b529802d4a100b4c9a02d32100b4c5202d31400b4c4002d1a100b589a02c61c00b125802c32600b0c6c02c19b00b128202b49b80ad25802b31580acc4202b31000ac68002b4a080a925802a32080a8c5402a31000a865402a18f00a8c6a02931580a4c400291a080a466a02918f80a463c02918a00a5e9a0287a200a188402861c00a12980284a100a0c9a02832100a0c5202831400a0c4002818f00a062802802100a188202761c009d26e02749b009d25a027496009cc8002731b009c68202719b809c66c027195809c63a02718e009c62802701b809c026027009009c012027004009d89a02661c009926c0264960098c9802631b009862802601b009928202549b80952580253158094c540253108094c400251a00094654025015809401202500400952820244960090c820243150090c4002418f009005402400f0091880023320808cc6a023315808cc400231a0808c66a02318f808c63c02318a008c03e023009808c02402361c008926e02219b808806e022620808588002161c008466c0213148080c40020315807cc4001f620807987001e4a0807928001e4960078c6c01e1a0007866c01e49a807525801d31a8074c5601d3108074c4001d00f807403601d194807063e01c18a007188201b61c006d25801b320006cc6c01b1a0806c66c01b18e806c63801b18a006c06c01b4a0806925801a310006868001a195006805401a31a8064c56019310006463e01918a806462801901a0065e9001831a8060c4001819a806063c01818a006003c018009006187a017194805c63e01718a005c06a017014805c026017009005c0100177a20059886016321805868601619e80580860167a68055e980157a20054c840151a1805467a015021805526a014496005126e013496004de9a0127a2004989a012626004988401261c00492840123260048c8401219b804866201201b804988201161c004528201149b804526c0114968045258011195804464e0110158044c6a0103158040c400107a6803de8800f621803d88400f61c803d87000f4a6003d28400f326803cc8600f321003cc6e00f314803cc5000f310003c68600f1a1003c06e00f626803988600e61c003926e00e49b003925a00e4960038c9800e31b003866e00e19b003805600e015003928200d49b803525800d3158034c4200d310003468000d00f803403c00d7a6003129a00c4a0803126e00c4960030c9a00c3208030c5600c3150030c4000c195803065400c18f803063c00c026803009400c621002cc8600b31a802cc5600b310002c68600b1a0802c66a00b18f802c63c00b18a002c08600b01f002d26e00a4960028c5600a3150028c4000a195802863e00a18f002862a00a18a0029e9a0097a2002589a009626002588600962100258700094a600252840093268024c860093210024c6e00931b0024c520093140024c400091a1802466e009198802465200918f802463c00918a8024628009021002588200861c002128200849b802125a0084960020c8200831b8020c6c0083158020c54008310002066e008195802064e00818f802063c00818a802062800801b0020068008626801d88600761c001d29a0074a6001d26e00749b001d258007326001cc6c00719b801c656007192801c63a00718a801c628007026001c06c0074a0801926e0064960018c820063158018c420063100018680006015801803e00600d8018012006004001928200549b80152580053208014c560053150014c42005310001465600518f801463600518a8014628005020001589a00462180118700044a6801126e00449b001125800431b8010c6c0043158010c54004310001066e00419b0010656004195001062800401b00100540044a0800d26e003496000cc82003315800cc54003310000c65600318f800c63c00318a800c628003015800c05400300f800c03c003004800c01000331a8008c56002310000866a00218f800863c00218a000803e002009800802400200480080100024a0800526e0014960004c820013158004c54001310000465600118f800463c00118a80046280010208004056001014800403e00100f000403a0010098004024001004000407e000 i
def s15Tags := dagTraceTags s15Mask 40 (dagTagBases s15StockWords 0x51051051088888888884844844844262262262201e01e01e0f01f01f01f 0x40680d01a094328640c86a0d41a8341603c0680c01803016030080100201 40) 10 s15Data
def s15States := dagTrace s15Mask s15StockWords 10 s15Data
def s15Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s15Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s15MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114ce7, 0), (0x1108, 1), (0x8000, 3), (0x20000, 2)], [(0x2210, 1), (0x40000, 3), (0x80000, 2)])], s15Move0Map, s15Move0Inverse)]
def s15Moves := dagMoves s15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Autos : DagMovesOK s15Mask s15Goal 21 s15Moves := dagMovesOfCheck (by decide +kernel)
def s15Check := dagCheckNode s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) 4307 s15States s15Moves s15Links s15Sample s15Tags
def s15RootAt (token : Nat) : Bool :=
  let s := rootState s15StockWords 10 token
  !dagAllowedRoot s15Witnesses s.2.1 || dagLocal s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s ||
  dagRef 4307 s15States s15Moves s15Links 0 token s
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
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 4307 s15States s15Moves s15Links 0) s15StockWords 10 = true := (@treeBlock_merge 0 32 32 s15RootAt (@treeBlock_merge 0 16 16 s15RootAt s15RootBlock0 s15RootBlock16) (@treeBlock_merge 32 16 16 s15RootAt s15RootBlock32 s15RootBlock48))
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
theorem s15Block3168 : treeBlock 3168 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3184 : treeBlock 3184 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3200 : treeBlock 3200 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3216 : treeBlock 3216 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3232 : treeBlock 3232 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3248 : treeBlock 3248 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3264 : treeBlock 3264 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3280 : treeBlock 3280 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3296 : treeBlock 3296 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3312 : treeBlock 3312 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3328 : treeBlock 3328 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3344 : treeBlock 3344 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3360 : treeBlock 3360 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3376 : treeBlock 3376 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3392 : treeBlock 3392 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3408 : treeBlock 3408 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3424 : treeBlock 3424 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3440 : treeBlock 3440 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3456 : treeBlock 3456 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3472 : treeBlock 3472 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3488 : treeBlock 3488 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3504 : treeBlock 3504 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3520 : treeBlock 3520 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3536 : treeBlock 3536 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3552 : treeBlock 3552 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3568 : treeBlock 3568 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3584 : treeBlock 3584 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3600 : treeBlock 3600 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3616 : treeBlock 3616 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3632 : treeBlock 3632 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3648 : treeBlock 3648 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3664 : treeBlock 3664 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3680 : treeBlock 3680 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3696 : treeBlock 3696 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3712 : treeBlock 3712 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3728 : treeBlock 3728 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3744 : treeBlock 3744 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3760 : treeBlock 3760 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3776 : treeBlock 3776 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3792 : treeBlock 3792 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3808 : treeBlock 3808 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3824 : treeBlock 3824 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3840 : treeBlock 3840 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3856 : treeBlock 3856 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3872 : treeBlock 3872 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3888 : treeBlock 3888 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3904 : treeBlock 3904 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3920 : treeBlock 3920 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3936 : treeBlock 3936 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3952 : treeBlock 3952 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3968 : treeBlock 3968 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block3984 : treeBlock 3984 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4000 : treeBlock 4000 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4016 : treeBlock 4016 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4032 : treeBlock 4032 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4048 : treeBlock 4048 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4064 : treeBlock 4064 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4080 : treeBlock 4080 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4096 : treeBlock 4096 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4112 : treeBlock 4112 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4128 : treeBlock 4128 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4144 : treeBlock 4144 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4160 : treeBlock 4160 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4176 : treeBlock 4176 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4192 : treeBlock 4192 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4208 : treeBlock 4208 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4224 : treeBlock 4224 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4240 : treeBlock 4240 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4256 : treeBlock 4256 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4272 : treeBlock 4272 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4288 : treeBlock 4288 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block4304 : treeBlock 4304 3 s15Check = true := by decide +kernel
theorem s15Blocks : treeBlock 0 4307 s15Check = true := (@treeBlock_merge 0 2160 2147 s15Check (@treeBlock_merge 0 1072 1088 s15Check (@treeBlock_merge 0 528 544 s15Check (@treeBlock_merge 0 256 272 s15Check (@treeBlock_merge 0 128 128 s15Check (@treeBlock_merge 0 64 64 s15Check (@treeBlock_merge 0 32 32 s15Check (@treeBlock_merge 0 16 16 s15Check s15Block0 s15Block16) (@treeBlock_merge 32 16 16 s15Check s15Block32 s15Block48)) (@treeBlock_merge 64 32 32 s15Check (@treeBlock_merge 64 16 16 s15Check s15Block64 s15Block80) (@treeBlock_merge 96 16 16 s15Check s15Block96 s15Block112))) (@treeBlock_merge 128 64 64 s15Check (@treeBlock_merge 128 32 32 s15Check (@treeBlock_merge 128 16 16 s15Check s15Block128 s15Block144) (@treeBlock_merge 160 16 16 s15Check s15Block160 s15Block176)) (@treeBlock_merge 192 32 32 s15Check (@treeBlock_merge 192 16 16 s15Check s15Block192 s15Block208) (@treeBlock_merge 224 16 16 s15Check s15Block224 s15Block240)))) (@treeBlock_merge 256 128 144 s15Check (@treeBlock_merge 256 64 64 s15Check (@treeBlock_merge 256 32 32 s15Check (@treeBlock_merge 256 16 16 s15Check s15Block256 s15Block272) (@treeBlock_merge 288 16 16 s15Check s15Block288 s15Block304)) (@treeBlock_merge 320 32 32 s15Check (@treeBlock_merge 320 16 16 s15Check s15Block320 s15Block336) (@treeBlock_merge 352 16 16 s15Check s15Block352 s15Block368))) (@treeBlock_merge 384 64 80 s15Check (@treeBlock_merge 384 32 32 s15Check (@treeBlock_merge 384 16 16 s15Check s15Block384 s15Block400) (@treeBlock_merge 416 16 16 s15Check s15Block416 s15Block432)) (@treeBlock_merge 448 32 48 s15Check (@treeBlock_merge 448 16 16 s15Check s15Block448 s15Block464) (@treeBlock_merge 480 16 32 s15Check s15Block480 (@treeBlock_merge 496 16 16 s15Check s15Block496 s15Block512)))))) (@treeBlock_merge 528 272 272 s15Check (@treeBlock_merge 528 128 144 s15Check (@treeBlock_merge 528 64 64 s15Check (@treeBlock_merge 528 32 32 s15Check (@treeBlock_merge 528 16 16 s15Check s15Block528 s15Block544) (@treeBlock_merge 560 16 16 s15Check s15Block560 s15Block576)) (@treeBlock_merge 592 32 32 s15Check (@treeBlock_merge 592 16 16 s15Check s15Block592 s15Block608) (@treeBlock_merge 624 16 16 s15Check s15Block624 s15Block640))) (@treeBlock_merge 656 64 80 s15Check (@treeBlock_merge 656 32 32 s15Check (@treeBlock_merge 656 16 16 s15Check s15Block656 s15Block672) (@treeBlock_merge 688 16 16 s15Check s15Block688 s15Block704)) (@treeBlock_merge 720 32 48 s15Check (@treeBlock_merge 720 16 16 s15Check s15Block720 s15Block736) (@treeBlock_merge 752 16 32 s15Check s15Block752 (@treeBlock_merge 768 16 16 s15Check s15Block768 s15Block784))))) (@treeBlock_merge 800 128 144 s15Check (@treeBlock_merge 800 64 64 s15Check (@treeBlock_merge 800 32 32 s15Check (@treeBlock_merge 800 16 16 s15Check s15Block800 s15Block816) (@treeBlock_merge 832 16 16 s15Check s15Block832 s15Block848)) (@treeBlock_merge 864 32 32 s15Check (@treeBlock_merge 864 16 16 s15Check s15Block864 s15Block880) (@treeBlock_merge 896 16 16 s15Check s15Block896 s15Block912))) (@treeBlock_merge 928 64 80 s15Check (@treeBlock_merge 928 32 32 s15Check (@treeBlock_merge 928 16 16 s15Check s15Block928 s15Block944) (@treeBlock_merge 960 16 16 s15Check s15Block960 s15Block976)) (@treeBlock_merge 992 32 48 s15Check (@treeBlock_merge 992 16 16 s15Check s15Block992 s15Block1008) (@treeBlock_merge 1024 16 32 s15Check s15Block1024 (@treeBlock_merge 1040 16 16 s15Check s15Block1040 s15Block1056))))))) (@treeBlock_merge 1072 544 544 s15Check (@treeBlock_merge 1072 272 272 s15Check (@treeBlock_merge 1072 128 144 s15Check (@treeBlock_merge 1072 64 64 s15Check (@treeBlock_merge 1072 32 32 s15Check (@treeBlock_merge 1072 16 16 s15Check s15Block1072 s15Block1088) (@treeBlock_merge 1104 16 16 s15Check s15Block1104 s15Block1120)) (@treeBlock_merge 1136 32 32 s15Check (@treeBlock_merge 1136 16 16 s15Check s15Block1136 s15Block1152) (@treeBlock_merge 1168 16 16 s15Check s15Block1168 s15Block1184))) (@treeBlock_merge 1200 64 80 s15Check (@treeBlock_merge 1200 32 32 s15Check (@treeBlock_merge 1200 16 16 s15Check s15Block1200 s15Block1216) (@treeBlock_merge 1232 16 16 s15Check s15Block1232 s15Block1248)) (@treeBlock_merge 1264 32 48 s15Check (@treeBlock_merge 1264 16 16 s15Check s15Block1264 s15Block1280) (@treeBlock_merge 1296 16 32 s15Check s15Block1296 (@treeBlock_merge 1312 16 16 s15Check s15Block1312 s15Block1328))))) (@treeBlock_merge 1344 128 144 s15Check (@treeBlock_merge 1344 64 64 s15Check (@treeBlock_merge 1344 32 32 s15Check (@treeBlock_merge 1344 16 16 s15Check s15Block1344 s15Block1360) (@treeBlock_merge 1376 16 16 s15Check s15Block1376 s15Block1392)) (@treeBlock_merge 1408 32 32 s15Check (@treeBlock_merge 1408 16 16 s15Check s15Block1408 s15Block1424) (@treeBlock_merge 1440 16 16 s15Check s15Block1440 s15Block1456))) (@treeBlock_merge 1472 64 80 s15Check (@treeBlock_merge 1472 32 32 s15Check (@treeBlock_merge 1472 16 16 s15Check s15Block1472 s15Block1488) (@treeBlock_merge 1504 16 16 s15Check s15Block1504 s15Block1520)) (@treeBlock_merge 1536 32 48 s15Check (@treeBlock_merge 1536 16 16 s15Check s15Block1536 s15Block1552) (@treeBlock_merge 1568 16 32 s15Check s15Block1568 (@treeBlock_merge 1584 16 16 s15Check s15Block1584 s15Block1600)))))) (@treeBlock_merge 1616 272 272 s15Check (@treeBlock_merge 1616 128 144 s15Check (@treeBlock_merge 1616 64 64 s15Check (@treeBlock_merge 1616 32 32 s15Check (@treeBlock_merge 1616 16 16 s15Check s15Block1616 s15Block1632) (@treeBlock_merge 1648 16 16 s15Check s15Block1648 s15Block1664)) (@treeBlock_merge 1680 32 32 s15Check (@treeBlock_merge 1680 16 16 s15Check s15Block1680 s15Block1696) (@treeBlock_merge 1712 16 16 s15Check s15Block1712 s15Block1728))) (@treeBlock_merge 1744 64 80 s15Check (@treeBlock_merge 1744 32 32 s15Check (@treeBlock_merge 1744 16 16 s15Check s15Block1744 s15Block1760) (@treeBlock_merge 1776 16 16 s15Check s15Block1776 s15Block1792)) (@treeBlock_merge 1808 32 48 s15Check (@treeBlock_merge 1808 16 16 s15Check s15Block1808 s15Block1824) (@treeBlock_merge 1840 16 32 s15Check s15Block1840 (@treeBlock_merge 1856 16 16 s15Check s15Block1856 s15Block1872))))) (@treeBlock_merge 1888 128 144 s15Check (@treeBlock_merge 1888 64 64 s15Check (@treeBlock_merge 1888 32 32 s15Check (@treeBlock_merge 1888 16 16 s15Check s15Block1888 s15Block1904) (@treeBlock_merge 1920 16 16 s15Check s15Block1920 s15Block1936)) (@treeBlock_merge 1952 32 32 s15Check (@treeBlock_merge 1952 16 16 s15Check s15Block1952 s15Block1968) (@treeBlock_merge 1984 16 16 s15Check s15Block1984 s15Block2000))) (@treeBlock_merge 2016 64 80 s15Check (@treeBlock_merge 2016 32 32 s15Check (@treeBlock_merge 2016 16 16 s15Check s15Block2016 s15Block2032) (@treeBlock_merge 2048 16 16 s15Check s15Block2048 s15Block2064)) (@treeBlock_merge 2080 32 48 s15Check (@treeBlock_merge 2080 16 16 s15Check s15Block2080 s15Block2096) (@treeBlock_merge 2112 16 32 s15Check s15Block2112 (@treeBlock_merge 2128 16 16 s15Check s15Block2128 s15Block2144)))))))) (@treeBlock_merge 2160 1072 1075 s15Check (@treeBlock_merge 2160 528 544 s15Check (@treeBlock_merge 2160 256 272 s15Check (@treeBlock_merge 2160 128 128 s15Check (@treeBlock_merge 2160 64 64 s15Check (@treeBlock_merge 2160 32 32 s15Check (@treeBlock_merge 2160 16 16 s15Check s15Block2160 s15Block2176) (@treeBlock_merge 2192 16 16 s15Check s15Block2192 s15Block2208)) (@treeBlock_merge 2224 32 32 s15Check (@treeBlock_merge 2224 16 16 s15Check s15Block2224 s15Block2240) (@treeBlock_merge 2256 16 16 s15Check s15Block2256 s15Block2272))) (@treeBlock_merge 2288 64 64 s15Check (@treeBlock_merge 2288 32 32 s15Check (@treeBlock_merge 2288 16 16 s15Check s15Block2288 s15Block2304) (@treeBlock_merge 2320 16 16 s15Check s15Block2320 s15Block2336)) (@treeBlock_merge 2352 32 32 s15Check (@treeBlock_merge 2352 16 16 s15Check s15Block2352 s15Block2368) (@treeBlock_merge 2384 16 16 s15Check s15Block2384 s15Block2400)))) (@treeBlock_merge 2416 128 144 s15Check (@treeBlock_merge 2416 64 64 s15Check (@treeBlock_merge 2416 32 32 s15Check (@treeBlock_merge 2416 16 16 s15Check s15Block2416 s15Block2432) (@treeBlock_merge 2448 16 16 s15Check s15Block2448 s15Block2464)) (@treeBlock_merge 2480 32 32 s15Check (@treeBlock_merge 2480 16 16 s15Check s15Block2480 s15Block2496) (@treeBlock_merge 2512 16 16 s15Check s15Block2512 s15Block2528))) (@treeBlock_merge 2544 64 80 s15Check (@treeBlock_merge 2544 32 32 s15Check (@treeBlock_merge 2544 16 16 s15Check s15Block2544 s15Block2560) (@treeBlock_merge 2576 16 16 s15Check s15Block2576 s15Block2592)) (@treeBlock_merge 2608 32 48 s15Check (@treeBlock_merge 2608 16 16 s15Check s15Block2608 s15Block2624) (@treeBlock_merge 2640 16 32 s15Check s15Block2640 (@treeBlock_merge 2656 16 16 s15Check s15Block2656 s15Block2672)))))) (@treeBlock_merge 2688 272 272 s15Check (@treeBlock_merge 2688 128 144 s15Check (@treeBlock_merge 2688 64 64 s15Check (@treeBlock_merge 2688 32 32 s15Check (@treeBlock_merge 2688 16 16 s15Check s15Block2688 s15Block2704) (@treeBlock_merge 2720 16 16 s15Check s15Block2720 s15Block2736)) (@treeBlock_merge 2752 32 32 s15Check (@treeBlock_merge 2752 16 16 s15Check s15Block2752 s15Block2768) (@treeBlock_merge 2784 16 16 s15Check s15Block2784 s15Block2800))) (@treeBlock_merge 2816 64 80 s15Check (@treeBlock_merge 2816 32 32 s15Check (@treeBlock_merge 2816 16 16 s15Check s15Block2816 s15Block2832) (@treeBlock_merge 2848 16 16 s15Check s15Block2848 s15Block2864)) (@treeBlock_merge 2880 32 48 s15Check (@treeBlock_merge 2880 16 16 s15Check s15Block2880 s15Block2896) (@treeBlock_merge 2912 16 32 s15Check s15Block2912 (@treeBlock_merge 2928 16 16 s15Check s15Block2928 s15Block2944))))) (@treeBlock_merge 2960 128 144 s15Check (@treeBlock_merge 2960 64 64 s15Check (@treeBlock_merge 2960 32 32 s15Check (@treeBlock_merge 2960 16 16 s15Check s15Block2960 s15Block2976) (@treeBlock_merge 2992 16 16 s15Check s15Block2992 s15Block3008)) (@treeBlock_merge 3024 32 32 s15Check (@treeBlock_merge 3024 16 16 s15Check s15Block3024 s15Block3040) (@treeBlock_merge 3056 16 16 s15Check s15Block3056 s15Block3072))) (@treeBlock_merge 3088 64 80 s15Check (@treeBlock_merge 3088 32 32 s15Check (@treeBlock_merge 3088 16 16 s15Check s15Block3088 s15Block3104) (@treeBlock_merge 3120 16 16 s15Check s15Block3120 s15Block3136)) (@treeBlock_merge 3152 32 48 s15Check (@treeBlock_merge 3152 16 16 s15Check s15Block3152 s15Block3168) (@treeBlock_merge 3184 16 32 s15Check s15Block3184 (@treeBlock_merge 3200 16 16 s15Check s15Block3200 s15Block3216))))))) (@treeBlock_merge 3232 544 531 s15Check (@treeBlock_merge 3232 272 272 s15Check (@treeBlock_merge 3232 128 144 s15Check (@treeBlock_merge 3232 64 64 s15Check (@treeBlock_merge 3232 32 32 s15Check (@treeBlock_merge 3232 16 16 s15Check s15Block3232 s15Block3248) (@treeBlock_merge 3264 16 16 s15Check s15Block3264 s15Block3280)) (@treeBlock_merge 3296 32 32 s15Check (@treeBlock_merge 3296 16 16 s15Check s15Block3296 s15Block3312) (@treeBlock_merge 3328 16 16 s15Check s15Block3328 s15Block3344))) (@treeBlock_merge 3360 64 80 s15Check (@treeBlock_merge 3360 32 32 s15Check (@treeBlock_merge 3360 16 16 s15Check s15Block3360 s15Block3376) (@treeBlock_merge 3392 16 16 s15Check s15Block3392 s15Block3408)) (@treeBlock_merge 3424 32 48 s15Check (@treeBlock_merge 3424 16 16 s15Check s15Block3424 s15Block3440) (@treeBlock_merge 3456 16 32 s15Check s15Block3456 (@treeBlock_merge 3472 16 16 s15Check s15Block3472 s15Block3488))))) (@treeBlock_merge 3504 128 144 s15Check (@treeBlock_merge 3504 64 64 s15Check (@treeBlock_merge 3504 32 32 s15Check (@treeBlock_merge 3504 16 16 s15Check s15Block3504 s15Block3520) (@treeBlock_merge 3536 16 16 s15Check s15Block3536 s15Block3552)) (@treeBlock_merge 3568 32 32 s15Check (@treeBlock_merge 3568 16 16 s15Check s15Block3568 s15Block3584) (@treeBlock_merge 3600 16 16 s15Check s15Block3600 s15Block3616))) (@treeBlock_merge 3632 64 80 s15Check (@treeBlock_merge 3632 32 32 s15Check (@treeBlock_merge 3632 16 16 s15Check s15Block3632 s15Block3648) (@treeBlock_merge 3664 16 16 s15Check s15Block3664 s15Block3680)) (@treeBlock_merge 3696 32 48 s15Check (@treeBlock_merge 3696 16 16 s15Check s15Block3696 s15Block3712) (@treeBlock_merge 3728 16 32 s15Check s15Block3728 (@treeBlock_merge 3744 16 16 s15Check s15Block3744 s15Block3760)))))) (@treeBlock_merge 3776 272 259 s15Check (@treeBlock_merge 3776 128 144 s15Check (@treeBlock_merge 3776 64 64 s15Check (@treeBlock_merge 3776 32 32 s15Check (@treeBlock_merge 3776 16 16 s15Check s15Block3776 s15Block3792) (@treeBlock_merge 3808 16 16 s15Check s15Block3808 s15Block3824)) (@treeBlock_merge 3840 32 32 s15Check (@treeBlock_merge 3840 16 16 s15Check s15Block3840 s15Block3856) (@treeBlock_merge 3872 16 16 s15Check s15Block3872 s15Block3888))) (@treeBlock_merge 3904 64 80 s15Check (@treeBlock_merge 3904 32 32 s15Check (@treeBlock_merge 3904 16 16 s15Check s15Block3904 s15Block3920) (@treeBlock_merge 3936 16 16 s15Check s15Block3936 s15Block3952)) (@treeBlock_merge 3968 32 48 s15Check (@treeBlock_merge 3968 16 16 s15Check s15Block3968 s15Block3984) (@treeBlock_merge 4000 16 32 s15Check s15Block4000 (@treeBlock_merge 4016 16 16 s15Check s15Block4016 s15Block4032))))) (@treeBlock_merge 4048 128 131 s15Check (@treeBlock_merge 4048 64 64 s15Check (@treeBlock_merge 4048 32 32 s15Check (@treeBlock_merge 4048 16 16 s15Check s15Block4048 s15Block4064) (@treeBlock_merge 4080 16 16 s15Check s15Block4080 s15Block4096)) (@treeBlock_merge 4112 32 32 s15Check (@treeBlock_merge 4112 16 16 s15Check s15Block4112 s15Block4128) (@treeBlock_merge 4144 16 16 s15Check s15Block4144 s15Block4160))) (@treeBlock_merge 4176 64 67 s15Check (@treeBlock_merge 4176 32 32 s15Check (@treeBlock_merge 4176 16 16 s15Check s15Block4176 s15Block4192) (@treeBlock_merge 4208 16 16 s15Check s15Block4208 s15Block4224)) (@treeBlock_merge 4240 32 35 s15Check (@treeBlock_merge 4240 16 16 s15Check s15Block4240 s15Block4256) (@treeBlock_merge 4272 16 19 s15Check s15Block4272 (@treeBlock_merge 4288 16 3 s15Check s15Block4288 s15Block4304)))))))))
theorem s15Known : Known s15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s5Stock) s4Stock) s3Stock) s2Stock) s1Stock) s0Stock) s11Stock) s8Stock) s7Stock) s10Stock) s9Stock) s14Stock) s13Stock) s12Stock)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_60706

open PEqualNP.Outside.L_meta_60706 in
theorem PEqualNP.Outside.L_meta_60706 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4345661 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x14fbd
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s15Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 4345661 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel
